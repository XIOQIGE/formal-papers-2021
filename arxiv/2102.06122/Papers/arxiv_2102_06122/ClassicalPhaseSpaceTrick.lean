module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Gujrati, "A Novel Trick to Overcome
   the Phase Space Volume Change and the Use of Hamiltonian Trajectories with an emphasis on the
   Free Expansion", arXiv:2102.06122 (v1), https://arxiv.org/abs/2102.06122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2102_06122.MacroThermodynamics
public import Papers.arxiv_2102_06122.MicroThermodynamics
public import Papers.arxiv_2102_06122.MomentGeneratingFunction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical Phase-Space Volume Change and the Energy-Shift Regularization Trick

This module formalizes Subsection II.D, Subsection VII.B, and Section VIII of P. D. Gujrati,
*A Novel Trick to Overcome the Phase Space Volume Change and the Use of Hamiltonian Trajectories
with an emphasis on the Free Expansion* (`arXiv:2102.06122v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_06122.card_unreached_microstates_eq`,
  `Papers.arxiv_2102_06122.imagePhaseSpace`,
  `Papers.arxiv_2102_06122.imagePhaseSpace_ne_of_card_lt`,
  `Papers.arxiv_2102_06122.not_surjOn_temporalMappingEquiv_of_card_lt`,
  `Papers.arxiv_2102_06122.diffFinalPhaseSpace`,
  `Papers.arxiv_2102_06122.diffInitPhaseSpace`,
  `Papers.arxiv_2102_06122.enlargedInitPhaseSpace`,
  `Papers.arxiv_2102_06122.enlargedPhaseSpaceEquiv`,
  `Papers.arxiv_2102_06122.enlargedInitSumEquiv`: finite cardinality obstruction to one-to-one
  Hamiltonian mappings under phase-space expansion, reversible pullback construction of the
  missing-microstate set $\Gamma_{\mathrm{diff}}(V_{\mathrm{in}} \mid V_{\mathrm{fin}})$, and
  lifted one-to-one trajectory bijections.
- `Papers.arxiv_2102_06122.oddNatEquiv`, `Papers.arxiv_2102_06122.posEvenNatEquiv`,
  `Papers.arxiv_2102_06122.oddPosEvenSumEquiv`,
  `Papers.arxiv_2102_06122.odd_even_prefix_density_half`,
  `Papers.arxiv_2102_06122.tendsto_odd_even_prefix_density`: denumerable bijections for odd and
  positive even natural numbers contrasted with exact $1/2$ finite-prefix counting densities.
- `Papers.arxiv_2102_06122.enlargedInitEnergy`,
  `Papers.arxiv_2102_06122.lt_enlargedInitEnergy_inr`,
  `Papers.arxiv_2102_06122.enlargedPartitionFn`,
  `Papers.arxiv_2102_06122.enlargedPartitionFn_bounds`,
  `Papers.arxiv_2102_06122.enlargedBoltzmannProb`,
  `Papers.arxiv_2102_06122.enlargedBoltzmannProb_pos_and_sum_one`,
  `Papers.arxiv_2102_06122.tendsto_enlargedPartitionFn`,
  `Papers.arxiv_2102_06122.tendsto_enlargedBoltzmannProb_inr`,
  `Papers.arxiv_2102_06122.tendsto_enlargedBoltzmannProb_inl`: the $\varepsilon \to 0^+$
  positive energy-shift regularization on $\Gamma_{\mathrm{in}} \oplus \Gamma_{\mathrm{diff}}$,
  guarded $\varepsilon > 0$ sandwich bounds, and recovery of `partitionFn` and `boltzmannProb`.
- `Papers.arxiv_2102_06122.uniformShiftedMGF`,
  `Papers.arxiv_2102_06122.tendsto_uniformShiftedMGF`,
  `Papers.arxiv_2102_06122.endpointShiftedMGF`,
  `Papers.arxiv_2102_06122.tendsto_endpointShiftedMGF_of_lt`,
  `Papers.arxiv_2102_06122.tendsto_endpointShiftedMoments`,
  `Papers.arxiv_2102_06122.tendsto_endpointShiftedMGF_at_beta0`,
  `Papers.arxiv_2102_06122.tendsto_endpointShiftedNonThermoWorkFn_eq_ratio`,
  `Papers.arxiv_2102_06122.tendsto_endpointShiftedNonThermoWorkFn_eq_exp_neg_deltaFreeEnergy`,
  `Papers.arxiv_2102_06122.errata_classical_shift_uniform_vs_endpoint_counterexample`: uniform
  versus initial-endpoint energy shifts, sub-threshold `workMGF` convergence for
  $\dot{\beta} < \beta_0$, all-order moment invariance at $\dot{\beta} = 0$, boundary cancellation
  at $\dot{\beta} = \beta_0$, exact $Z_{\mathrm{fin}} / Z_{\mathrm{in}} =
  e^{-\beta_0 \Delta \overline{F}}$ identity, and concrete discrepancy witness.
- `Papers.arxiv_2102_06122.enlarged_finiteDiff_work_identity`,
  `Papers.arxiv_2102_06122.enlarged_firstLaw_deriv`,
  `Papers.arxiv_2102_06122.tendsto_enlarged_initMacroWorkRate`,
  `Papers.arxiv_2102_06122.contractionPhaseSpaceEquiv`,
  `Papers.arxiv_2102_06122.tendsto_contraction_partition_ratio`,
  `Papers.arxiv_2102_06122.cyclicTwoStagePhaseSpaceEquiv`,
  `Papers.arxiv_2102_06122.classicalIdealGas_freeExpansion_witness`: first-law consistency on the
  enlarged phase space, contraction and non-monotonic two-stage bijections, and $N$-particle
  classical ideal-gas free-expansion witness.

## Source correspondence

In `FreeExpansion-ClassicalGas-2021-11.tex` (`arXiv:2102.06122v1`):
- Subsection II.D (`\label{Sec-VoluemChange}`, lines 833–922),
  Subsection VII.B (lines 2395–2542), and Section VIII (lines 2786–2818):
  `card_unreached_microstates_eq`, `imagePhaseSpace`, `imagePhaseSpace_ne_of_card_lt`,
  `not_surjOn_temporalMappingEquiv_of_card_lt`, `diffFinalPhaseSpace`, `diffInitPhaseSpace`,
  `enlargedInitPhaseSpace`, `disjoint_init_diffInitPhaseSpace`, `card_diffInitPhaseSpace_eq`,
  `card_diffInitPhaseSpace_eq_of_double`, `card_diffInitPhaseSpace_lt_of_lt_double`,
  `card_enlargedInitPhaseSpace_eq`, `enlargedPhaseSpaceEquiv`, `enlargedInitSumEquiv`,
  `enlargedSumToFinalEquiv`.
- Section VIII (`\label{Sec-Conclusion}`, lines 2820–2868): `oddNatEquiv`, `posEvenNatEquiv`,
  `oddPosEvenSumEquiv`, `odd_even_prefix_density_half`, `tendsto_odd_even_prefix_density`.
- Subsection VII.B (`\label{Sec-ClassicalExpansion}`, lines 2436–2746) and Section VIII (lines
  2892–2931):
  `enlargedInitEnergy`, `lt_enlargedInitEnergy_inr`, `enlargedPartitionFn`,
  `enlargedPartitionFn_bounds`, `enlargedBoltzmannProb`, `enlargedBoltzmannProb_pos_and_sum_one`,
  `tendsto_enlargedPartitionFn`, `tendsto_enlargedBoltzmannProb_inr`,
  `tendsto_enlargedBoltzmannProb_inl`, `enlargedUniformFinEnergy`, `uniformShiftedMGF`,
  `tendsto_uniformShiftedMGF`, `endpointShiftedMicroWork`, `endpointShiftedMGF`,
  `tendsto_endpointShiftedMGF_of_lt`, `tendsto_endpointShiftedMoments`,
  `tendsto_endpointShiftedMGF_at_beta0`, `tendsto_endpointShiftedNonThermoWorkFn_eq_ratio`,
  `tendsto_endpointShiftedNonThermoWorkFn_eq_exp_neg_deltaFreeEnergy`,
  `errata_classical_shift_uniform_vs_endpoint_counterexample`,
  `enlarged_finiteDiff_work_identity`, `enlarged_firstLaw_deriv`,
  `tendsto_enlarged_initMacroWorkRate`, `contractionPhaseSpaceEquiv`,
  `tendsto_contraction_partition_ratio`, `cyclicTwoStagePhaseSpaceEquiv`,
  `twoStage_microWork_add`, `classicalIdealGas_freeExpansion_witness`.

## Formalization Notes

In Subsection VII.B (`\label{Energy-Infinite}`–`\label{AverageExpWork3-1}`, lines 2551–2720) and
Section VIII (lines 2892–2896) of `arXiv:2102.06122v1`, the text treats the regularization
$E(\delta\boldsymbol{\zeta}) \to E(\delta\boldsymbol{\zeta}) + e(\delta\boldsymbol{\zeta}) /
\varepsilon$ on $\Gamma_{\mathrm{diff}}$ simultaneously as a trajectory-wide uniform shift leaving
$\Delta W(\delta\boldsymbol{\zeta})$ invariant (lines 2578, 2893) and as an initial-endpoint shift
at $t = 0$ whose $e(\delta\boldsymbol{\zeta}) / \varepsilon$ contribution cancels against
$p_{\mathrm{in,eq}}$ at $\dot{\beta} = \beta_0$ while leaving $E(\delta\bar{\mathbf{z}}')$
unshifted (lines 2554, 2635–2659, 2710–2720). Under a uniform shift, $\widehat{\mathcal{W}}$ at
$\dot{\beta} = \beta_0$ omits the $\Gamma_{\mathrm{diff}}'$ Boltzmann weights and does not yield
$Z_{\mathrm{fin}} / Z_{\mathrm{in}}$; under the initial-endpoint shift at $t = 0$,
$\Delta W_\varepsilon(\delta\boldsymbol{\zeta})$ depends on $\varepsilon$, the MGF converges to
the physical $\Gamma_{\mathrm{in}}$ MGF on the open half-line $\dot{\beta} < \beta_0$ (preserving
all work moments at $\dot{\beta} = 0$) and satisfies Eqs.– at the boundary $\dot{\beta} =
\beta_0$, while diverging for
$\dot{\beta} > \beta_0$ when conditional transition weights on $\Gamma_{\mathrm{diff}}$ are
positive. See `errata_classical_shift_uniform_vs_endpoint_counterexample` and the repaired
theorems `tendsto_uniformShiftedMGF`, `tendsto_endpointShiftedMGF_of_lt`,
`tendsto_endpointShiftedMoments`, `tendsto_endpointShiftedMGF_at_beta0`, and
`tendsto_endpointShiftedNonThermoWorkFn_eq_ratio`.
-/

public section

namespace Papers.arxiv_2102_06122

noncomputable section

open scoped BigOperators
open Filter Set

/-! ### 1. Phase-space volume change obstruction and reversible pullback construction -/

section CardinalityObstruction

private lemma no_surjective_of_card_lt {ΓIn ΓFin' : Type*} [Fintype ΓIn] [Fintype ΓFin']
    (h : Fintype.card ΓIn < Fintype.card ΓFin') (f : ΓIn → ΓFin') :
    ¬ Function.Surjective f := fun hsurj ↦
  not_le_of_gt h (Fintype.card_le_of_surjective f hsurj)

private lemma no_equiv_of_card_ne {ΓIn ΓFin' : Type*} [Fintype ΓIn] [Fintype ΓFin']
    (h : Fintype.card ΓIn ≠ Fintype.card ΓFin') : IsEmpty (ΓIn ≃ ΓFin') :=
  ⟨fun e ↦ h (Fintype.card_congr e)⟩

/-- Under any injective trajectory embedding $T : \Gamma_{\mathrm{in}} \hookrightarrow
\Gamma_{\mathrm{fin}}'$ with $|\Gamma_{\mathrm{in}}| < |\Gamma_{\mathrm{fin}}'|$, the set of
unreached final microstates has exact positive cardinality
$|\Gamma_{\mathrm{fin}}'| - |\Gamma_{\mathrm{in}}| > 0$ and is nonempty. -/
theorem card_unreached_microstates_eq {ΓIn ΓFin' : Type*} [Fintype ΓIn] [Fintype ΓFin']
    [DecidableEq ΓFin'] (T : ΓIn ↪ ΓFin') (h : Fintype.card ΓIn < Fintype.card ΓFin') :
    (Finset.univ \ Finset.univ.map T).card = Fintype.card ΓFin' - Fintype.card ΓIn ∧
      0 < (Finset.univ \ Finset.univ.map T).card ∧
      (Finset.univ \ Finset.univ.map T).Nonempty := by
  have hcard : (Finset.univ \ Finset.univ.map T).card =
      Fintype.card ΓFin' - Fintype.card ΓIn := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_map, Finset.card_univ, Finset.card_univ]
  have hpos : 0 < (Finset.univ \ Finset.univ.map T).card := by omega
  exact ⟨hcard, hpos, Finset.card_pos.mp hpos⟩

/-- Forward image $\Gamma_{\mathrm{in}}' = \mathcal{T}(\Gamma_{\mathrm{in}})$ of an initial finite
phase-space region under a reversible propagator `flow`. -/
def imagePhaseSpace {Γ : Type*} (flow : Γ ≃ Γ) (ΓIn : Finset Γ) : Finset Γ :=
  ΓIn.map flow.toEmbedding

lemma imagePhaseSpace_def {Γ : Type*} (flow : Γ ≃ Γ) (ΓIn : Finset Γ) :
    imagePhaseSpace flow ΓIn = ΓIn.map flow.toEmbedding := by rfl

@[simp, grind =] lemma mem_imagePhaseSpace {Γ : Type*} (flow : Γ ≃ Γ) (ΓIn : Finset Γ) (z' : Γ) :
    z' ∈ imagePhaseSpace flow ΓIn ↔ flow.symm z' ∈ ΓIn := Finset.mem_map_equiv

@[simp, grind =] lemma card_imagePhaseSpace {Γ : Type*} (flow : Γ ≃ Γ) (ΓIn : Finset Γ) :
    (imagePhaseSpace flow ΓIn).card = ΓIn.card := Finset.card_map flow.toEmbedding

/-- Under any reversible propagator `flow : Γ ≃ Γ`, when $\Gamma_{\mathrm{in}}$ has strictly fewer
microstates than $\Gamma_{\mathrm{fin}}'$, the forward trajectory image
`imagePhaseSpace flow ΓIn` cannot equal $\Gamma_{\mathrm{fin}}'$. -/
theorem imagePhaseSpace_ne_of_card_lt {Γ : Type*} (flow : Γ ≃ Γ) {ΓIn ΓFin' : Finset Γ}
    (h : ΓIn.card < ΓFin'.card) :
    imagePhaseSpace flow ΓIn ≠ ΓFin' := by
  intro heq
  have hne : Fintype.card {z // z ∈ ΓIn} ≠ Fintype.card {z' // z' ∈ ΓFin'} := by
    simpa only [Fintype.card_coe] using h.ne
  let e : {z // z ∈ ΓIn} ≃ {z' // z' ∈ ΓFin'} :=
    { toFun := fun z ↦ ⟨flow z.1, heq ▸ (mem_imagePhaseSpace flow ΓIn (flow z.1)).mpr
        (by simpa only [flow.symm_apply_apply] using z.2)⟩
      invFun := fun z' ↦ ⟨flow.symm z'.1,
        (mem_imagePhaseSpace flow ΓIn z'.1).mp (heq.symm ▸ z'.2)⟩
      left_inv := fun z ↦ Subtype.ext (flow.symm_apply_apply z.1)
      right_inv := fun z' ↦ Subtype.ext (flow.apply_symm_apply z'.1) }
  exact (no_equiv_of_card_ne hne).false e

/-- Under any invertible temporal trajectory mapping `temporalMappingEquiv` between parameter
states $z_{\mathrm{in}}$ and $z_{\mathrm{fin}}$, when $|\Gamma_{\mathrm{in}}| <
|\Gamma_{\mathrm{fin}}'|$, trajectories starting in $\Gamma_{\mathrm{in}}$ cannot surject onto
$\Gamma_{\mathrm{fin}}'$. -/
theorem not_surjOn_temporalMappingEquiv_of_card_lt {Z Γ : Type*}
    (flow : Z → Z → Γ → Γ) (zIn zFin : Z)
    (hLeft : ∀ m, flow zFin zIn (flow zIn zFin m) = m)
    (hRight : ∀ m, flow zIn zFin (flow zFin zIn m) = m)
    {ΓIn ΓFin' : Finset Γ} (h : ΓIn.card < ΓFin'.card) :
    ¬ Set.SurjOn (temporalMappingEquiv flow zIn zFin hLeft hRight)
      (ΓIn : Set Γ) (ΓFin' : Set Γ) := by
  classical
  intro hSurj
  let T := temporalMappingEquiv flow zIn zFin hLeft hRight
  rcases Finset.card_pos.mp (Nat.zero_lt_of_lt h) with ⟨y₀, hy₀⟩
  let g : {z // z ∈ ΓIn} → {z' // z' ∈ ΓFin'} := fun z ↦
    if hz : T z.1 ∈ ΓFin' then ⟨T z.1, hz⟩ else ⟨y₀, hy₀⟩
  have hSurjG : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rcases hSurj hy with ⟨x, hx, hTx⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    dsimp only [g, T]
    simp only [hTx, hy, ↓reduceDIte]
  have hlt : Fintype.card {z // z ∈ ΓIn} < Fintype.card {z' // z' ∈ ΓFin'} := by
    simpa only [Fintype.card_coe] using h
  exact no_surjective_of_card_lt hlt g hSurjG

end CardinalityObstruction

section PhaseSpacePullback

variable {Γ : Type*} [DecidableEq Γ]

/-- Unreached final phase-space complement $\Gamma_{\mathrm{diff}}' = \Gamma_{\mathrm{fin}}'
\setminus \mathcal{T}(\Gamma_{\mathrm{in}})$. -/
def diffFinalPhaseSpace (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) : Finset Γ :=
  ΓFin' \ imagePhaseSpace flow ΓIn

lemma diffFinalPhaseSpace_def (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) :
    diffFinalPhaseSpace flow ΓIn ΓFin' = ΓFin' \ imagePhaseSpace flow ΓIn := by rfl

@[simp, grind =] lemma mem_diffFinalPhaseSpace (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) (ζ' : Γ) :
    ζ' ∈ diffFinalPhaseSpace flow ΓIn ΓFin' ↔ ζ' ∈ ΓFin' ∧ flow.symm ζ' ∉ ΓIn := by
  rw [diffFinalPhaseSpace_def, Finset.mem_sdiff, mem_imagePhaseSpace]

/-- Pullback missing-microstate set $\Gamma_{\mathrm{diff}}(V_{\mathrm{in}} \mid V_{\mathrm{fin}})
= \mathcal{T}^{-1}(\Gamma_{\mathrm{fin}}' \setminus \mathcal{T}(\Gamma_{\mathrm{in}}))$ obtained
by following the inverse propagator from unreached final microstates. -/
def diffInitPhaseSpace (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) : Finset Γ :=
  (diffFinalPhaseSpace flow ΓIn ΓFin').map flow.symm.toEmbedding

lemma diffInitPhaseSpace_def (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) :
    diffInitPhaseSpace flow ΓIn ΓFin' =
      (diffFinalPhaseSpace flow ΓIn ΓFin').map flow.symm.toEmbedding := by rfl

@[simp, grind =] lemma mem_diffInitPhaseSpace (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) (ζ : Γ) :
    ζ ∈ diffInitPhaseSpace flow ΓIn ΓFin' ↔ flow ζ ∈ ΓFin' ∧ ζ ∉ ΓIn := by
  rw [diffInitPhaseSpace_def, Finset.mem_map_equiv, Equiv.symm_symm, mem_diffFinalPhaseSpace,
    flow.symm_apply_apply]

/-- Enlarged initial phase space $\Gamma_{\mathrm{fin}} = \Gamma_{\mathrm{in}} \cup
\Gamma_{\mathrm{diff}}(V_{\mathrm{in}} \mid V_{\mathrm{fin}})$. -/
def enlargedInitPhaseSpace (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) : Finset Γ :=
  ΓIn ∪ diffInitPhaseSpace flow ΓIn ΓFin'

lemma enlargedInitPhaseSpace_def (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) :
    enlargedInitPhaseSpace flow ΓIn ΓFin' = ΓIn ∪ diffInitPhaseSpace flow ΓIn ΓFin' := by rfl

@[simp, grind =] lemma mem_enlargedInitPhaseSpace (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) (z : Γ) :
    z ∈ enlargedInitPhaseSpace flow ΓIn ΓFin' ↔ z ∈ ΓIn ∨ (flow z ∈ ΓFin' ∧ z ∉ ΓIn) := by
  rw [enlargedInitPhaseSpace_def, Finset.mem_union, mem_diffInitPhaseSpace]

/-- When $\mathcal{T}(\Gamma_{\mathrm{in}}) \subseteq \Gamma_{\mathrm{fin}}'$, membership in
`enlargedInitPhaseSpace flow ΓIn ΓFin'` is equivalent to `flow z ∈ ΓFin'`. -/
theorem mem_enlargedInitPhaseSpace_of_subset {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin') (z : Γ) :
    z ∈ enlargedInitPhaseSpace flow ΓIn ΓFin' ↔ flow z ∈ ΓFin' := by
  rw [mem_enlargedInitPhaseSpace]
  by_cases hz : z ∈ ΓIn
  · exact iff_of_true (Or.inl hz)
      (hSub (by rw [mem_imagePhaseSpace, flow.symm_apply_apply]; exact hz))
  · simp [hz]

/-- The initial phase space $\Gamma_{\mathrm{in}}$ and the pullback missing-microstate region
`diffInitPhaseSpace flow ΓIn ΓFin'` are disjoint. -/
theorem disjoint_init_diffInitPhaseSpace (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) :
    Disjoint ΓIn (diffInitPhaseSpace flow ΓIn ΓFin') :=
  Finset.disjoint_left.mpr fun z hz hdiff ↦
    (mem_diffInitPhaseSpace flow ΓIn ΓFin' z).mp hdiff |>.2 hz

/-- When $\mathcal{T}(\Gamma_{\mathrm{in}}) \subseteq \Gamma_{\mathrm{fin}}'$, the pullback set
`diffInitPhaseSpace flow ΓIn ΓFin'` has exact cardinality
$|\Gamma_{\mathrm{fin}}'| - |\Gamma_{\mathrm{in}}|$. -/
theorem card_diffInitPhaseSpace_eq {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin') :
    (diffInitPhaseSpace flow ΓIn ΓFin').card = ΓFin'.card - ΓIn.card := by
  rw [diffInitPhaseSpace_def, Finset.card_map, diffFinalPhaseSpace_def, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hSub, card_imagePhaseSpace]

/-- Under volume doubling ($|\Gamma_{\mathrm{fin}}'| = 2 |\Gamma_{\mathrm{in}}|$), the pullback
set `diffInitPhaseSpace flow ΓIn ΓFin'` contains exactly $|\Gamma_{\mathrm{in}}|$ microstates. -/
theorem card_diffInitPhaseSpace_eq_of_double {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin') (hDouble : ΓFin'.card = 2 * ΓIn.card) :
    (diffInitPhaseSpace flow ΓIn ΓFin').card = ΓIn.card := by
  rw [card_diffInitPhaseSpace_eq hSub, hDouble]; omega

/-- For intermediate expansion ($|\Gamma_{\mathrm{fin}}'| < 2 |\Gamma_{\mathrm{in}}|$), the
pullback set `diffInitPhaseSpace flow ΓIn ΓFin'` has strictly fewer than $|\Gamma_{\mathrm{in}}|$
microstates. -/
theorem card_diffInitPhaseSpace_lt_of_lt_double {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin') (hLt : ΓFin'.card < 2 * ΓIn.card) :
    (diffInitPhaseSpace flow ΓIn ΓFin').card < ΓIn.card := by
  rw [card_diffInitPhaseSpace_eq hSub]; omega

/-- When $\mathcal{T}(\Gamma_{\mathrm{in}}) \subseteq \Gamma_{\mathrm{fin}}'$, the enlarged
initial phase space `enlargedInitPhaseSpace flow ΓIn ΓFin'` has the same cardinality as
$\Gamma_{\mathrm{fin}}'$. -/
theorem card_enlargedInitPhaseSpace_eq {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin') :
    (enlargedInitPhaseSpace flow ΓIn ΓFin').card = ΓFin'.card := by
  have hle : ΓIn.card ≤ ΓFin'.card :=
    card_imagePhaseSpace flow ΓIn ▸ Finset.card_le_card hSub
  rw [enlargedInitPhaseSpace_def,
    Finset.card_union_of_disjoint (disjoint_init_diffInitPhaseSpace flow ΓIn ΓFin'),
    card_diffInitPhaseSpace_eq hSub]
  omega

/-- Exact one-to-one trajectory bijection between `enlargedInitPhaseSpace flow ΓIn ΓFin'` and
`ΓFin'` induced by `flow` when $\mathcal{T}(\Gamma_{\mathrm{in}}) \subseteq
\Gamma_{\mathrm{fin}}'$. -/
def enlargedPhaseSpaceEquiv {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin') :
    {z // z ∈ enlargedInitPhaseSpace flow ΓIn ΓFin'} ≃ {z' // z' ∈ ΓFin'} where
  toFun z := ⟨flow z.1, (mem_enlargedInitPhaseSpace_of_subset hSub z.1).mp z.2⟩
  invFun z' := ⟨flow.symm z'.1, by
    rw [mem_enlargedInitPhaseSpace_of_subset hSub, flow.apply_symm_apply]; exact z'.2⟩
  left_inv z := Subtype.ext (flow.symm_apply_apply z.1)
  right_inv z' := Subtype.ext (flow.apply_symm_apply z'.1)

@[simp, grind =] lemma enlargedPhaseSpaceEquiv_apply {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin')
    (z : {z // z ∈ enlargedInitPhaseSpace flow ΓIn ΓFin'}) :
    (enlargedPhaseSpaceEquiv hSub z : Γ) = flow z.1 := by rfl

@[simp, grind =] lemma enlargedPhaseSpaceEquiv_symm_apply {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin') (z' : {z' // z' ∈ ΓFin'}) :
    ((enlargedPhaseSpaceEquiv hSub).symm z' : Γ) = flow.symm z'.1 := by rfl

/-- Canonical disjoint-sum equivalence identifying `{z // z ∈ ΓIn} ⊕ {ζ // ζ ∈
diffInitPhaseSpace flow ΓIn ΓFin'}` with `{z // z ∈ enlargedInitPhaseSpace flow ΓIn ΓFin'}`. -/
def enlargedInitSumEquiv (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ) :
    {z // z ∈ ΓIn} ⊕ {ζ // ζ ∈ diffInitPhaseSpace flow ΓIn ΓFin'} ≃
      {z // z ∈ enlargedInitPhaseSpace flow ΓIn ΓFin'} where
  toFun
    | Sum.inl z => ⟨z.1, Finset.mem_union_left _ z.2⟩
    | Sum.inr ζ => ⟨ζ.1, Finset.mem_union_right _ ζ.2⟩
  invFun z :=
    if hz : z.1 ∈ ΓIn then Sum.inl ⟨z.1, hz⟩
    else Sum.inr ⟨z.1, (Finset.mem_union.mp z.2).resolve_left hz⟩
  left_inv
    | Sum.inl z => by simp [z.2]
    | Sum.inr ζ => by simp [(mem_diffInitPhaseSpace flow ΓIn ΓFin' ζ.1).mp ζ.2 |>.2]
  right_inv z := by by_cases hz : z.1 ∈ ΓIn <;> simp [hz]

@[simp, grind =] lemma enlargedInitSumEquiv_inl_apply (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ)
    (z : {z // z ∈ ΓIn}) : (enlargedInitSumEquiv flow ΓIn ΓFin' (Sum.inl z) : Γ) = z.1 := by rfl

@[simp, grind =] lemma enlargedInitSumEquiv_inr_apply (flow : Γ ≃ Γ) (ΓIn ΓFin' : Finset Γ)
    (ζ : {ζ // ζ ∈ diffInitPhaseSpace flow ΓIn ΓFin'}) :
    (enlargedInitSumEquiv flow ΓIn ΓFin' (Sum.inr ζ) : Γ) = ζ.1 := by rfl

/-- Composite trajectory bijection from `{z // z ∈ ΓIn} ⊕ {ζ // ζ ∈ diffInitPhaseSpace flow ΓIn
ΓFin'}` onto `{z' // z' ∈ ΓFin'}`. -/
def enlargedSumToFinalEquiv {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin') :
    {z // z ∈ ΓIn} ⊕ {ζ // ζ ∈ diffInitPhaseSpace flow ΓIn ΓFin'} ≃ {z' // z' ∈ ΓFin'} :=
  (enlargedInitSumEquiv flow ΓIn ΓFin').trans (enlargedPhaseSpaceEquiv hSub)

@[simp, grind =] lemma enlargedSumToFinalEquiv_inl_apply {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin') (z : {z // z ∈ ΓIn}) :
    (enlargedSumToFinalEquiv hSub (Sum.inl z) : Γ) = flow z.1 := by rfl

@[simp, grind =] lemma enlargedSumToFinalEquiv_inr_apply {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow ΓIn ⊆ ΓFin')
    (ζ : {ζ // ζ ∈ diffInitPhaseSpace flow ΓIn ΓFin'}) :
    (enlargedSumToFinalEquiv hSub (Sum.inr ζ) : Γ) = flow ζ.1 := by rfl

end PhaseSpacePullback

/-! ### 2. Denumerable quantum bijections versus classical finite prefix densities -/

section OddEvenIllustration

/-- Bijection between the odd natural numbers $\mathbb{N}_{\mathrm{o}} = \{1, 3, 5, \dots\}$ and
$\mathbb{N}$, illustrating equal infinite cardinality in the denumerable setting. -/
def oddNatEquiv : {n : ℕ // Odd n} ≃ ℕ where
  toFun n := (n.1 - 1) / 2
  invFun k := ⟨2 * k + 1, ⟨k, rfl⟩⟩
  left_inv := fun ⟨_, _, rfl⟩ ↦ by apply Subtype.ext; dsimp only; omega
  right_inv k := by dsimp only; omega

@[simp, grind =] lemma oddNatEquiv_apply (n : {n : ℕ // Odd n}) :
    oddNatEquiv n = (n.1 - 1) / 2 := by rfl

@[simp, grind =] lemma oddNatEquiv_symm_apply (k : ℕ) :
    (oddNatEquiv.symm k : ℕ) = 2 * k + 1 := by rfl

/-- Bijection between the positive even natural numbers $\mathbb{N}_{\mathrm{e}} =
\{2, 4, 6, \dots\}$ and $\mathbb{N}$. -/
def posEvenNatEquiv : {n : ℕ // Even n ∧ 0 < n} ≃ ℕ where
  toFun n := n.1 / 2 - 1
  invFun k := ⟨2 * (k + 1), ⟨k + 1, by ring⟩, by omega⟩
  left_inv := fun ⟨_, ⟨_, rfl⟩, _⟩ ↦ by apply Subtype.ext; dsimp only; omega
  right_inv k := by dsimp only; omega

@[simp, grind =] lemma posEvenNatEquiv_apply (n : {n : ℕ // Even n ∧ 0 < n}) :
    posEvenNatEquiv n = n.1 / 2 - 1 := by rfl

@[simp, grind =] lemma posEvenNatEquiv_symm_apply (k : ℕ) :
    (posEvenNatEquiv.symm k : ℕ) = 2 * (k + 1) := by rfl

/-- Disjoint sum decomposition partitioning the positive natural numbers $\{1, 2, 3, \dots\}$ into
odd natural numbers and positive even natural numbers. -/
def oddPosEvenSumEquiv : {n : ℕ // Odd n} ⊕ {n : ℕ // Even n ∧ 0 < n} ≃ {n : ℕ // 0 < n} where
  toFun
    | Sum.inl n => ⟨n.1, by rcases n.2 with ⟨k, h⟩; omega⟩
    | Sum.inr n => ⟨n.1, n.2.2⟩
  invFun n :=
    if h : Odd n.1 then Sum.inl ⟨n.1, h⟩ else Sum.inr ⟨n.1, Nat.not_odd_iff_even.mp h, n.2⟩
  left_inv
    | Sum.inl n => by simp [n.2]
    | Sum.inr n => by simp [Nat.not_odd_iff_even.mpr n.2.1]
  right_inv n := by by_cases h : Odd n.1 <;> simp [h]

private lemma Icc_one_two_mul_succ (M : ℕ) :
    Finset.Icc 1 (2 * (M + 1)) =
      insert (2 * M + 2) (insert (2 * M + 1) (Finset.Icc 1 (2 * M))) := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma card_Icc_filter_odd (M : ℕ) :
    ((Finset.Icc 1 (2 * M)).filter Odd).card = M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Icc_one_two_mul_succ, Finset.filter_insert]
    have hnot_odd : ¬ Odd (2 * m + 2) := Nat.not_odd_iff_even.mpr ⟨m + 1, by ring⟩
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hnmem : 2 * m + 1 ∉ (Finset.Icc 1 (2 * m)).filter Odd := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    simp only [hnot_odd, ↓reduceIte, Finset.filter_insert, hodd,
      Finset.card_insert_of_notMem hnmem, ih]

private lemma card_Icc_filter_even (M : ℕ) :
    ((Finset.Icc 1 (2 * M)).filter Even).card = M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Icc_one_two_mul_succ, Finset.filter_insert]
    have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    have hnot_even : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    have hnmem : 2 * m + 2 ∉ (Finset.Icc 1 (2 * m)).filter Even := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    simp only [heven, ↓reduceIte, Finset.filter_insert, hnot_even,
      Finset.card_insert_of_notMem hnmem, ih]

/-- For every $M \ge 1$, both the odd and even subsets of $\{1, \dots, 2 M\}$ occupy exact
counting fraction $1 / 2$. -/
theorem odd_even_prefix_density_half {M : ℕ} (hM : 1 ≤ M) :
    (((Finset.Icc 1 (2 * M)).filter Odd).card : ℝ) / ((Finset.Icc 1 (2 * M)).card : ℝ) =
        1 / 2 ∧
      (((Finset.Icc 1 (2 * M)).filter Even).card : ℝ) / ((Finset.Icc 1 (2 * M)).card : ℝ) =
        1 / 2 := by
  have hcard : (Finset.Icc 1 (2 * M)).card = 2 * M := by rw [Nat.card_Icc]; omega
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [card_Icc_filter_odd, card_Icc_filter_even, hcard, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> field_simp

/-- As $M \to \infty$, the finite-prefix counting densities of odd and even integers in
$\{1, \dots, 2 M\}$ both converge to $1 / 2$. -/
theorem tendsto_odd_even_prefix_density :
    Tendsto (fun M : ℕ ↦
        (((Finset.Icc 1 (2 * M)).filter Odd).card : ℝ) / ((Finset.Icc 1 (2 * M)).card : ℝ))
      atTop (nhds (1 / 2)) ∧
      Tendsto (fun M : ℕ ↦
        (((Finset.Icc 1 (2 * M)).filter Even).card : ℝ) / ((Finset.Icc 1 (2 * M)).card : ℝ))
      atTop (nhds (1 / 2)) := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact (odd_even_prefix_density_half hM).1.symm
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact (odd_even_prefix_density_half hM).2.symm

end OddEvenIllustration

/-! ### 3. The $\varepsilon \to 0^+$ energy-shift regularization trick and MGF analysis -/

section EnergyShiftDefs

/-- Regularized initial microenergy on $\Gamma_{\mathrm{in}} \oplus \Gamma_{\mathrm{diff}}$,
retaining $E_{\mathrm{in}}(z)$ on $\Gamma_{\mathrm{in}}$ and shifting $E_{\mathrm{diff}}(\zeta)$
by $+ e_{\mathrm{shift}}(\zeta) / \varepsilon$ on $\Gamma_{\mathrm{diff}}$. -/
def enlargedInitEnergy {ΓIn ΓDiff : Type*} (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ) (ε : ℝ) :
    ΓIn ⊕ ΓDiff → ℝ
  | Sum.inl z => EIn z
  | Sum.inr ζ => EDiff ζ + eShift ζ / ε

lemma enlargedInitEnergy_def {ΓIn ΓDiff : Type*} (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ)
    (ε : ℝ) :
    enlargedInitEnergy EIn EDiff eShift ε = Sum.elim EIn (fun ζ ↦ EDiff ζ + eShift ζ / ε) := by
  ext (_ | _) <;> rfl

@[simp, grind =] lemma enlargedInitEnergy_inl {ΓIn ΓDiff : Type*} (EIn : ΓIn → ℝ)
    (EDiff eShift : ΓDiff → ℝ) (ε : ℝ) (z : ΓIn) :
    enlargedInitEnergy EIn EDiff eShift ε (Sum.inl z) = EIn z := by rfl

@[simp, grind =] lemma enlargedInitEnergy_inr {ΓIn ΓDiff : Type*} (EIn : ΓIn → ℝ)
    (EDiff eShift : ΓDiff → ℝ) (ε : ℝ) (ζ : ΓDiff) :
    enlargedInitEnergy EIn EDiff eShift ε (Sum.inr ζ) = EDiff ζ + eShift ζ / ε := by rfl

/-- For $\varepsilon > 0$ and a positive energy-shift profile $e_{\mathrm{shift}}(\zeta) > 0$, the
regularized initial microenergy on $\Gamma_{\mathrm{diff}}$ strictly exceeds the unshifted energy
$E_{\mathrm{diff}}(\zeta)$. -/
theorem lt_enlargedInitEnergy_inr {ΓIn ΓDiff : Type*} (EIn : ΓIn → ℝ) (EDiff : ΓDiff → ℝ)
    {eShift : ΓDiff → ℝ} {ζ : ΓDiff} (he : 0 < eShift ζ) {ε : ℝ} (hε : 0 < ε) :
    EDiff ζ < enlargedInitEnergy EIn EDiff eShift ε (Sum.inr ζ) := by
  rw [enlargedInitEnergy_inr]
  linarith [div_pos he hε]

/-- Final microenergy under a trajectory-wide uniform energy shift on $\Gamma_{\mathrm{diff}}$,
shifting both initial and final energies on $\Gamma_{\mathrm{diff}}$ by
$+ e_{\mathrm{shift}}(\zeta) / \varepsilon$. -/
def enlargedUniformFinEnergy {ΓIn ΓDiff : Type*} (EFinIn : ΓIn → ℝ)
    (EFinDiff eShift : ΓDiff → ℝ) (ε : ℝ) : ΓIn ⊕ ΓDiff → ℝ
  | Sum.inl z => EFinIn z
  | Sum.inr ζ => EFinDiff ζ + eShift ζ / ε

lemma enlargedUniformFinEnergy_def {ΓIn ΓDiff : Type*} (EFinIn : ΓIn → ℝ)
    (EFinDiff eShift : ΓDiff → ℝ) (ε : ℝ) :
    enlargedUniformFinEnergy EFinIn EFinDiff eShift ε =
      Sum.elim EFinIn (fun ζ ↦ EFinDiff ζ + eShift ζ / ε) := by
  ext (_ | _) <;> rfl

@[simp, grind =] lemma enlargedUniformFinEnergy_inl {ΓIn ΓDiff : Type*} (EFinIn : ΓIn → ℝ)
    (EFinDiff eShift : ΓDiff → ℝ) (ε : ℝ) (z : ΓIn) :
    enlargedUniformFinEnergy EFinIn EFinDiff eShift ε (Sum.inl z) = EFinIn z := by rfl

@[simp, grind =] lemma enlargedUniformFinEnergy_inr {ΓIn ΓDiff : Type*} (EFinIn : ΓIn → ℝ)
    (EFinDiff eShift : ΓDiff → ℝ) (ε : ℝ) (ζ : ΓDiff) :
    enlargedUniformFinEnergy EFinIn EFinDiff eShift ε (Sum.inr ζ) =
      EFinDiff ζ + eShift ζ / ε := by rfl

private lemma enlargedUniformMicroWork_eq {ΓIn ΓDiff : Type*} (EIn EFinIn : ΓIn → ℝ)
    (EDiff EFinDiff eShift : ΓDiff → ℝ) (ε : ℝ) (x : ΓIn ⊕ ΓDiff) :
    enlargedInitEnergy EIn EDiff eShift ε x -
        enlargedUniformFinEnergy EFinIn EFinDiff eShift ε x =
      Sum.elim (fun z ↦ EIn z - EFinIn z) (fun ζ ↦ EDiff ζ - EFinDiff ζ) x := by
  rcases x with z | ζ
  · rfl
  · simp only [enlargedInitEnergy_inr, enlargedUniformFinEnergy_inr, Sum.elim_inr]; ring

/-- Trajectory microwork $\Delta W_\varepsilon(x) = E_{\mathrm{in},\varepsilon}(x) -
E_{\mathrm{fin}}(x)$ under the initial-endpoint energy shift at $t = 0$, where $E_{\mathrm{fin}}$
at $t = \tau_{\mathrm{eq}}$ is unshifted. -/
def endpointShiftedMicroWork {ΓIn ΓDiff : Type*} (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ)
    (EFin : ΓIn ⊕ ΓDiff → ℝ) (ε : ℝ) (x : ΓIn ⊕ ΓDiff) : ℝ :=
  enlargedInitEnergy EIn EDiff eShift ε x - EFin x

lemma endpointShiftedMicroWork_def {ΓIn ΓDiff : Type*} (EIn : ΓIn → ℝ)
    (EDiff eShift : ΓDiff → ℝ) (EFin : ΓIn ⊕ ΓDiff → ℝ) (ε : ℝ) (x : ΓIn ⊕ ΓDiff) :
    endpointShiftedMicroWork EIn EDiff eShift EFin ε x =
      enlargedInitEnergy EIn EDiff eShift ε x - EFin x := by rfl

@[simp, grind =] lemma endpointShiftedMicroWork_inl {ΓIn ΓDiff : Type*} (EIn : ΓIn → ℝ)
    (EDiff eShift : ΓDiff → ℝ) (EFin : ΓIn ⊕ ΓDiff → ℝ) (ε : ℝ) (z : ΓIn) :
    endpointShiftedMicroWork EIn EDiff eShift EFin ε (Sum.inl z) =
      EIn z - EFin (Sum.inl z) := by rfl

@[simp, grind =] lemma endpointShiftedMicroWork_inr {ΓIn ΓDiff : Type*} (EIn : ΓIn → ℝ)
    (EDiff eShift : ΓDiff → ℝ) (EFin : ΓIn ⊕ ΓDiff → ℝ) (ε : ℝ) (ζ : ΓDiff) :
    endpointShiftedMicroWork EIn EDiff eShift EFin ε (Sum.inr ζ) =
      EDiff ζ + eShift ζ / ε - EFin (Sum.inr ζ) := by rfl

end EnergyShiftDefs

section EnergyShiftRegularization

variable {ΓIn ΓDiff : Type*} [Fintype ΓIn] [Fintype ΓDiff]

/-- Regularized initial partition function $Z_{\mathrm{in}}(\beta_0, \varepsilon) =
Z(\beta_0, E_{\mathrm{in},\varepsilon})$ on $\Gamma_{\mathrm{in}} \oplus \Gamma_{\mathrm{diff}}$. -/
def enlargedPartitionFn (β₀ : ℝ) (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ) (ε : ℝ) : ℝ :=
  partitionFn β₀ (enlargedInitEnergy EIn EDiff eShift ε)

lemma enlargedPartitionFn_def (β₀ : ℝ) (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ) (ε : ℝ) :
    enlargedPartitionFn β₀ EIn EDiff eShift ε =
      partitionFn β₀ (enlargedInitEnergy EIn EDiff eShift ε) := by rfl

private lemma enlargedPartitionFn_eq_sum (β₀ : ℝ) (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ)
    (ε : ℝ) :
    enlargedPartitionFn β₀ EIn EDiff eShift ε =
      ∑ x : ΓIn ⊕ ΓDiff, Real.exp (-β₀ * enlargedInitEnergy EIn EDiff eShift ε x) := by
  rw [enlargedPartitionFn_def, partitionFn_def]

/-- Regularized initial Boltzmann distribution on $\Gamma_{\mathrm{in}} \oplus
\Gamma_{\mathrm{diff}}$. -/
def enlargedBoltzmannProb (β₀ : ℝ) (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ) (ε : ℝ)
    (x : ΓIn ⊕ ΓDiff) : ℝ :=
  boltzmannProb β₀ (enlargedInitEnergy EIn EDiff eShift ε) x

lemma enlargedBoltzmannProb_def (β₀ : ℝ) (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ) (ε : ℝ)
    (x : ΓIn ⊕ ΓDiff) :
    enlargedBoltzmannProb β₀ EIn EDiff eShift ε x =
      boltzmannProb β₀ (enlargedInitEnergy EIn EDiff eShift ε) x := by rfl

private lemma enlargedBoltzmannProb_eq_div (β₀ : ℝ) (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ)
    (ε : ℝ) (x : ΓIn ⊕ ΓDiff) :
    enlargedBoltzmannProb β₀ EIn EDiff eShift ε x =
      Real.exp (-β₀ * enlargedInitEnergy EIn EDiff eShift ε x) /
        enlargedPartitionFn β₀ EIn EDiff eShift ε := by
  rw [enlargedBoltzmannProb_def, boltzmannProb_def, enlargedPartitionFn_def]

/-- Enlarged work moment generating function under a trajectory-wide uniform shift on
$\Gamma_{\mathrm{diff}}$. -/
def uniformShiftedMGF (β₀ : ℝ) (EIn EFinIn cIn : ΓIn → ℝ)
    (EDiff EFinDiff eShift cDiff : ΓDiff → ℝ) (βdot ε : ℝ) : ℝ :=
  workMGF (fun x ↦ enlargedBoltzmannProb β₀ EIn EDiff eShift ε x * Sum.elim cIn cDiff x)
    (fun x ↦ enlargedInitEnergy EIn EDiff eShift ε x -
      enlargedUniformFinEnergy EFinIn EFinDiff eShift ε x) βdot

lemma uniformShiftedMGF_def (β₀ : ℝ) (EIn EFinIn cIn : ΓIn → ℝ)
    (EDiff EFinDiff eShift cDiff : ΓDiff → ℝ) (βdot ε : ℝ) :
    uniformShiftedMGF β₀ EIn EFinIn cIn EDiff EFinDiff eShift cDiff βdot ε =
      workMGF (fun x ↦ enlargedBoltzmannProb β₀ EIn EDiff eShift ε x * Sum.elim cIn cDiff x)
        (fun x ↦ enlargedInitEnergy EIn EDiff eShift ε x -
          enlargedUniformFinEnergy EFinIn EFinDiff eShift ε x) βdot := by rfl

/-- Enlarged work moment generating function $\mathcal{W}_\varepsilon(\dot{\beta})$ under the
initial-endpoint energy shift on $\Gamma_{\mathrm{diff}}$. -/
def endpointShiftedMGF (β₀ : ℝ) (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ)
    (EFin condProb : ΓIn ⊕ ΓDiff → ℝ) (βdot ε : ℝ) : ℝ :=
  workMGF (fun x ↦ enlargedBoltzmannProb β₀ EIn EDiff eShift ε x * condProb x)
    (endpointShiftedMicroWork EIn EDiff eShift EFin ε) βdot

lemma endpointShiftedMGF_def (β₀ : ℝ) (EIn : ΓIn → ℝ) (EDiff eShift : ΓDiff → ℝ)
    (EFin condProb : ΓIn ⊕ ΓDiff → ℝ) (βdot ε : ℝ) :
    endpointShiftedMGF β₀ EIn EDiff eShift EFin condProb βdot ε =
      workMGF (fun x ↦ enlargedBoltzmannProb β₀ EIn EDiff eShift ε x * condProb x)
        (endpointShiftedMicroWork EIn EDiff eShift EFin ε) βdot := by rfl

private lemma tendsto_sum_finset {ι : Type*} {s : Finset ι} {l : Filter ℝ}
    {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun ε ↦ ∑ i ∈ s, f i ε) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j t hjt ih =>
    simp only [Finset.sum_insert hjt]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_sum_of_inr_zero {α β : Type*} [Fintype α] [Fintype β] {l : Filter ℝ}
    {f : ℝ → α ⊕ β → ℝ} {g : α → ℝ}
    (hIn : ∀ z : α, Tendsto (fun ε ↦ f ε (Sum.inl z)) l (nhds (g z)))
    (hDiff : ∀ ζ : β, Tendsto (fun ε ↦ f ε (Sum.inr ζ)) l (nhds 0)) :
    Tendsto (fun ε ↦ ∑ x : α ⊕ β, f ε x) l (nhds (∑ z : α, g z)) := by
  have h1 := tendsto_sum_finset (s := Finset.univ) fun z _ ↦ hIn z
  have h2 := tendsto_sum_finset (s := Finset.univ) (a := fun _ : β ↦ (0 : ℝ)) fun ζ _ ↦ hDiff ζ
  rw [Finset.sum_const_zero] at h2
  have htot := h1.add h2
  rw [add_zero] at htot
  exact htot.congr fun ε ↦ (Fintype.sum_sum_type (f ε)).symm

private lemma tendsto_pos_div_nhdsWithin_zero_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c / ε) (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hM_pos)] with ε hball hε_pos
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hball
  have hmul : ε * M < c := (lt_div_iff₀ hM_pos).mp hball
  exact le_trans (le_max_left B 1) ((lt_div_iff₀ hε_pos).mpr (by linarith)).le

private lemma tendsto_pow_linear_mul_exp_neg_atTop (n : ℕ) (c d : ℝ) :
    Tendsto (fun x : ℝ ↦ (c + d * x) ^ n * Real.exp (-x)) atTop (nhds 0) := by
  have hmaj : Tendsto (fun x : ℝ ↦ (|c| + |d|) ^ n * (x ^ n * Real.exp (-x))) atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul ((|c| + |d|) ^ n)
    rwa [mul_zero] at h0
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have habs : |c + d * x| ≤ (|c| + |d|) * x :=
    calc |c + d * x|
      _ ≤ |c| + |d * x| := abs_add_le c (d * x)
      _ = |c| * 1 + |d| * x := by rw [mul_one, abs_mul, abs_of_nonneg hx0]
      _ ≤ |c| * x + |d| * x := by gcongr
      _ = (|c| + |d|) * x := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos (-x))]
  calc |c + d * x| ^ n * Real.exp (-x)
    _ ≤ ((|c| + |d|) * x) ^ n * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs n) (Real.exp_pos _).le
    _ = (|c| + |d|) ^ n * (x ^ n * Real.exp (-x)) := by rw [mul_pow, mul_assoc]

private lemma tendsto_pow_shift_mul_exp_nhdsWithin_zero (n : ℕ) {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Tendsto (fun ε : ℝ ↦ (c + b / ε) ^ n * Real.exp (-(a / ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  ((tendsto_pow_linear_mul_exp_neg_atTop n c (b / a)).comp
    (tendsto_pos_div_nhdsWithin_zero_atTop ha)).congr fun ε ↦ by
      dsimp only [Function.comp_apply]; rw [div_mul_div_cancel₀ ha.ne']

private lemma tendsto_exp_neg_div_nhdsWithin_zero {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ Real.exp (b - a / ε)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h0 := (tendsto_pow_shift_mul_exp_nhdsWithin_zero 0 ha 0 0).const_mul (Real.exp b)
  rw [mul_zero] at h0
  refine h0.congr fun ε ↦ ?_
  rw [pow_zero, one_mul, ← Real.exp_add, ← sub_eq_add_neg]

private lemma enlargedPartitionFn_le_sum_elim {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ)
    (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ) {ε : ℝ} (hε : 0 < ε) :
    enlargedPartitionFn β₀ EIn EDiff eShift ε ≤ partitionFn β₀ (Sum.elim EIn EDiff) := by
  rw [enlargedPartitionFn_eq_sum, partitionFn_def]
  refine Finset.sum_le_sum fun x _ ↦ Real.exp_le_exp.mpr ?_
  rcases x with z | ζ
  · simp
  · simp only [enlargedInitEnergy_inr, Sum.elim_inr]
    have hshift : 0 < β₀ * (eShift ζ / ε) := mul_pos hβ₀ (div_pos (he ζ) hε)
    linarith

/-- As $\varepsilon \to 0^+$, the regularized partition function `enlargedPartitionFn` converges
to the physical initial partition function `partitionFn β₀ EIn`. -/
theorem tendsto_enlargedPartitionFn {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ) (EDiff : ΓDiff → ℝ)
    {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ) :
    Tendsto (enlargedPartitionFn β₀ EIn EDiff eShift) (nhdsWithin 0 (Ioi 0))
      (nhds (partitionFn β₀ EIn)) := by
  rw [partitionFn_def]
  refine (tendsto_sum_sum_of_inr_zero (fun _ ↦ tendsto_const_nhds) fun ζ ↦ ?_).congr
    fun ε ↦ (enlargedPartitionFn_eq_sum β₀ EIn EDiff eShift ε).symm
  refine (tendsto_exp_neg_div_nhdsWithin_zero
    (b := -β₀ * EDiff ζ) (mul_pos hβ₀ (he ζ))).congr fun ε ↦ ?_
  rw [enlargedInitEnergy_inr]; congr 1; ring

section NonemptyInit

variable [Nonempty ΓIn]

/-- For $\beta_0 > 0$, positive shift profile $e_{\mathrm{shift}} > 0$, and $\varepsilon > 0$ on a
nonempty initial phase space $\Gamma_{\mathrm{in}}$, `enlargedPartitionFn` is strictly positive and
sandwiched between `partitionFn β₀ EIn` and `partitionFn β₀ (Sum.elim EIn EDiff)`. -/
theorem enlargedPartitionFn_bounds {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ) (EDiff : ΓDiff → ℝ)
    {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ) {ε : ℝ} (hε : 0 < ε) :
    0 < enlargedPartitionFn β₀ EIn EDiff eShift ε ∧
      partitionFn β₀ EIn ≤ enlargedPartitionFn β₀ EIn EDiff eShift ε ∧
      enlargedPartitionFn β₀ EIn EDiff eShift ε ≤ partitionFn β₀ (Sum.elim EIn EDiff) := by
  have hle : partitionFn β₀ EIn ≤ enlargedPartitionFn β₀ EIn EDiff eShift ε := by
    rw [enlargedPartitionFn_eq_sum, Fintype.sum_sum_type, partitionFn_def]
    simp only [enlargedInitEnergy_inl, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  exact ⟨lt_of_lt_of_le (partitionFn_pos β₀ EIn) hle, hle,
    enlargedPartitionFn_le_sum_elim hβ₀ EIn EDiff he hε⟩

/-- For $\beta_0 > 0$, positive shift profile $e_{\mathrm{shift}} > 0$, and $\varepsilon > 0$ on a
nonempty initial phase space $\Gamma_{\mathrm{in}}$, `enlargedBoltzmannProb` is strictly positive,
sums to $1$, and dominates the unshifted enlarged Boltzmann weight on $\Gamma_{\mathrm{in}}$. -/
theorem enlargedBoltzmannProb_pos_and_sum_one {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ)
    (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ) {ε : ℝ} (hε : 0 < ε) :
    (∀ x : ΓIn ⊕ ΓDiff, 0 < enlargedBoltzmannProb β₀ EIn EDiff eShift ε x) ∧
      ∑ x : ΓIn ⊕ ΓDiff, enlargedBoltzmannProb β₀ EIn EDiff eShift ε x = 1 ∧
      (∀ z : ΓIn, boltzmannProb β₀ (Sum.elim EIn EDiff) (Sum.inl z) ≤
        enlargedBoltzmannProb β₀ EIn EDiff eShift ε (Sum.inl z)) := by
  have hBds := enlargedPartitionFn_bounds hβ₀ EIn EDiff he hε
  refine ⟨fun x ↦ ?_, ?_, fun z ↦ ?_⟩
  · rw [enlargedBoltzmannProb_def]
    exact boltzmannProb_pos β₀ (enlargedInitEnergy EIn EDiff eShift ε) x
  · simp_rw [enlargedBoltzmannProb_def]
    exact sum_boltzmannProb_eq_one β₀ (enlargedInitEnergy EIn EDiff eShift ε)
  · rw [boltzmannProb_def, Sum.elim_inl, enlargedBoltzmannProb_eq_div, enlargedInitEnergy_inl]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hBds.1 hBds.2.2

/-- As $\varepsilon \to 0^+$, the regularized initial Boltzmann probability of every missing
microstate $\zeta \in \Gamma_{\mathrm{diff}}$ vanishes. -/
theorem tendsto_enlargedBoltzmannProb_inr {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ)
    (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ) (ζ : ΓDiff) :
    Tendsto (fun ε ↦ enlargedBoltzmannProb β₀ EIn EDiff eShift ε (Sum.inr ζ))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hZ : 0 < partitionFn β₀ EIn := partitionFn_pos β₀ EIn
  have hnum : Tendsto (fun ε ↦ Real.exp (-β₀ * enlargedInitEnergy EIn EDiff eShift ε (Sum.inr ζ)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    (tendsto_exp_neg_div_nhdsWithin_zero (b := -β₀ * EDiff ζ) (mul_pos hβ₀ (he ζ))).congr
      fun ε ↦ by rw [enlargedInitEnergy_inr]; congr 1; ring
  have hdiv := hnum.div (tendsto_enlargedPartitionFn hβ₀ EIn EDiff he) hZ.ne'
  rw [zero_div] at hdiv
  exact hdiv.congr fun ε ↦ (enlargedBoltzmannProb_eq_div β₀ EIn EDiff eShift ε (Sum.inr ζ)).symm

/-- As $\varepsilon \to 0^+$, the regularized initial Boltzmann probability of every physical
microstate $z \in \Gamma_{\mathrm{in}}$ converges to `boltzmannProb β₀ EIn z`. -/
theorem tendsto_enlargedBoltzmannProb_inl {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ)
    (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ) (z : ΓIn) :
    Tendsto (fun ε ↦ enlargedBoltzmannProb β₀ EIn EDiff eShift ε (Sum.inl z))
      (nhdsWithin 0 (Ioi 0)) (nhds (boltzmannProb β₀ EIn z)) := by
  have hZ : 0 < partitionFn β₀ EIn := partitionFn_pos β₀ EIn
  have hdiv := (tendsto_const_nhds (x := Real.exp (-β₀ * EIn z))).div
    (tendsto_enlargedPartitionFn hβ₀ EIn EDiff he) hZ.ne'
  rw [← boltzmannProb_def] at hdiv
  exact hdiv.congr fun ε ↦ (enlargedBoltzmannProb_eq_div β₀ EIn EDiff eShift ε (Sum.inl z)).symm

/-- Under a trajectory-wide uniform energy shift on $\Gamma_{\mathrm{diff}}$, the enlarged MGF
converges as $\varepsilon \to 0^+$ to the physical `workMGF` on $\Gamma_{\mathrm{in}}$ for every
real parameter $\dot{\beta} \in \mathbb{R}$. -/
theorem tendsto_uniformShiftedMGF {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn EFinIn cIn : ΓIn → ℝ)
    (EDiff EFinDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ)
    (cDiff : ΓDiff → ℝ) (βdot : ℝ) :
    Tendsto (uniformShiftedMGF β₀ EIn EFinIn cIn EDiff EFinDiff eShift cDiff βdot)
      (nhdsWithin 0 (Ioi 0))
      (nhds (workMGF (fun z ↦ boltzmannProb β₀ EIn z * cIn z)
        (fun z ↦ EIn z - EFinIn z) βdot)) := by
  rw [workMGF_def]
  refine (tendsto_sum_sum_of_inr_zero (fun z ↦ ?_) fun ζ ↦ ?_).congr fun ε ↦
    ((uniformShiftedMGF_def β₀ EIn EFinIn cIn EDiff EFinDiff eShift cDiff βdot ε).trans
      (workMGF_def _ _ βdot)).symm
  · exact (((tendsto_enlargedBoltzmannProb_inl hβ₀ EIn EDiff he z).mul_const (cIn z)).mul_const
      (Real.exp (βdot * (EIn z - EFinIn z)))).congr fun ε ↦ by
        rw [enlargedUniformMicroWork_eq]; rfl
  · have h0 := ((tendsto_enlargedBoltzmannProb_inr hβ₀ EIn EDiff he ζ).mul_const
      (cDiff ζ)).mul_const (Real.exp (βdot * (EDiff ζ - EFinDiff ζ)))
    rw [zero_mul, zero_mul] at h0
    exact h0.congr fun ε ↦ by rw [enlargedUniformMicroWork_eq]; rfl

/-- Under the initial-endpoint energy shift at $t = 0$, for every sub-threshold parameter
$\dot{\beta} < \beta_0$ (including an open neighborhood of $\dot{\beta} = 0$), the enlarged MGF
`endpointShiftedMGF` converges as $\varepsilon \to 0^+$ to the physical `workMGF` on
$\Gamma_{\mathrm{in}}$. -/
theorem tendsto_endpointShiftedMGF_of_lt {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ)
    (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ)
    (EFin condProb : ΓIn ⊕ ΓDiff → ℝ) {βdot : ℝ} (hβdot : βdot < β₀) :
    Tendsto (endpointShiftedMGF β₀ EIn EDiff eShift EFin condProb βdot)
      (nhdsWithin 0 (Ioi 0))
      (nhds (workMGF (fun z ↦ boltzmannProb β₀ EIn z * condProb (Sum.inl z))
        (fun z ↦ EIn z - EFin (Sum.inl z)) βdot)) := by
  have hZ : 0 < partitionFn β₀ EIn := partitionFn_pos β₀ EIn
  rw [workMGF_def]
  refine (tendsto_sum_sum_of_inr_zero (β := ΓDiff) (fun z ↦ ?_) fun ζ ↦ ?_).congr fun ε ↦
    ((endpointShiftedMGF_def β₀ EIn EDiff eShift EFin condProb βdot ε).trans
      (workMGF_def _ _ βdot)).symm
  · exact ((tendsto_enlargedBoltzmannProb_inl hβ₀ EIn EDiff he z).mul_const
      (condProb (Sum.inl z))).mul_const _
  · have hnum : Tendsto (fun ε ↦ condProb (Sum.inr ζ) *
        Real.exp (((βdot - β₀) * EDiff ζ - βdot * EFin (Sum.inr ζ)) -
          ((β₀ - βdot) * eShift ζ) / ε)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h0 := (tendsto_exp_neg_div_nhdsWithin_zero
        (b := (βdot - β₀) * EDiff ζ - βdot * EFin (Sum.inr ζ))
        (mul_pos (sub_pos.mpr hβdot) (he ζ))).const_mul (condProb (Sum.inr ζ))
      rwa [mul_zero] at h0
    have hdiv := hnum.div (tendsto_enlargedPartitionFn hβ₀ EIn EDiff he) hZ.ne'
    rw [zero_div] at hdiv
    refine hdiv.congr fun ε ↦ ?_
    dsimp only [Pi.div_apply]
    rw [enlargedBoltzmannProb_eq_div, enlargedInitEnergy_inr, endpointShiftedMicroWork_inr]
    have hexp : Real.exp (-β₀ * (EDiff ζ + eShift ζ / ε)) *
        Real.exp (βdot * (EDiff ζ + eShift ζ / ε - EFin (Sum.inr ζ))) =
        Real.exp (((βdot - β₀) * EDiff ζ - βdot * EFin (Sum.inr ζ)) -
          ((β₀ - βdot) * eShift ζ) / ε) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring

/-- Under the initial-endpoint energy shift at $t = 0$, for every $n \in \mathbb{N}$, the $n$-th
moment derivative of `endpointShiftedMGF` at $\dot{\beta} = 0$ converges as $\varepsilon \to 0^+$
to the $n$-th moment derivative of the physical `workMGF` on $\Gamma_{\mathrm{in}}$ at
$\dot{\beta} = 0$. -/
theorem tendsto_endpointShiftedMoments {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ)
    (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ)
    (EFin condProb : ΓIn ⊕ ΓDiff → ℝ) (n : ℕ) :
    Tendsto (fun ε ↦ iteratedDeriv n
        (fun βdot ↦ endpointShiftedMGF β₀ EIn EDiff eShift EFin condProb βdot ε) 0)
      (nhdsWithin 0 (Ioi 0))
      (nhds (iteratedDeriv n
        (workMGF (fun z ↦ boltzmannProb β₀ EIn z * condProb (Sum.inl z))
          (fun z ↦ EIn z - EFin (Sum.inl z))) 0)) := by
  have hZ : 0 < partitionFn β₀ EIn := partitionFn_pos β₀ EIn
  rw [iteratedDeriv_workMGF_zero_eq]
  refine (tendsto_sum_sum_of_inr_zero
    (f := fun ε x ↦ enlargedBoltzmannProb β₀ EIn EDiff eShift ε x * condProb x *
      (endpointShiftedMicroWork EIn EDiff eShift EFin ε x) ^ n)
    (fun z ↦ ?_) fun ζ ↦ ?_).congr fun ε ↦ ?_
  · exact ((tendsto_enlargedBoltzmannProb_inl hβ₀ EIn EDiff he z).mul_const
      (condProb (Sum.inl z))).mul_const _
  · have hnum : Tendsto (fun ε ↦ (condProb (Sum.inr ζ) * Real.exp (-β₀ * EDiff ζ)) *
        (((EDiff ζ - EFin (Sum.inr ζ)) + eShift ζ / ε) ^ n *
          Real.exp (-((β₀ * eShift ζ) / ε)))) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h0 := (tendsto_pow_shift_mul_exp_nhdsWithin_zero n (mul_pos hβ₀ (he ζ))
        (eShift ζ) (EDiff ζ - EFin (Sum.inr ζ))).const_mul
        (condProb (Sum.inr ζ) * Real.exp (-β₀ * EDiff ζ))
      rwa [mul_zero] at h0
    have hdiv := hnum.div (tendsto_enlargedPartitionFn hβ₀ EIn EDiff he) hZ.ne'
    rw [zero_div] at hdiv
    refine hdiv.congr fun ε ↦ ?_
    dsimp only [Pi.div_apply]
    rw [enlargedBoltzmannProb_eq_div, enlargedInitEnergy_inr, endpointShiftedMicroWork_inr]
    have hexp : Real.exp (-β₀ * (EDiff ζ + eShift ζ / ε)) =
        Real.exp (-β₀ * EDiff ζ) * Real.exp (-((β₀ * eShift ζ) / ε)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsub : EDiff ζ + eShift ζ / ε - EFin (Sum.inr ζ) =
        (EDiff ζ - EFin (Sum.inr ζ)) + eShift ζ / ε := by ring
    rw [hexp, hsub]; ring
  · symm
    have hfun : (fun βdot ↦ endpointShiftedMGF β₀ EIn EDiff eShift EFin condProb βdot ε) =
        workMGF (fun x ↦ enlargedBoltzmannProb β₀ EIn EDiff eShift ε x * condProb x)
          (endpointShiftedMicroWork EIn EDiff eShift EFin ε) :=
      funext fun βdot ↦ endpointShiftedMGF_def β₀ EIn EDiff eShift EFin condProb βdot ε
    rw [hfun, iteratedDeriv_workMGF_zero_eq]

/-- At $\dot{\beta} = \beta_0$, as $\varepsilon \to 0^+$, `endpointShiftedMGF` converges to the
weighted final Boltzmann sum over $\Gamma_{\mathrm{in}} \oplus \Gamma_{\mathrm{diff}}$ divided by
`partitionFn β₀ EIn`. -/
theorem tendsto_endpointShiftedMGF_at_beta0 {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ)
    (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ)
    (EFin condProb : ΓIn ⊕ ΓDiff → ℝ) :
    Tendsto (endpointShiftedMGF β₀ EIn EDiff eShift EFin condProb β₀)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((∑ x : ΓIn ⊕ ΓDiff, condProb x * Real.exp (-β₀ * EFin x)) /
        partitionFn β₀ EIn)) := by
  have hZ : 0 < partitionFn β₀ EIn := partitionFn_pos β₀ EIn
  have hdiv := (tendsto_const_nhds
      (x := ∑ x : ΓIn ⊕ ΓDiff, condProb x * Real.exp (-β₀ * EFin x))).div
    (tendsto_enlargedPartitionFn hβ₀ EIn EDiff he) hZ.ne'
  refine hdiv.congr fun ε ↦ ?_
  have hwork : endpointShiftedMicroWork EIn EDiff eShift EFin ε =
      fun x ↦ enlargedInitEnergy EIn EDiff eShift ε x - EFin x :=
    funext fun x ↦ endpointShiftedMicroWork_def EIn EDiff eShift EFin ε x
  have hprob : (fun x ↦ enlargedBoltzmannProb β₀ EIn EDiff eShift ε x * condProb x) =
      fun x ↦ boltzmannProb β₀ (enlargedInitEnergy EIn EDiff eShift ε) x * condProb x :=
    funext fun x ↦ by rw [enlargedBoltzmannProb_def]
  rw [endpointShiftedMGF_def, hprob, hwork, workMGF_at_initInvTemp_eq_partition_form,
    ← enlargedPartitionFn_def]
  rfl

/-- Setting unit conditional weights and transporting final microenergies across any trajectory
bijection `equivFin : ΓIn ⊕ ΓDiff ≃ ΓFin'`, the $\varepsilon \to 0^+$ limit of
`endpointShiftedMGF` at $\dot{\beta} = \beta_0$ equals the exact partition-function ratio
`partitionFn β₀ EFin' / partitionFn β₀ EIn`. -/
theorem tendsto_endpointShiftedNonThermoWorkFn_eq_ratio {ΓFin' : Type*} [Fintype ΓFin'] {β₀ : ℝ}
    (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ) (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ}
    (he : ∀ ζ, 0 < eShift ζ) (equivFin : ΓIn ⊕ ΓDiff ≃ ΓFin') (EFin' : ΓFin' → ℝ) :
    Tendsto (endpointShiftedMGF β₀ EIn EDiff eShift (EFin' ∘ equivFin) (fun _ ↦ 1) β₀)
      (nhdsWithin 0 (Ioi 0))
      (nhds (partitionFn β₀ EFin' / partitionFn β₀ EIn)) := by
  have hsum : (∑ x : ΓIn ⊕ ΓDiff, (1 : ℝ) * Real.exp (-β₀ * (EFin' ∘ equivFin) x)) =
      partitionFn β₀ EFin' := by
    rw [partitionFn_def]
    simp_rw [one_mul, Function.comp_apply]
    exact Equiv.sum_comp equivFin fun z' ↦ Real.exp (-β₀ * EFin' z')
  rw [← hsum]
  exact tendsto_endpointShiftedMGF_at_beta0 hβ₀ EIn EDiff he (EFin' ∘ equivFin) (fun _ ↦ 1)

/-- Under any trajectory bijection `equivFin : ΓIn ⊕ ΓDiff ≃ ΓFin'`, the $\varepsilon \to 0^+$
limit of `endpointShiftedMGF` at $\dot{\beta} = \beta_0 > 0$ with unit conditional weights equals
$e^{-\beta_0 \Delta \overline{F}}$ in terms of `eqFreeEnergyFromPartition`. -/
theorem tendsto_endpointShiftedNonThermoWorkFn_eq_exp_neg_deltaFreeEnergy
    {ΓFin' : Type*} [Fintype ΓFin'] {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ)
    (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ)
    (equivFin : ΓIn ⊕ ΓDiff ≃ ΓFin') (EFin' : ΓFin' → ℝ) :
    Tendsto (endpointShiftedMGF β₀ EIn EDiff eShift (EFin' ∘ equivFin) (fun _ ↦ 1) β₀)
      (nhdsWithin 0 (Ioi 0))
      (nhds (Real.exp (-β₀ * (eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin') -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn))))) := by
  have : Nonempty ΓFin' := ⟨equivFin (Sum.inl (Classical.arbitrary ΓIn))⟩
  have hZFin : 0 < partitionFn β₀ EFin' := partitionFn_pos β₀ EFin'
  have hZIn : 0 < partitionFn β₀ EIn := partitionFn_pos β₀ EIn
  have hβne : β₀ ≠ 0 := hβ₀.ne'
  have hfree : partitionFn β₀ EFin' / partitionFn β₀ EIn =
      Real.exp (-β₀ * (eqFreeEnergyFromPartition β₀ (partitionFn β₀ EFin') -
        eqFreeEnergyFromPartition β₀ (partitionFn β₀ EIn))) := by
    rw [eqFreeEnergyFromPartition_def, eqFreeEnergyFromPartition_def]
    have hlog : -β₀ * (-Real.log (partitionFn β₀ EFin') / β₀ -
        -Real.log (partitionFn β₀ EIn) / β₀) =
        Real.log (partitionFn β₀ EFin') - Real.log (partitionFn β₀ EIn) := by
      field_simp; ring
    rw [hlog, Real.exp_sub, Real.exp_log hZFin, Real.exp_log hZIn]
  rw [← hfree]
  exact tendsto_endpointShiftedNonThermoWorkFn_eq_ratio hβ₀ EIn EDiff he equivFin EFin'

end NonemptyInit

/-- Concrete discrepancy witness on `Fin 2 ⊕ Fin 2` ($\beta_0 = 1$, non-constant physical spectrum
$E(i) = i$ on both chambers, $e_{\mathrm{shift}} = 1$, unit conditional weights, where
$Z_{\mathrm{fin}} / Z_{\mathrm{in}} = 2$): (1) for every $\varepsilon > 0$,
$\Delta W_\varepsilon(\mathrm{inr}\,0) > 0$ under the initial-endpoint shift whereas
$\widehat{\mathcal{W}}_{\mathrm{unif}}(1, \varepsilon) = 1$ under the trajectory-wide uniform
shift, converging to $1 \neq 2$; (2) under the initial-endpoint shift,
$\Delta W_\varepsilon(\mathrm{inr}\,0)$ depends on $\varepsilon$, the boundary limit at
$\dot{\beta} = 1$ equals $2 = Z_{\mathrm{fin}} / Z_{\mathrm{in}}$, and at $\dot{\beta} = 2 >
\beta_0$ the enlarged MGF diverges to $+\infty$ rather than converging to the physical value $1$. -/
theorem errata_classical_shift_uniform_vs_endpoint_counterexample :
    (partitionFn 1 (Sum.elim (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))) /
        partitionFn 1 (fun i : Fin 2 ↦ (i : ℝ)) = 2) ∧
      (∀ ε : ℝ, 0 < ε →
        0 < endpointShiftedMicroWork (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))
            (fun _ ↦ 1) (Sum.elim (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))) ε
            (Sum.inr 0) ∧
          uniformShiftedMGF 1 (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))
            (fun _ ↦ 1) (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) (fun _ ↦ 1)
            (fun _ ↦ 1) 1 ε = 1) ∧
      Tendsto (uniformShiftedMGF 1 (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))
        (fun _ ↦ 1) (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) (fun _ ↦ 1)
        (fun _ ↦ 1) 1) (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      ((1 : ℝ) ≠ 2) ∧
      endpointShiftedMicroWork (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) (fun _ ↦ 1)
        (Sum.elim (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))) 1 (Sum.inr 0) ≠
        endpointShiftedMicroWork (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) (fun _ ↦ 1)
          (Sum.elim (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))) (1 / 2) (Sum.inr 0) ∧
      Tendsto (endpointShiftedMGF 1 (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))
        (fun _ ↦ 1) (Sum.elim (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)))
        (fun _ ↦ 1) 1) (nhdsWithin 0 (Ioi 0)) (nhds 2) ∧
      workMGF (fun z : Fin 2 ↦ boltzmannProb 1 (fun i : Fin 2 ↦ (i : ℝ)) z * 1)
        (fun z : Fin 2 ↦ (z : ℝ) - (z : ℝ)) 2 = 1 ∧
      Tendsto (endpointShiftedMGF 1 (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))
        (fun _ ↦ 1) (Sum.elim (fun i : Fin 2 ↦ (i : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)))
        (fun _ ↦ 1) 2) (nhdsWithin 0 (Ioi 0)) atTop := by
  let E₀ : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let EF : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim E₀ E₀
  have hZPos : 0 < partitionFn 1 E₀ := partitionFn_pos 1 E₀
  have hRatio : partitionFn 1 EF / partitionFn 1 E₀ = 2 := by
    have hEF : partitionFn 1 EF = 2 * partitionFn 1 E₀ := by
      rw [partitionFn_def, partitionFn_def, Fintype.sum_sum_type]
      simp only [EF, Sum.elim_inl, Sum.elim_inr]
      ring
    rw [hEF, mul_div_cancel_right₀ _ hZPos.ne']
  have hUnif : ∀ ε : ℝ, 0 < ε →
      0 < endpointShiftedMicroWork E₀ E₀ (fun _ ↦ 1) EF ε (Sum.inr 0) ∧
        uniformShiftedMGF 1 E₀ E₀ (fun _ ↦ 1) E₀ E₀ (fun _ ↦ 1) (fun _ ↦ 1) 1 ε = 1 := by
    intro ε hε
    refine ⟨?_, ?_⟩
    · simp only [endpointShiftedMicroWork_inr, E₀, EF, Sum.elim_inr, Fin.val_zero,
        Nat.cast_zero, zero_add, sub_zero]
      exact div_pos zero_lt_one hε
    · rw [uniformShiftedMGF_def, workMGF_def]
      simpa [enlargedUniformMicroWork_eq] using
        (enlargedBoltzmannProb_pos_and_sum_one zero_lt_one E₀ E₀ (fun _ ↦ zero_lt_one) hε).2.1
  have hUnifLim : Tendsto (uniformShiftedMGF 1 E₀ E₀ (fun _ ↦ 1) E₀ E₀ (fun _ ↦ 1)
      (fun _ ↦ 1) 1) (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hUnif ε hε).2.symm)
  have hBeta0Lim : Tendsto (endpointShiftedMGF 1 E₀ E₀ (fun _ ↦ 1) EF (fun _ ↦ 1) 1)
      (nhdsWithin 0 (Ioi 0)) (nhds 2) := by
    have h := tendsto_endpointShiftedNonThermoWorkFn_eq_ratio (β₀ := 1) zero_lt_one
      E₀ E₀ (fun _ ↦ zero_lt_one) (Equiv.refl (Fin 2 ⊕ Fin 2)) EF
    rwa [hRatio] at h
  have hPhys1 : workMGF (fun z : Fin 2 ↦ boltzmannProb 1 E₀ z * 1)
      (fun z : Fin 2 ↦ E₀ z - E₀ z) 2 = 1 := by
    rw [workMGF_def]
    simpa using sum_boltzmannProb_eq_one 1 E₀
  have hDiv2 : Tendsto (endpointShiftedMGF 1 E₀ E₀ (fun _ ↦ 1) EF (fun _ ↦ 1) 2)
      (nhdsWithin 0 (Ioi 0)) atTop := by
    have hexpTop : Tendsto (fun ε : ℝ ↦ Real.exp (1 / ε) / 4) (nhdsWithin 0 (Ioi 0)) atTop :=
      (Real.tendsto_exp_atTop.comp
        (tendsto_pos_div_nhdsWithin_zero_atTop zero_lt_one)).atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' _ ?_ hexpTop
    filter_upwards [self_mem_nhdsWithin] with ε (hε_pos : 0 < ε)
    have hBds := enlargedPartitionFn_bounds zero_lt_one E₀ E₀ (fun _ ↦ zero_lt_one) hε_pos
    have hZεLe : enlargedPartitionFn 1 E₀ E₀ (fun _ ↦ 1) ε ≤ 4 := by
      have hcard : (∑ _ : Fin 2 ⊕ Fin 2, (1 : ℝ)) = 4 := by norm_num
      refine hBds.2.2.trans ?_
      rw [partitionFn_def, ← hcard]
      refine Finset.sum_le_sum fun x _ ↦ Real.exp_le_one_iff.mpr ?_
      rcases x with z | ζ <;> simp only [Sum.elim_inl, Sum.elim_inr, E₀]
      · have : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _; linarith
      · have : (0 : ℝ) ≤ (ζ : ℝ) := Nat.cast_nonneg _; linarith
    let f : Fin 2 ⊕ Fin 2 → ℝ := fun x ↦
      enlargedBoltzmannProb 1 E₀ E₀ (fun _ ↦ 1) ε x * 1 *
        Real.exp (2 * endpointShiftedMicroWork E₀ E₀ (fun _ ↦ 1) EF ε x)
    have hf_nonneg : ∀ x : Fin 2 ⊕ Fin 2, 0 ≤ f x := fun x ↦
      mul_nonneg
        (mul_nonneg ((enlargedBoltzmannProb_pos_and_sum_one zero_lt_one E₀ E₀
          (fun _ ↦ zero_lt_one) hε_pos).1 x).le zero_le_one)
        (by positivity)
    have hinr0 : f (Sum.inr 0) =
        Real.exp (1 / ε) / enlargedPartitionFn 1 E₀ E₀ (fun _ ↦ 1) ε := by
      simp only [f, enlargedBoltzmannProb_eq_div, enlargedInitEnergy_inr,
        endpointShiftedMicroWork_inr, E₀, EF, Sum.elim_inr, Fin.val_zero, Nat.cast_zero,
        zero_add, sub_zero, mul_one]
      rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    rw [endpointShiftedMGF_def, workMGF_def]
    calc Real.exp (1 / ε) / 4
      _ ≤ Real.exp (1 / ε) / enlargedPartitionFn 1 E₀ E₀ (fun _ ↦ 1) ε :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hBds.1 hZεLe
      _ = f (Sum.inr 0) := hinr0.symm
      _ ≤ ∑ x : Fin 2 ⊕ Fin 2, f x := Finset.single_le_sum (fun x _ ↦ hf_nonneg x)
          (Finset.mem_univ (Sum.inr 0))
  exact ⟨hRatio, hUnif, hUnifLim, by norm_num,
    by simp [endpointShiftedMicroWork_inr], hBeta0Lim, hPhys1, hDiv2⟩

end EnergyShiftRegularization

/-! ### 4. First-law consistency, contraction, and non-monotonic processes -/

section FirstLawContractionAndCycles

/-- Exact finite-difference work decomposition over any discrete step $(p_1, E_1) \to (p_2, E_2)$
before neglecting the second-order cross-term $\sum_x (p_2(x) - p_1(x)) (E_2(x) - E_1(x))$. -/
theorem enlarged_finiteDiff_work_identity {ι : Type*} [Fintype ι] (p₁ p₂ E₁ E₂ : ι → ℝ) :
    (-∑ x : ι, p₁ x * (E₂ x - E₁ x)) =
        -(ensembleAvg p₂ E₂ - ensembleAvg p₁ E₁) + ∑ x : ι, (p₂ x - p₁ x) * E₂ x ∧
      (-∑ x : ι, p₁ x * (E₂ x - E₁ x)) =
        -(ensembleAvg p₂ E₂ - ensembleAvg p₁ E₁) +
          macroHeatRateFromEnsemble (fun x ↦ p₂ x - p₁ x) E₁ +
          ∑ x : ι, (p₂ x - p₁ x) * (E₂ x - E₁ x) := by
  rw [ensembleAvg_def, ensembleAvg_def, macroHeatRateFromEnsemble_def]
  have h1 : (∑ x : ι, p₁ x * (E₂ x - E₁ x)) + ∑ x : ι, (p₂ x - p₁ x) * E₂ x =
      (∑ x : ι, p₂ x * E₂ x) - ∑ x : ι, p₁ x * E₁ x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : ∑ x : ι, (p₂ x - p₁ x) * E₂ x =
      (∑ x : ι, (p₂ x - p₁ x) * E₁ x) + ∑ x : ι, (p₂ x - p₁ x) * (E₂ x - E₁ x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  exact ⟨by linarith, by linarith⟩

/-- Instantaneous first-law consistency $dE/dt = dQ/dt - dW/dt$ on the enlarged phase space
$\Gamma_{\mathrm{in}} \oplus \Gamma_{\mathrm{diff}}$ for $t > 0$. -/
theorem enlarged_firstLaw_deriv {ΓIn ΓDiff : Type*} [Fintype ΓIn] [Fintype ΓDiff]
    {p E : (ΓIn ⊕ ΓDiff) → ℝ → ℝ} {p' E' : (ΓIn ⊕ ΓDiff) → ℝ} {t : ℝ}
    (hp : ∀ x, HasDerivAt (p x) (p' x) t) (hE : ∀ x, HasDerivAt (E x) (E' x) t) :
    HasDerivAt (fun s ↦ ensembleAvg (fun x ↦ p x s) (fun x ↦ E x s))
      (macroHeatRateFromEnsemble p' (fun x ↦ E x t) -
        macroWorkRateFromEnsemble (fun x ↦ p x t) E') t :=
  hasDerivAt_ensembleAvg_firstLaw hp hE

/-- At $t = 0$, as $\varepsilon \to 0^+$, the regularized macrowork rate
`macroWorkRateFromEnsemble` on $\Gamma_{\mathrm{in}} \oplus \Gamma_{\mathrm{diff}}$ converges to
the physical initial macrowork rate on $\Gamma_{\mathrm{in}}$, eliminating the missing-microstate
contribution. -/
theorem tendsto_enlarged_initMacroWorkRate {ΓIn ΓDiff : Type*} [Fintype ΓIn] [Nonempty ΓIn]
    [Fintype ΓDiff] {β₀ : ℝ} (hβ₀ : 0 < β₀) (EIn : ΓIn → ℝ) (EDiff : ΓDiff → ℝ)
    {eShift : ΓDiff → ℝ} (he : ∀ ζ, 0 < eShift ζ) (E' : ΓIn ⊕ ΓDiff → ℝ) :
    Tendsto (fun ε ↦ macroWorkRateFromEnsemble
        (enlargedBoltzmannProb β₀ EIn EDiff eShift ε) E')
      (nhdsWithin 0 (Ioi 0))
      (nhds (macroWorkRateFromEnsemble (boltzmannProb β₀ EIn) (fun z ↦ E' (Sum.inl z)))) := by
  rw [macroWorkRateFromEnsemble_def]
  refine (tendsto_sum_sum_of_inr_zero
    (fun z ↦ (tendsto_enlargedBoltzmannProb_inl hβ₀ EIn EDiff he z).mul_const (E' (Sum.inl z)))
    fun ζ ↦ ?_).neg.congr fun ε ↦ (macroWorkRateFromEnsemble_def _ _).symm
  have h0 := (tendsto_enlargedBoltzmannProb_inr hβ₀ EIn EDiff he ζ).mul_const (E' (Sum.inr ζ))
  rwa [zero_mul] at h0

/-- Phase-space contraction bijection: when $\Gamma_{\mathrm{fin}}' \subseteq
\mathcal{T}(\Gamma_{\mathrm{in}})$ ($|\Gamma_{\mathrm{fin}}'| \le |\Gamma_{\mathrm{in}}|$),
enlarging the smaller final phase space by `diffInitPhaseSpace flow.symm ΓFin' ΓIn` mapped under
`flow` restores a one-to-one trajectory bijection with $\Gamma_{\mathrm{in}}$. -/
def contractionPhaseSpaceEquiv {Γ : Type*} [DecidableEq Γ] {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ}
    (hSub : imagePhaseSpace flow.symm ΓFin' ⊆ ΓIn) :
    {z // z ∈ ΓIn} ≃
      {z' // z' ∈ ΓFin'} ⊕ {ζ // ζ ∈ diffInitPhaseSpace flow.symm ΓFin' ΓIn} :=
  (enlargedSumToFinalEquiv hSub).symm

@[simp, grind =] lemma contractionPhaseSpaceEquiv_symm_inl_apply {Γ : Type*} [DecidableEq Γ]
    {flow : Γ ≃ Γ} {ΓIn ΓFin' : Finset Γ} (hSub : imagePhaseSpace flow.symm ΓFin' ⊆ ΓIn)
    (z' : {z' // z' ∈ ΓFin'}) :
    ((contractionPhaseSpaceEquiv hSub).symm (Sum.inl z') : Γ) = flow.symm z'.1 := by rfl

/-- Under phase-space contraction along `equivInit : ΓIn ≃ ΓFin' ⊕ ΓDiff`, regularizing the
smaller final phase space by shifting final energies on $\Gamma_{\mathrm{diff}}$ for
$\varepsilon > 0$ bounds `enlargedPartitionFn` below the unshifted enlarged partition function and
evaluates `nonThermoWorkFn` to `enlargedPartitionFn β₀ EFin EDiff eShift ε / partitionFn β₀ EIn`,
whose $\varepsilon \to 0^+$ limit equals `partitionFn β₀ EFin / partitionFn β₀ EIn`. -/
theorem tendsto_contraction_partition_ratio {ΓIn ΓFin' ΓDiff : Type*}
    [Fintype ΓIn] [Nonempty ΓIn] [Fintype ΓFin'] [Fintype ΓDiff] {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (EIn : ΓIn → ℝ) (EFin : ΓFin' → ℝ) (EDiff : ΓDiff → ℝ) {eShift : ΓDiff → ℝ}
    (he : ∀ ζ, 0 < eShift ζ) (equivInit : ΓIn ≃ ΓFin' ⊕ ΓDiff) :
    (∀ ε : ℝ, 0 < ε →
      enlargedPartitionFn β₀ EFin EDiff eShift ε ≤ partitionFn β₀ (Sum.elim EFin EDiff) ∧
        nonThermoWorkFn β₀ EIn
            (fun z ↦ EIn z - enlargedInitEnergy EFin EDiff eShift ε (equivInit z)) =
          enlargedPartitionFn β₀ EFin EDiff eShift ε / partitionFn β₀ EIn) ∧
      Tendsto (fun ε ↦ enlargedPartitionFn β₀ EFin EDiff eShift ε / partitionFn β₀ EIn)
        (nhdsWithin 0 (Ioi 0))
        (nhds (partitionFn β₀ EFin / partitionFn β₀ EIn)) := by
  have hZ : 0 < partitionFn β₀ EIn := partitionFn_pos β₀ EIn
  refine ⟨fun ε hε ↦ ⟨enlargedPartitionFn_le_sum_elim hβ₀ EFin EDiff he hε, ?_⟩,
    (tendsto_enlargedPartitionFn hβ₀ EFin EDiff he).div tendsto_const_nhds hZ.ne'⟩
  rw [nonThermoWorkFn_eq_partition_ratio]
  congr 1
  rw [partitionFn_def, enlargedPartitionFn_eq_sum]
  exact Equiv.sum_comp equivInit
    fun x ↦ Real.exp (-β₀ * enlargedInitEnergy EFin EDiff eShift ε x)

/-- Two-stage non-monotonic or cyclic trajectory bijection: for consecutive reversible stages
$\Gamma_0 \to \Gamma_m \to \Gamma_2$ attaining maximum phase-space size at intermediate state
$\Gamma_m$ ($\mathcal{T}_1(\Gamma_0) \subseteq \Gamma_m$ and
$\mathcal{T}_2^{-1}(\Gamma_2) \subseteq \Gamma_m$, including cyclic processes with
$|\Gamma_0| = |\Gamma_2| < |\Gamma_m|$), enlarging both terminal phase spaces to cardinality
$|\Gamma_m|$ yields a composite one-to-one trajectory bijection. -/
def cyclicTwoStagePhaseSpaceEquiv {Γ : Type*} [DecidableEq Γ] {flow₁ flow₂ : Γ ≃ Γ}
    {Γ₀ Γₘ Γ₂ : Finset Γ} (hSub₁ : imagePhaseSpace flow₁ Γ₀ ⊆ Γₘ)
    (hSub₂ : imagePhaseSpace flow₂.symm Γ₂ ⊆ Γₘ) :
    {z // z ∈ enlargedInitPhaseSpace flow₁ Γ₀ Γₘ} ≃
      {z // z ∈ enlargedInitPhaseSpace flow₂.symm Γ₂ Γₘ} :=
  (enlargedPhaseSpaceEquiv hSub₁).trans (enlargedPhaseSpaceEquiv hSub₂).symm

@[simp, grind =] lemma cyclicTwoStagePhaseSpaceEquiv_apply {Γ : Type*} [DecidableEq Γ]
    {flow₁ flow₂ : Γ ≃ Γ} {Γ₀ Γₘ Γ₂ : Finset Γ} (hSub₁ : imagePhaseSpace flow₁ Γ₀ ⊆ Γₘ)
    (hSub₂ : imagePhaseSpace flow₂.symm Γ₂ ⊆ Γₘ)
    (z : {z // z ∈ enlargedInitPhaseSpace flow₁ Γ₀ Γₘ}) :
    (cyclicTwoStagePhaseSpaceEquiv hSub₁ hSub₂ z : Γ) = flow₂ (flow₁ z.1) := by
  simp [cyclicTwoStagePhaseSpaceEquiv]

/-- Additivity of cumulative trajectory microwork across a two-stage expansion-contraction
bijection `cyclicTwoStagePhaseSpaceEquiv hSub₁ hSub₂`: the stagewise microworks along
`enlargedPhaseSpaceEquiv hSub₁` and `(enlargedPhaseSpaceEquiv hSub₂).symm` sum to the composite
microwork $E_0(z) - E_2(\mathcal{T}_2(\mathcal{T}_1(z)))$. -/
theorem twoStage_microWork_add {Γ : Type*} [DecidableEq Γ] {flow₁ flow₂ : Γ ≃ Γ}
    {Γ₀ Γₘ Γ₂ : Finset Γ} (hSub₁ : imagePhaseSpace flow₁ Γ₀ ⊆ Γₘ)
    (hSub₂ : imagePhaseSpace flow₂.symm Γ₂ ⊆ Γₘ)
    (E₀ Eₘ E₂ : Γ → ℝ) (z : {z // z ∈ enlargedInitPhaseSpace flow₁ Γ₀ Γₘ}) :
    (E₀ z.1 - Eₘ (enlargedPhaseSpaceEquiv hSub₁ z).1) +
        (Eₘ (enlargedPhaseSpaceEquiv hSub₁ z).1 -
          E₂ (cyclicTwoStagePhaseSpaceEquiv hSub₁ hSub₂ z).1) =
      E₀ z.1 - E₂ (flow₂ (flow₁ z.1)) := by
  rw [cyclicTwoStagePhaseSpaceEquiv_apply]; ring

end FirstLawContractionAndCycles

/-! ### 5. Concrete $N$-particle classical ideal gas free-expansion witness -/

section ClassicalIdealGasWitness

private lemma prod_momentum_partitionFn_eq {A P : Type*} [Fintype A] [Fintype P]
    (β₀ : ℝ) (EKin : P → ℝ) :
    partitionFn β₀ (fun x : A × P ↦ EKin x.2) =
      (Fintype.card A : ℝ) * partitionFn β₀ EKin := by
  rw [partitionFn_def, partitionFn_def, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma prod_momentum_avgEnergy_eq {A P : Type*} [Fintype A] [Nonempty A]
    [Fintype P] [Nonempty P] (β₀ : ℝ) (EKin : P → ℝ) :
    ensembleAvg (boltzmannProb β₀ (fun x : A × P ↦ EKin x.2)) (fun x ↦ EKin x.2) =
      ensembleAvg (boltzmannProb β₀ EKin) EKin := by
  have hZA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hZP : partitionFn β₀ EKin ≠ 0 := (partitionFn_pos β₀ EKin).ne'
  rw [ensembleAvg_def, Fintype.sum_prod_type]
  simp only [boltzmannProb_def, prod_momentum_partitionFn_eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ensembleAvg_def]
  simp_rw [boltzmannProb_def]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by field_simp

/-- Concrete $N$-particle classical ideal-gas free-expansion witness ($N \ge 1$, initial chamber
sites `Fin M` with $M \ge 1$ doubling to `Fin (2 * M)`, arbitrary momentum phase space `P` with
kinetic Hamiltonian `EKin : P → ℝ`, and $\beta_0 > 0$):
1. strict configurational and phase-space cardinality expansion,
2. exact partition-function ratio $Z_{\mathrm{fin}} / Z_{\mathrm{in}} = 2^N$,
3. isoenergetic ensemble average
   $\langle E \rangle_{\mathrm{fin}} = \langle E \rangle_{\mathrm{in}}$ and canonical Gibbs
   entropy increase $\Delta S = N \ln 2 > 0$,
4. Helmholtz free-energy drop $\Delta \overline{F} = -\beta_0^{-1} N \ln 2$ with
   $e^{-\beta_0 \Delta \overline{F}} = 2^N$, and
5. recovery of $2^N = e^{-\beta_0 \Delta \overline{F}}$ from the $\varepsilon \to 0^+$ energy-shift
   limit along the lifted pullback trajectory bijection on `(Fin N → Fin (2 * M)) × P`. -/
theorem classicalIdealGas_freeExpansion_witness {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {P : Type*} [Fintype P] [Nonempty P] [DecidableEq P] (EKin : P → ℝ) {β₀ : ℝ}
    (hβ₀ : 0 < β₀) :
    Fintype.card (Fin N → Fin M) < Fintype.card (Fin N → Fin (2 * M)) ∧
      Fintype.card ((Fin N → Fin M) × P) < Fintype.card ((Fin N → Fin (2 * M)) × P) ∧
      partitionFn β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2) /
          partitionFn β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2) = (2 : ℝ) ^ N ∧
      ensembleAvg (boltzmannProb β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2))
          (fun x ↦ EKin x.2) =
        ensembleAvg (boltzmannProb β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2))
          (fun x ↦ EKin x.2) ∧
      gibbsEntropy (boltzmannProb β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2)) -
          gibbsEntropy (boltzmannProb β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2)) =
        (N : ℝ) * Real.log 2 ∧
      0 < (N : ℝ) * Real.log 2 ∧
      Real.exp (-β₀ * (helmholtzFreeEnergy
          (ensembleAvg (boltzmannProb β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2))
            (fun x ↦ EKin x.2))
          β₀⁻¹
          (gibbsEntropy (boltzmannProb β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2))) -
        helmholtzFreeEnergy
          (ensembleAvg (boltzmannProb β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2))
            (fun x ↦ EKin x.2))
          β₀⁻¹
          (gibbsEntropy (boltzmannProb β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2))))) =
        (2 : ℝ) ^ N ∧
      ∃ (ΓInSet : Finset ((Fin N → Fin (2 * M)) × P))
        (hSub : imagePhaseSpace (Equiv.refl _) ΓInSet ⊆ Finset.univ),
        ΓInSet.card = Fintype.card ((Fin N → Fin M) × P) ∧
        Tendsto (endpointShiftedMGF β₀ (fun z : {z // z ∈ ΓInSet} ↦ EKin z.1.2)
            (fun ζ : {ζ // ζ ∈ diffInitPhaseSpace (Equiv.refl _) ΓInSet Finset.univ} ↦
              EKin ζ.1.2)
            (fun _ ↦ 1)
            ((fun z' : {z' // z' ∈ (Finset.univ : Finset ((Fin N → Fin (2 * M)) × P))} ↦
                EKin z'.1.2) ∘
              enlargedSumToFinalEquiv hSub)
            (fun _ ↦ 1) β₀)
          (nhdsWithin 0 (Ioi 0)) (nhds ((2 : ℝ) ^ N)) := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
  have hCardCfg : Fintype.card (Fin N → Fin M) < Fintype.card (Fin N → Fin (2 * M)) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  have hCardFull :
      Fintype.card ((Fin N → Fin M) × P) < Fintype.card ((Fin N → Fin (2 * M)) × P) := by
    simp only [Fintype.card_prod]
    exact Nat.mul_lt_mul_of_pos_right hCardCfg Fintype.card_pos
  have hZ0_pos : 0 < partitionFn β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2) :=
    partitionFn_pos β₀ _
  have hZ1_eq : partitionFn β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2) =
      (2 : ℝ) ^ N * partitionFn β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2) := by
    rw [prod_momentum_partitionFn_eq, prod_momentum_partitionFn_eq]
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hRatio : partitionFn β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2) /
      partitionFn β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2) = (2 : ℝ) ^ N := by
    rw [hZ1_eq, mul_div_cancel_right₀ _ hZ0_pos.ne']
  have hAvg : ensembleAvg (boltzmannProb β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2))
      (fun x ↦ EKin x.2) =
      ensembleAvg (boltzmannProb β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2))
        (fun x ↦ EKin x.2) := by
    rw [prod_momentum_avgEnergy_eq, prod_momentum_avgEnergy_eq]
  have hΔS : gibbsEntropy (boltzmannProb β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2)) -
      gibbsEntropy (boltzmannProb β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2)) =
      (N : ℝ) * Real.log 2 := by
    rw [gibbsEntropy_boltzmannProb, gibbsEntropy_boltzmannProb, hAvg, hZ1_eq,
      Real.log_mul (by positivity) hZ0_pos.ne', Real.log_pow]
    ring
  have hΔS_pos : 0 < (N : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos one_lt_two)
  have hFree : Real.exp (-β₀ * (helmholtzFreeEnergy
      (ensembleAvg (boltzmannProb β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2))
        (fun x ↦ EKin x.2))
      β₀⁻¹
      (gibbsEntropy (boltzmannProb β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2))) -
    helmholtzFreeEnergy
      (ensembleAvg (boltzmannProb β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2))
        (fun x ↦ EKin x.2))
      β₀⁻¹
      (gibbsEntropy (boltzmannProb β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2))))) =
      (2 : ℝ) ^ N := by
    rw [helmholtzFreeEnergy_def, helmholtzFreeEnergy_def, hAvg]
    have hsub : -β₀ * ((ensembleAvg (boltzmannProb β₀
          (fun x : (Fin N → Fin M) × P ↦ EKin x.2)) (fun x ↦ EKin x.2) -
        β₀⁻¹ * gibbsEntropy (boltzmannProb β₀
          (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2))) -
      (ensembleAvg (boltzmannProb β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2))
        (fun x ↦ EKin x.2) -
        β₀⁻¹ * gibbsEntropy (boltzmannProb β₀
          (fun x : (Fin N → Fin M) × P ↦ EKin x.2)))) =
      (β₀ * β₀⁻¹) * (gibbsEntropy (boltzmannProb β₀
          (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2)) -
        gibbsEntropy (boltzmannProb β₀
          (fun x : (Fin N → Fin M) × P ↦ EKin x.2))) := by ring
    rw [hsub, mul_inv_cancel₀ hβ₀.ne', one_mul, hΔS, mul_comm (N : ℝ),
      Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast]
  let emb : ((Fin N → Fin M) × P) ↪ ((Fin N → Fin (2 * M)) × P) :=
    ⟨fun x ↦ (fun i ↦ Fin.castLE (by omega) (x.1 i), x.2), fun x y hxy ↦ by
      rcases x with ⟨q1, p1⟩; rcases y with ⟨q2, p2⟩
      injection hxy with hq hp
      subst hp
      congr 1; ext i
      exact congr_arg (fun f ↦ (f i : ℕ)) hq⟩
  let ΓInSet : Finset ((Fin N → Fin (2 * M)) × P) := Finset.univ.map emb
  have hSub : imagePhaseSpace (Equiv.refl _) ΓInSet ⊆ Finset.univ := Finset.subset_univ _
  have : Nonempty {z // z ∈ ΓInSet} :=
    ⟨⟨emb (fun _ ↦ ⟨0, by omega⟩, Classical.arbitrary P),
      Finset.mem_map_of_mem emb (Finset.mem_univ _)⟩⟩
  have hZInSet : partitionFn β₀ (fun z : {z // z ∈ ΓInSet} ↦ EKin z.1.2) =
      partitionFn β₀ (fun x : (Fin N → Fin M) × P ↦ EKin x.2) := by
    rw [partitionFn_def, partitionFn_def, Finset.univ_eq_attach,
      Finset.sum_attach ΓInSet fun y ↦ Real.exp (-β₀ * EKin y.2), Finset.sum_map]
    rfl
  have hZUniv : partitionFn β₀
      (fun z' : {z' // z' ∈ (Finset.univ : Finset ((Fin N → Fin (2 * M)) × P))} ↦ EKin z'.1.2) =
      partitionFn β₀ (fun x : (Fin N → Fin (2 * M)) × P ↦ EKin x.2) := by
    rw [partitionFn_def, partitionFn_def, Finset.univ_eq_attach,
      Finset.sum_attach (Finset.univ : Finset ((Fin N → Fin (2 * M)) × P))
        fun y : (Fin N → Fin (2 * M)) × P ↦ Real.exp (-β₀ * EKin y.2)]
  have hLim := tendsto_endpointShiftedNonThermoWorkFn_eq_ratio hβ₀
    (fun z : {z // z ∈ ΓInSet} ↦ EKin z.1.2)
    (fun ζ : {ζ // ζ ∈ diffInitPhaseSpace (Equiv.refl _) ΓInSet Finset.univ} ↦ EKin ζ.1.2)
    (fun _ ↦ zero_lt_one) (enlargedSumToFinalEquiv hSub)
    (fun z' : {z' // z' ∈ (Finset.univ : Finset ((Fin N → Fin (2 * M)) × P))} ↦ EKin z'.1.2)
  rw [hZUniv, hZInSet, hRatio] at hLim
  exact ⟨hCardCfg, hCardFull, hRatio, hAvg, hΔS, hΔS_pos, hFree,
    ΓInSet, hSub, by simp [ΓInSet], hLim⟩

end ClassicalIdealGasWitness

end

end Papers.arxiv_2102_06122
