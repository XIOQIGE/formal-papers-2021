module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Athanasios-Rafail Lagos,
   George P. Papavassilopoulos, "Dynamic Games of Social Distancing during an Epidemic: Analysis
   of Asymmetric Solutions", arXiv:2105.12431 (v1), https://arxiv.org/abs/2105.12431. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12431.DynamicsExistence
public import Papers.arxiv_2105_12431.DynamicsWellPosedness
public import Papers.arxiv_2105_12431.StrategyChain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuum-to-Distribution Dynamics and Nash Equilibrium Bridge

This module bridges the continuum individual-agent formulation in Sections 2–3 (`Model`,
`Dynamics`, `DynamicsExistence`, `DynamicsWellPosedness`, `PlayerOptimization`) with the
finite-dimensional type-strategy distribution formulation in Section 4 (`DistributionDynamics`,
`NashEquilibrium`, `StrategyChain`) of Kordonis, Lagos, and Papavassilopoulos
(`arXiv:2105.12431v1`, `dynamicGame_.tex:204, 325-358, 758-777`) under standard Lean axioms:

- `fiber` and `InducesDist`: measurable decomposition of $[0, 1)$ by player type $j$ and extreme
  bang-bang strategy $v^l \in \tilde{U}$, and membership `mem_distSet_of_inducesDist`.
- `ubarStep_eq_ubarStepDist_of_inducesDist` and `sol_eq_stateS_stateI_of_inducesDist`: exact
  identification (via `gronwall_integral_eq_zero` and `measurable_caratheodory_Icc`) of the
  continuum individual trajectories $(S^i, I^i)$, step public density $I^f$, integrated exposure
  $I^f_k$, and shifted mean action $\bar{u}_k$ with `(stateS, stateI)`, `instIfDist`,
  `IfStepDist`, and `ubarStepDist`.
- `auxCost_eq_costVec_of_inducesDist` and `contPayoff_eq_of_inducesDist`: identification of
  individual auxiliary costs $\tilde{J}^i$ and continuous-time payoffs (3) with
  `costVec P π (j, l)`.
- `exists_admissibleProfile_inducesDist`: explicit construction of a Borel measurable continuum
  profile inducing any $\pi \in \mathrm{DistSet}\ P$.
- `isNashEquilibrium_iff_ae_isMinOn_auxCost`, `isNashEquilibrium_iff_ae_isMinOn_playerCost`,
  `ae_le_contPayoff_deviation_of_isNashEquilibrium`, and `exists_admissibleProfile_sol_nash`:
  exact equivalence between finite-dimensional Nash equilibria `IsNashEquilibrium P π` and
  almost-everywhere best-response optimality of continuum players against payoff (3),
  yielding global existence of continuum Nash equilibria.

## Main declarations

- `Papers.arxiv_2105_12431.fiber`, `Papers.arxiv_2105_12431.InducesDist`,
  `Papers.arxiv_2105_12431.mem_distSet_of_inducesDist`.
- `Papers.arxiv_2105_12431.ubarStep_eq_ubarStepDist_of_inducesDist`,
  `Papers.arxiv_2105_12431.sol_eq_stateS_stateI_of_inducesDist`,
  `Papers.arxiv_2105_12431.IfStep_eq_IfStepDist_of_inducesDist`,
  `Papers.arxiv_2105_12431.auxCost_eq_costVec_of_inducesDist`,
  `Papers.arxiv_2105_12431.contPayoff_eq_of_inducesDist`.
- `Papers.arxiv_2105_12431.exists_admissibleProfile_inducesDist`,
  `Papers.arxiv_2105_12431.isNashEquilibrium_iff_ae_isMinOn_auxCost`,
  `Papers.arxiv_2105_12431.isNashEquilibrium_iff_ae_isMinOn_playerCost`,
  `Papers.arxiv_2105_12431.ae_le_contPayoff_deviation_of_isNashEquilibrium`,
  `Papers.arxiv_2105_12431.exists_admissibleProfile_sol_nash`.

## Source correspondence

- Section 2, Section 4.1 (Proposition 3), and Appendix A.4
  (`dynamicGame_.tex:180-204, 325-358, 758-777`).
-/

open MeasureTheory Set Filter
open scoped BigOperators

namespace Papers.arxiv_2105_12431

private lemma continuousOn_sum_cb {X ι : Type*} [TopologicalSpace X] {A : Set X} {s : Finset ι}
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_instIfDist_cb (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (k : Fin P.N) :
    ContinuousOn (instIfDist P π k) (Icc (P.t k.castSucc) (P.t k.succ)) := by
  have ha0 : 0 ≤ P.t k.castSucc := by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
  have hbT : P.t k.succ ≤ P.T := by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
  have heq : instIfDist P π k =
      fun τ ↦ ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), π (j, l) * stateI P π τ j l *
        extremeVec P l k := funext (instIfDist_def P π k)
  rw [heq]
  exact continuousOn_sum_cb fun j _ ↦ continuousOn_sum_cb fun l _ ↦
    (continuousOn_const.mul ((continuousOn_stateI P π j l).mono
      (Icc_subset_Icc ha0 hbT))).mul continuousOn_const

private lemma find_fin_step_cb {N : ℕ} (P : Fin (N + 1) → Prop) (h0 : ¬ P 0)
    (hlast : P (Fin.last N)) : ∃ m : Fin N, ¬ P m.castSucc ∧ P m.succ := by
  classical
  let hex : ∃ k, ∃ hk : k < N + 1, P ⟨k, hk⟩ := ⟨N, Nat.lt_succ_self _, hlast⟩
  let m₀ := Nat.find hex; obtain ⟨hm₀_lt, hP_m₀⟩ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0'
    exact h0 ((Fin.ext (Nat.eq_zero_of_not_pos h0') : (⟨m₀, hm₀_lt⟩ : Fin (N + 1)) = 0) ▸ hP_m₀)
  refine ⟨⟨m₀ - 1, by omega⟩, fun h ↦ Nat.find_min hex (m := m₀ - 1) (by omega) ⟨by omega, h⟩,
    (Fin.ext (by simp; omega) :
      (⟨m₀ - 1, by omega⟩ : Fin N).succ = (⟨m₀, hm₀_lt⟩ : Fin (N + 1))) ▸ hP_m₀⟩

private noncomputable def cumMass_cb (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) (r : Fin (2 ^ P.N + 1)) :
    ℝ := by
  classical
  exact P.ibar j.castSucc +
    ∑ l ∈ Finset.univ.filter (fun l : Fin (2 ^ P.N) ↦ l.val < r.val), π (j, l)

private lemma cumMass_cb_zero (P : GameParams) (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
    (j : Fin P.M) : cumMass_cb P π j 0 = P.ibar j.castSucc := by
  classical
  simp [cumMass_cb]

private lemma cumMass_cb_last (P : GameParams) {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))}
    (hπ : π ∈ DistSet P) (j : Fin P.M) : cumMass_cb P π j (Fin.last (2 ^ P.N)) = P.ibar j.succ := by
  classical
  have hfilt : (Finset.univ.filter fun l : Fin (2 ^ P.N) ↦ l.val < (Fin.last (2 ^ P.N)).val) =
      Finset.univ := by ext l; simp
  simp only [cumMass_cb, hfilt, (mem_distSet_iff.mp hπ).2 j, P.typeMass_def]; ring

private lemma cumMass_cb_succ_sub (P : GameParams) (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    cumMass_cb P π j l.succ - cumMass_cb P π j l.castSucc = π (j, l) := by
  classical
  have hfilt : (Finset.univ.filter fun l' : Fin (2 ^ P.N) ↦ l'.val < l.succ.val) =
      insert l (Finset.univ.filter fun l' : Fin (2 ^ P.N) ↦ l'.val < l.castSucc.val) := by
    ext l'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
  dsimp only [cumMass_cb]; rw [hfilt, Finset.sum_insert (by simp)]; ring

private lemma monotone_cumMass_cb (P : GameParams) {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))}
    (hπ : π ∈ DistSet P) (j : Fin P.M) : Monotone (cumMass_cb P π j) := fun r₁ r₂ hr ↦ by
  classical
  dsimp only [cumMass_cb]
  refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ ↦
    (mem_distSet_iff.mp hπ).1 j l) _
  intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact lt_of_lt_of_le hl hr

public section

/-! ### 1. Measurable Strategy Fibers and Induced Distributions -/

/-- Set of agents of type $j$ playing extreme action $v^l = \mathrm{extremeVec}\ P\ l$ under
strategy profile `prof`. -/
def fiber (P : GameParams) (prof : AdmissibleProfile P)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) : Set ℝ :=
  {i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ) | prof.act i = extremeVec P l}

/-- Definitional expansion of `fiber`. -/
lemma fiber_def (P : GameParams) (prof : AdmissibleProfile P)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    fiber P prof j l =
      {i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ) | prof.act i = extremeVec P l} := by
  rfl

/-- Every type-action fiber is Borel measurable. -/
lemma measurableSet_fiber (P : GameParams) (prof : AdmissibleProfile P)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) : MeasurableSet (fiber P prof j l) := by
  have heq : fiber P prof j l =
      Ico (P.ibar j.castSucc) (P.ibar j.succ) ∩
        ⋂ k : Fin P.N, (fun i ↦ prof.act i k) ⁻¹' {extremeVec P l k} := by
    ext i
    simp [fiber, funext_iff]
  rw [heq]
  refine measurableSet_Ico.inter (MeasurableSet.iInter fun k ↦ ?_)
  exact ((measurable_pi_apply k).comp prof.measurable_act) (measurableSet_singleton _)

/-- Every fiber `fiber P prof j l` is contained in $[0, 1)$. -/
lemma fiber_subset_Ico (P : GameParams) (prof : AdmissibleProfile P)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    fiber P prof j l ⊆ Ico (0 : ℝ) 1 :=
  fun _ hi ↦ P.Ico_ibar_subset_Ico_zero_one j hi.1

/-- Distinct pairs `(j, l)` induce pairwise disjoint fibers. -/
lemma fiber_pairwiseDisjoint (P : GameParams) (prof : AdmissibleProfile P) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin P.M × Fin (2 ^ P.N)))
      (fun p ↦ fiber P prof p.1 p.2) := by
  intro p₁ _ p₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro i hi₁ hi₂
  have hj : p₁.1 = p₂.1 :=
    (P.typeOf_eq_of_mem_Ico p₁.1 hi₁.1).symm.trans (P.typeOf_eq_of_mem_Ico p₂.1 hi₂.1)
  have hl : p₁.2 = p₂.2 :=
    injective_extremeVec P (hi₁.2.symm.trans hi₂.2)
  exact hne (Prod.ext hj hl)

/-- Continuum profile `prof` induces joint strategy distribution `π` when almost every agent
plays an extreme strategy in $\tilde{U}$ and each fiber `fiber P prof j l` has Lebesgue measure
$\pi_{j, l}$. -/
def InducesDist (P : GameParams) (prof : AdmissibleProfile P)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) : Prop :=
  (∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)), prof.act i ∈ ExtremeActionSpace P) ∧
    ∀ (j : Fin P.M) (l : Fin (2 ^ P.N)), volume.real (fiber P prof j l) = π (j, l)

/-- Definitional expansion of `InducesDist`. -/
lemma inducesDist_def (P : GameParams) (prof : AdmissibleProfile P)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    InducesDist P prof π =
      ((∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)), prof.act i ∈ ExtremeActionSpace P) ∧
        ∀ (j : Fin P.M) (l : Fin (2 ^ P.N)), volume.real (fiber P prof j l) = π (j, l)) := by
  rfl

/-- Characterization of `InducesDist`. -/
lemma inducesDist_iff (P : GameParams) (prof : AdmissibleProfile P)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    InducesDist P prof π ↔
      (∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)), prof.act i ∈ ExtremeActionSpace P) ∧
        ∀ (j : Fin P.M) (l : Fin (2 ^ P.N)), volume.real (fiber P prof j l) = π (j, l) := by
  rfl

private lemma union_fiber_ae_eq_Ico (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π) :
    (⋃ p ∈ (Finset.univ : Finset (Fin P.M × Fin (2 ^ P.N))), fiber P prof p.1 p.2)
      =ᵐ[volume] Ico (0 : ℝ) 1 := by
  let U := ⋃ p ∈ (Finset.univ : Finset (Fin P.M × Fin (2 ^ P.N))), fiber P prof p.1 p.2
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun p _ ↦ measurableSet_fiber P prof p.1 p.2
  have hU_sub : U ⊆ Ico (0 : ℝ) 1 := by
    intro i hi
    simp only [U, mem_iUnion, Finset.mem_univ, exists_true_left] at hi
    obtain ⟨p, hp⟩ := hi
    exact fiber_subset_Ico P prof p.1 p.2 hp
  have hdiff_sub : Ico (0 : ℝ) 1 \ U ⊆ {i | prof.act i ∉ ExtremeActionSpace P} := by
    rintro i ⟨hi01, hiU⟩ hExt
    rw [← range_extremeVec P] at hExt
    obtain ⟨l, hl⟩ := hExt
    apply hiU
    simp only [U, mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨(P.typeOf i, l), P.mem_Ico_ibar_typeOf hi01, hl.symm⟩
  have hbad_zero :
      (volume.restrict (Ico (0 : ℝ) 1)) {i | prof.act i ∉ ExtremeActionSpace P} = 0 := by
    rw [← ae_iff]; exact hind.1
  have hdiff_zero : volume (Ico (0 : ℝ) 1 \ U) = 0 := by
    have h1 := measure_mono_null hdiff_sub hbad_zero
    rwa [Measure.restrict_apply (measurableSet_Ico.diff hU_meas),
      inter_eq_left.mpr sdiff_subset] at h1
  have h_not_diff : ∀ᵐ i ∂volume, i ∉ Ico (0 : ℝ) 1 \ U := by
    rw [ae_iff]
    convert hdiff_zero using 2
    ext i
    simp [and_assoc]
  filter_upwards [h_not_diff] with i hi
  exact ⟨fun h ↦ hU_sub h, fun h ↦ by_contra fun hn ↦ hi ⟨h, hn⟩⟩

/-- Any distribution `π` induced by an admissible profile belongs to the product simplex
`DistSet P`. -/
lemma mem_distSet_of_inducesDist (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π) :
    π ∈ DistSet P := by
  rw [mem_distSet_iff]
  refine ⟨fun j l ↦ hind.2 j l ▸ measureReal_nonneg, fun j ↦ ?_⟩
  let Uj := ⋃ l ∈ (Finset.univ : Finset (Fin (2 ^ P.N))), fiber P prof j l
  have hUj_meas : MeasurableSet Uj :=
    Finset.measurableSet_biUnion _ fun l _ ↦ measurableSet_fiber P prof j l
  have hUj_sub : Uj ⊆ Ico (P.ibar j.castSucc) (P.ibar j.succ) := by
    intro i hi
    simp only [Uj, mem_iUnion, Finset.mem_univ, exists_true_left] at hi
    obtain ⟨l, hl⟩ := hi; exact hl.1
  have hdiff_sub : Ico (P.ibar j.castSucc) (P.ibar j.succ) \ Uj ⊆
      {i | prof.act i ∉ ExtremeActionSpace P} := by
    rintro i ⟨hij, hiU⟩ hExt
    rw [← range_extremeVec P] at hExt
    obtain ⟨l, hl⟩ := hExt
    apply hiU
    simp only [Uj, mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨l, hij, hl.symm⟩
  have hbad_zero :
      (volume.restrict (Ico (0 : ℝ) 1)) {i | prof.act i ∉ ExtremeActionSpace P} = 0 := by
    rw [← ae_iff]; exact hind.1
  have hdiff_zero : volume (Ico (P.ibar j.castSucc) (P.ibar j.succ) \ Uj) = 0 := by
    have h1 := measure_mono_null hdiff_sub hbad_zero
    have hsub01 : Ico (P.ibar j.castSucc) (P.ibar j.succ) \ Uj ⊆ Ico (0 : ℝ) 1 :=
      sdiff_subset.trans (P.Ico_ibar_subset_Ico_zero_one j)
    rwa [Measure.restrict_apply (measurableSet_Ico.diff hUj_meas),
      inter_eq_left.mpr hsub01] at h1
  have hae_j : Uj =ᵐ[volume] Ico (P.ibar j.castSucc) (P.ibar j.succ) := by
    have hnd : ∀ᵐ i ∂volume, i ∉ Ico (P.ibar j.castSucc) (P.ibar j.succ) \ Uj := by
      rw [ae_iff]
      convert hdiff_zero using 2
      ext i
      simp [and_assoc]
    filter_upwards [hnd] with i hi
    exact ⟨fun h ↦ hUj_sub h, fun h ↦ by_contra fun hn ↦ hi ⟨h, hn⟩⟩
  have hsum : ∑ l : Fin (2 ^ P.N), volume.real (fiber P prof j l) = volume.real Uj := by
    have hfin : volume (Ico (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    refine (measureReal_biUnion_finset (s := (Finset.univ : Finset (Fin (2 ^ P.N))))
      (f := fun l ↦ fiber P prof j l)
      (fun l₁ _ l₂ _ hne ↦ fiber_pairwiseDisjoint P prof
        (Set.mem_univ (j, l₁)) (Set.mem_univ (j, l₂))
        (fun heq ↦ hne (Prod.mk.inj heq).2))
      (fun l _ ↦ measurableSet_fiber P prof j l)
      (fun l _ ↦ (lt_of_le_of_lt (measure_mono (fiber_subset_Ico P prof j l)) hfin).ne)).symm
  simp_rw [← hind.2 j]
  rw [hsum, measureReal_congr hae_j, Real.volume_real_Ico,
    max_eq_left (sub_nonneg.mpr (P.hibar_strictMono Fin.castSucc_lt_succ).le), ← P.typeMass_def]

/-! ### 2. Continuum-to-Distribution Dynamics and Cost Bridge -/

/-- Whenever `prof` induces `π`, the continuum mean action `meanAction P prof k` equals the
distribution average $\sum_{j, l} \pi_{j, l} v^l_k$. -/
lemma meanAction_eq_of_inducesDist (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π)
    (k : Fin P.N) :
    meanAction P prof k =
      ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), π (j, l) * extremeVec P l k := by
  have hint : IntegrableOn (fun i ↦ prof.act i k) (Ico (0 : ℝ) 1) volume := by
    refine Integrable.of_bound
      ((measurable_pi_apply k).comp prof.measurable_act).aestronglyMeasurable P.u_M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
    have hm := prof.mem_actionSpace i hi k
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans P.hum.le hm.1)]
    exact hm.2
  rw [meanAction_def, ← setIntegral_congr_set (union_fiber_ae_eq_Ico P prof hind),
    integral_biUnion_finset (Finset.univ : Finset (Fin P.M × Fin (2 ^ P.N)))
      (fun p _ ↦ measurableSet_fiber P prof p.1 p.2)
      (fun p _ q _ hne ↦ fiber_pairwiseDisjoint P prof trivial trivial hne)
      (fun p _ ↦ hint.mono_set (fiber_subset_Ico P prof p.1 p.2)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hcongr : ∫ i in fiber P prof j l, prof.act i k =
      ∫ _ in fiber P prof j l, extremeVec P l k :=
    setIntegral_congr_fun (measurableSet_fiber P prof j l) fun i hi ↦ congrFun hi.2 k
  rw [hcongr, setIntegral_const, smul_eq_mul, hind.2 j l]

/-- Whenever `prof` induces `π`, `ubarStep P prof k` equals `ubarStepDist P π k`. -/
lemma ubarStep_eq_ubarStepDist_of_inducesDist (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π)
    (k : Fin P.N) :
    ubarStep P prof k = ubarStepDist P π k := by
  rw [ubarStep_def, ubarStepDist_def, meanAction_eq_of_inducesDist P prof hind k]

/-- Exact continuum-to-distribution ODE identification: if `prof` induces `π` and `(S, I)` solves
`\eqref{individual_dynamics}`, then on every fiber `fiber P prof j l`, `(S i τ, I i τ)` coincides
pointwise with `(stateS P π τ j l, stateI P π τ j l)` for all $\tau \in [0, T]$, `stepPublicDensity`
coincides with `instIfDist`, and `IfStep P prof I k = IfStepDist P π k`. -/
theorem sol_eq_stateS_stateI_of_inducesDist (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I) :
    (∀ (j : Fin P.M) (l : Fin (2 ^ P.N)) (i : ℝ), i ∈ fiber P prof j l →
      ∀ τ ∈ Icc (0 : ℝ) P.T, S i τ = stateS P π τ j l ∧ I i τ = stateI P π τ j l) ∧
    (∀ (k : Fin P.N) (τ : ℝ), τ ∈ Icc (P.t k.castSucc) (P.t k.succ) →
      stepPublicDensity P prof I k τ = instIfDist P π k τ) ∧
    (∀ k : Fin P.N, IfStep P prof I k = IfStepDist P π k) := by
  have hπ : π ∈ DistSet P := mem_distSet_of_inducesDist P prof hind
  have hbounds := invariant_unit_simplex_of_isIndividualDynamicsSol P prof hsol
  obtain ⟨hinit, hcont, hmeas, _, _, hderiv⟩ := (isIndividualDynamicsSol_iff P prof S I).mp hsol
  have huM_pos : 0 < P.u_M := lt_trans P.hum P.hu_lt
  have hae_union := union_fiber_ae_eq_Ico P prof hind
  let d : ℝ → ℝ → ℝ := fun i t ↦
    ∑ p : Fin P.M × Fin (2 ^ P.N), (fiber P prof p.1 p.2).indicator
      (fun a ↦ |S a t - stateS P π t p.1 p.2| + |I a t - stateI P π t p.1 p.2|) i
  have hd_nonneg : ∀ i t, 0 ≤ d i t := fun i t ↦ Finset.sum_nonneg fun p _ ↦ by
    by_cases hp : i ∈ fiber P prof p.1 p.2
    · rw [indicator_of_mem hp]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    · rw [indicator_of_notMem hp]
  have hd_on_fiber : ∀ j l i t, i ∈ fiber P prof j l →
      d i t = |S i t - stateS P π t j l| + |I i t - stateI P π t j l| := fun j l i t hi ↦ by
    dsimp only [d]
    rw [Finset.sum_eq_single (j, l)]
    · rw [indicator_of_mem hi]
    · intro q _ hne
      have hdisj := fiber_pairwiseDisjoint P prof trivial trivial hne
      exact indicator_of_notMem (Set.disjoint_right.mp hdisj hi) _
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have hd_off_fiber : ∀ i t, (∀ j l, i ∉ fiber P prof j l) → d i t = 0 := fun i t hno ↦ by
    dsimp only [d]
    exact Finset.sum_eq_zero fun p _ ↦ indicator_of_notMem (hno p.1 p.2) _
  have hd_le_four : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) P.T, d i t ≤ 4 := by
    intro i hi t ht
    by_cases hex : ∃ j l, i ∈ fiber P prof j l
    · obtain ⟨j, l, hij⟩ := hex
      rw [hd_on_fiber j l i t hij]
      have hb := hbounds i hi t ht
      have hS0 := stateS_nonneg P hπ ht j l
      have hS1 := stateS_le_one P hπ ht j l
      have hI0 := stateI_nonneg P hπ ht j l
      have hI1 := stateI_le_one P hπ ht j l
      have hS : |S i t - stateS P π t j l| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hb.1, hb.2.1, hb.2.2]
      have hI : |I i t - stateI P π t j l| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hb.1, hb.2.1, hb.2.2]
      linarith
    · push Not at hex; rw [hd_off_fiber i t hex]; norm_num
  have hd_meas : ∀ t ∈ Icc (0 : ℝ) P.T, Measurable (fun i ↦ d i t) := fun t ht ↦ by
    refine Finset.measurable_sum Finset.univ fun p _ ↦ Measurable.indicator ?_
      (measurableSet_fiber P prof p.1 p.2)
    exact (measurable_norm.comp ((hmeas t ht).1.sub measurable_const)).add
      (measurable_norm.comp ((hmeas t ht).2.sub measurable_const))
  have hd_cont : ∀ i ∈ Ico (0 : ℝ) 1, ContinuousOn (fun t ↦ d i t) (Icc (0 : ℝ) P.T) := by
    intro i hi
    by_cases hex : ∃ j l, i ∈ fiber P prof j l
    · obtain ⟨j, l, hij⟩ := hex
      have heq : EqOn (fun t ↦ d i t)
          (fun t ↦ |S i t - stateS P π t j l| + |I i t - stateI P π t j l|) (Icc (0 : ℝ) P.T) :=
        fun t _ ↦ hd_on_fiber j l i t hij
      exact (((((hcont i hi).1.sub (continuousOn_stateS P π j l)).abs).add
        (((hcont i hi).2.sub (continuousOn_stateI P π j l)).abs))).congr heq
    · push Not at hex
      exact continuousOn_const.congr fun t _ ↦ hd_off_fiber i t hex
  have hstep : ∀ (k : Fin P.N),
      (∀ (j : Fin P.M) (l : Fin (2 ^ P.N)) (i : ℝ), i ∈ fiber P prof j l →
        S i (P.t k.castSucc) = stateS P π (P.t k.castSucc) j l ∧
        I i (P.t k.castSucc) = stateI P π (P.t k.castSucc) j l) →
      (∀ (j : Fin P.M) (l : Fin (2 ^ P.N)) (i : ℝ), i ∈ fiber P prof j l →
        ∀ t ∈ Icc (P.t k.castSucc) (P.t k.succ),
          S i t = stateS P π t j l ∧ I i t = stateI P π t j l) ∧
      (∀ s ∈ Icc (P.t k.castSucc) (P.t k.succ),
        stepPublicDensity P prof I k s = instIfDist P π k s) := by
    intro k hstart
    let a := P.t k.castSucc
    let b := P.t k.succ
    have hab : a ≤ b := le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)
    have ha0 : 0 ≤ a := by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
    have hbT : b ≤ P.T := by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
    have hab0T : Icc a b ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT
    let D : ℝ → ℝ := fun t ↦ ∫ i in Ico (0 : ℝ) 1, d i t
    have hD_cont : ContinuousOn D (Icc a b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
      refine tendsto_integral_filter_of_norm_le_const
        (Eventually.of_forall fun s : Icc a b ↦ (hd_meas s.1 (hab0T s.2)).aestronglyMeasurable)
        ⟨4, Eventually.of_forall fun s : Icc a b ↦ ?_⟩ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
        rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg i s.1)]
        exact hd_le_four i hi s.1 (hab0T s.2)
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
        exact (continuousOn_iff_continuous_domRestrict.mp
          ((hd_cont i hi).mono hab0T)).continuousAt
    have h_diff_le : ∀ s ∈ Icc a b,
        |stepPublicDensity P prof I k s - instIfDist P π k s| ≤ D s := by
      intro s hs
      have hs0T : s ∈ Icc (0 : ℝ) P.T := hab0T hs
      have hint_I : IntegrableOn (fun i ↦ I i s * prof.act i k) (Ico (0 : ℝ) 1) volume :=
        integrableOn_I_mul_act P prof hsol hs0T k
      have hint_d : IntegrableOn (fun i ↦ d i s) (Ico (0 : ℝ) 1) volume := by
        refine Integrable.of_bound (hd_meas s hs0T).aestronglyMeasurable 4 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
        rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg i s)]
        exact hd_le_four i hi s hs0T
      have hsp_sum : stepPublicDensity P prof I k s =
          ∑ p : Fin P.M × Fin (2 ^ P.N),
            ∫ i in fiber P prof p.1 p.2, I i s * extremeVec P p.2 k := by
        rw [stepPublicDensity_def, ← setIntegral_congr_set hae_union,
          integral_biUnion_finset (Finset.univ : Finset (Fin P.M × Fin (2 ^ P.N)))
            (fun p _ ↦ measurableSet_fiber P prof p.1 p.2)
            (fun p _ q _ hne ↦ fiber_pairwiseDisjoint P prof trivial trivial hne)
            (fun p _ ↦ hint_I.mono_set (fiber_subset_Ico P prof p.1 p.2))]
        refine Finset.sum_congr rfl fun p _ ↦
          setIntegral_congr_fun (measurableSet_fiber P prof p.1 p.2) fun i hi ↦ ?_
        rw [congrFun hi.2 k]
      have hinst_sum : instIfDist P π k s =
          ∑ p : Fin P.M × Fin (2 ^ P.N),
            ∫ _ in fiber P prof p.1 p.2, stateI P π s p.1 p.2 * extremeVec P p.2 k := by
        rw [instIfDist_def,
          ← Fintype.sum_prod_type (f := fun p : Fin P.M × Fin (2 ^ P.N) ↦
            π p * stateI P π s p.1 p.2 * extremeVec P p.2 k)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [setIntegral_const, smul_eq_mul, hind.2 p.1 p.2]; ring
      have hD_sum : D s =
          ∑ p : Fin P.M × Fin (2 ^ P.N), ∫ i in fiber P prof p.1 p.2, d i s := by
        dsimp only [D]
        rw [← setIntegral_congr_set hae_union,
          integral_biUnion_finset (Finset.univ : Finset (Fin P.M × Fin (2 ^ P.N)))
            (fun p _ ↦ measurableSet_fiber P prof p.1 p.2)
            (fun p _ q _ hne ↦ fiber_pairwiseDisjoint P prof trivial trivial hne)
            (fun p _ ↦ hint_d.mono_set (fiber_subset_Ico P prof p.1 p.2))]
      rw [hsp_sum, hinst_sum, ← Finset.sum_sub_distrib, hD_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      have hfib_int1 : IntegrableOn (fun i ↦ I i s * extremeVec P p.2 k)
          (fiber P prof p.1 p.2) volume := by
        refine (hint_I.mono_set (fiber_subset_Ico P prof p.1 p.2)).congr_fun ?_
          (measurableSet_fiber P prof p.1 p.2)
        intro i hi; exact congrArg (I i s * ·) (congrFun hi.2 k)
      have hfib_int2 : IntegrableOn (fun _ ↦ stateI P π s p.1 p.2 * extremeVec P p.2 k)
          (fiber P prof p.1 p.2) volume :=
        integrableOn_const (by
          exact (lt_of_le_of_lt (measure_mono (fiber_subset_Ico P prof p.1 p.2))
            (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne)
      rw [← integral_sub hfib_int1 hfib_int2]
      refine abs_integral_le_integral_abs.trans ?_
      refine setIntegral_mono_on (hfib_int1.sub hfib_int2).abs
        (hint_d.mono_set (fiber_subset_Ico P prof p.1 p.2))
        (measurableSet_fiber P prof p.1 p.2) fun i hi ↦ ?_
      rw [hd_on_fiber p.1 p.2 i s hi,
        show I i s * extremeVec P p.2 k - stateI P π s p.1 p.2 * extremeVec P p.2 k =
          (I i s - stateI P π s p.1 p.2) * extremeVec P p.2 k by ring,
        abs_mul, abs_of_pos (extremeVec_pos P p.2 k)]
      nlinarith [extremeVec_le_one P p.2 k, abs_nonneg (I i s - stateI P π s p.1 p.2),
        abs_nonneg (S i s - stateS P π s p.1 p.2)]
    let C₀ : ℝ := 2 * P.r * P.u_M + satBound P
    let C₁ : ℝ := 2 * P.r * P.u_M
    have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; nlinarith [satBound_pos P, P.hr, huM_pos]
    have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; nlinarith [P.hr, huM_pos]
    have hIf_diff_cont : ContinuousOn
        (fun s ↦ |stepPublicDensity P prof I k s - instIfDist P π k s|) (Icc a b) :=
      ((continuousOn_stepPublicDensity P prof hsol k).sub
        (continuousOn_instIfDist_cb P π k)).abs
    have h_point_step : ∀ i ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc a b,
        d i t ≤ ∫ s in a..t,
          (C₀ * d i s + C₁ * |stepPublicDensity P prof I k s - instIfDist P π k s|) := by
      intro i hi t ht
      by_cases hex : ∃ j l, i ∈ fiber P prof j l
      · obtain ⟨j, l, hij⟩ := hex
        have hj_eq : P.typeOf i = j := P.typeOf_eq_of_mem_Ico j hij.1
        have hα_eq : P.αAgent i = P.α j := by change P.α (P.typeOf i) = P.α j; rw [hj_eq]
        have hact_eq : prof.act i k = extremeVec P l k := congrFun hij.2 k
        have ht_sub0T : Icc a t ⊆ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 (le_trans ht.2 hbT)
        have ht_subab : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
        have hfS_cont : ContinuousOn
            (fun s ↦ -P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
              (-P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s)) (Icc a t) :=
          ((continuousOn_const.mul ((hcont i hi).1.mono ht_sub0T)).mul
            ((continuousOn_stepPublicDensity P prof hsol k).mono ht_subab)).sub
            ((continuousOn_const.mul ((continuousOn_stateS P π j l).mono ht_sub0T)).mul
              ((continuousOn_instIfDist_cb P π k).mono ht_subab))
        have hfI_cont : ContinuousOn
            (fun s ↦ (P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
              P.αAgent i * I i s) -
              (P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s -
                P.α j * stateI P π s j l)) (Icc a t) :=
          (((continuousOn_const.mul ((hcont i hi).1.mono ht_sub0T)).mul
            ((continuousOn_stepPublicDensity P prof hsol k).mono ht_subab)).sub
            (continuousOn_const.mul ((hcont i hi).2.mono ht_sub0T))).sub
            (((continuousOn_const.mul ((continuousOn_stateS P π j l).mono ht_sub0T)).mul
              ((continuousOn_instIfDist_cb P π k).mono ht_subab)).sub
              (continuousOn_const.mul ((continuousOn_stateI P π j l).mono ht_sub0T)))
        have hS_sub : S i t - stateS P π t j l =
            ∫ s in a..t, (-P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
              (-P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s)) := by
          have hs0 := (hstart j l i hij).1
          rw [show S i t - stateS P π t j l =
              (S i t - stateS P π t j l) - (S i a - stateS P π a j l) by dsimp [a]; linarith]
          refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
            (((hcont i hi).1.mono ht_sub0T).sub ((continuousOn_stateS P π j l).mono ht_sub0T))
            (fun s hs ↦ ?_) (hfS_cont.intervalIntegrable_of_Icc ht.1)).symm
          have hs_ab := Ioo_subset_Ioo le_rfl ht.2 hs
          have hd1 := (hderiv k i hi s hs_ab).1
          rw [infectedPublicDensity_eqOn_Ioo P prof I k hs_ab] at hd1
          have hd2 := (hasDerivWithinAt_stateS P hπ k j l (Ioo_subset_Icc_self hs_ab)).hasDerivAt
            (Icc_mem_nhds hs_ab.1 hs_ab.2)
          convert hd1.sub hd2 using 2
          ring
        have hI_sub : I i t - stateI P π t j l =
            ∫ s in a..t, ((P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
              P.αAgent i * I i s) -
              (P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s -
                P.α j * stateI P π s j l)) := by
          have hi0 := (hstart j l i hij).2
          rw [show I i t - stateI P π t j l =
              (I i t - stateI P π t j l) - (I i a - stateI P π a j l) by dsimp [a]; linarith]
          refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
            (((hcont i hi).2.mono ht_sub0T).sub ((continuousOn_stateI P π j l).mono ht_sub0T))
            (fun s hs ↦ ?_) (hfI_cont.intervalIntegrable_of_Icc ht.1)).symm
          have hs_ab := Ioo_subset_Ioo le_rfl ht.2 hs
          have hd1 := (hderiv k i hi s hs_ab).2
          rw [infectedPublicDensity_eqOn_Ioo P prof I k hs_ab] at hd1
          have hd2 := (hasDerivWithinAt_stateI P hπ k j l (Ioo_subset_Icc_self hs_ab)).hasDerivAt
            (Icc_mem_nhds hs_ab.1 hs_ab.2)
          convert hd1.sub hd2 using 2
          ring
        have hrhs_cont : ContinuousOn
            (fun s ↦ C₀ * d i s +
              C₁ * |stepPublicDensity P prof I k s - instIfDist P π k s|) (Icc a t) :=
          (continuousOn_const.mul ((hd_cont i hi).mono
              (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).add
            (continuousOn_const.mul (hIf_diff_cont.mono ht_subab))
        rw [hd_on_fiber j l i t hij]
        have h_absS : |S i t - stateS P π t j l| ≤
            ∫ s in a..t, |-P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
              (-P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s)| := by
          rw [hS_sub]; exact intervalIntegral.abs_integral_le_integral_abs ht.1
        have h_absI : |I i t - stateI P π t j l| ≤
            ∫ s in a..t, |(P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
              P.αAgent i * I i s) -
              (P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s -
                P.α j * stateI P π s j l)| := by
          rw [hI_sub]; exact intervalIntegral.abs_integral_le_integral_abs ht.1
        calc
          |S i t - stateS P π t j l| + |I i t - stateI P π t j l|
            ≤ (∫ s in a..t, |-P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                  (-P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s)|) +
              (∫ s in a..t, |(P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                  P.αAgent i * I i s) -
                  (P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s -
                    P.α j * stateI P π s j l)|) := add_le_add h_absS h_absI
          _ = ∫ s in a..t, (|-P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                  (-P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s)| +
                |(P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                  P.αAgent i * I i s) -
                  (P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s -
                    P.α j * stateI P π s j l)|) :=
              (intervalIntegral.integral_add
                (hfS_cont.abs.intervalIntegrable_of_Icc ht.1)
                (hfI_cont.abs.intervalIntegrable_of_Icc ht.1)).symm
          _ ≤ ∫ s in a..t, (C₀ * d i s +
                C₁ * |stepPublicDensity P prof I k s - instIfDist P π k s|) := by
            refine intervalIntegral.integral_mono_on ht.1
              ((hfS_cont.abs.add hfI_cont.abs).intervalIntegrable_of_Icc ht.1)
              (hrhs_cont.intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
            have hs0T : s ∈ Icc (0 : ℝ) P.T := ht_sub0T hs
            have hs_ab : s ∈ Icc a b := ht_subab hs
            have hSb := hbounds i hi s hs0T
            have hub := prof.mem_actionSpace i hi k
            have hIf_dist_nn : 0 ≤ instIfDist P π k s := by
              rw [instIfDist_def]
              exact Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun l' _ ↦
                mul_nonneg (mul_nonneg ((mem_distSet_iff.mp hπ).1 j' l')
                  (stateI_nonneg P hπ hs0T j' l')) (extremeVec_pos P l' k).le
            have hIf_dist_le : instIfDist P π k s ≤ 1 := by
              rw [instIfDist_def]
              calc ∑ j' : Fin P.M, ∑ l' : Fin (2 ^ P.N),
                    π (j', l') * stateI P π s j' l' * extremeVec P l' k
                  ≤ ∑ j' : Fin P.M, ∑ l' : Fin (2 ^ P.N), π (j', l') := by
                    refine Finset.sum_le_sum fun j' _ ↦ Finset.sum_le_sum fun l' _ ↦ ?_
                    have h1 : stateI P π s j' l' * extremeVec P l' k ≤ 1 := by
                      nlinarith [stateI_nonneg P hπ hs0T j' l', stateI_le_one P hπ hs0T j' l',
                        extremeVec_pos P l' k, extremeVec_le_one P l' k]
                    nlinarith [(mem_distSet_iff.mp hπ).1 j' l']
                _ = 1 := by simp_rw [(mem_distSet_iff.mp hπ).2, P.sum_typeMass]
            have h_prod :
                |P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                  P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s| ≤
                P.r * P.u_M * (|S i s - stateS P π s j l| +
                  |stepPublicDensity P prof I k s - instIfDist P π k s|) := by
              rw [hact_eq, show P.r * extremeVec P l k * S i s * stepPublicDensity P prof I k s -
                  P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s =
                  P.r * extremeVec P l k *
                    (S i s * (stepPublicDensity P prof I k s - instIfDist P π k s) +
                      (S i s - stateS P π s j l) * instIfDist P π k s) by ring,
                abs_mul, abs_of_pos (mul_pos P.hr (extremeVec_pos P l k))]
              have htri : |S i s * (stepPublicDensity P prof I k s - instIfDist P π k s) +
                    (S i s - stateS P π s j l) * instIfDist P π k s| ≤
                  |S i s - stateS P π s j l| +
                    |stepPublicDensity P prof I k s - instIfDist P π k s| := by
                calc
                  |S i s * (stepPublicDensity P prof I k s - instIfDist P π k s) +
                      (S i s - stateS P π s j l) * instIfDist P π k s|
                    ≤ |S i s| * |stepPublicDensity P prof I k s - instIfDist P π k s| +
                        |S i s - stateS P π s j l| * |instIfDist P π k s| := by
                      simpa only [abs_mul] using abs_add_le
                        (S i s * (stepPublicDensity P prof I k s - instIfDist P π k s))
                        ((S i s - stateS P π s j l) * instIfDist P π k s)
                  _ ≤ 1 * |stepPublicDensity P prof I k s - instIfDist P π k s| +
                        |S i s - stateS P π s j l| * 1 := by
                      rw [abs_of_nonneg hSb.1, abs_of_nonneg hIf_dist_nn]
                      nlinarith [hSb.2.2, abs_nonneg (S i s - stateS P π s j l),
                        abs_nonneg (stepPublicDensity P prof I k s - instIfDist P π k s)]
                  _ = _ := by ring
              exact mul_le_mul (mul_le_mul_of_nonneg_left (extremeVec_le_u_M P l k) P.hr.le) htri
                (abs_nonneg _) (mul_nonneg P.hr.le huM_pos.le)
            have h_neg_prod :
                |-P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                  (-P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s)| ≤
                P.r * P.u_M * (|S i s - stateS P π s j l| +
                  |stepPublicDensity P prof I k s - instIfDist P π k s|) := by
              rw [show -P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                  (-P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s) =
                  -(P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                    P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s) by ring,
                abs_neg]
              exact h_prod
            have h_term2 :
                |(P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                  P.αAgent i * I i s) -
                  (P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s -
                    P.α j * stateI P π s j l)| ≤
                P.r * P.u_M * (|S i s - stateS P π s j l| +
                  |stepPublicDensity P prof I k s - instIfDist P π k s|) +
                  satBound P * |I i s - stateI P π s j l| := by
              rw [hα_eq, show (P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                    P.α j * I i s) -
                  (P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s -
                    P.α j * stateI P π s j l) =
                  (P.r * prof.act i k * S i s * stepPublicDensity P prof I k s -
                    P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s) -
                    P.α j * (I i s - stateI P π s j l) by ring]
              refine (abs_sub _ _).trans (add_le_add h_prod ?_)
              rw [abs_mul, abs_of_pos (P.hα_pos j)]
              exact mul_le_mul_of_nonneg_right (α_le_satBound P j) (abs_nonneg _)
            rw [hd_on_fiber j l i s hij]
            have hlin : C₀ * (|S i s - stateS P π s j l| + |I i s - stateI P π s j l|) +
                C₁ * |stepPublicDensity P prof I k s - instIfDist P π k s| =
                P.r * P.u_M * (|S i s - stateS P π s j l| +
                  |stepPublicDensity P prof I k s - instIfDist P π k s|) +
                (P.r * P.u_M * (|S i s - stateS P π s j l| +
                  |stepPublicDensity P prof I k s - instIfDist P π k s|) +
                  satBound P * |I i s - stateI P π s j l|) +
                satBound P * |S i s - stateS P π s j l| +
                (2 * P.r * P.u_M) * |I i s - stateI P π s j l| := by
              dsimp only [C₀, C₁]; ring
            have hsat_nn : 0 ≤ satBound P * |S i s - stateS P π s j l| :=
              mul_nonneg (satBound_pos P).le (abs_nonneg _)
            have h2_nn : 0 ≤ (2 * P.r * P.u_M) * |I i s - stateI P π s j l| :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.hr.le) huM_pos.le)
                (abs_nonneg _)
            linarith [h_neg_prod, h_term2]
      · push Not at hex
        rw [hd_off_fiber i t hex]
        exact intervalIntegral.integral_nonneg ht.1 fun s _ ↦
          add_nonneg (mul_nonneg hC₀_nn (hd_nonneg i s)) (mul_nonneg hC₁_nn (abs_nonneg _))
    have hD_gronwall : ∀ t ∈ Icc a b, D t ≤ (C₀ + C₁) * ∫ s in a..t, D s := by
      intro t ht
      have ht0T : t ∈ Icc (0 : ℝ) P.T := hab0T ht
      have h_int_d : IntegrableOn (fun i ↦ d i t) (Ico (0 : ℝ) 1) volume := by
        refine Integrable.of_bound (hd_meas t ht0T).aestronglyMeasurable 4 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
        rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg i t)]
        exact hd_le_four i hi t ht0T
      let G : ℝ → ℝ → ℝ := fun i s ↦ (Ico (0 : ℝ) 1).indicator
        (fun j_i ↦ C₀ * d j_i s +
          C₁ * |stepPublicDensity P prof I k s - instIfDist P π k s|) i
      have hG_meas_i : ∀ s ∈ Icc a t, Measurable (fun i ↦ G i s) := fun s hs ↦
        ((measurable_const.mul (hd_meas s (hab0T (Icc_subset_Icc le_rfl ht.2 hs)))).add
          measurable_const).indicator measurableSet_Ico
      have hG_cont_s : ∀ i : ℝ, ContinuousOn (fun s ↦ G i s) (Icc a t) := fun i ↦ by
        by_cases hi : i ∈ Ico (0 : ℝ) 1
        · refine ((continuousOn_const.mul ((hd_cont i hi).mono
              (Icc_subset_Icc ha0 (le_trans ht.2 hbT)))).add
            (continuousOn_const.mul
              (hIf_diff_cont.mono (Icc_subset_Icc le_rfl ht.2)))).congr fun s _ ↦
            indicator_of_mem hi _
        · exact continuousOn_const.congr fun s _ ↦ indicator_of_notMem hi _
      have hG_sub_meas := measurable_caratheodory_Icc ht.1 hG_meas_i hG_cont_s
      let clamp : ℝ → Icc a t := fun s ↦
        ⟨max a (min t s), le_max_left _ _, max_le ht.1 (min_le_left _ _)⟩
      have hclamp_meas : Measurable clamp :=
        (measurable_const.max (measurable_const.min measurable_id)).subtype_mk
      let Gext : ℝ × ℝ → ℝ := fun p ↦ G p.1 (clamp p.2).1
      have hGext_meas : Measurable Gext :=
        hG_sub_meas.comp (measurable_fst.prodMk (hclamp_meas.comp measurable_snd))
      have hGext_eq : ∀ p : ℝ × ℝ, p.2 ∈ Icc a t → Gext p = G p.1 p.2 := fun p hs ↦ by
        dsimp only [Gext, clamp]; rw [min_eq_right hs.2, max_eq_right hs.1]
      have hG_prod_int : Integrable Gext
          ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Icc a t))) := by
        have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ico]⟩
        have : IsFiniteMeasure (volume.restrict (Icc a t)) := ⟨by simp [Real.volume_Icc]⟩
        refine Integrable.of_bound hGext_meas.aestronglyMeasurable (C₀ * 4 + C₁ * 2) ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Icc)] with p hp
        have hs_ab := Icc_subset_Icc le_rfl ht.2 hp.2
        have hs0T := hab0T hs_ab
        have hIf1_b : |stepPublicDensity P prof I k p.2| ≤ 1 := by
          have hnn : 0 ≤ stepPublicDensity P prof I k p.2 := by
            rw [stepPublicDensity_def]
            exact setIntegral_nonneg measurableSet_Ico fun a ha ↦
              mul_nonneg (hbounds a ha p.2 hs0T).2.1
                (le_trans P.hum.le (prof.mem_actionSpace a ha k).1)
          rw [abs_of_nonneg hnn, stepPublicDensity_def]
          calc ∫ a in Ico (0 : ℝ) 1, I a p.2 * prof.act a k
              ≤ ∫ _ in Ico (0 : ℝ) 1, (1 : ℝ) := by
                refine setIntegral_mono_on (integrableOn_I_mul_act P prof hsol hs0T k)
                  (integrableOn_const (by simp [Real.volume_Ico])) measurableSet_Ico fun a ha ↦ ?_
                have hIb := hbounds a ha p.2 hs0T
                have hub := prof.mem_actionSpace a ha k
                nlinarith [P.huM]
            _ = 1 := by simp [Measure.real, Real.volume_Ico]
        have hIf2_b : |instIfDist P π k p.2| ≤ 1 := by
          have hnn : 0 ≤ instIfDist P π k p.2 := by
            rw [instIfDist_def]
            exact Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun l' _ ↦
              mul_nonneg (mul_nonneg ((mem_distSet_iff.mp hπ).1 j' l')
                (stateI_nonneg P hπ hs0T j' l')) (extremeVec_pos P l' k).le
          rw [abs_of_nonneg hnn, instIfDist_def]
          calc ∑ j' : Fin P.M, ∑ l' : Fin (2 ^ P.N),
                π (j', l') * stateI P π p.2 j' l' * extremeVec P l' k
              ≤ ∑ j' : Fin P.M, ∑ l' : Fin (2 ^ P.N), π (j', l') :=
                Finset.sum_le_sum fun j' _ ↦ Finset.sum_le_sum fun l' _ ↦ by
                  have h1 : stateI P π p.2 j' l' * extremeVec P l' k ≤ 1 := by
                    nlinarith [stateI_nonneg P hπ hs0T j' l', stateI_le_one P hπ hs0T j' l',
                      extremeVec_pos P l' k, extremeVec_le_one P l' k]
                  nlinarith [(mem_distSet_iff.mp hπ).1 j' l']
            _ = 1 := by simp_rw [(mem_distSet_iff.mp hπ).2, P.sum_typeMass]
        have hdiff_b : |stepPublicDensity P prof I k p.2 - instIfDist P π k p.2| ≤ 2 := by
          exact (abs_sub _ _).trans (by linarith)
        rw [hGext_eq p hp.2]
        dsimp only [G]
        rw [indicator_of_mem hp.1, Real.norm_eq_abs, abs_of_nonneg (add_nonneg
          (mul_nonneg hC₀_nn (hd_nonneg p.1 p.2)) (mul_nonneg hC₁_nn (abs_nonneg _)))]
        nlinarith [hd_le_four p.1 hp.1 p.2 hs0T]
      have h_int_G_eq : ∀ i : ℝ, (∫ s in a..t, G i s) = ∫ s in Icc a t, Gext (i, s) := fun i ↦ by
        rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ (hGext_eq (i, s) hs).symm
      have h_swap : (∫ i in Ico (0 : ℝ) 1, ∫ s in a..t, G i s) =
          ∫ s in a..t, ∫ i in Ico (0 : ℝ) 1, G i s := by
        calc (∫ i in Ico (0 : ℝ) 1, ∫ s in a..t, G i s)
            = ∫ i in Ico (0 : ℝ) 1, ∫ s in Icc a t, Gext (i, s) :=
              setIntegral_congr_fun measurableSet_Ico fun i _ ↦ h_int_G_eq i
          _ = ∫ s in Icc a t, ∫ i in Ico (0 : ℝ) 1, Gext (i, s) :=
              MeasureTheory.integral_integral_swap hG_prod_int
          _ = ∫ s in Icc a t, ∫ i in Ico (0 : ℝ) 1, G i s :=
              setIntegral_congr_fun measurableSet_Icc fun s hs ↦
                setIntegral_congr_fun measurableSet_Ico fun i _ ↦ hGext_eq (i, s) hs
          _ = ∫ s in a..t, ∫ i in Ico (0 : ℝ) 1, G i s := by
              rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
      have h_inner : ∀ s ∈ Icc a t, (∫ i in Ico (0 : ℝ) 1, G i s) ≤ (C₀ + C₁) * D s := by
        intro s hs
        have hs0T : s ∈ Icc (0 : ℝ) P.T := hab0T (Icc_subset_Icc le_rfl ht.2 hs)
        have h_int_ds : IntegrableOn (fun i ↦ d i s) (Ico (0 : ℝ) 1) volume := by
          refine Integrable.of_bound (hd_meas s hs0T).aestronglyMeasurable 4 ?_
          filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
          rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg i s)]
          exact hd_le_four i hi s hs0T
        rw [setIntegral_congr_fun measurableSet_Ico (fun i hi ↦ indicator_of_mem hi _),
          integral_add (h_int_ds.const_mul C₀) (integrableOn_const (by simp [Real.volume_Ico])),
          integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ico]
        simp only [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
        have hIf_le := h_diff_le s (Icc_subset_Icc le_rfl ht.2 hs)
        dsimp only [D]; nlinarith
      have h_lhs_int : IntegrableOn (fun i ↦ ∫ s in a..t, G i s) (Ico (0 : ℝ) 1) volume := by
        rw [integrableOn_congr_fun (fun i _ ↦ h_int_G_eq i) measurableSet_Ico]
        exact hG_prod_int.integral_prod_left
      calc D t ≤ ∫ i in Ico (0 : ℝ) 1, ∫ s in a..t, G i s := by
            refine setIntegral_mono_on h_int_d h_lhs_int measurableSet_Ico fun i hi ↦ ?_
            rw [intervalIntegral.integral_congr fun s _ ↦ indicator_of_mem hi _]
            exact h_point_step i hi t ht
        _ = ∫ s in a..t, ∫ i in Ico (0 : ℝ) 1, G i s := h_swap
        _ ≤ ∫ s in a..t, (C₀ + C₁) * D s := by
            refine intervalIntegral.integral_mono_on ht.1 ?_
              (((hD_cont.mono (Icc_subset_Icc le_rfl ht.2)).const_mul
                (C₀ + C₁)).intervalIntegrable_of_Icc ht.1) h_inner
            have h_outer : EqOn (fun s ↦ ∫ i in Ico (0 : ℝ) 1, G i s)
                (fun s ↦ ∫ i in Ico (0 : ℝ) 1, Gext (i, s)) (Icc a t) :=
              fun s hs ↦ setIntegral_congr_fun measurableSet_Ico fun i _ ↦ (hGext_eq (i, s) hs).symm
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1,
              ← integrableOn_Icc_iff_integrableOn_Ioc,
              integrableOn_congr_fun h_outer measurableSet_Icc]
            exact hG_prod_int.integral_prod_right
        _ = (C₀ + C₁) * ∫ s in a..t, D s := intervalIntegral.integral_const_mul _ _
    have hD_zero : ∀ t ∈ Icc a b, D t = 0 :=
      gronwall_integral_eq_zero hab (add_nonneg hC₀_nn hC₁_nn) hD_cont
        (fun t _ ↦ setIntegral_nonneg measurableSet_Ico fun i _ ↦ hd_nonneg i t) hD_gronwall
    have hIf_eq :
        ∀ s ∈ Icc a b, stepPublicDensity P prof I k s = instIfDist P π k s := fun s hs ↦ by
      have hle := h_diff_le s hs; rw [hD_zero s hs] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    refine ⟨fun j l i hij t ht ↦ ?_, hIf_eq⟩
    have hi : i ∈ Ico (0 : ℝ) 1 := fiber_subset_Ico P prof j l hij
    have hd_ind_gronwall : ∀ τ ∈ Icc a b, d i τ ≤ C₀ * ∫ s in a..τ, d i s := fun τ hτ ↦ by
      calc d i τ ≤ ∫ s in a..τ,
              (C₀ * d i s + C₁ * |stepPublicDensity P prof I k s - instIfDist P π k s|) :=
            h_point_step i hi τ hτ
        _ = ∫ s in a..τ, C₀ * d i s := by
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            have hs_ab := Icc_subset_Icc le_rfl hτ.2 (uIcc_of_le hτ.1 ▸ hs)
            rw [hIf_eq s hs_ab, sub_self, abs_zero, mul_zero, add_zero]
        _ = C₀ * ∫ s in a..τ, d i s := intervalIntegral.integral_const_mul _ _
    have h0 := gronwall_integral_eq_zero hab hC₀_nn ((hd_cont i hi).mono hab0T)
      (fun τ _ ↦ hd_nonneg i τ) hd_ind_gronwall t ht
    rw [hd_on_fiber j l i t hij] at h0
    have hS0 : |S i t - stateS P π t j l| = 0 := by
      linarith [abs_nonneg (S i t - stateS P π t j l), abs_nonneg (I i t - stateI P π t j l)]
    have hI0 : |I i t - stateI P π t j l| = 0 := by
      linarith [abs_nonneg (S i t - stateS P π t j l), abs_nonneg (I i t - stateI P π t j l)]
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hS0), sub_eq_zero.mp (abs_eq_zero.mp hI0)⟩
  have hgrid : ∀ (n : ℕ) (hn : n ≤ P.N) (j : Fin P.M) (l : Fin (2 ^ P.N)) (i : ℝ),
      i ∈ fiber P prof j l → ∀ τ ∈ Icc (0 : ℝ) (P.t ⟨n, Nat.lt_succ_of_le hn⟩),
        S i τ = stateS P π τ j l ∧ I i τ = stateI P π τ j l := by
    intro n
    induction n with
    | zero =>
      intro hn j l i hij τ hτ
      have ht0 : P.t ⟨0, Nat.lt_succ_of_le hn⟩ = 0 := P.ht0
      rw [ht0] at hτ
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      have hi01 := fiber_subset_Ico P prof j l hij
      have htype : P.typeOf i = j := P.typeOf_eq_of_mem_Ico j hij.1
      rw [(hinit i hi01).1, (hinit i hi01).2, stateS_zero, stateI_zero]
      change P.S0 (P.typeOf i) = P.S0 j ∧ P.I0 (P.typeOf i) = P.I0 j
      rw [htype]; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro hn j l i hij τ hτ
      have hn' : n ≤ P.N := Nat.le_of_succ_le hn
      let kn : Fin P.N := ⟨n, hn⟩
      by_cases hle : τ ≤ P.t kn.castSucc
      · exact ih hn' j l i hij τ ⟨hτ.1, hle⟩
      · have ha0 : 0 ≤ P.t kn.castSucc := by
          rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
        have hstep_n := (hstep kn fun j' l' i' hi' ↦ ih hn' j' l' i' hi'
          (P.t kn.castSucc) ⟨ha0, le_rfl⟩).1
        exact hstep_n j l i hij τ ⟨le_of_lt (lt_of_not_ge hle), hτ.2⟩
  have h_pt : ∀ (j : Fin P.M) (l : Fin (2 ^ P.N)) (i : ℝ), i ∈ fiber P prof j l →
      ∀ τ ∈ Icc (0 : ℝ) P.T, S i τ = stateS P π τ j l ∧ I i τ = stateI P π τ j l := by
    intro j l i hij τ hτ
    have htN : P.t ⟨P.N, Nat.lt_succ_self P.N⟩ = P.T := P.htN
    rw [← htN] at hτ
    exact hgrid P.N le_rfl j l i hij τ hτ
  have h_dens : ∀ (k : Fin P.N) (τ : ℝ), τ ∈ Icc (P.t k.castSucc) (P.t k.succ) →
      stepPublicDensity P prof I k τ = instIfDist P π k τ := fun k ↦
    (hstep k fun j l i hij ↦ h_pt j l i hij (P.t k.castSucc)
      ⟨by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _),
       by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)⟩).2
  refine ⟨h_pt, h_dens, fun k ↦ ?_⟩
  rw [IfStep_eq_integral_stepPublicDensity P prof I k, IfStepDist_eq_integral P hπ k]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ))] at hτ
  exact h_dens k τ hτ

/-- Convenience corollary projecting `IfStep P prof I k = IfStepDist P π k` from
`sol_eq_stateS_stateI_of_inducesDist`. -/
lemma IfStep_eq_IfStepDist_of_inducesDist (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I) (k : Fin P.N) :
    IfStep P prof I k = IfStepDist P π k :=
  (sol_eq_stateS_stateI_of_inducesDist P prof hind hsol).2.2 k

/-- Whenever `prof` induces `π`, the auxiliary cost `auxCost` of any agent `i ∈ fiber P prof j l`
playing `prof.act i` equals `costVec P π (j, l)`. -/
theorem auxCost_eq_costVec_of_inducesDist (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    {j : Fin P.M} {l : Fin (2 ^ P.N)} {i : ℝ} (hij : i ∈ fiber P prof j l) :
    auxCost P.r (P.bAgent i) (ubarStep P prof) (IfStep P prof I) (prof.act i) =
      costVec P π (j, l) := by
  rw [costVec_apply, auxCost_def, auxCost_def]
  have htype : P.typeOf i = j := P.typeOf_eq_of_mem_Ico j hij.1
  have hb : P.bAgent i = P.bParam j := by
    change P.bParam (P.typeOf i) = P.bParam j; rw [htype]
  simp_rw [hb, hij.2, ubarStep_eq_ubarStepDist_of_inducesDist P prof hind,
    IfStep_eq_IfStepDist_of_inducesDist P prof hind hsol]

/-- Exact payoff identification: when `prof` induces `π` and `(S, I)` solves
`\eqref{individual_dynamics}`, the continuous-time payoff `\eqref{payoffs}` of any agent
`i ∈ fiber P prof j l` equals $G^j + s^j F_{j, l}(\pi)$. -/
theorem contPayoff_eq_of_inducesDist (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    {j : Fin P.M} {l : Fin (2 ^ P.N)} {i : ℝ} (hij : i ∈ fiber P prof j l) :
    contPayoff P prof (S i P.T) i (prof.act i) = P.G j + P.s j * costVec P π (j, l) := by
  have hi := fiber_subset_Ico P prof j l hij
  have htype : P.typeOf i = j := P.typeOf_eq_of_mem_Ico j hij.1
  have hG : P.GAgent i = P.G j := by change P.G (P.typeOf i) = P.G j; rw [htype]
  have hs : P.sAgent i = P.s j := by change P.s (P.typeOf i) = P.s j; rw [htype]
  have hs_pos : 0 < P.sAgent i := P.hs_pos (P.typeOf i)
  rw [contPayoff_eq_playerCost P prof hsol hi,
    playerCost_eq_add_mul_auxCost (ne_of_gt hs_pos), ← P.bAgent_eq i,
    auxCost_eq_costVec_of_inducesDist P prof hind hsol hij, hG, hs]

/-! ### 3. Realization of Distributions and Continuum Nash Equilibrium Equivalence -/

/-- Every joint strategy distribution `π ∈ DistSet P` is induced by a Borel measurable
extreme-action `AdmissibleProfile P`. -/
theorem exists_admissibleProfile_inducesDist (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P) :
    ∃ prof : AdmissibleProfile P, InducesDist P prof π := by
  classical
  have hex_slice : ∀ {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1), ∃ l : Fin (2 ^ P.N),
      cumMass_cb P π (P.typeOf i) l.castSucc ≤ i ∧ i < cumMass_cb P π (P.typeOf i) l.succ := by
    intro i hi; let j := P.typeOf i; have hij := P.mem_Ico_ibar_typeOf hi
    obtain ⟨l, hl1, hl2⟩ := find_fin_step_cb (fun r ↦ i < cumMass_cb P π j r)
      (by rw [cumMass_cb_zero]; exact not_lt_of_ge hij.1)
      (by rw [cumMass_cb_last P hπ j]; exact hij.2)
    exact ⟨l, not_lt.mp hl1, hl2⟩
  let l0 : Fin (2 ^ P.N) := ⟨0, Nat.two_pow_pos P.N⟩
  let idxOf : ℝ → Fin (2 ^ P.N) :=
    fun i ↦ if hi : i ∈ Ico (0 : ℝ) 1 then (hex_slice hi).choose else l0
  let u : ℝ → Fin P.N → ℝ := fun i ↦ extremeVec P (idxOf i)
  have hidx_spec : ∀ {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1),
      i ∈ Ico (cumMass_cb P π (P.typeOf i) (idxOf i).castSucc)
        (cumMass_cb P π (P.typeOf i) (idxOf i).succ) := fun {i} hi ↦ by
    dsimp only [idxOf]; rw [dite_eq_left hi]; exact (hex_slice hi).choose_spec
  have h_in_ibar : ∀ {j : Fin P.M} {l : Fin (2 ^ P.N)} {i : ℝ},
      i ∈ Ico (cumMass_cb P π j l.castSucc) (cumMass_cb P π j l.succ) →
      i ∈ Ico (P.ibar j.castSucc) (P.ibar j.succ) := fun {j _ _} hi ↦
    ⟨le_trans ((cumMass_cb_zero P π j) ▸ monotone_cumMass_cb P hπ j (Fin.zero_le _)) hi.1,
     lt_of_lt_of_le hi.2 ((cumMass_cb_last P hπ j) ▸ monotone_cumMass_cb P hπ j (Fin.le_last _))⟩
  have hidx_eq : ∀ (j : Fin P.M) (l : Fin (2 ^ P.N)) {i : ℝ},
      i ∈ Ico (cumMass_cb P π j l.castSucc) (cumMass_cb P π j l.succ) →
      i ∈ Ico (0 : ℝ) 1 ∧ idxOf i = l := by
    intro j l i hi_jl
    have hi_ibar := h_in_ibar hi_jl
    have hi01 := P.Ico_ibar_subset_Ico_zero_one j hi_ibar
    refine ⟨hi01, ?_⟩
    have hsp := hidx_spec hi01
    rw [P.typeOf_eq_of_mem_Ico j hi_ibar] at hsp
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hsp.2, hi_jl.1, monotone_cumMass_cb P hπ j
        (show (idxOf i).succ ≤ l.castSucc by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)]
    · linarith [hi_jl.2, hsp.1, monotone_cumMass_cb P hπ j
        (show l.succ ≤ (idxOf i).castSucc by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)]
  have hmeas : Measurable u := by
    rw [measurable_pi_iff]
    intro k S hS
    have hpre : (fun i ↦ u i k) ⁻¹' S =
        (if extremeVec P l0 k ∈ S then (Ico (0 : ℝ) 1)ᶜ else ∅) ∪
          ⋃ (p : Fin P.M × Fin (2 ^ P.N)), if extremeVec P p.2 k ∈ S then
            Ico (cumMass_cb P π p.1 p.2.castSucc) (cumMass_cb P π p.1 p.2.succ) else ∅ := by
      ext i; simp only [mem_preimage, mem_union, mem_iUnion]
      by_cases hi01 : i ∈ Ico (0 : ℝ) 1
      · have hnot_c :
            i ∉ (if extremeVec P l0 k ∈ S then (Ico (0 : ℝ) 1)ᶜ else (∅ : Set ℝ)) := by
          split_ifs <;> simp [hi01]
        simp only [hnot_c, false_or]; constructor
        · intro hux; refine ⟨(P.typeOf i, idxOf i), ?_⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hux h]; exact hidx_spec hi01
        · rintro ⟨⟨j, l⟩, hi_jl⟩; split_ifs at hi_jl with hlx
          · obtain ⟨_, hidx_l⟩ := hidx_eq j l hi_jl; dsimp only [u]; rw [hidx_l]; exact hlx
          · exact False.elim hi_jl
      · have hnot_u : ¬ ∃ p : Fin P.M × Fin (2 ^ P.N), i ∈ (if extremeVec P p.2 k ∈ S then
            Ico (cumMass_cb P π p.1 p.2.castSucc) (cumMass_cb P π p.1 p.2.succ) else ∅) := by
          rintro ⟨⟨j, l⟩, hi_jl⟩; split_ifs at hi_jl
          exacts [hi01 (hidx_eq j l hi_jl).1, hi_jl]
        have hidx0 : idxOf i = l0 := by dsimp only [idxOf]; rw [dite_eq_right hi01]
        simp only [hnot_u, or_false, u, hidx0]
        by_cases h0x : extremeVec P l0 k ∈ S
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0x h]; simp [hi01, h0x]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0x]; simp [h0x]
    rw [hpre]; refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun _ ↦ ?_)
    · split_ifs; exacts [measurableSet_Ico.compl, MeasurableSet.empty]
    · split_ifs; exacts [measurableSet_Ico, MeasurableSet.empty]
  let prof : AdmissibleProfile P :=
    { act := u
      mem_actionSpace := fun i _ ↦ extremeVec_mem_actionSpace P (idxOf i)
      measurable_act := hmeas }
  refine ⟨prof, Filter.Eventually.of_forall fun i ↦ extremeVec_mem_extremeActionSpace P _, ?_⟩
  intro j l
  have hfib_eq : fiber P prof j l =
      Ico (cumMass_cb P π j l.castSucc) (cumMass_cb P π j l.succ) := by
    ext i; simp only [fiber, mem_ofPred_eq, prof, u]; constructor
    · rintro ⟨hi_j, heq_u⟩
      have hsp := hidx_spec (P.Ico_ibar_subset_Ico_zero_one j hi_j)
      rwa [P.typeOf_eq_of_mem_Ico j hi_j, injective_extremeVec P heq_u] at hsp
    · intro hi_jl; obtain ⟨_, rfl⟩ := hidx_eq j l hi_jl; exact ⟨h_in_ibar hi_jl, rfl⟩
  rw [hfib_eq, Real.volume_real_Ico, cumMass_cb_succ_sub,
    max_eq_left ((mem_distSet_iff.mp hπ).1 j l)]

/-- Exact equivalence between the finite-dimensional Nash equilibrium condition `IsNashEquilibrium`
and almost-everywhere continuum auxiliary-cost optimality `IsMinOn auxCost` along any continuum
solution `(S, I)` to `\eqref{individual_dynamics}`. -/
theorem isNashEquilibrium_iff_ae_isMinOn_auxCost (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I) :
    IsNashEquilibrium P π ↔
      ∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)),
        IsMinOn (auxCost P.r (P.bAgent i) (ubarStep P prof) (IfStep P prof I))
          (ActionSpace P) (prof.act i) := by
  have hπ := mem_distSet_of_inducesDist P prof hind
  constructor
  · intro hNE
    obtain ⟨_, hNE_opt⟩ := isNashEquilibrium_iff.mp hNE
    let U := ⋃ p ∈ (Finset.univ : Finset (Fin P.M × Fin (2 ^ P.N))), fiber P prof p.1 p.2
    have hU_ae := union_fiber_ae_eq_Ico P prof hind
    have hdiff_zero : volume (Ico (0 : ℝ) 1 \ U) = 0 := by
      have hae_diff : ∀ᵐ i ∂volume, ¬ (i ∈ Ico (0 : ℝ) 1 ∧ i ∉ U) := by
        filter_upwards [hU_ae] with i hi ⟨hi01, hiU⟩; exact hiU (hi.mpr hi01)
      rw [ae_iff] at hae_diff
      convert hae_diff using 2; ext i; simp [and_assoc]
    let S₀ : Set (Fin P.M × Fin (2 ^ P.N)) := {p | π p = 0}
    let ZeroFibs := ⋃ p ∈ S₀, fiber P prof p.1 p.2
    have hZero_zero : volume ZeroFibs = 0 := by
      dsimp only [ZeroFibs]
      rw [measure_biUnion_null_iff S₀.toFinite.countable]
      intro p hp
      have hp0 : π p = 0 := hp
      have hreal0 : volume.real (fiber P prof p.1 p.2) = 0 := by
        rw [hind.2 p.1 p.2, hp0]
      have hfin : volume (fiber P prof p.1 p.2) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (fiber_subset_Ico P prof p.1 p.2))
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
      exact (measureReal_eq_zero_iff hfin).mp hreal0
    have hbad_zero : volume ((Ico (0 : ℝ) 1 \ U) ∪ ZeroFibs) = 0 :=
      measure_union_null hdiff_zero hZero_zero
    have hae_good : ∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)),
        ∃ j l, i ∈ fiber P prof j l ∧ 0 < π (j, l) := by
      have hnot_bad : ∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)),
          i ∉ (Ico (0 : ℝ) 1 \ U) ∪ ZeroFibs := by
        rw [ae_iff]
        have hsub : {i | ¬ i ∉ (Ico (0 : ℝ) 1 \ U) ∪ ZeroFibs} ⊆
            (Ico (0 : ℝ) 1 \ U) ∪ ZeroFibs := fun _ hx ↦ not_not.mp hx
        refine measure_mono_null hsub ?_
        exact le_antisymm ((Measure.restrict_le_self _).trans hbad_zero.le) bot_le
      filter_upwards [ae_restrict_mem measurableSet_Ico, hnot_bad] with i hi hnb
      have hiU : i ∈ U := by_contra fun h ↦ hnb (Or.inl ⟨hi, h⟩)
      simp only [U, mem_iUnion, Finset.mem_univ, exists_true_left] at hiU
      obtain ⟨⟨j, l⟩, hij⟩ := hiU
      have hne0 : π (j, l) ≠ 0 := fun hp0 ↦ hnb (Or.inr (mem_biUnion hp0 hij))
      exact ⟨j, l, hij, lt_of_le_of_ne ((mem_distSet_iff.mp hπ).1 j l) (Ne.symm hne0)⟩
    filter_upwards [hae_good] with i ⟨j, l, hij, hpos⟩
    have htype : P.typeOf i = j := P.typeOf_eq_of_mem_Ico j hij.1
    have hb : P.bAgent i = P.bParam j := by
      change P.bParam (P.typeOf i) = P.bParam j; rw [htype]
    have hubar : ubarStep P prof = ubarStepDist P π :=
      funext (ubarStep_eq_ubarStepDist_of_inducesDist P prof hind)
    rw [hb, hij.2, hubar, funext (IfStep_eq_IfStepDist_of_inducesDist P prof hind hsol)]
    have hopt := hNE_opt j l hpos
    by_cases hI0 : ∃ j₀ : Fin P.M, 0 < P.I0 j₀
    · exact isMinOn_auxCost_of_costVec_eq_minTypeCost_pos P (IfStepDist_pos P hπ hI0) hopt
    · push Not at hI0
      have hall0 : ∀ j₀ : Fin P.M, P.I0 j₀ = 0 :=
        fun j₀ ↦ le_antisymm (hI0 j₀) (P.hI0_nonneg j₀)
      have hI0_agent : ∀ a : ℝ, P.I0Agent a = 0 := fun a ↦ hall0 (P.typeOf a)
      have hsol0 : IsIndividualDynamicsSol P prof (fun a _ ↦ P.S0Agent a) (fun _ _ ↦ 0) := by
        rw [isIndividualDynamicsSol_iff]
        refine ⟨fun a _ ↦ ⟨rfl, (hI0_agent a).symm⟩,
          fun _ _ ↦ ⟨continuousOn_const, continuousOn_const⟩,
          fun _ _ ↦ ⟨P.measurable_S0Agent, measurable_const⟩,
          fun _ _ ↦ integrableOn_zero, fun k ↦ ?_, fun k a _ τ _ ↦ ?_⟩
        · have heq : stepPublicDensity P prof (fun _ _ ↦ 0) k = fun _ ↦ 0 := by
            ext τ; rw [stepPublicDensity_def]; simp
          rw [heq]; exact continuousOn_const
        · have hdens : infectedPublicDensity P prof (fun _ _ ↦ 0) τ = 0 := by
            rw [infectedPublicDensity_def]; simp
          simp only [hdens, mul_zero, zero_mul, sub_zero]
          exact ⟨hasDerivAt_const τ _, hasDerivAt_const τ _⟩
      have hI_zero : ∀ a ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) P.T, I a τ = 0 := fun a ha τ hτ ↦
        (unique_isIndividualDynamicsSol P prof hsol hsol0 a ha τ hτ).2
      have hIfD_zero : ∀ k : Fin P.N, IfStepDist P π k = 0 := fun k ↦ by
        rw [← IfStep_eq_IfStepDist_of_inducesDist P prof hind hsol k,
          IfStep_eq_integral_stepPublicDensity]
        have heq : ∀ τ ∈ uIcc (P.t k.castSucc) (P.t k.succ),
            stepPublicDensity P prof I k τ = 0 := fun τ hτ ↦ by
          rw [uIcc_of_le (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ))] at hτ
          have ha0 : 0 ≤ P.t k.castSucc := by
            rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
          have hbT : P.t k.succ ≤ P.T := by
            rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
          rw [stepPublicDensity_def]
          exact setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ by
            rw [hI_zero a ha τ (Icc_subset_Icc ha0 hbT hτ), zero_mul]
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      rw [extremeVec_eq_u_M_of_I0_eq_zero P hπ hall0 hopt, isMinOn_iff]
      intro v hv
      simp only [auxCost_def, hIfD_zero, mul_zero, Finset.sum_const_zero, Real.exp_zero, mul_one]
      have hsum_le : ∑ k : Fin P.N, v k * ubarStepDist P π k ≤
          ∑ k : Fin P.N, P.u_M * ubarStepDist P π k :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (hv k).2 (ubarStepDist_pos P hπ k).le
      linarith
  · intro hae
    rw [isNashEquilibrium_iff]
    refine ⟨hπ, fun j l hpos ↦ ?_⟩
    have hvol_pos : 0 < volume (fiber P prof j l) := by
      by_contra hle
      have hv0 : volume (fiber P prof j l) = 0 := le_antisymm (not_lt.mp hle) bot_le
      have hreal0 : volume.real (fiber P prof j l) = 0 := by simp [Measure.real, hv0]
      rw [hind.2 j l] at hreal0; linarith
    have hrest_pos : 0 < (volume.restrict (Ico (0 : ℝ) 1)) (fiber P prof j l) := by
      rwa [Measure.restrict_apply (measurableSet_fiber P prof j l),
        inter_eq_left.mpr (fiber_subset_Ico P prof j l)]
    have h_not_ae : ¬ ∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)), i ∉ fiber P prof j l := by
      rw [ae_iff]
      intro h0
      simp only [Classical.not_not] at h0
      change (volume.restrict (Ico (0 : ℝ) 1)) (fiber P prof j l) = 0 at h0
      rw [h0] at hrest_pos
      exact lt_irrefl 0 hrest_pos
    have h_ex : ∃ i ∈ fiber P prof j l,
        IsMinOn (auxCost P.r (P.bAgent i) (ubarStep P prof) (IfStep P prof I))
          (ActionSpace P) (prof.act i) := by
      by_contra hno
      push Not at hno
      apply h_not_ae
      filter_upwards [hae] with i hi hij
      exact hno i hij hi
    obtain ⟨i, hij, hmin⟩ := h_ex
    obtain ⟨l', hl'⟩ := exists_costVec_eq_minTypeCost P π j
    have htype : P.typeOf i = j := P.typeOf_eq_of_mem_Ico j hij.1
    have hb : P.bAgent i = P.bParam j := by
      change P.bParam (P.typeOf i) = P.bParam j; rw [htype]
    have hle := (isMinOn_iff.mp hmin) _ (extremeVec_mem_actionSpace P l')
    have hubar : ubarStep P prof = ubarStepDist P π :=
      funext (ubarStep_eq_ubarStepDist_of_inducesDist P prof hind)
    rw [hb, hij.2, hubar,
      funext (IfStep_eq_IfStepDist_of_inducesDist P prof hind hsol),
      ← costVec_apply P π j l, ← costVec_apply P π j l', hl'] at hle
    exact le_antisymm hle (minTypeCost_le P π j l)

/-- Exact equivalence between `IsNashEquilibrium P π` and almost-everywhere continuum
`playerCost` optimality `IsMinOn playerCost`. -/
theorem isNashEquilibrium_iff_ae_isMinOn_playerCost (P : GameParams) (prof : AdmissibleProfile P)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hind : InducesDist P prof π)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I) :
    IsNashEquilibrium P π ↔
      ∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)),
        IsMinOn (playerCost (P.GAgent i) (P.sAgent i) P.r (P.S0Agent i)
          (ubarStep P prof) (IfStep P prof I)) (ActionSpace P) (prof.act i) := by
  rw [isNashEquilibrium_iff_ae_isMinOn_auxCost P prof hind hsol]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ico, h] with i _ hmin
    have hs_pos : 0 < P.sAgent i := P.hs_pos (P.typeOf i)
    rw [isMinOn_playerCost_iff_isMinOn_auxCost hs_pos, ← P.bAgent_eq i]
    exact hmin
  · filter_upwards [ae_restrict_mem measurableSet_Ico, h] with i _ hmin
    have hs_pos : 0 < P.sAgent i := P.hs_pos (P.typeOf i)
    rw [P.bAgent_eq i, ← isMinOn_playerCost_iff_isMinOn_auxCost hs_pos]
    exact hmin

/-- Nash equilibrium best-response optimality in terms of the original continuous-time payoff
`\eqref{payoffs}` (`contPayoff`): at any induced `IsNashEquilibrium P π`, almost every agent
`i ∈ [0, 1)` cannot lower `contPayoff` by any unilateral deviation `u ∈ ActionSpace P`. -/
theorem ae_le_contPayoff_deviation_of_isNashEquilibrium (P : GameParams)
    (prof : AdmissibleProfile P) {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))}
    (hind : InducesDist P prof π) {S I : ℝ → ℝ → ℝ}
    (hsol : IsIndividualDynamicsSol P prof S I) (hNE : IsNashEquilibrium P π) :
    ∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ (u : Fin P.N → ℝ), u ∈ ActionSpace P → ∀ {S_dev : ℝ → ℝ},
        S_dev 0 = P.S0Agent i → ContinuousOn S_dev (Icc 0 P.T) →
        (∀ k : Fin P.N, ∀ τ ∈ Ioo (P.t k.castSucc) (P.t k.succ),
          HasDerivAt S_dev (-P.r * u k * infectedPublicDensity P prof I τ * S_dev τ) τ) →
        contPayoff P prof (S i P.T) i (prof.act i) ≤ contPayoff P prof (S_dev P.T) i u := by
  have hae := (isNashEquilibrium_iff_ae_isMinOn_playerCost P prof hind hsol).mp hNE
  filter_upwards [ae_restrict_mem measurableSet_Ico, hae] with i hi hmin u hu S_dev hS0 hSc hSd
  rw [contPayoff_eq_playerCost P prof hsol hi,
    contPayoff_deviation_eq_playerCost P prof hsol hi u hS0 hSc hSd]
  exact hmin hu

/-- Global existence of a continuum Nash equilibrium: for every `P : GameParams`, there exist a
distribution `π`, a measurable extreme-action profile `prof` inducing `π`, and a continuum
individual-dynamics solution `(S, I)` such that `IsNashEquilibrium P π` holds and almost every
player $i \in [0, 1)$ minimizes `playerCost` over `ActionSpace P`. -/
theorem exists_admissibleProfile_sol_nash (P : GameParams) :
    ∃ (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
      (prof : AdmissibleProfile P) (S I : ℝ → ℝ → ℝ),
      IsNashEquilibrium P π ∧ InducesDist P prof π ∧ IsIndividualDynamicsSol P prof S I ∧
      (∀ᵐ i ∂(volume.restrict (Ico (0 : ℝ) 1)),
        IsMinOn (playerCost (P.GAgent i) (P.sAgent i) P.r (P.S0Agent i)
          (ubarStep P prof) (IfStep P prof I)) (ActionSpace P) (prof.act i)) := by
  obtain ⟨π, hNE⟩ := exists_isNashEquilibrium P
  obtain ⟨prof, hind⟩ := exists_admissibleProfile_inducesDist P (isNashEquilibrium_iff.mp hNE).1
  obtain ⟨S, I, hsol⟩ := exists_isIndividualDynamicsSol P prof
  exact ⟨π, prof, S, I, hNE, hind, hsol,
    (isNashEquilibrium_iff_ae_isMinOn_playerCost P prof hind hsol).mp hNE⟩

end

end Papers.arxiv_2105_12431
