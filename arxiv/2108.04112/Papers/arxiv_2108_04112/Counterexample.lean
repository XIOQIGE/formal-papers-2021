module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2108_04112.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Section 5: Difference with the Standard Configuration Model

This module formalizes the annealed compartment model measure, barrier compartment blocking,
Proposition 5.1 (``), and the higher-dimensional site-percolation
argument (``, L1829–1896) of Ivan Kryven and Rik Versendaal,
*Giant component in the configuration model under geometric constraints* (`arXiv:2108.04112`),
under standard Lean axioms (see `PercolationCounterexample` for Remark 5.2, Conjecture 5.3, and
Remark 5.4):

1. **Annealed compartment model measure and common sample space**: i.i.d. degree sampling
   `degSampleMeasure`, `annealedLargestComponentMeasure`, `annealedGraphMeasure`, and
   `AnnealedSampleSpace` with `annealedSeqMeasure`.
2. **Barrier compartments and deterministic path-blocking**: `IsBarrierCompartment`,
   `not_isBarrierCompartment_of_isPath_internal`,
   `largestComponentSize_le_of_forall_arc_exists_barrier`, compartment block independence, and the
   geometric run-length tail `degSampleMeasure_real_noBarrier_arc_eq_geometric`.
3. **Proposition 5.1 and explicit supercritical witness**: `circle_sublinear_of_barrier_tail`,
   `tendsto_largestComponent_div_zero_circle_const`, and
   `exists_counterexample_supercritical_degree_law` for
   $D = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_3$.
4. **Higher-dimensional site-percolation argument**: `tendsto_largestComponent_div_zero_high_dim`
   and `tendstoInMeasure_largestComponent_div_zero_high_dim`.

## Main declarations

- `Papers.arxiv_2108_04112.degSampleMeasure`,
  `Papers.arxiv_2108_04112.annealedLargestComponentMeasure`,
  `Papers.arxiv_2108_04112.annealedGraphMeasure`,
  `Papers.arxiv_2108_04112.annealedSeqMeasure`
- `Papers.arxiv_2108_04112.IsBarrierCompartment`,
  `Papers.arxiv_2108_04112.largestComponentSize_le_of_forall_arc_exists_barrier`,
  `Papers.arxiv_2108_04112.degSampleMeasure_real_noBarrier_arc_eq_geometric`
- `Papers.arxiv_2108_04112.circle_sublinear_of_barrier_tail`,
  `Papers.arxiv_2108_04112.tendsto_largestComponent_div_zero_circle_const`,
  `Papers.arxiv_2108_04112.exists_counterexample_supercritical_degree_law`,
  `Papers.arxiv_2108_04112.tendsto_largestComponent_div_zero_high_dim`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 5 ``, L1829–1896):
- Proposition 5.1 (``, L1842–1892):
  `tendsto_largestComponent_div_zero_circle_const`,
  `tendstoInMeasure_largestComponent_div_zero_circle_const`,
  `exists_counterexample_supercritical_degree_law`.
- Higher-dimensional site-percolation discussion (L1894):
  `tendsto_largestComponent_div_zero_high_dim`,
  `tendstoInMeasure_largestComponent_div_zero_high_dim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter Graph MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal Sym2

/-! ### 1. Annealed compartment model measure and common sequence probability space -/

/-- Product measure sampling vertex degrees independently and identically from `D` on
`CompartmentVertex d k m`. -/
noncomputable def degSampleMeasure (d k m : ℕ) [NeZero k] (D : Measure ℕ) :
    Measure (CompartmentVertex d k m → ℕ) :=
  Measure.pi (fun _ : CompartmentVertex d k m ↦ D)

theorem degSampleMeasure_def (d k m : ℕ) [NeZero k] (D : Measure ℕ) :
    degSampleMeasure d k m D = Measure.pi (fun _ : CompartmentVertex d k m ↦ D) := by rfl

instance instIsProbabilityMeasureDegSampleMeasure (d k m : ℕ) [NeZero k] (D : Measure ℕ)
    [IsProbabilityMeasure D] : IsProbabilityMeasure (degSampleMeasure d k m D) := by
  rw [degSampleMeasure_def]; infer_instance

/-- Annealed law of `largestComponentSize` under i.i.d. degrees from `D` and
`compartmentModelMeasure`. -/
noncomputable def annealedLargestComponentMeasure (d k m : ℕ) [NeZero k] (D : Measure ℕ) :
    Measure ℕ :=
  (degSampleMeasure d k m D).bind fun deg ↦ (compartmentModelMeasure deg).map largestComponentSize

theorem annealedLargestComponentMeasure_def (d k m : ℕ) [NeZero k] (D : Measure ℕ) :
    annealedLargestComponentMeasure d k m D =
      (degSampleMeasure d k m D).bind
        fun deg ↦ (compartmentModelMeasure deg).map largestComponentSize := by rfl

instance instIsProbabilityMeasureAnnealedLargestComponentMeasure (d k m : ℕ) [NeZero k]
    (D : Measure ℕ) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (annealedLargestComponentMeasure d k m D) := by
  rw [annealedLargestComponentMeasure_def]
  refine isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun _ ↦ (Measure.isProbabilityMeasure_map_iff
      Measurable.of_discrete.aemeasurable).mpr inferInstance)

private lemma measurable_of_sigma_perm {d k m : ℕ} {γ : Type*} [MeasurableSpace γ]
    (f : (Σ deg : CompartmentVertex d k m → ℕ, Equiv.Perm (SimpleGraph.HalfEdge deg)) → γ) :
    Measurable f :=
  fun _ _ ↦ MeasurableSpace.measurableSet_iInf.mpr
    fun _ ↦ @MeasurableSet.of_discrete _ _ instDiscreteMeasurableSpacePerm _

private lemma measurable_sigmaMk_perm {d k m : ℕ}
    (deg : CompartmentVertex d k m → ℕ) :
    Measurable (fun σ : Equiv.Perm (SimpleGraph.HalfEdge deg) ↦
      (⟨deg, σ⟩ : Σ d' : CompartmentVertex d k m → ℕ, Equiv.Perm (SimpleGraph.HalfEdge d'))) :=
  fun _ _ ↦ MeasurableSet.of_discrete

/-- Annealed joint law of `(deg, σ)` on the dependent pair space of degree sequences and
half-edge permutations. -/
noncomputable def annealedGraphMeasure (d k m : ℕ) [NeZero k] (D : Measure ℕ) :
    Measure (Σ deg : CompartmentVertex d k m → ℕ, Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
  (degSampleMeasure d k m D).bind fun deg ↦ (compartmentModelMeasure deg).map (fun σ ↦ ⟨deg, σ⟩)

theorem annealedGraphMeasure_def (d k m : ℕ) [NeZero k] (D : Measure ℕ) :
    annealedGraphMeasure d k m D =
      (degSampleMeasure d k m D).bind
        fun deg ↦ (compartmentModelMeasure deg).map (fun σ ↦ ⟨deg, σ⟩) := by rfl

instance instIsProbabilityMeasureAnnealedGraphMeasure (d k m : ℕ) [NeZero k] (D : Measure ℕ)
    [IsProbabilityMeasure D] : IsProbabilityMeasure (annealedGraphMeasure d k m D) := by
  rw [annealedGraphMeasure_def]
  refine isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (Eventually.of_forall fun deg ↦
      (Measure.isProbabilityMeasure_map_iff (measurable_sigmaMk_perm deg).aemeasurable).mpr
        inferInstance)

@[simp]
theorem annealedGraphMeasure_map_largestComponentSize (d k m : ℕ) [NeZero k] (D : Measure ℕ) :
    (annealedGraphMeasure d k m D).map (fun p ↦ largestComponentSize p.2) =
      annealedLargestComponentMeasure d k m D := by
  ext s hs
  rw [Measure.map_apply (measurable_of_sigma_perm _) hs, annealedGraphMeasure_def,
    annealedLargestComponentMeasure_def,
    Measure.bind_apply ((measurable_of_sigma_perm _) hs) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun deg ↦ ?_)
  dsimp only
  rw [Measure.map_apply (measurable_sigmaMk_perm deg)
    ((measurable_of_sigma_perm (fun p ↦ largestComponentSize p.2)) hs),
    Measure.map_apply Measurable.of_discrete hs]; rfl

/-- Common sequence sample space carrying a sequence of annealed compartment realizations
`(deg_n, σ_n)` for all `n : ℕ`. -/
abbrev AnnealedSampleSpace (d : ℕ) (k m : ℕ → ℕ) : Type :=
  ∀ n : ℕ, Σ deg : CompartmentVertex d (k n) (m n) → ℕ, Equiv.Perm (SimpleGraph.HalfEdge deg)

/-- Product probability measure on `AnnealedSampleSpace d k m` whose `n`-th coordinate has law
`annealedGraphMeasure d (k n) (m n) D`. -/
noncomputable def annealedSeqMeasure (d : ℕ) (k m : ℕ → ℕ) [∀ n, NeZero (k n)]
    (D : Measure ℕ) : Measure (AnnealedSampleSpace d k m) :=
  Measure.infinitePi (fun n ↦ annealedGraphMeasure d (k n) (m n) D)

theorem annealedSeqMeasure_def (d : ℕ) (k m : ℕ → ℕ) [∀ n, NeZero (k n)] (D : Measure ℕ) :
    annealedSeqMeasure d k m D =
      Measure.infinitePi (fun n ↦ annealedGraphMeasure d (k n) (m n) D) := by rfl

instance instIsProbabilityMeasureAnnealedSeqMeasure (d : ℕ) (k m : ℕ → ℕ) [∀ n, NeZero (k n)]
    (D : Measure ℕ) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (annealedSeqMeasure d k m D) := by
  rw [annealedSeqMeasure_def]; infer_instance

theorem annealedLargestComponentMeasure_real_le_of_forall {d k m : ℕ} [NeZero k]
    {D : Measure ℕ} [IsProbabilityMeasure D] {E : Set (CompartmentVertex d k m → ℕ)}
    {S : Set ℕ}
    (hdet : ∀ deg ∈ E, ∀ σ : Equiv.Perm (SimpleGraph.HalfEdge deg),
      IsAllowedPartialMatching σ → largestComponentSize σ ∉ S) :
    (annealedLargestComponentMeasure d k m D).real S ≤ (degSampleMeasure d k m D).real Eᶜ := by
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [annealedLargestComponentMeasure_def,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  have hle : ∀ deg : CompartmentVertex d k m → ℕ,
      ((compartmentModelMeasure deg).map
        (largestComponentSize (d := d) (k := k) (m := m) (deg := deg))) S ≤
        Eᶜ.indicator 1 deg := fun deg ↦ by
    by_cases hdeg : deg ∈ E
    · have hnull : ((compartmentModelMeasure deg).map
          (largestComponentSize (d := d) (k := k) (m := m) (deg := deg))) S = 0 := by
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        refine measure_mono_null (fun σ hσ ↦ ?_)
          (ae_iff.mp (compartmentModelMeasure_ae_isMaximalAllowedMatching deg))
        exact fun hmax ↦ hdet deg hdeg σ ((isMaximalAllowedMatching_iff).mp hmax).1 hσ
      rw [hnull]; exact bot_le
    · rw [Set.indicator_of_mem hdeg, Pi.one_apply]; exact prob_le_one
  exact (lintegral_mono hle).trans_eq (lintegral_indicator_one MeasurableSet.of_discrete)

theorem tendstoInMeasure_largestComponent_div_zero_of_real {d : ℕ} {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {D : Measure ℕ} [IsProbabilityMeasure D]
    (htend : ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (annealedLargestComponentMeasure d (k n) (m n) D).real {L : ℕ | ε < (L : ℝ) / (n : ℝ)})
      atTop (𝓝 0)) :
    TendstoInMeasure (annealedSeqMeasure d k m D)
      (fun n ω ↦ (largestComponentSize (ω n).2 : ℝ) / (n : ℝ)) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (htend (ε / 2) (by positivity)) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hmp : (annealedSeqMeasure d k m D).map
      (fun ω : AnnealedSampleSpace d k m ↦ largestComponentSize (ω n).2) =
      annealedLargestComponentMeasure d (k n) (m n) D := by
    have hev : (annealedSeqMeasure d k m D).map (fun ω ↦ ω n) =
        annealedGraphMeasure d (k n) (m n) D :=
      (measurePreserving_eval_infinitePi
        (fun j ↦ annealedGraphMeasure d (k j) (m j) D) n).map_eq
    change ((annealedSeqMeasure d k m D).map
      ((fun p ↦ largestComponentSize p.2) ∘ (fun ω ↦ ω n))) = _
    rw [← Measure.map_map (measurable_of_sigma_perm _) (measurable_pi_apply n), hev,
      annealedGraphMeasure_map_largestComponentSize]
  have hf_meas : Measurable (fun ω : AnnealedSampleSpace d k m ↦ largestComponentSize (ω n).2) :=
    (measurable_of_sigma_perm (fun p ↦ largestComponentSize p.2)).comp (measurable_pi_apply n)
  rw [← hmp, map_measureReal_apply hf_meas MeasurableSet.of_discrete]
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_of_nonneg (by positivity)] at hω; exact lt_of_lt_of_le (by linarith) hω

/-! ### 2. Barrier compartments and deterministic component-size bounds on the circle -/

/-- A compartment `i` is a *barrier compartment* for `deg` if every vertex in `C_i` has degree at
most `1`. -/
def IsBarrierCompartment {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) : Prop :=
  ∀ x ∈ compartmentFinset d k m i, deg x ≤ 1

theorem isBarrierCompartment_def {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) :
    IsBarrierCompartment deg i = (∀ x ∈ compartmentFinset d k m i, deg x ≤ 1) := by
  rfl

@[simp, grind =]
theorem isBarrierCompartment_iff {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {i : CompartmentIdx d k} :
    IsBarrierCompartment deg i ↔ ∀ x ∈ compartmentFinset d k m i, deg x ≤ 1 := by
  rfl

theorem isBarrierCompartment_iff_forall {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {i : CompartmentIdx d k} :
    IsBarrierCompartment deg i ↔ ∀ s : Fin m, deg (i, s) ≤ 1 := by
  refine ⟨fun h s ↦ h (i, s) (mem_compartmentFinset.mpr rfl), fun h x hx ↦ ?_⟩
  rcases x with ⟨j, s⟩
  have hj : j = i := mem_compartmentFinset.mp hx
  subst hj
  exact h s

/-- Decidability of `IsBarrierCompartment`. -/
instance instDecidableIsBarrierCompartment {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ)
    (i : CompartmentIdx d k) : Decidable (IsBarrierCompartment deg i) :=
  decidable_of_iff' (∀ x ∈ compartmentFinset d k m i, deg x ≤ 1) isBarrierCompartment_iff

theorem finite_incidenceSet_toCompartmentGraph {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (v : CompartmentVertex d k m) :
    ((toCompartmentGraph σ).incidenceSet v).Finite := by
  let f : Fin (deg v) → Sym2 (SimpleGraph.HalfEdge deg) :=
    fun s ↦ s((⟨v, s⟩ : SimpleGraph.HalfEdge deg), σ ⟨v, s⟩)
  refine (Set.finite_univ.image f).subset fun e ⟨_, hy⟩ ↦ ?_
  rw [toCompartmentGraph_isLink] at hy
  rcases hy with ⟨⟨z₁, s₁⟩, ⟨z₂, s₂⟩, -, h12, h21, rfl, ⟨hv1, -⟩ | ⟨-, hv2⟩⟩
  · subst hv1; exact ⟨s₁, Set.mem_univ s₁, by simp [f, h12]⟩
  · subst hv2; exact ⟨s₂, Set.mem_univ s₂, by simp [f, h21, Sym2.eq_swap]⟩

/-- Any internal vertex `v` of a simple path `p` in `toCompartmentGraph σ` is incident to at least
two distinct edges, so `2 ≤ deg v` and `v.1` cannot be a barrier compartment. -/
theorem not_isBarrierCompartment_of_isPath_internal {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {u w v : CompartmentVertex d k m} {p : (toCompartmentGraph σ).Walk u w}
    (hp : p.IsPath) (hv : v ∈ p.support) (hvu : v ≠ u) (hvw : v ≠ w) :
    2 ≤ deg v ∧ ¬ IsBarrierCompartment deg v.1 := by
  classical
  let q := p.takeUntil v hv
  let r := p.dropUntil v hv
  have htrail : (q.append r).edges.Nodup := by
    rw [p.takeUntil_append_dropUntil hv]; exact (Walk.isTrail_def p).mp hp.isTrail
  rw [Walk.edges_append, List.nodup_append] at htrail
  have hq_pos : 0 < q.reverse.length := by
    rw [Walk.length_reverse]
    exact Nat.pos_of_ne_zero (mt Walk.length_eq_zero_iff.mp fun hn ↦ hvu hn.eq.symm)
  have hr_pos : 0 < r.length :=
    Nat.pos_of_ne_zero (mt Walk.length_eq_zero_iff.mp fun hn ↦ hvw hn.eq)
  obtain ⟨e₁, y₁, h₁, _, hq_rev⟩ : ∃ e₁ y₁, ∃ (h₁ : (toCompartmentGraph σ).IsLink e₁ v y₁)
      (q₁ : (toCompartmentGraph σ).Walk y₁ u), q.reverse = .cons e₁ h₁ q₁ := by
    cases h : q.reverse with
    | nil => simp [h] at hq_pos
    | cons e₁ h₁ q₁ => exact ⟨e₁, _, h₁, q₁, rfl⟩
  obtain ⟨e₂, y₂, h₂, _, hr_eq⟩ : ∃ e₂ y₂, ∃ (h₂ : (toCompartmentGraph σ).IsLink e₂ v y₂)
      (r₁ : (toCompartmentGraph σ).Walk y₂ w), r = .cons e₂ h₂ r₁ := by
    cases h : r with | nil => simp [h] at hr_pos | cons e₂ h₂ r₁ => exact ⟨e₂, _, h₂, r₁, rfl⟩
  have he₁_q : e₁ ∈ q.edges := by rw [← List.mem_reverse, ← Walk.edges_reverse, hq_rev]; simp
  have he₂_r : e₂ ∈ r.edges := by rw [hr_eq]; simp
  have hne : e₁ ≠ e₂ := fun heq ↦ htrail.2.2 e₁ he₁_q e₂ he₂_r heq
  have h2_le : 2 ≤ deg v := by
    calc 2 = ({e₁, e₂} : Set (Sym2 (SimpleGraph.HalfEdge deg))).ncard := (Set.ncard_pair hne).symm
      _ ≤ ((toCompartmentGraph σ).incidenceSet v).ncard := Set.ncard_le_ncard
          (fun e he ↦ he.elim (fun h ↦ h ▸ ⟨y₁, h₁⟩) (fun h ↦ h ▸ ⟨y₂, h₂⟩))
          (finite_incidenceSet_toCompartmentGraph σ v)
      _ ≤ deg v := ncard_incidenceSet_toCompartmentGraph_le σ v
  exact ⟨h2_le, fun hbar ↦ by
    have h1 := (isBarrierCompartment_iff.mp hbar) v (mem_compartmentFinset.mpr rfl); omega⟩

theorem torusDist_le_one_iff_circle {k : ℕ} [NeZero k] (i j : CompartmentIdx 1 k) :
    ProbabilityTheory.torusLeeDist i j ≤ 1 ↔
      j = i ∨ j = i + (fun _ ↦ 1) ∨ j = i - (fun _ ↦ 1) := by
  have hkpos := NeZero.pos k
  by_cases hk1 : k = 1
  · subst hk1; rw [Subsingleton.elim i j]; simp [ProbabilityTheory.torusDist_self]
  · have hk2 : 2 ≤ k := by omega
    constructor
    · intro hle
      have hc : ProbabilityTheory.torusCoordDist k (i 0) (j 0) ≤ 1 := by
        simpa [ProbabilityTheory.torusLeeDist_def] using hle
      rw [ProbabilityTheory.torusCoordDist_def] at hc
      rcases min_choice (i 0 - j 0).val (j 0 - i 0).val with hmin | hmin <;> rw [hmin] at hc
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
        · exact Or.inl (funext fun c ↦ Subsingleton.elim c 0 ▸
            (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)).symm)
        · refine Or.inr (Or.inr (funext fun c ↦ Subsingleton.elim c 0 ▸ ?_))
          have hv : i 0 - j 0 = 1 := by rw [← ZMod.natCast_zmod_val (i 0 - j 0), h1, Nat.cast_one]
          simp only [Pi.sub_apply]; rw [← hv]; ring
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
        · exact Or.inl (funext fun c ↦ Subsingleton.elim c 0 ▸
            sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0))
        · refine Or.inr (Or.inl (funext fun c ↦ Subsingleton.elim c 0 ▸ ?_))
          have hv : j 0 - i 0 = 1 := by rw [← ZMod.natCast_zmod_val (j 0 - i 0), h1, Nat.cast_one]
          simp only [Pi.add_apply]; rw [← hv]; ring
    · rintro (rfl | rfl | rfl)
      · simp [ProbabilityTheory.torusDist_self]
      · simp only [ProbabilityTheory.torusLeeDist_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, ProbabilityTheory.torusCoordDist_def, Pi.add_apply]
        rw [show i 0 + 1 - i 0 = (1 : ZMod k) by ring, ZMod.val_one_eq_one_mod,
          Nat.mod_eq_of_lt hk2]; exact min_le_right _ _
      · simp only [ProbabilityTheory.torusLeeDist_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, ProbabilityTheory.torusCoordDist_def, Pi.sub_apply]
        rw [show i 0 - (i 0 - 1) = (1 : ZMod k) by ring, ZMod.val_one_eq_one_mod,
          Nat.mod_eq_of_lt hk2]; exact min_le_left _ _

private lemma ncard_reach_le_two_of_no_internal {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {G : Graph (CompartmentVertex d k m) (Sym2 (SimpleGraph.HalfEdge deg))}
    (hG : G ≤ toCompartmentGraph σ) (x : CompartmentVertex d k m)
    (hno : ∀ {y} {p : G.Walk x y} {v}, p.IsPath → v ∈ p.support → v ≠ x → v ≠ y → False)
    (hxdeg : (G.incidenceSet x).ncard ≤ 1) :
    {y | G.Reachable x y}.ncard ≤ 2 := by
  have hsub : ({y | G.Reachable x y} \ {x}).ncard ≤ 1 := by
    refine Set.ncard_le_one (Set.toFinite _) |>.mpr fun a ha b hb ↦ ?_
    obtain ⟨pa, hpa⟩ := ha.1.exists_isPath
    obtain ⟨pb, hpb⟩ := hb.1.exists_isPath
    have hfirst : ∀ {y} {p : G.Walk x y}, p.IsPath → y ≠ x → ∃ e, G.IsLink e x y := by
      intro y p hp hyx
      cases p with
      | nil => exact (hyx rfl).elim
      | cons e h p' =>
        cases p' with
        | nil => exact ⟨e, h⟩
        | cons _ _ _ =>
          exfalso; have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
          exact hno hp (by simp) (fun heq ↦ hnd.1.1 heq.symm) (fun heq ↦ hnd.2.1 (by simp [heq]))
    obtain ⟨ea, ha_link⟩ := hfirst hpa (by simpa using ha.2)
    obtain ⟨eb, hb_link⟩ := hfirst hpb (by simpa using hb.2)
    have heq : ea = eb := by
      by_contra hne
      have hfin : (G.incidenceSet x).Finite :=
        (finite_incidenceSet_toCompartmentGraph σ x).subset fun _ ⟨y, hy⟩ ↦ ⟨y, hG.isLink_mono hy⟩
      have h2 : 2 ≤ (G.incidenceSet x).ncard := by
        rw [← Set.ncard_pair hne]
        exact Set.ncard_le_ncard
          (fun e he ↦ he.elim (fun h ↦ h ▸ ⟨a, ha_link⟩) (fun h ↦ h ▸ ⟨b, hb_link⟩)) hfin
      omega
    subst heq; exact (hG.isLink_mono ha_link).right_unique (hG.isLink_mono hb_link)
  calc {y | G.Reachable x y}.ncard ≤ ({x} ∪ ({y | G.Reachable x y} \ {x})).ncard :=
        Set.ncard_le_ncard (fun y hy ↦ by by_cases h : y = x <;> simp [hy, h]) (Set.toFinite _)
    _ ≤ ({x} : Set _).ncard + ({y | G.Reachable x y} \ {x}).ncard := Set.ncard_union_le _ _
    _ ≤ 1 + 1 := by rw [Set.ncard_singleton]; exact Nat.add_le_add_left hsub 1

/-- General deterministic arc-blocking bound for any subgraph `G ≤ toCompartmentGraph σ` on the
circle (`d = 1`). -/
theorem ncard_reach_le_of_forall_arc_blocked {k m R : ℕ} [NeZero k] (hR : 1 ≤ R)
    {deg : CompartmentVertex 1 k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : IsAllowedPartialMatching σ)
    {G : Graph (CompartmentVertex 1 k m) (Sym2 (SimpleGraph.HalfEdge deg))}
    (hG : G ≤ toCompartmentGraph σ) (hGV : V(G) = Set.univ)
    (IsBlocked : CompartmentIdx 1 k → Prop)
    (hno_int : ∀ {u w v : CompartmentVertex 1 k m} {p : G.Walk u w},
      p.IsPath → v ∈ p.support → v ≠ u → v ≠ w → ¬ IsBlocked v.1)
    (hdeg1_of_blocked : ∀ x : CompartmentVertex 1 k m,
      IsBlocked x.1 → (G.incidenceSet x).ncard ≤ 1)
    (harc : ∀ i₀ : CompartmentIdx 1 k, ∃ r < R, IsBlocked (i₀ + r • (fun _ ↦ 1)))
    (x : CompartmentVertex 1 k m) :
    {y | G.Reachable x y}.ncard ≤ (R + 1) * m := by
  classical
  by_cases hm0 : m = 0
  · subst hm0; exact ((inferInstance : IsEmpty (CompartmentVertex 1 k 0)).false x).elim
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  by_cases hkR : k ≤ R
  · calc {y | G.Reachable x y}.ncard ≤ (Set.univ : Set (CompartmentVertex 1 k m)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = k * m := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_compartmentVertex]; simp
      _ ≤ (R + 1) * m := Nat.mul_le_mul_right m (by omega)
  let e₁ : CompartmentIdx 1 k := fun _ ↦ 1
  have hsub_add : ∀ (j : CompartmentIdx 1 k) {a b : ℕ}, a ≤ b →
      (j - b • e₁) + a • e₁ = j - (b - a) • e₁ :=
    fun j a b hab ↦ by ext c; simp [e₁, Nat.cast_sub hab]; ring
  have hsub_add' : ∀ (j : CompartmentIdx 1 k) {a b : ℕ}, a ≤ b →
      (j - a • e₁) + b • e₁ = j + (b - a) • e₁ :=
    fun j a b hab ↦ by ext c; simp [e₁, Nat.cast_sub hab]; ring
  by_cases hnon : ∃ z, G.Reachable x z ∧ ¬ IsBlocked z.1
  · rcases hnon with ⟨z, hxz, hznon⟩
    let j₀ := z.1
    have hL_ex : ∃ r, r < R ∧ IsBlocked (j₀ - r • e₁) := by
      obtain ⟨r, hr, hblk⟩ := harc (j₀ - (R - 1) • e₁)
      exact ⟨R - 1 - r, by omega, by rwa [← hsub_add j₀ (by omega : r ≤ R - 1)]⟩
    have hR_ex : ∃ r, r < R ∧ IsBlocked (j₀ + r • e₁) := harc j₀
    let r₁ := Nat.find hL_ex; let r₂ := Nat.find hR_ex
    have hr₁_spec : r₁ < R ∧ IsBlocked (j₀ - r₁ • e₁) := Nat.find_spec hL_ex
    have hr₂_spec : r₂ < R ∧ IsBlocked (j₀ + r₂ • e₁) := Nat.find_spec hR_ex
    have hr₁_pos : 1 ≤ r₁ := Nat.pos_of_ne_zero fun h0 ↦ hznon (by simpa [h0] using hr₁_spec.2)
    have hr₂_pos : 1 ≤ r₂ := Nat.pos_of_ne_zero fun h0 ↦ hznon (by simpa [h0] using hr₂_spec.2)
    have hr_sum_le : r₁ + r₂ ≤ R := by
      by_contra hgt; have hR_lt : R < r₁ + r₂ := Nat.lt_of_not_ge hgt
      obtain ⟨t, ht, hblk⟩ := harc (j₀ - (r₁ - 1) • e₁)
      by_cases htr : t < r₁
      · rw [hsub_add j₀ (by omega : t ≤ r₁ - 1)] at hblk
        exact Nat.find_min hL_ex (by omega : r₁ - 1 - t < r₁) ⟨by omega, hblk⟩
      · rw [hsub_add' j₀ (by omega : r₁ - 1 ≤ t)] at hblk
        exact Nat.find_min hR_ex (by omega : t - (r₁ - 1) < r₂) ⟨by omega, hblk⟩
    let bL := j₀ - r₁ • e₁; let bR := j₀ + r₂ • e₁
    let A := (Finset.Ioo 0 (r₁ + r₂)).image (fun s : ℕ ↦ bL + s • e₁)
    let B := (Finset.range (r₁ + r₂ + 1)).image (fun s : ℕ ↦ bL + s • e₁)
    have hAB : A ⊆ B := fun c hc ↦ by
      rcases Finset.mem_image.mp hc with ⟨s, hs, rfl⟩
      rw [Finset.mem_Ioo] at hs
      exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩
    have hbR_eq : bL + (r₁ + r₂) • e₁ = bR := by
      dsimp [bL, bR]; rw [hsub_add' j₀ (by omega : r₁ ≤ r₁ + r₂)]; simp
    have hbL_B : bL ∈ B := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    have hbR_B : bR ∈ B := Finset.mem_image.mpr ⟨r₁ + r₂, Finset.mem_range.mpr (by omega), hbR_eq⟩
    have hj₀_A : j₀ ∈ A := Finset.mem_image.mpr
      ⟨r₁, Finset.mem_Ioo.mpr ⟨hr₁_pos, by omega⟩, by dsimp [bL]; rw [hsub_add' j₀ le_rfl]; simp⟩
    have hstep : ∀ {a c : CompartmentIdx 1 k}, a ∈ A → c ∉ A →
        ProbabilityTheory.torusLeeDist a c ≤ 1 → (c = bL ∨ c = bR) := fun ha hc hdist ↦ by
      rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩; rw [Finset.mem_Ioo] at hs
      rcases (torusDist_le_one_iff_circle _ _).mp hdist with rfl | rfl | rfl
      · exact (hc ha).elim
      · have hsucc : (bL + s • e₁) + e₁ = bL + (s + 1) • e₁ := by
          ext i; simp [e₁, Nat.cast_add]; ring
        exact if hlt : s + 1 < r₁ + r₂ then (hc (Finset.mem_image.mpr
          ⟨s + 1, Finset.mem_Ioo.mpr ⟨by omega, hlt⟩, hsucc.symm⟩)).elim
        else Or.inr (by rw [hsucc, show s + 1 = r₁ + r₂ by omega, hbR_eq])
      · have hpred : (bL + s • e₁) - e₁ = bL + (s - 1) • e₁ := by
          ext i; simp [e₁, Nat.cast_sub (by omega : 1 ≤ s)]; ring
        exact if hpos : 0 < s - 1 then (hc (Finset.mem_image.mpr
          ⟨s - 1, Finset.mem_Ioo.mpr ⟨hpos, by omega⟩, hpred.symm⟩)).elim
        else Or.inl (by rw [hpred, show s - 1 = 0 by omega]; simp)
    have hwalk_in : ∀ {u y : CompartmentVertex 1 k m} (p : G.Walk u y),
        p.IsPath → u.1 ∈ A → y.1 ∉ B → False := by
      intro u y p hp huA hyB; induction p with
      | nil => exact hyB (hAB huA)
      | @cons u w y e h p' ih =>
        have hp'_cons := (Walk.isPath_cons e h p').mp hp
        by_cases hwA : w.1 ∈ A
        · exact ih hp'_cons.1 hwA hyB
        · have hbd := hstep huA hwA (areAllowedCompartments_iff.mp
            (areAllowedCompartments_of_isLink hσ (hG.isLink_mono h)))
          exact hno_int hp (by simp) (fun heq ↦ hp'_cons.2 (heq ▸ p'.start_mem_support))
            (fun heq ↦ hyB (heq ▸ hbd.elim (· ▸ hbL_B) (· ▸ hbR_B)))
            (hbd.elim (· ▸ hr₁_spec.2) (· ▸ hr₂_spec.2))
    have hsub_bi :
        {y | G.Reachable z y} ⊆ ((B.biUnion (compartmentFinset 1 k m) : Finset _) : Set _) := by
      intro y hy; simp only [Finset.mem_coe, Finset.mem_biUnion, mem_compartmentFinset]
      refine ⟨y.1, ?_, rfl⟩
      by_contra hyB; obtain ⟨p, hp⟩ := hy.exists_isPath; exact hwalk_in p hp hj₀_A hyB
    calc {y | G.Reachable x y}.ncard = {y | G.Reachable z y}.ncard := by
          congr 1; ext y; exact ⟨fun hxy ↦ hxz.symm.trans hxy, fun hzy ↦ hxz.trans hzy⟩
      _ ≤ #(B.biUnion (compartmentFinset 1 k m)) := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub_bi (Finset.finite_toSet _)
      _ ≤ ∑ i ∈ B, #(compartmentFinset 1 k m i) := Finset.card_biUnion_le
      _ = #B * m := by simp [card_compartmentFinset]
      _ ≤ (r₁ + r₂ + 1) * m := by gcongr; exact Finset.card_image_le.trans (by simp)
      _ ≤ (R + 1) * m := by gcongr
  · push Not at hnon
    have hle2 : {y | G.Reachable x y}.ncard ≤ 2 :=
      ncard_reach_le_two_of_no_internal hG x
        (fun {y} {p} {v} hp hvp hvx hvy ↦ hno_int hp hvp hvx hvy
          (hnon v ((p.takeUntil v hvp).reachable (hGV ▸ Set.mem_univ x))))
        (hdeg1_of_blocked x (hnon x (Reachable.refl (hGV ▸ Set.mem_univ x))))
    exact hle2.trans ((show 2 ≤ (1 + 1) * 1 by omega).trans (Nat.mul_le_mul (by omega) hm1))

/-- Deterministic circle component-size bound (`d = 1`): if every consecutive arc of length `R`
(`1 ≤ R`) on `CompartmentIdx 1 k` contains at least one barrier compartment, then every connected
component of `toCompartmentGraph σ` (for any `IsAllowedPartialMatching σ`) has size at most
`(R + 1) * m`. -/
theorem largestComponentSize_le_of_forall_arc_exists_barrier {k m R : ℕ} [NeZero k] (hR : 1 ≤ R)
    {deg : CompartmentVertex 1 k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : IsAllowedPartialMatching σ)
    (harc : ∀ i₀ : CompartmentIdx 1 k, ∃ r < R, IsBarrierCompartment deg (i₀ + r • (fun _ ↦ 1))) :
    largestComponentSize σ ≤ (R + 1) * m := by
  rw [largestComponentSize_def]
  refine Finset.sup_le fun x _ ↦ ?_
  have hcard : #(componentFinset σ x) = {y | (toCompartmentGraph σ).Reachable x y}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [mem_componentFinset]
  rw [hcard]
  exact ncard_reach_le_of_forall_arc_blocked hR hσ le_rfl (vertexSet_toCompartmentGraph σ)
    (IsBarrierCompartment deg)
    (fun hp hv hvu hvw ↦ (not_isBarrierCompartment_of_isPath_internal hp hv hvu hvw).2)
    (fun y hy ↦ (ncard_incidenceSet_toCompartmentGraph_le σ y).trans
      (hy y (mem_compartmentFinset.mpr rfl)))
    harc x

/-- Compartmentwise degree vectors `(fun s : Fin m ↦ deg (i, s))` are mutually independent across
compartments `i : CompartmentIdx d k` under `degSampleMeasure d k m D`. -/
theorem iIndepFun_compartmentDeg_degSampleMeasure (d k m : ℕ) [NeZero k] (D : Measure ℕ)
    [IsProbabilityMeasure D] :
    iIndepFun (fun (i : CompartmentIdx d k) (deg : CompartmentVertex d k m → ℕ) (s : Fin m) ↦
      deg (i, s)) (degSampleMeasure d k m D) := by
  let M : Measure (CompartmentIdx d k → Fin m → ℕ) :=
    Measure.pi (fun _ : CompartmentIdx d k ↦ Measure.pi (fun _ : Fin m ↦ D))
  let e : (CompartmentIdx d k → Fin m → ℕ) ≃ (CompartmentVertex d k m → ℕ) :=
    (Equiv.curry (CompartmentIdx d k) (Fin m) ℕ).symm
  have hmap : M.map e = degSampleMeasure d k m D := by
    rw [degSampleMeasure_def]
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    have hpre : e ⁻¹' (Set.univ.pi t) = Set.univ.pi (fun i ↦ Set.univ.pi (fun s ↦ t (i, s))) := by
      ext f; simp [e, Equiv.curry]
    rw [Measure.map_apply Measurable.of_discrete (.univ_pi ht), hpre, Measure.pi_pi]
    simp only [Measure.pi_pi, Fintype.prod_prod_type]
  have hind := iIndepFun_pi (μ := fun _ : CompartmentIdx d k ↦ Measure.pi (fun _ : Fin m ↦ D))
    (fun _ ↦ aemeasurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hmeas
  rw [← hmap]
  have hmeas_int : MeasurableSet (⋂ i ∈ S, (fun (deg : CompartmentVertex d k m → ℕ) (s : Fin m) ↦
      deg (i, s)) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete
  rw [Measure.map_apply Measurable.of_discrete hmeas_int]
  have hpre_eq : e ⁻¹' (⋂ i ∈ S, (fun (deg : CompartmentVertex d k m → ℕ) (s : Fin m) ↦
      deg (i, s)) ⁻¹' sets i) =
      ⋂ i ∈ S, (fun f : CompartmentIdx d k → Fin m → ℕ ↦ f i) ⁻¹' sets i := by ext f; simp [e]
  change M (e ⁻¹' (⋂ i ∈ S, (fun (deg : CompartmentVertex d k m → ℕ) (s : Fin m) ↦
      deg (i, s)) ⁻¹' sets i)) = _
  rw [hpre_eq]
  refine (hind S fun i hi ↦ hmeas i hi).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact congr_arg M (by ext f; simp [e])

/-- Probability that compartment `i` is a barrier compartment under `degSampleMeasure d k m D`. -/
theorem degSampleMeasure_real_isBarrierCompartment (d k m : ℕ) [NeZero k] (D : Measure ℕ)
    [IsProbabilityMeasure D] (i : CompartmentIdx d k) :
    (degSampleMeasure d k m D).real {deg | IsBarrierCompartment deg i} =
      (D.real {r : ℕ | r ≤ 1}) ^ m := by
  have hset : {deg : CompartmentVertex d k m → ℕ | IsBarrierCompartment deg i} =
      ((compartmentFinset d k m i : Set (CompartmentVertex d k m)).pi fun _ ↦
        {r : ℕ | r ≤ 1}) := by ext deg; simp [isBarrierCompartment_iff]
  rw [measureReal_def, hset, degSampleMeasure_def, Measure.pi_pi_finset, Finset.prod_const,
    card_compartmentFinset, ENNReal.toReal_pow, measureReal_def]

private lemma degSampleMeasure_real_biInter_block {d k m : ℕ} [NeZero k] (D : Measure ℕ)
    [IsProbabilityMeasure D] (P : (Fin m → ℕ) → Prop) (S : Finset (CompartmentIdx d k)) :
    (degSampleMeasure d k m D).real
        (⋂ i ∈ S, {deg : CompartmentVertex d k m → ℕ | P (fun s ↦ deg (i, s))}) =
      ∏ i ∈ S, (degSampleMeasure d k m D).real {deg | P (fun s ↦ deg (i, s))} := by
  have hmeas : ∀ i ∈ S,
      MeasurableSet[(MeasurableSpace.pi : MeasurableSpace (Fin m → ℕ)).comap
        (fun (deg : CompartmentVertex d k m → ℕ) (s : Fin m) ↦ deg (i, s))]
        ((fun (deg : CompartmentVertex d k m → ℕ) (s : Fin m) ↦ deg (i, s)) ⁻¹'
          {g : Fin m → ℕ | P g}) := fun _ _ ↦ ⟨_, MeasurableSet.of_discrete, rfl⟩
  have hbi := (iIndepFun_compartmentDeg_degSampleMeasure d k m D).meas_biInter hmeas
  simp_rw [measureReal_def]; exact (congrArg ENNReal.toReal hbi).trans (ENNReal.toReal_prod _ _)

/-- Probability that none of the compartments in `S` is a barrier compartment under
`degSampleMeasure d k m D`. -/
theorem degSampleMeasure_real_noBarrier_biInter (d k m : ℕ) [NeZero k] (D : Measure ℕ)
    [IsProbabilityMeasure D] (S : Finset (CompartmentIdx d k)) :
    (degSampleMeasure d k m D).real
        {deg : CompartmentVertex d k m → ℕ | ∀ i ∈ S, ¬ IsBarrierCompartment deg i} =
      (1 - (D.real {r : ℕ | r ≤ 1}) ^ m) ^ #S := by
  rw [show {deg : CompartmentVertex d k m → ℕ | ∀ i ∈ S, ¬ IsBarrierCompartment deg i} =
        ⋂ i ∈ S, {deg | ¬ ∀ s : Fin m, deg (i, s) ≤ 1} by ext deg; simp,
    degSampleMeasure_real_biInter_block D (fun g : Fin m → ℕ ↦ ¬ ∀ s, g s ≤ 1) S]
  have hterm : ∀ i ∈ S, (degSampleMeasure d k m D).real {deg | ¬ ∀ s : Fin m, deg (i, s) ≤ 1} =
      1 - (D.real {r : ℕ | r ≤ 1}) ^ m := fun i _ ↦ by
    rw [show {deg : CompartmentVertex d k m → ℕ | ¬ ∀ s : Fin m, deg (i, s) ≤ 1} =
          {deg | IsBarrierCompartment deg i}ᶜ by ext deg; simp,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      degSampleMeasure_real_isBarrierCompartment]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

private lemma card_arc_compartmentIdx_one {k R : ℕ} (hRk : R ≤ k)
    (i₀ : CompartmentIdx 1 k) :
    #((Finset.range R).image (fun r : ℕ ↦ i₀ + r • (fun _ ↦ 1))) = R := by
  refine (Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_).trans (Finset.card_range R)
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  have hval := congrArg ZMod.val (by simpa using congrFun hab 0 : (a : ZMod k) = (b : ZMod k))
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hval

/-- Exact geometric tail law of the non-barrier run length along an arc of length `R ≤ k` on the
circle (`d = 1`). -/
theorem degSampleMeasure_real_noBarrier_arc_eq_geometric {k m R : ℕ} [NeZero k] (hRk : R ≤ k)
    (D : Measure ℕ) [IsProbabilityMeasure D] (hp : 0 < D.real {r : ℕ | r ≤ 1})
    (i₀ : CompartmentIdx 1 k) :
    (degSampleMeasure 1 k m D).real
        {deg | ∀ r < R, ¬ IsBarrierCompartment deg (i₀ + r • (fun _ ↦ 1))} =
      (geometricMeasure ⟨(D.real {r : ℕ | r ≤ 1}) ^ m,
        pow_nonneg measureReal_nonneg m,
        pow_le_one₀ measureReal_nonneg measureReal_le_one⟩).real {r : ℕ | R ≤ r} := by
  let S := (Finset.range R).image (fun r : ℕ ↦ i₀ + r • (fun _ ↦ 1))
  let q : unitInterval := ⟨(D.real {r : ℕ | r ≤ 1}) ^ m,
    pow_nonneg measureReal_nonneg m, pow_le_one₀ measureReal_nonneg measureReal_le_one⟩
  have hq : q ≠ 0 := fun h0 ↦ (pow_pos hp m).ne' (congrArg Subtype.val h0)
  rw [show {deg : CompartmentVertex 1 k m → ℕ |
        ∀ r < R, ¬ IsBarrierCompartment deg (i₀ + r • (fun _ ↦ 1))} =
      {deg | ∀ i ∈ S, ¬ IsBarrierCompartment deg i} by ext deg; simp [S],
    degSampleMeasure_real_noBarrier_biInter 1 k m D S, card_arc_compartmentIdx_one hRk i₀,
    TauCeti.Probability.geometricMeasure_real_Ici hq R]

/-- Union bound over the `k` starting positions on the circle: the probability that some
consecutive arc of length `R ≤ k` has no barrier compartment is at most
`k * (1 - (D.real {r | r ≤ 1}) ^ m) ^ R`. -/
theorem degSampleMeasure_real_exists_noBarrier_arc_le {k m R : ℕ} [NeZero k] (hRk : R ≤ k)
    (D : Measure ℕ) [IsProbabilityMeasure D] :
    (degSampleMeasure 1 k m D).real
        {deg | ¬ ∀ i₀ : CompartmentIdx 1 k,
          ∃ r < R, IsBarrierCompartment deg (i₀ + r • (fun _ ↦ 1))} ≤
      (k : ℝ) * (1 - (D.real {r : ℕ | r ≤ 1}) ^ m) ^ R := by
  let e₁ : CompartmentIdx 1 k := fun _ ↦ 1
  rw [show {deg : CompartmentVertex 1 k m → ℕ |
        ¬ ∀ i₀ : CompartmentIdx 1 k, ∃ r < R, IsBarrierCompartment deg (i₀ + r • e₁)} =
      ⋃ i₀ : CompartmentIdx 1 k, {deg | ∀ r < R, ¬ IsBarrierCompartment deg (i₀ + r • e₁)} by
        ext deg; simp]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hterm : ∀ i₀ : CompartmentIdx 1 k, (degSampleMeasure 1 k m D).real
      {deg | ∀ r < R, ¬ IsBarrierCompartment deg (i₀ + r • e₁)} =
      (1 - (D.real {r : ℕ | r ≤ 1}) ^ m) ^ R := fun i₀ ↦ by
    let S := (Finset.range R).image (fun r : ℕ ↦ i₀ + r • e₁)
    rw [show {deg : CompartmentVertex 1 k m → ℕ |
          ∀ r < R, ¬ IsBarrierCompartment deg (i₀ + r • e₁)} =
        {deg | ∀ i ∈ S, ¬ IsBarrierCompartment deg i} by ext deg; simp [S],
      degSampleMeasure_real_noBarrier_biInter 1 k m D S, card_arc_compartmentIdx_one hRk i₀]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_compartmentIdx, pow_one, nsmul_eq_mul]
  exact le_rfl

/-! ### 3. Proposition 5.1 and explicit supercritical contrast witness -/

private lemma log_le_const_mul_rpow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ c * (n : ℝ) ^ δ := by
  have h1 := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hδ).bound hc)
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  simpa [Real.norm_of_nonneg (Real.log_nonneg hn1'),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) δ)] using hn

/-- Exponential-stretch tail bound: if `k n ≤ M * n`, `q n ≥ c₀ * n ^ (-γ)` with `γ < 1`, and
`R n ≥ c₁ * n ^ η` with `η > γ`, then `k n * (1 - q n) ^ R n → 0`. -/
theorem tendsto_mul_one_sub_pow_zero {k : ℕ → ℕ} {q : ℕ → ℝ} {R : ℕ → ℕ}
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hq0 : ∀ᶠ n : ℕ in atTop, 0 ≤ q n)
    (hq1 : ∀ᶠ n : ℕ in atTop, q n ≤ 1) {γ : ℝ} (_hγ0 : 0 ≤ γ) (_hγ1 : γ < 1)
    (hq_lb : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ (-γ) ≤ q n)
    {M : ℝ} (hM : 0 < M) (hk_ub : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ M * (n : ℝ))
    {c₁ : ℝ} (hc₁ : 0 < c₁) {η : ℝ} (hη : γ < η)
    (hR_lb : ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ η ≤ (R n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) * (1 - q n) ^ R n) atTop (𝓝 0) := by
  let δ := η - γ
  have hδ : 0 < δ := sub_pos.mpr hη
  let C := c₀ * c₁
  have hC : 0 < C := mul_pos hc₀ hc₁
  have h_lin : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(C * (n : ℝ) ^ δ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by positivity : 0 < C / 2)))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [log_le_const_mul_rpow (by positivity : 0 < C / 2) hδ,
      eventually_ge_atTop 1] with n hln hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (n : ℝ) * Real.exp (-(C * (n : ℝ) ^ δ))
      _ = Real.exp (Real.log (n : ℝ) - C * (n : ℝ) ^ δ) := by
          rw [Real.exp_sub, Real.exp_log hn_pos, div_eq_mul_inv, Real.exp_neg]
      _ ≤ Real.exp (-(C / 2 * (n : ℝ) ^ δ)) := Real.exp_le_exp.mpr (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_assoc] using h_lin.const_mul M)
    (hq1.mono fun n h ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr h) _)) ?_
  filter_upwards [hq0, hq1, hq_lb, hk_ub, hR_lb, eventually_ge_atTop 1]
    with n _ hqn1 hlb hkub hRlb hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1q : 0 ≤ 1 - q n := sub_nonneg.mpr hqn1
  have hpow_exp : (1 - q n) ^ R n ≤ Real.exp (-((R n : ℝ) * q n)) :=
    (pow_le_pow_left₀ h1q (Real.one_sub_le_exp_neg (q n)) _).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf)
  have hprod : C * (n : ℝ) ^ δ ≤ (R n : ℝ) * q n := calc
    C * (n : ℝ) ^ δ = (c₁ * (n : ℝ) ^ η) * (c₀ * (n : ℝ) ^ (-γ)) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos, show η + -γ = δ by dsimp [δ]; ring]
          dsimp [C]; ring
    _ ≤ (R n : ℝ) * q n := mul_le_mul hRlb hlb (by positivity) (by positivity)
  calc (k n : ℝ) * (1 - q n) ^ R n
    _ ≤ (M * (n : ℝ)) * Real.exp (-((R n : ℝ) * q n)) :=
        mul_le_mul hkub hpow_exp (pow_nonneg h1q _) (by positivity)
    _ ≤ M * ((n : ℝ) * Real.exp (-(C * (n : ℝ) ^ δ))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg hprod)) (Nat.cast_nonneg _)) hM.le

/-- Sublinearity of `largestComponentSize` on the circle (`d = 1`) whenever `k n * m n ≍ n`,
`m n / n → 0`, and the single-compartment barrier probability decays slower than `n ^ (-γ)`
with `γ < 1`. -/
theorem circle_sublinear_of_barrier_tail {m k : ℕ → ℕ} [∀ n, NeZero (k n)]
    (D : Measure ℕ) [IsProbabilityMeasure D]
    (hk_lb : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ≤ ((k n * m n : ℕ) : ℝ))
    (hk_ub : ∃ c₂ : ℝ, ∀ᶠ n : ℕ in atTop, ((k n * m n : ℕ) : ℝ) ≤ c₂ * (n : ℝ))
    (hm_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ m n)
    (hm_div : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    {c₀ γ : ℝ} (hc₀ : 0 < c₀) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hp_lb : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ^ (-γ) ≤ (D.real {r : ℕ | r ≤ 1}) ^ m n) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (annealedLargestComponentMeasure 1 (k n) (m n) D).real {L : ℕ | ε < (L : ℝ) / (n : ℝ)})
      atTop (𝓝 0) := by
  intro ε hε
  let p := D.real {r : ℕ | r ≤ 1}
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  by_cases hp_eq : p = 1
  · have hm_ev : ∀ᶠ n : ℕ in atTop, (2 : ℝ) * (m n : ℝ) ≤ ε * (n : ℝ) := by
      filter_upwards [hm_div.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
        eventually_ge_atTop 1] with n hn hn1
      linarith [(div_lt_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mp hn]
    have hzero : ∀ᶠ n : ℕ in atTop, (annealedLargestComponentMeasure 1 (k n) (m n) D).real
        {L : ℕ | ε < (L : ℝ) / (n : ℝ)} = 0 := by
      filter_upwards [hm_ev, eventually_ge_atTop 1] with n hmn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      let E : Set (CompartmentVertex 1 (k n) (m n) → ℕ) :=
        {deg | ∀ i₀ : CompartmentIdx 1 (k n),
          ∃ r < 1, IsBarrierCompartment deg (i₀ + r • (fun _ ↦ 1))}
      have hle := annealedLargestComponentMeasure_real_le_of_forall (d := 1) (k := k n) (m := m n)
        (D := D) (E := E) (S := {L : ℕ | ε < (L : ℝ) / (n : ℝ)}) fun deg hdeg σ hσ hL ↦ by
        have hsz' : (largestComponentSize σ : ℝ) ≤ (2 : ℝ) * (m n : ℝ) := by
          exact_mod_cast
            largestComponentSize_le_of_forall_arc_exists_barrier (R := 1) le_rfl hσ hdeg
        exact absurd hL (not_lt.mpr ((div_le_iff₀ hn_pos).mpr (hsz'.trans hmn)))
      have hE := degSampleMeasure_real_exists_noBarrier_arc_le (m := m n)
        (Nat.succ_le_of_lt (NeZero.pos (k n))) D
      rw [show (D.real {r : ℕ | r ≤ 1}) ^ m n = 1 by simpa [p] using congrArg (· ^ m n) hp_eq,
        sub_self, zero_pow (Nat.succ_ne_zero 0), mul_zero] at hE
      exact le_antisymm (hle.trans hE) measureReal_nonneg
    exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  · have hp_lt : p < 1 := lt_of_le_of_ne hp1 hp_eq
    have hp_pos : 0 < p := hp0.lt_of_ne' fun hz ↦ by
      obtain ⟨n, _, hlb, hn1⟩ := (hm_pos.and (hp_lb.and (eventually_ge_atTop 1))).exists
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hzpow : p ^ m n = 0 := by rw [hz, zero_pow (by omega)]
      linarith [mul_pos hc₀ (Real.rpow_pos_of_pos hn_pos (-γ))]
    let Lp := -Real.log p
    have hLp : 0 < Lp := neg_pos.mpr (Real.log_neg hp_pos hp_lt)
    let A := γ / Lp
    let B := max (-Real.log c₀ / Lp) 0
    have hm_log : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ A * Real.log (n : ℝ) + B := by
      filter_upwards [hp_lb, eventually_ge_atTop 1] with n hlb hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_le := Real.log_le_log (mul_pos hc₀ (Real.rpow_pos_of_pos hn_pos _)) hlb
      rw [Real.log_mul hc₀.ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos,
        Real.log_pow] at hlog_le
      have hmul_Lp : (m n : ℝ) * Lp ≤ γ * Real.log (n : ℝ) - Real.log c₀ := by
        dsimp [Lp]; linarith
      have hB_le : -Real.log c₀ / Lp ≤ B := le_max_left _ _
      linarith [(le_div_iff₀ hLp).mpr hmul_Lp, show (γ * Real.log (n : ℝ) - Real.log c₀) / Lp =
        A * Real.log (n : ℝ) + (-Real.log c₀ / Lp) by dsimp [A]; ring]
    rcases hk_lb with ⟨c₁, hc₁, hklb⟩; rcases hk_ub with ⟨c₂, hkub⟩
    let M := max c₂ 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
    have hk_ub' : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ M * (n : ℝ) := by
      filter_upwards [hkub, hm_pos] with n hle hm
      calc (k n : ℝ) ≤ (k n : ℝ) * (m n : ℝ) :=
            le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hm)
        _ ≤ c₂ * (n : ℝ) := by simpa [Nat.cast_mul] using hle
        _ ≤ M * (n : ℝ) := mul_le_mul_of_nonneg_right (le_max_left c₂ 1) (Nat.cast_nonneg _)
    let η := (γ + 1) / 2
    have hη_gt : γ < η := by dsimp [η]; linarith
    let R : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ η)
    have hR_m_div : Tendsto (fun n : ℕ ↦ ((R n + 1 : ℕ) : ℝ) * (m n : ℝ) / (n : ℝ))
        atTop (𝓝 0) := by
      let δ₂ := (1 - η) / 2
      have hδ₂ : 0 < δ₂ := by dsimp [δ₂, η]; linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using ((tendsto_rpow_neg_atTop hδ₂).comp
          tendsto_natCast_atTop_atTop).const_mul (3 * (A + B)))
        (Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [hm_log, log_le_const_mul_rpow zero_lt_one hδ₂, eventually_ge_atTop 1]
        with n hm_l hln hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hpow_ge1 : 1 ≤ (n : ℝ) ^ η := Real.one_le_rpow hn1' (by linarith)
      have hR_le : ((R n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ η := by
        have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ η by positivity)
        push_cast; linarith
      have hm_le : (m n : ℝ) ≤ (A + B) * (n : ℝ) ^ δ₂ := calc
        (m n : ℝ) ≤ A * Real.log (n : ℝ) + B := hm_l
        _ ≤ A * (n : ℝ) ^ δ₂ + B * (n : ℝ) ^ δ₂ := add_le_add
            (mul_le_mul_of_nonneg_left
              (by simpa only [one_mul] using hln) (div_nonneg hγ0 hLp.le))
            (le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_rpow hn1' hδ₂.le))
        _ = (A + B) * (n : ℝ) ^ δ₂ := by ring
      calc ((R n + 1 : ℕ) : ℝ) * (m n : ℝ) / (n : ℝ)
        _ ≤ (3 * (n : ℝ) ^ η) * ((A + B) * (n : ℝ) ^ δ₂) / (n : ℝ) := by gcongr
        _ = 3 * (A + B) * ((n : ℝ) ^ η * (n : ℝ) ^ δ₂ / (n : ℝ)) := by ring
        _ = 3 * (A + B) * (n : ℝ) ^ (-δ₂) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos,
              ← Real.rpow_add hn_pos]; congr 2; dsimp [δ₂]; ring
    have hq_tail : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (1 - p ^ m n) ^ R n) atTop (𝓝 0) :=
      tendsto_mul_one_sub_pow_zero hc₀ (Eventually.of_forall fun _ ↦ pow_nonneg hp0 _)
        (Eventually.of_forall fun _ ↦ pow_le_one₀ hp0 hp1) hγ0 hγ1 hp_lb hM hk_ub' zero_lt_one
        hη_gt (Eventually.of_forall fun n ↦ by simpa using Nat.le_ceil ((n : ℝ) ^ η))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq_tail
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hR_m_div.eventually (Iio_mem_nhds hε),
      hR_m_div.eventually (Iio_mem_nhds hc₁), hklb, hm_pos, eventually_ge_atTop 1]
      with n hε_n hc₁_n hkm_lb hm1 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hRm_ε : ((R n + 1 : ℕ) : ℝ) * (m n : ℝ) ≤ ε * (n : ℝ) :=
      ((div_lt_iff₀ hn_pos).mp hε_n).le
    have hRk : R n ≤ k n := by
      have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (R n : ℝ) * (m n : ℝ) ≤ ((R n + 1 : ℕ) : ℝ) * (m n : ℝ) := by gcongr; norm_num
      have h3 : (R n : ℝ) * (m n : ℝ) < (k n : ℝ) * (m n : ℝ) := by
        have := h1.trans_lt (((div_lt_iff₀ hn_pos).mp hc₁_n).trans_le hkm_lb)
        rwa [Nat.cast_mul] at this
      exact_mod_cast ((mul_lt_mul_iff_left₀ hm_pos').mp h3).le
    have hR1 : 1 ≤ R n := Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hn_pos _)
    refine (annealedLargestComponentMeasure_real_le_of_forall (d := 1) (k := k n) (m := m n)
      (D := D) (E := {deg | ∀ i₀ : CompartmentIdx 1 (k n),
        ∃ r < R n, IsBarrierCompartment deg (i₀ + r • (fun _ ↦ 1))})
      (S := {L : ℕ | ε < (L : ℝ) / (n : ℝ)}) fun deg hdeg σ hσ hL ↦ ?_).trans
        (degSampleMeasure_real_exists_noBarrier_arc_le (m := m n) hRk D)
    have hsz' : (largestComponentSize σ : ℝ) ≤ ((R n + 1 : ℕ) : ℝ) * (m n : ℝ) := by
      exact_mod_cast largestComponentSize_le_of_forall_arc_exists_barrier hR1 hσ hdeg
    exact absurd hL (not_lt.mpr ((div_le_iff₀ hn_pos).mpr (hsz'.trans hRm_ε)))

/-- **Proposition 5.1 (sublinear largest component on the circle)**: on the discrete circle
(`d = 1`) with constant compartment size `m n = lam ≥ 1`, `k n * lam / n → 1`, and i.i.d.
vertex degrees from `D` satisfying `D.real {r | r ≤ 1} > 0`, `L₁(G_n) / n → 0` in probability. -/
theorem tendsto_largestComponent_div_zero_circle_const {k : ℕ → ℕ} [∀ n, NeZero (k n)]
    {lam : ℕ} (hlam : 1 ≤ lam)
    (hk : Tendsto (fun n : ℕ ↦ ((k n * lam : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (D : Measure ℕ) [IsProbabilityMeasure D] (hp : 0 < D.real {r : ℕ | r ≤ 1}) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (annealedLargestComponentMeasure 1 (k n) lam D).real {L : ℕ | ε < (L : ℝ) / (n : ℝ)})
      atTop (𝓝 0) := by
  have hk_lb : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ≤ ((k n * lam : ℕ) : ℝ) :=
    ⟨1 / 2, by norm_num, (hk.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (eventually_ge_atTop 1) |>.mono fun n ⟨hn, hn1⟩ ↦
        ((lt_div_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mp hn).le⟩
  have hk_ub : ∃ c₂ : ℝ, ∀ᶠ n : ℕ in atTop, ((k n * lam : ℕ) : ℝ) ≤ c₂ * (n : ℝ) :=
    ⟨2, (hk.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
      (eventually_ge_atTop 1) |>.mono fun n ⟨hn, hn1⟩ ↦
        ((div_lt_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mp hn).le⟩
  refine circle_sublinear_of_barrier_tail D hk_lb hk_ub (Eventually.of_forall fun _ ↦ hlam)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) (pow_pos hp lam) le_rfl
    zero_lt_one (Eventually.of_forall fun _ ↦ by simp [Real.rpow_zero])

/-- **Proposition 5.1 (`TendstoInMeasure` form)**: `(largestComponentSize (ω n).2 : ℝ) / n → 0`
in probability under `annealedSeqMeasure 1 k (fun _ ↦ lam) D`. -/
theorem tendstoInMeasure_largestComponent_div_zero_circle_const {k : ℕ → ℕ} [∀ n, NeZero (k n)]
    {lam : ℕ} (hlam : 1 ≤ lam)
    (hk : Tendsto (fun n : ℕ ↦ ((k n * lam : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (D : Measure ℕ) [IsProbabilityMeasure D] (hp : 0 < D.real {r : ℕ | r ≤ 1}) :
    TendstoInMeasure (annealedSeqMeasure 1 k (fun _ ↦ lam) D)
      (fun n ω ↦ (largestComponentSize (ω n).2 : ℝ) / (n : ℝ)) atTop 0 :=
  tendstoInMeasure_largestComponent_div_zero_of_real
    (tendsto_largestComponent_div_zero_circle_const hlam hk D hp)

/-- Explicit supercritical degree law $D = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_3$ contrasting
the standard configuration model with Proposition 5.1. -/
theorem exists_counterexample_supercritical_degree_law :
    ∃ (D : Measure ℕ) (_ : IsProbabilityMeasure D),
      0 < D.real {r : ℕ | r ≤ 1} ∧
      (∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D) ∧
      0 < (∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D) ∧
      twoStageExtinctionProb D < 1 := by
  let D : Measure ℕ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3
  have hD_prob : IsProbabilityMeasure D := by
    rw [isProbabilityMeasure_iff]; simp [D, ENNReal.inv_two_add_inv_two]
  have hp : 0 < D.real {r : ℕ | r ≤ 1} := by
    rw [measureReal_def, show D {r : ℕ | r ≤ 1} = 1 / 2 by
      simp [D, Measure.dirac_apply' _ MeasurableSet.of_discrete]]; norm_num
  have hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D :=
    ⟨1, one_pos, ((integrable_dirac (by norm_num)).smul_measure (by norm_num)).add_measure
      ((integrable_dirac (by norm_num)).smul_measure (by norm_num))⟩
  have hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D := by
    rw [show D = _ from rfl, integral_add_measure
      ((integrable_dirac (by norm_num)).smul_measure (by norm_num))
      ((integrable_dirac (by norm_num)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; norm_num
  exact ⟨D, hD_prob, hp, hmgf, hsuper, (twoStageExtinctionProb_mem_Ico hmgf hsuper).2⟩

/-! ### 4. Higher-dimensional site-percolation argument -/

private def torusGraph (d k : ℕ) : SimpleGraph (CompartmentIdx d k) where
  Adj i j := i ≠ j ∧ AreAllowedCompartments i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def torusStep {d k : ℕ} (i : CompartmentIdx d k) :
    Option (Fin d × Bool) → CompartmentIdx d k
  | none => i
  | some (a, true) => Function.update i a (i a + 1)
  | some (a, false) => Function.update i a (i a - 1)

private lemma exists_torusStep_eq {d k : ℕ} [NeZero k] {i j : CompartmentIdx d k}
    (h : AreAllowedCompartments i j) : ∃ c, torusStep i c = j := by
  by_cases hij : i = j
  · exact ⟨none, hij⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a : Fin d, i a ≠ j a := by
    by_contra hcon; push Not at hcon; exact hij (funext hcon)
  have hsum : ∑ a : Fin d, ProbabilityTheory.torusCoordDist k (i a) (j a) ≤ 1 := by
    simpa [areAllowedCompartments_iff, ProbabilityTheory.torusLeeDist_def] using h
  have ha₀_pos : 1 ≤ ProbabilityTheory.torusCoordDist k (i a₀) (j a₀) :=
    Nat.pos_of_ne_zero fun hz ↦ ha₀ ((ProbabilityTheory.torusCoordDist_eq_zero_iff k).mp hz)
  have hother : ∀ b : Fin d, b ≠ a₀ → j b = i b := fun b hb ↦ by
    have hsub := Finset.sum_le_sum_of_subset (f := fun a ↦
      ProbabilityTheory.torusCoordDist k (i a) (j a)) (Finset.subset_univ {a₀, b})
    rw [Finset.sum_pair hb.symm] at hsub
    exact ((ProbabilityTheory.torusCoordDist_eq_zero_iff k).mp (by omega)).symm
  have ha₀_eq : ProbabilityTheory.torusCoordDist k (i a₀) (j a₀) = 1 := le_antisymm
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a₀)).trans hsum) ha₀_pos
  rw [ProbabilityTheory.torusCoordDist_def] at ha₀_eq
  rcases min_choice (i a₀ - j a₀).val (j a₀ - i a₀).val with hmin | hmin <;> rw [hmin] at ha₀_eq
  · refine ⟨some (a₀, false), funext fun b ↦ ?_⟩
    by_cases hb : b = a₀
    · subst hb
      have hv : i b - j b = 1 := by rw [← ZMod.natCast_zmod_val (i b - j b), ha₀_eq, Nat.cast_one]
      simp only [torusStep, Function.update_self]; rw [← hv]; ring
    · simp [torusStep, Function.update_of_ne hb, hother b hb]
  · refine ⟨some (a₀, true), funext fun b ↦ ?_⟩
    by_cases hb : b = a₀
    · subst hb
      have hv : j b - i b = 1 := by rw [← ZMod.natCast_zmod_val (j b - i b), ha₀_eq, Nat.cast_one]
      simp only [torusStep, Function.update_self]; rw [← hv]; ring
    · simp [torusStep, Function.update_of_ne hb, hother b hb]

private lemma card_torusBall_one_le (d k : ℕ) [NeZero k] (i : CompartmentIdx d k) :
    #(ProbabilityTheory.torusBall i 1) ≤ 2 * d + 1 := by
  classical
  have hsub : ProbabilityTheory.torusBall i 1 ⊆ Finset.univ.image (torusStep i) := fun j hj ↦ by
    obtain ⟨c, hc⟩ := exists_torusStep_eq (mem_torusBall_one_iff_areAllowedCompartments.mp hj)
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (by simp [Fintype.card_option]; ring))

private lemma exists_closedWalk_cover_of_isTree :
    ∀ (n : ℕ) {W : Type} [Fintype W] (T : SimpleGraph W),
      T.IsTree → Fintype.card W = n → ∀ r : W,
        ∃ q : T.Walk r r, q.length = 2 * (n - 1) ∧ ∀ v : W, v ∈ q.support
  | 0, _, _, _, _, hcard, r => False.elim (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨r⟩) hcard)
  | 1, W, _, _, _, hcard, r => by
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact ⟨.nil, by simp, fun v ↦ by rw [Subsingleton.elim v r]; simp⟩
  | n + 2, W, _, T, hT, hcard, r => by
    classical
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv, hdu, hdv⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨w, hwr, hdw⟩ : ∃ w : W, w ≠ r ∧ T.degree w = 1 :=
      if hur : u = r then ⟨v, hur ▸ huv.symm, hdv⟩ else ⟨u, hur, hdu⟩
    obtain ⟨u₀, hu₀_set⟩ := Finset.card_eq_one.mp hdw
    have hwu₀ : T.Adj w u₀ := by
      rw [← SimpleGraph.mem_neighborFinset, hu₀_set]; exact Finset.mem_singleton_self u₀
    have hu₀w : u₀ ≠ w := hwu₀.ne.symm
    let T' := T.induce ({w}ᶜ : Set W)
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdw, hT.isAcyclic.induce _⟩
    have hcard' : Fintype.card ↥({w}ᶜ : Set W) = n + 1 := by
      rw [Fintype.card_compl_set, show Fintype.card ↥({w} : Set W) = 1 by simp, hcard]; omega
    obtain ⟨q', hq'len, hq'cov⟩ :=
      exists_closedWalk_cover_of_isTree (n + 1) T' hT' hcard' ⟨r, hwr.symm⟩
    let q := q'.map (SimpleGraph.Embedding.induce (G := T) ({w}ᶜ : Set W)).toHom
    have hstart : (SimpleGraph.Embedding.induce (G := T) ({w}ᶜ : Set W)).toHom ⟨r, hwr.symm⟩ =
        r := rfl
    have hu₀_q : u₀ ∈ q.support := by
      rw [SimpleGraph.Walk.support_map, List.mem_map]; exact ⟨⟨u₀, hu₀w⟩, hq'cov ⟨u₀, hu₀w⟩, rfl⟩
    obtain ⟨q₁, q₂, hq_eq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hu₀_q
    refine ⟨(q₁.append (.cons hwu₀.symm (.cons hwu₀ q₂))).copy hstart hstart, ?_, fun x ↦ ?_⟩
    · have hlen :=
        (SimpleGraph.Walk.length_map _ _).symm.trans (congrArg SimpleGraph.Walk.length hq_eq)
      rw [SimpleGraph.Walk.length_append] at hlen
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append]
      simp only [SimpleGraph.Walk.length_cons]; omega
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append, List.mem_append]
      by_cases hxw : x = w
      · subst hxw; exact Or.inr (by simp)
      · have hx_q : x ∈ q.support := by
          rw [SimpleGraph.Walk.support_map, List.mem_map]; exact ⟨⟨x, hxw⟩, hq'cov ⟨x, hxw⟩, rfl⟩
        rw [hq_eq, SimpleGraph.Walk.support_append, List.mem_append] at hx_q
        exact hx_q.elim Or.inl fun hx2 ↦ Or.inr (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem w (List.mem_of_mem_tail hx2))

private lemma exists_connected_subset_card {V : Type} (G : SimpleGraph V) :
    ∀ (n : ℕ) (U : Finset V) (R : ℕ), 1 ≤ R → #U = R + n → (G.induce (U : Set V)).Connected →
      ∃ S ⊆ U, #S = R ∧ (G.induce (S : Set V)).Connected
  | 0, U, R, _, hcard, hconn => ⟨U, Finset.Subset.rfl, hcard, hconn⟩
  | n + 1, U, R, hR, hcard, hconn => by
    classical
    have : Nontrivial (U : Set V) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (by omega : 1 < #U))
    obtain ⟨v, hv_conn⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
    let U' := U.erase v.1
    have hU'_card : #U' = R + n := by rw [Finset.card_erase_of_mem v.2, hcard]; omega
    let iso : (G.induce (U' : Set V)) ≃g ((G.induce (U : Set V)).induce ({v}ᶜ : Set U)) :=
      { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_erase.mp x.2).2⟩,
          fun h ↦ (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
        invFun := fun x ↦ ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h ↦ x.2 (Subtype.ext h), x.1.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    obtain ⟨S, hSU', hScard, hSconn⟩ :=
      exists_connected_subset_card G n U' R hR hU'_card (iso.connected_iff.mpr hv_conn)
    exact ⟨S, hSU'.trans (Finset.erase_subset _ _), hScard, hSconn⟩

private def walkVisited {d k : ℕ} (i₀ : CompartmentIdx d k) :
    ∀ {M : ℕ}, (Fin M → Option (Fin d × Bool)) → Finset (CompartmentIdx d k)
  | 0, _ => {i₀}
  | _ + 1, f => insert i₀ (walkVisited (torusStep i₀ (f 0)) (fun j ↦ f j.succ))

private lemma exists_walkVisited_eq_of_walk {d k : ℕ} [NeZero k] :
    ∀ {i₀ j : CompartmentIdx d k} (q : (torusGraph d k).Walk i₀ j),
      ∃ f : Fin q.length → Option (Fin d × Bool), walkVisited i₀ f = q.support.toFinset
  | i₀, _, .nil => ⟨Fin.elim0, by simp [walkVisited]⟩
  | i₀, _, .cons h q' => by
    obtain ⟨c, hc⟩ := exists_torusStep_eq h.2
    obtain ⟨f', hf'⟩ := exists_walkVisited_eq_of_walk q'
    refine ⟨Fin.cons c f', ?_⟩
    change walkVisited i₀ (Fin.cons c f') = _
    rw [walkVisited, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [hc, hf', SimpleGraph.Walk.support_cons, List.toFinset_cons]

private lemma exists_walkVisited_eq_of_connected {d k R : ℕ} [NeZero k] (hR : 1 ≤ R)
    {U : Finset (CompartmentIdx d k)} (hU : #U = R)
    (hconn : ((torusGraph d k).induce (U : Set (CompartmentIdx d k))).Connected) :
    ∃ (i₀ : CompartmentIdx d k) (f : Fin (2 * (R - 1)) → Option (Fin d × Bool)),
      walkVisited i₀ f = U := by
  classical
  let H := (torusGraph d k).induce (U : Set (CompartmentIdx d k))
  obtain ⟨T, hTU, hT_tree⟩ := hconn.exists_isTree_le
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < #U)
  obtain ⟨p, hp_len, hp_cov⟩ :=
    exists_closedWalk_cover_of_isTree R T hT_tree (by simpa using hU) ⟨i₀, hi₀⟩
  let q := ((p.mapLe hTU : H.Walk ⟨i₀, hi₀⟩ ⟨i₀, hi₀⟩).map
    (SimpleGraph.Embedding.induce (U : Set (CompartmentIdx d k))).toHom)
  have hq_len : q.length = 2 * (R - 1) :=
    (SimpleGraph.Walk.length_map _ _).trans ((SimpleGraph.Walk.length_mapLe _ _).trans hp_len)
  have hq_supp : q.support.toFinset = U := by
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_mapLe_eq_support]
    ext x; simp only [List.mem_toFinset, List.mem_map]
    exact ⟨by rintro ⟨⟨y, hy⟩, -, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hx⟩, hp_cov ⟨x, hx⟩, rfl⟩⟩
  obtain ⟨f, hf⟩ := exists_walkVisited_eq_of_walk q
  change walkVisited i₀ f = q.support.toFinset at hf
  refine ⟨i₀, f ∘ Fin.cast hq_len.symm, ?_⟩
  have hcast : ∀ {a b : ℕ} (h : a = b) (g : Fin a → Option (Fin d × Bool))
      (x : CompartmentIdx d k), walkVisited x (g ∘ Fin.cast h.symm) = walkVisited x g :=
    fun h _ _ ↦ by subst h; rfl
  rw [hcast hq_len f i₀, hf, hq_supp]

private lemma degSampleMeasure_real_exists_noBarrier_connected_le (d k m R : ℕ) [NeZero k]
    (hR : 1 ≤ R) (D : Measure ℕ) [IsProbabilityMeasure D] :
    (degSampleMeasure d k m D).real
        {deg | ∃ U : Finset (CompartmentIdx d k), #U = R ∧
          ((torusGraph d k).induce (U : Set _)).Connected ∧
          ∀ i ∈ U, ¬ IsBarrierCompartment deg i} ≤
      (k ^ d : ℝ) * (2 * d + 1 : ℝ) ^ (2 * R) * (1 - (D.real {r : ℕ | r ≤ 1}) ^ m) ^ R := by
  let Code := CompartmentIdx d k × (Fin (2 * (R - 1)) → Option (Fin d × Bool))
  have hsub : {deg : CompartmentVertex d k m → ℕ | ∃ U : Finset (CompartmentIdx d k), #U = R ∧
        ((torusGraph d k).induce (U : Set _)).Connected ∧ ∀ i ∈ U, ¬ IsBarrierCompartment deg i} ⊆
      ⋃ p : Code, {deg | #(walkVisited p.1 p.2) = R ∧
        ∀ i ∈ walkVisited p.1 p.2, ¬ IsBarrierCompartment deg i} := by
    intro deg ⟨U, hUR, hconn, hno⟩
    obtain ⟨i₀, f, hf⟩ := exists_walkVisited_eq_of_connected hR hUR hconn
    exact Set.mem_iUnion.mpr ⟨⟨i₀, f⟩, hf ▸ hUR, fun i hi ↦ hno i (hf ▸ hi)⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hterm : ∀ p : Code, (degSampleMeasure d k m D).real {deg | #(walkVisited p.1 p.2) = R ∧
        ∀ i ∈ walkVisited p.1 p.2, ¬ IsBarrierCompartment deg i} ≤
      (1 - (D.real {r : ℕ | r ≤ 1}) ^ m) ^ R := fun p ↦ by
    by_cases hcard : #(walkVisited p.1 p.2) = R
    · rw [show {deg : CompartmentVertex d k m → ℕ | #(walkVisited p.1 p.2) = R ∧
            ∀ i ∈ walkVisited p.1 p.2, ¬ IsBarrierCompartment deg i} =
          {deg | ∀ i ∈ walkVisited p.1 p.2, ¬ IsBarrierCompartment deg i} by ext; simp [hcard],
        degSampleMeasure_real_noBarrier_biInter, hcard]
    · rw [show {deg : CompartmentVertex d k m → ℕ | #(walkVisited p.1 p.2) = R ∧
            ∀ i ∈ walkVisited p.1 p.2, ¬ IsBarrierCompartment deg i} = ∅ by ext; simp [hcard],
        measureReal_empty]
      exact pow_nonneg (sub_nonneg.mpr (pow_le_one₀ measureReal_nonneg measureReal_le_one)) _
  refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show (Fintype.card Code : ℝ) =
      (k ^ d : ℝ) * (2 * d + 1 : ℝ) ^ (2 * (R - 1)) by
    simp only [Code, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_fin, Fintype.card_fin, Fintype.card_option, Fintype.card_bool]; push_cast; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1 : ℝ) ≤ 2 * (d : ℝ) + 1)
    (by omega : 2 * (R - 1) ≤ 2 * R)) (pow_nonneg (Nat.cast_nonneg k) d))
    (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ measureReal_nonneg (measureReal_le_one (μ := D)))) _)

private lemma largestComponentSize_le_of_forall_connected_exists_barrier {d k m R : ℕ} [NeZero k]
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hR : 1 ≤ R)
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : IsAllowedPartialMatching σ)
    (hconn : ∀ U : Finset (CompartmentIdx d k), #U = R →
      ((torusGraph d k).induce (U : Set _)).Connected → ∃ i ∈ U, IsBarrierCompartment deg i) :
    largestComponentSize σ ≤ ((2 * d + 1) * R) * m := by
  classical
  rw [largestComponentSize_def]
  refine Finset.sup_le fun x _ ↦ ?_
  by_cases hnon : ∃ z ∈ componentFinset σ x, ¬ IsBarrierCompartment deg z.1
  · rcases hnon with ⟨z, hz, hz_nb⟩
    let NB := (torusGraph d k).induce {i | ¬ IsBarrierCompartment deg i}
    let T : Finset (CompartmentIdx d k) := Finset.univ.filter
      fun i ↦ ∃ hi : ¬ IsBarrierCompartment deg i, NB.Reachable ⟨z.1, hz_nb⟩ ⟨i, hi⟩
    have hT_nb : ∀ i ∈ T, ¬ IsBarrierCompartment deg i := fun i hi ↦ (Finset.mem_filter.mp hi).2.1
    have hT_conn : ((torusGraph d k).induce (T : Set _)).Connected := by
      have hzT : z.1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_nb, .refl _⟩
      have : Nonempty (T : Set (CompartmentIdx d k)) := ⟨⟨z.1, hzT⟩⟩
      refine SimpleGraph.Connected.mk fun a b ↦ ?_
      have hreach_z : ∀ u : T, ((torusGraph d k).induce (T : Set _)).Reachable ⟨z.1, hzT⟩ u := by
        rintro ⟨u, hu⟩
        obtain ⟨_, ⟨w⟩⟩ := (Finset.mem_filter.mp hu).2
        have hlift : ∀ {s t : {i // ¬ IsBarrierCompartment deg i}} (p : NB.Walk s t)
            (hrs : NB.Reachable ⟨z.1, hz_nb⟩ s), ((torusGraph d k).induce (T : Set _)).Reachable
              ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, hrs⟩⟩
              ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2, hrs.trans p.reachable⟩⟩ := by
          intro s t p hrs; induction p with
          | nil => exact .refl _
          | @cons s u t hadj p' ih =>
            have hru : NB.Reachable ⟨z.1, hz_nb⟩ u := hrs.trans hadj.reachable
            have hadjT : ((torusGraph d k).induce (T : Set _)).Adj
                ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, hrs⟩⟩
                ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hru⟩⟩ := hadj
            exact hadjT.reachable.trans (ih hru)
        exact hlift w (.refl _)
      exact (hreach_z a).symm.trans (hreach_z b)
    have hT_lt : #T < R := by
      by_contra hge
      obtain ⟨U, hUT, hUR, hUc⟩ :=
        exists_connected_subset_card (torusGraph d k) (#T - R) T R hR (by omega) hT_conn
      obtain ⟨i, hiU, hbar⟩ := hconn U hUR hUc
      exact hT_nb i (hUT hiU) hbar
    have hreach_path : ∀ {u v : CompartmentVertex d k m} (p : (toCompartmentGraph σ).Walk u v)
        (hu : ¬ IsBarrierCompartment deg u.1),
        (∀ y ∈ p.support, ¬ IsBarrierCompartment deg y.1) →
        ∃ hv : ¬ IsBarrierCompartment deg v.1, NB.Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
      intro u v p hu hsupp; induction p with
      | nil => exact ⟨hu, .refl _⟩
      | @cons u w v e h p' ih =>
        have hw : ¬ IsBarrierCompartment deg w.1 := hsupp w (by simp)
        obtain ⟨hv, hreach⟩ := ih hw fun y hy ↦ hsupp y (by simp [hy])
        have hstep : NB.Reachable ⟨u.1, hu⟩ ⟨w.1, hw⟩ := by
          by_cases heq : u.1 = w.1
          · exact (show (⟨u.1, hu⟩ : {i // ¬ IsBarrierCompartment deg i}) = ⟨w.1, hw⟩ from
              Subtype.ext heq) ▸ .refl _
          · exact SimpleGraph.Adj.reachable ⟨heq, areAllowedCompartments_of_isLink hσ h⟩
        exact ⟨hv, hstep.trans hreach⟩
    have hsub_C : componentFinset σ x ⊆ (T.biUnion fun i ↦
        ProbabilityTheory.torusBall i 1).biUnion (compartmentFinset d k m) := by
      intro y hy
      have hzy := (mem_componentFinset.mp hz).symm.trans (mem_componentFinset.mp hy)
      rw [Finset.mem_biUnion]
      refine ⟨y.1, Finset.mem_biUnion.mpr ?_, mem_compartmentFinset.mpr rfl⟩
      by_cases hyz : y = z
      · rw [hyz]
        exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_nb, .refl _⟩,
          mem_torusBall_one_iff_areAllowedCompartments.mpr (areAllowedCompartments_refl _)⟩
      obtain ⟨p, hp⟩ := hzy.exists_isPath
      cases hrev : p.reverse with
      | nil => exact (hyz rfl).elim
      | @cons _ w _ e hlast qrev =>
        let q := qrev.reverse
        have hsupp_rev : y :: qrev.support = p.support.reverse := by
          rw [← Walk.support_cons e hlast qrev, ← hrev, Walk.support_reverse]
        have hy_q : y ∉ q.support := by
          rw [show q.support = qrev.support.reverse from Walk.support_reverse qrev,
            List.mem_reverse]
          exact (List.nodup_cons.mp (hsupp_rev ▸ List.nodup_reverse.mpr hp.support_nodup)).1
        have hq_sub : ∀ v ∈ q.support, v ∈ p.support := fun v hv ↦ by
          rw [show q.support = qrev.support.reverse from Walk.support_reverse qrev,
            List.mem_reverse] at hv
          rw [← List.mem_reverse, ← hsupp_rev]; exact List.mem_cons_of_mem _ hv
        obtain ⟨hw_nb, hw_reach⟩ := hreach_path q hz_nb fun v hv ↦ by
          by_cases hvz : v = z
          · exact hvz ▸ hz_nb
          · exact (not_isBarrierCompartment_of_isPath_internal hp (hq_sub v hv) hvz
              fun hvy ↦ hy_q (hvy ▸ hv)).2
        exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_nb, hw_reach⟩,
          mem_torusBall_one_iff_areAllowedCompartments.mpr
            (areAllowedCompartments_of_isLink hσ hlast).symm⟩
    calc #(componentFinset σ x) ≤ #((T.biUnion fun i ↦ ProbabilityTheory.torusBall i 1).biUnion
            (compartmentFinset d k m)) := Finset.card_le_card hsub_C
      _ ≤ ∑ j ∈ T.biUnion (fun i ↦ ProbabilityTheory.torusBall i 1),
            #(compartmentFinset d k m j) := Finset.card_biUnion_le
      _ ≤ (∑ i ∈ T, #(ProbabilityTheory.torusBall i 1)) * m := by
          simp only [card_compartmentFinset, Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right m Finset.card_biUnion_le
      _ ≤ (∑ _i ∈ T, (2 * d + 1)) * m :=
          Nat.mul_le_mul_right m (Finset.sum_le_sum fun i _ ↦ card_torusBall_one_le d k i)
      _ ≤ ((2 * d + 1) * R) * m := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm #T (2 * d + 1)]
          exact Nat.mul_le_mul_right m (Nat.mul_le_mul_left _ hT_lt.le)
  · push Not at hnon
    rw [show #(componentFinset σ x) = {y | (toCompartmentGraph σ).Reachable x y}.ncard by
      rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [mem_componentFinset]]
    have hle2 : {y | (toCompartmentGraph σ).Reachable x y}.ncard ≤ 2 :=
      ncard_reach_le_two_of_no_internal le_rfl x
        (fun {y} {p} {v} hp hvp hvx hvy ↦ (not_isBarrierCompartment_of_isPath_internal hp hvp hvx
          hvy).2 (hnon v (mem_componentFinset.mpr
            ((p.takeUntil v hvp).reachable (vertexSet_toCompartmentGraph σ ▸ Set.mem_univ x)))))
        ((ncard_incidenceSet_toCompartmentGraph_le σ x).trans
          (hnon x (self_mem_componentFinset σ x) x (mem_compartmentFinset.mpr rfl)))
    exact hle2.trans ((show 2 ≤ ((2 * 1 + 1) * 1) * 1 by omega).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hR) hm))

/-- **Higher-dimensional site-percolation remark (``, L1894)**:
for any dimension `1 ≤ d`, constant compartment size `m n = lam ≥ 1`, `k n ^ d * lam / n → 1`,
and `(1 - (D.real {r | r ≤ 1}) ^ lam) * (2 * d + 1) ^ 2 < 1`, `L₁(G_n) / n → 0` in probability. -/
theorem tendsto_largestComponent_div_zero_high_dim {d : ℕ} (hd : 1 ≤ d) {k : ℕ → ℕ}
    [∀ n, NeZero (k n)] {lam : ℕ} (hlam : 1 ≤ lam)
    (hk : Tendsto (fun n : ℕ ↦ ((k n ^ d * lam : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (D : Measure ℕ) [IsProbabilityMeasure D]
    (hq : (1 - (D.real {r : ℕ | r ≤ 1}) ^ lam) * ((2 * d + 1 : ℝ) ^ 2) < 1) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (annealedLargestComponentMeasure d (k n) lam D).real {L : ℕ | ε < (L : ℝ) / (n : ℝ)})
      atTop (𝓝 0) := by
  intro ε hε
  let q := (D.real {r : ℕ | r ≤ 1}) ^ lam
  have hq1 : q ≤ 1 := pow_le_one₀ measureReal_nonneg measureReal_le_one
  let r := max ((1 - q) * ((2 * d + 1 : ℝ) ^ 2)) (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlogr : Real.log r < 0 := Real.log_neg hr_pos (max_lt hq (by norm_num))
  let C := 2 / (-Real.log r)
  have hC : 0 < C := div_pos zero_lt_two (neg_pos.mpr hlogr)
  let R : ℕ → ℕ := fun n ↦ Nat.ceil (C * Real.log ((n : ℝ) + 2))
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_atTop_mono
      (fun n : ℕ ↦ by linarith : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) + 2) tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h1.const_mul 3) (Eventually.of_forall fun _ ↦
        div_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [mul_comm (3 : ℝ), div_mul_eq_mul_div, div_le_div_iff₀ hn (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith)
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2))
  have hR_div : Tendsto (fun n : ℕ ↦ ((((2 * d + 1) * R n) * lam : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((hlog_div.const_mul C).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop)).const_mul ((2 * d + 1 : ℝ) * (lam : ℝ)))
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hceil : (R n : ℝ) ≤ C * Real.log ((n : ℝ) + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hC.le (Real.log_nonneg (by linarith)))).le
    calc ((((2 * d + 1) * R n) * lam : ℕ) : ℝ) / (n : ℝ)
      _ ≤ ((2 * d + 1 : ℝ) * (C * Real.log ((n : ℝ) + 2) + 1) * (lam : ℝ)) / (n : ℝ) := by
          push_cast; gcongr
      _ = _ := by ring
  have hk_ub : ∀ᶠ n : ℕ in atTop, (k n ^ d : ℝ) ≤ 2 * (n : ℝ) := by
    filter_upwards [hk.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop 1] with n hn hn1
    have h2 : ((k n ^ d * lam : ℕ) : ℝ) < 2 * (n : ℝ) :=
      (div_lt_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)).mp hn
    push_cast at h2
    have hlam' : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ (k n ^ d : ℝ)) hlam']
  have hpeierls_lim : Tendsto (fun n : ℕ ↦ (k n ^ d : ℝ) * r ^ R n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (pow_nonneg hr_pos.le _)) ?_
    filter_upwards [hk_ub, eventually_ge_atTop 1] with n hkub hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pow : r ^ R n ≤ ((n : ℝ) * (n : ℝ))⁻¹ := calc
      r ^ R n = Real.exp ((R n : ℝ) * Real.log r) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, mul_comm]
      _ ≤ Real.exp ((C * Real.log ((n : ℝ) + 2)) * Real.log r) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Nat.le_ceil _) hlogr.le)
      _ = (((n : ℝ) + 2) * ((n : ℝ) + 2))⁻¹ := by
            rw [show (C * Real.log ((n : ℝ) + 2)) * Real.log r =
                -(Real.log ((n : ℝ) + 2) + Real.log ((n : ℝ) + 2)) by
              dsimp [C]; field_simp [hlogr.ne]; ring,
              Real.exp_neg, Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      _ ≤ ((n : ℝ) * (n : ℝ))⁻¹ := by gcongr; all_goals linarith
    calc (k n ^ d : ℝ) * r ^ R n
      _ ≤ (2 * (n : ℝ)) * ((n : ℝ) * (n : ℝ))⁻¹ :=
          mul_le_mul hkub hr_pow (pow_nonneg hr_pos.le _) (by positivity)
      _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpeierls_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hR_div.eventually (Iio_mem_nhds hε), eventually_ge_atTop 1] with n hε_n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR1 : 1 ≤ R n := Nat.one_le_ceil_iff.mpr
    (mul_pos hC (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  refine (annealedLargestComponentMeasure_real_le_of_forall (d := d) (k := k n) (m := lam)
    (D := D) (E := {deg | ∀ U : Finset (CompartmentIdx d (k n)), #U = R n →
      ((torusGraph d (k n)).induce (U : Set _)).Connected → ∃ i ∈ U, IsBarrierCompartment deg i})
    (S := {L : ℕ | ε < (L : ℝ) / (n : ℝ)}) fun deg hdeg σ hσ hL ↦ ?_).trans ?_
  · have hsz' : (largestComponentSize σ : ℝ) ≤ ((((2 * d + 1) * R n) * lam : ℕ) : ℝ) := by
      exact_mod_cast
        largestComponentSize_le_of_forall_connected_exists_barrier hd hlam hR1 hσ hdeg
    exact absurd hL (not_lt.mpr (((div_le_div_iff_of_pos_right hn_pos).mpr hsz').trans hε_n.le))
  · have hE := degSampleMeasure_real_exists_noBarrier_connected_le d (k n) lam (R n) hR1 D
    rw [← show {deg : CompartmentVertex d (k n) lam → ℕ |
        ∀ U : Finset (CompartmentIdx d (k n)), #U = R n →
          ((torusGraph d (k n)).induce (U : Set _)).Connected →
          ∃ i ∈ U, IsBarrierCompartment deg i}ᶜ =
        {deg | ∃ U : Finset (CompartmentIdx d (k n)), #U = R n ∧
          ((torusGraph d (k n)).induce (U : Set _)).Connected ∧
          ∀ i ∈ U, ¬ IsBarrierCompartment deg i} by ext deg; simp] at hE
    refine hE.trans ?_
    rw [mul_assoc, pow_mul, ← mul_pow, mul_comm ((2 * d + 1 : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (sub_nonneg.mpr hq1) (by positivity)) (le_max_left _ _) _) (by positivity)

/-- **Higher-dimensional site-percolation (`TendstoInMeasure` form)**: under the hypotheses of
`tendsto_largestComponent_div_zero_high_dim`, `(largestComponentSize (ω n).2 : ℝ) / n → 0` in
probability under `annealedSeqMeasure d k (fun _ ↦ lam) D`. -/
theorem tendstoInMeasure_largestComponent_div_zero_high_dim {d : ℕ} (hd : 1 ≤ d) {k : ℕ → ℕ}
    [∀ n, NeZero (k n)] {lam : ℕ} (hlam : 1 ≤ lam)
    (hk : Tendsto (fun n : ℕ ↦ ((k n ^ d * lam : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1))
    (D : Measure ℕ) [IsProbabilityMeasure D]
    (hq : (1 - (D.real {r : ℕ | r ≤ 1}) ^ lam) * ((2 * d + 1 : ℝ) ^ 2) < 1) :
    TendstoInMeasure (annealedSeqMeasure d k (fun _ ↦ lam) D)
      (fun n ω ↦ (largestComponentSize (ω n).2 : ℝ) / (n : ℝ)) atTop 0 :=
  tendstoInMeasure_largestComponent_div_zero_of_real
    (tendsto_largestComponent_div_zero_high_dim hd hlam hk D hq)

end Papers.arxiv_2108_04112
