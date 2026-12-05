module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rami Atar, Isaac Keslassy, Gal Mendelson,
   Ariel Orda, Shay Vargaftik, "On the Persistent-Idle Load Distribution Policy Under Batch
   Arrivals and Random Service Capacity", arXiv:2103.12140v1, https://arxiv.org/abs/2103.12140v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12140.ExcursionDriftPISplit
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment Bounds and Excursion Bridges for PI-Split

Formalization of the finite target set $A^S = \mathcal{A}^S \cap B(\mathcal{C})$, the
stopped-excursion integration bridges transferring between $\mathbb{P}^S_\alpha$ and either
$\mathbb{P}_\alpha$ ($|I(\alpha)| \le 1$) or `splitExcLaw` (general $\alpha$), and the single-
and multi-excursion $L^2$ queue and $L^1$ stopping-time bounds for PI-Split.

## Main declarations

* `piSplitFiniteSet`: Finite nonempty target set $A^S = \mathcal{A}^S \cap B(\mathcal{C})$.
* `integral_stoppedExcursion_piSplitPathLaw_eq_pi`, `integral_stoppedExcursion_piSplitPathLaw`:
  Expectation transfer lemmas from `piSplitPathLaw` to `piPathLaw` ($|I(\alpha)| \le 1$) and
  `splitExcLaw`.
* `piSplitPathLaw_tau0_second_moment_le`, `piSplitPathLaw_tau0_integrable`: Single-excursion
  $L^2$ queue and $L^1$ duration bounds under $\mathbb{P}^S_\alpha$.
* `piSplitPathLaw_sampledChain_second_moment_le`: Multi-excursion quadratic moment growth bound.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.4, proof of Theorem 3.4.

## Formalization notes

* `main.tex:1071` assumes $\tau_0^S = 1$ whenever $|I(\alpha)| \ge 2$. Here
  `piSplitPathLaw_tau0_integrable` and `piSplitPathLaw_tau0_second_moment_le` bound the general
  random excursion duration $1 \le \tau_0^S \le 1 + a(1)$ using the second moment of $a(1)$.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Finite target set $A^S = \mathcal{A}^S \cap B(\mathcal{C})$ -/

/-- Finite target set $A^S = \mathcal{A}^S \cap B(\mathcal{C})$ inside the PI-Split
communicating class. -/
noncomputable def piSplitFiniteSet {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (C_set : ℝ) : Set (FullState n) :=
  reachableSet (piSplitFullKernel νA νB νS f) ∩ lyapunovBall C_set

@[simp] theorem mem_piSplitFiniteSet_iff {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (C_set : ℝ) (α : FullState n) :
    α ∈ piSplitFiniteSet νA νB νS f C_set ↔
      α ∈ reachableSet (piSplitFullKernel νA νB νS f) ∧ α ∈ lyapunovBall C_set := by
  rfl

theorem finite_piSplitFiniteSet {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)) (C_set : ℝ) :
    (piSplitFiniteSet νA νB νS f C_set).Finite :=
  (finite_lyapunovBall n C_set).subset Set.inter_subset_right

theorem nonempty_piSplitFiniteSet {n smax : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [NeZero n] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    {C_set : ℝ} (hC : 0 ≤ C_set) :
    (piSplitFiniteSet νA νB νS f C_set).Nonempty :=
  ⟨emptyState 0, (mem_piSplitFiniteSet_iff _ _ _ _ _ _).mpr
    ⟨emptyState_mem_reachableSet_split hf hA_zero hS_supp 0, emptyState_mem_lyapunovBall hC 0⟩⟩

theorem piSplitFiniteSet_subset_reachableSet {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)) (C_set : ℝ) :
    piSplitFiniteSet νA νB νS f C_set ⊆ reachableSet (piSplitFullKernel νA νB νS f) :=
  Set.inter_subset_left

/-! ### Stopped-excursion integration bridges for PI-Split -/

private lemma integral_comp_measurePreserving_split {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) (g : β → ℝ) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg)]

private noncomputable def segLenSplit {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : ℕ :=
  seg.1

private noncomputable def segLastSplit {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : FullState n :=
  seg.2 ⟨seg.1, Nat.lt_succ_self seg.1⟩

private noncomputable def segFirstLISplit {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : Fin n :=
  if h : 1 < seg.1 + 1 then (seg.2 ⟨1, h⟩).2 else (seg.2 ⟨0, Nat.zero_lt_succ seg.1⟩).2

theorem measurable_of_seg_split {n : ℕ} {β : Type*} [MeasurableSpace β]
    (φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → β) : Measurable φ := by
  intro s _
  change MeasurableSet[⨅ T, MeasurableSpace.map (Sigma.mk T) inferInstance] (φ ⁻¹' s)
  rw [MeasurableSpace.measurableSet_iInf]
  intro T
  exact show MeasurableSet[inferInstance] (Sigma.mk T ⁻¹' (φ ⁻¹' s)) from
    (Set.to_countable _).measurableSet

theorem integral_stoppedExcursion_piSplitPathLaw_eq_pi {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    {α : FullState n} (hcard : (idleServers α.1).card ≤ 1)
    (φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ)
    (hφ_int : Integrable (fun ω : ℕ → FullState n ↦
      φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩) (piPathLaw νA νS α)) :
    Integrable (fun ω : ℕ → FullState n ↦
        φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩) (piSplitPathLaw νA νB νS f hf α) ∧
      ∫ ω : ℕ → FullState n,
          φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ ∂(piSplitPathLaw νA νB νS f hf α) =
        ∫ ω : ℕ → FullState n,
          φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ ∂(piPathLaw νA νS α) := by
  let f1 : (ℕ → FullState n) → Σ T : ℕ, Fin (T + 1) → FullState n :=
    fun ω ↦ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩
  have hf1_meas : Measurable f1 := measurable_f1_seg_split n
  have hφ_meas : Measurable φ := measurable_of_seg_split φ
  have hmap_pi : Integrable φ ((piPathLaw νA νS α).map f1) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable hf1_meas.aemeasurable).mpr hφ_int
  have hmap_split : Integrable φ ((piSplitPathLaw νA νB νS f hf α).map f1) := by
    rwa [piSplitPathLaw_map_stoppedExcursion_eq_piPathLaw hn νA νB νS hf hS_supp hcard]
  have hint_split : Integrable (fun ω ↦ φ (f1 ω)) (piSplitPathLaw νA νB νS f hf α) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable hf1_meas.aemeasurable).mp hmap_split
  refine ⟨hint_split, ?_⟩
  calc
    ∫ ω, φ (f1 ω) ∂(piSplitPathLaw νA νB νS f hf α)
        = ∫ seg, φ seg ∂((piSplitPathLaw νA νB νS f hf α).map f1) :=
      (integral_map hf1_meas.aemeasurable hφ_meas.aestronglyMeasurable).symm
    _ = ∫ seg, φ seg ∂((piPathLaw νA νS α).map f1) := by
      rw [piSplitPathLaw_map_stoppedExcursion_eq_piPathLaw hn νA νB νS hf hS_supp hcard]
    _ = ∫ ω, φ (f1 ω) ∂(piPathLaw νA νS α) :=
      integral_map hf1_meas.aemeasurable hφ_meas.aestronglyMeasurable

theorem integral_stoppedExcursion_piSplitPathLaw {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) (φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ)
    (hφ_int : Integrable (fun p : SplitExcOmega n ↦
      φ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩)
        (splitExcLaw νA νB νS α)) :
    Integrable (fun ω : ℕ → FullState n ↦
        φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩) (piSplitPathLaw νA νB νS f hf α) ∧
      ∫ ω : ℕ → FullState n,
          φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ ∂(piSplitPathLaw νA νB νS f hf α) =
        ∫ p : SplitExcOmega n,
          φ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩
          ∂(splitExcLaw νA νB νS α) := by
  let f1 : (ℕ → FullState n) → Σ T : ℕ, Fin (T + 1) → FullState n :=
    fun ω ↦ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩
  let f2 : SplitExcOmega n → Σ T : ℕ, Fin (T + 1) → FullState n :=
    fun p ↦ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩
  have hf1_meas : Measurable f1 := measurable_f1_seg_split n
  have hf2_meas : Measurable f2 := measurable_f2_seg_split hf α
  have hφ_meas : Measurable φ := measurable_of_seg_split φ
  have hmap2 : Integrable φ ((splitExcLaw νA νB νS α).map f2) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable hf2_meas.aemeasurable).mpr hφ_int
  have hmap1 : Integrable φ ((piSplitPathLaw νA νB νS f hf α).map f1) := by
    rwa [piSplitPathLaw_map_stoppedExcursion_split hn νA νB νS hf hS_supp α]
  have hint1 : Integrable (fun ω ↦ φ (f1 ω)) (piSplitPathLaw νA νB νS f hf α) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable hf1_meas.aemeasurable).mp hmap1
  refine ⟨hint1, ?_⟩
  calc
    ∫ ω, φ (f1 ω) ∂(piSplitPathLaw νA νB νS f hf α)
        = ∫ seg, φ seg ∂((piSplitPathLaw νA νB νS f hf α).map f1) :=
      (integral_map hf1_meas.aemeasurable hφ_meas.aestronglyMeasurable).symm
    _ = ∫ seg, φ seg ∂((splitExcLaw νA νB νS α).map f2) := by
      rw [piSplitPathLaw_map_stoppedExcursion_split hn νA νB νS hf hS_supp α]
    _ = ∫ p, φ (f2 p) ∂(splitExcLaw νA νB νS α) :=
      integral_map hf2_meas.aemeasurable hφ_meas.aestronglyMeasurable

/-! ### Moment bounds on `SplitExcOmega` for Case B ($|I(\alpha)| \ge 2$) -/

theorem measurePreserving_splitExc_arr0 {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) [IsProbabilityMeasure νA] [IsProbabilityMeasure νB]
    [∀ i, IsProbabilityMeasure (νS i)] (α : FullState n) :
    MeasurePreserving (fun p : SplitExcOmega n ↦ p.1.2.1.1)
      (splitExcLaw νA νB νS α) νA := by
  have h1 : MeasurePreserving (fun p : SplitExcOmega n ↦ p.1) (splitExcLaw νA νB νS α)
      ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)) := by
    rw [splitExcLaw_def]
    exact MeasureTheory.measurePreserving_fst
  have h2 : MeasurePreserving
      (fun q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦ q.2)
      ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB))
      ((slotNoiseMeasure νA νS).prod νB) :=
    MeasureTheory.measurePreserving_snd
  have h3 : MeasurePreserving (fun r : (ℕ × (Fin n → ℕ)) × ℝ ↦ r.1)
      ((slotNoiseMeasure νA νS).prod νB) (slotNoiseMeasure νA νS) :=
    MeasureTheory.measurePreserving_fst
  have h4 : MeasurePreserving (fun r : ℕ × (Fin n → ℕ) ↦ r.1)
      (slotNoiseMeasure νA νS) νA := by
    rw [slotNoiseMeasure_def]
    exact MeasureTheory.measurePreserving_fst
  exact h4.comp (h3.comp (h2.comp h1))

theorem measurePreserving_exc_arr_split {n : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] (m : ℕ) :
    MeasurePreserving (fun w : ExcOmega n ↦ (w m).1) (excLaw νA νS) νA := by
  have h1 : MeasurePreserving (fun w : ExcOmega n ↦ w m) (excLaw νA νS)
      (slotNoiseMeasure νA νS) :=
    ⟨measurable_pi_apply m, by
      rw [excLaw_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ slotNoiseMeasure νA νS) m⟩
  have h2 : MeasurePreserving (fun r : ℕ × (Fin n → ℕ) ↦ r.1) (slotNoiseMeasure νA νS) νA := by
    rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_fst
  exact h2.comp h1

theorem splitExc_arrivalMajorant_integrable_and_integral {n : ℕ}
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA) (α : FullState n) :
    let B : SplitExcOmega n → ℝ := fun p ↦
      2 * (p.1.2.1.1 : ℝ) ^ 2 +
        2 * (p.1.2.1.1 : ℝ) * ∑ r ∈ Finset.range p.1.2.1.1, ((p.2 r).1 : ℝ) ^ 2
    Integrable B (splitExcLaw νA νB νS α) ∧
      ∫ p, B p ∂(splitExcLaw νA νB νS α) =
        2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA := by
  let P₁ : Measure (Fin n × ((ℕ × (Fin n → ℕ)) × ℝ)) :=
    (liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)
  let P₂ : Measure (ExcOmega n) := excLaw νA νS
  let B₀ : (Fin n × ((ℕ × (Fin n → ℕ)) × ℝ)) → ExcOmega n → ℝ := fun q w ↦
    2 * (q.2.1.1 : ℝ) ^ 2 + 2 * (q.2.1.1 : ℝ) * ∑ r ∈ Finset.range q.2.1.1, ((w r).1 : ℝ) ^ 2
  let B : SplitExcOmega n → ℝ := fun p ↦ B₀ p.1 p.2
  have hB_meas : Measurable B := by
    let S_sum : SplitExcOmega n → ℝ := fun p ↦
      ∑ r ∈ Finset.range p.1.2.1.1, ((p.2 r).1 : ℝ) ^ 2
    have hS_meas : Measurable S_sum := by
      intro s hs
      have heq : S_sum ⁻¹' s = ⋃ k : ℕ,
          {p : SplitExcOmega n | p.1.2.1.1 = k} ∩
            {p : SplitExcOmega n | (∑ r ∈ Finset.range k, ((p.2 r).1 : ℝ) ^ 2) ∈ s} := by
        ext p
        simp [S_sum]
      rw [heq]
      have ha₀ : Measurable (fun p : SplitExcOmega n ↦ p.1.2.1.1) :=
        measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
      refine MeasurableSet.iUnion fun k ↦ (ha₀ (measurableSet_singleton k)).inter ?_
      exact (Finset.measurable_sum _ fun r _ ↦
        ((measurable_of_countable (fun z : ℕ × (Fin n → ℕ) ↦ (z.1 : ℝ) ^ 2)).comp
          ((measurable_pi_apply r).comp measurable_snd))) hs
    have ha₀_r : Measurable (fun p : SplitExcOmega n ↦ (p.1.2.1.1 : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
    exact ((measurable_const.mul (ha₀_r.pow_const 2)).add
      ((measurable_const.mul ha₀_r).mul hS_meas))
  have hterm_int : ∀ r : ℕ, Integrable (fun w : ExcOmega n ↦ ((w r).1 : ℝ) ^ 2) P₂ := fun r ↦
    (measurePreserving_exc_arr_split νA νS r).integrable_comp_of_integrable hA_int
  have hterm_eq : ∀ r : ℕ, ∫ w : ExcOmega n, ((w r).1 : ℝ) ^ 2 ∂P₂ =
      ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA := fun r ↦
    integral_comp_measurePreserving_split (measurePreserving_exc_arr_split νA νS r)
      (fun a : ℕ ↦ (a : ℝ) ^ 2) (measurable_of_countable _).aestronglyMeasurable
  have hinner_int : ∀ q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ), Integrable (B₀ q) P₂ := fun q ↦
    (integrable_const _).add
      ((MeasureTheory.integrable_finsetSum (Finset.range q.2.1.1) fun r _ ↦
        hterm_int r).const_mul _)
  have hinner_eq : ∀ q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ),
      ∫ w : ExcOmega n, B₀ q w ∂P₂ =
        2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (q.2.1.1 : ℝ) ^ 2 := fun q ↦ by
    have hP2 : P₂.real Set.univ = 1 := by simp [Measure.real_def]
    dsimp only [B₀]
    rw [integral_add (integrable_const _)
        ((MeasureTheory.integrable_finsetSum _ fun r _ ↦ hterm_int r).const_mul _),
      integral_const, smul_eq_mul, hP2, one_mul, integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun r _ ↦ hterm_int r]
    simp_rw [hterm_eq]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hq_mp : MeasurePreserving (fun q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦ q.2.1.1) P₁ νA := by
    have h2 : MeasurePreserving (fun q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦ q.2) P₁
        ((slotNoiseMeasure νA νS).prod νB) := MeasureTheory.measurePreserving_snd
    have h3 : MeasurePreserving (fun r : (ℕ × (Fin n → ℕ)) × ℝ ↦ r.1)
        ((slotNoiseMeasure νA νS).prod νB) (slotNoiseMeasure νA νS) :=
      MeasureTheory.measurePreserving_fst
    have h4 : MeasurePreserving (fun r : ℕ × (Fin n → ℕ) ↦ r.1) (slotNoiseMeasure νA νS) νA := by
      rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_fst
    exact h4.comp (h3.comp h2)
  have houter_int : Integrable (fun q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦
      ∫ w : ExcOmega n, ‖B₀ q w‖ ∂P₂) P₁ := by
    have hnorm_eq : (fun q ↦ ∫ w : ExcOmega n, ‖B₀ q w‖ ∂P₂) =
        fun q ↦ 2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (q.2.1.1 : ℝ) ^ 2 := by
      funext q
      rw [← hinner_eq q]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      exact Real.norm_of_nonneg (by dsimp only [B₀]; positivity)
    rw [hnorm_eq]
    exact (hq_mp.integrable_comp_of_integrable hA_int).const_mul _
  have hprod_int : Integrable B (splitExcLaw νA νB νS α) := by
    rw [splitExcLaw_def]
    exact (integrable_prod_iff hB_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hinner_int, houter_int⟩
  refine ⟨hprod_int, ?_⟩
  rw [splitExcLaw_def] at hprod_int
  rw [splitExcLaw_def, integral_prod B hprod_int]
  change ∫ x, ∫ y, B (x, y) ∂P₂ ∂P₁ = _
  simp_rw [show ∀ q, ∫ w, B (q, w) ∂P₂ =
      2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (q.2.1.1 : ℝ) ^ 2 from hinner_eq]
  rw [integral_const_mul, integral_comp_measurePreserving_split hq_mp (fun a : ℕ ↦ (a : ℝ) ^ 2)
    (measurable_of_countable _).aestronglyMeasurable]

theorem splitExc_arr0_sq_integrable_and_integral {n : ℕ}
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA) (α : FullState n) :
    Integrable (fun p : SplitExcOmega n ↦ (p.1.2.1.1 : ℝ) ^ 2) (splitExcLaw νA νB νS α) ∧
      ∫ p : SplitExcOmega n, (p.1.2.1.1 : ℝ) ^ 2 ∂(splitExcLaw νA νB νS α) =
        ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA := by
  have hmp := measurePreserving_splitExc_arr0 νA νB νS α
  exact ⟨hmp.integrable_comp_of_integrable hA_int,
    integral_comp_measurePreserving_split hmp (fun a : ℕ ↦ (a : ℝ) ^ 2)
      (measurable_of_countable _).aestronglyMeasurable⟩

theorem splitExc_ae_maxQueue_sq_le {n smax : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {α : FullState n} (hcard : 2 ≤ (idleServers α.1).card)
    {p : SplitExcOmega n} (hp_li : IsValidInitialLI α p.1.1)
    (hp_s0 : ∀ i, 1 ≤ p.1.2.1.2 i ∧ p.1.2.1.2 i ≤ smax)
    (hp_w : ∀ m i, 1 ≤ (p.2 m).2 i ∧ (p.2 m).2 i ≤ smax) :
    (max (maxQueue (piSplitExcState f α (piSplitExcDelta f α p) p).1) 1 : ℝ) ^ 2 ≤
      2 * (max (maxQueue α.1) 1 : ℝ) ^ 2 +
        2 * (2 * (p.1.2.1.1 : ℝ) ^ 2 +
          2 * (p.1.2.1.1 : ℝ) * ∑ r ∈ Finset.range p.1.2.1.1, ((p.2 r).1 : ℝ) ^ 2) := by
  obtain ⟨hnot, hidle, hself⟩ := fst_piSplitExcState_le_of_two_le hf hcard hp_li hp_s0 hp_w
  set M : ℕ := max (maxQueue α.1) 1
  set Y := piSplitExcState f α (piSplitExcDelta f α p) p
  set a₀ := p.1.2.1.1
  set S_a := a₀ + ∑ r ∈ Finset.range a₀, (p.2 r).1
  have hM_eq : (M : ℝ) = (max (maxQueue α.1) 1 : ℝ) := by simp [M, Nat.cast_max]
  have hY_le : ∀ i : Fin n, Y.1 i ≤ M + S_a := fun i ↦ by
    by_cases hi : i ∈ idleServers α.1
    · by_cases hil : i = p.1.1
      · rw [hil]; exact hself.trans (Nat.le_add_left _ _)
      · exact ((hidle i hi hil).trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
    · have := hnot i hi
      have hqM : α.1 i ≤ M := (le_maxQueue α.1 i).trans (le_max_left _ _)
      omega
  have hmax_le : max (maxQueue Y.1) 1 ≤ M + S_a :=
    max_le (maxQueue_le hY_le) ((le_max_right (maxQueue α.1) 1).trans (Nat.le_add_right _ _))
  have hmax_cast : (max (maxQueue Y.1) 1 : ℝ) ≤ (M : ℝ) +
      ((a₀ : ℝ) + ∑ r ∈ Finset.range a₀, ((p.2 r).1 : ℝ)) := by
    have := Nat.cast_le (α := ℝ).mpr hmax_le
    dsimp only [S_a] at this
    push_cast at this
    simpa only [Nat.cast_max, Nat.cast_one] using this
  have hsq1 : (max (maxQueue Y.1) 1 : ℝ) ^ 2 ≤
      ((M : ℝ) + ((a₀ : ℝ) + ∑ r ∈ Finset.range a₀, ((p.2 r).1 : ℝ))) ^ 2 := by
    have hnn1 : (0 : ℝ) ≤ (max (maxQueue Y.1) 1 : ℝ) := by positivity
    exact sq_le_sq' (by linarith) hmax_cast
  have hadd0 := add_sq_le (a := (M : ℝ)) (b := (a₀ : ℝ) + ∑ r ∈ Finset.range a₀, ((p.2 r).1 : ℝ))
  have hadd1 := add_sq_le (a := (a₀ : ℝ)) (b := ∑ r ∈ Finset.range a₀, ((p.2 r).1 : ℝ))
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range a₀) (f := fun r ↦ ((p.2 r).1 : ℝ))
  rw [Finset.card_range] at hcs
  rw [← hM_eq]
  linarith

/-! ### Single-excursion and multi-excursion $L^2$ and $L^1$ bounds -/

/-- Single-excursion quadratic moment bound for $Y^S_0 = X^S(\tau_0^S)$ under the PI-Split
path law $\mathbb{P}^S_\alpha$. -/
theorem piSplitPathLaw_tau0_second_moment_le {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA) (α : FullState n) :
    Integrable (fun ω : ℕ → FullState n ↦ (max (maxQueue (sampledChain n 0 ω).1) 1 : ℝ) ^ 2)
        (piSplitPathLaw νA νB νS f hf α) ∧
      ∫ ω : ℕ → FullState n, (max (maxQueue (sampledChain n 0 ω).1) 1 : ℝ) ^ 2
          ∂(piSplitPathLaw νA νB νS f hf α) ≤
        (2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
          4 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) *
            (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
  let EA2 : ℝ := ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA
  have hEA2_nn : 0 ≤ EA2 := integral_nonneg fun a ↦ sq_nonneg (a : ℝ)
  let M : ℕ := max (maxQueue α.1) 1
  have hM_eq : (M : ℝ) = (max (maxQueue α.1) 1 : ℝ) := by simp [M, Nat.cast_max]
  have hM1_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right (maxQueue α.1) 1
  have hM_sq_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  let φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ := fun seg ↦
    (max (maxQueue (segLastSplit seg).1) 1 : ℝ) ^ 2
  have hfun_eq : (fun ω : ℕ → FullState n ↦ (max (maxQueue (sampledChain n 0 ω).1) 1 : ℝ) ^ 2) =
      fun ω ↦ φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ := by
    ext ω
    simp [φ, segLastSplit, sampledChain_def]
  rw [hfun_eq]
  by_cases hcard : (idleServers α.1).card ≤ 1
  · have hpi := piPathLaw_tau0_second_moment_le hn νA νS hS_supp hA_int α
    have hpi' : Integrable (fun ω : ℕ → FullState n ↦
        φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩) (piPathLaw νA νS α) := by
      simpa only [← hfun_eq] using hpi.1
    obtain ⟨hint, heq⟩ := integral_stoppedExcursion_piSplitPathLaw_eq_pi hn νA νB νS hf hS_supp
      hcard φ hpi'
    refine ⟨hint, heq.trans_le ?_⟩
    have hle_pi : ∫ ω : ℕ → FullState n,
        φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ ∂(piPathLaw νA νS α) ≤
        2 * (1 + EA2) * (M : ℝ) ^ 2 := by
      rw [hM_eq]
      simpa only [← hfun_eq, EA2] using hpi.2
    have hextra : 0 ≤ 4 * (1 + EA2) * EA2 * (M : ℝ) ^ 2 := by positivity
    rw [← hM_eq]
    dsimp only [EA2] at hle_pi hextra
    linarith
  · have hcard2 : 2 ≤ (idleServers α.1).card := by omega
    obtain ⟨hB_int, hB_eq⟩ := splitExc_arrivalMajorant_integrable_and_integral νA νB νS hA_int α
    let B : SplitExcOmega n → ℝ := fun p ↦
      2 * (p.1.2.1.1 : ℝ) ^ 2 +
        2 * (p.1.2.1.1 : ℝ) * ∑ r ∈ Finset.range p.1.2.1.1, ((p.2 r).1 : ℝ) ^ 2
    let dom : SplitExcOmega n → ℝ := fun p ↦ 2 * (M : ℝ) ^ 2 + 2 * B p
    have hdom_int : Integrable dom (splitExcLaw νA νB νS α) :=
      (integrable_const _).add (hB_int.const_mul 2)
    have hae_le : ∀ᵐ p ∂(splitExcLaw νA νB νS α),
        φ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩ ≤ dom p := by
      filter_upwards [ae_service_pos_splitExcLaw νA νB νS hS_supp α] with p ⟨hp_li, hp_s0, hp_w⟩
      have hsq := splitExc_ae_maxQueue_sq_le hf hcard2 hp_li hp_s0 hp_w
      dsimp only [φ, segLastSplit, dom, B]
      rwa [hM_eq]
    have hφ_meas : Measurable (fun p : SplitExcOmega n ↦
        φ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩) :=
      (measurable_of_seg_split φ).comp (measurable_f2_seg_split hf α)
    have hφ_int : Integrable (fun p : SplitExcOmega n ↦
        φ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩)
          (splitExcLaw νA νB νS α) :=
      hdom_int.mono' hφ_meas.aestronglyMeasurable <| by
        filter_upwards [hae_le] with p hp
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hp
    obtain ⟨hint, heq⟩ := integral_stoppedExcursion_piSplitPathLaw hn νA νB νS hf hS_supp
      α φ hφ_int
    refine ⟨hint, heq.trans_le ?_⟩
    have hmono := integral_mono_ae hφ_int hdom_int hae_le
    have hdom_eq : ∫ p, dom p ∂(splitExcLaw νA νB νS α) =
        2 * (M : ℝ) ^ 2 + 4 * (1 + EA2) * EA2 := by
      have hP1 : (splitExcLaw νA νB νS α).real Set.univ = 1 := by simp [Measure.real_def]
      dsimp only [dom]
      rw [integral_add (integrable_const _) (hB_int.const_mul 2), integral_const, smul_eq_mul,
        hP1, one_mul, integral_const_mul, hB_eq]
      ring
    rw [hdom_eq] at hmono
    have hcmp1 : 2 * (M : ℝ) ^ 2 ≤ 2 * (1 + EA2) * (M : ℝ) ^ 2 := by nlinarith
    have hcmp2 : 4 * (1 + EA2) * EA2 ≤ 4 * (1 + EA2) * EA2 * (M : ℝ) ^ 2 := by
      have hc : 0 ≤ 4 * (1 + EA2) * EA2 := by positivity
      nlinarith
    rw [← hM_eq]
    dsimp only [EA2] at hmono hcmp1 hcmp2
    linarith

/-- First-moment integrability and bound for $\tau_0$ under the PI-Split path law
$\mathbb{P}^S_\alpha$. -/
theorem piSplitPathLaw_tau0_integrable {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ)) νA) (α : FullState n) :
    Integrable (fun ω : ℕ → FullState n ↦ ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ))
        (piSplitPathLaw νA νB νS f hf α) ∧
      ∫ ω : ℕ → FullState n, ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ)
          ∂(piSplitPathLaw νA νB νS f hf α) ≤
        (1 + lam νA) * (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
  let M : ℕ := max (maxQueue α.1) 1
  have hM_eq : (M : ℝ) = (max (maxQueue α.1) 1 : ℝ) := by simp [M, Nat.cast_max]
  have hM1_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right (maxQueue α.1) 1
  have hM_sq_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hlam_nn : 0 ≤ lam νA := lam_nonneg νA
  let φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ := fun seg ↦ (segLenSplit seg : ℝ)
  have hfun_eq : (fun ω : ℕ → FullState n ↦ ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ)) =
      fun ω ↦ φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ := rfl
  rw [hfun_eq]
  by_cases hcard : (idleServers α.1).card ≤ 1
  · have hpi := piPathLaw_tau0_integrable hn νA νS hS_supp α
    have hpi' : Integrable (fun ω : ℕ → FullState n ↦
        φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩) (piPathLaw νA νS α) := hpi.1
    obtain ⟨hint, heq⟩ := integral_stoppedExcursion_piSplitPathLaw_eq_pi hn νA νB νS hf hS_supp
      hcard φ hpi'
    refine ⟨hint, heq.trans_le ?_⟩
    have hle := hpi.2
    have hle' : (M : ℝ) ^ 2 ≤ (1 + lam νA) * (M : ℝ) ^ 2 := by nlinarith
    rw [← hM_eq]
    rw [← hM_eq] at hle
    exact hle.trans hle'
  · have hcard2 : 2 ≤ (idleServers α.1).card := by omega
    have hmp := measurePreserving_splitExc_arr0 νA νB νS α
    let dom : SplitExcOmega n → ℝ := fun p ↦ 1 + (p.1.2.1.1 : ℝ)
    have hdom_int : Integrable dom (splitExcLaw νA νB νS α) :=
      (integrable_const (1 : ℝ)).add (hmp.integrable_comp_of_integrable hA_int)
    have hae_le : ∀ᵐ p ∂(splitExcLaw νA νB νS α),
        φ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩ ≤ dom p := by
      filter_upwards [ae_service_pos_splitExcLaw νA νB νS hS_supp α] with p ⟨hp_li, _, hp_w⟩
      have hb := piSplitExcDelta_bounds_of_two_le hf hcard2 hp_li hp_w
      have hcast : (piSplitExcDelta f α p : ℝ) ≤ 1 + (p.1.2.1.1 : ℝ) := by
        exact_mod_cast hb.2
      exact hcast
    have hφ_meas : Measurable (fun p : SplitExcOmega n ↦
        φ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩) :=
      (measurable_of_seg_split φ).comp (measurable_f2_seg_split hf α)
    have hφ_int : Integrable (fun p : SplitExcOmega n ↦
        φ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩)
          (splitExcLaw νA νB νS α) :=
      hdom_int.mono' hφ_meas.aestronglyMeasurable <| by
        filter_upwards [hae_le] with p hp
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact hp
    obtain ⟨hint, heq⟩ := integral_stoppedExcursion_piSplitPathLaw hn νA νB νS hf hS_supp
      α φ hφ_int
    refine ⟨hint, heq.trans_le ?_⟩
    have hmono := integral_mono_ae hφ_int hdom_int hae_le
    have hdom_eq : ∫ p, dom p ∂(splitExcLaw νA νB νS α) = 1 + lam νA := by
      have hP1 : (splitExcLaw νA νB νS α).real Set.univ = 1 := by simp [Measure.real_def]
      have h2_int : Integrable (fun p : SplitExcOmega n ↦ (p.1.2.1.1 : ℝ))
          (splitExcLaw νA νB νS α) :=
        hmp.integrable_comp_of_integrable hA_int
      dsimp only [dom]
      rw [integral_add (integrable_const _) h2_int,
        integral_const, smul_eq_mul, hP1, one_mul,
        integral_comp_measurePreserving_split hmp (fun a : ℕ ↦ (a : ℝ))
          (measurable_of_countable _).aestronglyMeasurable,
        lam_def]
    rw [hdom_eq] at hmono
    have h1M : 1 + lam νA ≤ (1 + lam νA) * (M : ℝ) ^ 2 := by nlinarith
    rw [← hM_eq]
    exact hmono.trans h1M

/-- Multi-excursion quadratic moment growth bound under the PI-Split path law
$\mathbb{P}^S_\alpha$. -/
theorem piSplitPathLaw_sampledChain_second_moment_le {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (α : FullState n) (k : ℕ) :
    Integrable (fun ω : ℕ → FullState n ↦ (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2)
        (piSplitPathLaw νA νB νS f hf α) ∧
      ∫ ω : ℕ → FullState n, (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2
          ∂(piSplitPathLaw νA νB νS f hf α) ≤
        (2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
          4 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) ^ (k + 1) *
            (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
  let _ := isMarkovKernel_piSplitFullKernel νA νB νS f hf
  have hC : 0 ≤ 2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
      4 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA := by
    have := integral_nonneg (μ := νA) fun a : ℕ ↦ sq_nonneg (a : ℝ)
    positivity
  have hτ0_ae : ∀ β : FullState n,
      ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β)
        (piSplitFullKernel νA νB νS f)), tau0 n η ≠ ⊤ := fun β ↦ by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf β]
    filter_upwards [ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp β] with η hη
    exact tau0_ne_top_of_isValidPISplitPath hn hf hη
  have hτ_ae : ∀ m : ℕ,
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α)
        (piSplitFullKernel νA νB νS f)), tauSeq n m ω ≠ ⊤ := fun m ↦ by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    filter_upwards [ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp α] with ω hω
    exact tauSeq_ne_top_of_isValidPISplitPath hn hf hω m
  rw [piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
  exact sampledChain_second_moment_le_of_step (piSplitFullKernel νA νB νS f) α hC hτ0_ae hτ_ae
    (fun β ↦ by
      rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf β]
      exact piSplitPathLaw_tau0_second_moment_le hn νA νB νS hf hS_supp hA_int β) k

end Papers.arxiv_2103_12140
