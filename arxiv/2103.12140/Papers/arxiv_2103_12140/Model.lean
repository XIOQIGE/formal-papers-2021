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

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.MarkovChain.Period

/-!
# Persistent-Idle and PI-Split Parallel-Server Queueing Models

Formalization of the discrete-time parallel-server queueing models under the Persistent-Idle (PI)
and batch-splitting Persistent-Idle (PI-Split) routing policies with batch arrivals and random
service capacities.

## Main declarations

* `lam`, `sigmaASq`, `mu`, `sigmaSSq`: Arrival and service first/second moments, with
  `one_le_mu` and `mu_le_smax` establishing $1 \le \mu_i \le s_{\max}$.
* `FullState`, `idleServers`, `emptyState`, `piArrVec`, `piStep`, `piDeparture`: Full state space
  $\hat{\mathcal{A}} = \mathbb{N}^n \times [n]$, one-step queue evolution, and the departure flow
  identity `piStep_eq_sub_piDeparture`.
* `liKernel`, `slotNoiseMeasure`, `piFullKernel`: Last-Idle selection kernel and one-step Markov
  transition kernel on $\hat{\mathcal{A}}$.
* `reachableSet`, `PIState`, `piKernel`: Communicating state space $\mathcal{A}$ reachable from
  all empty states, closedness of $\mathcal{A}$, and irreducibility (`isIrreducible_piKernel`) and
  aperiodicity (`isAperiodic_piKernel`) of the restricted PI Markov chain.
* `IsValidSplitRule`, `piSplitArrVec`, `piSplitStep`, `piSplitFullKernel`, `PIStateSplit`,
  `piSplitKernel`: Batch-splitting rules, PI-Split transition kernel, communicating state space
  $\mathcal{A}^S$, irreducibility (`isIrreducible_piSplitKernel`), and aperiodicity
  (`isAperiodic_piSplitKernel`).

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 2, Subsections 2.1 and 2.2, including Eq. (1)–(9).
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Arrival and service moments -/

/-- Mean batch arrival size $\lambda = \mathbb{E}[a(1)]$. -/
noncomputable def lam (νA : Measure ℕ) : ℝ :=
  ∫ a : ℕ, (a : ℝ) ∂νA

theorem lam_def (νA : Measure ℕ) : lam νA = ∫ a : ℕ, (a : ℝ) ∂νA := by
  rfl

/-- The mean arrival rate $\lambda$ is nonnegative. -/
theorem lam_nonneg (νA : Measure ℕ) : 0 ≤ lam νA :=
  integral_nonneg fun a ↦ Nat.cast_nonneg a

/-- Batch arrival variance $\sigma_a^2 = \mathbb{E}[(a(1) - \lambda)^2]$. -/
noncomputable def sigmaASq (νA : Measure ℕ) : ℝ :=
  ∫ a : ℕ, ((a : ℝ) - lam νA) ^ 2 ∂νA

theorem sigmaASq_def (νA : Measure ℕ) :
    sigmaASq νA = ∫ a : ℕ, ((a : ℝ) - lam νA) ^ 2 ∂νA := by
  rfl

/-- The batch arrival variance $\sigma_a^2$ is nonnegative. -/
theorem sigmaASq_nonneg (νA : Measure ℕ) : 0 ≤ sigmaASq νA :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Mean potential service capacity $\mu_i = \mathbb{E}[s_i(1)]$ of server $i$. -/
noncomputable def mu {n : ℕ} (νS : Fin n → Measure ℕ) (i : Fin n) : ℝ :=
  ∫ s : ℕ, (s : ℝ) ∂(νS i)

theorem mu_def {n : ℕ} (νS : Fin n → Measure ℕ) (i : Fin n) :
    mu νS i = ∫ s : ℕ, (s : ℝ) ∂(νS i) := by
  rfl

/-- Service capacity variance $\sigma_{s_i}^2 = \mathbb{E}[(s_i(1) - \mu_i)^2]$ of server $i$. -/
noncomputable def sigmaSSq {n : ℕ} (νS : Fin n → Measure ℕ) (i : Fin n) : ℝ :=
  ∫ s : ℕ, ((s : ℝ) - mu νS i) ^ 2 ∂(νS i)

theorem sigmaSSq_def {n : ℕ} (νS : Fin n → Measure ℕ) (i : Fin n) :
    sigmaSSq νS i = ∫ s : ℕ, ((s : ℝ) - mu νS i) ^ 2 ∂(νS i) := by
  rfl

/-- The service capacity variance $\sigma_{s_i}^2$ is nonnegative. -/
theorem sigmaSSq_nonneg {n : ℕ} (νS : Fin n → Measure ℕ) (i : Fin n) :
    0 ≤ sigmaSSq νS i :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Bounded support in $[1, s_{\max}]$ implies integrability of the service capacity. -/
theorem integrable_service {n smax : ℕ} (νS : Fin n → Measure ℕ)
    [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) (i : Fin n) :
    Integrable (fun s : ℕ ↦ (s : ℝ)) (νS i) := by
  refine (integrable_const (smax : ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards [hS_supp i] with s hs
  rw [Real.norm_of_nonneg (Nat.cast_nonneg s)]
  exact Nat.cast_le.mpr hs.2

/-- Lower bound $1 \le \mu_i$ when $1 \le s_i(1) \le s_{\max}$ almost surely. -/
theorem one_le_mu {n smax : ℕ} (νS : Fin n → Measure ℕ)
    [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) (i : Fin n) :
    1 ≤ mu νS i := by
  have h1 : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂(νS i) := by simp
  rw [mu_def, h1]
  refine integral_mono_ae (integrable_const (1 : ℝ)) (integrable_service νS hS_supp i) ?_
  filter_upwards [hS_supp i] with s hs
  exact_mod_cast hs.1

/-- Upper bound $\mu_i \le s_{\max}$ when $1 \le s_i(1) \le s_{\max}$ almost surely. -/
theorem mu_le_smax {n smax : ℕ} (νS : Fin n → Measure ℕ)
    [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) (i : Fin n) :
    mu νS i ≤ smax := by
  have hmax : (smax : ℝ) = ∫ _ : ℕ, (smax : ℝ) ∂(νS i) := by simp
  rw [mu_def, hmax]
  refine integral_mono_ae (integrable_service νS hS_supp i) (integrable_const (smax : ℝ)) ?_
  filter_upwards [hS_supp i] with s hs
  exact Nat.cast_le.mpr hs.2

/-! ### Full state space and PI one-step dynamics -/

/-- Ambient state space $\hat{\mathcal{A}} = \mathbb{N}^n \times [n]$ of queue lengths and
Last-Idle server index. -/
abbrev FullState (n : ℕ) := (Fin n → ℕ) × Fin n

/-- Set of idle servers $I(q) = \{i \in [n] : q_i = 0\}$. -/
def idleServers {n : ℕ} (q : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ q i = 0)

@[simp] theorem mem_idleServers {n : ℕ} (q : Fin n → ℕ) (i : Fin n) :
    i ∈ idleServers q ↔ q i = 0 := by
  simp [idleServers]

@[simp] theorem idleServers_zero (n : ℕ) :
    idleServers (fun _ : Fin n ↦ 0) = Finset.univ := by
  ext i
  simp

theorem idleServers_eq_empty_iff {n : ℕ} (q : Fin n → ℕ) :
    idleServers q = ∅ ↔ ∀ i, 0 < q i := by
  simp [Finset.eq_empty_iff_forall_notMem, Nat.pos_iff_ne_zero]

/-- Empty queue configuration $(0, \dots, 0, i)$ with Last-Idle server $i$. -/
def emptyState {n : ℕ} (i : Fin n) : FullState n :=
  (fun _ ↦ 0, i)

@[simp] theorem fst_emptyState {n : ℕ} (i : Fin n) :
    (emptyState i).1 = fun _ ↦ 0 := by
  rfl

@[simp] theorem snd_emptyState {n : ℕ} (i : Fin n) :
    (emptyState i).2 = i := by
  rfl

/-- Batch arrival routing vector under PI when server $l'$ is selected as Last-Idle. -/
def piArrVec {n : ℕ} (l' : Fin n) (a : ℕ) : Fin n → ℕ :=
  fun i ↦ if l' = i then a else 0

@[simp] theorem piArrVec_apply {n : ℕ} (l' i : Fin n) (a : ℕ) :
    piArrVec l' a i = if l' = i then a else 0 := by
  rfl

theorem sum_piArrVec {n : ℕ} (l' : Fin n) (a : ℕ) :
    ∑ i : Fin n, piArrVec l' a i = a := by
  simp [piArrVec]

/-- One-step deterministic state update under PI given Last-Idle choice $l'$, batch size $a$,
and service vector $s$. -/
def piStep {n : ℕ} (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (s : Fin n → ℕ) : FullState n :=
  (fun i ↦ q i + (if l' = i then a else 0) - s i, l')

@[simp] theorem fst_piStep {n : ℕ} (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (s : Fin n → ℕ)
    (i : Fin n) :
    (piStep q l' a s).1 i = q i + (if l' = i then a else 0) - s i := by
  rfl

@[simp] theorem snd_piStep {n : ℕ} (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (s : Fin n → ℕ) :
    (piStep q l' a s).2 = l' := by
  rfl

/-- Actual number of jobs completed by server $i$ in one PI slot. -/
def piDeparture {n : ℕ} (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (s : Fin n → ℕ)
    (i : Fin n) : ℕ :=
  min (s i) (q i + if l' = i then a else 0)

@[simp] theorem piDeparture_apply {n : ℕ} (q : Fin n → ℕ) (l' : Fin n) (a : ℕ)
    (s : Fin n → ℕ) (i : Fin n) :
    piDeparture q l' a s i = min (s i) (q i + if l' = i then a else 0) := by
  rfl

/-- Actual departures never exceed potential service capacity: $d_i(t) \le s_i(t)$. -/
theorem piDeparture_le_service {n : ℕ} (q : Fin n → ℕ) (l' : Fin n) (a : ℕ)
    (s : Fin n → ℕ) (i : Fin n) :
    piDeparture q l' a s i ≤ s i :=
  Nat.min_le_left _ _

/-- Departure flow equation $Q_i(t) = Q_i(t-1) + a(t)\mathbf{1}_{\{LI(t)=i\}} - d_i(t)$. -/
theorem piStep_eq_sub_piDeparture {n : ℕ} (q : Fin n → ℕ) (l' : Fin n) (a : ℕ)
    (s : Fin n → ℕ) (i : Fin n) :
    (piStep q l' a s).1 i = q i + (if l' = i then a else 0) - piDeparture q l' a s i := by
  simp only [fst_piStep, piDeparture_apply]
  omega

/-! ### Transition kernels for PI -/

/-- Conditional law of the next Last-Idle server $LI(t)$ given current state $\alpha = (q, l)$:
Dirac at $l$ if no server is idle, and uniform on $I(q)$ otherwise. -/
noncomputable def liKernel {n : ℕ} (α : FullState n) : Measure (Fin n) :=
  if idleServers α.1 = ∅ then Measure.dirac α.2
  else ((idleServers α.1).card : ℝ≥0∞)⁻¹ •
    (Measure.count.restrict (idleServers α.1 : Set (Fin n)))

theorem liKernel_def {n : ℕ} (α : FullState n) :
    liKernel α = if idleServers α.1 = ∅ then Measure.dirac α.2
      else ((idleServers α.1).card : ℝ≥0∞)⁻¹ •
        (Measure.count.restrict (idleServers α.1 : Set (Fin n))) := by
  rfl

@[simp] theorem liKernel_apply_singleton {n : ℕ} (α : FullState n) (l' : Fin n) :
    liKernel α {l'} =
      if idleServers α.1 = ∅ then (if l' = α.2 then 1 else 0)
      else if l' ∈ idleServers α.1 then ((idleServers α.1).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [liKernel_def]
  by_cases h0 : idleServers α.1 = ∅
  · simp [h0, Measure.dirac_apply', Pi.single_apply, eq_comm]
  · simp only [h0, ↓reduceIte]
    by_cases hmem : l' ∈ idleServers α.1
    · simp [hmem, smul_apply, Measure.restrict_apply (measurableSet_singleton _)]
    · simp [hmem, smul_apply, Measure.restrict_apply (measurableSet_singleton _),
        Set.singleton_inter_of_notMem hmem]

instance instIsProbabilityMeasure_liKernel {n : ℕ} (α : FullState n) :
    IsProbabilityMeasure (liKernel α) where
  measure_univ := by
    rw [liKernel_def]
    split_ifs with h0
    · simp
    · have hne : (idleServers α.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      have hcard_pos : (idleServers α.1).card ≠ 0 := Finset.card_ne_zero.mpr hne
      simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        Measure.count_apply_finset]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos) (ENNReal.natCast_ne_top _)

/-- Joint law of the per-slot batch arrival and service capacity vector $(a(t), s(t))$. -/
noncomputable def slotNoiseMeasure {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :
    Measure (ℕ × (Fin n → ℕ)) :=
  νA.prod (Measure.pi νS)

theorem slotNoiseMeasure_def {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :
    slotNoiseMeasure νA νS = νA.prod (Measure.pi νS) := by
  rfl

instance instIsProbabilityMeasure_slotNoiseMeasure {n : ℕ} (νA : Measure ℕ)
    (νS : Fin n → Measure ℕ) [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] :
    IsProbabilityMeasure (slotNoiseMeasure νA νS) := by
  rw [slotNoiseMeasure_def]
  infer_instance

@[simp] theorem slotNoiseMeasure_singleton {n : ℕ} (νA : Measure ℕ)
    (νS : Fin n → Measure ℕ) [∀ i, SigmaFinite (νS i)]
    (a : ℕ) (s : Fin n → ℕ) :
    slotNoiseMeasure νA νS {(a, s)} = νA {a} * ∏ i : Fin n, νS i {s i} := by
  rw [slotNoiseMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.pi_singleton]

/-- One-step Markov transition kernel of the PI chain on $\hat{\mathcal{A}}$. -/
noncomputable def piFullKernel {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :
    Kernel (FullState n) (FullState n) :=
  Kernel.ofFunOfCountable fun α ↦
    ((liKernel α).prod (slotNoiseMeasure νA νS)).map
      (fun p ↦ piStep α.1 p.1 p.2.1 p.2.2)

theorem piFullKernel_apply {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    (α : FullState n) :
    piFullKernel νA νS α =
      ((liKernel α).prod (slotNoiseMeasure νA νS)).map
        (fun p ↦ piStep α.1 p.1 p.2.1 p.2.2) := by
  rfl

instance instIsMarkovKernel_piFullKernel {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] :
    IsMarkovKernel (piFullKernel νA νS) := by
  refine ⟨fun α ↦ ⟨?_⟩⟩
  rw [piFullKernel_apply, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private theorem piFullKernel_apply_piStep_ge {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [∀ i, IsProbabilityMeasure (νS i)]
    (α : FullState n) (l' : Fin n) (a : ℕ) (s : Fin n → ℕ) :
    liKernel α {l'} * (νA {a} * ∏ i : Fin n, νS i {s i}) ≤
      piFullKernel νA νS α {piStep α.1 l' a s} := by
  rw [piFullKernel_apply, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hsub : {(l', (a, s))} ⊆
      (fun p : Fin n × (ℕ × (Fin n → ℕ)) ↦ piStep α.1 p.1 p.2.1 p.2.2) ⁻¹'
        {piStep α.1 l' a s} := by
    intro p hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    simp
  calc
    liKernel α {l'} * (νA {a} * ∏ i : Fin n, νS i {s i})
        = ((liKernel α).prod (slotNoiseMeasure νA νS)) {(l', (a, s))} := by
          rw [← Set.singleton_prod_singleton, Measure.prod_prod, slotNoiseMeasure_singleton]
    _ ≤ ((liKernel α).prod (slotNoiseMeasure νA νS))
          ((fun p : Fin n × (ℕ × (Fin n → ℕ)) ↦ piStep α.1 p.1 p.2.1 p.2.2) ⁻¹'
            {piStep α.1 l' a s}) := measure_mono hsub

private theorem exists_service_atom {n smax : ℕ} (νS : Fin n → Measure ℕ)
    [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    ∃ s₀ : Fin n → ℕ, ∀ i, 1 ≤ s₀ i ∧ s₀ i ≤ smax ∧ 0 < νS i {s₀ i} := by
  have hex : ∀ i : Fin n, ∃ s : ℕ, 1 ≤ s ∧ s ≤ smax ∧ 0 < νS i {s} := by
    intro i
    have hi := hS_supp i
    rw [ae_iff] at hi
    have hcompl : νS i (Finset.Icc 1 smax : Set ℕ)ᶜ = 0 := by
      have hsub : (Finset.Icc 1 smax : Set ℕ)ᶜ ⊆ {s : ℕ | ¬(1 ≤ s ∧ s ≤ smax)} := by
        intro s hs
        simpa [Finset.mem_Icc] using hs
      exact measure_mono_null hsub hi
    have hset : νS i (Finset.Icc 1 smax : Set ℕ) = 1 :=
      (prob_compl_eq_zero_iff (Finset.measurableSet _)).mp hcompl
    have hbi : (Finset.Icc 1 smax : Set ℕ) = ⋃ s ∈ Finset.Icc 1 smax, ({s} : Set ℕ) := by
      ext s
      simp
    rw [hbi, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)] at hset
    have hsum_pos : 0 < ∑ s ∈ Finset.Icc 1 smax, νS i {s} := by
      rw [hset]
      exact zero_lt_one
    obtain ⟨s, hs_mem, hs_pos⟩ := Finset.sum_pos_iff.mp hsum_pos
    rw [Finset.mem_Icc] at hs_mem
    exact ⟨s, hs_mem.1, hs_mem.2, hs_pos⟩
  exact Classical.axiomOfChoice hex

private theorem pos_prod_atoms {n : ℕ} (νS : Fin n → Measure ℕ) (s₀ : Fin n → ℕ)
    (hs₀ : ∀ i, 0 < νS i {s₀ i}) :
    0 < ∏ k : Fin n, νS k {s₀ k} :=
  pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ne_of_gt (hs₀ k))

private def HasZeroArrivalDrain {n : ℕ} (κ : Kernel (FullState n) (FullState n))
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ) : Prop :=
  ∀ (α : FullState n) (l' : Fin n) (s : Fin n → ℕ),
    liKernel α {l'} * (νA {0} * ∏ i : Fin n, νS i {s i}) ≤
      κ α {(fun i ↦ α.1 i - s i, l')}

private theorem hasZeroArrivalDrain_piFullKernel {n : ℕ} (νA : Measure ℕ)
    (νS : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (νS i)] :
    HasZeroArrivalDrain (piFullKernel νA νS) νA νS := by
  intro α l' s
  have heq : piStep α.1 l' 0 s = (fun i ↦ α.1 i - s i, l') := by
    ext i <;> simp [fst_piStep]
  rw [← heq]
  exact piFullKernel_apply_piStep_ge νA νS α l' 0 s

private theorem emptyState_reaches_emptyState_of_drain {n smax : ℕ}
    {κ : Kernel (FullState n) (FullState n)} {νA : Measure ℕ} {νS : Fin n → Measure ℕ}
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hdrain : HasZeroArrivalDrain κ νA νS)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (i j : Fin n) :
    κ.Reaches (emptyState i) (emptyState j) := by
  obtain ⟨s₀, hs₀⟩ := exists_service_atom νS hS_supp
  have hstep : (fun k : Fin n ↦ (emptyState i).1 k - s₀ k, j) = emptyState j := by
    ext k
    · simp only [fst_emptyState]
      have h1 : 1 ≤ s₀ k := (hs₀ k).1
      omega
    · rfl
  refine Kernel.reaches_of_pos ?_
  rw [← hstep]
  refine lt_of_lt_of_le ?_ (hdrain (emptyState i) j s₀)
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    Finset.univ_eq_empty_iff.not.mpr (not_isEmpty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos n)))
  have hli : 0 < liKernel (emptyState i) {j} := by
    simp only [liKernel_apply_singleton, fst_emptyState, idleServers_zero, hne, ↓reduceIte,
      Finset.mem_univ, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
  have hprod : 0 < ∏ k : Fin n, νS k {s₀ k} := pos_prod_atoms νS s₀ fun k ↦ (hs₀ k).2.2
  exact ENNReal.mul_pos (ne_of_gt hli) (ne_of_gt (ENNReal.mul_pos (ne_of_gt hA_zero)
    (ne_of_gt hprod)))

private theorem reaches_emptyState_of_drain {n smax : ℕ}
    {κ : Kernel (FullState n) (FullState n)} {νA : Measure ℕ} {νS : Fin n → Measure ℕ}
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hdrain : HasZeroArrivalDrain κ νA νS)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) (j : Fin n) :
    κ.Reaches α (emptyState j) := by
  obtain ⟨s₀, hs₀⟩ := exists_service_atom νS hS_supp
  induction hsum : ∑ k : Fin n, α.1 k using Nat.strong_induction_on generalizing α with
  | ind m ih =>
    by_cases hq : ∀ k : Fin n, α.1 k = 0
    · have hα : α = emptyState α.2 := by
        ext k
        · exact hq k
        · rfl
      rw [hα]
      exact emptyState_reaches_emptyState_of_drain hdrain hA_zero hS_supp α.2 j
    · push Not at hq
      obtain ⟨k₀, hk₀⟩ := hq
      have hk₀_pos : 0 < α.1 k₀ := Nat.pos_of_ne_zero hk₀
      have hli_exists : ∃ l' : Fin n, 0 < liKernel α {l'} := by
        by_cases hidle : idleServers α.1 = ∅
        · exact ⟨α.2, by simp [liKernel_apply_singleton, hidle]⟩
        · obtain ⟨l', hl'⟩ := Finset.nonempty_iff_ne_empty.mpr hidle
          refine ⟨l', ?_⟩
          simp only [liKernel_apply_singleton, hidle, ↓reduceIte, hl']
          exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      obtain ⟨l', hl'⟩ := hli_exists
      let β : FullState n := (fun k ↦ α.1 k - s₀ k, l')
      have hstep_pos : 0 < κ α {β} := by
        refine lt_of_lt_of_le ?_ (hdrain α l' s₀)
        have hprod : 0 < ∏ k : Fin n, νS k {s₀ k} := pos_prod_atoms νS s₀ fun k ↦ (hs₀ k).2.2
        exact ENNReal.mul_pos (ne_of_gt hl') (ne_of_gt (ENNReal.mul_pos (ne_of_gt hA_zero)
          (ne_of_gt hprod)))
      have hlt : ∑ k : Fin n, β.1 k < m := by
        rw [← hsum]
        refine Finset.sum_lt_sum (fun k _ ↦ Nat.sub_le _ _) ⟨k₀, Finset.mem_univ k₀, ?_⟩
        dsimp [β]
        have hs_pos : 1 ≤ s₀ k₀ := (hs₀ k₀).1
        omega
      exact (Kernel.reaches_of_pos hstep_pos).trans (ih (∑ k, β.1 k) hlt β rfl)

/-! ### Communicating state space $\mathcal{A}$, irreducibility and aperiodicity -/

/-- Set of states reachable from every empty state $(0, \dots, 0, i)$, $i \in [n]$. -/
def reachableSet {n : ℕ} (κ : Kernel (FullState n) (FullState n)) : Set (FullState n) :=
  {α | ∀ i : Fin n, κ.Reaches (emptyState i) α}

@[simp] theorem mem_reachableSet_iff {n : ℕ} (κ : Kernel (FullState n) (FullState n))
    (α : FullState n) :
    α ∈ reachableSet κ ↔ ∀ i : Fin n, κ.Reaches (emptyState i) α :=
  Iff.rfl

@[measurability] theorem measurableSet_reachableSet {n : ℕ}
    (κ : Kernel (FullState n) (FullState n)) :
    MeasurableSet (reachableSet κ) :=
  (Set.to_countable _).measurableSet

/-- The set of states reachable from all empty states is closed under transitions. -/
theorem reachableSet_isClosedSet {n : ℕ} (κ : Kernel (FullState n) (FullState n)) :
    κ.IsClosedSet (reachableSet κ) := by
  rw [Kernel.isClosedSet_iff_forall_reaches_mem]
  intro α hα β hαβ i
  exact (hα i).trans hαβ

private theorem isIrreducible_subtype_of_drain {n smax : ℕ}
    {κ : Kernel (FullState n) (FullState n)} {νA : Measure ℕ} {νS : Fin n → Measure ℕ}
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hdrain : HasZeroArrivalDrain κ νA νS)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    Kernel.IsIrreducible Measure.count (κ.subtype (measurableSet_reachableSet κ)) := by
  rw [Kernel.isIrreducible_subtype_iff _ (reachableSet_isClosedSet κ)]
  intro α hα β hβ
  exact (Kernel.communicates_def _ _).mpr
    ⟨(reaches_emptyState_of_drain hdrain hA_zero hS_supp α 0).trans (hβ 0),
     (reaches_emptyState_of_drain hdrain hA_zero hS_supp β 0).trans (hα 0)⟩

private theorem isAperiodic_subtype_of_drain {n smax : ℕ}
    {κ : Kernel (FullState n) (FullState n)} {νA : Measure ℕ} {νS : Fin n → Measure ℕ}
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hdrain : HasZeroArrivalDrain κ νA νS)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    (κ.subtype (measurableSet_reachableSet κ)).IsAperiodic := by
  have hirr : Kernel.IsIrreducible Measure.count (κ.subtype (measurableSet_reachableSet κ)) :=
    isIrreducible_subtype_of_drain hdrain hA_zero hS_supp
  let x₀ : reachableSet κ :=
    ⟨emptyState 0, fun i ↦ emptyState_reaches_emptyState_of_drain hdrain hA_zero hS_supp i 0⟩
  rw [Kernel.isAperiodic_iff_period_eq_one x₀,
    Kernel.period_subtype (measurableSet_reachableSet κ) (reachableSet_isClosedSet κ) x₀]
  refine Kernel.period_eq_one_of_pos_apply ?_
  obtain ⟨s₀, hs₀⟩ := exists_service_atom νS hS_supp
  have hstep : (fun k : Fin n ↦ (emptyState (0 : Fin n)).1 k - s₀ k, (0 : Fin n)) =
      emptyState 0 := by
    ext k
    · simp only [fst_emptyState]
      have h1 : 1 ≤ s₀ k := (hs₀ k).1
      omega
    · rfl
  dsimp [x₀]
  nth_rw 2 [← hstep]
  refine lt_of_lt_of_le ?_ (hdrain (emptyState 0) 0 s₀)
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    Finset.univ_eq_empty_iff.not.mpr (not_isEmpty_iff.mpr (Fin.pos_iff_nonempty.mp (NeZero.pos n)))
  have hli : 0 < liKernel (emptyState (0 : Fin n)) {0} := by
    simp only [liKernel_apply_singleton, fst_emptyState, idleServers_zero, hne, ↓reduceIte,
      Finset.mem_univ, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)
  have hprod : 0 < ∏ k : Fin n, νS k {s₀ k} := pos_prod_atoms νS s₀ fun k ↦ (hs₀ k).2.2
  exact ENNReal.mul_pos (ne_of_gt hli) (ne_of_gt (ENNReal.mul_pos (ne_of_gt hA_zero)
    (ne_of_gt hprod)))

/-- Any empty state $(0, \dots, 0, i)$ reaches any empty state $(0, \dots, 0, j)$ in one step. -/
theorem emptyState_reaches_emptyState {n smax : ℕ} {νA : Measure ℕ} {νS : Fin n → Measure ℕ}
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (i j : Fin n) :
    (piFullKernel νA νS).Reaches (emptyState i) (emptyState j) :=
  emptyState_reaches_emptyState_of_drain (hasZeroArrivalDrain_piFullKernel νA νS)
    hA_zero hS_supp i j

/-- Every empty state belongs to the communicating state space $\mathcal{A}$. -/
theorem emptyState_mem_reachableSet {n smax : ℕ} {νA : Measure ℕ} {νS : Fin n → Measure ℕ}
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (j : Fin n) :
    emptyState j ∈ reachableSet (piFullKernel νA νS) :=
  fun i ↦ emptyState_reaches_emptyState hA_zero hS_supp i j

/-- Every state in $\hat{\mathcal{A}}$ reaches every empty state $(0, \dots, 0, j)$ by draining
all queues during consecutive zero-arrival slots. -/
theorem reaches_emptyState {n smax : ℕ} {νA : Measure ℕ} {νS : Fin n → Measure ℕ}
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) (j : Fin n) :
    (piFullKernel νA νS).Reaches α (emptyState j) :=
  reaches_emptyState_of_drain (hasZeroArrivalDrain_piFullKernel νA νS) hA_zero hS_supp α j

/-- Communicating state space $\mathcal{A} \subset \hat{\mathcal{A}}$ of the PI chain. -/
noncomputable abbrev PIState {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :=
  reachableSet (piFullKernel νA νS)

/-- Restriction of the PI transition kernel to the communicating state space $\mathcal{A}$. -/
noncomputable def piKernel {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :
    Kernel (PIState νA νS) (PIState νA νS) :=
  (piFullKernel νA νS).subtype (measurableSet_reachableSet _)

theorem piKernel_def {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) :
    piKernel νA νS = (piFullKernel νA νS).subtype (measurableSet_reachableSet _) := by
  rfl

/-- The communicating state space $\mathcal{A}$ is nonempty. -/
theorem nonempty_piState {n smax : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    Nonempty (PIState νA νS) :=
  ⟨⟨emptyState 0, emptyState_mem_reachableSet hA_zero hS_supp 0⟩⟩

instance instIsMarkovKernel_piKernel {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)] :
    IsMarkovKernel (piKernel νA νS) := by
  rw [piKernel_def]
  exact (Kernel.isMarkovKernel_subtype_iff_isClosedSet _).mpr (reachableSet_isClosedSet _)

/-- The PI Markov chain on $\mathcal{A}$ is irreducible with respect to counting measure. -/
theorem isIrreducible_piKernel {n smax : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    Kernel.IsIrreducible Measure.count (piKernel νA νS) := by
  rw [piKernel_def]
  exact isIrreducible_subtype_of_drain (hasZeroArrivalDrain_piFullKernel νA νS) hA_zero hS_supp

/-- The PI Markov chain on $\mathcal{A}$ is aperiodic. -/
theorem isAperiodic_piKernel {n smax : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    (piKernel νA νS).IsAperiodic := by
  rw [piKernel_def]
  exact isAperiodic_subtype_of_drain (hasZeroArrivalDrain_piFullKernel νA νS) hA_zero hS_supp

/-! ### PI-Split model -/

/-- Admissibility conditions for a deterministic batch-splitting rule
$f : \mathbb{N}^n \times \mathbb{N} \times \mathbb{R} \to \mathbb{N}^n$. -/
structure IsValidSplitRule {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)) : Prop where
  /-- Measurability in the randomizer $b \in \mathbb{R}$ for every queue state and batch size. -/
  measurable : ∀ q a, Measurable (f q a)
  /-- Conservation of arriving jobs: the assigned sub-batches sum to the batch size $a$. -/
  sum_eq : ∀ q a b, ∑ i : Fin n, f q a b i = a
  /-- Persistent-idle constraint: busy servers receive zero jobs whenever an idle server exists. -/
  zero_of_pos_of_exists_idle : ∀ q a b i, (∃ j : Fin n, q j = 0) → 0 < q i → f q a b i = 0

/-- Per-server arrival vector $a_i(t)$ under PI-Split. -/
def piSplitArrVec {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (b : ℝ) : Fin n → ℕ :=
  fun i ↦
    if idleServers q = ∅ then
      if l' = i then a else 0
    else if i ∈ idleServers q then
      f q a b i
    else 0

@[simp] theorem piSplitArrVec_apply {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (b : ℝ) (i : Fin n) :
    piSplitArrVec f q l' a b i =
      if idleServers q = ∅ then
        if l' = i then a else 0
      else if i ∈ idleServers q then
        f q a b i
      else 0 := by
  rfl

theorem piSplitArrVec_eq_of_nonempty {n : ℕ} {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    (hf : IsValidSplitRule f) {q : Fin n → ℕ} (hq : (idleServers q).Nonempty)
    (l' : Fin n) (a : ℕ) (b : ℝ) :
    piSplitArrVec f q l' a b = f q a b := by
  ext i
  have hne : idleServers q ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hq
  simp only [piSplitArrVec_apply, hne, ↓reduceIte, mem_idleServers]
  split_ifs with hqi
  · rfl
  · obtain ⟨j, hj⟩ := hq
    rw [mem_idleServers] at hj
    exact (hf.zero_of_pos_of_exists_idle q a b i ⟨j, hj⟩ (Nat.pos_of_ne_zero hqi)).symm

theorem sum_piSplitArrVec {n : ℕ} {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    (hf : IsValidSplitRule f) (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (b : ℝ) :
    ∑ i : Fin n, piSplitArrVec f q l' a b i = a := by
  by_cases h0 : idleServers q = ∅
  · simp [piSplitArrVec, h0]
  · rw [piSplitArrVec_eq_of_nonempty hf (Finset.nonempty_iff_ne_empty.mpr h0)]
    exact hf.sum_eq q a b

theorem piSplitArrVec_zero {n : ℕ} {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    (hf : IsValidSplitRule f) (q : Fin n → ℕ) (l' : Fin n) (b : ℝ) :
    piSplitArrVec f q l' 0 b = fun _ ↦ 0 := by
  ext i
  have hle : piSplitArrVec f q l' 0 b i ≤ ∑ j : Fin n, piSplitArrVec f q l' 0 b j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [sum_piSplitArrVec hf] at hle
  omega

/-- One-step deterministic state update under PI-Split. -/
def piSplitStep {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (b : ℝ) (s : Fin n → ℕ) : FullState n :=
  (fun i ↦ q i + piSplitArrVec f q l' a b i - s i, l')

@[simp] theorem fst_piSplitStep {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (b : ℝ) (s : Fin n → ℕ) (i : Fin n) :
    (piSplitStep f q l' a b s).1 i = q i + piSplitArrVec f q l' a b i - s i := by
  rfl

@[simp] theorem snd_piSplitStep {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (q : Fin n → ℕ) (l' : Fin n) (a : ℕ) (b : ℝ) (s : Fin n → ℕ) :
    (piSplitStep f q l' a b s).2 = l' := by
  rfl

/-- One-step Markov transition kernel of the PI-Split chain on $\hat{\mathcal{A}}$. -/
noncomputable def piSplitFullKernel {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)) :
    Kernel (FullState n) (FullState n) :=
  Kernel.ofFunOfCountable fun α ↦
    ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)).map
      (fun p ↦ piSplitStep f α.1 p.1 p.2.1.1 p.2.2 p.2.1.2)

theorem piSplitFullKernel_apply {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) :
    piSplitFullKernel νA νB νS f α =
      ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)).map
        (fun p ↦ piSplitStep f α.1 p.1 p.2.1.1 p.2.2 p.2.1.2) := by
  rfl

private theorem measurable_piSplitStep_of_valid {n : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    (q : Fin n → ℕ) :
    Measurable (fun p : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦
      piSplitStep f q p.1 p.2.1.1 p.2.2 p.2.1.2) := by
  intro s _
  have heq : (fun p : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦
        piSplitStep f q p.1 p.2.1.1 p.2.2 p.2.1.2) ⁻¹' s =
      ⋃ (x : Fin n × (ℕ × (Fin n → ℕ))),
        ({x.1} ×ˢ ({x.2} ×ˢ {b : ℝ | piSplitStep f q x.1 x.2.1 b x.2.2 ∈ s})) := by
    ext ⟨l', ⟨⟨a, s₀⟩, b⟩⟩
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun ⟨l', ⟨a, s₀⟩⟩ ↦ ?_
  refine (measurableSet_singleton l').prod ((measurableSet_singleton (a, s₀)).prod ?_)
  let g : (Fin n → ℕ) → FullState n := fun v ↦
    (fun i ↦ q i + (if idleServers q = ∅ then (if l' = i then a else 0)
      else if i ∈ idleServers q then v i else 0) - s₀ i, l')
  have hcomp : (fun b : ℝ ↦ piSplitStep f q l' a b s₀) = g ∘ f q a := by
    ext b i <;> rfl
  have hm : Measurable (fun b : ℝ ↦ piSplitStep f q l' a b s₀) := by
    rw [hcomp]
    exact (measurable_of_countable g).comp (hf.measurable q a)
  exact hm (Set.to_countable s).measurableSet

/-- For any admissible splitting rule $f$, `piSplitFullKernel` is a Markov kernel. -/
theorem isMarkovKernel_piSplitFullKernel {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) :
    IsMarkovKernel (piSplitFullKernel νA νB νS f) := by
  refine ⟨fun α ↦ ⟨?_⟩⟩
  rw [piSplitFullKernel_apply,
    Measure.map_apply (measurable_piSplitStep_of_valid hf α.1) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private theorem hasZeroArrivalDrain_piSplitFullKernel {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) :
    HasZeroArrivalDrain (piSplitFullKernel νA νB νS f) νA νS := by
  intro α l' s
  rw [piSplitFullKernel_apply, Measure.map_apply (measurable_piSplitStep_of_valid hf α.1)
    (measurableSet_singleton _)]
  have hsub : ({l'} ×ˢ ({(0, s)} ×ˢ (Set.univ : Set ℝ))) ⊆
      (fun p : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦
        piSplitStep f α.1 p.1 p.2.1.1 p.2.2 p.2.1.2) ⁻¹' {(fun i ↦ α.1 i - s i, l')} := by
    rintro ⟨l₁, ⟨⟨a₁, s₁⟩, b⟩⟩ ⟨hl₁, ha₁, _⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hl₁ ha₁
    rcases ha₁ with ⟨rfl, rfl⟩
    subst hl₁
    ext i
    · simp only [fst_piSplitStep, piSplitArrVec_zero hf, add_zero]
    · rfl
  calc
    liKernel α {l'} * (νA {0} * ∏ i : Fin n, νS i {s i})
        = ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB))
            ({l'} ×ˢ ({(0, s)} ×ˢ (Set.univ : Set ℝ))) := by
          rw [Measure.prod_prod, Measure.prod_prod, slotNoiseMeasure_singleton, measure_univ,
            mul_one]
    _ ≤ ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB))
          ((fun p : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦
            piSplitStep f α.1 p.1 p.2.1.1 p.2.2 p.2.1.2) ⁻¹'
            {(fun i ↦ α.1 i - s i, l')}) := measure_mono hsub

/-- Any empty state reaches any empty state in one step under PI-Split. -/
theorem emptyState_reaches_emptyState_split {n smax : ℕ} {νA : Measure ℕ} {νB : Measure ℝ}
    {νS : Fin n → Measure ℕ} {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [NeZero n] [IsProbabilityMeasure νB]
    [∀ i, IsProbabilityMeasure (νS i)] (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (i j : Fin n) :
    (piSplitFullKernel νA νB νS f).Reaches (emptyState i) (emptyState j) :=
  emptyState_reaches_emptyState_of_drain (hasZeroArrivalDrain_piSplitFullKernel νA νB νS hf)
    hA_zero hS_supp i j

/-- Every empty state belongs to the PI-Split communicating state space $\mathcal{A}^S$. -/
theorem emptyState_mem_reachableSet_split {n smax : ℕ} {νA : Measure ℕ} {νB : Measure ℝ}
    {νS : Fin n → Measure ℕ} {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [NeZero n] [IsProbabilityMeasure νB]
    [∀ i, IsProbabilityMeasure (νS i)] (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (j : Fin n) :
    emptyState j ∈ reachableSet (piSplitFullKernel νA νB νS f) :=
  fun i ↦ emptyState_reaches_emptyState_split hf hA_zero hS_supp i j

/-- Every state in $\hat{\mathcal{A}}$ reaches every empty state under PI-Split. -/
theorem reaches_emptyState_split {n smax : ℕ} {νA : Measure ℕ} {νB : Measure ℝ}
    {νS : Fin n → Measure ℕ} {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [NeZero n] [IsProbabilityMeasure νB]
    [∀ i, IsProbabilityMeasure (νS i)] (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) (j : Fin n) :
    (piSplitFullKernel νA νB νS f).Reaches α (emptyState j) :=
  reaches_emptyState_of_drain (hasZeroArrivalDrain_piSplitFullKernel νA νB νS hf)
    hA_zero hS_supp α j

/-- Communicating state space $\mathcal{A}^S \subset \hat{\mathcal{A}}$ of the PI-Split chain. -/
noncomputable abbrev PIStateSplit {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)) :=
  reachableSet (piSplitFullKernel νA νB νS f)

/-- Restriction of the PI-Split transition kernel to $\mathcal{A}^S$. -/
noncomputable def piSplitKernel {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)) :
    Kernel (PIStateSplit νA νB νS f) (PIStateSplit νA νB νS f) :=
  (piSplitFullKernel νA νB νS f).subtype (measurableSet_reachableSet _)

theorem piSplitKernel_def {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)) :
    piSplitKernel νA νB νS f =
      (piSplitFullKernel νA νB νS f).subtype (measurableSet_reachableSet _) := by
  rfl

/-- The PI-Split communicating state space $\mathcal{A}^S$ is nonempty. -/
theorem nonempty_piStateSplit {n smax : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    [NeZero n] [IsProbabilityMeasure νB]
    [∀ i, IsProbabilityMeasure (νS i)] (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    Nonempty (PIStateSplit νA νB νS f) :=
  ⟨⟨emptyState 0, emptyState_mem_reachableSet_split hf hA_zero hS_supp 0⟩⟩

/-- For any admissible splitting rule $f$, `piSplitKernel` is a Markov kernel. -/
theorem isMarkovKernel_piSplitKernel {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) :
    IsMarkovKernel (piSplitKernel νA νB νS f) := by
  have : IsMarkovKernel (piSplitFullKernel νA νB νS f) :=
    isMarkovKernel_piSplitFullKernel νA νB νS f hf
  rw [piSplitKernel_def]
  exact (Kernel.isMarkovKernel_subtype_iff_isClosedSet _).mpr (reachableSet_isClosedSet _)

/-- The PI-Split Markov chain on $\mathcal{A}^S$ is irreducible with respect to counting measure. -/
theorem isIrreducible_piSplitKernel {n smax : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    [NeZero n] [IsProbabilityMeasure νB]
    [∀ i, IsProbabilityMeasure (νS i)] (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    Kernel.IsIrreducible Measure.count (piSplitKernel νA νB νS f) := by
  rw [piSplitKernel_def]
  exact isIrreducible_subtype_of_drain (hasZeroArrivalDrain_piSplitFullKernel νA νB νS hf)
    hA_zero hS_supp

/-- The PI-Split Markov chain on $\mathcal{A}^S$ is aperiodic. -/
theorem isAperiodic_piSplitKernel {n smax : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    [NeZero n] [IsProbabilityMeasure νB]
    [∀ i, IsProbabilityMeasure (νS i)] (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    (piSplitKernel νA νB νS f).IsAperiodic := by
  rw [piSplitKernel_def]
  exact isAperiodic_subtype_of_drain (hasZeroArrivalDrain_piSplitFullKernel νA νB νS hf)
    hA_zero hS_supp

/-- Canonical deterministic splitting rule routing an arriving batch to the least-indexed idle
server when one exists (and to server $0$ otherwise), showing `IsValidSplitRule` is inhabited. -/
def firstIdleSplitRule {n : ℕ} [NeZero n] (q : Fin n → ℕ) (a : ℕ) (_ : ℝ) : Fin n → ℕ :=
  let target : Fin n :=
    if h : (idleServers q).Nonempty then (idleServers q).min' h else 0
  fun i ↦ if target = i then a else 0

/-- `firstIdleSplitRule` satisfies all PI-Split admissibility conditions. -/
theorem isValidSplitRule_firstIdle {n : ℕ} [NeZero n] :
    IsValidSplitRule (firstIdleSplitRule (n := n)) where
  measurable _ _ := measurable_const
  sum_eq q a b := by simp [firstIdleSplitRule]
  zero_of_pos_of_exists_idle q a b i hex hqi := by
    have hne : (idleServers q).Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, (mem_idleServers q j).mpr hj⟩
    have hmin_mem : (idleServers q).min' hne ∈ idleServers q := Finset.min'_mem _ hne
    have hmin_zero : q ((idleServers q).min' hne) = 0 := (mem_idleServers q _).mp hmin_mem
    have hneq : (idleServers q).min' hne ≠ i := by
      intro heq
      rw [heq] at hmin_zero
      omega
    simp [firstIdleSplitRule, hne, hneq]

end Papers.arxiv_2103_12140
