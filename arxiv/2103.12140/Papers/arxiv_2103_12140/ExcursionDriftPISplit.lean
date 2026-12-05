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

public import Papers.arxiv_2103_12140.TrajectoryPISplit

/-!
# Distributional Bridges and Excursion Bounds for PI-Split

Formalization of the two single-excursion distributional bridges for PI-Split:
1. Case A ($|I(\alpha)| \le 1$): `piSplitPathLaw_map_stoppedExcursion_eq_piPathLaw` establishes
   exact equality between the stopped PI-Split excursion law and the stopped PI excursion law.
2. General / Case B ($|I(\alpha)| \ge 2$): `SplitExcOmega`, `splitExcLaw`, `piSplitExcState`,
   `piSplitExcDelta`, and `piSplitPathLaw_map_stoppedExcursion_split` represent the first splitting
   slot followed by single-server PI evolution until $\tau_0^S$, together with pathwise bounds
   `piSplitExcDelta_bounds_of_two_le` ($\tau_0^S \le 1 + a_0$) and
   `fst_piSplitExcState_le_of_two_le`.

## Main declarations

* `measurableSet_preimage_stoppedExcursion_split`, `measurable_f1_seg_split`: Measurability of
  stopped excursion segments.
* `piSplitPathLaw_map_stoppedExcursion_eq_piPathLaw`: Equality of stopped excursion laws when
  $|I(\alpha)| \le 1$.
* `SplitExcOmega`, `splitExcLaw`, `piSplitExcState`, `piSplitExcDelta`,
  `piSplitPathLaw_map_stoppedExcursion_split`: General PI-Split single-excursion representation
  and distributional bridge.
* `piSplitExcDelta_bounds_of_two_le`, `fst_piSplitExcState_le_of_two_le`: Pathwise duration
  and queue bounds for Case B ($|I(\alpha)| \ge 2$).

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.4, proof of Theorem 3.4.

## Formalization notes

* `main.tex:1071` claims that when at least two idle servers differ from the Last-Idle server,
  the next PI-Split sampling time satisfies $\tau_0^S = 1$. In general, when an arriving batch
  $a(1)$ is split across two or more idle servers, all queues can remain positive at time $1$ so
  that $\tau_0^S > 1$. Here `piSplitExcDelta_bounds_of_two_le` establishes the sharp bound
  $1 \le \tau_0^S \le 1 + a(1)$ and tracks the full excursion through `SplitExcOmega`.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Case A bridge ($|I(\alpha)| \le 1$): equality of stopped excursion laws -/

private def IsValidExcSegSplit {n : ℕ} (α : FullState n)
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : Prop :=
  ∃ l₀ : Fin n, 1 ≤ seg.1 ∧ seg.2 0 = α ∧
    (∀ (m : ℕ) (hm1 : 1 ≤ m) (hmT : m < seg.1 + 1), (seg.2 ⟨m, hmT⟩).2 = l₀) ∧
    (∀ (m : ℕ) (hm1 : 1 ≤ m) (hmT : m < seg.1), seg.2 ⟨m, by omega⟩ ∉ changeSet n) ∧
    seg.2 ⟨seg.1, Nat.lt_succ_self _⟩ ∈ changeSet n

private lemma hittingAfter_mem_of_eq_coe_split' {α β : Type*} {u : ℕ → α → β} {s : Set β}
    {n₀ t : ℕ} {x : α} (hh : hittingAfter u s n₀ x = (t : WithTop ℕ)) : u t x ∈ s := by
  have hne : hittingAfter u s n₀ x ≠ ⊤ := by simp [hh]
  have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
  have hun : (hittingAfter u s n₀ x).untopA = t := by
    rw [WithTop.untopA_eq_untop hne, ← WithTop.coe_inj, WithTop.coe_untop, hh]; rfl
  rwa [hun] at hmem

private lemma fun_heq_apply {α : Type*} {a b : ℕ} {f : Fin a → α} {g : Fin b → α}
    (hab : a = b) (h : f ≍ g) (m : ℕ) (hm : m < b) : f ⟨m, hab ▸ hm⟩ = g ⟨m, hm⟩ := by
  subst hab
  exact congrFun (eq_of_heq h) ⟨m, hm⟩

private lemma ae_isValidInitialLI_liKernel_split' {n : ℕ} (α : FullState n) :
    ∀ᵐ l' ∂(liKernel α), IsValidInitialLI α l' := by
  rw [ae_iff]
  refine measure_mono_null (t := (if idleServers α.1 = ∅ then ({α.2} : Set (Fin n))
      else (idleServers α.1 : Set (Fin n)))ᶜ) (fun l' hl' ↦ ?_) ?_
  · simp only [Set.mem_ofPred_eq, isValidInitialLI_iff] at hl'
    split_ifs at hl' ⊢ <;> simp [hl']
  · rw [liKernel_def]
    split_ifs with h0
    · simp [Measure.dirac_apply']
    · simp [Measure.restrict_apply' (Finset.measurableSet _)]

private lemma ae_service_bounds_slotNoiseMeasure_split' {n smax : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    ∀ᵐ p ∂(slotNoiseMeasure νA νS), ∀ i : Fin n, 1 ≤ p.2 i ∧ p.2 i ≤ smax := by
  rw [slotNoiseMeasure_def]
  exact Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun i ↦
    (measurePreserving_eval νS i).quasiMeasurePreserving.ae (hS_supp i))

private lemma hittingAfter_eq_coe_iff_split' {α β : Type*} {u : ℕ → α → β} {s : Set β}
    {n₀ t : ℕ} {x : α} :
    hittingAfter u s n₀ x = (t : WithTop ℕ) ↔
      n₀ ≤ t ∧ u t x ∈ s ∧ ∀ r, n₀ ≤ r → r < t → u r x ∉ s := by
  refine ⟨fun hh ↦ ⟨?_, hittingAfter_mem_of_eq_coe_split' hh, fun r hr1 hrt ↦
      MeasureTheory.notMem_of_lt_hittingAfter (u := u) (hh ▸ WithTop.coe_lt_coe.mpr hrt) hr1⟩, ?_⟩
  · have h1 := MeasureTheory.le_hittingAfter (u := u) (s := s) (n := n₀) x
    rw [hh] at h1; exact WithTop.coe_le_coe.mp h1
  · rintro ⟨hn₀, hmem, hnot⟩
    have hle := MeasureTheory.hittingAfter_le_of_mem (u := u) hn₀ hmem
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have hne : hittingAfter u s n₀ x ≠ ⊤ := by rw [← hd]; exact WithTop.coe_ne_top
    have hmem_d := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    have hun : (hittingAfter u s n₀ x).untopA = d := by
      rw [WithTop.untopA_eq_untop hne, ← WithTop.coe_inj, WithTop.coe_untop, ← hd]
    rw [hun] at hmem_d
    have hd_ge : n₀ ≤ d := WithTop.coe_le_coe.mp
      (hd ▸ MeasureTheory.le_hittingAfter (u := u) (s := s) (n := n₀) x)
    have hd_eq : d = t := by
      by_contra hne'
      have hd_le : d ≤ t := WithTop.coe_le_coe.mp (hd ▸ hle)
      exact hnot d hd_ge (by omega) hmem_d
    rw [← hd, hd_eq]; rfl

theorem measurableSet_preimage_stoppedExcursion_split {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) :
    MeasurableSet
      ((fun ω : ℕ → FullState n ↦
        (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
          Σ T : ℕ, Fin (T + 1) → FullState n)) ⁻¹' {seg}) := by
  rcases seg with ⟨T, wL⟩
  have hpre : (fun ω : ℕ → FullState n ↦
        (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
          Σ T : ℕ, Fin (T + 1) → FullState n)) ⁻¹' {⟨T, wL⟩} =
      {ω : ℕ → FullState n | WithTop.untopD 0 (tau0 n ω) = T} ∩
        (fun ω (j : Fin (T + 1)) ↦ ω j.1) ⁻¹' {wL} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Sigma.mk.inj_iff]
    refine ⟨fun ⟨hT, hw⟩ ↦ ⟨hT, ?_⟩, fun ⟨hT, hw⟩ ↦ ⟨hT, ?_⟩⟩ <;> (subst hT; simpa using hw)
  have htau : Measurable (fun ω : ℕ → FullState n ↦ WithTop.untopD 0 (tau0 n ω)) :=
    (measurable_of_countable (WithTop.untopD (0 : ℕ))).comp
      ((isStoppingTime_tau0 n).measurable.mono (isStoppingTime_tau0 n).measurableSpace_le le_rfl)
  rw [hpre]
  exact (htau (measurableSet_singleton T)).inter
    ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1) (measurableSet_singleton wL))

theorem measurable_f1_seg_split (n : ℕ) :
    Measurable (fun ω : ℕ → FullState n ↦
      (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
        Σ T : ℕ, Fin (T + 1) → FullState n)) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun seg _ ↦
    measurableSet_preimage_stoppedExcursion_split seg

private lemma preimage_f1_eq_prefix {n : ℕ} {α : FullState n} {T : ℕ}
    {wL : Fin (T + 1) → FullState n} (hL : IsValidExcSegSplit α ⟨T, wL⟩) :
    (fun ω : ℕ → FullState n ↦
        (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
          Σ T : ℕ, Fin (T + 1) → FullState n)) ⁻¹' {⟨T, wL⟩} =
      (fun ω (j : Fin (T + 1)) ↦ ω j.1) ⁻¹' {wL} := by
  obtain ⟨_, hT1, _, _, hnot, hmemT⟩ := hL
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Sigma.mk.inj_iff]
  refine ⟨fun ⟨hT, hw⟩ ↦ by subst hT; simpa using hw, fun h ↦ ?_⟩
  have htau : tau0 n ω = (T : WithTop ℕ) := by
    rw [tau0_def, hittingAfter_eq_coe_iff_split']
    refine ⟨hT1, by rw [congrFun h ⟨T, Nat.lt_succ_self T⟩]; exact hmemT, fun r hr1 hrt ↦ ?_⟩
    rw [congrFun h ⟨r, by omega⟩]; exact hnot r hr1 hrt
  have hT' : WithTop.untopD 0 (tau0 n ω) = T := by rw [htau]; rfl
  refine ⟨hT', ?_⟩
  subst hT'
  simpa using h

/-- Case A bridge: whenever at most one server is idle at $\alpha$, the stopped PI-Split
excursion $(X^S(0), \dots, X^S(\tau_0^S))$ has the exact same distribution as the stopped PI
excursion $(X(0), \dots, X(\tau_0))$. -/
theorem piSplitPathLaw_map_stoppedExcursion_eq_piPathLaw {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    {α : FullState n} (hcard : (idleServers α.1).card ≤ 1) :
    (piSplitPathLaw νA νB νS f hf α).map
        (fun ω : ℕ → FullState n ↦
          (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
            Σ T : ℕ, Fin (T + 1) → FullState n)) =
      (piPathLaw νA νS α).map
        (fun ω : ℕ → FullState n ↦
          (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
            Σ T : ℕ, Fin (T + 1) → FullState n)) := by
  let _ := isMarkovKernel_piSplitFullKernel νA νB νS f hf
  let f1 : (ℕ → FullState n) → Σ T : ℕ, Fin (T + 1) → FullState n :=
    fun ω ↦ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩
  have hf1 : Measurable f1 := measurable_f1_seg_split n
  have h_ae_split : ∀ᵐ ω ∂(piSplitPathLaw νA νB νS f hf α), IsValidExcSegSplit α (f1 ω) := by
    have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (piSplitFullKernel νA νB νS f) α
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α] at h0
    filter_upwards [h0, ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp α]
      with ω hω0 hω
    refine ⟨(ω 1).2, one_le_untopD_tau0_of_isValidPISplitPath hn hf hω, hω0,
      fun m hm1 hmT ↦ ?_, fun m hm1 hmT ↦ lt_tau0_notMem hm1 hmT le_rfl,
      stoppedValue_tau0_mem_changeSet_of_isValidPISplitPath hn hf hω⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    dsimp only [f1] at hmT
    exact (valid_suffix_invariant_split hf hω t fun r hr1 hrt ↦
      lt_tau0_notMem hr1 (by omega) le_rfl).1
  have h_ae_pi : ∀ᵐ ω ∂(piPathLaw νA νS α), IsValidExcSegSplit α (f1 ω) := by
    have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (piFullKernel νA νS) α
    rw [← piPathLaw_def] at h0
    filter_upwards [h0, ae_isValidPIPath_piPathLaw νA νS hS_supp α] with ω hω0 hω
    exact ⟨(ω 1).2, one_le_untopD_tau0_of_isValidPIPath hn hω, hω0,
      fun m hm1 hmT ↦ snd_eq_snd_one_of_le_tau0 hω hm1 (by omega),
      fun m hm1 hmT ↦ lt_tau0_notMem hm1 hmT le_rfl,
      stoppedValue_tau0_mem_changeSet_of_isValidPIPath hn hω⟩
  ext s hs
  rw [Measure.map_apply hf1 hs, Measure.map_apply hf1 hs]
  conv_lhs => rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  conv_rhs => rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  have hdisj : Pairwise fun p q : Σ T : ℕ, Fin (T + 1) → FullState n ↦
      Disjoint (f1 ⁻¹' {p}) (f1 ⁻¹' {q}) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [measure_biUnion (Set.to_countable s) (fun _ _ _ _ hne ↦ hdisj hne)
      (fun p _ ↦ measurableSet_preimage_stoppedExcursion_split p),
    measure_biUnion (Set.to_countable s) (fun _ _ _ _ hne ↦ hdisj hne)
      (fun p _ ↦ measurableSet_preimage_stoppedExcursion_split p)]
  refine tsum_congr fun ⟨⟨T, wL⟩, _⟩ ↦ ?_
  by_cases hL : IsValidExcSegSplit α ⟨T, wL⟩
  · have hpre := preimage_f1_eq_prefix hL
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton wL),
      ← Measure.map_apply (by fun_prop) (measurableSet_singleton wL),
      piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α, piPathLaw_def,
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
        (Measure.dirac α) (piSplitFullKernel νA νB νS f) T wL,
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
        (Measure.dirac α) (piFullKernel νA νS) T wL]
    obtain ⟨_, _, hL0, _, hnot, _⟩ := hL
    dsimp only at hL0 hnot
    refine congrArg (Measure.dirac α {wL 0} * ·) (Finset.prod_congr rfl fun m _ ↦ ?_)
    have hcard_m : (idleServers (wL m.castSucc).1).card ≤ 1 := by
      rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
      · have h0 : m.castSucc = 0 := Fin.ext hm0
        rw [h0, hL0]
        exact hcard
      · exact card_idleServers_le_one_of_notMem_changeSet (hnot m.1 hmpos m.2)
    rw [piSplitFullKernel_eq_piFullKernel_of_card_le_one νA νB νS hf hcard_m]
  · rw [measure_mono_null (t := {ω | ¬ IsValidExcSegSplit α (f1 ω)}) (fun ω hω hv ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        exact hL (hω ▸ hv)) h_ae_split,
      measure_mono_null (t := {ω | ¬ IsValidExcSegSplit α (f1 ω)}) (fun ω hω hv ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        exact hL (hω ▸ hv)) h_ae_pi]

/-! ### General single-excursion representation for PI-Split -/

/-- Sample space $\Omega^S_{\mathrm{exc}}$ for a single PI-Split excursion: first-slot decision
and noises $(l', (a_0, s_0), b_0)$ together with subsequent i.i.d. slot noises
$w \in \Omega_{\mathrm{exc}}$. -/
abbrev SplitExcOmega (n : ℕ) := (Fin n × ((ℕ × (Fin n → ℕ)) × ℝ)) × ExcOmega n

/-- Product probability law of a single PI-Split excursion starting at $\alpha$. -/
noncomputable def splitExcLaw {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (α : FullState n) : Measure (SplitExcOmega n) :=
  ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)).prod (excLaw νA νS)

theorem splitExcLaw_def {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (α : FullState n) :
    splitExcLaw νA νB νS α =
      ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)).prod (excLaw νA νS) := by
  rfl

instance instIsProbabilityMeasure_splitExcLaw {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (α : FullState n)
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)] :
    IsProbabilityMeasure (splitExcLaw νA νB νS α) := by
  rw [splitExcLaw_def]
  infer_instance

/-- Deterministic single-excursion state trajectory under PI-Split: slot $0 \to 1$ uses the
splitting rule `piSplitStep` while subsequent slots $m \ge 1$ follow `piStep` with fixed Last-Idle
server $l'$. -/
def piSplitExcState {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) : ℕ → SplitExcOmega n → FullState n
  | 0, _ => α
  | 1, p => piSplitStep f α.1 p.1.1 p.1.2.1.1 p.1.2.2 p.1.2.1.2
  | m + 2, p => piStep (piSplitExcState f α (m + 1) p).1 p.1.1 (p.2 m).1 (p.2 m).2

@[simp] theorem piSplitExcState_zero {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) (p : SplitExcOmega n) : piSplitExcState f α 0 p = α := by rfl

@[simp] theorem piSplitExcState_one {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) (p : SplitExcOmega n) :
    piSplitExcState f α 1 p = piSplitStep f α.1 p.1.1 p.1.2.1.1 p.1.2.2 p.1.2.1.2 := by rfl

@[simp] theorem piSplitExcState_add_two {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) (m : ℕ) (p : SplitExcOmega n) :
    piSplitExcState f α (m + 2) p =
      piStep (piSplitExcState f α (m + 1) p).1 p.1.1 (p.2 m).1 (p.2 m).2 := by rfl

theorem snd_piSplitExcState_of_pos {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) {m : ℕ} (hm : 1 ≤ m) (p : SplitExcOmega n) :
    (piSplitExcState f α m p).2 = p.1.1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  cases k with
  | zero => simp
  | succ k => simp

theorem fst_piSplitExcState_of_ne {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) (m : ℕ) (p : SplitExcOmega n) {i : Fin n} (hi : i ≠ p.1.1) :
    (piSplitExcState f α (m + 1) p).1 i =
      (piSplitExcState f α 1 p).1 i - ∑ r ∈ Finset.range m, (p.2 r).2 i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [piSplitExcState_add_two, fst_piStep, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi,
      add_zero, ih, Finset.sum_range_succ]
    omega

theorem fst_piSplitExcState_self_le {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) (m : ℕ) (p : SplitExcOmega n) :
    (piSplitExcState f α (m + 1) p).1 p.1.1 ≤
      (piSplitExcState f α 1 p).1 p.1.1 + ∑ r ∈ Finset.range m, (p.2 r).1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [piSplitExcState_add_two, fst_piStep, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      Finset.sum_range_succ]
    omega

/-- Single-excursion duration $\Delta^S(\alpha, p)$ on $\Omega^S_{\mathrm{exc}}$. -/
noncomputable def piSplitExcDelta {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) (p : SplitExcOmega n) : ℕ :=
  WithTop.untopD 0 (hittingAfter (piSplitExcState f α) (changeSet n) 1 p)

theorem piSplitExcDelta_def {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α : FullState n) (p : SplitExcOmega n) :
    piSplitExcDelta f α p =
      WithTop.untopD 0 (hittingAfter (piSplitExcState f α) (changeSet n) 1 p) := by rfl

theorem measurable_piSplitExcState {n : ℕ} {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    (hf : IsValidSplitRule f) (α : FullState n) (m : ℕ) :
    Measurable (piSplitExcState f α m) := by
  induction m with
  | zero =>
    rw [show piSplitExcState f α 0 = fun _ ↦ α from funext (piSplitExcState_zero f α)]
    exact measurable_const
  | succ m ih =>
    cases m with
    | zero =>
      change Measurable
        ((fun q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦
          piSplitStep f α.1 q.1 q.2.1.1 q.2.2 q.2.1.2) ∘ Prod.fst)
      exact (measurable_piSplitStep_split hf α.1).comp measurable_fst
    | succ m =>
      have hcomp : piSplitExcState f α (m + 2) =
          (fun z : FullState n × (Fin n × (ℕ × (Fin n → ℕ))) ↦
            piStep z.1.1 z.2.1 z.2.2.1 z.2.2.2) ∘
          fun p : SplitExcOmega n ↦ (piSplitExcState f α (m + 1) p, (p.1.1, p.2 m)) :=
        funext (piSplitExcState_add_two f α m)
      rw [hcomp]
      exact (measurable_of_countable _).comp
        (ih.prodMk ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_pi_apply m).comp measurable_snd)))

theorem measurable_piSplitExcDelta {n : ℕ} {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    (hf : IsValidSplitRule f) (α : FullState n) :
    Measurable (piSplitExcDelta f α) := by
  have hsing : ∀ t : WithTop ℕ,
      MeasurableSet {p : SplitExcOmega n |
        hittingAfter (piSplitExcState f α) (changeSet n) 1 p = t} := by
    intro t
    cases t with
    | top =>
      have heq : {p : SplitExcOmega n |
          hittingAfter (piSplitExcState f α) (changeSet n) 1 p = ⊤} =
          ⋂ r : ℕ, if 1 ≤ r then piSplitExcState f α r ⁻¹' (changeSet n)ᶜ else Set.univ := by
        ext p
        simp only [Set.mem_ofPred_eq, MeasureTheory.hittingAfter_eq_top_iff, Set.mem_iInter]
        refine forall_congr' fun r ↦ ?_
        split_ifs with hr <;> simp [hr]
      rw [heq]
      refine MeasurableSet.iInter fun r ↦ ?_
      split_ifs
      · exact measurable_piSplitExcState hf α r (measurableSet_changeSet n).compl
      · exact MeasurableSet.univ
    | coe d =>
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · have heq : {p : SplitExcOmega n |
            hittingAfter (piSplitExcState f α) (changeSet n) 1 p =
              WithTop.some (0 : ℕ)} = ∅ := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have h1 := MeasureTheory.le_hittingAfter (u := piSplitExcState f α)
            (s := changeSet n) (n := 1) p
          rw [h] at h1
          exact absurd (WithTop.coe_le_coe.mp h1) (by omega)
        change MeasurableSet {p : SplitExcOmega n |
          hittingAfter (piSplitExcState f α) (changeSet n) 1 p = WithTop.some (0 : ℕ)}
        rw [heq]
        exact MeasurableSet.empty
      · have heq : {p : SplitExcOmega n |
            hittingAfter (piSplitExcState f α) (changeSet n) 1 p = WithTop.some d} =
            (⋂ r ∈ Finset.Ico 1 d, piSplitExcState f α r ⁻¹' (changeSet n)ᶜ) ∩
              (piSplitExcState f α d ⁻¹' changeSet n) := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico,
            Set.mem_preimage, Set.mem_compl_iff]
          change hittingAfter (piSplitExcState f α) (changeSet n) 1 p = (d : WithTop ℕ) ↔ _
          rw [hittingAfter_eq_coe_iff_split']
          exact ⟨fun ⟨_, hd_mem, hnot⟩ ↦ ⟨fun r hr ↦ hnot r hr.1 hr.2, hd_mem⟩,
            fun ⟨hnot, hd_mem⟩ ↦ ⟨by omega, hd_mem, fun r hr1 hrd ↦ hnot r ⟨hr1, hrd⟩⟩⟩
        change MeasurableSet {p : SplitExcOmega n |
          hittingAfter (piSplitExcState f α) (changeSet n) 1 p = WithTop.some d}
        rw [heq]
        exact (Finset.measurableSet_biInter _ fun r _ ↦
          measurable_piSplitExcState hf α r (measurableSet_changeSet n).compl).inter
          (measurable_piSplitExcState hf α d (measurableSet_changeSet n))
  have hmeas_hit : Measurable (hittingAfter (piSplitExcState f α) (changeSet n) 1) := by
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    exact MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦ hsing t
  rw [show piSplitExcDelta f α =
      WithTop.untopD 0 ∘ hittingAfter (piSplitExcState f α) (changeSet n) 1 from
    funext (piSplitExcDelta_def f α)]
  exact (measurable_of_countable _).comp hmeas_hit

theorem measurable_piSplitExcState_piSplitExcDelta {n : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f) (α : FullState n) :
    Measurable (fun p : SplitExcOmega n ↦
      piSplitExcState f α (piSplitExcDelta f α p) p) := by
  intro s _
  have heq : (fun p : SplitExcOmega n ↦
        piSplitExcState f α (piSplitExcDelta f α p) p) ⁻¹' s =
      ⋃ m : ℕ, {p | piSplitExcDelta f α p = m} ∩ {p | piSplitExcState f α m p ∈ s} := by
    ext p
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    (measurable_piSplitExcDelta hf α (measurableSet_singleton m)).inter
      (measurable_piSplitExcState hf α m (Set.to_countable s).measurableSet)

theorem measurableSet_preimage_splitExcSeg {n : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f) (α : FullState n)
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) :
    MeasurableSet
      ((fun p : SplitExcOmega n ↦
        (⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩ :
          Σ T : ℕ, Fin (T + 1) → FullState n)) ⁻¹' {seg}) := by
  rcases seg with ⟨T, wL⟩
  have hpre : (fun p : SplitExcOmega n ↦
        (⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩ :
          Σ T : ℕ, Fin (T + 1) → FullState n)) ⁻¹' {⟨T, wL⟩} =
      {p : SplitExcOmega n | piSplitExcDelta f α p = T} ∩
        ⋂ j : Fin (T + 1), {p : SplitExcOmega n | piSplitExcState f α j.1 p = wL j} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Sigma.mk.inj_iff,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hD, hw⟩ ↦ ⟨hD, fun j ↦ ?_⟩, fun ⟨hD, hw⟩ ↦ ⟨hD, ?_⟩⟩
    · subst hD; exact congrFun (eq_of_heq hw) j
    · subst hD; exact heq_of_eq (funext hw)
  rw [hpre]
  exact (measurable_piSplitExcDelta hf α (measurableSet_singleton T)).inter
    (MeasurableSet.iInter fun j ↦
      measurable_piSplitExcState hf α j.1 (measurableSet_singleton (wL j)))

theorem measurable_f2_seg_split {n : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f) (α : FullState n) :
    Measurable (fun p : SplitExcOmega n ↦
      (⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩ :
        Σ T : ℕ, Fin (T + 1) → FullState n)) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun seg _ ↦
    measurableSet_preimage_splitExcSeg hf α seg

theorem ae_service_pos_splitExcLaw {n smax : ℕ}
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) (α : FullState n) :
    ∀ᵐ p ∂(splitExcLaw νA νB νS α),
      IsValidInitialLI α p.1.1 ∧
      (∀ i : Fin n, 1 ≤ p.1.2.1.2 i ∧ p.1.2.1.2 i ≤ smax) ∧
      (∀ (m : ℕ) (i : Fin n), 1 ≤ (p.2 m).2 i ∧ (p.2 m).2 i ≤ smax) := by
  have h1 : ∀ᵐ p ∂(splitExcLaw νA νB νS α), IsValidInitialLI α p.1.1 := by
    have q1 : MeasurePreserving (fun p : SplitExcOmega n ↦ p.1) (splitExcLaw νA νB νS α)
        ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)) := by
      rw [splitExcLaw_def]
      exact MeasureTheory.measurePreserving_fst
    have q2 : MeasurePreserving (fun q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦ q.1)
        ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)) (liKernel α) :=
      MeasureTheory.measurePreserving_fst
    exact (q2.comp q1).quasiMeasurePreserving.ae (ae_isValidInitialLI_liKernel_split' α)
  have h2 : ∀ᵐ p ∂(splitExcLaw νA νB νS α),
      ∀ i : Fin n, 1 ≤ p.1.2.1.2 i ∧ p.1.2.1.2 i ≤ smax := by
    have q1 : MeasurePreserving (fun p : SplitExcOmega n ↦ p.1) (splitExcLaw νA νB νS α)
        ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)) := by
      rw [splitExcLaw_def]
      exact MeasureTheory.measurePreserving_fst
    have q2 : MeasurePreserving (fun q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦ q.2)
        ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB))
        ((slotNoiseMeasure νA νS).prod νB) :=
      MeasureTheory.measurePreserving_snd
    have q3 : MeasurePreserving (fun r : (ℕ × (Fin n → ℕ)) × ℝ ↦ r.1)
        ((slotNoiseMeasure νA νS).prod νB) (slotNoiseMeasure νA νS) :=
      MeasureTheory.measurePreserving_fst
    exact (q3.comp (q2.comp q1)).quasiMeasurePreserving.ae
      (ae_service_bounds_slotNoiseMeasure_split' νA νS hS_supp)
  have h3 : ∀ᵐ p ∂(splitExcLaw νA νB νS α),
      ∀ (m : ℕ) (i : Fin n), 1 ≤ (p.2 m).2 i ∧ (p.2 m).2 i ≤ smax := by
    rw [ae_all_iff]
    intro m
    have qs : MeasurePreserving (fun p : SplitExcOmega n ↦ p.2) (splitExcLaw νA νB νS α)
        (excLaw νA νS) := by
      rw [splitExcLaw_def]
      exact MeasureTheory.measurePreserving_snd
    have hmp : MeasurePreserving (fun w : ExcOmega n ↦ w m)
        (excLaw νA νS) (slotNoiseMeasure νA νS) :=
      ⟨measurable_pi_apply m, by
        rw [excLaw_def]
        exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ slotNoiseMeasure νA νS) m⟩
    exact (hmp.comp qs).quasiMeasurePreserving.ae
      (ae_service_bounds_slotNoiseMeasure_split' νA νS hS_supp)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  exact ⟨hp1, hp2, hp3⟩

private lemma hittingAfter_piSplitExcState_ne_top {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)) (α : FullState n) {p : SplitExcOmega n}
    (hw : ∀ m i, 1 ≤ (p.2 m).2 i) :
    hittingAfter (piSplitExcState f α) (changeSet n) 1 p ≠ ⊤ ∧
      1 ≤ piSplitExcDelta f α p ∧
      piSplitExcDelta f α p ≤ 1 + minOtherQueue (piSplitExcState f α 1 p).1 p.1.1 := by
  let M := 1 + minOtherQueue (piSplitExcState f α 1 p).1 p.1.1
  have hM1 : 1 ≤ M := by omega
  obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := exists_eq_minOtherQueue hn (piSplitExcState f α 1 p).1 p.1.1
  have hsum : M - 1 ≤ ∑ r ∈ Finset.range (M - 1), (p.2 r).2 i₀ :=
    calc M - 1 = ∑ _ ∈ Finset.range (M - 1), 1 := by simp
      _ ≤ ∑ r ∈ Finset.range (M - 1), (p.2 r).2 i₀ :=
        Finset.sum_le_sum fun r _ ↦ hw r i₀
  have hq0 : (piSplitExcState f α M p).1 i₀ = 0 := by
    have hM_eq : M = (M - 1) + 1 := by omega
    rw [hM_eq, fst_piSplitExcState_of_ne f α (M - 1) p hi₀_ne, hi₀_eq]
    omega
  have hle := MeasureTheory.hittingAfter_le_of_mem (u := piSplitExcState f α)
    (s := changeSet n) (i := M) hM1
    ((mem_changeSet_iff _).mpr ⟨i₀, hq0, by rwa [snd_piSplitExcState_of_pos f α hM1 p]⟩)
  have hge := MeasureTheory.le_hittingAfter (u := piSplitExcState f α) (s := changeSet n)
    (n := 1) p
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  rw [← hd] at hle hge
  exact ⟨by rw [← hd]; exact WithTop.coe_ne_top,
    by rw [piSplitExcDelta_def, ← hd, WithTop.untopD_coe]; exact WithTop.coe_le_coe.mp hge,
    by rw [piSplitExcDelta_def, ← hd, WithTop.untopD_coe]; exact WithTop.coe_le_coe.mp hle⟩

private lemma liKernel_apply_singleton_eq_one_of_notMem_changeSet_split {n : ℕ}
    {β : FullState n} (hβ : β ∉ changeSet n) : liKernel β {β.2} = 1 := by
  rw [liKernel_apply_singleton]
  by_cases hidle : idleServers β.1 = ∅
  · simp [hidle]
  · simp only [hidle, ↓reduceIte]
    have hsub : ∀ i ∈ idleServers β.1, i = β.2 := fun i hi ↦ by
      by_contra hne
      exact hβ ((mem_changeSet_iff _).mpr ⟨i, (mem_idleServers β.1 i).mp hi, hne⟩)
    have heq : idleServers β.1 = {β.2} := by
      ext i
      refine ⟨fun hi ↦ Finset.mem_singleton.mpr (hsub i hi), fun hi ↦ ?_⟩
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hidle
      rw [Finset.mem_singleton.mp hi, ← hsub j hj]
      exact hj
    simp [heq]

/-- General distributional bridge for PI-Split: the stopped excursion $(X^S(0), \dots,
X^S(\tau_0^S))$ under $\mathbb{P}^S_\alpha$ has the same law as the single-excursion process
`piSplitExcState` stopped at `piSplitExcDelta` under `splitExcLaw`. -/
theorem piSplitPathLaw_map_stoppedExcursion_split {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) :
    (piSplitPathLaw νA νB νS f hf α).map
        (fun ω : ℕ → FullState n ↦
          (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
            Σ T : ℕ, Fin (T + 1) → FullState n)) =
      (splitExcLaw νA νB νS α).map
        (fun p : SplitExcOmega n ↦
          (⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩ :
            Σ T : ℕ, Fin (T + 1) → FullState n)) := by
  let _ := isMarkovKernel_piSplitFullKernel νA νB νS f hf
  let f1 : (ℕ → FullState n) → Σ T : ℕ, Fin (T + 1) → FullState n :=
    fun ω ↦ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩
  let f2 : SplitExcOmega n → Σ T : ℕ, Fin (T + 1) → FullState n :=
    fun p ↦ ⟨piSplitExcDelta f α p, fun j ↦ piSplitExcState f α j.1 p⟩
  have hf1 : Measurable f1 := measurable_f1_seg_split n
  have hf2 : Measurable f2 := measurable_f2_seg_split hf α
  have h_ae1 : ∀ᵐ ω ∂(piSplitPathLaw νA νB νS f hf α), IsValidExcSegSplit α (f1 ω) := by
    have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (piSplitFullKernel νA νB νS f) α
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α] at h0
    filter_upwards [h0, ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp α]
      with ω hω0 hω
    refine ⟨(ω 1).2, one_le_untopD_tau0_of_isValidPISplitPath hn hf hω, hω0,
      fun m hm1 hmT ↦ ?_, fun m hm1 hmT ↦ lt_tau0_notMem hm1 hmT le_rfl,
      stoppedValue_tau0_mem_changeSet_of_isValidPISplitPath hn hf hω⟩
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    dsimp only [f1] at hmT
    exact (valid_suffix_invariant_split hf hω t fun r hr1 hrt ↦
      lt_tau0_notMem hr1 (by omega) le_rfl).1
  have h_ae2 : ∀ᵐ p ∂(splitExcLaw νA νB νS α), IsValidExcSegSplit α (f2 p) := by
    filter_upwards [ae_service_pos_splitExcLaw νA νB νS hS_supp α] with p ⟨_, _, hw⟩
    have hpos : ∀ m i, 1 ≤ (p.2 m).2 i := fun m i ↦ (hw m i).1
    have hb := hittingAfter_piSplitExcState_ne_top hn f α hpos
    refine ⟨p.1.1, hb.2.1, rfl, fun m hm1 _ ↦ snd_piSplitExcState_of_pos f α hm1 p,
      fun m hm1 hmD ↦ ?_, ?_⟩
    · refine MeasureTheory.notMem_of_lt_hittingAfter (u := piSplitExcState f α) ?_ hm1
      cases hh : hittingAfter (piSplitExcState f α) (changeSet n) 1 p with
      | top => exact WithTop.coe_lt_top m
      | coe d =>
        dsimp only [f2] at hmD
        rw [piSplitExcDelta_def, hh, WithTop.untopD_coe] at hmD
        exact WithTop.coe_lt_coe.mpr hmD
    · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hb.1
      dsimp only [f2]
      rw [piSplitExcDelta_def, ← hd, WithTop.untopD_coe]
      exact hittingAfter_mem_of_eq_coe_split' hd.symm
  ext s hs
  rw [Measure.map_apply hf1 hs, Measure.map_apply hf2 hs]
  conv_lhs => rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  conv_rhs => rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  have hdisj1 : Pairwise fun p q : Σ T : ℕ, Fin (T + 1) → FullState n ↦
      Disjoint (f1 ⁻¹' {p}) (f1 ⁻¹' {q}) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hdisj2 : Pairwise fun p q : Σ T : ℕ, Fin (T + 1) → FullState n ↦
      Disjoint (f2 ⁻¹' {p}) (f2 ⁻¹' {q}) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [measure_biUnion (Set.to_countable s) (fun _ _ _ _ hne ↦ hdisj1 hne)
      (fun p _ ↦ measurableSet_preimage_stoppedExcursion_split p),
    measure_biUnion (Set.to_countable s) (fun _ _ _ _ hne ↦ hdisj2 hne)
      (fun p _ ↦ measurableSet_preimage_splitExcSeg hf α p)]
  refine tsum_congr fun ⟨⟨T, wL⟩, _⟩ ↦ ?_
  by_cases hL : IsValidExcSegSplit α ⟨T, wL⟩
  · have hpre1 := preimage_f1_eq_prefix hL
    obtain ⟨l₀, hT1, hL0, hsnd, hnot, hmemT⟩ := hL
    dsimp only at hT1 hL0 hsnd hnot hmemT
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
    have hl₀_eq : (wL ⟨1, by omega⟩).2 = l₀ := hsnd 1 le_rfl (by omega)
    let S₀ : Set (Fin n × ((ℕ × (Fin n → ℕ)) × ℝ)) :=
      {q | piSplitStep f α.1 q.1 q.2.1.1 q.2.2 q.2.1.2 = wL ⟨1, by omega⟩}
    let E : ℕ → Set (ℕ × (Fin n → ℕ)) := fun m ↦
      if hm : m < T' then
        {r : ℕ × (Fin n → ℕ) | piStep (wL ⟨m + 1, by omega⟩).1 l₀ r.1 r.2 =
          wL ⟨m + 2, by omega⟩}
      else Set.univ
    have hpre2 : f2 ⁻¹' {⟨T' + 1, wL⟩} =
        S₀ ×ˢ ((Finset.range T' : Set ℕ).pi E) := by
      ext ⟨q, w⟩
      simp only [f2, Set.mem_preimage, Set.mem_singleton_iff, Sigma.mk.inj_iff,
        Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · rintro ⟨hD, hw⟩
        have hget : ∀ m (hm : m < T' + 2), piSplitExcState f α m (q, w) = wL ⟨m, hm⟩ :=
          fun m hm ↦ fun_heq_apply (by omega) hw m hm
        have hqS : q ∈ S₀ := by
          have h1 := hget 1 (by omega)
          rw [piSplitExcState_one] at h1
          exact h1
        have hq_l₀ : q.1 = l₀ := by
          have hs1 : (piSplitExcState f α 1 (q, w)).2 = q.1 :=
            snd_piSplitExcState_of_pos f α le_rfl (q, w)
          rw [hget 1 (by omega), hl₀_eq] at hs1
          exact hs1.symm
        refine ⟨hqS, fun m hmT ↦ ?_⟩
        simp only [E, hmT, ↓reduceDIte, Set.mem_ofPred_eq]
        have hstep := hget (m + 2) (by omega)
        rw [piSplitExcState_add_two, hget (m + 1) (by omega)] at hstep
        simpa [hq_l₀] using hstep
      · rintro ⟨hqS, hwE⟩
        have hqS' : piSplitStep f α.1 q.1 q.2.1.1 q.2.2 q.2.1.2 = wL ⟨1, by omega⟩ := hqS
        have hq_l₀ : q.1 = l₀ := by
          have hs1 := congrArg Prod.snd hqS'
          rw [snd_piSplitStep, hl₀_eq] at hs1
          exact hs1
        have hstep : ∀ m (hm : m < T' + 2), piSplitExcState f α m (q, w) = wL ⟨m, hm⟩ := by
          intro m
          induction m with
          | zero => exact fun _ ↦ hL0.symm
          | succ m ih =>
            intro hm1
            cases m with
            | zero =>
              rw [piSplitExcState_one]
              exact hqS'
            | succ m =>
              have hmT : m < T' := by omega
              have hE := hwE m hmT
              simp only [E, hmT, ↓reduceDIte, Set.mem_ofPred_eq] at hE
              rw [piSplitExcState_add_two, ih (by omega), hq_l₀]
              exact hE
        have heq : hittingAfter (piSplitExcState f α) (changeSet n) 1 (q, w) =
            ((T' + 1 : ℕ) : WithTop ℕ) := by
          rw [hittingAfter_eq_coe_iff_split']
          refine ⟨by omega, by rw [hstep (T' + 1) (by omega)]; exact hmemT, fun r hr1 hrt ↦ ?_⟩
          rw [hstep r (by omega)]
          exact hnot r hr1 hrt
        have hdel : piSplitExcDelta f α (q, w) = T' + 1 := by
          rw [piSplitExcDelta_def, heq]; rfl
        refine ⟨hdel, ?_⟩
        rw [hdel]
        exact heq_of_eq (funext fun j ↦ hstep j.1 j.2)
    rw [hpre1, ← Measure.map_apply (by fun_prop) (measurableSet_singleton wL),
      piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α,
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
        (Measure.dirac α) (piSplitFullKernel νA νB νS f) (T' + 1) wL,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hwL0 : wL 0 = α := hL0
    simp only [hwL0, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, one_mul]
    rw [hpre2, splitExcLaw_def, Measure.prod_prod, excLaw_def,
      Measure.infinitePi_pi (fun _ : ℕ ↦ slotNoiseMeasure νA νS)
        (fun _ _ ↦ (Set.to_countable _).measurableSet)]
    have h0 : piSplitFullKernel νA νB νS f (wL (Fin.castSucc 0)) {wL (Fin.succ 0)} =
        ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)) S₀ := by
      have hw0 : wL (Fin.castSucc 0) = α := hL0
      have hw1 : wL (Fin.succ 0) = wL ⟨1, by omega⟩ := rfl
      rw [hw0, hw1, piSplitFullKernel_apply,
        Measure.map_apply (measurable_piSplitStep_split hf α.1) (measurableSet_singleton _)]
      rfl
    have htail : ∀ m : Fin T',
        piSplitFullKernel νA νB νS f (wL m.succ.castSucc) {wL m.succ.succ} =
          slotNoiseMeasure νA νS (E m.1) := fun m ↦ by
      have hm_c : m.succ.castSucc = ⟨m.1 + 1, by omega⟩ := Fin.ext rfl
      have hm_s : m.succ.succ = ⟨m.1 + 2, by omega⟩ := Fin.ext rfl
      rw [hm_c, hm_s]
      have hm_not : wL ⟨m.1 + 1, by omega⟩ ∉ changeSet n := hnot (m.1 + 1) (by omega) (by omega)
      have hcard_m := card_idleServers_le_one_of_notMem_changeSet hm_not
      rw [piSplitFullKernel_eq_piFullKernel_of_card_le_one νA νB νS hf hcard_m,
        piFullKernel_apply, Measure.map_apply (measurable_of_countable _)
          (measurableSet_singleton _)]
      have hm1 : (wL ⟨m.1 + 1, by omega⟩).2 = l₀ := hsnd (m.1 + 1) (by omega) (by omega)
      have hm2 : (wL ⟨m.1 + 2, by omega⟩).2 = l₀ := hsnd (m.1 + 2) (by omega) (by omega)
      have hpre_m : (fun p : Fin n × (ℕ × (Fin n → ℕ)) ↦
          piStep (wL ⟨m.1 + 1, by omega⟩).1 p.1 p.2.1 p.2.2) ⁻¹' {wL ⟨m.1 + 2, by omega⟩} =
          ({(wL ⟨m.1 + 1, by omega⟩).2} : Set (Fin n)) ×ˢ E m.1 := by
        ext ⟨l', r⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, E, m.2, ↓reduceDIte,
          Set.mem_ofPred_eq]
        constructor
        · intro h
          have hl : l' = (wL ⟨m.1 + 1, by omega⟩).2 := by
            have hs := congrArg Prod.snd h
            rw [snd_piStep, hm2] at hs
            rw [hm1]
            exact hs
          subst hl
          exact ⟨rfl, by rwa [hm1] at h⟩
        · rintro ⟨hl, hr⟩
          subst hl
          rwa [hm1]
      rw [hpre_m, Measure.prod_prod,
        liKernel_apply_singleton_eq_one_of_notMem_changeSet_split hm_not, one_mul]
    rw [Fin.prod_univ_succ, h0, Finset.prod_congr rfl fun m _ ↦ htail m,
      Fin.prod_univ_eq_prod_range (fun k ↦ slotNoiseMeasure νA νS (E k)) T']
  · rw [measure_mono_null (t := {ω | ¬ IsValidExcSegSplit α (f1 ω)}) (fun ω hω hv ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        exact hL (hω ▸ hv)) h_ae1,
      measure_mono_null (t := {p | ¬ IsValidExcSegSplit α (f2 p)}) (fun p hp hv ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
        exact hL (hp ▸ hv)) h_ae2]

/-! ### Pathwise bounds for PI-Split when at least two servers are idle -/

theorem piSplitExcDelta_bounds_of_two_le {n smax : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {α : FullState n} (hcard : 2 ≤ (idleServers α.1).card)
    {p : SplitExcOmega n} (hp_li : IsValidInitialLI α p.1.1)
    (hp_w : ∀ m i, 1 ≤ (p.2 m).2 i ∧ (p.2 m).2 i ≤ smax) :
    1 ≤ piSplitExcDelta f α p ∧ piSplitExcDelta f α p ≤ 1 + p.1.2.1.1 := by
  have hidle_ne : (idleServers α.1).Nonempty := Finset.card_pos.mp (by omega)
  have hidle_nne : idleServers α.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hidle_ne
  have hl'_mem : p.1.1 ∈ idleServers α.1 := by
    simpa [isValidInitialLI_iff, hidle_nne] using hp_li
  obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ :=
    Finset.exists_mem_ne (show 1 < (idleServers α.1).card by omega) p.1.1
  have hi₀_zero : α.1 i₀ = 0 := (mem_idleServers α.1 i₀).mp hi₀_mem
  have hx1_le : (piSplitExcState f α 1 p).1 i₀ ≤ p.1.2.1.1 := by
    rw [piSplitExcState_one, fst_piSplitStep, hi₀_zero, zero_add,
      piSplitArrVec_eq_of_nonempty hf hidle_ne]
    have hsum : ∑ j : Fin n, f α.1 p.1.2.1.1 p.1.2.2 j = p.1.2.1.1 :=
      hf.sum_eq α.1 p.1.2.1.1 p.1.2.2
    have hsingle : f α.1 p.1.2.1.1 p.1.2.2 i₀ ≤ ∑ j : Fin n, f α.1 p.1.2.1.1 p.1.2.2 j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  let M : ℕ := 1 + (piSplitExcState f α 1 p).1 i₀
  have hM1 : 1 ≤ M := by omega
  have hqM : (piSplitExcState f α M p).1 i₀ = 0 := by
    have hM_eq : M = (M - 1) + 1 := by omega
    rw [hM_eq, fst_piSplitExcState_of_ne f α (M - 1) p hi₀_ne]
    have hsum : M - 1 ≤ ∑ r ∈ Finset.range (M - 1), (p.2 r).2 i₀ :=
      calc M - 1 = ∑ _ ∈ Finset.range (M - 1), 1 := by simp
        _ ≤ ∑ r ∈ Finset.range (M - 1), (p.2 r).2 i₀ :=
          Finset.sum_le_sum fun r _ ↦ (hp_w r i₀).1
    omega
  have hle := MeasureTheory.hittingAfter_le_of_mem (u := piSplitExcState f α)
    (s := changeSet n) (i := M) hM1
    ((mem_changeSet_iff _).mpr ⟨i₀, hqM, by rwa [snd_piSplitExcState_of_pos f α hM1 p]⟩)
  have hge := MeasureTheory.le_hittingAfter (u := piSplitExcState f α) (s := changeSet n)
    (n := 1) p
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  rw [← hd] at hle hge
  have hd1 : 1 ≤ d := WithTop.coe_le_coe.mp hge
  have hdM : d ≤ M := WithTop.coe_le_coe.mp hle
  rw [piSplitExcDelta_def, ← hd, WithTop.untopD_coe]
  exact ⟨hd1, hdM.trans (Nat.add_le_add_left hx1_le 1)⟩

theorem fst_piSplitExcState_le_of_two_le {n smax : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {α : FullState n} (hcard : 2 ≤ (idleServers α.1).card)
    {p : SplitExcOmega n} (hp_li : IsValidInitialLI α p.1.1)
    (hp_s0 : ∀ i, 1 ≤ p.1.2.1.2 i ∧ p.1.2.1.2 i ≤ smax)
    (hp_w : ∀ m i, 1 ≤ (p.2 m).2 i ∧ (p.2 m).2 i ≤ smax) :
    let Y := piSplitExcState f α (piSplitExcDelta f α p) p
    (∀ i ∉ idleServers α.1, Y.1 i ≤ α.1 i - 1) ∧
    (∀ i ∈ idleServers α.1, i ≠ p.1.1 → Y.1 i ≤ p.1.2.1.1) ∧
    Y.1 p.1.1 ≤ p.1.2.1.1 + ∑ r ∈ Finset.range p.1.2.1.1, (p.2 r).1 := by
  have hD := piSplitExcDelta_bounds_of_two_le hf hcard hp_li hp_w
  set D := piSplitExcDelta f α p
  obtain ⟨D', hD'⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have hD'_le : D' ≤ p.1.2.1.1 := by omega
  have hidle_ne : (idleServers α.1).Nonempty := Finset.card_pos.mp (by omega)
  have hidle_nne : idleServers α.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hidle_ne
  have hl'_mem : p.1.1 ∈ idleServers α.1 := by
    simpa [isValidInitialLI_iff, hidle_nne] using hp_li
  have hf_le : ∀ i : Fin n, f α.1 p.1.2.1.1 p.1.2.2 i ≤ p.1.2.1.1 := fun i ↦ by
    have hsum := hf.sum_eq α.1 p.1.2.1.1 p.1.2.2
    have hsingle : f α.1 p.1.2.1.1 p.1.2.2 i ≤ ∑ j : Fin n, f α.1 p.1.2.1.1 p.1.2.2 j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hx1_idle : ∀ i ∈ idleServers α.1, (piSplitExcState f α 1 p).1 i ≤ p.1.2.1.1 := fun i hi ↦ by
    have hi0 : α.1 i = 0 := (mem_idleServers α.1 i).mp hi
    rw [piSplitExcState_one, fst_piSplitStep, hi0, zero_add,
      piSplitArrVec_eq_of_nonempty hf hidle_ne]
    have := hf_le i
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi_not
    have hi_ne : i ≠ p.1.1 := fun heq ↦ hi_not (heq ▸ hl'_mem)
    have hpos : 0 < α.1 i := Nat.pos_of_ne_zero (by simpa [mem_idleServers] using hi_not)
    have harr0 : f α.1 p.1.2.1.1 p.1.2.2 i = 0 :=
      hf.zero_of_pos_of_exists_idle α.1 p.1.2.1.1 p.1.2.2 i
        (let ⟨j, hj⟩ := hidle_ne; ⟨j, (mem_idleServers α.1 j).mp hj⟩) hpos
    have hx1 : (piSplitExcState f α 1 p).1 i ≤ α.1 i - 1 := by
      rw [piSplitExcState_one, fst_piSplitStep, piSplitArrVec_eq_of_nonempty hf hidle_ne, harr0,
        add_zero]
      have := (hp_s0 i).1
      omega
    change (piSplitExcState f α D p).1 i ≤ α.1 i - 1
    rw [hD', fst_piSplitExcState_of_ne f α D' p hi_ne]
    omega
  · intro i hi hi_ne
    rw [hD', fst_piSplitExcState_of_ne f α D' p hi_ne]
    have := hx1_idle i hi
    omega
  · rw [hD']
    have h1 := fst_piSplitExcState_self_le f α D' p
    have h2 := hx1_idle p.1.1 hl'_mem
    have h3 : ∑ r ∈ Finset.range D', (p.2 r).1 ≤ ∑ r ∈ Finset.range p.1.2.1.1, (p.2 r).1 :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hD'_le)
    omega

end Papers.arxiv_2103_12140
