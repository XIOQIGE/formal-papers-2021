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

public import Papers.arxiv_2103_12140.Sampling

/-!
# Sample-Path Validity and Excursion Duration Bounds of the PI Chain

Formalization of queue extrema (`maxQueue`, `minOtherQueue`), sample-path validity (`IsValidPIPath`)
under `piPathLaw`, invariance of the communicating set $\mathcal{A}$, the deterministic bound on
$\tau_0$, excursion duration bounds Eq. (69), and finiteness and boundary membership of
all sampling times $\tau_k$ and sampled states $Y_k$.

## Main declarations

* `maxQueue`, `minOtherQueue`: Maximum queue length $Q_M$ and minimum non-Last-Idle queue length
  $Q_{\min}$.
* `IsValidInitialLI`, `IsValidPIStep`, `IsValidPIPath`: Deterministic trajectory validity under
  bounded service capacities in $[1, s_{\max}]$.
* `ae_isValidPIPath_piPathLaw`, `ae_mem_reachableSet_piPathLaw`: Almost-sure validity and
  closed-class persistence under `piPathLaw`.
* `untopD_tau0_le_max_minOtherQueue_of_isValidPIPath`,
  `max_div_smax_one_le_untopD_tau0_of_isValidPIPath`, `tauSeq_ne_top_of_isValidPIPath`,
  `sampledChain_mem_boundarySet_of_isValidPIPath`: Excursion duration bounds and sampling-time
  finiteness.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.3, Eq. (36) and Eq. (69).
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

private lemma hittingAfter_mem_of_eq_coe {α β : Type*} {u : ℕ → α → β} {s : Set β}
    {n₀ t : ℕ} {x : α} (hh : hittingAfter u s n₀ x = (t : WithTop ℕ)) : u t x ∈ s := by
  have hne : hittingAfter u s n₀ x ≠ ⊤ := by simp [hh]
  have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
  have huntop : (hittingAfter u s n₀ x).untopA = t := by
    rw [WithTop.untopA_eq_untop hne, ← WithTop.coe_inj, WithTop.coe_untop, hh]; rfl
  rwa [huntop] at hmem

private lemma hittingAfter_eq_coe_iff {α β : Type*} {u : ℕ → α → β} {s : Set β}
    {n₀ t : ℕ} {x : α} :
    hittingAfter u s n₀ x = (t : WithTop ℕ) ↔
      n₀ ≤ t ∧ u t x ∈ s ∧ ∀ r, n₀ ≤ r → r < t → u r x ∉ s := by
  refine ⟨fun hh ↦ ⟨?_, hittingAfter_mem_of_eq_coe hh, fun r hr1 hrt ↦
      MeasureTheory.notMem_of_lt_hittingAfter (u := u) (hh ▸ WithTop.coe_lt_coe.mpr hrt) hr1⟩, ?_⟩
  · have h1 := MeasureTheory.le_hittingAfter (u := u) (s := s) (n := n₀) x
    rw [hh] at h1; exact WithTop.coe_le_coe.mp h1
  · rintro ⟨hn₀, hmem, hnot⟩
    have hle := MeasureTheory.hittingAfter_le_of_mem (u := u) hn₀ hmem
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have hd_le : d ≤ t := WithTop.coe_le_coe.mp (hd ▸ hle)
    have hd_ge : n₀ ≤ d := WithTop.coe_le_coe.mp
      (hd ▸ MeasureTheory.le_hittingAfter (u := u) (s := s) (n := n₀) x)
    have hd_eq : d = t := by
      by_contra hne; exact hnot d hd_ge (by omega) (hittingAfter_mem_of_eq_coe hd.symm)
    rw [← hd, hd_eq]; rfl

/-! ### Queue extrema and trajectory validity -/

/-- Maximum queue length $Q_M(q) = \max_{i \in [n]} q_i$. -/
def maxQueue {n : ℕ} (q : Fin n → ℕ) : ℕ := Finset.univ.sup q

theorem maxQueue_def {n : ℕ} (q : Fin n → ℕ) : maxQueue q = Finset.univ.sup q := by
  rfl

theorem le_maxQueue {n : ℕ} (q : Fin n → ℕ) (i : Fin n) : q i ≤ maxQueue q := by
  rw [maxQueue_def]; exact Finset.le_sup (Finset.mem_univ i)

theorem maxQueue_le {n : ℕ} {q : Fin n → ℕ} {m : ℕ} (h : ∀ i, q i ≤ m) : maxQueue q ≤ m := by
  rw [maxQueue_def]; exact Finset.sup_le fun i _ ↦ h i

/-- Minimum queue length among servers different from $l$:
$Q_{\min}(q, l) = \min_{i \neq l} q_i$ (defaulting to $0$ when $n \le 1$). -/
def minOtherQueue {n : ℕ} (q : Fin n → ℕ) (l : Fin n) : ℕ :=
  if h : (Finset.univ.erase l).Nonempty then (Finset.univ.erase l).inf' h q else 0

theorem minOtherQueue_def {n : ℕ} (q : Fin n → ℕ) (l : Fin n) :
    minOtherQueue q l =
      if h : (Finset.univ.erase l).Nonempty then (Finset.univ.erase l).inf' h q else 0 := by
  rfl

private lemma erase_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) (l : Fin n) :
    (Finset.univ.erase l).Nonempty := Finset.card_pos.mp <| by
  rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]; omega

theorem minOtherQueue_le {n : ℕ} (q : Fin n → ℕ) {l i : Fin n} (hi : i ≠ l) :
    minOtherQueue q l ≤ q i := by
  have hmem : i ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
  have hne : (Finset.univ.erase l).Nonempty := ⟨i, hmem⟩
  simp only [minOtherQueue_def, hne, ↓reduceDIte]; exact Finset.inf'_le q hmem

theorem le_minOtherQueue {n : ℕ} (hn : 2 ≤ n) {q : Fin n → ℕ} {l : Fin n} {m : ℕ}
    (h : ∀ i, i ≠ l → m ≤ q i) : m ≤ minOtherQueue q l := by
  have hne := erase_nonempty_of_two_le hn l
  simp only [minOtherQueue_def, hne, ↓reduceDIte]
  exact (Finset.le_inf'_iff hne q).mpr fun i hi ↦ h i (Finset.mem_erase.mp hi).1

theorem minOtherQueue_le_maxQueue {n : ℕ} (hn : 2 ≤ n) (q : Fin n → ℕ) (l : Fin n) :
    minOtherQueue q l ≤ maxQueue q := by
  obtain ⟨i, hi⟩ := erase_nonempty_of_two_le hn l
  exact (minOtherQueue_le q (Finset.mem_erase.mp hi).1).trans (le_maxQueue q i)

theorem exists_eq_minOtherQueue {n : ℕ} (hn : 2 ≤ n) (q : Fin n → ℕ) (l : Fin n) :
    ∃ i : Fin n, i ≠ l ∧ q i = minOtherQueue q l := by
  have hne := erase_nonempty_of_two_le hn l
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' hne q
  exact ⟨i, (Finset.mem_erase.mp hi_mem).1, by simp [minOtherQueue_def, hne, hi_eq]⟩

/-- Admissibility of the next Last-Idle server choice $l'$ from state $\alpha$. -/
def IsValidInitialLI {n : ℕ} (α : FullState n) (l' : Fin n) : Prop :=
  if idleServers α.1 = ∅ then l' = α.2 else l' ∈ idleServers α.1

theorem isValidInitialLI_iff {n : ℕ} (α : FullState n) (l' : Fin n) :
    IsValidInitialLI α l' ↔ if idleServers α.1 = ∅ then l' = α.2 else l' ∈ idleServers α.1 := by
  rfl

/-- One-step deterministic validity for PI transitions with service capacities in
$[1, s_{\max}]$. -/
def IsValidPIStep {n : ℕ} (smax : ℕ) (α β : FullState n) : Prop :=
  ∃ (l' : Fin n) (a : ℕ) (s : Fin n → ℕ),
    IsValidInitialLI α l' ∧ (∀ i, 1 ≤ s i ∧ s i ≤ smax) ∧ β = piStep α.1 l' a s

theorem isValidPIStep_iff {n smax : ℕ} (α β : FullState n) :
    IsValidPIStep smax α β ↔
      ∃ (l' : Fin n) (a : ℕ) (s : Fin n → ℕ),
        IsValidInitialLI α l' ∧ (∀ i, 1 ≤ s i ∧ s i ≤ smax) ∧ β = piStep α.1 l' a s := by
  rfl

/-- Pathwise validity asserting that every step $t \to t+1$ is a valid PI transition with
service capacities in $[1, s_{\max}]$. -/
def IsValidPIPath {n : ℕ} (smax : ℕ) (ω : ℕ → FullState n) : Prop :=
  ∀ t : ℕ, IsValidPIStep smax (ω t) (ω (t + 1))

theorem isValidPIPath_iff {n smax : ℕ} (ω : ℕ → FullState n) :
    IsValidPIPath smax ω ↔ ∀ t : ℕ, IsValidPIStep smax (ω t) (ω (t + 1)) := by
  rfl

theorem IsValidPIPath.shift {n smax : ℕ} {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω)
    (k : ℕ) : IsValidPIPath smax (fun m ↦ ω (k + m)) := by
  rw [isValidPIPath_iff] at hω ⊢
  intro m; simpa [Nat.add_assoc] using hω (k + m)

private theorem ae_isValidInitialLI_liKernel {n : ℕ} (α : FullState n) :
    ∀ᵐ l' ∂(liKernel α), IsValidInitialLI α l' := by
  rw [ae_iff]
  refine measure_mono_null (t := (if idleServers α.1 = ∅ then ({α.2} : Set (Fin n))
      else (idleServers α.1 : Set (Fin n)))ᶜ) (fun l' hl' ↦ ?_) ?_
  · simp only [Set.mem_ofPred_eq, isValidInitialLI_iff] at hl'; split_ifs at hl' ⊢ <;> simp [hl']
  · rw [liKernel_def]; split_ifs with h0
    · simp [Measure.dirac_apply']
    · simp [Measure.restrict_apply' (Finset.measurableSet _)]

private theorem ae_service_bounds_slotNoiseMeasure {n smax : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    ∀ᵐ p ∂(slotNoiseMeasure νA νS), ∀ i : Fin n, 1 ≤ p.2 i ∧ p.2 i ≤ smax := by
  rw [slotNoiseMeasure_def]
  exact Measure.quasiMeasurePreserving_snd.ae
    (ae_all_iff.mpr fun i ↦ (measurePreserving_eval νS i).quasiMeasurePreserving.ae (hS_supp i))

private theorem ae_isValidPIStep_piFullKernel {n smax : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) (α : FullState n) :
    ∀ᵐ β ∂(piFullKernel νA νS α), IsValidPIStep smax α β := by
  rw [piFullKernel_apply, ae_map_iff (measurable_of_countable _).aemeasurable
    (Set.to_countable _).measurableSet]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_isValidInitialLI_liKernel α),
    Measure.quasiMeasurePreserving_snd.ae (ae_service_bounds_slotNoiseMeasure νA νS hS_supp)]
    with p hp_li hp_noise
  exact (isValidPIStep_iff _ _).mpr ⟨p.1, p.2.1, p.2.2, hp_li, hp_noise, rfl⟩

/-- Almost every trajectory under `piPathLaw νA νS α` obeys valid PI transitions at all times. -/
theorem ae_isValidPIPath_piPathLaw {n smax : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) (α : FullState n) :
    ∀ᵐ ω ∂(piPathLaw νA νS α), IsValidPIPath smax ω := by
  simp_rw [isValidPIPath_iff]
  rw [ae_all_iff]; intro t
  have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
    (Measure.dirac α) (piFullKernel νA νS) t
  rw [← piPathLaw_def] at hpair
  rw [← ae_map_iff (f := fun ω : ℕ → FullState n ↦ (ω t, ω (t + 1)))
    (p := fun q : FullState n × FullState n ↦ IsValidPIStep smax q.1 q.2)
    ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
    (Set.to_countable _).measurableSet, hpair,
    Measure.ae_compProd_iff (Set.to_countable _).measurableSet]
  exact Filter.Eventually.of_forall fun x ↦ ae_isValidPIStep_piFullKernel νA νS hS_supp x

/-- If $\alpha \in \mathcal{A}$, almost every trajectory under $\mathbb{P}_\alpha$ remains in
$\mathcal{A}$ at all times. -/
theorem ae_mem_reachableSet_piPathLaw {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    {α : FullState n} (hα : α ∈ reachableSet (piFullKernel νA νS)) :
    ∀ᵐ ω ∂(piPathLaw νA νS α), ∀ t : ℕ, ω t ∈ reachableSet (piFullKernel νA νS) := by
  rw [ae_all_iff]; intro t; induction t with
  | zero =>
    have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (piFullKernel νA νS) α
    rw [← piPathLaw_def] at h0; filter_upwards [h0] with ω hω0; rwa [hω0]
  | succ t ih =>
    have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
      (Measure.dirac α) (piFullKernel νA νS) t
    rw [← piPathLaw_def] at hpair
    have hstep : ∀ᵐ ω ∂(piPathLaw νA νS α),
        ω t ∈ reachableSet (piFullKernel νA νS) →
          ω (t + 1) ∈ reachableSet (piFullKernel νA νS) := by
      rw [← ae_map_iff (f := fun ω : ℕ → FullState n ↦ (ω t, ω (t + 1)))
        (p := fun q : FullState n × FullState n ↦
          q.1 ∈ reachableSet (piFullKernel νA νS) → q.2 ∈ reachableSet (piFullKernel νA νS))
        ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
        (Set.to_countable _).measurableSet, hpair,
        Measure.ae_compProd_iff (Set.to_countable _).measurableSet]
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ reachableSet (piFullKernel νA νS)
      · have hcl : ∀ᵐ y ∂(piFullKernel νA νS x), y ∈ reachableSet (piFullKernel νA νS) := by
          rw [ae_iff]; exact (Kernel.isClosedSet_def _ _).mp
            (reachableSet_isClosedSet (piFullKernel νA νS)) x hx
        filter_upwards [hcl] with y hy _; exact hy
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hx
    filter_upwards [ih, hstep] with ω ht hst; exact hst ht

private lemma fst_one_eq_of_isValidPIStep {n smax : ℕ} {α β : FullState n}
    (hstep : IsValidPIStep smax α β) :
    ∃ (a : ℕ) (s : Fin n → ℕ),
      IsValidInitialLI α β.2 ∧ (∀ i, 1 ≤ s i ∧ s i ≤ smax) ∧ β = piStep α.1 β.2 a s := by
  rw [isValidPIStep_iff] at hstep
  obtain ⟨l', a, s, hli, hs, rfl⟩ := hstep; simp only [snd_piStep]; exact ⟨a, s, hli, hs, rfl⟩

private lemma valid_prefix_invariant {n smax : ℕ} {ω : ℕ → FullState n}
    (hω : IsValidPIPath smax ω) :
    ∀ t : ℕ, (∀ r, 1 ≤ r → r ≤ t → ω r ∉ changeSet n) →
      (ω (t + 1)).2 = (ω 1).2 ∧
      ∀ i : Fin n, i ≠ (ω 1).2 →
        (ω 0).1 i - smax * (t + 1) ≤ (ω (t + 1)).1 i ∧
        (ω (t + 1)).1 i ≤ (ω 0).1 i - (t + 1) := by
  rw [isValidPIPath_iff] at hω
  intro t; induction t with
  | zero =>
    intro _; obtain ⟨a, s, _, hs, hstep⟩ := fst_one_eq_of_isValidPIStep (hω 0)
    refine ⟨rfl, fun i hi ↦ ?_⟩
    have hqi : (ω 1).1 i = (ω 0).1 i - s i := by
      rw [hstep, fst_piStep, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi, add_zero]
    have := (hs i).1; have := (hs i).2
    change (ω 0).1 i - smax * 1 ≤ (ω 1).1 i ∧ (ω 1).1 i ≤ (ω 0).1 i - 1; rw [hqi]; omega
  | succ t ih =>
    intro hnot
    obtain ⟨hli_t, hq_t⟩ := ih fun r hr1 hrt ↦ hnot r hr1 (Nat.le_succ_of_le hrt)
    have hnot_t1 : ω (t + 1) ∉ changeSet n := hnot (t + 1) (Nat.le_add_left 1 t) le_rfl
    obtain ⟨a, s, hli_step, hs, hstep⟩ := fst_one_eq_of_isValidPIStep (hω (t + 1))
    have hli_eq : (ω (t + 2)).2 = (ω 1).2 := by
      rw [isValidInitialLI_iff] at hli_step
      split_ifs at hli_step with hidle
      · exact hli_step.trans hli_t
      · rw [mem_idleServers] at hli_step
        by_contra hne; exact hnot_t1 ((mem_changeSet_iff _).mpr ⟨_, hli_step, by rwa [hli_t]⟩)
    refine ⟨hli_eq, fun i hi ↦ ?_⟩
    have hi_t2 : i ≠ (ω (t + 2)).2 := by rwa [hli_eq]
    have hqi : (ω (t + 2)).1 i = (ω (t + 1)).1 i - s i := by
      rw [hstep, fst_piStep, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi_t2, add_zero]
    obtain ⟨hlo, hhi⟩ := hq_t i hi; have := (hs i).1; have := (hs i).2
    have hmul : smax * (t + 2) = smax * (t + 1) + smax := by ring
    change (ω 0).1 i - smax * (t + 2) ≤ (ω (t + 2)).1 i ∧ (ω (t + 2)).1 i ≤ (ω 0).1 i - (t + 2)
    rw [hqi, hmul]; omega

/-- Upper bound Eq. (36): along any valid PI path with $n \ge 2$, $\tau_0$ is
finite and bounded by $\max(Q_{\min}(Q(0), LI(1)), 1)$. -/
theorem untopD_tau0_le_max_minOtherQueue_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) :
    tau0 n ω ≠ ⊤ ∧
      WithTop.untopD 0 (tau0 n ω) ≤ max (minOtherQueue (ω 0).1 (ω 1).2) 1 := by
  let l₀ := (ω 1).2; let M := max (minOtherQueue (ω 0).1 l₀) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hle : tau0 n ω ≤ (M : WithTop ℕ) := by
    rw [tau0_def]
    by_cases hex : ∃ r, 1 ≤ r ∧ r < M ∧ ω r ∈ changeSet n
    · obtain ⟨r, hr1, hrM, hr_mem⟩ := hex
      exact (MeasureTheory.hittingAfter_le_of_mem (u := fun t (x : ℕ → FullState n) ↦ x t)
        hr1 hr_mem).trans (WithTop.coe_le_coe.mpr (Nat.le_of_lt hrM))
    · push Not at hex; obtain ⟨t₀, ht₀⟩ : ∃ t₀, M = t₀ + 1 := ⟨M - 1, by omega⟩
      obtain ⟨hli_eq, hq_bound⟩ :=
        valid_prefix_invariant hω t₀ fun r hr1 hrt ↦ hex r hr1 (by omega)
      rw [← ht₀] at hli_eq hq_bound
      obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := exists_eq_minOtherQueue hn (ω 0).1 l₀
      have hle0 : (ω M).1 i₀ ≤ 0 := by
        have := (hq_bound i₀ hi₀_ne).2
        have hqM : (ω 0).1 i₀ ≤ M := by rw [hi₀_eq]; exact le_max_left _ _
        omega
      exact MeasureTheory.hittingAfter_le_of_mem (u := fun t (x : ℕ → FullState n) ↦ x t)
        (s := changeSet n) (i := M) hM1
        ((mem_changeSet_iff _).mpr ⟨i₀, Nat.eq_zero_of_le_zero hle0, by rw [hli_eq]; exact hi₀_ne⟩)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  rw [← ht] at hle ⊢; exact ⟨WithTop.coe_ne_top, WithTop.coe_le_coe.mp hle⟩

/-- Finiteness $\tau_0(\omega) \neq \top$ along any valid PI path with $n \ge 2$. -/
theorem tau0_ne_top_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) : tau0 n ω ≠ ⊤ :=
  (untopD_tau0_le_max_minOtherQueue_of_isValidPIPath hn hω).1

/-- Positivity $1 \le \tau_0(\omega)$ along any valid PI path with $n \ge 2$. -/
theorem one_le_untopD_tau0_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) : 1 ≤ WithTop.untopD 0 (tau0 n ω) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (tau0_ne_top_of_isValidPIPath hn hω)
  have h1 := MeasureTheory.le_hittingAfter
    (u := fun s (x : ℕ → FullState n) ↦ x s) (s := changeSet n) (n := 1) ω
  rw [← tau0_def, ← ht] at h1; rw [← ht, WithTop.untopD_coe]; exact WithTop.coe_le_coe.mp h1

/-- Upper bound $\tau_0(\omega) \le \max(Q_M(0), 1)$ along any valid PI path with $n \ge 2$. -/
theorem untopD_tau0_le_max_maxQueue_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) :
    WithTop.untopD 0 (tau0 n ω) ≤ max (maxQueue (ω 0).1) 1 :=
  (untopD_tau0_le_max_minOtherQueue_of_isValidPIPath hn hω).2.trans
    (max_le_max (minOtherQueue_le_maxQueue hn (ω 0).1 (ω 1).2) le_rfl)

/-- Upper bound $\tau_0(\omega) \le Q_M(0)$ when $Q_M(0) > 0$. -/
theorem untopD_tau0_le_maxQueue_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) (hq : 0 < maxQueue (ω 0).1) :
    WithTop.untopD 0 (tau0 n ω) ≤ maxQueue (ω 0).1 :=
  (untopD_tau0_le_max_maxQueue_of_isValidPIPath hn hω).trans (max_le le_rfl hq)

/-- At time $\tau_0(\omega)$, the chain lies in the change event $\Omega$. -/
theorem stoppedValue_tau0_mem_changeSet_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) :
    ω (WithTop.untopD 0 (tau0 n ω)) ∈ changeSet n := by
  cases hτ : tau0 n ω with
  | top => exact absurd hτ (tau0_ne_top_of_isValidPIPath hn hω)
  | coe t =>
    change ω t ∈ changeSet n
    exact hittingAfter_mem_of_eq_coe (by rw [← tau0_def, hτ]; rfl)

/-- For $1 \le r < t \le \tau_0(\omega)$, the chain is not in $\Omega$ at time $r$. -/
theorem lt_tau0_notMem {n : ℕ} {ω : ℕ → FullState n} {r t : ℕ}
    (hr1 : 1 ≤ r) (hrt : r < t) (ht_le : t ≤ WithTop.untopD 0 (tau0 n ω)) :
    ω r ∉ changeSet n := by
  refine MeasureTheory.notMem_of_lt_hittingAfter (u := fun s (x : ℕ → FullState n) ↦ x s) ?_ hr1
  rw [← tau0_def]
  cases hτ : tau0 n ω with
  | top => exact WithTop.coe_lt_top r
  | coe T =>
    rw [hτ, WithTop.untopD_coe] at ht_le
    exact WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hrt ht_le)

/-- During $[1, \tau_0(\omega)]$, the Last-Idle server remains constant and equal to $LI(1)$. -/
theorem snd_eq_snd_one_of_le_tau0 {n smax : ℕ} {ω : ℕ → FullState n}
    (hω : IsValidPIPath smax ω) {t : ℕ} (ht1 : 1 ≤ t)
    (ht_le : t ≤ WithTop.untopD 0 (tau0 n ω)) : (ω t).2 = (ω 1).2 := by
  obtain ⟨t₀, rfl⟩ : ∃ t₀, t = t₀ + 1 := ⟨t - 1, by omega⟩
  exact (valid_prefix_invariant hω t₀ fun r hr1 hrt ↦ lt_tau0_notMem hr1 (by omega) ht_le).1

/-- During $[1, \tau_0(\omega)]$, every queue $i \neq LI(1)$ decreases by at least $1$ and at
most $s_{\max}$ per slot. -/
theorem fst_bounds_of_le_tau0 {n smax : ℕ} {ω : ℕ → FullState n}
    (hω : IsValidPIPath smax ω) {t : ℕ} (ht1 : 1 ≤ t)
    (ht_le : t ≤ WithTop.untopD 0 (tau0 n ω)) {i : Fin n} (hi : i ≠ (ω 1).2) :
    (ω 0).1 i - smax * t ≤ (ω t).1 i ∧ (ω t).1 i ≤ (ω 0).1 i - t := by
  obtain ⟨t₀, rfl⟩ : ∃ t₀, t = t₀ + 1 := ⟨t - 1, by omega⟩
  exact (valid_prefix_invariant hω t₀ fun r hr1 hrt ↦ lt_tau0_notMem hr1 (by omega) ht_le).2 i hi

/-- Natural-number form of the excursion lower bound:
$Q_{\min}(Q(0), LI(1)) \le s_{\max} \tau_0$. -/
theorem minOtherQueue_le_smax_mul_untopD_tau0 {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) :
    minOtherQueue (ω 0).1 (ω 1).2 ≤ smax * WithTop.untopD 0 (tau0 n ω) := by
  let T := WithTop.untopD 0 (tau0 n ω)
  have hT1 : 1 ≤ T := one_le_untopD_tau0_of_isValidPIPath hn hω
  obtain ⟨j, hj0, hj_ne⟩ := (mem_changeSet_iff _).mp
    (stoppedValue_tau0_mem_changeSet_of_isValidPIPath hn hω)
  have hliT : (ω T).2 = (ω 1).2 := snd_eq_snd_one_of_le_tau0 hω hT1 le_rfl
  have hlo := (fst_bounds_of_le_tau0 hω hT1 le_rfl (by rwa [← hliT])).1
  rw [hj0] at hlo
  have hmin := minOtherQueue_le (ω 0).1 (by rwa [← hliT] : j ≠ (ω 1).2)
  change minOtherQueue (ω 0).1 (ω 1).2 ≤ smax * T; omega

/-- Lower excursion duration bound Eq. (69):
$\max(Q_{\min}(Q(0), LI(1)) / s_{\max}, 1) \le \tau_0$. -/
theorem max_div_smax_one_le_untopD_tau0_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    (hsmax : 1 ≤ smax) {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) :
    max ((minOtherQueue (ω 0).1 (ω 1).2 : ℝ) / (smax : ℝ)) 1 ≤
      ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) := by
  refine max_le ?_ (by exact_mod_cast one_le_untopD_tau0_of_isValidPIPath hn hω)
  have hsmax_pos : (0 : ℝ) < (smax : ℝ) := by exact_mod_cast (by omega : 0 < smax)
  rw [div_le_iff₀ hsmax_pos, mul_comm]
  exact_mod_cast minOtherQueue_le_smax_mul_untopD_tau0 hn hω

/-- Upper excursion duration bound Eq. (69):
$\tau_0 \le \max(Q_{\min}(Q(0), LI(1)), 1)$. -/
theorem untopD_tau0_le_max_minOtherQueue_one_real_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) :
    ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) ≤
      max (minOtherQueue (ω 0).1 (ω 1).2 : ℝ) 1 := by
  have hreal : ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) ≤
      ((max (minOtherQueue (ω 0).1 (ω 1).2) 1 : ℕ) : ℝ) := by
    exact_mod_cast (untopD_tau0_le_max_minOtherQueue_of_isValidPIPath hn hω).2
  simpa [Nat.cast_max] using hreal

private lemma hittingAfter_changeSet_add (n t₀ : ℕ) (ω : ℕ → FullState n) :
    hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) (t₀ + 1) ω =
      (t₀ : WithTop ℕ) + tau0 n (fun m ↦ ω (t₀ + m)) := by
  cases hτ : tau0 n (fun m ↦ ω (t₀ + m)) with
  | top =>
    rw [tau0_def, MeasureTheory.hittingAfter_eq_top_iff] at hτ
    rw [WithTop.add_top, MeasureTheory.hittingAfter_eq_top_iff]; intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = t₀ + m := ⟨t - t₀, by omega⟩; exact hτ m (by omega)
  | coe m₀ =>
    rw [tau0_def] at hτ; obtain ⟨hm1, hmem, hnot⟩ := hittingAfter_eq_coe_iff.mp hτ
    have heq : hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) (t₀ + 1) ω =
        ((t₀ + m₀ : ℕ) : WithTop ℕ) := by
      rw [hittingAfter_eq_coe_iff]; refine ⟨by omega, hmem, fun r hr1 hrt ↦ ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, r = t₀ + m := ⟨r - t₀, by omega⟩; exact hnot m (by omega) (by omega)
    rw [heq]; norm_cast

private lemma tauSeq_succ_eq_add_tau0 {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) {k t₀ : ℕ}
    (hτ : tauSeq n k ω = (t₀ : WithTop ℕ)) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ tau0 n (fun m ↦ ω (t₀ + m)) = (m₀ : WithTop ℕ) ∧
      tauSeq n (k + 1) ω = ((t₀ + m₀ : ℕ) : WithTop ℕ) := by
  cases hm : tau0 n (fun m ↦ ω (t₀ + m)) with
  | top => exact absurd hm (tau0_ne_top_of_isValidPIPath hn (hω.shift t₀))
  | coe m₀ =>
    have hm1 := one_le_untopD_tau0_of_isValidPIPath hn (hω.shift t₀)
    rw [hm] at hm1
    change 1 ≤ m₀ at hm1
    refine ⟨m₀, hm1, rfl, ?_⟩
    rw [tauSeq_succ_coe hτ, hittingAfter_changeSet_add, hm]; norm_cast

/-- Every sampling time $\tau_k(\omega)$ is finite along any valid PI path with $n \ge 2$. -/
theorem tauSeq_ne_top_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) (k : ℕ) : tauSeq n k ω ≠ ⊤ := by
  induction k with
  | zero => rw [tauSeq_zero]; exact tau0_ne_top_of_isValidPIPath hn hω
  | succ k ih =>
    cases hτ : tauSeq n k ω with
    | top => exact absurd hτ ih
    | coe t₀ =>
      obtain ⟨_, _, _, h1⟩ := tauSeq_succ_eq_add_tau0 hn hω hτ
      rw [h1]; exact WithTop.coe_ne_top

/-- Strict monotonicity $\tau_k(\omega) < \tau_{k+1}(\omega)$ along any valid PI path with
$n \ge 2$. -/
theorem untopD_tauSeq_lt_succ_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) (k : ℕ) :
    WithTop.untopD 0 (tauSeq n k ω) < WithTop.untopD 0 (tauSeq n (k + 1) ω) := by
  cases hτ : tauSeq n k ω with
  | top => exact absurd hτ (tauSeq_ne_top_of_isValidPIPath hn hω k)
  | coe t₀ =>
    obtain ⟨m₀, hm1, _, h1⟩ := tauSeq_succ_eq_add_tau0 hn hω hτ
    rw [h1]
    change t₀ < t₀ + m₀
    omega

/-- Every sampled state $Y_k(\omega) = X(\tau_k(\omega))$ lies in $\Omega$ along a valid PI
path with $n \ge 2$. -/
theorem sampledChain_mem_changeSet_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω) (k : ℕ) :
    sampledChain n k ω ∈ changeSet n := by
  cases k with
  | zero =>
    rw [sampledChain_def, tauSeq_zero]
    exact stoppedValue_tau0_mem_changeSet_of_isValidPIPath hn hω
  | succ k =>
    cases hτ : tauSeq n k ω with
    | top => exact absurd hτ (tauSeq_ne_top_of_isValidPIPath hn hω k)
    | coe t₀ =>
      obtain ⟨m₀, _, hm, h1⟩ := tauSeq_succ_eq_add_tau0 hn hω hτ
      have hmem := stoppedValue_tau0_mem_changeSet_of_isValidPIPath hn (hω.shift t₀)
      rw [hm] at hmem
      change ω (t₀ + m₀) ∈ changeSet n at hmem
      rw [sampledChain_def, h1]
      exact hmem

/-- Every sampled state $Y_k(\omega)$ lies in the boundary state space $\mathcal{A}^*$ when
$\omega$ stays in $\mathcal{A}$. -/
theorem sampledChain_mem_boundarySet_of_isValidPIPath {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    {ω : ℕ → FullState n} (hω : IsValidPIPath smax ω)
    (hreach : ∀ t : ℕ, ω t ∈ reachableSet (piFullKernel νA νS)) (k : ℕ) :
    sampledChain n k ω ∈ boundarySet νA νS :=
  (mem_boundarySet_iff _ _ _).mpr
    ⟨by rw [sampledChain_def]; exact hreach _, sampledChain_mem_changeSet_of_isValidPIPath hn hω k⟩

end Papers.arxiv_2103_12140
