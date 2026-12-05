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

public import Papers.arxiv_2103_12140.DriftPI

/-!
# Path Law, Validity, and Sampling-Time Finiteness for PI-Split

Formalization of the PI-Split path law (`piSplitPathLaw`), almost-sure path validity and
communicating-class invariance (`ae_isValidPISplitPath_piSplitPathLaw`,
`ae_mem_reachableSet_piSplitPathLaw`), one-step reduction of PI-Split to PI whenever at most one
server is idle (`piSplitFullKernel_eq_piFullKernel_of_card_le_one`), and finiteness and strict
monotonicity of all sampling times $\tau_k^S$ along valid PI-Split trajectories
(`tau0_ne_top_of_isValidPISplitPath`, `tauSeq_ne_top_of_isValidPISplitPath`,
`untopD_tauSeq_lt_succ_of_isValidPISplitPath`, `sampledChain_mem_changeSet_of_isValidPISplitPath`).

## Main declarations

* `piSplitPathLaw`, `piSplitPathLaw_eq_markovChainLaw`: Path law of the PI-Split Markov chain.
* `IsValidPISplitStep`, `IsValidPISplitPath`, `ae_isValidPISplitPath_piSplitPathLaw`: Sample-path
  validity under bounded service capacities in $[1, s_{\max}]$.
* `piSplitFullKernel_eq_piFullKernel_of_card_le_one`: Equality of one-step kernels when at most
  one server is idle (in particular at every intermediate slot strictly before $\tau_0^S$).
* `tau0_ne_top_of_isValidPISplitPath`, `tauSeq_ne_top_of_isValidPISplitPath`: Finiteness, strict
  monotonicity, and $\Omega$-membership of the PI-Split sampling times and sampled chain.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 2.2 and Section 3.4, proof of Theorem 3.4.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Path law and sample-path validity for PI-Split -/

/-- Path law $\mathbb{P}^S_\alpha$ of the PI-Split Markov chain on $\hat{\mathcal{A}}$ started
at $\alpha$. -/
noncomputable def piSplitPathLaw {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (α : FullState n) : Measure (ℕ → FullState n) :=
  let _ : IsMarkovKernel (piSplitFullKernel νA νB νS f) :=
    isMarkovKernel_piSplitFullKernel νA νB νS f hf
  TauCeti.Probability.markovChainLaw (Measure.dirac α) (piSplitFullKernel νA νB νS f)

theorem piSplitPathLaw_eq_markovChainLaw {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (α : FullState n) :
    let _ : IsMarkovKernel (piSplitFullKernel νA νB νS f) :=
      isMarkovKernel_piSplitFullKernel νA νB νS f hf
    piSplitPathLaw νA νB νS f hf α =
      TauCeti.Probability.markovChainLaw (Measure.dirac α) (piSplitFullKernel νA νB νS f) := by
  dsimp only [piSplitPathLaw]

instance instIsProbabilityMeasure_piSplitPathLaw {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (α : FullState n) :
    IsProbabilityMeasure (piSplitPathLaw νA νB νS f hf α) := by
  let _ := isMarkovKernel_piSplitFullKernel νA νB νS f hf
  rw [piSplitPathLaw_eq_markovChainLaw]
  infer_instance

/-- One-step deterministic validity for PI-Split transitions with service capacities in
$[1, s_{\max}]$. -/
def IsValidPISplitStep {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (smax : ℕ) (α β : FullState n) : Prop :=
  ∃ (l' : Fin n) (a : ℕ) (b : ℝ) (s : Fin n → ℕ),
    IsValidInitialLI α l' ∧ (∀ i, 1 ≤ s i ∧ s i ≤ smax) ∧ β = piSplitStep f α.1 l' a b s

theorem isValidPISplitStep_iff {n smax : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (α β : FullState n) :
    IsValidPISplitStep f smax α β ↔
      ∃ (l' : Fin n) (a : ℕ) (b : ℝ) (s : Fin n → ℕ),
        IsValidInitialLI α l' ∧ (∀ i, 1 ≤ s i ∧ s i ≤ smax) ∧
          β = piSplitStep f α.1 l' a b s := by
  rfl

/-- Pathwise validity asserting that every step $t \to t+1$ is a valid PI-Split transition with
service capacities in $[1, s_{\max}]$. -/
def IsValidPISplitPath {n : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (smax : ℕ) (ω : ℕ → FullState n) : Prop :=
  ∀ t : ℕ, IsValidPISplitStep f smax (ω t) (ω (t + 1))

theorem isValidPISplitPath_iff {n smax : ℕ} (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (ω : ℕ → FullState n) :
    IsValidPISplitPath f smax ω ↔ ∀ t : ℕ, IsValidPISplitStep f smax (ω t) (ω (t + 1)) := by
  rfl

theorem IsValidPISplitPath.shift {n smax : ℕ} {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    {ω : ℕ → FullState n} (hω : IsValidPISplitPath f smax ω) (k : ℕ) :
    IsValidPISplitPath f smax (fun m ↦ ω (k + m)) := by
  rw [isValidPISplitPath_iff] at hω ⊢
  intro m
  simpa [Nat.add_assoc] using hω (k + m)

theorem measurable_piSplitStep_split {n : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f) (q : Fin n → ℕ) :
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
    funext b
    refine Prod.ext (funext fun i ↦ ?_) (by simp [g])
    simp [fst_piSplitStep, piSplitArrVec_apply, g]
  have hm : Measurable (fun b : ℝ ↦ piSplitStep f q l' a b s₀) := by
    rw [hcomp]
    exact (measurable_of_countable g).comp (hf.measurable q a)
  exact hm (Set.to_countable s).measurableSet

private lemma ae_isValidInitialLI_liKernel_split {n : ℕ} (α : FullState n) :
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

private lemma ae_service_bounds_slotNoiseMeasure_split {n smax : ℕ}
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ) [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) :
    ∀ᵐ p ∂(slotNoiseMeasure νA νS), ∀ i : Fin n, 1 ≤ p.2 i ∧ p.2 i ≤ smax := by
  rw [slotNoiseMeasure_def]
  exact Measure.quasiMeasurePreserving_snd.ae
    (ae_all_iff.mpr fun i ↦ (measurePreserving_eval νS i).quasiMeasurePreserving.ae (hS_supp i))

private lemma ae_isValidPISplitStep_piSplitFullKernel {n smax : ℕ}
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) :
    ∀ᵐ β ∂(piSplitFullKernel νA νB νS f α), IsValidPISplitStep f smax α β := by
  rw [piSplitFullKernel_apply, ae_map_iff (measurable_piSplitStep_split hf α.1).aemeasurable
    (Set.to_countable _).measurableSet]
  have hp_li : ∀ᵐ p : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ)
      ∂((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)), IsValidInitialLI α p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_isValidInitialLI_liKernel_split α)
  have hp_noise : ∀ᵐ p : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ)
      ∂((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)),
      ∀ i : Fin n, 1 ≤ p.2.1.2 i ∧ p.2.1.2 i ≤ smax :=
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
      (ae_service_bounds_slotNoiseMeasure_split νA νS hS_supp)
  filter_upwards [hp_li, hp_noise] with p h1 h2
  exact (isValidPISplitStep_iff f α _).mpr ⟨p.1, p.2.1.1, p.2.2, p.2.1.2, h1, h2, rfl⟩

/-- Almost every trajectory under `piSplitPathLaw` obeys valid PI-Split transitions at all
times. -/
theorem ae_isValidPISplitPath_piSplitPathLaw {n smax : ℕ}
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) :
    ∀ᵐ ω ∂(piSplitPathLaw νA νB νS f hf α), IsValidPISplitPath f smax ω := by
  let _ := isMarkovKernel_piSplitFullKernel νA νB νS f hf
  simp_rw [isValidPISplitPath_iff, ae_all_iff]
  intro t
  have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
    (Measure.dirac α) (piSplitFullKernel νA νB νS f) t
  rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α] at hpair
  rw [← ae_map_iff (f := fun ω : ℕ → FullState n ↦ (ω t, ω (t + 1)))
    (p := fun q : FullState n × FullState n ↦ IsValidPISplitStep f smax q.1 q.2)
    ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
    (Set.to_countable _).measurableSet, hpair,
    Measure.ae_compProd_iff (Set.to_countable _).measurableSet]
  exact Filter.Eventually.of_forall fun x ↦
    ae_isValidPISplitStep_piSplitFullKernel νA νB νS hf hS_supp x

/-- If $\alpha \in \mathcal{A}^S$, almost every trajectory under $\mathbb{P}^S_\alpha$ stays in
$\mathcal{A}^S$ at all times. -/
theorem ae_mem_reachableSet_piSplitPathLaw {n : ℕ}
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f)
    {α : FullState n} (hα : α ∈ reachableSet (piSplitFullKernel νA νB νS f)) :
    ∀ᵐ ω ∂(piSplitPathLaw νA νB νS f hf α),
      ∀ t : ℕ, ω t ∈ reachableSet (piSplitFullKernel νA νB νS f) := by
  let _ := isMarkovKernel_piSplitFullKernel νA νB νS f hf
  rw [ae_all_iff]
  intro t
  induction t with
  | zero =>
    have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
      (piSplitFullKernel νA νB νS f) α
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α] at h0
    filter_upwards [h0] with ω hω0
    rwa [hω0]
  | succ t ih =>
    have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
      (Measure.dirac α) (piSplitFullKernel νA νB νS f) t
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α] at hpair
    have hstep : ∀ᵐ ω ∂(piSplitPathLaw νA νB νS f hf α),
        ω t ∈ reachableSet (piSplitFullKernel νA νB νS f) →
          ω (t + 1) ∈ reachableSet (piSplitFullKernel νA νB νS f) := by
      rw [← ae_map_iff (f := fun ω : ℕ → FullState n ↦ (ω t, ω (t + 1)))
        (p := fun q : FullState n × FullState n ↦
          q.1 ∈ reachableSet (piSplitFullKernel νA νB νS f) →
            q.2 ∈ reachableSet (piSplitFullKernel νA νB νS f))
        ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
        (Set.to_countable _).measurableSet, hpair,
        Measure.ae_compProd_iff (Set.to_countable _).measurableSet]
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ reachableSet (piSplitFullKernel νA νB νS f)
      · have hcl : ∀ᵐ y ∂(piSplitFullKernel νA νB νS f x),
            y ∈ reachableSet (piSplitFullKernel νA νB νS f) := by
          rw [ae_iff]
          exact (Kernel.isClosedSet_def _ _).mp
            (reachableSet_isClosedSet (piSplitFullKernel νA νB νS f)) x hx
        filter_upwards [hcl] with y hy _
        exact hy
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hx
    filter_upwards [ih, hstep] with ω ht hst
    exact hst ht

/-! ### Reduction to PI when at most one server is idle -/

theorem card_idleServers_le_one_of_notMem_changeSet {n : ℕ} {β : FullState n}
    (hβ : β ∉ changeSet n) : (idleServers β.1).card ≤ 1 := by
  have hsub : idleServers β.1 ⊆ {β.2} := by
    intro i hi
    rw [Finset.mem_singleton]
    by_contra hne
    exact hβ ((mem_changeSet_iff _).mpr ⟨i, (mem_idleServers β.1 i).mp hi, hne⟩)
  exact (Finset.card_le_card hsub).trans (by simp)

theorem piSplitArrVec_eq_piArrVec_of_card_le_one {n : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {α : FullState n} (hcard : (idleServers α.1).card ≤ 1)
    {l' : Fin n} (hli : IsValidInitialLI α l') (a : ℕ) (b : ℝ) :
    piSplitArrVec f α.1 l' a b = piArrVec l' a := by
  ext i
  by_cases hidle : idleServers α.1 = ∅
  · simp [piSplitArrVec_apply, piArrVec_apply, hidle]
  · have hne : (idleServers α.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hidle
    have hl' : l' ∈ idleServers α.1 := by simpa [isValidInitialLI_iff, hidle] using hli
    have hcard1 : (idleServers α.1).card = 1 :=
      le_antisymm hcard (Finset.card_pos.mpr hne)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
    rw [hx, Finset.mem_singleton] at hl'
    have hidle_eq : idleServers α.1 = {l'} := hx.trans (by rw [hl'])
    by_cases hil : i = l'
    · subst hil
      have hsum : ∑ j : Fin n, piSplitArrVec f α.1 i a b j = a :=
        sum_piSplitArrVec hf α.1 i a b
      have hzero : ∀ j ∈ Finset.univ.erase i, piSplitArrVec f α.1 i a b j = 0 := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [piSplitArrVec_apply, hidle_eq, hji]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Finset.sum_eq_zero hzero, add_zero] at hsum
      simp only [piArrVec_apply, ↓reduceIte]
      exact hsum
    · simp [piSplitArrVec_apply, piArrVec_apply, hidle_eq, hil, Ne.symm hil]

theorem piSplitStep_eq_piStep_of_card_le_one {n : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {α : FullState n} (hcard : (idleServers α.1).card ≤ 1)
    {l' : Fin n} (hli : IsValidInitialLI α l') (a : ℕ) (b : ℝ) (s : Fin n → ℕ) :
    piSplitStep f α.1 l' a b s = piStep α.1 l' a s := by
  have harr := piSplitArrVec_eq_piArrVec_of_card_le_one hf hcard hli a b
  refine Prod.ext (funext fun i ↦ ?_) (by simp)
  simp only [fst_piSplitStep, fst_piStep]
  have hi := congrFun harr i
  simpa [piArrVec_apply] using congrArg (fun x ↦ α.1 i + x - s i) hi

theorem piSplitFullKernel_eq_piFullKernel_of_card_le_one {n : ℕ}
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νB] (hf : IsValidSplitRule f)
    {α : FullState n} (hcard : (idleServers α.1).card ≤ 1) :
    piSplitFullKernel νA νB νS f α = piFullKernel νA νS α := by
  let proj : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) → Fin n × (ℕ × (Fin n → ℕ)) :=
    fun p ↦ (p.1, p.2.1)
  have hproj_mp : MeasurePreserving proj
      ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB))
      ((liKernel α).prod (slotNoiseMeasure νA νS)) := by
    have h1 : MeasurePreserving (fun p : (ℕ × (Fin n → ℕ)) × ℝ ↦ p.1)
        ((slotNoiseMeasure νA νS).prod νB) (slotNoiseMeasure νA νS) :=
      MeasureTheory.measurePreserving_fst
    exact MeasurePreserving.id (liKernel α) |>.prod h1
  have hae_eq :
      (fun p : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦ piSplitStep f α.1 p.1 p.2.1.1 p.2.2 p.2.1.2)
        =ᵐ[(liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)]
      (fun p ↦ piStep α.1 p.1 p.2.1.1 p.2.1.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_isValidInitialLI_liKernel_split α)] with p hp
    exact piSplitStep_eq_piStep_of_card_le_one hf hcard hp p.2.1.1 p.2.2 p.2.1.2
  rw [piSplitFullKernel_apply, piFullKernel_apply, Measure.map_congr hae_eq]
  change ((liKernel α).prod ((slotNoiseMeasure νA νS).prod νB)).map
      ((fun q : Fin n × (ℕ × (Fin n → ℕ)) ↦ piStep α.1 q.1 q.2.1 q.2.2) ∘ proj) = _
  rw [← Measure.map_map (measurable_of_countable _) hproj_mp.measurable, hproj_mp.map_eq]

/-! ### Stopping-time finiteness and sampling-time lemmas for PI-Split -/

private lemma fst_one_eq_of_isValidPISplitStep {n smax : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} {α β : FullState n}
    (hstep : IsValidPISplitStep f smax α β) :
    ∃ (a : ℕ) (b : ℝ) (s : Fin n → ℕ),
      IsValidInitialLI α β.2 ∧ (∀ i, 1 ≤ s i ∧ s i ≤ smax) ∧
        β = piSplitStep f α.1 β.2 a b s := by
  rw [isValidPISplitStep_iff] at hstep
  obtain ⟨l', a, b, s, hli, hs, rfl⟩ := hstep
  have hl : (piSplitStep f α.1 l' a b s).2 = l' := snd_piSplitStep f α.1 l' a b s
  rw [hl]
  exact ⟨a, b, s, hli, hs, rfl⟩

theorem valid_suffix_invariant_split {n smax : ℕ}
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {ω : ℕ → FullState n} (hω : IsValidPISplitPath f smax ω) :
    ∀ t : ℕ, (∀ r, 1 ≤ r → r ≤ t → ω r ∉ changeSet n) →
      (ω (t + 1)).2 = (ω 1).2 ∧
      ∀ i : Fin n, i ≠ (ω 1).2 →
        (ω 1).1 i - smax * t ≤ (ω (t + 1)).1 i ∧ (ω (t + 1)).1 i ≤ (ω 1).1 i - t := by
  rw [isValidPISplitPath_iff] at hω
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨rfl, fun i _ ↦ by simp⟩
  | succ t ih =>
    intro hnot
    obtain ⟨hli_t, hq_t⟩ := ih fun r hr1 hrt ↦ hnot r hr1 (Nat.le_succ_of_le hrt)
    have hnot_t1 : ω (t + 1) ∉ changeSet n := hnot (t + 1) (Nat.le_add_left 1 t) le_rfl
    obtain ⟨a, b, s, hli_step, hs, hstep⟩ := fst_one_eq_of_isValidPISplitStep (hω (t + 1))
    have hcard : (idleServers (ω (t + 1)).1).card ≤ 1 :=
      card_idleServers_le_one_of_notMem_changeSet hnot_t1
    have hstep_pi : ω (t + 2) = piStep (ω (t + 1)).1 (ω (t + 2)).2 a s :=
      hstep.trans (piSplitStep_eq_piStep_of_card_le_one hf hcard hli_step a b s)
    have hli_eq : (ω (t + 2)).2 = (ω 1).2 := by
      rw [isValidInitialLI_iff] at hli_step
      split_ifs at hli_step with hidle
      · exact hli_step.trans hli_t
      · rw [mem_idleServers] at hli_step
        by_contra hne
        exact hnot_t1 ((mem_changeSet_iff _).mpr ⟨_, hli_step, by rwa [hli_t]⟩)
    refine ⟨hli_eq, fun i hi ↦ ?_⟩
    have hi_t2 : i ≠ (ω (t + 2)).2 := by rwa [hli_eq]
    have hqi : (ω (t + 2)).1 i = (ω (t + 1)).1 i - s i := by
      rw [hstep_pi, fst_piStep, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi_t2, add_zero]
    obtain ⟨hlo, hhi⟩ := hq_t i hi
    have := (hs i).1
    have := (hs i).2
    have hmul : smax * (t + 1) = smax * t + smax := by ring
    change (ω 1).1 i - smax * (t + 1) ≤ (ω (t + 2)).1 i ∧ (ω (t + 2)).1 i ≤ (ω 1).1 i - (t + 1)
    rw [hqi, hmul]
    omega

/-- Finiteness $\tau_0(\omega) \neq \top$ along any valid PI-Split path with $n \ge 2$. -/
theorem tau0_ne_top_of_isValidPISplitPath {n smax : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {ω : ℕ → FullState n} (hω : IsValidPISplitPath f smax ω) : tau0 n ω ≠ ⊤ := by
  let l₀ := (ω 1).2
  let t₀ := minOtherQueue (ω 1).1 l₀
  let M := 1 + t₀
  have hM1 : 1 ≤ M := by omega
  have hle : tau0 n ω ≤ (M : WithTop ℕ) := by
    rw [tau0_def]
    by_cases hex : ∃ r, 1 ≤ r ∧ r < M ∧ ω r ∈ changeSet n
    · obtain ⟨r, hr1, hrM, hr_mem⟩ := hex
      exact (MeasureTheory.hittingAfter_le_of_mem (u := fun t (x : ℕ → FullState n) ↦ x t)
        hr1 hr_mem).trans (WithTop.coe_le_coe.mpr (Nat.le_of_lt hrM))
    · push Not at hex
      obtain ⟨hli_eq, hq_bound⟩ :=
        valid_suffix_invariant_split hf hω t₀ fun r hr1 hrt ↦ hex r hr1 (by omega)
      have hMt : t₀ + 1 = M := by omega
      rw [hMt] at hli_eq hq_bound
      obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := exists_eq_minOtherQueue hn (ω 1).1 l₀
      have hle0 : (ω M).1 i₀ ≤ 0 := by
        have := (hq_bound i₀ hi₀_ne).2
        have hqM : (ω 1).1 i₀ = t₀ := hi₀_eq
        omega
      exact MeasureTheory.hittingAfter_le_of_mem (u := fun t (x : ℕ → FullState n) ↦ x t)
        (s := changeSet n) (i := M) hM1
        ((mem_changeSet_iff _).mpr ⟨i₀, Nat.eq_zero_of_le_zero hle0, by rw [hli_eq]; exact hi₀_ne⟩)
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hle

/-- Positivity $1 \le \tau_0(\omega)$ along any valid PI-Split path with $n \ge 2$. -/
theorem one_le_untopD_tau0_of_isValidPISplitPath {n smax : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {ω : ℕ → FullState n} (hω : IsValidPISplitPath f smax ω) :
    1 ≤ WithTop.untopD 0 (tau0 n ω) := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (tau0_ne_top_of_isValidPISplitPath hn hf hω)
  have h1 := MeasureTheory.le_hittingAfter
    (u := fun s (x : ℕ → FullState n) ↦ x s) (s := changeSet n) (n := 1) ω
  rw [← tau0_def, ← ht] at h1
  rw [← ht, WithTop.untopD_coe]
  exact WithTop.coe_le_coe.mp h1

private lemma hittingAfter_mem_of_eq_coe_split {α β : Type*} {u : ℕ → α → β} {s : Set β}
    {n₀ t : ℕ} {x : α} (hh : hittingAfter u s n₀ x = (t : WithTop ℕ)) : u t x ∈ s := by
  have hne : hittingAfter u s n₀ x ≠ ⊤ := by simp [hh]
  have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
  have huntop : (hittingAfter u s n₀ x).untopA = t := by
    rw [WithTop.untopA_eq_untop hne, ← WithTop.coe_inj, WithTop.coe_untop, hh]; rfl
  rwa [huntop] at hmem

private lemma hittingAfter_eq_coe_iff_split {α β : Type*} {u : ℕ → α → β} {s : Set β}
    {n₀ t : ℕ} {x : α} :
    hittingAfter u s n₀ x = (t : WithTop ℕ) ↔
      n₀ ≤ t ∧ u t x ∈ s ∧ ∀ r, n₀ ≤ r → r < t → u r x ∉ s := by
  refine ⟨fun hh ↦ ⟨?_, hittingAfter_mem_of_eq_coe_split hh, fun r hr1 hrt ↦
      MeasureTheory.notMem_of_lt_hittingAfter (u := u) (hh ▸ WithTop.coe_lt_coe.mpr hrt) hr1⟩, ?_⟩
  · have h1 := MeasureTheory.le_hittingAfter (u := u) (s := s) (n := n₀) x
    rw [hh] at h1; exact WithTop.coe_le_coe.mp h1
  · rintro ⟨hn₀, hmem, hnot⟩
    have hle := MeasureTheory.hittingAfter_le_of_mem (u := u) hn₀ hmem
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have hd_ge : n₀ ≤ d := WithTop.coe_le_coe.mp
      (hd ▸ MeasureTheory.le_hittingAfter (u := u) (s := s) (n := n₀) x)
    have hd_eq : d = t := by
      by_contra hne
      have hd_le : d ≤ t := WithTop.coe_le_coe.mp (hd ▸ hle)
      exact hnot d hd_ge (by omega) (hittingAfter_mem_of_eq_coe_split hd.symm)
    rw [← hd, hd_eq]; rfl

/-- At time $\tau_0(\omega)$, a valid PI-Split path lies in $\Omega$. -/
theorem stoppedValue_tau0_mem_changeSet_of_isValidPISplitPath {n smax : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {ω : ℕ → FullState n} (hω : IsValidPISplitPath f smax ω) :
    ω (WithTop.untopD 0 (tau0 n ω)) ∈ changeSet n := by
  cases hτ : tau0 n ω with
  | top => exact absurd hτ (tau0_ne_top_of_isValidPISplitPath hn hf hω)
  | coe t =>
    change ω t ∈ changeSet n
    exact hittingAfter_mem_of_eq_coe_split (by rw [← tau0_def, hτ]; rfl)

private lemma hittingAfter_changeSet_add_split (n t₀ : ℕ) (ω : ℕ → FullState n) :
    hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) (t₀ + 1) ω =
      (t₀ : WithTop ℕ) + tau0 n (fun m ↦ ω (t₀ + m)) := by
  cases hτ : tau0 n (fun m ↦ ω (t₀ + m)) with
  | top =>
    rw [tau0_def, MeasureTheory.hittingAfter_eq_top_iff] at hτ
    rw [WithTop.add_top, MeasureTheory.hittingAfter_eq_top_iff]; intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = t₀ + m := ⟨t - t₀, by omega⟩; exact hτ m (by omega)
  | coe m₀ =>
    rw [tau0_def] at hτ; obtain ⟨hm1, hmem, hnot⟩ := hittingAfter_eq_coe_iff_split.mp hτ
    have heq : hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) (t₀ + 1) ω =
        ((t₀ + m₀ : ℕ) : WithTop ℕ) := by
      rw [hittingAfter_eq_coe_iff_split]; refine ⟨by omega, hmem, fun r hr1 hrt ↦ ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, r = t₀ + m := ⟨r - t₀, by omega⟩; exact hnot m (by omega) (by omega)
    rw [heq]; norm_cast

private lemma tauSeq_succ_eq_add_tau0_split {n smax : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {ω : ℕ → FullState n} (hω : IsValidPISplitPath f smax ω) {k t₀ : ℕ}
    (hτ : tauSeq n k ω = (t₀ : WithTop ℕ)) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ tau0 n (fun m ↦ ω (t₀ + m)) = (m₀ : WithTop ℕ) ∧
      tauSeq n (k + 1) ω = ((t₀ + m₀ : ℕ) : WithTop ℕ) := by
  cases hm : tau0 n (fun m ↦ ω (t₀ + m)) with
  | top => exact absurd hm (tau0_ne_top_of_isValidPISplitPath hn hf (hω.shift t₀))
  | coe m₀ =>
    have hm1 := one_le_untopD_tau0_of_isValidPISplitPath hn hf (hω.shift t₀)
    rw [hm] at hm1
    change 1 ≤ m₀ at hm1
    refine ⟨m₀, hm1, rfl, ?_⟩
    rw [tauSeq_succ_coe hτ, hittingAfter_changeSet_add_split, hm]; norm_cast

/-- Every sampling time $\tau_k(\omega)$ is finite along any valid PI-Split path with $n \ge 2$. -/
theorem tauSeq_ne_top_of_isValidPISplitPath {n smax : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {ω : ℕ → FullState n} (hω : IsValidPISplitPath f smax ω) (k : ℕ) : tauSeq n k ω ≠ ⊤ := by
  induction k with
  | zero => rw [tauSeq_zero]; exact tau0_ne_top_of_isValidPISplitPath hn hf hω
  | succ k ih =>
    cases hτ : tauSeq n k ω with
    | top => exact absurd hτ ih
    | coe t₀ =>
      obtain ⟨_, _, _, h1⟩ := tauSeq_succ_eq_add_tau0_split hn hf hω hτ
      rw [h1]; exact WithTop.coe_ne_top

/-- Strict monotonicity $\tau_k(\omega) < \tau_{k+1}(\omega)$ along any valid PI-Split path
with $n \ge 2$. -/
theorem untopD_tauSeq_lt_succ_of_isValidPISplitPath {n smax : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {ω : ℕ → FullState n} (hω : IsValidPISplitPath f smax ω) (k : ℕ) :
    WithTop.untopD 0 (tauSeq n k ω) < WithTop.untopD 0 (tauSeq n (k + 1) ω) := by
  cases hτ : tauSeq n k ω with
  | top => exact absurd hτ (tauSeq_ne_top_of_isValidPISplitPath hn hf hω k)
  | coe t₀ =>
    obtain ⟨m₀, hm1, _, h1⟩ := tauSeq_succ_eq_add_tau0_split hn hf hω hτ
    rw [h1]
    change t₀ < t₀ + m₀
    omega

/-- Every sampled state $Y_k(\omega) = X(\tau_k(\omega))$ lies in $\Omega$ along a valid
PI-Split path with $n \ge 2$. -/
theorem sampledChain_mem_changeSet_of_isValidPISplitPath {n smax : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (hf : IsValidSplitRule f)
    {ω : ℕ → FullState n} (hω : IsValidPISplitPath f smax ω) (k : ℕ) :
    sampledChain n k ω ∈ changeSet n := by
  cases k with
  | zero =>
    rw [sampledChain_def, tauSeq_zero]
    exact stoppedValue_tau0_mem_changeSet_of_isValidPISplitPath hn hf hω
  | succ k =>
    cases hτ : tauSeq n k ω with
    | top => exact absurd hτ (tauSeq_ne_top_of_isValidPISplitPath hn hf hω k)
    | coe t₀ =>
      obtain ⟨m₀, _, hm, h1⟩ := tauSeq_succ_eq_add_tau0_split hn hf hω hτ
      have hmem := stoppedValue_tau0_mem_changeSet_of_isValidPISplitPath hn hf (hω.shift t₀)
      rw [hm] at hmem
      change ω (t₀ + m₀) ∈ changeSet n at hmem
      rw [sampledChain_def, h1]
      exact hmem

end Papers.arxiv_2103_12140
