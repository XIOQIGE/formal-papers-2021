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

public import Papers.arxiv_2103_12140.LyapunovParams

/-!
# Counterexamples to Source-Paper Discrepancies

Genuine-carrier counterexamples witnessing five mathematical discrepancies in
`main.tex` (`arXiv:2103.12140v1`), proved under standard Lean axioms.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Witness measures and splitting rules -/
/-- Equal-weight two-point probability measure $\frac{1}{2}\delta_a + \frac{1}{2}\delta_b$. -/
noncomputable def halfDirac (a b : ℕ) : Measure ℕ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b
theorem halfDirac_def (a b : ℕ) : halfDirac a b =
    (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b := by rfl
local instance instProbHalfDirac (a b : ℕ) : IsProbabilityMeasure (halfDirac a b) :=
  ⟨by rw [halfDirac_def]; simp [ENNReal.inv_two_add_inv_two]⟩
/-- Service measures for the RRW counterexample ($\delta_1$ on $0$, $\delta_{2000}$ on $1$). -/
noncomputable def rrwCounterServiceMeasure : Fin 2 → Measure ℕ :=
  fun i ↦ if i = 0 then Measure.dirac 1 else Measure.dirac 2000
theorem rrwCounterServiceMeasure_def (i : Fin 2) : rrwCounterServiceMeasure i =
    if i = 0 then Measure.dirac 1 else Measure.dirac 2000 := by rfl
local instance instProbRRW (i : Fin 2) : IsProbabilityMeasure (rrwCounterServiceMeasure i) := by
  rw [rrwCounterServiceMeasure_def]; split_ifs <;> infer_instance
/-- Arrival measure $\frac{1}{2}\delta_0 + \frac{1}{4}\delta_6 + \frac{1}{4}\delta_{404}$. -/
noncomputable def splitTauArrMeasure : Measure ℕ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
  (4⁻¹ : ℝ≥0∞) • Measure.dirac 6 + (4⁻¹ : ℝ≥0∞) • Measure.dirac 404
theorem splitTauArrMeasure_def : splitTauArrMeasure = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac 6 + (4⁻¹ : ℝ≥0∞) • Measure.dirac 404 := by rfl
local instance instProbSplitTauArr : IsProbabilityMeasure splitTauArrMeasure := ⟨by
  rw [splitTauArrMeasure_def, ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
  simp [ENNReal.toReal_add]; norm_num⟩

/-- Two-server equal-split rule when both servers are idle, else `firstIdleSplitRule`. -/
def equalSplitRule2 (q : Fin 2 → ℕ) (a : ℕ) (b : ℝ) : Fin 2 → ℕ :=
  if q 0 = 0 ∧ q 1 = 0 then fun i ↦ if i = 0 then a / 2 else a - a / 2
  else firstIdleSplitRule q a b
theorem equalSplitRule2_def (q : Fin 2 → ℕ) (a : ℕ) (b : ℝ) : equalSplitRule2 q a b =
    if q 0 = 0 ∧ q 1 = 0 then fun i ↦ if i = 0 then a / 2 else a - a / 2
    else firstIdleSplitRule q a b := by rfl
theorem isValidSplitRule_equalSplitRule2 : IsValidSplitRule equalSplitRule2 :=
  ⟨fun q a ↦ by
     change Measurable fun b ↦ equalSplitRule2 q a b; simp_rw [equalSplitRule2_def]
     split_ifs; exacts [measurable_const, isValidSplitRule_firstIdle.measurable q a],
   fun q a b ↦ by rw [equalSplitRule2_def]; split_ifs; exacts
     [(by rw [Fin.sum_univ_two]; simp; omega), isValidSplitRule_firstIdle.sum_eq q a b],
   fun q a b i hex hqi ↦ by
     rw [equalSplitRule2_def, ite_eq_right_iff.mpr fun h ↦ by fin_cases i <;> simp_all]
     exact isValidSplitRule_firstIdle.zero_of_pos_of_exists_idle q a b i hex hqi⟩

/-- General equal-split rule across idle servers (remainder on least idle server). -/
def equalSplitRule {n : ℕ} [NeZero n] (q : Fin n → ℕ) (a : ℕ) (_ : ℝ) : Fin n → ℕ :=
  if h : (idleServers q).Nonempty then
    let k := (idleServers q).card; let m := (idleServers q).min' h
    fun i ↦ if i ∈ idleServers q then a / k + if i = m then a % k else 0 else 0
  else fun i ↦ if i = 0 then a else 0
theorem equalSplitRule_def {n : ℕ} [NeZero n] (q : Fin n → ℕ) (a : ℕ) (b : ℝ) :
    equalSplitRule q a b = if h : (idleServers q).Nonempty then
        let k := (idleServers q).card; let m := (idleServers q).min' h
        fun i ↦ if i ∈ idleServers q then a / k + if i = m then a % k else 0 else 0
      else fun i ↦ if i = 0 then a else 0 := by rfl
theorem isValidSplitRule_equalSplitRule {n : ℕ} [NeZero n] :
    IsValidSplitRule (equalSplitRule (n := n)) :=
  ⟨fun _ _ ↦ measurable_const, fun q a b ↦ by
    rw [equalSplitRule_def]; split_ifs with h
    · rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ idleServers q) = idleServers q from
          by ext; simp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.min'_mem _ h) hm, Nat.div_add_mod]
    · simp, fun q a b i hex hqi ↦ by
      simp [equalSplitRule_def, (let ⟨j, hj⟩ := hex; ⟨j, (mem_idleServers q j).mpr hj⟩ :
        (idleServers q).Nonempty), show q i ≠ 0 by omega]⟩

/-! ### Private helpers -/
private lemma integrable_smul_dirac (c : ℝ≥0∞) (hc : c ≠ ⊤) (x : ℕ) (f : ℕ → ℝ) :
    Integrable f (c • Measure.dirac x) := (integrable_dirac (by simp)).smul_measure hc
private lemma integral_halfDirac {f : ℕ → ℝ} (a b : ℕ) :
    ∫ x : ℕ, f x ∂(halfDirac a b) = (f a + f b) / 2 := by
  rw [halfDirac_def, integral_add_measure (integrable_smul_dirac _ (by simp) a f)
    (integrable_smul_dirac _ (by simp) b f), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_inv]; norm_num; ring
private lemma halfZeroTwo_standing : 0 < (halfDirac 0 2) {0} ∧
    (∀ _ : Fin 2, ∀ᵐ s ∂(Measure.dirac (1 : ℕ)), 1 ≤ s ∧ s ≤ 1) ∧
    lam (halfDirac 0 2) < ∑ i : Fin 2, mu (fun _ : Fin 2 ↦ Measure.dirac 1) i :=
  ⟨by rw [halfDirac_def]; simp, fun _ ↦ by simp, by
    rw [lam_def, integral_halfDirac, Fin.sum_univ_two]; simp_rw [mu_def, integral_dirac]; norm_num⟩
private lemma piSplitFullKernel_dirac0_map {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)} (α : FullState n)
    (hind : ∀ a b, f α.1 a b = f α.1 a 0) (s : Set (FullState n)) (hs : MeasurableSet s) :
    piSplitFullKernel νA (Measure.dirac 0) νS f α s =
      ((liKernel α).prod ((slotNoiseMeasure νA νS).prod (Measure.dirac (0 : ℝ))))
        ((fun p : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦
          piSplitStep f α.1 p.1 p.2.1.1 0 p.2.1.2) ⁻¹' s) := by
  have hc : (fun p : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦ piSplitStep f α.1 p.1 p.2.1.1 p.2.2
      p.2.1.2) = (fun x : Fin n × ℕ × (Fin n → ℕ) ↦ piSplitStep f α.1 x.1 x.2.1 0 x.2.2) ∘
      fun p ↦ (p.1, p.2.1) := funext fun p ↦ by
    ext i <;> simp [fst_piSplitStep, snd_piSplitStep, piSplitArrVec_apply, hind]
  rw [piSplitFullKernel_apply, hc, Measure.map_apply (show Measurable (_ ∘ fun p : Fin n ×
    ((ℕ × (Fin n → ℕ)) × ℝ) ↦ (p.1, p.2.1)) from (measurable_of_countable _).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) hs]; rfl
private lemma piSplitFullKernel_pos_of_step {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [∀ i, IsProbabilityMeasure (νS i)] {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    (hind : ∀ q a b, f q a b = f q a 0) (α : FullState n) (l' : Fin n) (a : ℕ) (s : Fin n → ℕ)
    (hli : 0 < liKernel α {l'}) (hA : 0 < νA {a}) (hS : ∀ i, 0 < νS i {s i}) :
    (0 : ℝ≥0∞) < piSplitFullKernel νA (Measure.dirac 0) νS f α
      {piSplitStep f α.1 l' a 0 s} := by
  have hle : liKernel α {l'} * ((νA {a} * ∏ i, νS i {s i}) * (Measure.dirac (0 : ℝ)) {0}) ≤
      piSplitFullKernel νA (Measure.dirac 0) νS f α {piSplitStep f α.1 l' a 0 s} := by
    rw [piSplitFullKernel_dirac0_map νA νS α (hind α.1) _ (measurableSet_singleton _),
      ← slotNoiseMeasure_singleton, ← Measure.prod_prod, Set.singleton_prod_singleton,
      ← Measure.prod_prod, Set.singleton_prod_singleton]
    exact measure_mono fun p hp ↦ by rw [Set.mem_singleton_iff] at hp; subst hp; rfl
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero hli.ne' (mul_ne_zero (mul_ne_zero hA.ne'
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hS i).ne')) (by simp)))) hle
private lemma hittingAfter_eq_coe {α β : Type*} {u : ℕ → α → β} {s : Set β} {n₀ t : ℕ} {x : α}
    (hn₀ : n₀ ≤ t) (hmem : u t x ∈ s) (hnot : ∀ r, n₀ ≤ r → r < t → u r x ∉ s) :
    hittingAfter u s n₀ x = (t : WithTop ℕ) := by
  refine le_antisymm (MeasureTheory.hittingAfter_le_of_mem hn₀ hmem) (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
  have hm := MeasureTheory.hittingAfter_mem_set_of_ne_top hlt.ne_top
  rw [WithTop.untopA_eq_untop hlt.ne_top, show (hittingAfter u s n₀ x).untop hlt.ne_top = d
    from WithTop.coe_inj.mp (by simpa using hd.symm)] at hm
  exact hnot d (WithTop.coe_le_coe.mp (hd ▸ MeasureTheory.le_hittingAfter x))
    (WithTop.coe_lt_coe.mp (hd ▸ hlt)) hm
private lemma measure_pi_unitService (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ Measure.dirac (1 : ℕ)) = Measure.dirac (fun _ : Fin n ↦ 1) :=
  Measure.ext_of_singleton fun s ↦ by
    rw [Measure.pi_singleton, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rcases eq_or_ne s (fun _ ↦ 1) with rfl | hs
    · simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]; simp [hs]

/-! ### (a) Refutation of Eq. (45) (`main.tex:782`) -/
/-- Counterexample to Eq. (45) (`main.tex:782`) at `emptyState 0`. -/
theorem erratum_empty_state_moment_bound :
    let νA := halfDirac 0 2; let νS : Fin 2 → Measure ℕ := fun _ ↦ Measure.dirac 1
    IsProbabilityMeasure νA ∧ (∀ i : Fin 2, IsProbabilityMeasure (νS i)) ∧ 0 < νA {0} ∧
    (∀ i : Fin 2, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ 1) ∧ lam νA < ∑ i : Fin 2, mu νS i ∧
    emptyState (0 : Fin 2) ∈ reachableSet (piFullKernel νA νS) ∧
    ∀ (B γ : ℝ), 0 < γ → γ ≤ 1 →
      ∫ ω, lyapunovFun γ (ω (WithTop.untopD 0 (tau0 2 ω)))
        ∂(piPathLaw νA νS (emptyState 0)) = 1 / 2 ∧
      B * (maxQueue (emptyState (0 : Fin 2)).1 : ℝ) ^ 2 = 0 ∧
      B * (maxQueue (emptyState (0 : Fin 2)).1 : ℝ) ^ 2 <
        ∫ ω, lyapunovFun γ (ω (WithTop.untopD 0 (tau0 2 ω)))
          ∂(piPathLaw νA νS (emptyState 0)) := by
  intro νA νS; obtain ⟨hA0, hS_supp, hsub⟩ := halfZeroTwo_standing
  refine ⟨inferInstance, fun _ ↦ inferInstance, hA0, hS_supp, hsub,
    emptyState_mem_reachableSet hA0 hS_supp 0, fun B γ hγ0 hγ1 ↦ ?_⟩
  let P := piPathLaw νA νS (emptyState 0)
  have hae_tau0 : ∀ᵐ ω ∂P, WithTop.untopD 0 (tau0 2 ω) = 1 := by
    have hz : ∀ᵐ ω ∂P, ω 0 = emptyState 0 := by simpa [P, piPathLaw_def] using
      TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (piFullKernel νA νS) (emptyState 0)
    filter_upwards [ae_isValidPIPath_piPathLaw νA νS hS_supp (emptyState 0), hz] with ω hω hω0
    have hle := (untopD_tau0_le_max_minOtherQueue_of_isValidPIPath (by decide) hω).2
    have hge := one_le_untopD_tau0_of_isValidPIPath (by decide) hω
    have hm0 : minOtherQueue (ω 0).1 (ω 1).2 = 0 := Nat.eq_zero_of_le_zero <| by
      rw [hω0, fst_emptyState]; exact if h : (ω 1).2 = 0 then minOtherQueue_le _
        (by simp [h] : (1 : Fin 2) ≠ _) else minOtherQueue_le _ (Ne.symm h)
    rw [hm0] at hle; simp at hle; omega
  have hmap1 : P.map (fun ω : ℕ → FullState 2 ↦ ω 1) = piFullKernel νA νS (emptyState 0) := by
    rw [show P = _ from piPathLaw_def _ _ _,
      TauCeti.Probability.markovChainLaw_map_eval_succ _ _ 0,
      TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.dirac_bind (Kernel.measurable _)]
  have hint_eq : ∫ ω, lyapunovFun γ (ω 1) ∂P = 1 / 2 := by
    let g : Fin 2 × (ℕ × (Fin 2 → ℕ)) → ℝ :=
      fun p ↦ lyapunovFun γ (piStep (emptyState (0 : Fin 2)).1 p.1 p.2.1 p.2.2)
    have hslot : slotNoiseMeasure νA νS = (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, fun _ ↦ (1 : ℕ)) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (2, fun _ ↦ (1 : ℕ)) := by
      dsimp only [νA, νS]; rw [slotNoiseMeasure_def, measure_pi_unitService, halfDirac_def,
        Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod,
        Measure.dirac_prod, Measure.map_dirac _, Measure.map_dirac _]
    have hi (a : ℕ) : Integrable g ((liKernel (emptyState (0 : Fin 2))).prod
        (Measure.dirac (a, fun _ : Fin 2 ↦ (1 : ℕ)))) := by
      rw [Measure.prod_dirac]; exact (integrable_map_measure (measurable_of_countable
        _).aestronglyMeasurable measurable_prodMk_right.aemeasurable).mpr Integrable.of_finite
    have hdir (a : ℕ) (c : ℝ) (hc : ∀ l', g (l', (a, fun _ ↦ 1)) = c) : ∫ p, g p ∂((liKernel
        (emptyState (0 : Fin 2))).prod (Measure.dirac (a, fun _ : Fin 2 ↦ (1 : ℕ)))) = c := by
      rw [Measure.prod_dirac, integral_map measurable_prodMk_right.aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]; simp [hc, integral_const,
        Measure.real_def]
    have h0 : (0 : ℝ) ^ (1 + γ) = 0 := Real.zero_rpow (by linarith)
    rw [← integral_map (measurable_pi_apply 1).aemeasurable (measurable_of_countable
        _).aestronglyMeasurable, hmap1, piFullKernel_apply, integral_map (measurable_of_countable
        _).aemeasurable (measurable_of_countable _).aestronglyMeasurable, hslot, Measure.prod_add,
      Measure.prod_smul_right, Measure.prod_smul_right, integral_add_measure ((hi 0).smul_measure
        (by simp)) ((hi 2).smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
      hdir 0 0 fun _ ↦ by simp [g, lyapunovFun_def, fst_piStep, h0], hdir 2 1 fun l' ↦ by
        fin_cases l' <;> simp [g, lyapunovFun_def, fst_piStep, Fin.sum_univ_two, h0],
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_inv]; norm_num
  rw [integral_congr_ae (g := fun ω ↦ lyapunovFun γ (ω 1)) (hae_tau0.mono fun ω h ↦ by
    dsimp; rw [h]), hint_eq, Nat.eq_zero_of_le_zero (maxQueue_le fun i ↦ by rw [fst_emptyState])]
  exact ⟨rfl, by simp, by norm_num⟩

/-! ### (b) Dropped $-\tau_0$ term in the telescoping bound (`main.tex:792`) -/
/-- Exact telescoping identity and strict inequality against $\tau_{m \wedge \sigma}$. -/
theorem telescoping_tauSeq_sub_tau0_lt {n m : ℕ} (A : Set (FullState n)) (ω : ℕ → FullState n)
    (hτ0 : 1 ≤ WithTop.untopD 0 (tau0 n ω)) (hσ : sigmaSample A ω ≠ ⊤) :
    (∑ k ∈ Finset.range m, ((((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
        ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) *
        if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0)) =
      ((WithTop.untopD 0 (tauSeq n (min m (WithTop.untopD 0 (sigmaSample A ω))) ω) : ℕ) : ℝ) -
        ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) ∧
    (∑ k ∈ Finset.range m, ((((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
        ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) *
        if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0)) <
      ((WithTop.untopD 0 (tauSeq n (min m (WithTop.untopD 0 (sigmaSample A ω))) ω) : ℕ) : ℝ) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hσ; rw [← hs, WithTop.untopD_coe]
  suffices hsum : _ = ((WithTop.untopD 0 (tauSeq n (min m s) ω) : ℕ) : ℝ) -
      ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) from
    ⟨hsum, by linarith [(Nat.one_le_cast (α := ℝ)).mpr hτ0]⟩
  simp_rw [Nat.cast_withTop, WithTop.coe_lt_coe, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    show Finset.filter (· < s) (Finset.range m) = Finset.range (min m s) from by
      ext; simp [lt_min_iff]]
  rw [Finset.sum_range_sub (fun k ↦ ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) (min m s),
    tauSeq_zero]

/-- Counterexample to the telescoping bound at `main.tex:792` on a valid 2-server PI path. -/
theorem erratum_telescoping_tau_sigma_drop :
    let A : Set (FullState 2) := {emptyState 0}
    let ω : ℕ → FullState 2 := fun t ↦ if t = 0 then (fun i : Fin 2 ↦ if i = 0 then 1 else 0, 0)
      else if t = 1 then (fun i : Fin 2 ↦ if i = 0 then 0 else 1, 1) else emptyState 0
    IsValidPIPath 1 ω ∧ tau0 2 ω = ((1 : ℕ) : WithTop ℕ) ∧ tauSeq 2 1 ω = ((2 : ℕ) : WithTop ℕ) ∧
    sigmaSample A ω = ((1 : ℕ) : WithTop ℕ) ∧ (∀ ε : ℝ, 0 < ε → -ε * (((WithTop.untopD 0
        (tauSeq 2 (min 1 (WithTop.untopD 0 (sigmaSample A ω))) ω) : ℕ) : ℝ) -
        ((WithTop.untopD 0 (tau0 2 ω) : ℕ) : ℝ)) ≠ -ε * ((WithTop.untopD 0
        (tauSeq 2 (min 1 (WithTop.untopD 0 (sigmaSample A ω))) ω) : ℕ) : ℝ)) ∧
    (∑ k ∈ Finset.range 1, ((((WithTop.untopD 0 (tauSeq 2 (k + 1) ω) : ℕ) : ℝ) -
        ((WithTop.untopD 0 (tauSeq 2 k ω) : ℕ) : ℝ)) *
        if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0)) <
      ((WithTop.untopD 0 (tauSeq 2 (min 1 (WithTop.untopD 0 (sigmaSample A ω))) ω) : ℕ) : ℝ) := by
  intro A ω
  have hvalid : IsValidPIPath 1 ω := (isValidPIPath_iff _).mpr fun t ↦ by
    rw [isValidPIStep_iff]
    have hm : (if t = 0 then (1 : Fin 2) else 0) ∈ idleServers (ω t).1 :=
      (mem_idleServers _ _).mpr (by rcases t with _ | _ | t <;> simp [ω, fst_emptyState])
    refine ⟨if t = 0 then 1 else 0, if t = 0 then 2 else 0, fun _ ↦ 1, by
      rw [isValidInitialLI_iff, ite_eq_right_iff.mpr fun h ↦ absurd h
        (Finset.ne_empty_of_mem hm)]; exact hm, fun _ ↦ ⟨le_rfl, le_rfl⟩, Prod.ext
      (funext fun i ↦ by rcases t with _ | _ | t <;> (fin_cases i <;> simp [ω, fst_piStep,
        fst_emptyState])) (by rcases t with _ | _ | t <;> simp [ω, snd_piStep, snd_emptyState])⟩
  have hτ0 : tau0 2 ω = ((1 : ℕ) : WithTop ℕ) := by
    rw [tau0_def]; exact hittingAfter_eq_coe le_rfl
      ((mem_changeSet_iff _).mpr ⟨0, by simp [ω], by decide⟩) fun r _ _ ↦ by omega
  have hτ1 : tauSeq 2 1 ω = ((2 : ℕ) : WithTop ℕ) := by
    rw [tauSeq_succ_coe (by rw [tauSeq_zero, hτ0])]; exact hittingAfter_eq_coe le_rfl
      ((mem_changeSet_iff _).mpr ⟨1, by simp [ω], by simp [ω]⟩) fun r _ _ ↦ by omega
  have hσ : sigmaSample A ω = ((1 : ℕ) : WithTop ℕ) := by
    rw [sigmaSample_def]; refine hittingAfter_eq_coe (Nat.zero_le 1) (by
      rw [sampledChain_def, hτ1]; change ω 2 ∈ A; simp [ω, A]) fun r _ hr1 hm ↦ ?_
    rw [Nat.lt_one_iff.mp hr1, sampledChain_def, tauSeq_zero, hτ0] at hm
    exact absurd (congr_fun (congr_arg Prod.fst (Set.mem_singleton_iff.mp hm)) 1) (by simp [ω])
  refine ⟨hvalid, hτ0, hτ1, hσ, fun ε hε h ↦ ?_, (telescoping_tauSeq_sub_tau0_lt (m := 1) A ω
    (by rw [hτ0]; decide) (by rw [hσ]; exact WithTop.coe_ne_top)).2⟩
  simp only [hσ, Nat.cast_withTop, WithTop.untopD_coe, min_self, hτ1, hτ0] at h
  norm_num at h; linarith

/-! ### (c) Wrong $\sigma_i$ exponent in Eq. (65) and Eq. (86) (`main.tex:904, 1483`) -/
/-- Counterexample to $(16\sigma_i + 8\sigma_i^{1/2}(\beta_i)^+)^{(1+\gamma)/2}$ at $\gamma = 1,
t = 1$ in Eq. (65) and Eq. (86) (`main.tex:904, 1483`). -/
theorem erratum_rrw_sigma_exponent :
    let νA := halfDirac 0 2000; let νS := rrwCounterServiceMeasure
    let X : ℕ → ExcOmega 2 → ℝ := fun k w ↦ ((w k).1 : ℝ) - ((w k).2 0 : ℝ)
    IsProbabilityMeasure νA ∧ (∀ i : Fin 2, IsProbabilityMeasure (νS i)) ∧ 0 < νA {0} ∧
    (∀ i : Fin 2, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ 2000) ∧
    lam νA < ∑ i : Fin 2, mu νS i ∧ lam νA = 1000 ∧ mu νS 0 = 1 ∧
    sigmaASq νA = 1000 ^ 2 ∧ sigmaSSq νS 0 = 0 ∧
    ∫ w, (ProbabilityTheory.reflectedWalk X 1 w) ^ (1 + (1 : ℝ)) ∂(excLaw νA νS) =
      ∫ a : ℕ, (max ((a : ℤ) - 1) 0 : ℝ) ^ 2 ∂νA ∧
    (max 0 (lam νA - mu νS 0)) ^ 2 + (16 * Real.sqrt (sigmaASq νA + sigmaSSq νS 0) +
        8 * (sigmaASq νA + sigmaSSq νS 0) ^ ((1 : ℝ) / 4) * max 0 (lam νA - mu νS 0)) <
      ∫ a : ℕ, (max ((a : ℤ) - 1) 0 : ℝ) ^ 2 ∂νA := by
  intro νA νS X
  have hlam : lam νA = 1000 := by dsimp [νA]; rw [lam_def, integral_halfDirac]; norm_num
  have hmu0 : mu νS 0 = 1 := by simp [νS, mu_def, rrwCounterServiceMeasure_def]
  have hsigA : sigmaASq νA = 1000 ^ 2 := by
    dsimp [νA]; rw [sigmaASq_def, hlam, integral_halfDirac]; norm_num
  have hsigS0 : sigmaSSq νS 0 = 0 := by simp [νS, sigmaSSq_def, hmu0, rrwCounterServiceMeasure_def]
  have hmp0 : MeasurePreserving (fun w : ExcOmega 2 ↦ w 0) (excLaw νA νS)
      (slotNoiseMeasure νA νS) :=
    ⟨measurable_pi_apply 0, by rw [excLaw_def]; exact Measure.infinitePi_map_eval _ 0⟩
  have hmp_arr : MeasurePreserving (fun w : ExcOmega 2 ↦ (w 0).1) (excLaw νA νS) νA :=
    MeasurePreserving.comp ⟨measurable_fst, by
      rw [slotNoiseMeasure_def]; exact measurePreserving_fst.map_eq⟩ hmp0
  have hae_srv0 : ∀ᵐ w ∂(excLaw νA νS), (w 0).2 0 = 1 := ((measurePreserving_eval νS 0).comp
    (MeasurePreserving.comp ⟨measurable_snd, by rw [slotNoiseMeasure_def]; exact
      measurePreserving_snd.map_eq⟩ hmp0)).quasiMeasurePreserving.ae (p := fun s : ℕ ↦ s = 1)
      (by dsimp [νS]; rw [rrwCounterServiceMeasure_def]; simp)
  have hwalk_eq : ∫ w, (ProbabilityTheory.reflectedWalk X 1 w) ^ (1 + (1 : ℝ)) ∂(excLaw νA νS) =
      ∫ a : ℕ, (max ((a : ℤ) - 1) 0 : ℝ) ^ 2 ∂νA := by
    rw [integral_congr_ae (g := fun w ↦ (max (((w 0).1 : ℤ) - 1) 0 : ℝ) ^ 2)
      (hae_srv0.mono fun w hw ↦ by
        rw [show ProbabilityTheory.reflectedWalk X 1 w = (max (((w 0).1 : ℤ) - 1) 0 : ℝ) from by
          simp [ProbabilityTheory.reflectedWalk_succ, ProbabilityTheory.reflectedWalk_zero, X, hw,
            max_comm]]; norm_num)]
    nth_rw 2 [← hmp_arr.map_eq]
    rw [integral_map hmp_arr.measurable.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  have hqpow : ((1000 ^ 2 + 0 : ℝ) ^ ((1 : ℝ) / 4)) ≤ 32 :=
    (Real.rpow_le_rpow (by norm_num) (by norm_num : (1000 ^ 2 + 0 : ℝ) ≤ 32 ^ (4 : ℝ))
      (by norm_num)).trans_eq (by rw [← Real.rpow_mul (by norm_num)]; norm_num)
  refine ⟨inferInstance, fun _ ↦ inferInstance, by dsimp [νA]; rw [halfDirac_def]; simp,
    fun i ↦ by dsimp [νS]; fin_cases i <;> simp [rrwCounterServiceMeasure_def],
    by rw [hlam, Fin.sum_univ_two, hmu0]; simp [νS, mu_def, rrwCounterServiceMeasure_def]; norm_num,
    hlam, hmu0, hsigA, hsigS0, hwalk_eq, ?_⟩
  dsimp [νA]; rw [hlam, hmu0, hsigA, hsigS0, integral_halfDirac, add_zero,
    Real.sqrt_sq (by norm_num), show max (0 : ℝ) (1000 - 1) = 999 by norm_num]
  norm_num at *; nlinarith

/-! ### (d) Strict inclusion $\mathcal{A}^S \subsetneq \mathcal{A}$ (`main.tex:1063`) -/
/-- Counterexample to the use of $\mathcal{A}$ in part (iii) of Theorem 3.4
(`main.tex:1063`): $\alpha = ((1, 0), 0) \in \mathcal{A} \setminus \mathcal{A}^S$. -/
theorem erratum_piSplit_communicating_class_strict_subset :
    let νA := halfDirac 0 2; let νB : Measure ℝ := Measure.dirac 0
    let νS : Fin 2 → Measure ℕ := fun _ ↦ Measure.dirac 1; let f := equalSplitRule2
    let α : FullState 2 := (fun i : Fin 2 ↦ if i = 0 then 1 else 0, 0)
    IsValidSplitRule f ∧ IsProbabilityMeasure νA ∧ IsProbabilityMeasure νB ∧
    (∀ i : Fin 2, IsProbabilityMeasure (νS i)) ∧ 0 < νA {0} ∧
    (∀ i : Fin 2, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ 1) ∧ lam νA < ∑ i : Fin 2, mu νS i ∧
    α ∈ reachableSet (piFullKernel νA νS) ∧
    α ∉ reachableSet (piSplitFullKernel νA νB νS f) := by
  intro νA νB νS f α; obtain ⟨hA0, hS_supp, hsub⟩ := halfZeroTwo_standing
  have hreach_pi : α ∈ reachableSet (piFullKernel νA νS) :=
    (mem_reachableSet_iff _ _).mpr fun i ↦ Kernel.reaches_of_pos <| by
      have hle : liKernel (emptyState i) {0} * (νA {2} * ∏ j : Fin 2, νS j {1}) ≤
          piFullKernel νA νS (emptyState i) {α} := by
        rw [← show piStep (emptyState i).1 0 2 (fun _ ↦ 1) = α from Prod.ext (funext fun j ↦ by
            fin_cases j <;> simp [α, fst_piStep]) (snd_piStep _ _ _ _), piFullKernel_apply,
          Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
          ← slotNoiseMeasure_singleton, ← Measure.prod_prod, Set.singleton_prod_singleton]
        exact measure_mono fun p hp ↦ by rw [Set.mem_singleton_iff] at hp; subst hp; simp
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (mul_ne_zero (by simp [liKernel_apply_singleton,
        Finset.univ_nonempty.ne_empty]) (mul_ne_zero (by dsimp [νA]; rw [halfDirac_def]; simp)
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by dsimp [νS]; simp)))) hle
  have hnot_split : α ∉ reachableSet (piSplitFullKernel νA νB νS f) := by
    have hclosed : (piSplitFullKernel νA νB νS f).IsClosedSet {β | β.1 = fun _ ↦ 0} :=
      (Kernel.isClosedSet_def _ _).mpr fun β (hq0 : β.1 = fun _ ↦ 0) ↦ by
        rw [piSplitFullKernel_dirac0_map νA νS β (fun a b ↦ by simp [f, equalSplitRule2_def, hq0])
          _ (Set.to_countable _).measurableSet.compl]
        refine measure_mono_null (t := Set.univ ×ˢ (((({0, 2} : Set ℕ)ᶜ ×ˢ Set.univ) ∪
            (Set.univ ×ˢ ({fun _ : Fin 2 ↦ (1 : ℕ)} : Set (Fin 2 → ℕ))ᶜ)) ×ˢ Set.univ)) ?_ ?_
        · rintro ⟨l', ⟨⟨a, s⟩, b⟩⟩ hp; refine ⟨Set.mem_univ _, ?_, Set.mem_univ _⟩
          by_contra hnot
          rcases (by simp at hnot; tauto : (a = 0 ∨ a = 2) ∧ s = fun _ ↦ 1) with
            ⟨rfl | rfl, rfl⟩ <;> exact hp (by
              ext j; rw [fst_piSplitStep, piSplitArrVec_eq_of_nonempty
                isValidSplitRule_equalSplitRule2 ⟨0, (mem_idleServers _ _).mpr (by simp [hq0])⟩]
              fin_cases j <;> simp [equalSplitRule2_def, hq0])
        · rw [Measure.prod_prod, Measure.prod_prod, slotNoiseMeasure_def, measure_union_null
            (by rw [Measure.prod_prod]; exact mul_eq_zero_of_left (by
              rw [prob_compl_eq_zero_iff (by measurability), show ({0, 2} : Set ℕ) = {0} ∪ {2} from
                rfl, measure_union (Set.disjoint_singleton.mpr (by decide))
                (measurableSet_singleton _)]; simp [νA, halfDirac_def,
                ENNReal.inv_two_add_inv_two]) _)
            (by rw [Measure.prod_prod, measure_pi_unitService]; exact mul_eq_zero_of_right _ (by
              rw [prob_compl_eq_zero_iff (measurableSet_singleton _)]; simp)), zero_mul, mul_zero]
    intro hmem; exact absurd (congr_fun (Kernel.isClosedSet_iff_forall_reaches_mem.mp hclosed
      (emptyState 0) (fst_emptyState 0) α ((mem_reachableSet_iff _ _).mp hmem 0)) 0) (by simp [α])
  exact ⟨isValidSplitRule_equalSplitRule2, inferInstance, inferInstance, fun _ ↦ inferInstance,
    hA0, hS_supp, hsub, hreach_pi, hnot_split⟩

/-! ### (e) Sampling time $\tau_0 > 1$ with $\ge 2$ non-Last-Idle idle servers -/
/-- Counterexample to `main.tex:1069, 1071` under `equalSplitRule` on $n = 4$ servers. -/
theorem erratum_piSplit_tau0_gt_one :
    let νA := splitTauArrMeasure; let νB : Measure ℝ := Measure.dirac 0
    let νS : Fin 4 → Measure ℕ := fun _ ↦ halfDirac 1 101; let f := equalSplitRule (n := 4)
    let q : Fin 4 → ℕ := ![0, 0, 0, 100]; let α : FullState 4 := (q, 0)
    let ω : ℕ → FullState 4 := fun t ↦ if t = 0 then α
      else if t = 1 then piSplitStep f α.1 0 6 0 ![1, 1, 1, 1]
      else piSplitStep f (![1, 1, 1, 99]) 0 0 0 ![1, 1, 1, 1]
    IsValidSplitRule f ∧ IsProbabilityMeasure νA ∧ IsProbabilityMeasure νB ∧
    (∀ i : Fin 4, IsProbabilityMeasure (νS i)) ∧ 0 < νA {0} ∧
    (∀ i : Fin 4, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ 101) ∧ lam νA < ∑ i : Fin 4, mu νS i ∧
    α ∈ reachableSet (piSplitFullKernel νA νB νS f) ∧ α ∈ changeSet 4 ∧
    2 ≤ (Finset.univ.filter fun i : Fin 4 ↦ α.1 i = 0 ∧ i ≠ α.2).card ∧
    ω 0 = α ∧ ω 1 ∉ changeSet 4 ∧ WithTop.untopD 0 (tau0 4 ω) = 2 ∧
    1 < WithTop.untopD 0 (tau0 4 ω) ∧ (0 : ℝ≥0∞) < piSplitFullKernel νA νB νS f α {ω 1} ∧
    (0 : ℝ≥0∞) < piSplitFullKernel νA νB νS f (ω 1) {ω 2} := by
  intro νA νB νS f q α ω
  have hA0 : 0 < νA {0} := by dsimp [νA]; rw [splitTauArrMeasure_def]; simp
  have hS1 : ∀ i : Fin 4, 0 < νS i {![1, 1, 1, 1] i} := fun i ↦ by
    fin_cases i <;> (dsimp [νS]; rw [halfDirac_def]; simp)
  have hsub : lam νA < ∑ i : Fin 4, mu νS i := by
    let hi := integrable_smul_dirac; dsimp [νA]
    rw [lam_def, splitTauArrMeasure_def, integral_add_measure ((hi _ (by simp) 0
        _).add_measure (hi _ (by simp) 6 _)) (hi _ (by simp) 404 _), integral_add_measure
      (hi _ (by simp) 0 _) (hi _ (by simp) 6 _), integral_smul_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, integral_dirac, ENNReal.toReal_inv,
      ENNReal.toReal_inv, Fin.sum_univ_four]
    simp_rw [show ∀ i : Fin 4, mu νS i = 51 from fun _ ↦ by
      dsimp [νS]; rw [mu_def, integral_halfDirac]; norm_num]; norm_num
  have hreach_α : α ∈ reachableSet (piSplitFullKernel νA νB νS f) :=
    (mem_reachableSet_iff _ _).mpr fun i ↦ Kernel.reaches_of_pos <| by
      rw [← show piSplitStep f (emptyState i).1 0 404 0 ![101, 101, 101, 1] = α from Prod.ext
        (funext fun j ↦ by
          rw [fst_piSplitStep, piSplitArrVec_eq_of_nonempty isValidSplitRule_equalSplitRule
            ⟨0, by simp⟩, show equalSplitRule (emptyState i).1 404 0 = ![101, 101, 101, 101]
            from funext fun k ↦ by fin_cases k <;> simp [equalSplitRule_def], fst_emptyState]
          fin_cases j <;> simp [α, q]) (snd_piSplitStep _ _ _ _ _ _)]
      exact piSplitFullKernel_pos_of_step νA νS (fun _ _ _ ↦ rfl) (emptyState i) 0 404
        ![101, 101, 101, 1] (by simp [liKernel_apply_singleton, Finset.univ_nonempty.ne_empty])
        (by dsimp [νA]; rw [splitTauArrMeasure_def]; simp) fun j ↦ by
          fin_cases j <;> (dsimp [νS]; rw [halfDirac_def]; simp)
  have hidle_q : idleServers q = {0, 1, 2} := by ext i; fin_cases i <;> simp [q]
  have hω1_eq : ω 1 = (![1, 1, 1, 99], 0) := Prod.ext (funext fun i ↦ by
    dsimp only [ω]; simp only [one_ne_zero, ↓reduceIte]; dsimp [α]
    rw [fst_piSplitStep, piSplitArrVec_eq_of_nonempty isValidSplitRule_equalSplitRule
      ⟨0, by simp [hidle_q]⟩, show equalSplitRule q 6 0 = ![2, 2, 2, 0] from funext fun k ↦ by
        fin_cases k <;> simp [equalSplitRule_def, hidle_q]]; fin_cases i <;> simp [q])
    (by dsimp only [ω]; simp [snd_piSplitStep])
  have hω1_not : ω 1 ∉ changeSet 4 := by
    rw [hω1_eq, mem_changeSet_iff]; rintro ⟨i, hi0, _⟩; fin_cases i <;> simp at hi0
  have hτ0 : tau0 4 ω = ((2 : ℕ) : WithTop ℕ) :=
    (tau0_def 4 ω).trans <| hittingAfter_eq_coe (by omega) ((mem_changeSet_iff _).mpr ⟨1, by
      simp [ω, fst_piSplitStep], by simp [ω, snd_piSplitStep]⟩) fun r hr1 hrt ↦
      (by omega : r = 1) ▸ hω1_not
  have hstep2 : (0 : ℝ≥0∞) < piSplitFullKernel νA νB νS f (ω 1) {ω 2} := by
    rw [hω1_eq]; exact piSplitFullKernel_pos_of_step νA νS (fun _ _ _ ↦ rfl) (![1, 1, 1, 99], 0)
      0 0 ![1, 1, 1, 1] (by simp [liKernel_apply_singleton, (idleServers_eq_empty_iff
        (![1, 1, 1, 99] : Fin 4 → ℕ)).mpr fun i ↦ by fin_cases i <;> decide]) hA0 hS1
  exact ⟨isValidSplitRule_equalSplitRule, inferInstance, inferInstance, fun _ ↦ inferInstance,
    hA0, fun _ ↦ by dsimp [νS]; rw [halfDirac_def]; simp, hsub, hreach_α,
    (mem_changeSet_iff _).mpr ⟨1, by simp [α, q], by decide⟩, by dsimp only [α, q]; decide,
    rfl, hω1_not, by rw [hτ0]; rfl, by rw [hτ0]; decide, piSplitFullKernel_pos_of_step νA νS
      (fun _ _ _ ↦ rfl) α 0 6 ![1, 1, 1, 1] (by simp [liKernel_apply_singleton, α, hidle_q])
      (by dsimp [νA]; rw [splitTauArrMeasure_def]; simp) hS1, hstep2⟩

end Papers.arxiv_2103_12140
