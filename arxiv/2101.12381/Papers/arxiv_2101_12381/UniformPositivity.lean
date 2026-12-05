module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Abadi, Vitor G. de Amorim, Sandro
   Gallo, "Potential well in Poincar\'e recurrence", arXiv:2101.12381 (v1),
   https://arxiv.org/abs/2101.12381, DOI: https://doi.org/10.3390/e23030379. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12381.Errata
import Papers.arxiv_2101_12381.RecurrenceBounds

/-!
# Uniform Positivity and Almost-Sure Convergence of the Potential Well

Formalization in Lean with standard axioms of `Theorem \ref{theo:positive}` and its finite-alphabet
extension (Section 3.2) from Abadi–de Amorim–Gallo (`arXiv:2101.12381v1`):
- `(a)`: `ae_tendsto_potentialWell_one`, `ae_tendsto_potentialWell_wordCylinder_one`.
- `(b)`: `exists_uniform_lower_bound_potentialWell_{summable_phi,psi}`,
  `exists_sInf_pos_potentialWell_{summable_phi,psi}`, and finite-alphabet `*_finite` extensions.
-/

public section
noncomputable section
namespace Papers.arxiv_2101_12381

open Filter Function MeasureTheory Set ProbabilityTheory SymbolicDynamics
open TauCeti.Probability (shift shift_iterate_apply measurable_shift_iterate)
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Shared measure, mixing, and combinatorial helpers -/

private lemma tendsto_mul_exp_neg (K a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ K * Real.exp (-a * (n : ℝ))) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos ha) tendsto_natCast_atTop_atTop)).const_mul K

private lemma summable_exp_succ {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ ↦ Real.exp (-c * ((m + 1 : ℕ) : ℝ))) := by
  refine ((summable_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left (Real.exp (-c))).congr fun m ↦ ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring

private lemma floor_sub_mul_le {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ((Nat.floor a⁻¹ - d : ℕ) : ℝ) * a ≤ 1 :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ d) ha.le).trans <|
    (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr ha.le)) ha.le).trans_eq
      (inv_mul_cancel₀ ha.ne')

private lemma two_mul_sum_sub_le : ∀ L : ℕ, 2 * ∑ d ∈ Finset.Ico 1 L, (L - d) ≤ L * L
  | 0 => by simp
  | m + 1 => by
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
    have hm1 : 1 ≤ m := hm
    rw [Finset.sum_Ico_succ_top hm1, Nat.add_sub_cancel_left, Finset.sum_congr rfl fun d h ↦
      (by have := (Finset.mem_Ico.mp h).2; omega : m + 1 - d = m - d + 1),
      Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have := two_mul_sum_sub_le m; have : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    omega

private lemma cyl_inter_suffix {α : Type*} {n d k : ℕ} (w : Fin n → α) (hkn : k ≤ n) :
    wordCylinder w ∩ (shift α)^[d] ⁻¹' wordCylinder w ⊆
      wordCylinder w ∩ (shift α)^[d + (n - k)] ⁻¹' wordSuffix w k := fun _ ⟨hy1, hyd⟩ ↦ ⟨hy1, by
  simp only [Set.mem_preimage, wordSuffix_of_le w hkn, mem_wordCylinder_iff,
    shift_iterate_apply] at hyd ⊢
  intro i; rw [show i.val + (d + (n - k)) = n - k + i.val + d by omega]
  exact hyd ⟨n - k + i.val, by have := i.isLt; omega⟩⟩

private lemma inter_shift_phi_suffix {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] (hmp : MeasurePreserving (shift α) μ μ)
    {n : ℕ} (w : Fin n → α) (d : ℕ) {k g : ℕ} (hn1 : 1 ≤ n) (hk : k ≤ n) (hkg : k + g ≤ d + 1) :
    μ.real (wordCylinder w ∩ (shift α)^[d] ⁻¹' wordCylinder w) ≤ μ.real (wordCylinder w) *
      (μ.real (wordSuffix w k) + phiMixingCoeff (coordProcess α) μ g) := by
  have hbd := abs_measureReal_inter_sub_mul_le_phiMixingCoeff (X := coordProcess α) (μ := μ)
    (coordProcess_def α ▸ measurableSet_processPastSigma_wordCylinder w)
    (processFutureSigma_anti (coordProcess α) (by omega : n - 1 + g ≤ d + (n - k)) _
      (measurableSet_processFutureSigma_wordSuffix (d + (n - k)) w k))
  rw [(hmp.iterate (d + (n - k))).measureReal_preimage
    (measurableSet_wordSuffix w k).nullMeasurableSet] at hbd
  exact (measureReal_mono (cyl_inter_suffix w hk)).trans (by linarith [(abs_le.mp hbd).2])

private lemma inter_shift_psi_suffix {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] (hmp : MeasurePreserving (shift α) μ μ)
    (hψ_lt : psiMixingCoeff (coordProcess α) μ (psiMixingDelay (coordProcess α) μ + 1) < ∞)
    {n : ℕ} (w : Fin n → α) (d : ℕ) {k : ℕ} (hn1 : 1 ≤ n) (hk : k ≤ n)
    (hd : k + (psiMixingDelay (coordProcess α) μ + 1) ≤ d + 1) :
    μ.real (wordCylinder w ∩ (shift α)^[d] ⁻¹' wordCylinder w) ≤
      psiMixingConst μ * μ.real (wordCylinder w) * μ.real (wordSuffix w k) := by
  have hbd := measureReal_inter_le_psiMixingCoeff_mul hψ_lt
    (coordProcess_def α ▸ measurableSet_processPastSigma_wordCylinder w)
    (processFutureSigma_anti (coordProcess α) (by omega : n - 1 +
      (psiMixingDelay (coordProcess α) μ + 1) ≤ d + (n - k)) _
      (measurableSet_processFutureSigma_wordSuffix (d + (n - k)) w k))
  rw [(hmp.iterate (d + (n - k))).measureReal_preimage
    (measurableSet_wordSuffix w k).nullMeasurableSet, ← psiMixingConst_def] at hbd
  exact (measureReal_mono (cyl_inter_suffix w hk)).trans hbd

private lemma floor_sub_mul_suffix_le {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    {C c : ℝ} {n k d : ℕ} (w : Fin n → α) (hk : k ≤ n) (hApos : 0 < μ.real (wordCylinder w))
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hexp : ∀ m (u : Fin m → α), μ.real (wordCylinder u) ≤ C * Real.exp (-c * (m : ℝ)))
    (hinter : μ.real (wordCylinder w ∩ (shift α)^[d] ⁻¹' wordCylinder w) ≤
      M * (μ.real (wordCylinder w) * (μ.real (wordSuffix w k) + r))) :
    ((Nat.floor (μ.real (wordCylinder w))⁻¹ - d : ℕ) : ℝ) *
        μ.real (wordCylinder w ∩ (shift α)^[d] ⁻¹' wordCylinder w) ≤
      M * (C * Real.exp (-c * (k : ℝ)) + r) :=
  (((mul_le_mul_of_nonneg_left hinter (Nat.cast_nonneg _)).trans_eq <| show
    ((Nat.floor (μ.real (wordCylinder w))⁻¹ - d : ℕ) : ℝ) * (M * (μ.real (wordCylinder w) *
      (μ.real (wordSuffix w k) + r))) = (((Nat.floor (μ.real (wordCylinder w))⁻¹ - d : ℕ) : ℝ)
      * μ.real (wordCylinder w)) * (M * (μ.real (wordSuffix w k) + r)) from by ring).trans
    ((mul_le_mul_of_nonneg_right (floor_sub_mul_le hApos d) (mul_nonneg hM
      (add_nonneg measureReal_nonneg hr))).trans_eq (one_mul _))).trans
    (mul_le_mul_of_nonneg_left (add_le_add (by rw [wordSuffix_of_le w hk]; exact hexp k _)
      le_rfl) hM)

/-! ### `Theorem \ref{theo:positive}`(a): Almost-sure convergence of the potential well to `1` -/

private lemma exists_inf_eq_mem {τ : ℕ → ℕ} (S : Finset ℕ) (hinf : ∀ N, ∃ n ≥ N, τ n ∈ S) :
    ∃ k ∈ S, ∀ N, ∃ n ≥ N, τ n = k := by
  classical
  induction S using Finset.induction_on with
  | empty => obtain ⟨_, _, hn⟩ := hinf 0; exact (Finset.notMem_empty _ hn).elim
  | insert a s _ ih =>
    by_cases ha : ∀ N, ∃ n ≥ N, τ n = a; · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    push Not at ha; obtain ⟨N₀, hN₀⟩ := ha
    let ⟨k, hk, hki⟩ := ih fun N ↦ let ⟨n, hn, hm⟩ := hinf (max N N₀)
      ⟨n, (le_max_left _ _).trans hn,
        (Finset.mem_insert.mp hm).resolve_left (hN₀ n ((le_max_right _ _).trans hn))⟩
    exact ⟨k, Finset.mem_insert_of_mem hk, hki⟩

private lemma periodicSlice_countable {α : Type*} [Countable α] {k : ℕ} (hk : 1 ≤ k) :
    ({x : ℕ → α | ∀ i : ℕ, x (i + k) = x i}).Countable :=
  Function.Injective.countable (f := fun (x : {x : ℕ → α | ∀ i, x (i + k) = x i})
    (i : Fin k) ↦ x.1 i.val) fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ by
      ext m; change x m = y m; induction m using Nat.strong_induction_on with
      | ind m ih => rcases lt_or_ge m k with hm | hm; · exact congrFun hxy ⟨m, hm⟩
                    · rw [← Nat.sub_add_cancel hm, hx, hy]; exact ih (m - k) (by omega)

private lemma singleton_measure_zero {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ) (hphi : IsProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) (x : ℕ → α) : μ ({x} : Set (ℕ → α)) = 0 := by
  obtain ⟨C, _, c, hc, hexp⟩ := measureReal_wordCylinder_le_exp
    (by simpa [coordProcess_def] using hstat) (by simpa [coordProcess_def] using hphi) hatom
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp <| le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_mul_exp_neg C c hc) fun n ↦
      (measureReal_mono fun _ (hy : _ ∈ ({x} : Set (ℕ → α))) ↦ mem_wordCylinder_iff.mpr fun _ ↦
        by rw [Set.mem_singleton_iff.mp hy]).trans (hexp n fun i : Fin n ↦ x i.val))
    measureReal_nonneg

private lemma tendsto_tau_atTop {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ)
    {x : ℕ → α} (hpos : ∀ n, μ (prefixCylinder x n) ≠ 0)
    (haper : ∀ k, 1 ≤ k → ¬ ∀ i, x (i + k) = x i) :
    Tendsto (fun n ↦ shortestReturn μ (prefixCylinder x n)) atTop atTop := by
  rw [tendsto_atTop_atTop]; by_contra hnot; push Not at hnot; obtain ⟨T, hT⟩ := hnot
  obtain ⟨k, _, hk⟩ := exists_inf_eq_mem (Finset.range T) fun N ↦
    let ⟨n, hn, hlt⟩ := hT N; ⟨n, hn, Finset.mem_range.mpr hlt⟩
  have hmp := measurePreserving_shift_of_isStationaryProcess hstat
  refine haper k (let ⟨n, _, hnk⟩ := hk 0; hnk ▸ shortestReturn_pos hmp
    (measurableSet_prefixCylinder x n) (hpos n)) fun i ↦ ?_
  obtain ⟨n, _, hnk⟩ := hk (i + k + 1)
  obtain ⟨y, hy1, hy2⟩ : (prefixCylinder x n ∩ (shift α)^[k] ⁻¹' prefixCylinder x n).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun he ↦ by
      have hpi := hnk ▸ measureReal_inter_shortestReturn_pos hmp (measurableSet_prefixCylinder x n)
        (hpos n)
      rw [he, measureReal_empty] at hpi; linarith
  exact (mem_prefixCylinder_iff.mp hy1 (i + k) (by omega)).symm.trans
    (by simpa [shift_iterate_apply] using mem_prefixCylinder_iff.mp hy2 i (by omega))

/-- **`Theorem \ref{theo:positive}`(a)**: for a stationary $\phi$-mixing probability measure `μ`
on a countable measurable alphabet with measurable singletons and no single-letter atoms,
`potentialWell μ (prefixCylinder x n)` converges `μ`-almost surely to `1`. -/
theorem ae_tendsto_potentialWell_one {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsProcessPhiMixing (coordProcess α) μ) (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ potentialWell μ (prefixCylinder x n)) atTop (𝓝 1) := by
  obtain ⟨C, hC, c, hc, hexp⟩ := measureReal_wordCylinder_le_exp
    (by simpa [coordProcess_def] using hstat) (by simpa [coordProcess_def] using hphi) hatom
  have hpos_ae : ∀ᵐ x ∂μ, ∀ n : ℕ, μ (prefixCylinder x n) ≠ 0 := ae_all_iff.mpr fun n ↦
    (ae_all_iff.mpr fun w : Fin n → α ↦ show ∀ᵐ x ∂μ, μ (wordCylinder w) = 0 →
      x ∉ wordCylinder w by
        rw [ae_iff]; by_cases hw : μ (wordCylinder w) = 0
        · simp only [hw, true_imp_iff, not_not]; exact hw
        · simp [hw]).mono fun x hx _ ↦
      hx _ (by rwa [wordCylinder_eq_prefixCylinder]) (mem_wordCylinder_iff.mpr fun _ ↦ rfl)
  have hper_ae : ∀ᵐ x ∂μ, ∀ k : ℕ, 1 ≤ k → ¬ ∀ i : ℕ, x (i + k) = x i :=
    have : NullSingletonClass μ := ⟨singleton_measure_zero hstat hphi hatom⟩
    ae_all_iff.mpr fun k ↦ if hk : 1 ≤ k then by
      simpa [hk, ae_iff] using (periodicSlice_countable hk).measure_zero μ
    else Filter.Eventually.of_forall fun _ h ↦ absurd h hk
  filter_upwards [hpos_ae, hper_ae] with x hpos hx_aper
  let r : ℕ → ℕ := fun n ↦ min (shortestReturn μ (prefixCylinder x n)) n
  have hr0 : Tendsto (fun n ↦ r n / 2) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_tau_atTop hstat hpos hx_aper) (2 * b)
    ⟨max N (2 * b), fun n hn ↦ by have : 2 * b ≤ r n := le_min (hN n (by omega)) (by omega); omega⟩
  have hsub_tend : Tendsto (fun n ↦ 1 - potentialWell μ (prefixCylinder x n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
        simpa only [add_zero] using ((tendsto_mul_exp_neg C c hc).comp hr0).add
          ((isProcessPhiMixing_iff.mp hphi).comp hr0))
      (Filter.Eventually.of_forall fun _ ↦ sub_nonneg.mpr (potentialWell_le_one μ _)) ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hr0.eventually_ge_atTop 1)
    refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
    let w : Fin n → α := fun i ↦ x i.val; set τ := shortestReturn μ (wordCylinder w)
    have hmp := measurePreserving_shift_of_isStationaryProcess hstat
    have hone := one_sub_potentialWell_eq hmp (measurableSet_prefixCylinder x n) (hpos n)
    rw [← wordCylinder_eq_prefixCylinder] at hone ⊢
    let k := if τ < n then (τ + 1) / 2 else (n + 1) / 2
    let g := if τ < n then τ / 2 + 1 else n / 2 + 1
    have hk_le : k ≤ n := by dsimp only [k]; split_ifs <;> omega
    have ha : r n ≤ τ := (show τ = shortestReturn μ (prefixCylinder x n) by
      dsimp only [τ, w]; rw [wordCylinder_eq_prefixCylinder]) ▸ min_le_left _ n
    have hb : r n ≤ n := min_le_right _ _; have hrn2 : 2 ≤ r n := by have := hN₁ n hn; omega
    have hdiv : μ.real (wordCylinder w ∩ (shift α)^[τ] ⁻¹' wordCylinder w) /
        μ.real (wordCylinder w) ≤ μ.real (wordSuffix w k) + phiMixingCoeff (coordProcess α) μ g :=
      (div_le_iff₀ (wordCylinder_eq_prefixCylinder x n ▸ ENNReal.toReal_pos (hpos n)
        (measure_ne_top μ _))).mpr <| (inter_shift_phi_suffix hmp w τ (by omega) hk_le (g := g)
        (by dsimp only [k, g]; split_ifs <;> omega)).trans_eq (mul_comm _ _)
    refine hone.trans_le (hdiv.trans (add_le_add ?_ (phiMixingCoeff_antitone_on_pos (coordProcess α)
      μ (Nat.succ_pos (r n / 2)) (by dsimp only [g]; split_ifs <;> omega))))
    rw [wordSuffix_of_le w hk_le]; exact (hexp k _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr
        (by dsimp only [k]; split_ifs <;> omega)) (neg_nonpos.mpr hc.le))) hC.le)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_tend

/-- Word-cylinder formulation of `Theorem \ref{theo:positive}`(a). -/
theorem ae_tendsto_potentialWell_wordCylinder_one {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsProcessPhiMixing (coordProcess α) μ) (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ potentialWell μ (wordCylinder fun i : Fin n ↦ x i.val))
      atTop (𝓝 1) := by
  filter_upwards [ae_tendsto_potentialWell_one hstat hphi hatom] with x hx
  simpa [wordCylinder_eq_prefixCylinder] using hx

/-! ### Shared lower bound and second-moment reduction -/

/-- Deterministic lower bound relating hitting probability up to `L` and the potential well. -/
lemma measureReal_hittingTime_le_sub_shortestReturn_le_potentialWell {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (hA0 : μ A ≠ 0) {L : ℕ}
    (hL : (L : ℝ) * μ.real A ≤ 1) :
    μ.real {y | hittingTime A y ≤ (L : ℕ∞)} - (shortestReturn μ A : ℝ) * μ.real A ≤
      potentialWell μ A := by
  set τ := shortestReturn μ A; have hmp := measurePreserving_shift_of_isStationaryProcess hstat
  rcases le_or_gt L τ with hLτ | _
  · exact (sub_nonpos.mpr ((measureReal_hittingTime_le_le hmp hAm L).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hLτ) measureReal_nonneg))).trans
      (potentialWell_nonneg μ A)
  · have hsub : {y | hittingTime A y ≤ (L : ℕ∞)} ⊆ {y | hittingTime A y ≤ (τ : ℕ∞)} ∪
        ⋃ j ∈ Finset.Ico τ L, {y | hittingTime A y = ((j + 1 : ℕ) : ℕ∞)} :=
      fun y (hyL : hittingTime A y ≤ (L : ℕ∞)) ↦ by
        rcases le_or_gt (hittingTime A y) (τ : ℕ∞) with hyτ | hyτ; · exact Or.inl hyτ
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top (ENat.natCast_ne_top L) hyL)
        have : τ < k := Nat.cast_lt.mp (hk ▸ hyτ); have : k ≤ L := Nat.cast_le.mp (hk ▸ hyL)
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
          simp only [Set.mem_ofPred_eq]; rw [Nat.sub_add_cancel (by omega), hk]⟩)
    have hcov : μ.real {y | hittingTime A y ≤ (L : ℕ∞)} ≤ μ.real {y | hittingTime A y ≤ (τ : ℕ∞)}
        + ∑ j ∈ Finset.Ico τ L, μ.real {y | hittingTime A y = ((j + 1 : ℕ) : ℕ∞)} :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
    have h1 : ∑ j ∈ Finset.Ico τ L, μ.real {y | hittingTime A y = ((j + 1 : ℕ) : ℕ∞)} ≤
        (((L - τ : ℕ) : ℝ) * μ.real A) * potentialWell μ A :=
      (Finset.sum_le_sum fun j hj ↦ show μ.real {y | hittingTime A y = ((j + 1 : ℕ) : ℕ∞)} ≤
          μ.real A * potentialWell μ A from by
        rw [measureReal_hittingTime_eq_succ_eq hmp hAm j, potentialWell_def]
        simp only [measureReal_def]
        rw [cond_apply hAm μ, ENNReal.toReal_mul, ENNReal.toReal_inv,
          mul_inv_cancel_left₀ (ENNReal.toReal_pos hA0 (measure_ne_top μ A)).ne']
        exact ENNReal.toReal_mono (measure_ne_top μ _) <| measure_mono <|
          Set.inter_subset_inter_right A fun _ (hy : (j : ℕ∞) < _) ↦
            lt_of_le_of_lt (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1) hy).trans_eq
        (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring)
    linarith [measureReal_hittingTime_le_le hmp hAm τ, h1.trans ((mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L τ)
        measureReal_nonneg).trans hL) (potentialWell_nonneg μ A)).trans_eq (one_mul _))]

private lemma sq_int_le {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    {S : Set (ℕ → α)} (hSm : MeasurableSet S) {N : (ℕ → α) → ℝ} (hN : Integrable N μ)
    (hN2 : Integrable (fun y ↦ (N y) ^ 2) μ) (hsupp : ∀ y, y ∉ S → N y = 0) :
    (∫ y, N y ∂μ) ^ 2 ≤ μ.real S * ∫ y, (N y) ^ 2 ∂μ := by
  by_cases hS0 : μ.real S = 0
  · rw [integral_eq_zero_of_ae (Filter.Eventually.mono (compl_mem_ae_iff.mpr
      ((measureReal_eq_zero_iff (measure_ne_top μ S)).mp hS0)) fun y hy ↦ hsupp y hy), hS0]
    norm_num
  · have hSpos : 0 < μ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hS0)
    set c : ℝ := (∫ y, N y ∂μ) / μ.real S; let f : (ℕ → α) → ℝ := S.indicator 1
    have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hSm
    have hsub : Integrable (fun y ↦ c ^ 2 * f y - 2 * c * N y) μ :=
      (hf.const_mul (c ^ 2)).sub (hN.const_mul (2 * c))
    have hnn : 0 ≤ ∫ y, (c ^ 2 * f y - 2 * c * N y) + (N y) ^ 2 ∂μ := integral_nonneg fun y ↦
      (sq_nonneg (c * f y - N y)).trans_eq (by by_cases hy : y ∈ S <;> simp [f, hy, hsupp]; ring)
    rw [integral_add hsub hN2, integral_sub (hf.const_mul _) (hN.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator_one hSm, show c ^ 2 * μ.real S -
        2 * c * ∫ y, N y ∂μ = -((∫ y, N y ∂μ) ^ 2 / μ.real S) from by
        dsimp only [c]; field_simp; ring] at hnn
    exact (div_le_iff₀' hSpos).mp (by linarith)

private lemma double_sum_id (L : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 L, ∑ j ∈ Finset.Icc 1 L, g (if i ≤ j then j - i else i - j) =
      (L : ℝ) * g 0 + 2 * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) * g d := by
  induction L with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (m + 1), g (if i ≤ j then j - i else i - j) =
        (∑ j ∈ Finset.Icc 1 m, g (if i ≤ j then j - i else i - j)) + g (m + 1 - i) := fun i hi ↦ by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ite_eq_left_iff.mpr fun h ↦
        absurd ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ m)) h]
    have h2 : ∑ j ∈ Finset.Icc 1 (m + 1), g (if m + 1 ≤ j then j - (m + 1) else m + 1 - j) =
        (∑ j ∈ Finset.Icc 1 m, g (m + 1 - j)) + g 0 := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ite_eq_left_iff.mpr (by omega),
        Nat.sub_self]; exact congrArg (· + g 0) <| Finset.sum_congr rfl fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ by have := (Finset.mem_Icc.mp hj).2; omega]
    have hbij : ∑ i ∈ Finset.Icc 1 m, g (m + 1 - i) = ∑ d ∈ Finset.Ico 1 (m + 1), g d := by
      rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) from by ext; simp, Finset.sum_Ico_eq_sum_range,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact (Finset.sum_congr rfl fun j hj ↦ congrArg g (by have := Finset.mem_range.mp hj; omega)
        ).trans (Finset.sum_range_reflect (fun k ↦ g (1 + k)) m)
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_congr rfl h1,
      Finset.sum_add_distrib, h2, ih, hbij]
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
    have hm1 : 1 ≤ m := hm; rw [Finset.sum_Ico_succ_top hm1 g]
    conv_rhs => rw [Finset.sum_Ico_succ_top hm1, Nat.add_sub_cancel_left, Nat.cast_one, one_mul,
      Finset.sum_congr rfl fun d hd ↦
        show ((m + 1 - d : ℕ) : ℝ) * g d = ((m - d : ℕ) : ℝ) * g d + g d by
          rw [show (m + 1 - d : ℕ) = m - d + 1 by have := (Finset.mem_Ico.mp hd).2; omega]
          push_cast; ring, Finset.sum_add_distrib]
    push_cast; ring

/-- **Shared second-moment lower bound**: for a stationary probability measure `μ`, measurable `A`
with `μ A ≠ 0` and `μ.real A ≤ 1 / 2`, if the pairwise overlap sum up to `L = ⌊(μ.real A)⁻¹⌋` is
bounded above by `B ≥ 0`, then `1 / (4 * (1 + 2 * B)) - shortestReturn μ A * μ.real A ≤
potentialWell μ A`. -/
lemma potentialWell_ge_of_pairOverlap_bound {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ) {A : Set (ℕ → α)}
    (hAm : MeasurableSet A) (hA0 : μ A ≠ 0) (hAlt : μ.real A ≤ 1 / 2) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∑ d ∈ Finset.Ico 1 (Nat.floor (μ.real A)⁻¹),
        ((Nat.floor (μ.real A)⁻¹ - d : ℕ) : ℝ) * μ.real (A ∩ (shift α)^[d] ⁻¹' A) ≤ B) :
    1 / (4 * (1 + 2 * B)) - (shortestReturn μ A : ℝ) * μ.real A ≤ potentialWell μ A := by
  set L : ℕ := Nat.floor (μ.real A)⁻¹
  have hmp := measurePreserving_shift_of_isStationaryProcess hstat
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hL_le : (L : ℝ) * μ.real A ≤ 1 := by simpa using floor_sub_mul_le hApos 0
  have hL_gt : 1 / 2 < (L : ℝ) * μ.real A := by
    have := lt_of_eq_of_lt (inv_mul_cancel₀ hApos.ne').symm
      (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hApos); linarith
  let I : ℕ → Set (ℕ → α) := fun j ↦ (shift α)^[j] ⁻¹' A
  let N : (ℕ → α) → ℝ := fun y ↦ ∑ j ∈ Finset.Icc 1 L, (I j).indicator 1 y
  have hIm : ∀ j, MeasurableSet (I j) := fun j ↦ hAm.preimage (measurable_shift_iterate j)
  have hIint : ∀ j, Integrable ((I j).indicator (1 : (ℕ → α) → ℝ)) μ :=
    fun j ↦ (integrable_const 1).indicator (hIm j)
  have hint : ∀ i j, Integrable ((I i ∩ I j).indicator (1 : (ℕ → α) → ℝ)) μ :=
    fun i j ↦ (integrable_const 1).indicator ((hIm i).inter (hIm j))
  have hN2_eq : ∀ y, (N y) ^ 2 = ∑ i ∈ Finset.Icc 1 L, ∑ j ∈ Finset.Icc 1 L,
      (I i ∩ I j).indicator (1 : (ℕ → α) → ℝ) y := fun y ↦ by
    simp only [N, sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hi : y ∈ I i <;> by_cases hj : y ∈ I j <;> simp [hi, hj]
  have hinter_shift : ∀ i j : ℕ, μ.real (I i ∩ I j) =
      μ.real (A ∩ (shift α)^[if i ≤ j then j - i else i - j] ⁻¹' A) := fun i j ↦ by
    wlog hij : i ≤ j generalizing i j
    · have hji := le_of_not_ge hij; rw [Set.inter_comm, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      simpa [ite_eq_left_iff.mpr fun h ↦ absurd hji h] using this j i hji
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, show I i ∩ I j = (shift α)^[i] ⁻¹'
        (A ∩ (shift α)^[j - i] ⁻¹' A) from by ext y; simp only [I, Set.mem_inter_iff,
          Set.mem_preimage, ← Function.iterate_add_apply, Nat.sub_add_cancel hij],
        (hmp.iterate i).measureReal_preimage (hAm.inter (hIm (j - i))).nullMeasurableSet]
  have hEN : ∫ y, N y ∂μ = (L : ℝ) * μ.real A := by
    dsimp only [N]; rw [integral_finsetSum _ fun j _ ↦ hIint j, Finset.sum_congr rfl fun j _ ↦
      (integral_indicator_one (hIm j)).trans ((hmp.iterate j).measureReal_preimage
        hAm.nullMeasurableSet), Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hEN2 : ∫ y, (N y) ^ 2 ∂μ = (L : ℝ) * μ.real A + 2 * ∑ d ∈ Finset.Ico 1 L,
      ((L - d : ℕ) : ℝ) * μ.real (A ∩ (shift α)^[d] ⁻¹' A) := by
    simp_rw [hN2_eq]; rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine (Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).trans
      (Finset.sum_congr rfl fun j _ ↦ (integral_indicator_one ((hIm i).inter (hIm j))).trans
        (hinter_shift i j))).trans ?_
    simpa using double_sum_id L (fun d ↦ μ.real (A ∩ (shift α)^[d] ⁻¹' A))
  set S : Set (ℕ → α) := {y | hittingTime A y ≤ (L : ℕ∞)}
  have hSm : MeasurableSet S := (show S = {y | (L : ℕ∞) < hittingTime A y}ᶜ from by
    ext y; simp [S]) ▸ (measurableSet_hittingTime_gt hAm L).compl
  have hcs := sq_int_le hSm (integrable_finsetSum _ fun j _ ↦ hIint j)
    (show Integrable (fun y ↦ (N y) ^ 2) μ from by
      simp_rw [hN2_eq]
      exact integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _)
    fun y hy ↦ Finset.sum_eq_zero fun j hj ↦ let ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
      Set.indicator_of_notMem (show y ∉ I j from hittingTime_gt_iff.mp (by simpa [S] using hy) j
        hj1 hjL) _
  have hS_ge : 1 / (4 * (1 + 2 * B)) ≤ μ.real S := (div_le_iff₀ (by positivity)).mpr <| by
    linarith [(show 1 / 4 ≤ (∫ y, N y ∂μ) ^ 2 by rw [hEN]; nlinarith).trans (hcs.trans
      (mul_le_mul_of_nonneg_left (show ∫ y, (N y) ^ 2 ∂μ ≤ 1 + 2 * B by rw [hEN2]; linarith)
        measureReal_nonneg))]
  linarith [measureReal_hittingTime_le_sub_shortestReturn_le_potentialWell hstat hAm hA0 hL_le]

/-! ### `Theorem \ref{theo:positive}`(b): Uniform positivity of the potential well -/

private lemma sum_div2_le {f : ℕ → ℝ} (hf_nn : ∀ m, 0 ≤ f m) (M : ℕ) :
    ∑ d ∈ Finset.Ico 1 M, f ((d - 1) / 2) ≤ 2 * ∑ m ∈ Finset.range M, f m := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega :
    M ≤ 2 * M + 1)) fun _ _ _ ↦ hf_nn _).trans_eq ?_
  induction M with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih,
      show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1 + 1 - 1) / 2 = k by omega]; ring

private lemma tail_overlap_sum_le {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    {A : Set (ℕ → α)} {L k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hL_le : (L : ℝ) * μ.real A ≤ 1) {r : ℕ → ℝ} (hr : ∀ d, 0 ≤ r d)
    (hbound : ∀ d ∈ Finset.Ico k L,
      μ.real (A ∩ (shift α)^[d] ⁻¹' A) ≤ M * (μ.real A) ^ 2 + μ.real A * r d) :
    ∑ d ∈ Finset.Ico k L, ((L - d : ℕ) : ℝ) * μ.real (A ∩ (shift α)^[d] ⁻¹' A) ≤
      M / 2 + ∑ d ∈ Finset.Ico k L, r d := by
  have h2 : (2 : ℝ) * ∑ d ∈ Finset.Ico 1 L, ((L - d : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 := by
    exact_mod_cast (two_mul_sum_sub_le L).trans_eq (by ring)
  have hsum : ∑ d ∈ Finset.Ico k L, ((L - d : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hk) fun _ _ _ ↦
      Nat.cast_nonneg _).trans (by linarith)
  have hL_nn : 0 ≤ (L : ℝ) * μ.real A := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hlead : (∑ d ∈ Finset.Ico k L, ((L - d : ℕ) : ℝ)) * (M * (μ.real A) ^ 2) ≤ M / 2 :=
    (mul_le_mul_of_nonneg_right hsum (by positivity)).trans (by
      nlinarith [show ((L : ℝ) * μ.real A) ^ 2 ≤ 1 by nlinarith,
        show ((L : ℝ) ^ 2 / 2) * (M * (μ.real A) ^ 2) =
          (M / 2) * ((L : ℝ) * μ.real A) ^ 2 by ring])
  refine (Finset.sum_le_sum (g := fun d ↦ ((L - d : ℕ) : ℝ) * (M * (μ.real A) ^ 2) + r d)
      fun d hd ↦ ?_).trans (by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; linarith)
  have hmul := mul_le_mul_of_nonneg_left (hbound d hd) (Nat.cast_nonneg (L - d))
  have hr1 := (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le L d)) measureReal_nonneg).trans hL_le)
    (hr d)).trans_eq (one_mul _)
  linarith [hmul, hr1, show ((L - d : ℕ) : ℝ) * (M * (μ.real A) ^ 2 + μ.real A * r d) =
    ((L - d : ℕ) : ℝ) * (M * (μ.real A) ^ 2) + (((L - d : ℕ) : ℝ) * μ.real A) * r d by ring]

private lemma sInf_pos_of_lb {α : Type*} [Countable α] [MeasurableSpace α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] {n₁ : ℕ} {ρ_ : ℝ} (hρ_ : 0 < ρ_) (hbd : ∀ n : ℕ, n₁ ≤ n →
      ∀ w : Fin n → α, μ (wordCylinder w) ≠ 0 → ρ_ ≤ potentialWell μ (wordCylinder w)) :
    0 < sInf {r : ℝ | ∃ (n : ℕ) (w : Fin n → α),
      n₁ ≤ n ∧ μ (wordCylinder w) ≠ 0 ∧ r = potentialWell μ (wordCylinder w)} := by
  obtain ⟨w₀, hw₀⟩ : ∃ w : Fin n₁ → α, μ (wordCylinder w) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact one_ne_zero (measure_univ (μ := μ) ▸ (show (⋃ w : Fin n₁ → α, wordCylinder w) =
      Set.univ from Set.eq_univ_iff_forall.mpr fun y ↦ Set.mem_iUnion.mpr
        ⟨fun i ↦ y i.val, mem_wordCylinder_iff.mpr fun _ ↦ rfl⟩) ▸ measure_iUnion_null hnone)
  exact hρ_.trans_le (le_csInf ⟨_, n₁, w₀, le_rfl, hw₀, rfl⟩ fun _ ⟨n, w, hn, hw, h⟩ ↦
    h ▸ hbd n hn w hw)

private lemma ulb_of_overlap {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsProcessPhiMixing (coordProcess α) μ) (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (h_tau : ∀ δ > 0, ∃ N₂ : ℕ, ∀ n ≥ N₂, ∀ w : Fin n → α, μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < δ)
    (h_pair : ∀ {C c E : ℝ}, 0 < C → 0 < c → 0 ≤ E →
      (∀ M, ∑ m ∈ Finset.range M, Real.exp (-c * ((m + 1 : ℕ) : ℝ)) ≤ E) →
      (∀ n (w : Fin n → α), μ.real (wordCylinder w) ≤ C * Real.exp (-c * (n : ℝ))) →
      ∃ B ≥ 0, ∀ {n : ℕ}, 1 ≤ n → ∀ w : Fin n → α, μ (wordCylinder w) ≠ 0 →
        μ.real (wordCylinder w) ≤ 1 / 2 → 0 < μ.real (wordCylinder w) →
        (Nat.floor (μ.real (wordCylinder w))⁻¹ : ℝ) * μ.real (wordCylinder w) ≤ 1 →
        ∑ d ∈ Finset.Ico 1 (Nat.floor (μ.real (wordCylinder w))⁻¹),
          ((Nat.floor (μ.real (wordCylinder w))⁻¹ - d : ℕ) : ℝ) *
            μ.real (wordCylinder w ∩ (shift α)^[d] ⁻¹' wordCylinder w) ≤ B) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∃ ρ_ : ℝ, 0 < ρ_ ∧ ∀ n : ℕ, n₁ ≤ n → ∀ w : Fin n → α,
      μ (wordCylinder w) ≠ 0 → ρ_ ≤ potentialWell μ (wordCylinder w) := by
  obtain ⟨C, hC, c, hc, hexp⟩ := measureReal_wordCylinder_le_exp
    (by simpa [coordProcess_def] using hstat) (by simpa [coordProcess_def] using hphi) hatom
  obtain ⟨B, hB0, h_pairB⟩ := h_pair hC hc (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    (fun M ↦ (summable_exp_succ hc).sum_le_tsum (Finset.range M) fun _ _ ↦ (Real.exp_pos _).le)
    hexp
  set δ : ℝ := 1 / (8 * (1 + 2 * B)); have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_mul_exp_neg C c hc)).2 (1 / 2) (by norm_num))
  obtain ⟨N₂, hN₂⟩ := h_tau δ hδ
  refine ⟨max 1 (max N₁ N₂), le_max_left 1 _, δ, hδ, fun n hn w hA0 ↦ ?_⟩
  have hAlt : μ.real (wordCylinder w) ≤ 1 / 2 :=
    (hexp n w).trans (hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hn))).le
  have hApos : 0 < μ.real (wordCylinder w) := ENNReal.toReal_pos hA0 (measure_ne_top μ _)
  have hτ_lt := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hn)) w hA0
  have hwell := potentialWell_ge_of_pairOverlap_bound hstat (measurableSet_wordCylinder w) hA0 hAlt
    hB0 (h_pairB ((le_max_left 1 _).trans hn) w hA0 hAlt hApos (by
      simpa using floor_sub_mul_le hApos 0))
  linarith [show 1 / (4 * (1 + 2 * B)) - δ = δ by dsimp only [δ]; field_simp; ring]

private lemma sum_phi_le {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    (hphi : IsSummableProcessPhiMixing (coordProcess α) μ) (n L : ℕ) :
    ∑ d ∈ Finset.Ico n L, phiMixingCoeff (coordProcess α) μ (d - n + 1) ≤
      ∑' m : ℕ, phiMixingCoeff (coordProcess α) μ (m + 1) := by
  rcases le_or_gt L n with hLn | _
  · rw [Finset.Ico_eq_empty_of_le hLn, Finset.sum_empty]
    exact tsum_nonneg fun m ↦ phiMixingCoeff_nonneg (coordProcess α) μ (m + 1)
  · rw [Finset.sum_Ico_eq_sum_range]; simpa only [Nat.add_sub_cancel_left] using
      (isSummableProcessPhiMixing_iff.mp hphi).2.sum_le_tsum (Finset.range (L - n))
        fun _ _ ↦ phiMixingCoeff_nonneg (coordProcess α) μ _

/-- **`Theorem \ref{theo:positive}`(b) (summable $\phi$-mixing)**: uniform lower bound for
`potentialWell μ (wordCylinder w)` over all `n ≥ n₁` and positive-measure `w : Fin n → α`. -/
theorem exists_uniform_lower_bound_potentialWell_summable_phi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsSummableProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∃ ρ_ : ℝ, 0 < ρ_ ∧ ∀ n : ℕ, n₁ ≤ n → ∀ w : Fin n → α,
      μ (wordCylinder w) ≠ 0 → ρ_ ≤ potentialWell μ (wordCylinder w) := by
  refine ulb_of_overlap hstat (isSummableProcessPhiMixing_iff.mp hphi).1 hatom
    (tendsto_uniform_mul_shortestReturn_of_isSummableProcessPhiMixing hstat hphi hatom)
    fun {C c E} hC hc hE_nn hE_sum hexp ↦ ?_
  set Φ := ∑' m : ℕ, phiMixingCoeff (coordProcess α) μ (m + 1)
  have hΦ_nn : 0 ≤ Φ := tsum_nonneg fun m ↦ phiMixingCoeff_nonneg (coordProcess α) μ (m + 1)
  refine ⟨2 * C * E + 3 * Φ + 1 / 2, by positivity, fun {n} hn1 w hA0 _ hApos hL_le ↦ ?_⟩
  set A := wordCylinder w; set L : ℕ := Nat.floor (μ.real A)⁻¹
  have hmp := measurePreserving_shift_of_isStationaryProcess hstat
  let term : ℕ → ℝ := fun d ↦ ((L - d : ℕ) : ℝ) * μ.real (A ∩ (shift α)^[d] ⁻¹' A)
  rw [show ∑ d ∈ Finset.Ico 1 L, term d = (∑ d ∈ Finset.Ico 1 (min n L), term d) +
      ∑ d ∈ Finset.Ico n L, term d from by
    rcases le_or_gt n L with h | h; · rw [min_eq_left h, Finset.sum_Ico_consecutive _ hn1 h]
    · rw [min_eq_right h.le, Finset.Ico_eq_empty_of_le h.le, Finset.sum_empty, add_zero]]
  let f : ℕ → ℝ := fun m ↦ C * Real.exp (-c * ((m + 1 : ℕ) : ℝ)) +
    phiMixingCoeff (coordProcess α) μ (m + 1)
  have hpart1 : ∑ d ∈ Finset.Ico 1 (min n L), term d ≤ 2 * C * E + 2 * Φ := by
    have hts : ∑ m ∈ Finset.range (min n L), f m ≤ C * E + Φ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; exact add_le_add (mul_le_mul_of_nonneg_left
        (hE_sum _) hC.le)
        ((isSummableProcessPhiMixing_iff.mp hphi).2.sum_le_tsum _
          fun _ _ ↦ phiMixingCoeff_nonneg _ μ _)
    refine (Finset.sum_le_sum fun d hd ↦ ?_).trans (by linarith [sum_div2_le (f := f) (fun m ↦
      add_nonneg (by positivity) (phiMixingCoeff_nonneg (coordProcess α) μ (m + 1))) (min n L)])
    obtain ⟨hd1, hd_lt⟩ := Finset.mem_Ico.mp hd; have hk : (d - 1) / 2 + 1 ≤ n := by omega
    have h1 := floor_sub_mul_suffix_le w hk hApos zero_le_one
      (phiMixingCoeff_nonneg (coordProcess α) μ (d / 2 + 1)) hexp
      ((inter_shift_phi_suffix hmp w d hn1 hk (by omega)).trans_eq (one_mul _).symm)
    linarith [phiMixingCoeff_antitone_on_pos (coordProcess α) μ (Nat.succ_pos _)
      (by omega : (d - 1) / 2 + 1 ≤ d / 2 + 1)]
  have hpart2 : ∑ d ∈ Finset.Ico n L, term d ≤ 1 / 2 + Φ :=
    (tail_overlap_sum_le hn1 zero_le_one hL_le (fun d ↦ phiMixingCoeff_nonneg _ _ _) fun d hd ↦ by
      have := (Finset.mem_Ico.mp hd).1
      have hinter := inter_shift_phi_suffix hmp w d hn1 le_rfl (g := d - n + 1) (by omega)
      rw [wordSuffix_self] at hinter; linarith).trans (add_le_add le_rfl (sum_phi_le hphi n L))
  linarith

/-- Infimum form of `Theorem \ref{theo:positive}`(b) for summable $\phi$-mixing processes. -/
theorem exists_sInf_pos_potentialWell_summable_phi {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsSummableProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ 0 < sInf {r : ℝ | ∃ (n : ℕ) (w : Fin n → α),
      n₁ ≤ n ∧ μ (wordCylinder w) ≠ 0 ∧ r = potentialWell μ (wordCylinder w)} :=
  let ⟨n₁, hn₁, _, hρ_, hbd⟩ :=
    exists_uniform_lower_bound_potentialWell_summable_phi hstat hphi hatom
  ⟨n₁, hn₁, sInf_pos_of_lb hρ_ hbd⟩

/-- **`Theorem \ref{theo:positive}`(b) ($\psi$-mixing)**: uniform lower bound for
`potentialWell μ (wordCylinder w)` over all `n ≥ n₁` and positive-measure `w : Fin n → α`. -/
theorem exists_uniform_lower_bound_potentialWell_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ) (hψ : IsProcessPsiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∃ ρ_ : ℝ, 0 < ρ_ ∧ ∀ n : ℕ, n₁ ≤ n → ∀ w : Fin n → α,
      μ (wordCylinder w) ≠ 0 → ρ_ ≤ potentialWell μ (wordCylinder w) := by
  refine ulb_of_overlap hstat hψ.isProcessPhiMixing hatom
    (tendsto_uniform_mul_shortestReturn_of_isProcessPsiMixing hstat hψ hatom)
    fun {C c E} hC hc hE_nn hE_sum hexp ↦ ?_
  set g₀ := psiMixingDelay (coordProcess α) μ; set M := psiMixingConst μ
  have hM_pos := psiMixingConst_pos μ
  refine ⟨(g₀ : ℝ) + M * C * E + M / 2, by positivity, fun {n} hn1 w hA0 hAlt hApos hL_le ↦ ?_⟩
  set A := wordCylinder w; set L : ℕ := Nat.floor (μ.real A)⁻¹
  have hmp := measurePreserving_shift_of_isStationaryProcess hstat
  have hψ_lt := hψ.psiMixingCoeff_delay_succ_lt_top
  have hm1 : 1 ≤ min (g₀ + 1) L :=
    le_min (Nat.le_add_left 1 g₀) (Nat.floor_pos.mpr ((one_le_inv₀ hApos).mpr (by linarith)))
  have hm2 : min (g₀ + 1) L ≤ min (g₀ + n) L := min_le_min_right L (by omega)
  let term : ℕ → ℝ := fun d ↦ ((L - d : ℕ) : ℝ) * μ.real (A ∩ (shift α)^[d] ⁻¹' A)
  rw [show ∑ d ∈ Finset.Ico 1 L, term d = (∑ d ∈ Finset.Ico 1 (min (g₀ + 1) L), term d) +
      ((∑ d ∈ Finset.Ico (min (g₀ + 1) L) (min (g₀ + n) L), term d) +
        ∑ d ∈ Finset.Ico (min (g₀ + n) L) L, term d) from by
    rw [← Finset.sum_Ico_consecutive term hm1 (hm2.trans (min_le_right _ L)),
      ← Finset.sum_Ico_consecutive term hm2 (min_le_right _ L)]]
  have hpart1 : ∑ d ∈ Finset.Ico 1 (min (g₀ + 1) L), term d ≤ (g₀ : ℝ) :=
    (Finset.sum_le_sum fun d _ ↦ (mul_le_mul (by exact_mod_cast Nat.sub_le L d)
      (measureReal_mono Set.inter_subset_left) measureReal_nonneg (Nat.cast_nonneg _)).trans
      hL_le).trans (by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
                       exact_mod_cast (by omega : _ ≤ g₀))
  have hpart2 : ∑ d ∈ Finset.Ico (min (g₀ + 1) L) (min (g₀ + n) L), term d ≤ M * C * E :=
    (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico (g₀ + 1) (g₀ + n))
      (fun _ hd ↦ let ⟨_, _⟩ := Finset.mem_Ico.mp hd; Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg).trans
      ((Finset.sum_le_sum (g := fun d ↦ M * C * Real.exp (-c * ((d - g₀ : ℕ) : ℝ))) fun d hd ↦
        by obtain ⟨_, _⟩ := Finset.mem_Ico.mp hd
           exact (floor_sub_mul_suffix_le w (by omega : d - g₀ ≤ n) hApos hM_pos.le le_rfl hexp
             ((inter_shift_psi_suffix hmp hψ_lt w d hn1 (by omega : d - g₀ ≤ n)
               (by omega)).trans_eq (by rw [add_zero]; ring))).trans_eq (by ring)).trans (by
        rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM_pos.le hC.le)
        simpa only [show ∀ ℓ, g₀ + 1 + ℓ - g₀ = ℓ + 1 from fun _ ↦ by omega] using
          hE_sum (g₀ + n - (g₀ + 1))))
  have hpart3 : ∑ d ∈ Finset.Ico (min (g₀ + n) L) L, term d ≤ M / 2 := by
    simpa using tail_overlap_sum_le (hm1.trans hm2) hM_pos.le hL_le (fun _ ↦ le_rfl) fun d hd ↦ by
      obtain ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hd
      have hψ_bd := inter_shift_psi_suffix hmp hψ_lt w d hn1 le_rfl (by omega)
      rw [wordSuffix_self] at hψ_bd; linarith
  linarith

/-- Infimum form of `Theorem \ref{theo:positive}`(b) for stationary $\psi$-mixing processes. -/
theorem exists_sInf_pos_potentialWell_psi {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ) (hψ : IsProcessPsiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ 0 < sInf {r : ℝ | ∃ (n : ℕ) (w : Fin n → α),
      n₁ ≤ n ∧ μ (wordCylinder w) ≠ 0 ∧ r = potentialWell μ (wordCylinder w)} :=
  let ⟨n₁, hn₁, _, hρ_, hbd⟩ := exists_uniform_lower_bound_potentialWell_psi hstat hψ hatom
  ⟨n₁, hn₁, sInf_pos_of_lb hρ_ hbd⟩

/-! ### Finite-alphabet extension to all `n ≥ 1` -/

private lemma ulb_all_of_tail {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsProcessPhiMixing (coordProcess α) μ) (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (htail : ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ n : ℕ, n₁ ≤ n → ∀ w : Fin n → α,
      μ (wordCylinder w) ≠ 0 → ρ₁ ≤ potentialWell μ (wordCylinder w)) :
    ∃ ρ_ : ℝ, 0 < ρ_ ∧ ∀ n : ℕ, 1 ≤ n → ∀ w : Fin n → α,
      μ (wordCylinder w) ≠ 0 → ρ_ ≤ potentialWell μ (wordCylinder w) := by
  classical
  have : Fintype α := Fintype.ofFinite α; obtain ⟨n₁, _, ρ₁, hρ₁, hbd⟩ := htail
  let V : Finset ℝ := insert ρ₁ ((Finset.univ.filter fun p : Σ m : Fin n₁, Fin m.val → α ↦
    1 ≤ p.1.val ∧ μ (wordCylinder p.2) ≠ 0).image fun p ↦ potentialWell μ (wordCylinder p.2))
  refine ⟨V.min' (Finset.insert_nonempty _ _), (Finset.lt_min'_iff _ _).mpr fun r hr ↦ ?_,
    fun n hn w hw ↦ ?_⟩
  · rcases Finset.mem_insert.mp hr with rfl | hr_img; · exact hρ₁
    obtain ⟨⟨m, u⟩, hp, rfl⟩ := Finset.mem_image.mp hr_img
    obtain ⟨hm1, hu0⟩ := (Finset.mem_filter.mp hp).2
    have ha : μ.real {y : ℕ → α | y 0 = u ⟨0, hm1⟩} < 1 := by
      simpa [measureReal_def] using ENNReal.toReal_strict_mono ENNReal.one_ne_top (hatom _)
    exact potentialWell_pos_of_isProcessPhiMixing hstat hphi u (ENNReal.toReal_pos hu0
      (measure_ne_top μ _)) ((measureReal_mono fun _ hy ↦ mem_wordCylinder_iff.mp hy
        ⟨0, hm1⟩).trans_lt ha)
  · rcases le_or_gt n₁ n with hn_ge | hn_lt
    · exact (Finset.min'_le V ρ₁ (Finset.mem_insert_self _ _)).trans (hbd n hn_ge w hw)
    · exact Finset.min'_le V _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨⟨⟨n, hn_lt⟩, w⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hw⟩, rfl⟩))

/-- Finite-alphabet `n ≥ 1` extension of `Theorem \ref{theo:positive}`(b) (summable $\phi$). -/
theorem exists_uniform_lower_bound_potentialWell_summable_phi_finite {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsSummableProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∃ ρ_ : ℝ, 0 < ρ_ ∧ ∀ n : ℕ, 1 ≤ n → ∀ w : Fin n → α,
      μ (wordCylinder w) ≠ 0 → ρ_ ≤ potentialWell μ (wordCylinder w) :=
  ulb_all_of_tail hstat (isSummableProcessPhiMixing_iff.mp hphi).1 hatom
    (exists_uniform_lower_bound_potentialWell_summable_phi hstat hphi hatom)

/-- Finite-alphabet `n ≥ 1` infimum formulation for summable $\phi$-mixing measures. -/
theorem exists_sInf_pos_potentialWell_summable_phi_finite {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ)
    (hphi : IsSummableProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    0 < sInf {r : ℝ | ∃ (n : ℕ) (w : Fin n → α),
      1 ≤ n ∧ μ (wordCylinder w) ≠ 0 ∧ r = potentialWell μ (wordCylinder w)} :=
  let ⟨_, hρ_, hbd⟩ := exists_uniform_lower_bound_potentialWell_summable_phi_finite hstat hphi hatom
  sInf_pos_of_lb hρ_ hbd

/-- Finite-alphabet `n ≥ 1` extension of `Theorem \ref{theo:positive}`(b) ($\psi$-mixing). -/
theorem exists_uniform_lower_bound_potentialWell_psi_finite {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ)
    (hψ : IsProcessPsiMixing (coordProcess α) μ) (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∃ ρ_ : ℝ, 0 < ρ_ ∧ ∀ n : ℕ, 1 ≤ n → ∀ w : Fin n → α,
      μ (wordCylinder w) ≠ 0 → ρ_ ≤ potentialWell μ (wordCylinder w) :=
  ulb_all_of_tail hstat hψ.isProcessPhiMixing hatom
    (exists_uniform_lower_bound_potentialWell_psi hstat hψ hatom)

/-- Finite-alphabet `n ≥ 1` infimum formulation for $\psi$-mixing measures. -/
theorem exists_sInf_pos_potentialWell_psi_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : IsStationaryProcess (coordProcess α) μ) (hψ : IsProcessPsiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    0 < sInf {r : ℝ | ∃ (n : ℕ) (w : Fin n → α),
      1 ≤ n ∧ μ (wordCylinder w) ≠ 0 ∧ r = potentialWell μ (wordCylinder w)} :=
  let ⟨_, hρ_, hbd⟩ := exists_uniform_lower_bound_potentialWell_psi_finite hstat hψ hatom
  sInf_pos_of_lb hρ_ hbd

/-! ### Joint non-vacuity witness on `fairCoinMeasure` -/

/-- Single-letter marginal probabilities under `fairCoinMeasure` are strictly less than `1`. -/
theorem hatom_fairCoinMeasure (b : Bool) : fairCoinMeasure {y : ℕ → Bool | y 0 = b} < 1 :=
  (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp <| by
    simpa [← measureReal_def, show {y : ℕ → Bool | y 0 = b} = wordCylinder (fun _ : Fin 1 ↦ b)
      from by ext y; simp [mem_wordCylinder_iff], measureReal_wordCylinder_fairCoinMeasure] using
      (by norm_num : (1 / 2 : ℝ) < 1)

/-- The coordinate process on `ℕ → Bool` under `fairCoinMeasure` is summably $\phi$-mixing. -/
theorem isSummableProcessPhiMixing_fairCoinMeasure :
    IsSummableProcessPhiMixing (coordProcess Bool) fairCoinMeasure :=
  isSummableProcessPhiMixing_iff.mpr ⟨isProcessPsiMixing_fairCoinMeasure.isProcessPhiMixing,
    summable_zero.congr fun n ↦ (phiMixingCoeff_fairCoinMeasure (Nat.succ_pos n)).symm⟩

/-- Explicit uniform lower bound `1 / 2 ≤ potentialWell fairCoinMeasure (wordCylinder w)`. -/
theorem potentialWell_fairCoinMeasure_ge_half {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    1 / 2 ≤ potentialWell fairCoinMeasure (wordCylinder w) := by
  set A := wordCylinder w; set τ := shortestReturn fairCoinMeasure A
  have hA0 := measure_wordCylinder_fairCoinMeasure_ne_zero w
  have hmp := measurePreserving_shift_of_isStationaryProcess isStationaryProcess_fairCoinMeasure
  have hone := one_sub_potentialWell_eq hmp (measurableSet_wordCylinder w) hA0
  have hinter := inter_shift_phi_suffix hmp w τ hn hn (g := τ) (by omega)
  rw [phiMixingCoeff_fairCoinMeasure (shortestReturn_pos hmp (measurableSet_wordCylinder w) hA0),
    wordSuffix_of_le w hn] at hinter
  simp only [measureReal_wordCylinder_fairCoinMeasure, pow_one, add_zero] at hinter
  have hdiv : fairCoinMeasure.real (A ∩ (shift Bool)^[τ] ⁻¹' A) / fairCoinMeasure.real A ≤ 1 / 2 :=
    (div_le_iff₀ (ENNReal.toReal_pos hA0 (measure_ne_top _ _))).mpr <| by
      dsimp only [A]; rw [← measureReal_def, measureReal_wordCylinder_fairCoinMeasure]; linarith
  dsimp only [A, τ] at hdiv ⊢; linarith

/-- Under `fairCoinMeasure`, `potentialWell fairCoinMeasure (prefixCylinder x n) → 1` a.s. -/
theorem ae_tendsto_potentialWell_one_fairCoinMeasure :
    ∀ᵐ x ∂fairCoinMeasure, Tendsto
      (fun n : ℕ ↦ potentialWell fairCoinMeasure (prefixCylinder x n)) atTop (𝓝 1) :=
  ae_tendsto_potentialWell_one isStationaryProcess_fairCoinMeasure
    isProcessPsiMixing_fairCoinMeasure.isProcessPhiMixing hatom_fairCoinMeasure

/-- Joint non-vacuity witness on `fairCoinMeasure` for `Theorem \ref{theo:positive}`. -/
theorem fairCoinMeasure_uniformPositivity_witness :
    IsStationaryProcess (coordProcess Bool) fairCoinMeasure ∧
      IsProcessPsiMixing (coordProcess Bool) fairCoinMeasure ∧
      IsSummableProcessPhiMixing (coordProcess Bool) fairCoinMeasure ∧
      (∀ b : Bool, fairCoinMeasure {y : ℕ → Bool | y 0 = b} < 1) ∧
      (∀ᵐ x ∂fairCoinMeasure, Tendsto
        (fun n : ℕ ↦ potentialWell fairCoinMeasure (prefixCylinder x n)) atTop (𝓝 1)) ∧
      (∃ ρ_ : ℝ, 0 < ρ_ ∧ ∀ n : ℕ, 1 ≤ n → ∀ w : Fin n → Bool,
        fairCoinMeasure (wordCylinder w) ≠ 0 →
        ρ_ ≤ potentialWell fairCoinMeasure (wordCylinder w)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ w : Fin n → Bool,
        1 / 2 ≤ potentialWell fairCoinMeasure (wordCylinder w)) :=
  ⟨isStationaryProcess_fairCoinMeasure, isProcessPsiMixing_fairCoinMeasure,
    isSummableProcessPhiMixing_fairCoinMeasure, hatom_fairCoinMeasure,
    ae_tendsto_potentialWell_one_fairCoinMeasure,
    exists_uniform_lower_bound_potentialWell_psi_finite isStationaryProcess_fairCoinMeasure
      isProcessPsiMixing_fairCoinMeasure hatom_fairCoinMeasure,
    fun _ hn w ↦ potentialWell_fairCoinMeasure_ge_half hn w⟩

/-! ### Dirac point-mass counterexample when single-letter non-atomicity fails -/

/-- Counterexample showing that the single-letter non-atomicity condition
`∀ a, μ {y | y 0 = a} < 1` is essential for `Lemma \ref{lemsubexp}` and
`Theorem \ref{theo:positive}`(a)–(b): for `μ = Measure.dirac (fun _ : ℕ ↦ true)` on `ℕ → Bool`,
the coordinate process is stationary, $\psi$-mixing, and summably $\phi$-mixing, yet
`¬ (∀ a : Bool, μ {y | y 0 = a} < 1)`, every all-`true` cylinder `w : Fin n → Bool` (`n ≥ 1`)
satisfies `μ.real A = 1`, `shortestReturn μ A = 1`, `potentialWell μ A = 0`, and
`μ.real A * shortestReturn μ A = 1`, refuting literal `Lemma \ref{lemsubexp}`, literal
`Theorem \ref{theo:positive}`(a), and literal `Theorem \ref{theo:positive}`(b). -/
theorem diracTrue_nonatomicity_counterexample :
    ∃ (μ : Measure (ℕ → Bool)),
      IsProbabilityMeasure μ ∧
      IsStationaryProcess (coordProcess Bool) μ ∧
      IsProcessPsiMixing (coordProcess Bool) μ ∧
      IsSummableProcessPhiMixing (coordProcess Bool) μ ∧
      ¬ (∀ a : Bool, μ {y | y 0 = a} < 1) ∧
      (∀ (n : ℕ), 1 ≤ n → let w : Fin n → Bool := fun _ ↦ true
        let A := wordCylinder w
        μ.real A = 1 ∧ shortestReturn μ A = 1 ∧ potentialWell μ A = 0 ∧
          μ.real A * (shortestReturn μ A : ℝ) = 1) ∧
      (¬ ∃ (C : ℝ), 0 < C ∧ ∃ (c : ℝ), 0 < c ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (w : Fin n → Bool),
        μ.real (wordCylinder w) ≤ C * Real.exp (-c * (n : ℝ))) ∧
      (¬ ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ potentialWell μ (prefixCylinder x n)) atTop (𝓝 1)) ∧
      (¬ ∃ (n₁ : ℕ), 1 ≤ n₁ ∧ ∃ ρ_ : ℝ, 0 < ρ_ ∧ ∀ (n : ℕ), n₁ ≤ n → ∀ (w : Fin n → Bool),
        μ (wordCylinder w) ≠ 0 → ρ_ ≤ potentialWell μ (wordCylinder w)) := by
  let x₀ : ℕ → Bool := fun _ ↦ true
  let μ : Measure (ℕ → Bool) := Measure.dirac x₀
  have hdirac := exists_dirac_isProcessPsiMixing_wordCylinder_eq_one true
  dsimp only at hdirac
  rcases hdirac with ⟨hprob, hstatX, hψX, hcyl1⟩
  have hstat : IsStationaryProcess (coordProcess Bool) μ := by
    simpa [coordProcess_def] using hstatX
  have hψ : IsProcessPsiMixing (coordProcess Bool) μ := by
    simpa [coordProcess_def] using hψX
  have hc0 : μ {x₀}ᶜ = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  have hphi_zero : ∀ k : ℕ, phiMixingCoeff (coordProcess Bool) μ k = 0 := fun k ↦ by
    refine le_antisymm (phiMixingCoeff_le_iff.mpr fun _ A B _ hA0 _ ↦ ?_)
      (phiMixingCoeff_nonneg (coordProcess Bool) μ k)
    have hxA : x₀ ∈ A := by
      by_contra hnot
      exact hA0 (measure_mono_null (Set.subset_compl_singleton_iff.mpr hnot) hc0)
    have hA1 : μ.real A = 1 := by
      refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
      have hx : (1 : ℝ) = μ.real {x₀} := by
        rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
      exact hx ▸ measureReal_mono (Set.singleton_subset_iff.mpr hxA)
    by_cases hxB : x₀ ∈ B
    · have hAB1 : μ.real (A ∩ B) = 1 := by
        refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
        have hx : (1 : ℝ) = μ.real {x₀} := by
          rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
        exact hx ▸ measureReal_mono (Set.singleton_subset_iff.mpr ⟨hxA, hxB⟩)
      have hB1 : μ.real B = 1 := by
        refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
        have hx : (1 : ℝ) = μ.real {x₀} := by
          rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
        exact hx ▸ measureReal_mono (Set.singleton_subset_iff.mpr hxB)
      simp [hAB1, hA1, hB1]
    · have hB0 : μ.real B = 0 := by
        rw [measureReal_def, measure_mono_null (Set.subset_compl_singleton_iff.mpr hxB) hc0,
          ENNReal.toReal_zero]
      have hAB0 : μ.real (A ∩ B) = 0 := by
        rw [measureReal_def, measure_mono_null
          (Set.inter_subset_right.trans (Set.subset_compl_singleton_iff.mpr hxB)) hc0,
          ENNReal.toReal_zero]
      simp [hAB0, hB0]
  have hsum_phi : IsSummableProcessPhiMixing (coordProcess Bool) μ :=
    isSummableProcessPhiMixing_iff.mpr
      ⟨hψ.isProcessPhiMixing, summable_zero.congr fun k ↦ (hphi_zero (k + 1)).symm⟩
  have hnot_atom : ¬ (∀ a : Bool, μ {y | y 0 = a} < 1) := fun h ↦ by
    have h1 := hcyl1 1
    have heq : {y : ℕ → Bool | y 0 = true} = wordCylinder (fun _ : Fin 1 ↦ true) := by
      ext y; simp [mem_wordCylinder_iff]
    have hlt := h true
    rw [heq] at hlt
    have hreal_lt : μ.real (wordCylinder (fun _ : Fin 1 ↦ true)) < 1 := by
      simpa [measureReal_def] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
    linarith
  have hconst : ∀ (n : ℕ), 1 ≤ n → let w : Fin n → Bool := fun _ ↦ true
      let A := wordCylinder w
      μ.real A = 1 ∧ shortestReturn μ A = 1 ∧ potentialWell μ A = 0 ∧
        μ.real A * (shortestReturn μ A : ℝ) = 1 := by
    intro n _ w A
    have h1 : μ.real A = 1 := hcyl1 n
    have htriv := recurrence_trivial_of_not_measureReal_lt_one hstat
      (measurableSet_wordCylinder w) (by linarith)
    refine ⟨h1, htriv.2.1, htriv.2.2.1, ?_⟩
    rw [h1, htriv.2.1, Nat.cast_one, mul_one]
  have hno_subexp : ¬ ∃ (C : ℝ), 0 < C ∧ ∃ (c : ℝ), 0 < c ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (w : Fin n → Bool), μ.real (wordCylinder w) ≤ C * Real.exp (-c * (n : ℝ)) := by
    rintro ⟨C, _, c, hc, hbd⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_order.1 (tendsto_mul_exp_neg C c hc)).2 1 zero_lt_one)
    have h1 := hbd (max N 1) (le_max_right N 1) (fun _ ↦ true)
    have h2 := hN (max N 1) (le_max_left N 1)
    rw [hcyl1 (max N 1)] at h1
    linarith
  have hno_ae : ¬ ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ potentialWell μ (prefixCylinder x n))
      atTop (𝓝 1) := by
    intro hae
    have hx₀_tend : Tendsto (fun n : ℕ ↦ potentialWell μ (prefixCylinder x₀ n)) atTop (𝓝 1) := by
      by_contra hnot
      have h0 : μ {x | ¬ Tendsto (fun n : ℕ ↦ potentialWell μ (prefixCylinder x n))
          atTop (𝓝 1)} = 0 := ae_iff.mp hae
      have h1 : μ {x₀} = 1 := by rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
      have hle : μ {x₀} ≤ μ {x | ¬ Tendsto (fun n : ℕ ↦ potentialWell μ (prefixCylinder x n))
          atTop (𝓝 1)} := measure_mono (Set.singleton_subset_iff.mpr hnot)
      rw [h1, h0] at hle
      exact one_ne_zero (le_antisymm hle bot_le)
    have hx₀_zero : Tendsto (fun n : ℕ ↦ potentialWell μ (prefixCylinder x₀ n)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only
      rw [← wordCylinder_eq_prefixCylinder]
      exact (hconst n hn).2.2.1.symm
    exact zero_ne_one (tendsto_nhds_unique hx₀_zero hx₀_tend)
  have hno_ulb : ¬ ∃ (n₁ : ℕ), 1 ≤ n₁ ∧ ∃ ρ_ : ℝ, 0 < ρ_ ∧ ∀ (n : ℕ), n₁ ≤ n →
      ∀ (w : Fin n → Bool), μ (wordCylinder w) ≠ 0 → ρ_ ≤ potentialWell μ (wordCylinder w) := by
    rintro ⟨n₁, hn₁, ρ_, hρ_, hbd⟩
    let w : Fin n₁ → Bool := fun _ ↦ true
    have hA0 : μ (wordCylinder w) ≠ 0 := fun h0 ↦ by
      have h1 : μ.real (wordCylinder w) = 1 := hcyl1 n₁
      rw [measureReal_def, h0, ENNReal.toReal_zero] at h1
      exact one_ne_zero h1.symm
    have h0 : potentialWell μ (wordCylinder w) = 0 := (hconst n₁ hn₁).2.2.1
    have hle := hbd n₁ le_rfl w hA0
    linarith
  exact ⟨μ, hprob, hstat, hψ, hsum_phi, hnot_atom, hconst, hno_subexp, hno_ae, hno_ulb⟩

end Papers.arxiv_2101_12381
end
