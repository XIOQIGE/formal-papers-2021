module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Karl H.
   Johansson, Branka Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of
   Multiple Systems over Multiple Markov Fading Channels", arXiv:2104.04181 (v3),
   https://arxiv.org/abs/2104.04181. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04181.Necessity
public import Papers.arxiv_2104_04181.Sufficiency

import Papers.arxiv_2104_04181.MatrixPrelims

universe u

/-!
# Multiple Wireless Sensors with Independent Markov Channels Extension (Section IV-D)

Formalizes Section IV-D of the earlier `v1` preprint (`v1 Section IV-D`, `v1 Theorem 5`,
`Remark 7`, `v1` L1149–1153):

1. **Joint channel & closed-loop dynamics**: `JointCh`, `jointChannelPMF`,
   `jointChannelPMF_marginal_coord`, `MultiSensorPolicy`, `multiSensorOutcomePMF`,
   `multiSensorStepPMF`, `multiSensorKernel`, `multiSensorLaw`, `multiSensorDist`,
   `multiSensorStepTraceMSE`, `multiSensorAvgMSE`, `IsMultiSensorStableUnder`,
   `isMultiSensorStableUnder_iff_sum_lt_top`, `IsMultiSensorStabilizable`,
   `IsMultiSensorStabilizableAt`, `IsMultiSensorStabilizable.stabilizableAt`.
2. **`v1` Theorem 5**: necessity of
   $\max_{1 \le n \le N} \rho(\mathbf{A}_n)^2 \lambda^{(n)}_\infty < 1$
   (`theorem_5_necessity_at`, `theorem_5_necessity_of_stabilizableAt`, `theorem_5_necessity`,
   `theorem_5_necessity_forall`) and sufficiency of
   $\rho_{\max}^2 \max_{1 \le n \le N} \lambda^{(n)}_\infty < 1$ via sensor-dependent periodic
   persistent serial scheduling (`theorem_5_sufficiency`).
3. **Remark 7 (`v1` L1149–1153)**: equivalence of the necessary and sufficient
   conditions when all sensors share identical system spectral radius
   $\rho(\mathbf{A}_1) = \cdots = \rho(\mathbf{A}_N)$ (`remark_7_cond_iff`,
   `remark_7_equal_radii`, `remark_7_equal_radii_at`).

## Source notes

Formalizes Section IV-D of the earlier `v1` preprint (omitted in `v3`); see `README.md` for details.
-/

public section

namespace Papers.arxiv_2104_04181

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section MultiSensorChainHelpers

private lemma ms_aoi_shift_indicator_eq {N : ℕ} {Ω : Type*} (n₀ : Fin N) (a k : ℕ) :
    (fun st' : (Fin N → ℕ) × Ω ↦ if st'.1 n₀ = a + (k + 1) then (1 : ℝ≥0∞) else 0) =
    fun st' ↦ if st'.1 n₀ = (a + 1) + k then (1 : ℝ≥0∞) else 0 := by
  ext st'; congr 1; exact propext (by omega)

private lemma ms_mem_support_iteratedPMF_aoi_props {N : ℕ} {Ω : Type*}
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω))
    (hstep_aoi : ∀ st st', st' ∈ (step st).support → ∀ i, st'.1 i = 1 ∨ st'.1 i = st.1 i + 1)
    (st₀ : (Fin N → ℕ) × Ω) (n₀ : Fin N) (t : ℕ)
    {st : (Fin N → ℕ) × Ω} (hmem : st ∈ (iteratedPMF step (PMF.pure st₀) t).support) :
    (st.1 n₀ = st₀.1 n₀ + t ∨ st.1 n₀ ≤ t) ∧ ((∀ i, 1 ≤ st₀.1 i) → ∀ i, 1 ≤ st.1 i) := by
  induction t generalizing st with
  | zero =>
    rw [iteratedPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact ⟨Or.inl rfl, fun h ↦ h⟩
  | succ t ih =>
    rw [iteratedPMF_succ, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st₁, hmem₁, hstep⟩ := hmem; obtain ⟨hprop₁, hpos₁⟩ := ih hmem₁
    have haoi := hstep_aoi st₁ st hstep
    refine ⟨?_, fun h0 i ↦ ?_⟩
    · rcases haoi n₀ with h1 | hinc
      · exact Or.inr (by omega)
      · rcases hprop₁ with h_no | h_le <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · have hi := hpos₁ h0 i; rcases haoi i with h1 | hinc <;> omega

private lemma ms_geom_conv_bound {θ r : ℝ} (hθ_nn : 0 ≤ θ) (hθr : θ < r) (k : ℕ) :
    ∑ j ∈ Finset.range k, θ ^ j * r ^ (k - 1 - j) ≤ r ^ k / (r - θ) := by
  rw [le_div_iff₀ (sub_pos.mpr hθr)]
  have htel : (∑ j ∈ Finset.range k, θ ^ j * r ^ (k - 1 - j)) * (r - θ) = r ^ k - θ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ x ∈ Finset.range k, θ ^ x * r ^ (k + 1 - 1 - x) =
          r * ∑ x ∈ Finset.range k, θ ^ x * r ^ (k - 1 - x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxk := Finset.mem_range.mp hx
        rw [show k + 1 - 1 - x = (k - 1 - x) + 1 by omega, pow_succ]; ring
      rw [hsplit, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one, add_mul, mul_assoc, ih,
        pow_succ, pow_succ]; ring
  rw [htel]; exact sub_le_self _ (pow_nonneg hθ_nn k)

private lemma ms_pmf_map_const {α β : Type*} (μ : PMF α) (c : β) :
    μ.map (fun _ ↦ c) = PMF.pure c := by
  ext y; rw [PMF.map_apply, PMF.pure_apply]; by_cases hy : y = c
  · subst hy; simp
  · simp [hy]

private lemma ms_sum_pmf_bool_coord {N : ℕ} (μ : PMF (Fin N → Bool)) (n : Fin N) (h : Bool → ℝ≥0∞) :
    (∑ γ : Fin N → Bool, μ γ * h (γ n)) =
      (∑ γ : Fin N → Bool, if γ n = true then μ γ else 0) * h true +
      (∑ γ : Fin N → Bool, if γ n = false then μ γ else 0) * h false := by
  have hpoint : ∀ γ : Fin N → Bool, μ γ * h (γ n) =
      (if γ n = true then μ γ else 0) * h true + (if γ n = false then μ γ else 0) * h false :=
    fun γ ↦ by cases hγ : γ n <;> simp
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_mul]

private noncomputable def msStepTraceMSE {N : ℕ} {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {l r : Type*} [Fintype l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω)) (μ₀ : PMF ((Fin N → ℕ) × Ω))
    (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (traceErr p ((ω t).1 n))
    ∂(TauCeti.Probability.markovChainLaw μ₀.toMeasure (Kernel.ofPMF step))

private noncomputable def msAvgMSE {N : ℕ} {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {l r : Type*} [Fintype l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω)) (μ₀ : PMF ((Fin N → ℕ) × Ω))
    (p : DiscreteLTI l r) (n : Fin N) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℕ ↦ (∑ t ∈ Finset.range T, msStepTraceMSE step μ₀ p n t) / (T : ℝ≥0∞)) Filter.atTop

private lemma msAvgMSE_le_of_stepTraceMSE_le {N : ℕ} {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {l r : Type*} [Fintype l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω)) (μ₀ : PMF ((Fin N → ℕ) × Ω))
    (p : DiscreteLTI l r) (n : Fin N) (B : ℝ)
    (hle : ∀ t : ℕ, msStepTraceMSE step μ₀ p n t ≤ ENNReal.ofReal B) :
    msAvgMSE step μ₀ p n ≤ ENNReal.ofReal B := by
  rw [msAvgMSE]; refine (Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩))
    |>.trans_eq (Filter.limsup_const _)
  calc (∑ t ∈ Finset.range T, msStepTraceMSE step μ₀ p n t) / (T : ℝ≥0∞)
      ≤ ((T : ℝ≥0∞) * ENNReal.ofReal B) / (T : ℝ≥0∞) :=
        ENNReal.div_le_div_right ((Finset.sum_le_sum fun t _ ↦ hle t).trans_eq (by simp)) _
    _ = ENNReal.ofReal B := by
        rw [mul_comm, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top T)]

private lemma msAvgMSE_eq_top_of_tendsto_atTop {N : ℕ} {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {l r : Type*} [Fintype l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω)) (μ₀ : PMF ((Fin N → ℕ) × Ω))
    (p : DiscreteLTI l r) (n : Fin N)
    (hdiv : ∀ C : ℝ, ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ENNReal.ofReal C ≤ msStepTraceMSE step μ₀ p n t) :
    msAvgMSE step μ₀ p n = ⊤ := by
  rw [msAvgMSE, eq_top_iff]; refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, hr_lt⟩ := exists_gt (a.toReal)
  have har : a < ENNReal.ofReal (max r 0 + 1) := (ENNReal.ofReal_toReal (ne_top_of_lt ha)).symm
    |>.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [le_max_left r 0]))
  let K : ℝ := 2 * (max r 0 + 1); obtain ⟨t₀, ht₀⟩ := hdiv K
  have hev : ∀ᶠ T in Filter.atTop, ENNReal.ofReal (max r 0 + 1) ≤
      (∑ t ∈ Finset.range T, msStepTraceMSE step μ₀ p n t) / (T : ℝ≥0∞) := by
    rw [Filter.eventually_atTop]; refine ⟨2 * t₀ + 2, fun T hT ↦ ?_⟩
    have hsum_ge : ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K ≤
        ∑ t ∈ Finset.range T, msStepTraceMSE step μ₀ p n t :=
      ((by simp [Nat.card_Ico] : ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K =
        ∑ _t ∈ Finset.Ico t₀ T, ENNReal.ofReal K).trans_le
        (Finset.sum_le_sum fun t ht ↦ ht₀ t (Finset.mem_Ico.mp ht).1)).trans
        (Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
    have hhalf : (T : ℝ≥0∞) * ENNReal.ofReal (max r 0 + 1) ≤
        ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg T), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (2 * t₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 * t₀ ≤ T)
      rw [Nat.cast_sub (by omega)]; dsimp only [K]; nlinarith [le_max_right r 0]
    exact (by rw [mul_comm, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top T)] : ENNReal.ofReal (max r 0 + 1) =
        ((T : ℝ≥0∞) * ENNReal.ofReal (max r 0 + 1)) / (T : ℝ≥0∞)).trans_le
      (ENNReal.div_le_div_right (hhalf.trans hsum_ge) _)
  exact har.trans_le (Filter.le_limsup_of_frequently_le hev.frequently)

private lemma msStepTraceMSE_le_of_perronRoot_lt_one {N : ℕ} {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {l r : Type*} [Fintype l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω)) (μ₀ : PMF ((Fin N → ℕ) × Ω))
    (p : DiscreteLTI l r) (n : Fin N) (hlt : perronRoot p.matA < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, msStepTraceMSE step μ₀ p n t ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB_nn, hB⟩ := traceErr_uniform_bound_of_perronRoot_lt_one p hlt
  refine ⟨B, hB_nn, fun t ↦ ?_⟩
  rw [msStepTraceMSE, lintegral_markovChainLaw_eval_ofPMF step μ₀
    (fun st ↦ ENNReal.ofReal (traceErr p (st.1 n))) t, lintegral_toMeasure_eq_tsum]
  exact (tsum_le_tsum fun st : (Fin N → ℕ) × Ω ↦
    mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hB (st.1 n))) (by positivity)).trans_eq
    (by rw [ENNReal.tsum_mul_right, (iteratedPMF step μ₀ t).tsum_coe, one_mul])

private lemma msStepTraceMSE_le_of_geometric_tail {N : ℕ} [NeZero N] {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {l r : Type*} [Fintype l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω))
    (hstep_aoi : ∀ st st', st' ∈ (step st).support → ∀ i, st'.1 i = 1 ∨ st'.1 i = st.1 i + 1)
    {K_N r_geom : ℝ} (hKN_pos : 0 < K_N) (hr_nn : 0 ≤ r_geom)
    (p : DiscreteLTI l r) (n : Fin N) (hge : 1 ≤ perronRoot p.matA)
    (hprod_lt : r_geom * perronRoot p.matA ^ 2 < 1)
    (hno_reset : ∀ (k : ℕ) (st : (Fin N → ℕ) × Ω), (∀ i, 1 ≤ st.1 i) → turnsLeft st.1 n ≤ N →
      ∫⁻ st', (if st'.1 n = st.1 n + k then 1 else 0)
        ∂(iteratedPMF step (PMF.pure st) k).toMeasure ≤ ENNReal.ofReal (K_N * r_geom ^ k))
    (φ₀ : Fin N → ℕ) (hpos₀ : ∀ i, 1 ≤ φ₀ i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s₀ : Ω) (t : ℕ),
      msStepTraceMSE step (PMF.pure (φ₀, s₀)) p n t ≤ ENNReal.ofReal B := by
  let r' : ℝ := max r_geom (1 / (2 * (perronRoot p.matA ^ 2 + 1)))
  have hr'_pos : 0 < r' := by dsimp only [r']; positivity
  have hprod'_lt : r' * perronRoot p.matA ^ 2 < 1 := by
    have hhalf : (1 / (2 * (perronRoot p.matA ^ 2 + 1))) * perronRoot p.matA ^ 2 < 1 := by
      have hden : 0 < 2 * (perronRoot p.matA ^ 2 + 1) := by positivity
      rw [one_div, inv_mul_lt_iff₀ hden]; linarith
    dsimp only [r']; rcases le_total r_geom (1 / (2 * (perronRoot p.matA ^ 2 + 1))) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hno_reset' : ∀ (k : ℕ) (st : (Fin N → ℕ) × Ω), (∀ i, 1 ≤ st.1 i) → turnsLeft st.1 n ≤ N →
      ∫⁻ st', (if st'.1 n = st.1 n + k then 1 else 0)
        ∂(iteratedPMF step (PMF.pure st) k).toMeasure ≤ ENNReal.ofReal (K_N * r' ^ k) :=
    fun k st hp ht ↦ (hno_reset k st hp ht).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn (le_max_left _ _) k) hKN_pos.le))
  let ε : ℝ := (1 / r' - perronRoot p.matA ^ 2) / 2
  have hε_pos : 0 < ε := by
    have h1 := (lt_div_iff₀ hr'_pos).mpr (mul_comm r' _ ▸ hprod'_lt); dsimp only [ε]; linarith
  obtain ⟨κ, _, htrace_le⟩ := lemma_c_upper_of_one_le_perronRoot p hge hε_pos
  let q : ℝ := r' * (perronRoot p.matA ^ 2 + ε)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    have : r' * (perronRoot p.matA ^ 2 + (1 / r' - perronRoot p.matA ^ 2) / 2) =
        (r' * perronRoot p.matA ^ 2 + 1) / 2 := by field_simp [hr'_pos.ne']; ring
    dsimp only [q, ε]; linarith
  let C_init : ℝ := (perronRoot p.matA ^ 2 + ε) ^ (φ₀ n)
  let B : ℝ := K_N * κ * C_init + K_N * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)
  refine ⟨B, by positivity, fun s₀ t ↦ ?_⟩
  rw [msStepTraceMSE,
    lintegral_markovChainLaw_eval_ofPMF step (PMF.pure (φ₀, s₀))
      (fun st ↦ ENNReal.ofReal (traceErr p (st.1 n))) t, lintegral_toMeasure_eq_tsum]
  let μ_t := iteratedPMF step (PMF.pure (φ₀, s₀)) t
  have hsum1 : (∑' st : (Fin N → ℕ) × Ω, μ_t st * ENNReal.ofReal (traceErr p (st.1 n))) ≤
      (∑' st : (Fin N → ℕ) × Ω, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
        ENNReal.ofReal (traceErr p (φ₀ n + t)) +
      ∑ k ∈ Finset.range t,
        (∑' st : (Fin N → ℕ) × Ω, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
          ENNReal.ofReal (traceErr p (k + 1)) := by
    have hpoint : ∀ st : (Fin N → ℕ) × Ω, μ_t st * ENNReal.ofReal (traceErr p (st.1 n)) ≤
        μ_t st * (if st.1 n = φ₀ n + t then 1 else 0) * ENNReal.ofReal (traceErr p (φ₀ n + t)) +
        ∑ k ∈ Finset.range t,
          μ_t st * (if st.1 n = k + 1 then 1 else 0) * ENNReal.ofReal (traceErr p (k + 1)) := by
      intro st; by_cases h0 : μ_t st = 0
      · simp [h0]
      · have hprops := ms_mem_support_iteratedPMF_aoi_props step hstep_aoi (φ₀, s₀) n t
          ((PMF.mem_support_iff _ _).mpr h0)
        have hdecomp : ENNReal.ofReal (traceErr p (st.1 n)) ≤
            (if st.1 n = φ₀ n + t then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (traceErr p (φ₀ n + t)) +
            ∑ k ∈ Finset.range t,
              (if st.1 n = k + 1 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (traceErr p (k + 1)) := by
          rcases hprops.1 with h_no | h_le
          · rw [h_no]; simp
          · have hst_pos := hprops.2 hpos₀ n
            have hsingle := Finset.single_le_sum
              (f := fun k : ℕ ↦ (if st.1 n = k + 1 then (1 : ℝ≥0∞) else 0) *
                ENNReal.ofReal (traceErr p (k + 1)))
              (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega : st.1 n - 1 < t))
            have hidx : st.1 n - 1 + 1 = st.1 n := by omega
            simp only [hidx, ↓reduceIte, one_mul] at hsingle
            exact hsingle.trans (le_add_of_nonneg_left (by positivity))
        calc μ_t st * ENNReal.ofReal (traceErr p (st.1 n))
            ≤ μ_t st * _ := mul_le_mul_of_nonneg_left hdecomp (by positivity)
          _ = _ := by rw [mul_add, Finset.mul_sum]; simp_rw [mul_assoc]
    calc ∑' st, μ_t st * ENNReal.ofReal (traceErr p (st.1 n))
        ≤ ∑' st, _ := tsum_le_tsum hpoint
      _ = _ := by
          rw [tsum_add, ENNReal.tsum_mul_right,
            Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.tsum_mul_right
  have hprob_no : (∑' st : (Fin N → ℕ) × Ω, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) ≤
      ENNReal.ofReal (K_N * r' ^ t) := by
    rw [← lintegral_toMeasure_eq_tsum]; exact hno_reset' t (φ₀, s₀) hpos₀ (turnsLeft_lt φ₀ n).le
  have hprob_eq : ∀ k ∈ Finset.range t,
      (∑' st : (Fin N → ℕ) × Ω, μ_t st * (if st.1 n = k + 1 then 1 else 0)) ≤
      ENNReal.ofReal (K_N * r' ^ k) := by
    intro k hk; have hkt := Finset.mem_range.mp hk
    rw [← lintegral_toMeasure_eq_tsum]; dsimp only [μ_t]
    rw [show t = (t - k) + k by omega, iteratedPMF_add, lintegral_toMeasure_bind]
    calc ∑' st, iteratedPMF step (PMF.pure (φ₀, s₀)) (t - k) st *
          ∫⁻ st', (if st'.1 n = k + 1 then 1 else 0) ∂(iteratedPMF step (PMF.pure st) k).toMeasure
        ≤ ∑' st, iteratedPMF step (PMF.pure (φ₀, s₀)) (t - k) st *
            ENNReal.ofReal (K_N * r' ^ k) := by
          refine tsum_le_tsum fun st ↦ ?_
          by_cases h0 : iteratedPMF step (PMF.pure (φ₀, s₀)) (t - k) st = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hst_pos := (ms_mem_support_iteratedPMF_aoi_props step hstep_aoi (φ₀, s₀) n
              (t - k) ((PMF.mem_support_iff _ _).mpr h0)).2 hpos₀
            have hind_le : (∫⁻ st', (if st'.1 n = k + 1 then 1 else 0)
                  ∂(iteratedPMF step (PMF.pure st) k).toMeasure) ≤
                ∫⁻ st', (if st'.1 n = st.1 n + k then 1 else 0)
                  ∂(iteratedPMF step (PMF.pure st) k).toMeasure := by
              rw [lintegral_toMeasure_eq_tsum, lintegral_toMeasure_eq_tsum]
              refine tsum_le_tsum fun st' ↦ ?_
              by_cases h0' : iteratedPMF step (PMF.pure st) k st' = 0
              · simp [h0']
              · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hprop := (ms_mem_support_iteratedPMF_aoi_props step hstep_aoi st n k
                  ((PMF.mem_support_iff _ _).mpr h0')).1
                by_cases h1 : st'.1 n = k + 1
                · have hn_ge := hst_pos n; rcases hprop with heq | hle
                  · rw [ite_eq_left h1, ite_eq_left heq]
                  · omega
                · simp [h1]
            exact hind_le.trans (hno_reset' k st hst_pos (turnsLeft_lt st.1 n).le)
      _ = ENNReal.ofReal (K_N * r' ^ k) := by
          rw [ENNReal.tsum_mul_right,
            (iteratedPMF step (PMF.pure (φ₀, s₀)) (t - k)).tsum_coe, one_mul]
  have hterm_no : (∑' st : (Fin N → ℕ) × Ω, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
      ENNReal.ofReal (traceErr p (φ₀ n + t)) ≤ ENNReal.ofReal (K_N * κ * C_init * q ^ t) :=
    (mul_le_mul' hprob_no (ENNReal.ofReal_le_ofReal (htrace_le (φ₀ n + t)).le)).trans_eq (by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      dsimp only [q, C_init]; rw [pow_add, mul_pow]; ring)
  have hgeom_sum : ∑ k ∈ Finset.range t, K_N * κ * (perronRoot p.matA ^ 2 + ε) * q ^ k ≤
      K_N * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q) := by
    rw [← Finset.mul_sum, div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [geom_sum_eq hq_lt.ne, show (q ^ t - 1) / (q - 1) = (1 - q ^ t) / (1 - q) by
      rw [← neg_sub 1 (q ^ t), ← neg_sub 1 q, neg_div_neg_eq], ← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_nn t)) (sub_pos.mpr hq_lt).le
  have hterm_sum : (∑ k ∈ Finset.range t,
        (∑' st : (Fin N → ℕ) × Ω, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
          ENNReal.ofReal (traceErr p (k + 1))) ≤
      ENNReal.ofReal (K_N * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) :=
    calc _ ≤ ∑ k ∈ Finset.range t, ENNReal.ofReal (K_N * r' ^ k) *
            ENNReal.ofReal (κ * (perronRoot p.matA ^ 2 + ε) ^ (k + 1)) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul' (hprob_eq k hk) (ENNReal.ofReal_le_ofReal (htrace_le (k + 1)).le)
      _ = ENNReal.ofReal (∑ k ∈ Finset.range t, K_N * κ * (perronRoot p.matA ^ 2 + ε) * q ^ k) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          dsimp only [q]; rw [pow_succ, mul_pow]; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hgeom_sum
  have hqt_le_one : K_N * κ * C_init * q ^ t ≤ K_N * κ * C_init * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ hq_nn hq_lt.le) (by positivity)
  calc _ ≤ ENNReal.ofReal (K_N * κ * C_init * q ^ t +
          K_N * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        exact hsum1.trans (add_le_add hterm_no hterm_sum)
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by dsimp only [B]; linarith)

private lemma msAvgMSE_eq_top_of_bellman_bound {N M₀ : ℕ} [NeZero M₀]
    {Ω S₀ : Type*} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype S₀] [DecidableEq S₀] [Nonempty S₀]
    {l r : Type*} [Fintype l] [Nonempty l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω))
    (hstep_aoi : ∀ st st', st' ∈ (step st).support → ∀ i, st'.1 i = 1 ∨ st'.1 i = st.1 i + 1)
    (ch₀ : MarkovFadingChannel S₀ M₀) (proj : Ω → S₀) (p : DiscreteLTI l r) (n₀ : Fin N)
    (hge : ¬ (Matrix.perronRoot p.matA ^ 2 * lambdaInf ch₀ < 1))
    (hmarg : ∀ (u : ℕ) (φ₀ : Fin N → ℕ) (s₀ : Ω),
      (iteratedPMF step (PMF.pure (φ₀, s₀)) u).map (fun st' ↦ proj st'.2) =
        iteratedPMF ch₀.channelPMF (PMF.pure (proj s₀)) u)
    (hbell : ∀ (k m : ℕ), 1 ≤ m → ∀ (φ : Fin N → ℕ) (s : Ω), m ≤ φ n₀ →
      ENNReal.ofReal ((bellmanOp ch₀)^[k] (1 : S₀ → ℝ) (proj s)) ≤
        ∫⁻ st', (if m + k ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
          ∂(iteratedPMF step (PMF.pure (φ, s)) k).toMeasure)
    (φ₀ : Fin N → ℕ) (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : Ω) :
    msAvgMSE step (PMF.pure (φ₀, s₀)) p n₀ = ⊤ := by
  classical
  have hchan : ∀ (s₁ s₂ : S₀) (u : ℕ), iteratedPMF ch₀.channelPMF (PMF.pure s₁) u s₂ =
      ENNReal.ofReal ((ch₀.transMat ^ u) s₁ s₂) := by
    intro s₁ s₂ u; induction u generalizing s₂ with
    | zero => by_cases h : s₁ = s₂ <;> simp [h, eq_comm]
    | succ u ih =>
      rw [iteratedPMF_succ, PMF.bind_apply, tsum_fintype, pow_succ, Matrix.mul_apply,
        ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg
          (pow_apply_nonneg ch₀.trans_stoch.nonneg u s₁ r) (ch₀.trans_stoch.nonneg r s₂)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ih r, MarkovFadingChannel.channelPMF_apply,
        ENNReal.ofReal_mul (pow_apply_nonneg ch₀.trans_stoch.nonneg u s₁ r)]
  obtain ⟨K₀, _, hK₀⟩ := primitive_exists_pow_pos ch₀.trans_irr ch₀.trans_ap
  let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun p' : S₀ × S₀ ↦ (ch₀.transMat ^ K₀) p'.1 p'.2
  have hδ_pos : 0 < δ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p' _ ↦ hK₀ p'.1 p'.2
  have hδ_bound : ∀ u : ℕ, K₀ ≤ u → ∀ a b : S₀, δ_min ≤ (ch₀.transMat ^ u) a b := fun u hu a b ↦ by
    rw [show u = (u - K₀) + K₀ by omega, pow_add, Matrix.mul_apply]
    have hpow := ch₀.trans_stoch.pow (u - K₀)
    calc δ_min = ∑ r : S₀, (ch₀.transMat ^ (u - K₀)) a r * δ_min := by
          rw [← Finset.sum_mul, hpow.row_sum a, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun p' : S₀ × S₀ ↦ (ch₀.transMat ^ K₀) p'.1 p'.2)
            (Finset.mem_univ (r, b))) (hpow.nonneg a r)
  let rho : ℝ := Matrix.perronRoot p.matA
  have hrho_nn : 0 ≤ rho := perronRoot_nonneg _
  have hprod_ge : 1 ≤ rho ^ 2 * lambdaInf ch₀ := le_of_not_gt hge
  have hrho_sq_pos : 0 < rho ^ 2 := by
    have := lambdaInf_le_one ch₀; have := lambdaInf_nonneg ch₀
    exact lt_of_lt_of_le zero_lt_one (by nlinarith [sq_nonneg rho])
  obtain ⟨η, hη_pos, hη_sum⟩ := lemma_c_lower_sum p
  have htail : ∀ {L t : ℕ}, 1 ≤ L → K₀ + L ≤ t →
      ENNReal.ofReal (δ_min * lambdaInf ch₀ ^ L) ≤
        ∫⁻ st', (if 1 + L ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
          ∂(iteratedPMF step (PMF.pure (φ₀, s₀)) t).toMeasure := by
    intro L t hL ht; obtain ⟨iStar, hiStar⟩ := exists_state_lambdaInf_pow_le_bellmanOp ch₀ hL
    rw [show t = (t - L) + L by omega, iteratedPMF_add, lintegral_toMeasure_bind]
    have hmarg_le : ENNReal.ofReal δ_min ≤ ∑' st : (Fin N → ℕ) × Ω,
        if proj st.2 = iStar then iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L) st else 0 := by
      have hmap_eq : ((iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L)).map
          (fun st' ↦ proj st'.2)) iStar = ∑' st : (Fin N → ℕ) × Ω,
          if proj st.2 = iStar then iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L) st else 0 := by
        rw [PMF.map_apply]; refine tsum_congr fun st ↦ ?_
        by_cases h : iStar = proj st.2 <;> simp [h, eq_comm]
      rw [← hmap_eq, hmarg, hchan]
      exact ENNReal.ofReal_le_ofReal (hδ_bound (t - L) (by omega) (proj s₀) iStar)
    calc ENNReal.ofReal (δ_min * lambdaInf ch₀ ^ L)
        = ENNReal.ofReal δ_min * ENNReal.ofReal (lambdaInf ch₀ ^ L) := ENNReal.ofReal_mul hδ_pos.le
      _ ≤ _ := mul_le_mul_left hmarg_le _
      _ = ∑' st, (if proj st.2 = iStar then iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L) st *
            ENNReal.ofReal (lambdaInf ch₀ ^ L) else 0) := by
          rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun st ↦ ?_
          by_cases h : proj st.2 = iStar <;> simp [h]
      _ ≤ _ := by
          refine tsum_le_tsum fun st ↦ ?_
          by_cases hst_eq : proj st.2 = iStar
          · simp only [hst_eq, ↓reduceIte]
            by_cases hprob : iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L) st = 0
            · simp [hprob]
            · have haoi := (ms_mem_support_iteratedPMF_aoi_props step hstep_aoi (φ₀, s₀) n₀
                (t - L) ((PMF.mem_support_iff _ _).mpr hprob)).2 hφ₀ n₀
              have hbell' : ENNReal.ofReal (lambdaInf ch₀ ^ L) ≤
                  ENNReal.ofReal ((bellmanOp ch₀)^[L] (1 : S₀ → ℝ) (proj st.2)) := by
                simpa only [hst_eq] using ENNReal.ofReal_le_ofReal hiStar
              exact mul_le_mul_right (hbell'.trans (hbell L 1 le_rfl st.1 st.2 haoi)) _
          · simp [hst_eq]
  refine msAvgMSE_eq_top_of_tendsto_atTop step (PMF.pure (φ₀, s₀)) p n₀ fun C ↦ ?_
  obtain ⟨T, hT⟩ := exists_nat_ge (max C 0 * rho ^ 2 / (η * δ_min))
  refine ⟨K₀ + T, fun t ht ↦ ?_⟩
  let μt : Measure ((Fin N → ℕ) × Ω) := (iteratedPMF step (PMF.pure (φ₀, s₀)) t).toMeasure
  have hsum_int : ∀ (s : Finset ℕ) (f : ℕ → ((Fin N → ℕ) × Ω) → ℝ≥0∞),
      (∫⁻ x, ∑ i ∈ s, f i x ∂μt) = ∑ i ∈ s, ∫⁻ x, f i x ∂μt := fun s f ↦ by
    classical
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]; rw [lintegral_add_left (measurable_of_countable _), ih]
  have hint_le : (∑ L ∈ Finset.Ico 1 (T + 1),
        ∫⁻ st, ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)) ∂μt) ≤
      ENNReal.ofReal (rho ^ 2) * msStepTraceMSE step (PMF.pure (φ₀, s₀)) p n₀ t := by
    rw [← hsum_int, msStepTraceMSE, lintegral_markovChainLaw_eval_ofPMF step (PMF.pure (φ₀, s₀))
      (fun st ↦ ENNReal.ofReal (traceErr p (st.1 n₀))) t,
      ← lintegral_const_mul _ (measurable_of_countable _)]
    refine lintegral_mono fun st ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun L _ ↦ by
      by_cases h : 1 + L ≤ st.1 n₀ <;> simp only [h, ↓reduceIte, mul_zero] <;> positivity),
      ← Finset.mul_sum, ← ENNReal.ofReal_mul hrho_sq_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub_sum : (∑ L ∈ Finset.Ico 1 (T + 1), if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0) ≤
        rho ^ 2 * ∑ k ∈ Finset.range (st.1 n₀), rho ^ (2 * k) := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      let f : ℕ → ℕ := fun L ↦ L - 1
      refine Finset.sum_le_sum_of_injOn f
        (fun L₁ h₁ L₂ h₂ heq ↦ by
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
          dsimp only [f] at heq; omega)
        (Finset.image_subset_iff.mpr fun L hL ↦ by
          rw [Finset.mem_filter, Finset.mem_Ico] at hL; rw [Finset.mem_range]
          dsimp only [f]; omega)
        (fun L hL ↦ by
          rw [Finset.mem_filter, Finset.mem_Ico] at hL; dsimp only [f]
          rw [show 2 * L = 2 + 2 * (L - 1) by omega, pow_add])
        (fun k _ _ ↦ mul_nonneg (sq_nonneg rho) (pow_nonneg hrho_nn (2 * k)))
    calc η * (∑ L ∈ Finset.Ico 1 (T + 1), if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)
        ≤ rho ^ 2 * (η * ∑ k ∈ Finset.range (st.1 n₀), rho ^ (2 * k)) := by
          linarith [mul_le_mul_of_nonneg_left hsub_sum hη_pos.le]
      _ ≤ rho ^ 2 * traceErr p (st.1 n₀) :=
          mul_le_mul_of_nonneg_left (hη_sum (st.1 n₀)) hrho_sq_pos.le
  have hterm_ge : ∀ L ∈ Finset.Ico 1 (T + 1), ENNReal.ofReal (η * δ_min) ≤
        ∫⁻ st, ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)) ∂μt := by
    intro L hL; have hL_ge := (Finset.mem_Ico.mp hL).1; have hL_lt := (Finset.mem_Ico.mp hL).2
    have hpow_ge : 1 ≤ rho ^ (2 * L) * lambdaInf ch₀ ^ L := by
      calc (1 : ℝ) = 1 ^ L := (one_pow L).symm
        _ ≤ (rho ^ 2 * lambdaInf ch₀) ^ L := pow_le_pow_left₀ zero_le_one hprod_ge L
        _ = rho ^ (2 * L) * lambdaInf ch₀ ^ L := by rw [mul_pow, ← pow_mul]
    simp_rw [show ∀ st : (Fin N → ℕ) × Ω,
        ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)) =
          ENNReal.ofReal (η * rho ^ (2 * L)) * (if 1 + L ≤ st.1 n₀ then (1 : ℝ≥0∞) else 0) by
      intro st; by_cases h : 1 + L ≤ st.1 n₀ <;> simp [h]]
    rw [lintegral_const_mul _ (measurable_of_countable _)]
    calc ENNReal.ofReal (η * δ_min)
        ≤ ENNReal.ofReal ((η * rho ^ (2 * L)) * (δ_min * lambdaInf ch₀ ^ L)) :=
          ENNReal.ofReal_le_ofReal (by
            linarith [mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ η * δ_min by positivity)])
      _ = ENNReal.ofReal (η * rho ^ (2 * L)) * ENNReal.ofReal (δ_min * lambdaInf ch₀ ^ L) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := mul_le_mul_right (htail hL_ge (by omega : K₀ + L ≤ t)) _
  have hT_bound : ENNReal.ofReal (C * rho ^ 2) ≤
      ENNReal.ofReal (rho ^ 2) * msStepTraceMSE step (PMF.pure (φ₀, s₀)) p n₀ t := by
    have h2 := (div_le_iff₀ (by positivity)).mp hT
    calc ENNReal.ofReal (C * rho ^ 2)
        ≤ ENNReal.ofReal ((T : ℝ) * (η * δ_min)) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [le_max_left C 0, le_max_right C 0])
      _ = ∑ _L ∈ Finset.Ico 1 (T + 1), ENNReal.ofReal (η * δ_min) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast]; simp [Nat.card_Ico]
      _ ≤ _ := (Finset.sum_le_sum hterm_ge).trans hint_le
  rw [ENNReal.ofReal_mul' hrho_sq_pos.le, mul_comm (ENNReal.ofReal C)] at hT_bound
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hrho_sq_pos).ne'
    ENNReal.ofReal_ne_top).mp hT_bound

end MultiSensorChainHelpers

section MultiSensorSerialTail

private def multiTurnPhase {N : ℕ} [NeZero N] (L : ℕ) (hL : 0 < L) (φ : Fin N → ℕ) : Fin L :=
  have _ : NeZero L := ⟨hL.ne'⟩; turnPhase L φ

private lemma multiTurnPhase_add_one {N : ℕ} [NeZero N] (L : ℕ) (hL : 0 < L) {φ : Fin N → ℕ}
    (hpos : ∀ i, 1 ≤ φ i) :
    multiTurnPhase L hL (fun i ↦ φ i + 1) =
      ⟨((multiTurnPhase L hL φ).1 + 1) % L, Nat.mod_lt _ hL⟩ := by
  let _ : NeZero L := ⟨hL.ne'⟩; exact turnPhase_add_one L hpos

private def multiNoResetRowSum {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} (hL : 0 < L)
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M))
    (k : ℕ) (r : Fin L) (s : S) : ℝ :=
  have _ : NeZero L := ⟨hL.ne'⟩; noResetRowSum ch vSeq k r s

private lemma multiNoResetRowSum_zero {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} (hL : 0 < L)
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) (r : Fin L) (s : S) :
    multiNoResetRowSum hL ch vSeq 0 r s = 1 := by
  let _ : NeZero L := ⟨hL.ne'⟩; exact noResetRowSum_zero ch vSeq r s

private lemma multiNoResetRowSum_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ}
    (hL : 0 < L) (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M))
    (k : ℕ) (r : Fin L) (s : S) : 0 ≤ multiNoResetRowSum hL ch vSeq k r s := by
  let _ : NeZero L := ⟨hL.ne'⟩; exact noResetRowSum_nonneg ch vSeq k r s

private lemma multiNoResetRowSum_succ {S : Type*} [Fintype S] [DecidableEq S] {M L : ℕ} (hL : 0 < L)
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M))
    (k : ℕ) (r : Fin L) (s : S) :
    multiNoResetRowSum hL ch vSeq (k + 1) r s =
      ∑ s_cur : S, ch.transMat s s_cur * ch.dropProb s_cur (vSeq r s) *
        multiNoResetRowSum hL ch vSeq k ⟨(r.1 + 1) % L, Nat.mod_lt _ hL⟩ s_cur := by
  let _ : NeZero L := ⟨hL.ne'⟩; exact noResetRowSum_succ ch vSeq k r s

private lemma exists_multiNoResetRowSum_le {S : Type*} [Fintype S] [DecidableEq S]
    {M L : ℕ} (hL : 0 < L) (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M))
    {θ : ℝ} (hθ_nn : 0 ≤ θ) (hperron : perronRoot (wordProduct ch vSeq) < θ ^ L) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (k : ℕ) (r : Fin L) (s : S),
      multiNoResetRowSum hL ch vSeq k r s ≤ C₀ * θ ^ k := by
  let _ : NeZero L := ⟨hL.ne'⟩; exact exists_noResetRowSum_le ch vSeq hθ_nn hperron

end MultiSensorSerialTail

section MultiWirelessSensorsModel

/-- Joint wireless channel state space across `N` independent per-sensor Markov channels. -/
abbrev JointCh {N : ℕ} (S : Fin N → Type u) : Type u := ∀ n : Fin N, S n

/-- One-step joint channel transition PMF across `N` independent per-sensor channels. -/
noncomputable def jointChannelPMF {N M : ℕ} {S : Fin N → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (s : JointCh S) : PMF (JointCh S) :=
  PMF.ofFintype (fun s' : JointCh S ↦ ∏ n : Fin N, (ch n).channelPMF (s n) (s' n)) <| by
    classical
    rw [← Fintype.prod_sum (fun (n : Fin N) (y : S n) ↦ (ch n).channelPMF (s n) y)]
    exact Finset.prod_eq_one fun n _ ↦ by
      simpa [tsum_fintype] using ((ch n).channelPMF (s n)).tsum_coe

@[simp] lemma jointChannelPMF_apply {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (s s' : JointCh S) :
    jointChannelPMF ch s s' = ∏ n : Fin N, (ch n).channelPMF (s n) (s' n) := by
  simp [jointChannelPMF]

/-- Coordinate marginal of `jointChannelPMF` onto sensor `n₀`. -/
lemma jointChannelPMF_marginal_coord {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (s : JointCh S)
    (n₀ : Fin N) (y : S n₀) :
    (∑ s' : JointCh S, if s' n₀ = y then jointChannelPMF ch s s' else 0) =
      (ch n₀).channelPMF (s n₀) y := by
  classical
  let w : (n : Fin N) → S n → ℝ≥0∞ := fun n z ↦
    if h : n = n₀ then (if z = h ▸ y then (ch n).channelPMF (s n) z else 0)
    else (ch n).channelPMF (s n) z
  have hpoint : ∀ s' : JointCh S,
      (if s' n₀ = y then jointChannelPMF ch s s' else 0) = ∏ n : Fin N, w n (s' n) := fun s' ↦ by
    by_cases hy : s' n₀ = y
    · simp only [hy, ↓reduceIte, jointChannelPMF_apply]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      by_cases hn : n = n₀ <;> [subst hn; skip] <;> simp [w, *]
    · simp only [hy, ↓reduceIte]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ n₀) (by simp [w, hy])
  simp_rw [hpoint]; rw [← Fintype.prod_sum w, Finset.prod_eq_single n₀]
  · simp [w]
  · intro n _ hn
    simpa [w, hn, tsum_fintype] using ((ch n).channelPMF (s n)).tsum_coe
  · intro hmem; exact False.elim (hmem (Finset.mem_univ n₀))

/-- Pushforward of `jointChannelPMF` onto sensor `n₀`'s channel state equals `channelPMF`. -/
lemma jointChannelPMF_map_eval {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (s : JointCh S)
    (n₀ : Fin N) :
    (jointChannelPMF ch s).map (fun s' : JointCh S ↦ s' n₀) = (ch n₀).channelPMF (s n₀) := by
  ext y; rw [PMF.map_apply, tsum_fintype, ← jointChannelPMF_marginal_coord ch s n₀ y]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  by_cases h : y = s' n₀
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Stationary causal scheduling policy under independent per-sensor Markov fading channels. -/
abbrev MultiSensorPolicy (N M : ℕ) (S : Fin N → Type u) : Type u :=
  (Fin N → ℕ) → JointCh S → AdmissibleAction N M

/-- Joint transmission outcome PMF across `N` sensors under per-sensor channel states `s_cur`. -/
noncomputable def multiSensorOutcomePMF {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (s_cur : JointCh S)
    (a : AdmissibleAction N M) : PMF (Fin N → Bool) :=
  PMF.ofFintype
    (fun γ : Fin N → Bool ↦ ∏ n : Fin N, sensorOutcomePMF (ch n) (s_cur n) (a.assign n) (γ n)) <| by
      rw [← Fintype.prod_sum fun (n : Fin N) (b : Bool) ↦
        sensorOutcomePMF (ch n) (s_cur n) (a.assign n) b]
      exact Finset.prod_eq_one fun n _ ↦ by
        simpa [tsum_fintype] using (sensorOutcomePMF (ch n) (s_cur n) (a.assign n)).tsum_coe

@[simp] lemma multiSensorOutcomePMF_apply {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (s_cur : JointCh S)
    (a : AdmissibleAction N M) (γ : Fin N → Bool) :
    multiSensorOutcomePMF ch s_cur a γ =
      ∏ n : Fin N, sensorOutcomePMF (ch n) (s_cur n) (a.assign n) (γ n) := by
  let _ := a.assign
  simp [multiSensorOutcomePMF]

/-- Coordinate marginal of `multiSensorOutcomePMF` onto sensor `n`. -/
lemma multiSensorOutcomePMF_marginal_bool {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (s_cur : JointCh S)
    (a : AdmissibleAction N M) (n : Fin N) (b : Bool) :
    (∑ γ : Fin N → Bool, if γ n = b then multiSensorOutcomePMF ch s_cur a γ else 0) =
      sensorOutcomePMF (ch n) (s_cur n) (a.assign n) b := by
  let w : Fin N → Bool → ℝ≥0∞ := fun k c ↦
    if k = n then (if c = b then sensorOutcomePMF (ch k) (s_cur k) (a.assign k) c else 0)
    else sensorOutcomePMF (ch k) (s_cur k) (a.assign k) c
  have hpoint : ∀ γ : Fin N → Bool,
      (if γ n = b then multiSensorOutcomePMF ch s_cur a γ else 0) =
      ∏ k : Fin N, w k (γ k) := fun γ ↦ by
    by_cases hγ : γ n = b
    · simp only [hγ, ↓reduceIte, multiSensorOutcomePMF_apply]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hk : k = n <;> [subst hk; skip] <;> simp [w, *]
    · simp only [hγ, ↓reduceIte]; symm
      exact Finset.prod_eq_zero (Finset.mem_univ n) (by simp [w, hγ])
  simp_rw [hpoint]; rw [← Fintype.prod_sum w, Finset.prod_eq_single n]
  · simp [w]
  · intro k _ hk
    simpa [w, hk, tsum_fintype] using (sensorOutcomePMF (ch k) (s_cur k) (a.assign k)).tsum_coe
  · intro hmem; exact False.elim (hmem (Finset.mem_univ n))

/-- One-step closed-loop transition PMF on `(AoI, JointCh)` under `MultiSensorPolicy`. -/
noncomputable def multiSensorStepPMF {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (st : (Fin N → ℕ) × JointCh S) : PMF ((Fin N → ℕ) × JointCh S) :=
  (jointChannelPMF ch st.2).bind fun s_cur ↦
    (multiSensorOutcomePMF ch s_cur (π st.1 st.2)).map fun γ ↦
      (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur)

lemma multiSensorStepPMF_def {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (st : (Fin N → ℕ) × JointCh S) :
    multiSensorStepPMF ch π st = (jointChannelPMF ch st.2).bind fun s_cur ↦
      (multiSensorOutcomePMF ch s_cur (π st.1 st.2)).map fun γ ↦
        (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur) := by rfl

private lemma multiSensorStepPMF_aoi_support {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (st st' : (Fin N → ℕ) × JointCh S)
    (hmem : st' ∈ (multiSensorStepPMF ch π st).support) (i : Fin N) :
    st'.1 i = 1 ∨ st'.1 i = st.1 i + 1 := by
  rw [multiSensorStepPMF_def, PMF.mem_support_bind_iff] at hmem
  obtain ⟨s_cur, _, hmap⟩ := hmem; rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨γ, _, hγ⟩ := hmap
  have h1 : st'.1 i = if γ i then 1 else st.1 i + 1 := congrFun (congrArg Prod.fst hγ.symm) i
  by_cases hb : γ i <;> simp [h1, hb]

private lemma sum_jointChannelPMF_coord {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (s : JointCh S)
    (n₀ : Fin N) (f : S n₀ → ℝ≥0∞) :
    (∑ s_cur : JointCh S, jointChannelPMF ch s s_cur * f (s_cur n₀)) =
      ∑ y : S n₀, ENNReal.ofReal ((ch n₀).transMat (s n₀) y) * f y := by
  have hsplit : ∀ s_cur : JointCh S, jointChannelPMF ch s s_cur * f (s_cur n₀) =
      ∑ y : S n₀, (if s_cur n₀ = y then jointChannelPMF ch s s_cur else 0) * f y := fun s_cur ↦ by
    rw [Finset.sum_eq_single (s_cur n₀)]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [hsplit]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, jointChannelPMF_marginal_coord, MarkovFadingChannel.channelPMF_apply]

private lemma lintegral_multiSensorStepPMF_sensor {N M : ℕ} {S : Fin N → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (π : MultiSensorPolicy N M S)
    (st : (Fin N → ℕ) × JointCh S) (n₀ : Fin N) (hpos : 1 ≤ st.1 n₀) (F G : S n₀ → ℝ≥0∞) :
    (∫⁻ st', (if st'.1 n₀ = 1 then F (st'.2 n₀) else G (st'.2 n₀))
      ∂(multiSensorStepPMF ch π st).toMeasure) =
      ∑ y : S n₀, ENNReal.ofReal ((ch n₀).transMat (st.2 n₀) y) *
        (sensorOutcomePMF (ch n₀) y ((π st.1 st.2).assign n₀) true * F y +
         sensorOutcomePMF (ch n₀) y ((π st.1 st.2).assign n₀) false * G y) := by
  rw [multiSensorStepPMF_def, lintegral_toMeasure_bind, tsum_fintype]
  have hinner : ∀ s_cur : JointCh S,
      (∫⁻ st', (if st'.1 n₀ = 1 then F (st'.2 n₀) else G (st'.2 n₀))
        ∂((multiSensorOutcomePMF ch s_cur (π st.1 st.2)).map fun γ ↦
          (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur)).toMeasure) =
        sensorOutcomePMF (ch n₀) (s_cur n₀) ((π st.1 st.2).assign n₀) true * F (s_cur n₀) +
        sensorOutcomePMF (ch n₀) (s_cur n₀) ((π st.1 st.2).assign n₀) false * G (s_cur n₀) := by
    intro s_cur
    let stepFun : (Fin N → Bool) → (Fin N → ℕ) × JointCh S :=
      fun γ ↦ (fun k ↦ if γ k then 1 else st.1 k + 1, s_cur)
    rw [← PMF.toMeasure_map stepFun _ (measurable_of_countable stepFun),
      lintegral_map
        (measurable_of_countable (fun x : (Fin N → ℕ) × JointCh S ↦
          if x.1 n₀ = 1 then F (x.2 n₀) else G (x.2 n₀)))
        (measurable_of_countable stepFun), lintegral_toMeasure_eq_sum]
    have hne1 : st.1 n₀ + 1 ≠ 1 := by omega
    have hsum_γ : (∑ γ : Fin N → Bool, multiSensorOutcomePMF ch s_cur (π st.1 st.2) γ *
          (if (stepFun γ).1 n₀ = 1 then F ((stepFun γ).2 n₀) else G ((stepFun γ).2 n₀))) =
        ∑ γ : Fin N → Bool, multiSensorOutcomePMF ch s_cur (π st.1 st.2) γ *
          (fun b : Bool ↦ if b then F (s_cur n₀) else G (s_cur n₀)) (γ n₀) :=
      Finset.sum_congr rfl fun γ _ ↦ by
        cases hγ : γ n₀ <;> simp only [stepFun, hγ, Bool.false_eq_true, ↓reduceIte, hne1]
    rw [hsum_γ, ms_sum_pmf_bool_coord _ n₀
      (fun b : Bool ↦ if b then F (s_cur n₀) else G (s_cur n₀)),
      multiSensorOutcomePMF_marginal_bool, multiSensorOutcomePMF_marginal_bool]; simp
  simp_rw [hinner]
  exact sum_jointChannelPMF_coord ch st.2 n₀ (fun y ↦
    sensorOutcomePMF (ch n₀) y ((π st.1 st.2).assign n₀) true * F y +
      sensorOutcomePMF (ch n₀) y ((π st.1 st.2).assign n₀) false * G y)

section ClosedLoopDefs
variable {N M : ℕ} {S : Fin N → Type u} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]

/-- Time-`t` marginal PMF of the closed-loop process under independent per-sensor channels. -/
noncomputable def multiSensorDist (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) (t : ℕ) :
    PMF ((Fin N → ℕ) × JointCh S) :=
  iteratedPMF (multiSensorStepPMF ch π) μ₀ t

lemma multiSensorDist_def (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) (t : ℕ) :
    multiSensorDist ch π μ₀ t = iteratedPMF (multiSensorStepPMF ch π) μ₀ t := by rfl

@[simp]
lemma multiSensorDist_zero (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) :
    multiSensorDist ch π μ₀ 0 = μ₀ := by rw [multiSensorDist_def, iteratedPMF_zero]

@[simp]
lemma multiSensorDist_succ (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) (t : ℕ) :
    multiSensorDist ch π μ₀ (t + 1) =
      (multiSensorDist ch π μ₀ t).bind (multiSensorStepPMF ch π) := by
  rw [multiSensorDist_def, iteratedPMF_succ, ← multiSensorDist_def]

section MeasurableDefs
variable [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]

/-- Markov kernel of the closed-loop system under independent per-sensor Markov channels. -/
noncomputable def multiSensorKernel (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) :
    Kernel ((Fin N → ℕ) × JointCh S) ((Fin N → ℕ) × JointCh S) :=
  Kernel.ofPMF (multiSensorStepPMF ch π)

lemma multiSensorKernel_def (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) :
    multiSensorKernel ch π = Kernel.ofPMF (multiSensorStepPMF ch π) := by rfl

noncomputable instance instIsMarkovKernelMultiSensorKernel
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (π : MultiSensorPolicy N M S) :
    IsMarkovKernel (multiSensorKernel ch π) := by dsimp only [multiSensorKernel]; infer_instance

/-- Canonical path measure of the closed-loop process under independent per-sensor channels. -/
noncomputable def multiSensorLaw (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) :
    Measure (ℕ → (Fin N → ℕ) × JointCh S) :=
  TauCeti.Probability.markovChainLaw μ₀.toMeasure (multiSensorKernel ch π)

lemma multiSensorLaw_def (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) :
    multiSensorLaw ch π μ₀ =
      TauCeti.Probability.markovChainLaw μ₀.toMeasure (multiSensorKernel ch π) := by rfl

noncomputable instance instIsProbabilityMeasureMultiSensorLaw
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (π : MultiSensorPolicy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) : IsProbabilityMeasure (multiSensorLaw ch π μ₀) := by
  dsimp only [multiSensorLaw]; infer_instance

section StabilityDefs
variable {l r : Fin N → Type*} [∀ n, Fintype (l n)]

/-- Expected estimation error trace `𝔼[Tr(P_{n,t})]` at time `t` under per-sensor channels. -/
noncomputable def multiSensorStepTraceMSE (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S))
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (n : Fin N) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (traceErr (proc n) ((ω t).1 n)) ∂(multiSensorLaw ch π μ₀)

lemma multiSensorStepTraceMSE_def (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S))
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (n : Fin N) (t : ℕ) :
    multiSensorStepTraceMSE ch π μ₀ proc n t =
      ∫⁻ ω, ENNReal.ofReal (traceErr (proc n) ((ω t).1 n)) ∂(multiSensorLaw ch π μ₀) := by rfl

lemma multiSensorStepTraceMSE_eq_lintegral_dist (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S))
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (n : Fin N) (t : ℕ) :
    multiSensorStepTraceMSE ch π μ₀ proc n t =
      ∫⁻ st, ENNReal.ofReal (traceErr (proc n) (st.1 n))
        ∂(multiSensorDist ch π μ₀ t).toMeasure := by
  rw [multiSensorStepTraceMSE, multiSensorLaw, multiSensorDist]
  exact lintegral_markovChainLaw_eval_ofPMF (multiSensorStepPMF ch π) μ₀
    (fun st ↦ ENNReal.ofReal (traceErr (proc n) (st.1 n))) t

/-- Time-averaged expected trace MSE for sensor `n` under independent per-sensor channels. -/
noncomputable def multiSensorAvgMSE (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S))
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (n : Fin N) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℕ ↦ (∑ t ∈ Finset.range T, multiSensorStepTraceMSE ch π μ₀ proc n t) / (T : ℝ≥0∞))
    Filter.atTop

lemma multiSensorAvgMSE_def (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (π : MultiSensorPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × JointCh S))
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (n : Fin N) :
    multiSensorAvgMSE ch π μ₀ proc n = Filter.limsup
      (fun T : ℕ ↦ (∑ t ∈ Finset.range T, multiSensorStepTraceMSE ch π μ₀ proc n t) / (T : ℝ≥0∞))
      Filter.atTop := by rfl

/-- Mean-square stability under a fixed `MultiSensorPolicy` for initial distribution `μ₀`. -/
def IsMultiSensorStableUnder (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (π : MultiSensorPolicy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) : Prop :=
  ∀ n : Fin N, multiSensorAvgMSE ch π μ₀ proc n < ⊤

lemma isMultiSensorStableUnder_def (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (π : MultiSensorPolicy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) :
    IsMultiSensorStableUnder ch proc π μ₀ =
      (∀ n : Fin N, multiSensorAvgMSE ch π μ₀ proc n < ⊤) := by rfl

lemma isMultiSensorStableUnder_iff (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (π : MultiSensorPolicy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) :
    IsMultiSensorStableUnder ch proc π μ₀ ↔
      ∀ n : Fin N, multiSensorAvgMSE ch π μ₀ proc n < ⊤ := by rfl

/-- Equivalence between per-sensor finiteness and total sum finiteness (`Definition 1`,
`Definition 1, Eq. (13)`). -/
theorem isMultiSensorStableUnder_iff_sum_lt_top (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (π : MultiSensorPolicy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × JointCh S)) :
    IsMultiSensorStableUnder ch proc π μ₀ ↔
      (∑ n : Fin N, multiSensorAvgMSE ch π μ₀ proc n) < ⊤ := by
  simp [isMultiSensorStableUnder_iff, ENNReal.sum_lt_top]

/-- Uniform mean-square stabilizability under independent per-sensor Markov fading channels
(`v1` Section IV-D, Theorem 5). -/
def IsMultiSensorStabilizable (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) : Prop :=
  ∃ π : MultiSensorPolicy N M S, ∀ (φ₀ : Fin N → ℕ), (∀ n, 1 ≤ φ₀ n) →
    ∀ (s₀ : JointCh S), IsMultiSensorStableUnder ch proc π (PMF.pure (φ₀, s₀))

lemma isMultiSensorStabilizable_def (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsMultiSensorStabilizable ch proc =
      ∃ π : MultiSensorPolicy N M S, ∀ (φ₀ : Fin N → ℕ), (∀ n, 1 ≤ φ₀ n) →
        ∀ (s₀ : JointCh S), IsMultiSensorStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

lemma isMultiSensorStabilizable_iff (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsMultiSensorStabilizable ch proc ↔
      ∃ π : MultiSensorPolicy N M S, ∀ (φ₀ : Fin N → ℕ), (∀ n, 1 ≤ φ₀ n) →
        ∀ (s₀ : JointCh S), IsMultiSensorStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

/-- Pointwise initial-state mean-square stabilizability under per-sensor Markov channels. -/
def IsMultiSensorStabilizableAt (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (φ₀ : Fin N → ℕ) (s₀ : JointCh S) : Prop :=
  ∃ π : MultiSensorPolicy N M S, IsMultiSensorStableUnder ch proc π (PMF.pure (φ₀, s₀))

lemma isMultiSensorStabilizableAt_def (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (φ₀ : Fin N → ℕ) (s₀ : JointCh S) :
    IsMultiSensorStabilizableAt ch proc φ₀ s₀ =
      ∃ π : MultiSensorPolicy N M S,
        IsMultiSensorStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

lemma isMultiSensorStabilizableAt_iff (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (φ₀ : Fin N → ℕ) (s₀ : JointCh S) :
    IsMultiSensorStabilizableAt ch proc φ₀ s₀ ↔
      ∃ π : MultiSensorPolicy N M S,
        IsMultiSensorStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

/-- Uniform multi-sensor stabilizability implies pointwise stabilizability at every valid initial
state `(φ₀, s₀)`. -/
theorem IsMultiSensorStabilizable.stabilizableAt
    {ch : (n : Fin N) → MarkovFadingChannel (S n) M}
    {proc : (n : Fin N) → DiscreteLTI (l n) (r n)} (hstab : IsMultiSensorStabilizable ch proc)
    {φ₀ : Fin N → ℕ} (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : JointCh S) :
    IsMultiSensorStabilizableAt ch proc φ₀ s₀ :=
  let ⟨π, hπ⟩ := hstab; ⟨π, hπ φ₀ hφ₀ s₀⟩

end StabilityDefs
end MeasurableDefs
end ClosedLoopDefs

end MultiWirelessSensorsModel

section MultiWirelessSensorsTheorem5

private lemma sensorOutcomePMF_none_true_ms {S₀ : Type*} [Fintype S₀] [DecidableEq S₀] {M : ℕ}
    (ch₀ : MarkovFadingChannel S₀ M) (s_cur : S₀) :
    sensorOutcomePMF ch₀ s_cur none true = 0 := by
  have hsum : ∑ b : Bool, sensorOutcomePMF ch₀ s_cur none b = 1 := by
    simpa [tsum_fintype] using (sensorOutcomePMF ch₀ s_cur none).tsum_coe
  rw [Fintype.sum_bool, sensorOutcomePMF_none] at hsum
  exact WithTop.add_right_cancel ENNReal.one_ne_top (hsum.trans (zero_add 1).symm)

private lemma iteratedMultiSensorPMF_coord_channel {N M : ℕ} {S : Fin N → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (π : MultiSensorPolicy N M S)
    (n₀ : Fin N) (u : ℕ) (φ₀ : Fin N → ℕ) (s₀ : JointCh S) :
    (iteratedPMF (multiSensorStepPMF ch π) (PMF.pure (φ₀, s₀)) u).map
        (fun st' : (Fin N → ℕ) × JointCh S ↦ st'.2 n₀) =
      iteratedPMF (ch n₀).channelPMF (PMF.pure (s₀ n₀)) u := by
  induction u with
  | zero => simp [iteratedPMF_zero, PMF.pure_map]
  | succ u ih =>
    rw [iteratedPMF_succ, PMF.map_bind]
    have hstep_map : ∀ st : (Fin N → ℕ) × JointCh S,
        (multiSensorStepPMF ch π st).map (fun st' : (Fin N → ℕ) × JointCh S ↦ st'.2 n₀) =
          (ch n₀).channelPMF (st.2 n₀) := by
      intro st; rw [multiSensorStepPMF_def, PMF.map_bind]
      have hinner : ∀ s_cur : JointCh S,
          ((multiSensorOutcomePMF ch s_cur (π st.1 st.2)).map fun γ ↦
            (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur)).map
            (fun st' : (Fin N → ℕ) × JointCh S ↦ st'.2 n₀) = PMF.pure (s_cur n₀) :=
        fun s_cur ↦ by rw [PMF.map_comp]; exact ms_pmf_map_const _ (s_cur n₀)
      simp_rw [hinner]
      exact (PMF.bind_pure_comp (fun s' : JointCh S ↦ s' n₀) (jointChannelPMF ch st.2)).trans
        (jointChannelPMF_map_eval ch st.2 n₀)
    simp_rw [hstep_map]; rw [iteratedPMF_succ, ← ih, PMF.bind_map]; rfl

private lemma multiSensor_bellman_aoi_tail {N M : ℕ} [NeZero M] {S : Fin N → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M) (π : MultiSensorPolicy N M S)
    (n₀ : Fin N) (k m : ℕ) (hm : 1 ≤ m) (φ : Fin N → ℕ) (s : JointCh S) (hφ : m ≤ φ n₀) :
    ENNReal.ofReal ((bellmanOp (ch n₀))^[k] (1 : S n₀ → ℝ) (s n₀)) ≤
      ∫⁻ st', (if m + k ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
        ∂(iteratedPMF (multiSensorStepPMF ch π) (PMF.pure (φ, s)) k).toMeasure := by
  induction k generalizing m φ s with
  | zero =>
    rw [Function.iterate_zero, id_eq, Pi.one_apply, ENNReal.ofReal_one, iteratedPMF_zero,
      PMF.toMeasure_pure, lintegral_dirac]; simp [hφ]
  | succ k ih =>
    rw [iteratedPMF_succ_pure, lintegral_toMeasure_bind]
    let u : S n₀ → ℝ := (bellmanOp (ch n₀))^[k] (1 : S n₀ → ℝ)
    have hu_nn : ∀ y : S n₀, 0 ≤ u y := by
      have hiter : ∀ r : ℕ, ∀ y : S n₀, 0 ≤ (bellmanOp (ch n₀))^[r] (1 : S n₀ → ℝ) y := by
        intro r; induction r with
        | zero => intro y; simp
        | succ r ihr => intro y; rw [Function.iterate_succ_apply']; exact bellmanOp_nonneg _ ihr y
      exact hiter k
    have hstep_bell : ENNReal.ofReal ((bellmanOp (ch n₀)) u (s n₀)) ≤
        ∫⁻ st₁, (if m + 1 ≤ st₁.1 n₀ then ENNReal.ofReal (u (st₁.2 n₀)) else 0)
          ∂(multiSensorStepPMF ch π (φ, s)).toMeasure := by
      have hrew : (∫⁻ st₁, (if m + 1 ≤ st₁.1 n₀ then ENNReal.ofReal (u (st₁.2 n₀)) else 0)
            ∂(multiSensorStepPMF ch π (φ, s)).toMeasure) =
          ∫⁻ st₁, (if st₁.1 n₀ = 1 then 0 else ENNReal.ofReal (u (st₁.2 n₀)))
            ∂(multiSensorStepPMF ch π (φ, s)).toMeasure := by
        rw [lintegral_toMeasure_eq_tsum, lintegral_toMeasure_eq_tsum]
        refine tsum_congr fun st₁ ↦ ?_
        by_cases h0 : multiSensorStepPMF ch π (φ, s) st₁ = 0
        · simp [h0]
        · congr 1
          have haoi := multiSensorStepPMF_aoi_support ch π (φ, s) st₁
            ((PMF.mem_support_iff _ _).mpr h0) n₀
          rcases haoi with h1 | hinc
          · rw [ite_eq_right (by omega : ¬ (m + 1 ≤ st₁.1 n₀)), ite_eq_left h1]
          · dsimp only at hinc
            rw [ite_eq_left (by omega : m + 1 ≤ st₁.1 n₀),
              ite_eq_right (by omega : st₁.1 n₀ ≠ 1)]
      rw [hrew, lintegral_multiSensorStepPMF_sensor ch π (φ, s) n₀ (hm.trans hφ) (fun _ ↦ 0)
        (fun y ↦ ENNReal.ofReal (u y))]
      simp only [mul_zero, zero_add]
      let m_act : Fin M := ((π φ s).assign n₀).getD ⟨0, NeZero.pos M⟩
      calc ENNReal.ofReal ((bellmanOp (ch n₀)) u (s n₀))
          ≤ ENNReal.ofReal (∑ y : S n₀, (ch n₀).transMat (s n₀) y *
              (ch n₀).dropProb y m_act * u y) :=
            ENNReal.ofReal_le_ofReal (bellmanOp_le_sum (ch n₀) u (s n₀) m_act)
        _ = ∑ y : S n₀, ENNReal.ofReal ((ch n₀).transMat (s n₀) y) *
              (ENNReal.ofReal ((ch n₀).dropProb y m_act) * ENNReal.ofReal (u y)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (mul_nonneg
              ((ch n₀).trans_stoch.nonneg _ _) ((ch n₀).drop_mem_icc y _).1) (hu_nn y)]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [mul_assoc, ENNReal.ofReal_mul ((ch n₀).trans_stoch.nonneg _ _),
              ENNReal.ofReal_mul ((ch n₀).drop_mem_icc y _).1]
        _ ≤ _ := Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (by
            cases hact : (π φ s).assign n₀ with
            | none =>
              rw [sensorOutcomePMF_none, one_mul]
              exact mul_le_of_le_one_left (by positivity)
                (ENNReal.ofReal_le_one.mpr ((ch n₀).drop_mem_icc y m_act).2)
            | some m_c => simp [m_act, hact, sensorOutcomePMF_some_false]) (by positivity)
    rw [Function.iterate_succ_apply']
    refine hstep_bell.trans ((lintegral_toMeasure_eq_tsum _ _).trans_le ?_)
    refine tsum_le_tsum fun st₁ ↦ mul_le_mul_right ?_ _
    by_cases hst₁ : m + 1 ≤ st₁.1 n₀
    · simp only [hst₁, ↓reduceIte]
      rw [show (fun st' : (Fin N → ℕ) × JointCh S ↦
          if m + (k + 1) ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0) =
          fun st' ↦ if (m + 1) + k ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0 by
        ext st'; congr 1; exact propext (by omega)]
      exact ih (m + 1) (by omega) st₁.1 st₁.2 hst₁
    · simp [hst₁]

section Theorem5Necessity
variable {N M : ℕ} [NeZero M] {S : Fin N → Type u}
  [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]
  [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
  {l r : Fin N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]

/-- **`v1` Theorem 5 Necessity (pointwise initial state)**: if the remote
estimation system under independent per-sensor Markov fading channels is mean-square stable from
a valid initial state `(φ₀, s₀)`, then every sensor `n` satisfies
$\rho(A_n)^2 \lambda_{\infty,n} < 1$. -/
theorem theorem_5_necessity_at (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (π : MultiSensorPolicy N M S) (φ₀ : Fin N → ℕ) (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : JointCh S)
    (hstab : IsMultiSensorStableUnder ch proc π (PMF.pure (φ₀, s₀))) :
    ∀ n : Fin N, Matrix.perronRoot (proc n).matA ^ 2 * lambdaInf (ch n) < 1 := by
  intro n₀; by_contra hge
  have htop := msAvgMSE_eq_top_of_bellman_bound (multiSensorStepPMF ch π)
    (multiSensorStepPMF_aoi_support ch π) (ch n₀) (fun st ↦ st n₀) (proc n₀) n₀ hge
    (fun u φ s ↦ iteratedMultiSensorPMF_coord_channel ch π n₀ u φ s)
    (fun k m hm φ s hφ ↦ multiSensor_bellman_aoi_tail ch π n₀ k m hm φ s hφ) φ₀ hφ₀ s₀
  have hfin := hstab n₀
  change msAvgMSE (multiSensorStepPMF ch π) (PMF.pure (φ₀, s₀)) (proc n₀) n₀ < ⊤ at hfin
  rw [htop] at hfin; exact lt_irrefl _ hfin

/-- **`v1` Theorem 5 Necessity (per-sensor form)**: if the system is uniformly
mean-square stabilizable under independent per-sensor Markov fading channels, then
$\rho(A_n)^2 \lambda_{\infty,n} < 1$ for every sensor $n$. -/
theorem theorem_5_necessity_forall (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (hstab : IsMultiSensorStabilizable ch proc) :
    ∀ n : Fin N, Matrix.perronRoot (proc n).matA ^ 2 * lambdaInf (ch n) < 1 := by
  obtain ⟨π, hπ⟩ := hstab; obtain ⟨s₀⟩ := (inferInstance : Nonempty (JointCh S))
  exact theorem_5_necessity_at ch proc π (fun _ ↦ 1) (fun _ ↦ le_rfl) s₀
    (hπ (fun _ ↦ 1) (fun _ ↦ le_rfl) s₀)

/-- **`v1` Theorem 5 Necessity (pointwise stabilizability)**: if
`IsMultiSensorStabilizableAt ch proc φ₀ s₀` holds at a valid initial state `(φ₀, s₀)`, then
$\max_{1 \le n \le N} \rho(\mathbf{A}_n)^2 \lambda^{(n)}_\infty < 1$. -/
theorem theorem_5_necessity_of_stabilizableAt [NeZero N]
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    {φ₀ : Fin N → ℕ} (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : JointCh S)
    (hstab : IsMultiSensorStabilizableAt ch proc φ₀ s₀) :
    (Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦
      Matrix.perronRoot (proc n).matA ^ 2 * lambdaInf (ch n)) < 1 := by
  obtain ⟨π, hπ⟩ := hstab
  exact (Finset.sup'_lt_iff _).mpr fun n _ ↦ theorem_5_necessity_at ch proc π φ₀ hφ₀ s₀ hπ n

/-- **`v1` Theorem 5 Necessity (max-form)**: if the system is uniformly
mean-square stabilizable under independent per-sensor Markov fading channels, then
$\max_{1 \le n \le N} \rho(A_n)^2 \lambda_{\infty,n} < 1$. -/
theorem theorem_5_necessity [NeZero N] (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (hstab : IsMultiSensorStabilizable ch proc) :
    (Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦
      Matrix.perronRoot (proc n).matA ^ 2 * lambdaInf (ch n)) < 1 := by
  obtain ⟨s₀⟩ := (inferInstance : Nonempty (JointCh S))
  exact theorem_5_necessity_of_stabilizableAt ch proc (fun _ ↦ le_rfl) s₀
    (hstab.stabilizableAt (fun _ ↦ le_rfl) s₀)

end Theorem5Necessity

private def multiSensorPersistentRoundRobinPolicy {N M : ℕ} [NeZero N] {S : Fin N → Type u}
    (L : Fin N → ℕ) (hL : ∀ n, 0 < L n)
    (vSeq : ∀ n : Fin N, Fin (L n) → S n → Fin M) : MultiSensorPolicy N M S :=
  fun φ s ↦ let n := scheduledSensor φ
    AdmissibleAction.single N M n (vSeq n (multiTurnPhase (L n) (hL n) φ) (s n))

private lemma multiSensor_noReset_tail_bound {N M : ℕ} [NeZero N] {S : Fin N → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (L : Fin N → ℕ) (hL : ∀ n, 0 < L n) (vSeq : ∀ n : Fin N, Fin (L n) → S n → Fin M)
    {θ r : ℝ} (hθ_nn : 0 ≤ θ) (hθr : θ < r)
    (hperron : ∀ n : Fin N, perronRoot (wordProduct (ch n) (vSeq n)) < θ ^ (L n))
    (n₀ : Fin N) (m : ℕ) :
    let π := multiSensorPersistentRoundRobinPolicy L hL vSeq
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) (st : (Fin N → ℕ) × JointCh S),
      (∀ i, 1 ≤ st.1 i) → turnsLeft st.1 n₀ ≤ m →
      ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + k then 1 else 0)
        ∂(iteratedPMF (multiSensorStepPMF ch π) (PMF.pure st) k).toMeasure ≤
        ENNReal.ofReal (K * r ^ k) := by
  intro π
  have hex_each : ∀ n : Fin N, ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (k : ℕ) (r' : Fin (L n)) (s : S n),
      multiNoResetRowSum (hL n) (ch n) (vSeq n) k r' s ≤ C₀ * θ ^ k :=
    fun n ↦ exists_multiNoResetRowSum_le (hL n) (ch n) (vSeq n) hθ_nn (hperron n)
  let C₀ : Fin N → ℝ := fun n ↦ (hex_each n).choose
  let C_max : ℝ := Finset.univ.sup' Finset.univ_nonempty C₀
  have hCmax_ge : 1 ≤ C_max := (hex_each ⟨0, NeZero.pos N⟩).choose_spec.1.trans
    (Finset.le_sup' C₀ (Finset.mem_univ ⟨0, NeZero.pos N⟩))
  have hW : ∀ (n : Fin N) (k : ℕ) (r' : Fin (L n)) (s : S n),
      multiNoResetRowSum (hL n) (ch n) (vSeq n) k r' s ≤ C_max * θ ^ k := fun n k r' s ↦
    ((hex_each n).choose_spec.2 k r' s).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C₀ (Finset.mem_univ n)) (pow_nonneg hθ_nn k))
  have hr_pos : 0 < r := lt_of_le_of_lt hθ_nn hθr
  have hstep_single : ∀ (st : (Fin N → ℕ) × JointCh S) (n_s : Fin N)
      (F : ((Fin N → ℕ) × JointCh S) → ℝ≥0∞) (A : ℝ≥0∞) (G : S n_s → ℝ≥0∞),
      (∀ i, 1 ≤ st.1 i) → scheduledSensor st.1 = n_s →
      (∀ s', F (fun i ↦ if i = n_s then 1 else st.1 i + 1, s') ≤ A) →
      (∀ s', F (fun i ↦ st.1 i + 1, s') ≤ G (s' n_s)) →
      ∫⁻ st₁, F st₁ ∂(multiSensorStepPMF ch π st).toMeasure ≤
        ∑ y : S n_s, ENNReal.ofReal ((ch n_s).transMat (st.2 n_s) y) *
          (ENNReal.ofReal (1 - (ch n_s).dropProb y
            (vSeq n_s (multiTurnPhase (L n_s) (hL n_s) st.1) (st.2 n_s))) * A +
           ENNReal.ofReal ((ch n_s).dropProb y
            (vSeq n_s (multiTurnPhase (L n_s) (hL n_s) st.1) (st.2 n_s))) * G y) := by
    intro st n_s F A G hst_pos hsched hA hG
    have hact : (π st.1 st.2).assign n_s =
        some (vSeq n_s (multiTurnPhase (L n_s) (hL n_s) st.1) (st.2 n_s)) := by
      dsimp only [π, multiSensorPersistentRoundRobinPolicy]
      rw [hsched, AdmissibleAction.single_assign_self]
    have hdom : ∀ st₁ : (Fin N → ℕ) × JointCh S, st₁ ∈ (multiSensorStepPMF ch π st).support →
        F st₁ ≤ if st₁.1 n_s = 1 then A else G (st₁.2 n_s) := by
      intro st₁ hmem
      rw [multiSensorStepPMF_def, PMF.mem_support_bind_iff] at hmem
      obtain ⟨s_cur, _, hmap⟩ := hmem; rw [PMF.mem_support_map_iff] at hmap
      obtain ⟨γ, hγ_mem, hst₁_eq⟩ := hmap
      have hother : ∀ i, i ≠ n_s → γ i = false := by
        intro i hi; rw [PMF.mem_support_iff, multiSensorOutcomePMF_apply] at hγ_mem
        have hfac : sensorOutcomePMF (ch i) (s_cur i) ((π st.1 st.2).assign i) (γ i) ≠ 0 :=
          fun hz ↦ hγ_mem (Finset.prod_eq_zero (Finset.mem_univ i) hz)
        have hnone : (π st.1 st.2).assign i = none := by
          dsimp only [π, multiSensorPersistentRoundRobinPolicy]
          rw [hsched, AdmissibleAction.single_assign_ne N M hi]
        rw [hnone] at hfac
        cases hb : γ i
        · rfl
        · rw [hb] at hfac; exact False.elim (hfac (sensorOutcomePMF_none_true_ms (ch i) (s_cur i)))
      cases hγn : γ n_s
      · have hall : (fun n ↦ if γ n then 1 else st.1 n + 1) = fun i ↦ st.1 i + 1 := by
          ext i; by_cases hi : i = n_s <;> [simp [hi, hγn]; simp [hother i hi]]
        have hst₁' : st₁ = (fun i ↦ st.1 i + 1, s_cur) := by rw [← hst₁_eq, hall]
        have hne1 : st.1 n_s + 1 ≠ 1 := by have := hst_pos n_s; omega
        rw [hst₁']; dsimp only; rw [ite_eq_right hne1]; exact hG s_cur
      · have hres : (fun n ↦ if γ n then 1 else st.1 n + 1) =
            fun i ↦ if i = n_s then 1 else st.1 i + 1 := by
          ext i; by_cases hi : i = n_s <;> [simp [hi, hγn]; simp [hi, hother i hi]]
        have hst₁' : st₁ = (fun i ↦ if i = n_s then 1 else st.1 i + 1, s_cur) := by
          rw [← hst₁_eq, hres]
        rw [hst₁']; simp only [↓reduceIte]; exact hA s_cur
    have hle_sensor : ∫⁻ st₁, F st₁ ∂(multiSensorStepPMF ch π st).toMeasure ≤
        ∫⁻ st₁, (if st₁.1 n_s = 1 then A else G (st₁.2 n_s))
          ∂(multiSensorStepPMF ch π st).toMeasure := by
      rw [lintegral_toMeasure_eq_tsum, lintegral_toMeasure_eq_tsum]
      refine tsum_le_tsum fun st₁ ↦ ?_
      by_cases h0 : multiSensorStepPMF ch π st st₁ = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (hdom st₁ ((PMF.mem_support_iff _ _).mpr h0))
          (by positivity)
    rw [lintegral_multiSensorStepPMF_sensor ch π st n_s (hst_pos n_s) (fun _ ↦ A) G, hact]
      at hle_sensor
    simpa only [sensorOutcomePMF_some_true, sensorOutcomePMF_some_false] using hle_sensor
  have hbase : ∀ (k : ℕ) (st : (Fin N → ℕ) × JointCh S), (∀ i, 1 ≤ st.1 i) →
      turnsLeft st.1 n₀ = 0 →
      ∫⁻ st', (if st'.1 n₀ = st.1 n₀ + k then 1 else 0)
        ∂(iteratedPMF (multiSensorStepPMF ch π) (PMF.pure st) k).toMeasure ≤
        ENNReal.ofReal (multiNoResetRowSum (hL n₀) (ch n₀) (vSeq n₀) k
          (multiTurnPhase (L n₀) (hL n₀) st.1) (st.2 n₀)) := by
    intro k; induction k with
    | zero =>
      intro st _ _; rw [iteratedPMF_zero, PMF.toMeasure_pure,
        lintegral_dirac' _ (measurable_of_countable _), multiNoResetRowSum_zero,
        ENNReal.ofReal_one]; simp
    | succ k ih =>
      intro st hpos hturns
      rw [iteratedPMF_succ_pure, lintegral_toMeasure_bind, ← lintegral_toMeasure_eq_tsum]
      refine (hstep_single st n₀ _ 0
        (fun y ↦ ENNReal.ofReal (multiNoResetRowSum (hL n₀) (ch n₀) (vSeq n₀) k
          ⟨((multiTurnPhase (L n₀) (hL n₀) st.1).1 + 1) % L n₀, Nat.mod_lt _ (hL n₀)⟩ y))
        hpos ((turnsLeft_eq_zero_iff st.1 n₀).mp hturns) ?_ ?_).trans_eq ?_
      · intro s'; rw [lintegral_toMeasure_eq_tsum]
        refine le_of_eq (tsum_eq_zero_iff.mpr fun st' ↦ ?_)
        by_cases h0 : iteratedPMF (multiSensorStepPMF ch π)
            (PMF.pure (fun i ↦ if i = n₀ then 1 else st.1 i + 1, s')) k st' = 0
        · simp [h0]
        · have hprop := (ms_mem_support_iteratedPMF_aoi_props (multiSensorStepPMF ch π)
            (multiSensorStepPMF_aoi_support ch π)
            (fun i ↦ if i = n₀ then 1 else st.1 i + 1, s') n₀ k
            ((PMF.mem_support_iff _ _).mpr h0)).1
          simp only [↓reduceIte] at hprop; have := hpos n₀
          simp [show st'.1 n₀ ≠ st.1 n₀ + (k + 1) by omega]
      · intro s'; rw [ms_aoi_shift_indicator_eq n₀ (st.1 n₀) k]
        simpa only [multiTurnPhase_add_one (L n₀) (hL n₀) hpos] using
          ih (fun i ↦ st.1 i + 1, s') (fun i ↦ Nat.le_add_right_of_le (hpos i))
            (by rwa [turnsLeft_add_one])
      · rw [multiNoResetRowSum_succ, ENNReal.ofReal_sum_of_nonneg fun y _ ↦
          mul_nonneg (mul_nonneg ((ch n₀).trans_stoch.nonneg _ _)
            ((ch n₀).drop_mem_icc y _).1) (multiNoResetRowSum_nonneg _ _ _ _ _ _)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_zero, zero_add]
        have ht_nn := (ch n₀).trans_stoch.nonneg (st.2 n₀) y
        have hd_nn := ((ch n₀).drop_mem_icc y
          (vSeq n₀ (multiTurnPhase (L n₀) (hL n₀) st.1) (st.2 n₀))).1
        rw [ENNReal.ofReal_mul (mul_nonneg ht_nn hd_nn), ENNReal.ofReal_mul ht_nn, mul_assoc]
  induction m with
  | zero =>
    refine ⟨C_max, by positivity, fun k st hpos hturns ↦ ?_⟩
    exact (hbase k st hpos (Nat.eq_zero_of_le_zero hturns)).trans
      (ENNReal.ofReal_le_ofReal ((hW n₀ k _ (st.2 n₀)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ_nn hθr.le k) (zero_le_one.trans hCmax_ge))))
  | succ m ih =>
    obtain ⟨K_m, hKm_pos, hIH⟩ := ih
    let K_next : ℝ := max K_m (C_max * (1 + K_m / (r - θ)))
    refine ⟨K_next, lt_of_lt_of_le hKm_pos (le_max_left _ _), fun k st hpos hturns ↦ ?_⟩
    rcases Nat.of_le_succ hturns with hle | heq
    · exact (hIH k st hpos hle).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_pos.le k)))
    · have hstep_ind : ∀ (k' : ℕ) (st₀ : (Fin N → ℕ) × JointCh S) (n_s : Fin N),
          scheduledSensor st₀.1 = n_s →
          (∀ i, 1 ≤ st₀.1 i) → turnsLeft st₀.1 n₀ = m + 1 →
          ∫⁻ st', (if st'.1 n₀ = st₀.1 n₀ + k' then 1 else 0)
            ∂(iteratedPMF (multiSensorStepPMF ch π) (PMF.pure st₀) k').toMeasure ≤
          ENNReal.ofReal (multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) k'
              (multiTurnPhase (L n_s) (hL n_s) st₀.1) (st₀.2 n_s) +
            ∑ j ∈ Finset.range k', multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) j
              (multiTurnPhase (L n_s) (hL n_s) st₀.1) (st₀.2 n_s) * (K_m * r ^ (k' - 1 - j))) := by
        intro k'; induction k' with
        | zero =>
          intro st₀ n_s _ _ _; rw [iteratedPMF_zero, PMF.toMeasure_pure,
            lintegral_dirac' _ (measurable_of_countable _)]; simp [multiNoResetRowSum_zero]
        | succ k ihk =>
          intro st₀ n_s hsched₀ hpos₀ hturns₀
          have hne : scheduledSensor st₀.1 ≠ n₀ := fun heq0 ↦ by
            have := (turnsLeft_eq_zero_iff st₀.1 n₀).mpr heq0; omega
          have hne_ns : n_s ≠ n₀ := hsched₀ ▸ hne
          rw [iteratedPMF_succ_pure, lintegral_toMeasure_bind, ← lintegral_toMeasure_eq_tsum]
          let m_act := vSeq n_s (multiTurnPhase (L n_s) (hL n_s) st₀.1) (st₀.2 n_s)
          let ph' : Fin (L n_s) :=
            ⟨((multiTurnPhase (L n_s) (hL n_s) st₀.1).1 + 1) % L n_s, Nat.mod_lt _ (hL n_s)⟩
          let F_y : S n_s → ℝ := fun y ↦ multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) k ph' y +
            ∑ j ∈ Finset.range k, multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) j ph' y *
              (K_m * r ^ (k - 1 - j))
          have hFy_nn : ∀ y, 0 ≤ F_y y := fun y ↦ add_nonneg (multiNoResetRowSum_nonneg _ _ _ _ _ _)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg
              (multiNoResetRowSum_nonneg _ _ _ _ _ _) (by positivity))
          refine (hstep_single st₀ n_s _ (ENNReal.ofReal (K_m * r ^ k))
            (fun y ↦ ENNReal.ofReal (F_y y)) hpos₀ hsched₀ ?_ ?_).trans ?_
          · intro s'; let st₁ : (Fin N → ℕ) × JointCh S :=
              (fun i ↦ if i = n_s then 1 else st₀.1 i + 1, s')
            have hpos₁ : ∀ i, 1 ≤ st₁.1 i := fun i ↦ by
              dsimp only [st₁]
              by_cases hi : i = n_s
              · simp [hi]
              · rw [ite_eq_right hi]; exact Nat.le_add_right_of_le (hpos₀ i)
            have hturns₁ : turnsLeft st₁.1 n₀ ≤ m := by
              have hstep_s : scheduledSensor st₁.1 =
                  ⟨((scheduledSensor st₀.1).1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
                dsimp only [st₁]
                rw [scheduledSensor_update_reset hpos₀ n_s, hsched₀]
              have hdec := turnsLeft_succ_mod n₀ hne hstep_s
              omega
            rw [ms_aoi_shift_indicator_eq n₀ (st₀.1 n₀) k,
              ← (by dsimp only [st₁]; exact ite_eq_right (Ne.symm hne_ns) :
                st₁.1 n₀ = st₀.1 n₀ + 1)]
            exact hIH k st₁ hpos₁ hturns₁
          · intro s'; let st₁ : (Fin N → ℕ) × JointCh S := (fun i ↦ st₀.1 i + 1, s')
            rw [ms_aoi_shift_indicator_eq n₀ (st₀.1 n₀) k]
            have h1 := ihk st₁ n_s
              (by dsimp only [st₁]; rw [scheduledSensor_add_one, hsched₀])
              (fun i ↦ Nat.le_add_right_of_le (hpos₀ i))
              (by dsimp only [st₁]; rwa [turnsLeft_add_one])
            simpa only [st₁, multiTurnPhase_add_one (L n_s) (hL n_s) hpos₀, F_y, ph'] using h1
          · have hsum_id : multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) (k + 1)
                (multiTurnPhase (L n_s) (hL n_s) st₀.1) (st₀.2 n_s) +
                ∑ j ∈ Finset.range (k + 1), multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) j
                  (multiTurnPhase (L n_s) (hL n_s) st₀.1) (st₀.2 n_s) *
                    (K_m * r ^ (k + 1 - 1 - j)) =
                ∑ y : S n_s, (ch n_s).transMat (st₀.2 n_s) y *
                  (K_m * r ^ k + (ch n_s).dropProb y m_act * F_y y) := by
              let S_tail : S n_s → ℝ := fun y ↦ ∑ j ∈ Finset.range k,
                multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) j ph' y * (K_m * r ^ (k - 1 - j))
              have hsplit_sum : (∑ j ∈ Finset.range k,
                    multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) (j + 1)
                      (multiTurnPhase (L n_s) (hL n_s) st₀.1) (st₀.2 n_s) *
                      (K_m * r ^ (k - (j + 1)))) =
                  ∑ y : S n_s, (ch n_s).transMat (st₀.2 n_s) y *
                    (ch n_s).dropProb y m_act * S_tail y := by
                simp_rw [multiNoResetRowSum_succ, Finset.sum_mul]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                dsimp only [S_tail]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hkj : k - (j + 1) = k - 1 - j := by have := Finset.mem_range.mp hj; omega
                rw [hkj]
                exact mul_assoc
                  ((ch n_s).transMat (st₀.2 n_s) y * (ch n_s).dropProb y m_act) _ _
              have hprob1 :
                  K_m * r ^ k = ∑ y : S n_s, (ch n_s).transMat (st₀.2 n_s) y * (K_m * r ^ k) := by
                rw [← Finset.sum_mul, (ch n_s).trans_stoch.row_sum (st₀.2 n_s), one_mul]
              have halg : ∀ (t_y d_y r_y s_y c_k : ℝ),
                  t_y * d_y * r_y + (t_y * d_y * s_y + t_y * c_k) =
                    t_y * (c_k + d_y * (r_y + s_y)) := fun _ _ _ _ _ ↦ by ring
              calc multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) (k + 1)
                    (multiTurnPhase (L n_s) (hL n_s) st₀.1) (st₀.2 n_s) +
                    ∑ j ∈ Finset.range (k + 1), multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) j
                      (multiTurnPhase (L n_s) (hL n_s) st₀.1) (st₀.2 n_s) *
                        (K_m * r ^ (k + 1 - 1 - j))
                  = (∑ y : S n_s, (ch n_s).transMat (st₀.2 n_s) y * (ch n_s).dropProb y m_act *
                      multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) k ph' y) +
                    ((∑ y : S n_s, (ch n_s).transMat (st₀.2 n_s) y *
                      (ch n_s).dropProb y m_act * S_tail y) +
                     (∑ y : S n_s, (ch n_s).transMat (st₀.2 n_s) y * (K_m * r ^ k))) := by
                      rw [Finset.sum_range_succ', multiNoResetRowSum_zero, one_mul,
                        Nat.add_sub_cancel, Nat.sub_zero, multiNoResetRowSum_succ, hsplit_sum,
                        ← hprob1]
                _ = ∑ y : S n_s, (ch n_s).transMat (st₀.2 n_s) y *
                      (K_m * r ^ k + (ch n_s).dropProb y m_act * F_y y) := by
                      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun y _ ↦ halg _ _ _ _ _
            rw [hsum_id, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg
              ((ch n_s).trans_stoch.nonneg _ _) (add_nonneg (by positivity)
                (mul_nonneg ((ch n_s).drop_mem_icc _ _).1 (hFy_nn y)))]
            refine Finset.sum_le_sum fun y _ ↦ ?_
            have ht_nn := (ch n_s).trans_stoch.nonneg (st₀.2 n_s) y
            have hd2 := ((ch n_s).drop_mem_icc y m_act).1
            rw [ENNReal.ofReal_mul ht_nn,
              ENNReal.ofReal_add (by positivity) (mul_nonneg hd2 (hFy_nn y)),
              ENNReal.ofReal_mul hd2]
            refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
            exact mul_le_of_le_one_left (by positivity)
              (ENNReal.ofReal_le_one.mpr (sub_le_self 1 hd2))
      let n_s := scheduledSensor st.1
      let ph₀ := multiTurnPhase (L n_s) (hL n_s) st.1
      refine (hstep_ind k st n_s rfl hpos heq).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 := (hW n_s k ph₀ (st.2 n_s)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ_nn hθr.le k) (zero_le_one.trans hCmax_ge))
      have h2 : ∑ j ∈ Finset.range k, multiNoResetRowSum (hL n_s) (ch n_s) (vSeq n_s) j
            ph₀ (st.2 n_s) * (K_m * r ^ (k - 1 - j)) ≤
          (C_max * K_m) * (r ^ k / (r - θ)) :=
        ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (hW n_s j ph₀ (st.2 n_s)) (by positivity)).trans_eq
          (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)).trans
          (mul_le_mul_of_nonneg_left (ms_geom_conv_bound hθ_nn hθr k) (by positivity))
      calc _ ≤ C_max * r ^ k + (C_max * K_m) * (r ^ k / (r - θ)) := add_le_add h1 h2
        _ = (C_max * (1 + K_m / (r - θ))) * r ^ k := by ring
        _ ≤ K_next * r ^ k :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le k)

/-- **`v1` Theorem 5 Sufficiency**: if
$\rho_{\max}^2 \max_{1 \le n \le N} \lambda_{\infty,n} < 1$, then the remote estimation system
under independent per-sensor Markov fading channels is uniformly mean-square stabilizable. -/
theorem theorem_5_sufficiency {N M : ℕ} [NeZero N] [NeZero M] {S : Fin N → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (hsuf : rhoMax proc ^ 2 *
      (Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦ lambdaInf (ch n)) < 1) :
    IsMultiSensorStabilizable ch proc := by
  let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦ lambdaInf (ch n)
  let n₀_idx : Fin N := ⟨0, NeZero.pos N⟩
  have hlam_nn : 0 ≤ lamMax := (lambdaInf_nonneg (ch n₀_idx)).trans
    (Finset.le_sup' (fun n : Fin N ↦ lambdaInf (ch n)) (Finset.mem_univ n₀_idx))
  by_cases hρ1 : rhoMax proc < 1
  · let m₀ : Fin M := ⟨0, NeZero.pos M⟩
    let π : MultiSensorPolicy N M S := fun φ _ ↦ AdmissibleAction.single N M (scheduledSensor φ) m₀
    refine ⟨π, fun φ₀ _ s₀ n ↦ ?_⟩
    obtain ⟨B, _, hB⟩ := msStepTraceMSE_le_of_perronRoot_lt_one (multiSensorStepPMF ch π)
      (PMF.pure (φ₀, s₀)) (proc n) n (lt_of_le_of_lt (perronRoot_le_rhoMax proc n) hρ1)
    change msAvgMSE (multiSensorStepPMF ch π) (PMF.pure (φ₀, s₀)) (proc n) n < ⊤
    exact lt_of_le_of_lt
      (msAvgMSE_le_of_stepTraceMSE_le (multiSensorStepPMF ch π)
        (PMF.pure (φ₀, s₀)) (proc n) n B hB) ENNReal.ofReal_lt_top
  · have hρ_ge : 1 ≤ rhoMax proc := not_lt.mp hρ1
    have hρ2_pos : 0 < rhoMax proc ^ 2 := by nlinarith
    have hlam_lt_inv : lamMax < 1 / rhoMax proc ^ 2 := by
      rw [lt_div_iff₀ hρ2_pos, mul_comm]; exact hsuf
    let θ : ℝ := (lamMax + 1 / rhoMax proc ^ 2) / 2
    let r_geom : ℝ := (θ + 1 / rhoMax proc ^ 2) / 2
    have hθ_gt_lam : lamMax < θ := by dsimp only [θ]; linarith
    have hθ_nn : 0 ≤ θ := hlam_nn.trans hθ_gt_lam.le
    have hθr : θ < r_geom := by dsimp only [θ, r_geom]; linarith
    have hex_word : ∀ n : Fin N, ∃ L : ℕ, 1 ≤ L ∧ ∃ vSeq : Fin L → S n → Fin M,
        perronRoot (wordProduct (ch n) vSeq) < θ ^ L := by
      intro n
      have hlam_n : lambdaInf (ch n) < θ :=
        (Finset.le_sup' (fun k : Fin N ↦ lambdaInf (ch k)) (Finset.mem_univ n)).trans_lt hθ_gt_lam
      rw [lambdaInf_eq_iInf] at hlam_n
      obtain ⟨⟨L, hL⟩, hL_lt⟩ := exists_lt_of_ciInf_lt hlam_n
      obtain ⟨vSeq, hvSeq⟩ := exists_wordProduct_eq_lambdaL (ch n) L
      have hv_lt : (Matrix.perronRoot (wordProduct (ch n) vSeq)) ^ (1 / (L : ℝ)) < θ :=
        hvSeq.trans_lt hL_lt
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrpow_lt : ((Matrix.perronRoot (wordProduct (ch n) vSeq)) ^ (1 / (L : ℝ))) ^ (L : ℝ) <
          θ ^ (L : ℝ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (perronRoot_nonneg _) _) hv_lt hL_pos
      rw [← Real.rpow_mul (perronRoot_nonneg _), one_div_mul_cancel hL_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hrpow_lt
      exact ⟨L, hL, vSeq, hrpow_lt⟩
    let L : Fin N → ℕ := fun n ↦ (hex_word n).choose
    have hL_ge1 : ∀ n, 1 ≤ L n := fun n ↦ (hex_word n).choose_spec.1
    have hL_pos : ∀ n, 0 < L n := fun n ↦ by have := hL_ge1 n; omega
    let vSeq : ∀ n : Fin N, Fin (L n) → S n → Fin M := fun n ↦ (hex_word n).choose_spec.2.choose
    have hvSeq : ∀ n : Fin N, perronRoot (wordProduct (ch n) (vSeq n)) < θ ^ (L n) :=
      fun n ↦ (hex_word n).choose_spec.2.choose_spec
    let π : MultiSensorPolicy N M S := multiSensorPersistentRoundRobinPolicy L hL_pos vSeq
    refine ⟨π, fun φ₀ hpos₀ s₀ n ↦ ?_⟩
    by_cases hn_lt : perronRoot (proc n).matA < 1
    · obtain ⟨B, _, hB⟩ := msStepTraceMSE_le_of_perronRoot_lt_one (multiSensorStepPMF ch π)
        (PMF.pure (φ₀, s₀)) (proc n) n hn_lt
      change msAvgMSE (multiSensorStepPMF ch π) (PMF.pure (φ₀, s₀)) (proc n) n < ⊤
      exact lt_of_le_of_lt
        (msAvgMSE_le_of_stepTraceMSE_le (multiSensorStepPMF ch π)
          (PMF.pure (φ₀, s₀)) (proc n) n B hB) ENNReal.ofReal_lt_top
    · have hn_ge : 1 ≤ perronRoot (proc n).matA := not_lt.mp hn_lt
      have hn_le_max : perronRoot (proc n).matA ≤ rhoMax proc := perronRoot_le_rhoMax proc n
      have hprod_n : r_geom * perronRoot (proc n).matA ^ 2 < 1 := by
        have h1 : r_geom < 1 / rhoMax proc ^ 2 := by dsimp only [θ, r_geom]; linarith
        have h2 : r_geom * rhoMax proc ^ 2 < 1 := (lt_div_iff₀ hρ2_pos).mp h1
        have hsq_le : perronRoot (proc n).matA ^ 2 ≤ rhoMax proc ^ 2 := by nlinarith
        nlinarith
      obtain ⟨K_N, hKN_pos, hno_reset⟩ :=
        multiSensor_noReset_tail_bound ch L hL_pos vSeq hθ_nn hθr hvSeq n N
      obtain ⟨B, _, hB⟩ := msStepTraceMSE_le_of_geometric_tail (multiSensorStepPMF ch π)
        (multiSensorStepPMF_aoi_support ch π) hKN_pos (hθ_nn.trans hθr.le) (proc n) n hn_ge hprod_n
        hno_reset φ₀ hpos₀
      change msAvgMSE (multiSensorStepPMF ch π) (PMF.pure (φ₀, s₀)) (proc n) n < ⊤
      exact lt_of_le_of_lt
        (msAvgMSE_le_of_stepTraceMSE_le (multiSensorStepPMF ch π) (PMF.pure (φ₀, s₀)) (proc n) n B
          (hB s₀)) ENNReal.ofReal_lt_top

/-- **Remark 7** (`v1` L1149–1153) spectral equivalence: when all sensors share the same
system spectral radius $\rho(A_1) = \cdots = \rho(A_N)$, the necessary condition
$\max_{1 \le n \le N} \rho(A_n)^2 \lambda_{\infty,n} < 1$ and the sufficient condition
$\rho_{\max}^2 \max_{1 \le n \le N} \lambda_{\infty,n} < 1$ of **Theorem 5** coincide. -/
theorem remark_7_cond_iff {N M : ℕ} [NeZero N] [NeZero M] {S : Fin N → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (heq : ∀ n₁ n₂ : Fin N, Matrix.perronRoot (proc n₁).matA = Matrix.perronRoot (proc n₂).matA) :
    (Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦
      Matrix.perronRoot (proc n).matA ^ 2 * lambdaInf (ch n)) < 1 ↔
    rhoMax proc ^ 2 *
      (Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦ lambdaInf (ch n)) < 1 := by
  obtain ⟨n_max, hn_max⟩ := exists_perronRoot_eq_rhoMax proc
  have hsq_eq : ∀ n : Fin N, Matrix.perronRoot (proc n).matA ^ 2 = rhoMax proc ^ 2 := fun n ↦ by
    rw [heq n n_max, hn_max]
  simp_rw [hsq_eq]
  by_cases hρ0 : rhoMax proc ^ 2 = 0
  · simp [hρ0]
  · have hρ_pos : 0 < rhoMax proc ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hρ0)
    rw [Finset.sup'_lt_iff, ← lt_div_iff₀' hρ_pos]
    simp_rw [← lt_div_iff₀' hρ_pos]
    rw [Finset.sup'_lt_iff]

section Remark7EqualRadii
variable {N M : ℕ} [NeZero N] [NeZero M] {S : Fin N → Type u}
  [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]
  [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
  {l r : Fin N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]

/-- **Remark 7** (`v1` L1149–1153, `v1` Theorem 5): when all sensors have identical
system spectral radius $\rho(A_1) = \cdots = \rho(A_N)$, the necessary and sufficient
stabilizability conditions of **Theorem 5** coincide, so the system is uniformly mean-square
stabilizable if and only if $\rho_{\max}^2 \max_{1 \le n \le N} \lambda_{\infty,n} < 1$. -/
theorem remark_7_equal_radii (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (heq : ∀ n₁ n₂ : Fin N, Matrix.perronRoot (proc n₁).matA = Matrix.perronRoot (proc n₂).matA) :
    IsMultiSensorStabilizable ch proc ↔
      rhoMax proc ^ 2 *
        (Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦ lambdaInf (ch n)) < 1 :=
  ⟨fun hstab ↦ (remark_7_cond_iff ch proc heq).mp (theorem_5_necessity ch proc hstab),
   theorem_5_sufficiency ch proc⟩

/-- Pointwise initial-state equivalence for **Remark 7** (`v1` L1149–1153): when all
sensors share identical spectral radius $\rho(A_1) = \cdots = \rho(A_N)$, for any valid initial
state `(φ₀, s₀)`, `IsMultiSensorStabilizableAt ch proc φ₀ s₀` holds if and only if
$\rho_{\max}^2 \max_{1 \le n \le N} \lambda_{\infty,n} < 1$. -/
theorem remark_7_equal_radii_at (ch : (n : Fin N) → MarkovFadingChannel (S n) M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (heq : ∀ n₁ n₂ : Fin N, Matrix.perronRoot (proc n₁).matA = Matrix.perronRoot (proc n₂).matA)
    (φ₀ : Fin N → ℕ) (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : JointCh S) :
    IsMultiSensorStabilizableAt ch proc φ₀ s₀ ↔
      rhoMax proc ^ 2 *
        (Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦ lambdaInf (ch n)) < 1 :=
  ⟨fun h ↦ (remark_7_cond_iff ch proc heq).mp
    (theorem_5_necessity_of_stabilizableAt ch proc hφ₀ s₀ h),
   fun hsuf ↦ (theorem_5_sufficiency ch proc hsuf).stabilizableAt hφ₀ s₀⟩

end Remark7EqualRadii

end MultiWirelessSensorsTheorem5
attribute [nolint defsWithUnderscore] JointCh jointChannelPMF MultiSensorPolicy
  multiSensorOutcomePMF multiSensorStepPMF multiSensorDist multiSensorKernel multiSensorLaw
  multiSensorStepTraceMSE multiSensorAvgMSE IsMultiSensorStableUnder IsMultiSensorStabilizable
  IsMultiSensorStabilizableAt
end Papers.arxiv_2104_04181
