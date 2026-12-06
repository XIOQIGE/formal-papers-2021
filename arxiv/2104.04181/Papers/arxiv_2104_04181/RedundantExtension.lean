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

/-!
# Redundant Multi-Channel Transmissions Extension (Section IV-C)

Formalizes Section IV-C of the earlier `v1` preprint (`v1 Section IV-C`,
`v1 Theorem 4`, `Remark 6`, `v1` L1081–1084):

1. **Redundant channel assignments & closed-loop dynamics**: `RedundantAction`,
   `RedundantPolicy`, `redundantDropProb`, `redundantSensorOutcomePMF`,
   `redundantJointOutcomePMF`, `redundantStepPMF`, `redundantKernel`, `redundantLaw`,
   `redundantDist`, `redundantStepTraceMSE`, `redundantAvgMSE`, `IsRedundantStableUnder`,
   `IsRedundantStabilizable`, `IsRedundantStabilizableAt`.
2. **Effective error matrix & spectral indicator**: $\mathbf{M}' = \mathbf{M} -
   \tilde{\mathbf{M}}'$ (`redundantErrMat`, `redundantErrMat_ofBinary_apply`) and
   $\lambda'_\infty = \rho(\mathbf{M}')$ (`redundantLambdaInf`,
   `lambdaInf_effectiveRedundantChannel`).
3. **`v1` Theorem 4 & Remark 6 (`v1` L1081–1084)**: necessary and
   sufficient mean-square stabilizability criterion $\rho_{\max}^2 \lambda'_\infty < 1$
   (`theorem_4_necessity`, `theorem_4_sufficiency`, `theorem_4_iff`, `theorem_4_at_iff`), and the
   memoryless i.i.d. `M`-channel binary fading specialization $\rho_{\max}^2 p^M < 1$
   (`iidBinaryChannel`, `redundantLambdaInf_iidBinaryChannel`, `remark_6_iid_binary_iff`).

## Source notes

Formalizes Section IV-C of the earlier `v1` preprint (omitted in `v3`); see `README.md` for details.
-/

public section

namespace Papers.arxiv_2104_04181

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section RedundantChainHelpers

private lemma pmf_map_const {α β : Type*} (μ : PMF α) (c : β) : μ.map (fun _ ↦ c) = PMF.pure c := by
  ext y; rw [PMF.map_apply, PMF.pure_apply]; by_cases hy : y = c
  · subst hy; simp
  · simp [hy]

private lemma sum_pmf_bool_coord {N : ℕ} (μ : PMF (Fin N → Bool)) (n : Fin N) (h : Bool → ℝ≥0∞) :
    (∑ γ : Fin N → Bool, μ γ * h (γ n)) =
      (∑ γ : Fin N → Bool, if γ n = true then μ γ else 0) * h true +
      (∑ γ : Fin N → Bool, if γ n = false then μ γ else 0) * h false := by
  have hpoint : ∀ γ : Fin N → Bool, μ γ * h (γ n) =
      (if γ n = true then μ γ else 0) * h true + (if γ n = false then μ γ else 0) * h false :=
    fun γ ↦ by cases hγ : γ n <;> simp
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_mul]

private lemma finset_prod_le_one_of_icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  revert h0 h1
  refine Finset.induction_on s (fun _ _ ↦ by simp) fun a s ha ih h0 h1 ↦ ?_
  rw [Finset.prod_insert ha]
  exact (mul_le_of_le_one_right (h0 a (Finset.mem_insert_self a s))
    (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))).trans (h1 a (Finset.mem_insert_self a s))

private noncomputable def redStepTraceMSE {N : ℕ} {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {l r : Type*} [Fintype l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω))
    (μ₀ : PMF ((Fin N → ℕ) × Ω)) (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (traceErr p ((ω t).1 n))
    ∂(TauCeti.Probability.markovChainLaw μ₀.toMeasure (Kernel.ofPMF step))

private noncomputable def redAvgMSE {N : ℕ} {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {l r : Type*} [Fintype l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω))
    (μ₀ : PMF ((Fin N → ℕ) × Ω)) (p : DiscreteLTI l r) (n : Fin N) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℕ ↦ (∑ t ∈ Finset.range T, redStepTraceMSE step μ₀ p n t) / (T : ℝ≥0∞)) Filter.atTop

private lemma redAvgMSE_eq_top_of_tendsto_atTop {N : ℕ} {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {l r : Type*} [Fintype l]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω))
    (μ₀ : PMF ((Fin N → ℕ) × Ω)) (p : DiscreteLTI l r) (n : Fin N)
    (hdiv : ∀ C : ℝ, ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ENNReal.ofReal C ≤ redStepTraceMSE step μ₀ p n t) :
    redAvgMSE step μ₀ p n = ⊤ := by
  rw [redAvgMSE, eq_top_iff]; refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, hr_lt⟩ := exists_gt (a.toReal)
  have har : a < ENNReal.ofReal (max r 0 + 1) :=
    (ENNReal.ofReal_toReal (ne_top_of_lt ha)).symm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [le_max_left r 0]))
  let K : ℝ := 2 * (max r 0 + 1); have hK_pos : 0 < K := by dsimp only [K]; positivity
  obtain ⟨t₀, ht₀⟩ := hdiv K
  have hev : ∀ᶠ T in Filter.atTop, ENNReal.ofReal (max r 0 + 1) ≤
      (∑ t ∈ Finset.range T, redStepTraceMSE step μ₀ p n t) / (T : ℝ≥0∞) := by
    rw [Filter.eventually_atTop]; refine ⟨2 * t₀ + 2, fun T hT ↦ ?_⟩
    have hsum_ge : ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K ≤
        ∑ t ∈ Finset.range T, redStepTraceMSE step μ₀ p n t :=
      calc ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K
          = ∑ _t ∈ Finset.Ico t₀ T, ENNReal.ofReal K := by simp [Nat.card_Ico]
        _ ≤ ∑ t ∈ Finset.Ico t₀ T, redStepTraceMSE step μ₀ p n t :=
            Finset.sum_le_sum fun t ht ↦ ht₀ t (Finset.mem_Ico.mp ht).1
        _ ≤ ∑ t ∈ Finset.range T, redStepTraceMSE step μ₀ p n t :=
            Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
    have hreal : (T : ℝ) * (max r 0 + 1) ≤ ((T - t₀ : ℕ) : ℝ) * K := by
      have : (2 * t₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 2 * t₀ ≤ T)
      rw [Nat.cast_sub (by omega)]; dsimp only [K]; nlinarith [le_max_right r 0]
    have hhalf : (T : ℝ≥0∞) * ENNReal.ofReal (max r 0 + 1) ≤
        ((T - t₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg T), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hreal
    calc ENNReal.ofReal (max r 0 + 1)
        = ((T : ℝ≥0∞) * ENNReal.ofReal (max r 0 + 1)) / (T : ℝ≥0∞) := by
          rw [mul_comm, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
            (ENNReal.natCast_ne_top T)]
      _ ≤ (∑ t ∈ Finset.range T, redStepTraceMSE step μ₀ p n t) / (T : ℝ≥0∞) :=
          ENNReal.div_le_div_right (hhalf.trans hsum_ge) _
  exact har.trans_le (Filter.le_limsup_of_frequently_le hev.frequently)

private lemma red_mem_support_iteratedPMF_aoi {N : ℕ} {Ω : Type*}
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω))
    (hstep_aoi : ∀ st st', st' ∈ (step st).support → ∀ i, st'.1 i = 1 ∨ st'.1 i = st.1 i + 1)
    (st₀ : (Fin N → ℕ) × Ω) (t : ℕ)
    {st : (Fin N → ℕ) × Ω} (hmem : st ∈ (iteratedPMF step (PMF.pure st₀) t).support) :
    (∀ i, 1 ≤ st₀.1 i) → ∀ i, 1 ≤ st.1 i := by
  induction t generalizing st with
  | zero =>
    rw [iteratedPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem; exact fun h ↦ h
  | succ t ih =>
    rw [iteratedPMF_succ, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st₁, hmem₁, hstep⟩ := hmem
    intro h0 i; have hi := ih hmem₁ h0 i; rcases hstep_aoi st₁ st hstep i with h1 | hinc <;> omega

private lemma red_exists_primitive_floor {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} (hStoch : ProbabilityTheory.IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) :
    ∃ (K₀ : ℕ) (δ_min : ℝ), 0 < K₀ ∧ 0 < δ_min ∧
      ∀ (u : ℕ), K₀ ≤ u → ∀ (s₀ iStar : S), δ_min ≤ (P ^ u) s₀ iStar := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := primitive_exists_pow_pos hIrr hAp
  let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : S × S ↦ (P ^ K₀) p.1 p.2
  refine ⟨K₀, δ_min, hK₀_pos, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hK₀ p.1 p.2,
    fun u hu s₀ iStar ↦ ?_⟩
  rw [show u = (u - K₀) + K₀ by omega, pow_add, Matrix.mul_apply]
  have hpow := hStoch.pow (u - K₀)
  calc δ_min = ∑ r : S, (P ^ (u - K₀)) s₀ r * δ_min := by
        rw [← Finset.sum_mul, hpow.row_sum s₀, one_mul]
    _ ≤ ∑ r : S, (P ^ (u - K₀)) s₀ r * (P ^ K₀) r iStar := Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.inf'_le (fun p : S × S ↦ (P ^ K₀) p.1 p.2) (Finset.mem_univ (r, iStar)))
          (hpow.nonneg s₀ r)

private lemma red_iteratedChannelPMF_pure_eq {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s₀ s₁ : S) (u : ℕ) :
    iteratedPMF ch.channelPMF (PMF.pure s₀) u s₁ = ENNReal.ofReal ((ch.transMat ^ u) s₀ s₁) := by
  induction u generalizing s₁ with
  | zero => by_cases h : s₀ = s₁ <;> simp [h, eq_comm]
  | succ u ih =>
    rw [iteratedPMF_succ, PMF.bind_apply, tsum_fintype, pow_succ, Matrix.mul_apply,
      ENNReal.ofReal_sum_of_nonneg fun r _ ↦
        mul_nonneg (pow_apply_nonneg ch.trans_stoch.nonneg u s₀ r) (ch.trans_stoch.nonneg r s₁)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ih r, MarkovFadingChannel.channelPMF_apply,
      ENNReal.ofReal_mul (pow_apply_nonneg ch.trans_stoch.nonneg u s₀ r)]

private lemma red_subset_rho_pow_sum_bound {rho : ℝ} (hrho_nn : 0 ≤ rho) (T X : ℕ) :
    (∑ L ∈ Finset.Ico 1 (T + 1), if 1 + L ≤ X then rho ^ (2 * L) else 0) ≤
      rho ^ 2 * ∑ k ∈ Finset.range X, rho ^ (2 * k) := by
  rw [Finset.mul_sum, ← Finset.sum_filter]
  let f : ℕ → ℕ := fun L ↦ L - 1
  let s : Finset ℕ := (Finset.Ico 1 (T + 1)).filter (fun L ↦ 1 + L ≤ X)
  change (∑ L ∈ s, rho ^ (2 * L)) ≤ ∑ k ∈ Finset.range X, rho ^ 2 * rho ^ (2 * k)
  refine Finset.sum_le_sum_of_injOn f
    (fun L₁ h₁ L₂ h₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at h₁ h₂; dsimp only [f] at heq; omega)
    (Finset.image_subset_iff.mpr fun L hL ↦ by
      rw [Finset.mem_filter, Finset.mem_Ico] at hL; rw [Finset.mem_range]; dsimp only [f]; omega)
    (fun L hL ↦ by
      rw [Finset.mem_filter, Finset.mem_Ico] at hL; dsimp only [f]
      rw [show 2 * L = 2 + 2 * (L - 1) by omega, pow_add])
    (fun k _ _ ↦ mul_nonneg (sq_nonneg rho) (pow_nonneg hrho_nn (2 * k)))

private lemma red_lintegral_finset_sum_countable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ℕ) (f : ℕ → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun a s ha ih hf ↦ ?_
  simp_rw [Finset.sum_insert ha]
  rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
    ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma red_bellman_aoi_tail_bound {N M₀ : ℕ} [NeZero M₀]
    {Ω S₀ : Type*} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype S₀] [DecidableEq S₀]
    (step : ((Fin N → ℕ) × Ω) → PMF ((Fin N → ℕ) × Ω))
    (ch₀ : MarkovFadingChannel S₀ M₀) (proj : Ω → S₀) (n₀ : Fin N)
    (hstep_bell : ∀ (m : ℕ) (φ : Fin N → ℕ) (s : Ω) (u : S₀ → ℝ),
      1 ≤ m → m ≤ φ n₀ → (∀ y : S₀, 0 ≤ u y) →
      ENNReal.ofReal ((bellmanOp ch₀) u (proj s)) ≤
        ∫⁻ st₁, (if m + 1 ≤ st₁.1 n₀ then ENNReal.ofReal (u (proj st₁.2)) else 0)
          ∂(step (φ, s)).toMeasure) :
    ∀ (k m : ℕ), 1 ≤ m → ∀ (φ : Fin N → ℕ) (s : Ω), m ≤ φ n₀ →
      ENNReal.ofReal ((bellmanOp ch₀)^[k] (1 : S₀ → ℝ) (proj s)) ≤
        ∫⁻ st', (if m + k ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
          ∂(iteratedPMF step (PMF.pure (φ, s)) k).toMeasure := by
  intro k; induction k with
  | zero =>
    intro m _ φ s hφ
    rw [Function.iterate_zero, id_eq, Pi.one_apply, ENNReal.ofReal_one, iteratedPMF_zero,
      PMF.toMeasure_pure, lintegral_dirac]; simp [hφ]
  | succ k ih =>
    intro m hm φ s hφ
    rw [iteratedPMF_succ_pure, lintegral_toMeasure_bind]
    let u : S₀ → ℝ := (bellmanOp ch₀)^[k] (1 : S₀ → ℝ)
    have hu_nn : ∀ y : S₀, 0 ≤ u y := by
      have hiter : ∀ r : ℕ, ∀ y : S₀, 0 ≤ (bellmanOp ch₀)^[r] (1 : S₀ → ℝ) y := by
        intro r; induction r with
        | zero => intro y; simp
        | succ r ihr => intro y; rw [Function.iterate_succ_apply']; exact bellmanOp_nonneg ch₀ ihr y
      exact hiter k
    calc ENNReal.ofReal ((bellmanOp ch₀)^[k + 1] (1 : S₀ → ℝ) (proj s))
        = ENNReal.ofReal ((bellmanOp ch₀) u (proj s)) := by rw [Function.iterate_succ_apply']
      _ ≤ ∫⁻ st₁, (if m + 1 ≤ st₁.1 n₀ then ENNReal.ofReal (u (proj st₁.2)) else 0)
            ∂(step (φ, s)).toMeasure := hstep_bell m φ s u hm hφ hu_nn
      _ = ∑' st₁, step (φ, s) st₁ *
            (if m + 1 ≤ st₁.1 n₀ then ENNReal.ofReal (u (proj st₁.2)) else 0) :=
          lintegral_toMeasure_eq_tsum _ _
      _ ≤ ∑' st₁, step (φ, s) st₁ *
            ∫⁻ st', (if m + (k + 1) ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
              ∂(iteratedPMF step (PMF.pure st₁) k).toMeasure := by
          refine tsum_le_tsum fun st₁ ↦ mul_le_mul_right ?_ _
          by_cases hst₁ : m + 1 ≤ st₁.1 n₀
          · simp only [hst₁, ↓reduceIte]
            rw [show (fun st' : (Fin N → ℕ) × Ω ↦
                if m + (k + 1) ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0) =
                fun st' ↦ if (m + 1) + k ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0 by
              ext st'; congr 1; exact propext (by omega)]
            exact ih (m + 1) (by omega) st₁.1 st₁.2 hst₁
          · simp [hst₁]

private lemma redAvgMSE_eq_top_of_bellman_bound {N M₀ : ℕ} [NeZero M₀]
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
    redAvgMSE step (PMF.pure (φ₀, s₀)) p n₀ = ⊤ := by
  classical
  let rho : ℝ := Matrix.perronRoot p.matA
  have hrho_nn : 0 ≤ rho := perronRoot_nonneg _
  have hprod_ge : 1 ≤ rho ^ 2 * lambdaInf ch₀ := le_of_not_gt hge
  have hrho_sq_ge : 1 ≤ rho ^ 2 := by
    have := lambdaInf_le_one ch₀; have := lambdaInf_nonneg ch₀; nlinarith [sq_nonneg rho]
  have hrho_sq_pos : 0 < rho ^ 2 := lt_of_lt_of_le zero_lt_one hrho_sq_ge
  obtain ⟨K₀, δ_min, _, hδ_pos, hδ_bound⟩ :=
    red_exists_primitive_floor ch₀.trans_stoch ch₀.trans_irr ch₀.trans_ap
  obtain ⟨η, hη_pos, hη_sum⟩ := lemma_c_lower_sum p
  have htail : ∀ {L t : ℕ}, 1 ≤ L → K₀ + L ≤ t →
      ENNReal.ofReal (δ_min * lambdaInf ch₀ ^ L) ≤
        ∫⁻ st', (if 1 + L ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
          ∂(iteratedPMF step (PMF.pure (φ₀, s₀)) t).toMeasure := by
    intro L t hL ht
    obtain ⟨iStar, hiStar⟩ := exists_state_lambdaInf_pow_le_bellmanOp ch₀ hL
    rw [show t = (t - L) + L by omega, iteratedPMF_add, lintegral_toMeasure_bind]
    have hmarg_le : ENNReal.ofReal δ_min ≤
        ∑' st : (Fin N → ℕ) × Ω,
          if proj st.2 = iStar then iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L) st else 0 := by
      have hmap_eq : ((iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L)).map
          (fun st' ↦ proj st'.2)) iStar =
          ∑' st : (Fin N → ℕ) × Ω,
            if proj st.2 = iStar then iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L) st else 0 := by
        rw [PMF.map_apply]; refine tsum_congr fun st ↦ ?_
        by_cases h : iStar = proj st.2 <;> simp [h, eq_comm]
      rw [← hmap_eq, hmarg, red_iteratedChannelPMF_pure_eq]
      exact ENNReal.ofReal_le_ofReal (hδ_bound (t - L) (by omega) (proj s₀) iStar)
    calc ENNReal.ofReal (δ_min * lambdaInf ch₀ ^ L)
        = ENNReal.ofReal δ_min * ENNReal.ofReal (lambdaInf ch₀ ^ L) := ENNReal.ofReal_mul hδ_pos.le
      _ ≤ (∑' st, if proj st.2 = iStar then
            iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L) st else 0) *
            ENNReal.ofReal (lambdaInf ch₀ ^ L) := mul_le_mul_left hmarg_le _
      _ = ∑' st, (if proj st.2 = iStar then
            iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L) st *
              ENNReal.ofReal (lambdaInf ch₀ ^ L) else 0) := by
          rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun st ↦ ?_
          by_cases h : proj st.2 = iStar <;> simp [h]
      _ ≤ _ := by
          refine tsum_le_tsum fun st ↦ ?_
          by_cases hst_eq : proj st.2 = iStar
          · simp only [hst_eq, ↓reduceIte]
            by_cases hprob : iteratedPMF step (PMF.pure (φ₀, s₀)) (t - L) st = 0
            · simp [hprob]
            · have haoi := red_mem_support_iteratedPMF_aoi step hstep_aoi (φ₀, s₀)
                (t - L) ((PMF.mem_support_iff _ _).mpr hprob) hφ₀ n₀
              have hbell' : ENNReal.ofReal (lambdaInf ch₀ ^ L) ≤
                  ENNReal.ofReal ((bellmanOp ch₀)^[L] (1 : S₀ → ℝ) (proj st.2)) := by
                simpa only [hst_eq] using ENNReal.ofReal_le_ofReal hiStar
              exact mul_le_mul_right (hbell'.trans (hbell L 1 le_rfl st.1 st.2 haoi)) _
          · simp [hst_eq]
  refine redAvgMSE_eq_top_of_tendsto_atTop step (PMF.pure (φ₀, s₀)) p n₀ fun C ↦ ?_
  obtain ⟨T, hT⟩ := exists_nat_ge (max C 0 * rho ^ 2 / (η * δ_min))
  refine ⟨K₀ + T, fun t ht ↦ ?_⟩
  let μt : Measure ((Fin N → ℕ) × Ω) := (iteratedPMF step (PMF.pure (φ₀, s₀)) t).toMeasure
  have hint_le : (∑ L ∈ Finset.Ico 1 (T + 1),
        ∫⁻ st, ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)) ∂μt) ≤
      ENNReal.ofReal (rho ^ 2) * redStepTraceMSE step (PMF.pure (φ₀, s₀)) p n₀ t := by
    rw [← red_lintegral_finset_sum_countable μt _ _ (fun _ _ ↦ measurable_of_countable _),
      redStepTraceMSE,
      lintegral_markovChainLaw_eval_ofPMF step (PMF.pure (φ₀, s₀))
        (fun st ↦ ENNReal.ofReal (traceErr p (st.1 n₀))) t,
      ← lintegral_const_mul _ (measurable_of_countable _)]
    refine lintegral_mono fun st ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun L _ ↦ by
      by_cases h : 1 + L ≤ st.1 n₀ <;> simp only [h, ↓reduceIte, mul_zero] <;> positivity),
      ← Finset.mul_sum, ← ENNReal.ofReal_mul hrho_sq_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc η * (∑ L ∈ Finset.Ico 1 (T + 1), if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)
        ≤ rho ^ 2 * (η * ∑ k ∈ Finset.range (st.1 n₀), rho ^ (2 * k)) := by
          have := mul_le_mul_of_nonneg_left
            (red_subset_rho_pow_sum_bound hrho_nn T (st.1 n₀)) hη_pos.le
          linarith [this]
      _ ≤ rho ^ 2 * traceErr p (st.1 n₀) :=
          mul_le_mul_of_nonneg_left (hη_sum (st.1 n₀)) hrho_sq_pos.le
  have hterm_ge : ∀ L ∈ Finset.Ico 1 (T + 1),
      ENNReal.ofReal (η * δ_min) ≤
        ∫⁻ st, ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)) ∂μt := by
    intro L hL
    have hL_ge := (Finset.mem_Ico.mp hL).1
    have hL_le : L ≤ T := by have hlt := (Finset.mem_Ico.mp hL).2; omega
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
        ≤ ENNReal.ofReal ((η * rho ^ (2 * L)) * (δ_min * lambdaInf ch₀ ^ L)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ η * δ_min by positivity)
          linarith [this]
      _ = ENNReal.ofReal (η * rho ^ (2 * L)) * ENNReal.ofReal (δ_min * lambdaInf ch₀ ^ L) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := mul_le_mul_right (htail hL_ge (by omega : K₀ + L ≤ t)) _
  have hT_bound : ENNReal.ofReal (C * rho ^ 2) ≤
      ENNReal.ofReal (rho ^ 2) * redStepTraceMSE step (PMF.pure (φ₀, s₀)) p n₀ t := by
    have hreal_T : C * rho ^ 2 ≤ (T : ℝ) * (η * δ_min) := by
      have h2 := (div_le_iff₀ (by positivity)).mp hT
      nlinarith [le_max_left C 0, le_max_right C 0]
    calc ENNReal.ofReal (C * rho ^ 2)
        ≤ ENNReal.ofReal ((T : ℝ) * (η * δ_min)) := ENNReal.ofReal_le_ofReal hreal_T
      _ = ∑ _L ∈ Finset.Ico 1 (T + 1), ENNReal.ofReal (η * δ_min) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast]; simp [Nat.card_Ico]
      _ ≤ _ := (Finset.sum_le_sum hterm_ge).trans hint_le
  rw [ENNReal.ofReal_mul' hrho_sq_pos.le, mul_comm (ENNReal.ofReal C)] at hT_bound
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hrho_sq_pos).ne'
    ENNReal.ofReal_ne_top).mp hT_bound

end RedundantChainHelpers

section RedundantTransmissionsModel

/-- Admissible redundant-transmission channel assignment (`v1 Section IV-C`): each
sensor packet may simultaneously use a subset of frequency channels, while distinct sensors are
assigned pairwise disjoint channel subsets. -/
@[ext]
structure RedundantAction (N M : ℕ) where
  /-- Subset of frequency channels assigned to each sensor `n ∈ Fin N`. -/
  assign : Fin N → Finset (Fin M)
  /-- Distinct sensors are assigned pairwise disjoint subsets of channels. -/
  channel_disj : ∀ n₁ n₂, n₁ ≠ n₂ → Disjoint (assign n₁) (assign n₂)

/-- Redundant action allocating all `M` frequency channels exclusively to sensor `n`. -/
def RedundantAction.allToOne (N M : ℕ) (n : Fin N) : RedundantAction N M where
  assign := fun k ↦ if k = n then Finset.univ else ∅
  channel_disj := fun n₁ n₂ hne ↦ by
    by_cases h₁ : n₁ = n <;> by_cases h₂ : n₂ = n
    · exact False.elim (hne (h₁.trans h₂.symm))
    · simp only [h₁, h₂, ↓reduceIte, Finset.disjoint_empty_right]
    · simp only [h₁, h₂, ↓reduceIte, Finset.disjoint_empty_left]
    · simp only [h₁, h₂, ↓reduceIte, Finset.disjoint_empty_left]

@[simp]
lemma RedundantAction.allToOne_assign_self (N M : ℕ) (n : Fin N) :
    (RedundantAction.allToOne N M n).assign n = Finset.univ := by simp [RedundantAction.allToOne]

@[simp]
lemma RedundantAction.allToOne_assign_ne (N M : ℕ) {n k : Fin N} (hk : k ≠ n) :
    (RedundantAction.allToOne N M n).assign k = ∅ := by simp [RedundantAction.allToOne, hk]

/-- Deterministic stationary scheduling policy under redundant transmissions. -/
abbrev RedundantPolicy (N M : ℕ) (S : Type*) := (Fin N → ℕ) → S → RedundantAction N M

/-- Combined packet dropout probability `∏ m ∈ C, ch.dropProb s_cur m` when transmitting
redundantly across channel subset `C` at channel state `s_cur` (`= 1` when `C = ∅`). -/
def redundantDropProb {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (C : Finset (Fin M)) : ℝ :=
  ∏ m ∈ C, ch.dropProb s_cur m

lemma redundantDropProb_def {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (C : Finset (Fin M)) :
    redundantDropProb ch s_cur C = ∏ m ∈ C, ch.dropProb s_cur m := by rfl

@[simp]
lemma redundantDropProb_empty {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) : redundantDropProb ch s_cur ∅ = 1 := by
  let _ := ch.dropProb
  simp [redundantDropProb]

lemma redundantDropProb_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (C : Finset (Fin M)) :
    0 ≤ redundantDropProb ch s_cur C := Finset.prod_nonneg fun m _ ↦ (ch.drop_mem_icc s_cur m).1

lemma redundantDropProb_le_one {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (C : Finset (Fin M)) :
    redundantDropProb ch s_cur C ≤ 1 :=
  finset_prod_le_one_of_icc C (fun m ↦ ch.dropProb s_cur m)
    (fun m _ ↦ (ch.drop_mem_icc s_cur m).1) (fun m _ ↦ (ch.drop_mem_icc s_cur m).2)

lemma redundantDropProb_mem_icc {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (C : Finset (Fin M)) :
    redundantDropProb ch s_cur C ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨redundantDropProb_nonneg ch s_cur C, redundantDropProb_le_one ch s_cur C⟩

lemma redundantDropProb_univ_le {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (C : Finset (Fin M)) :
    redundantDropProb ch s_cur Finset.univ ≤ redundantDropProb ch s_cur C := by
  dsimp only [redundantDropProb]; rw [← Finset.prod_sdiff (Finset.subset_univ C)]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun m _ ↦ (ch.drop_mem_icc s_cur m).1)
    (finset_prod_le_one_of_icc _ (fun m ↦ ch.dropProb s_cur m)
      (fun m _ ↦ (ch.drop_mem_icc s_cur m).1) (fun m _ ↦ (ch.drop_mem_icc s_cur m).2))

theorem redundantDropProb_ofBinary_univ {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (transMat : Matrix S S ℝ) (isOn : S → Fin M → Bool)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic) (s_cur : S) :
    redundantDropProb (MarkovFadingChannel.ofBinary transMat isOn hStoch hIrr hAp) s_cur
      Finset.univ = if (∀ m, isOn s_cur m = false) then 1 else 0 := by
  dsimp only [redundantDropProb]
  by_cases hall : ∀ m : Fin M, isOn s_cur m = false
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall; obtain ⟨m₀, hm₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [Bool.eq_true_of_not_eq_false hm₀])

/-- Bernoulli transmission-outcome PMF for a sensor assigned channel subset `C` at state `s_cur`. -/
noncomputable def redundantSensorOutcomePMF {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (C : Finset (Fin M)) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (1 - redundantDropProb ch s_cur C)
    else ENNReal.ofReal (redundantDropProb ch s_cur C)) <| by
    have hm := redundantDropProb_mem_icc ch s_cur C
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hm.2) hm.1]; ring_nf; exact ENNReal.ofReal_one

@[simp]
lemma redundantSensorOutcomePMF_false {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (C : Finset (Fin M)) :
    redundantSensorOutcomePMF ch s_cur C false = ENNReal.ofReal (redundantDropProb ch s_cur C) := by
  let _ := ch.dropProb
  simp [redundantSensorOutcomePMF]

@[simp]
lemma redundantSensorOutcomePMF_true {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (C : Finset (Fin M)) :
    redundantSensorOutcomePMF ch s_cur C true =
      ENNReal.ofReal (1 - redundantDropProb ch s_cur C) := by
  let _ := ch.dropProb
  simp [redundantSensorOutcomePMF]

lemma redundantSensorOutcomePMF_empty_false {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) :
    redundantSensorOutcomePMF ch s_cur ∅ false = 1 := by
  simp [redundantSensorOutcomePMF_false ch, redundantDropProb_empty ch]

lemma redundantSensorOutcomePMF_empty_true {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) :
    redundantSensorOutcomePMF ch s_cur ∅ true = 0 := by
  simp [redundantSensorOutcomePMF_true ch, redundantDropProb_empty ch]

/-- Product PMF of conditionally independent packet outcomes under redundant action `a`. -/
noncomputable def redundantJointOutcomePMF {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (a : RedundantAction N M) : PMF (Fin N → Bool) :=
  PMF.ofFintype (fun γ ↦ ∏ n : Fin N, redundantSensorOutcomePMF ch s_cur (a.assign n) (γ n)) <| by
    rw [← Fintype.prod_sum fun n b ↦ redundantSensorOutcomePMF ch s_cur (a.assign n) b]
    exact Finset.prod_eq_one fun n _ ↦ by
      simpa [tsum_fintype] using (redundantSensorOutcomePMF ch s_cur (a.assign n)).tsum_coe

@[simp]
lemma redundantJointOutcomePMF_apply {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (a : RedundantAction N M) (γ : Fin N → Bool) :
    redundantJointOutcomePMF ch s_cur a γ =
      ∏ n : Fin N, redundantSensorOutcomePMF ch s_cur (a.assign n) (γ n) := by
  let _ := (ch.dropProb, a.assign)
  simp [redundantJointOutcomePMF]

theorem redundantJointOutcomePMF_marginal_bool {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) (a : RedundantAction N M)
    (n : Fin N) (b : Bool) :
    ∑ γ : Fin N → Bool, (if γ n = b then redundantJointOutcomePMF ch s_cur a γ else 0) =
      redundantSensorOutcomePMF ch s_cur (a.assign n) b := by
  let w : Fin N → Bool → ℝ≥0∞ := fun k c ↦
    if k = n then (if c = b then redundantSensorOutcomePMF ch s_cur (a.assign k) c else 0)
    else redundantSensorOutcomePMF ch s_cur (a.assign k) c
  have hprod_sum : (∏ k : Fin N, ∑ c : Bool, w k c) =
      ∑ γ : Fin N → Bool, ∏ k : Fin N, w k (γ k) := Fintype.prod_sum w
  have hlhs : ∏ k : Fin N, ∑ c : Bool, w k c =
      redundantSensorOutcomePMF ch s_cur (a.assign n) b := by
    rw [Finset.prod_eq_single n]
    · simp [w]
    · intro k _ hkn
      have hsum : ∑ c : Bool, redundantSensorOutcomePMF ch s_cur (a.assign k) c = 1 := by
        simpa [tsum_fintype] using (redundantSensorOutcomePMF ch s_cur (a.assign k)).tsum_coe
      simpa [w, hkn] using hsum
    · simp
  have hrhs : (∑ γ : Fin N → Bool, ∏ k : Fin N, w k (γ k)) =
      ∑ γ : Fin N → Bool, (if γ n = b then redundantJointOutcomePMF ch s_cur a γ else 0) := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγ : γ n = b
    · simp only [hγ, ↓reduceIte, redundantJointOutcomePMF_apply]
      exact Finset.prod_congr rfl fun k _ ↦ by by_cases hk : k = n <;> simp [w, hk, hγ]
    · simp only [hγ, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ n) (by simp [w, hγ])
  rw [← hrhs, ← hprod_sum, hlhs]

/-- One-step closed-loop AoI-and-channel transition PMF under redundant policy `π`. -/
noncomputable def redundantStepPMF {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (st : (Fin N → ℕ) × S) :
    PMF ((Fin N → ℕ) × S) :=
  (ch.channelPMF st.2).bind fun s_cur ↦
    (redundantJointOutcomePMF ch s_cur (π st.1 st.2)).map fun γ ↦
      (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur)

lemma redundantStepPMF_def {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (st : (Fin N → ℕ) × S) :
    redundantStepPMF ch π st = (ch.channelPMF st.2).bind fun s_cur ↦
      (redundantJointOutcomePMF ch s_cur (π st.1 st.2)).map fun γ ↦
        (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur) := by rfl

/-- Closed-loop Markov kernel on `(Fin N → ℕ) × S` under redundant policy `π`. -/
noncomputable def redundantKernel {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} (ch : MarkovFadingChannel S M)
    (π : RedundantPolicy N M S) : Kernel ((Fin N → ℕ) × S) ((Fin N → ℕ) × S) :=
  Kernel.ofPMF (redundantStepPMF ch π)

lemma redundantKernel_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} (ch : MarkovFadingChannel S M)
    (π : RedundantPolicy N M S) :
    redundantKernel ch π = Kernel.ofPMF (redundantStepPMF ch π) := by rfl

instance instIsMarkovKernelRedundantKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) :
    IsMarkovKernel (redundantKernel ch π) := by dsimp only [redundantKernel]; infer_instance

/-- Path law of the closed-loop AoI-and-channel chain under redundant policy `π`. -/
noncomputable def redundantLaw {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} (ch : MarkovFadingChannel S M)
    (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    Measure (ℕ → (Fin N → ℕ) × S) :=
  TauCeti.Probability.markovChainLaw μ₀.toMeasure (redundantKernel ch π)

lemma redundantLaw_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} (ch : MarkovFadingChannel S M)
    (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    redundantLaw ch π μ₀ =
      TauCeti.Probability.markovChainLaw μ₀.toMeasure (redundantKernel ch π) := by rfl

instance instIsProbabilityMeasureRedundantLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    IsProbabilityMeasure (redundantLaw ch π μ₀) := by dsimp only [redundantLaw]; infer_instance

/-- Time-`t` marginal PMF of the closed-loop chain under redundant policy `π`. -/
noncomputable def redundantDist {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    ℕ → PMF ((Fin N → ℕ) × S) :=
  iteratedPMF (redundantStepPMF ch π) μ₀

lemma redundantDist_def {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    redundantDist ch π μ₀ = iteratedPMF (redundantStepPMF ch π) μ₀ := by rfl

@[simp]
lemma redundantDist_zero {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    redundantDist ch π μ₀ 0 = μ₀ := by rw [redundantDist_def ch, iteratedPMF_zero]

@[simp]
lemma redundantDist_succ {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (t : ℕ) :
    redundantDist ch π μ₀ (t + 1) =
      (redundantDist ch π μ₀ t).bind (redundantStepPMF ch π) := by
  rw [redundantDist_def ch, iteratedPMF_succ]

/-- Expected trace estimation error at time `t` under redundant policy `π`. -/
noncomputable def redundantStepTraceMSE {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (traceErr p ((ω t).1 n)) ∂(redundantLaw ch π μ₀)

lemma redundantStepTraceMSE_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) :
    redundantStepTraceMSE ch π μ₀ p n t =
      ∫⁻ ω, ENNReal.ofReal (traceErr p ((ω t).1 n)) ∂(redundantLaw ch π μ₀) := by rfl

theorem redundantStepTraceMSE_eq_lintegral_dist {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) (t : ℕ) :
    redundantStepTraceMSE ch π μ₀ p n t =
      ∫⁻ st, ENNReal.ofReal (traceErr p (st.1 n)) ∂(redundantDist ch π μ₀ t).toMeasure := by
  rw [redundantStepTraceMSE, redundantLaw, redundantDist_def]
  exact lintegral_markovChainLaw_eval_ofPMF (redundantStepPMF ch π) μ₀
    (fun st ↦ ENNReal.ofReal (traceErr p (st.1 n))) t

/-- Long-term average mean-square estimation error under redundant policy `π`. -/
noncomputable def redundantAvgMSE {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) : ℝ≥0∞ :=
  Filter.limsup
    (fun T : ℕ ↦ (∑ t ∈ Finset.range T, redundantStepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞))
    Filter.atTop

lemma redundantAvgMSE_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) :
    redundantAvgMSE ch π μ₀ p n = Filter.limsup
      (fun T : ℕ ↦ (∑ t ∈ Finset.range T, redundantStepTraceMSE ch π μ₀ p n t) / (T : ℝ≥0∞))
      Filter.atTop := by rfl

/-- Mean-square stability under redundant policy `π` from initial distribution `μ₀`. -/
def IsRedundantStableUnder {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) : Prop :=
  (∑ n : Fin N, redundantAvgMSE ch π μ₀ (proc n) n) < ⊤

lemma isRedundantStableUnder_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    IsRedundantStableUnder ch proc π μ₀ =
      ((∑ n : Fin N, redundantAvgMSE ch π μ₀ (proc n) n) < ⊤) := by rfl

@[simp]
lemma isRedundantStableUnder_iff {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (π : RedundantPolicy N M S) (μ₀ : PMF ((Fin N → ℕ) × S)) :
    IsRedundantStableUnder ch proc π μ₀ ↔
      (∑ n : Fin N, redundantAvgMSE ch π μ₀ (proc n) n) < ⊤ := by rfl

/-- Uniform mean-square stabilizability under redundant multi-channel transmissions
(`v1 Theorem 4`). -/
def IsRedundantStabilizable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) : Prop :=
  ∃ π : RedundantPolicy N M S, ∀ (φ₀ : Fin N → ℕ), (∀ n, 1 ≤ φ₀ n) → ∀ s₀ : S,
    IsRedundantStableUnder ch proc π (PMF.pure (φ₀, s₀))

lemma isRedundantStabilizable_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsRedundantStabilizable ch proc =
      ∃ π : RedundantPolicy N M S, ∀ (φ₀ : Fin N → ℕ), (∀ n, 1 ≤ φ₀ n) → ∀ s₀ : S,
        IsRedundantStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

lemma isRedundantStabilizable_iff {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsRedundantStabilizable ch proc ↔
      ∃ π : RedundantPolicy N M S, ∀ (φ₀ : Fin N → ℕ), (∀ n, 1 ≤ φ₀ n) → ∀ s₀ : S,
        IsRedundantStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

/-- Pointwise initial-state mean-square stabilizability under redundant transmissions. -/
def IsRedundantStabilizableAt {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (φ₀ : Fin N → ℕ) (s₀ : S) : Prop :=
  ∃ π : RedundantPolicy N M S, IsRedundantStableUnder ch proc π (PMF.pure (φ₀, s₀))

lemma isRedundantStabilizableAt_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (φ₀ : Fin N → ℕ) (s₀ : S) :
    IsRedundantStabilizableAt ch proc φ₀ s₀ =
      ∃ π : RedundantPolicy N M S, IsRedundantStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

lemma isRedundantStabilizableAt_iff {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (φ₀ : Fin N → ℕ) (s₀ : S) :
    IsRedundantStabilizableAt ch proc φ₀ s₀ ↔
      ∃ π : RedundantPolicy N M S, IsRedundantStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by rfl

end RedundantTransmissionsModel

section RedundantTransmissionsTheorem4

/-- Effective packet-error transition matrix $\mathbf{M}' = \mathbf{M} - \tilde{\mathbf{M}}'$
(`v1 Theorem 4`): entry $(i, j)$ is $\mathbf{M}_{i,j} \prod_{m=1}^M \tilde{p}_j(m)$. -/
def redundantErrMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) : Matrix S S ℝ :=
  fun i j ↦ ch.transMat i j * redundantDropProb ch j Finset.univ

lemma redundantErrMat_apply {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (i j : S) :
    redundantErrMat ch i j = ch.transMat i j * ∏ m : Fin M, ch.dropProb j m := by rfl

theorem redundantErrMat_ofBinary_apply {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (transMat : Matrix S S ℝ) (isOn : S → Fin M → Bool)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic) (i j : S) :
    redundantErrMat (MarkovFadingChannel.ofBinary transMat isOn hStoch hIrr hAp) i j =
      if (∀ m, isOn j m = false) then transMat i j else 0 := by
  rw [redundantErrMat, MarkovFadingChannel.ofBinary_transMat, redundantDropProb_ofBinary_univ]
  by_cases hall : ∀ m : Fin M, isOn j m = false <;> simp [hall]

lemma redundantErrMat_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (i j : S) : 0 ≤ redundantErrMat ch i j :=
  mul_nonneg (ch.trans_stoch.nonneg i j) (redundantDropProb_nonneg ch j Finset.univ)

lemma redundantErrMat_isRowSubstochastic {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) : (redundantErrMat ch).IsRowSubstochastic :=
  ⟨redundantErrMat_nonneg ch, fun i ↦
    (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (ch.trans_stoch.nonneg i j)
      (redundantDropProb_le_one ch j Finset.univ)).trans_eq (ch.trans_stoch.row_sum i)⟩

/-- Spectral stability indicator $\lambda'_\infty = \rho(\mathbf{M}')$ (`v1 Section IV-C`)
for redundant transmissions across `M` frequency channels. -/
noncomputable def redundantLambdaInf {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) : ℝ := Matrix.perronRoot (redundantErrMat ch)

lemma redundantLambdaInf_def {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) :
    redundantLambdaInf ch = Matrix.perronRoot (redundantErrMat ch) := by rfl

lemma redundantLambdaInf_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) : 0 ≤ redundantLambdaInf ch := by
  rw [redundantLambdaInf_def ch]
  exact perronRoot_nonneg _

/-- Effective single-channel Markov fading model collapsing all `M` channels into one channel
with joint dropout probability `∏ m, ch.dropProb s m`. -/
def effectiveRedundantChannel {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) : MarkovFadingChannel S 1 where
  transMat := ch.transMat
  dropProb := fun s _ ↦ redundantDropProb ch s Finset.univ
  trans_stoch := ch.trans_stoch
  trans_irr := ch.trans_irr
  trans_ap := ch.trans_ap
  drop_mem_icc := fun s _ ↦ redundantDropProb_mem_icc ch s Finset.univ

@[simp]
lemma effectiveRedundantChannel_transMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) : (effectiveRedundantChannel ch).transMat = ch.transMat := by rfl

@[simp]
lemma effectiveRedundantChannel_dropProb {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s : S) (m : Fin 1) :
    (effectiveRedundantChannel ch).dropProb s m = redundantDropProb ch s Finset.univ := by rfl

private lemma wordProduct_effectiveRedundantChannel {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) {L : ℕ} (vSeq : Fin L → (S → Fin 1)) :
    wordProduct (effectiveRedundantChannel ch) vSeq = (redundantErrMat ch) ^ L := by
  induction L with
  | zero => simp [wordProduct_zero]
  | succ L ih =>
    rw [wordProduct_snoc, ih, pow_succ]
    congr 1
    ext i j
    simp [errMatrix_apply, redundantErrMat_apply, redundantDropProb_def]

/-- `lambdaInf` of `effectiveRedundantChannel ch` equals `redundantLambdaInf ch`. -/
theorem lambdaInf_effectiveRedundantChannel {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {M : ℕ} (ch : MarkovFadingChannel S M) :
    lambdaInf (effectiveRedundantChannel ch) = redundantLambdaInf ch := by
  have hL : ∀ L : {L : ℕ // 1 ≤ L},
      lambdaL (effectiveRedundantChannel ch) L.1 = redundantLambdaInf ch := by
    intro L; rw [lambdaL_def]
    have hconst : (fun vSeq : Fin L.1 → (S → Fin 1) ↦
        (Matrix.perronRoot (wordProduct (effectiveRedundantChannel ch) vSeq)) ^ (1 / (L.1 : ℝ))) =
        fun _ ↦ redundantLambdaInf ch := by
      ext vSeq
      rw [wordProduct_effectiveRedundantChannel, perronRoot_pow_nonempty, ← redundantLambdaInf_def,
        ← Real.rpow_natCast, ← Real.rpow_mul (redundantLambdaInf_nonneg ch),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hconst]; exact Finset.inf'_const Finset.univ_nonempty (redundantLambdaInf ch)
  rw [lambdaInf_eq_iInf]; simp_rw [hL]; exact ciInf_const

theorem redundantLambdaInf_le_one {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {M : ℕ}
    (ch : MarkovFadingChannel S M) : redundantLambdaInf ch ≤ 1 := by
  rw [← lambdaInf_effectiveRedundantChannel]; exact lambdaInf_le_one (effectiveRedundantChannel ch)

/-- Lift a single-channel admissible action `AdmissibleAction N 1` to `RedundantAction N M` by
allocating all `M` channels to the scheduled sensor (if any). -/
def liftActionToRedundant {N : ℕ} (M : ℕ) (a : AdmissibleAction N 1) : RedundantAction N M where
  assign := fun n ↦ match a.assign n with
    | some _ => Finset.univ
    | none => ∅
  channel_disj := fun n₁ n₂ hne ↦ by
    cases h₁ : a.assign n₁ with
    | none => simp only [Finset.disjoint_empty_left]
    | some m₁ =>
      cases h₂ : a.assign n₂ with
      | none => simp only [Finset.disjoint_empty_right]
      | some m₂ =>
        fin_cases m₁; fin_cases m₂; exact False.elim (hne (a.channel_inj n₁ n₂ 0 h₁ h₂))

/-- Lift a single-channel policy `Policy N 1 S` to `RedundantPolicy N M S`. -/
def liftPolicyToRedundant {N : ℕ} (M : ℕ) {S : Type*} (π₁ : Policy N 1 S) :
    RedundantPolicy N M S :=
  fun φ s ↦ liftActionToRedundant M (π₁ φ s)

private lemma sensorOutcomePMF_none_true' {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s_cur : S) :
    sensorOutcomePMF ch s_cur none true = 0 := by
  have hsum : sensorOutcomePMF ch s_cur none false + sensorOutcomePMF ch s_cur none true = 1 := by
    simpa [Fintype.sum_bool, tsum_fintype] using (sensorOutcomePMF ch s_cur none).tsum_coe
  rw [sensorOutcomePMF_none] at hsum; by_contra hne
  have hgt := ENNReal.lt_add_right ENNReal.one_ne_top hne
  rw [hsum] at hgt; exact lt_irrefl 1 hgt

private lemma redundantStepPMF_liftPolicy {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π₁ : Policy N 1 S) (st : (Fin N → ℕ) × S) :
    redundantStepPMF ch (liftPolicyToRedundant M π₁) st =
      closedLoopStepPMF (effectiveRedundantChannel ch) π₁ st := by
  rw [redundantStepPMF_def, closedLoopStepPMF_def]
  have hch : ch.channelPMF st.2 = (effectiveRedundantChannel ch).channelPMF st.2 := by
    ext s_cur
    simp [MarkovFadingChannel.channelPMF_apply]
  rw [hch]
  refine congrArg (PMF.bind ((effectiveRedundantChannel ch).channelPMF st.2))
    (funext fun s_cur ↦ congrArg (PMF.map _) ?_)
  ext γ
  rw [redundantJointOutcomePMF_apply, jointOutcomePMF_apply]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  dsimp only [liftPolicyToRedundant, liftActionToRedundant]
  cases h : (π₁ st.1 st.2).assign n with
  | none =>
    cases hγ : γ n
    · rw [redundantSensorOutcomePMF_empty_false, sensorOutcomePMF_none]
    · rw [redundantSensorOutcomePMF_empty_true, sensorOutcomePMF_none_true']
  | some m =>
    cases hγ : γ n
    · rw [redundantSensorOutcomePMF_false, sensorOutcomePMF_some_false]
      simp [redundantDropProb_def]
    · rw [redundantSensorOutcomePMF_true, sensorOutcomePMF_some_true]
      simp [redundantDropProb_def]

/-- Lifting a single-channel policy `π₁` via `liftPolicyToRedundant M` preserves closed-loop
mean-square stability identically. -/
theorem isRedundantStableUnder_liftPolicyToRedundant_iff {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} {l r : Fin N → Type*}
    [∀ n, Fintype (l n)] (ch : MarkovFadingChannel S M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) (π₁ : Policy N 1 S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) :
    IsRedundantStableUnder ch proc (liftPolicyToRedundant M π₁) μ₀ ↔
      IsStableUnder (effectiveRedundantChannel ch) proc π₁ μ₀ := by
  have hdist : ∀ t, redundantDist ch (liftPolicyToRedundant M π₁) μ₀ t =
      closedLoopDist (effectiveRedundantChannel ch) π₁ μ₀ t := by
    intro t; induction t with
    | zero => rw [redundantDist_zero, closedLoopDist_zero]
    | succ t ih =>
      rw [redundantDist_succ, closedLoopDist_succ, ih]; ext st; simp only [PMF.bind_apply]
      exact tsum_congr fun st₀ ↦ by rw [redundantStepPMF_liftPolicy]
  have hstep : ∀ n t, redundantStepTraceMSE ch (liftPolicyToRedundant M π₁) μ₀ (proc n) n t =
      stepTraceMSE (effectiveRedundantChannel ch) π₁ μ₀ (proc n) n t := fun n t ↦ by
    rw [redundantStepTraceMSE_eq_lintegral_dist, stepTraceMSE_eq_lintegral_dist, hdist t]
  have havg : ∀ n, redundantAvgMSE ch (liftPolicyToRedundant M π₁) μ₀ (proc n) n =
      avgMSE (effectiveRedundantChannel ch) π₁ μ₀ (proc n) n := fun n ↦ by
    simp only [redundantAvgMSE_def, avgMSE_def, hstep]
  simp only [IsRedundantStableUnder, isStableUnder_iff, havg]

private lemma redundantStepPMF_aoi_support {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S)
    (st st' : (Fin N → ℕ) × S) (hmem : st' ∈ (redundantStepPMF ch π st).support) (i : Fin N) :
    st'.1 i = 1 ∨ st'.1 i = st.1 i + 1 := by
  rw [redundantStepPMF_def, PMF.mem_support_bind_iff] at hmem
  obtain ⟨_, _, hmap⟩ := hmem; rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨γ, _, hγ_eq⟩ := hmap; rw [← hγ_eq]; cases hγ : γ i <;> simp [hγ]

private lemma lintegral_redundantStepPMF_sensor {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S) (st : (Fin N → ℕ) × S)
    (n : Fin N) (g : ℕ → S → ℝ≥0∞) :
    ∫⁻ st', g (st'.1 n) st'.2 ∂(redundantStepPMF ch π st).toMeasure =
      ∑ s_cur : S, ch.channelPMF st.2 s_cur *
        (redundantSensorOutcomePMF ch s_cur ((π st.1 st.2).assign n) true * g 1 s_cur +
         redundantSensorOutcomePMF ch s_cur ((π st.1 st.2).assign n) false *
           g (st.1 n + 1) s_cur) := by
  rw [redundantStepPMF_def, lintegral_toMeasure_bind, tsum_fintype]
  refine Finset.sum_congr rfl fun s_cur _ ↦ ?_; congr 1
  let stepFun : (Fin N → Bool) → (Fin N → ℕ) × S :=
    fun γ ↦ (fun k ↦ if γ k then 1 else st.1 k + 1, s_cur)
  rw [← PMF.toMeasure_map stepFun _ (measurable_of_countable stepFun),
    lintegral_map (measurable_of_countable (fun x : (Fin N → ℕ) × S ↦ g (x.1 n) x.2))
      (measurable_of_countable stepFun), lintegral_toMeasure_eq_sum]
  have hsum_γ : (∑ γ : Fin N → Bool, redundantJointOutcomePMF ch s_cur (π st.1 st.2) γ *
        g ((stepFun γ).1 n) (stepFun γ).2) =
      ∑ γ : Fin N → Bool, redundantJointOutcomePMF ch s_cur (π st.1 st.2) γ *
        (fun b : Bool ↦ if b then g 1 s_cur else g (st.1 n + 1) s_cur) (γ n) :=
    Finset.sum_congr rfl fun γ _ ↦ by cases hγ : γ n <;> simp [stepFun, hγ]
  rw [hsum_γ, sum_pmf_bool_coord _ n (fun b : Bool ↦ if b then g 1 s_cur else g (st.1 n + 1) s_cur),
    redundantJointOutcomePMF_marginal_bool, redundantJointOutcomePMF_marginal_bool]
  simp

private lemma redundantDist_map_snd {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : RedundantPolicy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (u : ℕ) :
    (redundantDist ch π μ₀ u).map Prod.snd = iteratedPMF ch.channelPMF (μ₀.map Prod.snd) u := by
  induction u with
  | zero => simp [redundantDist_zero, iteratedPMF_zero]
  | succ u ih =>
    rw [redundantDist_succ, PMF.map_bind, iteratedPMF_succ, ← ih, PMF.bind_map]
    congr 1; ext st; rw [redundantStepPMF_def, PMF.map_bind]
    have hinner : ∀ s_cur : S, ((redundantJointOutcomePMF ch s_cur (π st.1 st.2)).map
        fun γ ↦ (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur)).map Prod.snd = PMF.pure s_cur :=
      fun s_cur ↦ by rw [PMF.map_comp]; exact pmf_map_const _ s_cur
    simp_rw [hinner, PMF.bind_pure]; rfl

/-- **Necessity of `v1` Theorem 4**: under redundant transmissions, if
$\rho_{\max}^2 \lambda'_\infty \ge 1$, then no stationary redundant policy stabilizes the
remote estimation system from any valid initial state $(\phi_0, s_0)$. -/
theorem theorem_4_necessity {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    [∀ n, Nonempty (l n)] (ch : MarkovFadingChannel S M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (hnec : ¬ (rhoMax proc ^ 2 * redundantLambdaInf ch < 1))
    (π : RedundantPolicy N M S) (φ₀ : Fin N → ℕ) (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : S) :
    ¬ IsRedundantStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by
  obtain ⟨n₀, hn₀⟩ := exists_perronRoot_eq_rhoMax proc
  have hge : ¬ (Matrix.perronRoot (proc n₀).matA ^ 2 *
      lambdaInf (effectiveRedundantChannel ch) < 1) := by
    rw [hn₀, lambdaInf_effectiveRedundantChannel]; exact hnec
  have hbell := red_bellman_aoi_tail_bound (redundantStepPMF ch π)
    (effectiveRedundantChannel ch) id n₀ fun m φ s u hm hφ hu_nn ↦ by
      dsimp only [id_eq]
      rw [lintegral_redundantStepPMF_sensor ch π (φ, s) n₀
        (fun a s' ↦ if m + 1 ≤ a then ENNReal.ofReal (u s') else 0)]
      calc ENNReal.ofReal ((bellmanOp (effectiveRedundantChannel ch)) u s)
          ≤ ENNReal.ofReal (∑ s_cur : S, ch.transMat s s_cur *
              (effectiveRedundantChannel ch).dropProb s_cur 0 * u s_cur) :=
            ENNReal.ofReal_le_ofReal (bellmanOp_le_sum (effectiveRedundantChannel ch) u s 0)
        _ = ∑ s_cur : S, ENNReal.ofReal (ch.transMat s s_cur) *
              (ENNReal.ofReal ((effectiveRedundantChannel ch).dropProb s_cur 0) *
                ENNReal.ofReal (u s_cur)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun s_cur _ ↦
              mul_nonneg (mul_nonneg (ch.trans_stoch.nonneg s s_cur)
                ((effectiveRedundantChannel ch).drop_mem_icc s_cur 0).1) (hu_nn s_cur)]
            refine Finset.sum_congr rfl fun s_cur _ ↦ ?_
            rw [mul_assoc, ENNReal.ofReal_mul (ch.trans_stoch.nonneg s s_cur),
              ENNReal.ofReal_mul ((effectiveRedundantChannel ch).drop_mem_icc s_cur 0).1]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun s_cur _ ↦ ?_
            have hnot1 : ¬ (m + 1 ≤ 1) := by omega
            have hge1 : m + 1 ≤ φ n₀ + 1 := by omega
            simp only [hnot1, hge1, ↓reduceIte, mul_zero, zero_add,
              MarkovFadingChannel.channelPMF_apply, redundantSensorOutcomePMF_false]
            exact mul_le_mul_right (mul_le_mul_left
              (ENNReal.ofReal_le_ofReal (redundantDropProb_univ_le ch s_cur _)) _) _
  have havg_top : redundantAvgMSE ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ = ⊤ :=
    redAvgMSE_eq_top_of_bellman_bound (redundantStepPMF ch π) (redundantStepPMF_aoi_support ch π)
      (effectiveRedundantChannel ch) id (proc n₀) n₀ hge
      (fun u φ s ↦ by
        have hmap_id : (fun st' : (Fin N → ℕ) × S ↦ id st'.2) = Prod.snd := rfl
        have hpure_id : PMF.pure (id s) = (PMF.pure (φ, s)).map Prod.snd := by simp [PMF.pure_map]
        have hch_pmf : ch.channelPMF = (effectiveRedundantChannel ch).channelPMF := by
          funext x; ext y; simp [MarkovFadingChannel.channelPMF_apply]
        rw [hmap_id, hpure_id, ← redundantDist_def, redundantDist_map_snd, hch_pmf])
      (fun k m hm φ s hφ ↦ by dsimp only [id_eq]; exact hbell k m hm φ s hφ) φ₀ hφ₀ s₀
  rw [IsRedundantStableUnder]
  have hsum_top : (∑ n : Fin N, redundantAvgMSE ch π (PMF.pure (φ₀, s₀)) (proc n) n) = ⊤ :=
    eq_top_iff.mpr (havg_top ▸ Finset.single_le_sum
      (f := fun n : Fin N ↦ redundantAvgMSE ch π (PMF.pure (φ₀, s₀)) (proc n) n)
      (fun _ _ ↦ by positivity) (Finset.mem_univ n₀))
  simp [hsum_top]

/-- **Sufficiency of `v1` Theorem 4**: under redundant transmissions, if
$\rho_{\max}^2 \lambda'_\infty < 1$, the lifted persistent serial policy stabilizes the remote
estimation system from every valid initial state $(\phi_0, s_0)$. -/
theorem theorem_4_sufficiency {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (hsuf : rhoMax proc ^ 2 * redundantLambdaInf ch < 1) :
    IsRedundantStabilizable ch proc := by
  have hsuf1 : rhoMax proc ^ 2 * lambdaInf (effectiveRedundantChannel ch) < 1 := by
    rwa [lambdaInf_effectiveRedundantChannel]
  obtain ⟨π₁, hπ₁⟩ := (isStabilizable_iff _ _).mp
    (theorem_1_sufficiency (effectiveRedundantChannel ch) proc hsuf1)
  exact ⟨liftPolicyToRedundant M π₁, fun φ₀ hpos₀ s₀ ↦
    (isRedundantStableUnder_liftPolicyToRedundant_iff ch proc π₁ (PMF.pure (φ₀, s₀))).mpr
      (hπ₁ φ₀ hpos₀ s₀)⟩

/-- **`v1` Theorem 4**: under redundant multi-channel transmissions, the remote
estimation system is uniformly mean-square stabilizable if and only if
$\rho_{\max}^2 \lambda'_\infty < 1$. -/
theorem theorem_4_iff {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    [∀ n, Nonempty (l n)] (ch : MarkovFadingChannel S M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsRedundantStabilizable ch proc ↔ rhoMax proc ^ 2 * redundantLambdaInf ch < 1 := by
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_, theorem_4_sufficiency ch proc⟩
  obtain ⟨s₀⟩ := ‹Nonempty S›; by_contra hnec
  exact theorem_4_necessity ch proc hnec π (fun _ ↦ 1) (fun _ ↦ le_rfl) s₀
    (hπ (fun _ ↦ 1) (fun _ ↦ le_rfl) s₀)

/-- Pointwise initial-state equivalence for **`v1` Theorem 4**: for every valid
initial state $(\phi_0, s_0)$, `IsRedundantStabilizableAt ch proc φ₀ s₀` holds if and only if
$\rho_{\max}^2 \lambda'_\infty < 1$. -/
theorem theorem_4_at_iff {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    [∀ n, Nonempty (l n)] (ch : MarkovFadingChannel S M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (φ₀ : Fin N → ℕ) (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : S) :
    IsRedundantStabilizableAt ch proc φ₀ s₀ ↔ rhoMax proc ^ 2 * redundantLambdaInf ch < 1 := by
  refine ⟨fun ⟨π, hπ⟩ ↦ ?_, fun hsuf ↦ ?_⟩
  · by_contra hnec; exact theorem_4_necessity ch proc hnec π φ₀ hφ₀ s₀ hπ
  · obtain ⟨π, hπ⟩ := theorem_4_sufficiency ch proc hsuf
    exact ⟨π, hπ φ₀ hφ₀ s₀⟩

/-- One-step transition matrix of the memoryless i.i.d. `M`-channel binary fading model. -/
def iidBinaryTransMat (M : ℕ) (p : ℝ) : Matrix (Fin M → Bool) (Fin M → Bool) ℝ :=
  fun _ j ↦ ∏ m : Fin M, (if j m then 1 - p else p)

lemma iidBinaryTransMat_pos {M : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (i j : Fin M → Bool) : 0 < iidBinaryTransMat M p i j :=
  Finset.prod_pos fun m _ ↦ by by_cases hm : j m <;> simp [hm, hp.1, sub_pos.mpr hp.2]

/-- Memoryless i.i.d. `M`-channel binary fading model (**Remark 6** (`v1` L1081–1084)):
each channel fails independently at each time slot with probability `p ∈ (0, 1)`. -/
def iidBinaryChannel (M : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    MarkovFadingChannel (Fin M → Bool) M :=
  have hirr : (iidBinaryTransMat M p).IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos fun i j ↦ (iidBinaryTransMat_pos hp i j).le).mpr
      fun i j ↦ ⟨1, zero_lt_one, by simpa using iidBinaryTransMat_pos hp i j⟩
  have hprim : (iidBinaryTransMat M p).IsPrimitive :=
    ⟨fun i j ↦ (iidBinaryTransMat_pos hp i j).le,
     ⟨1, zero_lt_one, fun i j ↦ by simpa using iidBinaryTransMat_pos hp i j⟩⟩
  MarkovFadingChannel.ofBinary (iidBinaryTransMat M p) (fun j m ↦ j m)
    ⟨fun i j ↦ (iidBinaryTransMat_pos hp i j).le, fun i ↦ by
      dsimp only [iidBinaryTransMat]
      rw [← Fintype.prod_sum fun (_ : Fin M) (b : Bool) ↦ if b then 1 - p else p]
      exact Finset.prod_eq_one fun _ _ ↦ by simp⟩
    hirr ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hprim).2

@[simp]
lemma iidBinaryChannel_transMat (M : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (i j : Fin M → Bool) :
    (iidBinaryChannel M p hp).transMat i j = ∏ m : Fin M, (if j m then 1 - p else p) :=
  congrFun (congrFun (MarkovFadingChannel.ofBinary_transMat _ _ _ _ _) i) j

@[simp]
lemma iidBinaryChannel_dropProb (M : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (j : Fin M → Bool) (m : Fin M) :
    (iidBinaryChannel M p hp).dropProb j m = if j m then 0 else 1 :=
  MarkovFadingChannel.ofBinary_dropProb _ _ _ _ _ j m

/-- **Remark 6** (`v1` L1081–1084) spectral indicator identity: for `M` i.i.d.
memoryless binary channels with packet error probability `p ∈ (0, 1)`,
$\lambda'_\infty = \rho(\mathbf{M}') = p^M$. -/
theorem redundantLambdaInf_iidBinaryChannel (M : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    redundantLambdaInf (iidBinaryChannel M p hp) = p ^ M := by
  classical
  rw [redundantLambdaInf_def]
  refine perronRoot_eq_of_constant_rowSum (redundantErrMat_nonneg _) (pow_nonneg hp.1.le M)
    fun i ↦ ?_
  let allFalse : Fin M → Bool := fun _ ↦ false
  rw [Finset.sum_eq_single (s := Finset.univ)
    (f := fun j : Fin M → Bool ↦ redundantErrMat (iidBinaryChannel M p hp) i j) allFalse]
  · rw [redundantErrMat_apply, iidBinaryChannel_transMat]
    simp [allFalse]
  · intro j _ hj; rw [redundantErrMat_apply]
    have hnot : ¬ (∀ m : Fin M, j m = false) := fun hall ↦ hj (funext hall)
    push Not at hnot; obtain ⟨m₀, hm₀⟩ := hnot
    have hzero : (∏ m : Fin M, (iidBinaryChannel M p hp).dropProb j m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m₀)
        (by simp [Bool.eq_true_of_not_eq_false hm₀])
    rw [hzero, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ allFalse))

/-- **Remark 6** (`v1` L1081–1084, `v1` Theorem 4): under redundant transmissions
over `M` i.i.d. memoryless binary fading channels with packet error probability `p ∈ (0, 1)`, the
remote estimation system is uniformly mean-square stabilizable if and only if
$\rho_{\max}^2 p^M < 1$. -/
theorem remark_6_iid_binary_iff {N M : ℕ} [NeZero N] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    [∀ n, Nonempty (l n)] (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsRedundantStabilizable (iidBinaryChannel M p hp) proc ↔ rhoMax proc ^ 2 * p ^ M < 1 := by
  rw [theorem_4_iff, redundantLambdaInf_iidBinaryChannel]

end RedundantTransmissionsTheorem4

attribute [nolint defsWithUnderscore]
  RedundantAction.assign RedundantAction.allToOne RedundantPolicy redundantDropProb
  redundantSensorOutcomePMF redundantJointOutcomePMF redundantStepPMF redundantKernel redundantLaw
  redundantDist redundantStepTraceMSE redundantAvgMSE IsRedundantStableUnder
  IsRedundantStabilizable IsRedundantStabilizableAt redundantErrMat redundantLambdaInf
  effectiveRedundantChannel liftActionToRedundant liftPolicyToRedundant iidBinaryTransMat
  iidBinaryChannel

end Papers.arxiv_2104_04181
