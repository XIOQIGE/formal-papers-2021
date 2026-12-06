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

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2104_04181.Necessity
public import Papers.arxiv_2104_04181.Sufficiency

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Papers.arxiv_2104_04181.MatrixPrelims

/-!
# Main Theorem 1, Hidden Markov Channels, Independent Binary Channels, and Numerical Separation

Combines the necessity and sufficiency directions of Theorem 1 () into iff
characterizations of remote-estimation stability, formalizes the finite-horizon spectral
approximation of Remark 1 (`minLambdaUpTo`), the explicit stability-guaranteeing persistent serial
policy of Remark 3 (`draft_v1.tex` L953–957), the single-sensor-single-channel reduction of
Remark 5 (`v1` L980–982), the multi-level hidden-state Markov channel extension of
Section IV-B (Theorem 3, `v1 Theorem 3`), the independent two-state Markov channel
specialization via block-lower-triangular spectral reduction (Corollary 1, `Corollary 1`), and
Example 1 Case (c) demonstrating that Theorem 1 strictly enlarges the stability region of
Corollary 1.

## Main declarations

- `Papers.arxiv_2104_04181.theorem_1_iff`,
  `Papers.arxiv_2104_04181.theorem_1_at_iff`: necessary and sufficient mean-square stability
  criterion $\rho_{\max}^2 \lambda_\infty < 1$ (`Theorem 1`).
- `Papers.arxiv_2104_04181.minLambdaUpTo`,
  `Papers.arxiv_2104_04181.lambdaInf_le_minLambdaUpTo`,
  `Papers.arxiv_2104_04181.remark_1_finite_approx`: finite-horizon upper approximations
  $\min_{1 \le k \le L} \lambda_k$ to $\lambda_\infty$ (`Remark 1`).
- `Papers.arxiv_2104_04181.remark_3_persistent_policy_stabilizes`: explicit stabilization by
  `persistentSerialPolicy L vSeq` whenever $\rho_{\max}^2 \lambda_\infty < 1$
  (`Remark 3`, `draft_v1.tex` L953–957).
- `Papers.arxiv_2104_04181.lambdaL_single_channel`,
  `Papers.arxiv_2104_04181.lambdaInf_single_channel`,
  `Papers.arxiv_2104_04181.theorem_1_single_sensor_single_channel_iff`: single-channel ($M = 1$)
  and single-sensor-single-channel ($N = M = 1$) Theorem 1 reduction (`Remark 5`, `v1`
  L980–982).
- `Papers.arxiv_2104_04181.MarkovFadingChannel.ofMultiLevel`,
  `Papers.arxiv_2104_04181.errMatrix_ofMultiLevel_apply`,
  `Papers.arxiv_2104_04181.theorem_3_hidden_markov_iff`: multi-level hidden Markov channel
  construction and necessary and sufficient stability condition (`v1 Theorem 3`).
- `Papers.arxiv_2104_04181.TwoStateChannel`,
  `Papers.arxiv_2104_04181.indepBinaryTransMat`,
  `Papers.arxiv_2104_04181.indepBinaryChannel`,
  `Papers.arxiv_2104_04181.perronRoot_errMatrix_const_eq`,
  `Papers.arxiv_2104_04181.corollary_1_alex`: independent primitive binary Markov channels,
  Kronecker product representation for $M = 2$, block-lower-triangular spectral evaluation, and
  Corollary 1.
- `Papers.arxiv_2104_04181.example1ChanC`,
  `Papers.arxiv_2104_04181.vAdaptive`,
  `Papers.arxiv_2104_04181.isSteadyStateKalman_example1Proc`,
  `Papers.arxiv_2104_04181.example_1_case_c_strict_improvement`: Example 1 Case (c) proving strict
  separation between Theorem 1 and Corollary 1 on a steady-state local Kalman filter process.

## Source correspondence

- `Theorem 1`, `Eq. (18)`, `Remark 1`, `Remark 3` (`L953–957`), `Remark 5`
  (`v1` `L980–982`): `theorem_1_iff`, `theorem_1_at_iff`, `minLambdaUpTo`,
  `lambdaInf_le_minLambdaUpTo`, `remark_1_finite_approx`,
  `remark_3_persistent_policy_stabilizes`, `lambdaL_single_channel`, `lambdaInf_single_channel`,
  `theorem_1_single_sensor_single_channel_iff`.
- `v1 Theorem 3`, `v1 Theorem 3`, `v1 Theorem 3`:
  `MarkovFadingChannel.ofMultiLevel`, `errMatrix_ofMultiLevel_apply`,
  `theorem_3_hidden_markov_iff`, `theorem_3_hidden_markov_at_iff`.
- `Corollary 1`, `Eq. (19)`, `Eq. (20)`: `TwoStateChannel`,
  `indepBinaryTransMat`, `indepBinaryTransMat_two_reindex_eq_kronecker`, `indepBinaryChannel`,
  `reindex_eSplit_errMatrix_const`, `constErrBlock00_row_sum`, `perronRoot_errMatrix_const_eq`,
  `lambdaInf_indepBinaryChannel_le_min_α00`, `corollary_1_alex`.
- `Example 1` (Case (c)): `example1ChanC`, `example1Chans`, `vAdaptive`, `example1Proc`,
  `isSteadyStateKalman_example1Proc`, `perronRoot_errMatrix_example1_vAdaptive_lt`,
  `example_1_case_c_strict_improvement`.

## Source notes

None in this module (see `README.md#formalization-notes` for paper-level notes).
-/

public section

namespace Papers.arxiv_2104_04181

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section MainTheoremAndRemarks

/-- **Theorem 1 (, pointwise initial state)**: for any valid initial AoI vector
$\phi_0$ ($\phi_{0,n} \ge 1$) and initial channel state $s_0$, the closed-loop remote estimator is
mean-square stabilizable from $(\phi_0, s_0)$ if and only if $\rho_{\max}^2 \lambda_\infty < 1$. -/
theorem theorem_1_at_iff {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] [NeZero M] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    [∀ n, Nonempty (l n)] (ch : MarkovFadingChannel S M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    {φ₀ : Fin N → ℕ} (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : S) :
    IsStabilizableAt ch proc φ₀ s₀ ↔ rhoMax proc ^ 2 * lambdaInf ch < 1 := by
  constructor
  · intro hstab
    rw [isStabilizableAt_iff] at hstab
    obtain ⟨π, hπ⟩ := hstab
    by_contra hge
    exact theorem_1_necessity ch proc hge π φ₀ hφ₀ s₀ hπ
  · intro hsuf
    have h := theorem_1_sufficiency ch proc hsuf
    rw [isStabilizable_iff] at h
    obtain ⟨π, hπ⟩ := h
    rw [isStabilizableAt_iff]
    exact ⟨π, hπ φ₀ hφ₀ s₀⟩

/-- **Theorem 1 ()**: the multi-sensor remote estimator over a Markov fading
channel under Assumptions 1 and 2 is uniformly mean-square stabilizable if and only if
$\rho_{\max}^2 \lambda_\infty < 1$. -/
theorem theorem_1_iff {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] [NeZero M] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    [∀ n, Nonempty (l n)] (ch : MarkovFadingChannel S M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsStabilizable ch proc ↔ rhoMax proc ^ 2 * lambdaInf ch < 1 := by
  constructor
  · intro hstab
    obtain ⟨s₀⟩ := ‹Nonempty S›
    let φ₀ : Fin N → ℕ := fun _ ↦ 1
    have hφ₀ : ∀ n, 1 ≤ φ₀ n := fun _ ↦ le_rfl
    rw [isStabilizable_iff] at hstab
    obtain ⟨π, hπ⟩ := hstab
    refine (theorem_1_at_iff ch proc hφ₀ s₀).mp ?_
    rw [isStabilizableAt_iff]
    exact ⟨π, hπ φ₀ hφ₀ s₀⟩
  · exact theorem_1_sufficiency ch proc

/-- Finite-horizon spectral quality upper approximation $\min_{1 \le k \le L} \lambda_k$
(`Remark 1`). -/
noncomputable def minLambdaUpTo {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (L : ℕ) [NeZero L] : ℝ :=
  (Finset.Icc 1 L).inf' (Finset.nonempty_Icc.mpr NeZero.one_le) (lambdaL ch)

lemma minLambdaUpTo_def {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (L : ℕ) [NeZero L] :
    minLambdaUpTo ch L =
      (Finset.Icc 1 L).inf' (Finset.nonempty_Icc.mpr NeZero.one_le) (lambdaL ch) := by rfl

/-- `minLambdaUpTo ch L` bounds `lambdaL ch k` below for every $1 \le k \le L$. -/
theorem minLambdaUpTo_le_lambdaL {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (L : ℕ) [NeZero L] {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ L) :
    minLambdaUpTo ch L ≤ lambdaL ch k :=
  Finset.inf'_le (lambdaL ch) (Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩)

/-- **Remark 1 (upper bound)**: $\lambda_\infty \le \min\{\lambda_1, \dots, \lambda_L\}$ for every
$L \ge 1$. -/
theorem lambdaInf_le_minLambdaUpTo {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {M : ℕ} [NeZero M] (ch : MarkovFadingChannel S M) (L : ℕ) [NeZero L] :
    lambdaInf ch ≤ minLambdaUpTo ch L := by
  rw [minLambdaUpTo_def, Finset.le_inf'_iff]
  intro k hk
  exact lambdaInf_le_lambdaL ch (Finset.mem_Icc.mp hk).1

/-- **Remark 1 (Computations)**: for any finite horizon $L \ge 1$, the computable condition
$\rho_{\max}^2 \min\{\lambda_1, \dots, \lambda_L\} < 1$ is sufficient for mean-square
stabilizability. -/
theorem remark_1_finite_approx {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] [NeZero M] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (L : ℕ) [NeZero L] (happrox : rhoMax proc ^ 2 * minLambdaUpTo ch L < 1) :
    IsStabilizable ch proc := by
  refine theorem_1_sufficiency ch proc ?_
  have hle : rhoMax proc ^ 2 * lambdaInf ch ≤ rhoMax proc ^ 2 * minLambdaUpTo ch L :=
    mul_le_mul_of_nonneg_left (lambdaInf_le_minLambdaUpTo ch L) (sq_nonneg _)
  exact hle.trans_lt happrox

private lemma mem_support_closedLoopDist_init {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) {φ₀ : Fin N → ℕ}
    (hpos₀ : ∀ i, 1 ≤ φ₀ i) (s₀ : S) (n : Fin N) (t : ℕ) {st : (Fin N → ℕ) × S}
    (hmem : st ∈ (closedLoopDist ch π (PMF.pure (φ₀, s₀)) t).support) :
    (st.1 n = φ₀ n + t ∨ st.1 n ≤ t) ∧ ∀ i, 1 ≤ st.1 i := by
  induction t generalizing st with
  | zero =>
    rw [closedLoopDist_zero, PMF.mem_support_pure_iff] at hmem
    subst hmem
    exact ⟨Or.inl (Nat.add_zero _), hpos₀⟩
  | succ t ih =>
    rw [closedLoopDist_succ, PMF.mem_support_bind_iff] at hmem
    obtain ⟨st₀, hst₀, hstep⟩ := hmem
    obtain ⟨ih_n, ih_pos⟩ := ih hst₀
    rw [closedLoopStepPMF_def, PMF.mem_support_bind_iff] at hstep
    obtain ⟨s_cur, _, hmap⟩ := hstep
    rw [PMF.mem_support_map_iff] at hmap
    obtain ⟨γ, _, hst_eq⟩ := hmap
    have hpos' : ∀ i, 1 ≤ st.1 i := by
      intro i
      rw [← hst_eq]
      dsimp only
      by_cases hγ : γ i
      · simp [hγ]
      · have := ih_pos i
        simp only [hγ, Bool.false_eq_true, ↓reduceIte]
        omega
    refine ⟨?_, hpos'⟩
    have hn_eq : st.1 n = if γ n then 1 else st₀.1 n + 1 := by
      rw [← hst_eq]
    by_cases hγn : γ n
    · right
      simp [hn_eq, hγn]
    · simp only [hn_eq, hγn, Bool.false_eq_true, ↓reduceIte]
      rcases ih_n with hno | hle
      · left; omega
      · right; omega

private lemma stepTraceMSE_le_of_perronRoot_lt_one_aux {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (μ₀ : PMF ((Fin N → ℕ) × S))
    (p : DiscreteLTI l r) (n : Fin N) (hlt : perronRoot p.matA < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℕ, stepTraceMSE ch π μ₀ p n t ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB_nn, hB⟩ := traceErr_uniform_bound_of_perronRoot_lt_one p hlt
  refine ⟨B, hB_nn, fun t ↦ ?_⟩
  rw [stepTraceMSE_eq_lintegral_dist, lintegral_toMeasure_eq_tsum]
  calc ∑' st : (Fin N → ℕ) × S,
        closedLoopDist ch π μ₀ t st * ENNReal.ofReal (traceErr p (st.1 n))
      ≤ ∑' st : (Fin N → ℕ) × S, closedLoopDist ch π μ₀ t st * ENNReal.ofReal B :=
        tsum_le_tsum fun st ↦
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hB (st.1 n))) zero_le
    _ = (∑' st : (Fin N → ℕ) × S, closedLoopDist ch π μ₀ t st) * ENNReal.ofReal B :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal B := by rw [(closedLoopDist ch π μ₀ t).tsum_coe, one_mul]

private lemma stepTraceMSE_le_of_persistentSerial_unstable_aux {S : Type*} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M L : ℕ} [NeZero N] [NeZero L] {l r : Type*} [Fintype l]
    (ch : MarkovFadingChannel S M) (vSeq : Fin L → (S → Fin M)) {θ r_geom : ℝ}
    (hθ_nn : 0 ≤ θ) (hθr : θ < r_geom) (hperron : perronRoot (wordProduct ch vSeq) < θ ^ L)
    (p : DiscreteLTI l r) (n : Fin N) (hge : 1 ≤ perronRoot p.matA)
    (hprod_lt : r_geom * perronRoot p.matA ^ 2 < 1) (φ₀ : Fin N → ℕ)
    (hpos₀ : ∀ i, 1 ≤ φ₀ i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s₀ : S) (t : ℕ),
      stepTraceMSE ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) p n t ≤
        ENNReal.ofReal B := by
  have hr_pos : 0 < r_geom := lt_of_le_of_lt hθ_nn hθr
  let ε : ℝ := (1 / r_geom - perronRoot p.matA ^ 2) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have h1 : perronRoot p.matA ^ 2 < 1 / r_geom := by
      rw [lt_div_iff₀ hr_pos, mul_comm]
      exact hprod_lt
    linarith
  obtain ⟨κ, hκ_pos, htrace_le⟩ := lemma_c_upper_of_one_le_perronRoot p hge hε_pos
  let q : ℝ := r_geom * (perronRoot p.matA ^ 2 + ε)
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp only [q, ε]
    have : r_geom * (perronRoot p.matA ^ 2 + (1 / r_geom - perronRoot p.matA ^ 2) / 2) =
        (r_geom * perronRoot p.matA ^ 2 + 1) / 2 := by
      field_simp [hr_pos.ne']
      ring
    linarith
  obtain ⟨K_N, hKN_pos, hno_reset⟩ :=
    exists_noReset_tail_bound_of_turnsLeft_le ch vSeq hθ_nn hθr hperron n N
  obtain ⟨K_eq, _, haoi_eq⟩ :=
    exists_aoi_eq_succ_bound ch vSeq hθ_nn hθr hperron n
  let K : ℝ := max K_N K_eq
  have hK_pos : 0 < K := lt_of_lt_of_le hKN_pos (le_max_left _ _)
  let C_init : ℝ := (perronRoot p.matA ^ 2 + ε) ^ (φ₀ n)
  have hC_init_nn : 0 ≤ C_init := by dsimp only [C_init]; positivity
  let B : ℝ := K * κ * C_init + K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)
  refine ⟨B, by positivity, fun s₀ t ↦ ?_⟩
  rw [stepTraceMSE_eq_lintegral_dist, lintegral_toMeasure_eq_tsum]
  let μ_t := closedLoopDist ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) t
  have hdecomp : ∀ st : (Fin N → ℕ) × S, st ∈ μ_t.support →
      ENNReal.ofReal (traceErr p (st.1 n)) ≤
        (if st.1 n = φ₀ n + t then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (traceErr p (φ₀ n + t)) +
        ∑ k ∈ Finset.range t,
          (if st.1 n = k + 1 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (traceErr p (k + 1)) := by
    intro st hmem
    obtain ⟨hprop, hst_all⟩ :=
      mem_support_closedLoopDist_init ch (persistentSerialPolicy L vSeq) hpos₀ s₀ n t hmem
    rcases hprop with h_no | h_le
    · rw [h_no]; simp
    · have hst_pos : 1 ≤ st.1 n := hst_all n
      have hkm1 : st.1 n - 1 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun k : ℕ ↦
          (if st.1 n = k + 1 then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (traceErr p (k + 1)))
        (fun _ _ ↦ zero_le) hkm1
      have hidx : st.1 n - 1 + 1 = st.1 n := by omega
      simp only [hidx, ↓reduceIte, one_mul] at hsingle
      exact hsingle.trans (le_add_of_nonneg_left zero_le)
  have hsum1 :
      (∑' st : (Fin N → ℕ) × S, μ_t st * ENNReal.ofReal (traceErr p (st.1 n))) ≤
      (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
        ENNReal.ofReal (traceErr p (φ₀ n + t)) +
      ∑ k ∈ Finset.range t,
        (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
          ENNReal.ofReal (traceErr p (k + 1)) := by
    calc ∑' st : (Fin N → ℕ) × S, μ_t st * ENNReal.ofReal (traceErr p (st.1 n))
        ≤ ∑' st : (Fin N → ℕ) × S, μ_t st *
            ((if st.1 n = φ₀ n + t then (1 : ℝ≥0∞) else 0) *
              ENNReal.ofReal (traceErr p (φ₀ n + t)) +
             ∑ k ∈ Finset.range t,
              (if st.1 n = k + 1 then (1 : ℝ≥0∞) else 0) *
                ENNReal.ofReal (traceErr p (k + 1))) := by
          refine tsum_le_tsum fun st ↦ ?_
          by_cases h0 : μ_t st = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left
              (hdecomp st ((PMF.mem_support_iff _ _).mpr h0)) zero_le
      _ = ∑' st : (Fin N → ℕ) × S,
            (μ_t st * (if st.1 n = φ₀ n + t then 1 else 0) *
              ENNReal.ofReal (traceErr p (φ₀ n + t)) +
             ∑ k ∈ Finset.range t,
              μ_t st * (if st.1 n = k + 1 then 1 else 0) *
                ENNReal.ofReal (traceErr p (k + 1))) := by
          refine tsum_congr fun st ↦ ?_
          rw [mul_add, Finset.mul_sum]
          refine congr_arg₂ (· + ·) (mul_assoc _ _ _).symm ?_
          exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
      _ = (∑' st : (Fin N → ℕ) × S,
            μ_t st * (if st.1 n = φ₀ n + t then 1 else 0) *
              ENNReal.ofReal (traceErr p (φ₀ n + t))) +
          ∑' st : (Fin N → ℕ) × S, ∑ k ∈ Finset.range t,
            μ_t st * (if st.1 n = k + 1 then 1 else 0) *
              ENNReal.ofReal (traceErr p (k + 1)) :=
          CompleteLattice.summable.tsum_add CompleteLattice.summable
      _ = (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
            ENNReal.ofReal (traceErr p (φ₀ n + t)) +
          ∑ k ∈ Finset.range t,
            (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
              ENNReal.ofReal (traceErr p (k + 1)) := by
          congr 1
          · exact ENNReal.tsum_mul_right
          · rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
            exact Finset.sum_congr rfl fun k _ ↦ ENNReal.tsum_mul_right
  have hprob_no :
      (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) ≤
      ENNReal.ofReal (K * r_geom ^ t) := by
    rw [← lintegral_toMeasure_eq_tsum]
    refine (hno_reset t (φ₀, s₀) hpos₀ (turnsLeft_lt φ₀ n).le).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _
  have hprob_eq : ∀ k ∈ Finset.range t,
      (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) ≤
      ENNReal.ofReal (K * r_geom ^ k) := by
    intro k hk
    rw [← lintegral_toMeasure_eq_tsum]
    refine (haoi_eq φ₀ hpos₀ s₀ t k (Finset.mem_range.mp hk)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_right _ _
  have hterm_no :
      (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
        ENNReal.ofReal (traceErr p (φ₀ n + t)) ≤
      ENNReal.ofReal (K * κ * C_init * q ^ t) := by
    have htr_le : ENNReal.ofReal (traceErr p (φ₀ n + t)) ≤
        ENNReal.ofReal (κ * (perronRoot p.matA ^ 2 + ε) ^ (φ₀ n + t)) :=
      ENNReal.ofReal_le_ofReal (htrace_le (φ₀ n + t)).le
    calc (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = φ₀ n + t then 1 else 0)) *
          ENNReal.ofReal (traceErr p (φ₀ n + t))
        ≤ ENNReal.ofReal (K * r_geom ^ t) *
            ENNReal.ofReal (κ * (perronRoot p.matA ^ 2 + ε) ^ (φ₀ n + t)) :=
          mul_le_mul' hprob_no htr_le
      _ = ENNReal.ofReal ((K * r_geom ^ t) * (κ * (perronRoot p.matA ^ 2 + ε) ^ (φ₀ n + t))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (K * κ * C_init * q ^ t) := by
          dsimp only [q, C_init]
          rw [pow_add, mul_pow]
          ring_nf
  have hterm_sum :
      (∑ k ∈ Finset.range t,
        (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
          ENNReal.ofReal (traceErr p (k + 1))) ≤
      ENNReal.ofReal (K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) := by
    have hgeom_sum : ∑ k ∈ Finset.range t, K * κ * (perronRoot p.matA ^ 2 + ε) * q ^ k ≤
        K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q) := by
      rw [← Finset.mul_sum, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [geom_sum_eq hq_lt.ne]
      have hsub : 1 - q ^ t ≤ 1 := sub_le_self 1 (pow_nonneg hq_nn t)
      have hdenom : 0 < 1 - q := sub_pos.mpr hq_lt
      have hneg : (q ^ t - 1) / (q - 1) = (1 - q ^ t) / (1 - q) := by
        rw [← neg_sub 1 (q ^ t), ← neg_sub 1 q, neg_div_neg_eq]
      rw [hneg, ← one_div]
      exact div_le_div_of_nonneg_right hsub hdenom.le
    calc (∑ k ∈ Finset.range t,
            (∑' st : (Fin N → ℕ) × S, μ_t st * (if st.1 n = k + 1 then 1 else 0)) *
              ENNReal.ofReal (traceErr p (k + 1)))
        ≤ ∑ k ∈ Finset.range t,
            ENNReal.ofReal (K * r_geom ^ k) *
              ENNReal.ofReal (κ * (perronRoot p.matA ^ 2 + ε) ^ (k + 1)) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul' (hprob_eq k hk) (ENNReal.ofReal_le_ofReal (htrace_le (k + 1)).le)
      _ = ∑ k ∈ Finset.range t,
            ENNReal.ofReal (K * κ * (perronRoot p.matA ^ 2 + ε) * q ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [q]
          rw [pow_succ, mul_pow]
          ring
      _ = ENNReal.ofReal (∑ k ∈ Finset.range t, K * κ * (perronRoot p.matA ^ 2 + ε) * q ^ k) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) :=
          ENNReal.ofReal_le_ofReal hgeom_sum
  have hqt_le_one : q ^ t ≤ 1 := pow_le_one₀ hq_nn hq_lt.le
  have hcoeff_nn : 0 ≤ K * κ * C_init := by positivity
  calc (∑' st : (Fin N → ℕ) × S, μ_t st * ENNReal.ofReal (traceErr p (st.1 n)))
      ≤ ENNReal.ofReal (K * κ * C_init * q ^ t) +
          ENNReal.ofReal (K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) :=
        hsum1.trans (add_le_add hterm_no hterm_sum)
    _ = ENNReal.ofReal (K * κ * C_init * q ^ t + K * κ * (perronRoot p.matA ^ 2 + ε) / (1 - q)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal B := by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [B]
        nlinarith

/-- **Remark 3 (`draft_v1.tex` L953–957)**: whenever $\rho_{\max}^2 \lambda_\infty < 1$, there exist
a period $L \ge 1$ (`[NeZero L]`) and a periodic channel-selection sequence
$\mathbf{v}_1, \dots, \mathbf{v}_L$ such that the persistent serial policy
`persistentSerialPolicy L vSeq` explicitly stabilizes the remote estimator from every valid initial
state $(\phi_0, s_0)$. -/
theorem remark_3_persistent_policy_stabilizes {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] [NeZero M] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (ch : MarkovFadingChannel S M) (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (hsuf : rhoMax proc ^ 2 * lambdaInf ch < 1) :
    ∃ (L : ℕ) (_ : NeZero L) (vSeq : Fin L → (S → Fin M)),
      ∀ (φ₀ : Fin N → ℕ) (_ : ∀ n, 1 ≤ φ₀ n) (s₀ : S),
        IsStableUnder ch proc (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) := by
  by_cases hρ_lt : rhoMax proc < 1
  · obtain ⟨v₀⟩ : Nonempty (Fin 1 → (S → Fin M)) := inferInstance
    refine ⟨1, inferInstance, v₀, fun φ₀ _ s₀ ↦ ?_⟩
    rw [isStableUnder_iff]
    refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
    have hn_lt : perronRoot (proc n).matA < 1 := (perronRoot_le_rhoMax proc n).trans_lt hρ_lt
    obtain ⟨B, _, hB⟩ := stepTraceMSE_le_of_perronRoot_lt_one_aux ch
      (persistentSerialPolicy 1 v₀) (PMF.pure (φ₀, s₀)) (proc n) n hn_lt
    have havg : avgMSE ch (persistentSerialPolicy 1 v₀) (PMF.pure (φ₀, s₀)) (proc n) n ≤
        ENNReal.ofReal B :=
      avgMSE_le_of_stepTraceMSE_le ch (persistentSerialPolicy 1 v₀) (PMF.pure (φ₀, s₀))
        (proc n) n B 0 (fun _ ht ↦ absurd ht (Nat.not_lt_zero _)) (fun t _ ↦ hB t)
    exact lt_of_le_of_lt havg ENNReal.ofReal_lt_top
  · have hρ_ge : 1 ≤ rhoMax proc := not_lt.mp hρ_lt
    have hρ2_pos : 0 < rhoMax proc ^ 2 := by positivity
    have hlam_lt_inv : lambdaInf ch < 1 / rhoMax proc ^ 2 := by
      rw [lt_div_iff₀ hρ2_pos, mul_comm]
      exact hsuf
    let θ : ℝ := (lambdaInf ch + 1 / rhoMax proc ^ 2) / 2
    let r_geom : ℝ := (θ + 1 / rhoMax proc ^ 2) / 2
    have hθ_gt_lam : lambdaInf ch < θ := by dsimp only [θ]; linarith
    have hθ_nn : 0 ≤ θ := (lambdaInf_nonneg ch).trans hθ_gt_lam.le
    have hθr : θ < r_geom := by dsimp only [θ, r_geom]; linarith
    have hr_lt_inv : r_geom < 1 / rhoMax proc ^ 2 := by dsimp only [θ, r_geom]; linarith
    obtain ⟨L, hL_ge, vSeq, hperron⟩ := exists_lambdaL_lt_of_lambdaInf_lt ch hθ_gt_lam
    have hL_ne : NeZero L := ⟨by omega⟩
    refine ⟨L, hL_ne, vSeq, fun φ₀ hpos₀ s₀ ↦ ?_⟩
    rw [isStableUnder_iff]
    refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
    by_cases hn_lt : perronRoot (proc n).matA < 1
    · obtain ⟨B, _, hB⟩ := stepTraceMSE_le_of_perronRoot_lt_one_aux ch
        (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) (proc n) n hn_lt
      have havg : avgMSE ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) (proc n) n ≤
          ENNReal.ofReal B :=
        avgMSE_le_of_stepTraceMSE_le ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀))
          (proc n) n B 0 (fun _ ht ↦ absurd ht (Nat.not_lt_zero _)) (fun t _ ↦ hB t)
      exact lt_of_le_of_lt havg ENNReal.ofReal_lt_top
    · have hn_ge : 1 ≤ perronRoot (proc n).matA := not_lt.mp hn_lt
      have hn_le_max : perronRoot (proc n).matA ≤ rhoMax proc := perronRoot_le_rhoMax proc n
      have hprod_n : r_geom * perronRoot (proc n).matA ^ 2 < 1 := by
        have hr_prod_lt : r_geom * rhoMax proc ^ 2 < 1 := (lt_div_iff₀ hρ2_pos).mp hr_lt_inv
        have hsq_le : perronRoot (proc n).matA ^ 2 ≤ rhoMax proc ^ 2 := by nlinarith
        have hr_nn : 0 ≤ r_geom := hθ_nn.trans hθr.le
        nlinarith
      obtain ⟨B, _, hB⟩ := stepTraceMSE_le_of_persistentSerial_unstable_aux ch vSeq hθ_nn hθr
        hperron (proc n) n hn_ge hprod_n φ₀ hpos₀
      have havg : avgMSE ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀)) (proc n) n ≤
          ENNReal.ofReal B :=
        avgMSE_le_of_stepTraceMSE_le ch (persistentSerialPolicy L vSeq) (PMF.pure (φ₀, s₀))
          (proc n) n B 0 (fun _ ht ↦ absurd ht (Nat.not_lt_zero _)) (fun t _ ↦ hB s₀ t)
      exact lt_of_le_of_lt havg ENNReal.ofReal_lt_top

private lemma wordProduct_const_eq_pow {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : S → Fin M) (L : ℕ) :
    wordProduct ch (fun _ : Fin L ↦ v) = (errMatrix ch v) ^ L := by
  induction L with
  | zero => simp
  | succ k ih => rw [wordProduct_snoc, ih, pow_succ]

/-- For a single frequency channel ($M = 1$) and any horizon $L \ge 1$, the unique channel
selection rule is `fun _ ↦ 0` and $\lambda_L = \rho(\mathbf{E}(\mathbf{0}))$. -/
theorem lambdaL_single_channel {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (ch : MarkovFadingChannel S 1) {L : ℕ} (hL : 1 ≤ L) :
    lambdaL ch L = Matrix.perronRoot (errMatrix ch (fun _ ↦ 0)) := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv : ∀ vSeq : Fin L → (S → Fin 1),
      (Matrix.perronRoot (wordProduct ch vSeq)) ^ (1 / (L : ℝ)) =
        Matrix.perronRoot (errMatrix ch (fun _ ↦ 0)) := by
    intro vSeq
    have heq : vSeq = fun _ _ ↦ 0 := funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
    rw [heq, wordProduct_const_eq_pow, perronRoot_pow_nonempty,
      ← Real.rpow_natCast (Matrix.perronRoot _) L,
      ← Real.rpow_mul (Matrix.perronRoot_nonneg _),
      mul_one_div_cancel hL_ne, Real.rpow_one]
  rw [lambdaL_def]
  simp_rw [hv]
  exact Finset.inf'_const Finset.univ_nonempty _

/-- For a single frequency channel ($M = 1$), $\lambda_\infty = \rho(\mathbf{E}(\mathbf{0}))$. -/
theorem lambdaInf_single_channel {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (ch : MarkovFadingChannel S 1) :
    lambdaInf ch = Matrix.perronRoot (errMatrix ch (fun _ ↦ 0)) := by
  rw [lambdaInf_eq_iInf]
  have hconst : (fun L : {L : ℕ // 1 ≤ L} ↦ lambdaL ch L.1) =
      fun _ ↦ Matrix.perronRoot (errMatrix ch (fun _ ↦ 0)) := by
    ext L
    exact lambdaL_single_channel ch L.2
  have _ : Nonempty {L : ℕ // 1 ≤ L} := ⟨⟨1, le_rfl⟩⟩
  rw [hconst]
  exact ciInf_const

/-- Single-sensor, single-channel ($N = 1, M = 1$) specialization of Theorem 1
(`Remark 5`, `v1` L980–982): the remote estimator is mean-square stabilizable if and
only if $\rho(\mathbf{A}_0)^2 \rho(\mathbf{E}(\mathbf{0})) < 1$. -/
theorem theorem_1_single_sensor_single_channel_iff {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {l r : Fin 1 → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (ch : MarkovFadingChannel S 1) (proc : (n : Fin 1) → DiscreteLTI (l n) (r n)) :
    IsStabilizable ch proc ↔
      Matrix.perronRoot (proc 0).matA ^ 2 *
        Matrix.perronRoot (errMatrix ch (fun _ ↦ 0)) < 1 := by
  have hrho : rhoMax proc = Matrix.perronRoot (proc 0).matA := by
    rw [rhoMax_def]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp_rw [huniv, Finset.sup'_singleton]
  rw [theorem_1_iff ch proc, hrho, lambdaInf_single_channel ch]

end MainTheoremAndRemarks

section HiddenMarkovExtension

/-- Multi-level hidden-state Markov fading channel (`Section IV-B`, `v1 Theorem 3`): joint
channel state $s \in \prod_{m=1}^M \mathcal{H}_m$ evolves according to `transMat`, and selecting
frequency channel $m$ at channel state $s$ incurs packet dropout probability
$d_{s, m} = \mathrm{levelDrop}\, m\, (s\, m) \in [0, 1]$. -/
def MarkovFadingChannel.ofMultiLevel {M : ℕ} (H : Fin M → Type*)
    [∀ m, Fintype (H m)] [∀ m, DecidableEq (H m)]
    (transMat : Matrix (∀ m, H m) (∀ m, H m) ℝ)
    (levelDrop : (m : Fin M) → H m → ℝ)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic)
    (hDrop : ∀ m (h : H m), levelDrop m h ∈ Set.Icc (0 : ℝ) 1) :
    MarkovFadingChannel (∀ m, H m) M where
  transMat := transMat
  dropProb := fun s m ↦ levelDrop m (s m)
  trans_stoch := hStoch
  trans_irr := hIrr
  trans_ap := hAp
  drop_mem_icc := fun s m ↦ hDrop m (s m)

@[simp]
lemma MarkovFadingChannel.ofMultiLevel_transMat {M : ℕ} (H : Fin M → Type*)
    [∀ m, Fintype (H m)] [∀ m, DecidableEq (H m)]
    (transMat : Matrix (∀ m, H m) (∀ m, H m) ℝ)
    (levelDrop : (m : Fin M) → H m → ℝ)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic)
    (hDrop : ∀ m (h : H m), levelDrop m h ∈ Set.Icc (0 : ℝ) 1) :
    (MarkovFadingChannel.ofMultiLevel H transMat levelDrop hStoch hIrr hAp hDrop).transMat =
      transMat := by rfl

@[simp]
lemma MarkovFadingChannel.ofMultiLevel_dropProb {M : ℕ} (H : Fin M → Type*)
    [∀ m, Fintype (H m)] [∀ m, DecidableEq (H m)]
    (transMat : Matrix (∀ m, H m) (∀ m, H m) ℝ)
    (levelDrop : (m : Fin M) → H m → ℝ)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic)
    (hDrop : ∀ m (h : H m), levelDrop m h ∈ Set.Icc (0 : ℝ) 1)
    (s : ∀ m, H m) (m : Fin M) :
    (MarkovFadingChannel.ofMultiLevel H transMat levelDrop hStoch hIrr hAp hDrop).dropProb s m =
      levelDrop m (s m) := by rfl

/-- Error probability matrix $[\mathbf{E}'(\mathbf{v})]_{i, j} = p_{i, j} d_{j, v_i}$ for a
multi-level hidden Markov channel (`v1` Theorem 3). -/
theorem errMatrix_ofMultiLevel_apply {M : ℕ} (H : Fin M → Type*)
    [∀ m, Fintype (H m)] [∀ m, DecidableEq (H m)]
    (transMat : Matrix (∀ m, H m) (∀ m, H m) ℝ)
    (levelDrop : (m : Fin M) → H m → ℝ)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic)
    (hDrop : ∀ m (h : H m), levelDrop m h ∈ Set.Icc (0 : ℝ) 1)
    (v : (∀ m, H m) → Fin M) (i j : ∀ m, H m) :
    errMatrix (MarkovFadingChannel.ofMultiLevel H transMat levelDrop hStoch hIrr hAp hDrop)
      v i j = transMat i j * levelDrop (v i) (j (v i)) := by
  rw [errMatrix_apply, MarkovFadingChannel.ofMultiLevel_transMat,
    MarkovFadingChannel.ofMultiLevel_dropProb]

/-- **`v1` Theorem 3**: under multi-level hidden Markov fading channels and
Assumptions 1 and 2, the remote estimator is uniformly mean-square stabilizable if and only if
$\rho_{\max}^2 \lambda'_\infty < 1$. -/
theorem theorem_3_hidden_markov_iff {N M : ℕ} [NeZero N] [NeZero M]
    (H : Fin M → Type*) [∀ m, Fintype (H m)] [∀ m, DecidableEq (H m)]
    [∀ m, Nonempty (H m)] [∀ m, MeasurableSpace (H m)] [∀ m, MeasurableSingletonClass (H m)]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (transMat : Matrix (∀ m, H m) (∀ m, H m) ℝ)
    (levelDrop : (m : Fin M) → H m → ℝ)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic)
    (hDrop : ∀ m (h : H m), levelDrop m h ∈ Set.Icc (0 : ℝ) 1)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n)) :
    IsStabilizable
      (MarkovFadingChannel.ofMultiLevel H transMat levelDrop hStoch hIrr hAp hDrop) proc ↔
      rhoMax proc ^ 2 *
        lambdaInf
          (MarkovFadingChannel.ofMultiLevel H transMat levelDrop hStoch hIrr hAp hDrop) < 1 :=
  theorem_1_iff (MarkovFadingChannel.ofMultiLevel H transMat levelDrop hStoch hIrr hAp hDrop) proc

/-- Pointwise initial-state form of `v1` Theorem 3. -/
theorem theorem_3_hidden_markov_at_iff {N M : ℕ} [NeZero N] [NeZero M]
    (H : Fin M → Type*) [∀ m, Fintype (H m)] [∀ m, DecidableEq (H m)]
    [∀ m, Nonempty (H m)] [∀ m, MeasurableSpace (H m)] [∀ m, MeasurableSingletonClass (H m)]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)] [∀ n, Nonempty (l n)]
    (transMat : Matrix (∀ m, H m) (∀ m, H m) ℝ)
    (levelDrop : (m : Fin M) → H m → ℝ)
    (hStoch : ProbabilityTheory.IsStochasticMatrix transMat)
    (hIrr : transMat.IsIrreducible) (hAp : transMat.IsAperiodic)
    (hDrop : ∀ m (h : H m), levelDrop m h ∈ Set.Icc (0 : ℝ) 1)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    {φ₀ : Fin N → ℕ} (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : ∀ m, H m) :
    IsStabilizableAt
      (MarkovFadingChannel.ofMultiLevel H transMat levelDrop hStoch hIrr hAp hDrop) proc φ₀ s₀ ↔
      rhoMax proc ^ 2 *
        lambdaInf
          (MarkovFadingChannel.ofMultiLevel H transMat levelDrop hStoch hIrr hAp hDrop) < 1 :=
  theorem_1_at_iff
    (MarkovFadingChannel.ofMultiLevel H transMat levelDrop hStoch hIrr hAp hDrop) proc hφ₀ s₀

end HiddenMarkovExtension

section IndependentBinaryChannels

/-- Reindexing rows and columns by the same equivalence preserves `Matrix.perronRoot`. -/
theorem perronRoot_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (A : Matrix ι₁ ι₁ ℝ) :
    Matrix.perronRoot (Matrix.reindex e e A) = Matrix.perronRoot A := by
  classical
  have hmap : (Matrix.reindex e e A).map Complex.ofReal =
      Matrix.reindex e e (A.map Complex.ofReal) := by
    ext i j
    simp
  have hchar : ((Matrix.reindex e e A).map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly := by
    rw [hmap, Matrix.charpoly_reindex]
  have hspec : spectrum ℂ ((Matrix.reindex e e A).map Complex.ofReal) =
      spectrum ℂ (A.map Complex.ofReal) := by
    ext μ
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
  rw [perronRoot_def, perronRoot_def, spectralRadius_eq_of_unital,
    spectralRadius_eq_of_unital, hspec]

/-- Two-state binary on/off Markov channel (`Eq. (19)`) on `Bool` (`false` = `0` off,
`true` = `1` on) with primitive (irreducible and aperiodic) transition probabilities
$\alpha_{00} \in [0, 1)$, $\alpha_{10} \in (0, 1]$, and $\alpha_{00} > 0 \vee \alpha_{10} < 1$
(ruling out the period-2 swap $\alpha_{00} = 0, \alpha_{10} = 1$). -/
@[ext]
structure TwoStateChannel where
  /-- Off-to-off transition probability $\alpha_{00} = \mathbb{P}(0 \mid 0) \in [0, 1)$. -/
  α00 : ℝ
  /-- On-to-off transition probability $\alpha_{10} = \mathbb{P}(0 \mid 1) \in (0, 1]$. -/
  α10 : ℝ
  /-- Half-open bound $0 \le \alpha_{00} < 1$ (so $\alpha_{01} = 1 - \alpha_{00} > 0$). -/
  hα00 : α00 ∈ Set.Ico (0 : ℝ) 1
  /-- Half-open bound $0 < \alpha_{10} \le 1$ (so on-to-off transition is positive). -/
  hα10 : α10 ∈ Set.Ioc (0 : ℝ) 1
  /-- Aperiodicity condition ruling out the period-2 swap $\alpha_{00} = 0, \alpha_{10} = 1$. -/
  hap : 0 < α00 ∨ α10 < 1

/-- $2 \times 2$ state transition matrix $\mathbf{M}^{(m)}$ on `Bool` (`Eq. (19)`). -/
def TwoStateChannel.transMat (c : TwoStateChannel) : Matrix Bool Bool ℝ :=
  fun b₁ b₂ ↦ match b₁, b₂ with
    | false, false => c.α00
    | false, true => 1 - c.α00
    | true, false => c.α10
    | true, true => 1 - c.α10

@[simp]
lemma TwoStateChannel.transMat_false_false (c : TwoStateChannel) :
    c.transMat false false = c.α00 := by rfl

@[simp]
lemma TwoStateChannel.transMat_false_true (c : TwoStateChannel) :
    c.transMat false true = 1 - c.α00 := by rfl

@[simp]
lemma TwoStateChannel.transMat_true_false (c : TwoStateChannel) :
    c.transMat true false = c.α10 := by rfl

@[simp]
lemma TwoStateChannel.transMat_true_true (c : TwoStateChannel) :
    c.transMat true true = 1 - c.α10 := by rfl

/-- Every entry of `c.transMat` is nonnegative. -/
theorem TwoStateChannel.transMat_nonneg (c : TwoStateChannel) (b₁ b₂ : Bool) :
    0 ≤ c.transMat b₁ b₂ := by
  cases b₁ <;> cases b₂
  · exact c.hα00.1
  · exact (sub_pos.mpr c.hα00.2).le
  · exact c.hα10.1.le
  · exact sub_nonneg.mpr c.hα10.2

/-- Every entry of `c.transMat ^ 2` is strictly positive under irreducibility and
aperiodicity. -/
theorem TwoStateChannel.transMat_sq_pos (c : TwoStateChannel) (b₁ b₂ : Bool) :
    0 < (c.transMat ^ 2) b₁ b₂ := by
  obtain ⟨h00_nn, h00_lt⟩ := c.hα00
  obtain ⟨h10_pos, h10_le⟩ := c.hα10
  rcases c.hap with h00_pos | h10_lt <;> cases b₁ <;> cases b₂ <;>
    · simp only [sq, Matrix.mul_apply, Fintype.sum_bool, TwoStateChannel.transMat_false_false,
        TwoStateChannel.transMat_false_true, TwoStateChannel.transMat_true_false,
        TwoStateChannel.transMat_true_true]
      nlinarith

/-- Every row of `c.transMat` sums to `1`. -/
theorem TwoStateChannel.transMat_row_sum (c : TwoStateChannel) (b : Bool) :
    ∑ b' : Bool, c.transMat b b' = 1 := by
  cases b <;> simp

/-- `c.transMat` is row-stochastic. -/
theorem TwoStateChannel.isStochasticMatrix_transMat (c : TwoStateChannel) :
    ProbabilityTheory.IsStochasticMatrix c.transMat :=
  ProbabilityTheory.isStochasticMatrix_iff _ |>.mpr
    ⟨c.transMat_nonneg, c.transMat_row_sum⟩

/-- Joint transition matrix of $M$ independent binary Markov frequency channels on
`Fin M → Bool` (`Corollary 1`). -/
def indepBinaryTransMat {M : ℕ} (chans : Fin M → TwoStateChannel) :
    Matrix (Fin M → Bool) (Fin M → Bool) ℝ :=
  fun i j ↦ ∏ m : Fin M, (chans m).transMat (i m) (j m)

@[simp]
lemma indepBinaryTransMat_apply {M : ℕ} (chans : Fin M → TwoStateChannel)
    (i j : Fin M → Bool) :
    indepBinaryTransMat chans i j = ∏ m : Fin M, (chans m).transMat (i m) (j m) := by rfl

/-- For $M = 2$ independent frequency channels, reindexing `indepBinaryTransMat chans` along
`finTwoArrowEquiv Bool : (Fin 2 → Bool) ≃ Bool × Bool` recovers the Kronecker product
`(chans 0).transMat ⊗ₖ (chans 1).transMat`. -/
theorem indepBinaryTransMat_two_reindex_eq_kronecker (chans : Fin 2 → TwoStateChannel) :
    Matrix.reindex (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) (indepBinaryTransMat chans) =
      Matrix.kronecker (chans 0).transMat (chans 1).transMat := by
  ext ⟨i₀, i₁⟩ ⟨j₀, j₁⟩
  simp [Fin.prod_univ_two]

/-- Every entry of `indepBinaryTransMat chans` is nonnegative. -/
theorem indepBinaryTransMat_nonneg {M : ℕ} (chans : Fin M → TwoStateChannel)
    (i j : Fin M → Bool) : 0 ≤ indepBinaryTransMat chans i j :=
  Finset.prod_nonneg fun m _ ↦ (chans m).transMat_nonneg (i m) (j m)

/-- Squaring `indepBinaryTransMat chans` squares each independent channel transition matrix
factorwise. -/
theorem indepBinaryTransMat_sq_apply {M : ℕ} (chans : Fin M → TwoStateChannel)
    (i j : Fin M → Bool) :
    ((indepBinaryTransMat chans) ^ 2) i j =
      ∏ m : Fin M, ((chans m).transMat ^ 2) (i m) (j m) := by
  rw [sq, Matrix.mul_apply]
  simp_rw [indepBinaryTransMat_apply, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum fun m (k : Bool) ↦
      (chans m).transMat (i m) k * (chans m).transMat k (j m),
    sq, Matrix.mul_apply]

/-- Every entry of `(indepBinaryTransMat chans) ^ 2` is strictly positive. -/
theorem indepBinaryTransMat_sq_pos {M : ℕ} (chans : Fin M → TwoStateChannel)
    (i j : Fin M → Bool) : 0 < ((indepBinaryTransMat chans) ^ 2) i j := by
  rw [indepBinaryTransMat_sq_apply]
  exact Finset.prod_pos fun m _ ↦ (chans m).transMat_sq_pos (i m) (j m)

/-- `indepBinaryTransMat chans` is row-stochastic (`Fintype.prod_sum`). -/
theorem indepBinaryTransMat_isStochastic {M : ℕ} (chans : Fin M → TwoStateChannel) :
    ProbabilityTheory.IsStochasticMatrix (indepBinaryTransMat chans) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨indepBinaryTransMat_nonneg chans, fun i ↦ ?_⟩
  simp only [indepBinaryTransMat_apply]
  rw [← Fintype.prod_sum fun m b ↦ (chans m).transMat (i m) b]
  exact Finset.prod_eq_one fun m _ ↦ (chans m).transMat_row_sum (i m)

/-- `indepBinaryTransMat chans` is primitive (all entries are positive at $k = 2$). -/
theorem indepBinaryTransMat_isPrimitive {M : ℕ} (chans : Fin M → TwoStateChannel) :
    (indepBinaryTransMat chans).IsPrimitive :=
  ⟨indepBinaryTransMat_nonneg chans, 2, by norm_num, indepBinaryTransMat_sq_pos chans⟩

/-- `indepBinaryTransMat chans` is irreducible. -/
theorem indepBinaryTransMat_isIrreducible {M : ℕ} (chans : Fin M → TwoStateChannel) :
    (indepBinaryTransMat chans).IsIrreducible :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (indepBinaryTransMat_isPrimitive chans)).1

/-- `indepBinaryTransMat chans` is aperiodic. -/
theorem indepBinaryTransMat_isAperiodic {M : ℕ} (chans : Fin M → TwoStateChannel) :
    (indepBinaryTransMat chans).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (indepBinaryTransMat_isPrimitive chans)).2

/-- Canonical `MarkovFadingChannel` associated to $M$ independent binary Markov channels
(`Corollary 1`). -/
def indepBinaryChannel {M : ℕ} (chans : Fin M → TwoStateChannel) :
    MarkovFadingChannel (Fin M → Bool) M :=
  MarkovFadingChannel.ofBinary (indepBinaryTransMat chans) (fun s m ↦ s m)
    (indepBinaryTransMat_isStochastic chans) (indepBinaryTransMat_isIrreducible chans)
    (indepBinaryTransMat_isAperiodic chans)

@[simp]
lemma indepBinaryChannel_transMat {M : ℕ} (chans : Fin M → TwoStateChannel) :
    (indepBinaryChannel chans).transMat = indepBinaryTransMat chans := by
  rw [indepBinaryChannel, MarkovFadingChannel.ofBinary_transMat]

@[simp]
lemma indepBinaryChannel_dropProb {M : ℕ} (chans : Fin M → TwoStateChannel)
    (s : Fin M → Bool) (m : Fin M) :
    (indepBinaryChannel chans).dropProb s m = if s m then 0 else 1 := by
  rw [indepBinaryChannel, MarkovFadingChannel.ofBinary_dropProb]

lemma errMatrix_indepBinaryChannel_apply {M : ℕ} (chans : Fin M → TwoStateChannel)
    (v : (Fin M → Bool) → Fin M) (i j : Fin M → Bool) :
    errMatrix (indepBinaryChannel chans) v i j =
      if j (v i) then 0 else indepBinaryTransMat chans i j := by
  dsimp only [indepBinaryChannel]
  exact errMatrix_ofBinary_apply _ _ _ _ _ v i j

/-- Partition of the joint channel state space `Fin M → Bool` according to whether channel `mStar`
is `false` (`off`, first block) or `true` (`on`, second block), matching `L475–486` of
`Corollary 1`. -/
def eSplit {M : ℕ} (mStar : Fin M) :
    (Fin M → Bool) ≃ {s : Fin M → Bool // s mStar = false} ⊕
      {s : Fin M → Bool // s mStar = true} where
  toFun s :=
    if h : s mStar = false then Sum.inl ⟨s, h⟩
    else Sum.inr ⟨s, Bool.eq_true_of_not_eq_false h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv s := by
    by_cases h : s mStar = false <;> simp [h]
  right_inv x := by
    rcases x with ⟨s, hs⟩ | ⟨s, hs⟩
    · simp [hs]
    · have hnot : ¬ s mStar = false := by simp [hs]
      simp [hnot]

@[simp]
lemma eSplit_symm_inl {M : ℕ} (mStar : Fin M) (x : {s : Fin M → Bool // s mStar = false}) :
    (eSplit mStar).symm (Sum.inl x) = x.1 := by rfl

@[simp]
lemma eSplit_symm_inr {M : ℕ} (mStar : Fin M) (x : {s : Fin M → Bool // s mStar = true}) :
    (eSplit mStar).symm (Sum.inr x) = x.1 := by rfl

/-- Upper-left (`off → off`) block $\mathbf{E}_{00}$ of $\mathbf{E}(\mathbf{v}'_{m^\star})$ in
`Corollary 1` (`draft_v1.tex` eq. (22)). -/
def constErrBlock00 {M : ℕ} (chans : Fin M → TwoStateChannel) (mStar : Fin M) :
    Matrix {s : Fin M → Bool // s mStar = false}
      {s : Fin M → Bool // s mStar = false} ℝ :=
  fun i j ↦ indepBinaryTransMat chans i.1 j.1

/-- Lower-left (`on → off`) block $\mathbf{E}_{10}$ of $\mathbf{E}(\mathbf{v}'_{m^\star})$ in
`Corollary 1` (`draft_v1.tex` eq. (22)). -/
def constErrBlock10 {M : ℕ} (chans : Fin M → TwoStateChannel) (mStar : Fin M) :
    Matrix {s : Fin M → Bool // s mStar = true}
      {s : Fin M → Bool // s mStar = false} ℝ :=
  fun i j ↦ indepBinaryTransMat chans i.1 j.1

@[simp]
lemma constErrBlock00_apply {M : ℕ} (chans : Fin M → TwoStateChannel) (mStar : Fin M)
    (i j : {s : Fin M → Bool // s mStar = false}) :
    constErrBlock00 chans mStar i j = indepBinaryTransMat chans i.1 j.1 := by rfl

@[simp]
lemma constErrBlock10_apply {M : ℕ} (chans : Fin M → TwoStateChannel) (mStar : Fin M)
    (i : {s : Fin M → Bool // s mStar = true})
    (j : {s : Fin M → Bool // s mStar = false}) :
    constErrBlock10 chans mStar i j = indepBinaryTransMat chans i.1 j.1 := by rfl

/-- Block-lower-triangular decomposition of $\mathbf{E}(\mathbf{v}'_{m^\star})$ (`draft_v1.tex`
eq. (22)): reindexing by `eSplit mStar` puts all nonzero entries in the left column blocks
`constErrBlock00` and `constErrBlock10`. -/
theorem reindex_eSplit_errMatrix_const {M : ℕ} (chans : Fin M → TwoStateChannel) (mStar : Fin M) :
    Matrix.reindex (eSplit mStar) (eSplit mStar)
      (errMatrix (indepBinaryChannel chans) (fun _ ↦ mStar)) =
      Matrix.fromBlocks (constErrBlock00 chans mStar) 0 (constErrBlock10 chans mStar) 0 := by
  ext i j
  rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
    simp [hj]

private def offFiberEquiv {M : ℕ} (mStar : Fin M) :
    {s : Fin M → Bool // s mStar = false} ≃ ({m : Fin M // m ≠ mStar} → Bool) where
  toFun j m := j.1 m.1
  invFun g := ⟨fun m ↦ if h : m = mStar then false else g ⟨m, h⟩, by simp⟩
  left_inv j := by
    ext m
    by_cases h : m = mStar
    · subst h; simp [j.2]
    · simp [h]
  right_inv g := by
    ext m
    simp [m.2]

/-- Every row of $\mathbf{E}_{00}$ sums to $\alpha^{(m^\star)}_{00}$ (`draft_v1.tex` eq. (23)). -/
theorem constErrBlock00_row_sum {M : ℕ} (chans : Fin M → TwoStateChannel) (mStar : Fin M)
    (i : {s : Fin M → Bool // s mStar = false}) :
    ∑ j : {s : Fin M → Bool // s mStar = false}, constErrBlock00 chans mStar i j =
      (chans mStar).α00 := by
  rw [← Equiv.sum_comp (offFiberEquiv mStar).symm]
  have hfactor : ∀ g : {m : Fin M // m ≠ mStar} → Bool,
      constErrBlock00 chans mStar i ((offFiberEquiv mStar).symm g) =
        (chans mStar).α00 *
          ∏ m : {m : Fin M // m ≠ mStar}, (chans m.1).transMat (i.1 m.1) (g m) := by
    intro g
    let j := (offFiberEquiv mStar).symm g
    change indepBinaryTransMat chans i.1 j.1 = _
    rw [indepBinaryTransMat_apply, ← Finset.mul_prod_erase Finset.univ
      (fun m : Fin M ↦ (chans m).transMat (i.1 m) (j.1 m)) (Finset.mem_univ mStar)]
    have hmStar : (chans mStar).transMat (i.1 mStar) (j.1 mStar) = (chans mStar).α00 := by
      rw [i.2, j.2, TwoStateChannel.transMat_false_false]
    have hrest : (∏ m ∈ Finset.univ.erase mStar, (chans m).transMat (i.1 m) (j.1 m)) =
        ∏ m : {m : Fin M // m ≠ mStar}, (chans m.1).transMat (i.1 m.1) (g m) := by
      rw [Finset.prod_subtype (p := fun m : Fin M ↦ m ≠ mStar) (Finset.univ.erase mStar)
        (fun m ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ m)))]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hj : j.1 m.1 = g m := by simp [j, offFiberEquiv, m.2]
      rw [hj]
    rw [hmStar, hrest]
  simp_rw [hfactor, ← Finset.mul_sum,
    ← Fintype.prod_sum fun (m : {m : Fin M // m ≠ mStar}) (b : Bool) ↦
      (chans m.1).transMat (i.1 m.1) b]
  have hprod1 : (∏ m : {m : Fin M // m ≠ mStar},
      ∑ b : Bool, (chans m.1).transMat (i.1 m.1) b) = 1 :=
    Finset.prod_eq_one fun m _ ↦ (chans m.1).transMat_row_sum (i.1 m.1)
  rw [hprod1, mul_one]

/-- Spectral radius evaluation $\rho(\mathbf{E}(\mathbf{v}'_{m^\star})) = \alpha^{(m^\star)}_{00}$
for the constant channel-selection vector $\mathbf{v}'_{m^\star} = [m^\star, \dots, m^\star]^\top$
(`Corollary 1`, `L473–493`). -/
theorem perronRoot_errMatrix_const_eq {M : ℕ} (chans : Fin M → TwoStateChannel) (mStar : Fin M) :
    Matrix.perronRoot (errMatrix (indepBinaryChannel chans) (fun _ ↦ mStar)) =
      (chans mStar).α00 := by
  let Sub0 := {s : Fin M → Bool // s mStar = false}
  let Sub1 := {s : Fin M → Bool // s mStar = true}
  have _ : Nonempty Sub0 := ⟨⟨fun _ ↦ false, rfl⟩⟩
  have _ : Nonempty Sub1 := ⟨⟨fun _ ↦ true, rfl⟩⟩
  have hE00 : Matrix.perronRoot (constErrBlock00 chans mStar) = (chans mStar).α00 :=
    perronRoot_eq_of_constant_rowSum (A := constErrBlock00 chans mStar)
      (fun i j ↦ by rw [constErrBlock00_apply]; exact indepBinaryTransMat_nonneg chans i.1 j.1)
      (chans mStar).hα00.1 (constErrBlock00_row_sum chans mStar)
  have h0 : Matrix.perronRoot (0 : Matrix Sub1 Sub1 ℝ) = 0 :=
    perronRoot_eq_of_constant_rowSum (A := (0 : Matrix Sub1 Sub1 ℝ))
      (fun _ _ ↦ le_rfl) le_rfl (fun _ ↦ by simp)
  rw [← perronRoot_reindex (eSplit mStar), reindex_eSplit_errMatrix_const,
    perronRoot_fromBlocks_zero₁₂, hE00, h0, max_eq_left (chans mStar).hα00.1]

private lemma lambdaInf_le_perronRoot_errMatrix {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {M : ℕ} [NeZero M] (ch : MarkovFadingChannel S M) (v : S → Fin M) :
    lambdaInf ch ≤ Matrix.perronRoot (errMatrix ch v) := by
  have h1 : lambdaInf ch ≤ lambdaL ch 1 := lambdaInf_le_lambdaL ch le_rfl
  have h2 : lambdaL ch 1 ≤
      (Matrix.perronRoot (wordProduct ch (fun _ : Fin 1 ↦ v))) ^ (1 / ((1 : ℕ) : ℝ)) :=
    lambdaL_le_perronRoot_rpow ch (fun _ : Fin 1 ↦ v)
  have hword : wordProduct ch (fun _ : Fin 1 ↦ v) = errMatrix ch v := by
    rw [wordProduct_snoc, wordProduct_zero, Matrix.one_mul]
  rw [hword] at h2
  simpa using h1.trans h2

/-- Upper bound $\lambda_\infty \le \min_{m \in \mathcal{M}} \alpha^{(m)}_{00}$ for independent
binary Markov channels (`Corollary 1`). -/
theorem lambdaInf_indepBinaryChannel_le_min_α00 {M : ℕ} [NeZero M]
    (chans : Fin M → TwoStateChannel) :
    lambdaInf (indepBinaryChannel chans) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun m ↦ (chans m).α00) := by
  rw [Finset.le_inf'_iff]
  intro mStar _
  calc lambdaInf (indepBinaryChannel chans)
      ≤ Matrix.perronRoot (errMatrix (indepBinaryChannel chans) (fun _ ↦ mStar)) :=
        lambdaInf_le_perronRoot_errMatrix (indepBinaryChannel chans) (fun _ ↦ mStar)
    _ = (chans mStar).α00 := perronRoot_errMatrix_const_eq chans mStar

/-- **Corollary 1**: for $M$ independent binary Markov fading channels, if
$\rho_{\max}^2 \min_{m \in \mathcal{M}} \alpha^{(m)}_{00} < 1$, then the multi-sensor remote
estimator is mean-square stabilizable. -/
theorem corollary_1_alex {N M : ℕ} [NeZero N] [NeZero M]
    {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    (chans : Fin M → TwoStateChannel)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (hcor : rhoMax proc ^ 2 *
      Finset.univ.inf' Finset.univ_nonempty (fun m ↦ (chans m).α00) < 1) :
    IsStabilizable (indepBinaryChannel chans) proc := by
  refine theorem_1_sufficiency (indepBinaryChannel chans) proc ?_
  have hle : rhoMax proc ^ 2 * lambdaInf (indepBinaryChannel chans) ≤
      rhoMax proc ^ 2 * Finset.univ.inf' Finset.univ_nonempty (fun m ↦ (chans m).α00) :=
    mul_le_mul_of_nonneg_left (lambdaInf_indepBinaryChannel_le_min_α00 chans) (sq_nonneg _)
  exact hle.trans_lt hcor

end IndependentBinaryChannels

section Example1NumericalSeparation

/-- Binary Markov channel parameters of Example 1 Case (c) (`draft_v1.tex` L495–504):
$\alpha_{00} = 0.6 = 3/5$ and $\alpha_{11} = 0.9 = 9/10$ (so $\alpha_{10} = 1 - \alpha_{11} =
1/10$). -/
noncomputable def example1ChanC : TwoStateChannel where
  α00 := 3 / 5
  α10 := 1 / 10
  hα00 := by constructor <;> norm_num
  hα10 := by constructor <;> norm_num
  hap := Or.inl (by norm_num)

/-- Two-channel independent binary configuration in Example 1 Case (c) with both channels having
$\alpha_{00} = 3/5$ and $\alpha_{11} = 9/10$. -/
noncomputable def example1Chans : Fin 2 → TwoStateChannel := fun _ ↦ example1ChanC

/-- Adaptive channel-selection vector `vAdaptive` on `Fin 2 → Bool`: selects channel `0` when
channel `0` was `on` (`true`), else channel `1` when channel `1` was `on`, else channel `0`. -/
def vAdaptive (s : Fin 2 → Bool) : Fin 2 :=
  if s 0 then 0 else if s 1 then 1 else 0

/-- Concrete unstable scalar `DiscreteLTI` system for Example 1 with $A = [\sqrt{2}]$,
$C = [1]$, $W = [1]$, $V = [3/2]$, and steady-state local Kalman posterior covariance
$\bar{P} = [1]$ ($\zeta(A, W, \bar{P}) = [3]$, $(1 - 1/3)^{-1} = 3/2$), so that
$\rho_{\max}^2 = 2$. -/
noncomputable def example1Proc : Fin 1 → DiscreteLTI (Fin 1) (Fin 1) :=
  fun _ ↦
    { matA := Matrix.of ![![Real.sqrt 2]]
      matC := 1
      covW := 1
      covV := (3 / 2 : ℝ) • 1
      covPbar := 1
      cov_w_pos_def := Matrix.PosDef.one
      cov_v_pos_def := Matrix.PosDef.smul Matrix.PosDef.one (by norm_num)
      cov_pbar_pos_semidef := Matrix.PosSemidef.one }

/-- `example1Proc 0` satisfies the steady-state local Kalman filter fixed-point equation
`DiscreteLTI.IsSteadyStateKalman`. -/
theorem isSteadyStateKalman_example1Proc : (example1Proc 0).IsSteadyStateKalman := by
  refine DiscreteLTI.isSteadyStateKalman_of_matC_one (example1Proc 0) rfl Matrix.PosDef.one ?_
  have hVinv : (example1Proc 0).covV⁻¹ = (2 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [example1Proc]
  have hZ : zeta (example1Proc 0).matA (example1Proc 0).covW (example1Proc 0).covPbar =
      (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [zeta_def, example1Proc, Matrix.add_apply, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one]
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hZinv : (zeta (example1Proc 0).matA (example1Proc 0).covW (example1Proc 0).covPbar)⁻¹ =
      (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hZ]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hPinv : (example1Proc 0).covPbar⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  rw [hVinv, hPinv, hZinv]
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  norm_num

/-- `example1Proc` satisfies $\rho_{\max}^2 = 2$ as specified in Example 1 (`draft_v1.tex` L497). -/
theorem rhoMax_sq_example1Proc : rhoMax example1Proc ^ 2 = 2 := by
  have hperron : Matrix.perronRoot (example1Proc 0).matA = Real.sqrt 2 := by
    refine perronRoot_eq_of_constant_rowSum ?_ (Real.sqrt_nonneg 2) ?_
    · intro i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      exact Real.sqrt_nonneg 2
    · intro i
      rw [Fin.eq_zero i]
      simp [example1Proc]
  have hrho : rhoMax example1Proc = Real.sqrt 2 := by
    rw [rhoMax_def]
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    simp_rw [huniv, Finset.sup'_singleton, hperron]
  rw [hrho, Real.sq_sqrt (by norm_num)]

/-- Under `vAdaptive`, the channel error matrix in Example 1 Case (c) has spectral radius strictly
below $1 / 2$ (every row sum of $\mathbf{E}(\mathbf{v}_{\mathrm{adap}})^2$ is at most
$6 / 25 < 1 / 4$). -/
theorem perronRoot_errMatrix_example1_vAdaptive_lt :
    Matrix.perronRoot (errMatrix (indepBinaryChannel example1Chans) vAdaptive) < 1 / 2 := by
  let A := errMatrix (indepBinaryChannel example1Chans) vAdaptive
  have hnn : ∀ i j, 0 ≤ A i j := errMatrix_nonneg (indepBinaryChannel example1Chans) vAdaptive
  have hrow2 : ∀ i : Fin 2 → Bool, ∑ j : Fin 2 → Bool, (A ^ 2) i j < 1 / 4 := by
    intro i
    have hi : i = (finTwoArrowEquiv Bool).symm (i 0, i 1) := by
      ext m
      fin_cases m <;> rfl
    rw [hi]
    rcases h0 : i 0 <;> rcases h1 : i 1 <;>
      · simp only [sq, Matrix.mul_apply, ← (finTwoArrowEquiv Bool).symm.sum_comp,
          Fintype.sum_prod_type, Fintype.sum_bool, A, errMatrix_indepBinaryChannel_apply,
          indepBinaryTransMat_apply, Fin.prod_univ_two, vAdaptive, example1Chans, example1ChanC]
        norm_num
  have hsq : Matrix.perronRoot A ^ 2 < 1 / 4 :=
    Matrix.perronRoot_lt_of_pow_rowSum_lt hnn (by norm_num : 0 < 2) hrow2
  have hpr_nn : 0 ≤ Matrix.perronRoot A := Matrix.perronRoot_nonneg A
  nlinarith

/-- In Example 1 Case (c), $\lambda_\infty < 1 / 2$. -/
theorem lambdaInf_example1Chans_lt_half :
    lambdaInf (indepBinaryChannel example1Chans) < 1 / 2 :=
  (lambdaInf_le_perronRoot_errMatrix (indepBinaryChannel example1Chans) vAdaptive).trans_lt
    perronRoot_errMatrix_example1_vAdaptive_lt

/-- **Example 1, Case (c) (`draft_v1.tex` L495–504)**: for two independent binary Markov channels
with $\alpha^{(m)}_{00} = 0.6$, $\alpha^{(m)}_{11} = 0.9$, and $\rho_{\max}^2 = 2$, Corollary 1's
sufficient condition $2 \min_m \alpha^{(m)}_{00} = 1.2 < 1$ fails, whereas adaptive channel
selection achieves $\rho(\mathbf{E}(\mathbf{v}_{\mathrm{adap}})) < 1 / 2$, giving
$\lambda_\infty < 1 / 2$, $\rho_{\max}^2 \lambda_\infty < 1$, and `IsStabilizable`. -/
theorem example_1_case_c_strict_improvement :
    (example1Proc 0).IsSteadyStateKalman ∧
    rhoMax example1Proc ^ 2 = 2 ∧
    ¬ (rhoMax example1Proc ^ 2 *
        Finset.univ.inf' Finset.univ_nonempty (fun m ↦ (example1Chans m).α00) < 1) ∧
    Matrix.perronRoot (errMatrix (indepBinaryChannel example1Chans) vAdaptive) < 1 / 2 ∧
    lambdaInf (indepBinaryChannel example1Chans) < 1 / 2 ∧
    rhoMax example1Proc ^ 2 * lambdaInf (indepBinaryChannel example1Chans) < 1 ∧
    IsStabilizable (indepBinaryChannel example1Chans) example1Proc := by
  have hrho2 : rhoMax example1Proc ^ 2 = 2 := rhoMax_sq_example1Proc
  have hmin : Finset.univ.inf' Finset.univ_nonempty (fun m ↦ (example1Chans m).α00) = 3 / 5 := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
    rw [Finset.le_inf'_iff]
    intro m _
    rfl
  have hnot_cor1 : ¬ (rhoMax example1Proc ^ 2 *
      Finset.univ.inf' Finset.univ_nonempty (fun m ↦ (example1Chans m).α00) < 1) := by
    rw [hrho2, hmin]
    norm_num
  have hlam_lt : lambdaInf (indepBinaryChannel example1Chans) < 1 / 2 :=
    lambdaInf_example1Chans_lt_half
  have hprod_lt : rhoMax example1Proc ^ 2 * lambdaInf (indepBinaryChannel example1Chans) < 1 := by
    rw [hrho2]
    linarith
  exact ⟨isSteadyStateKalman_example1Proc, hrho2, hnot_cor1,
    perronRoot_errMatrix_example1_vAdaptive_lt, hlam_lt, hprod_lt,
    theorem_1_sufficiency (indepBinaryChannel example1Chans) example1Proc hprod_lt⟩

end Example1NumericalSeparation

attribute [nolint defsWithUnderscore]
  minLambdaUpTo MarkovFadingChannel.ofMultiLevel TwoStateChannel.α00 TwoStateChannel.α10
  TwoStateChannel.transMat indepBinaryTransMat indepBinaryChannel eSplit constErrBlock00
  constErrBlock10 example1ChanC example1Chans vAdaptive example1Proc

end Papers.arxiv_2104_04181
