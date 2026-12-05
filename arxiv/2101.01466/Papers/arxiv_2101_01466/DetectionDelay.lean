module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.ChangePoint
public import Mathlib.Probability.ConditionalProbability

/-!
# Sequential Change-Point Metrics, Lai Minimax Lower Bound, and CUSUM Asymptotics

Lean 4 formalization of the sequential change-point detection metrics, threshold calibration,
geometric-block CUSUM delay upper bounds, Lai minimax `SADD` lower bound, and exact asymptotic
`log(ARL_h) / I` equivalence from `arXiv:2101.01466v1`, proved under standard Lean axioms.

## Main declarations

- **Metrics & Window Sums**: `avgDetectionDelayENNReal`, `avgDetectionDelay`,
  `avgDetectionDelay_eq_integral`, `supAvgDetectionDelayENNReal`, `supAvgDetectionDelay`,
  `avgRunLengthENNReal`, `avgRunLength`, `avgRunLength_eq_integral`, `llrWindowSum`,
  `llrWindowSum_le_cusumProcess`, `llrMaxWindow`, `llrWindowSum_le_llrMaxWindow`.
- **ARL Calibration & Asymptotics**: `arl_cusumStoppingTime_log_ge`,
  `le_avgRunLength_cusumStoppingTime_log`,
  `avgDetectionDelayENNReal_cusumStoppingTime_le_of_block_tail`,
  `eventually_supAvgDetectionDelay_div_log_le`, `limsup_supAvgDetectionDelay_div_log_le`,
  `exists_changePoint_window_prob_le_of_arl_ge`, `ofReal_le_supAvgDetectionDelayENNReal_of_arl_ge`,
  `eventually_le_inf_supAvgDetectionDelayENNReal`, `eventually_le_inf_supAvgDetectionDelay_div_log`,
  `tendsto_supAvgDetectionDelay_cusumStoppingTime_div_log`.

## Source correspondence

- `\label{subsec:detection_delay}`, `\label{eqn:add}`, `\label{eqn:sadd}`, `\label{eqn:arl}`,
  `\label{eqn:lambda}`, `\label{eqn:add_lim}`, `\label{eqn:condn_2}`, `\label{eqn:condn_3}`,
  `\label{eqn:cusum_test}`, `\label{ref:opt_SADD}`, `\label{ref:subopt_SADD}`.

## Formalization notes

None.
-/
public section
open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2101_01466
section Metrics
private lemma natCast_eq_some : ∀ m : ℕ, (m : WithTop ℕ) = WithTop.some m
  | 0 => rfl
  | m + 1 => by rw [Nat.cast_succ, natCast_eq_some m]; rfl
private lemma toENNReal_some_sub_natCast (k ν : ℕ) :
    ENat.toENNReal (WithTop.some k - (ν : WithTop ℕ)) = ((k - ν : ℕ) : ℝ≥0∞) := by
  rw [natCast_eq_some ν, ← WithTop.coe_sub]; exact ENat.toENNReal_coe (k - ν)
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Extended-nonnegative **average detection delay** `ADD_ν(τ) = E_ν[τ - ν | τ > ν]`. -/
noncomputable def avgDetectionDelayENNReal (Pν : Measure Ω) (τ : Ω → WithTop ℕ) (ν : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (τ ω - (ν : WithTop ℕ)) ∂(Pν[|{ω | (ν : WithTop ℕ) < τ ω}])
/-- Definitional unfolding of `avgDetectionDelayENNReal`. -/
theorem avgDetectionDelayENNReal_def (Pν : Measure Ω) (τ : Ω → WithTop ℕ) (ν : ℕ) :
    avgDetectionDelayENNReal Pν τ ν =
      ∫⁻ ω, ENat.toENNReal (τ ω - (ν : WithTop ℕ)) ∂(Pν[|{ω | (ν : WithTop ℕ) < τ ω}]) := by rfl
@[simp, grind =] theorem avgDetectionDelayENNReal_of_meas_eq_zero {Pν : Measure Ω}
    {τ : Ω → WithTop ℕ} {ν : ℕ} (h0 : Pν {ω | (ν : WithTop ℕ) < τ ω} = 0) :
    avgDetectionDelayENNReal Pν τ ν = 0 := by
  rw [avgDetectionDelayENNReal_def, cond_eq_zero_of_meas_eq_zero h0, lintegral_zero_measure]
/-- Real-valued **average detection delay** `(avgDetectionDelayENNReal Pν τ ν).toReal`. -/
noncomputable def avgDetectionDelay (Pν : Measure Ω) (τ : Ω → WithTop ℕ) (ν : ℕ) : ℝ :=
  (avgDetectionDelayENNReal Pν τ ν).toReal
/-- Definitional unfolding of `avgDetectionDelay`. -/
theorem avgDetectionDelay_def (Pν : Measure Ω) (τ : Ω → WithTop ℕ) (ν : ℕ) :
    avgDetectionDelay Pν τ ν = (avgDetectionDelayENNReal Pν τ ν).toReal := by rfl
/-- `avgDetectionDelay Pν τ ν` is always nonnegative. -/
theorem avgDetectionDelay_nonneg (Pν : Measure Ω) (τ : Ω → WithTop ℕ) (ν : ℕ) :
    0 ≤ avgDetectionDelay Pν τ ν := by rw [avgDetectionDelay_def]; exact ENNReal.toReal_nonneg
@[simp, grind =] theorem avgDetectionDelay_of_meas_eq_zero {Pν : Measure Ω} {τ : Ω → WithTop ℕ}
    {ν : ℕ} (h0 : Pν {ω | (ν : WithTop ℕ) < τ ω} = 0) : avgDetectionDelay Pν τ ν = 0 := by
  rw [avgDetectionDelay_def, avgDetectionDelayENNReal_of_meas_eq_zero h0, ENNReal.toReal_zero]
/-- **Bochner integral bridge for `avgDetectionDelay`** under `Pν[|{ν < τ}]`-integrability. -/
theorem avgDetectionDelay_eq_integral {Pν : Measure Ω} {τ : Ω → WithTop ℕ} {ν : ℕ}
    (hτ : Measurable τ) (hfin : ∀ᵐ ω ∂(Pν[|{ω | (ν : WithTop ℕ) < τ ω}]), τ ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ) - (ν : ℝ))
      (Pν[|{ω | (ν : WithTop ℕ) < τ ω}])) :
    avgDetectionDelay Pν τ ν =
      ∫ ω, ((((τ ω).untopA : ℕ) : ℝ) - (ν : ℝ)) ∂(Pν[|{ω | (ν : WithTop ℕ) < τ ω}]) := by
  let s : Set Ω := {ω | (ν : WithTop ℕ) < τ ω}
  have hae : ∀ᵐ ω ∂(Pν[|s]), (0 ≤ (((τ ω).untopA : ℕ) : ℝ) - (ν : ℝ)) ∧
      ENat.toENNReal (τ ω - (ν : WithTop ℕ)) =
        ENNReal.ofReal ((((τ ω).untopA : ℕ) : ℝ) - (ν : ℝ)) := by
    filter_upwards [ae_cond_mem (measurableSet_lt measurable_const hτ), hfin] with ω hω hne
    cases hτω : τ ω with
    | top => exact absurd hτω hne
    | coe k =>
      have hlt : ν < k := WithTop.coe_lt_coe.mp (natCast_eq_some ν ▸ hτω ▸ hω)
      refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr hlt.le), ?_⟩
      change ENat.toENNReal (WithTop.some k - (ν : WithTop ℕ)) = ENNReal.ofReal ((k : ℝ) - (ν : ℝ))
      rw [toENNReal_some_sub_natCast, ← Nat.cast_sub hlt.le, ENNReal.ofReal_natCast]
  have hae_nn : 0 ≤ᵐ[Pν[|s]] fun ω ↦ (((τ ω).untopA : ℕ) : ℝ) - (ν : ℝ) := hae.mono fun _ h ↦ h.1
  rw [avgDetectionDelay_def, avgDetectionDelayENNReal_def,
    lintegral_congr_ae (hae.mono fun _ h ↦ h.2), ← ofReal_integral_eq_lintegral_ofReal hint hae_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_nn)]
/-- Extended-nonnegative **supremum average detection delay** `SADD(τ)` over `ν ≥ 1`. -/
noncomputable def supAvgDetectionDelayENNReal (Pseq : ℕ → Measure Ω) (τ : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ⨆ k : ℕ, avgDetectionDelayENNReal (Pseq (k + 1)) τ (k + 1)
/-- Definitional unfolding of `supAvgDetectionDelayENNReal`. -/
theorem supAvgDetectionDelayENNReal_def (Pseq : ℕ → Measure Ω) (τ : Ω → WithTop ℕ) :
    supAvgDetectionDelayENNReal Pseq τ =
      ⨆ k : ℕ, avgDetectionDelayENNReal (Pseq (k + 1)) τ (k + 1) := by rfl
/-- For `ν ≥ 1`, `avgDetectionDelayENNReal (Pseq ν) τ ν ≤ supAvgDetectionDelayENNReal Pseq τ`. -/
theorem avgDetectionDelayENNReal_le_supAvgDetectionDelayENNReal {Pseq : ℕ → Measure Ω}
    {τ : Ω → WithTop ℕ} {ν : ℕ} (hν : 1 ≤ ν) :
    avgDetectionDelayENNReal (Pseq ν) τ ν ≤ supAvgDetectionDelayENNReal Pseq τ := by
  rw [supAvgDetectionDelayENNReal_def, ← Nat.sub_add_cancel hν]
  exact le_iSup (fun k : ℕ ↦ avgDetectionDelayENNReal (Pseq (k + 1)) τ (k + 1)) (ν - 1)
/-- Real-valued **supremum average detection delay** `SADD(τ)`. -/
noncomputable def supAvgDetectionDelay (Pseq : ℕ → Measure Ω) (τ : Ω → WithTop ℕ) : ℝ :=
  (supAvgDetectionDelayENNReal Pseq τ).toReal
/-- Definitional unfolding of `supAvgDetectionDelay`. -/
theorem supAvgDetectionDelay_def (Pseq : ℕ → Measure Ω) (τ : Ω → WithTop ℕ) :
    supAvgDetectionDelay Pseq τ = (supAvgDetectionDelayENNReal Pseq τ).toReal := by rfl
/-- `supAvgDetectionDelay Pseq τ` is always nonnegative. -/
theorem supAvgDetectionDelay_nonneg (Pseq : ℕ → Measure Ω) (τ : Ω → WithTop ℕ) :
    0 ≤ supAvgDetectionDelay Pseq τ := by rw [supAvgDetectionDelay_def]; exact ENNReal.toReal_nonneg
/-- If `1 ≤ ν` and `SADD ≠ ⊤`, `avgDetectionDelay (Pseq ν) τ ν ≤ supAvgDetectionDelay Pseq τ`. -/
theorem avgDetectionDelay_le_supAvgDetectionDelay {Pseq : ℕ → Measure Ω} {τ : Ω → WithTop ℕ}
    {ν : ℕ} (hν : 1 ≤ ν) (hfin : supAvgDetectionDelayENNReal Pseq τ ≠ ⊤) :
    avgDetectionDelay (Pseq ν) τ ν ≤ supAvgDetectionDelay Pseq τ := by
  rw [avgDetectionDelay_def, supAvgDetectionDelay_def]
  exact ENNReal.toReal_mono hfin (avgDetectionDelayENNReal_le_supAvgDetectionDelayENNReal hν)
/-- Extended-nonnegative **average run length** `ARL(τ) = E_∞[τ]` under `Pinf`. -/
noncomputable def avgRunLengthENNReal (Pinf : Measure Ω) (τ : Ω → WithTop ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (τ ω) ∂Pinf
/-- Definitional unfolding of `avgRunLengthENNReal`. -/
theorem avgRunLengthENNReal_def (Pinf : Measure Ω) (τ : Ω → WithTop ℕ) :
    avgRunLengthENNReal Pinf τ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂Pinf := by rfl
/-- Real-valued **average run length** `(avgRunLengthENNReal Pinf τ).toReal`. -/
noncomputable def avgRunLength (Pinf : Measure Ω) (τ : Ω → WithTop ℕ) : ℝ :=
  (avgRunLengthENNReal Pinf τ).toReal
/-- Definitional unfolding of `avgRunLength`. -/
theorem avgRunLength_def (Pinf : Measure Ω) (τ : Ω → WithTop ℕ) :
    avgRunLength Pinf τ = (avgRunLengthENNReal Pinf τ).toReal := by rfl
/-- `avgRunLength Pinf τ` is always nonnegative. -/
theorem avgRunLength_nonneg (Pinf : Measure Ω) (τ : Ω → WithTop ℕ) :
    0 ≤ avgRunLength Pinf τ := by rw [avgRunLength_def]; exact ENNReal.toReal_nonneg
/-- Bochner integral bridge for `avgRunLength` when `τ` is `Pinf`-a.e. finite and integrable. -/
theorem avgRunLength_eq_integral {Pinf : Measure Ω} {τ : Ω → WithTop ℕ}
    (hfin : ∀ᵐ ω ∂Pinf, τ ω ≠ ⊤) (hint : Integrable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) Pinf) :
    avgRunLength Pinf τ = ∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂Pinf := by
  have hae_nn : 0 ≤ᵐ[Pinf] fun ω ↦ (((τ ω).untopA : ℕ) : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
  have hae_eq : ∀ᵐ ω ∂Pinf, ENat.toENNReal (τ ω) = ENNReal.ofReal (((τ ω).untopA : ℕ) : ℝ) := by
    filter_upwards [hfin] with ω hne
    cases hτω : τ ω with
    | top => exact absurd hτω hne
    | coe k => exact (ENat.toENNReal_coe k).trans (ENNReal.ofReal_natCast k).symm
  rw [avgRunLength_def, avgRunLengthENNReal_def, lintegral_congr_ae hae_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint hae_nn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_nn)]
end Metrics
section WindowSum
variable {Ω : Type*}
/-- Finite-window log-likelihood ratio sum `λ^ν_{ν + n}(ω) = ∑_{k = ν}^{ν + n - 1} Z_k(ω)`. -/
def llrWindowSum (Z : ℕ → Ω → ℝ) (ν n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.Ico ν (ν + n), Z k ω
/-- Definitional unfolding of `llrWindowSum`. -/
theorem llrWindowSum_def (Z : ℕ → Ω → ℝ) (ν n : ℕ) (ω : Ω) :
    llrWindowSum Z ν n ω = ∑ k ∈ Finset.Ico ν (ν + n), Z k ω := by rfl
@[simp, grind =] theorem llrWindowSum_zero (Z : ℕ → Ω → ℝ) (ν : ℕ) (ω : Ω) :
    llrWindowSum Z ν 0 ω = 0 := by rw [llrWindowSum_def]; simp
@[simp, grind =] theorem llrWindowSum_succ (Z : ℕ → Ω → ℝ) (ν n : ℕ) (ω : Ω) :
    llrWindowSum Z ν (n + 1) ω = llrWindowSum Z ν n ω + Z (ν + n) ω := by
  rw [llrWindowSum_def, llrWindowSum_def, ← Nat.add_assoc,
    Finset.sum_Ico_succ_top (Nat.le_add_right ν n)]
/-- Splitting a finite-window log-likelihood sum across `[ν, ν + m)` and `[ν + m, ν + m + n)`. -/
theorem llrWindowSum_add (Z : ℕ → Ω → ℝ) (ν m n : ℕ) (ω : Ω) :
    llrWindowSum Z ν (m + n) ω = llrWindowSum Z ν m ω + llrWindowSum Z (ν + m) n ω := by
  rw [llrWindowSum_def, llrWindowSum_def, llrWindowSum_def, ← Nat.add_assoc,
    ← Finset.sum_Ico_consecutive _ (Nat.le_add_right ν m) (Nat.le_add_right (ν + m) n)]
/-- **Pathwise suffix dominance**: `llrWindowSum Z k n ω ≤ cusumProcess Z (k + n) ω`. -/
theorem llrWindowSum_le_cusumProcess (Z : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    llrWindowSum Z k n ω ≤ cusumProcess Z (k + n) ω := by
  induction n with
  | zero => rw [llrWindowSum_zero, Nat.add_zero]; exact cusumProcess_nonneg Z k ω
  | succ n ih =>
    rw [llrWindowSum_succ, ← Nat.add_assoc]; linarith [add_le_cusumProcess_succ Z (k + n) ω]
/-- Maximum finite-window cumulative log-likelihood ratio sum `max_{0 ≤ n ≤ M} λ^ν_{ν + n}(ω)`. -/
def llrMaxWindow (Z : ℕ → Ω → ℝ) (ν M : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ llrWindowSum Z ν n ω)
/-- Definitional unfolding of `llrMaxWindow`. -/
theorem llrMaxWindow_def (Z : ℕ → Ω → ℝ) (ν M : ℕ) (ω : Ω) : llrMaxWindow Z ν M ω =
    (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one (fun n ↦ llrWindowSum Z ν n ω) := by
  rfl
@[simp, grind =] theorem llrMaxWindow_zero (Z : ℕ → Ω → ℝ) (ν : ℕ) (ω : Ω) :
    llrMaxWindow Z ν 0 ω = 0 := by simp [llrMaxWindow_def]
/-- Every finite-window sum of length `n ≤ M` is bounded above by `llrMaxWindow Z ν M`. -/
theorem llrWindowSum_le_llrMaxWindow (Z : ℕ → Ω → ℝ) (ν : ℕ) {n M : ℕ} (hn : n ≤ M) (ω : Ω) :
    llrWindowSum Z ν n ω ≤ llrMaxWindow Z ν M ω := by
  rw [llrMaxWindow_def]
  exact Finset.le_sup' (fun k ↦ llrWindowSum Z ν k ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
/-- `llrMaxWindow Z ν M ω` is always nonnegative since the `n = 0` window sum is `0`. -/
theorem llrMaxWindow_nonneg (Z : ℕ → Ω → ℝ) (ν M : ℕ) (ω : Ω) : 0 ≤ llrMaxWindow Z ν M ω := by
  simpa only [llrWindowSum_zero] using llrWindowSum_le_llrMaxWindow Z ν (Nat.zero_le M) ω
end WindowSum
section ARLThreshold
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {ℱ : Filtration ℕ m0}
/-- **Pre-change ARL threshold guarantee (`ℝ≥0∞` form)** for `h = Real.log arl_h`. -/
theorem arl_cusumStoppingTime_log_ge {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {Z : ℕ → Ω → ℝ} {arl_h : ℝ} (harl : 1 < arl_h)
    (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ_int : ∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) Pinf)
    (hZ_cond : ∀ n, Pinf[fun ω ↦ Real.exp (Z n ω) | ℱ n] ≤ᵐ[Pinf] 1) :
    ENNReal.ofReal arl_h ≤ avgRunLengthENNReal Pinf (cusumStoppingTime Z (Real.log arl_h)) := by
  rw [avgRunLengthENNReal_def]
  exact ofReal_le_lintegral_cusumStoppingTime_log harl hZ_meas hZ_int hZ_cond
/-- **Pre-change ARL threshold guarantee (`ℝ` form)** when the pre-change ARL is finite. -/
theorem le_avgRunLength_cusumStoppingTime_log {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {Z : ℕ → Ω → ℝ} {arl_h : ℝ} (harl : 1 < arl_h)
    (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ_int : ∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) Pinf)
    (hZ_cond : ∀ n, Pinf[fun ω ↦ Real.exp (Z n ω) | ℱ n] ≤ᵐ[Pinf] 1)
    (hfin : avgRunLengthENNReal Pinf (cusumStoppingTime Z (Real.log arl_h)) ≠ ⊤) :
    arl_h ≤ avgRunLength Pinf (cusumStoppingTime Z (Real.log arl_h)) := by
  rw [avgRunLength_def]
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans harl.le)] using
    ENNReal.toReal_mono hfin (arl_cusumStoppingTime_log_ge harl hZ_meas hZ_int hZ_cond)
end ARLThreshold
section AsymptoticSADD
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
/-- If every increment `Z k` is measurable, then `llrWindowSum Z ν n` is measurable. -/
theorem measurable_llrWindowSum {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (ν n : ℕ) :
    Measurable (llrWindowSum Z ν n) := by
  rw [funext (llrWindowSum_def Z ν n)]; exact Finset.measurable_sum _ fun k _ ↦ hZ_meas k
/-- If every increment `Z n` is measurable, then `cusumStoppingTime Z h` is measurable. -/
theorem measurable_cusumStoppingTime {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ n, Measurable (Z n)) (h : ℝ) :
    Measurable (cusumStoppingTime Z h) :=
  (isStoppingTime_cusumStoppingTime (ℱ := Filtration.const (ι := ℕ) m0 le_rfl)
    (fun n ↦ (hZ_meas n).stronglyMeasurable) h).measurable'
/-- **Single-block CUSUM survival contraction** under a block conditional LLR tail bound `δ`. -/
theorem measure_cusumStoppingTime_gt_add_succ_mul_le {Pν : Measure Ω} {Z : ℕ → Ω → ℝ}
    {ν m r : ℕ} {h δ : ℝ}
    (htail : Pν {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω ∧
        llrWindowSum Z (ν + r * m) m ω < h} ≤
      ENNReal.ofReal δ * Pν {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω}) :
    Pν {ω | ((ν + (r + 1) * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω} ≤
      ENNReal.ofReal δ * Pν {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω} := by
  refine (measure_mono fun ω hω ↦ ?_).trans htail
  have hle : ((ν + r * m : ℕ) : WithTop ℕ) ≤ ((ν + (r + 1) * m : ℕ) : WithTop ℕ) :=
    Nat.cast_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right m (Nat.le_succ r)) ν)
  have hadd : (ν + r * m) + m = ν + (r + 1) * m := by ring
  exact ⟨hle.trans_lt hω, (llrWindowSum_le_cusumProcess Z (ν + r * m) m ω).trans_lt
    (hadd ▸ cusumProcess_lt_of_lt_cusumStoppingTime hω)⟩
private lemma toENNReal_sub_le_mul_tsum_indicator {ν m : ℕ} (hm : 1 ≤ m) {t : WithTop ℕ}
    (ht : (ν : WithTop ℕ) < t) : ENat.toENNReal (t - (ν : WithTop ℕ)) ≤ (m : ℝ≥0∞) * ∑' r : ℕ,
      ({s : WithTop ℕ | ((ν + r * m : ℕ) : WithTop ℕ) < s}.indicator 1 t : ℝ≥0∞) := by
  have hm_pos : 0 < m := hm
  cases t with
  | top =>
    have h1 : ∀ r : ℕ, ({s : WithTop ℕ | ((ν + r * m : ℕ) : WithTop ℕ) < s}.indicator 1
        (⊤ : WithTop ℕ) : ℝ≥0∞) = 1 := fun _ ↦ Set.indicator_of_mem (WithTop.coe_lt_top _) 1
    rw [(tsum_congr h1).trans (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero),
      ENNReal.mul_top (Nat.cast_ne_zero.mpr hm_pos.ne')]; exact le_top
  | coe k =>
    have hlt : ν < k := WithTop.coe_lt_coe.mp (natCast_eq_some ν ▸ ht)
    let d : ℕ := k - ν
    let q : ℕ := (d - 1) / m
    have hd_le : d ≤ m * (q + 1) := Nat.le_of_pred_lt <| by
      rw [Nat.pred_eq_sub_one, Nat.mul_succ]
      exact (Nat.div_add_mod (d - 1) m).symm.trans_lt
        (Nat.add_lt_add_left (Nat.mod_lt (d - 1) hm_pos) (m * q))
    have hsum_ge : ((q + 1 : ℕ) : ℝ≥0∞) ≤ ∑' r : ℕ, ({s : WithTop ℕ |
        ((ν + r * m : ℕ) : WithTop ℕ) < s}.indicator 1 (WithTop.some k) : ℝ≥0∞) := by
      refine (by simp : ((q + 1 : ℕ) : ℝ≥0∞) = ∑ _r ∈ Finset.range (q + 1), (1 : ℝ≥0∞)).trans_le
        ((Finset.sum_le_sum fun r hr ↦ ?_).trans (sum_le_tsum (Finset.range (q + 1))))
      have hrm : r * m ≤ k - ν - 1 := (Nat.mul_le_mul_right m
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).trans
          (Nat.mul_comm q m ▸ Nat.mul_div_le (d - 1) m)
      have hmem : ((ν + r * m : ℕ) : WithTop ℕ) < WithTop.some k :=
        natCast_eq_some (ν + r * m) ▸ WithTop.coe_lt_coe.mpr (by omega)
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
    calc ENat.toENNReal (WithTop.some k - (ν : WithTop ℕ)) = (d : ℝ≥0∞) :=
          toENNReal_some_sub_natCast k ν
      _ ≤ ((m * (q + 1) : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hd_le
      _ = (m : ℝ≥0∞) * ((q + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ _ := by gcongr
/-- **Geometric-block conditional detection delay bound (`ℝ≥0∞` form)**. -/
theorem avgDetectionDelayENNReal_cusumStoppingTime_le_of_block_tail {Pν : Measure Ω}
    [IsProbabilityMeasure Pν] {Z : ℕ → Ω → ℝ} {ν m : ℕ} {h δ : ℝ}
    (hm : 1 ≤ m) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hZ_meas : ∀ n, Measurable (Z n))
    (htail : ∀ r : ℕ, Pν {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω ∧
        llrWindowSum Z (ν + r * m) m ω < h} ≤
      ENNReal.ofReal δ * Pν {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω}) :
    avgDetectionDelayENNReal Pν (cusumStoppingTime Z h) ν ≤ ENNReal.ofReal ((m : ℝ) / (1 - δ)) := by
  let τ : Ω → WithTop ℕ := cusumStoppingTime Z h
  let A : Set Ω := {ω | (ν : WithTop ℕ) < τ ω}
  by_cases hc : Pν A = 0
  · rw [avgDetectionDelayENNReal_of_meas_eq_zero hc]; exact zero_le
  · have hτ_meas : Measurable τ := measurable_cusumStoppingTime hZ_meas h
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hτ_meas
    let E : ℕ → Set Ω := fun r ↦ {ω | ((ν + r * m : ℕ) : WithTop ℕ) < τ ω}
    have hE_meas : ∀ r : ℕ, MeasurableSet (E r) := fun _ ↦ measurableSet_lt measurable_const hτ_meas
    have hpow : ∀ r : ℕ, Pν (E r) ≤ (ENNReal.ofReal δ) ^ r * Pν A := fun r ↦ by
      induction r with
      | zero => simp [E, A]
      | succ r ih =>
        exact (measure_cusumStoppingTime_gt_add_succ_mul_le (htail r)).trans
          ((mul_le_mul_right ih (ENNReal.ofReal δ)).trans_eq (by rw [pow_succ', mul_assoc]))
    have hQ_le : ∀ r : ℕ, (Pν[|A]) (E r) ≤ (ENNReal.ofReal δ) ^ r := fun r ↦ by
      have hsub : E r ⊆ A := fun ω (hω : ((ν + r * m : ℕ) : WithTop ℕ) < τ ω) ↦
        (Nat.cast_le.mpr (Nat.le_add_right ν (r * m))).trans_lt hω
      rw [cond_apply hA_meas, Set.inter_eq_right.mpr hsub]
      exact (mul_le_mul_right (hpow r) (Pν A)⁻¹).trans_eq <| by
        rw [← mul_assoc, mul_comm (Pν A)⁻¹, mul_assoc,
          ENNReal.inv_mul_cancel hc (measure_ne_top Pν A), mul_one]
    have hae_le : ∀ᵐ ω ∂(Pν[|A]), ENat.toENNReal (τ ω - (ν : WithTop ℕ)) ≤
        (m : ℝ≥0∞) * ∑' r : ℕ, ((E r).indicator (1 : Ω → ℝ≥0∞) ω) :=
      (ae_cond_mem hA_meas).mono fun _ hω ↦ toENNReal_sub_le_mul_tsum_indicator hm hω
    calc avgDetectionDelayENNReal Pν τ ν
        ≤ ∫⁻ ω, ((m : ℝ≥0∞) * ∑' r : ℕ, ((E r).indicator (1 : Ω → ℝ≥0∞) ω)) ∂(Pν[|A]) :=
          (avgDetectionDelayENNReal_def Pν τ ν).trans_le (lintegral_mono_ae hae_le)
      _ = (m : ℝ≥0∞) * ∑' r : ℕ, (Pν[|A]) (E r) := by
          rw [lintegral_const_mul' (m : ℝ≥0∞) _ (ENNReal.natCast_ne_top m),
            lintegral_tsum (f := fun r a ↦ (E r).indicator (1 : Ω → ℝ≥0∞) a)
              (fun r ↦ (measurable_const.indicator (hE_meas r)).aemeasurable)]
          simp_rw [lintegral_indicator_one (hE_meas _)]
      _ ≤ (m : ℝ≥0∞) * ∑' r : ℕ, (ENNReal.ofReal δ) ^ r := by gcongr with r; exact hQ_le r
      _ = ENNReal.ofReal ((m : ℝ) / (1 - δ)) := by
          rw [ENNReal.tsum_geometric, show 1 - ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) by
              simpa using (ENNReal.ofReal_sub 1 hδ.1).symm,
            ENNReal.ofReal_div_of_pos (sub_pos.mpr hδ.2), ENNReal.ofReal_natCast, div_eq_mul_inv]
/-- **Geometric-block conditional detection delay bound (`ℝ` form)**. -/
theorem avgDetectionDelay_cusumStoppingTime_le_of_block_tail {Pν : Measure Ω}
    [IsProbabilityMeasure Pν] {Z : ℕ → Ω → ℝ} {ν m : ℕ} {h δ : ℝ}
    (hm : 1 ≤ m) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hZ_meas : ∀ n, Measurable (Z n))
    (htail : ∀ r : ℕ, Pν {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω ∧
        llrWindowSum Z (ν + r * m) m ω < h} ≤
      ENNReal.ofReal δ * Pν {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω}) :
    avgDetectionDelay Pν (cusumStoppingTime Z h) ν ≤ (m : ℝ) / (1 - δ) := by
  rw [avgDetectionDelay_def]
  simpa only [ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg m) (sub_pos.mpr hδ.2).le)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (avgDetectionDelayENNReal_cusumStoppingTime_le_of_block_tail hm hδ hZ_meas htail)
section LaiTartakovskyUpperBound
variable {Pseq : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pseq ν)] {Z : ℕ → Ω → ℝ} {I : ℝ}
  (hI : 0 < I) (hZ_meas : ∀ n, Measurable (Z n))
  (hblock : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℕ → ℝ, (∀ m, 0 ≤ δ m) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ ⦃h : ℝ⦄, 0 < h → h ≤ (m : ℝ) * I * (1 - ε) →
      ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ r : ℕ,
        (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω ∧
            llrWindowSum Z (ν + r * m) m ω < h} ≤
          ENNReal.ofReal (δ m) *
            (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω})
include hI hZ_meas hblock
/-- **Lai–Tartakovsky asymptotic SADD upper bound (`ℝ≥0∞` eventual form)**. -/
theorem eventually_supAvgDetectionDelayENNReal_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ arl_h : ℝ in atTop,
      supAvgDetectionDelayENNReal Pseq (cusumStoppingTime Z (Real.log arl_h)) ≤
        ENNReal.ofReal ((1 / I + η) * Real.log arl_h) := by
  let u : ℝ := I * η
  have hu : 0 < u := mul_pos hI hη
  let ε : ℝ := min (1 / 4) (u / (4 * (1 + u)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hε_u : ε * (4 * (1 + u)) ≤ u :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (div_mul_cancel₀ u (by positivity))
  have hcoef : 1 / (I * (1 - ε) ^ 2) ≤ 1 / I + η / 2 := by
    rw [div_le_iff₀ (by positivity), show (1 / I + η / 2) * (I * (1 - ε) ^ 2) =
      1 + (u - 4 * ε - 2 * ε * u) / 2 + ε ^ 2 * (1 + u / 2) by
        dsimp only [u]; field_simp [hI.ne']; ring]
    nlinarith [show 0 ≤ ε ^ 2 * (1 + u / 2) by positivity]
  obtain ⟨δ, hδ_nn, hδ_lim, hδ_tail⟩ := hblock ε ⟨hε_pos, hε_lt_one⟩
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp hδ_lim).2 ε hε_pos)
  let H₀ : ℝ := 1 + (M₀ : ℝ) * (I * (1 - ε)) + 2 / ((1 - ε) * η)
  filter_upwards [eventually_ge_atTop (Real.exp H₀)] with arl_h harl
  let h : ℝ := Real.log arl_h
  have hH₀_le : H₀ ≤ h := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos H₀) harl
  obtain ⟨hM₀_nn, h2η_nn⟩ : 0 ≤ (M₀ : ℝ) * (I * (1 - ε)) ∧ 0 ≤ 2 / ((1 - ε) * η) :=
    ⟨by positivity, by positivity⟩
  have hh_pos : 0 < h := by linarith
  let x : ℝ := h / (I * (1 - ε))
  have hx_pos : 0 < x := div_pos hh_pos (mul_pos hI h1ε_pos)
  let m : ℕ := Nat.ceil x
  obtain ⟨hm_ge_one, hx_le_m, hm_lt⟩ : 1 ≤ m ∧ x ≤ (m : ℝ) ∧ (m : ℝ) < x + 1 :=
    ⟨Nat.succ_le_of_lt (Nat.ceil_pos.mpr hx_pos), Nat.le_ceil x, Nat.ceil_lt_add_one hx_pos.le⟩
  have hh_le_m : h ≤ (m : ℝ) * I * (1 - ε) := by
    have hmul := mul_le_mul_of_nonneg_right hx_le_m (mul_pos hI h1ε_pos).le
    rw [div_mul_cancel₀ h (mul_pos hI h1ε_pos).ne', ← mul_assoc] at hmul; exact hmul
  have hδm_lt_ε : δ m < ε :=
    hM₀ m (Nat.cast_le.mp (((le_div_iff₀ (mul_pos hI h1ε_pos)).mpr (by linarith)).trans hx_le_m))
  have hm_div_le : (m : ℝ) / (1 - δ m) ≤ (1 / I + η) * h := by
    have hstep1 : (m : ℝ) / (1 - δ m) ≤ (x + 1) / (1 - ε) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg m) h1ε_pos (by linarith)).trans
        (div_le_div_of_nonneg_right hm_lt.le h1ε_pos.le)
    have hstep2 : (x + 1) / (1 - ε) = (1 / (I * (1 - ε) ^ 2)) * h + 1 / (1 - ε) := by
      dsimp only [x]; field_simp [hI.ne', h1ε_pos.ne']
    have h1ε_inv : 1 / (1 - ε) ≤ (η / 2) * h := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 / ((1 - ε) * η) ≤ h)
        (by positivity : 0 ≤ (1 - ε) * η / 2)
      rw [show ((1 - ε) * η / 2) * (2 / ((1 - ε) * η)) = 1 by field_simp [h1ε_pos.ne', hη.ne']]
        at hmul
      rw [div_le_iff₀' h1ε_pos]; linarith
    linarith [mul_le_mul_of_nonneg_right hcoef hh_pos.le]
  rw [supAvgDetectionDelayENNReal_def]
  exact iSup_le fun k ↦ (avgDetectionDelayENNReal_cusumStoppingTime_le_of_block_tail hm_ge_one
    ⟨hδ_nn m, hδm_lt_ε.trans hε_lt_one⟩ hZ_meas
    (hδ_tail hm_ge_one hh_pos hh_le_m (Nat.succ_pos k))).trans (ENNReal.ofReal_le_ofReal hm_div_le)
/-- **Lai–Tartakovsky asymptotic SADD upper bound (normalized real ratio form)**. -/
theorem eventually_supAvgDetectionDelay_div_log_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ arl_h : ℝ in atTop,
      supAvgDetectionDelay Pseq (cusumStoppingTime Z (Real.log arl_h)) / Real.log arl_h ≤
        1 / I + η := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_supAvgDetectionDelayENNReal_le hI hZ_meas hblock hη] with arl_h harl1 hle
  rw [div_le_iff₀ (Real.log_pos harl1), supAvgDetectionDelay_def]
  have hlog_nn : 0 ≤ Real.log arl_h := (Real.log_pos harl1).le
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 / I + η) * Real.log arl_h)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
/-- **Lai–Tartakovsky asymptotic SADD upper bound (`Filter.limsup` form)**. -/
theorem limsup_supAvgDetectionDelay_div_log_le : Filter.limsup (fun arl_h : ℝ ↦ ENNReal.ofReal
    (supAvgDetectionDelay Pseq (cusumStoppingTime Z (Real.log arl_h)) / Real.log arl_h)) atTop ≤
      ENNReal.ofReal (1 / I) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hη : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  refine (Filter.limsup_le_limsup ?_).trans_eq (Filter.limsup_const _)
  filter_upwards [eventually_supAvgDetectionDelay_div_log_le hI hZ_meas hblock hη] with arl_h hle
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq
    (by rw [ENNReal.ofReal_add (by positivity) hη.le, ENNReal.ofReal_coe_nnreal])
end LaiTartakovskyUpperBound
section LaiMinimaxLowerBound
private lemma measurableSet_eq_natCast {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (r : ℕ) :
    MeasurableSet {ω | τ ω = (r : WithTop ℕ)} := by
  have heq : {ω | τ ω = (r : WithTop ℕ)} =
      {ω | τ ω < (r : WithTop ℕ)}ᶜ ∩ {ω | (r : WithTop ℕ) < τ ω}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt]
    exact le_antisymm_iff.trans and_comm
  exact heq ▸ (measurableSet_lt hτ measurable_const).compl.inter
    (measurableSet_lt measurable_const hτ).compl
omit m0 in
private lemma mem_window_iff_exists_range {τ : Ω → WithTop ℕ} {ν M : ℕ} {ω : Ω} :
    ((ν : WithTop ℕ) < τ ω ∧ τ ω ≤ ((ν + M : ℕ) : WithTop ℕ)) ↔
      ∃ j ∈ Finset.range M, τ ω = ((ν + (j + 1) : ℕ) : WithTop ℕ) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨j, hj, hτω⟩ ↦ ?_⟩
  · cases hτω : τ ω with
    | top => exact absurd (top_le_iff.mp (hτω ▸ h2)) WithTop.coe_ne_top
    | coe r =>
      have hlt : ν < r := WithTop.coe_lt_coe.mp (natCast_eq_some ν ▸ hτω ▸ h1)
      have hle : r ≤ ν + M := WithTop.coe_le_coe.mp (natCast_eq_some (ν + M) ▸ hτω ▸ h2)
      exact ⟨r - ν - 1, Finset.mem_range.mpr (by omega), by rw [natCast_eq_some]; congr 1; omega⟩
  · have hjM : j < M := Finset.mem_range.mp hj
    rw [hτω]; exact ⟨Nat.cast_lt.mpr (by omega), Nat.cast_le.mpr (by omega)⟩
private lemma toENNReal_le_one_add_tsum_indicator (t : WithTop ℕ) :
    ENat.toENNReal t ≤ 1 + ∑' k : ℕ,
      ({s : WithTop ℕ | ((k + 1 : ℕ) : WithTop ℕ) < s}.indicator 1 t : ℝ≥0∞) := by
  cases t with
  | top =>
    have h1 : ∀ k : ℕ, ({s : WithTop ℕ | ((k + 1 : ℕ) : WithTop ℕ) < s}.indicator 1
        (⊤ : WithTop ℕ) : ℝ≥0∞) = 1 := fun _ ↦ Set.indicator_of_mem (WithTop.coe_lt_top _) 1
    rw [(tsum_congr h1).trans (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero), add_top]
    exact le_top
  | coe m =>
    cases m with
    | zero =>
      have h0 : ENat.toENNReal (WithTop.some 0) = 0 := (ENat.toENNReal_coe 0).trans Nat.cast_zero
      rw [h0]; exact zero_le
    | succ m =>
      have hsum : (m : ℝ≥0∞) ≤ ∑' k : ℕ, ({s : WithTop ℕ |
          ((k + 1 : ℕ) : WithTop ℕ) < s}.indicator 1 (WithTop.some (m + 1)) : ℝ≥0∞) := by
        refine (by simp : (m : ℝ≥0∞) = ∑ _k ∈ Finset.range m, (1 : ℝ≥0∞)).trans_le
          ((Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_le_tsum (Finset.range m)))
        have hmem : ((k + 1 : ℕ) : WithTop ℕ) < WithTop.some (m + 1) :=
          natCast_eq_some (k + 1) ▸
            WithTop.coe_lt_coe.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk))
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact ((ENat.toENNReal_coe (m + 1)).trans (by rw [Nat.cast_succ, add_comm])).trans_le
        (add_le_add_right hsum 1)
/-- **Pre-change ARL pigeonhole lemma**: for `ARL(τ) ≥ arl_h > 1` and `1 ≤ M`, some `ν ≥ 1` has
`Pinf {ν < τ} ≠ 0` and `Pinf {ν < τ ≤ ν + M} ≤ (2 * M / (arl_h - 1)) * Pinf {ν < τ}`. -/
theorem exists_changePoint_window_prob_le_of_arl_ge {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {τ : Ω → WithTop ℕ} {arl_h : ℝ} {M : ℕ} (harl : 1 < arl_h) (hM : 1 ≤ M) (hτ : Measurable τ)
    (h_arl_ge : ENNReal.ofReal arl_h ≤ avgRunLengthENNReal Pinf τ) :
    ∃ ν : ℕ, 1 ≤ ν ∧ Pinf {ω | (ν : WithTop ℕ) < τ ω} ≠ 0 ∧
      Pinf {ω | (ν : WithTop ℕ) < τ ω ∧ τ ω ≤ ((ν + M : ℕ) : WithTop ℕ)} ≤
        ENNReal.ofReal (2 * (M : ℝ) / (arl_h - 1)) * Pinf {ω | (ν : WithTop ℕ) < τ ω} := by
  let A : ℕ → Set Ω := fun ν ↦ {ω | (ν : WithTop ℕ) < τ ω}
  let W : ℕ → Set Ω := fun ν ↦ {ω | (ν : WithTop ℕ) < τ ω ∧ τ ω ≤ ((ν + M : ℕ) : WithTop ℕ)}
  have hA_meas : ∀ ν, MeasurableSet (A ν) := fun _ ↦ measurableSet_lt measurable_const hτ
  have harl_sum : ENNReal.ofReal (arl_h - 1) ≤ ∑' k : ℕ, Pinf (A (k + 1)) := by
    have hle : ENNReal.ofReal arl_h ≤ 1 + ∑' k : ℕ, Pinf (A (k + 1)) :=
      calc ENNReal.ofReal arl_h ≤ avgRunLengthENNReal Pinf τ := h_arl_ge
        _ ≤ ∫⁻ ω, (1 + ∑' k : ℕ, ((A (k + 1)).indicator (1 : Ω → ℝ≥0∞) ω)) ∂Pinf :=
            (avgRunLengthENNReal_def Pinf τ).trans_le
              (lintegral_mono fun ω ↦ toENNReal_le_one_add_tsum_indicator (τ ω))
        _ = 1 + ∑' k : ℕ, Pinf (A (k + 1)) := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_tsum (f := fun k a ↦ (A (k + 1)).indicator (1 : Ω → ℝ≥0∞) a)
                (fun k ↦ (measurable_const.indicator (hA_meas (k + 1))).aemeasurable)]
            simp_rw [lintegral_indicator_one (hA_meas _)]
    have hsplit : ENNReal.ofReal arl_h = 1 + ENNReal.ofReal (arl_h - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith), add_sub_cancel]
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (hsplit ▸ hle)
  have htsum_finset : ∀ n : ℕ, (∑' k : ℕ, ∑ j ∈ Finset.range n,
      Pinf {ω | τ ω = ((k + 1 + (j + 1) : ℕ) : WithTop ℕ)}) =
        ∑ j ∈ Finset.range n, ∑' k : ℕ,
          Pinf {ω | τ ω = ((k + 1 + (j + 1) : ℕ) : WithTop ℕ)} := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => simp_rw [Finset.sum_range_succ, tsum_add, ih]
  have hW_sum : (∑' k : ℕ, Pinf (W (k + 1))) ≤ (M : ℝ≥0∞) := by
    have hk_le : ∀ k : ℕ, Pinf (W (k + 1)) ≤ ∑ j ∈ Finset.range M,
        Pinf {ω | τ ω = ((k + 1 + (j + 1) : ℕ) : WithTop ℕ)} := fun k ↦
      (measure_mono fun ω hω ↦ by
        obtain ⟨j, hj, hτω⟩ := mem_window_iff_exists_range.mp hω
        exact Set.mem_iUnion₂.mpr ⟨j, hj, hτω⟩).trans (measure_biUnion_finset_le (Finset.range M) _)
    refine (tsum_le_tsum hk_le).trans ?_
    rw [htsum_finset M]
    refine (Finset.sum_le_sum fun j _ ↦ (?_ : _ ≤ (1 : ℝ≥0∞))).trans_eq (by simp)
    have hdisj : Pairwise (Disjoint on fun k : ℕ ↦
        {ω | τ ω = ((k + 1 + (j + 1) : ℕ) : WithTop ℕ)}) := fun k₁ k₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne <|
        Nat.add_right_cancel (Nat.add_right_cancel (Nat.cast_injective (h1.symm.trans h2)))
    rw [← measure_iUnion hdisj fun _ ↦ measurableSet_eq_natCast hτ _]; exact prob_le_one
  by_contra! hcontra
  let c : ℝ := 2 * (M : ℝ) / (arl_h - 1)
  have hpw : ∀ k : ℕ, ENNReal.ofReal c * Pinf (A (k + 1)) ≤ Pinf (W (k + 1)) := fun k ↦ by
    by_cases hk0 : Pinf (A (k + 1)) = 0
    · simp [hk0]
    · exact (hcontra (k + 1) (Nat.succ_pos k) hk0).le
  have hc_mul : ENNReal.ofReal c * ENNReal.ofReal (arl_h - 1) = ((2 * M : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (sub_pos.mpr harl).ne',
      ← Nat.cast_two, ← Nat.cast_mul, ENNReal.ofReal_natCast]
  have h2M : 2 * M ≤ M := Nat.cast_le.mp <|
    hc_mul.symm.trans_le <| (mul_le_mul_right harl_sum (ENNReal.ofReal c)).trans <|
      ENNReal.tsum_mul_left.symm.trans_le ((tsum_le_tsum hpw).trans hW_sum)
  omega
/-- **Non-asymptotic Lai minimax SADD lower bound (`ℝ≥0∞` form)** for any measurable `τ`. -/
theorem ofReal_le_supAvgDetectionDelayENNReal_of_arl_ge {Pinf : Measure Ω}
    [IsProbabilityMeasure Pinf] {Pseq : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pseq ν)]
    {Z : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {arl_h a η_M : ℝ} {M : ℕ}
    (harl : 1 < arl_h) (hM : 1 ≤ M) (hη_M : 0 ≤ η_M) (hτ : Measurable τ)
    (h_arl_ge : ENNReal.ofReal arl_h ≤ avgRunLengthENNReal Pinf τ)
    (hagree : ∀ ⦃ν : ℕ⦄, 1 ≤ ν →
      (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω} = Pinf {ω | (ν : WithTop ℕ) < τ ω})
    (hllr : ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ ⦃n : ℕ⦄, 1 ≤ n →
      (Pseq ν) {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ) ∧ llrWindowSum Z ν n ω < a} ≤
        ENNReal.ofReal (Real.exp a) * Pinf {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ)})
    (hmax_tail : ∀ ⦃ν : ℕ⦄, 1 ≤ ν →
      (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω ∧ a ≤ llrMaxWindow Z ν M ω} ≤
        ENNReal.ofReal η_M * (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω}) :
    ENNReal.ofReal ((M : ℝ) * (1 - η_M - Real.exp a * (2 * (M : ℝ) / (arl_h - 1)))) ≤
      supAvgDetectionDelayENNReal Pseq τ := by
  let p_err : ℝ := η_M + Real.exp a * (2 * (M : ℝ) / (arl_h - 1))
  rw [show 1 - η_M - Real.exp a * (2 * (M : ℝ) / (arl_h - 1)) = 1 - p_err by ring]
  by_cases hp : 1 ≤ p_err
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M) (by linarith))]
    exact zero_le
  · obtain ⟨ν, hν, hPinf_ne, hW_Pinf⟩ :=
      exists_changePoint_window_prob_le_of_arl_ge harl hM hτ h_arl_ge
    let A : Set Ω := {ω | (ν : WithTop ℕ) < τ ω}
    let W : Set Ω := {ω | (ν : WithTop ℕ) < τ ω ∧ τ ω ≤ ((ν + M : ℕ) : WithTop ℕ)}
    let G : Set Ω := {ω | ((ν + M : ℕ) : WithTop ℕ) < τ ω}
    have hA_eq : (Pseq ν) A = Pinf A := hagree hν
    have hPν_ne : (Pseq ν) A ≠ 0 := hA_eq.symm ▸ hPinf_ne
    have hdisj_F : (↑(Finset.range M) : Set ℕ).PairwiseDisjoint
        (fun j : ℕ ↦ {ω | τ ω = ((ν + (j + 1) : ℕ) : WithTop ℕ)}) := fun i _ j _ hij ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hij <|
        Nat.succ_injective (Nat.add_left_cancel (Nat.cast_injective (h1.symm.trans h2)))
    have hsum_Pinf : (∑ j ∈ Finset.range M,
        Pinf {ω | τ ω = ((ν + (j + 1) : ℕ) : WithTop ℕ)}) ≤ Pinf W := by
      rw [← measure_biUnion_finset hdisj_F fun j _ ↦ measurableSet_eq_natCast hτ _]
      refine measure_mono fun ω hω ↦ ?_
      obtain ⟨j, hj, hτω⟩ := Set.mem_iUnion₂.mp hω
      exact mem_window_iff_exists_range.mpr ⟨j, hj, hτω⟩
    have hc1 : 0 ≤ 2 * (M : ℝ) / (arl_h - 1) := div_nonneg (by positivity) (sub_pos.mpr harl).le
    have hW_Pν : (Pseq ν) W ≤ ENNReal.ofReal p_err * (Pseq ν) A := by
      have hcov : W ⊆ {ω | (ν : WithTop ℕ) < τ ω ∧ a ≤ llrMaxWindow Z ν M ω} ∪
          ⋃ j ∈ Finset.range M,
            {ω | τ ω = ((ν + (j + 1) : ℕ) : WithTop ℕ) ∧ llrWindowSum Z ν (j + 1) ω < a} := by
        intro ω hω
        by_cases ha_le : a ≤ llrMaxWindow Z ν M ω
        · exact Or.inl ⟨hω.1, ha_le⟩
        · obtain ⟨j, hj, hτω⟩ := mem_window_iff_exists_range.mp hω
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, hτω,
            (llrWindowSum_le_llrMaxWindow Z ν (Finset.mem_range.mp hj) ω).trans_lt
              (not_le.mp ha_le)⟩)
      have hub := measure_biUnion_finset_le (μ := Pseq ν) (Finset.range M)
        (fun j ↦ {ω | τ ω = ((ν + (j + 1) : ℕ) : WithTop ℕ) ∧ llrWindowSum Z ν (j + 1) ω < a})
      calc (Pseq ν) W
          ≤ (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω ∧ a ≤ llrMaxWindow Z ν M ω} +
              ∑ j ∈ Finset.range M, (Pseq ν) {ω | τ ω = ((ν + (j + 1) : ℕ) : WithTop ℕ) ∧
                llrWindowSum Z ν (j + 1) ω < a} :=
            (measure_mono hcov).trans ((measure_union_le _ _).trans (by gcongr))
        _ ≤ ENNReal.ofReal η_M * (Pseq ν) A + ENNReal.ofReal (Real.exp a) *
              ∑ j ∈ Finset.range M, Pinf {ω | τ ω = ((ν + (j + 1) : ℕ) : WithTop ℕ)} := by
            rw [Finset.mul_sum]
            exact add_le_add (hmax_tail hν) (Finset.sum_le_sum fun j _ ↦ hllr hν (Nat.succ_pos j))
        _ ≤ ENNReal.ofReal η_M * (Pseq ν) A + ENNReal.ofReal (Real.exp a) *
              (ENNReal.ofReal (2 * (M : ℝ) / (arl_h - 1)) * (Pseq ν) A) := by
            gcongr; exact hsum_Pinf.trans (hA_eq ▸ hW_Pinf)
        _ = ENNReal.ofReal p_err * (Pseq ν) A := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg a), ← add_mul,
              ← ENNReal.ofReal_add hη_M (mul_nonneg (Real.exp_nonneg a) hc1)]
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hτ
    have hG_meas : MeasurableSet G := measurableSet_lt measurable_const hτ
    have hQW_le : ((Pseq ν)[|A]) W ≤ ENNReal.ofReal p_err := by
      have hsub : W ⊆ A := fun _ h ↦ h.1
      rw [cond_apply hA_meas, Set.inter_eq_right.mpr hsub]
      exact (mul_le_mul_right hW_Pν ((Pseq ν) A)⁻¹).trans_eq <| by
        rw [← mul_assoc, mul_comm _ (ENNReal.ofReal p_err), mul_assoc,
          ENNReal.inv_mul_cancel hPν_ne (measure_ne_top _ _), mul_one]
    have hQG_ge : ENNReal.ofReal (1 - p_err) ≤ ((Pseq ν)[|A]) G := by
      have hdisj_WG : Disjoint W G := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
      have hunion_WG : W ∪ G = A := by
        ext ω; simp only [W, G, A, Set.mem_union, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.left fun h2 ↦ (Nat.cast_le.mpr (Nat.le_add_right ν M)).trans_lt
          h2, fun hA ↦ (le_or_gt (τ ω) ((ν + M : ℕ) : WithTop ℕ)).imp (fun hle ↦ ⟨hA, hle⟩) id⟩
      have hsum_WG : ((Pseq ν)[|A]) W + ((Pseq ν)[|A]) G = 1 := by
        rw [← measure_union hdisj_WG hG_meas, hunion_WG, cond_apply hA_meas, Set.inter_self,
          ENNReal.inv_mul_cancel hPν_ne (measure_ne_top _ _)]
      rw [ENNReal.ofReal_sub 1 (add_nonneg hη_M (mul_nonneg (Real.exp_nonneg a) hc1)),
        ENNReal.ofReal_one]
      exact tsub_le_iff_left.mpr (hsum_WG ▸ add_le_add_left hQW_le _)
    have hmarkov : (M : ℝ≥0∞) * ((Pseq ν)[|A]) G ≤ avgDetectionDelayENNReal (Pseq ν) τ ν := by
      rw [avgDetectionDelayENNReal_def, ← lintegral_indicator_one hG_meas,
        ← lintegral_const_mul' (M : ℝ≥0∞) _ (ENNReal.natCast_ne_top M)]
      refine lintegral_mono fun ω ↦ ?_
      by_cases hω : ω ∈ G
      · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        cases hτω : τ ω with
        | top =>
          have htop : ((⊤ : WithTop ℕ) - (ν : WithTop ℕ) : ℕ∞) = (⊤ : ℕ∞) := by
            rw [natCast_eq_some]; exact WithTop.top_sub_coe
          rw [htop, ENat.toENNReal_top]; exact le_top
        | coe k =>
          have hlt : ν + M < k := WithTop.coe_lt_coe.mp (natCast_eq_some (ν + M) ▸ hτω ▸ hω)
          rw [toENNReal_some_sub_natCast]; exact Nat.cast_le.mpr (by omega)
      · simp [Set.indicator_of_notMem hω]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
    exact (mul_le_mul_right hQG_ge (M : ℝ≥0∞)).trans
      (hmarkov.trans (avgDetectionDelayENNReal_le_supAvgDetectionDelayENNReal hν))
section AsymptoticEquivalence
variable {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
  {Pseq : ℕ → Measure Ω} [∀ ν, IsProbabilityMeasure (Pseq ν)]
  {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ} {I : ℝ} (hI : 0 < I)
  (hagree : ∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ → ∀ ⦃ν : ℕ⦄, 1 ≤ ν →
    (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω} = Pinf {ω | (ν : WithTop ℕ) < τ ω})
  (hllr : ∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ → ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ ⦃n : ℕ⦄, 1 ≤ n →
    ∀ a : ℝ, (Pseq ν) {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ) ∧ llrWindowSum Z ν n ω < a} ≤
      ENNReal.ofReal (Real.exp a) * Pinf {ω | τ ω = ((ν + n : ℕ) : WithTop ℕ)})
  (hcond2 : ∀ ε > 0, ∃ η_up : ℕ → ℝ, (∀ M, 0 ≤ η_up M) ∧ Tendsto η_up atTop (𝓝 0) ∧
    ∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ → ∀ ⦃M : ℕ⦄, 1 ≤ M → ∀ ⦃ν : ℕ⦄, 1 ≤ ν →
      (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω ∧ (1 + ε) * I * (M : ℝ) ≤ llrMaxWindow Z ν M ω} ≤
        ENNReal.ofReal (η_up M) * (Pseq ν) {ω | (ν : WithTop ℕ) < τ ω})
include hI hagree hllr hcond2
/-- **Lai asymptotic minimax SADD lower bound (`ℝ≥0∞` eventual form)** over `ℱ`-stopping times. -/
theorem eventually_le_inf_supAvgDetectionDelayENNReal {η : ℝ} (hη : 0 < η) :
    ∀ᶠ arl_h : ℝ in atTop, ∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ →
      ENNReal.ofReal arl_h ≤ avgRunLengthENNReal Pinf τ →
      ENNReal.ofReal ((1 / I - η) * Real.log arl_h) ≤ supAvgDetectionDelayENNReal Pseq τ := by
  let ε : ℝ := min (1 / 8) (I * η / 8)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨hε_le, hε_Iη⟩ : ε ≤ 1 / 8 ∧ ε ≤ I * η / 8 := ⟨min_le_left _ _, min_le_right _ _⟩
  obtain ⟨h1ε_pos, h1pε_pos, h12ε_pos⟩ : 0 < 1 - ε ∧ 0 < 1 + ε ∧ 0 < 1 - 2 * ε :=
    ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨η_up, hη_nn, hη_lim, hη_tail⟩ := hcond2 ε hε_pos
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((tendsto_order.mp hη_lim).2 ε hε_pos)
  let cM : ℝ := ((M₀ + 1 : ℕ) : ℝ) * ((1 + ε) * I) / (1 - ε)
  let H₀ : ℝ := 1 + cM + 16 / (I * ε ^ 3) + 2 / η
  filter_upwards [eventually_ge_atTop (max (2 : ℝ) (Real.exp H₀))] with arl_h harl τ hτ h_arl_ge
  have harl2 : 2 ≤ arl_h := (le_max_left _ _).trans harl
  let h : ℝ := Real.log arl_h
  have hH₀_le : H₀ ≤ h := (Real.log_exp H₀).symm.trans_le
    (Real.log_le_log (Real.exp_pos H₀) ((le_max_right _ _).trans harl))
  obtain ⟨hcM_nn, h16_nn, h2η_nn⟩ : 0 ≤ cM ∧ 0 ≤ 16 / (I * ε ^ 3) ∧ 0 ≤ 2 / η :=
    ⟨by positivity, by positivity, by positivity⟩
  have hh_pos : 0 < h := by linarith
  let x : ℝ := (1 - ε) * h / ((1 + ε) * I)
  have hx_pos : 0 < x := div_pos (mul_pos h1ε_pos hh_pos) (mul_pos h1pε_pos hI)
  have hx_ge : ((M₀ + 1 : ℕ) : ℝ) ≤ x := by
    have hlhs : (1 - ε) * cM / ((1 + ε) * I) = ((M₀ + 1 : ℕ) : ℝ) := by
      dsimp only [cM]; field_simp [h1ε_pos.ne', h1pε_pos.ne', hI.ne']
    exact hlhs ▸ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : cM ≤ h) h1ε_pos.le) (mul_pos h1pε_pos hI).le
  let M : ℕ := Nat.floor x
  have hM_ge_succ : M₀ + 1 ≤ M := Nat.le_floor hx_ge
  obtain ⟨hM_ge_one, hM_le_x, hx_lt_M⟩ : 1 ≤ M ∧ (M : ℝ) ≤ x ∧ x - 1 < (M : ℝ) :=
    ⟨by omega, Nat.floor_le hx_pos.le, Nat.sub_one_lt_floor x⟩
  have hη_lt_ε : η_up M < ε := hM₀ M (by omega)
  let a : ℝ := (1 + ε) * I * (M : ℝ)
  have ha_le : a ≤ (1 - ε) * h := by
    have hrhs : (1 + ε) * I * x = (1 - ε) * h := by
      dsimp only [x]; field_simp [h1pε_pos.ne', hI.ne']
    exact hrhs ▸ mul_le_mul_of_nonneg_left hM_le_x (mul_pos h1pε_pos hI).le
  have herr2_le : Real.exp a * (2 * (M : ℝ) / (arl_h - 1)) ≤ ε := by
    have hx_le_hI : x ≤ h / I := by
      dsimp only [x]; rw [div_le_div_iff₀ (mul_pos h1pε_pos hI) hI]; nlinarith [mul_pos hh_pos hI]
    have hfrac : 2 * (M : ℝ) / (arl_h - 1) ≤ 4 * (h / I) / arl_h :=
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right
          (by linarith [hM_le_x.trans hx_le_hI] : 2 * (M : ℝ) ≤ 2 * (h / I))
          (by positivity : 0 ≤ arl_h / 2))).trans_eq (by ring)
    have hexp_prod : Real.exp ((1 - ε) * h) * Real.exp (ε * h) = arl_h := by
      rw [← Real.exp_add, show (1 - ε) * h + ε * h = h by ring, Real.exp_log (by linarith)]
    have hquad : (ε * h / 2) ^ 2 ≤ Real.exp (ε * h) :=
      (pow_le_pow_left₀ (by positivity)
        ((by linarith : ε * h / 2 ≤ ε * h / 2 + 1).trans (Real.add_one_le_exp (ε * h / 2)))
        2).trans_eq (by rw [sq, ← Real.exp_add, add_halves])
    have h4hI : 4 * (h / I) ≤ ε * (ε * h / 2) ^ 2 := by
      have h16 : 16 ≤ h * (I * ε ^ 3) := (div_le_iff₀ (by positivity)).mp (by linarith)
      rw [mul_div_assoc', div_le_iff₀ hI]; nlinarith [mul_le_mul_of_nonneg_right h16 hh_pos.le]
    refine le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_right
      (mul_le_mul (Real.exp_le_exp.mpr ha_le) hfrac
        (div_nonneg (by positivity) (by linarith)) (Real.exp_nonneg _))
      (Real.exp_nonneg _)).trans ?_) (Real.exp_pos (ε * h))
    rw [show Real.exp ((1 - ε) * h) * (4 * (h / I) / arl_h) * Real.exp (ε * h) =
      (Real.exp ((1 - ε) * h) * Real.exp (ε * h)) * (4 * (h / I) / arl_h) by ring,
      hexp_prod, mul_div_cancel₀ _ (by linarith)]
    exact h4hI.trans (mul_le_mul_of_nonneg_left hquad hε_pos.le)
  have hmain_alg : (1 / I - η) * h ≤
      (M : ℝ) * (1 - η_up M - Real.exp a * (2 * (M : ℝ) / (arl_h - 1))) := by
    have hrat : (1 / I - η / 2) * h ≤ x * (1 - 2 * ε) := by
      have hpoly : (1 - 4 * ε) * (1 + ε) ≤ (1 - ε) * (1 - 2 * ε) := by nlinarith [sq_nonneg ε]
      have h4εI : 4 * ε / I ≤ η / 2 := by rw [div_le_iff₀ hI]; linarith
      calc (1 / I - η / 2) * h ≤ ((1 - 4 * ε) / I) * h :=
            mul_le_mul_of_nonneg_right (by rw [sub_div]; linarith) hh_pos.le
        _ = ((1 - 4 * ε) * (1 + ε)) * h / ((1 + ε) * I) := by field_simp [h1pε_pos.ne', hI.ne']
        _ ≤ ((1 - ε) * (1 - 2 * ε)) * h / ((1 + ε) * I) := by gcongr
        _ = x * (1 - 2 * ε) := by dsimp only [x]; ring
    have hηh_one : 1 ≤ (η / 2) * h := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 / η ≤ h) hη.le
      rw [mul_div_cancel₀ _ hη.ne'] at hmul; linarith
    exact (by linarith : (1 / I - η) * h ≤ (x - 1) * (1 - 2 * ε)).trans
      ((mul_le_mul_of_nonneg_right hx_lt_M.le h12ε_pos.le).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)))
  exact (ENNReal.ofReal_le_ofReal hmain_alg).trans
    (ofReal_le_supAvgDetectionDelayENNReal_of_arl_ge (by linarith) hM_ge_one (hη_nn M)
      hτ.measurable' h_arl_ge (hagree hτ) (fun _ hν _ hn ↦ hllr hτ hν hn a) (hη_tail hτ hM_ge_one))
/-- **Lai asymptotic minimax SADD lower bound (normalized real ratio form)**. -/
theorem eventually_le_inf_supAvgDetectionDelay_div_log {η : ℝ} (hη : 0 < η) :
    ∀ᶠ arl_h : ℝ in atTop, ∀ ⦃τ : Ω → WithTop ℕ⦄, IsStoppingTime ℱ τ →
      ENNReal.ofReal arl_h ≤ avgRunLengthENNReal Pinf τ →
      supAvgDetectionDelayENNReal Pseq τ ≠ ⊤ →
      1 / I - η ≤ supAvgDetectionDelay Pseq τ / Real.log arl_h := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    eventually_le_inf_supAvgDetectionDelayENNReal hI hagree hllr hcond2 hη] with
      arl_h harl1 hlow τ hτ h_arl_ge hfin
  have hlog_pos : 0 < Real.log arl_h := Real.log_pos harl1
  rw [le_div_iff₀ hlog_pos]
  by_cases hsign : 0 ≤ 1 / I - η
  · rw [supAvgDetectionDelay_def]
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hsign hlog_pos.le)] using
      ENNReal.toReal_mono hfin (hlow hτ h_arl_ge)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hsign)) hlog_pos.le).trans
      (supAvgDetectionDelay_nonneg Pseq τ)
/-- **Exact asymptotic SADD limit for the calibrated CUSUM stopping time**:
`supAvgDetectionDelay Pseq (cusumStoppingTime Z (Real.log arl_h)) / Real.log arl_h → 1 / I`. -/
theorem tendsto_supAvgDetectionDelay_cusumStoppingTime_div_log
    (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ_int : ∀ n, Integrable (fun ω ↦ Real.exp (Z n ω)) Pinf)
    (hZ_cond : ∀ n, Pinf[fun ω ↦ Real.exp (Z n ω) | ℱ n] ≤ᵐ[Pinf] 1)
    (hblock : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℕ → ℝ, (∀ m, 0 ≤ δ m) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ ⦃h : ℝ⦄, 0 < h → h ≤ (m : ℝ) * I * (1 - ε) →
        ∀ ⦃ν : ℕ⦄, 1 ≤ ν → ∀ r : ℕ,
          (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω ∧
              llrWindowSum Z (ν + r * m) m ω < h} ≤
            ENNReal.ofReal (δ m) *
              (Pseq ν) {ω | ((ν + r * m : ℕ) : WithTop ℕ) < cusumStoppingTime Z h ω}) :
    Tendsto (fun arl_h : ℝ ↦
      supAvgDetectionDelay Pseq (cusumStoppingTime Z (Real.log arl_h)) / Real.log arl_h)
      atTop (𝓝 (1 / I)) := by
  have hZ0 : ∀ n, Measurable (Z n) := fun n ↦ (hZ_meas n).measurable.mono (ℱ.le (n + 1)) le_rfl
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_le_inf_supAvgDetectionDelay_div_log
      hI hagree hllr hcond2 (by linarith : 0 < (1 / I - a) / 2),
      eventually_supAvgDetectionDelayENNReal_le hI hZ0 hblock zero_lt_one] with
        arl_h harl1 hlow hup
    linarith [hlow (isStoppingTime_cusumStoppingTime hZ_meas (Real.log arl_h))
      (arl_cusumStoppingTime_log_ge harl1 hZ_meas hZ_int hZ_cond)
      (hup.trans_lt ENNReal.ofReal_lt_top).ne]
  · filter_upwards [eventually_supAvgDetectionDelay_div_log_le hI hZ0 hblock
      (by linarith : 0 < (b - 1 / I) / 2)] with arl_h hup
    linarith
end AsymptoticEquivalence
end LaiMinimaxLowerBound
end AsymptoticSADD
end Papers.arxiv_2101_01466
end
