module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13497.DelayedCoupling
public import Papers.arxiv_2110_13497.MartingaleLimits

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import Papers.arxiv_2110_13497.ClassicalCLT
import Papers.arxiv_2110_13497.LastStepCore

/-!
# Full-Memory Delayed ERW Scale-Mixture CLTs and Memory-Profile Transfers

This module establishes the full-memory scale-mixture central limit theorems for delayed elephant
random walks and the unified distributional transfer lemmas for the initial-segment (`initMem`)
and initial-plus-last (`initLastMem`) memory profiles:

* `IsDelayedERWWithMemory.sq_isZeroIndicator`: the squared steps `X k ^ 2` of any delayed ERW with
  parameters `(p, q, r)` form a `{0, 1}`-valued delayed ERW with parameters `(1 - r, 0, r)`.
* `tendstoInDistribution_delayed_fullMem_subcrit` and
  `tendstoInDistribution_delayed_fullMem_crit`: full-memory delayed ERW scale-mixture CLTs in the
  subcritical (`0 < p < 3 * q`, `r < 1`) and critical (`p = 3 * q`, `r < 1`) regimes.
* `tendstoInDistribution_of_initMem_delayed_transfer` and
  `tendstoInDistribution_of_initLastMem_delayed_transfer`: unified `L²`-remainder transfer lemmas
  carrying full-memory distributional limits to `initMem (m n)` and `initLastMem (m n)` triangular
  arrays.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: Zero-Indicator Squaring and General Helpers -/

section Helpers

/-- The squared steps `X k ^ 2` of any delayed ERW with parameters `(p, q, r)` form a delayed
ERW with parameters `(1 - r, 0, r)` on the same filtration and memory profile. -/
theorem IsDelayedERWWithMemory.sq_isZeroIndicator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {p q r : ℝ}
    {mem : ℕ → Finset ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsDelayedERWWithMemory p q r mem ℱ X P) :
    IsDelayedERWWithMemory (1 - r) 0 r mem ℱ (fun k ω ↦ X k ω ^ 2) P where
  hp := by linarith [h.hp, h.hq, h.hpqr]
  hq := le_rfl
  hr := h.hr
  hpqr := by ring
  mem_subset := h.mem_subset
  mem_nonempty := h.mem_nonempty
  adapted k := (h.adapted k).pow 2
  ae_values k := (h.ae_values k).mono fun ω hω ↦ by
    rcases hω with h1 | h1 | h1 <;> norm_num [h1]
  integral_zero := by rw [h.integral_sq_zero]; linarith [h.hpqr]
  integral_sq_zero := by
    rw [integral_congr_ae (h.ae_step_sq_sq 0), h.integral_sq_zero]; linarith [h.hpqr]
  condExp_step k hk := (h.condExp_step_sq k hk).mono fun ω hω ↦ by
    have hpq : p + q = 1 - r := by linarith [h.hpqr]
    rw [hω, hpq]; ring
  condExp_step_sq k hk := by
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ mem k, (X j ω ^ 2) ^ 2 = X j ω ^ 2 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ h.ae_step_sq_sq j
    have hpq : p + q = 1 - r := by linarith [h.hpqr]
    filter_upwards [condExp_congr_ae (h.ae_step_sq_sq k), h.condExp_step_sq k hk, hall]
      with ω h1 h2 h3
    rw [h1, h2, hpq, Finset.sum_congr rfl fun j hj ↦ (h3 j hj).symm]; ring

/-- Congruence along a filter for convergence in distribution. -/
lemma tendstoInDistribution_congr_eventually
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} {X Y : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X l Z P P')
    (hY : ∀ i, AEMeasurable (Y i) (P i))
    (heq : ∀ᶠ i in l, Y i =ᵐ[P i] X i) :
    TendstoInDistribution Y l Z P P' where
  forall_aemeasurable := hY
  aemeasurable_limit := hXZ.aemeasurable_limit
  tendsto := hXZ.tendsto.congr' <| heq.mono fun _ hi ↦
    Subtype.ext (Measure.map_congr hi.symm)

/-- Transfer of `TendstoInDistribution` across identically distributed sequences. -/
private lemma tendstoInDistribution_of_identDistrib
    {ι Ω' : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)]
    {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} {X : (i : ι) → Ω₁ i → ℝ} {Y : (i : ι) → Ω₂ i → ℝ} {Z : Ω' → ℝ}
    (hid : ∀ i, IdentDistrib (X i) (Y i) (P₁ i) (P₂ i))
    (hY : TendstoInDistribution Y l Z P₂ P') :
    TendstoInDistribution X l Z P₁ P' where
  forall_aemeasurable i := (hid i).aemeasurable_fst
  aemeasurable_limit := hY.aemeasurable_limit
  tendsto := hY.tendsto.congr fun i ↦ Subtype.ext (hid i).map_eq.symm

/-- Chebyshev/Markov bound: `L²` convergence to `0` implies convergence in probability to `0`. -/
lemma tendsto_probReal_ge_zero_of_integral_sq_tendsto_zero
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → ℝ}
    (hW_meas : ∀ n, Measurable (W n))
    (hW_lp : ∀ n, MemLp (W n) 2 (P n))
    (hL2 : Tendsto (fun n ↦ ∫ ω, W n ω ^ 2 ∂P n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖W n ω‖}) atTop (𝓝 0) := by
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using hL2.div_const (ε ^ 2))
  let s : Set (Ω n) := {ω | ε ≤ ‖W n ω‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const (hW_meas n).norm
  have hmul : ε ^ 2 * (P n).real s ≤ ∫ ω, W n ω ^ 2 ∂P n := by
    have h1 : ε ^ 2 * (P n).real s = ∫ _ω in s, ε ^ 2 ∂P n := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ _ω in s, ε ^ 2 ∂P n ≤ ∫ ω in s, W n ω ^ 2 ∂P n := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (P n) s))
        (hW_lp n).integrable_sq.integrableOn hs fun ω hω ↦ ?_
      have habs : ε ≤ |W n ω| := by simpa [s, Real.norm_eq_abs] using hω
      rw [← sq_abs (W n ω)]
      nlinarith [abs_nonneg (W n ω)]
    have h3 : ∫ ω in s, W n ω ^ 2 ∂P n ≤ ∫ ω, W n ω ^ 2 ∂P n :=
      setIntegral_le_integral (hW_lp n).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith
  exact (le_div_iff₀ hε2).mpr (by linarith)

/-- Any convergent real sequence is bounded above by a nonnegative constant. -/
private lemma exists_nonneg_bound_of_tendsto_div {u f : ℕ → ℝ} {L : ℝ}
    (hu0 : u 0 = 0) (hf_pos : ∀ k, 1 ≤ k → 0 < f k)
    (hlim : Tendsto (fun k ↦ u k / f k ^ 2) atTop (𝓝 L)) :
    ∃ C, 0 ≤ C ∧ ∀ k, u k ≤ C * f k ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := hlim.isBoundedUnder_le
  rw [eventually_map, eventually_atTop] at hC₀
  obtain ⟨N, hN⟩ := hC₀
  let S : Finset ℝ := insert (max C₀ 0) ((Finset.range N).image fun k ↦ u k / f k ^ 2)
  have hS : S.Nonempty := ⟨max C₀ 0, Finset.mem_insert_self _ _⟩
  refine ⟨S.max' hS, (le_max_right C₀ 0).trans (Finset.le_max' S _ (Finset.mem_insert_self _ _)),
    fun k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hu0]
    exact mul_nonneg ((le_max_right C₀ 0).trans (Finset.le_max' S _ (Finset.mem_insert_self _ _)))
      (sq_nonneg _)
  · have hfk : 0 < f k ^ 2 := sq_pos_of_pos (hf_pos k hk)
    refine (div_le_iff₀ hfk).mp ?_
    by_cases hkN : N ≤ k
    · exact (hN k hkN).trans
        ((le_max_left C₀ 0).trans (Finset.le_max' S _ (Finset.mem_insert_self _ _)))
    · push Not at hkN
      exact Finset.le_max' S _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkN, rfl⟩))

/-- First-moment asymptotic `E[N_m^*] / m ^ (1 - r) → 1 / Γ(1 - r)` under full memory (`r < 1`). -/
private lemma tendsto_integral_nonZeroCount_div_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {p q r : ℝ}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) ^ (1 - r))
      atTop (𝓝 (1 / Real.Gamma (1 - r))) := by
  have h1 := (tendsto_gamma_add_div_gamma_mul_rpow (1 - r)).div_const (Real.Gamma (1 - r))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_nonZeroCount_fullMem h hr1 hm, show (m : ℝ) + 1 - r = (m : ℝ) + (1 - r) by ring]
  field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']

/-- Almost-sure convergence of `natNonZeroCount (X₁ ^ 2) m / m ^ (1 - r)` to
`nonZeroLimit r ℱ₁ X₁ P₁ / Γ(2 - r)`. -/
private lemma ae_tendsto_natNonZeroCount_sq {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁}
    {p q r : ℝ} {ℱ₁ : Filtration ℕ mΩ₁} {X₁ : ℕ → Ω₁ → ℝ} {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁]
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁) (hr1 : r < 1) :
    ∀ᵐ ω₁ ∂P₁, Tendsto
      (fun m ↦ (natNonZeroCount (fun k ω ↦ X₁ k ω ^ 2) m ω₁ : ℝ) / (m : ℝ) ^ (1 - r))
      atTop (𝓝 (nonZeroLimit r ℱ₁ X₁ P₁ ω₁ / Real.Gamma (2 - r))) := by
  have hall : ∀ᵐ ω₁ ∂P₁, ∀ k : ℕ, X₁ k ω₁ = 1 ∨ X₁ k ω₁ = -1 ∨ X₁ k ω₁ = 0 :=
    ae_all_iff.mpr fun k ↦ h₁.ae_values k
  filter_upwards [ae_tendsto_nonZeroLimit h₁ hr1, hall] with ω₁ hlim hval
  refine hlim.congr fun m ↦ ?_
  have hI01 : ∀ j < m, X₁ j ω₁ ^ 2 = 0 ∨ X₁ j ω₁ ^ 2 = 1 := fun j _ ↦ by
    rcases hval j with h1 | h1 | h1 <;> norm_num [h1]
  have hcnt := natNonZeroCount_cast_eq_of_zero_one (fun k ω ↦ X₁ k ω ^ 2) hI01
  have hnz : nonZeroCount (fun k ω ↦ X₁ k ω ^ 2) m ω₁ = nonZeroCount X₁ m ω₁ := by
    rw [nonZeroCount_def, nonZeroCount_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hval j with h1 | h1 | h1 <;> norm_num [h1]
  rw [hcnt, hnz]

end Helpers

/-! ## Section 2: Full-Memory Delayed ERW Scale-Mixture CLTs -/

section FullMemDelayedCLT

/-- **Subcritical full-memory delayed ERW scale-mixture CLT**: for `0 ≤ r < 1` and `0 < p < 3 * q`,
`S_m / m ^ ((1 - r) / 2)` converges in distribution to `√(Y / Γ(2 - r)) * Z`, where
`Y = nonZeroLimit r ℱ₁ X₁ P₁` and `Z ~ N(0, (p + q) / (3 * q - p))` are independent. -/
theorem tendstoInDistribution_delayed_fullMem_subcrit
    {Ω Ω₁ Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ₁ : MeasurableSpace Ω₁}
    {mΩ' : MeasurableSpace Ω'}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {ℱ₁ : Filtration ℕ mΩ₁}
    {X : ℕ → Ω → ℝ} {X₁ : ℕ → Ω₁ → ℝ} {Z : Ω' → ℝ}
    {P : Measure Ω} {P₁ : Measure Ω₁} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P']
    (hr1 : r < 1) (hp0 : 0 < p) (hsub : p < 3 * q)
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P)
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁)
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(p + q) / (3 * q - p),
        div_nonneg (by linarith [h.hp, h.hq]) (by linarith)⟩) P') :
    TendstoInDistribution
      (fun m ω ↦ partialSum X m ω / (m : ℝ) ^ ((1 - r) / 2))
      atTop
      (fun (ω : Ω₁ × Ω') ↦
        Real.sqrt (nonZeroLimit r ℱ₁ X₁ P₁ ω.1 / Real.Gamma (2 - r)) * Z ω.2)
      (fun _ ↦ P) (P₁.prod P') := by
  have hpq : 0 < p + q := by linarith [h.hpqr]
  let p' : ℝ := p / (p + q)
  have hp'0 : 0 < p' := div_pos hp0 hpq
  have hp'34 : p' < 3 / 4 := by
    rw [show p' = p / (p + q) from rfl, div_lt_div_iff₀ hpq (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hp'1 : p' ≤ 1 := by linarith
  obtain ⟨Ω₂, mΩ₂, P₂, _, ℱ₂, Y, h₂⟩ := exists_isERWWithMemory p' hp'0.le hp'1
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  let I : ℕ → Ω₁ → ℝ := fun k ω ↦ X₁ k ω ^ 2
  have hI : IsDelayedERWWithMemory (1 - r) 0 r fullMem ℱ₁ I P₁ := h₁.sq_isZeroIndicator
  have hW_nn : 0 ≤ᵐ[P₁] fun ω₁ ↦ nonZeroLimit r ℱ₁ X₁ P₁ ω₁ / Real.Gamma (2 - r) :=
    (ae_nonneg_nonZeroLimit h₁ hr1).mono fun ω₁ hω ↦
      div_nonneg hω (Real.Gamma_pos_of_pos (by linarith)).le
  have hb_top : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 - r)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - r)).comp tendsto_natCast_atTop_atTop
  have hfg : ∀ w : ℝ, ∀ k : ℕ → ℕ,
      Tendsto (fun m ↦ (k m : ℝ) / (m : ℝ) ^ (1 - r)) atTop (𝓝 w) →
      Tendsto (fun m ↦ Real.sqrt (k m : ℝ) / (m : ℝ) ^ ((1 - r) / 2)) atTop (𝓝 (Real.sqrt w)) := by
    intro w k hk
    refine ((Real.continuous_sqrt.tendsto w).comp hk).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_eq_rpow ((m : ℝ) ^ (1 - r)),
      ← Real.rpow_mul hm_pos.le]
    congr 2; ring
  have hv_eq : NNReal.mk (1 / (3 - 4 * p')) (div_nonneg zero_le_one (by linarith)) =
      ⟨(p + q) / (3 * q - p), div_nonneg (by linarith [h.hp, h.hq]) (by linarith)⟩ := by
    apply Subtype.ext
    change 1 / (3 - 4 * (p / (p + q))) = (p + q) / (3 * q - p)
    have hden' : 3 - 4 * (p / (p + q)) = (3 * q - p) / (p + q) := by
      field_simp [hpq.ne']; ring
    rw [hden', one_div_div]
  have hS_clt := hv_eq ▸ tendstoInDistribution_erw_subcrit_id h₂ hp'0 hp'34
  have hS_L2 : ∃ C, 0 ≤ C ∧ ∀ k, ∫ ω₂, partialSum Y k ω₂ ^ 2 ∂P₂ ≤ C * Real.sqrt (k : ℝ) ^ 2 := by
    have hlim := tendsto_integral_partialSum_sq_div_rpow_subcrit h₂ (by linarith) (by linarith)
      (by norm_num)
    exact exists_nonneg_bound_of_tendsto_div (by simp)
      (fun k hk ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (hlim.congr' (by
        filter_upwards [eventually_ge_atTop 1] with k _
        rw [Real.sq_sqrt (Nat.cast_nonneg _), sub_zero, Real.rpow_one]))
  have hmix := tendstoInDistribution_randomIndex_scaleMixture
    (N := natNonZeroCount I)
    (W := fun ω₁ ↦ nonZeroLimit r ℱ₁ X₁ P₁ ω₁ / Real.Gamma (2 - r))
    (b := fun m ↦ (m : ℝ) ^ (1 - r))
    (c := fun m ↦ (m : ℝ) ^ ((1 - r) / 2))
    (f := fun k ↦ Real.sqrt (k : ℝ))
    (g := Real.sqrt)
    (S := partialSum Y)
    (measurable_natNonZeroCount hI) hW_nn hb_top (ae_tendsto_natNonZeroCount_sq h₁ hr1)
    (by simp) (fun k hk ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    ((eventually_ge_atTop 1).mono fun m hm ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
    Real.sqrt_zero (fun w _ k hk ↦ hfg w k hk)
    (fun k hk ↦ by simpa only [Real.sqrt_zero] using hfg 0 k hk)
    (fun k ↦ ((h₂.stronglyMeasurable_partialSum k).mono (ℱ₂.le k)).measurable)
    (fun k ↦ h₂.memLp_partialSum k 2) hS_clt hS_L2 hZ
  refine tendstoInDistribution_of_identDistrib (fun m ↦ ?_) hmix
  exact (identDistrib_partialSum_coupledStep hpq h hI h₂ m).comp
    (measurable_id.div_const ((m : ℝ) ^ ((1 - r) / 2)))

/-- **Critical full-memory delayed ERW scale-mixture CLT**: for `0 ≤ r < 1` and `p = 3 * q`,
`S_m / √(m ^ (1 - r) * log m)` converges in distribution to `√((1 - r) * (Y / Γ(2 - r))) * Z`,
where `Y = nonZeroLimit r ℱ₁ X₁ P₁` and `Z ~ N(0, 1)` are independent. -/
theorem tendstoInDistribution_delayed_fullMem_crit
    {Ω Ω₁ Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ₁ : MeasurableSpace Ω₁}
    {mΩ' : MeasurableSpace Ω'}
    {p q r : ℝ} {ℱ : Filtration ℕ mΩ} {ℱ₁ : Filtration ℕ mΩ₁}
    {X : ℕ → Ω → ℝ} {X₁ : ℕ → Ω₁ → ℝ} {Z : Ω' → ℝ}
    {P : Measure Ω} {P₁ : Measure Ω₁} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P']
    (hr1 : r < 1) (hcrit : p = 3 * q)
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P)
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ partialSum X m ω / Real.sqrt ((m : ℝ) ^ (1 - r) * Real.log (m : ℝ)))
      atTop
      (fun (ω : Ω₁ × Ω') ↦
        Real.sqrt ((1 - r) * (nonZeroLimit r ℱ₁ X₁ P₁ ω.1 / Real.Gamma (2 - r))) * Z ω.2)
      (fun _ ↦ P) (P₁.prod P') := by
  have hpq : 0 < p + q := by linarith [h.hpqr]
  have hpq_ratio : p / (p + q) = 3 / 4 := by
    rw [div_eq_div_iff hpq.ne' (by norm_num : (4 : ℝ) ≠ 0)]; linarith
  obtain ⟨Ω₂, mΩ₂, P₂, _, ℱ₂, Y, h₂⟩ := exists_isERWWithMemory (3 / 4) (by norm_num) (by norm_num)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  let I : ℕ → Ω₁ → ℝ := fun k ω ↦ X₁ k ω ^ 2
  have hI : IsDelayedERWWithMemory (1 - r) 0 r fullMem ℱ₁ I P₁ := h₁.sq_isZeroIndicator
  have hW_nn : 0 ≤ᵐ[P₁] fun ω₁ ↦ nonZeroLimit r ℱ₁ X₁ P₁ ω₁ / Real.Gamma (2 - r) :=
    (ae_nonneg_nonZeroLimit h₁ hr1).mono fun ω₁ hω ↦
      div_nonneg hω (Real.Gamma_pos_of_pos (by linarith)).le
  have hb_top : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 - r)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - r)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let f : ℕ → ℝ := fun k ↦
    if 2 ≤ k then Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) else if k = 1 then 1 else 0
  let c : ℕ → ℝ := fun m ↦ Real.sqrt ((m : ℝ) ^ (1 - r) * Real.log (m : ℝ))
  have hf_pos : ∀ k, 1 ≤ k → 0 < f k := fun k hk ↦ by
    dsimp only [f]
    split_ifs with h2 h1
    · exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < k))))
    · exact one_pos
    · omega
  have hc_pos : ∀ᶠ m in atTop, 0 < c m := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact Real.sqrt_pos.mpr (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < m))))
  have hc_top : Tendsto c atTop atTop := by
    have hprod : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 - r) * Real.log (m : ℝ)) atTop atTop :=
      hb_top.atTop_mul_atTop₀ hlog_top
    exact Filter.tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hprod) ((max B 0) ^ 2)
      exact ⟨N, fun m hm ↦ (le_max_left B 0).trans
        ((Real.le_sqrt (le_max_right B 0) ((sq_nonneg _).trans (hN m hm))).mpr (hN m hm))⟩
  have hfg_pos : ∀ w, 0 < w → ∀ k : ℕ → ℕ,
      Tendsto (fun m ↦ (k m : ℝ) / (m : ℝ) ^ (1 - r)) atTop (𝓝 w) →
      Tendsto (fun m ↦ f (k m) / c m) atTop (𝓝 (Real.sqrt ((1 - r) * w))) := by
    intro w hw k hk
    have hk_top : Tendsto (fun m ↦ (k m : ℝ)) atTop atTop := by
      refine (Tendsto.pos_mul_atTop hw hk hb_top).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'
    have hlog_rat : Tendsto (fun m ↦ Real.log (k m : ℝ) / Real.log (m : ℝ))
        atTop (𝓝 (1 - r)) := by
      have hlog_div : Tendsto (fun m ↦ Real.log ((k m : ℝ) / (m : ℝ) ^ (1 - r)) / Real.log (m : ℝ))
          atTop (𝓝 0) :=
        ((Real.continuousAt_log hw.ne').tendsto.comp hk).div_atTop hlog_top
      have hadd := hlog_div.add (tendsto_const_nhds (x := 1 - r))
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 2, hk_top.eventually_ge_atTop 2] with m hm hkm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm_pos : (0 : ℝ) < (k m : ℝ) := by linarith
      have hbm_pos : (0 : ℝ) < (m : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos hm_pos _
      have hlm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hlog_eq : Real.log (k m : ℝ) =
          Real.log ((k m : ℝ) / (m : ℝ) ^ (1 - r)) + (1 - r) * Real.log (m : ℝ) := by
        rw [Real.log_div hkm_pos.ne' hbm_pos.ne', Real.log_rpow hm_pos]; ring
      rw [hlog_eq, add_div, mul_div_cancel_right₀ _ hlm_pos.ne']
    have hprod := (Real.continuous_sqrt.tendsto ((1 - r) * w)).comp
      (by simpa only [mul_comm] using hk.mul hlog_rat)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hk_top.eventually_ge_atTop 2] with m hm hkm
    have hk2 : 2 ≤ k m := by exact_mod_cast hkm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbm_pos : (0 : ℝ) < (m : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos hm_pos _
    have hlm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlk_nn : 0 ≤ Real.log (k m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k m))
    dsimp only [Function.comp_apply, f, c]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk2 h,
      ← Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) hlk_nn)]
    congr 1; field_simp [hbm_pos.ne', hlm_pos.ne']
  have hfg_zero : ∀ k : ℕ → ℕ,
      Tendsto (fun m ↦ (k m : ℝ) / (m : ℝ) ^ (1 - r)) atTop (𝓝 0) →
      Tendsto (fun m ↦ f (k m) / c m) atTop (𝓝 0) := by
    intro k hk
    have hinv_c : Tendsto (fun m ↦ 1 / c m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hc_top
    have hsq_lim : Tendsto (fun m ↦ Real.sqrt ((1 - r) * ((k m : ℝ) / (m : ℝ) ^ (1 - r))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (by simpa using hk.const_mul (1 - r))
    have hmax : Tendsto (fun m ↦
        max (1 / c m) (Real.sqrt ((1 - r) * ((k m : ℝ) / (m : ℝ) ^ (1 - r)))))
        atTop (𝓝 0) := by
      simpa only [max_self] using hinv_c.max hsq_lim
    refine squeeze_zero' ?_ ?_ hmax
    · filter_upwards [hc_pos] with m hcm
      exact div_nonneg (by
        rcases Nat.eq_zero_or_pos (k m) with hk0 | hk1
        · simp [f, hk0]
        · exact (hf_pos (k m) hk1).le) hcm.le
    · filter_upwards [eventually_ge_atTop 2, hc_pos, hk.eventually (Iio_mem_nhds zero_lt_one)]
        with m hm hcm hkl
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbm_pos : (0 : ℝ) < (m : ℝ) ^ (1 - r) := Real.rpow_pos_of_pos hm_pos _
      have hlm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hkm_le : (k m : ℝ) ≤ (m : ℝ) ^ (1 - r) := ((div_lt_one hbm_pos).mp hkl).le
      dsimp only [f]
      split_ifs with h2 h1
      · have hkm_pos : (0 : ℝ) < (k m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlk_le : Real.log (k m : ℝ) ≤ (1 - r) * Real.log (m : ℝ) := by
          rw [← Real.log_rpow hm_pos]; exact Real.log_le_log hkm_pos hkm_le
        have hlk_nn : 0 ≤ Real.log (k m : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k m))
        dsimp only [c]
        rw [← Real.sqrt_div (mul_nonneg hkm_pos.le hlk_nn)]
        refine (Real.sqrt_le_sqrt ?_).trans (le_max_right _ _)
        calc (k m : ℝ) * Real.log (k m : ℝ) / ((m : ℝ) ^ (1 - r) * Real.log (m : ℝ))
            ≤ (k m : ℝ) * ((1 - r) * Real.log (m : ℝ)) /
                ((m : ℝ) ^ (1 - r) * Real.log (m : ℝ)) := by gcongr
          _ = (1 - r) * ((k m : ℝ) / (m : ℝ) ^ (1 - r)) := by
              field_simp [hbm_pos.ne', hlm_pos.ne']
      · exact le_max_left _ _
      · rw [zero_div]; exact (div_nonneg zero_le_one hcm.le).trans (le_max_left _ _)
  have hS_clt : TendstoInDistribution (fun k ω₂ ↦ partialSum Y k ω₂ / f k) atTop (id : ℝ → ℝ)
      (fun _ ↦ P₂) (gaussianReal 0 1) := by
    refine tendstoInDistribution_congr_eventually (tendstoInDistribution_erw_crit_id h₂)
      (fun k ↦ (((h₂.stronglyMeasurable_partialSum k).mono (ℱ₂.le k)).aemeasurable).div_const _) ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact EventuallyEq.of_eq (funext fun ω₂ ↦ by simp [f, hk])
  have hS_L2 : ∃ C, 0 ≤ C ∧ ∀ k, ∫ ω₂, partialSum Y k ω₂ ^ 2 ∂P₂ ≤ C * f k ^ 2 := by
    have hlim := tendsto_integral_partialSum_sq_div_crit h₂ (by norm_num) (by norm_num)
    exact exists_nonneg_bound_of_tendsto_div (by simp) hf_pos (hlim.congr' (by
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      simp only [f, hk, ↓reduceIte, sub_zero, Real.rpow_one,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hlog_nn)]))
  have hmix := tendstoInDistribution_randomIndex_scaleMixture
    (N := natNonZeroCount I)
    (W := fun ω₁ ↦ nonZeroLimit r ℱ₁ X₁ P₁ ω₁ / Real.Gamma (2 - r))
    (b := fun m ↦ (m : ℝ) ^ (1 - r))
    (c := c) (f := f) (g := fun w ↦ Real.sqrt ((1 - r) * w)) (S := partialSum Y)
    (measurable_natNonZeroCount hI) hW_nn hb_top (ae_tendsto_natNonZeroCount_sq h₁ hr1)
    (by simp [f]) hf_pos hc_pos (by simp) hfg_pos hfg_zero
    (fun k ↦ ((h₂.stronglyMeasurable_partialSum k).mono (ℱ₂.le k)).measurable)
    (fun k ↦ h₂.memLp_partialSum k 2) hS_clt hS_L2 hZ
  refine tendstoInDistribution_of_identDistrib (fun m ↦ ?_) hmix
  exact (identDistrib_partialSum_coupledStep hpq h hI (hpq_ratio.symm ▸ h₂) m).comp
    (measurable_id.div_const (c m))

end FullMemDelayedCLT

/-! ## Section 3: Unified Transfer Helpers for `initMem` and `initLastMem` -/

section MemoryTransfers

/-- Unified distributional transfer for a triangular array of delayed ERWs with initial-segment
memory `initMem (m n)`: if `S_{m n}(X₁) / b (m n) →_d W`, `a n / m n = (b (m n))⁻¹`, and
`a n ^ 2 ≤ (m n) ^ (1 + r)` eventually, then `S_n(X n) * a n / n →_d (p - q) * W`. -/
theorem tendstoInDistribution_of_initMem_delayed_transfer
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₁ Ω'' : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ'' : MeasurableSpace Ω''}
    {P₁ : Measure Ω₁} {Q : Measure Ω''} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q]
    {ℱ₁ : Filtration ℕ mΩ₁} {X₁ : ℕ → Ω₁ → ℝ} {W : Ω'' → ℝ}
    {p q r : ℝ} {m : ℕ → ℕ} {a b : ℕ → ℝ}
    (hr1 : r < 1)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n))
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁)
    (hab : ∀ᶠ n in atTop, a n / (m n : ℝ) = (b (m n))⁻¹)
    (ha_le : ∀ᶠ n in atTop, a n ^ 2 ≤ (m n : ℝ) ^ (1 + r))
    (hfull : TendstoInDistribution (fun k ω₁ ↦ partialSum X₁ k ω₁ / b k) atTop W
      (fun _ ↦ P₁) Q) :
    TendstoInDistribution (fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ))
      atTop (fun ω'' ↦ (p - q) * W ω'') P Q := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  let c : ℕ → ℝ := fun n ↦ (p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ))
  let A : (n : ℕ) → Ω n → ℝ := fun n ω ↦ c n * (partialSum (X n) (m n) ω / b (m n))
  let R : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ) - A n ω
  have hdecomp : (fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) =
      fun n ω ↦ A n ω + R n ω := by funext n ω; dsimp only [R]; ring
  have hSm_dist : TendstoInDistribution (fun n ω ↦ partialSum (X n) (m n) ω / b (m n))
      atTop W P Q := by
    have hcomp : TendstoInDistribution (fun n ω₁ ↦ partialSum X₁ (m n) ω₁ / b (m n))
        atTop W (fun _ ↦ P₁) Q :=
      ⟨fun n ↦ hfull.forall_aemeasurable (m n), hfull.aemeasurable_limit,
        hfull.tendsto.comp hm_top⟩
    refine tendstoInDistribution_of_identDistrib (fun n ↦ ?_) hcomp
    exact (identDistrib_partialSum_of_eq_mem (hX n) h₁ (fun k _ hk ↦ initMem_of_le hk.le)).comp
      (measurable_id.div_const (b (m n)))
  have hc : Tendsto c atTop (𝓝 (p - q)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := p - q)).add (hm_ratio.const_mul (1 + q - p))
  have hA_dist : TendstoInDistribution A atTop (fun ω'' ↦ (p - q) * W ω'') P Q :=
    tendstoInDistribution_mul_const_of_tendsto hSm_dist hc
  have hR_meas : ∀ n, Measurable (R n) := fun n ↦
    (((((hX n).stronglyMeasurable_partialSum n).mono ((ℱ n).le n)).measurable.mul_const _).div_const
      _).sub (((((hX n).stronglyMeasurable_partialSum (m n)).mono
        ((ℱ n).le (m n))).measurable.div_const _).const_mul _)
  have hR_lp : ∀ n, MemLp (R n) 2 (P n) := fun n ↦ by
    have h1 : MemLp (fun ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) 2 (P n) := by
      simpa only [div_eq_mul_inv] using (((hX n).memLp_partialSum n 2).mul_const _).mul_const _
    have h2 : MemLp (A n) 2 (P n) := by
      simpa only [A, div_eq_mul_inv] using
        (((hX n).memLp_partialSum (m n) 2).mul_const _).const_mul _
    exact h1.sub h2
  have hR_L2 : Tendsto (fun n ↦ ∫ ω, R n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    have hN := (tendsto_integral_nonZeroCount_div_rpow h₁ hr1).comp hm_top
    have hupper : Tendsto (fun n : ℕ ↦
        ((m n : ℝ) / (n : ℝ)) * (p + q) *
          ((∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ) ^ (1 - r))) atTop (𝓝 0) := by
      simpa using (hm_ratio.mul_const (p + q)).mul hN
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ?_ hupper
    filter_upwards [hm_pos, hm_le, hab, ha_le] with n hmp hml habn han
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_eq : (fun ω ↦ R n ω ^ 2) = fun ω ↦
        (a n / (n : ℝ)) ^ 2 *
          (partialSum (X n) n ω -
            (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) *
              partialSum (X n) (m n) ω) ^ 2 := by
      ext ω
      have hlin : R n ω = (a n / (n : ℝ)) *
          (partialSum (X n) n ω -
            (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) *
              partialSum (X n) (m n) ω) := by
        have hfac : (a n / (n : ℝ)) *
            (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) =
            c n / b (m n) := by
          have h1 : (a n / (n : ℝ)) *
              (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) =
              (a n / (m n : ℝ)) *
                (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (n : ℝ)) := by ring
          rw [h1, habn, inv_mul_eq_div]
          dsimp only [c]; field_simp [hn_pos'.ne']; ring
        dsimp only [R, A]
        rw [mul_sub, ← mul_assoc, hfac]; ring
      rw [hlin, mul_pow]
    rw [hR_eq, integral_const_mul,
      (hX n).integral_sub_condExp_partialSum_sq_of_initMem hmp hml,
      integral_nonZeroCount_eq_of_eq_mem (hX n) h₁ (fun k _ hk ↦ initMem_of_le hk.le)]
    have hS2_nn : 0 ≤ (p - q) ^ 2 * (∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _)
    have hN_nn : 0 ≤ ∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁ :=
      integral_nonneg fun ω₁ ↦ nonZeroCount_nonneg X₁ (m n) ω₁
    have hnm_le : (n : ℝ) - (m n : ℝ) ≤ (n : ℝ) := by linarith
    have hnm_nn : 0 ≤ (n : ℝ) - (m n : ℝ) := by
      have : (m n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hml
      linarith
    have hpq_nn : 0 ≤ p + q := by linarith [h₁.hp, h₁.hq]
    have hpow : (m n : ℝ) ^ (1 + r) * (m n : ℝ) ^ (1 - r) = (m n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hm_pos', show 1 + r + (1 - r) = (2 : ℝ) by ring, Real.rpow_two]
    calc (a n / (n : ℝ)) ^ 2 *
          (((n : ℝ) - (m n : ℝ)) *
            ((p + q) * (∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ) -
              (p - q) ^ 2 * (∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2))
        ≤ (a n / (n : ℝ)) ^ 2 *
            ((n : ℝ) * ((p + q) * (∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc ((n : ℝ) - (m n : ℝ)) *
                ((p + q) * (∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ) -
                  (p - q) ^ 2 * (∫ ω, partialSum (X n) (m n) ω ^ 2 ∂P n) / (m n : ℝ) ^ 2)
              ≤ ((n : ℝ) - (m n : ℝ)) *
                  ((p + q) * (∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) hnm_nn
            _ ≤ (n : ℝ) * ((p + q) * (∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ)) :=
                mul_le_mul_of_nonneg_right hnm_le (by positivity)
      _ ≤ ((m n : ℝ) ^ (1 + r) / (n : ℝ) ^ 2) *
            ((n : ℝ) * ((p + q) * (∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ))) := by
          rw [div_pow]
          gcongr
      _ = ((m n : ℝ) / (n : ℝ)) * (p + q) *
            ((∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ) ^ (1 - r)) := by
          have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
          have hpow' : (m n : ℝ) ^ (1 + r) = (m n : ℝ) ^ 2 / (m n : ℝ) ^ (1 - r) :=
            (eq_div_iff h1r_ne).mpr hpow
          rw [hpow']
          field_simp [hm_pos'.ne', hn_pos'.ne', h1r_ne]
  rw [hdecomp]
  exact hA_dist.add_of_tendstoInMeasure_zero (fun n ↦ (hR_meas n).aemeasurable)
    (tendsto_probReal_ge_zero_of_integral_sq_tendsto_zero hR_meas hR_lp hR_L2)

/-- Unified distributional transfer for a triangular array of delayed ERWs with initial-plus-last
memory `initLastMem (m n)`: same hypotheses as `initMem` plus boundedness of `E[S_k^2] / b k ^ 2`.
-/
theorem tendstoInDistribution_of_initLastMem_delayed_transfer
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₁ Ω'' : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ'' : MeasurableSpace Ω''}
    {P₁ : Measure Ω₁} {Q : Measure Ω''} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q]
    {ℱ₁ : Filtration ℕ mΩ₁} {X₁ : ℕ → Ω₁ → ℝ} {W : Ω'' → ℝ}
    {p q r V : ℝ} {m : ℕ → ℕ} {a b : ℕ → ℝ}
    (hr1 : r < 1)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initLastMem (m n)) (ℱ n) (X n) (P n))
    (h₁ : IsDelayedERWWithMemory p q r fullMem ℱ₁ X₁ P₁)
    (hab : ∀ᶠ n in atTop, a n / (m n : ℝ) = (b (m n))⁻¹)
    (ha_le : ∀ᶠ n in atTop, a n ^ 2 ≤ (m n : ℝ) ^ (1 + r))
    (hS_sq : Tendsto (fun k : ℕ ↦ (∫ ω₁, partialSum X₁ k ω₁ ^ 2 ∂P₁) / b k ^ 2) atTop (𝓝 V))
    (hfull : TendstoInDistribution (fun k ω₁ ↦ partialSum X₁ k ω₁ / b k) atTop W
      (fun _ ↦ P₁) Q) :
    TendstoInDistribution (fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ))
      atTop (fun ω'' ↦ (p - q) * W ω'') P Q := by
  have hm_pos : ∀ᶠ n in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  let c : ℕ → ℝ := fun n ↦ (p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ))
  let A : (n : ℕ) → Ω n → ℝ := fun n ω ↦ c n * (partialSum (X n) (m n) ω / b (m n))
  let R : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ) - A n ω
  have hdecomp : (fun n ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) =
      fun n ω ↦ A n ω + R n ω := by funext n ω; dsimp only [R]; ring
  have hSm_dist : TendstoInDistribution (fun n ω ↦ partialSum (X n) (m n) ω / b (m n))
      atTop W P Q := by
    have hcomp : TendstoInDistribution (fun n ω₁ ↦ partialSum X₁ (m n) ω₁ / b (m n))
        atTop W (fun _ ↦ P₁) Q :=
      ⟨fun n ↦ hfull.forall_aemeasurable (m n), hfull.aemeasurable_limit,
        hfull.tendsto.comp hm_top⟩
    refine tendstoInDistribution_of_identDistrib (fun n ↦ ?_) hcomp
    exact (identDistrib_partialSum_of_eq_mem (hX n) h₁
      (fun k _ hk ↦ initLastMem_of_le hk.le)).comp (measurable_id.div_const (b (m n)))
  have hc : Tendsto c atTop (𝓝 (p - q)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := p - q)).add (hm_ratio.const_mul (1 + q - p))
  have hA_dist : TendstoInDistribution A atTop (fun ω'' ↦ (p - q) * W ω'') P Q :=
    tendstoInDistribution_mul_const_of_tendsto hSm_dist hc
  have hR_meas : ∀ n, Measurable (R n) := fun n ↦
    (((((hX n).stronglyMeasurable_partialSum n).mono ((ℱ n).le n)).measurable.mul_const _).div_const
      _).sub (((((hX n).stronglyMeasurable_partialSum (m n)).mono
        ((ℱ n).le (m n))).measurable.div_const _).const_mul _)
  have hR_lp : ∀ n, MemLp (R n) 2 (P n) := fun n ↦ by
    have h1 : MemLp (fun ω ↦ partialSum (X n) n ω * a n / (n : ℝ)) 2 (P n) := by
      simpa only [div_eq_mul_inv] using (((hX n).memLp_partialSum n 2).mul_const _).mul_const _
    have h2 : MemLp (A n) 2 (P n) := by
      simpa only [A, div_eq_mul_inv] using
        (((hX n).memLp_partialSum (m n) 2).mul_const _).const_mul _
    exact h1.sub h2
  have hR_L2 : Tendsto (fun n ↦ ∫ ω, R n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    have hN := (tendsto_integral_nonZeroCount_div_rpow h₁ hr1).comp hm_top
    have hS := hS_sq.comp hm_top
    have hinv_m2 : Tendsto (fun n : ℕ ↦ ((m n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_atTop_atTop.comp hm_top)).inv_tendsto_atTop
    have ht1 : Tendsto (fun n : ℕ ↦
        24 * ((m n : ℝ) / (n : ℝ)) * (p + q) *
          ((∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ) ^ (1 - r))) atTop (𝓝 0) := by
      simpa using ((hm_ratio.const_mul 24).mul_const (p + q)).mul hN
    have ht2 : Tendsto (fun n : ℕ ↦
        2 * ((p - q) * (1 - (p - q))) ^ 2 *
          ((∫ ω₁, partialSum X₁ (m n) ω₁ ^ 2 ∂P₁) / b (m n) ^ 2) * ((m n : ℝ) ^ 2)⁻¹)
        atTop (𝓝 0) := by
      simpa using (hS.const_mul (2 * ((p - q) * (1 - (p - q))) ^ 2)).mul hinv_m2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ?_ (by simpa using ht1.add ht2)
    filter_upwards [hm_pos, hm_le, hab, ha_le] with n hmp hml habn han
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_eq : (fun ω ↦ R n ω ^ 2) = fun ω ↦
        (a n / (n : ℝ)) ^ 2 *
          (partialSum (X n) n ω -
            (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) *
              partialSum (X n) (m n) ω) ^ 2 := by
      ext ω
      have hlin : R n ω = (a n / (n : ℝ)) *
          (partialSum (X n) n ω -
            (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) *
              partialSum (X n) (m n) ω) := by
        have hfac : (a n / (n : ℝ)) *
            (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) =
            c n / b (m n) := by
          have h1 : (a n / (n : ℝ)) *
              (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) =
              (a n / (m n : ℝ)) *
                (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (n : ℝ)) := by ring
          rw [h1, habn, inv_mul_eq_div]
          dsimp only [c]; field_simp [hn_pos'.ne']; ring
        dsimp only [R, A]
        rw [mul_sub, ← mul_assoc, hfac]; ring
      rw [hlin, mul_pow]
    rw [hR_eq, integral_const_mul]
    have hbound := mul_le_mul_of_nonneg_left
      ((hX n).integral_partialSum_sub_initMem_linear_sq_le_of_initLastMem hmp hml)
      (sq_nonneg (a n / (n : ℝ)))
    rw [integral_nonZeroCount_eq_of_eq_mem (hX n) h₁ (fun k _ hk ↦ initLastMem_of_le hk.le),
      integral_partialSum_sq_eq_of_eq_mem (hX n) h₁ (fun k _ hk ↦ initLastMem_of_le hk.le),
      mul_add] at hbound
    refine hbound.trans (add_le_add ?_ ?_)
    · have hN_nn : 0 ≤ ∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁ :=
        integral_nonneg fun ω₁ ↦ nonZeroCount_nonneg X₁ (m n) ω₁
      have hpq_nn : 0 ≤ p + q := by linarith [h₁.hp, h₁.hq]
      have hnm_le : (n : ℝ) - (m n : ℝ) ≤ (n : ℝ) := by linarith
      have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
      have hpow' : (m n : ℝ) ^ (1 + r) = (m n : ℝ) ^ 2 / (m n : ℝ) ^ (1 - r) :=
        (eq_div_iff h1r_ne).mpr (by
          rw [← Real.rpow_add hm_pos', show 1 + r + (1 - r) = (2 : ℝ) by ring, Real.rpow_two])
      calc (a n / (n : ℝ)) ^ 2 *
            (24 * ((n : ℝ) - (m n : ℝ)) * (p + q) *
              (∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ))
          ≤ ((m n : ℝ) ^ (1 + r) / (n : ℝ) ^ 2) *
              (24 * (n : ℝ) * (p + q) * (∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ)) := by
            rw [div_pow]
            have hnm_nn : 0 ≤ (n : ℝ) - (m n : ℝ) := by
              have : (m n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hml
              linarith
            gcongr
        _ = 24 * ((m n : ℝ) / (n : ℝ)) * (p + q) *
              ((∫ ω₁, nonZeroCount X₁ (m n) ω₁ ∂P₁) / (m n : ℝ) ^ (1 - r)) := by
            rw [hpow']; field_simp [hm_pos'.ne', hn_pos'.ne', h1r_ne]
    · have h1pq_nn : 0 ≤ 1 - (p - q) := by linarith [h₁.hq, h₁.hr, h₁.hpqr]
      have hden_ge : (m n : ℝ) ≤ (m n : ℝ) + 1 - (p - q) := by linarith
      have hden_pos : 0 < (m n : ℝ) + 1 - (p - q) := by linarith
      have hnm_nn : 0 ≤ (n : ℝ) - (m n : ℝ) := by
        have : (m n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hml
        linarith
      have hnm_le : (n : ℝ) - (m n : ℝ) ≤ (n : ℝ) := by linarith
      have hfrac1 : (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg hnm_nn hn_pos'.le)]
        exact (div_le_one hn_pos').mpr hnm_le
      have hfrac2 : (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹ ≤ ((m n : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hm_pos') (sq_le_sq' (by linarith) hden_ge)
      have hS_nn : 0 ≤ ∫ ω₁, partialSum X₁ (m n) ω₁ ^ 2 ∂P₁ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have heq : (a n / (n : ℝ)) ^ 2 *
          (2 * (((n : ℝ) - (m n : ℝ)) * (p - q) * (1 - (p - q)) /
            ((m n : ℝ) * ((m n : ℝ) + 1 - (p - q)))) ^ 2 *
              ∫ ω₁, partialSum X₁ (m n) ω₁ ^ 2 ∂P₁) =
          (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 *
            (2 * ((p - q) * (1 - (p - q))) ^ 2 *
              ((∫ ω₁, partialSum X₁ (m n) ω₁ ^ 2 ∂P₁) / b (m n) ^ 2) *
                (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹) := by
        have hab2 : (a n / (m n : ℝ)) ^ 2 = (b (m n) ^ 2)⁻¹ := by rw [habn, inv_pow]
        have hstep : (a n / (n : ℝ)) ^ 2 *
            (2 * (((n : ℝ) - (m n : ℝ)) * (p - q) * (1 - (p - q)) /
              ((m n : ℝ) * ((m n : ℝ) + 1 - (p - q)))) ^ 2 *
                ∫ ω₁, partialSum X₁ (m n) ω₁ ^ 2 ∂P₁) =
            (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 *
              (2 * ((p - q) * (1 - (p - q))) ^ 2 *
                ((a n / (m n : ℝ)) ^ 2 * (∫ ω₁, partialSum X₁ (m n) ω₁ ^ 2 ∂P₁)) *
                  (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹) := by
          field_simp [hm_pos'.ne', hn_pos'.ne', hden_pos.ne']
        rw [hstep, hab2, inv_mul_eq_div]
      rw [heq]
      calc (((n : ℝ) - (m n : ℝ)) / (n : ℝ)) ^ 2 *
            (2 * ((p - q) * (1 - (p - q))) ^ 2 *
              ((∫ ω₁, partialSum X₁ (m n) ω₁ ^ 2 ∂P₁) / b (m n) ^ 2) *
                (((m n : ℝ) + 1 - (p - q)) ^ 2)⁻¹)
          ≤ 1 * (2 * ((p - q) * (1 - (p - q))) ^ 2 *
              ((∫ ω₁, partialSum X₁ (m n) ω₁ ^ 2 ∂P₁) / b (m n) ^ 2) *
                ((m n : ℝ) ^ 2)⁻¹) := by
            gcongr
        _ = 2 * ((p - q) * (1 - (p - q))) ^ 2 *
              ((∫ ω₁, partialSum X₁ (m n) ω₁ ^ 2 ∂P₁) / b (m n) ^ 2) * ((m n : ℝ) ^ 2)⁻¹ :=
            one_mul _
  rw [hdecomp]
  exact hA_dist.add_of_tendstoInMeasure_zero (fun n ↦ (hR_meas n).aemeasurable)
    (tendsto_probReal_ge_zero_of_integral_sq_tendsto_zero hR_meas hR_lp hR_L2)

end MemoryTransfers

end Papers.arxiv_2110_13497
