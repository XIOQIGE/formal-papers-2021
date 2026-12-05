module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Natasa Krejic, Benedetta
   Morini, Simone Rebegoldi, "A stochastic first-order trust-region method with inexact
   restoration for finite-sum minimization", arXiv:2107.03129 (v3),
   https://arxiv.org/abs/2107.03129. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Stopping

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Blanchet–Cartis–Menickelly–Scheinberg Expected Hitting-Time Bound

Self-contained formalization under standard Lean axioms of Blanchet–Cartis–Menickelly–Scheinberg
(2019), Theorem 2 (`\cite[Theorem 2]{bcms}`), bounding `E[T]` for `(Φ_k, Δ_k, W_k)` via
telescoping `U_k = min (log (Δ_k / δ_ε) / lam) 0` and Lyapunov drift of `Φ_k`.

## Main declarations

* `Papers.arxiv_2107_03129.lintegral_enat_eq_tsum_measure_gt`: layer-cake identity for `ℕ∞`.
* `Papers.arxiv_2107_03129.bcms_sum_measure_gt_le`: finite-horizon tail-sum bound.
* `Papers.arxiv_2107_03129.bcms_lintegral_hittingTime_le` and `_add_one`: `lintegral` bounds.
* `Papers.arxiv_2107_03129.bcms_hittingTime_ae_lt_top`, `bcms_integrable_hittingTime_toNat`,
  `bcms_integral_hittingTime_toNat_le`, `bcms_integral_hittingTime_toNat_le_add_one`: a.s.
  finiteness, integrability, and Bochner expectation bounds (plus `_of_ae_eq` wrappers).

## Source correspondence

From `SIRTR_arxiv_v3.tex` (`arXiv:2107.03129v3`):
* `Theorem 3.13` (``, `L1067–1076`), invoking `\cite[Theorem 2]{bcms}`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2107_03129

public section

section ENatLayerCake

private lemma measurableSet_gt_of_measurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {T : Ω → ℕ∞} (hT : Measurable T) (k : ℕ) : MeasurableSet {ω | (k : ℕ∞) < T ω} := by
  have h_eq : {ω | (k : ℕ∞) < T ω} = (⋃ n ∈ Finset.range (k + 1), T ⁻¹' {(n : ℕ∞)})ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range,
      Set.mem_preimage, Set.mem_singleton_iff, not_exists]
    cases T ω using ENat.recTopCoe with
    | top => simp
    | coe m =>
      simp only [Nat.cast_lt, Nat.cast_inj]
      exact ⟨fun hkm n hn hmn ↦ by omega, fun h ↦ by by_contra hle; exact h m (by omega) rfl⟩
  rw [h_eq]
  exact MeasurableSet.compl (Finset.measurableSet_biUnion _ fun n _ ↦ (ENat.measurable_iff.mp hT) n)

private lemma measurable_of_forall_measurableSet_gt {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {T : Ω → ℕ∞} (hT : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) < T ω}) : Measurable T := by
  rw [ENat.measurable_iff]; intro n; cases n with
  | zero =>
    have h_eq : T ⁻¹' {((0 : ℕ) : ℕ∞)} = {ω | (0 : ℕ∞) < T ω}ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      cases T ω using ENat.recTopCoe <;> simp [Nat.pos_iff_ne_zero]
    rw [h_eq]; exact (hT 0).compl
  | succ k =>
    have h_eq : T ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
        {ω | (k : ℕ∞) < T ω} \ {ω | ((k + 1 : ℕ) : ℕ∞) < T ω} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      cases T ω using ENat.recTopCoe with
      | top => exact iff_of_false WithTop.top_ne_coe (by simp)
      | coe m => simp only [Nat.cast_inj, Nat.cast_lt]; omega
    rw [h_eq]; exact (hT k).diff (hT (k + 1))

private lemma enat_toENNReal_eq_tsum_ite (t : ℕ∞) :
    (t : ℝ≥0∞) = ∑' k : ℕ, if (k : ℕ∞) < t then (1 : ℝ≥0∞) else 0 := by
  cases t using ENat.recTopCoe with
  | top => simp [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  | coe n =>
    have h_supp : ∀ k : ℕ, k ∉ Finset.range n →
        (if (k : ℕ∞) < (n : ℕ∞) then (1 : ℝ≥0∞) else 0) = 0 := fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; simp [not_lt.mpr (Nat.cast_le.mpr hk)]
    rw [tsum_eq_sum h_supp]
    have h_sum : ∑ k ∈ Finset.range n, (if (k : ℕ∞) < (n : ℕ∞) then (1 : ℝ≥0∞) else 0) =
        ∑ _k ∈ Finset.range n, (1 : ℝ≥0∞) :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Nat.cast_lt.mpr (Finset.mem_range.1 hk)]
    rw [h_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ENat.toENNReal_coe]

/-- Layer-cake identity for `ℕ∞`-valued measurable random variables. -/
theorem lintegral_enat_eq_tsum_measure_gt {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {T : Ω → ℕ∞} (hT : Measurable T) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ = ∑' k : ℕ, μ {ω | (k : ℕ∞) < T ω} := by
  have h_fun : (fun ω ↦ (T ω : ℝ≥0∞)) =
      fun ω ↦ ∑' k : ℕ, ({ω | (k : ℕ∞) < T ω}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    ext ω; rw [enat_toENNReal_eq_tsum_ite]; exact tsum_congr fun k ↦ by simp [Set.indicator]
  rw [h_fun, lintegral_tsum]
  · exact tsum_congr fun k ↦ lintegral_indicator_one (measurableSet_gt_of_measurable hT k)
  · exact fun k ↦ (measurable_const.indicator (measurableSet_gt_of_measurable hT k)).aemeasurable

/-- Layer-cake identity specialized to stopping times on a filtration. -/
theorem lintegral_enat_eq_tsum_measure_gt_of_stoppingTime {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ = ∑' k : ℕ, μ {ω | (k : ℕ∞) < T ω} :=
  lintegral_enat_eq_tsum_measure_gt
    (measurable_of_forall_measurableSet_gt fun k ↦ ℱ.le k _ (hT.measurableSet_gt k))

end ENatLayerCake

section Helpers

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

private noncomputable def bcmsU (Δ : ℕ → Ω → ℝ) (δ_ε lam : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  min (Real.log (Δ k ω / δ_ε) / lam) 0

private lemma bcmsU_nonpos (Δ : ℕ → Ω → ℝ) (δ_ε lam : ℝ) (k : ℕ) (ω : Ω) :
    bcmsU Δ δ_ε lam k ω ≤ 0 := min_le_right _ _

private lemma delta_pos_of_lattice {Δ : ℕ → Ω → ℝ} {δ_ε lam : ℝ} (hδε : 0 < δ_ε)
    (hΔ_lattice : ∀ k ω, ∃ i : ℤ, Δ k ω = δ_ε * Real.exp (lam * (i : ℝ)))
    (k : ℕ) (ω : Ω) : 0 < Δ k ω := by
  rcases hΔ_lattice k ω with ⟨i, hi⟩; rw [hi]; exact mul_pos hδε (Real.exp_pos _)

private lemma bcmsU_zero {Δ : ℕ → Ω → ℝ} {δ_ε lam : ℝ} (hδε : 0 < δ_ε) (hlam : 0 < lam)
    (hΔ_zero : ∀ ω, δ_ε ≤ Δ 0 ω) (ω : Ω) : bcmsU Δ δ_ε lam 0 ω = 0 :=
  min_eq_right (div_nonneg (Real.log_nonneg ((one_le_div hδε).2 (hΔ_zero ω))) hlam.le)

private lemma bcmsU_step_lower_bound {Δ W : ℕ → Ω → ℝ} {T : Ω → ℕ∞} {δ_ε lam : ℝ}
    (hδε : 0 < δ_ε) (hlam : 0 < lam)
    (hΔ_lattice : ∀ k ω, ∃ i : ℤ, Δ k ω = δ_ε * Real.exp (lam * (i : ℝ)))
    (hΔ_rec : ∀ k : ℕ, ∀ ω, (k : ℕ∞) < T ω →
      min (Δ k ω * Real.exp (lam * W (k + 1) ω)) δ_ε ≤ Δ (k + 1) ω)
    (k : ℕ) (ω : Ω) (hk : (k : ℕ∞) < T ω) :
    min (Real.log (Δ k ω / δ_ε) / lam + W (k + 1) ω) 0 ≤ bcmsU Δ δ_ε lam (k + 1) ω := by
  have hrec := hΔ_rec k ω hk; have hΔk_pos := delta_pos_of_lattice hδε hΔ_lattice k ω
  have hdiv : min ((Δ k ω / δ_ε) * Real.exp (lam * W (k + 1) ω)) 1 ≤ Δ (k + 1) ω / δ_ε := by
    rw [div_mul_eq_mul_div]
    rcases min_le_iff.1 hrec with hle | hle
    · exact min_le_of_left_le (div_le_div_of_nonneg_right hle hδε.le)
    · exact min_le_of_right_le ((one_le_div hδε).2 hle)
  have hlog := Real.log_le_log
    (lt_min (mul_pos (div_pos hΔk_pos hδε) (Real.exp_pos _)) zero_lt_one) hdiv
  have hlog_min : min (Real.log (Δ k ω / δ_ε) + lam * W (k + 1) ω) 0 ≤
      Real.log (Δ (k + 1) ω / δ_ε) := by
    rw [← Real.log_exp (lam * W (k + 1) ω),
      ← Real.log_mul (div_pos hΔk_pos hδε).ne' (Real.exp_pos _).ne']
    rcases le_total ((Δ k ω / δ_ε) * Real.exp (lam * W (k + 1) ω)) 1 with hle | hle
    · rw [min_eq_left hle] at hlog
      rwa [min_eq_left (Real.log_nonpos (mul_pos (div_pos hΔk_pos hδε) (Real.exp_pos _)).le hle)]
    · rw [min_eq_right hle, Real.log_one] at hlog; rwa [min_eq_right (Real.log_nonneg hle)]
  refine le_min ?_ (min_le_right _ _)
  rcases le_total (Real.log (Δ k ω / δ_ε) + lam * W (k + 1) ω) 0 with hle | hle
  · rw [min_eq_left hle] at hlog_min; have h1 := div_le_div_of_nonneg_right hlog_min hlam.le
    rw [add_div, mul_div_cancel_left₀ _ hlam.ne'] at h1; exact (min_le_left _ _).trans h1
  · rw [min_eq_right hle] at hlog_min; exact (min_le_right _ _).trans (div_nonneg hlog_min hlam.le)

private lemma bcmsU_ge_neg_nat_of_gt {Δ W : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    {δ_ε lam : ℝ} (hδε : 0 < δ_ε) (hlam : 0 < lam) (hΔ_zero : ∀ ω, δ_ε ≤ Δ 0 ω)
    (hΔ_lattice : ∀ k ω, ∃ i : ℤ, Δ k ω = δ_ε * Real.exp (lam * (i : ℝ)))
    (hW_vals : ∀ k ω, W (k + 1) ω = 1 ∨ W (k + 1) ω = -1)
    (hΔ_rec : ∀ k : ℕ, ∀ ω, (k : ℕ∞) < T ω →
      min (Δ k ω * Real.exp (lam * W (k + 1) ω)) δ_ε ≤ Δ (k + 1) ω) :
    ∀ k : ℕ, ∀ ω, (k : ℕ∞) < T ω →
      -(k : ℝ) ≤ bcmsU Δ δ_ε lam k ω ∧ -(k + 1 : ℝ) ≤ bcmsU Δ δ_ε lam (k + 1) ω := by
  intro k; induction k with
  | zero =>
    intro ω hk0; refine ⟨by simp [bcmsU_zero hδε hlam hΔ_zero ω], ?_⟩
    have hlog0 : 0 ≤ Real.log (Δ 0 ω / δ_ε) / lam :=
      div_nonneg (Real.log_nonneg ((one_le_div hδε).2 (hΔ_zero ω))) hlam.le
    have hW0 : -1 ≤ W 1 ω := by rcases hW_vals 0 ω with h | h <;> linarith
    exact (le_min (by linarith) (by norm_num)).trans
      (bcmsU_step_lower_bound hδε hlam hΔ_lattice hΔ_rec 0 ω hk0)
  | succ k ih =>
    intro ω hsk; have ihk := ih ω (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ k)) hsk)
    refine ⟨by simpa using ihk.2, ?_⟩
    have hk1_log : -((k : ℝ) + 1) ≤ Real.log (Δ (k + 1) ω / δ_ε) / lam :=
      ihk.2.trans (min_le_left _ _)
    have hW : -1 ≤ W (k + 2) ω := by rcases hW_vals (k + 1) ω with h | h <;> linarith
    have hmin : -(((k + 1 : ℕ) : ℝ) + 1) ≤
        min (Real.log (Δ (k + 1) ω / δ_ε) / lam + W (k + 2) ω) 0 := by
      push_cast; exact le_min (by linarith) (by linarith)
    exact hmin.trans (bcmsU_step_lower_bound hδε hlam hΔ_lattice hΔ_rec (k + 1) ω hsk)

private lemma bcmsU_drift_small {Δ W : ℕ → Ω → ℝ} {T : Ω → ℕ∞} {δ_ε lam : ℝ}
    (hδε : 0 < δ_ε) (hlam : 0 < lam)
    (hΔ_lattice : ∀ k ω, ∃ i : ℤ, Δ k ω = δ_ε * Real.exp (lam * (i : ℝ)))
    (hW_vals : ∀ k ω, W (k + 1) ω = 1 ∨ W (k + 1) ω = -1)
    (hΔ_rec : ∀ k : ℕ, ∀ ω, (k : ℕ∞) < T ω →
      min (Δ k ω * Real.exp (lam * W (k + 1) ω)) δ_ε ≤ Δ (k + 1) ω)
    {k : ℕ} {ω : Ω} (hk : (k : ℕ∞) < T ω) (hsmall : Δ k ω < δ_ε) :
    W (k + 1) ω ≤ bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω := by
  rcases hΔ_lattice k ω with ⟨i, hi⟩
  have hlog : Real.log (Δ k ω / δ_ε) / lam = (i : ℝ) := by
    rw [hi, mul_div_cancel_left₀ _ hδε.ne', Real.log_exp, mul_div_cancel_left₀ _ hlam.ne']
  have hi_neg : (i : ℝ) < 0 := by
    have : lam * (i : ℝ) < 0 :=
      Real.exp_lt_one_iff.1 ((mul_lt_mul_iff_right₀ hδε).1 (by simpa [hi] using hsmall))
    nlinarith
  have hi_int : i < 0 := by
    by_contra h; have h0 : (0 : ℝ) ≤ (i : ℝ) := Int.cast_nonneg (not_lt.1 h); linarith
  have hi_add_one : (i : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : i + 1 ≤ 0)
  have hUk : bcmsU Δ δ_ε lam k ω = (i : ℝ) := by simp [bcmsU, hlog, hi_neg.le]
  have hW_le : W (k + 1) ω ≤ 1 := by rcases hW_vals k ω with h | h <;> linarith
  have hsum_le : Real.log (Δ k ω / δ_ε) / lam + W (k + 1) ω ≤ 0 := by rw [hlog]; linarith
  have hstep := bcmsU_step_lower_bound hδε hlam hΔ_lattice hΔ_rec k ω hk
  rw [min_eq_left hsum_le, hlog] at hstep; linarith

private lemma bcmsU_drift_large {Δ W : ℕ → Ω → ℝ} {T : Ω → ℕ∞} {δ_ε lam : ℝ}
    (hδε : 0 < δ_ε) (hlam : 0 < lam)
    (hΔ_lattice : ∀ k ω, ∃ i : ℤ, Δ k ω = δ_ε * Real.exp (lam * (i : ℝ)))
    (hW_vals : ∀ k ω, W (k + 1) ω = 1 ∨ W (k + 1) ω = -1)
    (hΔ_rec : ∀ k : ℕ, ∀ ω, (k : ℕ∞) < T ω →
      min (Δ k ω * Real.exp (lam * W (k + 1) ω)) δ_ε ≤ Δ (k + 1) ω)
    {k : ℕ} {ω : Ω} (hk : (k : ℕ∞) < T ω) (hlarge : δ_ε ≤ Δ k ω) :
    -({ω | W (k + 1) ω = -1}).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω := by
  have hlog_ge : 0 ≤ Real.log (Δ k ω / δ_ε) / lam :=
    div_nonneg (Real.log_nonneg ((one_le_div hδε).2 hlarge)) hlam.le
  have hUk : bcmsU Δ δ_ε lam k ω = 0 := min_eq_right hlog_ge
  have hstep := bcmsU_step_lower_bound hδε hlam hΔ_lattice hΔ_rec k ω hk
  rw [hUk, sub_zero]
  rcases hW_vals k ω with hW | hW
  · rw [Set.indicator_of_notMem (by simp [hW]; norm_num), neg_zero]
    rwa [min_eq_right (by linarith)] at hstep
  · rw [Set.indicator_of_mem (hW : ω ∈ {ω | W (k + 1) ω = -1})]
    exact (le_min (by linarith) (by norm_num)).trans hstep

private lemma split_gt_disjoint_union {Δ : ℕ → Ω → ℝ} {T : Ω → ℕ∞} (δ_ε : ℝ) (k : ℕ) :
    Disjoint {ω | (k : ℕ∞) < T ω ∧ Δ k ω < δ_ε} {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω} ∧
      {ω | (k : ℕ∞) < T ω ∧ Δ k ω < δ_ε} ∪ {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω} =
        {ω | (k : ℕ∞) < T ω} := by
  refine ⟨Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h2.2 h1.2, ?_⟩
  ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ (lt_or_ge (Δ k ω) δ_ε).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩

private lemma integrableOn_bcmsU_of_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {Δ : ℕ → Ω → ℝ} {T : Ω → ℕ∞} {δ_ε lam : ℝ}
    (hT_stop : IsStoppingTime ℱ T) (hΔ_adapted : ∀ k, StronglyMeasurable[ℱ k] (Δ k))
    {k j : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ ω, (k : ℕ∞) < T ω → -C ≤ bcmsU Δ δ_ε lam j ω) :
    IntegrableOn (bcmsU Δ δ_ε lam j) {ω | (k : ℕ∞) < T ω} μ := by
  have hsm : StronglyMeasurable (bcmsU Δ δ_ε lam j) :=
    (((((Real.measurable_log.comp (measurable_id.div_const δ_ε)).div_const lam).min
      measurable_const).comp (hΔ_adapted j).measurable).stronglyMeasurable).mono (ℱ.le j)
  have hs : MeasurableSet {ω | (k : ℕ∞) < T ω} := ℱ.le k _ (hT_stop.measurableSet_gt k)
  rw [← integrable_indicator_iff hs]
  refine Integrable.of_bound (hsm.indicator hs).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ {ω | (k : ℕ∞) < T ω}
  · rw [Set.indicator_of_mem hω, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hbdd ω hω, (bcmsU_nonpos Δ δ_ε lam j ω).trans hC⟩
  · rw [Set.indicator_of_notMem hω, norm_zero]; exact hC

private lemma integrable_W_ind_pos (μ : Measure Ω) [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ}
    (hW_meas : ∀ k, Measurable (W (k + 1))) (k : ℕ) :
    Integrable (({ω | W (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ))) μ :=
  Integrable.of_bound (measurable_const.indicator
    ((measurableSet_singleton 1).preimage (hW_meas k))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ {ω | W (k + 1) ω = 1} <;> simp [hω])

private lemma setIntegral_W_ind_pos_ge {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {W : ℕ → Ω → ℝ} {p : ℝ} (hW_meas : ∀ k, Measurable (W (k + 1)))
    (hW_prob : ∀ k, (fun _ : Ω ↦ p) ≤ᵐ[μ]
      μ[({ω | W (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k])
    {k : ℕ} {s : Set Ω} (hs : MeasurableSet[ℱ k] s) :
    p * μ.real s ≤ ∫ ω in s, ({ω | W (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  have h_eq := setIntegral_condExp (ℱ.le k) (integrable_W_ind_pos μ hW_meas k) hs
  have h_le := setIntegral_mono_ae (integrableOn_const (C := p))
    (integrable_condExp (m := ℱ k) (μ := μ) (f := ({ω | W (k + 1) ω = 1}).indicator
      (fun _ ↦ (1 : ℝ)))).integrableOn (hW_prob k)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h_le; linarith

private lemma bcmsU_one_step_integral {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {Δ W : ℕ → Ω → ℝ} {T : Ω → ℕ∞} {δ_ε lam p : ℝ} (hδε : 0 < δ_ε)
    (hlam : 0 < lam) (hT_stop : IsStoppingTime ℱ T)
    (hΔ_adapted : ∀ k, StronglyMeasurable[ℱ k] (Δ k)) (hΔ_zero : ∀ ω, δ_ε ≤ Δ 0 ω)
    (hΔ_lattice : ∀ k ω, ∃ i : ℤ, Δ k ω = δ_ε * Real.exp (lam * (i : ℝ)))
    (hW_vals : ∀ k ω, W (k + 1) ω = 1 ∨ W (k + 1) ω = -1) (hW_meas : ∀ k, Measurable (W (k + 1)))
    (hW_prob : ∀ k, (fun _ : Ω ↦ p) ≤ᵐ[μ]
      μ[({ω | W (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k])
    (hΔ_rec : ∀ k : ℕ, ∀ ω, (k : ℕ∞) < T ω →
      min (Δ k ω * Real.exp (lam * W (k + 1) ω)) δ_ε ≤ Δ (k + 1) ω) (k : ℕ) :
    (2 * p - 1) * μ.real {ω | (k : ℕ∞) < T ω ∧ Δ k ω < δ_ε} -
        (1 - p) * μ.real {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω} ≤
      ∫ ω in {ω | ((k + 1 : ℕ) : ℕ∞) < T ω}, bcmsU Δ δ_ε lam (k + 1) ω ∂μ -
        ∫ ω in {ω | (k : ℕ∞) < T ω}, bcmsU Δ δ_ε lam k ω ∂μ := by
  let s_gt : Set Ω := {ω | (k : ℕ∞) < T ω}; let s_gt1 : Set Ω := {ω | ((k + 1 : ℕ) : ℕ∞) < T ω}
  let s_sm : Set Ω := {ω | (k : ℕ∞) < T ω ∧ Δ k ω < δ_ε}
  let s_lg : Set Ω := {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω}
  have hs_gt_F : MeasurableSet[ℱ k] s_gt := hT_stop.measurableSet_gt k
  have hs_sm_F : MeasurableSet[ℱ k] s_sm :=
    hs_gt_F.inter (measurableSet_Iio.preimage (hΔ_adapted k).measurable)
  have hs_lg_F : MeasurableSet[ℱ k] s_lg :=
    hs_gt_F.inter (measurableSet_Ici.preimage (hΔ_adapted k).measurable)
  have hs_sm_m₀ := ℱ.le k _ hs_sm_F; have hs_lg_m₀ := ℱ.le k _ hs_lg_F
  have hs_gt_m₀ : MeasurableSet s_gt := ℱ.le k _ hs_gt_F
  have hs_gt1_m₀ : MeasurableSet s_gt1 := ℱ.le (k + 1) _ (hT_stop.measurableSet_gt (k + 1))
  obtain ⟨h_disj, h_union⟩ := split_gt_disjoint_union (Δ := Δ) (T := T) δ_ε k
  have h_disj' : Disjoint s_sm s_lg := h_disj; have h_union' : s_sm ∪ s_lg = s_gt := h_union
  have h_bdd := bcmsU_ge_neg_nat_of_gt hδε hlam hΔ_zero hΔ_lattice hW_vals hΔ_rec k
  have h_int_curr := integrableOn_bcmsU_of_bound (μ := μ) hT_stop hΔ_adapted (Nat.cast_nonneg k)
    fun ω hω ↦ (h_bdd ω hω).1
  have h_int_next := integrableOn_bcmsU_of_bound (μ := μ) (j := k + 1) hT_stop hΔ_adapted
    (by positivity) fun ω hω ↦ (h_bdd ω hω).2
  have h_diff_sm : IntegrableOn (fun ω ↦ bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω)
      s_sm μ := (h_int_next.sub h_int_curr).mono_set (fun _ h ↦ h.1)
  have h_diff_lg : IntegrableOn (fun ω ↦ bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω)
      s_lg μ := (h_int_next.sub h_int_curr).mono_set (fun _ h ↦ h.1)
  let Ipos : Ω → ℝ := ({ω | W (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ))
  have hIpos_int := integrable_W_ind_pos μ hW_meas k
  have hW_eq : ∀ ω, W (k + 1) ω = 2 * Ipos ω - 1 := fun ω ↦ by
    rcases hW_vals k ω with hW | hW <;> simp only [Ipos, Set.indicator, Set.mem_ofPred_eq, hW] <;>
      norm_num
  have hIneg_eq : ∀ ω, -({ω | W (k + 1) ω = -1}).indicator (fun _ ↦ (1 : ℝ)) ω = Ipos ω - 1 :=
    fun ω ↦ by
      rcases hW_vals k ω with hW | hW <;> simp only [Ipos, Set.indicator, Set.mem_ofPred_eq, hW] <;>
        norm_num
  have h_sm_bound : (2 * p - 1) * μ.real s_sm ≤
      ∫ ω in s_sm, (bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω) ∂μ := by
    have h1 : ∫ ω in s_sm, (2 * Ipos ω - 1) ∂μ ≤
        ∫ ω in s_sm, (bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω) ∂μ := by
      refine setIntegral_mono_ae_restrict ((hIpos_int.const_mul 2).sub
        (integrable_const 1)).integrableOn h_diff_sm ?_
      filter_upwards [ae_restrict_mem hs_sm_m₀] with ω hω
      change 2 * Ipos ω - 1 ≤ bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω
      rw [← hW_eq ω]; exact bcmsU_drift_small hδε hlam hΔ_lattice hW_vals hΔ_rec hω.1 hω.2
    rw [integral_sub (hIpos_int.const_mul 2).integrableOn (integrableOn_const (C := 1)),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_one] at h1
    have h3 := setIntegral_W_ind_pos_ge hW_meas hW_prob hs_sm_F; linarith
  have h_lg_bound : -(1 - p) * μ.real s_lg ≤
      ∫ ω in s_lg, (bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω) ∂μ := by
    have h1 : ∫ ω in s_lg, (Ipos ω - 1) ∂μ ≤
        ∫ ω in s_lg, (bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω) ∂μ := by
      refine setIntegral_mono_ae_restrict (hIpos_int.sub (integrable_const 1)).integrableOn
        h_diff_lg ?_
      filter_upwards [ae_restrict_mem hs_lg_m₀] with ω hω
      change Ipos ω - 1 ≤ bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω
      rw [← hIneg_eq ω]; exact bcmsU_drift_large hδε hlam hΔ_lattice hW_vals hΔ_rec hω.1 hω.2
    rw [integral_sub hIpos_int.integrableOn (integrableOn_const (C := 1)),
      setIntegral_const, smul_eq_mul, mul_one] at h1
    have h3 := setIntegral_W_ind_pos_ge hW_meas hW_prob hs_lg_F; linarith
  have h_split : ∫ ω in s_gt, (bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω) ∂μ =
      (∫ ω in s_sm, (bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω) ∂μ) +
        (∫ ω in s_lg, (bcmsU Δ δ_ε lam (k + 1) ω - bcmsU Δ δ_ε lam k ω) ∂μ) := by
    rw [← h_union', setIntegral_union h_disj' hs_lg_m₀ h_diff_sm h_diff_lg]
  have h_sub := integral_sub h_int_next h_int_curr
  have h_tele_mono : ∫ ω in s_gt, bcmsU Δ δ_ε lam (k + 1) ω ∂μ ≤
      ∫ ω in s_gt1, bcmsU Δ δ_ε lam (k + 1) ω ∂μ := by
    have hsub : s_gt1 ⊆ s_gt := fun ω (hω : ((k + 1 : ℕ) : ℕ∞) < T ω) ↦
      show (k : ℕ∞) < T ω from lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ k)) hω
    rw [← integral_indicator hs_gt_m₀, ← integral_indicator hs_gt1_m₀]
    refine integral_mono ((integrable_indicator_iff hs_gt_m₀).2 h_int_next)
      ((integrable_indicator_iff hs_gt1_m₀).2 (h_int_next.mono_set hsub)) fun ω ↦ ?_
    dsimp only [Set.indicator]
    split_ifs with h0 h1 h2 <;> [exact le_rfl; exact bcmsU_nonpos _ _ _ _ _;
      exact absurd (hsub h2) h0; exact le_rfl]
  linarith

private lemma bcms_sum_large_le {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {Φ Δ : ℕ → Ω → ℝ} {T : Ω → ℕ∞} {ℓ : ℝ → ℝ} {δ_ε lam Θ Φ₀ : ℝ}
    (hδε : 0 < δ_ε) (hΘ : 0 < Θ) (hℓ_mono : MonotoneOn ℓ (Set.Ici 0))
    (hℓ_pos : 0 < ℓ δ_ε) (hℓ_nonneg : ∀ d, 0 ≤ d → 0 ≤ ℓ d) (hT_stop : IsStoppingTime ℱ T)
    (hΦ_nonneg : ∀ k ω, 0 ≤ Φ k ω) (hΦ_int : ∀ k, Integrable (Φ k) μ)
    (hΦ_zero : ∫ ω, Φ 0 ω ∂μ ≤ Φ₀) (hΔ_adapted : ∀ k, StronglyMeasurable[ℱ k] (Δ k))
    (hΔ_lattice : ∀ k ω, ∃ i : ℤ, Δ k ω = δ_ε * Real.exp (lam * (i : ℝ)))
    (hℓΔ_int : ∀ k, Integrable (fun ω ↦ ℓ (Δ k ω)) μ)
    (hΦ_dec : ∀ k : ℕ, ({ω | (k : ℕ∞) < T ω}).indicator (μ[Φ (k + 1) | ℱ k]) ≤ᵐ[μ]
      ({ω | (k : ℕ∞) < T ω}).indicator (fun ω ↦ Φ k ω - Θ * ℓ (Δ k ω))) (n : ℕ) :
    ∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω} ≤ Φ₀ / (Θ * ℓ δ_ε) := by
  let g : ℕ → ℝ := fun k ↦ ∫ ω in {ω | (k : ℕ∞) < T ω}, Φ k ω ∂μ
  have h_step : ∀ k : ℕ, Θ * ∫ ω in {ω | (k : ℕ∞) < T ω}, ℓ (Δ k ω) ∂μ ≤ g k - g (k + 1) := by
    intro k; have hs_k_F := hT_stop.measurableSet_gt k; have hs_k := ℱ.le k _ hs_k_F
    have h_ce := (setIntegral_condExp (ℱ.le k) (hΦ_int (k + 1)) hs_k_F).symm
    have h_dec_int : ∫ ω in {ω | (k : ℕ∞) < T ω}, (μ[Φ (k + 1) | ℱ k]) ω ∂μ ≤
        ∫ ω in {ω | (k : ℕ∞) < T ω}, (Φ k ω - Θ * ℓ (Δ k ω)) ∂μ := by
      have h_ind := integral_mono_ae (integrable_condExp.indicator hs_k)
        (((hΦ_int k).sub ((hℓΔ_int k).const_mul Θ)).indicator hs_k) (hΦ_dec k)
      rwa [integral_indicator hs_k, integral_indicator hs_k] at h_ind
    rw [integral_sub (hΦ_int k).integrableOn ((hℓΔ_int k).const_mul Θ).integrableOn,
      integral_const_mul] at h_dec_int
    have h_mono_set : g (k + 1) ≤ ∫ ω in {ω | (k : ℕ∞) < T ω}, Φ (k + 1) ω ∂μ :=
      setIntegral_mono_set (hΦ_int (k + 1)).integrableOn
        (Filter.Eventually.of_forall (hΦ_nonneg (k + 1)))
        (Filter.Eventually.of_forall fun ω (hω : ((k + 1 : ℕ) : ℕ∞) < T ω) ↦
          show (k : ℕ∞) < T ω from lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ k)) hω)
    have h_chain := (h_mono_set.trans_eq h_ce).trans h_dec_int; linarith
  have h_tele : ∑ k ∈ Finset.range n, (g k - g (k + 1)) = g 0 - g n := by
    induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have h_sum_le : Θ * ∑ k ∈ Finset.range n, ∫ ω in {ω | (k : ℕ∞) < T ω}, ℓ (Δ k ω) ∂μ ≤
      g 0 - g n := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun k _ ↦ h_step k).trans_eq h_tele
  have hg0 : g 0 ≤ Φ₀ :=
    (setIntegral_le_integral (hΦ_int 0) (Filter.Eventually.of_forall (hΦ_nonneg 0))).trans hΦ_zero
  have hgn : 0 ≤ g n := setIntegral_nonneg (ℱ.le n _ (hT_stop.measurableSet_gt n))
    fun ω _ ↦ hΦ_nonneg n ω
  have h_ell_step : ∀ k : ℕ, ℓ δ_ε * μ.real {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω} ≤
      ∫ ω in {ω | (k : ℕ∞) < T ω}, ℓ (Δ k ω) ∂μ := fun k ↦ by
    have hs_k_F := hT_stop.measurableSet_gt k; have hs_k := ℱ.le k _ hs_k_F
    have hs_lg : MeasurableSet {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω} :=
      ℱ.le k _ (hs_k_F.inter (measurableSet_Ici.preimage (hΔ_adapted k).measurable))
    have h_int_ind := integral_mono ((integrable_const (ℓ δ_ε)).indicator hs_lg)
      ((hℓΔ_int k).indicator hs_k) fun ω ↦ by
        dsimp only [Set.indicator, Set.mem_ofPred_eq]; split_ifs with h1 h2
        · exact hℓ_mono hδε.le (hδε.le.trans h1.2) h1.2
        · exact absurd h1.1 h2
        · exact hℓ_nonneg _ (delta_pos_of_lattice hδε hΔ_lattice k ω).le
        · exact le_rfl
    rwa [integral_indicator hs_lg, integral_indicator hs_k, setIntegral_const, smul_eq_mul,
      mul_comm] at h_int_ind
  refine (le_div_iff₀ (mul_pos hΘ hℓ_pos)).2 ?_
  rw [mul_comm, mul_assoc, Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ h_ell_step k) hΘ.le).trans
    (h_sum_le.trans (by linarith))

private lemma measurable_enat_toENNReal_of_stoppingTime {ℱ : Filtration ℕ m₀} {T : Ω → ℕ∞}
    (hT_stop : IsStoppingTime ℱ T) : Measurable (fun ω ↦ (T ω : ℝ≥0∞)) := by
  have h_fun : (fun ω ↦ (T ω : ℝ≥0∞)) =
      fun ω ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range n,
        ({ω | (k : ℕ∞) < T ω}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    ext ω; rw [enat_toENNReal_eq_tsum_ite, ENNReal.tsum_eq_iSup_nat]
    exact iSup_congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ by simp [Set.indicator]
  rw [h_fun]
  exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun k _ ↦
    measurable_const.indicator (ℱ.le k _ (hT_stop.measurableSet_gt k))

private lemma enat_toNat_cast_eq_toReal (T : Ω → ℕ∞) :
    (fun ω ↦ ((T ω).toNat : ℝ)) = fun ω ↦ ((T ω : ℝ≥0∞)).toReal := by
  ext ω; cases T ω using ENat.recTopCoe <;> simp

end Helpers

/-- Finite-horizon tail-sum bound for the Blanchet–Cartis–Menickelly–Scheinberg process. -/
theorem bcms_sum_measure_gt_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {Φ Δ W : ℕ → Ω → ℝ}
    {T : Ω → ℕ∞} {ℓ : ℝ → ℝ} {δ₀ δ_ε lam p Θ Φ₀ : ℝ} {j_ε : ℤ}
    (hδ₀ : 0 < δ₀) (hlam : 0 < lam)
    (hδε : δ_ε = δ₀ * Real.exp (lam * (j_ε : ℝ))) (hp_half : (1 / 2 : ℝ) < p)
    (hΘ : 0 < Θ) (hℓ_mono : MonotoneOn ℓ (Set.Ici 0)) (hℓ_pos : 0 < ℓ δ_ε)
    (hℓ_nonneg : ∀ d, 0 ≤ d → 0 ≤ ℓ d) (hT_stop : IsStoppingTime ℱ T)
    (hΦ_nonneg : ∀ k ω, 0 ≤ Φ k ω) (hΦ_int : ∀ k, Integrable (Φ k) μ)
    (hΦ_zero : ∫ ω, Φ 0 ω ∂μ ≤ Φ₀) (hΔ_adapted : ∀ k, StronglyMeasurable[ℱ k] (Δ k))
    (hΔ_zero : ∀ ω, δ_ε ≤ Δ 0 ω)
    (hΔ_lattice : ∀ k ω, ∃ i : ℤ, Δ k ω = δ_ε * Real.exp (lam * (i : ℝ)))
    (hℓΔ_int : ∀ k, Integrable (fun ω ↦ ℓ (Δ k ω)) μ)
    (hW_vals : ∀ k ω, W (k + 1) ω = 1 ∨ W (k + 1) ω = -1) (hW_meas : ∀ k, Measurable (W (k + 1)))
    (hW_prob : ∀ k, (fun _ : Ω ↦ p) ≤ᵐ[μ]
      μ[({ω | W (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k])
    (hΔ_rec : ∀ k : ℕ, ∀ ω, (k : ℕ∞) < T ω →
      min (Δ k ω * Real.exp (lam * W (k + 1) ω)) δ_ε ≤ Δ (k + 1) ω)
    (hΦ_dec : ∀ k : ℕ, ({ω | (k : ℕ∞) < T ω}).indicator (μ[Φ (k + 1) | ℱ k]) ≤ᵐ[μ]
      ({ω | (k : ℕ∞) < T ω}).indicator (fun ω ↦ Φ k ω - Θ * ℓ (Δ k ω))) (n : ℕ) :
    ∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω} ≤ p / (2 * p - 1) * (Φ₀ / (Θ * ℓ δ_ε)) := by
  have hδε_pos : 0 < δ_ε := by rw [hδε]; exact mul_pos hδ₀ (Real.exp_pos _)
  let f : ℕ → ℝ := fun k ↦ ∫ ω in {ω | (k : ℕ∞) < T ω}, bcmsU Δ δ_ε lam k ω ∂μ
  have h_sum_le := (Finset.sum_le_sum fun k _ ↦ bcmsU_one_step_integral hδε_pos hlam hT_stop
    hΔ_adapted hΔ_zero hΔ_lattice hW_vals hW_meas hW_prob hΔ_rec k).trans_eq
    (Finset.sum_range_sub f n)
  have hf0 : f 0 = 0 := by
    rw [show f 0 = ∫ _ω in {ω | ((0 : ℕ) : ℕ∞) < T ω}, (0 : ℝ) ∂μ from
      setIntegral_congr_fun (ℱ.le 0 _ (hT_stop.measurableSet_gt 0))
        fun ω _ ↦ bcmsU_zero hδε_pos hlam hΔ_zero ω, integral_zero]
  have hfn : f n ≤ 0 := setIntegral_nonpos (ℱ.le n _ (hT_stop.measurableSet_gt n))
    fun ω _ ↦ bcmsU_nonpos Δ δ_ε lam n ω
  have h_alg : (2 * p - 1) * (∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω ∧ Δ k ω < δ_ε}) -
      (1 - p) * (∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω}) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_le; linarith
  have h_sum_split : ∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω} =
      (∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω ∧ Δ k ω < δ_ε}) +
        (∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω}) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨h_disj, h_union⟩ := split_gt_disjoint_union (Δ := Δ) (T := T) δ_ε k
    rw [← h_union, measureReal_union h_disj (ℱ.le k _ ((hT_stop.measurableSet_gt k).inter
      (measurableSet_Ici.preimage (hΔ_adapted k).measurable)))]
  have h1 : ∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω} ≤
      (p / (2 * p - 1)) * ∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω ∧ δ_ε ≤ Δ k ω} := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2 * p - 1), h_sum_split]; linarith
  exact h1.trans (mul_le_mul_of_nonneg_left (bcms_sum_large_le hδε_pos hΘ hℓ_mono hℓ_pos
    hℓ_nonneg hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_lattice hℓΔ_int hΦ_dec n)
    (div_nonneg (by linarith) (by linarith)))

section BCMSMain

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {Φ Δ W : ℕ → Ω → ℝ} {T : Ω → ℕ∞} {ℓ : ℝ → ℝ}
  {δ₀ δ_ε lam p Θ Φ₀ : ℝ} {j_ε : ℤ}
variable (hδ₀ : 0 < δ₀) (hlam : 0 < lam)
  (hδε : δ_ε = δ₀ * Real.exp (lam * (j_ε : ℝ))) (hp_half : (1 / 2 : ℝ) < p)
  (hΘ : 0 < Θ) (hℓ_mono : MonotoneOn ℓ (Set.Ici 0)) (hℓ_pos : 0 < ℓ δ_ε)
  (hℓ_nonneg : ∀ d, 0 ≤ d → 0 ≤ ℓ d) (hT_stop : IsStoppingTime ℱ T)
  (hΦ_nonneg : ∀ k ω, 0 ≤ Φ k ω) (hΦ_int : ∀ k, Integrable (Φ k) μ)
  (hΦ_zero : ∫ ω, Φ 0 ω ∂μ ≤ Φ₀) (hΔ_adapted : ∀ k, StronglyMeasurable[ℱ k] (Δ k))
  (hΔ_zero : ∀ ω, δ_ε ≤ Δ 0 ω)
  (hΔ_lattice : ∀ k ω, ∃ i : ℤ, Δ k ω = δ_ε * Real.exp (lam * (i : ℝ)))
  (hℓΔ_int : ∀ k, Integrable (fun ω ↦ ℓ (Δ k ω)) μ)
  (hW_vals : ∀ k ω, W (k + 1) ω = 1 ∨ W (k + 1) ω = -1) (hW_meas : ∀ k, Measurable (W (k + 1)))

include hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos hℓ_nonneg hT_stop hΦ_nonneg hΦ_int
  hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals hW_meas

section BCMSLe

variable (hW_prob : ∀ k, (fun _ : Ω ↦ p) ≤ᵐ[μ]
    μ[({ω | W (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k])
  (hΔ_rec : ∀ k : ℕ, ∀ ω, (k : ℕ∞) < T ω →
    min (Δ k ω * Real.exp (lam * W (k + 1) ω)) δ_ε ≤ Δ (k + 1) ω)
  (hΦ_dec : ∀ k : ℕ, ({ω | (k : ℕ∞) < T ω}).indicator (μ[Φ (k + 1) | ℱ k]) ≤ᵐ[μ]
    ({ω | (k : ℕ∞) < T ω}).indicator (fun ω ↦ Φ k ω - Θ * ℓ (Δ k ω)))

include hW_prob hΔ_rec hΦ_dec

/-- Lebesgue integral upper bound on the stopping time `T`. -/
theorem bcms_lintegral_hittingTime_le :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (p / (2 * p - 1) * (Φ₀ / (Θ * ℓ δ_ε))) := by
  rw [lintegral_enat_eq_tsum_measure_gt_of_stoppingTime hT_stop, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ ?_
  have h_sum_ofReal : ∑ k ∈ Finset.range n, μ {ω | (k : ℕ∞) < T ω} =
      ENNReal.ofReal (∑ k ∈ Finset.range n, μ.real {ω | (k : ℕ∞) < T ω}) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  rw [h_sum_ofReal]
  exact ENNReal.ofReal_le_ofReal (bcms_sum_measure_gt_le hδ₀ hlam hδε hp_half hΘ
    hℓ_mono hℓ_pos hℓ_nonneg hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice
    hℓΔ_int hW_vals hW_meas hW_prob hΔ_rec hΦ_dec n)

/-- Lebesgue integral upper bound with `+ 1` slack. -/
theorem bcms_lintegral_hittingTime_le_add_one :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (p / (2 * p - 1) * (Φ₀ / (Θ * ℓ δ_ε)) + 1) :=
  (bcms_lintegral_hittingTime_le hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos hℓ_nonneg
    hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals hW_meas
    hW_prob hΔ_rec hΦ_dec).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Almost-sure finiteness `T < ⊤` of the stopping time. -/
theorem bcms_hittingTime_ae_lt_top : ∀ᵐ ω ∂μ, T ω < ⊤ := by
  have h_le := bcms_lintegral_hittingTime_le hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos
    hℓ_nonneg hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals
    hW_meas hW_prob hΔ_rec hΦ_dec
  exact (ae_lt_top (measurable_enat_toENNReal_of_stoppingTime hT_stop)
    (h_le.trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ hω ↦ ENat.toENNReal_lt_top.1 hω

/-- Integrability of `(T ω).toNat : ℝ`. -/
theorem bcms_integrable_hittingTime_toNat : Integrable (fun ω ↦ ((T ω).toNat : ℝ)) μ := by
  have h_le := bcms_lintegral_hittingTime_le hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos
    hℓ_nonneg hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals
    hW_meas hW_prob hΔ_rec hΦ_dec
  have h_int := integrable_toReal_of_lintegral_ne_top
    (measurable_enat_toENNReal_of_stoppingTime hT_stop).aemeasurable
    (h_le.trans_lt ENNReal.ofReal_lt_top).ne
  rwa [enat_toNat_cast_eq_toReal T]

/-- Expected hitting-time bound `E[T.toNat] ≤ p / (2p - 1) * (Φ₀ / (Θ * ℓ δ_ε))`. -/
theorem bcms_integral_hittingTime_toNat_le :
    ∫ ω, ((T ω).toNat : ℝ) ∂μ ≤ p / (2 * p - 1) * (Φ₀ / (Θ * ℓ δ_ε)) := by
  have h_le := bcms_lintegral_hittingTime_le hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos
    hℓ_nonneg hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals
    hW_meas hW_prob hΔ_rec hΦ_dec
  have h_ae := ae_lt_top (measurable_enat_toENNReal_of_stoppingTime hT_stop)
    (h_le.trans_lt ENNReal.ofReal_lt_top).ne
  rw [enat_toNat_cast_eq_toReal T,
    integral_toReal (measurable_enat_toENNReal_of_stoppingTime hT_stop).aemeasurable h_ae]
  have hΦ₀_nonneg : 0 ≤ Φ₀ := (integral_nonneg fun ω ↦ hΦ_nonneg 0 ω).trans hΦ_zero
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (div_nonneg (by linarith) (by linarith))
    (div_nonneg hΦ₀_nonneg (mul_pos hΘ hℓ_pos).le)) h_le

/-- Expected hitting-time bound with `+ 1` slack. -/
theorem bcms_integral_hittingTime_toNat_le_add_one :
    ∫ ω, ((T ω).toNat : ℝ) ∂μ ≤ p / (2 * p - 1) * (Φ₀ / (Θ * ℓ δ_ε)) + 1 :=
  (bcms_integral_hittingTime_toNat_le hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos hℓ_nonneg
    hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals hW_meas
    hW_prob hΔ_rec hΦ_dec).trans (le_add_of_nonneg_right zero_le_one)

end BCMSLe

section BCMSAeEq

variable (hW_prob : ∀ k,
    μ[({ω | W (k + 1) ω = 1}).indicator (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ] fun _ ↦ p)
  (hΔ_rec : ∀ k : ℕ, ∀ ω, (k : ℕ∞) < T ω →
    min (Δ k ω * Real.exp (lam * W (k + 1) ω)) δ_ε ≤ Δ (k + 1) ω)
  (hΦ_dec : ∀ k : ℕ, ({ω | (k : ℕ∞) < T ω}).indicator (μ[Φ (k + 1) | ℱ k]) ≤ᵐ[μ]
    ({ω | (k : ℕ∞) < T ω}).indicator (fun ω ↦ Φ k ω - Θ * ℓ (Δ k ω)))

include hW_prob hΔ_rec hΦ_dec

/-- Variant of `bcms_lintegral_hittingTime_le` accepting `=ᵐ[μ]` in `hW_prob`. -/
theorem bcms_lintegral_hittingTime_le_of_ae_eq :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (p / (2 * p - 1) * (Φ₀ / (Θ * ℓ δ_ε))) :=
  bcms_lintegral_hittingTime_le hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos hℓ_nonneg
    hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals hW_meas
    (fun k ↦ (hW_prob k).symm.le) hΔ_rec hΦ_dec

/-- Variant of `bcms_lintegral_hittingTime_le_add_one` accepting `=ᵐ[μ]` in `hW_prob`. -/
theorem bcms_lintegral_hittingTime_le_add_one_of_ae_eq :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (p / (2 * p - 1) * (Φ₀ / (Θ * ℓ δ_ε)) + 1) :=
  bcms_lintegral_hittingTime_le_add_one hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos hℓ_nonneg
    hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals hW_meas
    (fun k ↦ (hW_prob k).symm.le) hΔ_rec hΦ_dec

/-- Variant of `bcms_hittingTime_ae_lt_top` accepting `=ᵐ[μ]` in `hW_prob`. -/
theorem bcms_hittingTime_ae_lt_top_of_ae_eq : ∀ᵐ ω ∂μ, T ω < ⊤ :=
  bcms_hittingTime_ae_lt_top hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos hℓ_nonneg hT_stop
    hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals hW_meas
    (fun k ↦ (hW_prob k).symm.le) hΔ_rec hΦ_dec

/-- Variant of `bcms_integrable_hittingTime_toNat` accepting `=ᵐ[μ]` in `hW_prob`. -/
theorem bcms_integrable_hittingTime_toNat_of_ae_eq : Integrable (fun ω ↦ ((T ω).toNat : ℝ)) μ :=
  bcms_integrable_hittingTime_toNat hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos hℓ_nonneg
    hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals hW_meas
    (fun k ↦ (hW_prob k).symm.le) hΔ_rec hΦ_dec

/-- Variant of `bcms_integral_hittingTime_toNat_le` accepting `=ᵐ[μ]` in `hW_prob`. -/
theorem bcms_integral_hittingTime_toNat_le_of_ae_eq :
    ∫ ω, ((T ω).toNat : ℝ) ∂μ ≤ p / (2 * p - 1) * (Φ₀ / (Θ * ℓ δ_ε)) :=
  bcms_integral_hittingTime_toNat_le hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos hℓ_nonneg
    hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals hW_meas
    (fun k ↦ (hW_prob k).symm.le) hΔ_rec hΦ_dec

/-- Variant of `bcms_integral_hittingTime_toNat_le_add_one` accepting `=ᵐ[μ]` in `hW_prob`. -/
theorem bcms_integral_hittingTime_toNat_le_add_one_of_ae_eq :
    ∫ ω, ((T ω).toNat : ℝ) ∂μ ≤ p / (2 * p - 1) * (Φ₀ / (Θ * ℓ δ_ε)) + 1 :=
  bcms_integral_hittingTime_toNat_le_add_one hδ₀ hlam hδε hp_half hΘ hℓ_mono hℓ_pos
    hℓ_nonneg hT_stop hΦ_nonneg hΦ_int hΦ_zero hΔ_adapted hΔ_zero hΔ_lattice hℓΔ_int hW_vals
    hW_meas (fun k ↦ (hW_prob k).symm.le) hΔ_rec hΦ_dec

end BCMSAeEq

end BCMSMain

end

end Papers.arxiv_2107_03129
