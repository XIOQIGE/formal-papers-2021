module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00729.CapacityEstimates

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2110_00729.AprioriEstimates
import Papers.arxiv_2110_00729.CriticalMemoryShell
import Papers.arxiv_2110_00729.Preliminaries
import Papers.arxiv_2110_00729.ShiftedFluxEstimates
import Papers.arxiv_2110_00729.SpatialCapacityDensity
import Papers.arxiv_2110_00729.TestCutoffs
import Papers.arxiv_2110_00729.WeakSolution

/-!
# Critical Memory Nonexistence ($q = (p - 1) / \gamma$)

This module proves global nonexistence in the critical-memory regime $q = (p - 1) / \gamma$ for all
$p > 1$, $q > \max\{1, p - 1\}$, $0 < \gamma < 1$, and $c_3 > 0$ from Section 3 of
Kirane–Fino–Kerbal (`arXiv:2110.00729v1`) under standard Lean axioms, together with monotone
box-to-cylinder $L^q$ exhaustion helpers shared with the subcritical and critical-$q_c$ cases.

## Main declarations

* Shared box-exhaustion and triviality helpers (`Papers.arxiv_2110_00729`):
  `box_rpow_le_localizedCylinder_tildePhi`, `ae_nonneg_iUnion_of_global`,
  `integrableOn_rpow_iUnion_of_uniform_bound`, `ae_zero_of_forall_box_integral_zero`.
* Critical-memory nonexistence:
  `caratheodoryWeakSolution_ae_zero_of_criticalMemory`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`):
  Theorem 1.1 (`\label{theo2}`), Remark 1.3 (`\label{condition2}`), Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal Topology

section ExhaustionHelpers

/-- Lower bound comparing the integral of `u ^ q` on `(0, T₀) × ball 0 B₀` against the cutoff
integral `∫_{B_{T, B}} u ^ q * paperTildePhi B T k η` whenever `2 * T₀ ≤ T` and `B₀ ≤ B`. -/
theorem box_rpow_le_localizedCylinder_tildePhi {d : ℕ} {T₀ B₀ B T q k η : ℝ}
    (hT₀ : 0 < T₀) (hB₀ : 0 < B₀) (hT : 2 * T₀ ≤ T) (hB : B₀ ≤ B)
    (hq0 : 0 < q) (hk : 0 < k) (hη : 0 < η)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) :
    (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q ≤
      ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T k η z := by
  have hB_pos : 0 < B := lt_of_lt_of_le hB₀ hB
  have hT_pos : 0 < T := by linarith
  let E : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀
  have hEm : MeasurableSet E := measurableSet_Ioo.prod measurableSet_ball
  have hE_sub : E ⊆ localizedCylinder d T B := by
    intro z hz
    rw [mem_localizedCylinder_iff]
    refine ⟨hz.1.1, lt_of_lt_of_le hz.1.2 (by linarith), ?_⟩
    exact lt_of_lt_of_le (mem_ball_zero_iff.mp hz.2) (by linarith)
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  have hu_nn_E : ∀ᵐ z ∂volume.restrict E, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hE_sub le_rfl) hu_nn_cyl
  have huq_int_cyl : IntegrableOn (fun z ↦ u z ^ q) (localizedCylinder d T B) volume :=
    integrableOn_rpow_of_memLocalSpaceTimeLp (B := B) hq0 le_rfl hu_2q hu_nn
  have huq_int_E : IntegrableOn (fun z ↦ u z ^ q) E volume := huq_int_cyl.mono_set hE_sub
  have htilde_cont : Continuous (paperTildePhi (d := d) B T k η) :=
    (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
      fun _ ↦ Or.inr hk.le).mul ((continuous_timeCutoffPower T hη).comp continuous_fst)
  have huq_tilde_int_cyl : IntegrableOn (fun z ↦ u z ^ q * paperTildePhi B T k η z)
      (localizedCylinder d T B) volume :=
    integrableOn_mul_continuousOn_Icc_closedBall huq_int_cyl htilde_cont.continuousOn
  have huq_tilde_int_E : IntegrableOn (fun z ↦ u z ^ q * paperTildePhi B T k η z) E volume :=
    huq_tilde_int_cyl.mono_set hE_sub
  have htilde_lb : ∀ z ∈ E, (1 / 2 : ℝ) ^ η ≤ paperTildePhi B T k η z := by
    intro z hz
    have hx_le : ‖z.2‖ ≤ B := (mem_ball_zero_iff.mp hz.2).le.trans hB
    have hsp : paperSpatialProfile B z.2 ^ k = 1 := by
      rw [paperSpatialProfile_eq_one_of_norm_le hB_pos hx_le, Real.one_rpow]
    have ht_le : z.1 ≤ T := le_of_lt (lt_of_lt_of_le hz.1.2 (by linarith))
    have hhalf : (1 / 2 : ℝ) ≤ 1 - z.1 / T := by
      have hdiv : z.1 / T ≤ 1 / 2 := (div_le_iff₀ hT_pos).mpr (by linarith [hz.1.2])
      linarith
    have htm : (1 / 2 : ℝ) ^ η ≤ timeCutoffPower T η z.1 := by
      rw [timeCutoffPower_of_le hT_pos η ht_le]
      exact Real.rpow_le_rpow (by norm_num) hhalf hη.le
    rw [paperTildePhi_apply, hsp, one_mul]
    exact htm
  have hmono_E : (1 / 2 : ℝ) ^ η * ∫ z in E, u z ^ q ≤
      ∫ z in E, u z ^ q * paperTildePhi B T k η z := by
    rw [← integral_const_mul]
    refine integral_mono_ae (huq_int_E.const_mul _) huq_tilde_int_E ?_
    filter_upwards [ae_restrict_mem hEm, hu_nn_E] with z hz huz
    calc (1 / 2 : ℝ) ^ η * u z ^ q = u z ^ q * (1 / 2 : ℝ) ^ η := by ring
      _ ≤ u z ^ q * paperTildePhi B T k η z :=
          mul_le_mul_of_nonneg_left (htilde_lb z hz) (Real.rpow_nonneg huz q)
  have htilde_nn : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B),
      0 ≤ u z ^ q * paperTildePhi B T k η z := by
    filter_upwards [hu_nn_cyl] with z huz
    rw [paperTildePhi_apply]
    exact mul_nonneg (Real.rpow_nonneg huz q)
      (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (timeCutoffPower_nonneg T η z.1))
  exact hmono_E.trans (setIntegral_mono_set huq_tilde_int_cyl htilde_nn hE_sub.eventuallySubset)

/-- A global a.e.-nonnegativity witness on every finite slab `(0, T) × ℝ^d` implies a.e.
nonnegativity on `(0, ∞) × ℝ^d`. -/
theorem ae_nonneg_iUnion_of_global {d : ℕ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ T > 0, ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) :
    ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), 0 ≤ u z := by
  have huniv : (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) =
      ⋃ n : ℕ, spaceTimeSlab d ((n : ℝ) + 1) := by
    ext ⟨t, x⟩
    simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true, Set.mem_iUnion,
      mem_spaceTimeSlab_iff]
    constructor
    · intro ht0
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact ⟨n, ht0, lt_trans hn (by linarith)⟩
    · rintro ⟨_, ht0, _⟩
      exact ht0
  rw [huniv, ae_restrict_iUnion_iff]
  intro n
  exact hu ((n : ℝ) + 1) (by positivity)

/-- Monotone exhaustion integrability: uniform bounds on integrals of `u ^ q` over an increasing
sequence of boxes `Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n)` yield `IntegrableOn (u ^ q)` on the
countable union. -/
theorem integrableOn_rpow_iUnion_of_uniform_bound {d : ℕ} {q M : ℝ}
    {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_int : ∀ n : ℕ, IntegrableOn (fun z ↦ u z ^ q)
      (Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n)) volume)
    (hu_nn : ∀ᵐ z ∂volume.restrict (⋃ n : ℕ, Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n)), 0 ≤ u z)
    (hbd : ∀ n : ℕ, ∫ z in Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n), u z ^ q ≤ M) :
    IntegrableOn (fun z ↦ u z ^ q)
      (⋃ n : ℕ, Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n)) volume := by
  let E : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin d)) := fun n ↦
    Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n)
  have hE_dir : Directed (· ⊆ ·) E :=
    Monotone.directed_le fun m n hmn ↦
      Set.prod_mono (Set.Ioo_subset_Ioo_right (ha hmn)) (Metric.ball_subset_ball (hb hmn))
  have hm : AEStronglyMeasurable (fun z ↦ u z ^ q) (volume.restrict (⋃ n : ℕ, E n)) :=
    aestronglyMeasurable_iUnion_iff.mpr fun n ↦ (hu_int n).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, MeasureTheory.setLIntegral_iUnion_of_directed _ hE_dir]
  have hle_M : ⨆ n : ℕ, ∫⁻ z in E n, ‖u z ^ q‖ₑ ≤ ENNReal.ofReal M := by
    refine iSup_le fun n ↦ ?_
    have hu_nn_n : ∀ᵐ z ∂volume.restrict (E n), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono (Set.subset_iUnion E n) le_rfl) hu_nn
    have huq_nn_n : 0 ≤ᵐ[volume.restrict (E n)] fun z ↦ u z ^ q :=
      hu_nn_n.mono fun _ hz ↦ Real.rpow_nonneg hz q
    have heq : ∫⁻ z in E n, ‖u z ^ q‖ₑ = ENNReal.ofReal (∫ z in E n, u z ^ q) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hu_int n) huq_nn_n]
      refine lintegral_congr_ae ?_
      filter_upwards [huq_nn_n] with z hz
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hz]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (hbd n)
  exact lt_of_le_of_lt hle_M ENNReal.ofReal_lt_top

/-- If a nonnegative function `u` satisfies `∫_{(0, T₀) × B(0, B₀)} u ^ q = 0` for all
`T₀, B₀ > 0` with `q > 0`, then `u = 0` a.e. on `(0, ∞) × ℝ^d`. -/
theorem ae_zero_of_forall_box_integral_zero {d : ℕ} {q : ℝ} (hq0 : 0 < q)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_int : ∀ {T₀ B₀ : ℝ}, 0 < T₀ → 0 < B₀ →
      IntegrableOn (fun z ↦ u z ^ q) (Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀) volume)
    (hu_nn : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), 0 ≤ u z)
    (hzero : ∀ {T₀ B₀ : ℝ}, 0 < T₀ → 0 < B₀ →
      ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q = 0) :
    u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0 := by
  have huniv : (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) =
      ⋃ n : ℕ, Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Metric.ball 0 ((n : ℝ) + 1) := by
    ext ⟨t, x⟩
    simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true, Set.mem_iUnion, Set.mem_Ioo,
      Metric.mem_ball, dist_zero_right]
    constructor
    · intro ht0
      obtain ⟨n, hn⟩ := exists_nat_gt (max t ‖x‖)
      exact ⟨n, ⟨ht0, lt_of_le_of_lt (le_max_left _ _) (lt_trans hn (by linarith))⟩,
        lt_of_le_of_lt (le_max_right _ _) (lt_trans hn (by linarith))⟩
    · rintro ⟨_, ⟨ht0, _⟩, _⟩
      exact ht0
  change ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), u z = 0
  rw [huniv, ae_restrict_iUnion_iff]
  intro n
  let E : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Metric.ball 0 ((n : ℝ) + 1)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hE_sub : E ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
  have hu_nn_E : ∀ᵐ z ∂volume.restrict E, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hE_sub le_rfl) hu_nn
  have huq_nn_E : 0 ≤ᵐ[volume.restrict E] fun z ↦ u z ^ q :=
    hu_nn_E.mono fun _ hz ↦ Real.rpow_nonneg hz q
  have huq_zero : (fun z ↦ u z ^ q) =ᵐ[volume.restrict E] 0 :=
    (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae huq_nn_E (hu_int hpos hpos)).mp
      (hzero hpos hpos)
  filter_upwards [hu_nn_E, huq_zero] with z huz hzp
  dsimp only [Pi.zero_apply] at hzp
  exact (Real.rpow_eq_zero huz hq0.ne').mp hzp

end ExhaustionHelpers

section CriticalMemoryProof

private lemma setIntegral_rpow_le_of_integrableOn {d : ℕ} {q r : ℝ} (hr0 : 0 < r) (hrq : r < q)
    {S : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hS_fin : volume S < ⊤)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_int : IntegrableOn (fun z ↦ u z ^ q) S volume)
    (hu_nn : ∀ᵐ z ∂volume.restrict S, 0 ≤ u z) :
    ∫ z in S, u z ^ r ≤ (∫ z in S, u z ^ q) ^ (r / q) * (volume.real S) ^ ((q - r) / q) := by
  have hq0 : 0 < q := hr0.trans hrq
  have hqr : 0 < q - r := sub_pos.mpr hrq
  have hr1_gt : 1 < q / r := (one_lt_div hr0).mpr hrq
  have hr1_pos : 0 < q / r := div_pos hq0 hr0
  have hr2_pos : 0 < q / (q - r) := div_pos hq0 hqr
  have hconj : (q / r).HolderConjugate (q / (q - r)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent hr1_gt]
    field_simp [hr0.ne', hqr.ne']
  have _ : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS_fin.ne
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ u z ^ r
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  have hf_nn : 0 ≤ᵐ[volume.restrict S] f := hu_nn.mono fun _ hz ↦ Real.rpow_nonneg hz r
  have hg_nn : 0 ≤ᵐ[volume.restrict S] g := Eventually.of_forall fun _ ↦ zero_le_one
  have hf_m : AEStronglyMeasurable f (volume.restrict S) := by
    have hq_m := hu_int.aestronglyMeasurable
    have heq : f =ᵐ[volume.restrict S] fun z ↦ (u z ^ q) ^ (r / q) := by
      filter_upwards [hu_nn] with z huz
      dsimp only [f]
      rw [← Real.rpow_mul huz, mul_div_cancel₀ _ hq0.ne']
    exact ((hq_m.aemeasurable.pow_const (r / q)).aestronglyMeasurable).congr heq.symm
  have hf_Lp : MemLp f (ENNReal.ofReal (q / r)) (volume.restrict S) := by
    rw [← MeasureTheory.integrable_norm_rpow_iff hf_m (ENNReal.ofReal_pos.mpr hr1_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr1_pos.le]
    refine hu_int.congr ?_
    filter_upwards [hu_nn] with z huz
    have hfn : 0 ≤ f z := Real.rpow_nonneg huz r
    rw [Real.norm_of_nonneg hfn]
    dsimp only [f]
    rw [← Real.rpow_mul huz, mul_div_cancel₀ _ hr0.ne']
  have hg_Lp : MemLp g (ENNReal.ofReal (q / (q - r))) (volume.restrict S) := memLp_const 1
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf_nn hg_nn hf_Lp hg_Lp
  have h1_int : ∫ z in S, g z ^ (q / (q - r)) = volume.real S := by
    simp [g, smul_eq_mul]
  have hf_pow : (fun z ↦ f z ^ (q / r)) =ᵐ[volume.restrict S] fun z ↦ u z ^ q := by
    filter_upwards [hu_nn] with z huz
    dsimp only [f]
    rw [← Real.rpow_mul huz, mul_div_cancel₀ _ hr0.ne']
  rw [integral_congr_ae hf_pow, h1_int,
    show 1 / (q / r) = r / q by field_simp [hr0.ne', hq0.ne'],
    show 1 / (q / (q - r)) = (q - r) / q by field_simp [hqr.ne', hq0.ne']] at hholder
  simpa only [f, g, mul_one] using hholder

private lemma shell_weighted_integral_le {d : ℕ} {B₀ R q r M : ℝ}
    (hR : 0 < R) (hr0 : 0 < r) (hrq : r < q) (hM : 0 ≤ M)
    {D : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    (hD_sub : D ⊆ localizedCylinder d (2 * R) B₀)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) (2 * R) u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d (2 * R)), 0 ≤ u z)
    {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc 0 (2 * R) ×ˢ Metric.closedBall 0 (2 * B₀)))
    (hw_zero : ∀ z ∈ D, z.1 ∉ Set.Ioo R (2 * R) → w z = 0)
    (hw_le : ∀ z ∈ D, w z ≤ M) :
    ∫ z in D, u z ^ r * w z ≤
      M * (volume.real (openBall2B d B₀)) ^ ((q - r) / q) *
        (∫ z in Set.Ioo R (2 * R) ×ˢ openBall2B d B₀, u z ^ q) ^ (r / q) *
        R ^ ((q - r) / q) := by
  have hq0 : 0 < q := hr0.trans hrq
  have hqr : 0 < q - r := sub_pos.mpr hrq
  let S_R : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo R (2 * R) ×ˢ openBall2B d B₀
  have hSR_m : MeasurableSet S_R := measurableSet_Ioo.prod (measurableSet_openBall2B d B₀)
  have hSR_sub : S_R ⊆ localizedCylinder d (2 * R) B₀ :=
    Set.prod_mono (Set.Ioo_subset_Ioo_left hR.le) Set.Subset.rfl
  have hSR_fin : volume S_R < ⊤ :=
    lt_of_le_of_lt (measure_mono hSR_sub) (volume_localizedCylinder_lt_top' d (2 * R) B₀)
  have hur_cyl : IntegrableOn (fun z ↦ u z ^ r) (localizedCylinder d (2 * R) B₀) volume :=
    integrableOn_rpow_of_memLocalSpaceTimeLp (B := B₀) hr0 hrq.le hu_2q hu_nn
  have huq_cyl : IntegrableOn (fun z ↦ u z ^ q) (localizedCylinder d (2 * R) B₀) volume :=
    integrableOn_rpow_of_memLocalSpaceTimeLp (B := B₀) hq0 le_rfl hu_2q hu_nn
  have hur_SR : IntegrableOn (fun z ↦ u z ^ r) S_R volume := hur_cyl.mono_set hSR_sub
  have huq_SR : IntegrableOn (fun z ↦ u z ^ q) S_R volume := huq_cyl.mono_set hSR_sub
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d (2 * R) B₀), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d (2 * R) B₀) le_rfl)
      hu_nn
  have hu_nn_D : ∀ᵐ z ∂volume.restrict D, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hD_sub le_rfl) hu_nn_cyl
  have hu_nn_SR : ∀ᵐ z ∂volume.restrict S_R, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hSR_sub le_rfl) hu_nn_cyl
  have hw_int_D : IntegrableOn (fun z ↦ u z ^ r * w z) D volume :=
    (integrableOn_mul_continuousOn_Icc_closedBall hur_cyl hw_cont).mono_set hD_sub
  have hstep1 : ∫ z in D, u z ^ r * w z ≤ M * ∫ z in S_R, u z ^ r := by
    have hD_ind : ∫ z in D, u z ^ r * w z ≤
        ∫ z in D, M * S_R.indicator (fun z ↦ u z ^ r) z := by
      have hind_int : IntegrableOn (fun z ↦ M * S_R.indicator (fun z ↦ u z ^ r) z) D volume :=
        ((hur_SR.integrable_indicator hSR_m).mono_measure Measure.restrict_le_self).const_mul M
      refine integral_mono_ae hw_int_D hind_int ?_
      filter_upwards [ae_restrict_mem hDm, hu_nn_D] with z hzD huz
      by_cases hzt : z.1 ∈ Set.Ioo R (2 * R)
      · have hzSR : z ∈ S_R := ⟨hzt, (hD_sub hzD).2⟩
        rw [Set.indicator_of_mem hzSR]
        calc u z ^ r * w z ≤ u z ^ r * M :=
              mul_le_mul_of_nonneg_left (hw_le z hzD) (Real.rpow_nonneg huz r)
          _ = M * u z ^ r := by ring
      · rw [hw_zero z hzD hzt, mul_zero]
        by_cases hzSR : z ∈ S_R
        · rw [Set.indicator_of_mem hzSR]
          exact mul_nonneg hM (Real.rpow_nonneg huz r)
        · rw [Set.indicator_of_notMem hzSR, mul_zero]
    have hSR_ind : ∫ z in D, M * S_R.indicator (fun z ↦ u z ^ r) z ≤
        M * ∫ z in S_R, u z ^ r := by
      rw [integral_const_mul, MeasureTheory.setIntegral_indicator hSR_m]
      refine mul_le_mul_of_nonneg_left ?_ hM
      exact setIntegral_mono_set hur_SR (hu_nn_SR.mono fun _ h ↦ Real.rpow_nonneg h r)
        Set.inter_subset_right.eventuallySubset
    exact hD_ind.trans hSR_ind
  have hhold := setIntegral_rpow_le_of_integrableOn hr0 hrq hSR_fin huq_SR hu_nn_SR
  have hvol_SR : volume.real S_R = R * volume.real (openBall2B d B₀) := by
    rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      show 2 * R - R = R by ring, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le,
      Measure.real_def]
  have hhold' : ∫ z in S_R, u z ^ r ≤
      (volume.real (openBall2B d B₀)) ^ ((q - r) / q) *
        (∫ z in S_R, u z ^ q) ^ (r / q) * R ^ ((q - r) / q) := by
    rw [hvol_SR, Real.mul_rpow hR.le MeasureTheory.measureReal_nonneg] at hhold
    exact hhold.trans_eq (by ring)
  calc ∫ z in D, u z ^ r * w z ≤ M * ∫ z in S_R, u z ^ r := hstep1
    _ ≤ M * ((volume.real (openBall2B d B₀)) ^ ((q - r) / q) *
          (∫ z in S_R, u z ^ q) ^ (r / q) * R ^ ((q - r) / q)) :=
        mul_le_mul_of_nonneg_left hhold' hM
    _ = M * (volume.real (openBall2B d B₀)) ^ ((q - r) / q) *
          (∫ z in S_R, u z ^ q) ^ (r / q) * R ^ ((q - r) / q) := by ring

private lemma integrableOn_criticalMemory_strip {d : ℕ} {p q γ c₃ B₀ : ℝ}
    (hB₀ : 0 < B₀) (hp : 1 < p) (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc₃ : 0 < c₃) (hq_eq : q = (p - 1) / γ)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    (hu : IsGlobalCaratheodoryWeakSolution d p q γ A u₀ u) :
    IntegrableOn (fun z ↦ u z ^ q) (Set.Ioi 0 ×ˢ Metric.ball 0 B₀) volume := by
  set δ := 1 - γ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_sub1 : 0 < q - 1 := sub_pos.mpr hq1
  have hqp_pos : 0 < q - p + 1 := by linarith
  have he3_lt1 : 2 * (p - 1) / (p * q) < 1 := by
    rw [div_lt_one (mul_pos hp0 hq0)]
    rcases le_or_gt 2 p with hp2 | hp2 <;> nlinarith
  have he3_den : 0 < 1 - 2 * (p - 1) / (p * q) := sub_pos.mpr he3_lt1
  have hexp_zero : (q - p + 1) / q - δ = 0 := by
    rw [hq_eq]
    dsimp only [δ]
    field_simp [hγ0.ne', hp1.ne']
    ring
  have hexp_neg : (q - 1) / q - (δ + 1) < 0 := by
    have h1 : (q - 1) / q - (δ + 1) = -(1 / q) - δ := by field_simp [hq0.ne']; ring
    have hδ0 : 0 < δ := sub_pos.mpr hγ1
    linarith [div_pos one_pos hq0]
  obtain ⟨k, η, C, hk2, hη, hC, hbd⟩ :=
    capacity_subcritical_bound (d := d) hp hq hγ0 hγ1 hc₃
  let A₁ : ℝ := B₀ ^ ((d : ℝ) * (q - 1) / q)
  let A₂ : ℝ := B₀ ^ ((d : ℝ) * (q - p + 1) / q - p)
  let M_cap : ℝ := C * (A₁ ^ (q / (q - 1)) + A₂ ^ (q / (q - p + 1)) +
    (A₁ ^ ((p - 1) / p) * A₂ ^ (1 / p)) ^ (1 / (1 - 2 * (p - 1) / (p * q))))
  let M : ℝ := M_cap / (1 / 2 : ℝ) ^ η
  have hu_nn_global : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), 0 ≤ u z :=
    ae_nonneg_iUnion_of_global fun T hT ↦ (hu T hT).2.2.2.2.1
  have hunion : Set.Ioi (0 : ℝ) ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) B₀ =
      ⋃ n : ℕ, Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Metric.ball 0 B₀ := by
    ext ⟨t, x⟩
    simp only [Set.mem_prod, Set.mem_Ioi, Metric.mem_ball, dist_zero_right, Set.mem_iUnion,
      Set.mem_Ioo]
    constructor
    · rintro ⟨ht0, hx⟩
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact ⟨n, ⟨ht0, lt_trans hn (by linarith)⟩, hx⟩
    · rintro ⟨_, ⟨ht0, _⟩, hx⟩
      exact ⟨ht0, hx⟩
  rw [hunion]
  refine integrableOn_rpow_iUnion_of_uniform_bound (M := M) (a := fun n : ℕ ↦ (n : ℝ) + 1)
    (b := fun _ : ℕ ↦ B₀) (fun _ _ h ↦ by dsimp only; gcongr)
    (fun _ _ _ ↦ le_rfl) ?_ ?_ ?_
  · intro n
    let T_n : ℝ := 2 * ((n : ℝ) + 1)
    have hT_n : 0 < T_n := by positivity
    have hsub : Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Metric.ball 0 B₀ ⊆ localizedCylinder d T_n B₀ :=
      Set.prod_mono (Set.Ioo_subset_Ioo_right (by dsimp [T_n]; linarith))
        (Metric.ball_subset_ball (by linarith))
    exact (integrableOn_rpow_of_memLocalSpaceTimeLp (B := B₀) hq0 le_rfl (hu T_n hT_n).2.1
      (hu T_n hT_n).2.2.2.2.1).mono_set hsub
  · refine ae_mono (Measure.restrict_mono ?_ le_rfl) hu_nn_global
    rw [← hunion]
    exact Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
  · intro n
    let T_n : ℝ := 2 * ((n : ℝ) + 1)
    have hT_n_pos : 0 < T_n := by positivity
    have hT_n_ge1 : 1 ≤ T_n := by dsimp only [T_n]; linarith
    have hcap := hbd hB₀ hT_n_pos hAc hAp (hu T_n hT_n_pos)
    have hS1_le : capacityFactorOne d q δ B₀ T_n ≤ A₁ := by
      rw [capacityFactorOne_apply]
      have hT_le1 : T_n ^ ((q - 1) / q - (δ + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hT_n_ge1 hexp_neg.le
      exact mul_le_of_le_one_right (Real.rpow_nonneg hB₀.le _) hT_le1
    have hS2_eq : capacityFactorTwo d p q δ B₀ T_n = A₂ := by
      rw [capacityFactorTwo_apply, hexp_zero, Real.rpow_zero, mul_one]
    have hS1_nn : 0 ≤ capacityFactorOne d q δ B₀ T_n :=
      capacityFactorOne_nonneg d q δ hB₀ hT_n_pos
    have hS2_nn : 0 ≤ capacityFactorTwo d p q δ B₀ T_n :=
      capacityFactorTwo_nonneg d p q δ hB₀ hT_n_pos
    have hcap_le : ∫ z in localizedCylinder d T_n B₀,
          u z ^ q * paperTildePhi B₀ T_n (k : ℝ) η z ≤ M_cap := by
      refine hcap.trans ?_
      dsimp only [M_cap]
      have h1 : capacityFactorOne d q δ B₀ T_n ^ (q / (q - 1)) ≤ A₁ ^ (q / (q - 1)) :=
        Real.rpow_le_rpow hS1_nn hS1_le (div_nonneg hq0.le hq_sub1.le)
      have h2 : capacityFactorTwo d p q δ B₀ T_n ^ (q / (q - p + 1)) ≤ A₂ ^ (q / (q - p + 1)) := by
        rw [hS2_eq]
      have h3 : (capacityFactorOne d q δ B₀ T_n ^ ((p - 1) / p) *
            capacityFactorTwo d p q δ B₀ T_n ^ (1 / p)) ^ (1 / (1 - 2 * (p - 1) / (p * q))) ≤
          (A₁ ^ ((p - 1) / p) * A₂ ^ (1 / p)) ^ (1 / (1 - 2 * (p - 1) / (p * q))) := by
        refine Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hS1_nn _)
          (Real.rpow_nonneg hS2_nn _)) ?_ (one_div_nonneg.mpr he3_den.le)
        rw [hS2_eq]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hS1_nn hS1_le (div_nonneg hp1.le hp0.le))
          (Real.rpow_nonneg (Real.rpow_nonneg hB₀.le _) _)
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hC.le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hη_pos : 0 < η := by linarith [sub_pos.mpr hγ1]
    have hbox := box_rpow_le_localizedCylinder_tildePhi (B := B₀) (T := T_n)
      (by positivity : 0 < (n : ℝ) + 1) hB₀ le_rfl le_rfl hq0 hk_pos hη_pos
      (hu T_n hT_n_pos).2.1 (hu T_n hT_n_pos).2.2.2.2.1
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ η := Real.rpow_pos_of_pos (by norm_num) η
    have hle := hbox.trans hcap_le
    rw [le_div_iff₀' hhalf_pos]
    exact hle

/-- **Critical-memory nonexistence ($q = (p - 1) / \gamma$)**: for $p > 1$, $q > \max\{1, p - 1\}$,
$0 < \gamma < 1$, $c_3 > 0$, and $q = (p - 1) / \gamma$, any global Carathéodory weak solution
for a flux satisfying (1.10) vanishes almost everywhere on $(0, \infty) \times \mathbb{R}^d$. -/
theorem caratheodoryWeakSolution_ae_zero_of_criticalMemory {d : ℕ} {p q γ c₃ : ℝ}
    (hp : 1 < p) (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc₃ : 0 < c₃)
    (hq_eq : q = (p - 1) / γ)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    (hu : IsGlobalCaratheodoryWeakSolution d p q γ A u₀ u) :
    u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hqp_div : 1 < q / (p - 1) := (one_lt_div hp1).mpr hqp
  have hu_nn_global : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), 0 ≤ u z :=
    ae_nonneg_iUnion_of_global fun T hT ↦ (hu T hT).2.2.2.2.1
  have hu_int_loc : ∀ {T₀ B₀ : ℝ}, 0 < T₀ → 0 < B₀ →
      IntegrableOn (fun z ↦ u z ^ q) (Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀) volume := by
    intro T₀ B₀ hT₀ hB₀
    exact (integrableOn_rpow_of_memLocalSpaceTimeLp (B := B₀) hq0 le_rfl (hu T₀ hT₀).2.1
      (hu T₀ hT₀).2.2.2.2.1).mono_set
      (Set.prod_mono Set.Subset.rfl (Metric.ball_subset_ball (by linarith)))
  refine ae_zero_of_forall_box_integral_zero hq0 hu_int_loc hu_nn_global fun {T₀ B₀} hT₀ hB₀ ↦ ?_
  have hint_strip : IntegrableOn (fun z ↦ u z ^ q) (Set.Ioi 0 ×ˢ openBall2B d B₀) volume := by
    rw [openBall2B_def]
    exact integrableOn_criticalMemory_strip (by positivity : 0 < 2 * B₀) hp hq hγ0 hγ1 hc₃ hq_eq
      hAc hAp hu
  let mα : ℝ := max (-1 : ℝ) (max (1 - p) (1 - q / (p - 1)))
  have hmα_neg : mα < 0 := max_lt (by norm_num) (max_lt (by linarith) (by linarith))
  let α : ℝ := mα / 2
  have hα_gt_m : mα < α := by dsimp [α]; linarith
  have hα_lt : α < 0 := div_neg_of_neg_of_pos hmα_neg two_pos
  have hα_gt1 : -1 < α := lt_of_le_of_lt (le_max_left _ _) hα_gt_m
  have hα_gtp : 1 - p < α := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hα_gt_m
  have hα_gtq : 1 - q / (p - 1) < α :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hα_gt_m
  have hr1_pos : 0 < p - 1 + α := by linarith
  have hr1_lt : p - 1 + α < q := by linarith
  have hr2_pos : 0 < α + 1 := by linarith
  have hr2_lt : α + 1 < q := by linarith
  have hr3_pos : 0 < (1 - α) * (p - 1) := mul_pos (by linarith) hp1
  have hr3_lt : (1 - α) * (p - 1) < q := by
    linarith [(lt_div_iff₀ hp1).mp (by linarith : 1 - α < q / (p - 1))]
  let k : ℕ := Nat.ceil p + 2
  have hk2 : 2 ≤ k := by omega
  have hkp : p ≤ (k : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast (by omega : Nat.ceil p ≤ k))
  obtain ⟨C_flux, hCflux, hflux⟩ := flux_linear_bound_separable hp hc₃ hα_gt1 hα_gtp hα_lt
  obtain ⟨C_dt, hCdt, hdt_le⟩ := exists_abs_deriv_dyadicShellTime_le (1 - γ) 1
  obtain ⟨C_sp, hCsp, hsp_le⟩ := exists_spatialGradCapDensity_le (d := d) hp hkp
  let V : ℝ := volume.real (openBall2B d B₀)
  have hV : 0 ≤ V := MeasureTheory.measureReal_nonneg
  let c₀ : ℝ := (1 / 4 : ℝ) * (2 : ℝ) ^ (-γ)
  let c_lhs : ℝ := c₀ * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q
  let B_cap : ℝ := C_sp * B₀ ^ (-p)
  let M_I2 : ℝ := C_dt * V ^ ((q - 1) / q)
  let M_K1 : ℝ := B_cap * V ^ ((q - (p - 1 + α)) / q)
  let M_K2 : ℝ := C_dt * V ^ ((q - (α + 1)) / q)
  let M_K3 : ℝ := B_cap * V ^ ((q - (1 - α) * (p - 1)) / q)
  let C_13 : ℝ := C_flux * M_K1 ^ ((p - 1) / p) * M_K3 ^ (1 / p)
  let C_23 : ℝ := C_flux * M_K2 ^ ((p - 1) / p) * M_K3 ^ (1 / p)
  let C_tot : ℝ := max M_I2 (max C_13 C_23)
  have hB_cap : 0 ≤ B_cap := by dsimp [B_cap]; positivity
  have hMI2 : 0 ≤ M_I2 := by dsimp [M_I2]; positivity
  have hMK1 : 0 ≤ M_K1 := by dsimp [M_K1]; positivity
  have hMK2 : 0 ≤ M_K2 := by dsimp [M_K2]; positivity
  have hMK3 : 0 ≤ M_K3 := by dsimp [M_K3]; positivity
  have hC13 : 0 ≤ C_13 := by dsimp [C_13]; positivity
  have hC23 : 0 ≤ C_23 := by dsimp [C_23]; positivity
  let R₀ : ℝ := max 1 (2 * T₀)
  let R : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ)
  let I_shell : ℕ → ℝ := fun n ↦
    ∫ z in Set.Ioo (R n) (2 * R n) ×ˢ openBall2B d B₀, u z ^ q
  have hI_shell_nn : ∀ n, 0 ≤ I_shell n := fun n ↦ by
    have hRn : 0 < R n := by dsimp [R, R₀]; positivity
    have hsub : Set.Ioo (R n) (2 * R n) ×ˢ openBall2B d B₀ ⊆ spaceTimeSlab d (2 * R n) :=
      (Set.prod_mono (Set.Ioo_subset_Ioo_left hRn.le) Set.Subset.rfl).trans
        (localizedCylinder_subset_spaceTimeSlab d (2 * R n) B₀)
    have hu_nn_SR : ∀ᵐ z ∂volume.restrict (Set.Ioo (R n) (2 * R n) ×ˢ openBall2B d B₀), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono hsub le_rfl) (hu (2 * R n) (by positivity)).2.2.2.2.1
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nn_SR] with z huz
    exact Real.rpow_nonneg huz q
  have hexp_I2 : -(1 - γ) - 1 + (q - 1) / q < 0 := by
    have h1 : -(1 - γ) - 1 + (q - 1) / q = -(1 - γ) - 1 / q := by field_simp [hq0.ne']; ring
    linarith [div_pos one_pos hq0, show (-1 : ℝ) / q = -(1 / q) by ring]
  have hexp_13 : (-(1 - γ) + (q - (p - 1 + α)) / q) * ((p - 1) / p) +
      (-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p) = 0 := by
    have hγq : γ * q = p - 1 := by rw [hq_eq]; field_simp [hγ0.ne']
    have heq : (-(1 - γ) + (q - (p - 1 + α)) / q) * ((p - 1) / p) +
        (-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p) =
        (γ * q - (p - 1)) / q := by
      field_simp [hp0.ne', hq0.ne']; ring
    rw [heq, hγq, sub_self, zero_div]
  have hexp_23 : (-(1 - γ) - 1 + (q - (α + 1)) / q) * ((p - 1) / p) +
      (-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p) < 0 := by
    have hγq : γ * q = p - 1 := by rw [hq_eq]; field_simp [hγ0.ne']
    have heq : (-(1 - γ) - 1 + (q - (α + 1)) / q) * ((p - 1) / p) +
        (-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p) =
        ((γ * q - (p - 1)) * p + (p - 1) * (p - q - 2)) / (p * q) := by
      field_simp [hp0.ne', hq0.ne']; ring
    rw [heq, hγq, sub_self, zero_mul, zero_add]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp1 (by linarith)) (mul_pos hp0 hq0)
  have hstep_n : ∀ n : ℕ, c_lhs ≤ C_tot *
      (I_shell n ^ (1 / q) + I_shell n ^ ((p - 1) / q) +
        I_shell n ^ (2 * (p - 1) / (p * q))) := by
    intro n
    set Rn := R n
    have hRn1 : 1 ≤ Rn := by dsimp [Rn, R, R₀]; linarith [le_max_left (1 : ℝ) (2 * T₀)]
    have hRn0 : 0 < Rn := zero_lt_one.trans_le hRn1
    have hRn_T0 : 2 * T₀ ≤ Rn := by
      dsimp [Rn, R, R₀]
      linarith [le_max_right (1 : ℝ) (2 * T₀)]
    let ψ_t : ℝ → ℝ := dyadicShellTime Rn (1 - γ) 1
    have hψt_cd : ContDiff ℝ 1 ψ_t := contDiff_dyadicShellTime Rn (1 - γ) 1
    have hψt_nn : ∀ t ∈ Set.Icc 0 (2 * Rn), 0 ≤ ψ_t t :=
      fun t _ ↦ dyadicShellTime_nonneg hRn0 (1 - γ) 1 t
    have hψt_zero : ∀ t, 2 * Rn ≤ t → ψ_t t = 0 :=
      fun t ht ↦ dyadicShellTime_eq_zero_of_ge hRn0 (1 - γ) le_rfl ht
    have hmem := memory_pairing_dyadicShellTime_ge hT₀ hB₀ hRn_T0 hγ0 hγ1 le_rfl (by omega : 1 ≤ k)
      (hu (2 * Rn) (by positivity)).2.1 (hu (2 * Rn) (by positivity)).2.2.2.2.1 hq1
    have hlin := linear_weak_inequality_separable hB₀ (by positivity : 0 < 2 * Rn) hp
      (by omega : 1 ≤ k) hAc hAp (hu (2 * Rn) (by positivity)) hψt_cd hψt_nn hψt_zero
    have hfl := hflux hB₀ (by positivity : 0 < 2 * Rn) hq hα_gtq hγ0 hγ1 hk2 hkp hAc hAp
      (hu (2 * Rn) (by positivity)) hψt_cd hψt_nn hψt_zero
    have hψt_supp_zero : ∀ t, t ∉ Set.Ioo Rn (2 * Rn) → ψ_t t = 0 ∧ deriv ψ_t t = 0 := by
      intro t ht
      have hsub : Set.Icc (11 * Rn / 8) (15 * Rn / 8) ⊆ Set.Ioo Rn (2 * Rn) :=
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht_not : t ∉ tsupport ψ_t :=
        fun hm ↦ ht (hsub (tsupport_dyadicShellTime_subset hRn0 (1 - γ) le_rfl hm))
      have h1 : ψ_t t = 0 := image_eq_zero_of_notMem_tsupport ht_not
      have hev : ψ_t =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport ψ_t).isOpen_compl.mem_nhds ht_not] with s hs
        exact image_eq_zero_of_notMem_tsupport hs
      exact ⟨h1, by rw [hev.deriv_eq, deriv_const]⟩
    have hw_dt_cont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        |deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k)
        (Set.Icc 0 (2 * Rn) ×ˢ Metric.closedBall 0 (2 * B₀)) :=
      ((((hψt_cd.continuous_deriv le_rfl).abs.comp continuous_fst).mul
        (((contDiff_paperSpatialProfile B₀ (n := 1)).continuous.pow k).comp
          continuous_snd))).continuousOn
    have hw_sp_cont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ψ_t z.1 * spatialGradCapDensity p B₀ k z.2)
        (Set.Icc 0 (2 * Rn) ×ˢ Metric.closedBall 0 (2 * B₀)) :=
      ((hψt_cd.continuous.comp continuous_fst).mul
        ((continuous_spatialGradCapDensity hp hkp).comp continuous_snd)).continuousOn
    have hdt_pt : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
        |deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k ≤ C_dt * Rn ^ (-(1 - γ) - 1) := by
      intro z
      calc |deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k
          ≤ |deriv ψ_t z.1| * 1 := mul_le_mul_of_nonneg_left
              (pow_le_one₀ (paperSpatialProfile_nonneg B₀ z.2) (paperSpatialProfile_le_one B₀ z.2))
              (abs_nonneg _)
        _ ≤ C_dt * Rn ^ (-(1 - γ) - 1) := by rw [mul_one]; exact hdt_le Rn z.1 hRn0
    have hsp_pt : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
        ψ_t z.1 * spatialGradCapDensity p B₀ k z.2 ≤ Rn ^ (-(1 - γ)) * B_cap := by
      intro z
      exact mul_le_mul (dyadicShellTime_le hRn0 (1 - γ) 1 z.1) (hsp_le B₀ z.2 hB₀)
        (spatialGradCapDensity_nonneg p B₀ k z.2) (Real.rpow_nonneg hRn0.le _)
    have hcyl_m := measurableSet_localizedCylinder d (2 * Rn) B₀
    have hann_m : MeasurableSet (Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀) :=
      measurableSet_Ioo.prod (measurableSet_annulusB d B₀)
    have hann_sub : Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀ ⊆ localizedCylinder d (2 * Rn) B₀ :=
      Set.prod_mono Set.Subset.rfl (annulusB_subset_openBall2B d B₀)
    have hI2_raw := shell_weighted_integral_le hRn0 zero_lt_one hq1 (by positivity) hcyl_m
      Set.Subset.rfl (hu (2 * Rn) (by positivity)).2.1
      (hu (2 * Rn) (by positivity)).2.2.2.2.1 hw_dt_cont
      (fun z _ ht ↦ by rw [(hψt_supp_zero z.1 ht).2, abs_zero, zero_mul])
      (fun z _ ↦ hdt_pt z)
    have hI2_eq : ∫ z in localizedCylinder d (2 * Rn) B₀,
          u z * |deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k =
        ∫ z in localizedCylinder d (2 * Rn) B₀,
          u z ^ (1 : ℝ) * (|deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k) :=
      setIntegral_congr_fun hcyl_m fun z _ ↦ by rw [Real.rpow_one, mul_assoc]
    have hI2_le : ∫ z in localizedCylinder d (2 * Rn) B₀,
          u z * |deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k ≤
        M_I2 * I_shell n ^ (1 / q) := by
      rw [hI2_eq]
      refine hI2_raw.trans ?_
      calc C_dt * Rn ^ (-(1 - γ) - 1) * V ^ ((q - 1) / q) * I_shell n ^ (1 / q) *
            Rn ^ ((q - 1) / q)
          = M_I2 * I_shell n ^ (1 / q) * Rn ^ (-(1 - γ) - 1 + (q - 1) / q) := by
            rw [Real.rpow_add hRn0]; dsimp only [M_I2, V]; ring
        _ ≤ M_I2 * I_shell n ^ (1 / q) * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hRn1 hexp_I2.le)
            (mul_nonneg (mul_nonneg hCdt.le (Real.rpow_nonneg hV _))
              (Real.rpow_nonneg (hI_shell_nn n) _))
        _ = M_I2 * I_shell n ^ (1 / q) := mul_one _
    have hK1_raw := shell_weighted_integral_le hRn0 hr1_pos hr1_lt (by positivity) hann_m
      hann_sub (hu (2 * Rn) (by positivity)).2.1 (hu (2 * Rn) (by positivity)).2.2.2.2.1
      hw_sp_cont (fun z _ ht ↦ by rw [(hψt_supp_zero z.1 ht).1, zero_mul]) (fun z _ ↦ hsp_pt z)
    have hK1_le : ∫ z in Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀,
          u z ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B₀ k z.2 ≤
        M_K1 * I_shell n ^ ((p - 1 + α) / q) * Rn ^ (-(1 - γ) + (q - (p - 1 + α)) / q) := by
      have heq : ∫ z in Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀,
            u z ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B₀ k z.2 =
          ∫ z in Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀,
            u z ^ (p - 1 + α) * (ψ_t z.1 * spatialGradCapDensity p B₀ k z.2) :=
        setIntegral_congr_fun hann_m fun z _ ↦ mul_assoc _ _ _
      rw [heq]
      refine hK1_raw.trans_eq ?_
      rw [Real.rpow_add hRn0]; dsimp only [M_K1, V]; ring
    have hK2_raw := shell_weighted_integral_le hRn0 hr2_pos hr2_lt (by positivity) hcyl_m
      Set.Subset.rfl (hu (2 * Rn) (by positivity)).2.1 (hu (2 * Rn) (by positivity)).2.2.2.2.1
      hw_dt_cont (fun z _ ht ↦ by rw [(hψt_supp_zero z.1 ht).2, abs_zero, zero_mul])
      (fun z _ ↦ hdt_pt z)
    have hK2_le : ∫ z in localizedCylinder d (2 * Rn) B₀,
          u z ^ (α + 1) * |deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k ≤
        M_K2 * I_shell n ^ ((α + 1) / q) * Rn ^ (-(1 - γ) - 1 + (q - (α + 1)) / q) := by
      have heq : ∫ z in localizedCylinder d (2 * Rn) B₀,
            u z ^ (α + 1) * |deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k =
          ∫ z in localizedCylinder d (2 * Rn) B₀,
            u z ^ (α + 1) * (|deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k) :=
        setIntegral_congr_fun hcyl_m fun z _ ↦ mul_assoc _ _ _
      rw [heq]
      refine hK2_raw.trans_eq ?_
      rw [Real.rpow_add hRn0]; dsimp only [M_K2, V]; ring
    have hK3_raw := shell_weighted_integral_le hRn0 hr3_pos hr3_lt (by positivity) hann_m
      hann_sub (hu (2 * Rn) (by positivity)).2.1 (hu (2 * Rn) (by positivity)).2.2.2.2.1
      hw_sp_cont (fun z _ ht ↦ by rw [(hψt_supp_zero z.1 ht).1, zero_mul]) (fun z _ ↦ hsp_pt z)
    have hK3_le : ∫ z in Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀,
          u z ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B₀ k z.2 ≤
        M_K3 * I_shell n ^ (((1 - α) * (p - 1)) / q) *
          Rn ^ (-(1 - γ) + (q - (1 - α) * (p - 1)) / q) := by
      have heq : ∫ z in Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀,
            u z ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B₀ k z.2 =
          ∫ z in Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀,
            u z ^ ((1 - α) * (p - 1)) * (ψ_t z.1 * spatialGradCapDensity p B₀ k z.2) :=
        setIntegral_congr_fun hann_m fun z _ ↦ mul_assoc _ _ _
      rw [heq]
      refine hK3_raw.trans_eq ?_
      rw [Real.rpow_add hRn0]; dsimp only [M_K3, V]; ring
    let K₁ : ℝ := ∫ z in Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀,
      u z ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B₀ k z.2
    let K₂ : ℝ := ∫ z in localizedCylinder d (2 * Rn) B₀,
      u z ^ (α + 1) * |deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k
    let K₃ : ℝ := ∫ z in Set.Ioo 0 (2 * Rn) ×ˢ annulusB d B₀,
      u z ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B₀ k z.2
    have hK1_nn : 0 ≤ K₁ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem hann_m, ae_mono (Measure.restrict_mono (hann_sub.trans
        (localizedCylinder_subset_spaceTimeSlab d (2 * Rn) B₀)) le_rfl)
        (hu (2 * Rn) (by positivity)).2.2.2.2.1] with z hz huz
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg huz _) (hψt_nn z.1 (Ioo_subset_Icc_self hz.1)))
        (spatialGradCapDensity_nonneg p B₀ k z.2)
    have hK2_nn : 0 ≤ K₂ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono
        (localizedCylinder_subset_spaceTimeSlab d (2 * Rn) B₀) le_rfl)
        (hu (2 * Rn) (by positivity)).2.2.2.2.1] with z huz
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg huz _) (abs_nonneg _))
        (pow_nonneg (paperSpatialProfile_nonneg B₀ z.2) k)
    have hK3_nn : 0 ≤ K₃ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem hann_m, ae_mono (Measure.restrict_mono (hann_sub.trans
        (localizedCylinder_subset_spaceTimeSlab d (2 * Rn) B₀)) le_rfl)
        (hu (2 * Rn) (by positivity)).2.2.2.2.1] with z hz huz
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg huz _) (hψt_nn z.1 (Ioo_subset_Icc_self hz.1)))
        (spatialGradCapDensity_nonneg p B₀ k z.2)
    have hsubadd : (K₁ + K₂) ^ ((p - 1) / p) ≤ K₁ ^ ((p - 1) / p) + K₂ ^ ((p - 1) / p) :=
      Real.rpow_add_le_add_rpow hK1_nn hK2_nn (div_nonneg hp1.le hp0.le)
        ((div_le_one hp0).mpr (by linarith))
    have hK3_pow : K₃ ^ (1 / p) ≤ M_K3 ^ (1 / p) *
        I_shell n ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
        Rn ^ ((-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p)) := by
      have hp_r := Real.rpow_le_rpow hK3_nn hK3_le (one_div_nonneg.mpr hp0.le)
      rw [Real.mul_rpow (mul_nonneg hMK3 (Real.rpow_nonneg (hI_shell_nn n) _))
            (Real.rpow_nonneg hRn0.le _),
        Real.mul_rpow hMK3 (Real.rpow_nonneg (hI_shell_nn n) _),
        ← Real.rpow_mul (hI_shell_nn n), ← Real.rpow_mul hRn0.le] at hp_r
      exact hp_r
    have hK1_pow : K₁ ^ ((p - 1) / p) ≤ M_K1 ^ ((p - 1) / p) *
        I_shell n ^ (((p - 1 + α) / q) * ((p - 1) / p)) *
        Rn ^ ((-(1 - γ) + (q - (p - 1 + α)) / q) * ((p - 1) / p)) := by
      have hp_r := Real.rpow_le_rpow hK1_nn hK1_le (div_nonneg hp1.le hp0.le)
      rw [Real.mul_rpow (mul_nonneg hMK1 (Real.rpow_nonneg (hI_shell_nn n) _))
            (Real.rpow_nonneg hRn0.le _),
        Real.mul_rpow hMK1 (Real.rpow_nonneg (hI_shell_nn n) _),
        ← Real.rpow_mul (hI_shell_nn n), ← Real.rpow_mul hRn0.le] at hp_r
      exact hp_r
    have hK2_pow : K₂ ^ ((p - 1) / p) ≤ M_K2 ^ ((p - 1) / p) *
        I_shell n ^ (((α + 1) / q) * ((p - 1) / p)) *
        Rn ^ ((-(1 - γ) - 1 + (q - (α + 1)) / q) * ((p - 1) / p)) := by
      have hp_r := Real.rpow_le_rpow hK2_nn hK2_le (div_nonneg hp1.le hp0.le)
      rw [Real.mul_rpow (mul_nonneg hMK2 (Real.rpow_nonneg (hI_shell_nn n) _))
            (Real.rpow_nonneg hRn0.le _),
        Real.mul_rpow hMK2 (Real.rpow_nonneg (hI_shell_nn n) _),
        ← Real.rpow_mul (hI_shell_nn n), ← Real.rpow_mul hRn0.le] at hp_r
      exact hp_r
    have hI_13 : I_shell n ^ (((p - 1 + α) / q) * ((p - 1) / p)) *
        I_shell n ^ (((1 - α) * (p - 1) / q) * (1 / p)) = I_shell n ^ ((p - 1) / q) := by
      rcases eq_or_lt_of_le (hI_shell_nn n) with h0 | hpos
      · have he1 : ((p - 1 + α) / q) * ((p - 1) / p) ≠ 0 := by positivity
        have he2 : ((1 - α) * (p - 1) / q) * (1 / p) ≠ 0 := by positivity
        have he3 : (p - 1) / q ≠ 0 := by positivity
        rw [← h0, Real.zero_rpow he1, Real.zero_rpow he2, Real.zero_rpow he3, mul_zero]
      · rw [← Real.rpow_add hpos]; congr 1; field_simp [hp0.ne', hq0.ne']; ring
    have hI_23 : I_shell n ^ (((α + 1) / q) * ((p - 1) / p)) *
        I_shell n ^ (((1 - α) * (p - 1) / q) * (1 / p)) =
        I_shell n ^ (2 * (p - 1) / (p * q)) := by
      rcases eq_or_lt_of_le (hI_shell_nn n) with h0 | hpos
      · have he1 : ((α + 1) / q) * ((p - 1) / p) ≠ 0 := by positivity
        have he2 : ((1 - α) * (p - 1) / q) * (1 / p) ≠ 0 := by positivity
        have he3 : 2 * (p - 1) / (p * q) ≠ 0 := by positivity
        rw [← h0, Real.zero_rpow he1, Real.zero_rpow he2, Real.zero_rpow he3, mul_zero]
      · rw [← Real.rpow_add hpos]; congr 1; field_simp [hp0.ne', hq0.ne']; ring
    have hR_13 : Rn ^ ((-(1 - γ) + (q - (p - 1 + α)) / q) * ((p - 1) / p)) *
        Rn ^ ((-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p)) = 1 := by
      rw [← Real.rpow_add hRn0, hexp_13, Real.rpow_zero]
    have hR_23 : Rn ^ ((-(1 - γ) - 1 + (q - (α + 1)) / q) * ((p - 1) / p)) *
        Rn ^ ((-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p)) ≤ 1 := by
      rw [← Real.rpow_add hRn0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hRn1 hexp_23.le
    have hcomb13 : C_flux * K₁ ^ ((p - 1) / p) * K₃ ^ (1 / p) ≤
        C_13 * I_shell n ^ ((p - 1) / q) := by
      have h_nn1 : 0 ≤ M_K1 ^ ((p - 1) / p) *
          I_shell n ^ (((p - 1 + α) / q) * ((p - 1) / p)) *
          Rn ^ ((-(1 - γ) + (q - (p - 1 + α)) / q) * ((p - 1) / p)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hMK1 _) (Real.rpow_nonneg (hI_shell_nn n) _))
          (Real.rpow_nonneg hRn0.le _)
      have hmul := mul_le_mul hK1_pow hK3_pow (Real.rpow_nonneg hK3_nn _) h_nn1
      calc C_flux * K₁ ^ ((p - 1) / p) * K₃ ^ (1 / p)
          = C_flux * (K₁ ^ ((p - 1) / p) * K₃ ^ (1 / p)) := mul_assoc _ _ _
        _ ≤ C_flux * ((M_K1 ^ ((p - 1) / p) *
                I_shell n ^ (((p - 1 + α) / q) * ((p - 1) / p)) *
                Rn ^ ((-(1 - γ) + (q - (p - 1 + α)) / q) * ((p - 1) / p))) *
              (M_K3 ^ (1 / p) * I_shell n ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
                Rn ^ ((-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p)))) :=
            mul_le_mul_of_nonneg_left hmul hCflux.le
        _ = C_13 * (I_shell n ^ (((p - 1 + α) / q) * ((p - 1) / p)) *
                I_shell n ^ (((1 - α) * (p - 1) / q) * (1 / p))) *
              (Rn ^ ((-(1 - γ) + (q - (p - 1 + α)) / q) * ((p - 1) / p)) *
                Rn ^ ((-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p))) := by
            dsimp only [C_13]; ring
        _ = C_13 * I_shell n ^ ((p - 1) / q) := by rw [hI_13, hR_13, mul_one]
    have hcomb23 : C_flux * K₂ ^ ((p - 1) / p) * K₃ ^ (1 / p) ≤
        C_23 * I_shell n ^ (2 * (p - 1) / (p * q)) := by
      have h_nn2 : 0 ≤ M_K2 ^ ((p - 1) / p) *
          I_shell n ^ (((α + 1) / q) * ((p - 1) / p)) *
          Rn ^ ((-(1 - γ) - 1 + (q - (α + 1)) / q) * ((p - 1) / p)) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hMK2 _) (Real.rpow_nonneg (hI_shell_nn n) _))
          (Real.rpow_nonneg hRn0.le _)
      have hmul := mul_le_mul hK2_pow hK3_pow (Real.rpow_nonneg hK3_nn _) h_nn2
      calc C_flux * K₂ ^ ((p - 1) / p) * K₃ ^ (1 / p)
          = C_flux * (K₂ ^ ((p - 1) / p) * K₃ ^ (1 / p)) := mul_assoc _ _ _
        _ ≤ C_flux * ((M_K2 ^ ((p - 1) / p) *
                I_shell n ^ (((α + 1) / q) * ((p - 1) / p)) *
                Rn ^ ((-(1 - γ) - 1 + (q - (α + 1)) / q) * ((p - 1) / p))) *
              (M_K3 ^ (1 / p) * I_shell n ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
                Rn ^ ((-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p)))) :=
            mul_le_mul_of_nonneg_left hmul hCflux.le
        _ = C_23 * (I_shell n ^ (((α + 1) / q) * ((p - 1) / p)) *
                I_shell n ^ (((1 - α) * (p - 1) / q) * (1 / p))) *
              (Rn ^ ((-(1 - γ) - 1 + (q - (α + 1)) / q) * ((p - 1) / p)) *
                Rn ^ ((-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p))) := by
            dsimp only [C_23]; ring
        _ = C_23 * I_shell n ^ (2 * (p - 1) / (p * q)) *
              (Rn ^ ((-(1 - γ) - 1 + (q - (α + 1)) / q) * ((p - 1) / p)) *
                Rn ^ ((-(1 - γ) + (q - (1 - α) * (p - 1)) / q) * (1 / p))) := by
            rw [hI_23]
        _ ≤ C_23 * I_shell n ^ (2 * (p - 1) / (p * q)) * 1 :=
            mul_le_mul_of_nonneg_left hR_23 (mul_nonneg hC23 (Real.rpow_nonneg (hI_shell_nn n) _))
        _ = C_23 * I_shell n ^ (2 * (p - 1) / (p * q)) := mul_one _
    have hflux_comb : C_flux * (K₁ + K₂) ^ ((p - 1) / p) * K₃ ^ (1 / p) ≤
        C_13 * I_shell n ^ ((p - 1) / q) + C_23 * I_shell n ^ (2 * (p - 1) / (p * q)) := by
      calc C_flux * (K₁ + K₂) ^ ((p - 1) / p) * K₃ ^ (1 / p)
          ≤ C_flux * (K₁ ^ ((p - 1) / p) + K₂ ^ ((p - 1) / p)) * K₃ ^ (1 / p) := by gcongr
        _ = C_flux * K₁ ^ ((p - 1) / p) * K₃ ^ (1 / p) +
              C_flux * K₂ ^ ((p - 1) / p) * K₃ ^ (1 / p) := by ring
        _ ≤ _ := add_le_add hcomb13 hcomb23
    calc c_lhs
        ≤ Real.Gamma (1 - γ) * ∫ z in spaceTimeSlab d (2 * Rn),
            MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
              (ψ_t z.1 * paperSpatialProfile B₀ z.2 ^ k) := hmem
      _ ≤ (∫ z in localizedCylinder d (2 * Rn) B₀,
            ‖A z.1 z.2 (u z) (slabWeakGrad (2 * Rn) u z)‖ *
              ‖ψ_t z.1 • ∇ (fun y ↦ paperSpatialProfile B₀ y ^ k) z.2‖) +
            ∫ z in localizedCylinder d (2 * Rn) B₀,
              u z * |deriv ψ_t z.1| * paperSpatialProfile B₀ z.2 ^ k := hlin
      _ ≤ C_flux * (K₁ + K₂) ^ ((p - 1) / p) * K₃ ^ (1 / p) +
            M_I2 * I_shell n ^ (1 / q) := add_le_add hfl hI2_le
      _ ≤ (C_13 * I_shell n ^ ((p - 1) / q) + C_23 * I_shell n ^ (2 * (p - 1) / (p * q))) +
            M_I2 * I_shell n ^ (1 / q) := add_le_add hflux_comb le_rfl
      _ = M_I2 * I_shell n ^ (1 / q) + C_13 * I_shell n ^ ((p - 1) / q) +
            C_23 * I_shell n ^ (2 * (p - 1) / (p * q)) := by ring
      _ ≤ C_tot * I_shell n ^ (1 / q) + C_tot * I_shell n ^ ((p - 1) / q) +
            C_tot * I_shell n ^ (2 * (p - 1) / (p * q)) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg (hI_shell_nn n) _)
          · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg (hI_shell_nn n) _)
          · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg (hI_shell_nn n) _)
      _ = C_tot * (I_shell n ^ (1 / q) + I_shell n ^ ((p - 1) / q) +
            I_shell n ^ (2 * (p - 1) / (p * q))) := by ring
  let S_strip : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi 0 ×ˢ openBall2B d B₀
  have hshell_eq : ∀ n : ℕ, I_shell n =
      ∫ z in S_strip, (Set.Ioo (R n) (2 * R n) ×ˢ openBall2B d B₀).indicator
        (fun z ↦ u z ^ q) z := by
    intro n
    have hRn0 : 0 < R n := by dsimp [R, R₀]; positivity
    have hEm : MeasurableSet (Set.Ioo (R n) (2 * R n) ×ˢ openBall2B d B₀) :=
      measurableSet_Ioo.prod (measurableSet_openBall2B d B₀)
    have hEsub : Set.Ioo (R n) (2 * R n) ×ˢ openBall2B d B₀ ⊆ S_strip :=
      Set.prod_mono (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hRn0.le)) Set.Subset.rfl
    rw [MeasureTheory.setIntegral_indicator hEm, Set.inter_eq_self_of_subset_right hEsub]
  have hshell_tend : Tendsto I_shell atTop (𝓝 0) := by
    rw [show I_shell = fun n ↦ ∫ z in S_strip,
        (Set.Ioo (R n) (2 * R n) ×ˢ openBall2B d B₀).indicator (fun z ↦ u z ^ q) z from
      funext hshell_eq]
    have hlim : Tendsto (fun n ↦ ∫ z in S_strip,
        (Set.Ioo (R n) (2 * R n) ×ˢ openBall2B d B₀).indicator (fun z ↦ u z ^ q) z)
        atTop (𝓝 (∫ _ in S_strip, (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun z ↦ ‖u z ^ q‖)
        (fun n ↦ hint_strip.aestronglyMeasurable.indicator
          (measurableSet_Ioo.prod (measurableSet_openBall2B d B₀)))
        hint_strip.norm
        (fun n ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self _ _) ?_
      refine Eventually.of_forall fun z ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt z.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnot : z ∉ Set.Ioo (R n) (2 * R n) ×ˢ openBall2B d B₀ := by
        intro hz
        have hRn_ge : R₀ + (N : ℝ) ≤ R n := by dsimp [R]; gcongr
        have h1 : (0 : ℝ) ≤ R₀ := le_trans zero_le_one (le_max_left _ _)
        linarith [hz.1.1, hN, hRn_ge, h1]
      rw [Set.indicator_of_notMem hnot]
    simpa only [integral_zero] using hlim
  have hc : Continuous (fun y : ℝ ↦
      C_tot * (y ^ (1 / q) + y ^ ((p - 1) / q) + y ^ (2 * (p - 1) / (p * q)))) :=
    continuous_const.mul (((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).add
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))).add
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)))
  have hy0 : C_tot * ((0 : ℝ) ^ (1 / q) + (0 : ℝ) ^ ((p - 1) / q) +
      (0 : ℝ) ^ (2 * (p - 1) / (p * q))) = 0 := by
    rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
      Real.zero_rpow (by positivity), add_zero, add_zero, mul_zero]
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      C_tot * (I_shell n ^ (1 / q) + I_shell n ^ ((p - 1) / q) +
        I_shell n ^ (2 * (p - 1) / (p * q)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hy0] using hc.continuousAt.tendsto.comp hshell_tend
  have hclhs_le : c_lhs ≤ 0 := ge_of_tendsto hrhs_tend (Eventually.of_forall hstep_n)
  have hbox_nn : 0 ≤ ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q := by
    refine integral_nonneg_of_ae ?_
    have hsub : Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀ ⊆
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
    have hu_nn_box : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hu_nn_global
    filter_upwards [hu_nn_box] with z huz
    exact Real.rpow_nonneg huz q
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hclhs_nn : 0 ≤ c_lhs := mul_nonneg hc₀_pos.le hbox_nn
  have hclhs_eq : c_lhs = 0 := le_antisymm hclhs_le hclhs_nn
  exact (mul_eq_zero.mp hclhs_eq).resolve_left hc₀_pos.ne'

end CriticalMemoryProof

end Papers.arxiv_2110_00729

end
