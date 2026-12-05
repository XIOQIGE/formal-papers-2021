module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyan Qin, Huoxiong Wu, Qingying Xue, "The
   limiting weak type behaviors and The lower bound for a new weak $L\log L$ type norm of strong
   maximal operators", arXiv:2104.03497 (v1), https://arxiv.org/abs/2104.03497. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03497.LinearMaximal

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Operator Best-Constant Lower Bounds (`Corollary 1.1`) and One-Dimensional Bounds

This module formalizes Corollary 1.1 from Qin–Wu–Xue (`arXiv:2104.03497`, v1,
`QWX-210408-2.tex`:159–162, 466–485) under standard Lean axioms:

* `eucBall`: the Euclidean open unit ball `{x : Fin n → ℝ | ∑ i, (x i) ^ 2 < 1}`.
* `tendsto_strongMaximal_eucBall_one_left`, `tendsto_centeredStrongMaximal_eucBall_one_left`,
  `tendsto_strongMaximal_metricBall_one_left`, `tendsto_centeredStrongMaximal_metricBall_one_left`:
  the $\lambda \to 1^-$ limiting weak-type identities for `2 ≤ n` on both the Euclidean open unit
  ball and the `Metric.ball 0 1` unit cube.
* `corollary1_strongMaximal`, `corollary1_centeredStrongMaximal`: operator-norm lower bounds for
  `2 ≤ n`.
* `operatorNormStrongMaximal_dim_one`, `operatorNormCenteredStrongMaximal_dim_one`,
  `corollary1_strongMaximal_dim_one_counterexample`,
  `corollary1_centeredStrongMaximal_dim_one_counterexample`: exact/sharp `n = 1` operator-norm
  bounds and refutations of the unguarded `n = 1` literal statement of Corollary 1.1
  (`QWX-210408-2.tex`:161).
-/

public section

namespace Papers.arxiv_2104_03497

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Unit Balls in `Fin n → ℝ` -/

/-- The Euclidean open unit ball `{x : Fin n → ℝ | ∑ i, (x i) ^ 2 < 1}`. -/
def eucBall (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∑ i, (x i) ^ 2 < 1}

theorem eucBall_def (n : ℕ) : eucBall n = {x : Fin n → ℝ | ∑ i, (x i) ^ 2 < 1} := by rfl

@[simp]
theorem mem_eucBall {n : ℕ} {x : Fin n → ℝ} : x ∈ eucBall n ↔ ∑ i, (x i) ^ 2 < 1 := by rfl

private lemma isOpen_eucBall (n : ℕ) : IsOpen (eucBall n) :=
  isOpen_lt (by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2) continuous_const

private lemma eucBall_nonempty (n : ℕ) : (eucBall n).Nonempty :=
  ⟨0, by simp [mem_eucBall]⟩

private lemma eucBall_subset_cubeBox_one (n : ℕ) : eucBall n ⊆ cubeBox n 1 := by
  intro x hx; rw [mem_eucBall] at hx; rw [mem_cubeBox]
  intro i
  have hsq : (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  have hlt1 : (x i) ^ 2 < 1 := hsq.trans_lt hx
  have habs : |x i| < 1 := by nlinarith [abs_nonneg (x i), sq_abs (x i)]
  exact abs_le.mp habs.le

private lemma volume_closure_sdiff_eucBall {n : ℕ} (hn : 1 ≤ n) :
    volume (closure (eucBall n) \ eucBall n) = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let closedEuc : Set (Fin n → ℝ) := {x | ∑ i, (x i) ^ 2 ≤ 1}
  have hclosed : IsClosed closedEuc :=
    isClosed_le (by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∑ i, (x i) ^ 2) continuous_const
  have hsub_closed : closure (eucBall n) ⊆ closedEuc :=
    closure_minimal (fun _ hx ↦ (mem_eucBall.mp hx).le) hclosed
  have hsub_sphere : closure (eucBall n) \ eucBall n ⊆
      (WithLp.toLp 2) ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro x ⟨hx_cl, hx_not⟩
    have hle : ∑ i, (x i) ^ 2 ≤ 1 := hsub_closed hx_cl
    have hge : 1 ≤ ∑ i, (x i) ^ 2 := by simpa [mem_eucBall] using hx_not
    have hsum1 : ∑ i, (x i) ^ 2 = 1 := le_antisymm hle hge
    change dist (WithLp.toLp 2 x) (0 : EuclideanSpace ℝ (Fin n)) = 1
    rw [dist_zero_right]
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Real.norm_eq_abs, sq_abs] using hsum1
    nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  have hsphere :
      volume ((WithLp.toLp 2) ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = 0 := by
    rw [(PiLp.volume_preserving_toLp (Fin n)).measure_preimage
        Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
    exact Measure.addHaar_sphere_of_ne_zero volume (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero
  exact measure_mono_null hsub_sphere hsphere

private lemma metricBall_one_eq_pi_Ioo {n : ℕ} (hn : 1 ≤ n) :
    Metric.ball (0 : Fin n → ℝ) 1 = Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ext x
  simp only [Metric.mem_ball, dist_pi_lt_iff zero_lt_one, Real.dist_eq, Pi.zero_apply, sub_zero,
    abs_lt, Set.mem_univ_pi, Set.mem_Ioo]

private lemma volume_closure_sdiff_metricBall {n : ℕ} (hn : 1 ≤ n) :
    volume (closure (Metric.ball (0 : Fin n → ℝ) 1) \ Metric.ball (0 : Fin n → ℝ) 1) = 0 := by
  have hsub : closure (Metric.ball (0 : Fin n → ℝ) 1) \ Metric.ball (0 : Fin n → ℝ) 1 ⊆
      cubeBox n 1 \ Metric.ball (0 : Fin n → ℝ) 1 := by
    refine Set.sdiff_subset_sdiff_left (closure_minimal (fun x hx ↦ ?_) ?_)
    · rw [metricBall_one_eq_pi_Ioo hn] at hx
      exact mem_cubeBox.mpr fun k ↦ ⟨(hx k trivial).1.le, (hx k trivial).2.le⟩
    · rw [cubeBox_def]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hvol_cube : volume (cubeBox n 1) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
    simpa only [mul_one] using volume_cubeBox n zero_le_one
  have hvol_ball : volume (Metric.ball (0 : Fin n → ℝ) 1) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
    rw [metricBall_one_eq_pi_Ioo hn, Real.volume_pi_Ioo]
    simp only [sub_neg_eq_add, one_add_one_eq_two, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  have hball_sub : Metric.ball (0 : Fin n → ℝ) 1 ⊆ cubeBox n 1 := by
    rw [metricBall_one_eq_pi_Ioo hn]
    exact fun x hx ↦ mem_cubeBox.mpr fun k ↦ ⟨(hx k trivial).1.le, (hx k trivial).2.le⟩
  have hdiff0 : volume (cubeBox n 1 \ Metric.ball (0 : Fin n → ℝ) 1) = 0 := by
    rw [measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet
        (hvol_ball ▸ ENNReal.ofReal_ne_top),
      hvol_cube, hvol_ball, tsub_self]
  exact measure_mono_null hsub hdiff0

/-! ### 2. Limiting $\lambda \to 1^-$ Behavior on Bounded Open Jordan Sets -/

private lemma centeredStrongMaximal_indicator_eq_one_of_mem {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsOpen B) {x : Fin n → ℝ} (hx : x ∈ B) :
    centeredStrongMaximal (B.indicator (1 : (Fin n → ℝ) → ℝ)) x = 1 := by
  let f := B.indicator (1 : (Fin n → ℝ) → ℝ)
  refine le_antisymm (centeredStrongMaximal_le_of_forall_le (fun y ↦ ?_) x) ?_
  · by_cases hy : y ∈ B <;> simp [hy]
  · obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hB x hx
    let U := Set.univ.pi fun i : Fin n ↦ Set.Ioo (x i - r) (x i + r)
    have hU_sub : U ⊆ B := fun y hy ↦ hr_ball <| (dist_pi_lt_iff hr).mpr fun i ↦ by
      rw [Real.dist_eq, abs_lt]
      have hyi : x i - r < y i ∧ y i < x i + r := hy i trivial
      exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hU_rect : IsAxisParallelRect n U := isAxisParallelRect_pi_Ioo fun _ ↦ by linarith
    have havg : ⨍⁻ y in U, ‖f y‖ₑ ∂volume = 1 := by
      rw [setLAverage_congr_fun hU_meas (g := fun _ ↦ (1 : ℝ≥0∞))
        fun y hy ↦ by simp [f, Set.indicator_of_mem (hU_sub hy)]]
      exact setLAverage_one hU_rect.volume_pos.ne' hU_rect.volume_ne_top
    exact havg.ge.trans (setLAverage_centeredOpenBox_le_centeredStrongMaximal f fun _ ↦ hr)

private lemma strongMaximal_indicator_eq_one_of_mem {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsOpen B) {x : Fin n → ℝ} (hx : x ∈ B) :
    strongMaximal (B.indicator (1 : (Fin n → ℝ) → ℝ)) x = 1 := by
  refine le_antisymm (strongMaximal_le_of_forall_le (fun y ↦ ?_) x) ?_
  · by_cases hy : y ∈ B <;> simp [hy]
  · exact (centeredStrongMaximal_indicator_eq_one_of_mem hB hx).ge.trans
      (centeredStrongMaximal_le_strongMaximal _ x)

private lemma length_inter_ball_ge {a b x δ : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hδ : 0 < δ) :
    min (b - a) δ ≤ min b (x + δ) - max a (x - δ) := by
  rcases le_total b (x + δ) with hb | hb <;> rcases le_total (x - δ) a with ha | ha
  · rw [min_eq_left hb, max_eq_left ha]; exact min_le_left _ _
  · rw [min_eq_left hb, max_eq_right ha]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hb, max_eq_left ha]; exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hb, max_eq_right ha]; exact (min_le_right _ _).trans (by linarith)

private lemma min_le_mul_of_le_four_mul {d δ M : ℝ} (hd0 : 0 < d) (hdM : d ≤ 4 * M)
    (hδ : 0 < δ) (hM : 0 < M) : min 1 (δ / (4 * M)) * d ≤ min d δ := by
  refine le_min ?_ ?_
  · exact mul_le_of_le_one_left hd0.le (min_le_left _ _)
  · calc min 1 (δ / (4 * M)) * d ≤ (δ / (4 * M)) * (4 * M) :=
          mul_le_mul (min_le_right _ _) hdM hd0.le (by positivity)
      _ = δ := by field_simp [hM.ne']

private lemma strongMaximal_indicator_lt_one_of_not_mem_closure {n : ℕ}
    {B : Set (Fin n → ℝ)} (hB_open : IsOpen B) {M : ℝ} (hM : 0 < M)
    (hB_bdd : B ⊆ cubeBox n M) {x : Fin n → ℝ} (hx : x ∉ closure B) :
    strongMaximal (B.indicator (1 : (Fin n → ℝ) → ℝ)) x < 1 := by
  let f := B.indicator (1 : (Fin n → ℝ) → ℝ)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
  let δ : ℝ := min δ₀ M
  have hδ : 0 < δ := lt_min hδ₀ hM
  have hdisj : Disjoint (Metric.ball x δ) B := Set.disjoint_left.mpr fun y hyB' hyB ↦
    hball₀ (Metric.ball_subset_ball (min_le_left _ _) hyB') (subset_closure hyB)
  let γ : ℝ := min 1 (δ / (4 * M))
  have hγ_pos : 0 < γ := lt_min zero_lt_one (by positivity)
  have hγ_le : γ ≤ 1 := min_le_left _ _
  have hγn_pos : 0 < γ ^ n := pow_pos hγ_pos n
  have hγn_le : γ ^ n ≤ 1 := pow_le_one₀ hγ_pos.le hγ_le
  let c : ℝ := max (1 / 2) (1 - γ ^ n)
  have hc_nonneg : 0 ≤ c := le_trans (by norm_num) (le_max_left _ _)
  have hc_lt : c < 1 := max_lt (by norm_num) (by linarith)
  suffices hle : strongMaximal f x ≤ ENNReal.ofReal c from
    hle.trans_lt (ENNReal.ofReal_lt_one.mpr hc_lt)
  refine strongMaximal_le fun R hR hxR ↦ ?_
  obtain ⟨I, a, b, hab, rfl⟩ := isAxisParallelRect_iff_Ioo_Icc.mp hR
  have hint : ∫⁻ y in Set.univ.pi I, ‖f y‖ₑ ∂volume = volume (Set.univ.pi I ∩ B) := by
    rw [← lintegral_indicator hR.measurableSet]
    have hpt : ∀ y, (Set.univ.pi I).indicator (fun z ↦ ‖f z‖ₑ) y =
        (Set.univ.pi I ∩ B).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
      by_cases h1 : y ∈ Set.univ.pi I <;> by_cases h2 : y ∈ B <;> simp [f, h1, h2]
    simp_rw [hpt, lintegral_indicator (hR.measurableSet.inter hB_open.measurableSet),
      setLIntegral_one]
  rw [setLAverage_eq, hint,
    ENNReal.div_le_iff_le_mul (.inl hR.volume_pos.ne') (.inl hR.volume_ne_top)]
  have hvol_pi : volume (Set.univ.pi I) = ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
    rw [volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ le_antisymm ?_ ?_
    · exact (measure_mono (hab i).2.2).trans_eq Real.volume_Icc
    · exact Real.volume_Ioo.symm.trans_le (measure_mono (hab i).2.1)
  by_cases hlong : ∃ i₀ : Fin n, 4 * M < b i₀ - a i₀
  · obtain ⟨i₀, hi₀⟩ := hlong
    let R' : Set (Fin n → ℝ) :=
      Set.univ.pi fun i ↦ if i = i₀ then Set.Icc (-M) M else Set.Icc (a i) (b i)
    have hsubR' : Set.univ.pi I ∩ B ⊆ R' := fun y ⟨hyR, hyB⟩ i _ ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte]; exact mem_cubeBox.mp (hB_bdd hyB) i
      · simp only [hi, ↓reduceIte]; exact (hab i).2.2 (hyR i trivial)
    have hvolR' : volume R' =
        ENNReal.ofReal (2 * M) * ∏ i ∈ Finset.univ.erase i₀, ENNReal.ofReal (b i - a i) := by
      rw [show R' = _ from rfl, volume_pi_pi,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1
      · simp only [↓reduceIte, Real.volume_Icc, sub_neg_eq_add, two_mul]
      · exact Finset.prod_congr rfl fun i hi ↦ by
          simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, Real.volume_Icc]
    have hvol_split : volume (Set.univ.pi I) =
        ENNReal.ofReal (b i₀ - a i₀) *
          ∏ i ∈ Finset.univ.erase i₀, ENNReal.ofReal (b i - a i) := by
      rw [hvol_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hcoeff : ENNReal.ofReal (2 * M) ≤ ENNReal.ofReal c * ENNReal.ofReal (b i₀ - a i₀) := by
      rw [← ENNReal.ofReal_mul hc_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 2 * M = (1 / 2) * (4 * M) := by ring
        _ ≤ c * (b i₀ - a i₀) :=
            mul_le_mul (le_max_left _ _) hi₀.le (by positivity) hc_nonneg
    calc volume (Set.univ.pi I ∩ B)
        ≤ volume R' := measure_mono hsubR'
      _ = ENNReal.ofReal (2 * M) *
            ∏ i ∈ Finset.univ.erase i₀, ENNReal.ofReal (b i - a i) := hvolR'
      _ ≤ (ENNReal.ofReal c * ENNReal.ofReal (b i₀ - a i₀)) *
            ∏ i ∈ Finset.univ.erase i₀, ENNReal.ofReal (b i - a i) :=
          mul_le_mul_left hcoeff _
      _ = ENNReal.ofReal c * volume (Set.univ.pi I) := by rw [hvol_split]; ring
  · push Not at hlong
    let U : Set (Fin n → ℝ) :=
      Set.univ.pi fun i ↦ Set.Ioo (max (a i) (x i - δ)) (min (b i) (x i + δ))
    have hU_sub_pi : U ⊆ Set.univ.pi I := fun y hy i _ ↦ (hab i).2.1
      ⟨(le_max_left _ _).trans_lt (hy i trivial).1, (hy i trivial).2.trans_le (min_le_left _ _)⟩
    have hU_sub_ball : U ⊆ Metric.ball x δ := fun y hy ↦ (dist_pi_lt_iff hδ).mpr fun i ↦ by
      rw [Real.dist_eq, abs_lt]
      have hyi := hy i trivial
      exact ⟨by linarith [(le_max_right (a i) (x i - δ)).trans_lt hyi.1],
        by linarith [hyi.2.trans_le (min_le_right (b i) (x i + δ))]⟩
    have hsub_diff : Set.univ.pi I ∩ B ⊆ Set.univ.pi I \ U :=
      fun y ⟨hyR, hyB⟩ ↦ ⟨hyR, fun hyU ↦ Set.disjoint_left.mp hdisj (hU_sub_ball hyU) hyB⟩
    have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hU_vol : ENNReal.ofReal (γ ^ n) * volume (Set.univ.pi I) ≤ volume U := by
      have hcoord : ∀ i : Fin n,
          ENNReal.ofReal (γ * (b i - a i)) ≤
            ENNReal.ofReal (min (b i) (x i + δ) - max (a i) (x i - δ)) := fun i ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hxi := (hab i).2.2 (hxR i trivial)
        exact (min_le_mul_of_le_four_mul (sub_pos.mpr (hab i).1) (hlong i) hδ hM).trans
          (length_inter_ball_ge hxi.1 hxi.2 hδ)
      rw [show U = _ from rfl, Real.volume_pi_Ioo]
      calc ENNReal.ofReal (γ ^ n) * volume (Set.univ.pi I)
          = (∏ _ : Fin n, ENNReal.ofReal γ) * ∏ i : Fin n, ENNReal.ofReal (b i - a i) := by
              rw [hvol_pi, ENNReal.ofReal_pow hγ_pos.le, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin]
        _ = ∏ i : Fin n, ENNReal.ofReal (γ * (b i - a i)) := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_mul hγ_pos.le).symm
        _ ≤ ∏ i : Fin n, ENNReal.ofReal (min (b i) (x i + δ) - max (a i) (x i - δ)) :=
              Finset.prod_le_prod fun i _ ↦ hcoord i
    have hsum_V : volume (Set.univ.pi I) =
        ENNReal.ofReal (1 - γ ^ n) * volume (Set.univ.pi I) +
          ENNReal.ofReal (γ ^ n) * volume (Set.univ.pi I) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hγn_pos.le]
      simp only [sub_add_cancel, ENNReal.ofReal_one, one_mul]
    calc volume (Set.univ.pi I ∩ B)
        ≤ volume (Set.univ.pi I \ U) := measure_mono hsub_diff
      _ = volume (Set.univ.pi I) - volume U :=
          measure_sdiff hU_sub_pi hU_meas.nullMeasurableSet
            (ne_top_of_le_ne_top hR.volume_ne_top (measure_mono hU_sub_pi))
      _ ≤ volume (Set.univ.pi I) - ENNReal.ofReal (γ ^ n) * volume (Set.univ.pi I) :=
          tsub_le_tsub_left hU_vol _
      _ ≤ ENNReal.ofReal (1 - γ ^ n) * volume (Set.univ.pi I) :=
          tsub_le_iff_right.mpr hsum_V.le
      _ ≤ ENNReal.ofReal c * volume (Set.univ.pi I) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

private lemma tendsto_measure_levelSet_boundedOpen_one_left {n : ℕ}
    {B : Set (Fin n → ℝ)} (hB_bdry : volume (closure B \ B) = 0)
    {Mop : (Fin n → ℝ) → ℝ≥0∞} (hM_meas : Measurable Mop) (hM_fin : eWeakLPhiNorm Mop < ∞)
    (hM_one : ∀ x ∈ B, Mop x = 1) (hM_out : ∀ x ∉ closure B, Mop x < 1) :
    Tendsto (fun lam : ℝ ↦ (volume {x | ENNReal.ofReal lam < Mop x}).toReal)
      (𝓝[<] 1) (𝓝 (volume B).toReal) := by
  let S : ℕ → Set (Fin n → ℝ) := fun k ↦ {x | ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) < Mop x}
  have hS_meas : ∀ k : ℕ, NullMeasurableSet (S k) volume := fun k ↦
    (measurableSet_lt measurable_const hM_meas).nullMeasurableSet
  have hS_anti : Antitone S := fun k₁ k₂ hk x hx ↦ by
    have hk_le : (1 : ℝ) - 1 / ((k₁ : ℝ) + 2) ≤ 1 - 1 / ((k₂ : ℝ) + 2) := by
      have h12 : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hk 2
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k₁ : ℝ) + 2) h12
      linarith
    exact (ENNReal.ofReal_le_ofReal hk_le).trans_lt hx
  have hS0_ne : volume (S 0) ≠ ∞ :=
    measure_levelSet_ne_top_of_bound hM_fin (by norm_num : (0 : ℝ) < 1 - 1 / ((0 : ℕ) + 2))
  have hS_inter_sub : ⋂ k : ℕ, S k ⊆ closure B := by
    intro x hx; by_contra hx_not
    have hlt := hM_out x hx_not
    have htend : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have h_ofReal : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 1) :=
      ENNReal.ofReal_one ▸ (ENNReal.continuous_ofReal.tendsto 1).comp htend
    have hle1 : 1 ≤ Mop x :=
      le_of_tendsto_of_tendsto' h_ofReal tendsto_const_nhds fun k ↦
        (Set.mem_iInter.mp hx k).le
    exact (hle1.trans_lt hlt).false
  have hB_sub_inter : B ⊆ ⋂ k : ℕ, S k := fun x hx ↦ Set.mem_iInter.mpr fun k ↦ by
    change ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) < Mop x
    rw [hM_one x hx, ENNReal.ofReal_lt_one]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hvol_closure : volume (closure B) = volume B := by
    have hcov : closure B = B ∪ (closure B \ B) := (Set.union_sdiff_cancel subset_closure).symm
    conv_lhs => rw [hcov]
    exact le_antisymm
      ((measure_union_le B _).trans (by rw [hB_bdry, add_zero]))
      (measure_mono Set.subset_union_left)
  have hvol_inter : volume (⋂ k : ℕ, S k) = volume B :=
    le_antisymm ((measure_mono hS_inter_sub).trans_eq hvol_closure) (measure_mono hB_sub_inter)
  have hB_ne_top : volume B ≠ ∞ :=
    ne_top_of_le_ne_top hS0_ne ((measure_mono (hB_sub_inter.trans (Set.iInter_subset S 0))))
  have htend_nat : Tendsto (fun k : ℕ ↦ (volume (S k)).toReal) atTop (𝓝 (volume B).toReal) := by
    rw [← hvol_inter]
    exact (ENNReal.tendsto_toReal (hvol_inter ▸ hB_ne_top)).comp
      (tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, hS0_ne⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_nat ε hε)
  have hlamK_pos : 0 < 1 - 1 / ((K : ℝ) + 2) := by
    have : 1 / ((K : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K])
    linarith
  have hlamK_lt : 1 - 1 / ((K : ℝ) + 2) < 1 := by
    have : (0 : ℝ) < 1 / ((K : ℝ) + 2) := by positivity
    linarith
  filter_upwards [Ioo_mem_nhdsLT hlamK_lt] with lam ⟨hlam_lo, hlam_hi⟩
  have hB_sub_lam : B ⊆ {x | ENNReal.ofReal lam < Mop x} := fun x hx ↦ by
    change ENNReal.ofReal lam < Mop x
    rw [hM_one x hx, ENNReal.ofReal_lt_one]; exact hlam_hi
  have hlam_sub_SK : {x | ENNReal.ofReal lam < Mop x} ⊆ S K := fun x hx ↦
    ((ENNReal.ofReal_lt_ofReal_iff (hlamK_pos.trans hlam_lo)).mpr hlam_lo).le.trans_lt hx
  have hSK_ne : volume (S K) ≠ ∞ :=
    ne_top_of_le_ne_top hS0_ne (measure_mono (hS_anti (Nat.zero_le K)))
  have hlam_ne : volume {x | ENNReal.ofReal lam < Mop x} ≠ ∞ :=
    ne_top_of_le_ne_top hSK_ne (measure_mono hlam_sub_SK)
  have hle_lo : (volume B).toReal ≤ (volume {x | ENNReal.ofReal lam < Mop x}).toReal :=
    ENNReal.toReal_mono hlam_ne (measure_mono hB_sub_lam)
  have hle_hi : (volume {x | ENNReal.ofReal lam < Mop x}).toReal ≤ (volume (S K)).toReal :=
    ENNReal.toReal_mono hSK_ne (measure_mono hlam_sub_SK)
  have hK_dist := hK K le_rfl
  rw [Real.dist_eq, abs_lt] at hK_dist ⊢
  exact ⟨by linarith, by linarith⟩

private lemma memLPhi_boundedOpen {n : ℕ} {B : Set (Fin n → ℝ)} (hB_open : IsOpen B)
    {M : ℝ} (hM : 0 ≤ M) (hB_bdd : B ⊆ cubeBox n M) :
    MemLPhi n (B.indicator (1 : (Fin n → ℝ) → ℝ)) := by
  refine memLPhi_of_bounded_finiteMeasureSupport (s := cubeBox n M) (C := 1)
    (volume_cubeBox n hM ▸ ENNReal.ofReal_lt_top)
    ((measurable_const.indicator hB_open.measurableSet).aestronglyMeasurable)
    (.of_forall fun y ↦ by by_cases hy : y ∈ B <;> simp [hy])
    (.of_forall fun y hy ↦ Set.indicator_of_notMem (fun hyB ↦ hy (hB_bdd hyB)) _)

private lemma lPhiNorm_boundedOpen_dim_ge_two {n : ℕ} (hn : 2 ≤ n) {B : Set (Fin n → ℝ)}
    (hB_open : IsOpen B) :
    lPhiNorm n (B.indicator (1 : (Fin n → ℝ) → ℝ)) = (volume B).toReal := by
  have hle1 : ∀ᵐ x ∂volume, |B.indicator (1 : (Fin n → ℝ) → ℝ) x| ≤ 1 :=
    .of_forall fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]
  rw [lPhiNorm_eq_l1Norm_of_ae_abs_le_one hn hle1]
  have hcongr : (fun x ↦ |B.indicator (1 : (Fin n → ℝ) → ℝ) x|) =
      B.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ B <;> simp [hx]
  rw [hcongr, integral_indicator hB_open.measurableSet, setIntegral_const, Measure.real_def,
    smul_eq_mul, mul_one]

private lemma tendsto_weakWeight_boundedOpen_one_left {n : ℕ} (hn : 2 ≤ n)
    {B : Set (Fin n → ℝ)} (hB_open : IsOpen B) {M : ℝ} (hM : 0 < M)
    (hB_bdd : B ⊆ cubeBox n M) (hB_bdry : volume (closure B \ B) = 0) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam <
          strongMaximal (B.indicator (1 : (Fin n → ℝ) → ℝ)) x}).toReal)
      (𝓝[<] 1) (𝓝 (lPhiNorm n (B.indicator (1 : (Fin n → ℝ) → ℝ)))) ∧
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam <
          centeredStrongMaximal (B.indicator (1 : (Fin n → ℝ) → ℝ)) x}).toReal)
      (𝓝[<] 1) (𝓝 (lPhiNorm n (B.indicator (1 : (Fin n → ℝ) → ℝ)))) := by
  let f := B.indicator (1 : (Fin n → ℝ) → ℝ)
  have hf : MemLPhi n f := memLPhi_boundedOpen hB_open hM.le hB_bdd
  have hlPhi : lPhiNorm n f = (volume B).toReal := lPhiNorm_boundedOpen_dim_ge_two hn hB_open
  have hlim_sm := tendsto_measure_levelSet_boundedOpen_one_left hB_bdry
    (measurable_strongMaximal f) (strongMaximal_memWeakLPhi (by omega) hf).eWeakLPhiNorm_lt_top
    (fun _ hx ↦ strongMaximal_indicator_eq_one_of_mem hB_open hx)
    (fun _ hx ↦ strongMaximal_indicator_lt_one_of_not_mem_closure hB_open hM hB_bdd hx)
  have hlim_csm := tendsto_measure_levelSet_boundedOpen_one_left hB_bdry
    (measurable_centeredStrongMaximal f)
    (centeredStrongMaximal_memWeakLPhi (by omega) hf).eWeakLPhiNorm_lt_top
    (fun _ hx ↦ centeredStrongMaximal_indicator_eq_one_of_mem hB_open hx)
    (fun _ hx ↦ (centeredStrongMaximal_le_strongMaximal f _).trans_lt
      (strongMaximal_indicator_lt_one_of_not_mem_closure hB_open hM hB_bdd hx))
  rw [hlPhi]
  refine ⟨?_, ?_⟩
  · simpa only [one_mul, ← weakLPhiWeight_def] using
      (weakLPhiWeight_tendsto_one_left hn).mul hlim_sm
  · simpa only [one_mul, ← weakLPhiWeight_def] using
      (weakLPhiWeight_tendsto_one_left hn).mul hlim_csm

/-- Limiting $\lambda \to 1^-$ behavior (`QWX-210408-2.tex`:477) of `strongMaximal` on the
Euclidean open unit ball `eucBall n` for `2 ≤ n`. -/
theorem tendsto_strongMaximal_eucBall_one_left {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam <
          strongMaximal ((eucBall n).indicator (1 : (Fin n → ℝ) → ℝ)) x}).toReal)
      (𝓝[<] 1) (𝓝 (lPhiNorm n ((eucBall n).indicator (1 : (Fin n → ℝ) → ℝ)))) :=
  (tendsto_weakWeight_boundedOpen_one_left hn (isOpen_eucBall n) zero_lt_one
    (eucBall_subset_cubeBox_one n) (volume_closure_sdiff_eucBall (by omega))).1

/-- Limiting $\lambda \to 1^-$ behavior (`QWX-210408-2.tex`:482) of `centeredStrongMaximal` on
the Euclidean open unit ball `eucBall n` for `2 ≤ n`. -/
theorem tendsto_centeredStrongMaximal_eucBall_one_left {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam <
          centeredStrongMaximal ((eucBall n).indicator (1 : (Fin n → ℝ) → ℝ)) x}).toReal)
      (𝓝[<] 1) (𝓝 (lPhiNorm n ((eucBall n).indicator (1 : (Fin n → ℝ) → ℝ)))) :=
  (tendsto_weakWeight_boundedOpen_one_left hn (isOpen_eucBall n) zero_lt_one
    (eucBall_subset_cubeBox_one n) (volume_closure_sdiff_eucBall (by omega))).2

/-- Limiting $\lambda \to 1^-$ behavior of `strongMaximal` on `Metric.ball (0 : Fin n → ℝ) 1`
for `2 ≤ n`. -/
theorem tendsto_strongMaximal_metricBall_one_left {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam <
          strongMaximal ((Metric.ball (0 : Fin n → ℝ) 1).indicator
            (1 : (Fin n → ℝ) → ℝ)) x}).toReal)
      (𝓝[<] 1)
      (𝓝 (lPhiNorm n ((Metric.ball (0 : Fin n → ℝ) 1).indicator (1 : (Fin n → ℝ) → ℝ)))) :=
  (tendsto_weakWeight_boundedOpen_one_left hn Metric.isOpen_ball zero_lt_one (fun x hx ↦ by
    rw [metricBall_one_eq_pi_Ioo (by omega)] at hx
    exact mem_cubeBox.mpr fun k ↦ ⟨(hx k trivial).1.le, (hx k trivial).2.le⟩)
    (volume_closure_sdiff_metricBall (by omega))).1

/-- Limiting $\lambda \to 1^-$ behavior of `centeredStrongMaximal` on
`Metric.ball (0 : Fin n → ℝ) 1` for `2 ≤ n`. -/
theorem tendsto_centeredStrongMaximal_metricBall_one_left {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam <
          centeredStrongMaximal ((Metric.ball (0 : Fin n → ℝ) 1).indicator
            (1 : (Fin n → ℝ) → ℝ)) x}).toReal)
      (𝓝[<] 1)
      (𝓝 (lPhiNorm n ((Metric.ball (0 : Fin n → ℝ) 1).indicator (1 : (Fin n → ℝ) → ℝ)))) :=
  (tendsto_weakWeight_boundedOpen_one_left hn Metric.isOpen_ball zero_lt_one (fun x hx ↦ by
    rw [metricBall_one_eq_pi_Ioo (by omega)] at hx
    exact mem_cubeBox.mpr fun k ↦ ⟨(hx k trivial).1.le, (hx k trivial).2.le⟩)
    (volume_closure_sdiff_metricBall (by omega))).2

/-! ### 3. Corollary 1.1: Lower Bounds for `2 ≤ n` -/

private lemma le_weakLPhiNorm_of_tendsto {n : ℕ} {Mop : (Fin n → ℝ) → ℝ≥0∞}
    (hfin : eWeakLPhiNorm Mop < ∞) {F : Filter ℝ} [NeBot F]
    (hpos : ∀ᶠ lam in F, 0 < lam) {L : ℝ}
    (hlim : Tendsto (fun lam : ℝ ↦ (lam / (1 + (max (Real.log (1 / lam)) 0) ^ (n - 1))) *
        (volume {x | ENNReal.ofReal lam < Mop x}).toReal) F (𝓝 L)) :
    L ≤ weakLPhiNorm Mop := by
  refine le_of_tendsto hlim ?_
  filter_upwards [hpos] with lam hlam
  simpa only [eNorm_eq_self, ← weakLPhiWeight_def] using
    mul_measure_toReal_le_weakLPhiNorm hfin hlam

/-- **Corollary 1.1** (repaired for `2 ≤ n`): lower bound for the
$L_{\Phi_n}(\mathbb{R}^n) \to L_{\Phi_n}^{1,\infty}(\mathbb{R}^n)$ operator best constant of
`strongMaximal`. -/
theorem corollary1_strongMaximal {n : ℕ} (hn : 2 ≤ n) :
    max ((2 : ℝ) ^ n / ((n - 1).factorial : ℝ)) 1 ≤ operatorNormStrongMaximal n := by
  refine max_le ?_ ?_
  · let s := cubeBox n (1 / 2)
    let f : (Fin n → ℝ) → ℝ := s.indicator 1
    have hf : MemLPhi n f := by
      dsimp [f, s]; rw [cubeBox_def]; exact MemLPhi.indicator_box _ _ 1
    have hf_le1 : ∀ᵐ x ∂volume, |f x| ≤ 1 := .of_forall fun x ↦ by
      by_cases hx : x ∈ s <;> simp [f, hx]
    have hl1 : ∫ x, |f x| = 1 := by
      have hcongr : (fun x ↦ |f x|) = s.indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ s <;> simp [f, hx]
      rw [hcongr, integral_indicator (measurableSet_cubeBox n (1 / 2)), setIntegral_const,
        Measure.real_def, volume_cubeBox n (by norm_num),
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      norm_num
    have hlPhi : lPhiNorm n f = 1 := by rw [lPhiNorm_eq_l1Norm_of_ae_abs_le_one hn hf_le1, hl1]
    have hweak := le_weakLPhiNorm_of_tendsto
      (strongMaximal_memWeakLPhi (by omega) hf).eWeakLPhiNorm_lt_top
      (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam) (theorem1_part_i hn hf)
    rw [hl1, mul_one] at hweak
    have hw := le_operatorNormStrongMaximal_of_witness (by omega) hf (hlPhi ▸ zero_lt_one)
    rw [hlPhi, div_one] at hw
    exact hweak.trans hw
  · let f := (eucBall n).indicator (1 : (Fin n → ℝ) → ℝ)
    have hf : MemLPhi n f := memLPhi_boundedOpen (isOpen_eucBall n) zero_le_one
      (eucBall_subset_cubeBox_one n)
    have hvol_pos : 0 < (volume (eucBall n)).toReal :=
      ENNReal.toReal_pos ((isOpen_eucBall n).measure_pos volume (eucBall_nonempty n)).ne'
        (ne_top_of_le_ne_top (volume_cubeBox n zero_le_one ▸ ENNReal.ofReal_ne_top)
          (measure_mono (eucBall_subset_cubeBox_one n)))
    have hlPhi : lPhiNorm n f = (volume (eucBall n)).toReal :=
      lPhiNorm_boundedOpen_dim_ge_two hn (isOpen_eucBall n)
    have hweak := le_weakLPhiNorm_of_tendsto
      (strongMaximal_memWeakLPhi (by omega) hf).eWeakLPhiNorm_lt_top
      (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ h ↦ h.1)
      (tendsto_strongMaximal_eucBall_one_left hn)
    have hpos : 0 < lPhiNorm n f := hlPhi ▸ hvol_pos
    exact ((div_le_div_of_nonneg_right hweak hpos.le).trans_eq' (div_self hpos.ne')).trans
      (le_operatorNormStrongMaximal_of_witness (by omega) hf hpos)

/-- **Corollary 1.1** (repaired for `2 ≤ n`): lower bound `1 ≤ ‖M_n^c‖` for
`centeredStrongMaximal`. -/
theorem corollary1_centeredStrongMaximal {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ operatorNormCenteredStrongMaximal n := by
  let f := (eucBall n).indicator (1 : (Fin n → ℝ) → ℝ)
  have hf : MemLPhi n f := memLPhi_boundedOpen (isOpen_eucBall n) zero_le_one
    (eucBall_subset_cubeBox_one n)
  have hvol_pos : 0 < (volume (eucBall n)).toReal :=
    ENNReal.toReal_pos ((isOpen_eucBall n).measure_pos volume (eucBall_nonempty n)).ne'
      (ne_top_of_le_ne_top (volume_cubeBox n zero_le_one ▸ ENNReal.ofReal_ne_top)
        (measure_mono (eucBall_subset_cubeBox_one n)))
  have hlPhi : lPhiNorm n f = (volume (eucBall n)).toReal :=
    lPhiNorm_boundedOpen_dim_ge_two hn (isOpen_eucBall n)
  have hweak := le_weakLPhiNorm_of_tendsto
    (centeredStrongMaximal_memWeakLPhi (by omega) hf).eWeakLPhiNorm_lt_top
    (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ h ↦ h.1)
    (tendsto_centeredStrongMaximal_eucBall_one_left hn)
  have hpos : 0 < lPhiNorm n f := hlPhi ▸ hvol_pos
  exact ((div_le_div_of_nonneg_right hweak hpos.le).trans_eq' (div_self hpos.ne')).trans
    (le_operatorNormCenteredStrongMaximal_of_witness (by omega) hf hpos)

/-! ### 4. Exact One-Dimensional Bounds and Corollary 1.1 Counterexamples (`n = 1`) -/

private lemma strongMaximal_dim_one_weakLPhiNorm_le {f : (Fin 1 → ℝ) → ℝ} (hf : MemLPhi 1 f) :
    weakLPhiNorm (strongMaximal f) ≤ (1 / 2) * lPhiNorm 1 f := by
  have hl1 : (1 / 2) * lPhiNorm 1 f = ∫ x, |f x| := by
    rw [lPhiNorm_def]
    have hcongr : (fun x ↦ phiN 1 |f x|) = fun x ↦ 2 * |f x| := by
      ext x; rw [phiN_dim_one, max_eq_left (abs_nonneg _)]
    rw [hcongr, integral_const_mul]; ring
  rw [hl1]
  refine weakLPhiNorm_le_of_forall (integral_nonneg fun _ ↦ abs_nonneg _) fun r hr ↦ ?_
  let g : (Fin 1 → ℝ) → ℝ≥0∞ := hf.aestronglyMeasurable.eNorm.mk (fun y ↦ ‖f y‖ₑ)
  have hg_m : Measurable g := hf.aestronglyMeasurable.eNorm.measurable_mk
  have hg_ae : (fun y ↦ ‖f y‖ₑ) =ᵐ[volume] g := hf.aestronglyMeasurable.eNorm.ae_eq_mk
  have hsm_eq : strongMaximal f = strongMaximal g :=
    strongMaximal_congr_ae (hg_ae.mono fun y hy ↦ by simp only [eNorm_eq_self]; exact hy)
  have hiter : ∀ x : Fin 1 → ℝ, iteratedCoordMaximal g x = coordMaximal1D 0 g x := fun x ↦ by
    rw [iteratedCoordMaximal_succ]
    have hfn : (fun y : Fin 1 → ℝ ↦
        iteratedCoordMaximal (fun z : Fin 0 → ℝ ↦ g (Fin.cons (y 0) z)) (Fin.tail y)) = g := by
      ext y; rw [iteratedCoordMaximal_zero, Fin.cons_self_tail]
    rw [hfn]
  have hsub : {x | ENNReal.ofReal r < ‖strongMaximal f x‖ₑ} ⊆
      {x | ENNReal.ofReal r < coordMaximal1D 0 g x} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, eNorm_eq_self, hsm_eq] at hx ⊢
    exact hx.trans_le ((strongMaximal_le_iteratedCoordMaximal g hg_m x).trans_eq (hiter x))
  have hweak := mul_measure_lt_coordMaximal1D_le 0 hg_m (ENNReal.ofReal r)
  have hint_g : ∫⁻ x, g x ∂volume = ENNReal.ofReal (∫ x, |f x|) := by
    have h1 : ∫⁻ x, g x ∂volume = ∫⁻ x, ‖f x‖ₑ ∂volume :=
      (lintegral_congr_ae hg_ae).symm
    rw [h1]
    simp_rw [Real.eNorm_eq_ofReal_abs]
    exact (ofReal_integral_eq_lintegral_ofReal hf.integrable.abs
      (.of_forall fun _ ↦ abs_nonneg _)).symm
  rw [weakLPhiWeight_dim_one, show r / 2 = (1 / 2) * r by ring,
    ENNReal.ofReal_mul (by norm_num), mul_assoc]
  calc ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal r * volume {x | ENNReal.ofReal r < ‖strongMaximal f x‖ₑ})
      ≤ ENNReal.ofReal (1 / 2) *
          (ENNReal.ofReal r * volume {x | ENNReal.ofReal r < coordMaximal1D 0 g x}) :=
        mul_le_mul_right (mul_le_mul_right (measure_mono hsub) _) _
    _ ≤ ENNReal.ofReal (1 / 2) * (2 * ∫⁻ x, g x ∂volume) := mul_le_mul_right hweak _
    _ = ENNReal.ofReal (∫ x, |f x|) := by
        rw [hint_g, ← mul_assoc, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- In dimension `n = 1`, `operatorNormStrongMaximal 1 = 1 / 2` (exact), contrasting with
`max (2^1 / 0!) 1 = 2` in literal Corollary 1.1 (`QWX-210408-2.tex`:161). -/
theorem operatorNormStrongMaximal_dim_one : operatorNormStrongMaximal 1 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · exact operatorNormStrongMaximal_le_of_bound (by norm_num)
      fun _ hf _ ↦ strongMaximal_dim_one_weakLPhiNorm_le hf
  · let f : (Fin 1 → ℝ) → ℝ := (cubeBox 1 1).indicator 1
    have hf : MemLPhi 1 f := by dsimp [f]; rw [cubeBox_def]; exact MemLPhi.indicator_box _ _ 1
    have hint : ∫ x, |f x| = 2 := by
      have hcongr : (fun x ↦ |f x|) = (cubeBox 1 1).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ cubeBox 1 1 <;> simp [f, hx]
      rw [hcongr, integral_indicator (measurableSet_cubeBox 1 1), setIntegral_const,
        Measure.real_def, volume_cubeBox 1 zero_le_one,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      norm_num
    have hlPhi : lPhiNorm 1 f = 4 := by
      rw [lPhiNorm_def]
      have hcongr : (fun x ↦ phiN 1 |f x|) = fun x ↦ 2 * |f x| := by
        ext x; rw [phiN_dim_one, max_eq_left (abs_nonneg _)]
      rw [hcongr, integral_const_mul, hint]; norm_num
    have hweak := le_weakLPhiNorm_of_tendsto
      (strongMaximal_memWeakLPhi le_rfl hf).eWeakLPhiNorm_lt_top
      (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam) (theorem1_part_i_dim_one hf)
    rw [hint] at hweak
    have hw := le_operatorNormStrongMaximal_of_witness le_rfl hf
      (hlPhi ▸ by norm_num : 0 < lPhiNorm 1 f)
    rw [hlPhi] at hw
    linarith

/-- In dimension `n = 1`, `1 / 4 ≤ operatorNormCenteredStrongMaximal 1 ≤ 1 / 2`, strictly smaller
than `1` in literal Corollary 1.1 (`QWX-210408-2.tex`:161). -/
theorem operatorNormCenteredStrongMaximal_dim_one :
    (1 / 4 : ℝ) ≤ operatorNormCenteredStrongMaximal 1 ∧
      operatorNormCenteredStrongMaximal 1 ≤ 1 / 2 := by
  refine ⟨?_, ?_⟩
  · let f : (Fin 1 → ℝ) → ℝ := (cubeBox 1 1).indicator 1
    have hf : MemLPhi 1 f := by dsimp [f]; rw [cubeBox_def]; exact MemLPhi.indicator_box _ _ 1
    have hint : ∫ x, |f x| = 2 := by
      have hcongr : (fun x ↦ |f x|) = (cubeBox 1 1).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ cubeBox 1 1 <;> simp [f, hx]
      rw [hcongr, integral_indicator (measurableSet_cubeBox 1 1), setIntegral_const,
        Measure.real_def, volume_cubeBox 1 zero_le_one,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      norm_num
    have hlPhi : lPhiNorm 1 f = 4 := by
      rw [lPhiNorm_def]
      have hcongr : (fun x ↦ phiN 1 |f x|) = fun x ↦ 2 * |f x| := by
        ext x; rw [phiN_dim_one, max_eq_left (abs_nonneg _)]
      rw [hcongr, integral_const_mul, hint]; norm_num
    have hweak := le_weakLPhiNorm_of_tendsto
      (centeredStrongMaximal_memWeakLPhi le_rfl hf).eWeakLPhiNorm_lt_top
      (self_mem_nhdsWithin : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 < lam) (theorem2_part_i_dim_one hf)
    rw [hint] at hweak
    have hw := le_operatorNormCenteredStrongMaximal_of_witness le_rfl hf
      (hlPhi ▸ by norm_num : 0 < lPhiNorm 1 f)
    rw [hlPhi] at hw
    linarith
  · refine operatorNormCenteredStrongMaximal_le_of_bound (by norm_num) fun f hf _ ↦ ?_
    have hle : weakLPhiNorm (centeredStrongMaximal f) ≤ weakLPhiNorm (strongMaximal f) := by
      rw [weakLPhiNorm_def, weakLPhiNorm_def]
      exact ENNReal.toReal_mono
        (strongMaximal_memWeakLPhi le_rfl hf).eWeakLPhiNorm_lt_top.ne
        (eWeakLPhiNorm_mono_ae (.of_forall fun x ↦ by
          simpa only [eNorm_eq_self] using centeredStrongMaximal_le_strongMaximal f x))
    exact hle.trans (strongMaximal_dim_one_weakLPhiNorm_le hf)

/-- Refutation of the unguarded `n = 1` literal statement of **Corollary 1.1**
(`QWX-210408-2.tex`:161) for `strongMaximal`: `operatorNormStrongMaximal 1 = 1 / 2 < 2`. -/
theorem corollary1_strongMaximal_dim_one_counterexample :
    ¬ (max ((2 : ℝ) ^ 1 / ((1 - 1).factorial : ℝ)) 1 ≤ operatorNormStrongMaximal 1) := by
  rw [operatorNormStrongMaximal_dim_one]; norm_num

/-- Refutation of the unguarded `n = 1` literal statement of **Corollary 1.1**
(`QWX-210408-2.tex`:161) for `centeredStrongMaximal`:
`operatorNormCenteredStrongMaximal 1 ≤ 1 / 2 < 1`. -/
theorem corollary1_centeredStrongMaximal_dim_one_counterexample :
    ¬ ((1 : ℝ) ≤ operatorNormCenteredStrongMaximal 1) := by
  linarith [operatorNormCenteredStrongMaximal_dim_one.2]

end Papers.arxiv_2104_03497
