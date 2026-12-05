module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_05466.Dimensions

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Relative Local Dimensions and Singularity Level Sets

Pointwise upper and lower relative local dimensions, singularity level sets, limit
characterizations, and Borel measurability under standard Lean axioms for Borel probability
measures $\mu = (\mu_1, \dots, \mu_k)$ controlled by a quasi-Ahlfors gauge $\nu$ on
$\mathbb{R}^d$.

## Main declarations

- Local dimensions: `relDimRatio`, `relUpperDim`, `relLowerDim`, `relLowerDim_le_relUpperDim`,
  `eventually_ball_ge_rpow_of_relUpperDim_lt`, `relUpperDim_le_ofReal_iff`,
  `eventually_ball_le_rpow_of_lt_relLowerDim`, `ofReal_le_relLowerDim_iff`, `relUpperDim_self`,
  `relLowerDim_self`.
- Singularity level sets & characterizations: `upperLevelLe`, `upperLevelGe`, `lowerLevelLe`,
  `lowerLevelGe`, `relLevelSet`, `exactLevelSet`, `exactLevelSet_eq_relLevelSet`,
  `mem_exactLevelSet_iff_tendsto`.
- Borel measurability: `measurableSet_upperLevelLe`, `measurableSet_lowerLevelGe`,
  `measurableSet_relLevelSet`, `measurableSet_exactLevelSet`.

## Source correspondence

- `main.tex` (`arXiv:2103.05466v1`): Section 4 (lines 802--835),
  relative local dimensions and singularity level sets. See `README.md` (`## Formalization Notes`)
  for notes on downstream Section 4 results in `SpectrumBounds.lean`.
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Measure, Power, and Measurability Helpers -/

private lemma measure_ball_pos_of_mem_support {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hx : x ∈ μ.support) (hr : 0 < r) :
    0 < μ (Metric.ball x r) :=
  (Measure.mem_support_iff_forall x).mp hx (Metric.ball x r) (Metric.ball_mem_nhds x hr)
private lemma rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {p : ℝ} (hp : p ≤ 0) (hab : a ≤ b) :
    b ^ p ≤ a ^ p := by
  simpa [ENNReal.rpow_neg] using
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hp))
private lemma rpow_le_one_of_le_one_of_nonneg {u : ℝ≥0∞} {p : ℝ} (hu : u ≤ 1) (hp : 0 ≤ p) :
    u ^ p ≤ 1 := by simpa using ENNReal.rpow_le_rpow hu hp
private lemma one_le_rpow_of_le_one_of_nonpos {u : ℝ≥0∞} {p : ℝ} (hu : u ≤ 1) (hp : p ≤ 0) :
    1 ≤ u ^ p := by simpa using rpow_le_rpow_of_nonpos hp hu
private lemma rpow_anti_of_le_one {u : ℝ≥0∞} {a b : ℝ} (hu : u ≤ 1) (hab : a ≤ b) :
    u ^ b ≤ u ^ a := by
  rcases eq_or_ne u 0 with rfl | hu0
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [ENNReal.zero_rpow_of_neg ha]; exact le_top
    · rcases eq_or_lt_of_le hab with rfl | hb <;> simp [*, ENNReal.zero_rpow_of_pos]
    · simp [ENNReal.zero_rpow_of_pos ha, ENNReal.zero_rpow_of_pos (ha.trans_le hab)]
  · have hutop : u ≠ ⊤ := (hu.trans_lt ENNReal.one_lt_top).ne
    calc u ^ b = u ^ (a + (b - a)) := by rw [add_sub_cancel]
      _ = u ^ a * u ^ (b - a) := ENNReal.rpow_add a (b - a) hu0 hutop
      _ ≤ u ^ a * 1 := mul_le_mul' le_rfl (rpow_le_one_of_le_one_of_nonneg hu (sub_nonneg.mpr hab))
      _ = u ^ a := mul_one _
private lemma eventually_nhdsWithin_Ioi_iff {P : ℝ → Prop} :
    (∀ᶠ r : ℝ in 𝓝[>] 0, P r) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ {r : ℝ}, 0 < r → r < δ → P r := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun hr hrδ ↦
      h (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ) hr⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun y hy hmem ↦
      h hmem (by rwa [Real.dist_eq, sub_zero, abs_of_pos hmem] at hy)⟩⟩
private lemma lowerSemicontinuous_measure_ball {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    LowerSemicontinuous (fun x ↦ μ (Metric.ball x r)) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.mpr hr, lowerSemicontinuous_const]
  · rw [lowerSemicontinuous_iff_isOpen_preimage]; intro c; rw [isOpen_iff_mem_nhds]; intro x hx
    change c < μ (Metric.ball x r) at hx
    have hmono : Monotone (fun n : ℕ ↦ Metric.ball x (r - 1 / (n + 1 : ℝ))) := fun _ _ hmn ↦
      Metric.ball_subset_ball (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) r)
    have hunion : Metric.ball x r = ⋃ n : ℕ, Metric.ball x (r - 1 / (n + 1 : ℝ)) := by
      ext y; simp only [mem_iUnion, Metric.mem_ball]
      exact ⟨fun hy ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy); ⟨n, by linarith⟩,
        fun ⟨_, hn⟩ ↦ hn.trans (sub_lt_self r (by positivity))⟩
    rw [hunion, hmono.measure_iUnion] at hx; obtain ⟨n, hn⟩ := lt_iSup_iff.mp hx
    refine Filter.mem_of_superset
      (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))) fun x' hx' ↦
        hn.trans_le (measure_mono fun y hy ↦ (dist_triangle y x x').trans_lt ?_)
    rw [Metric.mem_ball] at hy; rw [Metric.mem_ball, dist_comm] at hx'; linarith
private lemma measurable_measure_ball {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Measurable (fun x ↦ μ (Metric.ball x r)) := (lowerSemicontinuous_measure_ball μ r).measurable
private lemma exists_rat_seq_tendsto_measure_ball_rpow {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∃ q : ℕ → ℚ, (∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < r) ∧
      Tendsto (fun n ↦ (ν (Metric.ball x (q n))) ^ c) atTop (𝓝 ((ν (Metric.ball x r)) ^ c)) ∧
      Tendsto (fun n ↦ μ (Metric.ball x (q n))) atTop (𝓝 (μ (Metric.ball x r))) := by
  let u : ℕ → ℝ := fun n ↦ r - r / (n + 2 : ℝ)
  have hu_lt : ∀ n : ℕ, u n < r := fun n ↦ sub_lt_self r (div_pos hr (by positivity))
  have hbm : Monotone (fun n ↦ Metric.ball x (u n)) := fun _ _ hmn ↦ Metric.ball_subset_ball
    (sub_le_sub_left (div_le_div_of_nonneg_left hr.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2)) r)
  have hunion : Metric.ball x r = ⋃ n : ℕ, Metric.ball x (u n) := by
    ext y; simp only [mem_iUnion, Metric.mem_ball]
    refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (hu_lt n)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hy) hr)
    have h1 := mul_lt_mul_of_pos_left hn hr; rw [mul_div_cancel₀ _ hr.ne', mul_one_div] at h1
    have h2 : r / (n + 2 : ℝ) ≤ r / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    exact ⟨n, by dsimp [u]; linarith⟩
  let q : ℕ → ℚ := fun n ↦ (exists_rat_btwn (hu_lt n)).choose
  have hq : ∀ n, u n < (q n : ℝ) ∧ (q n : ℝ) < r := fun n ↦ (exists_rat_btwn (hu_lt n)).choose_spec
  have tend_ball : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))),
      Tendsto (fun n ↦ ρ (Metric.ball x (q n))) atTop (𝓝 (ρ (Metric.ball x r))) := fun ρ ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by
      rw [hunion, hbm.measure_iUnion]
      exact tendsto_atTop_iSup fun _ _ hmn ↦ measure_mono (hbm hmn))
      tendsto_const_nhds (fun n ↦ measure_mono (Metric.ball_subset_ball (hq n).1.le))
      (fun n ↦ measure_mono (Metric.ball_subset_ball (hq n).2.le))
  refine ⟨q, fun n ↦ ⟨(by dsimp [u]; linarith [div_lt_self hr (by linarith : (1 : ℝ) < n + 2)] :
    0 < u n).trans (hq n).1, (hq n).2⟩, ?_, tend_ball μ⟩
  rcases eq_or_lt_of_le hc with rfl | _
  · simp
  · exact (ENNReal.continuous_rpow_const.tendsto _).comp (tend_ball ν)
private lemma measurableSet_ball_cmp_of_rat {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (hf : ∀ q : ℚ, Measurable (fun x ↦ f x q)) (hg : ∀ q : ℚ, Measurable (fun x ↦ g x q))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hEm : MeasurableSet E) (R : ℝ)
    (ht : ∀ x r, 0 < r → ∃ q : ℕ → ℚ, (∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < r) ∧
      Tendsto (fun n ↦ f x (q n)) atTop (𝓝 (f x r)) ∧
      Tendsto (fun n ↦ g x (q n)) atTop (𝓝 (g x r))) :
    MeasurableSet {x ∈ E | ∀ r : ℝ, 0 < r → r < R → f x r ≤ g x r} := by
  have heq : {x ∈ E | ∀ r : ℝ, 0 < r → r < R → f x r ≤ g x r} =
      E ∩ ⋂ q : ℚ, ⋂ (_ : 0 < (q : ℝ) ∧ (q : ℝ) < R),
        {x : EuclideanSpace ℝ (Fin d) | f x q ≤ g x q} := by
    ext x; simp only [mem_sep_iff, mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨hxE, hx⟩ ↦ ⟨hxE, fun q hq ↦ hx q hq.1 hq.2⟩,
      fun ⟨hxE, hx⟩ ↦ ⟨hxE, fun r hr hR ↦ ?_⟩⟩
    obtain ⟨q, hq, htf, htg⟩ := ht x r hr
    exact le_of_tendsto_of_tendsto' htf htg fun n ↦ hx (q n) ⟨(hq n).1, (hq n).2.trans hR⟩
  rw [heq]; exact hEm.inter (MeasurableSet.iInter fun q ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (hf q) (hg q))
private lemma measurableSet_ball_rpow_le {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    {E : Set (EuclideanSpace ℝ (Fin d))} (hEm : MeasurableSet E) (c R : ℝ) (hc : 0 ≤ c) :
    MeasurableSet
      {x ∈ E | ∀ r : ℝ, 0 < r → r < R → (ν (Metric.ball x r)) ^ c ≤ μ (Metric.ball x r)} :=
  measurableSet_ball_cmp_of_rat (fun x r ↦ (ν (Metric.ball x r)) ^ c)
    (fun x r ↦ μ (Metric.ball x r))
    (fun q ↦ ENNReal.continuous_rpow_const.measurable.comp (measurable_measure_ball ν q))
    (fun q ↦ measurable_measure_ball μ q) hEm R
    (fun x _ hr ↦ exists_rat_seq_tendsto_measure_ball_rpow μ ν x hr hc)
private lemma measurableSet_le_ball_rpow {d : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (EuclideanSpace ℝ (Fin d))} (hEm : MeasurableSet E) (c R : ℝ) : MeasurableSet
      {x ∈ E | ∀ r : ℝ, 0 < r → r < R → μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ c} := by
  rcases lt_or_ge c 0 with hc | hc
  · rw [show {x ∈ E | ∀ r : ℝ, 0 < r → r < R → μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ c} =
        E by ext x; simp only [mem_sep_iff, and_iff_left_iff_imp]; intro _ _ _ _
             exact (prob_le_one : μ _ ≤ 1).trans
               (one_le_rpow_of_le_one_of_nonpos prob_le_one hc.le)]
    exact hEm
  · exact measurableSet_ball_cmp_of_rat (fun x r ↦ μ (Metric.ball x r))
      (fun x r ↦ (ν (Metric.ball x r)) ^ c) (fun q ↦ measurable_measure_ball μ q)
      (fun q ↦ ENNReal.continuous_rpow_const.measurable.comp (measurable_measure_ball ν q)) hEm R
      (fun x _ hr ↦ let ⟨q, hq, htr, htμ⟩ := exists_rat_seq_tendsto_measure_ball_rpow μ ν x hr hc
        ⟨q, hq, htμ, htr⟩)

/-! ### Local Relative Dimensions and Singularity Level Sets -/

section LocalRelativeDimensions

/-- Guarded relative dimension ratio $\frac{\log \mu(B(x, r))}{\log \nu(B(x, r))}$. -/
noncomputable def relDimRatio {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ≥0∞ :=
  if μ (Metric.ball x r) = 0 then ⊤ else if μ (Metric.ball x r) = ⊤ then 0
  else if ν (Metric.ball x r) = 0 ∨ 1 ≤ ν (Metric.ball x r) then 0
  else ENNReal.ofReal
    (Real.log (μ (Metric.ball x r)).toReal / Real.log (ν (Metric.ball x r)).toReal)
/-- Definitional unfolding of `relDimRatio`. -/
theorem relDimRatio_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : relDimRatio μ ν x r =
      if μ (Metric.ball x r) = 0 then ⊤ else if μ (Metric.ball x r) = ⊤ then 0
      else if ν (Metric.ball x r) = 0 ∨ 1 ≤ ν (Metric.ball x r) then 0
      else ENNReal.ofReal
        (Real.log (μ (Metric.ball x r)).toReal / Real.log (ν (Metric.ball x r)).toReal) := rfl
/-- Upper local relative dimension $\overline{\gamma}_{\mu, \nu}(x)$. -/
noncomputable def relUpperDim {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := Filter.limsup (relDimRatio μ ν x) (𝓝[>] 0)
/-- Definitional unfolding of `relUpperDim`. -/
theorem relUpperDim_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    relUpperDim μ ν x = Filter.limsup (relDimRatio μ ν x) (𝓝[>] 0) := rfl
/-- Lower local relative dimension $\underline{\gamma}_{\mu, \nu}(x)$. -/
noncomputable def relLowerDim {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := Filter.liminf (relDimRatio μ ν x) (𝓝[>] 0)
/-- Definitional unfolding of `relLowerDim`. -/
theorem relLowerDim_def {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    relLowerDim μ ν x = Filter.liminf (relDimRatio μ ν x) (𝓝[>] 0) := rfl
/-- Ordering $\underline{\gamma}_{\mu, \nu}(x) \le \overline{\gamma}_{\mu, \nu}(x)$. -/
theorem relLowerDim_le_relUpperDim {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : relLowerDim μ ν x ≤ relUpperDim μ ν x :=
  Filter.liminf_le_limsup
private lemma ball_nu_log_and_rpow {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (c : ℝ)
    (hν0 : 0 < ν (Metric.ball x r)) (hν1 : ν (Metric.ball x r) < 1) :
    0 < (ν (Metric.ball x r)).toReal ∧ (ν (Metric.ball x r)).toReal < 1 ∧
      Real.log (ν (Metric.ball x r)).toReal < 0 ∧
      (ν (Metric.ball x r)) ^ c = ENNReal.ofReal ((ν (Metric.ball x r)).toReal ^ c) := by
  have hνt : ν (Metric.ball x r) ≠ ⊤ := (hν1.trans ENNReal.one_lt_top).ne
  have hp := ENNReal.toReal_pos hν0.ne' hνt
  have hlt := (ENNReal.toReal_lt_toReal hνt ENNReal.one_ne_top).mpr hν1
  exact ⟨hp, hlt, Real.log_neg hp hlt,
    by rw [← ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_toReal hνt]⟩
private lemma relDimRatio_le_ofReal_iff {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} {r c : ℝ} (hc : 0 ≤ c)
    (hν0 : 0 < ν (Metric.ball x r)) (hν1 : ν (Metric.ball x r) < 1) :
    relDimRatio μ ν x r ≤ ENNReal.ofReal c ↔ (ν (Metric.ball x r)) ^ c ≤ μ (Metric.ball x r) := by
  obtain ⟨hν_pos, hν_lt, hlogν_neg, hrpow⟩ := ball_nu_log_and_rpow ν c hν0 hν1
  rcases eq_or_ne (μ (Metric.ball x r)) 0 with hμ0 | hμ0
  · simp only [relDimRatio_def, hμ0, ↓reduceIte, top_le_iff, ENNReal.ofReal_ne_top, false_iff,
      not_le]; exact ENNReal.rpow_pos hν0 (hν1.trans ENNReal.one_lt_top).ne
  rcases eq_or_ne (μ (Metric.ball x r)) ⊤ with hμtop | hμtop
  · simp [relDimRatio_def, hμtop]
  have hnot : ¬ (ν (Metric.ball x r) = 0 ∨ 1 ≤ ν (Metric.ball x r)) := by
    push Not; exact ⟨hν0.ne', hν1⟩
  have hμ_pos : 0 < (μ (Metric.ball x r)).toReal := ENNReal.toReal_pos hμ0 hμtop
  rw [relDimRatio_def, ite_eq_right hμ0, ite_eq_right hμtop, ite_eq_right hnot, hrpow]
  rcases lt_or_ge 1 (μ (Metric.ball x r)) with hμ1 | hμ1
  · have hμ1_r : 1 < (μ (Metric.ball x r)).toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hμtop).mpr hμ1
    rw [ENNReal.ofReal_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos (Real.log_pos hμ1_r).le hlogν_neg.le)]
    exact ⟨fun _ ↦ (ENNReal.ofReal_le_ofReal (Real.rpow_le_one hν_pos.le hν_lt.le hc)).trans
      (by simpa using hμ1.le), fun _ ↦ bot_le⟩
  · rw [ENNReal.ofReal_le_ofReal_iff hc, div_le_iff_of_neg hlogν_neg, ← Real.log_rpow hν_pos,
      Real.log_le_log_iff (Real.rpow_pos_of_pos hν_pos _) hμ_pos,
      ← ENNReal.ofReal_le_ofReal_iff hμ_pos.le, ENNReal.ofReal_toReal hμtop]
private lemma ofReal_le_relDimRatio_iff {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {x : EuclideanSpace ℝ (Fin d)} {r c : ℝ}
    (hν0 : 0 < ν (Metric.ball x r)) (hν1 : ν (Metric.ball x r) < 1) :
    ENNReal.ofReal c ≤ relDimRatio μ ν x r ↔ μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ c := by
  obtain ⟨hν_pos, _, hlogν_neg, hrpow⟩ := ball_nu_log_and_rpow ν c hν0 hν1
  rcases eq_or_ne (μ (Metric.ball x r)) 0 with hμ0 | hμ0
  · simp [relDimRatio_def, hμ0]
  have hμtop : μ (Metric.ball x r) ≠ ⊤ := ((prob_le_one : μ _ ≤ 1).trans_lt ENNReal.one_lt_top).ne
  have hnot : ¬ (ν (Metric.ball x r) = 0 ∨ 1 ≤ ν (Metric.ball x r)) := by
    push Not; exact ⟨hν0.ne', hν1⟩
  have hμ_pos : 0 < (μ (Metric.ball x r)).toReal := ENNReal.toReal_pos hμ0 hμtop
  have hμ_le1_r : (μ (Metric.ball x r)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : μ _ ≤ 1)
  have hq_nonneg : 0 ≤ Real.log (μ (Metric.ball x r)).toReal /
      Real.log (ν (Metric.ball x r)).toReal :=
    div_nonneg_of_nonpos (Real.log_nonpos hμ_pos.le hμ_le1_r) hlogν_neg.le
  rw [relDimRatio_def, ite_eq_right hμ0, ite_eq_right hμtop, ite_eq_right hnot, hrpow,
    ENNReal.ofReal_le_ofReal_iff hq_nonneg, le_div_iff_of_neg hlogν_neg, ← Real.log_rpow hν_pos,
    Real.log_le_log_iff hμ_pos (Real.rpow_pos_of_pos hν_pos _),
    ← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hν_pos.le _), ENNReal.ofReal_toReal hμtop]
private lemma eventually_ball_pos_lt_one {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < ν (Metric.ball x r) ∧ ν (Metric.ball x r) < 1 := by
  obtain ⟨δ, hδ, hlt⟩ := hν.measure_ball_lt_one_eventually
  exact eventually_nhdsWithin_Ioi_iff.mpr ⟨δ, hδ, fun hr hrδ ↦
    ⟨measure_ball_pos_of_mem_support hx hr, hlt _ hr hrδ x⟩⟩
/-- Whenever $\gamma' > 0$ and $\overline{\gamma}_{\mu, \nu}(x) < \gamma'$,
$\nu(B(x, r))^{\gamma'} \le \mu(B(x, r))$ eventually as $r \downarrow 0$. -/
theorem eventually_ball_ge_rpow_of_relUpperDim_lt {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) {γ' : ℝ} (hγ' : 0 < γ')
    (hlt : relUpperDim μ ν x < ENNReal.ofReal γ') :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (Metric.ball x r)) ^ γ' ≤ μ (Metric.ball x r) := by
  filter_upwards [eventually_ball_pos_lt_one hν hx, Filter.eventually_lt_of_limsup_lt hlt] with
    r ⟨hν0, hν1⟩ hr
  exact (relDimRatio_le_ofReal_iff μ ν hγ'.le hν0 hν1).mp hr.le
/-- Threshold characterization for `relUpperDim` on $x \in \mathrm{supp}(\nu)$ with
$\gamma \ge 0$. -/
theorem relUpperDim_le_ofReal_iff {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support)
    {γ : ℝ} (hγ : 0 ≤ γ) : relUpperDim μ ν x ≤ ENNReal.ofReal γ ↔
      ∀ γ' : ℝ, γ < γ' → ∀ᶠ r : ℝ in 𝓝[>] 0, (ν (Metric.ball x r)) ^ γ' ≤ μ (Metric.ball x r) := by
  refine ⟨fun hle γ' hγγ' ↦ eventually_ball_ge_rpow_of_relUpperDim_lt hν hx (hγ.trans_lt hγγ')
      (hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hγ.trans_lt hγγ')).mpr hγγ')),
    fun hforall ↦ le_of_not_gt fun hgt ↦ ?_⟩
  obtain ⟨γ', hγγ', hγ'_lt⟩ : ∃ γ' : ℝ, γ < γ' ∧ ENNReal.ofReal γ' < relUpperDim μ ν x := by
    rcases eq_or_ne (relUpperDim μ ν x) ⊤ with htop | hne
    · exact ⟨γ + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < (relUpperDim μ ν x).toReal :=
        ENNReal.toReal_pos (bot_le.trans_lt hgt).ne' hne
      have htoReal : γ < (relUpperDim μ ν x).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).mp (by rwa [ENNReal.ofReal_toReal hne])
      refine ⟨(γ + (relUpperDim μ ν x).toReal) / 2, by linarith, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  exact hγ'_lt.not_ge (Filter.limsup_le_of_le (h := by
    filter_upwards [eventually_ball_pos_lt_one hν hx, hforall γ' hγγ'] with r ⟨hν0, hν1⟩ hrpow
    exact (relDimRatio_le_ofReal_iff μ ν (hγ.trans hγγ'.le) hν0 hν1).mpr hrpow))
/-- Whenever $\gamma' < \underline{\gamma}_{\mu, \nu}(x)$,
$\mu(B(x, r)) \le \nu(B(x, r))^{\gamma'}$ eventually as $r \downarrow 0$. -/
theorem eventually_ball_le_rpow_of_lt_relLowerDim {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support)
    {γ' : ℝ} (hlt : ENNReal.ofReal γ' < relLowerDim μ ν x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ γ' := by
  have hev := eventually_ball_pos_lt_one hν hx
  rcases lt_or_ge γ' 0 with hneg | _
  · filter_upwards [hev] with r _
    exact (prob_le_one : μ _ ≤ 1).trans (one_le_rpow_of_le_one_of_nonpos prob_le_one hneg.le)
  · filter_upwards [hev, Filter.eventually_lt_of_lt_liminf hlt] with r ⟨hν0, hν1⟩ hr
    exact (ofReal_le_relDimRatio_iff μ ν hν0 hν1).mp hr.le
/-- Threshold characterization for `relLowerDim` on $x \in \mathrm{supp}(\nu)$ with
$\gamma \ge 0$. -/
theorem ofReal_le_relLowerDim_iff {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal γ ≤ relLowerDim μ ν x ↔ ∀ γ' : ℝ, γ' < γ →
      ∀ᶠ r : ℝ in 𝓝[>] 0, μ (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ γ' := by
  constructor
  · intro hle γ' hγ'γ; rcases lt_or_ge γ' 0 with hneg | hnonneg
    · filter_upwards [eventually_ball_pos_lt_one hν hx] with r _
      exact (prob_le_one : μ _ ≤ 1).trans (one_le_rpow_of_le_one_of_nonpos prob_le_one hneg.le)
    · exact eventually_ball_le_rpow_of_lt_relLowerDim hν hx
        (((ENNReal.ofReal_lt_ofReal_iff (hnonneg.trans_lt hγ'γ)).mpr hγ'γ).trans_le hle)
  · intro hforall; rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · simp
    · refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨γ', hγ'_lt, hrel_lt⟩ :
          ∃ γ' : ℝ, γ' < γ ∧ relLowerDim μ ν x < ENNReal.ofReal γ' := by
        rcases eq_or_ne (relLowerDim μ ν x) 0 with h0 | hne0
        · exact ⟨γ / 2, by linarith, h0 ▸ ENNReal.ofReal_pos.mpr (by positivity)⟩
        · have hne_top : relLowerDim μ ν x ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
          have htoReal_lt : (relLowerDim μ ν x).toReal < γ :=
            (ENNReal.ofReal_lt_ofReal_iff hγ_pos).mp (by rwa [ENNReal.ofReal_toReal hne_top])
          have hnonneg : 0 ≤ (relLowerDim μ ν x).toReal := ENNReal.toReal_nonneg
          refine ⟨((relLowerDim μ ν x).toReal + γ) / 2, by linarith, ?_⟩
          conv_lhs => rw [← ENNReal.ofReal_toReal hne_top]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      exact hrel_lt.not_ge (Filter.le_liminf_of_le (h := by
        filter_upwards [eventually_ball_pos_lt_one hν hx, hforall γ' hγ'_lt] with r ⟨hν0, hν1⟩ hrp
        exact (ofReal_le_relDimRatio_iff μ ν hν0 hν1).mpr hrp))
private lemma eventually_relDimRatio_self_eq_one {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, relDimRatio ν ν x r = 1 := by
  filter_upwards [eventually_ball_pos_lt_one hν hx] with r ⟨hν0, hν1⟩
  obtain ⟨_, _, hlog_neg, _⟩ := ball_nu_log_and_rpow ν 1 hν0 hν1
  have hnot : ¬ (ν (Metric.ball x r) = 0 ∨ 1 ≤ ν (Metric.ball x r)) := by
    push Not; exact ⟨hν0.ne', hν1⟩
  rw [relDimRatio_def, ite_eq_right hν0.ne', ite_eq_right (hν1.trans ENNReal.one_lt_top).ne,
    ite_eq_right hnot, div_self hlog_neg.ne, ENNReal.ofReal_one]
/-- On $x \in \mathrm{supp}(\nu)$, $\overline{\gamma}_{\nu, \nu}(x) = 1$. -/
theorem relUpperDim_self {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) :
    relUpperDim ν ν x = 1 :=
  (Filter.limsup_congr (eventually_relDimRatio_self_eq_one hν hx)).trans (Filter.limsup_const 1)
/-- On $x \in \mathrm{supp}(\nu)$, $\underline{\gamma}_{\nu, \nu}(x) = 1$. -/
theorem relLowerDim_self {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsQuasiAhlforsMeasure ν α) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ν.support) :
    relLowerDim ν ν x = 1 :=
  (Filter.liminf_congr (eventually_relDimRatio_self_eq_one hν hx)).trans (Filter.liminf_const 1)

variable {d k : ℕ} (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d)))
  (ν : Measure (EuclideanSpace ℝ (Fin d)))
/-- Upper singularity level set $\overline{\mathcal{K}}^\gamma$. -/
def upperLevelLe (γ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ commonSupport μ ν | ∀ j : Fin k, relUpperDim (μ j) ν x ≤ ENNReal.ofReal (γ.ofLp j)}
/-- Definitional unfolding of `upperLevelLe`. -/
theorem upperLevelLe_def (γ : EuclideanSpace ℝ (Fin k)) : upperLevelLe μ ν γ = {x ∈
    commonSupport μ ν | ∀ j : Fin k, relUpperDim (μ j) ν x ≤ ENNReal.ofReal (γ.ofLp j)} := rfl
/-- Membership characterization for `upperLevelLe`. -/
@[simp, grind =] theorem mem_upperLevelLe_iff {d k : ℕ}
    {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin d)} : x ∈ upperLevelLe μ ν γ ↔
      x ∈ commonSupport μ ν ∧ ∀ j : Fin k, relUpperDim (μ j) ν x ≤ ENNReal.ofReal (γ.ofLp j) :=
  Iff.rfl
/-- Lower-bounded upper singularity level set $\overline{\mathcal{K}}_\gamma$. -/
def upperLevelGe (γ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ commonSupport μ ν | ∀ j : Fin k, ENNReal.ofReal (γ.ofLp j) ≤ relUpperDim (μ j) ν x}
/-- Definitional unfolding of `upperLevelGe`. -/
theorem upperLevelGe_def (γ : EuclideanSpace ℝ (Fin k)) : upperLevelGe μ ν γ = {x ∈
    commonSupport μ ν | ∀ j : Fin k, ENNReal.ofReal (γ.ofLp j) ≤ relUpperDim (μ j) ν x} := rfl
/-- Membership characterization for `upperLevelGe`. -/
@[simp, grind =] theorem mem_upperLevelGe_iff {d k : ℕ}
    {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin d)} : x ∈ upperLevelGe μ ν γ ↔
      x ∈ commonSupport μ ν ∧ ∀ j : Fin k, ENNReal.ofReal (γ.ofLp j) ≤ relUpperDim (μ j) ν x :=
  Iff.rfl
/-- Upper-bounded lower singularity level set $\underline{K}^\gamma$. -/
def lowerLevelLe (γ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ commonSupport μ ν | ∀ j : Fin k, relLowerDim (μ j) ν x ≤ ENNReal.ofReal (γ.ofLp j)}
/-- Definitional unfolding of `lowerLevelLe`. -/
theorem lowerLevelLe_def (γ : EuclideanSpace ℝ (Fin k)) : lowerLevelLe μ ν γ = {x ∈
    commonSupport μ ν | ∀ j : Fin k, relLowerDim (μ j) ν x ≤ ENNReal.ofReal (γ.ofLp j)} := rfl
/-- Membership characterization for `lowerLevelLe`. -/
@[simp, grind =] theorem mem_lowerLevelLe_iff {d k : ℕ}
    {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin d)} : x ∈ lowerLevelLe μ ν γ ↔
      x ∈ commonSupport μ ν ∧ ∀ j : Fin k, relLowerDim (μ j) ν x ≤ ENNReal.ofReal (γ.ofLp j) :=
  Iff.rfl
/-- Lower singularity level set $\underline{K}_\gamma$. -/
def lowerLevelGe (γ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ commonSupport μ ν | ∀ j : Fin k, ENNReal.ofReal (γ.ofLp j) ≤ relLowerDim (μ j) ν x}
/-- Definitional unfolding of `lowerLevelGe`. -/
theorem lowerLevelGe_def (γ : EuclideanSpace ℝ (Fin k)) : lowerLevelGe μ ν γ = {x ∈
    commonSupport μ ν | ∀ j : Fin k, ENNReal.ofReal (γ.ofLp j) ≤ relLowerDim (μ j) ν x} := rfl
/-- Membership characterization for `lowerLevelGe`. -/
@[simp, grind =] theorem mem_lowerLevelGe_iff {d k : ℕ}
    {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin d)} : x ∈ lowerLevelGe μ ν γ ↔
      x ∈ commonSupport μ ν ∧ ∀ j : Fin k, ENNReal.ofReal (γ.ofLp j) ≤ relLowerDim (μ j) ν x :=
  Iff.rfl
/-- Joint relative singularity level set $K(\gamma) := \underline{K}_\gamma \cap
\overline{\mathcal{K}}^\gamma$. -/
def relLevelSet (γ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin d)) :=
  lowerLevelGe μ ν γ ∩ upperLevelLe μ ν γ
/-- Definitional unfolding of `relLevelSet`. -/
theorem relLevelSet_def (γ : EuclideanSpace ℝ (Fin k)) :
    relLevelSet μ ν γ = lowerLevelGe μ ν γ ∩ upperLevelLe μ ν γ := rfl
/-- Membership characterization for `relLevelSet`. -/
@[simp, grind =] theorem mem_relLevelSet_iff {d k : ℕ}
    {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin d)} : x ∈ relLevelSet μ ν γ ↔
      x ∈ commonSupport μ ν ∧ ∀ j : Fin k, ENNReal.ofReal (γ.ofLp j) ≤ relLowerDim (μ j) ν x ∧
        relUpperDim (μ j) ν x ≤ ENNReal.ofReal (γ.ofLp j) := by
  simp only [relLevelSet_def, mem_inter_iff, mem_lowerLevelGe_iff, mem_upperLevelLe_iff]
  exact ⟨fun ⟨⟨hx, hlow⟩, ⟨_, hup⟩⟩ ↦ ⟨hx, fun j ↦ ⟨hlow j, hup j⟩⟩,
    fun ⟨hx, h⟩ ↦ ⟨⟨hx, fun j ↦ (h j).1⟩, ⟨hx, fun j ↦ (h j).2⟩⟩⟩
/-- Exact relative singularity level set $E_\xi(\gamma)$. -/
def exactLevelSet (γ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ commonSupport μ ν | ∀ j : Fin k, relLowerDim (μ j) ν x = ENNReal.ofReal (γ.ofLp j) ∧
    relUpperDim (μ j) ν x = ENNReal.ofReal (γ.ofLp j)}
/-- Definitional unfolding of `exactLevelSet`. -/
theorem exactLevelSet_def (γ : EuclideanSpace ℝ (Fin k)) : exactLevelSet μ ν γ =
    {x ∈ commonSupport μ ν | ∀ j : Fin k, relLowerDim (μ j) ν x = ENNReal.ofReal (γ.ofLp j) ∧
      relUpperDim (μ j) ν x = ENNReal.ofReal (γ.ofLp j)} := rfl
/-- Membership characterization for `exactLevelSet`. -/
@[simp, grind =] theorem mem_exactLevelSet_iff {d k : ℕ}
    {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin d)} : x ∈ exactLevelSet μ ν γ ↔
      x ∈ commonSupport μ ν ∧ ∀ j : Fin k, relLowerDim (μ j) ν x = ENNReal.ofReal (γ.ofLp j) ∧
        relUpperDim (μ j) ν x = ENNReal.ofReal (γ.ofLp j) := Iff.rfl
/-- Coincidence $E_\xi(\gamma) = K(\gamma)$. -/
theorem exactLevelSet_eq_relLevelSet (γ : EuclideanSpace ℝ (Fin k)) :
    exactLevelSet μ ν γ = relLevelSet μ ν γ := by
  ext x; simp only [mem_exactLevelSet_iff, mem_relLevelSet_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun j ↦ ⟨(h j).1.symm.le, (h j).2.le⟩⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun j ↦ ?_⟩⟩
  have hlu := relLowerDim_le_relUpperDim (μ j) ν x
  exact ⟨le_antisymm (hlu.trans (h j).2) (h j).1, le_antisymm (h j).2 ((h j).1.trans hlu)⟩
/-- Limit characterization of `exactLevelSet`:
$x \in E_\xi(\gamma) \iff x \in S_\mu \cap S_\nu$ and
$\lim_{r \downarrow 0} \frac{\log \mu_j(B(x, r))}{\log \nu(B(x, r))} = \gamma_j$ for all $j$. -/
theorem mem_exactLevelSet_iff_tendsto {d k : ℕ}
    {μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {γ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ exactLevelSet μ ν γ ↔ x ∈ commonSupport μ ν ∧
      ∀ j : Fin k, Filter.Tendsto (relDimRatio (μ j) ν x) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (γ.ofLp j))) := by
  simp only [mem_exactLevelSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦
    ⟨fun ⟨hlow, hup⟩ ↦ tendsto_of_liminf_eq_limsup hlow hup,
     fun ht ↦ ⟨ht.liminf_eq, ht.limsup_eq⟩⟩
/-- `upperLevelLe ⊆ commonSupport`. -/
theorem upperLevelLe_subset_commonSupport (γ : EuclideanSpace ℝ (Fin k)) :
    upperLevelLe μ ν γ ⊆ commonSupport μ ν := fun _ hx ↦ hx.1
/-- `lowerLevelGe ⊆ commonSupport`. -/
theorem lowerLevelGe_subset_commonSupport (γ : EuclideanSpace ℝ (Fin k)) :
    lowerLevelGe μ ν γ ⊆ commonSupport μ ν := fun _ hx ↦ hx.1
/-- `relLevelSet ⊆ commonSupport`. -/
theorem relLevelSet_subset_commonSupport (γ : EuclideanSpace ℝ (Fin k)) :
    relLevelSet μ ν γ ⊆ commonSupport μ ν := fun _ hx ↦ (mem_relLevelSet_iff.mp hx).1
/-- `relLevelSet ⊆ lowerLevelGe`. -/
theorem relLevelSet_subset_lowerLevelGe (γ : EuclideanSpace ℝ (Fin k)) :
    relLevelSet μ ν γ ⊆ lowerLevelGe μ ν γ := inter_subset_left
/-- `relLevelSet ⊆ upperLevelLe`. -/
theorem relLevelSet_subset_upperLevelLe (γ : EuclideanSpace ℝ (Fin k)) :
    relLevelSet μ ν γ ⊆ upperLevelLe μ ν γ := inter_subset_right
/-- Borel measurability of `upperLevelLe`. -/
theorem measurableSet_upperLevelLe {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α)
    (γ : EuclideanSpace ℝ (Fin k)) : MeasurableSet (upperLevelLe μ ν γ) := by
  obtain ⟨δ₀, hδ₀, hlt_one⟩ := hν.measure_ball_lt_one_eventually
  rw [show upperLevelLe μ ν γ = commonSupport μ ν ∩ ⋂ j : Fin k, ⋂ n : ℕ, ⋃ m : ℕ,
      {x ∈ commonSupport μ ν | ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
        (ν (Metric.ball x r)) ^ (max 0 (γ.ofLp j) + 1 / (n + 1 : ℝ)) ≤ μ j (Metric.ball x r)} by
    ext x; simp only [mem_upperLevelLe_iff, mem_inter_iff, mem_iInter, mem_iUnion, mem_sep_iff]
    by_cases hx : x ∈ commonSupport μ ν
    · simp only [hx, true_and]; refine forall_congr' fun j ↦ ?_
      rw [show ENNReal.ofReal (γ.ofLp j) = ENNReal.ofReal (max 0 (γ.ofLp j)) by
        rcases le_or_gt (γ.ofLp j) 0 with hj | hj
        · rw [ENNReal.ofReal_of_nonpos hj, max_eq_left hj, ENNReal.ofReal_zero]
        · rw [max_eq_right hj.le],
        relUpperDim_le_ofReal_iff hν (mem_commonSupport_iff.mp hx).2 (le_max_left _ _)]
      refine ⟨fun h n ↦ ?_, fun h γ' hγ' ↦ ?_⟩
      · obtain ⟨δ, hδ, hb⟩ := eventually_nhdsWithin_Ioi_iff.mp
          (h (max 0 (γ.ofLp j) + 1 / (n + 1 : ℝ)) (lt_add_of_pos_right _ (by positivity)))
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ; exact ⟨m, fun _ hr hrm ↦ hb hr (hrm.trans hm)⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hγ'); obtain ⟨m, hm⟩ := h n
        refine eventually_nhdsWithin_Ioi_iff.mpr
          ⟨min (1 / (m + 1 : ℝ)) δ₀, lt_min (by positivity) hδ₀, fun {r} hr hrm ↦ ?_⟩
        exact (rpow_anti_of_le_one (hlt_one r hr (hrm.trans_le (min_le_right _ _)) x).le
          (by linarith)).trans (hm r hr (hrm.trans_le (min_le_left _ _)))
    · simp [hx]]
  exact (isClosed_commonSupport μ ν).measurableSet.inter (MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_ball_rpow_le (μ j) ν (isClosed_commonSupport μ ν).measurableSet _ _
        (by positivity))
/-- Borel measurability of `lowerLevelGe`. -/
theorem measurableSet_lowerLevelGe [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (γ : EuclideanSpace ℝ (Fin k)) :
    MeasurableSet (lowerLevelGe μ ν γ) := by
  rw [show lowerLevelGe μ ν γ = commonSupport μ ν ∩ ⋂ j : Fin k,
      if 0 < γ.ofLp j then ⋂ n : ℕ, ⋃ m : ℕ,
        {x ∈ commonSupport μ ν | ∀ r : ℝ, 0 < r → r < 1 / (m + 1 : ℝ) →
          μ j (Metric.ball x r) ≤ (ν (Metric.ball x r)) ^ (γ.ofLp j - 1 / (n + 1 : ℝ))}
      else Set.univ by
    ext x; simp only [mem_lowerLevelGe_iff, mem_inter_iff, mem_iInter]
    by_cases hx : x ∈ commonSupport μ ν
    · simp only [hx, true_and]; refine forall_congr' fun j ↦ ?_
      split_ifs with hj
      · simp only [mem_iInter, mem_iUnion, mem_sep_iff, hx, true_and]
        rw [ofReal_le_relLowerDim_iff hν (mem_commonSupport_iff.mp hx).2 hj.le]
        refine ⟨fun h n ↦ ?_, fun h γ' hγ' ↦ ?_⟩
        · obtain ⟨δ, hδ, hb⟩ := eventually_nhdsWithin_Ioi_iff.mp
            (h (γ.ofLp j - 1 / (n + 1 : ℝ)) (sub_lt_self _ (by positivity)))
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ; exact ⟨m, fun _ hr hrm ↦ hb hr (hrm.trans hm)⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hγ'); obtain ⟨m, hm⟩ := h n
          refine eventually_nhdsWithin_Ioi_iff.mpr ⟨1 / (m + 1 : ℝ), by positivity, fun hr hrm ↦ ?_⟩
          exact (hm _ hr hrm).trans (rpow_anti_of_le_one prob_le_one (by linarith))
      · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hj)]
    · simp [hx]]
  refine (isClosed_commonSupport μ ν).measurableSet.inter (MeasurableSet.iInter fun j ↦ ?_)
  split_ifs with hj
  · exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le_ball_rpow (μ j) ν (isClosed_commonSupport μ ν).measurableSet _ _
  · exact MeasurableSet.univ
/-- Borel measurability of `relLevelSet`. -/
theorem measurableSet_relLevelSet [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (γ : EuclideanSpace ℝ (Fin k)) :
    MeasurableSet (relLevelSet μ ν γ) :=
  (measurableSet_lowerLevelGe μ ν hν γ).inter (measurableSet_upperLevelLe μ ν hν γ)
/-- Borel measurability of `exactLevelSet`. -/
theorem measurableSet_exactLevelSet [∀ j, IsProbabilityMeasure (μ j)] [IsProbabilityMeasure ν]
    {α : ℝ} (hν : IsQuasiAhlforsMeasure ν α) (γ : EuclideanSpace ℝ (Fin k)) :
    MeasurableSet (exactLevelSet μ ν γ) := by
  rw [exactLevelSet_eq_relLevelSet]; exact measurableSet_relLevelSet μ ν hν γ

end LocalRelativeDimensions

end Papers.arxiv_2103_05466
