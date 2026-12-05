module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Pronzato, Anatoly Zhigljavsky,
   "Quasi-uniform designs with optimal and near-optimal uniformity constant", arXiv:2112.10401v1,
   https://arxiv.org/abs/2112.10401v1, DOI: https://doi.org/10.1016/j.jat.2023.105931. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2112_10401.GreedyPacking

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Volume-Based Asymptotic Bounds and the Sharp Uniformity Lower Bound

This module formalizes the volume-packing and covering inequalities for point designs in
finite-dimensional real normed spaces equipped with a Haar measure (Lemma 2.1), the resulting
$O(n^{-1/d})$ asymptotic rates for fill distance and separation radius of quasi-uniform sequences
(Corollary 2.1), the sharp lower bound $\limsup_{n\to\infty} \rho(X_n, S) \ge 2$ and
$\beta(X_\infty) \ge 2$ for nested designs on compact domains of positive volume (Theorem 1.1),
and the resulting mesh-ratio ($\mathrm{MR}$) optimality of greedy packing sequences.

## Main declarations

* **Volume bounds and Euclidean unit-ball volume**:
  `Papers.arxiv_2112_10401.fillDistance_ge_volume_bound`,
  `Papers.arxiv_2112_10401.separationRadius_le_volume_bound`,
  `Papers.arxiv_2112_10401.euclidean_unit_ball_volume`.
* **Quasi-uniform asymptotic rates**:
  `Papers.arxiv_2112_10401.quasiUniformNested_asymptotic_rates`,
  `Papers.arxiv_2112_10401.quasiUniform_asymptotic_rates`.
* **Sharp uniformity lower bound and MR-optimality of greedy packing**:
  `Papers.arxiv_2112_10401.two_le_limsup_meshRatio_nested`,
  `Papers.arxiv_2112_10401.two_le_nestedUniformityConstant`,
  `Papers.arxiv_2112_10401.two_le_limsup_meshRatio`,
  `Papers.arxiv_2112_10401.two_le_uniformityConstant`,
  `Papers.arxiv_2112_10401.uniformityConstant_eq_two_of_isGreedyPackingSeq`,
  `Papers.arxiv_2112_10401.isMROptimal_of_isGreedyPackingSeq`,
  `Papers.arxiv_2112_10401.exists_isMROptimal_unitInterval`.

## Source correspondence

`mcom_PZ_hal.tex` (`arXiv:2112.10401`):
* Section 1, Theorem 1.1 (`\label{th:1}`, `\label{eq:MR_optimal}`, `mcom_PZ_hal.tex:170–187`)
  and Section 2 proof (`mcom_PZ_hal.tex:281–290`):
  `two_le_limsup_meshRatio_nested`, `two_le_nestedUniformityConstant`,
  `two_le_limsup_meshRatio`, `two_le_uniformityConstant`,
  `uniformityConstant_eq_two_of_isGreedyPackingSeq`, `isMROptimal_of_isGreedyPackingSeq`.
* Section 2, Lemma 2.1 (`\label{L:CR&PR-anydesign}`, `mcom_PZ_hal.tex:208–217`):
  `fillDistance_ge_volume_bound`, `separationRadius_le_volume_bound`.
* Section 2, Corollary 2.1 (`\label{Coro:CR&PR-sequence}`, `\label{eq:speed}`,
  `mcom_PZ_hal.tex:239–248`):
  `quasiUniformNested_asymptotic_rates`, `quasiUniform_asymptotic_rates`.
-/

public section

namespace Papers.arxiv_2112_10401

open Set Function Filter MeasureTheory Metric
open scoped Pointwise Topology

section Helpers

private lemma IsNestedDesignSeq.subset_of_le {E : Type*} {S : Set E} {X : ℕ → Set E}
    (hX : IsNestedDesignSeq S X) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : X m ⊆ X n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact Subset.rfl
  | succ l ih => exact (ih (by omega)).trans ((isNestedDesignSeq_iff.mp hX).2 (m + l) (by omega))

private lemma unitClosedBall_measureReal_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    0 < μ.real (Metric.closedBall (0 : E) 1) := by
  have hopen : 0 < μ (Metric.ball (0 : E) 1) :=
    Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hle : μ (Metric.ball (0 : E) 1) ≤ μ (Metric.closedBall (0 : E) 1) :=
    measure_mono Metric.ball_subset_closedBall
  have htop : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  exact ENNReal.toReal_pos (hopen.trans_le hle).ne' htop

private lemma infinite_of_measureReal_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS_vol : 0 < μ.real S) : S.Infinite := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  intro hfin
  have hzero : μ S = 0 := by
    have hcov : S ⊆ ⋃ x ∈ hfin.toFinset, ({x} : Set E) := fun x hx ↦
      Set.mem_iUnion₂.mpr ⟨x, hfin.mem_toFinset.mpr hx, Set.mem_singleton x⟩
    refine le_antisymm ((measure_mono hcov).trans ?_) bot_le
    refine (measure_biUnion_finset_le hfin.toFinset fun x ↦ ({x} : Set E)).trans_eq ?_
    simp [← Metric.sphere_zero, Measure.addHaar_sphere μ]
  rw [MeasureTheory.measureReal_def, hzero, ENNReal.toReal_zero] at hS_vol
  exact lt_irrefl 0 hS_vol

private lemma rpow_div_finrank_le_of_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hd : 1 ≤ Module.finrank ℝ E) {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : a ≤ (n : ℝ) * b ^ Module.finrank ℝ E) :
    a ^ ((1 : ℝ) / Module.finrank ℝ E) * (n : ℝ) ^ (-(1 : ℝ) / Module.finrank ℝ E) ≤ b := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow := Real.rpow_le_rpow ha hle (by positivity : (0 : ℝ) ≤ (1 : ℝ) / d)
  rw [Real.mul_rpow hn_pos.le (pow_nonneg hb d), ← Real.rpow_natCast b d,
    ← Real.rpow_mul hb, mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hpow
  calc a ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)
      ≤ ((n : ℝ) ^ ((1 : ℝ) / d) * b) * (n : ℝ) ^ (-(1 : ℝ) / d) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le _)
    _ = ((n : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) * b := by ring
    _ = (n : ℝ) ^ ((1 : ℝ) / d + (-(1 : ℝ) / d)) * b := by rw [← Real.rpow_add hn_pos]
    _ = b := by ring_nf; simp

private lemma le_rpow_div_finrank_of_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hd : 1 ≤ Module.finrank ℝ E) {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (ha : 0 ≤ a)
    (hle : (n : ℝ) * a ^ Module.finrank ℝ E ≤ b) :
    a ≤ b ^ ((1 : ℝ) / Module.finrank ℝ E) * (n : ℝ) ^ (-(1 : ℝ) / Module.finrank ℝ E) := by
  set d := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow := Real.rpow_le_rpow (mul_nonneg hn_pos.le (pow_nonneg ha d)) hle
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / d)
  rw [Real.mul_rpow hn_pos.le (pow_nonneg ha d), ← Real.rpow_natCast a d,
    ← Real.rpow_mul ha, mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hpow
  calc a = ((n : ℝ) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d)) * a := by
        rw [← Real.rpow_add hn_pos]; ring_nf; simp
    _ = ((n : ℝ) ^ ((1 : ℝ) / d) * a) * (n : ℝ) ^ (-(1 : ℝ) / d) := by ring
    _ ≤ b ^ ((1 : ℝ) / d) * (n : ℝ) ^ (-(1 : ℝ) / d) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le _)

end Helpers

/-! ### 1. Volume bounds for point designs (Lemma 2.1) -/

section VolumeBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Volume lower bound on fill distance (Lemma 2.1, part 1)**: for any $n$-point design
$X \subseteq S$ ($n \ge 1$) in a compact set $S \subseteq E$,
$(\mu(S) / \mu(\overline{B}(0, 1)))^{1/d}\, n^{-1/d} \le h(X, S)$. -/
theorem fillDistance_ge_volume_bound (hd : 1 ≤ Module.finrank ℝ E) {S X : Set E}
    (hS : IsCompact S) {n : ℕ} (hn : 1 ≤ n) (hX : IsPointDesign n S X) :
    (μ.real S / μ.real (Metric.closedBall (0 : E) 1)) ^ ((1 : ℝ) / Module.finrank ℝ E) *
      (n : ℝ) ^ (-(1 : ℝ) / Module.finrank ℝ E) ≤ Metric.fillDistance X S := by
  set d := Module.finrank ℝ E
  set h := Metric.fillDistance X S
  set V := μ.real (Metric.closedBall (0 : E) 1)
  have hV_pos : 0 < V := unitClosedBall_measureReal_pos μ
  have hh_nn : 0 ≤ h := fillDistance_nonneg X S
  let s : Finset E := hX.finite.toFinset
  have hs_coe : (s : Set E) = X := hX.finite.coe_toFinset
  have hs_card : s.card = n := by
    rw [← Set.ncard_coe_finset, hs_coe, hX.ncard_eq]
  have hcov : S ⊆ ⋃ x ∈ s, Metric.closedBall x h := by
    intro y hyS
    obtain ⟨x, hxX, hdist⟩ := hX.finite.isCompact.exists_infDist_eq_dist (hX.nonempty hn) y
    have hyx : dist y x ≤ h := by
      rw [← hdist]; exact le_fillDistance_of_mem hS.isBounded hyS
    exact Set.mem_iUnion₂.mpr ⟨x, hX.finite.mem_toFinset.mpr hxX, Metric.mem_closedBall.mpr hyx⟩
  have hvol_le : ∑ x ∈ s, μ (Metric.closedBall x h) ≥ μ S :=
    (measure_mono hcov).trans (measure_biUnion_finset_le s fun x ↦ Metric.closedBall x h)
  have hball_eq : ∀ x : E, μ (Metric.closedBall x h) =
      ENNReal.ofReal (h ^ d) * μ (Metric.closedBall (0 : E) 1) := fun x ↦
    Measure.addHaar_closedBall' μ x hh_nn
  simp_rw [hball_eq, Finset.sum_const, hs_card, nsmul_eq_mul] at hvol_le
  have hreal_le : μ.real S ≤ (n : ℝ) * (h ^ d * V) := by
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (isCompact_closedBall (0 : E) 1).measure_lt_top.ne)) hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hh_nn d)] at hr
    exact hr
  have hdiv_le : μ.real S / V ≤ (n : ℝ) * h ^ d := by
    rw [div_le_iff₀ hV_pos]; linarith
  exact rpow_div_finrank_le_of_mul_le hd hn (div_nonneg measureReal_nonneg hV_pos.le) hh_nn hdiv_le

/-- **Volume upper bound on separation radius (Lemma 2.1, part 2)**: for any $n$-point design
$X \subseteq S$ and $m$-point sub-design $X_m \subseteq X$ ($2 \le m \le n$) in a compact set
$S \subseteq E$, letting $S_0 = S + \overline{B}(0, q(X_m))$,
$q(X) \le (\mu(S_0) / \mu(\overline{B}(0, 1)))^{1/d}\, n^{-1/d}$. -/
theorem separationRadius_le_volume_bound (hd : 1 ≤ Module.finrank ℝ E) {S X Xm : Set E}
    (hS : IsCompact S) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hX : IsPointDesign n S X) (hXm : IsPointDesign m S Xm) (hsub : Xm ⊆ X) :
    Metric.separationRadius X ≤
      (μ.real (S + Metric.closedBall (0 : E) (Metric.separationRadius Xm)) /
        μ.real (Metric.closedBall (0 : E) 1)) ^ ((1 : ℝ) / Module.finrank ℝ E) *
        (n : ℝ) ^ (-(1 : ℝ) / Module.finrank ℝ E) := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  set d := Module.finrank ℝ E
  set q := Metric.separationRadius X
  set qm := Metric.separationRadius Xm
  set S₀ := S + Metric.closedBall (0 : E) qm
  set V := μ.real (Metric.closedBall (0 : E) 1)
  have hV_pos : 0 < V := unitClosedBall_measureReal_pos μ
  have hq_nn : 0 ≤ q := Metric.separationRadius_nonneg X
  have hq_le_qm : q ≤ qm := separationRadius_anti hsub (hXm.nontrivial hm)
  have hS₀_comp : IsCompact S₀ := hS.add (isCompact_closedBall (0 : E) qm)
  let s : Finset E := hX.finite.toFinset
  have hs_coe : (s : Set E) = X := hX.finite.coe_toFinset
  have hs_card : s.card = n := by
    rw [← Set.ncard_coe_finset, hs_coe, hX.ncard_eq]
  have hdisj : (s : Set E).PairwiseDisjoint (fun x ↦ Metric.ball x q) := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
    rw [hs_coe] at hx₁ hx₂
    rw [Metric.mem_ball, dist_comm] at hy₁ hy₂
    exact hne (Metric.subsingleton_inter_ball_separationRadius X y
      ⟨hx₁, Metric.mem_ball.mpr hy₁⟩ ⟨hx₂, Metric.mem_ball.mpr hy₂⟩)
  have hsub_S₀ : (⋃ x ∈ s, Metric.ball x q) ⊆ S₀ := by
    intro y hy
    obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp hy
    have hxX : x ∈ X := hs_coe ▸ hxs
    have hy_sub : y - x ∈ Metric.closedBall (0 : E) qm := by
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hyx).le.trans hq_le_qm
    have hsum : x + (y - x) ∈ S₀ := Set.add_mem_add (hX.subset hxX) hy_sub
    rwa [add_sub_cancel] at hsum
  have hvol_le : ∑ x ∈ s, μ (Metric.ball x q) ≤ μ S₀ := by
    rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
    exact measure_mono hsub_S₀
  have hball_eq : ∀ x : E, μ (Metric.ball x q) =
      ENNReal.ofReal (q ^ d) * μ (Metric.closedBall (0 : E) 1) := fun x ↦ by
    rw [← Measure.addHaar_closedBall_eq_addHaar_ball μ x q, Measure.addHaar_closedBall' μ x hq_nn]
  simp_rw [hball_eq, Finset.sum_const, hs_card, nsmul_eq_mul] at hvol_le
  have hreal_le : (n : ℝ) * (q ^ d * V) ≤ μ.real S₀ := by
    have hr := ENNReal.toReal_mono hS₀_comp.measure_lt_top.ne hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hq_nn d)] at hr
    exact hr
  have hdiv_le : (n : ℝ) * q ^ d ≤ μ.real S₀ / V := by
    rw [le_div_iff₀ hV_pos]; linarith
  exact le_rpow_div_finrank_of_mul_le hd
    (Nat.lt_of_lt_of_le Nat.zero_lt_two (hm.trans hmn)) hq_nn hdiv_le

end VolumeBounds

/-- Volume of the closed Euclidean unit ball in $\mathbb{R}^d$ ($d \ge 1$). -/
theorem euclidean_unit_ball_volume {d : ℕ} (hd : 1 ≤ d) :
    MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_closedBall (Fin d) 0 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div]

/-! ### 2. Asymptotic $O(n^{-1/d})$ rates for quasi-uniform sequences (Corollary 2.1) -/

section AsymptoticRates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Asymptotic rates for quasi-uniform nested designs (Corollary 2.1)**: if $(X_n)$ is a
quasi-uniform nested sequence of designs in a compact set $S \subseteq E$ with $\mu(S) > 0$ and
uniformity constant $\rho$, then there exist $c_1, c_2 > 0$ such that for all $n \ge 2$,
$c_1 n^{-1/d} \le h(X_n, S) \le \rho\, q(X_n) \le c_2 n^{-1/d}$. -/
theorem quasiUniformNested_asymptotic_rates (hd : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsCompact S) (hS_vol : 0 < μ.real S) {X : ℕ → Set E}
    (hX : IsNestedDesignSeq S X) (hq : IsQuasiUniformNested S X) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
      c₁ * (n : ℝ) ^ (-(1 : ℝ) / Module.finrank ℝ E) ≤ Metric.fillDistance (X n) S ∧
      Metric.fillDistance (X n) S ≤
        (nestedUniformityConstant S X).toReal * Metric.separationRadius (X n) ∧
      (nestedUniformityConstant S X).toReal * Metric.separationRadius (X n) ≤
        c₂ * (n : ℝ) ^ (-(1 : ℝ) / Module.finrank ℝ E) := by
  set d := Module.finrank ℝ E
  set V := μ.real (Metric.closedBall (0 : E) 1)
  set ρ := (nestedUniformityConstant S X).toReal
  set S₀ := S + Metric.closedBall (0 : E) (Metric.separationRadius (X 2))
  have hV_pos : 0 < V := unitClosedBall_measureReal_pos μ
  set c₁ := (μ.real S / V) ^ ((1 : ℝ) / d)
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos hS_vol hV_pos) _
  have hS_sub_S₀ : S ⊆ S₀ := fun x hx ↦ by
    have hmem : x + (0 : E) ∈ S₀ := Set.add_mem_add hx
      (Metric.mem_closedBall_self (Metric.separationRadius_nonneg (X 2)))
    rwa [add_zero] at hmem
  have hS₀_comp : IsCompact S₀ := hS.add (isCompact_closedBall (0 : E) _)
  have hS₀_vol : 0 < μ.real S₀ :=
    hS_vol.trans_le (measureReal_mono hS_sub_S₀ hS₀_comp.measure_lt_top.ne)
  set K := (μ.real S₀ / V) ^ ((1 : ℝ) / d)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (div_pos hS₀_vol hV_pos) _
  have hleast := isLeast_upperBounds_toReal_nestedUniformityConstant hq
  have hX_des := (isNestedDesignSeq_iff.mp hX).1
  have hq2_pos : 0 < Metric.separationRadius (X 2) :=
    separationRadius_pos (hX_des 2 (by omega)).finite ((hX_des 2 (by omega)).nontrivial le_rfl)
  have hfd2_pos : 0 < Metric.fillDistance (X 2) S := by
    have hlb := fillDistance_ge_volume_bound μ hd hS (by omega : 1 ≤ 2) (hX_des 2 (by omega))
    exact lt_of_lt_of_le (mul_pos hc₁_pos (Real.rpow_pos_of_pos (by norm_num) _)) hlb
  have hρ_pos : 0 < ρ := by
    have hmr2_pos : 0 < Metric.meshRatio (X 2) S := by
      rw [meshRatio_def]; exact div_pos hfd2_pos hq2_pos
    exact hmr2_pos.trans_le (hleast.1 ⟨2, le_rfl, rfl⟩)
  refine ⟨c₁, ρ * K, hc₁_pos, mul_pos hρ_pos hK_pos, fun n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · exact fillDistance_ge_volume_bound μ hd hS (by omega) (hX_des n (by omega))
  · have hqn_pos : 0 < Metric.separationRadius (X n) :=
      separationRadius_pos (hX_des n (by omega)).finite ((hX_des n (by omega)).nontrivial hn)
    have hmr_le : Metric.meshRatio (X n) S ≤ ρ := hleast.1 ⟨n, hn, rfl⟩
    rw [meshRatio_def, div_le_iff₀ hqn_pos] at hmr_le
    exact hmr_le
  · have hsr_le := separationRadius_le_volume_bound μ hd hS le_rfl hn
      (hX_des n (by omega)) (hX_des 2 (by omega)) (hX.subset_of_le (by omega) hn)
    calc ρ * Metric.separationRadius (X n)
        ≤ ρ * (K * (n : ℝ) ^ (-(1 : ℝ) / d)) :=
          mul_le_mul_of_nonneg_left hsr_le hρ_pos.le
      _ = (ρ * K) * (n : ℝ) ^ (-(1 : ℝ) / d) := by ring

/-- **Asymptotic rates for quasi-uniform design sequences**: sequence-indexed version of
`quasiUniformNested_asymptotic_rates` for `designPrefix x n`. -/
theorem quasiUniform_asymptotic_rates (hd : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsCompact S) (hS_vol : 0 < μ.real S) {x : ℕ → E}
    (hx : IsDesignSeq S x) (hq : IsQuasiUniform S x) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
      c₁ * (n : ℝ) ^ (-(1 : ℝ) / Module.finrank ℝ E) ≤
        Metric.fillDistance (designPrefix x n) S ∧
      Metric.fillDistance (designPrefix x n) S ≤
        (uniformityConstant S x).toReal * Metric.separationRadius (designPrefix x n) ∧
      (uniformityConstant S x).toReal * Metric.separationRadius (designPrefix x n) ≤
        c₂ * (n : ℝ) ^ (-(1 : ℝ) / Module.finrank ℝ E) := by
  have hq' : IsQuasiUniformNested S (designPrefix x) :=
    isQuasiUniformNested_iff.mpr (isQuasiUniform_iff.mp hq)
  simpa only [nestedUniformityConstant_designPrefix] using
    quasiUniformNested_asymptotic_rates μ hd hS hS_vol hx.isNestedDesignSeq_designPrefix hq'

end AsymptoticRates

/-! ### 3. Sharp lower bound $\limsup \rho(X_n, S) \ge 2$ and MR-optimality (Theorem 1.1) -/

section SharpLowerBoundHelpers

variable {E : Type*} [MetricSpace E]

private lemma separationRadius_succ_le_of_meshRatio_le {S : Set E} (hS : IsCompact S)
    {X : ℕ → Set E} (hX : IsNestedDesignSeq S X) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hmr : Metric.meshRatio (X n) S ≤ r) :
    Metric.separationRadius (X (n + 1)) ≤ (r / 2) * Metric.separationRadius (X n) := by
  have hXn : IsPointDesign n S (X n) := (isNestedDesignSeq_iff.mp hX).1 n (by omega)
  have hXn1 : IsPointDesign (n + 1) S (X (n + 1)) :=
    (isNestedDesignSeq_iff.mp hX).1 (n + 1) (by omega)
  have hsub : X n ⊆ X (n + 1) := (isNestedDesignSeq_iff.mp hX).2 n (by omega)
  have hdiff_card : (X (n + 1) \ X n).ncard = 1 := by
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hXn1.finite
    rw [hXn.ncard_eq, hXn1.ncard_eq] at hadd; omega
  obtain ⟨z, hz⟩ : (X (n + 1) \ X n).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hdiff_card]; exact one_ne_zero)
  have hins_eq : insert z (X n) = X (n + 1) := by
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset hz.1 hsub) ?_ hXn1.finite
    rw [Set.ncard_insert_of_notMem hz.2 hXn.finite, hXn.ncard_eq, hXn1.ncard_eq]
  have hsr_step : Metric.separationRadius (X (n + 1)) ≤
      (1 / 2 : ℝ) * Metric.infDist z (X n) := by
    rw [← hins_eq, separationRadius_insert_of_nontrivial (hXn.nontrivial hn) hz.2]
    exact min_le_right _ _
  have hfd_le : Metric.fillDistance (X n) S ≤ r * Metric.separationRadius (X n) := by
    have hqn_pos : 0 < Metric.separationRadius (X n) :=
      separationRadius_pos hXn.finite (hXn.nontrivial hn)
    rwa [meshRatio_def, div_le_iff₀ hqn_pos] at hmr
  calc Metric.separationRadius (X (n + 1))
      ≤ (1 / 2 : ℝ) * Metric.infDist z (X n) := hsr_step
    _ ≤ (1 / 2 : ℝ) * Metric.fillDistance (X n) S :=
        mul_le_mul_of_nonneg_left (le_fillDistance_of_mem hS.isBounded (hXn1.subset hz.1))
          (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (r * Metric.separationRadius (X n)) :=
        mul_le_mul_of_nonneg_left hfd_le (by norm_num)
    _ = (r / 2) * Metric.separationRadius (X n) := by ring

private lemma tendsto_half_pow_mul_rpow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) (n₀ : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun k : ℕ ↦ (r / 2) ^ k * ((n₀ + k : ℕ) : ℝ) ^ ((1 : ℝ) / d))
      atTop (𝓝 0) := by
  have hq0 : 0 ≤ r / 2 := by linarith
  have hq1 : r / 2 < 1 := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hexp_le : (1 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (Nat.one_le_cast.mpr hd)
  have hub : Tendsto (fun k : ℕ ↦ (n₀ : ℝ) * (r / 2) ^ k + (k : ℝ) * (r / 2) ^ k)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (n₀ : ℝ) * (r / 2) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (n₀ : ℝ)
    have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (r / 2) ^ k) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one hq0 hq1
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub (fun k ↦ ?_) (fun k ↦ ?_)
  · exact mul_nonneg (pow_nonneg hq0 k) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · have hnk_le : ((n₀ + k : ℕ) : ℝ) ^ ((1 : ℝ) / d) ≤ ((n₀ + k : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (n₀ + k) with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.zero_rpow (by positivity)]
      · simpa using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hpos) hexp_le
    calc (r / 2) ^ k * ((n₀ + k : ℕ) : ℝ) ^ ((1 : ℝ) / d)
        ≤ (r / 2) ^ k * ((n₀ + k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hnk_le (pow_nonneg hq0 k)
      _ = (n₀ : ℝ) * (r / 2) ^ k + (k : ℝ) * (r / 2) ^ k := by push_cast; ring

end SharpLowerBoundHelpers

section SharpLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Sharp asymptotic mesh-ratio lower bound (Theorem 1.1)**: for any nested sequence of designs
$(X_n)_{n \ge 1}$ in a compact set $S \subseteq E$ with $\mu(S) > 0$,
$\limsup_{n \to \infty} \rho(X_n, S) \ge 2$. -/
theorem two_le_limsup_meshRatio_nested (hd : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsCompact S) (hS_vol : 0 < μ.real S) {X : ℕ → Set E}
    (hX : IsNestedDesignSeq S X) :
    (2 : EReal) ≤ Filter.limsup (fun n ↦ (Metric.meshRatio (X n) S : EReal)) Filter.atTop := by
  by_contra! hlt
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  have hy_ne_bot : y ≠ ⊥ := by rintro rfl; exact not_lt_bot hy1
  have hy_ne_top : y ≠ ⊤ := (hy2.trans (EReal.coe_lt_top 2)).ne
  set r : ℝ := y.toReal
  have hy_eq : (r : EReal) = y := EReal.coe_toReal hy_ne_top hy_ne_bot
  have hr_lt : r < 2 := EReal.coe_lt_coe_iff.mp (hy_eq.symm ▸ hy2)
  have hev : ∀ᶠ n in atTop, (Metric.meshRatio (X n) S : EReal) < (r : EReal) :=
    Filter.eventually_lt_of_limsup_lt (hy_eq.symm ▸ hy1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  set n₀ := max N₀ 2
  have hn₀_ge : 2 ≤ n₀ := le_max_right N₀ 2
  have hmr_le : ∀ n ≥ n₀, Metric.meshRatio (X n) S ≤ r := fun n hn ↦
    (EReal.coe_lt_coe_iff.mp (hN₀ n ((le_max_left N₀ 2).trans hn))).le
  have hr_nn : 0 ≤ r := by
    have hmr0 : 0 ≤ Metric.meshRatio (X n₀) S := by
      rw [meshRatio_def]
      exact div_nonneg (fillDistance_nonneg _ _) (Metric.separationRadius_nonneg _)
    exact hmr0.trans (hmr_le n₀ le_rfl)
  have hqu : IsQuasiUniformNested S X := by
    rw [isQuasiUniformNested_iff]
    let I := Finset.Icc 2 n₀
    have hI_ne : I.Nonempty := ⟨2, Finset.left_mem_Icc.mpr hn₀_ge⟩
    refine ⟨max r (I.sup' hI_ne fun n ↦ Metric.meshRatio (X n) S), fun n hn ↦ ?_⟩
    by_cases hle : n ≤ n₀
    · exact (Finset.le_sup' (fun m ↦ Metric.meshRatio (X m) S)
        (Finset.mem_Icc.mpr ⟨hn, hle⟩)).trans (le_max_right _ _)
    · exact (hmr_le n (by omega)).trans (le_max_left _ _)
  have hgeom : ∀ k : ℕ,
      Metric.separationRadius (X (n₀ + k)) ≤ (r / 2) ^ k * Metric.separationRadius (X n₀) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      have hm_ge : 2 ≤ n₀ + m := le_trans hn₀_ge (Nat.le_add_right n₀ m)
      rw [← add_assoc, pow_succ']
      calc Metric.separationRadius (X (n₀ + m + 1))
          ≤ (r / 2) * Metric.separationRadius (X (n₀ + m)) :=
            separationRadius_succ_le_of_meshRatio_le hS hX hm_ge
              (hmr_le (n₀ + m) (Nat.le_add_right n₀ m))
        _ ≤ (r / 2) * ((r / 2) ^ m * Metric.separationRadius (X n₀)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (r / 2 * (r / 2) ^ m) * Metric.separationRadius (X n₀) := by ring
  obtain ⟨c₁, _, hc₁_pos, _, hrates⟩ :=
    quasiUniformNested_asymptotic_rates μ hd hS hS_vol hX hqu
  set d := Module.finrank ℝ E
  set ρ := (nestedUniformityConstant S X).toReal
  have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hc₁_le : ∀ k : ℕ,
      c₁ ≤ (ρ * Metric.separationRadius (X n₀)) *
        ((r / 2) ^ k * ((n₀ + k : ℕ) : ℝ) ^ ((1 : ℝ) / d)) := by
    intro k
    have hnk_ge : 2 ≤ n₀ + k := le_trans hn₀_ge (Nat.le_add_right n₀ k)
    obtain ⟨h1, h2, _⟩ := hrates (n₀ + k) hnk_ge
    have hnk_pos : (0 : ℝ) < ((n₀ + k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hnk_ge)
    have hstep : c₁ * ((n₀ + k : ℕ) : ℝ) ^ (-(1 : ℝ) / d) ≤
        ρ * ((r / 2) ^ k * Metric.separationRadius (X n₀)) :=
      (h1.trans h2).trans (mul_le_mul_of_nonneg_left (hgeom k) hρ_nn)
    have hmul := mul_le_mul_of_nonneg_right hstep
      (Real.rpow_nonneg hnk_pos.le ((1 : ℝ) / d))
    have hcancel : c₁ * ((n₀ + k : ℕ) : ℝ) ^ (-(1 : ℝ) / d) *
        ((n₀ + k : ℕ) : ℝ) ^ ((1 : ℝ) / d) = c₁ := by
      rw [mul_assoc, ← Real.rpow_add hnk_pos]; ring_nf; simp
    rw [hcancel] at hmul
    exact hmul.trans_eq (by ring)
  have htend : Tendsto
      (fun k : ℕ ↦ (ρ * Metric.separationRadius (X n₀)) *
        ((r / 2) ^ k * ((n₀ + k : ℕ) : ℝ) ^ ((1 : ℝ) / d))) atTop (𝓝 0) := by
    simpa using (tendsto_half_pow_mul_rpow_zero hr_nn hr_lt n₀ hd).const_mul
      (ρ * Metric.separationRadius (X n₀))
  have hc₁_nonpos : c₁ ≤ 0 := ge_of_tendsto' htend hc₁_le
  linarith

/-- **Sharp lower bound on the nested uniformity constant (Theorem 1.1, second part)**: for any
nested sequence of designs $(X_n)_{n \ge 1}$ in a compact set $S \subseteq E$ with $\mu(S) > 0$,
$\beta((X_n)) \ge 2$. -/
theorem two_le_nestedUniformityConstant (hd : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsCompact S) (hS_vol : 0 < μ.real S) {X : ℕ → Set E}
    (hX : IsNestedDesignSeq S X) :
    (2 : ENNReal) ≤ nestedUniformityConstant S X := by
  by_contra! hlt
  have hne_top : nestedUniformityConstant S X ≠ ⊤ := (hlt.trans (by norm_num)).ne
  set b : ℝ := (nestedUniformityConstant S X).toReal
  have hb_lt : b < 2 := by
    have hlt' : ENNReal.ofReal b < ENNReal.ofReal 2 := by
      rw [ENNReal.ofReal_toReal hne_top]; simpa using hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hlt'
  have hle_b : ∀ n ≥ 2, (Metric.meshRatio (X n) S : EReal) ≤ (b : EReal) := fun n hn ↦ by
    rw [EReal.coe_le_coe_iff, ← ENNReal.ofReal_le_iff_le_toReal hne_top,
      nestedUniformityConstant_def]
    exact le_iSup₂ (f := fun (k : ℕ) (_ : 2 ≤ k) ↦
      ENNReal.ofReal (Metric.meshRatio (X k) S)) n hn
  have hlim_le : Filter.limsup (fun n ↦ (Metric.meshRatio (X n) S : EReal)) Filter.atTop ≤
      (b : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ hle_b n hn⟩)
  exact not_le.mpr (hlim_le.trans_lt (EReal.coe_lt_coe_iff.mpr hb_lt))
    (two_le_limsup_meshRatio_nested μ hd hS hS_vol hX)

/-- **Sharp asymptotic mesh-ratio lower bound for design sequences (Theorem 1.1)**: for any
injective point sequence $x : \mathbb{N} \to E$ in a compact set $S \subseteq E$ with
$\mu(S) > 0$, $\limsup_{n \to \infty} \rho(\mathbf{X}_n, S) \ge 2$. -/
theorem two_le_limsup_meshRatio (hd : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsCompact S) (hS_vol : 0 < μ.real S) {x : ℕ → E} (hx : IsDesignSeq S x) :
    (2 : EReal) ≤
      Filter.limsup (fun n ↦ (Metric.meshRatio (designPrefix x n) S : EReal)) Filter.atTop :=
  two_le_limsup_meshRatio_nested μ hd hS hS_vol hx.isNestedDesignSeq_designPrefix

/-- **Sharp lower bound on the uniformity constant of design sequences (Theorem 1.1)**: for any
injective point sequence $x : \mathbb{N} \to E$ in a compact set $S \subseteq E$ with
$\mu(S) > 0$, $\beta(x) \ge 2$. -/
theorem two_le_uniformityConstant (hd : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsCompact S) (hS_vol : 0 < μ.real S) {x : ℕ → E} (hx : IsDesignSeq S x) :
    (2 : ENNReal) ≤ uniformityConstant S x := by
  rw [← nestedUniformityConstant_designPrefix]
  exact two_le_nestedUniformityConstant μ hd hS hS_vol hx.isNestedDesignSeq_designPrefix

/-- **Exact uniformity constant of greedy packing**: on a compact set $S \subseteq E$ with
$\mu(S) > 0$, every greedy packing sequence achieves the optimal uniformity constant
$\beta(x) = 2$. -/
theorem uniformityConstant_eq_two_of_isGreedyPackingSeq (hd : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsCompact S) (hS_vol : 0 < μ.real S) {x : ℕ → E} (h : IsGreedyPackingSeq S x) :
    uniformityConstant S x = 2 := by
  have hS_inf : S.Infinite := infinite_of_measureReal_pos μ hd hS_vol
  have hx : IsDesignSeq S x := h.isDesignSeq hS.isBounded hS_inf
  exact le_antisymm (uniformityConstant_greedyPackingSeq_le_two h hS.isBounded hS_inf)
    (two_le_uniformityConstant μ hd hS hS_vol hx)

/-- **MR-optimality of greedy packing (`\label{eq:MR_optimal}`)**: on a compact set
$S \subseteq E$ with $\mu(S) > 0$, every greedy packing sequence minimizes the uniformity
constant over all design sequences in $S$. -/
theorem isMROptimal_of_isGreedyPackingSeq (hd : 1 ≤ Module.finrank ℝ E) {S : Set E}
    (hS : IsCompact S) (hS_vol : 0 < μ.real S) {x : ℕ → E} (h : IsGreedyPackingSeq S x) :
    IsMROptimal S x := by
  have hS_inf : S.Infinite := infinite_of_measureReal_pos μ hd hS_vol
  refine isMROptimal_iff.mpr ⟨h.isDesignSeq hS.isBounded hS_inf, fun y hy ↦ ?_⟩
  rw [uniformityConstant_eq_two_of_isGreedyPackingSeq μ hd hS hS_vol h]
  exact two_le_uniformityConstant μ hd hS hS_vol hy

end SharpLowerBound

/-! ### 4. Unit-interval MR-optimality witness -/

/-- On the compact unit interval $[0, 1] \subset \mathbb{R}$, greedy packing initialized at
$x_0 = \frac{1}{2}$ produces an MR-optimal design sequence with uniformity constant $2$. -/
theorem exists_isMROptimal_unitInterval :
    ∃ x : ℕ → ℝ, x 0 = 1 / 2 ∧
      IsGreedyPackingSeq (Set.Icc (0 : ℝ) 1) x ∧
      IsMROptimal (Set.Icc (0 : ℝ) 1) x ∧
      uniformityConstant (Set.Icc (0 : ℝ) 1) x = 2 := by
  have hd : 1 ≤ Module.finrank ℝ ℝ := by simp
  have hS_vol : 0 < MeasureTheory.volume.real (Set.Icc (0 : ℝ) 1) := by simp
  obtain ⟨x, hx0, hx, _, _, _⟩ := exists_greedyPackingSeq_unitInterval
  exact ⟨x, hx0, hx,
    isMROptimal_of_isGreedyPackingSeq MeasureTheory.volume hd isCompact_Icc hS_vol hx,
    uniformityConstant_eq_two_of_isGreedyPackingSeq MeasureTheory.volume hd isCompact_Icc hS_vol hx⟩

end Papers.arxiv_2112_10401
