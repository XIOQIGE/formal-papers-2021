module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amra Rekić-Vuković, Nermin Okičić,
   "Another look at the continuity of moduli of noncompact convexity", arXiv:2111.12407v1,
   https://arxiv.org/abs/2111.12407. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12407.MinimalModulus
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Continuity of Moduli of Noncompact Convexity

This module formalizes Section 3 of Amra Rekić-Vuković and Nermin Okičić, *"Another look at the
continuity of moduli of noncompact convexity"* (`arXiv:2111.12407v1`), studying right-continuity,
left-continuity, and full continuity on `[0, φ(closedBall 0 1))` of the minimal-set modulus
`Δ'_{E,φ}` (`minimalNoncompactConvexityModulus`) and the Goebel–Sękowski modulus `Δ_{E,φ}`
(`NormedSpace.noncompactConvexityModulus`):

* **Right-continuity** (Theorem 3.2 / `Tneprekidnaodozgo`, Equation (3.2), lines 273–292):
  For any minimalizable measure of noncompactness `φ` on a real normed space `E`, both `Δ'_{E,φ}`
  and `Δ_{E,φ}` are right-continuous on `[0, φ(closedBall 0 1))`.
* **Repaired full continuity** (repairing Theorem 3.1 / `Tneprekidnaodozdo` and Corollary 3.3 /
  `posljedicaneprekidnost`, lines 254–271, 294–300): Under the convex-combination ball-addition
  estimate `(1 - t) * φ A + t * φ(closedBall 0 1) ≤ φ((1 - t) • A + t • closedBall 0 1)` (in
  particular, for the Hausdorff measure of noncompactness `χ` on infinite-dimensional real normed
  spaces), `Δ_{E,φ}` and (when `φ` is minimalizable or strictly minimalizable, or for `χ` on
  separable spaces) `Δ'_{E,φ}` are continuous on `[0, φ(closedBall 0 1))`.
* **Refutation of unrestricted left-continuity**: On the separable infinite-dimensional real
  Hilbert space `H = ℓ²(ℕ, ℝ)`, composing `χ` with a continuous piecewise-linear plateau function
  `plateauStep` produces a strictly minimalizable union-max measure of noncompactness `plateauMNC`
  with `plateauMNC (closedBall 0 1) = 1` for which both `Δ'_{H, plateauMNC}` and
  `Δ_{H, plateauMNC}` fail left-continuity at `ε₀ = 1 / 2`.

## Main declarations

* `Papers.arxiv_2111_12407.minimalModulus_continuousWithinAt_Ici`,
  `Papers.arxiv_2111_12407.modulus_continuousWithinAt_Ici`: right-continuity on
  `[0, φ(closedBall 0 1))`.
* `Papers.arxiv_2111_12407.modulus_continuousOn_of_convexComb_ball`,
  `Papers.arxiv_2111_12407.minimalModulus_continuousOn_of_convexComb_ball`,
  `Papers.arxiv_2111_12407.modulus_continuousOn_of_isStrictlyMinimalizable_of_convexComb_ball`,
  `Papers.arxiv_2111_12407.hausdorffModulus_continuousOn`,
  `Papers.arxiv_2111_12407.minimalHausdorffModulus_continuousOn`: repaired full continuity.
* `Papers.arxiv_2111_12407.H`, `Papers.arxiv_2111_12407.plateauStep`,
  `Papers.arxiv_2111_12407.plateauMNC`,
  `Papers.arxiv_2111_12407.instIsUnionMaxMNCPlateauMNC`,
  `Papers.arxiv_2111_12407.isStrictlyMinimalizable_plateauMNC`,
  `Papers.arxiv_2111_12407.isMinimalizable_plateauMNC`,
  `Papers.arxiv_2111_12407.plateauMNC_closedBall_eq_one`,
  `Papers.arxiv_2111_12407.minimalModulus_plateauMNC_le_of_lt_half`,
  `Papers.arxiv_2111_12407.le_modulus_plateauMNC_at_half`,
  `Papers.arxiv_2111_12407.not_continuousWithinAt_minimalModulus_plateauMNC`,
  `Papers.arxiv_2111_12407.not_continuousOn_minimalModulus_plateauMNC`,
  `Papers.arxiv_2111_12407.not_continuousWithinAt_modulus_plateauMNC`,
  `Papers.arxiv_2111_12407.not_continuousOn_modulus_plateauMNC`: explicit counterexamples
  refuting unrestricted left-continuity.

## Source correspondence

* Section 3 of `arXiv:2111.12407v1`: Theorem 3.1 (`Tneprekidnaodozdo`, Equation (3.1), lines
  254–271), Theorem 3.2 (`Tneprekidnaodozgo`, Equation (3.2), lines 273–292), and Corollary 3.3
  (`posljedicaneprekidnost`, lines 294–300).

## Formalization Notes

* Left-continuity in Theorem 3.1 (`Tneprekidnaodozdo`) and full continuity in Corollary 3.3
  (`posljedicaneprekidnost`) do not hold for general minimalizable (or strictly minimalizable)
  measures of noncompactness without additional ball-addition structure, as refuted by `plateauMNC`
  on `H = ℓ²(ℕ, ℝ)`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2111_12407

open Set Metric Bornology Filter
open scoped ENNReal Pointwise Topology InnerProductSpace

section ContinuityTheorems

/-- Right-continuity of the minimal-set modulus of noncompact convexity on
`[0, φ(closedBall 0 1))` when `φ` is a minimalizable measure of noncompactness. -/
theorem minimalModulus_continuousWithinAt_Ici
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}
    [Metric.IsTopologicalMNC φ] (hmin : Metric.IsMinimalizable φ)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ico 0 (φ (Metric.closedBall (0 : E) 1))) :
    ContinuousWithinAt (minimalNoncompactConvexityModulus E φ) (Set.Ici ε₀) ε₀ := by
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  have hball_bdd : IsBounded (Metric.closedBall (0 : E) 1) := Metric.isBounded_closedBall
  have hball_inf : (Metric.closedBall (0 : E) 1).Infinite := by
    intro hfin
    have h0 : φ (Metric.closedBall (0 : E) 1) = 0 :=
      (Metric.IsTopologicalMNC.eq_zero_iff (φ := φ) _ hball_bdd).mpr
        hfin.isCompact.closure
    linarith [hε₀.1, hε₀.2]
  obtain ⟨A₀, hA₀_sub, hA₀_min, hA₀_φ⟩ := hmin (Metric.closedBall (0 : E) 1) hball_inf hball_bdd
    ((φ (Metric.closedBall (0 : E) 1) - ε₀) / 2) (half_pos (sub_pos.mpr hε₀.2))
  have hA₀_gt : ε₀ < φ A₀ := by linarith [hε₀.2]
  have hex_witness : ∃ A ⊆ Metric.closedBall (0 : E) 1, Metric.IsMinimalFor φ A ∧ ε₀ < φ A ∧
      1 - Metric.infDist 0 (convexHull ℝ A) <
        minimalNoncompactConvexityModulus E φ ε₀ + η := by
    have hlt : sInf (insert 1 {d : ℝ | ∃ A ⊆ Metric.closedBall (0 : E) 1,
        Metric.IsMinimalFor φ A ∧ ε₀ < φ A ∧ d = 1 - Metric.infDist 0 (convexHull ℝ A)}) <
        minimalNoncompactConvexityModulus E φ ε₀ + η := by
      rw [← minimalNoncompactConvexityModulus_def]
      exact lt_add_of_pos_right _ hη
    obtain ⟨d, hd_mem, hd_lt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
    rcases hd_mem with rfl | ⟨A, hA_sub, hA_min, hA_gt, rfl⟩
    · refine ⟨A₀, hA₀_sub, hA₀_min, hA₀_gt, ?_⟩
      have h0 : 0 ≤ Metric.infDist 0 (convexHull ℝ A₀) := Metric.infDist_nonneg
      linarith
    · exact ⟨A, hA_sub, hA_min, hA_gt, hd_lt⟩
  obtain ⟨A, hA_sub, hA_min, hA_gt, hA_est⟩ := hex_witness
  refine ⟨φ A - ε₀, sub_pos.mpr hA_gt, fun ε hε_ge hdist ↦ ?_⟩
  have hge : ε₀ ≤ ε := hε_ge
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)] at hdist
  have hε_lt_φA : ε < φ A := by linarith
  have hlo : minimalNoncompactConvexityModulus E φ ε₀ ≤
      minimalNoncompactConvexityModulus E φ ε :=
    monotone_minimalNoncompactConvexityModulus E φ hge
  have hup : minimalNoncompactConvexityModulus E φ ε <
      minimalNoncompactConvexityModulus E φ ε₀ + η :=
    (minimalNoncompactConvexityModulus_le hA_sub hA_min hε_lt_φA).trans_lt hA_est
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Right-continuity of the Goebel–Sękowski modulus of noncompact convexity on
`[0, φ(closedBall 0 1))` when `φ` is a minimalizable measure of noncompactness. -/
theorem modulus_continuousWithinAt_Ici
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}
    [Metric.IsTopologicalMNC φ] (hmin : Metric.IsMinimalizable φ)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ico 0 (φ (Metric.closedBall (0 : E) 1))) :
    ContinuousWithinAt (NormedSpace.noncompactConvexityModulus E φ) (Set.Ici ε₀) ε₀ := by
  refine (minimalModulus_continuousWithinAt_Ici E hmin hε₀).congr ?_
    (modulus_eq_minimalModulus_of_isMinimalizable E hmin hε₀.1)
  intro ε hε
  exact modulus_eq_minimalModulus_of_isMinimalizable E hmin (hε₀.1.trans hε)

/-- Full continuity of the Goebel–Sękowski modulus of noncompact convexity on
`[0, φ(closedBall 0 1))` when `φ` satisfies the convex-combination ball-addition estimate. -/
theorem modulus_continuousOn_of_convexComb_ball (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}
    [Metric.IsTopologicalMNC φ]
    (hcomb : ∀ A ⊆ Metric.closedBall (0 : E) 1, A.Nonempty → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * φ A + t * φ (Metric.closedBall (0 : E) 1) ≤
        φ ((1 - t) • A + t • Metric.closedBall (0 : E) 1)) :
    ContinuousOn (NormedSpace.noncompactConvexityModulus E φ)
      (Set.Ico 0 (φ (Metric.closedBall (0 : E) 1))) :=
  NormedSpace.noncompactConvexityModulus_continuousOn_of_convexComb_ball E hcomb

/-- Full continuity of the minimal-set modulus of noncompact convexity on
`[0, φ(closedBall 0 1))` when `φ` is minimalizable and satisfies the convex-combination
ball-addition estimate. -/
theorem minimalModulus_continuousOn_of_convexComb_ball (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}
    [Metric.IsTopologicalMNC φ] (hmin : Metric.IsMinimalizable φ)
    (hcomb : ∀ A ⊆ Metric.closedBall (0 : E) 1, A.Nonempty → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * φ A + t * φ (Metric.closedBall (0 : E) 1) ≤
        φ ((1 - t) • A + t • Metric.closedBall (0 : E) 1)) :
    ContinuousOn (minimalNoncompactConvexityModulus E φ)
      (Set.Ico 0 (φ (Metric.closedBall (0 : E) 1))) :=
  (modulus_continuousOn_of_convexComb_ball E hcomb).congr fun _ hε ↦
    (modulus_eq_minimalModulus_of_isMinimalizable E hmin hε.1).symm

/-- Full continuity of both `Δ_{E,φ}` and `Δ'_{E,φ}` on `[0, φ(closedBall 0 1))` when `φ` is
strictly minimalizable and satisfies the convex-combination ball-addition estimate. -/
theorem modulus_continuousOn_of_isStrictlyMinimalizable_of_convexComb_ball (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Set E → ℝ}
    [Metric.IsTopologicalMNC φ] (hmin : Metric.IsStrictlyMinimalizable φ)
    (hcomb : ∀ A ⊆ Metric.closedBall (0 : E) 1, A.Nonempty → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * φ A + t * φ (Metric.closedBall (0 : E) 1) ≤
        φ ((1 - t) • A + t • Metric.closedBall (0 : E) 1)) :
    ContinuousOn (NormedSpace.noncompactConvexityModulus E φ)
        (Set.Ico 0 (φ (Metric.closedBall (0 : E) 1))) ∧
      ContinuousOn (minimalNoncompactConvexityModulus E φ)
        (Set.Ico 0 (φ (Metric.closedBall (0 : E) 1))) :=
  ⟨modulus_continuousOn_of_convexComb_ball E hcomb,
    minimalModulus_continuousOn_of_convexComb_ball E hmin.toIsMinimalizable hcomb⟩

/-- Full continuity of the Goebel–Sękowski modulus for the Hausdorff measure of noncompactness on
`[0, 1)` in an infinite-dimensional real normed space. -/
theorem hausdorffModulus_continuousOn (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) :
    ContinuousOn (NormedSpace.noncompactConvexityModulus E Metric.hausdorffNoncompactness)
      (Set.Ico 0 1) :=
  NormedSpace.noncompactConvexityModulus_hausdorff_continuousOn E hinf

/-- Full continuity of the minimal-set modulus for the Hausdorff measure of noncompactness on
`[0, 1)` in a separable infinite-dimensional real normed space. -/
theorem minimalHausdorffModulus_continuousOn (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) :
    ContinuousOn (minimalNoncompactConvexityModulus E Metric.hausdorffNoncompactness)
      (Set.Ico 0 1) :=
  (hausdorffModulus_continuousOn E hinf).congr fun _ hε ↦
    (hausdorffModulus_eq_minimalModulus_of_separableSpace E hε.1).symm

end ContinuityTheorems

section Counterexamples

/-- The separable infinite-dimensional real Hilbert space `ℓ²(ℕ, ℝ)` used in the counterexamples to
left-continuity. -/
abbrev H : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Continuous piecewise-linear plateau function mapping `(-∞, 0]` to `0`, `[0, 1 / 4]` linearly
onto `[0, 1 / 2]`, `[1 / 4, 3 / 4]` constantly to `1 / 2`, and `[3 / 4, ∞)` linearly via
`2 * t - 1`. -/
noncomputable def plateauStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 / 4 then 2 * t else if t ≤ 3 / 4 then 1 / 2 else 2 * t - 1

/-- Definitional unfolding of `plateauStep`. -/
lemma plateauStep_def (t : ℝ) :
    plateauStep t =
      if t ≤ 0 then 0 else if t ≤ 1 / 4 then 2 * t else if t ≤ 3 / 4 then 1 / 2 else 2 * t - 1 :=
  rfl

/-- Measure of noncompactness on `H` obtained by composing `plateauStep` with the Hausdorff
measure of noncompactness. -/
noncomputable def plateauMNC (B : Set H) : ℝ :=
  plateauStep (Metric.hausdorffNoncompactness B)

/-- Definitional unfolding of `plateauMNC`. -/
lemma plateauMNC_def (B : Set H) :
    plateauMNC B = plateauStep (Metric.hausdorffNoncompactness B) :=
  rfl

private lemma plateauStep_nonneg (t : ℝ) : 0 ≤ plateauStep t := by
  simp only [plateauStep]
  split_ifs <;> linarith

private lemma plateauStep_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) : plateauStep t = 0 ↔ t = 0 := by
  simp only [plateauStep]
  split_ifs <;> constructor <;> intro h <;> linarith

private lemma plateauStep_mono : Monotone plateauStep := by
  intro a b hab
  simp only [plateauStep]
  split_ifs <;> linarith

private lemma plateauStep_one : plateauStep 1 = 1 := by
  simp only [plateauStep]
  norm_num

private lemma plateauStep_quarter : plateauStep (1 / 4) = 1 / 2 := by
  simp only [plateauStep]
  norm_num

private lemma gt_three_quarters_of_half_lt_plateauStep {t : ℝ} (ht : 1 / 2 < plateauStep t) :
    3 / 4 < t := by
  by_contra! hle
  have h1 : plateauStep t ≤ plateauStep (3 / 4) := plateauStep_mono hle
  have h2 : plateauStep (3 / 4) = 1 / 2 := by
    simp only [plateauStep]
    norm_num
  linarith

/-- `plateauMNC` is a union-max measure of noncompactness on `H`. -/
instance instIsUnionMaxMNCPlateauMNC : Metric.IsUnionMaxMNC plateauMNC where
  nonneg B _ := plateauStep_nonneg _
  eq_zero_iff B hB := by
    rw [plateauMNC_def, plateauStep_eq_zero_iff (Metric.hausdorffNoncompactness_nonneg B),
      Metric.hausdorffNoncompactness_eq_zero_iff_isCompact_closure hB]
  closure_eq B hB := by
    rw [plateauMNC_def, plateauMNC_def, Metric.hausdorffNoncompactness_closure hB]
  union_le B₁ B₂ h₁ h₂ := by
    rw [plateauMNC_def, plateauMNC_def, plateauMNC_def,
      Metric.hausdorffNoncompactness_union h₁ h₂, plateauStep_mono.map_max]
  union_eq B₁ B₂ h₁ h₂ := by
    rw [plateauMNC_def, plateauMNC_def, plateauMNC_def,
      Metric.hausdorffNoncompactness_union h₁ h₂, plateauStep_mono.map_max]

private lemma norm_sum_single_le (s : Finset ℕ) (g : ℕ → ℝ) :
    ‖∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (g i)‖ ≤ ∑ i ∈ s, |g i| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [lp.norm_single (by norm_num), Real.norm_eq_abs]

private noncomputable def denseRatSeq : (n : ℕ) × (Fin n → ℚ) → H :=
  fun ⟨n, q⟩ ↦ ∑ i ∈ Finset.range n,
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (if h : i < n then (q ⟨i, h⟩ : ℝ) else 0)

private lemma denseRange_denseRatSeq : DenseRange denseRatSeq := by
  refine Metric.denseRange_iff.mpr fun f ε hε ↦ ?_
  have hsum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, lp.single 2 i (f i)) atTop (𝓝 f) :=
    (lp.hasSum_single ENNReal.ofNat_ne_top f).tendsto_sum_nat
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hsum) (ε / 2) (half_pos hε)).exists
  have hq : ∀ i : Fin n, ∃ q : ℚ, dist (f i) (q : ℝ) < ε / (2 * ((n : ℝ) + 1)) := fun i ↦
    Metric.denseRange_iff.mp Rat.denseRange_cast (f i) _ (by positivity)
  choose q hq_dist using hq
  refine ⟨⟨n, q⟩, ?_⟩
  let g : ℕ → ℝ := fun i ↦ f i - if h : i < n then (q ⟨i, h⟩ : ℝ) else 0
  have hdiff : (∑ i ∈ Finset.range n, lp.single 2 i (f i)) - denseRatSeq ⟨n, q⟩ =
      ∑ i ∈ Finset.range n, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (g i) := by
    rw [denseRatSeq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (lp.single_sub (E := fun _ : ℕ ↦ ℝ) 2 i (f i) _).symm
  have h2 : dist (∑ i ∈ Finset.range n, lp.single 2 i (f i)) (denseRatSeq ⟨n, q⟩) < ε / 2 := by
    rw [dist_eq_norm, hdiff]
    calc ‖∑ i ∈ Finset.range n, lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (g i)‖
        ≤ ∑ i ∈ Finset.range n, |g i| := norm_sum_single_le (Finset.range n) g
      _ ≤ ∑ _i ∈ Finset.range n, (ε / (2 * ((n : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hin : i < n := Finset.mem_range.mp hi
          dsimp only [g]
          rw [dite_eq_left hin, ← Real.dist_eq]
          exact (hq_dist ⟨i, hin⟩).le
      _ = (n : ℝ) * (ε / (2 * ((n : ℝ) + 1))) := by simp
      _ < ε / 2 := by
          have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have hn_lt : (n : ℝ) < (n : ℝ) + 1 := lt_add_one _
          calc (n : ℝ) * (ε / (2 * ((n : ℝ) + 1)))
              = (ε / 2) * ((n : ℝ) / ((n : ℝ) + 1)) := by field_simp
            _ < (ε / 2) * 1 := by
                gcongr
                exact (div_lt_one (by positivity)).mpr hn_lt
            _ = ε / 2 := mul_one _
  rw [dist_comm] at hn
  exact (dist_triangle f _ _).trans_lt (by linarith)

private lemma separableSpace_H : TopologicalSpace.SeparableSpace H :=
  ⟨⟨Set.range denseRatSeq, Set.countable_range denseRatSeq, denseRange_denseRatSeq⟩⟩

/-- `plateauMNC` is strictly minimalizable on `H`. -/
theorem isStrictlyMinimalizable_plateauMNC : Metric.IsStrictlyMinimalizable plateauMNC := by
  intro A hA_inf hA_bdd
  obtain ⟨B, hBA, ⟨hB_inf, hB_bdd, hB_min⟩, hB_eq⟩ :=
    @Metric.isStrictlyMinimalizable_hausdorffNoncompactness H _ separableSpace_H A hA_inf hA_bdd
  refine ⟨B, hBA, ⟨hB_inf, hB_bdd, fun C hCB hC_inf ↦ ?_⟩, ?_⟩
  · rw [plateauMNC_def, plateauMNC_def, hB_min C hCB hC_inf]
  · rw [plateauMNC_def, plateauMNC_def, hB_eq]

/-- `plateauMNC` is minimalizable on `H`. -/
theorem isMinimalizable_plateauMNC : Metric.IsMinimalizable plateauMNC :=
  isStrictlyMinimalizable_plateauMNC.toIsMinimalizable

private noncomputable def stdBasis (n : ℕ) : H :=
  lp.single 2 n (1 : ℝ)

private lemma norm_stdBasis (n : ℕ) : ‖stdBasis n‖ = 1 := by
  simp [stdBasis, lp.norm_single]

private lemma inner_stdBasis (m n : ℕ) :
    ⟪stdBasis m, stdBasis n⟫_ℝ = if m = n then 1 else 0 := by
  rw [stdBasis, stdBasis, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma orthonormal_stdBasis : Orthonormal ℝ stdBasis :=
  orthonormal_iff_ite.mpr fun m n ↦ by
    rw [inner_stdBasis]

private lemma not_finiteDimensional_H : ¬ FiniteDimensional ℝ H := by
  intro hfd
  let n := Module.finrank ℝ H
  have hli : LinearIndependent ℝ (fun i : Fin (n + 1) ↦ stdBasis i) :=
    orthonormal_stdBasis.linearIndependent.comp Fin.val Fin.val_injective
  have hcard := hli.fintype_card_le_finrank
  simp [n] at hcard

/-- The closed unit ball in `H` has `plateauMNC` equal to `1`. -/
theorem plateauMNC_closedBall_eq_one :
    plateauMNC (Metric.closedBall (0 : H) 1) = 1 := by
  rw [plateauMNC_def, Metric.hausdorffNoncompactness_closedBall_eq_one_of_not_finiteDimensional
    (𝕜 := ℝ) not_finiteDimensional_H (0 : H), plateauStep_one]

private noncomputable def witnessVec (n : ℕ) : H :=
  Real.sqrt (15 / 16) • stdBasis 0 + (1 / 4 : ℝ) • stdBasis (n + 1)

private noncomputable def witnessSet : Set H :=
  Set.range witnessVec

private lemma witnessVec_apply (n k : ℕ) :
    witnessVec n k =
      Real.sqrt (15 / 16) * (if k = 0 then 1 else 0) +
        (1 / 4 : ℝ) * (if k = n + 1 then 1 else 0) := by
  change Real.sqrt (15 / 16) * Pi.single (M := fun _ : ℕ ↦ ℝ) 0 (1 : ℝ) k +
    (1 / 4 : ℝ) * Pi.single (M := fun _ : ℕ ↦ ℝ) (n + 1) (1 : ℝ) k = _
  simp [Pi.single_apply]

private lemma witnessVec_apply_zero (n : ℕ) :
    witnessVec n 0 = Real.sqrt (15 / 16) := by
  rw [witnessVec_apply]
  simp

private lemma witnessVec_apply_succ (n : ℕ) :
    witnessVec n (n + 1) = 1 / 4 := by
  rw [witnessVec_apply]
  simp

private lemma witnessVec_injective : Function.Injective witnessVec := by
  intro m n hmn
  by_contra hne
  have hval : witnessVec m (m + 1) = witnessVec n (m + 1) :=
    congrArg (fun f : H ↦ f (m + 1)) hmn
  have hm : witnessVec m (m + 1) = 1 / 4 := witnessVec_apply_succ m
  have hn : witnessVec n (m + 1) = 0 := by
    have h1 : (m + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero m
    have h2 : (m + 1 : ℕ) ≠ n + 1 := fun h ↦ hne (Nat.succ.inj h)
    rw [witnessVec_apply, ite_eq_right h1, ite_eq_right h2]
    ring
  linarith

private lemma witnessSet_infinite : witnessSet.Infinite :=
  Set.infinite_range_of_injective witnessVec_injective

private lemma norm_witnessVec (n : ℕ) : ‖witnessVec n‖ = 1 := by
  have horth : ⟪Real.sqrt (15 / 16) • stdBasis 0, (1 / 4 : ℝ) • stdBasis (n + 1)⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_stdBasis]
    simp
  have hsq : ‖witnessVec n‖ ^ 2 = 1 ^ 2 := by
    rw [witnessVec, norm_add_sq_real, horth, mul_zero, add_zero,
      norm_smul, norm_smul, norm_stdBasis, norm_stdBasis, mul_one, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg (witnessVec n)]

private lemma witnessSet_subset_closedBall :
    witnessSet ⊆ Metric.closedBall (0 : H) 1 := by
  rintro _ ⟨n, rfl⟩
  simp [norm_witnessVec n]

private lemma hausdorffNoncompactness_eq_quarter_of_subset_witnessSet
    {B : Set H} (hB : B ⊆ witnessSet) (hB_inf : B.Infinite) :
    Metric.hausdorffNoncompactness B = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · set c : H := Real.sqrt (15 / 16) • stdBasis 0
    have hB_ball : B ⊆ Metric.closedBall c (1 / 4) := by
      intro x hx
      obtain ⟨n, rfl⟩ := hB hx
      rw [mem_closedBall, dist_eq_norm]
      have hdiff : witnessVec n - c = (1 / 4 : ℝ) • stdBasis (n + 1) := by
        dsimp [witnessVec, c]
        abel
      rw [hdiff, norm_smul, norm_stdBasis, mul_one, Real.norm_of_nonneg (by norm_num)]
    exact (Metric.hausdorffNoncompactness_mono hB_ball isBounded_closedBall).trans
      (Metric.hausdorffNoncompactness_closedBall_le c (by norm_num))
  · have hBbdd : IsBounded B := isBounded_closedBall.subset (hB.trans witnessSet_subset_closedBall)
    refine le_csInf (Metric.nonempty_setOf_hasFiniteEpsNet hBbdd) ?_
    rintro r ⟨_, T, hT_fin, hT_net⟩
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have ht_coord : ∀ t : H, ∃ N : ℕ, ∀ i ≥ N, |t i| < δ := by
      intro t
      have hsum : Summable (fun i : ℕ ↦ ‖t i‖ ^ (2 : ℝ≥0∞).toReal) :=
        (lp.memℓp t).summable (by norm_num)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        ((Metric.tendsto_nhds.mp hsum.tendsto_atTop_zero) (δ ^ 2) (sq_pos_of_pos hδ))
      refine ⟨N, fun i hi ↦ ?_⟩
      have h1 := hN i hi
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [Real.dist_eq, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), h2, Real.rpow_two] at h1
      exact lt_of_pow_lt_pow_left₀ 2 hδ.le h1
    choose N_of hN_of using ht_coord
    let N₀ : ℕ := hT_fin.toFinset.sup N_of
    have hI_inf : {n : ℕ | witnessVec n ∈ B}.Infinite := by
      by_contra hfin
      rw [Set.not_infinite] at hfin
      refine hB_inf ((hfin.image witnessVec).subset fun x hx ↦ ?_)
      obtain ⟨n, rfl⟩ := hB hx
      exact ⟨n, hx, rfl⟩
    obtain ⟨n, hnB, hn_gt⟩ := hI_inf.exists_gt N₀
    obtain ⟨t, htT, hnt⟩ := hT_net (witnessVec n) hnB
    have hcoord_le : |(witnessVec n - t) (n + 1)| ≤ ‖witnessVec n - t‖ := by
      simpa [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num) (witnessVec n - t) (n + 1)
    have hsub : (witnessVec n - t) (n + 1) = 1 / 4 - t (n + 1) := by
      rw [lp.coeFn_sub, Pi.sub_apply, witnessVec_apply_succ]
    rw [hsub] at hcoord_le
    have ht_lt : |t (n + 1)| < δ :=
      hN_of t (n + 1) ((Finset.le_sup (hT_fin.mem_toFinset.mpr htT)).trans (by omega))
    have hdist_eq : ‖witnessVec n - t‖ = dist (witnessVec n) t := (dist_eq_norm _ _).symm
    linarith [le_abs_self (t (n + 1)), le_abs_self (1 / 4 - t (n + 1))]

private lemma isMinimalFor_plateauMNC_witnessSet :
    Metric.IsMinimalFor plateauMNC witnessSet := by
  refine ⟨witnessSet_infinite, isBounded_closedBall.subset witnessSet_subset_closedBall,
    fun B hB hB_inf ↦ ?_⟩
  rw [plateauMNC_def, plateauMNC_def,
    hausdorffNoncompactness_eq_quarter_of_subset_witnessSet hB hB_inf,
    hausdorffNoncompactness_eq_quarter_of_subset_witnessSet Subset.rfl witnessSet_infinite]

private lemma plateauMNC_witnessSet : plateauMNC witnessSet = 1 / 2 := by
  rw [plateauMNC_def,
    hausdorffNoncompactness_eq_quarter_of_subset_witnessSet Subset.rfl witnessSet_infinite,
    plateauStep_quarter]

private lemma sqrt_fifteen_sixteenths_le_infDist_witnessSet :
    Real.sqrt (15 / 16) ≤ Metric.infDist 0 (convexHull ℝ witnessSet) := by
  let C : Set H := {z : H | z 0 = Real.sqrt (15 / 16)}
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b _ _ hab
    change a * x 0 + b * y 0 = Real.sqrt (15 / 16)
    rw [hx, hy]
    calc a * Real.sqrt (15 / 16) + b * Real.sqrt (15 / 16)
        = (a + b) * Real.sqrt (15 / 16) := by ring
      _ = Real.sqrt (15 / 16) := by rw [hab, one_mul]
  have hsub_C : convexHull ℝ witnessSet ⊆ C := by
    refine convexHull_min ?_ hC_conv
    rintro _ ⟨n, rfl⟩
    exact witnessVec_apply_zero n
  have hne : (convexHull ℝ witnessSet).Nonempty :=
    ⟨witnessVec 0, subset_convexHull ℝ witnessSet ⟨0, rfl⟩⟩
  refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
  have hz0 : z 0 = Real.sqrt (15 / 16) := hsub_C hz
  have hle : |z 0| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) z 0
  rw [hz0, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  simpa [dist_zero_left] using hle

/-- For every `ε < 1 / 2`, the minimal-set modulus of `plateauMNC` on `H` is at most
`1 - Real.sqrt (15 / 16)`. -/
theorem minimalModulus_plateauMNC_le_of_lt_half {ε : ℝ} (hε : ε < 1 / 2) :
    minimalNoncompactConvexityModulus H plateauMNC ε ≤
      1 - Real.sqrt (15 / 16) := by
  have hle := minimalNoncompactConvexityModulus_le (E := H) (φ := plateauMNC)
    witnessSet_subset_closedBall isMinimalFor_plateauMNC_witnessSet
    (plateauMNC_witnessSet ▸ hε)
  linarith [sqrt_fifteen_sixteenths_le_infDist_witnessSet]

/-- At `ε = 1 / 2`, the Goebel–Sękowski modulus of `plateauMNC` on `H` is bounded below by
`1 - Real.sqrt (7 / 16)`. -/
theorem le_modulus_plateauMNC_at_half :
    1 - Real.sqrt (7 / 16) ≤ NormedSpace.noncompactConvexityModulus H plateauMNC (1 / 2) := by
  refine NormedSpace.le_noncompactConvexityModulus_iff.mpr
    ⟨sub_le_self 1 (Real.sqrt_nonneg _), fun A hA hφA ↦ ?_⟩
  rw [plateauMNC_def] at hφA
  have hχA : 3 / 4 < Metric.hausdorffNoncompactness A :=
    gt_three_quarters_of_half_lt_plateauStep hφA
  have hAne : A.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.hausdorffNoncompactness_empty] at hχA
    linarith
  let K : Set H := closure (convexHull ℝ A)
  have hK_ne : K.Nonempty := hAne.convexHull.closure
  have hK_comp : IsComplete K := isClosed_closure.isComplete
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ A).closure
  obtain ⟨v, hv_mem, hv_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv (0 : H)
  have hv_proj : ∀ w ∈ K, ‖v‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by
    intro w hw
    have hle := (norm_eq_iInf_iff_real_inner_le_zero hK_conv hv_mem).mp hv_min w hw
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hle
    linarith
  have hK_ball : K ⊆ Metric.closedBall (0 : H) 1 :=
    closure_minimal (convexHull_min hA (convex_closedBall (0 : H) 1)) Metric.isClosed_closedBall
  have hv_norm : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (hK_ball hv_mem)
  have h1v_nonneg : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  set r : ℝ := Real.sqrt (1 - ‖v‖ ^ 2)
  have hA_ball : A ⊆ Metric.closedBall v r := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hA hw)
    have hw_inner : ‖v‖ ^ 2 ≤ ⟪w, v⟫_ℝ := by
      rw [real_inner_comm]
      exact hv_proj w (subset_closure (subset_convexHull ℝ A hw))
    have hsq : ‖w - v‖ ^ 2 ≤ 1 - ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real]
      nlinarith [norm_nonneg w]
    rw [mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le hsq
  have hχ_le : Metric.hausdorffNoncompactness A ≤ r :=
    (Metric.hausdorffNoncompactness_mono hA_ball isBounded_closedBall).trans
      (Metric.hausdorffNoncompactness_closedBall_le v (Real.sqrt_nonneg _))
  have hr_gt : 3 / 4 < r := hχA.trans_le hχ_le
  have hr_sq : (3 / 4 : ℝ) ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr_gt (by norm_num) two_ne_zero
  rw [Real.sq_sqrt h1v_nonneg] at hr_sq
  have hv_le_sqrt : ‖v‖ ≤ Real.sqrt (7 / 16) := Real.le_sqrt_of_sq_le (by linarith)
  have hinf_le : Metric.infDist 0 (convexHull ℝ A) ≤ ‖v‖ := by
    rw [← Metric.infDist_closure]
    simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hv_mem
  linarith

private lemma not_continuousWithinAt_Iic_half_of_jump {f : ℝ → ℝ}
    (hleft : ∀ ε < 1 / 2, f ε ≤ 1 - Real.sqrt (15 / 16))
    (hat : 1 - Real.sqrt (7 / 16) ≤ f (1 / 2)) :
    ¬ ContinuousWithinAt f (Set.Iic (1 / 2)) (1 / 2) := by
  rw [Metric.continuousWithinAt_iff]
  intro hcont
  have hsqrt_lt : Real.sqrt (7 / 16) < Real.sqrt (15 / 16) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set η : ℝ := (Real.sqrt (15 / 16) - Real.sqrt (7 / 16)) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hsqrt_lt)
  obtain ⟨δ, hδ, hball⟩ := hcont η hη
  set ε : ℝ := 1 / 2 - min (δ / 2) (1 / 4)
  have hmin_pos : 0 < min (δ / 2) (1 / 4) := lt_min (half_pos hδ) (by norm_num)
  have hε_lt : ε < 1 / 2 := sub_lt_self _ hmin_pos
  have hdist : dist ε (1 / 2) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hε_lt), neg_sub]
    have hle : min (δ / 2) (1 / 4) ≤ δ / 2 := min_le_left _ _
    dsimp only [ε]
    linarith
  have hfx := hball hε_lt.le hdist
  have h1 := hleft ε hε_lt
  rw [Real.dist_eq, abs_sub_comm] at hfx
  dsimp only [η] at hfx
  linarith [le_abs_self (f (1 / 2) - f ε)]

private lemma not_continuousOn_Ico_one_of_not_continuousWithinAt_Iic_half {f : ℝ → ℝ}
    (hnot : ¬ ContinuousWithinAt f (Set.Iic (1 / 2)) (1 / 2)) :
    ¬ ContinuousOn f (Set.Ico 0 1) := by
  intro hcont
  have hwithin : ContinuousWithinAt f (Set.Ioo 0 1) (1 / 2) :=
    (hcont (1 / 2) ⟨by norm_num, by norm_num⟩).mono Set.Ioo_subset_Ico_self
  have hat : ContinuousAt f (1 / 2) := by
    rwa [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)] at hwithin
  exact hnot hat.continuousWithinAt

/-- The minimal-set modulus of `plateauMNC` on `H` fails left-continuity at `1 / 2`. -/
theorem not_continuousWithinAt_minimalModulus_plateauMNC :
    ¬ ContinuousWithinAt (minimalNoncompactConvexityModulus H plateauMNC)
      (Set.Iic (1 / 2)) (1 / 2) :=
  not_continuousWithinAt_Iic_half_of_jump
    (fun _ hε ↦ minimalModulus_plateauMNC_le_of_lt_half hε)
    ((modulus_le_minimalModulus H plateauMNC (1 / 2)).trans' le_modulus_plateauMNC_at_half)

/-- The minimal-set modulus of `plateauMNC` on `H` is not continuous on
`[0, plateauMNC (closedBall 0 1))`. -/
theorem not_continuousOn_minimalModulus_plateauMNC :
    ¬ ContinuousOn (minimalNoncompactConvexityModulus H plateauMNC)
      (Set.Ico 0 (plateauMNC (Metric.closedBall (0 : H) 1))) := by
  rw [plateauMNC_closedBall_eq_one]
  exact not_continuousOn_Ico_one_of_not_continuousWithinAt_Iic_half
    not_continuousWithinAt_minimalModulus_plateauMNC

/-- The Goebel–Sękowski modulus of `plateauMNC` on `H` fails left-continuity at `1 / 2`. -/
theorem not_continuousWithinAt_modulus_plateauMNC :
    ¬ ContinuousWithinAt (NormedSpace.noncompactConvexityModulus H plateauMNC)
      (Set.Iic (1 / 2)) (1 / 2) :=
  not_continuousWithinAt_Iic_half_of_jump
    (fun ε hε ↦ (modulus_le_minimalModulus H plateauMNC ε).trans
      (minimalModulus_plateauMNC_le_of_lt_half hε))
    le_modulus_plateauMNC_at_half

/-- The Goebel–Sękowski modulus of `plateauMNC` on `H` is not continuous on
`[0, plateauMNC (closedBall 0 1))`. -/
theorem not_continuousOn_modulus_plateauMNC :
    ¬ ContinuousOn (NormedSpace.noncompactConvexityModulus H plateauMNC)
      (Set.Ico 0 (plateauMNC (Metric.closedBall (0 : H) 1))) := by
  rw [plateauMNC_closedBall_eq_one]
  exact not_continuousOn_Ico_one_of_not_continuousWithinAt_Iic_half
    not_continuousWithinAt_modulus_plateauMNC

end Counterexamples

end Papers.arxiv_2111_12407
