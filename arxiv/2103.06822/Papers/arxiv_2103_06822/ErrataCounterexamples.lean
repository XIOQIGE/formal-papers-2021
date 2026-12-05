module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demi Allen, Baowei Wang, "A note on
   weighted simultaneous Diophantine approximation on manifolds", arXiv:2103.06822
   (arXiv:2103.06822v1), https://arxiv.org/abs/2103.06822, DOI:
   https://doi.org/10.5802/jtnb.1263. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.WeightedJarnikDim
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2103_06822.WeightedApproximation

import PaperLib.NumberTheory.DiophantineApproximation.Metric.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Papers.arxiv_2103_06822.ManifoldPreparations

/-!
# Errata Counterexamples and Curved-Manifold Non-Vacuity Witnesses

This module establishes under standard Lean axioms concrete counterexamples to two statement
discrepancies in Demi Allen and Baowei Wang, *A note on weighted simultaneous Diophantine
approximation on manifolds* (`arXiv:2103.06822v1`, `main.tex`),
together with intended-domain curved-manifold non-vacuity witnesses:

1. **Counterexample to `\label{Conjecture W}` when $\sum_{k=1}^{d+m} \tau_k < 1$**
   (`counterexample_conjectureW_sum_lt_one`): on `curvedParabola` over $B(0, 1) \subset
   \mathbb{R}^1$ ($d = 1, m = 1$) with `subcriticalWeights = ![1 / 4, 1 / 4]`, $\sum_k \tau_k =
   1/2 < 1$ forces $\dim_{\mathrm{H}}(W_2(\tau) \cap \mathcal{M}) \le 1 < 7/5$.
2. **Counterexample to `\label{rectangles mtp}` without nonempty interior**
   (`exists_compact_pos_volume_rationalRectShrunkSet_lt_wangWuDim`): a compact subset
   $U_1 \subset [0, 1]$ of positive finite measure and empty interior yields
   $\lambda_1(W_{![1]}^1) = \lambda_1(U) > 0$ yet $W_{![1]}^1(![2]) = \emptyset$.
3. **Curved-manifold Case 2 non-vacuity witness** (`paraboloidManifold_caseTwo_witness`):
   `paraboloid3D` over $B(0, 1) \subset \mathbb{R}^2$ ($d = 2, m = 1$) with
   `allenWangRegimeWeights = ![4 / 5, 3 / 10, 1 / 4]` satisfies all repaired hypotheses of
   `\label{Conjecture W}`, lies in Case 2 ($3/10 < 3/8$), and gives $1 < 65/36 \le 2$.

## Main declarations

- `Papers.«arxiv-2103.06822».curvedParabola`, `Papers.«arxiv-2103.06822».subcriticalWeights`,
  `Papers.«arxiv-2103.06822».curvedParabola_hessian_ne_zero`,
  `Papers.«arxiv-2103.06822».counterexample_conjectureW_sum_lt_one`
- `Papers.«arxiv-2103.06822».exists_compact_pos_volume_rationalRectShrunkSet_lt_wangWuDim`,
  `Papers.«arxiv-2103.06822».exists_compact_empty_interior_rationalRectShrunkSet_lt_wangWuDim`
- `Papers.«arxiv-2103.06822».paraboloid3D`, `Papers.«arxiv-2103.06822».allenWangRegimeWeights`,
  `Papers.«arxiv-2103.06822».paraboloid3D_hessian_ne_zero`,
  `Papers.«arxiv-2103.06822».paraboloidManifold_caseTwo_witness`

## Source correspondence & errata

- `main.tex` (`arXiv:2103.06822v1`): `\label{Conjecture W}`
  (238–243), `\label{rectangles mtp}` (274–292), and `\label{K definition}` (535–553).
- Discrepancies: (1) omitting $\sum_k \tau_k \ge 1$ in `\label{Conjecture W}` allows
  `manifoldApproxDimBound d m τ > d` (`counterexample_conjectureW_sum_lt_one`); (2) omitting
  nonempty interior in `\label{rectangles mtp}` admits positive-measure compact domains with
  empty shrunk set (`exists_compact_pos_volume_rationalRectShrunkSet_lt_wangWuDim`).
-/

public section

namespace Papers.arxiv_2103_06822

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Counterexample 1: `\label{Conjecture W}` with `∑ k, τ k < 1` -/

section SubcriticalCounterexample

/-- The curved planar parabola `x ↦ (x₀²)` from `ℝ^1` to `ℝ^1`. -/
noncomputable def curvedParabola : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ WithLp.toLp 2 (fun _ ↦ (x 0) ^ 2)

/-- Explicit formula for `curvedParabola`. -/
theorem curvedParabola_def :
    curvedParabola =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ ↦ (x 0) ^ 2) := by rfl

/-- Coordinate evaluation of `curvedParabola`. -/
@[simp, grind =]
theorem curvedParabola_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    curvedParabola x i = (x 0) ^ 2 := by rw [curvedParabola_def]

/-- Subcritical weight vector `τ = (1/4, 1/4)` in `ℝ^{1+1}` with `τ₀ + τ₁ = 1/2 < 1`. -/
noncomputable def subcriticalWeights : Fin (1 + 1) → ℝ := ![1 / 4, 1 / 4]

/-- Explicit formula for `subcriticalWeights`. -/
theorem subcriticalWeights_def : subcriticalWeights = ![1 / 4, 1 / 4] := by rfl

/-- Coordinate evaluation of `subcriticalWeights` at `0`. -/
@[simp, grind =]
theorem subcriticalWeights_zero : subcriticalWeights 0 = 1 / 4 := by rfl

/-- Coordinate evaluation of `subcriticalWeights` at `1`. -/
@[simp, grind =]
theorem subcriticalWeights_one : subcriticalWeights 1 = 1 / 4 := by rfl

/-- The planar parabola `curvedParabola` is globally $C^2$ on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_curvedParabola : ContDiff ℝ 2 curvedParabola := by
  rw [curvedParabola_def]
  exact contDiff_piLp' 2 fun _ ↦ (contDiff_piLp_apply 2 (i := (0 : Fin 1))).pow 2

/-- The second Fréchet derivative of `curvedParabola` at `0` is nonzero. -/
theorem curvedParabola_hessian_ne_zero : fderiv ℝ (fderiv ℝ curvedParabola) 0 ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let v₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let u : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₁
  let B : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    ((2 : ℝ) • e₀).smulRight (u.comp e₀)
  have hfderiv : fderiv ℝ curvedParabola = B := by
    ext x h i
    have hcomp := u.hasFDerivAt.comp x ((e₀.hasFDerivAt (x := x)).pow 2)
    have hfun : (⇑u ∘ fun y ↦ e₀ y ^ 2) = curvedParabola := by ext y j; simp [u, v₁, e₀]
    rw [hfun] at hcomp; rw [hcomp.fderiv]; simp [B, u, e₀, v₁, pow_one, mul_assoc]
  rw [hfderiv, B.hasFDerivAt.fderiv]
  intro hzero
  have htwo : (B v₁ v₁) 0 = (2 : ℝ) := by simp [B, u, e₀, v₁]
  rw [show (B v₁ v₁) 0 = 0 by rw [hzero]; simp] at htwo; norm_num at htwo

/-- Exact candidate dimension bound `7 / 5` for `d = 1`, `m = 1`, and `subcriticalWeights`. -/
theorem manifoldApproxDimBound_subcriticalWeights_eq :
    manifoldApproxDimBound 1 1 subcriticalWeights = 7 / 5 := by
  have hle := manifoldApproxDimBound_le_apply 1 1 subcriticalWeights ⟨0, Nat.zero_lt_one⟩
  have hge : manifoldApproxCandidate 1 1 subcriticalWeights ⟨0, Nat.zero_lt_one⟩ ≤
      manifoldApproxDimBound 1 1 subcriticalWeights :=
    (le_manifoldApproxDimBound_iff (d := 1) le_rfl).mpr fun i ↦ by rw [Fin.eq_zero i]; rfl
  rw [le_antisymm hle hge, manifoldApproxCandidate_zero_eq le_rfl (by norm_num [Fin.castAdd]),
    Fin.sum_univ_two]
  norm_num

/-- **Counterexample 1 to `\label{Conjecture W}` when `∑ k, τ_k < 1`**:
`curvedParabola` over `U = Metric.ball 0 1 ⊆ ℝ¹` and `subcriticalWeights = ![1 / 4, 1 / 4]`
satisfy every hypothesis explicitly stated in `\label{Conjecture W}`, yet
`dimH (W₂(τ) ∩ M) ≤ 1 < 7 / 5 = manifoldApproxDimBound 1 1 τ`. -/
theorem counterexample_conjectureW_sum_lt_one :
    let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    IsOpen U ∧ U.Nonempty ∧ ContDiffOn ℝ 2 curvedParabola U ∧
      (∀ k, 0 < subcriticalWeights k) ∧
      Antitone (fun i : Fin 1 ↦ subcriticalWeights (Fin.castAdd 1 i)) ∧
      (∀ (i : Fin 1) (j : Fin 1),
        subcriticalWeights (Fin.natAdd 1 j) ≤ subcriticalWeights (Fin.castAdd 1 i)) ∧
      ∑ j : Fin 1, subcriticalWeights (Fin.natAdd 1 j) < 1 ∧
      dimH (weightedPowerApproxSet (1 + 1) subcriticalWeights ∩
          mongeManifold U curvedParabola) <
        ENNReal.ofReal (manifoldApproxDimBound 1 1 subcriticalWeights) := by
  intro U
  have hU_ne : U.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hτ_pos : ∀ k, 0 < subcriticalWeights k := fun k ↦ by fin_cases k <;> norm_num
  have hτ_anti : Antitone (fun i : Fin 1 ↦ subcriticalWeights (Fin.castAdd 1 i)) :=
    fun i j _ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]
  have hdimM : dimH (mongeManifold U curvedParabola) = (1 : ℝ≥0∞) := by
    simpa using dimH_mongeManifold_eq Metric.isOpen_ball hU_ne contDiff_curvedParabola.contDiffOn
  have hbound_gt : (1 : ℝ) < manifoldApproxDimBound 1 1 subcriticalWeights := by
    simpa using dim_lt_manifoldApproxDimBound_of_sum_lt_one le_rfl hτ_pos hτ_anti
      (by rw [Fin.sum_univ_two]; norm_num)
  refine ⟨Metric.isOpen_ball, hU_ne, contDiff_curvedParabola.contDiffOn, hτ_pos, hτ_anti,
    fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; exact (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4),
    by rw [Fin.sum_univ_one]; exact (by norm_num : (1 / 4 : ℝ) < 1),
    ((dimH_mono inter_subset_right).trans_eq hdimM).trans_lt ?_⟩
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hbound_gt)).mpr hbound_gt

end SubcriticalCounterexample

/-! ### Counterexample 2: `\label{rectangles mtp}` without Nonempty Interior -/

section EmptyInteriorCounterexample

private def realSupercriticalApproxSet : Set ℝ :=
  {y : ℝ | {pq : ℤ × ℕ |
    1 ≤ pq.2 ∧ |y - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (3 : ℝ)}.Infinite}

private lemma rationalRectApproxSet_one_eq_self (V : Set (EuclideanSpace ℝ (Fin 1))) :
    rationalRectApproxSet V ![1] 1 = V := by
  ext x; rw [mem_rationalRectApproxSet_iff]
  refine ⟨fun h ↦ h.1, fun hxV ↦ ⟨hxV, ?_⟩⟩
  let pick : ℕ → (Fin 1 → ℤ) × ℕ := fun q ↦ (fun _ ↦ ⌊(q : ℝ) * x 0⌋, q)
  have hinj : Set.InjOn pick (Set.Ici 1) := fun _ _ _ _ hEq ↦ congr_arg Prod.snd hEq
  refine ((Set.Ici_infinite (1 : ℕ)).image hinj).mono ?_
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨hq, fun i ↦ ?_⟩
  rw [Fin.eq_zero i]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hfl_le : (⌊(q : ℝ) * x 0⌋ : ℝ) ≤ (q : ℝ) * x 0 := Int.floor_le _
  have hfl_lt : (q : ℝ) * x 0 < (⌊(q : ℝ) * x 0⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hsub : x 0 - (⌊(q : ℝ) * x 0⌋ : ℝ) / (q : ℝ) =
      ((q : ℝ) * x 0 - (⌊(q : ℝ) * x 0⌋ : ℝ)) / (q : ℝ) := by field_simp [hq_pos.ne']
  have habs : |(q : ℝ) * x 0 - (⌊(q : ℝ) * x 0⌋ : ℝ)| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [hsub, abs_div, abs_of_pos hq_pos]
  simpa using (div_lt_div_iff_of_pos_right hq_pos).mpr habs

private lemma rat_mem_realSupercriticalApproxSet (r : ℚ) :
    (r : ℝ) ∈ realSupercriticalApproxSet := by
  rw [realSupercriticalApproxSet, Set.mem_ofPred_eq]
  let pick : ℕ → ℤ × ℕ := fun k ↦ ((k : ℤ) * r.num, k * r.den)
  have hinj : Set.InjOn pick (Set.Ici 1) := fun _ _ _ _ hEq ↦
    Nat.eq_of_mul_eq_mul_right r.pos (congr_arg Prod.snd hEq)
  refine ((Set.Ici_infinite (1 : ℕ)).image hinj).mono ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk1 : 1 ≤ k := hk
  have hq1 : 1 ≤ k * r.den := Nat.mul_pos hk1 r.pos
  have hdiv_eq : (((k : ℤ) * r.num : ℤ) : ℝ) / ((k * r.den : ℕ) : ℝ) = (r : ℝ) := by
    have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den r).symm
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    rw [hr]; push_cast; field_simp [hk_ne, hden_ne]
  refine ⟨hq1, ?_⟩
  rw [hdiv_eq, sub_self, abs_zero]
  exact div_pos one_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq1) 3)

private lemma realSupercriticalApproxSet_subset_preimage_psiApproximableSet :
    realSupercriticalApproxSet ⊆
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
        TauCeti.psiApproximableSet (Fin 1) (fun q : ℕ ↦ (q : ℝ) ^ (-((2 : ℝ)))) := by
  intro y hy
  rw [Set.mem_preimage, TauCeti.mem_psiApproximableSet_iff_infinite]
  rw [realSupercriticalApproxSet, Set.mem_ofPred_eq] at hy
  intro hQfin; apply hy
  refine (hQfin.biUnion fun q _ ↦
    (Set.finite_Icc ⌊(q : ℝ) * y - 1⌋ ⌈(q : ℝ) * y + 1⌉).prod
      (Set.finite_singleton q)).subset ?_
  rintro ⟨p, q⟩ ⟨hq1, hpq⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hmul_lt : |(q : ℝ) * y - (p : ℝ)| < (q : ℝ) ^ (-((2 : ℝ))) := by
    have hsub : y - (p : ℝ) / (q : ℝ) = ((q : ℝ) * y - (p : ℝ)) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    rw [hsub, abs_div, abs_of_pos hq_pos] at hpq
    refine ((div_lt_iff₀ hq_pos).mp hpq).trans_eq ?_
    have h2_pos : (0 : ℝ) < (q : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hq_pos 2
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add hq_pos, Real.rpow_one,
      Real.rpow_neg hq_pos.le]
    field_simp [hq_pos.ne', h2_pos.ne']
  have habs := abs_lt.mp (hmul_lt.trans_le
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hq1) (by norm_num)))
  exact Set.mem_biUnion ⟨hq1, fun _ ↦ p, fun _ ↦ by
      simpa [MeasurableEquiv.funUnique] using hmul_lt.le⟩
    ⟨⟨(Int.floor_mono (by linarith)).trans_eq (Int.floor_intCast p),
      (Int.ceil_intCast p).symm.trans_le (Int.ceil_mono (by linarith))⟩, rfl⟩

private lemma volume_realSupercriticalApproxSet_eq_zero :
    MeasureTheory.volume realSupercriticalApproxSet = 0 := by
  have hpsi_null : MeasureTheory.volume (TauCeti.psiApproximableSet (Fin 1)
      (fun q : ℕ ↦ (q : ℝ) ^ (-((2 : ℝ))))) = 0 :=
    TauCeti.volume_psiApproximableSet_rpow_neg_eq_zero (by simp)
  obtain ⟨T, hsub_T, hT_meas, hT_null⟩ := exists_measurable_superset_of_null hpsi_null
  have hmp := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have hsub : realSupercriticalApproxSet ⊆ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' T :=
    realSupercriticalApproxSet_subset_preimage_psiApproximableSet.trans (Set.preimage_mono hsub_T)
  exact measure_mono_null hsub ((hmp.measure_preimage hT_meas.nullMeasurableSet).trans hT_null)

private lemma exists_compact_pos_volume_disjoint_realSupercriticalApproxSet :
    ∃ U₁ : Set ℝ, IsCompact U₁ ∧ U₁ ⊆ Set.Icc 0 1 ∧
      0 < MeasureTheory.volume U₁ ∧ MeasureTheory.volume U₁ < ⊤ ∧
      Disjoint U₁ realSupercriticalApproxSet := by
  obtain ⟨G, hE_sub_G, hG_meas, hG_null⟩ :=
    exists_measurable_superset_of_null volume_realSupercriticalApproxSet_eq_zero
  obtain ⟨U₁, hU₁_sub, hU₁_cpt, hU₁_gt⟩ :=
    ((measurableSet_Icc (a := (0 : ℝ)) (b := 1)).diff hG_meas).exists_lt_isCompact (r := 1 / 2)
      (by rw [measure_sdiff_null hG_null, Real.volume_Icc]; norm_num)
  have hU₁_Icc : U₁ ⊆ Set.Icc (0 : ℝ) 1 := hU₁_sub.trans Set.sdiff_subset
  exact ⟨U₁, hU₁_cpt, hU₁_Icc, (by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans hU₁_gt,
    (measure_mono hU₁_Icc).trans_lt (by rw [Real.volume_Icc]; norm_num),
    Set.disjoint_left.mpr fun y hyU₁ hyE ↦ (hU₁_sub hyU₁).2 (hE_sub_G hyE)⟩

private lemma volume_euclideanSpace_fin_one_pi (U₁ : Set ℝ) (hU₁_meas : MeasurableSet U₁) :
    MeasureTheory.volume
      ({x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ (fun _ : Fin 1 ↦ U₁) i}) =
      MeasureTheory.volume U₁ := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : e ⁻¹' U₁ =
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ (fun _ : Fin 1 ↦ U₁) i} := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, MeasurableEquiv.trans_apply,
      MeasurableEquiv.toLp_symm_apply]
    exact ⟨fun hx i ↦ by rw [Fin.eq_zero i]; exact hx, fun hx ↦ hx 0⟩
  rw [← hpre, he_mp.measure_preimage hU₁_meas.nullMeasurableSet]

private lemma rationalRectShrunkSet_eq_empty_of_disjoint {U₁ : Set ℝ}
    (hdisj : Disjoint U₁ realSupercriticalApproxSet) :
    rationalRectShrunkSet
      ({x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ (fun _ : Fin 1 ↦ U₁) i})
      ![1] ![2] 1 = ∅ := by
  ext x
  simp only [mem_rationalRectShrunkSet_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hxU hinf
  have hinj : Function.Injective (fun pq : (Fin 1 → ℤ) × ℕ ↦ (pq.1 0, pq.2)) := by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ hEq
    exact Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact (Prod.mk.inj hEq).1)
      (Prod.mk.inj hEq).2
  have hxE : x 0 ∈ realSupercriticalApproxSet := by
    rw [realSupercriticalApproxSet, Set.mem_ofPred_eq]
    refine (hinf.image hinj.injOn).mono ?_
    rintro _ ⟨⟨p, q⟩, ⟨hq1, hpq⟩, rfl⟩
    exact ⟨hq1, by simpa [show (1 : ℝ) + 2 = 3 by norm_num] using hpq 0⟩
  exact Set.disjoint_left.mp hdisj (hxU 0) hxE

private lemma interior_eq_empty_of_disjoint {U₁ : Set ℝ}
    (hdisj : Disjoint U₁ realSupercriticalApproxSet) :
    interior U₁ = ∅ ∧ interior ({x : EuclideanSpace ℝ (Fin 1) |
      ∀ i : Fin 1, x i ∈ (fun _ : Fin 1 ↦ U₁) i}) = ∅ := by
  have hintU₁ : interior U₁ = ∅ := by
    by_contra hne; obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, _, hy_ab, hab_sub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hy)
    obtain ⟨r, hr⟩ := exists_rat_btwn (hy_ab.1.trans hy_ab.2)
    exact Set.disjoint_left.mp hdisj (interior_subset (hab_sub hr))
      (rat_mem_realSupercriticalApproxSet r)
  refine ⟨hintU₁, ?_⟩
  by_contra hne; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hIoo : Set.Ioo (x 0 - ε) (x 0 + ε) ⊆ U₁ := fun y hy ↦ by
    have hz_dist : dist (WithLp.toLp 2 (fun _ : Fin 1 ↦ y)) x < ε := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq,
        abs_lt]
      exact ⟨by dsimp; linarith [hy.1], by dsimp; linarith [hy.2]⟩
    exact interior_subset (hball hz_dist) 0
  have hx_int : x 0 ∈ interior U₁ :=
    mem_interior.mpr ⟨Set.Ioo (x 0 - ε) (x 0 + ε), hIoo, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
  rw [hintU₁] at hx_int; exact hx_int

/-- **Counterexample 2 to `\label{rectangles mtp}` without nonempty interior** (explicit empty
interior form): a compact `U₁ ⊆ ℝ` with `interior U₁ = ∅` and `interior U = ∅` such that
`U = {x : ℝ¹ | x₀ ∈ U₁}` has positive finite measure and full-measure `rationalRectApproxSet`,
yet `rationalRectShrunkSet U ![1] ![2] 1 = ∅`. -/
theorem exists_compact_empty_interior_rationalRectShrunkSet_lt_wangWuDim :
    ∃ U₁ : Set ℝ,
      let U : Set (EuclideanSpace ℝ (Fin 1)) :=
        {x | ∀ i : Fin 1, x i ∈ (fun _ : Fin 1 ↦ U₁) i}
      let a : Fin 1 → ℝ := ![1]
      let t : Fin 1 → ℝ := ![2]
      IsCompact U₁ ∧ LocallyCompactSpace U₁ ∧ interior U₁ = ∅ ∧ interior U = ∅ ∧
        0 < MeasureTheory.volume U ∧ MeasureTheory.volume U < ⊤ ∧
        MeasureTheory.volume (rationalRectApproxSet U a 1) = MeasureTheory.volume U ∧
        rationalRectShrunkSet U a t 1 = ∅ ∧
        dimH (rationalRectShrunkSet U a t 1) <
          ENNReal.ofReal (MeasureTheory.wangWuDim a t) := by
  obtain ⟨U₁, hU₁_cpt, _, hU₁_pos, hU₁_lt_top, hU₁_disj⟩ :=
    exists_compact_pos_volume_disjoint_realSupercriticalApproxSet
  obtain ⟨hintU₁, hintU⟩ := interior_eq_empty_of_disjoint hU₁_disj
  have hvolU : MeasureTheory.volume
      ({x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ (fun _ : Fin 1 ↦ U₁) i}) =
      MeasureTheory.volume U₁ :=
    volume_euclideanSpace_fin_one_pi U₁ hU₁_cpt.measurableSet
  have hshrunk := rationalRectShrunkSet_eq_empty_of_disjoint hU₁_disj
  have hww_pos : 0 < MeasureTheory.wangWuDim (![1] : Fin 1 → ℝ) ![2] :=
    (MeasureTheory.wangWuDim_pos_and_le_dim (d := 1) le_rfl
      (fun j ↦ by rw [Fin.eq_zero j]; norm_num) (fun j ↦ by rw [Fin.eq_zero j]; norm_num)).1
  exact ⟨U₁, hU₁_cpt, hU₁_cpt.isClosed.locallyCompactSpace, hintU₁, hintU, hvolU ▸ hU₁_pos,
    hvolU ▸ hU₁_lt_top, by rw [rationalRectApproxSet_one_eq_self], hshrunk,
    by rw [hshrunk, dimH_empty]; exact ENNReal.ofReal_pos.mpr hww_pos⟩

/-- **Counterexample 2 to `\label{rectangles mtp}` without nonempty interior**:
a compact `U₁ ⊆ ℝ` such that `U = {x : ℝ¹ | x₀ ∈ U₁}` has positive finite measure and
`volume (rationalRectApproxSet U ![1] 1) = volume U`, yet
`rationalRectShrunkSet U ![1] ![2] 1 = ∅` and `dimH = 0 < wangWuDim ![1] ![2]`. -/
theorem exists_compact_pos_volume_rationalRectShrunkSet_lt_wangWuDim :
    ∃ U₁ : Set ℝ,
      let U : Set (EuclideanSpace ℝ (Fin 1)) :=
        {x | ∀ i : Fin 1, x i ∈ (fun _ : Fin 1 ↦ U₁) i}
      let a : Fin 1 → ℝ := ![1]
      let t : Fin 1 → ℝ := ![2]
      IsCompact U₁ ∧ LocallyCompactSpace U₁ ∧
        0 < MeasureTheory.volume U ∧ MeasureTheory.volume U < ⊤ ∧
        MeasureTheory.volume (rationalRectApproxSet U a 1) = MeasureTheory.volume U ∧
        rationalRectShrunkSet U a t 1 = ∅ ∧
        dimH (rationalRectShrunkSet U a t 1) <
          ENNReal.ofReal (MeasureTheory.wangWuDim a t) := by
  obtain ⟨U₁, h1, h2, _, _, h3⟩ :=
    exists_compact_empty_interior_rationalRectShrunkSet_lt_wangWuDim
  exact ⟨U₁, h1, h2, h3⟩

end EmptyInteriorCounterexample

/-! ### Intended-Domain Curved-Manifold Non-Vacuity Witnesses (`\label{Conjecture W}`, Case 2) -/

section CaseTwoWitness

/-- The $C^2$ paraboloid `x ↦ (x₀² + x₁²)` from `ℝ^2` to `ℝ^1`. -/
noncomputable def paraboloid3D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ WithLp.toLp 2 (fun _ ↦ (x 0) ^ 2 + (x 1) ^ 2)

/-- Explicit formula for `paraboloid3D`. -/
theorem paraboloid3D_def :
    paraboloid3D =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (fun _ ↦ (x 0) ^ 2 + (x 1) ^ 2) := by rfl

/-- Coordinate evaluation of `paraboloid3D`. -/
@[simp, grind =]
theorem paraboloid3D_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    paraboloid3D x i = (x 0) ^ 2 + (x 1) ^ 2 := by rw [paraboloid3D_def]

/-- Weight vector `(4/5, 3/10, 1/4)` in `ℝ^{2+1}` lying strictly in Allen--Wang's Case 2 regime
`3/10 < (1 - 1/4) / 2 = 3/8` with `∑ τ = 27/20 ≥ 1`. -/
noncomputable def allenWangRegimeWeights : Fin (2 + 1) → ℝ := ![4 / 5, 3 / 10, 1 / 4]

/-- Explicit formula for `allenWangRegimeWeights`. -/
theorem allenWangRegimeWeights_def : allenWangRegimeWeights = ![4 / 5, 3 / 10, 1 / 4] := by rfl

/-- Coordinate evaluation of `allenWangRegimeWeights` at `0`. -/
@[simp, grind =]
theorem allenWangRegimeWeights_zero : allenWangRegimeWeights 0 = 4 / 5 := by rfl

/-- Coordinate evaluation of `allenWangRegimeWeights` at `1`. -/
@[simp, grind =]
theorem allenWangRegimeWeights_one : allenWangRegimeWeights 1 = 3 / 10 := by rfl

/-- Coordinate evaluation of `allenWangRegimeWeights` at `2`. -/
@[simp, grind =]
theorem allenWangRegimeWeights_two : allenWangRegimeWeights 2 = 1 / 4 := by rfl

/-- The paraboloid `paraboloid3D` is globally $C^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_paraboloid3D : ContDiff ℝ 2 paraboloid3D := by
  rw [paraboloid3D_def]
  exact contDiff_piLp' 2 fun _ ↦
    ((contDiff_piLp_apply 2 (i := (0 : Fin 2))).pow 2).add
      ((contDiff_piLp_apply 2 (i := (1 : Fin 2))).pow 2)

/-- The second Fréchet derivative of `paraboloid3D` at `0` is nonzero. -/
theorem paraboloid3D_hessian_ne_zero : fderiv ℝ (fderiv ℝ paraboloid3D) 0 ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let e₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let v₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let u : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₁
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    ((2 : ℝ) • e₀).smulRight (u.comp e₀) + ((2 : ℝ) • e₁).smulRight (u.comp e₁)
  have hfderiv : fderiv ℝ paraboloid3D = B := by
    ext x h i
    have hcomp := u.hasFDerivAt.comp x
      (((e₀.hasFDerivAt (x := x)).pow 2).add ((e₁.hasFDerivAt (x := x)).pow 2))
    have hfun : (⇑u ∘ ((fun y ↦ e₀ y ^ 2) + fun y ↦ e₁ y ^ 2)) = paraboloid3D := by
      ext y j; simp [u, v₁, e₀, e₁]
    rw [hfun] at hcomp; rw [hcomp.fderiv]; simp [B, u, e₀, e₁, v₁, pow_one]
  rw [hfderiv, B.hasFDerivAt.fderiv]
  intro hzero
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have htwo : (B w w) 0 = (2 : ℝ) := by simp [B, u, e₀, e₁, v₁, w]
  rw [show (B w w) 0 = 0 by rw [hzero]; simp] at htwo; norm_num at htwo

/-- Exact value `65 / 36` of `manifoldApproxDimBound 2 1 allenWangRegimeWeights`. -/
theorem manifoldApproxDimBound_allenWangRegimeWeights_eq :
    manifoldApproxDimBound 2 1 allenWangRegimeWeights = 65 / 36 := by
  have hc0 : manifoldApproxCandidate 2 1 allenWangRegimeWeights ⟨0, by omega⟩ = 65 / 36 := by
    rw [manifoldApproxCandidate_def, Fin.sum_univ_three]; norm_num [allenWangRegimeWeights_def]
  have hc1 : manifoldApproxCandidate 2 1 allenWangRegimeWeights ⟨1, by omega⟩ = 55 / 26 := by
    rw [manifoldApproxCandidate_def, Fin.sum_univ_three]; norm_num [allenWangRegimeWeights_def]
  refine le_antisymm
    ((manifoldApproxDimBound_le_apply 2 1 allenWangRegimeWeights ⟨0, by omega⟩).trans_eq hc0) ?_
  rw [le_manifoldApproxDimBound_iff (d := 2) (by omega)]
  intro i; fin_cases i
  · exact hc0.ge
  · rw [hc1]; norm_num

/-- **Intended-domain curved-manifold non-vacuity witness for repaired `\label{Conjecture W}`
(Case 2)**: `paraboloid3D` over `Metric.ball 0 1 ⊆ ℝ²` and `allenWangRegimeWeights` satisfy all
repaired hypotheses, lie strictly in Case 2 (`3/10 < (1 - 1/4)/2`), and give `1 < 65/36 ≤ 2`. -/
theorem paraboloidManifold_caseTwo_witness :
    let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    (1 : ℕ) ≤ 2 ∧ IsOpen U₂ ∧ U₂.Nonempty ∧ ContDiffOn ℝ 2 paraboloid3D U₂ ∧
      (∀ k, 0 < allenWangRegimeWeights k) ∧
      Antitone (fun i : Fin 2 ↦ allenWangRegimeWeights (Fin.castAdd 1 i)) ∧
      (∀ (i : Fin 2) (j : Fin 1),
        allenWangRegimeWeights (Fin.natAdd 2 j) ≤
          allenWangRegimeWeights (Fin.castAdd 1 i)) ∧
      ∑ j : Fin 1, allenWangRegimeWeights (Fin.natAdd 2 j) < 1 ∧
      1 ≤ ∑ k : Fin (2 + 1), allenWangRegimeWeights k ∧
      allenWangRegimeWeights (Fin.castAdd 1 ⟨1, by omega⟩) <
        (1 - ∑ j : Fin 1, allenWangRegimeWeights (Fin.natAdd 2 j)) / 2 ∧
      1 < manifoldApproxDimBound 2 1 allenWangRegimeWeights ∧
      manifoldApproxDimBound 2 1 allenWangRegimeWeights ≤ 2 := by
  intro U₂
  refine ⟨by omega, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    contDiff_paraboloid3D.contDiffOn, fun k ↦ by fin_cases k <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.castAdd]; norm_num,
    fun i j ↦ by
      rw [Fin.eq_zero j]; fin_cases i
      · exact (by norm_num : (1 / 4 : ℝ) ≤ 4 / 5)
      · exact (by norm_num : (1 / 4 : ℝ) ≤ 3 / 10),
    by rw [Fin.sum_univ_one]; exact (by norm_num : (1 / 4 : ℝ) < 1),
    by rw [Fin.sum_univ_three]; norm_num,
    by rw [Fin.sum_univ_one]; exact (by norm_num : (3 / 10 : ℝ) < (1 - 1 / 4) / 2),
    by rw [manifoldApproxDimBound_allenWangRegimeWeights_eq]; norm_num,
    by rw [manifoldApproxDimBound_allenWangRegimeWeights_eq]; norm_num⟩

end CaseTwoWitness

end Papers.arxiv_2103_06822
