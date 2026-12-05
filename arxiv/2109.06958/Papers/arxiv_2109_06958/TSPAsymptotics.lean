module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPMeanAsymptotics

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Concentration.EfronStein

/-!
# Steele's Variance Bound and Beardwood–Halton–Hammersley on Squares

This module proves:

1. Measurability and exact binomial expectation for the restricted TSP tour cost
   `tspCostFinIn Q.halfOpen n` on any axis-aligned square `Q ⊆ [0, 1]²`.
2. Steele's uniform `O(1)` variance bound (`evariance ≤ 72`) via Efron–Stein
   (`TauCeti.Probability.efronStein`) and layer-cake tail integration.
3. Almost-sure Beardwood–Halton–Hammersley convergence on every half-open square `Q ⊆ [0, 1]²`
   and on `[0, 1]²` via Chebyshev, first Borel–Cantelli along `k²`, and monotonicity.

## Main definitions

- `tspCostFinIn`: optimal TSP cost of the subset of `{x 0, ..., x (n - 1)}` lying in a set `A`.

## Main results

- `tendsto_integral_tspCostFinIn_square_div_sqrt`: expected restricted TSP cost on a square `Q`
  divided by `√n` converges to `tspBeta * Q.area`.
- `evariance_tspCostFinIn_square_le`: Steele's uniform variance bound `evariance ≤ 72`.
- `tspCost_square_subset_tendsto_ae`: a.s. BHH convergence on any square `Q ⊆ [0, 1]²`.
- `tspCost_unitSquare_tendsto_ae`: a.s. BHH convergence on `[0, 1]²`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Nat Pointwise

public section

namespace Papers.arxiv_2109_06958

section RestrictedTSP

/-- Optimal TSP cost of the points among `{x 0, ..., x (n - 1)}` that fall in `A`. -/
noncomputable def tspCostFinIn (A : Set Plane) (n : ℕ) (x : Fin n → Plane) : ℝ :=
  tspCost (@Finset.filter Plane (· ∈ A) (Classical.decPred _) (Finset.univ.image x))

/-- Unfolding lemma for `tspCostFinIn`. -/
theorem tspCostFinIn_eq (A : Set Plane) [DecidablePred (· ∈ A)] (n : ℕ) (x : Fin n → Plane) :
    tspCostFinIn A n x = tspCost ((Finset.univ.image x).filter (· ∈ A)) := by
  rw [tspCostFinIn]
  congr 1; ext p; simp [Finset.mem_filter]

/-- `tspCostFinIn` is always nonnegative. -/
theorem tspCostFinIn_nonneg (A : Set Plane) (n : ℕ) (x : Fin n → Plane) :
    0 ≤ tspCostFinIn A n x := by
  classical
  rw [tspCostFinIn_eq]
  exact tspCost_nonneg _

/-- Monotonicity of `tspCostFinIn` in the region `A`. -/
theorem tspCostFinIn_mono_set {A B : Set Plane} (hAB : A ⊆ B) (n : ℕ) (x : Fin n → Plane) :
    tspCostFinIn A n x ≤ tspCostFinIn B n x := by
  classical
  simp only [tspCostFinIn_eq]
  exact tspCost_mono fun p hp ↦ by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hAB hp.2⟩

/-- Upper bound `tspCostFinIn A n x ≤ 3 * √n + 6` for any subset `A ⊆ [0, 1]²`. -/
theorem tspCostFinIn_le_of_subset_unitSquare {A : Set Plane} (hA : A ⊆ unitSquare)
    (n : ℕ) (x : Fin n → Plane) :
    tspCostFinIn A n x ≤ 3 * Real.sqrt (n : ℝ) + 6 := by
  classical
  rw [tspCostFinIn_eq]
  have hmem : ∀ p ∈ (Finset.univ.image x).filter (· ∈ A), p ∈ unitSquare := fun p hp ↦
    hA (Finset.mem_filter.mp hp).2
  have hle := tspCost_unitSquare_le hmem
  have hcard : (((Finset.univ.image x).filter (· ∈ A)).card : ℝ) ≤ (n : ℝ) := by
    have h1 : ((Finset.univ.image x).filter (· ∈ A)).card ≤ n := by
      calc ((Finset.univ.image x).filter (· ∈ A)).card
          ≤ (Finset.univ.image x).card := Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := Finset.card_fin n
    exact_mod_cast h1
  have hsq : Real.sqrt (((Finset.univ.image x).filter (· ∈ A)).card : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt hcard
  linarith

/-- Decomposition of `tspCostFinIn A n` as a finite sum of measurable indicator pieces over
subsets `I : Finset (Fin n)` of indices landing in `A`. -/
private theorem tspCostFinIn_eq_sum_indicator (A : Set Plane) (n : ℕ) (x : Fin n → Plane) :
    tspCostFinIn A n x =
      ∑ I : Finset (Fin n),
        Set.indicator { y : Fin n → Plane | ∀ i : Fin n, y i ∈ A ↔ i ∈ I }
          (fun y ↦ tspCost (I.image y)) x := by
  classical
  let I₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ∈ A
  have hI₀ : x ∈ { y : Fin n → Plane | ∀ i : Fin n, y i ∈ A ↔ i ∈ I₀ } := by
    intro i; simp [I₀]
  rw [Finset.sum_eq_single I₀]
  · rw [Set.indicator_of_mem hI₀, tspCostFinIn_eq]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, I₀]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
  · intro I _ hne
    refine Set.indicator_of_notMem ?_ _
    intro hxI
    apply hne
    ext i
    simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hxI i).symm
  · intro h; exact (h (Finset.mem_univ I₀)).elim

/-- `tspCostFinIn A n` is measurable whenever `A` is measurable. -/
theorem measurable_tspCostFinIn {A : Set Plane} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (tspCostFinIn A n) := by
  have heq : tspCostFinIn A n = fun x ↦
      ∑ I : Finset (Fin n),
        Set.indicator { y : Fin n → Plane | ∀ i : Fin n, y i ∈ A ↔ i ∈ I }
          (fun y ↦ tspCost (I.image y)) x := funext (tspCostFinIn_eq_sum_indicator A n)
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun I _ ↦ ?_
  have hset_eq : { y : Fin n → Plane | ∀ i : Fin n, y i ∈ A ↔ i ∈ I } =
      Set.pi Set.univ (fun i : Fin n ↦ if i ∈ I then A else Aᶜ) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ I <;> simp [hi]
  have hmS : MeasurableSet { y : Fin n → Plane | ∀ i : Fin n, y i ∈ A ↔ i ∈ I } := by
    rw [hset_eq]
    refine MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs
    · exact hA
    · exact hA.compl
  have hfun : (fun y : Fin n → Plane ↦ tspCost (I.image y)) =
      fun y ↦ tspCostFin I.card (fun k : Fin I.card ↦ y (I.equivFin.symm k).1) := by
    ext y; rw [tspCostFin_eq]; congr 1; ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨I.equivFin ⟨i, hi⟩, by simp⟩
    · rintro ⟨k, rfl⟩; exact ⟨(I.equivFin.symm k).1, (I.equivFin.symm k).2, rfl⟩
  have hmF : Measurable (fun y : Fin n → Plane ↦ tspCost (I.image y)) := by
    rw [hfun]
    exact (measurable_tspCostFin I.card).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _)
  exact hmF.indicator hmS

/-- `tspCostFinIn A n` is integrable and in `L²` under i.i.d. uniform draws on `[0, 1]²`. -/
theorem memLp_two_tspCostFinIn {A : Set Plane} (hA : MeasurableSet A) (hsub : A ⊆ unitSquare)
    (n : ℕ) :
    MemLp (tspCostFinIn A n) 2 (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) := by
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  refine MemLp.of_bound (measurable_tspCostFinIn hA n).aestronglyMeasurable
    (3 * Real.sqrt (n : ℝ) + 6) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (tspCostFinIn_nonneg A n x)]
  exact tspCostFinIn_le_of_subset_unitSquare hsub n x

/-- `tspCostFinIn A n` is integrable under i.i.d. uniform draws on `[0, 1]²`. -/
theorem integrable_tspCostFinIn {A : Set Plane} (hA : MeasurableSet A) (hsub : A ⊆ unitSquare)
    (n : ℕ) :
    Integrable (tspCostFinIn A n) (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) := by
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  exact (memLp_two_tspCostFinIn hA hsub n).integrable one_le_two

end RestrictedTSP

section BinomialSquareMean

/-- Restricting a finite product measure to a measurable product box equals the product of the
coordinate restrictions. -/
private theorem measure_pi_restrict_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (T : ∀ i, Set (α i)) (_hT : ∀ i, MeasurableSet (T i)) :
    (Measure.pi μ).restrict (Set.pi Set.univ T) = Measure.pi (fun i ↦ (μ i).restrict (T i)) := by
  have : ∀ i, SigmaFinite ((μ i).restrict (T i)) := fun i ↦ inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hinter : Set.univ.pi s ∩ Set.univ.pi T = Set.univ.pi (fun i ↦ s i ∩ T i) := by
    ext x; simp [Set.mem_pi, forall_and]
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.restrict_apply (hs i)]

/-- Scaling the uniform measure on `[0, 1]²` into an axis-aligned square `Q` (`Q.w = Q.h > 0`)
scales `tspMean r` by `Q.w`. -/
theorem integral_tspCostFin_square {Q : Rect} (hsq : Q.w = Q.h) (hw : 0 < Q.w) (r : ℕ) :
    ∫ x : Fin r → Plane, tspCostFin r x
        ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure Q.halfOpen) =
      Q.w * tspMean r := by
  let shift : Plane := !₂[Q.x0, Q.y0]
  let T : Plane → Plane := fun p ↦ Q.w • p + shift
  have hT_meas : Measurable T := by fun_prop
  let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
  have hu_toSet : uRect.toSet = unitSquare := by
    ext p; simp [uRect, Rect.mem_toSet_iff, mem_unitSquare_iff]
  have hvol_Q : volume Q.halfOpen = ENNReal.ofReal (Q.w ^ 2) := by
    rw [Rect.volume_halfOpen, Rect.area_eq, ← hsq, sq]
  have hmp1 : MeasurePreserving T (uniformMeasure unitSquare) (uniformMeasure Q.halfOpen) := by
    refine ⟨hT_meas, ?_⟩
    have hvol_unit : volume uRect.halfOpen = 1 := by
      rw [Rect.volume_halfOpen, Rect.area_eq]; simp [uRect]
    have hmap_vol : Measure.map T volume = ENNReal.ofReal ((Q.w⁻¹) ^ 2) • volume := by
      have hscale : Measure.map (fun p : Plane ↦ Q.w • p) volume =
          ENNReal.ofReal ((Q.w⁻¹) ^ 2) • volume := by
        ext s hs
        rw [Measure.map_apply (by fun_prop) hs, smul_apply, smul_eq_mul]
        have hpre : (fun p : Plane ↦ Q.w • p) ⁻¹' s = (Q.w⁻¹) • s := by
          ext p
          simp only [Set.mem_preimage, Set.mem_smul_set]
          constructor
          · intro hp
            refine ⟨Q.w • p, hp, ?_⟩
            rw [smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
          · rintro ⟨q, hq, rfl⟩
            rwa [smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
        rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr (le_of_lt hw))]
        have hfr : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace.trans (Fintype.card_fin 2)
        rw [hfr]
      have hadd : Measure.map (fun p : Plane ↦ p + shift) volume = volume := by
        ext s hs
        rw [Measure.map_apply (by fun_prop) hs]
        exact measure_preimage_add_right volume shift s
      have hcomp : T = (fun p ↦ p + shift) ∘ (fun p ↦ Q.w • p) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hscale, Measure.map_smul, hadd]
      exact (by fun_prop : Measurable (fun p : Plane ↦ p + shift)).aemeasurable
    have himg : T ⁻¹' Q.halfOpen = uRect.halfOpen := by
      ext p
      simp only [Set.mem_preimage, Rect.mem_halfOpen_iff, T, shift, uRect, zero_add]
      change Q.w * p 0 + Q.x0 ∈ Set.Ico Q.x0 (Q.x0 + Q.w) ∧
          Q.w * p 1 + Q.y0 ∈ Set.Ico Q.y0 (Q.y0 + Q.h) ↔ _
      rw [← hsq]
      constructor <;> rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩
      · exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      · exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    have hae_u : (uRect.halfOpen : Set Plane) =ᵐ[volume] unitSquare := by
      rw [← hu_toSet, MeasureTheory.ae_eq_set]
      have hsub := uRect.halfOpen_subset_toSet
      refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
      rw [measure_sdiff hsub uRect.measurableSet_halfOpen.nullMeasurableSet
          (by rw [hvol_unit]; exact ENNReal.one_ne_top),
        uRect.volume_toSet, uRect.volume_halfOpen, tsub_self]
    ext s hs
    rw [Measure.map_apply hT_meas hs, uniformMeasure_unitSquare,
      ← Measure.restrict_congr_set hae_u, Measure.restrict_apply (hT_meas hs),
      ← himg, ← Set.preimage_inter,
      ← Measure.map_apply hT_meas (hs.inter Q.measurableSet_halfOpen),
      hmap_vol, smul_apply, uniformMeasure_eq, hvol_Q, smul_apply,
      Measure.restrict_apply hs, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_pow]
  have hprob1 : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  have hprob2 : IsProbabilityMeasure (uniformMeasure Q.halfOpen) :=
    isProbabilityMeasure_uniformMeasure (by rw [hvol_Q]; positivity)
      (by rw [hvol_Q]; exact ENNReal.ofReal_ne_top)
  have hmp : MeasurePreserving (fun (x : Fin r → Plane) (t : Fin r) ↦ T (x t))
      (Measure.pi fun _ : Fin r ↦ uniformMeasure unitSquare)
      (Measure.pi fun _ : Fin r ↦ uniformMeasure Q.halfOpen) :=
    MeasureTheory.measurePreserving_pi _ _ (fun _ ↦ hmp1)
  have hint_map : ∫ x : Fin r → Plane, tspCostFin r x
        ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure Q.halfOpen) =
      ∫ x : Fin r → Plane, tspCostFin r (fun t ↦ T (x t))
        ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure unitSquare) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_tspCostFin r).aestronglyMeasurable]
  rw [hint_map, tspMean_eq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [tspCostFin_eq]
  have himg_eq : Finset.univ.image (fun t : Fin r ↦ T (x t)) =
      ((Finset.univ.image x).image (fun p ↦ Q.w • p)).image (fun p ↦ p + shift) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, T]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨Q.w • x t, ⟨x t, ⟨t, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  rw [himg_eq, tspCost_image_add, tspCost_image_smul (le_of_lt hw)]

/-- Exact binomial expectation of `tspCostFinIn Q.halfOpen n` for a square `Q ⊆ [0, 1]²`. -/
theorem integral_tspCostFinIn_square {Q : Rect} (hsq : Q.w = Q.h) (hw : 0 < Q.w)
    (hQsub : Q.toSet ⊆ unitSquare) (n : ℕ) :
    ∫ x : Fin n → Plane, tspCostFinIn Q.halfOpen n x
        ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) =
      Q.w * ∑ r ∈ Finset.range (n + 1),
        (n.choose r : ℝ) * (Q.w ^ 2) ^ r * (1 - Q.w ^ 2) ^ (n - r) * tspMean r := by
  let μ : Measure Plane := uniformMeasure unitSquare
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure_unitSquare
  let π : Measure (Fin n → Plane) := Measure.pi (fun _ : Fin n ↦ μ)
  have hQhalf_sub : Q.halfOpen ⊆ unitSquare := Set.Subset.trans Q.halfOpen_subset_toSet hQsub
  have hvol_Q : volume Q.halfOpen = ENNReal.ofReal (Q.w ^ 2) := by
    rw [Rect.volume_halfOpen, Rect.area_eq, ← hsq, sq]
  have hw_le1 : Q.w ^ 2 ≤ 1 := by
    have hle : volume Q.halfOpen ≤ volume unitSquare := measure_mono hQhalf_sub
    rw [hvol_Q, volume_unitSquare, ← ENNReal.ofReal_one] at hle
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
  have hμ_Q : μ Q.halfOpen = ENNReal.ofReal (Q.w ^ 2) := by
    dsimp only [μ]; rw [uniformMeasure_unitSquare, Measure.restrict_apply Q.measurableSet_halfOpen,
      Set.inter_eq_left.mpr hQhalf_sub, hvol_Q]
  have hμ_Qc : μ Q.halfOpenᶜ = ENNReal.ofReal (1 - Q.w ^ 2) := by
    rw [measure_compl Q.measurableSet_halfOpen (measure_ne_top μ _), measure_univ, hμ_Q,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  have hμ_rest_Q : μ.restrict Q.halfOpen =
      ENNReal.ofReal (Q.w ^ 2) • uniformMeasure Q.halfOpen := by
    ext s hs
    dsimp only [μ]
    rw [Measure.restrict_apply hs, uniformMeasure_unitSquare,
      Measure.restrict_apply (hs.inter Q.measurableSet_halfOpen), smul_apply, uniformMeasure_eq,
      smul_apply, Measure.restrict_apply hs, hvol_Q, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul,
      Set.inter_assoc, Set.inter_eq_left.mpr hQhalf_sub]
  have hprob_Q : IsProbabilityMeasure (uniformMeasure Q.halfOpen) :=
    isProbabilityMeasure_uniformMeasure (by rw [hvol_Q]; positivity)
      (by rw [hvol_Q]; exact ENNReal.ofReal_ne_top)
  -- Expand `tspCostFinIn Q.halfOpen n` over `I : Finset (Fin n)`.
  have hdecomp : tspCostFinIn Q.halfOpen n = fun x ↦
      ∑ I : Finset (Fin n),
        Set.indicator { y : Fin n → Plane | ∀ i : Fin n, y i ∈ Q.halfOpen ↔ i ∈ I }
          (fun y ↦ tspCost (I.image y)) x :=
    funext (tspCostFinIn_eq_sum_indicator Q.halfOpen n)
  have hterm_int : ∀ I : Finset (Fin n),
      Integrable (Set.indicator { y : Fin n → Plane | ∀ i : Fin n, y i ∈ Q.halfOpen ↔ i ∈ I }
        (fun y ↦ tspCost (I.image y))) π := by
    intro I
    have hS_eq : { y : Fin n → Plane | ∀ i : Fin n, y i ∈ Q.halfOpen ↔ i ∈ I } =
        Set.pi Set.univ (fun i : Fin n ↦ if i ∈ I then Q.halfOpen else Q.halfOpenᶜ) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact forall_congr' fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
    have hmS : MeasurableSet { y : Fin n → Plane | ∀ i : Fin n, y i ∈ Q.halfOpen ↔ i ∈ I } := by
      rw [hS_eq]; exact MeasurableSet.univ_pi fun i ↦ by
        split_ifs <;> [exact Q.measurableSet_halfOpen; exact Q.measurableSet_halfOpen.compl]
    have hfun : (fun y : Fin n → Plane ↦ tspCost (I.image y)) =
        fun y ↦ tspCostFin I.card (fun k : Fin I.card ↦ y (I.equivFin.symm k).1) := by
      ext y; rw [tspCostFin_eq]; congr 1; ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hp⟩ ↦ ⟨I.equivFin ⟨i, hi⟩, by simpa using hp⟩,
        fun ⟨k, hp⟩ ↦ ⟨(I.equivFin.symm k).1, (I.equivFin.symm k).2, hp⟩⟩
    have hmF : Measurable (fun y : Fin n → Plane ↦ tspCost (I.image y)) := by
      rw [hfun]
      exact (measurable_tspCostFin I.card).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _)
    refine Integrable.of_bound (hmF.indicator hmS).aestronglyMeasurable
      (3 * Real.sqrt (n : ℝ) + 6) (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ { y : Fin n → Plane | ∀ i : Fin n, y i ∈ Q.halfOpen ↔ i ∈ I }
    · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (tspCost_nonneg _)]
      have hsub_u : ∀ p ∈ I.image y, p ∈ unitSquare := fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact hQhalf_sub ((hy i).mpr hi)
      have h1 := tspCost_unitSquare_le hsub_u
      have hcard : ((I.image y).card : ℝ) ≤ (n : ℝ) := by
        have : (I.image y).card ≤ n := le_trans Finset.card_image_le (by
          simpa using Finset.card_le_univ I)
        exact_mod_cast this
      have hsq' := Real.sqrt_le_sqrt hcard
      linarith
    · rw [Set.indicator_of_notMem hy, norm_zero]; positivity
  have hterm_val : ∀ I : Finset (Fin n),
      ∫ y, Set.indicator { y : Fin n → Plane | ∀ i : Fin n, y i ∈ Q.halfOpen ↔ i ∈ I }
          (fun y ↦ tspCost (I.image y)) y ∂π =
        (Q.w ^ 2) ^ I.card * (1 - Q.w ^ 2) ^ (n - I.card) * (Q.w * tspMean I.card) := by
    intro I
    let T : Fin n → Set Plane := fun i ↦ if i ∈ I then Q.halfOpen else Q.halfOpenᶜ
    have hT_meas : ∀ i, MeasurableSet (T i) := fun i ↦ by
      dsimp only [T]; split_ifs
      · exact Q.measurableSet_halfOpen
      · exact Q.measurableSet_halfOpen.compl
    have hS_eq : { y : Fin n → Plane | ∀ i : Fin n, y i ∈ Q.halfOpen ↔ i ∈ I } =
        Set.pi Set.univ T := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, T]
      exact forall_congr' fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]
    rw [hS_eq, integral_indicator (MeasurableSet.univ_pi hT_meas)]
    change ∫ y, tspCost (I.image y) ∂(π.restrict (Set.pi Set.univ T)) = _
    rw [measure_pi_restrict_pi (fun _ ↦ μ) T hT_meas]
    -- Split `Fin n → Plane` into `(I → Plane) × (Iᶜ → Plane)`.
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Plane) (· ∈ I)
    have hmp_split : MeasurePreserving e
        (Measure.pi fun i : Fin n ↦ μ.restrict (T i))
        ((Measure.pi fun i : { i : Fin n // i ∈ I } ↦ μ.restrict (T i.1)).prod
          (Measure.pi fun i : { i : Fin n // ¬ i ∈ I } ↦ μ.restrict (T i.1))) := by
      convert MeasureTheory.measurePreserving_piEquivPiSubtypeProd
        (fun i : Fin n ↦ μ.restrict (T i)) (· ∈ I)
    -- Rewrite integrand as a function of the first factor `e y |>.1` only.
    let eI : Fin I.card ≃ { i : Fin n // i ∈ I } := I.equivFin.symm
    let toFin : ({ i : Fin n // i ∈ I } → Plane) → (Fin I.card → Plane) := fun z k ↦ z (eI k)
    have hfun_split : ∀ y : Fin n → Plane,
        tspCost (I.image y) = tspCostFin I.card (toFin (e y).1) := fun y ↦ by
      rw [tspCostFin_eq]; congr 1; ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, toFin, e,
        MeasurableEquiv.piEquivPiSubtypeProd_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨eI.symm ⟨i, hi⟩, by simp⟩
      · rintro ⟨k, rfl⟩; exact ⟨(eI k).1, (eI k).2, rfl⟩
    simp_rw [hfun_split]
    have hm_comp : Measurable (fun q : ({ i : Fin n // i ∈ I } → Plane) ×
        ({ i : Fin n // ¬ i ∈ I } → Plane) ↦ tspCostFin I.card (toFin q.1)) :=
      ((measurable_tspCostFin I.card).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (eI k))).comp measurable_fst
    rw [← integral_map hmp_split.measurable.aemeasurable hm_comp.aestronglyMeasurable,
      hmp_split.map_eq]
    have hmul1 : (fun y : ({ i : Fin n // i ∈ I } → Plane) × ({ i : Fin n // ¬ i ∈ I } → Plane) ↦
        tspCostFin I.card (toFin y.1)) =
      fun y ↦ tspCostFin I.card (toFin y.1) * (1 : ℝ) := by ext; ring
    rw [hmul1, integral_prod_mul (f := fun z ↦ tspCostFin I.card (toFin z)) (g := fun _ ↦ (1 : ℝ))]
    simp only [mul_one, integral_const, smul_eq_mul]
    -- Compute the second factor's total mass `(1 - Q.w²)^(n - |I|)`.
    have hmass2 : (Measure.pi fun i : { i : Fin n // ¬ i ∈ I } ↦ μ.restrict (T i.1)).real Set.univ =
        (1 - Q.w ^ 2) ^ (n - I.card) := by
      have huniv : (Set.univ : Set ({ i : Fin n // ¬ i ∈ I } → Plane)) =
          Set.univ.pi (fun _ ↦ Set.univ) := by ext; simp
      rw [Measure.real, huniv, Measure.pi_pi]
      have hterm2 : ∀ i : { i : Fin n // ¬ i ∈ I },
          (μ.restrict (T i.1)) Set.univ = ENNReal.ofReal (1 - Q.w ^ 2) := fun i ↦ by
        rw [Measure.restrict_apply_univ]
        simp only [T, ite_eq_right_iff.mpr fun h ↦ (i.2 h).elim, hμ_Qc]
      simp_rw [hterm2, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_coe]
      rw [← ENNReal.ofReal_pow (by linarith), ENNReal.toReal_ofReal (by
        exact pow_nonneg (by linarith) _)]
    -- Compute the first factor's integral `(Q.w²)^|I| * (Q.w * tspMean |I|)`.
    have hpi1_eq : (Measure.pi fun i : { i : Fin n // i ∈ I } ↦ μ.restrict (T i.1)) =
        ENNReal.ofReal ((Q.w ^ 2) ^ I.card) •
          Measure.pi (fun _ : { i : Fin n // i ∈ I } ↦ uniformMeasure Q.halfOpen) := by
      have hcoord : (fun i : { i : Fin n // i ∈ I } ↦ μ.restrict (T i.1)) =
          fun _ ↦ ENNReal.ofReal (Q.w ^ 2) • uniformMeasure Q.halfOpen := by
        funext i; simp only [T, ite_eq_left_iff.mpr fun h ↦ (h i.2).elim, hμ_rest_Q]
      have : IsFiniteMeasure (ENNReal.ofReal (Q.w ^ 2) • uniformMeasure Q.halfOpen) :=
        ⟨by simp⟩
      rw [hcoord]
      refine Measure.pi_eq (μ := fun _ : { i : Fin n // i ∈ I } ↦
        ENNReal.ofReal (Q.w ^ 2) • uniformMeasure Q.halfOpen) fun s _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.pi_pi]
      simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_pow (sq_nonneg Q.w)]
    have hmp_eI : MeasurePreserving toFin
        (Measure.pi fun _ : { i : Fin n // i ∈ I } ↦ uniformMeasure Q.halfOpen)
        (Measure.pi fun _ : Fin I.card ↦ uniformMeasure Q.halfOpen) := by
      have h0 := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin I.card ↦ uniformMeasure Q.halfOpen) eI.symm
      have heq : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin I.card ↦ Plane) eI.symm)) = toFin := by
        funext z k
        simp [toFin, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rwa [heq] at h0
    have hint1 : ∫ z, tspCostFin I.card (toFin z)
          ∂Measure.pi (fun i : { i : Fin n // i ∈ I } ↦ μ.restrict (T i.1)) =
        (Q.w ^ 2) ^ I.card * (Q.w * tspMean I.card) := by
      rw [hpi1_eq, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        ← integral_map hmp_eI.measurable.aemeasurable
          (measurable_tspCostFin I.card).aestronglyMeasurable,
        hmp_eI.map_eq, integral_tspCostFin_square hsq hw I.card]
    rw [hint1, hmass2]; ring
  rw [hdecomp, integral_finsetSum _ fun I _ ↦ hterm_int I]
  simp_rw [hterm_val]
  -- Group the sum over `I : Finset (Fin n)` by `r = I.card ∈ range (n + 1)`.
  have hgroup : ∑ I : Finset (Fin n),
        (Q.w ^ 2) ^ I.card * (1 - Q.w ^ 2) ^ (n - I.card) * (Q.w * tspMean I.card) =
      ∑ r ∈ Finset.range (n + 1),
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = r),
          (Q.w ^ 2) ^ I.card * (1 - Q.w ^ 2) ^ (n - I.card) * (Q.w * tspMean I.card) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : Finset (Fin n) ↦ I.card)
      (fun I _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)))]
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst : ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = r),
        (Q.w ^ 2) ^ I.card * (1 - Q.w ^ 2) ^ (n - I.card) * (Q.w * tspMean I.card) =
      ((Finset.univ.powersetCard r : Finset (Finset (Fin n))).card : ℝ) *
        ((Q.w ^ 2) ^ r * (1 - Q.w ^ 2) ^ (n - r) * (Q.w * tspMean r)) := by
    have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = r) =
        (Finset.univ : Finset (Fin n)).powersetCard r := by
      ext I; simp [Finset.mem_powersetCard]
    rw [hfilt]
    calc ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            (Q.w ^ 2) ^ I.card * (1 - Q.w ^ 2) ^ (n - I.card) * (Q.w * tspMean I.card)
        = ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ((Q.w ^ 2) ^ r * (1 - Q.w ^ 2) ^ (n - r) * (Q.w * tspMean r)) := by
          refine Finset.sum_congr rfl fun I hI ↦ ?_
          rw [(Finset.mem_powersetCard.mp hI).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, Finset.card_powersetCard, Finset.card_fin]
  ring

/-- Binomial probability weights sum to `1`. -/
private theorem binom_sum_one (p : ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) = 1 := by
  calc ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)
      = ∑ r ∈ Finset.range (n + 1), p ^ r * (1 - p) ^ (n - r) * (n.choose r : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by simp

/-- Binomial first moment `∑ r * C(n, r) p^r (1 - p)^(n - r) = n * p`. -/
private theorem binom_sum_r (p : ℝ) : ∀ n : ℕ,
    ∑ r ∈ Finset.range (n + 1), (r : ℝ) * ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)) =
      (n : ℝ) * p
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) *
            (1 - p) ^ (n + 1 - (k + 1))) =
          ((n + 1 : ℕ) : ℝ) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      intro k _
      have hch : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
        rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq n k]
      have hchR : ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hch
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      calc ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (n - k))
          = (((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ)) * (p ^ k * p * (1 - p) ^ (n - k)) :=
            by ring
        _ = (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) * (p ^ k * p * (1 - p) ^ (n - k)) := by
            rw [hchR]
        _ = ((n + 1 : ℕ) : ℝ) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, binom_sum_one, mul_one]

/-- Binomial second factorial moment `∑ r (r - 1) C(n, r) p^r (1 - p)^(n - r) = n (n - 1) p²`. -/
private theorem binom_sum_r_mul_sub_one (p : ℝ) : ∀ n : ℕ,
    ∑ r ∈ Finset.range (n + 1),
        (r : ℝ) * ((r : ℝ) - 1) * ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)) =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2
  | 0 => by simp
  | 1 => by simp [Finset.sum_range_succ]
  | n + 2 => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
            (((n + 2).choose (k + 1 + 1) : ℝ) * p ^ (k + 1 + 1) *
              (1 - p) ^ (n + 2 - (k + 1 + 1))) =
          ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
            ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      intro k _
      have h1 : (k + 2) * (n + 2).choose (k + 2) = (n + 2) * (n + 1).choose (k + 1) := by
        rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq (n + 1) (k + 1)]
      have h2 : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
        rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq n k]
      have hch : (k + 2) * (k + 1) * (n + 2).choose (k + 2) = (n + 2) * (n + 1) * n.choose k := by
        calc (k + 2) * (k + 1) * (n + 2).choose (k + 2)
            = (k + 1) * ((k + 2) * (n + 2).choose (k + 2)) := by ring
          _ = (k + 1) * ((n + 2) * (n + 1).choose (k + 1)) := by rw [h1]
          _ = (n + 2) * ((k + 1) * (n + 1).choose (k + 1)) := by ring
          _ = (n + 2) * ((n + 1) * n.choose k) := by rw [h2]
          _ = (n + 2) * (n + 1) * n.choose k := by ring
      have hchR : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((n + 2).choose (k + 2) : ℝ) =
          ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hch
      have hk1 : ((k + 1 + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hn1 : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hk1, hn1, show n + 2 - (k + 1 + 1) = n - k by omega]
      have hp : p ^ (k + 1 + 1) = p ^ k * p ^ 2 := by ring
      rw [hp]
      calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
              (((n + 2).choose (k + 2) : ℝ) * (p ^ k * p ^ 2) * (1 - p) ^ (n - k))
          = (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((n + 2).choose (k + 2) : ℝ)) *
              (p ^ k * p ^ 2 * (1 - p) ^ (n - k)) := by ring
        _ = (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) *
              (p ^ k * p ^ 2 * (1 - p) ^ (n - k)) := by rw [hchR]
        _ = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * p ^ 2 *
              ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, binom_sum_one, mul_one]

/-- Binomial variance identity `∑ (r - n p)² C(n, r) p^r (1 - p)^(n - r) = n p (1 - p)`. -/
private theorem binom_sum_sq_sub (p : ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1),
        ((r : ℝ) - (n : ℝ) * p) ^ 2 * ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)) =
      (n : ℝ) * p * (1 - p) := by
  have h1 : ∀ r ∈ Finset.range (n + 1),
      ((r : ℝ) - (n : ℝ) * p) ^ 2 * ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)) =
        (r : ℝ) * ((r : ℝ) - 1) * ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)) +
        (1 - 2 * (n : ℝ) * p) * ((r : ℝ) * ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r))) +
        ((n : ℝ) * p) ^ 2 * ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)) := fun r _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, binom_sum_r_mul_sub_one, binom_sum_r, binom_sum_one]
  ring

/-- Convergence of the expected restricted TSP cost on a square `Q ⊆ [0, 1]²`:
`E[tspCostFinIn Q.halfOpen n] / √n → tspBeta * Q.area`. -/
theorem tendsto_integral_tspCostFinIn_square_div_sqrt {Q : Rect} (hsq : Q.w = Q.h) (hw : 0 < Q.w)
    (hQsub : Q.toSet ⊆ unitSquare) :
    Tendsto (fun n : ℕ ↦
        (∫ x : Fin n → Plane, tspCostFinIn Q.halfOpen n x
            ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) / Real.sqrt (n : ℝ))
      atTop (𝓝 (tspBeta * Q.area)) := by
  set p : ℝ := Q.w ^ 2
  have hp_pos : 0 < p := sq_pos_of_pos hw
  have hp_le1 : p ≤ 1 := by
    have hvol_Q : volume Q.halfOpen = ENNReal.ofReal p := by
      rw [Rect.volume_halfOpen, Rect.area_eq, ← hsq, ← sq]
    have hle : volume Q.halfOpen ≤ volume unitSquare :=
      measure_mono (Set.Subset.trans Q.halfOpen_subset_toSet hQsub)
    rw [hvol_Q, volume_unitSquare, ← ENNReal.ofReal_one] at hle
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
  have harea : Q.area = Q.w * Q.w := by rw [Rect.area_eq, ← hsq]
  -- Show `Q.w * tspMean ⌊p * n⌋₊ / √n → tspBeta * Q.area`.
  have hmain : Tendsto (fun n : ℕ ↦ Q.w * tspMean ⌊p * (n : ℝ)⌋₊ / Real.sqrt (n : ℝ))
      atTop (𝓝 (tspBeta * Q.area)) := by
    have hfl_top : Tendsto (fun n : ℕ ↦ ⌊p * (n : ℝ)⌋₊) atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun K ↦ Filter.eventually_atTop.mpr
        ⟨⌈((K : ℝ) + 1) / p⌉₊, fun n hn ↦ ?_⟩
      refine Nat.le_floor ?_
      have h1 : ((K : ℝ) + 1) / p ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
      have h2 := (div_le_iff₀ hp_pos).mp h1
      linarith
    have h1 := tendsto_tspMean_div_sqrt.comp hfl_top
    have hrat : Tendsto (fun n : ℕ ↦ Real.sqrt (⌊p * (n : ℝ)⌋₊ : ℝ) / Real.sqrt (n : ℝ))
        atTop (𝓝 Q.w) := by
      have hinside : Tendsto (fun n : ℕ ↦ (⌊p * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 p) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun n : ℕ ↦ p - 1 / (n : ℝ)) (h := fun _ : ℕ ↦ p) ?_ tendsto_const_nhds ?_ ?_
        · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using (tendsto_const_nhds (x := p)).sub h0
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hlt := Nat.lt_floor_add_one (p * (n : ℝ))
          rw [le_div_iff₀ hn_pos]
          have hmul : (p - 1 / (n : ℝ)) * (n : ℝ) = p * (n : ℝ) - 1 := by
            field_simp [hn_pos.ne']
          linarith
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          rw [div_le_iff₀ hn_pos]
          exact Nat.floor_le (by positivity)
      have hsq_lim := (Real.continuous_sqrt.tendsto p).comp hinside
      have hsq_p : Real.sqrt p = Q.w := Real.sqrt_sq (le_of_lt hw)
      rw [hsq_p] at hsq_lim
      refine hsq_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      exact Real.sqrt_div (Nat.cast_nonneg _) _
    have hprod := (tendsto_const_nhds (x := Q.w)).mul (h1.mul hrat)
    have hval : Q.w * (tspBeta * Q.w) = tspBeta * Q.area := by rw [harea]; ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [hfl_top.eventually_ge_atTop 1] with n hfl1
    have hsq_fl : Real.sqrt (⌊p * (n : ℝ)⌋₊ : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hfl1)).ne'
    dsimp only [Function.comp_def]
    field_simp [hsq_fl]
  -- Show binomial fluctuation error `|E[L_Q(n)] - Q.w * tspMean ⌊p n⌋₊| / √n → 0`.
  have herr : Tendsto (fun n : ℕ ↦
        ((∫ x : Fin n → Plane, tspCostFinIn Q.halfOpen n x
            ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) / Real.sqrt (n : ℝ)) -
        Q.w * tspMean ⌊p * (n : ℝ)⌋₊ / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ Q.w * (6 * Real.sqrt (Real.sqrt (n : ℝ)) + 16) / Real.sqrt (n : ℝ)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsq2_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsq_pos
      set k₀ := ⌊p * (n : ℝ)⌋₊
      have hk₀_diff : |(k₀ : ℝ) - p * (n : ℝ)| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [Nat.lt_floor_add_one (p * (n : ℝ))],
          by linarith [Nat.floor_le (show 0 ≤ p * (n : ℝ) by positivity)]⟩
      let w : ℕ → ℝ := fun r ↦ (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)
      have hw_nn : ∀ r, 0 ≤ w r := fun r ↦ by
        dsimp only [w]
        have : 0 ≤ 1 - p := by linarith
        positivity
      have hw_sum1 : ∑ r ∈ Finset.range (n + 1), w r = 1 := binom_sum_one p n
      have hvar_k₀ : ∑ r ∈ Finset.range (n + 1), ((r : ℝ) - (k₀ : ℝ)) ^ 2 * w r ≤
          2 * (n : ℝ) + 2 := by
        have hpt : ∀ r ∈ Finset.range (n + 1), ((r : ℝ) - (k₀ : ℝ)) ^ 2 * w r ≤
            (2 * ((r : ℝ) - (n : ℝ) * p) ^ 2 + 2) * w r := fun r _ ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (hw_nn r)
          have hsq1 : ((k₀ : ℝ) - p * (n : ℝ)) ^ 2 ≤ 1 := by
            have hab := abs_le.mp hk₀_diff
            nlinarith
          have htri : ((r : ℝ) - (k₀ : ℝ)) ^ 2 ≤
              2 * ((r : ℝ) - (n : ℝ) * p) ^ 2 + 2 * ((k₀ : ℝ) - p * (n : ℝ)) ^ 2 := by
            nlinarith [sq_nonneg (((r : ℝ) - (n : ℝ) * p) + ((k₀ : ℝ) - p * (n : ℝ)))]
          linarith
        calc ∑ r ∈ Finset.range (n + 1), ((r : ℝ) - (k₀ : ℝ)) ^ 2 * w r
            ≤ ∑ r ∈ Finset.range (n + 1), (2 * ((r : ℝ) - (n : ℝ) * p) ^ 2 + 2) * w r :=
              Finset.sum_le_sum hpt
          _ = 2 * (∑ r ∈ Finset.range (n + 1), ((r : ℝ) - (n : ℝ) * p) ^ 2 * w r) +
                2 * (∑ r ∈ Finset.range (n + 1), w r) := by
              simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = 2 * ((n : ℝ) * p * (1 - p)) + 2 := by
              rw [binom_sum_sq_sub, hw_sum1, mul_one]
          _ ≤ 2 * (n : ℝ) + 2 := by
              have hpp : p * (1 - p) ≤ 1 := by nlinarith
              nlinarith
      -- Apply the double AM-GM inequality pointwise on `|tspMean r - tspMean k₀|`.
      set a : ℝ := 3 / (4 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))
      set b : ℝ := 3 * (Real.sqrt (n : ℝ) / (4 * Real.sqrt (Real.sqrt (n : ℝ))) +
        Real.sqrt (Real.sqrt (n : ℝ)) / 2) + 10
      have hpt_abs : ∀ r ∈ Finset.range (n + 1),
          |tspMean r - tspMean k₀| ≤ a * ((r : ℝ) - (k₀ : ℝ)) ^ 2 + b := fun r _ ↦ by
        have h1 := abs_tspMean_sub_le r k₀
        have h2 : |(r : ℝ) - (k₀ : ℝ)| ≤
            ((r : ℝ) - (k₀ : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) / 2 := by
          have ha : 0 ≤ (|(r : ℝ) - (k₀ : ℝ)| - Real.sqrt (n : ℝ)) ^ 2 := sq_nonneg _
          rw [sub_sq, sq_abs, Real.sq_sqrt (le_of_lt hn_pos)] at ha
          rw [show ((r : ℝ) - (k₀ : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) / 2 =
              (((r : ℝ) - (k₀ : ℝ)) ^ 2 + (n : ℝ)) / (2 * Real.sqrt (n : ℝ)) by
            have hms := Real.mul_self_sqrt (le_of_lt hn_pos)
            field_simp [hsq_pos.ne']; nlinarith [hms], le_div_iff₀ (by positivity)]
          linarith
        have h3 : Real.sqrt |(r : ℝ) - (k₀ : ℝ)| ≤
            |(r : ℝ) - (k₀ : ℝ)| / (2 * Real.sqrt (Real.sqrt (n : ℝ))) +
              Real.sqrt (Real.sqrt (n : ℝ)) / 2 := by
          have ha : 0 ≤ (Real.sqrt |(r : ℝ) - (k₀ : ℝ)| - Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 :=
            sq_nonneg _
          rw [sub_sq, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (le_of_lt hsq_pos)] at ha
          rw [show |(r : ℝ) - (k₀ : ℝ)| / (2 * Real.sqrt (Real.sqrt (n : ℝ))) +
                Real.sqrt (Real.sqrt (n : ℝ)) / 2 =
              (|(r : ℝ) - (k₀ : ℝ)| + Real.sqrt (n : ℝ)) / (2 * Real.sqrt (Real.sqrt (n : ℝ))) by
            have hms := Real.mul_self_sqrt (le_of_lt hsq_pos)
            field_simp [hsq2_pos.ne']; nlinarith [hms], le_div_iff₀ (by positivity)]
          linarith
        have h4 : |(r : ℝ) - (k₀ : ℝ)| / (2 * Real.sqrt (Real.sqrt (n : ℝ))) ≤
            (((r : ℝ) - (k₀ : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) / 2) /
              (2 * Real.sqrt (Real.sqrt (n : ℝ))) :=
          div_le_div_of_nonneg_right h2 (by positivity)
        have hlin : 3 * ((((r : ℝ) - (k₀ : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) +
              Real.sqrt (n : ℝ) / 2) / (2 * Real.sqrt (Real.sqrt (n : ℝ))) +
              Real.sqrt (Real.sqrt (n : ℝ)) / 2) + 10 =
            a * ((r : ℝ) - (k₀ : ℝ)) ^ 2 + b := by
          dsimp only [a, b]; field_simp [hsq_pos.ne', hsq2_pos.ne']; ring
        linarith
      have habs_sum : |∑ r ∈ Finset.range (n + 1), w r * tspMean r - tspMean k₀| ≤
          6 * Real.sqrt (Real.sqrt (n : ℝ)) + 16 := by
        have hrewrite : ∑ r ∈ Finset.range (n + 1), w r * tspMean r - tspMean k₀ =
            ∑ r ∈ Finset.range (n + 1), w r * (tspMean r - tspMean k₀) := by
          have : tspMean k₀ = ∑ r ∈ Finset.range (n + 1), w r * tspMean k₀ := by
            rw [← Finset.sum_mul, hw_sum1, one_mul]
          conv_lhs => rw [this]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hrewrite]
        calc |∑ r ∈ Finset.range (n + 1), w r * (tspMean r - tspMean k₀)|
            ≤ ∑ r ∈ Finset.range (n + 1), |w r * (tspMean r - tspMean k₀)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r ∈ Finset.range (n + 1), w r * |tspMean r - tspMean k₀| := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw_nn r)]
          _ ≤ ∑ r ∈ Finset.range (n + 1), w r * (a * ((r : ℝ) - (k₀ : ℝ)) ^ 2 + b) :=
              Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hpt_abs r hr) (hw_nn r)
          _ = a * (∑ r ∈ Finset.range (n + 1), ((r : ℝ) - (k₀ : ℝ)) ^ 2 * w r) + b := by
              have hexp : ∀ r ∈ Finset.range (n + 1),
                  w r * (a * ((r : ℝ) - (k₀ : ℝ)) ^ 2 + b) =
                    a * (((r : ℝ) - (k₀ : ℝ)) ^ 2 * w r) + b * w r := fun _ _ ↦ by ring
              rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, hw_sum1, mul_one]
          _ ≤ a * (2 * (n : ℝ) + 2) + b := by
              have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
              nlinarith
          _ ≤ 6 * Real.sqrt (Real.sqrt (n : ℝ)) + 16 := by
              have h1 : a * (n : ℝ) + b = 3 * Real.sqrt (Real.sqrt (n : ℝ)) + 10 := by
                dsimp only [a, b]
                have hs1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                  Real.mul_self_sqrt (le_of_lt hn_pos)
                have hs2 : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) =
                    Real.sqrt (n : ℝ) := Real.mul_self_sqrt (le_of_lt hsq_pos)
                field_simp [hsq_pos.ne', hsq2_pos.ne']
                nlinarith [hs1, hs2]
              have h2 : a * (n : ℝ) = (3 / 4) * Real.sqrt (Real.sqrt (n : ℝ)) := by
                dsimp only [a]
                have hs1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                  Real.mul_self_sqrt (le_of_lt hn_pos)
                have hs2 : Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) =
                    Real.sqrt (n : ℝ) := Real.mul_self_sqrt (le_of_lt hsq_pos)
                field_simp [hsq_pos.ne', hsq2_pos.ne']
                nlinarith [hs1, hs2]
              have h3 : 2 * a ≤ 6 := by
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                have hsq1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [Real.one_le_sqrt]; exact hn1
                have hsq2 : 1 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
                  rw [Real.one_le_sqrt]; exact hsq1
                have hden : 1 ≤ 4 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
                  nlinarith
                have ha_le : a ≤ 3 := by
                  dsimp only [a]; rw [div_le_iff₀ (by positivity)]; linarith
                linarith
              nlinarith
      rw [Real.norm_eq_abs, integral_tspCostFinIn_square hsq hw hQsub n, ← sub_div, ← mul_sub,
        abs_div, abs_mul, abs_of_pos hw, abs_of_pos hsq_pos]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left habs_sum (le_of_lt hw)) (le_of_lt hsq_pos)
    · have h1 : Tendsto (fun n : ℕ ↦ 6 * Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ))
          atTop (𝓝 0) := by
        have heq : ∀ᶠ n : ℕ in atTop,
            6 * Real.sqrt (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) =
              6 / Real.sqrt (Real.sqrt (n : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
          have hsq2_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsq_pos
          field_simp [hsq_pos.ne', hsq2_pos.ne']
          rw [Real.sq_sqrt (le_of_lt hsq_pos)]
        refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
        exact tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      have h2 : Tendsto (fun n : ℕ ↦ (16 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h3 := (tendsto_const_nhds (x := Q.w)).mul (h1.add h2)
      simp only [add_zero, mul_zero] at h3
      refine h3.congr fun n ↦ by ring
  simpa [sub_add_cancel] using herr.add hmain

end BinomialSquareMean

section SteeleVarianceBound

/-- On a probability space, the variance of a bounded measurable function is at most the mean
squared deviation from any constant `c`. -/
private theorem evariance_le_lintegral_sq_sub_const {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {h : α → ℝ} (hm : Measurable h)
    {B : ℝ} (hB : ∀ y, |h y| ≤ B) (c : ℝ) :
    evariance h μ ≤ ∫⁻ y, ENNReal.ofReal ((h y - c) ^ 2) ∂μ := by
  have hint_h : Integrable h μ :=
    Integrable.of_bound hm.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hB y)
  have hint_sq1 : Integrable (fun y ↦ (h y - μ[h]) ^ 2) μ :=
    Integrable.of_bound ((hm.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((B + |μ[h]|) ^ 2) (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have : |h y - μ[h]| ≤ B + |μ[h]| :=
          le_trans (abs_sub _ _) (add_le_add (hB y) le_rfl)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2)
  have hint_sq2 : Integrable (fun y ↦ (h y - c) ^ 2) μ :=
    Integrable.of_bound ((hm.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((B + |c|) ^ 2) (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have : |h y - c| ≤ B + |c| :=
          le_trans (abs_sub _ _) (add_le_add (hB y) le_rfl)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2)
  have hle : ∫ y, (h y - μ[h]) ^ 2 ∂μ ≤ ∫ y, (h y - c) ^ 2 ∂μ := by
    have hident : (fun y ↦ (h y - c) ^ 2) =
        fun y ↦ (h y - μ[h]) ^ 2 + (2 * (μ[h] - c)) * (h y - μ[h]) + (μ[h] - c) ^ 2 := by
      ext y; ring
    have hmean0 : ∫ y, (h y - μ[h]) ∂μ = 0 := by
      rw [integral_sub hint_h (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    have hcross : Integrable (fun y ↦ (2 * (μ[h] - c)) * (h y - μ[h])) μ :=
      (hint_h.sub (integrable_const _)).const_mul _
    have h12 : Integrable (fun y ↦ (h y - μ[h]) ^ 2 + (2 * (μ[h] - c)) * (h y - μ[h])) μ :=
      hint_sq1.add hcross
    rw [hident, integral_add h12 (integrable_const _),
      integral_add hint_sq1 hcross,
      integral_const_mul, hmean0, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    linarith [sq_nonneg (μ[h] - c)]
  rw [evariance_eq_lintegral_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hint_sq1
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hint_sq2
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

/-- Inside any half-open square `Q` (`Q.w = Q.h > 0`), for `y ∈ Q.halfOpen` and `0 < u < 8 Q.w²`,
there exists a half-open sub-square `B ⊆ Q.halfOpen` of side `√u / 6` whose every point `z`
satisfies `2 * dist y z < √u`. -/
private theorem exists_subsquare_in_halfOpen {Q : Rect} (hsq : Q.w = Q.h)
    {y : Plane} (hy : y ∈ Q.halfOpen) {u : ℝ} (hu : 0 < u) (hu_lt : u < 8 * Q.w ^ 2) :
    ∃ B : Rect, B.w = Real.sqrt u / 6 ∧ B.h = Real.sqrt u / 6 ∧
      B.halfOpen ⊆ Q.halfOpen ∧ ∀ z ∈ B.halfOpen, 2 * dist y z < Real.sqrt u := by
  set δ : ℝ := Real.sqrt u / 6
  have hsq_u : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : 2 * δ < Q.w := by
    have h1 : Real.sqrt u < 3 * Q.w := by
      have h9 : u < (3 * Q.w) ^ 2 := by nlinarith [sq_nonneg Q.w]
      have hqw_nn : 0 ≤ 3 * Q.w := by
        have := Q.hw; positivity
      calc Real.sqrt u < Real.sqrt ((3 * Q.w) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hu) h9
        _ = 3 * Q.w := Real.sqrt_sq hqw_nn
    dsimp only [δ]; linarith
  let bx : ℝ := if y 0 + δ ≤ Q.x0 + Q.w then y 0 else y 0 - δ
  let by_ : ℝ := if y 1 + δ ≤ Q.y0 + Q.h then y 1 else y 1 - δ
  refine ⟨⟨bx, δ, by_, δ, le_of_lt hδ_pos, le_of_lt hδ_pos⟩, rfl, rfl, ?_, ?_⟩
  · intro z hz
    rw [Rect.mem_halfOpen_iff] at hy hz ⊢
    dsimp only at hz
    have hx_sub : Set.Ico bx (bx + δ) ⊆ Set.Ico Q.x0 (Q.x0 + Q.w) := by
      dsimp only [bx]; split_ifs with h1
      · exact fun t ht ↦ ⟨le_trans hy.1.1 ht.1, lt_of_lt_of_le ht.2 h1⟩
      · push Not at h1
        exact fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hy.1.2]⟩
    have hy_sub : Set.Ico by_ (by_ + δ) ⊆ Set.Ico Q.y0 (Q.y0 + Q.h) := by
      dsimp only [by_]; split_ifs with h1
      · exact fun t ht ↦ ⟨le_trans hy.2.1 ht.1, lt_of_lt_of_le ht.2 h1⟩
      · push Not at h1
        exact fun t ht ↦ ⟨by linarith [ht.1, hsq], by linarith [ht.2, hy.2.2]⟩
    exact ⟨hx_sub hz.1, hy_sub hz.2⟩
  · intro z hz
    rw [Rect.mem_halfOpen_iff] at hz
    dsimp only at hz
    have hdx : |y 0 - z 0| ≤ δ := by
      dsimp only [bx] at hz
      split_ifs at hz <;> rw [abs_le] <;> constructor <;> linarith [hz.1.1, hz.1.2]
    have hdy : |y 1 - z 1| ≤ δ := by
      dsimp only [by_] at hz
      split_ifs at hz <;> rw [abs_le] <;> constructor <;> linarith [hz.2.1, hz.2.2]
    have hdist : dist y z ≤ 2 * δ := by linarith [dist_plane_le_l1 y z]
    dsimp only [δ] at hdist
    linarith

/-- Exact `lintegral` of `exp (-c * u)` on `(0, ∞)`. -/
private theorem lintegral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * u))) = ENNReal.ofReal (1 / c) := by
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-(c * u))) (Set.Ioi 0) := by
    have := integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
    simpa [neg_mul] using this
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ le_of_lt (Real.exp_pos _))]
  congr 1
  have hgam := integral_exp_neg_mul_rpow (p := 1) (b := c) zero_lt_one hc
  simp only [Real.rpow_one, div_one, neg_mul] at hgam
  have hG : Real.Gamma (1 + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG, mul_one, Real.rpow_neg_one, ← one_div] at hgam
  exact hgam

/-- Steele's Efron–Stein uniform variance bound: for any square `Q ⊆ [0, 1]²` and `n ≥ 2`,
the variance of `tspCostFinIn Q.halfOpen n` under i.i.d. uniform draws on `[0, 1]²` is at most
`72`. -/
theorem evariance_tspCostFinIn_square_le {Q : Rect} (hsq : Q.w = Q.h)
    (hQsub : Q.toSet ⊆ unitSquare) {n : ℕ} (hn : 2 ≤ n) :
    evariance (tspCostFinIn Q.halfOpen n)
        (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) ≤
      ENNReal.ofReal 72 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let μ : Measure Plane := uniformMeasure unitSquare
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure_unitSquare
  let π : Measure (Fin (m + 2) → Plane) := Measure.pi (fun _ : Fin (m + 2) ↦ μ)
  have hπ_prob : IsProbabilityMeasure π := inferInstance
  have hQhalf_sub : Q.halfOpen ⊆ unitSquare := Set.Subset.trans Q.halfOpen_subset_toSet hQsub
  have hef := TauCeti.Probability.efronStein (fun _ : Fin (m + 2) ↦ μ)
    (measurable_tspCostFinIn Q.measurableSet_halfOpen (m + 2))
    (memLp_two_tspCostFinIn Q.measurableSet_halfOpen hQhalf_sub (m + 2))
  -- Bound each coordinate's conditional variance term by `36 / (m + 1)`.
  have hcoord : ∀ i : Fin (m + 2),
      ∫⁻ x, evariance (fun y ↦ tspCostFinIn Q.halfOpen (m + 2) (Function.update x i y)) μ ∂π ≤
        ENNReal.ofReal (36 / ((m + 1 : ℕ) : ℝ)) := by
    intro i
    classical
    let g : (Fin (m + 2) → Plane) → ℝ := fun x ↦
      tspCostFinIn Q.halfOpen (m + 1) (x ∘ i.succAbove)
    have hg_eq : ∀ x : Fin (m + 2) → Plane,
        g x = tspCost (((Finset.univ.erase i).image x).filter (· ∈ Q.halfOpen)) := fun x ↦ by
      dsimp only [g]; rw [tspCostFinIn_eq]
      congr 2; ext p
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
        Function.comp_apply]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨i.succAbove k, Fin.succAbove_ne i k, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
        exact ⟨k, by rw [hk]⟩
    let Δ : (Fin (m + 2) → Plane) → Plane → ℝ := fun x y ↦
      tspCostFinIn Q.halfOpen (m + 2) (Function.update x i y) - g x
    have hΔ_meas_joint : Measurable (Function.uncurry Δ) := by
      have hm1 : Measurable (fun p : (Fin (m + 2) → Plane) × Plane ↦
          tspCostFinIn Q.halfOpen (m + 2) (Function.update p.1 i p.2)) :=
        (measurable_tspCostFinIn Q.measurableSet_halfOpen (m + 2)).comp measurable_update'
      have hm2 : Measurable (fun p : (Fin (m + 2) → Plane) × Plane ↦ g p.1) := by
        change Measurable ((tspCostFinIn Q.halfOpen (m + 1) ∘
            fun (x : Fin (m + 2) → Plane) (k : Fin (m + 1)) ↦ x (i.succAbove k)) ∘ Prod.fst)
        exact ((measurable_tspCostFinIn Q.measurableSet_halfOpen (m + 1)).comp
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (i.succAbove k))).comp measurable_fst
      exact hm1.sub hm2
    have hΔ_nn : ∀ x y, 0 ≤ Δ x y := fun x y ↦ by
      classical
      dsimp only [Δ]; rw [tspCostFinIn_eq, hg_eq]
      refine sub_nonneg.mpr (tspCost_mono fun p hp ↦ ?_)
      rw [Finset.mem_filter] at hp ⊢
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp.1
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩, hp.2⟩
      exact Function.update_of_ne hne y x
    have hΔ_out : ∀ x y, y ∉ Q.halfOpen → Δ x y = 0 := fun x y hy ↦ by
      classical
      dsimp only [Δ]; rw [tspCostFinIn_eq, hg_eq]
      have hset : (Finset.univ.image (Function.update x i y)).filter (· ∈ Q.halfOpen) =
          ((Finset.univ.erase i).image x).filter (· ∈ Q.halfOpen) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
          true_and, and_true]
        constructor
        · rintro ⟨⟨j, rfl⟩, hp⟩
          by_cases hji : j = i
          · rw [hji, Function.update_self] at hp; exact (hy hp).elim
          · rw [Function.update_of_ne hji] at hp ⊢; exact ⟨⟨j, hji, rfl⟩, hp⟩
        · rintro ⟨⟨j, hji, rfl⟩, hp⟩
          exact ⟨⟨j, Function.update_of_ne hji y x⟩, hp⟩
      rw [hset, sub_self]
    have hΔ_le_dist : ∀ x y, y ∈ Q.halfOpen →
        ∀ j : Fin (m + 2), j ≠ i → x j ∈ Q.halfOpen → Δ x y ≤ 2 * dist y (x j) := by
      classical
      intro x y hy j hji hxj
      dsimp only [Δ]; rw [tspCostFinIn_eq, hg_eq]
      set S := ((Finset.univ.erase i).image x).filter (· ∈ Q.halfOpen)
      have hset : (Finset.univ.image (Function.update x i y)).filter (· ∈ Q.halfOpen) =
          insert y S := by
        ext p
        simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true]
        constructor
        · rintro ⟨⟨k, rfl⟩, hp⟩
          by_cases hki : k = i
          · left; rw [hki, Function.update_self]
          · right; rw [Function.update_of_ne hki] at hp ⊢; exact ⟨⟨k, hki, rfl⟩, hp⟩
        · rintro (hp | ⟨⟨k, hki, rfl⟩, hp⟩)
          · rw [hp]; exact ⟨⟨i, Function.update_self i y x⟩, hy⟩
          · exact ⟨⟨k, Function.update_of_ne hki y x⟩, hp⟩
      rw [hset]
      have hxjS : x j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩, hxj⟩
      linarith [tspCost_insert_le (p := y) hxjS]
    have hΔ_empty : ∀ x y, y ∈ Q.halfOpen →
        (∀ j : Fin (m + 2), j ≠ i → x j ∉ Q.halfOpen) → Δ x y = 0 := by
      classical
      intro x y hy hemp
      dsimp only [Δ]; rw [tspCostFinIn_eq, hg_eq]
      have hS_emp : ((Finset.univ.erase i).image x).filter (· ∈ Q.halfOpen) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp.1
        exact hemp j (Finset.mem_erase.mp hj).1 hp.2
      have hset : (Finset.univ.image (Function.update x i y)).filter (· ∈ Q.halfOpen) = {y} := by
        ext p
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨k, rfl⟩, hp⟩
          by_cases hki : k = i
          · rw [hki, Function.update_self]
          · rw [Function.update_of_ne hki] at hp
            exact (hemp k hki hp).elim
        · rintro hp; rw [hp]; exact ⟨⟨i, Function.update_self i y x⟩, hy⟩
      rw [hS_emp, hset, tspCost_singleton, tspCost_empty, sub_self]
    -- Apply `evariance_le_lintegral_sq_sub_const` and Tonelli.
    have hstep1 : ∫⁻ x, evariance (fun y ↦ tspCostFinIn Q.halfOpen (m + 2)
            (Function.update x i y)) μ ∂π ≤
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((Δ x y) ^ 2) ∂μ ∂π := by
      refine lintegral_mono fun x ↦ ?_
      exact evariance_le_lintegral_sq_sub_const
        ((measurable_tspCostFinIn Q.measurableSet_halfOpen (m + 2)).comp (measurable_update x))
        (fun y ↦ by
          rw [Function.comp_apply, abs_of_nonneg (tspCostFinIn_nonneg _ _ _)]
          exact tspCostFinIn_le_of_subset_unitSquare hQhalf_sub _ _) (g x)
    have hswap : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((Δ x y) ^ 2) ∂μ ∂π =
        ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((Δ x y) ^ 2) ∂π ∂μ :=
      lintegral_lintegral_swap
        (ENNReal.measurable_ofReal.comp (hΔ_meas_joint.pow_const 2)).aemeasurable
    -- Bound the inner `x`-lintegral for each fixed `y : Plane`.
    have hinner : ∀ y : Plane,
        ∫⁻ x, ENNReal.ofReal ((Δ x y) ^ 2) ∂π ≤ ENNReal.ofReal (36 / ((m + 1 : ℕ) : ℝ)) := by
      intro y
      by_cases hy : y ∈ Q.halfOpen
      · have hΔy_meas : Measurable (fun x ↦ (Δ x y) ^ 2) :=
          (hΔ_meas_joint.comp (measurable_id.prodMk measurable_const)).pow_const 2
        rw [lintegral_eq_lintegral_meas_lt π (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          hΔy_meas.aemeasurable]
        have htail : ∀ u ∈ Set.Ioi (0 : ℝ),
            π { x | u < (Δ x y) ^ 2 } ≤
              ENNReal.ofReal (Real.exp (-((((m + 1 : ℕ) : ℝ) / 36) * u))) := by
          intro u hu
          rw [Set.mem_Ioi] at hu
          by_cases hu_big : 8 * Q.w ^ 2 ≤ u
          · have hemp : { x | u < (Δ x y) ^ 2 } = ∅ := by
              refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
              rw [Set.mem_ofPred_eq] at hx
              by_cases hex : ∃ j : Fin (m + 2), j ≠ i ∧ x j ∈ Q.halfOpen
              · obtain ⟨j, hji, hxj⟩ := hex
                have hle := hΔ_le_dist x y hy j hji hxj
                have hdyz : dist y (x j) ^ 2 < 2 * Q.w ^ 2 := by
                  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
                  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
                  rw [Rect.mem_halfOpen_iff] at hy hxj
                  have h0 : |y 0 - x j 0| < Q.w :=
                    abs_lt.mpr ⟨by linarith [hy.1.1, hxj.1.2], by linarith [hy.1.2, hxj.1.1]⟩
                  have h1 : |y 1 - x j 1| < Q.w :=
                    abs_lt.mpr ⟨by linarith [hy.2.1, hxj.2.2, hsq],
                      by linarith [hy.2.2, hxj.2.1, hsq]⟩
                  have h0s : (y 0 - x j 0) ^ 2 < Q.w ^ 2 := by
                    simpa [sq_abs] using pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
                  have h1s : (y 1 - x j 1) ^ 2 < Q.w ^ 2 := by
                    simpa [sq_abs] using pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
                  linarith
                have hsq_le : (Δ x y) ^ 2 ≤ (2 * dist y (x j)) ^ 2 :=
                  pow_le_pow_left₀ (hΔ_nn x y) hle 2
                linarith
              · push Not at hex
                rw [hΔ_empty x y hy hex, zero_pow two_ne_zero] at hx
                linarith
            rw [hemp, measure_empty]; exact zero_le
          · push Not at hu_big
            obtain ⟨B, hBw, hBh, hBsub, hBdist⟩ := exists_subsquare_in_halfOpen hsq hy hu hu_big
            have hsub_miss : { x | u < (Δ x y) ^ 2 } ⊆
                ((Finset.univ.erase i : Finset (Fin (m + 2))) : Set (Fin (m + 2))).pi
                  (fun _ ↦ B.halfOpenᶜ) := by
              intro x hx j hj
              rw [Finset.mem_coe, Finset.mem_erase] at hj
              intro hxj
              have hle := hΔ_le_dist x y hy j hj.1 (hBsub hxj)
              have hlt := hBdist (x j) hxj
              have hΔlt : Δ x y < Real.sqrt u := lt_of_le_of_lt hle hlt
              have hsq_lt : (Δ x y) ^ 2 < u := by
                calc (Δ x y) ^ 2 < (Real.sqrt u) ^ 2 :=
                      pow_lt_pow_left₀ hΔlt (hΔ_nn x y) (by norm_num)
                  _ = u := Real.sq_sqrt (le_of_lt hu)
              exact not_lt_of_gt hsq_lt hx
            have hvol_B : μ B.halfOpen = ENNReal.ofReal (u / 36) := by
              dsimp only [μ]
              rw [uniformMeasure_unitSquare, Measure.restrict_apply B.measurableSet_halfOpen,
                Set.inter_eq_left.mpr (Set.Subset.trans hBsub hQhalf_sub),
                Rect.volume_halfOpen, Rect.area_eq, hBw, hBh]
              congr 1
              calc Real.sqrt u / 6 * (Real.sqrt u / 6)
                  = (Real.sqrt u * Real.sqrt u) / 36 := by ring
                _ = u / 36 := by rw [Real.mul_self_sqrt (le_of_lt hu)]
            have hμ_Bc : μ B.halfOpenᶜ = ENNReal.ofReal (1 - u / 36) := by
              rw [measure_compl B.measurableSet_halfOpen (measure_ne_top μ _), measure_univ, hvol_B,
                ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
            have h1sub_nn : 0 ≤ 1 - u / 36 := by
              have hle_u : volume Q.halfOpen ≤ volume unitSquare := measure_mono hQhalf_sub
              rw [Rect.volume_halfOpen, Rect.area_eq, ← hsq, ← sq, volume_unitSquare,
                ← ENNReal.ofReal_one] at hle_u
              have hw1 : Q.w ^ 2 ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_u
              linarith
            calc π { x | u < (Δ x y) ^ 2 }
                ≤ π (((Finset.univ.erase i : Finset (Fin (m + 2))) : Set (Fin (m + 2))).pi
                      (fun _ ↦ B.halfOpenᶜ)) := measure_mono hsub_miss
              _ = ∏ _j ∈ Finset.univ.erase i, μ B.halfOpenᶜ :=
                  Measure.pi_pi_finset (fun _ ↦ μ) (fun _ ↦ B.halfOpenᶜ) (Finset.univ.erase i)
              _ = ENNReal.ofReal ((1 - u / 36) ^ (m + 1)) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                    Finset.card_fin, hμ_Bc, ← ENNReal.ofReal_pow h1sub_nn]
                  rfl
              _ ≤ ENNReal.ofReal (Real.exp (-((((m + 1 : ℕ) : ℝ) / 36) * u))) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hexp1 : 1 - u / 36 ≤ Real.exp (-(u / 36)) := by
                    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(u / 36))
                  calc (1 - u / 36) ^ (m + 1)
                      ≤ (Real.exp (-(u / 36))) ^ (m + 1) := pow_le_pow_left₀ h1sub_nn hexp1 _
                    _ = Real.exp (((m + 1 : ℕ) : ℝ) * (-(u / 36))) := (Real.exp_nat_mul _ _).symm
                    _ = Real.exp (-((((m + 1 : ℕ) : ℝ) / 36) * u)) := by congr 1; ring
        calc ∫⁻ u in Set.Ioi (0 : ℝ), π { x | u < (Δ x y) ^ 2 }
            ≤ ∫⁻ u in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (Real.exp (-((((m + 1 : ℕ) : ℝ) / 36) * u))) :=
              setLIntegral_mono' measurableSet_Ioi htail
          _ = ENNReal.ofReal (1 / (((m + 1 : ℕ) : ℝ) / 36)) :=
              lintegral_exp_neg_mul_Ioi (by positivity)
          _ = ENNReal.ofReal (36 / ((m + 1 : ℕ) : ℝ)) := by congr 1; ring
      · have hzero : (fun x ↦ ENNReal.ofReal ((Δ x y) ^ 2)) = fun _ ↦ 0 := by
          ext x; rw [hΔ_out x y hy]; simp
        rw [hzero, lintegral_zero]; exact zero_le
    calc ∫⁻ x, evariance (fun y ↦ tspCostFinIn Q.halfOpen (m + 2) (Function.update x i y)) μ ∂π
        ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((Δ x y) ^ 2) ∂π ∂μ := hswap ▸ hstep1
      _ ≤ ∫⁻ _y, ENNReal.ofReal (36 / ((m + 1 : ℕ) : ℝ)) ∂μ := lintegral_mono hinner
      _ = ENNReal.ofReal (36 / ((m + 1 : ℕ) : ℝ)) := by simp
  calc evariance (tspCostFinIn Q.halfOpen (m + 2)) π
      ≤ ∑ i : Fin (m + 2), ∫⁻ x,
          evariance (fun y ↦ tspCostFinIn Q.halfOpen (m + 2) (Function.update x i y)) μ ∂π := hef
    _ ≤ ∑ _i : Fin (m + 2), ENNReal.ofReal (36 / ((m + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ENNReal.ofReal (((m + 2 : ℕ) : ℝ) * (36 / ((m + 1 : ℕ) : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal 72 := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        push_cast; linarith

end SteeleVarianceBound

section AlmostSureSquares

/-- Joint law of the first `n` coordinates of an `IsUniformIID` sequence on `[0, 1]²`. -/
private theorem sample_fin_law_unitSquare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) (n : ℕ) :
    AEMeasurable (fun ω (i : Fin n) ↦ X i.val ω) P ∧
      P.map (fun ω (i : Fin n) ↦ X i.val ω) =
        Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) := by
  rw [isUniformIID_iff] at hX
  obtain ⟨_, hInd, hLaw⟩ := hX
  have hmeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ X i.val ω) P := fun i ↦ (hLaw i.val).aemeasurable
  have hmap : P.map (fun ω (i : Fin n) ↦ X i.val ω) =
      Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) := by
    have hInd_fin : iIndepFun (fun (i : Fin n) ω ↦ X i.val ω) P :=
      hInd.precomp Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hInd_fin]
    congr 1; funext i
    exact (hLaw i.val).map_eq
  exact ⟨aemeasurable_pi_iff.mpr hmeas, hmap⟩

/-- Almost-sure Beardwood–Halton–Hammersley convergence on any half-open square `Q ⊆ [0, 1]²`:
`tspCost ((sampleFinset X n ω).filter (· ∈ Q.halfOpen)) / √n → tspBeta * Q.area` a.s. -/
theorem tspCost_square_subset_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {Q : Rect} (hsq : Q.w = Q.h) (hw : 0 < Q.w) (hQsub : Q.toSet ⊆ unitSquare) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
          tspCost (@Finset.filter Plane (· ∈ Q.halfOpen) (Classical.decPred _)
            (sampleFinset X n ω)) /
            Real.sqrt (n : ℝ))
        atTop (𝓝 (tspBeta * Q.area)) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have hQhalf_sub : Q.halfOpen ⊆ unitSquare := Set.Subset.trans Q.halfOpen_subset_toSet hQsub
  let μ : Measure Plane := uniformMeasure unitSquare
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure_unitSquare
  let L : ℕ → Ω → ℝ := fun n ω ↦
    tspCost ((sampleFinset X n ω).filter (· ∈ Q.halfOpen))
  have hL_eq : ∀ (n : ℕ) (ω : Ω), L n ω = tspCostFinIn Q.halfOpen n (fun i : Fin n ↦ X i.val ω)
    := fun n ω ↦ by
    dsimp only [L]; rw [tspCostFinIn_eq, sampleFinset_eq_image_fin]
  let meanQ : ℕ → ℝ := fun n ↦
    ∫ x : Fin n → Plane, tspCostFinIn Q.halfOpen n x ∂Measure.pi (fun _ : Fin n ↦ μ)
  -- Step 1: Along `n = k²`, prove `|L (k²) ω - meanQ (k²)| / k → 0` a.s. via Borel–Cantelli.
  have hsubseq_eps : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |L (k ^ 2) ω - meanQ (k ^ 2)| < (1 / ((m + 1 : ℕ) : ℝ)) * (k : ℝ) := by
    intro m
    set ε : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hε_pos : 0 < ε := by positivity
    let bad : ℕ → Set Ω := fun k ↦
      if k < 2 then ∅ else { ω | ε * (k : ℝ) ≤ |L (k ^ 2) ω - meanQ (k ^ 2)| }
    have hbad_le : ∀ k : ℕ, P (bad k) ≤ ENNReal.ofReal (72 / ε ^ 2) *
        ENNReal.ofReal (1 / (k : ℝ) ^ 2) := by
      intro k
      by_cases hk : k < 2
      · dsimp only [bad]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim, measure_empty]
        exact zero_le
      · push Not at hk
        have hnot : ¬ k < 2 := not_lt.mpr hk
        simp only [bad, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
        obtain ⟨haem, hmap⟩ := sample_fin_law_unitSquare hX (k ^ 2)
        have hS_meas : MeasurableSet
            { x : Fin (k ^ 2) → Plane | ε * (k : ℝ) ≤ |tspCostFinIn Q.halfOpen (k ^ 2) x -
              meanQ (k ^ 2)| } := by
          refine measurableSet_le measurable_const ?_
          exact continuous_abs.measurable.comp
            ((measurable_tspCostFinIn Q.measurableSet_halfOpen (k ^ 2)).sub measurable_const)
        have hpre : { ω | ε * (k : ℝ) ≤ |L (k ^ 2) ω - meanQ (k ^ 2)| } =
            (fun ω (i : Fin (k ^ 2)) ↦ X i.val ω) ⁻¹'
              { x : Fin (k ^ 2) → Plane | ε * (k : ℝ) ≤
                |tspCostFinIn Q.halfOpen (k ^ 2) x - meanQ (k ^ 2)| } := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hL_eq]
        rw [hpre, ← Measure.map_apply_of_aemeasurable haem hS_meas, hmap]
        let c : ℝ≥0 := ⟨ε * (k : ℝ), by positivity⟩
        have hc_ne : c ≠ 0 := by
          intro h0
          have : (c : ℝ) = 0 := congrArg NNReal.toReal h0
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hpos : 0 < ε * (k : ℝ) := mul_pos hε_pos hk_pos
          exact hpos.ne' this
        have hcheb := ProbabilityTheory.meas_ge_le_evariance_div_sq
          (X := tspCostFinIn Q.halfOpen (k ^ 2))
          (μ := Measure.pi (fun _ : Fin (k ^ 2) ↦ μ))
          (measurable_tspCostFinIn Q.measurableSet_halfOpen (k ^ 2)).aestronglyMeasurable hc_ne
        have hk2_ge : 2 ≤ k ^ 2 := by nlinarith
        have hvar := evariance_tspCostFinIn_square_le hsq hQsub hk2_ge
        have hc_coe : (c : ℝ) = ε * (k : ℝ) := rfl
        have hc2_eq : (c : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((ε * (k : ℝ)) ^ 2) := by
          rw [← ENNReal.coe_pow, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]
          congr 1
        calc Measure.pi (fun _ : Fin (k ^ 2) ↦ μ)
              { x | ε * (k : ℝ) ≤ |tspCostFinIn Q.halfOpen (k ^ 2) x - meanQ (k ^ 2)| }
            ≤ evariance (tspCostFinIn Q.halfOpen (k ^ 2))
                (Measure.pi (fun _ : Fin (k ^ 2) ↦ μ)) / (c : ℝ≥0∞) ^ 2 := by
              simpa [meanQ, hc_coe] using hcheb
          _ ≤ ENNReal.ofReal 72 / ENNReal.ofReal ((ε * (k : ℝ)) ^ 2) := by
              rw [hc2_eq]; exact ENNReal.div_le_div_right hvar _
          _ = ENNReal.ofReal (72 / ε ^ 2) * ENNReal.ofReal (1 / (k : ℝ) ^ 2) := by
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
              rw [← ENNReal.ofReal_div_of_pos (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hε_pos.ne', hk_pos.ne']
    have hsum_ne_top : (∑' k : ℕ, P (bad k)) ≠ ∞ := by
      have hsumm : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have hle : ∑' k : ℕ, P (bad k) ≤
          ENNReal.ofReal (72 / ε ^ 2) * ∑' k : ℕ, ENNReal.ofReal (1 / (k : ℝ) ^ 2) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_le_tsum hbad_le
      refine ne_top_of_le_ne_top ?_ hle
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    filter_upwards [hω, Filter.eventually_ge_atTop 2] with k hk_not hk2
    have hnot : ¬ k < 2 := not_lt.mpr hk2
    dsimp only [bad] at hk_not
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, Set.mem_ofPred_eq, not_le] at hk_not
    exact hk_not
  -- Combine across all `m : ℕ` to get `L (k²) ω / k → tspBeta * Q.area` a.s.
  have hsubseq_lim : ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ L (k ^ 2) ω / (k : ℝ)) atTop (𝓝 (tspBeta * Q.area)) := by
    have hmean_k2 : Tendsto (fun k : ℕ ↦ meanQ (k ^ 2) / (k : ℝ))
        atTop (𝓝 (tspBeta * Q.area)) := by
      have hsq_top : Tendsto (fun k : ℕ ↦ k ^ 2) atTop atTop :=
        Filter.tendsto_atTop_mono (fun k ↦ Nat.le_self_pow two_ne_zero k) tendsto_id
      have h1 := (tendsto_integral_tspCostFinIn_square_div_sqrt hsq hw hQsub).comp hsq_top
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k _
      dsimp only [Function.comp_def, meanQ]
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)]
    filter_upwards [ae_all_iff.mpr hsubseq_eps] with ω hω
    have hdiff : Tendsto (fun k : ℕ ↦ L (k ^ 2) ω / (k : ℝ) - meanQ (k ^ 2) / (k : ℝ))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine Filter.eventually_atTop.mp ?_
      filter_upwards [hω m, Filter.eventually_ge_atTop 1] with k hk hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hk_pos]
      have h1 : |L (k ^ 2) ω - meanQ (k ^ 2)| / (k : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hk_pos]; exact hk
      push_cast at h1
      exact lt_trans h1 hm
    simpa [sub_add_cancel] using hdiff.add hmean_k2
  -- Step 2: Squeeze all `n` between `k²` and `(k + 1)²` via monotonicity of `L`.
  filter_upwards [hsubseq_lim] with ω hω
  have hlo : Tendsto (fun n : ℕ ↦ L ((Nat.sqrt n) ^ 2) ω / Real.sqrt (n : ℝ))
      atTop (𝓝 (tspBeta * Q.area)) := by
    have hsq_top : Tendsto Nat.sqrt atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun K ↦ Filter.eventually_atTop.mpr
        ⟨K ^ 2, fun n hn ↦ by
          rw [Nat.le_sqrt]; simpa [sq] using hn⟩
    have h1 := hω.comp hsq_top
    have hrat : Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ 1 - 1 / Real.sqrt (n : ℝ)) (h := fun _ : ℕ ↦ (1 : ℝ))
        ?_ tendsto_const_nhds ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        have hlt : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) + 1 := by
          have hnat : n < (Nat.sqrt n + 1) ^ 2 := by
            simpa [sq] using Nat.lt_succ_sqrt n
          have hR : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by exact_mod_cast hnat
          calc Real.sqrt (n : ℝ) < Real.sqrt (((Nat.sqrt n : ℝ) + 1) ^ 2) :=
                Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hR
            _ = (Nat.sqrt n : ℝ) + 1 := Real.sqrt_sq (by positivity)
        rw [le_div_iff₀ hsq_pos]
        have : (1 - 1 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) - 1 := by
          field_simp [hsq_pos.ne']
        linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        rw [div_le_one hsq_pos]
        have hnat : (Nat.sqrt n) ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
        have hR : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnat
        calc (Nat.sqrt n : ℝ) = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) :=
              (Real.sqrt_sq (Nat.cast_nonneg _)).symm
          _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hR
    have hprod := h1.mul hrat
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hsq_top.eventually_ge_atTop 1] with n hn1
    have hpos : (Nat.sqrt n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
    dsimp only [Function.comp_def]
    field_simp [hpos]
  have hhi : Tendsto (fun n : ℕ ↦ L ((Nat.sqrt n + 1) ^ 2) ω / Real.sqrt (n : ℝ))
      atTop (𝓝 (tspBeta * Q.area)) := by
    have hsq1_top : Tendsto (fun n : ℕ ↦ Nat.sqrt n + 1) atTop atTop := by
      refine Filter.tendsto_atTop.mpr fun K ↦ Filter.eventually_atTop.mpr
        ⟨K ^ 2, fun n hn ↦ by
          have : K ≤ Nat.sqrt n := by rw [Nat.le_sqrt]; simpa [sq] using hn
          omega⟩
    have h1 := hω.comp hsq1_top
    have hrat : Tendsto (fun n : ℕ ↦ ((Nat.sqrt n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ))
        atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ : ℕ ↦ (1 : ℝ)) (h := fun n : ℕ ↦ 1 + 1 / Real.sqrt (n : ℝ))
        tendsto_const_nhds ?_ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        rw [one_le_div hsq_pos]
        have hnat : n ≤ (Nat.sqrt n + 1) ^ 2 := le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt n)
        have hR : (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt (((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hR
          _ = ((Nat.sqrt n + 1 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
        have hnat : (Nat.sqrt n) ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
        have hR : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          calc (Nat.sqrt n : ℝ) = Real.sqrt ((Nat.sqrt n : ℝ) ^ 2) :=
                (Real.sqrt_sq (Nat.cast_nonneg _)).symm
            _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnat)
        rw [div_le_iff₀ hsq_pos]
        have : (1 + 1 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) + 1 := by
          field_simp [hsq_pos.ne']
        push_cast; linarith
    have hprod := h1.mul hrat
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hpos : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    field_simp [hpos]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact tspCost_mono (Finset.filter_subset_filter _
      (sampleFinset_mono X (by simpa [sq] using Nat.sqrt_le n) ω))
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact tspCost_mono (Finset.filter_subset_filter _
      (sampleFinset_mono X (le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt n)) ω))

/-- Almost-sure Beardwood–Halton–Hammersley theorem on `[0, 1]²`:
`tspCost (sampleFinset X n ω) / √n → tspBeta` almost surely. -/
theorem tspCost_unitSquare_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ tspCost (sampleFinset X n ω) / Real.sqrt (n : ℝ))
        atTop (𝓝 tspBeta) := by
  classical
  let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
  have hu_sub : uRect.toSet ⊆ unitSquare := fun p hp ↦ by
    rw [Rect.mem_toSet_iff] at hp; rw [mem_unitSquare_iff]; simpa [uRect] using hp
  have hu_area : uRect.area = 1 := by rw [Rect.area_eq]; simp [uRect]
  have hae_half : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ uRect.halfOpen := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hLaw := (isUniformIID_iff.mp hX).2.2 i
    rw [ae_iff]
    change P (X i ⁻¹' uRect.halfOpenᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable uRect.measurableSet_halfOpen.compl,
      hLaw.map_eq, uniformMeasure_unitSquare,
      Measure.restrict_apply uRect.measurableSet_halfOpen.compl]
    have hvol_u : volume uRect.halfOpen = 1 := by rw [Rect.volume_halfOpen, hu_area]; simp
    have hdiff : uRect.halfOpenᶜ ∩ unitSquare = uRect.toSet \ uRect.halfOpen := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, mem_unitSquare_iff,
        Rect.mem_toSet_iff, uRect, zero_add]; tauto
    rw [hdiff, measure_sdiff uRect.halfOpen_subset_toSet
      uRect.measurableSet_halfOpen.nullMeasurableSet
      (by rw [hvol_u]; exact ENNReal.one_ne_top), uRect.volume_toSet, uRect.volume_halfOpen,
      tsub_self]
  filter_upwards [tspCost_square_subset_tendsto_ae hX (Q := uRect) rfl zero_lt_one hu_sub,
    hae_half] with ω hω hmem
  rw [hu_area, mul_one] at hω
  refine hω.congr fun n ↦ ?_
  classical
  congr 2
  refine Finset.filter_true_of_mem fun p hp ↦ ?_
  obtain ⟨i, _, rfl⟩ := mem_sampleFinset_iff.mp hp
  exact hmem i

end AlmostSureSquares

end Papers.arxiv_2109_06958
