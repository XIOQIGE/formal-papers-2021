module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Stegehuis, Lotte Weedage, "Degree
   distributions in AB random geometric graphs", arXiv:2104.03711,
   https://arxiv.org/abs/2104.03711, DOI: https://doi.org/10.1016/j.physa.2021.126460. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import Papers.arxiv_2104_03711.PoissonOneDim

import PaperLib.Probability.PointProcess.CountingIntensity.Survival
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Canonical 1D Renewal Realization and Direct Spatial Palm Theorem on `PointConfig ℝ`

Canonical bi-infinite exponential-spacing realization, joint intended-domain inhabitation, and
direct spatial Palm Voronoi area and compound Poisson–Erlang degree theorems on `PointConfig ℝ`.

## Main declarations

- `biInfiniteRenewalSeq`,
  `biInfiniteRenewalSeq_sub_pred`,
  `iIndepFun_biInfiniteRenewalSeq_sub`,
  `hasLaw_biInfiniteRenewalSeq_sub`,
  `exists_one_dim_poisson_abDegree_model`.
- `hasLaw_voronoiAreaLe_palm_one_dim`,
  `hasLaw_abDegree_palm_one_dim`,
  `prob_abDegree_palm_one_dim_eq`.

## Source correspondence

- `main.tex` (`arXiv:2104.03711v1`,
  1-dimensional case, `main.tex:385–419`):
  - `\label{thm:1dpois}`, `\label{eq:thm1dpoisson}` (`main.tex:394–409, 413`):
    `hasLaw_voronoiAreaLe_palm_one_dim`.
  - `\label{th:1dpoisson}`, `\label{eq:1dpoisson}`
    (`main.tex:385–391, 412–419`): `hasLaw_abDegree_palm_one_dim`, `prob_abDegree_palm_one_dim_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03711

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

/-! ### 4. Canonical Bi-Infinite Construction and Direct Spatial Palm Theorem on `PointConfig ℝ` -/
section CanonicalBiInfinite

/-- Canonical bi-infinite renewal sequence starting at $x_0$ with step sequence
$d : \mathbb{Z} \to \mathbb{R}$: $B_m = x_0 + \sum_{j = 1}^m d_j$ for $m \ge 0$ and
$B_m = x_0 - \sum_{j = m + 1}^0 d_j$ for $m < 0$. -/
def biInfiniteRenewalSeq (x₀ : ℝ) (d : ℤ → ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m then x₀ + ∑ j ∈ Finset.Icc 1 m, d j else x₀ - ∑ j ∈ Finset.Icc (m + 1) 0, d j

lemma biInfiniteRenewalSeq_def (x₀ : ℝ) (d : ℤ → ℝ) (m : ℤ) :
    biInfiniteRenewalSeq x₀ d m =
      if 0 ≤ m then x₀ + ∑ j ∈ Finset.Icc 1 m, d j
      else x₀ - ∑ j ∈ Finset.Icc (m + 1) 0, d j := by rfl

@[simp, grind =]
lemma biInfiniteRenewalSeq_zero (x₀ : ℝ) (d : ℤ → ℝ) : biInfiniteRenewalSeq x₀ d 0 = x₀ := by
  simp [biInfiniteRenewalSeq_def]

/-- Every consecutive difference of `biInfiniteRenewalSeq x₀ d` recovers $d_m$. -/
@[simp, grind =]
theorem biInfiniteRenewalSeq_sub_pred (x₀ : ℝ) (d : ℤ → ℝ) (m : ℤ) :
    biInfiniteRenewalSeq x₀ d m - biInfiniteRenewalSeq x₀ d (m - 1) = d m := by
  rw [biInfiniteRenewalSeq_def, biInfiniteRenewalSeq_def]
  rcases lt_trichotomy m 0 with hm_lt | rfl | hm_pos
  · rw [ite_eq_right hm_lt.not_ge, ite_eq_right (by omega : ¬ (0 : ℤ) ≤ m - 1)]
    have hsplit : Finset.Icc (m - 1 + 1) 0 = insert m (Finset.Icc (m + 1) 0) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; ring
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega : ¬ (0 : ℤ) ≤ 0 - 1)]
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 : ℤ) ≤ 0), Finset.sum_empty, add_zero]
    rw [show (0 : ℤ) - 1 + 1 = 0 by ring, Finset.Icc_self, Finset.sum_singleton]; ring
  · rw [ite_eq_left hm_pos.le, ite_eq_left (by omega : (0 : ℤ) ≤ m - 1)]
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; ring

/-- Measurability of each coordinate of `biInfiniteRenewalSeq x₀ · m` on `ℤ → ℝ`. -/
@[fun_prop]
theorem measurable_biInfiniteRenewalSeq (x₀ : ℝ) (m : ℤ) :
    Measurable (fun d : ℤ → ℝ ↦ biInfiniteRenewalSeq x₀ d m) := by
  simp only [biInfiniteRenewalSeq_def]
  by_cases hm : 0 ≤ m <;> simp only [hm, ↓reduceIte]
  · exact measurable_const.add (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  · exact measurable_const.sub (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

/-- Mutual independence of the consecutive differences of `biInfiniteRenewalSeq x₀` under the
product exponential measure `Measure.infinitePi (fun _ : ℤ ↦ expMeasure lam_B)`. -/
theorem iIndepFun_biInfiniteRenewalSeq_sub (x₀ : ℝ) {lam_B : ℝ} (hlam : 0 < lam_B) :
    iIndepFun
      (fun m (d : ℤ → ℝ) ↦ biInfiniteRenewalSeq x₀ d m - biInfiniteRenewalSeq x₀ d (m - 1))
      (Measure.infinitePi (fun _ : ℤ ↦ expMeasure lam_B)) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  simpa only [biInfiniteRenewalSeq_sub_pred] using
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ expMeasure lam_B) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)

/-- Each consecutive difference of `biInfiniteRenewalSeq x₀` has law `expMeasure lam_B` under
`Measure.infinitePi (fun _ : ℤ ↦ expMeasure lam_B)`. -/
theorem hasLaw_biInfiniteRenewalSeq_sub (x₀ : ℝ) {lam_B : ℝ} (hlam : 0 < lam_B) (m : ℤ) :
    HasLaw
      (fun d : ℤ → ℝ ↦ biInfiniteRenewalSeq x₀ d m - biInfiniteRenewalSeq x₀ d (m - 1))
      (expMeasure lam_B) (Measure.infinitePi (fun _ : ℤ ↦ expMeasure lam_B)) := by
  have _ := isProbabilityMeasure_expMeasure hlam
  refine ⟨by fun_prop, ?_⟩
  simp_rw [biInfiniteRenewalSeq_sub_pred]; exact Measure.infinitePi_map_eval _ m

/-- Concrete joint intended-domain inhabitation witness ($\lambda_A = 2$, $\lambda_B = 1$,
$k = 3$): the canonical bi-infinite exponential-spacing model together with
`(ENNReal.ofReal 2 • volume).poissonLaw` simultaneously satisfies every hypothesis and yields
`NegativeBinomial(6, 1/2)`. -/
theorem exists_one_dim_poisson_abDegree_model :
    ∃ (Ω_A Ω_B : Type) (_ : MeasurableSpace Ω_A) (_ : MeasurableSpace Ω_B)
      (P_A : Measure Ω_A) (P_B : Measure Ω_B) (N_A : Ω_A → Measure ℝ) (B : ℤ → Ω_B → ℝ),
      TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal 2 • volume) ∧
      (∀ m : ℤ, Measurable (B m)) ∧
      iIndepFun (fun m ω ↦ B m ω - B (m - 1) ω) P_B ∧
      (∀ m : ℤ, HasLaw (fun ω ↦ B m ω - B (m - 1) ω) (expMeasure 1) P_B) ∧
      HasLaw (fun p : Ω_A × Ω_B ↦ abDegree N_A (Set.range fun m ↦ B m p.2) 3 (B 0 p.2) p.1)
        (TauCeti.Probability.negativeBinomialMeasure 6 (1 / 2)) (P_A.prod P_B) := by
  let P_A := poissonConfigMeasure (2 : ℝ≥0) (volume : Measure ℝ)
  let P_B := Measure.infinitePi (fun _ : ℤ ↦ expMeasure (1 : ℝ))
  let N_A : PointConfig ℝ → Measure ℝ := PointConfig.toMeasure
  let B : ℤ → (ℤ → ℝ) → ℝ := fun m d ↦ biInfiniteRenewalSeq 0 d m
  have hΛ : ((2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℝ) = ENNReal.ofReal 2 • volume := by
    simp [ENNReal.ofReal_ofNat]
  have hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal 2 • volume) := by
    rw [← hΛ]; exact isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 2 volume
  have hB : ∀ m : ℤ, Measurable (B m) := fun m ↦ measurable_biInfiniteRenewalSeq 0 m
  have hind := iIndepFun_biInfiniteRenewalSeq_sub 0 one_pos
  have hlaw := hasLaw_biInfiniteRenewalSeq_sub 0 one_pos
  refine ⟨PointConfig ℝ, ℤ → ℝ, inferInstance, inferInstance, P_A, P_B, N_A, B,
    hN, hB, hind, hlaw, ?_⟩
  have hdeg := hasLaw_abDegree_one_dim_poisson hN (by norm_num) one_pos hB hind hlaw 0
    (k := 3) (by decide)
  convert hdeg using 2 <;> norm_num

end CanonicalBiInfinite

section SpatialPalmOneDim

private noncomputable def shiftHalfLineNNReal (left : Bool) (x₀ : ℝ) (μ : Measure ℝ) :
    Measure ℝ≥0 :=
  ((μ.restrict (if left then Set.Iio x₀ else Set.Ioi x₀)).map
    (fun x ↦ if left then x₀ - x else x - x₀)).map Real.toNNReal

private lemma measurable_shiftHalfLineNNReal (left : Bool) (x₀ : ℝ) :
    Measurable (shiftHalfLineNNReal left x₀) := by
  refine (Measure.measurable_map _ measurable_real_toNNReal).comp
    ((Measure.measurable_map _ ?_).comp (Measure.measurable_measure.2 fun s hs ↦ ?_))
  · cases left <;> dsimp <;> fun_prop
  · cases left <;> dsimp <;>
      simpa only [Measure.restrict_apply hs] using Measure.measurable_coe
        (hs.inter (by first | exact measurableSet_Iio | exact measurableSet_Ioi))

private lemma shiftHalfLineNNReal_Iio_eq (x₀ : ℝ) (μ : Measure ℝ) :
    shiftHalfLineNNReal true x₀ (μ.restrict (Set.Iio x₀)) =
      shiftHalfLineNNReal true x₀ μ := by
  simp [shiftHalfLineNNReal, Measure.restrict_restrict measurableSet_Iio]

private lemma shiftHalfLineNNReal_Ioi_eq (x₀ : ℝ) (μ : Measure ℝ) :
    shiftHalfLineNNReal false x₀ (μ.restrict (Set.Ioi x₀)) =
      shiftHalfLineNNReal false x₀ μ := by
  simp [shiftHalfLineNNReal, Measure.restrict_restrict measurableSet_Ioi]

private lemma map_toNNReal_map_halfLine_volume (left : Bool) (x₀ : ℝ) :
    (((volume : Measure ℝ).restrict (if left then Set.Iio x₀ else Set.Ioi x₀)).map
      (fun x ↦ if left then x₀ - x else x - x₀)).map Real.toNNReal = TauCeti.nnvolume := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  apply he.map_injective
  rw [Measure.map_map he.measurable measurable_real_toNNReal, TauCeti.map_coe_nnvolume]
  let f : ℝ → ℝ := fun x ↦ if left then x₀ - x else x - x₀
  have hf : Measurable f := by cases left <;> dsimp [f] <;> fun_prop
  have hS : MeasurableSet (if left then Set.Iio x₀ else Set.Ioi x₀) := by
    cases left <;> dsimp <;> first | exact measurableSet_Iio | exact measurableSet_Ioi
  have hsub : Measure.map (NNReal.toReal ∘ Real.toNNReal)
      (((volume : Measure ℝ).restrict (if left then Set.Iio x₀ else Set.Ioi x₀)).map f) =
      ((volume : Measure ℝ).restrict (if left then Set.Iio x₀ else Set.Ioi x₀)).map f := by
    conv_rhs => rw [← Measure.map_id
      (μ := ((volume : Measure ℝ).restrict (if left then Set.Iio x₀ else Set.Ioi x₀)).map f)]
    refine Measure.map_congr ?_
    change (fun y : ℝ ↦ (NNReal.toReal ∘ Real.toNNReal) y) =ᵐ[_] fun y ↦ id y
    refine (ae_map_iff hf.aemeasurable
      (measurableSet_eq_fun (NNReal.continuous_coe.measurable.comp measurable_real_toNNReal)
        measurable_id)).2 (ae_restrict_of_forall_mem hS fun x hx ↦ ?_)
    cases left <;> dsimp [f] at hx ⊢ <;> exact Real.coe_toNNReal _ (by linarith [hx.out])
  rw [hsub]; ext s hs
  rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs), Measure.restrict_apply hs]
  have hmp : MeasurePreserving f (volume : Measure ℝ) volume := by
    cases left
    · dsimp [f]
      simpa only [sub_eq_add_neg] using MeasureTheory.measurePreserving_add_right volume (-x₀)
    · dsimp [f]
      rw [show (fun x : ℝ ↦ x₀ - x) = (fun x : ℝ ↦ x₀ + x) ∘ Neg.neg from
        funext fun x ↦ sub_eq_add_neg x₀ x]
      exact (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) x₀).comp
        ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩
  have hpre : f ⁻¹' s ∩ (if left then Set.Iio x₀ else Set.Ioi x₀) = f ⁻¹' (s ∩ Set.Ioi 0) := by
    cases left <;> ext x <;> simp [f]
  have hinv := hmp.measure_preimage (hs.inter (measurableSet_Ioi (a := (0 : ℝ)))).nullMeasurableSet
  rw [hpre, hinv, show s ∩ Set.Ioi 0 = (s ∩ Set.Ici 0) \ {0} by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_sdiff, Set.mem_Ici,
      Set.mem_singleton_iff, lt_iff_le_and_ne, ne_comm]; tauto]
  exact measure_sdiff_null (by simp)

private lemma isPoissonRandomMeasure_shiftHalfLineNNReal {lam_B : ℝ} (left : Bool) (x₀ : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure
      (poissonConfigMeasure (Real.toNNReal lam_B) (volume : Measure ℝ))
      (fun ω : PointConfig ℝ ↦ shiftHalfLineNNReal left x₀ ω.toMeasure)
      ((Real.toNNReal lam_B : ℝ≥0∞) • TauCeti.nnvolume) := by
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (Real.toNNReal lam_B)
    (volume : Measure ℝ)
  have hf : Measurable (fun x : ℝ ↦ if left then x₀ - x else x - x₀) := by
    cases left <;> dsimp <;> fun_prop
  have hS : MeasurableSet (if left then Set.Iio x₀ else Set.Ioi x₀) := by
    cases left <;> dsimp <;> first | exact measurableSet_Iio | exact measurableSet_Ioi
  have hres := ((hprm.restrict hS).map hf).map measurable_real_toNNReal
  have hΛ : Measure.map Real.toNNReal (Measure.map (fun x : ℝ ↦ if left then x₀ - x else x - x₀)
      (((Real.toNNReal lam_B : ℝ≥0∞) • (volume : Measure ℝ)).restrict
        (if left then Set.Iio x₀ else Set.Ioi x₀))) =
      (Real.toNNReal lam_B : ℝ≥0∞) • TauCeti.nnvolume := by
    rw [Measure.restrict_smul,
      Measure.map_smul (c := (Real.toNNReal lam_B : ℝ≥0∞)) hf.aemeasurable,
      Measure.map_smul (c := (Real.toNNReal lam_B : ℝ≥0∞)) measurable_real_toNNReal.aemeasurable,
      map_toNNReal_map_halfLine_volume]
  have hres' : TauCeti.Probability.IsPoissonRandomMeasure
      (poissonConfigMeasure (Real.toNNReal lam_B) (volume : Measure ℝ))
      (fun ω : PointConfig ℝ ↦ shiftHalfLineNNReal left x₀ ω.toMeasure) _ :=
    hres.congr ((measurable_shiftHalfLineNNReal left x₀).comp PointConfig.measurable_toMeasure)
      (ae_of_all _ fun _ ↦ rfl)
  exact hΛ ▸ hres'

private lemma indepFun_shiftLeft_shiftRight {lam_B : ℝ} (x₀ : ℝ) :
    IndepFun
      (fun ω : PointConfig ℝ ↦ shiftHalfLineNNReal true x₀ ω.toMeasure)
      (fun ω : PointConfig ℝ ↦ shiftHalfLineNNReal false x₀ ω.toMeasure)
      (poissonConfigMeasure (Real.toNNReal lam_B) (volume : Measure ℝ)) := by
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure (Real.toNNReal lam_B)
    (volume : Measure ℝ)
  have hdisj : Disjoint (Set.Iio x₀) (Set.Ioi x₀) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1 h2
  have hcomp := (hprm.indepFun_restrict measurableSet_Iio measurableSet_Ioi hdisj).comp
    (measurable_shiftHalfLineNNReal true x₀) (measurable_shiftHalfLineNNReal false x₀)
  simpa only [Function.comp_def, shiftHalfLineNNReal_Iio_eq, shiftHalfLineNNReal_Ioi_eq] using hcomp

private lemma shiftHalfLineNNReal_Iic_eq (left : Bool) (x₀ : ℝ) (ω : PointConfig ℝ) (r : ℝ≥0) :
    shiftHalfLineNNReal left x₀ ω.toMeasure (Set.Iic r) =
      ((ω.pts ∩ (if left then Set.Ico (x₀ - (r : ℝ)) x₀
        else Set.Ioc x₀ (x₀ + (r : ℝ)))).encard : ℝ≥0∞) := by
  dsimp only [shiftHalfLineNNReal]
  have hf : Measurable (fun x : ℝ ↦ if left then x₀ - x else x - x₀) := by
    cases left <;> dsimp <;> fun_prop
  have hS : MeasurableSet (if left then Set.Iio x₀ else Set.Ioi x₀) := by
    cases left <;> dsimp <;> first | exact measurableSet_Iio | exact measurableSet_Ioi
  have hm := hf (measurable_real_toNNReal (measurableSet_Iic (a := r)))
  rw [Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    Measure.map_apply hf (measurable_real_toNNReal measurableSet_Iic),
    Measure.restrict_apply hm, ω.toMeasure_apply (hm.inter hS)]
  congr 2; cases left <;> ext x <;>
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Real.toNNReal_le_iff_le_coe,
      Set.mem_Iio, Set.mem_Ioi, Set.mem_Ico, Set.mem_Ioc, ite_true, ite_false,
      Bool.false_eq_true] <;>
    constructor <;> rintro ⟨hx, h1, h2⟩ <;> exact ⟨hx, by linarith, by linarith⟩

private lemma isLocallyFinite_shiftHalfLineNNReal (left : Bool) (x₀ : ℝ) (ω : PointConfig ℝ) :
    IsLocallyFiniteMeasure (shiftHalfLineNNReal left x₀ ω.toMeasure) := by
  refine ⟨fun t ↦ ⟨Set.Iio (t + 1), Iio_mem_nhds (lt_add_one t),
    (measure_mono Set.Iio_subset_Iic_self).trans_lt ?_⟩⟩
  rw [shiftHalfLineNNReal_Iic_eq]
  refine ENat.toENNReal_lt_top.2 (Set.encard_lt_top_iff.2 (ω.finite_inter ?_))
  cases left <;> dsimp <;> first | exact Metric.isBounded_Ico _ _ | exact Metric.isBounded_Ioc _ _

private lemma occurrenceTime_shiftHalfLineNNReal_le_iff {left : Bool} {x₀ : ℝ} {ω : PointConfig ℝ}
    (n : ℕ) (r : ℝ≥0) :
    (shiftHalfLineNNReal left x₀ ω.toMeasure).occurrenceTime n ≤ r ↔
      (n + 1 : ℕ∞) ≤ (ω.pts ∩ (if left then Set.Ico (x₀ - (r : ℝ)) x₀
        else Set.Ioc x₀ (x₀ + (r : ℝ)))).encard := by
  have _ := isLocallyFinite_shiftHalfLineNNReal left x₀ ω
  rw [Measure.occurrenceTime_le_iff, shiftHalfLineNNReal_Iic_eq]
  have hfin := ω.finite_inter (show Bornology.IsBounded
      (if left then Set.Ico (x₀ - (r : ℝ)) x₀ else Set.Ioc x₀ (x₀ + (r : ℝ))) from by
    cases left <;> dsimp <;>
      first | exact Metric.isBounded_Ico _ _ | exact Metric.isBounded_Ioc _ _)
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe]; norm_cast

private lemma voronoiCellLe_insertPt_subset_Ioo {x₀ : ℝ} {ω : PointConfig ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hL_fin : (shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1) ≠ ∞)
    (hR_fin : (shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1) ≠ ∞) :
    voronoiCellLe (insert x₀ ω.pts) k x₀ ⊆
      Set.Ioo (x₀ - ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2)
        (x₀ + ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2) := by
  intro y hy; rw [mem_voronoiCellLe_iff, ← Set.encard_ofPred] at hy
  rcases hy with ⟨_, hbis, hcard⟩
  let dL : ℝ≥0 := ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toNNReal
  let dR : ℝ≥0 := ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toNNReal
  have hdL : (dL : ℝ) =
      ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal := rfl
  have hdR : (dR : ℝ) =
      ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal := rfl
  have hL_le := (ENNReal.coe_toNNReal hL_fin).symm.le
  have hR_le := (ENNReal.coe_toNNReal hR_fin).symm.le
  rw [occurrenceTime_shiftHalfLineNNReal_le_iff (k - 1) dL, ite_eq_left rfl] at hL_le
  rw [occurrenceTime_shiftHalfLineNNReal_le_iff (k - 1) dR,
    ite_eq_right Bool.false_ne_true] at hR_le
  have hkn : ((k - 1 : ℕ) : ℕ∞) + 1 = (k : ℕ∞) := by exact_mod_cast Nat.sub_add_cancel hk
  rw [hkn] at hL_le hR_le
  constructor
  · by_contra! hle; rcases hle.lt_or_eq with hlt | heq
    · refine not_le_of_gt hcard (hL_le.trans (Set.encard_le_encard fun b ⟨hbω, _, _⟩ ↦ ?_))
      exact ⟨Or.inr hbω, by rw [Real.dist_eq, Real.dist_eq, ← sq_lt_sq]; nlinarith [hdL]⟩
    · by_cases hxL : x₀ - (dL : ℝ) ∈ ω.pts
      · have hne : x₀ - (dL : ℝ) ≠ x₀ := fun h0 ↦ by
          have hd0 : (dL : ℝ) = 0 := by linarith
          have hsub : ω.pts ∩ Set.Ico (x₀ - (dL : ℝ)) x₀ = ∅ := by
            ext b; simp only [hd0, sub_zero, Set.mem_inter_iff, Set.mem_Ico,
              Set.mem_empty_iff_false, iff_false, not_and]; intro _ h1 h2; linarith
          rw [hsub, Set.encard_empty] at hL_le
          exact absurd (by exact_mod_cast le_zero_iff.1 hL_le) (by omega)
        refine hbis _ (Or.inr hxL) hne ?_
        rw [Real.dist_eq, Real.dist_eq, heq, ← hdL,
          show x₀ - (dL : ℝ) / 2 - (x₀ - (dL : ℝ)) = (dL : ℝ) / 2 by ring,
          show x₀ - (dL : ℝ) / 2 - x₀ = -((dL : ℝ) / 2) by ring, abs_neg]
      · refine not_le_of_gt hcard (hL_le.trans (Set.encard_le_encard fun b ⟨hbω, hb_lo, _⟩ ↦ ?_))
        refine ⟨Or.inr hbω, ?_⟩; rw [Real.dist_eq, Real.dist_eq, ← sq_lt_sq]
        nlinarith [hdL, lt_of_le_of_ne hb_lo fun h ↦ hxL (h ▸ hbω)]
  · by_contra! hge; rcases hge.lt_or_eq with hgt | heq
    · refine not_le_of_gt hcard (hR_le.trans (Set.encard_le_encard fun b ⟨hbω, _, _⟩ ↦ ?_))
      exact ⟨Or.inr hbω, by rw [Real.dist_eq, Real.dist_eq, ← sq_lt_sq]; nlinarith [hdR]⟩
    · by_cases hxR : x₀ + (dR : ℝ) ∈ ω.pts
      · have hne : x₀ + (dR : ℝ) ≠ x₀ := fun h0 ↦ by
          have hd0 : (dR : ℝ) = 0 := by linarith
          have hsub : ω.pts ∩ Set.Ioc x₀ (x₀ + (dR : ℝ)) = ∅ := by
            ext b; simp only [hd0, add_zero, Set.mem_inter_iff, Set.mem_Ioc,
              Set.mem_empty_iff_false, iff_false, not_and]; intro _ h1 h2; linarith
          rw [hsub, Set.encard_empty] at hR_le
          exact absurd (by exact_mod_cast le_zero_iff.1 hR_le) (by omega)
        refine hbis _ (Or.inr hxR) hne ?_
        rw [Real.dist_eq, Real.dist_eq, ← heq, ← hdR,
          show x₀ + (dR : ℝ) / 2 - (x₀ + (dR : ℝ)) = -((dR : ℝ) / 2) by ring,
          show x₀ + (dR : ℝ) / 2 - x₀ = (dR : ℝ) / 2 by ring, abs_neg]
      · refine not_le_of_gt hcard (hR_le.trans (Set.encard_le_encard fun b ⟨hbω, _, hb_hi⟩ ↦ ?_))
        refine ⟨Or.inr hbω, ?_⟩; rw [Real.dist_eq, Real.dist_eq, ← sq_lt_sq]
        nlinarith [hdR, lt_of_le_of_ne hb_hi fun h ↦ hxR (h ▸ hbω)]

private lemma Ioo_sdiff_voronoiCellLe_insertPt_subset {x₀ : ℝ} {ω : PointConfig ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hL_fin : (shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1) ≠ ∞)
    (hR_fin : (shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1) ≠ ∞) :
    Set.Ioo (x₀ - ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2)
        (x₀ + ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2) \
      voronoiCellLe (insert x₀ ω.pts) k x₀ ⊆
      (fun b : ℝ ↦ (b + x₀) / 2) '' (ω.pts ∩
        Set.Ioo (x₀ - ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal)
          (x₀ + ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal)) := by
  let dL : ℝ≥0 := ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toNNReal
  let dR : ℝ≥0 := ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toNNReal
  have hdL : (dL : ℝ) =
      ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal := rfl
  have hdR : (dR : ℝ) =
      ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal := rfl
  have hIoo_lt_L : (ω.pts ∩ Set.Ioo (x₀ - (dL : ℝ)) x₀).encard ≤ ((k - 1 : ℕ) : ℕ∞) := by
    by_contra! hgt
    have hfin := ω.finite_inter (Metric.isBounded_Ioo (x₀ - (dL : ℝ)) x₀)
    have hlt_ncard : k - 1 < (ω.pts ∩ Set.Ioo (x₀ - (dL : ℝ)) x₀).ncard := by
      rw [← hfin.cast_ncard_eq] at hgt; exact_mod_cast hgt
    have hne : (ω.pts ∩ Set.Ioo (x₀ - (dL : ℝ)) x₀).Nonempty := by rw [← Set.ncard_pos hfin]; omega
    set b₀ := hfin.toFinset.min' (hfin.toFinset_nonempty.2 hne)
    have hb₀_min : ∀ b ∈ ω.pts ∩ Set.Ioo (x₀ - (dL : ℝ)) x₀, b₀ ≤ b := fun b hb ↦
      Finset.min'_le _ b (hfin.mem_toFinset.2 hb)
    have hb₀_in : b₀ ∈ ω.pts ∩ Set.Ioo (x₀ - (dL : ℝ)) x₀ :=
      hfin.mem_toFinset.1 (Finset.min'_mem hfin.toFinset (hfin.toFinset_nonempty.2 hne))
    let r₀ : ℝ≥0 := Real.toNNReal (x₀ - b₀)
    have hr₀_coe : (r₀ : ℝ) = x₀ - b₀ := Real.coe_toNNReal _ (sub_nonneg.2 hb₀_in.2.2.le)
    have hr₀_occ : (shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1) ≤ r₀ := by
      rw [occurrenceTime_shiftHalfLineNNReal_le_iff (k - 1) r₀, ite_eq_left rfl]
      have hkn : ((k - 1 : ℕ) : ℕ∞) + 1 ≤ (ω.pts ∩ Set.Ioo (x₀ - (dL : ℝ)) x₀).encard := by
        rw [← hfin.cast_ncard_eq]; exact_mod_cast hlt_ncard
      refine hkn.trans (Set.encard_le_encard fun b hb ↦ ?_)
      have h1 : b₀ ≤ b := hb₀_min b hb; exact ⟨hb.1, by linarith, hb.2.2⟩
    have hle_real := (ENNReal.toReal_le_toReal hL_fin ENNReal.coe_ne_top).2 hr₀_occ
    have hlo : x₀ - (dL : ℝ) < b₀ := hb₀_in.2.1
    simp only [ENNReal.coe_toReal] at hle_real; linarith [hdL, hr₀_coe]
  have hIoo_lt_R : (ω.pts ∩ Set.Ioo x₀ (x₀ + (dR : ℝ))).encard ≤ ((k - 1 : ℕ) : ℕ∞) := by
    by_contra! hgt
    have hfin := ω.finite_inter (Metric.isBounded_Ioo x₀ (x₀ + (dR : ℝ)))
    have hlt_ncard : k - 1 < (ω.pts ∩ Set.Ioo x₀ (x₀ + (dR : ℝ))).ncard := by
      rw [← hfin.cast_ncard_eq] at hgt; exact_mod_cast hgt
    have hne : (ω.pts ∩ Set.Ioo x₀ (x₀ + (dR : ℝ))).Nonempty := by rw [← Set.ncard_pos hfin]; omega
    set b₀ := hfin.toFinset.max' (hfin.toFinset_nonempty.2 hne)
    have hb₀_max : ∀ b ∈ ω.pts ∩ Set.Ioo x₀ (x₀ + (dR : ℝ)), b ≤ b₀ := fun b hb ↦
      Finset.le_max' _ b (hfin.mem_toFinset.2 hb)
    have hb₀_in : b₀ ∈ ω.pts ∩ Set.Ioo x₀ (x₀ + (dR : ℝ)) :=
      hfin.mem_toFinset.1 (Finset.max'_mem hfin.toFinset (hfin.toFinset_nonempty.2 hne))
    let r₀ : ℝ≥0 := Real.toNNReal (b₀ - x₀)
    have hr₀_coe : (r₀ : ℝ) = b₀ - x₀ := Real.coe_toNNReal _ (sub_nonneg.2 hb₀_in.2.1.le)
    have hr₀_occ : (shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1) ≤ r₀ := by
      rw [occurrenceTime_shiftHalfLineNNReal_le_iff (k - 1) r₀, ite_eq_right Bool.false_ne_true]
      have hkn : ((k - 1 : ℕ) : ℕ∞) + 1 ≤ (ω.pts ∩ Set.Ioo x₀ (x₀ + (dR : ℝ))).encard := by
        rw [← hfin.cast_ncard_eq]; exact_mod_cast hlt_ncard
      refine hkn.trans (Set.encard_le_encard fun b hb ↦ ?_)
      have h1 : b ≤ b₀ := hb₀_max b hb; exact ⟨hb.1, hb.2.1, by linarith⟩
    have hle_real := (ENNReal.toReal_le_toReal hR_fin ENNReal.coe_ne_top).2 hr₀_occ
    have hhi : b₀ < x₀ + (dR : ℝ) := hb₀_in.2.2
    simp only [ENNReal.coe_toReal] at hle_real; linarith [hdR, hr₀_coe]
  rintro y ⟨hyIoo, hynot⟩; rw [mem_voronoiCellLe_iff, ← Set.encard_ofPred] at hynot
  have hcard : {b' : ℝ | b' ∈ insert x₀ ω.pts ∧ dist y b' < dist y x₀}.encard < (k : ℕ∞) := by
    rcases le_or_gt y x₀ with hyle | hygt
    · refine (Set.encard_le_encard ?_).trans_lt (hIoo_lt_L.trans_lt (Nat.cast_lt.2 (by omega)))
      rintro b ⟨hb_ins, hdist⟩; rcases hb_ins with rfl | hbω
      · exact False.elim (lt_irrefl _ hdist)
      · rw [Real.dist_eq, Real.dist_eq, ← sq_lt_sq] at hdist
        exact ⟨hbω, by nlinarith [hyIoo.1, hdL], by nlinarith⟩
    · refine (Set.encard_le_encard ?_).trans_lt (hIoo_lt_R.trans_lt (Nat.cast_lt.2 (by omega)))
      rintro b ⟨hb_ins, hdist⟩; rcases hb_ins with rfl | hbω
      · exact False.elim (lt_irrefl _ hdist)
      · rw [Real.dist_eq, Real.dist_eq, ← sq_lt_sq] at hdist
        exact ⟨hbω, by nlinarith, by nlinarith [hyIoo.2, hdR]⟩
  have hnot_bis : ¬ ∀ b' ∈ insert x₀ ω.pts, b' ≠ x₀ → dist y b' ≠ dist y x₀ := fun hbis ↦
    hynot ⟨Or.inl rfl, hbis, hcard⟩
  push Not at hnot_bis; obtain ⟨b, hb_ins, hne, hd⟩ := hnot_bis
  rw [Real.dist_eq, Real.dist_eq, abs_eq_abs] at hd
  have hy_eq : y = (b + x₀) / 2 :=
    hd.elim (fun h ↦ False.elim (hne (by linarith))) (fun h ↦ by linarith)
  refine ⟨b, ⟨hb_ins.resolve_left hne, ?_, ?_⟩, hy_eq.symm⟩ <;>
    linarith [hyIoo.1, hyIoo.2, hdL, hdR]

private lemma voronoiAreaLe_insertPt_ae_eq {lam_B : ℝ} (hlam : 0 < lam_B) (x₀ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    (fun ω : PointConfig ℝ ↦ voronoiAreaLe volume (insert x₀ ω.pts) k x₀)
      =ᵐ[poissonConfigMeasure (Real.toNNReal lam_B) (volume : Measure ℝ)]
      fun ω : PointConfig ℝ ↦
        (1 / 2 : ℝ) * ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal +
          (1 / 2 : ℝ) *
            ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal := by
  have hr : 0 < Real.toNNReal lam_B := Real.toNNReal_pos.2 hlam
  filter_upwards
    [(isPoissonRandomMeasure_shiftHalfLineNNReal (lam_B := lam_B) true x₀)
      |>.ae_forall_occurrenceTime_pos_lt_top hr,
     (isPoissonRandomMeasure_shiftHalfLineNNReal (lam_B := lam_B) false x₀)
      |>.ae_forall_occurrenceTime_pos_lt_top hr] with ω hL hR
  obtain ⟨_, hL_lt⟩ := hL (k - 1); obtain ⟨_, hR_lt⟩ := hR (k - 1)
  have hsdiff_fin := ((ω.finite_inter (Metric.isBounded_Ioo _ _)).image _).subset
    (Ioo_sdiff_voronoiCellLe_insertPt_subset hk hL_lt.ne hR_lt.ne)
  have hae_set : (voronoiCellLe (insert x₀ ω.pts) k x₀ : Set ℝ) =ᵐ[volume]
      Set.Ioo (x₀ - ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2)
        (x₀ + ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2) := by
    rw [Filter.eventuallyEqSet_iff, eventually_iff_exists_mem]
    refine ⟨(Set.Ioo
        (x₀ - ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2)
        (x₀ + ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2) \
        voronoiCellLe (insert x₀ ω.pts) k x₀)ᶜ,
      mem_ae_iff.2 (by rw [compl_compl]; exact hsdiff_fin.measure_zero volume), fun y hy ↦ ?_⟩
    rw [Set.mem_compl_iff, Set.mem_sdiff, not_and] at hy
    exact ⟨fun h ↦ voronoiCellLe_insertPt_subset_Ioo hk hL_lt.ne hR_lt.ne h,
      fun h ↦ by_contra fun hnot ↦ hy h hnot⟩
  have hle_Ioo :
      x₀ - ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2 ≤
        x₀ + ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2 := by
    have _ := ENNReal.toReal_nonneg
      (a := (shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1))
    have _ := ENNReal.toReal_nonneg
      (a := (shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1))
    linarith
  rw [voronoiAreaLe_def, measureReal_congr hae_set,
    Real.volume_real_Ioo_of_le hle_Ioo]; ring

private lemma hasLaw_half_occurrenceTime {lam_B : ℝ} (hlam : 0 < lam_B) (left : Bool) (x₀ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw
      (fun ω : PointConfig ℝ ↦
        (1 / 2 : ℝ) * ((shiftHalfLineNNReal left x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal)
      (gammaMeasure (k : ℝ) (2 * lam_B))
      (poissonConfigMeasure (Real.toNNReal lam_B) (volume : Measure ℝ)) := by
  have hr : 0 < Real.toNNReal lam_B := Real.toNNReal_pos.2 hlam
  have hcoe : ((Real.toNNReal lam_B : ℝ≥0) : ℝ) = lam_B := Real.coe_toNNReal lam_B hlam.le
  have hlaw := (isPoissonRandomMeasure_shiftHalfLineNNReal (lam_B := lam_B) left x₀)
    |>.hasLaw_toReal_occurrenceTime hr (k - 1)
  have hshape : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
  rw [hcoe, hshape] at hlaw
  have hm : HasLaw (fun x : ℝ ↦ (1 / 2 : ℝ) * x)
      ((gammaMeasure (k : ℝ) lam_B).map ((1 / 2 : ℝ) * ·)) (gammaMeasure (k : ℝ) lam_B) :=
    hasLaw_map (by fun_prop)
  rw [TauCeti.Probability.gammaMeasure_map_const_mul (by positivity : (0 : ℝ) < 1 / 2),
    show lam_B / (1 / 2 : ℝ) = 2 * lam_B by ring] at hm
  exact hm.fun_comp hlaw

/-- **Direct spatial Palm Voronoi area theorem on `PointConfig ℝ`.** Under the homogeneous Poisson
point process `poissonConfigMeasure (Real.toNNReal lam_B) volume` ($\lambda_B > 0$), placing a
typical $B$-site at $x_0 \in \mathbb{R}$ (`ω.insertPt x₀`), the cumulative $\le k$-th order Voronoi
area $X_{\le k}(x_0)$ ($k \ge 1$) has law $\mathrm{Erlang}(2k, 2\lambda_B)$. -/
theorem hasLaw_voronoiAreaLe_palm_one_dim {lam_B : ℝ} (hlam : 0 < lam_B) (x₀ : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω : PointConfig ℝ ↦ voronoiAreaLe volume (insert x₀ ω.pts) k x₀)
      (gammaMeasure (2 * (k : ℝ)) (2 * lam_B))
      (poissonConfigMeasure (Real.toNNReal lam_B) volume) := by
  have hind_occ : IndepFun
      (fun ω : PointConfig ℝ ↦
        (1 / 2 : ℝ) * ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal)
      (fun ω : PointConfig ℝ ↦
        (1 / 2 : ℝ) * ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal)
      (poissonConfigMeasure (Real.toNNReal lam_B) volume) :=
    (indepFun_shiftLeft_shiftRight x₀).comp
      ((measurable_const_mul _).comp
        (ENNReal.measurable_toReal.comp (Measure.measurable_occurrenceTime (k - 1))))
      ((measurable_const_mul _).comp
        (ENNReal.measurable_toReal.comp (Measure.measurable_occurrenceTime (k - 1))))
  have hsum := hind_occ.hasLaw_fun_add
    (hasLaw_half_occurrenceTime hlam true x₀ hk) (hasLaw_half_occurrenceTime hlam false x₀ hk)
  rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure (by positivity) (by positivity)
    (by positivity), show (k : ℝ) + (k : ℝ) = 2 * (k : ℝ) by ring] at hsum
  exact hsum.congr (voronoiAreaLe_insertPt_ae_eq hlam x₀ hk)

/-- **Direct spatial Palm degree distribution on `PointConfig ℝ`.** Under the product of an
independent homogeneous Poisson random measure $N_A$ of intensity $\lambda_A \ge 0$ and the
spatial Poisson configuration law `poissonConfigMeasure (Real.toNNReal lam_B) volume`
($\lambda_B > 0$), the $k$-connectivity degree of a typical site $x_0$ (`ω.insertPt x₀`) has law
$\mathrm{NegativeBinomial}(2k, 2\lambda_B / (2\lambda_B + \lambda_A))$. -/
theorem hasLaw_abDegree_palm_one_dim {Ω_A : Type*} [MeasurableSpace Ω_A] {P_A : Measure Ω_A}
    {N_A : Ω_A → Measure ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 ≤ lam_A) (hlam_B : 0 < lam_B) (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun p : Ω_A × PointConfig ℝ ↦ abDegree N_A (insert x₀ p.2.pts) k x₀ p.1)
      (TauCeti.Probability.negativeBinomialMeasure (2 * (k : ℝ))
        (2 * lam_B / (2 * lam_B + lam_A)))
      (P_A.prod (poissonConfigMeasure (Real.toNNReal lam_B) volume)) := by
  let _ : IsProbabilityMeasure P_A := hN.isProbabilityMeasure
  let P_B := poissonConfigMeasure (Real.toNNReal lam_B) (volume : Measure ℝ)
  have hr : 0 < Real.toNNReal lam_B := Real.toNNReal_pos.2 hlam_B
  let L : PointConfig ℝ → ℝ := fun ω ↦
    x₀ - ((shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2
  let R : PointConfig ℝ → ℝ := fun ω ↦
    x₀ + ((shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1)).toReal / 2
  have hL : Measurable L := measurable_const.sub ((ENNReal.measurable_toReal.comp
    ((Measure.measurable_occurrenceTime (k - 1)).comp
      ((measurable_shiftHalfLineNNReal true x₀).comp
        PointConfig.measurable_toMeasure))).div_const 2)
  have hR : Measurable R := measurable_const.add ((ENNReal.measurable_toReal.comp
    ((Measure.measurable_occurrenceTime (k - 1)).comp
      ((measurable_shiftHalfLineNNReal false x₀).comp
        PointConfig.measurable_toMeasure))).div_const 2)
  let V : PointConfig ℝ → Set ℝ := fun ω ↦ Set.Ioo (L ω) (R ω)
  have hX_ae : (fun ω ↦ volume.real (V ω)) =ᵐ[P_B]
      fun ω ↦ voronoiAreaLe volume (insert x₀ ω.pts) k x₀ := by
    filter_upwards [voronoiAreaLe_insertPt_ae_eq hlam_B x₀ hk] with ω hω
    have hLR : L ω ≤ R ω := by
      dsimp only [L, R]
      have _ := ENNReal.toReal_nonneg
        (a := (shiftHalfLineNNReal true x₀ ω.toMeasure).occurrenceTime (k - 1))
      have _ := ENNReal.toReal_nonneg
        (a := (shiftHalfLineNNReal false x₀ ω.toMeasure).occurrenceTime (k - 1))
      linarith
    rw [Real.volume_real_Ioo_of_le hLR, hω]; dsimp only [L, R]; ring
  have hlaw_V := (hasLaw_voronoiAreaLe_palm_one_dim hlam_B x₀ hk).congr hX_ae
  have hD_Ioo := hasLaw_abPointCount_prod hN hlam_A (V := V)
    (fun _ ↦ ⟨measurableSet_Ioo, by simp [V, Real.volume_Ioo]⟩) hlaw_V.aemeasurable
    (measurable_abPointCount_Ioo hN.measurable hL hR) Filter.EventuallyEq.rfl
  rw [hlaw_V.map_eq, mixedPoissonMeasure_gammaMeasure_eq_negativeBinomialMeasure
    (by positivity) (by positivity) hlam_A] at hD_Ioo
  have hae_occ : ∀ left : Bool, ∀ᵐ p : Ω_A × PointConfig ℝ ∂(P_A.prod P_B),
      0 < (shiftHalfLineNNReal left x₀ p.2.toMeasure).occurrenceTime (k - 1) ∧
      (shiftHalfLineNNReal left x₀ p.2.toMeasure).occurrenceTime (k - 1) < ∞ := fun left ↦
    (Measure.quasiMeasurePreserving_snd (μ := P_A) (ν := P_B)).ae
      (((isPoissonRandomMeasure_shiftHalfLineNNReal (lam_B := lam_B) left x₀)
        |>.ae_forall_occurrenceTime_pos_lt_top hr).mono fun _ h ↦ h _)
  have hae_bad_pts : ∀ᵐ p : Ω_A × PointConfig ℝ ∂(P_A.prod P_B),
      ∀ b ∈ p.2.pts, N_A p.1 {(b + x₀) / 2} = 0 := by
    let hc : ℝ → ℝ := fun x ↦ (x + x₀) / 2
    have hc_meas : Measurable hc := (measurable_id.add_const x₀).div_const 2
    let hm1 : Ω_A × ℝ → ℝ≥0∞ := fun q ↦ N_A q.1 (Set.Ioo (hc q.2 - 1) (hc q.2 + 1))
    let hm2 : Ω_A × ℝ → ℝ≥0∞ := fun q ↦ N_A q.1 (Set.Ioo (hc q.2 - 1) (hc q.2))
    let hm3 : Ω_A × ℝ → ℝ≥0∞ := fun q ↦ N_A q.1 (Set.Ioo (hc q.2) (hc q.2 + 1))
    have h1m : Measurable hm1 := measurable_measure_Ioo.comp
      ((hN.measurable.comp measurable_fst).prodMk
        (((hc_meas.sub_const 1).comp measurable_snd).prodMk
          ((hc_meas.add_const 1).comp measurable_snd)))
    have h2m : Measurable hm2 := measurable_measure_Ioo.comp
      ((hN.measurable.comp measurable_fst).prodMk
        (((hc_meas.sub_const 1).comp measurable_snd).prodMk (hc_meas.comp measurable_snd)))
    have h3m : Measurable hm3 := measurable_measure_Ioo.comp
      ((hN.measurable.comp measurable_fst).prodMk
        ((hc_meas.comp measurable_snd).prodMk ((hc_meas.add_const 1).comp measurable_snd)))
    let E : Set (Ω_A × ℝ) := {q | ¬ (hm1 q = hm2 q + hm3 q ∧ hm1 q ≠ ⊤)}
    have hE_meas : MeasurableSet E := ((measurableSet_eq_fun h1m (h2m.add h3m)).inter
      (measurableSet_eq_fun h1m measurable_const).compl).compl
    let fE : Ω_A → ℝ → ℝ≥0∞ := fun ω_A b ↦ if (ω_A, b) ∈ E then 1 else 0
    have hfE_meas : Measurable (Function.uncurry fE) :=
      Measurable.ite ((measurable_fst.prodMk measurable_snd) hE_meas)
        measurable_const measurable_const
    let κ (n m : ℕ) : ProbabilityTheory.Kernel (Ω_A × PointConfig ℝ) ℝ :=
      { toFun := fun p ↦ if p.2.toMeasure (Set.Icc (-(n : ℝ)) n) ≤ (m : ℝ≥0∞)
          then p.2.toMeasure.restrict (Set.Icc (-(n : ℝ)) n) else 0
        measurable' := Measure.measurable_measure.2 fun s hs ↦ by
          have hcond : MeasurableSet
              {p : Ω_A × PointConfig ℝ | p.2.toMeasure (Set.Icc (-(n : ℝ)) n) ≤ (m : ℝ≥0∞)} :=
            measurableSet_le ((Measure.measurable_coe measurableSet_Icc).comp
              (PointConfig.measurable_toMeasure.comp measurable_snd)) measurable_const
          have hres : Measurable fun p : Ω_A × PointConfig ℝ ↦
              (p.2.toMeasure.restrict (Set.Icc (-(n : ℝ)) n)) s := by
            simpa only [Measure.restrict_apply hs] using show Measurable (fun p :
                Ω_A × PointConfig ℝ ↦ p.2.toMeasure (s ∩ Set.Icc (-(n : ℝ)) n)) from
              (Measure.measurable_coe (hs.inter measurableSet_Icc)).comp
                (PointConfig.measurable_toMeasure.comp measurable_snd)
          simpa only [apply_ite (fun μ : Measure ℝ ↦ μ s), FunLike.coe_zero, Pi.zero_apply] using
            Measurable.ite hcond hres measurable_const }
    have hκ_fin : ∀ n m, ProbabilityTheory.IsFiniteKernel (κ n m) := fun n m ↦
      ⟨(m : ℝ≥0∞) + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top m, ENNReal.one_lt_top⟩,
        fun p ↦ by
          change (if p.2.toMeasure (Set.Icc (-(n : ℝ)) n) ≤ (m : ℝ≥0∞)
            then p.2.toMeasure.restrict (Set.Icc (-(n : ℝ)) n) else 0) Set.univ ≤ (m : ℝ≥0∞) + 1
          split_ifs with hle
          · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
            exact hle.trans le_self_add
          · simp⟩
    let S (n m : ℕ) : Ω_A × PointConfig ℝ → ℝ≥0∞ := fun p ↦ ∫⁻ b, fE p.1 b ∂κ n m p
    have hS_meas : ∀ n m, Measurable (S n m) := fun n m ↦ by
      have _ := hκ_fin n m
      exact (hfE_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)).lintegral_kernel_prod_right'
    have hS_eq : ∀ p : Ω_A × PointConfig ℝ,
        (⨆ n : ℕ, ⨆ m : ℕ, S n m p) = ∑' b : p.2.pts, fE p.1 b.1 := fun p ↦ by
      have hm_f : Measurable (fun b : ℝ ↦ fE p.1 b) :=
        hfE_meas.comp (measurable_const.prodMk measurable_id)
      rw [← p.2.lintegral_toMeasure hm_f]
      have h_inner : ∀ n : ℕ,
          (⨆ m : ℕ, S n m p) = ∫⁻ b in Set.Icc (-(n : ℝ)) n, fE p.1 b ∂p.2.toMeasure := fun n ↦ by
        have hfin_Icc : p.2.toMeasure (Set.Icc (-(n : ℝ)) n) < ⊤ := by
          rw [p.2.toMeasure_apply measurableSet_Icc]
          exact ENat.toENNReal_lt_top.2
            (Set.encard_lt_top_iff.2 (p.2.finite_inter (Metric.isBounded_Icc _ _)))
        obtain ⟨m₀, hm₀⟩ := exists_nat_gt (p.2.toMeasure (Set.Icc (-(n : ℝ)) n)).toReal
        have hm₀_le : p.2.toMeasure (Set.Icc (-(n : ℝ)) n) ≤ (m₀ : ℝ≥0∞) :=
          (ENNReal.ofReal_toReal hfin_Icc.ne).symm ▸
            (ENNReal.ofReal_le_ofReal hm₀.le).trans (by simp)
        refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup_of_le m₀ ?_)
        · change ∫⁻ b, fE p.1 b ∂(if p.2.toMeasure (Set.Icc (-(n : ℝ)) n) ≤ (m : ℝ≥0∞)
            then p.2.toMeasure.restrict (Set.Icc (-(n : ℝ)) n) else 0) ≤
            ∫⁻ b in Set.Icc (-(n : ℝ)) n, fE p.1 b ∂p.2.toMeasure
          split_ifs <;> simp
        · change ∫⁻ b in Set.Icc (-(n : ℝ)) n, fE p.1 b ∂p.2.toMeasure ≤
            ∫⁻ b, fE p.1 b ∂(if p.2.toMeasure (Set.Icc (-(n : ℝ)) n) ≤ (m₀ : ℝ≥0∞)
              then p.2.toMeasure.restrict (Set.Icc (-(n : ℝ)) n) else 0)
          rw [ite_eq_left hm₀_le]
      simp_rw [h_inner]
      have h_mono : Monotone (fun n : ℕ ↦ (Set.Icc (-(n : ℝ)) n).indicator (fun b ↦ fE p.1 b)) :=
        fun a b hab x ↦ by
          dsimp only; by_cases hx : x ∈ Set.Icc (-(a : ℝ)) a
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem
              (Set.Icc_subset_Icc (by exact_mod_cast neg_le_neg (Nat.cast_le.2 hab))
                (by exact_mod_cast Nat.cast_le.2 hab) hx)]
          · rw [Set.indicator_of_notMem hx]; exact bot_le
      have h_union : (fun b : ℝ ↦ ⨆ n : ℕ, (Set.Icc (-(n : ℝ)) n).indicator (fun b ↦ fE p.1 b) b) =
          fun b ↦ fE p.1 b := by
        ext x; obtain ⟨n, hn⟩ := exists_nat_gt |x|
        have hx : x ∈ Set.Icc (-(n : ℝ)) n :=
          ⟨by linarith [abs_le.1 hn.le], by linarith [abs_le.1 hn.le]⟩
        refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup_of_le n (by rw [Set.indicator_of_mem hx]))
        by_cases h : x ∈ Set.Icc (-(m : ℝ)) m <;>
          [rw [Set.indicator_of_mem h]; exact (by rw [Set.indicator_of_notMem h]; exact bot_le)]
      simp_rw [← lintegral_indicator measurableSet_Icc]
      rw [← lintegral_iSup (fun _ ↦ hm_f.indicator measurableSet_Icc) h_mono]
      simpa only [iSup_apply] using congr_arg (∫⁻ b, · b ∂p.2.toMeasure) h_union
    have hm_tsum : Measurable fun p : Ω_A × PointConfig ℝ ↦ ∑' b : p.2.pts, fE p.1 b.1 := by
      simpa only [funext hS_eq] using Measurable.iSup fun n ↦ Measurable.iSup fun m ↦ hS_meas n m
    have h_zero : (∫⁻ p : Ω_A × PointConfig ℝ, ∑' b : p.2.pts, fE p.1 b.1 ∂(P_A.prod P_B)) = 0 := by
      rw [lintegral_prod _ hm_tsum.aemeasurable]
      have h_step : ∀ ω_A : Ω_A, (∫⁻ ω_B : PointConfig ℝ, ∑' b : ω_B.pts, fE ω_A b.1 ∂P_B) =
          (Real.toNNReal lam_B : ℝ≥0∞) * ∫⁻ b : ℝ, fE ω_A b ∂volume := fun ω_A ↦ by
        simpa using lintegral_tsum_poissonConfigMeasure (Real.toNNReal lam_B) volume
          (hfE_meas.comp (measurable_const.prodMk measurable_fst))
      simp_rw [h_step]
      have hint_m : Measurable (fun ω_A : Ω_A ↦ ∫⁻ b : ℝ, fE ω_A b ∂volume) :=
        hfE_meas.lintegral_prod_right'
      rw [lintegral_const_mul _ hint_m,
        show (∫⁻ ω_A : Ω_A, ∫⁻ b : ℝ, fE ω_A b ∂volume ∂P_A) =
          ∫⁻ q : Ω_A × ℝ, Function.uncurry fE q ∂(P_A.prod volume) from
          (lintegral_prod _ hfE_meas.aemeasurable).symm,
        lintegral_prod_symm _ hfE_meas.aemeasurable]
      have hb_zero : ∀ b : ℝ, ∫⁻ ω_A, fE ω_A b ∂P_A = 0 := fun b ↦
        lintegral_eq_zero_of_ae_eq_zero ((ae_split_Ioo_of_isPoissonRandomMeasure hN (hc b)).mono
          fun ω_A hω ↦ by have hmem : (ω_A, b) ∉ E := by simpa [E, hm1, hm2, hm3] using hω
                          simp [fE, hmem])
      have h_int_zero :
          (∫⁻ y : ℝ, ∫⁻ x : Ω_A, Function.uncurry fE (x, y) ∂P_A ∂volume) = 0 := by
        simp [hb_zero]
      rw [h_int_zero, mul_zero]
    filter_upwards [(lintegral_eq_zero_iff hm_tsum).1 h_zero] with p hp b hb
    by_contra hne
    have h_mem_E : (p.1, b) ∈ E := fun ⟨h1, h2⟩ ↦ hne (measure_singleton_zero_of_split_Ioo h1 h2)
    have hpos : (1 : ℝ≥0∞) ≤ ∑' x : p.2.pts, fE p.1 x.1 := by
      simpa [fE, h_mem_E] using le_tsum (fun x : p.2.pts ↦ fE p.1 x.1) ⟨b, hb⟩
    rw [hp] at hpos; exact one_ne_zero (le_zero_iff.1 hpos)
  have hae_deg :
      (fun p : Ω_A × PointConfig ℝ ↦ abDegree N_A (insert x₀ p.2.pts) k x₀ p.1) =ᵐ[P_A.prod P_B]
        fun p : Ω_A × PointConfig ℝ ↦ abPointCount N_A (V p.2) p.1 := by
    filter_upwards [hae_occ true, hae_occ false, hae_bad_pts] with p ⟨_, hL_lt⟩ ⟨_, hR_lt⟩ hbad
    rw [abDegree_def, abPointCount_def, abPointCount_def]; congr 2
    have hsdiff_fin := p.2.finite_inter (Metric.isBounded_Ioo
      (x₀ - ((shiftHalfLineNNReal true x₀ p.2.toMeasure).occurrenceTime (k - 1)).toReal)
      (x₀ + ((shiftHalfLineNNReal false x₀ p.2.toMeasure).occurrenceTime (k - 1)).toReal))
    have hsdiff_zero : N_A p.1 (V p.2 \ voronoiCellLe (insert x₀ p.2.pts) k x₀) = 0 := by
      refine measure_mono_null
        (Ioo_sdiff_voronoiCellLe_insertPt_subset hk hL_lt.ne hR_lt.ne) ?_
      rw [Set.image_eq_iUnion]
      exact (measure_biUnion_null_iff hsdiff_fin.countable).2 fun b hb ↦ hbad b hb.1
    exact le_antisymm (measure_mono (voronoiCellLe_insertPt_subset_Ioo hk hL_lt.ne hR_lt.ne)) (by
      calc N_A p.1 (V p.2)
          ≤ N_A p.1 (voronoiCellLe (insert x₀ p.2.pts) k x₀ ∪
              (V p.2 \ voronoiCellLe (insert x₀ p.2.pts) k x₀)) :=
            measure_mono (by intro x hx; exact (em _).imp_right fun h ↦ ⟨hx, h⟩)
        _ ≤ N_A p.1 (voronoiCellLe (insert x₀ p.2.pts) k x₀) + 0 :=
            (measure_union_le _ _).trans (by rw [hsdiff_zero])
        _ = N_A p.1 (voronoiCellLe (insert x₀ p.2.pts) k x₀) := add_zero _)
  exact hD_Ioo.congr hae_deg

/-- Closed-form probability mass formula for the direct spatial Palm 1D Poisson degree on
`PointConfig ℝ`:
$$\mathbb{P}(D_B(x_0) = n) = \frac{\Gamma(2k + n)}{n!\,\Gamma(2k)}
  \frac{(2\lambda_B)^{2k}\lambda_A^n}{(2\lambda_B + \lambda_A)^{2k + n}}.$$ -/
theorem prob_abDegree_palm_one_dim_eq {Ω_A : Type*} [MeasurableSpace Ω_A] {P_A : Measure Ω_A}
    {N_A : Ω_A → Measure ℝ} {lam_A lam_B : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • volume))
    (hlam_A : 0 ≤ lam_A) (hlam_B : 0 < lam_B) (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (P_A.prod (poissonConfigMeasure (Real.toNNReal lam_B) volume)).real
      {p | abDegree N_A (insert x₀ p.2.pts) k x₀ p.1 = n} =
      Real.Gamma (2 * (k : ℝ) + (n : ℝ)) / ((n.factorial : ℝ) * Real.Gamma (2 * (k : ℝ))) *
        ((2 * lam_B) ^ (2 * k) * lam_A ^ n / (2 * lam_B + lam_A) ^ (2 * k + n)) := by
  let _ : IsProbabilityMeasure P_A := hN.isProbabilityMeasure
  have hlaw_deg := hasLaw_abDegree_palm_one_dim hN hlam_A hlam_B x₀ hk
  have hp : 0 < 2 * lam_B / (2 * lam_B + lam_A) := by positivity
  have hp1 : 2 * lam_B / (2 * lam_B + lam_A) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  rw [hlaw_deg.measureReal_eq (p := fun x : ℕ ↦ x = n) .of_discrete,
    show {x : ℕ | x = n} = {n} by ext; simp,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton (by positivity) hp hp1 n,
    negativeBinomialWeightReal_erlang_eq hlam_A hlam_B hk n]

end SpatialPalmOneDim
end Papers.arxiv_2104_03711

end
