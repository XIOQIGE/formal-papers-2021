module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10932.SubspaceDetour

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Case-2 Refutation of Proposition 1

This module formalizes the Case-2 refutation of Proposition 1 (`neurips_2021.tex:291-296`, proof
`appendix.tex:7-23`) in *Subspace Detours Meet Gromov-Wasserstein* (`arXiv:2110.10932v1`),
constructing genuine 2D probability measures with finite second moments and a 1D subspace `E = F`
for which the unique `(E, F)`-optimal plan `γEF` and unique fiberwise-optimal conditional kernels
yield a Monge-Knothe plan `γMK` that is strictly suboptimal in `subspaceProjCouplings E F μ ν γEF`
under both squared Euclidean distance-GW and inner-product GW costs.

## Main declarations

* `Papers.arxiv_2110_10932.prop1_refuted_distanceGW`
* `Papers.arxiv_2110_10932.prop1_refuted_innerGW`
* `Papers.arxiv_2110_10932.subspaceDetour_standing_nonvacuous`

## Formalization Notes

* Proposition 1 (`\label{prop1}`, `neurips_2021.tex:291-296`, proof `appendix.tex:7-23`) is
  irreparably false for both quadratic distance-GW and inner-product GW costs, as witnessed by
  `prop1_refuted_distanceGW` and `prop1_refuted_innerGW`.
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace

private abbrev H2 := EuclideanSpace ℝ (Fin 2)

private def pt (a b : ℝ) : H2 := WithLp.toLp 2 ![a, b]

private def E0 : Submodule ℝ H2 := Submodule.span ℝ {pt 1 0}

private lemma mem_E0 (a : ℝ) : pt a 0 ∈ E0 := by
  have h : pt a 0 = a • pt 1 0 := by ext i; fin_cases i <;> simp [pt]
  rw [h]
  exact Submodule.smul_mem E0 a (Submodule.subset_span rfl)

private lemma mem_E0_orth (b : ℝ) : pt 0 b ∈ E0ᗮ := by
  rw [E0, Submodule.mem_orthogonal]
  intro u hu
  rcases Submodule.mem_span_singleton.1 hu with ⟨c, rfl⟩
  rw [inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
  simp [pt]

private def proj0 (a : ℝ) : E0 := ⟨pt a 0, mem_E0 a⟩

private def orth0 (b : ℝ) : E0ᗮ := ⟨pt 0 b, mem_E0_orth b⟩

private lemma proj0_inj (a₁ a₂ : ℝ) : proj0 a₁ = proj0 a₂ ↔ a₁ = a₂ :=
  ⟨fun h ↦ congrArg (fun u : E0 ↦ (u : H2) 0) h, fun h ↦ by rw [h]⟩

private lemma orth0_inj (b₁ b₂ : ℝ) : orth0 b₁ = orth0 b₂ ↔ b₁ = b₂ :=
  ⟨fun h ↦ congrArg (fun v : E0ᗮ ↦ (v : H2) 1) h, fun h ↦ by rw [h]⟩

private lemma proj0_ne {a b : ℝ} (h : a ≠ b) : proj0 a ≠ proj0 b :=
  fun heq ↦ h ((proj0_inj a b).1 heq)

private lemma orth0_ne {a b : ℝ} (h : a ≠ b) : orth0 a ≠ orth0 b :=
  fun heq ↦ h ((orth0_inj a b).1 heq)

private lemma orthogonalProjectionOnto_pt (a b : ℝ) :
    E0.orthogonalProjectionOnto (pt a b) = proj0 a := by
  apply Subtype.ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have hsum : pt a b = (proj0 a : H2) + (orth0 b : H2) := by
    ext i; fin_cases i <;> simp [proj0, orth0, pt]
  exact Submodule.eq_starProjection_of_mem_orthogonal' (proj0 a).2 (orth0 b).2 hsum

private lemma orthogonal_orthogonalProjectionOnto_pt (a b : ℝ) :
    E0ᗮ.orthogonalProjectionOnto (pt a b) = orth0 b := by
  apply Subtype.ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have hsum : pt a b = (orth0 b : H2) + (proj0 a : H2) := by
    ext i; fin_cases i <;> simp [proj0, orth0, pt]
  exact Submodule.eq_starProjection_of_mem_orthogonal' (orth0 b).2
    (E0.le_orthogonal_orthogonal (proj0 a).2) hsum

private lemma subspaceProdEquiv_pt (a b : ℝ) :
    subspaceProdEquiv E0 (pt a b) = (proj0 a, orth0 b) := by
  rw [subspaceProdEquiv_apply, orthogonalProjectionOnto_pt, orthogonal_orthogonalProjectionOnto_pt]

private lemma subspacePairEquiv_symm_pt (a₁ a₂ b₁ b₂ : ℝ) :
    (subspacePairEquiv E0 E0).symm ((proj0 a₁, proj0 a₂), (orth0 b₁, orth0 b₂)) =
      (pt a₁ b₁, pt a₂ b₂) := by
  rw [subspacePairEquiv_symm_apply]
  refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [proj0, orth0, pt])

private lemma distSqKernel_pt (a₁ b₁ a₂ b₂ : ℝ) :
    distSqKernel 2 (pt a₁ b₁, pt a₂ b₂) = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [distSqKernel_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [pt]

private lemma innerKernel_pt (a₁ b₁ a₂ b₂ : ℝ) :
    innerKernel 2 (pt a₁ b₁, pt a₂ b₂) = a₁ * a₂ + b₁ * b₂ := by
  rw [innerKernel_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [pt, mul_comm]

private lemma distSq_proj0 (a₁ a₂ : ℝ) : ‖proj0 a₁ - proj0 a₂‖ ^ 2 = (a₁ - a₂) ^ 2 := by
  change ‖(proj0 a₁ : H2) - (proj0 a₂ : H2)‖ ^ 2 = (a₁ - a₂) ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [proj0, pt]

private lemma distSq_orth0 (b₁ b₂ : ℝ) : ‖orth0 b₁ - orth0 b₂‖ ^ 2 = (b₁ - b₂) ^ 2 := by
  change ‖(orth0 b₁ : H2) - (orth0 b₂ : H2)‖ ^ 2 = (b₁ - b₂) ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [orth0, pt]

private lemma inner_proj0 (a₁ a₂ : ℝ) : ⟪proj0 a₁, proj0 a₂⟫_ℝ = a₁ * a₂ := by
  change ⟪(proj0 a₁ : H2), (proj0 a₂ : H2)⟫_ℝ = a₁ * a₂
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [proj0, pt, mul_comm]

private lemma inner_orth0 (b₁ b₂ : ℝ) : ⟪orth0 b₁, orth0 b₂⟫_ℝ = b₁ * b₂ := by
  change ⟪(orth0 b₁ : H2), (orth0 b₂ : H2)⟫_ℝ = b₁ * b₂
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [orth0, pt, mul_comm]

private def finMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (w : Fin n → NNReal) (x : Fin n → α) : Measure α :=
  Measure.sum fun i ↦ (w i : ℝ≥0∞) • Measure.dirac (x i)

private lemma finMeasure_eq_sum {α : Type*} [MeasurableSpace α] {n : ℕ}
    (w : Fin n → NNReal) (x : Fin n → α) :
    finMeasure w x = ∑ i, (w i : ℝ≥0∞) • Measure.dirac (x i) :=
  Measure.sum_fintype _

private lemma finMeasure_apply {α : Type*} [MeasurableSpace α] {n : ℕ}
    (w : Fin n → NNReal) (x : Fin n → α) (s : Set α) :
    finMeasure w x s = ∑ i, (w i : ℝ≥0∞) * Measure.dirac (x i) s := by
  rw [finMeasure_eq_sum]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, smul_apply, smul_eq_mul, ih]

private lemma sum_coe_nnreal {ι : Type*} (s : Finset ι) (w : ι → NNReal) :
    ∑ i ∈ s, (w i : ℝ≥0∞) = ((∑ i ∈ s, w i : NNReal) : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ENNReal.coe_add]

private instance instIsFiniteMeasureFinMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (w : Fin n → NNReal) (x : Fin n → α) : IsFiniteMeasure (finMeasure w x) := by
  refine ⟨?_⟩
  rw [finMeasure_apply]
  simp_rw [measure_univ, mul_one, sum_coe_nnreal]
  exact ENNReal.coe_lt_top

private lemma isProbabilityMeasure_finMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (w : Fin n → NNReal) (x : Fin n → α) (hw : ∑ i, w i = 1) :
    IsProbabilityMeasure (finMeasure w x) := by
  refine ⟨?_⟩
  rw [finMeasure_apply]
  simp_rw [measure_univ, mul_one, sum_coe_nnreal, hw, ENNReal.coe_one]

private lemma sum4_nnreal_eq_one {a b c d : NNReal} (h : (a : ℝ) + b + c + d = 1) :
    ∑ i : Fin 4, ![a, b, c, d] i = 1 :=
  NNReal.coe_injective (by simp [Fin.sum_univ_four]; simpa using h)

private lemma map_finMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    (w : Fin n → NNReal) (x : Fin n → α) {f : α → β} (hf : Measurable f) :
    (finMeasure w x).map f = finMeasure w (f ∘ x) := by
  rw [finMeasure, Measure.map_sum hf.aemeasurable]
  congr 1; funext i
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]
  rfl

private lemma lintegral_finMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {n : ℕ} (w : Fin n → NNReal) (x : Fin n → α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(finMeasure w x) = ∑ i, (w i : ℝ≥0∞) * f (x i) := by
  rw [finMeasure, lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private lemma ae_finMeasure_apply {α : Type*} [MeasurableSpace α] {n : ℕ}
    {w : Fin n → NNReal} {x : Fin n → α} {P : α → Prop}
    (h : ∀ᵐ a ∂(finMeasure w x), P a) (i : Fin n) (hwi : w i ≠ 0) : P (x i) := by
  by_contra hP
  have h0 : finMeasure w x {a | ¬ P a} = 0 := ae_iff.1 h
  rw [finMeasure_apply, Finset.sum_eq_zero_iff] at h0
  have hi := h0 i (Finset.mem_univ i)
  rw [Measure.dirac_apply_of_mem hP, mul_one] at hi
  exact hwi (ENNReal.coe_eq_zero.1 hi)

private lemma memLp_id_finMeasure {n : ℕ} (w : Fin n → NNReal) (x : Fin n → H2) :
    MemLp id 2 (finMeasure w x) := by
  have hae : ∀ᵐ y ∂(finMeasure w x), y ∈ Finset.univ.image x := by
    rw [ae_iff, finMeasure_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp), mul_zero]
  exact (hasFiniteMoment_of_ae_mem_finset (0 : H2) hae).memLp_id

private lemma gwDistortion_sq_finMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ωX : X × X → ℝ} {ωY : Y × Y → ℝ} (hωX : Measurable ωX) (hωY : Measurable ωY)
    {n : ℕ} (w : Fin n → NNReal) (z : Fin n → X × Y) :
    gromovWassersteinDistortion 2 ωX ωY (finMeasure w z) ^ (2 : ℝ) =
      ENNReal.ofReal (∑ i, ∑ j, (w i : ℝ) * (w j : ℝ) *
        (ωX ((z i).1, (z j).1) - ωY ((z i).2, (z j).2)) ^ 2) := by
  let φ : (X × Y) × (X × Y) → ℝ≥0∞ := fun q ↦ edist (ωX (q.1.1, q.2.1)) (ωY (q.1.2, q.2.2))
  have hφ : Measurable φ :=
    continuous_edist.measurable.comp
      ((hωX.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
        (hωY.comp (measurable_fst.snd.prodMk measurable_snd.snd)))
  rw [gromovWassersteinDistortion_def, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num) hφ.aemeasurable,
    lintegral_prod _ (hφ.pow_const _).aemeasurable]
  simp only [φ, lintegral_finMeasure, ENNReal.toReal_ofNat]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (sq_nonneg _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (sq_nonneg _))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), edist_dist, Real.dist_eq, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
    ← ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]

private lemma lt_of_rpow_two_lt {a b : ℝ≥0∞} (h : a ^ (2 : ℝ) < b ^ (2 : ℝ)) : a < b := by
  by_contra hle
  exact not_lt_of_ge (ENNReal.rpow_le_rpow (not_lt.1 hle) (by norm_num)) h

private lemma compProd_twoDirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] (w₀ w₁ : ℝ≥0∞) (p₀ p₁ : α) (κ : Kernel α β)
    [IsSFiniteKernel κ] :
    (w₀ • Measure.dirac p₀ + w₁ • Measure.dirac p₁) ⊗ₘ κ =
      w₀ • (κ p₀).map (Prod.mk p₀) + w₁ • (κ p₁).map (Prod.mk p₁) := by
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, add_apply,
    smul_apply, smul_apply, Measure.map_apply measurable_prodMk_left hs,
    Measure.map_apply measurable_prodMk_left hs, smul_eq_mul, smul_eq_mul]

private lemma isCoupling_finMeasure_twoPoint {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (w₀ w₁ : NNReal) (x₀ x₁ : X) (y₀ y₁ : Y) :
    IsCoupling (finMeasure ![w₀, w₁] ![(x₀, y₀), (x₁, y₁)])
      (finMeasure ![w₀, w₁] ![x₀, x₁]) (finMeasure ![w₀, w₁] ![y₀, y₁]) :=
  ⟨(by rw [Measure.fst, map_finMeasure _ _ measurable_fst]; congr 1; funext i; fin_cases i <;> rfl),
   (by rw [Measure.snd, map_finMeasure _ _ measurable_snd]; congr 1; funext i; fin_cases i <;> rfl)⟩

private lemma gw_diag_eq_zero {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {x₀ x₁ : X} {y₀ y₁ : Y} (w₀ w₁ : NNReal)
    {ωX : X × X → ℝ} {ωY : Y × Y → ℝ} (hωX : Measurable ωX) (hωY : Measurable ωY)
    (hdiag : ωX (x₀, x₀) = ωY (y₀, y₀) ∧ ωX (x₀, x₁) = ωY (y₀, y₁) ∧
      ωX (x₁, x₀) = ωY (y₁, y₀) ∧ ωX (x₁, x₁) = ωY (y₁, y₁)) :
    gromovWassersteinDistortion 2 ωX ωY (finMeasure ![w₀, w₁] ![(x₀, y₀), (x₁, y₁)]) = 0 := by
  have hsq : gromovWassersteinDistortion 2 ωX ωY
      (finMeasure ![w₀, w₁] ![(x₀, y₀), (x₁, y₁)]) ^ (2 : ℝ) = 0 := by
    rw [gwDistortion_sq_finMeasure hωX hωY]
    simp [Fin.sum_univ_two, hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2]
  exact (ENNReal.rpow_eq_zero_iff.1 hsq).elim And.left fun h ↦ absurd h.2 (by norm_num)

private lemma isGWOpt_twoPoint_diag {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {x₀ x₁ : X} {y₀ y₁ : Y} (w₀ w₁ : NNReal)
    {ωX : X × X → ℝ} {ωY : Y × Y → ℝ} (hωX : Measurable ωX) (hωY : Measurable ωY)
    (hdiag : ωX (x₀, x₀) = ωY (y₀, y₀) ∧ ωX (x₀, x₁) = ωY (y₀, y₁) ∧
      ωX (x₁, x₀) = ωY (y₁, y₀) ∧ ωX (x₁, x₁) = ωY (y₁, y₁)) :
    IsGWOptimalCoupling 2 ωX ωY (finMeasure ![w₀, w₁] ![(x₀, y₀), (x₁, y₁)])
      (finMeasure ![w₀, w₁] ![x₀, x₁]) (finMeasure ![w₀, w₁] ![y₀, y₁]) := by
  have hc := isCoupling_finMeasure_twoPoint w₀ w₁ x₀ x₁ y₀ y₁
  have h0 := gw_diag_eq_zero w₀ w₁ hωX hωY hdiag
  exact isGWOptimalCoupling_iff.2
    ⟨hc, h0.trans (le_zero_iff.1 ((gromovWassersteinEDist_le hc 2 _ _).trans_eq h0)).symm⟩

private lemma twoPoint_gw_unique {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {x₀ x₁ : X} {y₀ y₁ : Y} (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) (w₀ w₁ : NNReal)
    {ωX : X × X → ℝ} {ωY : Y × Y → ℝ} (hωX : Measurable ωX) (hωY : Measurable ωY)
    (hdiag : ωX (x₀, x₀) = ωY (y₀, y₀) ∧ ωX (x₀, x₁) = ωY (y₀, y₁) ∧
      ωX (x₁, x₀) = ωY (y₁, y₀) ∧ ωX (x₁, x₁) = ωY (y₁, y₁))
    (hsep : (w₀ ≠ w₁ ∧ ωX (x₀, x₀) ≠ ωY (y₀, y₁) ∧ ωX (x₀, x₁) ≠ ωY (y₀, y₀) ∧
        ωX (x₁, x₁) ≠ ωY (y₁, y₀) ∧ ωX (x₁, x₀) ≠ ωY (y₁, y₁)) ∨
      (ωX (x₀, x₀) ≠ ωY (y₁, y₁) ∧ ωX (x₁, x₁) ≠ ωY (y₀, y₀)))
    {γ : Measure (X × Y)}
    (hγ : IsGWOptimalCoupling 2 ωX ωY γ
      (finMeasure ![w₀, w₁] ![x₀, x₁]) (finMeasure ![w₀, w₁] ![y₀, y₁])) :
    γ = finMeasure ![w₀, w₁] ![(x₀, y₀), (x₁, y₁)] := by
  classical
  rcases isGWOptimalCoupling_iff.1 hγ with ⟨hγc, hγd⟩
  have := hγc.isFiniteMeasure
  let μ := finMeasure ![w₀, w₁] ![x₀, x₁]
  let ν := finMeasure ![w₀, w₁] ![y₀, y₁]
  have hπ₀c := isCoupling_finMeasure_twoPoint w₀ w₁ x₀ x₁ y₀ y₁
  have hed : gromovWassersteinEDist 2 μ ωX ν ωY = 0 :=
    le_zero_iff.1 ((gromovWassersteinEDist_le hπ₀c 2 ωX ωY).trans_eq
      (gw_diag_eq_zero w₀ w₁ hωX hωY hdiag))
  have hae : (fun q : (X × Y) × (X × Y) ↦ ωX (q.1.1, q.2.1)) =ᵐ[γ.prod γ]
      (fun q ↦ ωY (q.1.2, q.2.2)) :=
    (gromovWassersteinDistortion_eq_zero_iff (by norm_num)).1 (hγd.trans hed)
  have hker : ∀ p₁ p₂ : X × Y, γ {p₁} ≠ 0 → γ {p₂} ≠ 0 →
      ωX (p₁.1, p₂.1) = ωY (p₁.2, p₂.2) := by
    intro p₁ p₂ hp₁ hp₂
    by_contra hne
    have hsub : ({p₁} ×ˢ {p₂} : Set ((X × Y) × (X × Y))) ⊆
        {q | ωX (q.1.1, q.2.1) ≠ ωY (q.1.2, q.2.2)} := by
      rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
      rw [Set.mem_singleton_iff] at hq₁ hq₂
      rw [Set.mem_ofPred_eq]; dsimp only
      subst hq₁; subst hq₂; exact hne
    have hprod0 := measure_mono_null hsub (ae_iff.1 hae)
    rw [Measure.prod_prod] at hprod0
    exact mul_ne_zero hp₁ hp₂ hprod0
  let sx : Finset X := {x₀, x₁}
  let sy : Finset Y := {y₀, y₁}
  have hae_mem : ∀ᵐ z ∂γ, z ∈ sx ×ˢ sy := by
    rw [ae_iff]
    have hsub : ((sx ×ˢ sy : Finset (X × Y)) : Set (X × Y))ᶜ ⊆
        ((sx : Set X)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (sy : Set Y)ᶜ) := by
      rintro ⟨u, v⟩ huv
      simp only [Finset.coe_product, Set.mem_compl_iff, Set.mem_prod, Finset.mem_coe, not_and,
        Set.mem_union, Set.mem_univ, and_true, true_and] at huv ⊢
      exact (em (u ∈ sx)).elim (fun hu ↦ .inr (huv hu)) .inl
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [hγc.measure_prod_univ sx.measurableSet.compl, finMeasure_apply]
      simp [sx]
    · rw [hγc.measure_univ_prod sy.measurableSet.compl, finMeasure_apply]
      simp [sy]
  have hsum := (Measure.ae_mem_finset_iff (μ := γ) (s := sx ×ˢ sy)).1 hae_mem
  dsimp only [sx, sy] at hsum
  rw [Finset.sum_product, Finset.sum_pair hx, Finset.sum_pair hy, Finset.sum_pair hy] at hsum
  set a := γ {(x₀, y₀)}; set b := γ {(x₀, y₁)}
  set c := γ {(x₁, y₀)}; set d := γ {(x₁, y₁)}
  have hab : a + b = (w₀ : ℝ≥0∞) := by
    have h1 : γ ({x₀} ×ˢ Set.univ) = a + b := by
      conv_lhs => rw [hsum]; simp [hx.symm]
    have h2 : μ {x₀} = (w₀ : ℝ≥0∞) := by simp [μ, finMeasure_apply, hx.symm]
    exact h1.symm.trans ((hγc.measure_prod_univ (measurableSet_singleton x₀)).trans h2)
  have hcd : c + d = (w₁ : ℝ≥0∞) := by
    have h1 : γ ({x₁} ×ˢ Set.univ) = c + d := by
      conv_lhs => rw [hsum]; simp [hx]
    have h2 : μ {x₁} = (w₁ : ℝ≥0∞) := by simp [μ, finMeasure_apply, hx]
    exact h1.symm.trans ((hγc.measure_prod_univ (measurableSet_singleton x₁)).trans h2)
  have hac : a + c = (w₀ : ℝ≥0∞) := by
    have h1 : γ (Set.univ ×ˢ {y₀}) = a + c := by
      conv_lhs => rw [hsum]; simp [hy.symm]
    have h2 : ν {y₀} = (w₀ : ℝ≥0∞) := by simp [ν, finMeasure_apply, hy.symm]
    exact h1.symm.trans ((hγc.measure_univ_prod (measurableSet_singleton y₀)).trans h2)
  have hbd : b + d = (w₁ : ℝ≥0∞) := by
    have h1 : γ (Set.univ ×ˢ {y₁}) = b + d := by
      conv_lhs => rw [hsum]; simp [hy]
    have h2 : ν {y₁} = (w₁ : ℝ≥0∞) := by simp [ν, finMeasure_apply, hy]
    exact h1.symm.trans ((hγc.measure_univ_prod (measurableSet_singleton y₁)).trans h2)
  have hbc : b = 0 ∧ c = 0 := by
    rcases hsep with ⟨hwne, h01, h00, h10, h11⟩ | ⟨h01, h10⟩
    · rcases lt_or_gt_of_ne hwne with hw01 | hw10
      · have hd0 : d ≠ 0 := by
          intro hd; rw [hd, add_zero] at hcd
          exact not_lt_of_ge (ENNReal.coe_le_coe.1
            (hcd.symm.trans_le (le_add_self.trans_eq hac))) hw01
        exact ⟨by_contra fun hb0 ↦ h11 (hker (x₁, y₁) (x₀, y₁) hd0 hb0),
          by_contra fun hc0 ↦ h10 (hker (x₁, y₁) (x₁, y₀) hd0 hc0)⟩
      · have ha0 : a ≠ 0 := by
          intro ha; rw [ha, zero_add] at hab
          exact not_lt_of_ge (ENNReal.coe_le_coe.1
            (hab.symm.trans_le (le_self_add.trans_eq hbd))) hw10
        exact ⟨by_contra fun hb0 ↦ h01 (hker (x₀, y₀) (x₀, y₁) ha0 hb0),
          by_contra fun hc0 ↦ h00 (hker (x₀, y₀) (x₁, y₀) ha0 hc0)⟩
    · exact ⟨by_contra fun hb0 ↦ h01 (hker (x₀, y₁) (x₀, y₁) hb0 hb0),
        by_contra fun hc0 ↦ h10 (hker (x₁, y₀) (x₁, y₀) hc0 hc0)⟩
  rw [hbc.1, add_zero] at hab
  rw [hbc.1, zero_add] at hbd
  rw [hsum, hbc.1, hbc.2, zero_smul, zero_smul, add_zero, zero_add, hab, hbd,
    finMeasure_eq_sum, Fin.sum_univ_two]
  rfl

private lemma condDistrib_twoFiber4_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [StandardBorelSpace β]
    [Nonempty β] {a₀ a₁ : α} (ha : a₀ ≠ a₁) {b₀₀ b₀₁ b₁₀ b₁₁ : β}
    {w₀₀ w₀₁ w₁₀ w₁₁ : NNReal} (hw0 : w₀₀ + w₀₁ ≠ 0) {μ : Measure (α × β)}
    [IsFiniteMeasure μ]
    (hμ : μ = finMeasure ![w₀₀, w₀₁, w₁₀, w₁₁] ![(a₀, b₀₀), (a₀, b₀₁), (a₁, b₁₀), (a₁, b₁₁)]) :
    condDistrib Prod.snd Prod.fst μ a₀ =
      finMeasure ![w₀₀ / (w₀₀ + w₀₁), w₀₁ / (w₀₀ + w₀₁)] ![b₀₀, b₀₁] := by
  subst hμ
  have hfst : (finMeasure ![w₀₀, w₀₁, w₁₀, w₁₁]
        ![(a₀, b₀₀), (a₀, b₀₁), (a₁, b₁₀), (a₁, b₁₁)]).map Prod.fst =
      finMeasure ![w₀₀ + w₀₁, w₁₀ + w₁₁] ![a₀, a₁] := by
    rw [map_finMeasure _ _ measurable_fst]
    ext s _
    simp only [finMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_two, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, ENNReal.coe_add]
    ring
  have hne0 : (finMeasure ![w₀₀, w₀₁, w₁₀, w₁₁]
      ![(a₀, b₀₀), (a₀, b₀₁), (a₁, b₁₀), (a₁, b₁₁)]).map Prod.fst {a₀} ≠ 0 := by
    rw [hfst, finMeasure_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Measure.dirac_apply,
      Set.indicator_of_mem (Set.mem_singleton a₀),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 ha.symm), Pi.one_apply,
      mul_one, mul_zero, add_zero, ne_eq, ENNReal.coe_eq_zero]
    exact hw0
  have heta : (fun z : α × β ↦ (z.1, z.2)) = id := funext Prod.eta
  ext s hs
  rw [condDistrib_apply_of_ne_zero measurable_fst measurable_snd _ hne0, heta, Measure.map_id,
    hfst, finMeasure_apply, finMeasure_apply, finMeasure_apply, Fin.sum_univ_four,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Measure.dirac_apply,
    Set.indicator_of_mem (Set.mem_singleton a₀),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 ha.symm),
    Pi.one_apply, mul_one, mul_zero, add_zero, div_eq_mul_inv]
  by_cases hb00 : b₀₀ ∈ s <;> by_cases hb01 : b₀₁ ∈ s <;>
    simp [hb00, hb01, Set.mem_prod, ha.symm, ENNReal.coe_mul, ENNReal.coe_inv hw0,
      ENNReal.coe_add, mul_add] <;> ring

private lemma condDistrib_twoFiber4 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [StandardBorelSpace β]
    [Nonempty β] {a₀ a₁ : α} (ha : a₀ ≠ a₁) {b₀₀ b₀₁ b₁₀ b₁₁ : β}
    {w₀₀ w₀₁ w₁₀ w₁₁ : NNReal} (hw0 : w₀₀ + w₀₁ ≠ 0) (hw1 : w₁₀ + w₁₁ ≠ 0)
    {μ : Measure (α × β)} [IsFiniteMeasure μ]
    (hμ : μ = finMeasure ![w₀₀, w₀₁, w₁₀, w₁₁] ![(a₀, b₀₀), (a₀, b₀₁), (a₁, b₁₀), (a₁, b₁₁)]) :
    condDistrib Prod.snd Prod.fst μ a₀ =
        finMeasure ![w₀₀ / (w₀₀ + w₀₁), w₀₁ / (w₀₀ + w₀₁)] ![b₀₀, b₀₁] ∧
      condDistrib Prod.snd Prod.fst μ a₁ =
        finMeasure ![w₁₀ / (w₁₀ + w₁₁), w₁₁ / (w₁₀ + w₁₁)] ![b₁₀, b₁₁] := by
  refine ⟨condDistrib_twoFiber4_fst ha hw0 hμ,
    condDistrib_twoFiber4_fst (a₀ := a₁) (a₁ := a₀) (b₀₀ := b₁₀) (b₀₁ := b₁₁)
      (b₁₀ := b₀₀) (b₁₁ := b₀₁) (w₀₀ := w₁₀) (w₀₁ := w₁₁) (w₁₀ := w₀₀) (w₁₁ := w₀₁)
      ha.symm hw1 ?_⟩
  rw [hμ]
  ext s _
  simp only [finMeasure_apply, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private abbrev twoFiberMeasure (w₀₀ w₀₁ w₁₀ w₁₁ : NNReal) (b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) : Measure H2 :=
  finMeasure ![w₀₀, w₀₁, w₁₀, w₁₁] ![pt 0 b₀₀, pt 0 b₀₁, pt 1 b₁₀, pt 1 b₁₁]

private abbrev twoFiberDiagPlan (w₀₀ w₀₁ w₁₀ w₁₁ : NNReal)
    (a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) : Measure (H2 × H2) :=
  finMeasure ![w₀₀, w₀₁, w₁₀, w₁₁]
    ![(pt 0 a₀₀, pt 0 b₀₀), (pt 0 a₀₁, pt 0 b₀₁), (pt 1 a₁₀, pt 1 b₁₀), (pt 1 a₁₁, pt 1 b₁₁)]

private lemma map_proj_twoFiberMeasure (w₀₀ w₀₁ w₁₀ w₁₁ : NNReal) (b₀₀ b₀₁ b₁₀ b₁₁ : ℝ) :
    (twoFiberMeasure w₀₀ w₀₁ w₁₀ w₁₁ b₀₀ b₀₁ b₁₀ b₁₁).map E0.orthogonalProjectionOnto =
      finMeasure ![w₀₀ + w₀₁, w₁₀ + w₁₁] ![proj0 0, proj0 1] := by
  rw [twoFiberMeasure, map_finMeasure _ _ E0.orthogonalProjectionOnto.continuous.measurable]
  ext s _
  simp only [finMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_two, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, orthogonalProjectionOnto_pt, ENNReal.coe_add]
  ring

private lemma orthCondKernel_twoFiberMeasure (w₀₀ w₀₁ w₁₀ w₁₁ : NNReal) (b₀₀ b₀₁ b₁₀ b₁₁ : ℝ)
    (hw0 : w₀₀ + w₀₁ ≠ 0) (hw1 : w₁₀ + w₁₁ ≠ 0) :
    orthCondKernel E0 (twoFiberMeasure w₀₀ w₀₁ w₁₀ w₁₁ b₀₀ b₀₁ b₁₀ b₁₁) (proj0 0) =
        finMeasure ![w₀₀ / (w₀₀ + w₀₁), w₀₁ / (w₀₀ + w₀₁)] ![orth0 b₀₀, orth0 b₀₁] ∧
      orthCondKernel E0 (twoFiberMeasure w₀₀ w₀₁ w₁₀ w₁₁ b₀₀ b₀₁ b₁₀ b₁₁) (proj0 1) =
        finMeasure ![w₁₀ / (w₁₀ + w₁₁), w₁₁ / (w₁₀ + w₁₁)] ![orth0 b₁₀, orth0 b₁₁] := by
  have hmE : Measurable (subspaceProdEquiv E0) := (subspaceProdEquiv E0).continuous.measurable
  have hmap : (twoFiberMeasure w₀₀ w₀₁ w₁₀ w₁₁ b₀₀ b₀₁ b₁₀ b₁₁).map (subspaceProdEquiv E0) =
      finMeasure ![w₀₀, w₀₁, w₁₀, w₁₁] ![(proj0 0, orth0 b₀₀), (proj0 0, orth0 b₀₁),
        (proj0 1, orth0 b₁₀), (proj0 1, orth0 b₁₁)] := by
    rw [twoFiberMeasure, map_finMeasure _ _ hmE]
    congr 1; funext i; fin_cases i <;> exact subspaceProdEquiv_pt _ _
  have h01 : proj0 0 ≠ proj0 1 := proj0_ne (by norm_num)
  rw [orthCondKernel_def]
  exact condDistrib_twoFiber4 h01 hw0 hw1 hmap

private lemma eq_twoFiberDiagPlan_of_condDistrib {μ ν : Measure H2}
    {p₀ p₁ q₀₀ q₀₁ q₁₀ q₁₁ : NNReal} {a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ : ℝ}
    {γEF : Measure (E0 × E0)} {γMK : Measure (H2 × H2)} [IsFiniteMeasure γMK]
    (hγMK : γMK ∈ subspaceProjCouplings E0 E0 μ ν γEF)
    (hγEF : γEF = finMeasure ![p₀, p₁] ![(proj0 0, proj0 0), (proj0 1, proj0 1)])
    (hK0 : condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E0 E0)) (proj0 0, proj0 0) =
      finMeasure ![q₀₀, q₀₁] ![(orth0 a₀₀, orth0 b₀₀), (orth0 a₀₁, orth0 b₀₁)])
    (hK1 : condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E0 E0)) (proj0 1, proj0 1) =
      finMeasure ![q₁₀, q₁₁] ![(orth0 a₁₀, orth0 b₁₀), (orth0 a₁₁, orth0 b₁₁)]) :
    γMK = twoFiberDiagPlan (p₀ * q₀₀) (p₀ * q₀₁) (p₁ * q₁₀) (p₁ * q₁₁)
      a₀₀ a₀₁ a₁₀ a₁₁ b₀₀ b₀₁ b₁₀ b₁₁ := by
  have hmPair : Measurable (subspacePairEquiv E0 E0) :=
    (subspacePairEquiv E0 E0).continuous.measurable
  have hmSymm : Measurable (subspacePairEquiv E0 E0).symm :=
    (subspacePairEquiv E0 E0).symm.continuous.measurable
  have hfst : (γMK.map (subspacePairEquiv E0 E0)).map Prod.fst = γEF := by
    rw [Measure.map_map measurable_fst hmPair]
    have hcomp : (Prod.fst ∘ (subspacePairEquiv E0 E0)) =
        Prod.map E0.orthogonalProjectionOnto E0.orthogonalProjectionOnto := by
      funext z; simp [subspacePairEquiv_apply]; rfl
    rw [hcomp]
    exact (mem_subspaceProjCouplings_iff.1 hγMK).2
  have hdis := ProbabilityTheory.compProd_map_condDistrib
    (μ := γMK.map (subspacePairEquiv E0 E0))
    (X := (Prod.fst : (E0 × E0) × (E0ᗮ × E0ᗮ) → E0 × E0))
    (Y := (Prod.snd : (E0 × E0) × (E0ᗮ × E0ᗮ) → E0ᗮ × E0ᗮ))
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  have heta : (fun z : (E0 × E0) × (E0ᗮ × E0ᗮ) ↦ (z.1, z.2)) = id := funext Prod.eta
  rw [hfst, heta, Measure.map_id, hγEF, finMeasure_eq_sum, Fin.sum_univ_two] at hdis
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hdis
  have hcp := compProd_twoDirac (p₀ : ℝ≥0∞) (p₁ : ℝ≥0∞) (proj0 0, proj0 0) (proj0 1, proj0 1)
    (condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E0 E0)))
  rw [hdis, hK0, hK1] at hcp
  have hback : γMK = (γMK.map (subspacePairEquiv E0 E0)).map (subspacePairEquiv E0 E0).symm := by
    rw [Measure.map_map hmSymm hmPair, ContinuousLinearEquiv.symm_comp_self, Measure.map_id]
  rw [hback, hcp, Measure.map_add _ _ hmSymm, Measure.map_smul _ hmSymm.aemeasurable,
    Measure.map_smul _ hmSymm.aemeasurable, Measure.map_map hmSymm measurable_prodMk_left,
    Measure.map_map hmSymm measurable_prodMk_left,
    map_finMeasure _ _ (hmSymm.comp measurable_prodMk_left),
    map_finMeasure _ _ (hmSymm.comp measurable_prodMk_left), twoFiberDiagPlan]
  ext s _
  simp only [add_apply, smul_apply, smul_eq_mul, finMeasure_apply, Fin.sum_univ_two,
    Fin.sum_univ_four, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    subspacePairEquiv_symm_pt, ENNReal.coe_mul]
  ring

private lemma coe_add_nnreal (a b : NNReal) :
    (a : ℝ≥0∞) + (b : ℝ≥0∞) = ((a + b : NNReal) : ℝ≥0∞) :=
  (ENNReal.coe_add a b).symm

private abbrev μDist : Measure H2 :=
  twoFiberMeasure (2 / 9) (4 / 9) (1 / 9) (2 / 9) 0 100 1 3

private abbrev νDist : Measure H2 :=
  twoFiberMeasure (2 / 9) (4 / 9) (1 / 9) (2 / 9) 0 100 (-1) (-3)

private abbrev γEFDist : Measure (E0 × E0) :=
  finMeasure ![2 / 3, 1 / 3] ![(proj0 0, proj0 0), (proj0 1, proj0 1)]

private lemma map_proj_μDist :
    μDist.map E0.orthogonalProjectionOnto = finMeasure ![2 / 3, 1 / 3] ![proj0 0, proj0 1] := by
  rw [map_proj_twoFiberMeasure]
  congr 1; funext i; fin_cases i <;> exact NNReal.coe_injective (by push_cast; norm_num)

private lemma map_proj_νDist :
    νDist.map E0.orthogonalProjectionOnto = finMeasure ![2 / 3, 1 / 3] ![proj0 0, proj0 1] := by
  rw [map_proj_twoFiberMeasure]
  congr 1; funext i; fin_cases i <;> exact NNReal.coe_injective (by push_cast; norm_num)

private lemma γEFDist_unique {γEF : Measure (E0 × E0)}
    (hEF : IsGWOptimalCoupling 2 (fun z : E0 × E0 ↦ ‖z.1 - z.2‖ ^ 2)
      (fun z : E0 × E0 ↦ ‖z.1 - z.2‖ ^ 2) γEF
      (μDist.map E0.orthogonalProjectionOnto) (νDist.map E0.orthogonalProjectionOnto)) :
    γEF = γEFDist := by
  rw [map_proj_μDist, map_proj_νDist] at hEF
  have hωE : Measurable (fun z : E0 × E0 ↦ ‖z.1 - z.2‖ ^ 2) := by fun_prop
  have h01 : proj0 0 ≠ proj0 1 := proj0_ne (by norm_num)
  exact twoPoint_gw_unique h01 h01 (2 / 3) (1 / 3) hωE hωE ⟨rfl, rfl, rfl, rfl⟩
    (.inl ⟨by norm_num, by simp only [distSq_proj0]; norm_num,
      by simp only [distSq_proj0]; norm_num, by simp only [distSq_proj0]; norm_num,
      by simp only [distSq_proj0]; norm_num⟩) hEF

private lemma dist_ratios :
    (2 / 9 : NNReal) / (2 / 9 + 4 / 9) = 1 / 3 ∧
      (4 / 9 : NNReal) / (2 / 9 + 4 / 9) = 2 / 3 ∧
      (1 / 9 : NNReal) / (1 / 9 + 2 / 9) = 1 / 3 ∧
      (2 / 9 : NNReal) / (1 / 9 + 2 / 9) = 2 / 3 :=
  ⟨NNReal.coe_injective (by push_cast; norm_num),
   NNReal.coe_injective (by push_cast; norm_num),
   NNReal.coe_injective (by push_cast; norm_num),
   NNReal.coe_injective (by push_cast; norm_num)⟩

private lemma cond_μDist :
    orthCondKernel E0 μDist (proj0 0) =
        finMeasure ![1 / 3, 2 / 3] ![orth0 0, orth0 100] ∧
      orthCondKernel E0 μDist (proj0 1) =
        finMeasure ![1 / 3, 2 / 3] ![orth0 1, orth0 3] := by
  have h := orthCondKernel_twoFiberMeasure (2 / 9) (4 / 9) (1 / 9) (2 / 9) 0 100 1 3
    (NNReal.coe_ne_zero.1 (by push_cast; norm_num)) (NNReal.coe_ne_zero.1 (by push_cast; norm_num))
  simpa only [dist_ratios.1, dist_ratios.2.1, dist_ratios.2.2.1, dist_ratios.2.2.2] using h

private lemma cond_νDist :
    orthCondKernel E0 νDist (proj0 0) =
        finMeasure ![1 / 3, 2 / 3] ![orth0 0, orth0 100] ∧
      orthCondKernel E0 νDist (proj0 1) =
        finMeasure ![1 / 3, 2 / 3] ![orth0 (-1), orth0 (-3)] := by
  have h := orthCondKernel_twoFiberMeasure (2 / 9) (4 / 9) (1 / 9) (2 / 9) 0 100 (-1) (-3)
    (NNReal.coe_ne_zero.1 (by push_cast; norm_num)) (NNReal.coe_ne_zero.1 (by push_cast; norm_num))
  simpa only [dist_ratios.1, dist_ratios.2.1, dist_ratios.2.2.1, dist_ratios.2.2.2] using h

/-- **Case-2 Refutation of Proposition 1 (`neurips_2021.tex:291-296`) for squared Euclidean
distance-GW**: for genuine 2D probability measures with finite second moments and a 1D subspace
`E = F`, any `(E, F)`-optimal Monge-Knothe plan whose conditional is fiberwise GW-optimal is
strictly suboptimal in `subspaceProjCouplings E F μ ν γEF` for `gromovWassersteinDistortion 2`. -/
theorem prop1_refuted_distanceGW :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : MemLp id 2 μ) (_ : MemLp id 2 ν)
      (E F : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      ∀ γEF : Measure (E × F),
        IsGWOptimalCoupling 2 (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2)
          (fun z : F × F ↦ ‖z.1 - z.2‖ ^ 2) γEF
          (μ.map E.orthogonalProjectionOnto) (ν.map F.orthogonalProjectionOnto) →
        ∀ (γMK : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
          (hMK : γMK ∈ subspaceProjCouplings E F μ ν γEF),
          let _ : IsFiniteMeasure γMK := (mem_subspaceProjCouplings_iff.1 hMK).1.isFiniteMeasure
          (∀ᵐ p ∂γEF, IsGWOptimalCoupling 2 (fun z : Eᗮ × Eᗮ ↦ ‖z.1 - z.2‖ ^ 2)
            (fun z : Fᗮ × Fᗮ ↦ ‖z.1 - z.2‖ ^ 2)
            (condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E F)) p)
            (orthCondKernel E μ p.1) (orthCondKernel F ν p.2)) →
          ∃ γ' ∈ subspaceProjCouplings E F μ ν γEF,
            gromovWassersteinDistortion 2 (distSqKernel 2) (distSqKernel 2) γ' <
              gromovWassersteinDistortion 2 (distSqKernel 2) (distSqKernel 2) γMK := by
  have hprobμ := isProbabilityMeasure_finMeasure ![2 / 9, 4 / 9, 1 / 9, 2 / 9]
    ![pt 0 0, pt 0 100, pt 1 1, pt 1 3] (sum4_nnreal_eq_one (by norm_num))
  have hprobν := isProbabilityMeasure_finMeasure ![2 / 9, 4 / 9, 1 / 9, 2 / 9]
    ![pt 0 0, pt 0 100, pt 1 (-1), pt 1 (-3)] (sum4_nnreal_eq_one (by norm_num))
  refine ⟨μDist, νDist, hprobμ, hprobν, memLp_id_finMeasure _ _, memLp_id_finMeasure _ _,
    E0, E0, fun γEF hEF γMK hMK hfib ↦ ?_⟩
  have hfinMK : IsFiniteMeasure γMK := (mem_subspaceProjCouplings_iff.1 hMK).1.isFiniteMeasure
  have hEF_eq : γEF = γEFDist := γEFDist_unique hEF
  have hωEbot : Measurable (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2) := by fun_prop
  have hfib' : ∀ᵐ p ∂γEF, IsGWOptimalCoupling 2 (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2)
      (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2)
      (condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E0 E0)) p)
      (orthCondKernel E0 μDist p.1) (orthCondKernel E0 νDist p.2) := hfib
  rw [hEF_eq] at hfib'
  have hf0 := ae_finMeasure_apply hfib' 0 (by norm_num)
  have hf1 := ae_finMeasure_apply hfib' 1 (by norm_num)
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hf0 hf1
  rw [cond_μDist.1, cond_νDist.1] at hf0
  rw [cond_μDist.2, cond_νDist.2] at hf1
  have h0_100 : orth0 0 ≠ orth0 100 := orth0_ne (by norm_num)
  have h1_3 : orth0 1 ≠ orth0 3 := orth0_ne (by norm_num)
  have hm1_3 : orth0 (-1) ≠ orth0 (-3) := orth0_ne (by norm_num)
  have hK0 : condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E0 E0)) (proj0 0, proj0 0) =
      finMeasure ![1 / 3, 2 / 3] ![(orth0 0, orth0 0), (orth0 100, orth0 100)] :=
    twoPoint_gw_unique h0_100 h0_100 (1 / 3) (2 / 3) hωEbot hωEbot ⟨rfl, rfl, rfl, rfl⟩
      (.inl ⟨by norm_num, by simp only [distSq_orth0]; norm_num,
        by simp only [distSq_orth0]; norm_num, by simp only [distSq_orth0]; norm_num,
        by simp only [distSq_orth0]; norm_num⟩) hf0
  have hK1 : condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E0 E0)) (proj0 1, proj0 1) =
      finMeasure ![1 / 3, 2 / 3] ![(orth0 1, orth0 (-1)), (orth0 3, orth0 (-3))] :=
    twoPoint_gw_unique h1_3 hm1_3 (1 / 3) (2 / 3) hωEbot hωEbot
      (by simp only [distSq_orth0]; norm_num)
      (.inl ⟨by norm_num, by simp only [distSq_orth0]; norm_num,
        by simp only [distSq_orth0]; norm_num, by simp only [distSq_orth0]; norm_num,
        by simp only [distSq_orth0]; norm_num⟩) hf1
  have hMK_eq := eq_twoFiberDiagPlan_of_condDistrib hMK hEF_eq hK0 hK1
  let w' : Fin 5 → NNReal := ![2 / 9, 4 / 9, 1 / 9, 1 / 9, 1 / 9]
  let z' : Fin 5 → H2 × H2 := ![(pt 0 0, pt 0 0), (pt 0 100, pt 0 100), (pt 1 1, pt 1 (-3)),
    (pt 1 3, pt 1 (-1)), (pt 1 3, pt 1 (-3))]
  refine ⟨finMeasure w' z', mem_subspaceProjCouplings_iff.2 ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [Measure.fst, map_finMeasure _ _ measurable_fst]
    ext s _
    simp only [finMeasure_apply, Fin.sum_univ_five, Fin.sum_univ_four, Function.comp_apply,
      w', z', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have c1 : ((1 / 9 : NNReal) : ℝ≥0∞) + ((1 / 9 : NNReal) : ℝ≥0∞) =
        ((2 / 9 : NNReal) : ℝ≥0∞) := by
      rw [coe_add_nnreal]
      exact congrArg ENNReal.ofNNReal (NNReal.coe_injective (by push_cast; norm_num))
    calc _ = ((2 / 9 : NNReal) : ℝ≥0∞) * Measure.dirac (pt 0 0) s +
          ((4 / 9 : NNReal) : ℝ≥0∞) * Measure.dirac (pt 0 100) s +
          ((1 / 9 : NNReal) : ℝ≥0∞) * Measure.dirac (pt 1 1) s +
          (((1 / 9 : NNReal) : ℝ≥0∞) + ((1 / 9 : NNReal) : ℝ≥0∞)) *
            Measure.dirac (pt 1 3) s := by ring
      _ = _ := by rw [c1]
  · rw [Measure.snd, map_finMeasure _ _ measurable_snd]
    ext s _
    simp only [finMeasure_apply, Fin.sum_univ_five, Fin.sum_univ_four, Function.comp_apply,
      w', z', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have c1 : ((1 / 9 : NNReal) : ℝ≥0∞) + ((1 / 9 : NNReal) : ℝ≥0∞) =
        ((2 / 9 : NNReal) : ℝ≥0∞) := by
      rw [coe_add_nnreal]
      exact congrArg ENNReal.ofNNReal (NNReal.coe_injective (by push_cast; norm_num))
    calc _ = ((2 / 9 : NNReal) : ℝ≥0∞) * Measure.dirac (pt 0 0) s +
          ((4 / 9 : NNReal) : ℝ≥0∞) * Measure.dirac (pt 0 100) s +
          ((1 / 9 : NNReal) : ℝ≥0∞) * Measure.dirac (pt 1 (-1)) s +
          (((1 / 9 : NNReal) : ℝ≥0∞) + ((1 / 9 : NNReal) : ℝ≥0∞)) *
            Measure.dirac (pt 1 (-3)) s := by ring
      _ = _ := by rw [c1]
  · rw [map_finMeasure _ _ (E0.orthogonalProjectionOnto.continuous.prodMap
      E0.orthogonalProjectionOnto.continuous).measurable, hEF_eq]
    ext s _
    simp only [finMeasure_apply, Fin.sum_univ_five, Fin.sum_univ_two, Function.comp_apply,
      Prod.map_apply, orthogonalProjectionOnto_pt, w', z', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    have c0 : ((2 / 9 : NNReal) : ℝ≥0∞) + ((4 / 9 : NNReal) : ℝ≥0∞) =
        ((2 / 3 : NNReal) : ℝ≥0∞) := by
      rw [coe_add_nnreal]
      exact congrArg ENNReal.ofNNReal (NNReal.coe_injective (by push_cast; norm_num))
    have c1 : ((1 / 9 : NNReal) : ℝ≥0∞) + ((1 / 9 : NNReal) : ℝ≥0∞) +
        ((1 / 9 : NNReal) : ℝ≥0∞) = ((1 / 3 : NNReal) : ℝ≥0∞) := by
      rw [coe_add_nnreal, coe_add_nnreal]
      exact congrArg ENNReal.ofNNReal (NNReal.coe_injective (by push_cast; norm_num))
    calc _ = (((2 / 9 : NNReal) : ℝ≥0∞) + ((4 / 9 : NNReal) : ℝ≥0∞)) *
            Measure.dirac (proj0 0, proj0 0) s +
          (((1 / 9 : NNReal) : ℝ≥0∞) + ((1 / 9 : NNReal) : ℝ≥0∞) +
            ((1 / 9 : NNReal) : ℝ≥0∞)) * Measure.dirac (proj0 1, proj0 1) s := by ring
      _ = _ := by rw [c0, c1]
  · refine lt_of_rpow_two_lt ?_
    have hm : Measurable (distSqKernel 2) := by
      have hfn : distSqKernel 2 = fun z ↦ ‖z.1 - z.2‖ ^ 2 := funext (distSqKernel_apply 2)
      rw [hfn]; fun_prop
    rw [hMK_eq, twoFiberDiagPlan, gwDistortion_sq_finMeasure hm hm,
      gwDistortion_sq_finMeasure hm hm]
    let wMK : Fin 4 → NNReal :=
      ![2 / 3 * (1 / 3), 2 / 3 * (2 / 3), 1 / 3 * (1 / 3), 1 / 3 * (2 / 3)]
    let zMK : Fin 4 → H2 × H2 :=
      ![(pt 0 0, pt 0 0), (pt 0 100, pt 0 100), (pt 1 1, pt 1 (-1)), (pt 1 3, pt 1 (-3))]
    have hL : (∑ i : Fin 5, ∑ j : Fin 5, (w' i : ℝ) * (w' j : ℝ) *
        (distSqKernel 2 ((z' i).1, (z' j).1) -
          distSqKernel 2 ((z' i).2, (z' j).2)) ^ 2) = 21761600 / 81 := by
      simp only [w', z', Fin.sum_univ_five, distSqKernel_pt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast; norm_num
    have hR : (∑ i : Fin 4, ∑ j : Fin 4, (wMK i : ℝ) * (wMK j : ℝ) *
        (distSqKernel 2 ((zMK i).1, (zMK j).1) -
          distSqKernel 2 ((zMK i).2, (zMK j).2)) ^ 2) = 24320000 / 81 := by
      simp only [wMK, zMK, Fin.sum_univ_four, distSqKernel_pt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      push_cast; norm_num
    change ENNReal.ofReal _ < ENNReal.ofReal _
    rw [hL, hR]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- **Case-2 Refutation of Proposition 1 (`neurips_2021.tex:291-296`) for Euclidean inner-product
GW**: for genuine 2D probability measures with finite second moments and a 1D subspace `E = F`,
any `(E, F)`-optimal Monge-Knothe plan whose conditional is fiberwise GW-optimal is strictly
suboptimal in `subspaceProjCouplings E F μ ν γEF` for `gromovWassersteinDistortion 2`. -/
theorem prop1_refuted_innerGW :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : MemLp id 2 μ) (_ : MemLp id 2 ν)
      (E F : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      ∀ γEF : Measure (E × F),
        IsGWOptimalCoupling 2 (fun z : E × E ↦ ⟪z.1, z.2⟫_ℝ)
          (fun z : F × F ↦ ⟪z.1, z.2⟫_ℝ) γEF
          (μ.map E.orthogonalProjectionOnto) (ν.map F.orthogonalProjectionOnto) →
        ∀ (γMK : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
          (hMK : γMK ∈ subspaceProjCouplings E F μ ν γEF),
          let _ : IsFiniteMeasure γMK := (mem_subspaceProjCouplings_iff.1 hMK).1.isFiniteMeasure
          (∀ᵐ p ∂γEF, IsGWOptimalCoupling 2 (fun z : Eᗮ × Eᗮ ↦ ⟪z.1, z.2⟫_ℝ)
            (fun z : Fᗮ × Fᗮ ↦ ⟪z.1, z.2⟫_ℝ)
            (condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E F)) p)
            (orthCondKernel E μ p.1) (orthCondKernel F ν p.2)) →
          ∃ γ' ∈ subspaceProjCouplings E F μ ν γEF,
            gromovWassersteinDistortion 2 (innerKernel 2) (innerKernel 2) γ' <
              gromovWassersteinDistortion 2 (innerKernel 2) (innerKernel 2) γMK := by
  let μ := twoFiberMeasure (1 / 4) (1 / 4) (1 / 4) (1 / 4) 10 20 1 2
  let ν := twoFiberMeasure (1 / 4) (1 / 4) (1 / 4) (1 / 4) 10 20 (-1) (-2)
  have hprobμ := isProbabilityMeasure_finMeasure ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    ![pt 0 10, pt 0 20, pt 1 1, pt 1 2] (sum4_nnreal_eq_one (by norm_num))
  have hprobν := isProbabilityMeasure_finMeasure ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    ![pt 0 10, pt 0 20, pt 1 (-1), pt 1 (-2)] (sum4_nnreal_eq_one (by norm_num))
  refine ⟨μ, ν, hprobμ, hprobν, memLp_id_finMeasure _ _, memLp_id_finMeasure _ _, E0, E0,
    fun γEF hEF γMK hMK hfib ↦ ?_⟩
  have hfinMK : IsFiniteMeasure γMK := (mem_subspaceProjCouplings_iff.1 hMK).1.isFiniteMeasure
  have hprojμ : μ.map E0.orthogonalProjectionOnto =
      finMeasure ![1 / 2, 1 / 2] ![proj0 0, proj0 1] := by
    rw [map_proj_twoFiberMeasure]
    congr 1; funext i; fin_cases i <;> exact NNReal.coe_injective (by push_cast; norm_num)
  have hprojν : ν.map E0.orthogonalProjectionOnto =
      finMeasure ![1 / 2, 1 / 2] ![proj0 0, proj0 1] := by
    rw [map_proj_twoFiberMeasure]
    congr 1; funext i; fin_cases i <;> exact NNReal.coe_injective (by push_cast; norm_num)
  rw [hprojμ, hprojν] at hEF
  have hωE : Measurable (fun z : E0 × E0 ↦ ⟪z.1, z.2⟫_ℝ) := by fun_prop
  have hωEbot : Measurable (fun z : E0ᗮ × E0ᗮ ↦ ⟪z.1, z.2⟫_ℝ) := by fun_prop
  have h01 : proj0 0 ≠ proj0 1 := proj0_ne (by norm_num)
  have hEF_eq : γEF = finMeasure ![1 / 2, 1 / 2] ![(proj0 0, proj0 0), (proj0 1, proj0 1)] :=
    twoPoint_gw_unique h01 h01 (1 / 2) (1 / 2) hωE hωE ⟨rfl, rfl, rfl, rfl⟩
      (.inr ⟨by simp only [inner_proj0]; norm_num, by simp only [inner_proj0]; norm_num⟩) hEF
  have hcondμ := orthCondKernel_twoFiberMeasure (1 / 4) (1 / 4) (1 / 4) (1 / 4) 10 20 1 2
    (NNReal.coe_ne_zero.1 (by push_cast; norm_num)) (NNReal.coe_ne_zero.1 (by push_cast; norm_num))
  have hcondν := orthCondKernel_twoFiberMeasure (1 / 4) (1 / 4) (1 / 4) (1 / 4) 10 20 (-1) (-2)
    (NNReal.coe_ne_zero.1 (by push_cast; norm_num)) (NNReal.coe_ne_zero.1 (by push_cast; norm_num))
  have hfib' : ∀ᵐ p ∂γEF, IsGWOptimalCoupling 2 (fun z : E0ᗮ × E0ᗮ ↦ ⟪z.1, z.2⟫_ℝ)
      (fun z : E0ᗮ × E0ᗮ ↦ ⟪z.1, z.2⟫_ℝ)
      (condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E0 E0)) p)
      (orthCondKernel E0 μ p.1) (orthCondKernel E0 ν p.2) := hfib
  rw [hEF_eq] at hfib'
  have hf0 := ae_finMeasure_apply hfib' 0 (by norm_num)
  have hf1 := ae_finMeasure_apply hfib' 1 (by norm_num)
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hf0 hf1
  rw [hcondμ.1, hcondν.1] at hf0
  rw [hcondμ.2, hcondν.2] at hf1
  have hr : (1 / 4 : NNReal) / (1 / 4 + 1 / 4) = 1 / 2 :=
    NNReal.coe_injective (by push_cast; norm_num)
  simp only [hr] at hf0 hf1
  have h10_20 : orth0 10 ≠ orth0 20 := orth0_ne (by norm_num)
  have h1_2 : orth0 1 ≠ orth0 2 := orth0_ne (by norm_num)
  have hm1_2 : orth0 (-1) ≠ orth0 (-2) := orth0_ne (by norm_num)
  have hK0 : condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E0 E0)) (proj0 0, proj0 0) =
      finMeasure ![1 / 2, 1 / 2] ![(orth0 10, orth0 10), (orth0 20, orth0 20)] :=
    twoPoint_gw_unique h10_20 h10_20 (1 / 2) (1 / 2) hωEbot hωEbot ⟨rfl, rfl, rfl, rfl⟩
      (.inr ⟨by simp only [inner_orth0]; norm_num, by simp only [inner_orth0]; norm_num⟩) hf0
  have hK1 : condDistrib Prod.snd Prod.fst (γMK.map (subspacePairEquiv E0 E0)) (proj0 1, proj0 1) =
      finMeasure ![1 / 2, 1 / 2] ![(orth0 1, orth0 (-1)), (orth0 2, orth0 (-2))] :=
    twoPoint_gw_unique h1_2 hm1_2 (1 / 2) (1 / 2) hωEbot hωEbot
      (by simp only [inner_orth0]; norm_num)
      (.inr ⟨by simp only [inner_orth0]; norm_num, by simp only [inner_orth0]; norm_num⟩) hf1
  have hMK_eq := eq_twoFiberDiagPlan_of_condDistrib hMK hEF_eq hK0 hK1
  let w' : Fin 4 → NNReal := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  let z' : Fin 4 → H2 × H2 :=
    ![(pt 0 10, pt 0 10), (pt 0 20, pt 0 20), (pt 1 1, pt 1 (-2)), (pt 1 2, pt 1 (-1))]
  refine ⟨finMeasure w' z', mem_subspaceProjCouplings_iff.2 ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [Measure.fst, map_finMeasure _ _ measurable_fst]
    ext s _
    simp only [finMeasure_apply, Fin.sum_univ_four, Function.comp_apply, w', z', μ,
      twoFiberMeasure, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · rw [Measure.snd, map_finMeasure _ _ measurable_snd]
    ext s _
    simp only [finMeasure_apply, Fin.sum_univ_four, Function.comp_apply, w', z', ν,
      twoFiberMeasure, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [map_finMeasure _ _ (E0.orthogonalProjectionOnto.continuous.prodMap
      E0.orthogonalProjectionOnto.continuous).measurable, hEF_eq]
    ext s _
    simp only [finMeasure_apply, Fin.sum_univ_four, Fin.sum_univ_two, Function.comp_apply,
      Prod.map_apply, orthogonalProjectionOnto_pt, w', z', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    have c0 : ((1 / 4 : NNReal) : ℝ≥0∞) + ((1 / 4 : NNReal) : ℝ≥0∞) =
        ((1 / 2 : NNReal) : ℝ≥0∞) := by
      rw [coe_add_nnreal]
      exact congrArg ENNReal.ofNNReal (NNReal.coe_injective (by push_cast; norm_num))
    calc _ = (((1 / 4 : NNReal) : ℝ≥0∞) + ((1 / 4 : NNReal) : ℝ≥0∞)) *
            Measure.dirac (proj0 0, proj0 0) s +
          (((1 / 4 : NNReal) : ℝ≥0∞) + ((1 / 4 : NNReal) : ℝ≥0∞)) *
            Measure.dirac (proj0 1, proj0 1) s := by ring
      _ = _ := by rw [c0]
  · refine lt_of_rpow_two_lt ?_
    have hm : Measurable (innerKernel 2) := by
      have hfn : innerKernel 2 = fun z ↦ ⟪z.1, z.2⟫_ℝ := funext (innerKernel_apply 2)
      rw [hfn]; fun_prop
    rw [hMK_eq, twoFiberDiagPlan, gwDistortion_sq_finMeasure hm hm,
      gwDistortion_sq_finMeasure hm hm]
    let wMK : Fin 4 → NNReal :=
      ![1 / 2 * (1 / 2), 1 / 2 * (1 / 2), 1 / 2 * (1 / 2), 1 / 2 * (1 / 2)]
    let zMK : Fin 4 → H2 × H2 :=
      ![(pt 0 10, pt 0 10), (pt 0 20, pt 0 20), (pt 1 1, pt 1 (-1)), (pt 1 2, pt 1 (-2))]
    have hL : (∑ i : Fin 4, ∑ j : Fin 4, (w' i : ℝ) * (w' j : ℝ) *
        (innerKernel 2 ((z' i).1, (z' j).1) -
          innerKernel 2 ((z' i).2, (z' j).2)) ^ 2) = 9009 / 8 := by
      simp only [w', z', Fin.sum_univ_four, innerKernel_pt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      push_cast; norm_num
    have hR : (∑ i : Fin 4, ∑ j : Fin 4, (wMK i : ℝ) * (wMK j : ℝ) *
        (innerKernel 2 ((zMK i).1, (zMK j).1) -
          innerKernel 2 ((zMK i).2, (zMK j).2)) ^ 2) = 1250 := by
      simp only [wMK, zMK, Fin.sum_univ_four, innerKernel_pt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      push_cast; norm_num
    change ENNReal.ofReal _ < ENNReal.ofReal _
    rw [hL, hR]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- Joint non-vacuity witness for the standing hypotheses of Proposition 1: constructs 2D
probability measures `μ, ν` with finite second moments, nontrivial subspaces `E, F`, a unique
`(E, F)`-optimal plan `γEF`, and a Markov kernel `γBot` that is `γEF`-a.e. fiberwise GW-optimal
and lifts via `mongeKnothePlan` into `subspaceProjCouplings E F μ ν γEF`. -/
theorem subspaceDetour_standing_nonvacuous :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (_ : MemLp id 2 μ) (_ : MemLp id 2 ν)
      (E F : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (γEF : Measure (E × F)) (γBot : Kernel (E × F) (Eᗮ × Fᗮ))
      (_ : IsMarkovKernel γBot),
      IsGWOptimalCoupling 2 (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2)
        (fun z : F × F ↦ ‖z.1 - z.2‖ ^ 2) γEF
        (μ.map E.orthogonalProjectionOnto) (ν.map F.orthogonalProjectionOnto) ∧
      (∀ᵐ p ∂γEF, IsGWOptimalCoupling 2 (fun z : Eᗮ × Eᗮ ↦ ‖z.1 - z.2‖ ^ 2)
        (fun z : Fᗮ × Fᗮ ↦ ‖z.1 - z.2‖ ^ 2) (γBot p)
        (orthCondKernel E μ p.1) (orthCondKernel F ν p.2)) ∧
      mongeKnothePlan E F γEF γBot ∈ subspaceProjCouplings E F μ ν γEF ∧
      (∀ γEF', IsGWOptimalCoupling 2 (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2)
        (fun z : F × F ↦ ‖z.1 - z.2‖ ^ 2) γEF'
        (μ.map E.orthogonalProjectionOnto) (ν.map F.orthogonalProjectionOnto) → γEF' = γEF) := by
  let γMK₀ := twoFiberDiagPlan (2 / 9) (4 / 9) (1 / 9) (2 / 9) 0 100 1 3 0 100 (-1) (-3)
  have hprobμ := isProbabilityMeasure_finMeasure ![2 / 9, 4 / 9, 1 / 9, 2 / 9]
    ![pt 0 0, pt 0 100, pt 1 1, pt 1 3] (sum4_nnreal_eq_one (by norm_num))
  have hprobν := isProbabilityMeasure_finMeasure ![2 / 9, 4 / 9, 1 / 9, 2 / 9]
    ![pt 0 0, pt 0 100, pt 1 (-1), pt 1 (-3)] (sum4_nnreal_eq_one (by norm_num))
  let γBot := condDistrib Prod.snd Prod.fst (γMK₀.map (subspacePairEquiv E0 E0))
  have hωE : Measurable (fun z : E0 × E0 ↦ ‖z.1 - z.2‖ ^ 2) := by fun_prop
  have hωEbot : Measurable (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2) := by fun_prop
  have h01 : proj0 0 ≠ proj0 1 := proj0_ne (by norm_num)
  have h01p : (proj0 0, proj0 0) ≠ (proj0 1, proj0 1) := fun h ↦ h01 (congrArg Prod.fst h)
  have hEFc : IsCoupling γEFDist
      (μDist.map E0.orthogonalProjectionOnto) (νDist.map E0.orthogonalProjectionOnto) := by
    rw [map_proj_μDist, map_proj_νDist]
    exact isCoupling_finMeasure_twoPoint (2 / 3) (1 / 3) (proj0 0) (proj0 1) (proj0 0) (proj0 1)
  have hEFopt : IsGWOptimalCoupling 2 (fun z : E0 × E0 ↦ ‖z.1 - z.2‖ ^ 2)
      (fun z : E0 × E0 ↦ ‖z.1 - z.2‖ ^ 2) γEFDist
      (μDist.map E0.orthogonalProjectionOnto) (νDist.map E0.orthogonalProjectionOnto) := by
    rw [map_proj_μDist, map_proj_νDist]
    exact isGWOpt_twoPoint_diag (2 / 3) (1 / 3) hωE hωE ⟨rfl, rfl, rfl, rfl⟩
  have hmPair : Measurable (subspacePairEquiv E0 E0) :=
    (subspacePairEquiv E0 E0).continuous.measurable
  have hMK_map : γMK₀.map (subspacePairEquiv E0 E0) =
      finMeasure ![2 / 9, 4 / 9, 1 / 9, 2 / 9]
        ![((proj0 0, proj0 0), (orth0 0, orth0 0)),
          ((proj0 0, proj0 0), (orth0 100, orth0 100)),
          ((proj0 1, proj0 1), (orth0 1, orth0 (-1))),
          ((proj0 1, proj0 1), (orth0 3, orth0 (-3)))] := by
    dsimp only [γMK₀]
    rw [twoFiberDiagPlan, map_finMeasure _ _ hmPair]
    congr 1; funext i; fin_cases i <;>
      simp [subspacePairEquiv_apply, orthogonalProjectionOnto_pt,
        orthogonal_orthogonalProjectionOnto_pt]
  have hBot := condDistrib_twoFiber4 h01p
    (NNReal.coe_ne_zero.1 (by push_cast; norm_num))
    (NNReal.coe_ne_zero.1 (by push_cast; norm_num)) hMK_map
  have hBot0 : γBot (proj0 0, proj0 0) =
      finMeasure ![1 / 3, 2 / 3] ![(orth0 0, orth0 0), (orth0 100, orth0 100)] := by
    dsimp only [γBot]; rw [hBot.1, dist_ratios.1, dist_ratios.2.1]
  have hBot1 : γBot (proj0 1, proj0 1) =
      finMeasure ![1 / 3, 2 / 3] ![(orth0 1, orth0 (-1)), (orth0 3, orth0 (-3))] := by
    dsimp only [γBot]; rw [hBot.2, dist_ratios.2.2.1, dist_ratios.2.2.2]
  have hfib_ae : ∀ᵐ p ∂γEFDist, IsGWOptimalCoupling 2 (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2)
      (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2) (γBot p)
      (orthCondKernel E0 μDist p.1) (orthCondKernel E0 νDist p.2) := by
    have hc0 : IsGWOptimalCoupling 2 (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2)
        (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2) (γBot (proj0 0, proj0 0))
        (orthCondKernel E0 μDist (proj0 0)) (orthCondKernel E0 νDist (proj0 0)) := by
      rw [hBot0, cond_μDist.1, cond_νDist.1]
      exact isGWOpt_twoPoint_diag (1 / 3) (2 / 3) hωEbot hωEbot ⟨rfl, rfl, rfl, rfl⟩
    have hc1 : IsGWOptimalCoupling 2 (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2)
        (fun z : E0ᗮ × E0ᗮ ↦ ‖z.1 - z.2‖ ^ 2) (γBot (proj0 1, proj0 1))
        (orthCondKernel E0 μDist (proj0 1)) (orthCondKernel E0 νDist (proj0 1)) := by
      rw [hBot1, cond_μDist.2, cond_νDist.2]
      exact isGWOpt_twoPoint_diag (1 / 3) (2 / 3) hωEbot hωEbot
        (by simp only [distSq_orth0]; norm_num)
    rw [ae_iff, finMeasure_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Measure.dirac_apply]
    rw [Set.indicator_of_notMem (not_not.2 hc0), Set.indicator_of_notMem (not_not.2 hc1),
      mul_zero, mul_zero, add_zero]
  refine ⟨μDist, νDist, hprobμ, hprobν, memLp_id_finMeasure _ _, memLp_id_finMeasure _ _,
    E0, E0, γEFDist, γBot, inferInstance, hEFopt, hfib_ae, ?_, fun _ h ↦ γEFDist_unique h⟩
  refine mongeKnothePlan_mem_subspaceProjCouplings hEFc γBot ?_
  filter_upwards [hfib_ae] with p hp
  exact (isGWOptimalCoupling_iff.1 hp).1

end Papers.arxiv_2110_10932
