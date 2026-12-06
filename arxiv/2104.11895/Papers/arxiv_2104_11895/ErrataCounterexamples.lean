module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Defs
public import Papers.arxiv_2104_11895.GradientDescent
public import Papers.arxiv_2104_11895.Perturbation
public import Papers.arxiv_2104_11895.RandomFeatures
public import Papers.arxiv_2104_11895.SphereBand

import Mathlib.Tactic

/-!
# Errata Counterexamples on Canonical Euclidean and Measure Carriers

Concrete counterexamples on `EuclideanSpace ℝ (Fin d)` and `Measure` carriers for all six errata
groups in `arXiv:2104.11895v1`.

## Main declarations (`Papers.arxiv_2104_11895.*`)
- `counterexample_other_gen_missing_iid`, `counterexample_other_gen_threshold_l1038`,
  `counterexample_other_gen_log_monotonicity_l1040`, `counterexample_gd_n1_all_parts`,
  `counterexample_gd_separable_missing_sqrt_n`, `counterexample_paper_grid_nonneg`,
  `counterexample_claim_concen_3_zero_input`, `outlierDataDist`, `outlierDataDist_def`,
  `telgarskyAssumptions_outlierDataDist`, `counterexample_claim_concen_2_outlier_beta`,
  `cancelDataDist`, `cancelDataDist_def`, `telgarskyAssumptions_cancelDataDist`,
  `counterexample_algo_performance_cancellation`, `counterexample_perturbation_zero_sgn`,
  `counterexample_algo_coeff_k_plus_one_updates`.
-/

public section
noncomputable section

open scoped Real InnerProductSpace BigOperators ENNReal NNReal
open MeasureTheory Metric Set Filter Topology TauCeti TauCeti.Probability

namespace Papers.arxiv_2104_11895

/-! ### Shared Canonical Helpers -/

private lemma maskProd_fnn {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    maskProd x (fnnMasks d j) = x := by ext k; simp

private lemma scaledLogisticLoss_zero : scaledLogisticLoss 0 = (1 / 4 : ℝ) * Real.log 2 := by
  change (1 / 4 : ℝ) * Real.log (1 + Real.exp (4 * 0)) = _; norm_num

private lemma deriv_scaledLogisticLoss_eq (z : ℝ) :
    deriv scaledLogisticLoss z = Real.exp (4 * z) / (1 + Real.exp (4 * z)) := by
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (4 * t)) (4 * Real.exp (4 * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul 4).exp.const_add 1
  have hd : HasDerivAt scaledLogisticLoss (Real.exp (4 * z) / (1 + Real.exp (4 * z))) z := by
    change HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.log (1 + Real.exp (4 * t))) _ z
    convert (hexp.log (by positivity)).const_mul (1 / 4 : ℝ) using 1; ring
  exact hd.deriv

private lemma deriv_scaledLogisticLoss_zero : deriv scaledLogisticLoss 0 = 1 / 2 := by
  rw [deriv_scaledLogisticLoss_eq]; norm_num

private lemma real_log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])

private lemma real_exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero])

private lemma sum_eq_single_zero {α : Type*} [Fintype α] (i0 : α) {f : α → ℝ}
    (hf : ∀ i, i ≠ i0 → f i = 0) : ∑ i : α, f i = f i0 :=
  Finset.sum_eq_single i0 (fun i _ hi ↦ hf i hi) fun h ↦ absurd (Finset.mem_univ _) h

private lemma sum_eq_add_of_pair {α : Type*} [Fintype α] {i1 i2 : α} (hne : i1 ≠ i2)
    {f : α → ℝ} (hf : ∀ i, i ≠ i1 → i ≠ i2 → f i = 0) : ∑ i : α, f i = f i1 + f i2 := by
  classical
  have hc : ∑ i ∈ ({i1, i2} : Finset α)ᶜ, f i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hf i hi.1 hi.2
  rw [← Finset.sum_add_sum_compl {i1, i2}, hc, add_zero, Finset.sum_pair hne]

private lemma ennreal_eq_one {a : ℝ≥0∞} (ha : a ≠ ⊤) (h : a.toReal = 1) : a = 1 :=
  (ENNReal.toReal_eq_toReal_iff' ha (by simp)).mp (by simpa using h)

private lemma hasDerivAt_empiricalLoss_a {d n m : ℕ} {ℓ : ℝ → ℝ} (hℓ : Differentiable ℝ ℓ)
    (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : Fin m → ℝ) (θ : NetParams d m) (j : Fin m) :
    HasDerivAt (fun s : ℝ ↦ empiricalLoss ℓ φ x y lam ⟨Function.update θ.a j s, θ.w⟩)
      (lam j * θ.a j - ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i *
        relu ⟪θ.w j, maskProd (x i) (φ j.1)⟫_ℝ) (θ.a j) := by
  classical
  have ha : ∀ k : Fin m, HasDerivAt (fun s ↦ Function.update θ.a j s k)
      (if k = j then 1 else 0) (θ.a j) := fun k ↦ by
    by_cases hk : k = j
    · subst hk; convert hasDerivAt_id (θ.a k) using 1 <;> [ext s; skip] <;> simp
    · simpa [hk] using hasDerivAt_const (θ.a j) (θ.a k)
  have hnet (i : Fin n) : HasDerivAt (fun s ↦ reluNet φ ⟨Function.update θ.a j s, θ.w⟩ (x i))
      (relu ⟪θ.w j, maskProd (x i) (φ j.1)⟫_ℝ) (θ.a j) := by
    convert HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      (ha k).mul_const (relu ⟪θ.w k, maskProd (x i) (φ k.1)⟫_ℝ) using 1
    · ext s; simp [reluNet_def, Finset.sum_apply]
    · simp
  have hloss : HasDerivAt (fun s ↦ ∑ i : Fin n,
      ℓ (-(y i * reluNet φ ⟨Function.update θ.a j s, θ.w⟩ (x i))))
      (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) *
        (-(y i * relu ⟪θ.w j, maskProd (x i) (φ j.1)⟫_ℝ))) (θ.a j) := by
    convert HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ by
      have hd : HasDerivAt ℓ (deriv ℓ (-(y i * reluNet φ θ (x i))))
          (-(y i * reluNet φ ⟨Function.update θ.a j (θ.a j), θ.w⟩ (x i))) := by
        simpa [Function.update_eq_self] using
          (hℓ.differentiableAt (x := -(y i * reluNet φ θ (x i)))).hasDerivAt
      exact hd.comp (θ.a j) ((hnet i).const_mul (y i)).neg using 1
    ext s; simp [Finset.sum_apply]
  have hreg : HasDerivAt (fun s ↦ regularizer lam ⟨Function.update θ.a j s, θ.w⟩)
      (lam j * θ.a j) (θ.a j) := by
    convert (HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      ((((ha k).pow 2).add_const (‖θ.w k‖ ^ 2)).const_mul (lam k))).const_mul (1 / 2 : ℝ)
      using 1
    · ext s; simp [regularizer_def, Finset.sum_apply]
    · simp; ring
  convert hloss.add hreg using 1
  · ext s; simp [empiricalLoss_def]
  · rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma datasetAssumptions_const_single {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (y : Fin n → ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hx : ∀ i, x i = s • EuclideanSpace.single 0 1) (hy : ∀ i, y i = 1) :
    DatasetAssumptions (fnnMasks 2) x y 0 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hin : ⟪s • e0, s • e0⟫_ℝ = 1 := by
    have : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [real_inner_smul_left, real_inner_smul_right, show ⟪e0, e0⟫_ℝ = 1 by simp [e0]]; nlinarith
  refine ⟨le_rfl, Nat.cast_nonneg n, by norm_num, by norm_num,
    fun i ↦ by rw [hx i, norm_smul, Real.norm_eq_abs, hs_abs, he0, mul_one],
    fun i ↦ Or.inl (hy i), ⟨fun z ↦ relu ⟪s • e0, z⟫_ℝ, ⟨1, ![1], ![s • e0], by decide, by simp,
      fun _ ↦ by simp [norm_smul, hs_abs, he0],
      fun z ↦ by rw [Fin.sum_univ_one]; simp [maskProd_fnn]⟩,
    by rw [show (Finset.univ.filter fun i : Fin n ↦ (1 : ℝ) ≤ y i * relu ⟪s • e0, x i⟫_ℝ) =
          Finset.univ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hx i, hy i]; change (1 : ℝ) ≤ 1 * relu ⟪s • e0, s • e0⟫_ℝ; rw [hin]
        norm_num [relu_def], Finset.card_univ, Fintype.card_fin, sub_zero]⟩⟩

private lemma datasetAssumptions_pm_e0 :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    DatasetAssumptions (fnnMasks 2) ![e0, -e0] ![1, -1] 0 (1 / 2) := by
  intro e0; have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, fun i ↦ by fin_cases i <;> simp [he0],
    fun i ↦ by fin_cases i <;> simp, ⟨fun z ↦ (1 / 2 : ℝ) * z 0, ⟨2, ![1 / 2, -(1 / 2)],
      ![e0, -e0], by decide, by simp [Fin.sum_univ_two]; norm_num,
      fun j ↦ by fin_cases j <;> simp [he0], fun z ↦ ?_⟩, ?_⟩⟩
  · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      maskProd_fnn, inner_neg_left, e0, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_trivial, one_mul, relu_def]
    rcases le_total 0 (z 0) with hz | hz <;>
      [rw [max_eq_left hz, max_eq_right (by linarith)];
       rw [max_eq_right hz, max_eq_left (by linarith)]] <;> ring
  · rw [show (Finset.univ.filter fun i : Fin 2 ↦
        (1 / 2 : ℝ) ≤ (![(1 : ℝ), -1] i) * ((1 / 2 : ℝ) * (![e0, -e0] i) 0)) = Finset.univ by
      ext i; fin_cases i <;> simp [e0], Finset.card_univ, Fintype.card_fin]; norm_num

private lemma integral_sphere_single_ge_half {d : ℕ} (k : Fin d) :
    let E := EuclideanSpace ℝ (Fin d); let e := EuclideanSpace.single k (1 : ℝ)
    (1 / 2 : ℝ) ≤ (1 : ℝ) * ∫ ω : sphere (0 : E) 1,
      (if 0 ≤ ⟪e, (ω : E)⟫_ℝ then ⟪e, e⟫_ℝ else 0) ∂uniformSphereMeasure E := by
  intro E e
  have : Nontrivial E := ⟨⟨e, 0, fun h ↦ by simpa [e] using congrArg (fun z : E ↦ z k) h⟩⟩
  let μ := uniformSphereMeasure E; have : IsProbabilityMeasure μ := inferInstance
  let A : Set (sphere (0 : E) 1) := {ω | 0 ≤ (ω : E) k}
  let B : Set (sphere (0 : E) 1) := {ω | (ω : E) k ≤ 0}
  have hA : MeasurableSet A := (isClosed_le continuous_const
    ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val)).measurableSet
  let negMap : sphere (0 : E) 1 → sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun _ hx ↦ by simpa using hx
  have hneg : Measurable negMap := (((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).continuous.comp
    continuous_subtype_val).subtype_mk _).measurable
  have hAB : μ.real B = μ.real A := by
    rw [show B = negMap ⁻¹' A by ext ω; exact neg_nonneg.symm, ← map_measureReal_apply hneg hA,
      (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).map_uniformSphereMeasure]
  have h1 : μ.real (A ∪ B) = 1 := by
    rw [show A ∪ B = Set.univ by ext ω; simp [A, B, le_total]]; exact probReal_univ
  rw [one_mul, show (fun ω : sphere (0 : E) 1 ↦
      if 0 ≤ ⟪e, (ω : E)⟫_ℝ then ⟪e, e⟫_ℝ else 0) = A.indicator (1 : sphere (0 : E) 1 → ℝ) by
    ext ω; simp [A, e, EuclideanSpace.inner_single_left, Set.indicator_apply],
    integral_indicator_one hA]; linarith [measureReal_union_le (μ := μ) A B]

private lemma telgarsky_of_single_atom {d : ℕ} (k : Fin d)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    (hx : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hy : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    (hmass : (15 / 16 : ℝ≥0∞) ≤ P {(EuclideanSpace.single k (1 : ℝ), (1 : ℝ))}) :
    TelgarskyAssumptions P (1 / 16) (1 / 2) := by
  let E := EuclideanSpace ℝ (Fin d); let e : E := EuclideanSpace.single k 1
  refine ⟨inferInstance, by norm_num, by norm_num, by norm_num, by norm_num, hx, hy,
    ⟨fun _ ↦ e, measurable_const, fun _ ↦ by simp [e, PiLp.norm_single], ?_⟩⟩
  have hm : (15 / 16 : ℝ) ≤ P.real {(e, (1 : ℝ))} := by
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top P {(e, (1 : ℝ))}) hmass
  exact (le_of_eq (by norm_num)).trans (hm.trans (measureReal_mono fun xy hxy ↦ by
    rw [Set.mem_singleton_iff] at hxy; subst hxy; exact integral_sphere_single_ge_half k))

private lemma concen3_zero_empty {M : ℕ} (hM : 0 < M)
    {Ω : Type*} (ω : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let r : ℝ := 1 / 4; let t : ℝ := 1 / 8; let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    {ξ | ∀ β : Fin 1 → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
      ∑ i : Fin 1, β i * ((2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
        |⟪(ω j ξ : EuclideanSpace ℝ (Fin 2)), x i⟫_ℝ| < r).card : ℝ)) ≤
        4 * r * (r * (2 : ℝ) + t) * ∑ i : Fin 1, β i} = ∅ := by
  intro r t x; ext ξ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Fin.sum_univ_one, Fin.sum_univ_one, show (Finset.univ.filter fun j : Fin (2 * M) ↦
      |⟪(ω j ξ : EuclideanSpace ℝ (Fin 2)), x 0⟫_ℝ| < r) = Finset.univ by ext j; simp [x, r],
    Finset.card_univ, Fintype.card_fin, show (1 : ℝ) * ((2 * r / (M : ℝ)) *
      ((2 * M : ℕ) : ℝ)) = 1 by push_cast; dsimp [r]; field_simp; norm_num]; norm_num [r, t]

/-! ### 1. Counterexamples for `thm::other-gen` (`text.tex:578-589, 1038-1040`) -/

/-- Counterexample to `thm::other-gen` (`text.tex:578-589`) without i.i.d. sampling from `P`:
empirical, balanced-weight, stationarity, and `C = 1` dual-correlation bounds hold with
`m ≥ (n + 1)(d - r + 1)`, yet `testError = 1` on a valid `DataDistributionAssumptions` `P`. -/
theorem counterexample_other_gen_missing_iid :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, -e0]; let y : Fin 2 → ℝ := ![1, -1]
    let θ : NetParams 2 3 := ⟨![1, -1, 0], ![e0, -e0, 0]⟩
    let lambda0 : ℝ := deriv scaledLogisticLoss (-1); let lam : Fin 3 → ℝ := fun _ ↦ lambda0
    let P : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := Measure.dirac (-e0, 1)
    IsPeriodicMaskSeries 2 2 (fnnMasks 2) ∧ (2 + 1) * (2 - 2 + 1) ≤ (3 : ℕ) ∧
    0 < lambda0 ∧ (∀ j : Fin 3, lam j ∈ Set.Icc (lambda0 / 2) lambda0) ∧
    LossAssumptions scaledLogisticLoss 4 ∧ DatasetAssumptions (fnnMasks 2) x y 0 (1 / 2) ∧
    (∀ j : Fin 3, ‖θ.w j‖ = |θ.a j|) ∧
    (∀ j : Fin 3, lam j * θ.a j - ∑ i : Fin 2, deriv scaledLogisticLoss
      (-(y i * reluNet (fnnMasks 2) θ (x i))) * y i *
      relu ⟪θ.w j, maskProd (x i) (fnnMasks 2 j.1)⟫_ℝ = 0) ∧
    (∀ j : Fin 3, HasDerivAt (fun s : ℝ ↦
      empiricalLoss scaledLogisticLoss (fnnMasks 2) x y lam ⟨Function.update θ.a j s, θ.w⟩)
      0 (θ.a j)) ∧
    (∀ s : Fin (2 - 2 + 1), ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 →
      dualCorr scaledLogisticLoss (fnnMasks 2) x y θ (fnnMasks 2 s.1) u ≤ 1) ∧
    DataDistributionAssumptions P (fnnMasks 2) 0 1 ∧ testError P (fnnMasks 2) θ = 1 ∧
    P.real {xy : EuclideanSpace ℝ (Fin 2) × ℝ |
      xy.2 * reluNet (fnnMasks 2) θ xy.1 < 0} = 1 := by
  intro e0 x y θ lambda0 lam P
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hloss := lossAssumptions_scaledLogisticLoss
  have hlam0 : 0 < lambda0 := by dsimp [lambda0]; rw [deriv_scaledLogisticLoss_eq]; positivity
  have hnet_e0 : reluNet (fnnMasks 2) θ e0 = 1 := by
    rw [reluNet_def, Fin.sum_univ_three]; simp [θ, maskProd_fnn, inner_neg_left, e0, relu_def]
  have hnet_neg : reluNet (fnnMasks 2) θ (-e0) = -1 := by
    rw [reluNet_def, Fin.sum_univ_three]; simp [θ, maskProd_fnn, e0, relu_def]
  have hgrad_zero : ∀ j : Fin 3, lam j * θ.a j - ∑ i : Fin 2, deriv scaledLogisticLoss
      (-(y i * reluNet (fnnMasks 2) θ (x i))) * y i *
      relu ⟪θ.w j, maskProd (x i) (fnnMasks 2 j.1)⟫_ℝ = 0 := fun j ↦ by
    rw [Fin.sum_univ_two]
    fin_cases j <;> simp [lam, lambda0, θ, x, y, hnet_e0, hnet_neg, maskProd_fnn, e0, relu_def]
  refine ⟨isPeriodicMaskSeries_fnnMasks (by decide), by decide, hlam0,
    fun _ ↦ ⟨by linarith, le_rfl⟩, hloss, datasetAssumptions_pm_e0,
    fun j ↦ by fin_cases j <;> simp [θ, he0], hgrad_zero, fun j ↦ (hgrad_zero j) ▸
      hasDerivAt_empiricalLoss_a hloss.differentiable (fnnMasks 2) x y lam θ j, ?_,
    ⟨inferInstance, le_rfl, by norm_num, by norm_num, by norm_num, by simp [P, he0], by simp [P],
      ⟨fun z ↦ relu (-(z 0)), ⟨1, ![1], ![-e0], by decide, by simp, fun _ ↦ by simp [he0],
        fun z ↦ by rw [Fin.sum_univ_one]; simp [maskProd_fnn, inner_neg_left, e0,
          EuclideanSpace.inner_single_left]⟩, by dsimp only [P]; rw [measureReal_def,
        Measure.dirac_apply_of_mem (by simp [e0, relu_def])]; norm_num⟩⟩,
    by dsimp only [P]; rw [testError_def, measureReal_def,
         Measure.dirac_apply_of_mem (by norm_num [classSign_def, hnet_neg])]; norm_num,
    by dsimp only [P]; rw [measureReal_def, Measure.dirac_apply_of_mem (by simp [hnet_neg])]
       norm_num⟩
  intro s u hu; rw [dualCorr_def, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, x, y, hnet_e0, hnet_neg,
    mul_one, mul_neg, neg_neg, maskProd_fnn, inner_neg_right]
  have hdiff : relu ⟪u, e0⟫_ℝ - relu (-⟪u, e0⟫_ℝ) = ⟪u, e0⟫_ℝ := by
    rw [relu_def, relu_def]; rcases le_total 0 ⟪u, e0⟫_ℝ with h | h <;>
      [rw [max_eq_left h, max_eq_right (by linarith)];
       rw [max_eq_right h, max_eq_left (by linarith)]] <;> ring
  rw [show deriv scaledLogisticLoss (-1) * relu ⟪u, e0⟫_ℝ + -deriv scaledLogisticLoss (-1) *
      relu (-⟪u, e0⟫_ℝ) = deriv scaledLogisticLoss (-1) * (relu ⟪u, e0⟫_ℝ - relu (-⟪u, e0⟫_ℝ))
      by ring, hdiff, abs_mul, abs_of_nonneg (hloss.deriv_nonneg _)]
  have h1 : |⟪u, e0⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm u e0).trans (by simpa [he0] using hu)
  exact (mul_le_mul_of_nonneg_right (hloss.deriv_le_one _) (abs_nonneg _)).trans (by linarith)

/-- Counterexample to `(C + 2E) / (γ n) ≤ exp (-1)` at `text.tex:1038`: at `C = 1, E = 0,
γ = 1, n = 2`, `(1/n) ∑ ℓ'` and `(C + 2E) / (γ n)` both equal `1 / 2 > exp (-1)`. -/
theorem counterexample_other_gen_threshold_l1038 :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e0]; let y : Fin 2 → ℝ := ![1, 1]
    let θ : NetParams 2 1 := 0; let C : ℝ := 1; let E : ℝ := 0; let gamma : ℝ := 1
    LossAssumptions scaledLogisticLoss 4 ∧ DatasetAssumptions (fnnMasks 2) x y E gamma ∧
    (∀ s : Fin (2 - 2 + 1), ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 →
      dualCorr scaledLogisticLoss (fnnMasks 2) x y θ (fnnMasks 2 s.1) u ≤ C) ∧
    (1 / (2 : ℝ)) * ∑ i : Fin 2,
      deriv scaledLogisticLoss (-(y i * reluNet (fnnMasks 2) θ (x i))) = 1 / 2 ∧
    (C + 2 * E) / (gamma * (2 : ℝ)) = 1 / 2 ∧
    Real.exp (-1) < (C + 2 * E) / (gamma * (2 : ℝ)) := by
  intro e0 x y θ C E gamma
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hnet0 : ∀ i : Fin 2, reluNet (fnnMasks 2) θ (x i) = 0 := fun i ↦ by
    rw [reluNet_def, Fin.sum_univ_one]; change (0 : ℝ) * _ = 0; simp
  refine ⟨lossAssumptions_scaledLogisticLoss, datasetAssumptions_const_single x y 1 (Or.inl rfl)
      (fun i ↦ by fin_cases i <;> simp [x, e0]) (fun i ↦ by fin_cases i <;> simp [y]), ?_,
    by rw [Fin.sum_univ_two]; simp [hnet0, deriv_scaledLogisticLoss_zero]; norm_num,
    by norm_num, by dsimp only [C, E, gamma]; norm_num; exact real_exp_neg_one_lt_half⟩
  intro s u hu; rw [dualCorr_def, Fin.sum_univ_two]
  simp_rw [hnet0, mul_zero, neg_zero, deriv_scaledLogisticLoss_zero, maskProd_fnn]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, x, y, mul_one]
  rw [show (1 / 2 : ℝ) * relu ⟪u, e0⟫_ℝ + (1 / 2 : ℝ) * relu ⟪u, e0⟫_ℝ = relu ⟪u, e0⟫_ℝ by ring,
    abs_of_nonneg (relu_nonneg _)]
  exact (relu_le_abs _).trans ((abs_real_inner_le_norm u e0).trans (by simpa [he0] using hu))

/-- Counterexample to `((C + 2E)/(γ n)) ln(γ n / (C + 2E)) ≤ ((C + 2E) ln n) / (γ n)` at
`text.tex:1040`: at `C = 1 / 2, E = 0, γ = 1, n = 4`, `(1 / 8) ln 8 > (1 / 8) ln 4`. -/
theorem counterexample_other_gen_log_monotonicity_l1040 :
    let C : ℝ := 1 / 2; let E : ℝ := 0; let gamma : ℝ := 1; let n : ℕ := 4
    ((C + 2 * E) / (gamma * (n : ℝ))) * Real.log (gamma * (n : ℝ) / (C + 2 * E)) =
      (1 / 8 : ℝ) * Real.log 8 ∧
    (C + 2 * E) * Real.log (n : ℝ) / (gamma * (n : ℝ)) = (1 / 8 : ℝ) * Real.log 4 ∧
    (C + 2 * E) * Real.log (n : ℝ) / (gamma * (n : ℝ)) <
      ((C + 2 * E) / (gamma * (n : ℝ))) * Real.log (gamma * (n : ℝ) / (C + 2 * E)) := by
  intro C E gamma n; have := Real.log_lt_log (by norm_num) (show (4 : ℝ) < 8 by norm_num)
  exact ⟨by norm_num [C, E, gamma, n], by dsimp [C, E, gamma, n]; ring,
    by norm_num [C, E, gamma, n]; linarith⟩

/-! ### 2. Counterexamples for `lemma::gradient-descent` (`text.tex:1562-1573, 1604, 1625`) -/

/-- Counterexample to ALL THREE parts (1)–(3) of `lemma::gradient-descent` (`text.tex:1562-1573`)
under `η_paper = 1 / (72 max(L₀, 2n))`: at `n = 1, m = 1, λ₀ = 1000, a₀ = ![1/100]`,
`η_paper = 1/144` flips `sgn(a₀ 0)`, exceeds `|a₀ 0|/2`, increases loss, and violates (3). -/
theorem counterexample_gd_n1_all_parts :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![e0]; let y : Fin 1 → ℝ := ![1]
    let u : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![e0]; let a0 : Fin 1 → ℝ := ![1 / 100]
    let lambda0 : ℝ := 1000; let lam : Fin 1 → ℝ := ![1000]
    let L0 := balancedEmpiricalLoss scaledLogisticLoss (fnnMasks 2) x y lam u a0
    let etaPaper := 1 / (72 * max L0 (2 * (1 : ℝ)))
    let a := gdIterate scaledLogisticLoss (fnnMasks 2) x y lam u etaPaper a0
    LossAssumptions scaledLogisticLoss 4 ∧ IsPeriodicMaskSeries 2 2 (fnnMasks 2) ∧
    DatasetAssumptions (fnnMasks 2) x y 0 1 ∧ (∀ j : Fin 1, ‖u j‖ = 1) ∧
    Real.sqrt (1 : ℝ) ≤ lambda0 ∧ (∀ j : Fin 1, lam j ∈ Set.Icc (lambda0 / 2) lambda0) ∧
    etaPaper = 1 / 144 ∧ sgn (a 1 0) = -1 ∧ sgn (a 0 0) = 1 ∧ sgn (a 1 0) ≠ sgn (a 0 0) ∧
    |a 0 0| / 2 < |a 1 0 - a 0 0| ∧
    L0 < balancedEmpiricalLoss scaledLogisticLoss (fnnMasks 2) x y lam u (a 1) ∧
    144 * L0 * max L0 (2 * (1 : ℝ)) / (1 : ℝ) <
      (Finset.univ : Finset (Fin 1)).inf' Finset.univ_nonempty
        (fun t ↦ ‖WithLp.toLp 2 (balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u
          (a t.1))‖ ^ 2) := by
  intro e0 x y u a0 lambda0 lam L0 etaPaper a
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hloss := lossAssumptions_scaledLogisticLoss
  have hnet0 : reluNet (fnnMasks 2) (mkBalancedParams a0 u) (x 0) = 1 / 10000 := by
    rw [reluNet_def, Fin.sum_univ_one]
    simp [a0, u, x, real_inner_smul_left, maskProd_fnn, e0, relu_def]; norm_num
  have hL0_lt : L0 < 7 / 20 := by
    have hL0_eq : L0 = scaledLogisticLoss (-1 / 10000) + 1 / 10 := by
      dsimp [L0]; rw [balancedEmpiricalLoss_def, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Fin.isValue, Matrix.cons_val_zero, y, lam, a0, hnet0]; norm_num
    linarith [hloss.monotone (show (-1 / 10000 : ℝ) ≤ 0 by norm_num),
      scaledLogisticLoss_zero, real_log_two_lt_one]
  have hmax : max L0 (2 * (1 : ℝ)) = 2 :=
    (max_eq_right (hL0_lt.le.trans (by norm_num))).trans (by norm_num)
  have heta : etaPaper = 1 / 144 := by dsimp [etaPaper]; rw [hmax]; norm_num
  have hgrad0 : balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u a0 0 =
      20 - (1 / 50 : ℝ) * deriv scaledLogisticLoss (-1 / 10000) := by
    rw [balancedGrad_apply, Fin.sum_univ_one, hnet0]
    simp [x, y, u, a0, lam, maskProd_fnn, e0, relu_def]; ring_nf
  have ha1_lt : a 1 0 < -1 / 10 := by
    have : a 1 0 = 1 / 100 - (1 / 144 : ℝ) *
        balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u a0 0 := by
      dsimp [a]; rw [gdIterate_succ, gdIterate_zero, gdStep_apply, heta]; simp [a0]
    linarith [hloss.deriv_le_one (-1 / 10000)]
  have hsgn1 : sgn (a 1 0) = -1 := sgn_neg (by linarith)
  have hsgn0 : sgn (a 0 0) = 1 := by dsimp [a]; rw [gdIterate_zero]; exact sgn_pos (by simp [a0])
  refine ⟨hloss, isPeriodicMaskSeries_fnnMasks (by decide), datasetAssumptions_const_single x y 1
      (Or.inl rfl) (fun i ↦ by fin_cases i; simp [x, e0]) (fun i ↦ by fin_cases i; simp [y]),
    fun j ↦ by fin_cases j; exact he0, by norm_num [lambda0],
    fun j ↦ by fin_cases j; exact ⟨by norm_num [lam, lambda0], by norm_num [lam, lambda0]⟩,
    heta, hsgn1, hsgn0, by rw [hsgn1, hsgn0]; norm_num,
    by have : a 0 0 = 1 / 100 := by dsimp [a]; simp [a0]
       rw [this, abs_of_neg (by linarith : a 1 0 - 1 / 100 < 0)]; norm_num; linarith,
    by rw [balancedEmpiricalLoss_def, Fin.sum_univ_one, Fin.sum_univ_one]
       have := hloss.nonneg (-(y 0 * reluNet (fnnMasks 2) (mkBalancedParams (a 1) u) (x 0)))
       have : (1 / 100 : ℝ) ≤ a 1 0 ^ 2 := by nlinarith
       have : lam 0 = 1000 := by simp [lam]
       nlinarith,
    by simp only [Finset.univ_unique, Finset.inf'_singleton]
       have hsq : ‖WithLp.toLp 2 (balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u
           (a (default : Fin 1).1))‖ ^ 2 = balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u
           a0 0 ^ 2 := by simp [a, EuclideanSpace.norm_sq_eq]
       have : (999 / 50 : ℝ) ≤ balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u a0 0 := by
         linarith [hloss.deriv_le_one (-1 / 10000)]
       have : (999 / 50 : ℝ) ^ 2 ≤
           balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u a0 0 ^ 2 := by nlinarith
       rw [hsq, hmax]; nlinarith⟩

/-- Counterexample to parts (2) and (3) of `lemma::gradient-descent` (`text.tex:1567-1573, 1625`)
even on a `100%` separable dataset (`γ = 1`), `m ≥ (n + 1)(d - r + 1)`, and `λ₀ ≤ 2n`: at
`n = 160000`, `m = 160001`, `λ₀ = √n = 400`, `a₀ = (20, -20, 0, ...)`,
`u = (e₀, -e₀, e₀, ...)`, `‖∇_a L_n(a₀)‖² / (144 max(L₀, 2n)) > L₀`. -/
theorem counterexample_gd_separable_missing_sqrt_n :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let n : ℕ := 160000; let m : ℕ := 160001
    let x : Fin n → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e0; let y : Fin n → ℝ := fun _ ↦ 1
    let lambda0 : ℝ := 400; let lam : Fin m → ℝ := fun _ ↦ 400
    let a0 : Fin m → ℝ := fun j ↦ if j = 0 then 20 else if j = 1 then -20 else 0
    let u : Fin m → EuclideanSpace ℝ (Fin 2) := fun j ↦ if j = 1 then -e0 else e0
    let L0 := balancedEmpiricalLoss scaledLogisticLoss (fnnMasks 2) x y lam u a0
    let etaPaper := 1 / (72 * max L0 (2 * (n : ℝ)))
    let a := gdIterate scaledLogisticLoss (fnnMasks 2) x y lam u etaPaper a0
    (n + 1) * (2 - 2 + 1) ≤ m ∧ LossAssumptions scaledLogisticLoss 4 ∧
    DatasetAssumptions (fnnMasks 2) x y 0 1 ∧ (∀ j : Fin m, ‖u j‖ = 1) ∧
    Real.sqrt (n : ℝ) ≤ lambda0 ∧ lambda0 ≤ 2 * (n : ℝ) ∧
    (∀ j : Fin m, lam j ∈ Set.Icc (lambda0 / 2) lambda0) ∧
    L0 - balancedEmpiricalLoss scaledLogisticLoss (fnnMasks 2) x y lam u (a 1) ≤ L0 ∧
    L0 < ‖WithLp.toLp 2 (balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u (a 0))‖ ^ 2 /
      (144 * max L0 (2 * (n : ℝ))) ∧
    144 * L0 * max L0 (2 * (n : ℝ)) / (1 : ℝ) <
      (Finset.univ : Finset (Fin 1)).inf' Finset.univ_nonempty
        (fun t ↦ ‖WithLp.toLp 2 (balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u
          (a t.1))‖ ^ 2) := by
  intro e0 n m x y lambda0 lam a0 u L0 etaPaper a
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hloss := lossAssumptions_scaledLogisticLoss; have h10 : (0 : Fin m) ≠ 1 := by decide
  have hnet0 : reluNet (fnnMasks 2) (mkBalancedParams a0 u) e0 = 0 := by
    rw [reluNet_def, sum_eq_add_of_pair h10 fun j hj0 hj1 ↦ by simp [a0, hj0, hj1]]
    simp [a0, u, h10, h10.symm, real_inner_smul_left, maskProd_fnn, e0, relu_def]
  have hL0_eq : L0 = 40000 * Real.log 2 + 320000 := by
    dsimp [L0]; rw [balancedEmpiricalLoss_def,
      sum_eq_add_of_pair h10 fun j hj0 hj1 ↦ by simp [a0, hj0, hj1]]
    simp [x, y, hnet0, Finset.sum_const, n, scaledLogisticLoss_zero, lam, a0, h10.symm]; ring
  have hL0_gt : 320000 < L0 := by rw [hL0_eq]; linarith [Real.log_pos one_lt_two]
  have hL0_lt : L0 < 360000 := by rw [hL0_eq]; linarith [real_log_two_lt_one]
  have hmax : max L0 (2 * (n : ℝ)) = L0 := max_eq_left (by norm_num [n]; linarith)
  have hgrad0 : balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u a0 0 = -3184000 := by
    rw [balancedGrad_apply]; simp [x, y, hnet0, deriv_scaledLogisticLoss_zero, a0, u, lam,
      maskProd_fnn, e0, relu_def, Finset.sum_const, n]; norm_num
  have hgrad1 : balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u a0 1 = -3216000 := by
    rw [balancedGrad_apply]; simp [x, y, hnet0, deriv_scaledLogisticLoss_zero, a0, u, h10.symm, lam,
      maskProd_fnn, e0, relu_def, Finset.sum_const, n]; norm_num
  have hbound : 144 * L0 * max L0 (2 * (n : ℝ)) <
      ‖WithLp.toLp 2 (balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u (a 0))‖ ^ 2 := by
    rw [hmax, show ‖WithLp.toLp 2 (balancedGrad scaledLogisticLoss (fnnMasks 2) x y lam u
          (a 0))‖ ^ 2 = (-3184000 : ℝ) ^ 2 + (-3216000 : ℝ) ^ 2 by
        dsimp [a]; rw [gdIterate_zero, EuclideanSpace.norm_sq_eq,
          sum_eq_add_of_pair h10 fun j hj0 hj1 ↦ by simp [balancedGrad_apply, a0, hj0, hj1]]
        simp only [hgrad0, hgrad1, Real.norm_eq_abs, sq_abs]]
    nlinarith [hL0_gt, hL0_lt]
  have hL1 : 0 ≤ balancedEmpiricalLoss scaledLogisticLoss (fnnMasks 2) x y lam u (a 1) := by
    rw [balancedEmpiricalLoss_def]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ hloss.nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num [lam]) (sq_nonneg _))
  refine ⟨by decide, hloss, datasetAssumptions_const_single x y 1 (Or.inl rfl)
      (fun _ ↦ by simp [x, e0]) (fun _ ↦ by simp [y]),
    fun j ↦ by dsimp [u]; split_ifs <;> simp [he0],
    by rw [show (n : ℝ) = (400 : ℝ) ^ 2 by norm_num [n], Real.sqrt_sq (by norm_num)],
    by norm_num [lambda0, n],
    fun _ ↦ ⟨by norm_num [lam, lambda0], by norm_num [lam, lambda0]⟩, by linarith,
    by rw [lt_div_iff₀ (by rw [hmax]; linarith)]
       linarith [show 144 * L0 * max L0 (2 * (n : ℝ)) = L0 * (144 * max L0 (2 * (n : ℝ))) by ring],
    by simp only [Finset.univ_unique, Finset.inf'_singleton, div_one]; exact hbound⟩

/-! ### 3. Counterexample for Appendix G Grid `𝒜_s` (`text.tex:726, 1657`) -/

/-- Counterexample showing the paper's nonnegative grid `𝒜_s` (`text.tex:726, 1657`) fails when
the maximizing dual direction has negative coordinates: at `d = 2, n = 9, λ₀ = 3 = √n`,
`x _ = -e₀, y _ = 1, θ = 0`, `dualCorr (-e₀) = 9/2 > λ₀` while `dualCorr u = 0` for `u ≥ 0`. -/
theorem counterexample_paper_grid_nonneg :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : Fin 9 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -e0; let y : Fin 9 → ℝ := fun _ ↦ 1
    let θ : NetParams 2 10 := 0; let lambda0 : ℝ := 3
    LossAssumptions scaledLogisticLoss 4 ∧ DatasetAssumptions (fnnMasks 2) x y 0 1 ∧
    lambda0 = Real.sqrt (9 : ℝ) ∧ ‖-e0‖ = 1 ∧
    dualCorr scaledLogisticLoss (fnnMasks 2) x y θ (fnnMasks 2 0) (-e0) = 9 / 2 ∧
    lambda0 < dualCorr scaledLogisticLoss (fnnMasks 2) x y θ (fnnMasks 2 0) (-e0) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2), (∀ k : Fin 2, 0 ≤ u k) →
      dualCorr scaledLogisticLoss (fnnMasks 2) x y θ (fnnMasks 2 0) u = 0 ∧
      lambda0 < |dualCorr scaledLogisticLoss (fnnMasks 2) x y θ (fnnMasks 2 0) u -
        dualCorr scaledLogisticLoss (fnnMasks 2) x y θ (fnnMasks 2 0) (-e0)|) := by
  intro e0 x y θ lambda0
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hnet0 : ∀ i : Fin 9, reluNet (fnnMasks 2) θ (x i) = 0 := fun i ↦ by
    rw [reluNet_def]; change ∑ j : Fin 10, (0 : ℝ) * _ = 0; simp
  have hdn : dualCorr scaledLogisticLoss (fnnMasks 2) x y θ (fnnMasks 2 0) (-e0) = 9 / 2 := by
    rw [dualCorr_def]; simp_rw [hnet0]
    simp [x, y, deriv_scaledLogisticLoss_zero, maskProd_fnn, e0, relu_def]; norm_num
  refine ⟨lossAssumptions_scaledLogisticLoss, datasetAssumptions_const_single x y (-1) (Or.inr rfl)
      (fun _ ↦ by simp [x, e0]) (fun _ ↦ by simp [y]),
    by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], by simp [he0],
    hdn, by rw [hdn]; norm_num [lambda0], fun u hu ↦ ?_⟩
  have hu0 : dualCorr scaledLogisticLoss (fnnMasks 2) x y θ (fnnMasks 2 0) u = 0 := by
    dsimp only [x]
    rw [dualCorr_def, show relu ⟪u, maskProd (-e0) (fnnMasks 2 0)⟫_ℝ = 0 from by
      rw [maskProd_fnn, inner_neg_right, show ⟪u, e0⟫_ℝ = u 0 by
        simp [e0, EuclideanSpace.inner_single_right]]
      exact relu_eq_zero_of_nonpos (neg_nonpos.mpr (hu 0))]; simp
  exact ⟨hu0, by rw [hu0, hdn]; norm_num [lambda0]⟩

/-! ### 4. Counterexample for `claim::concen-3` (`text.tex:2198-2203`) -/

/-- Counterexample to `claim::concen-3` (`text.tex:2198-2203`): when `x_i = 0` (`‖x_i‖ ≤ 1`),
every `ω_j` gives `|⟪ω_j, 0⟫| = 0 < r`, causing deterministic failure (`goodEvent = ∅`,
probability `0 < 1 - 2n exp(-4 M t²)` at `M = 16`, `r = 1/4`, `t = 1/8`). -/
theorem counterexample_claim_concen_3_zero_input :
    (∀ {d n M : ℕ} (hn : 0 < n), 0 < M → ∀ {r t : ℝ}, 0 < r → 0 ≤ t → r * (d : ℝ) + t < 1 →
      ∀ (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      let x : Fin n → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
      let β : Fin n → ℝ := fun i ↦ if i = ⟨0, hn⟩ then 1 else 0
      (∀ i, ‖x i‖ ≤ 1) ∧ (∀ i, β i ∈ Set.Icc 0 1) ∧
      4 * r * (r * (d : ℝ) + t) * (∑ i : Fin n, β i) <
        ∑ i : Fin n, β i * ((2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ))) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (_ : Measure Ω) (M : ℕ), 0 < M →
      ∀ (ω : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      let r : ℝ := 1 / 4; let t : ℝ := 1 / 8
      let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
      {ξ | ∀ β : Fin 1 → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
        ∑ i : Fin 1, β i * ((2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin 2)), x i⟫_ℝ| < r).card : ℝ)) ≤
          4 * r * (r * (2 : ℝ) + t) * ∑ i : Fin 1, β i} = ∅) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Fin (2 * 16) → Ω → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      let r : ℝ := 1 / 4; let t : ℝ := 1 / 8
      let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
      let goodEvent : Set Ω := {ξ | ∀ β : Fin 1 → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
        ∑ i : Fin 1, β i * ((2 * r / (16 : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * 16) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin 2)), x i⟫_ℝ| < r).card : ℝ)) ≤
          4 * r * (r * (2 : ℝ) + t) * ∑ i : Fin 1, β i}
      P.real goodEvent = 0 ∧ 0 < 1 - 2 * (1 : ℝ) * Real.exp (-4 * (16 : ℝ) * t ^ 2)) := by
  refine ⟨?_, fun _ _ hM ω ↦ concen3_zero_empty hM ω, ?_⟩
  swap
  · intro Ω _ P _ ω r t x goodEvent
    exact ⟨by rw [show goodEvent = ∅ from concen3_zero_empty (by decide) ω, measureReal_empty],
      by rw [show -4 * (16 : ℝ) * t ^ 2 = -1 by norm_num [t]]; linarith [real_exp_neg_one_lt_half]⟩
  intro d n M hn hM r t hr _ hsmall ω x β
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcard : ∀ i : Fin n, ((Finset.univ.filter fun j : Fin (2 * M) ↦
      |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ) = 2 * (M : ℝ) := fun i ↦ by
    rw [show (Finset.univ.filter fun j : Fin (2 * M) ↦
        |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r) = Finset.univ by ext j; simp [x, hr],
      Finset.card_univ, Fintype.card_fin]; push_cast; ring
  have hb : ∑ i : Fin n, β i = 1 := by
    rw [sum_eq_single_zero ⟨0, hn⟩ fun i hi ↦ by simp [β, hi]]; simp [β]
  refine ⟨fun _ ↦ by simp [x], fun i ↦ by dsimp [β]; split_ifs <;> norm_num, ?_⟩
  simp_rw [hcard, ← Finset.sum_mul, hb, one_mul, mul_one]
  rw [show (2 * r / (M : ℝ)) * (2 * (M : ℝ)) = 4 * r by field_simp; ring]; nlinarith

/-! ### 5. Counterexamples for `claim::concen-2` and `lemma::algo-performance` / `cor::2` -/

/-- Concrete `1`-dimensional distribution with `15/16` mass on `(e₀, 1)` and `1/16` outlier mass
on `(e₀, -1)`. -/
@[nolint defsWithUnderscore]
def outlierDataDist : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
  (15 / 16 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1, 1) +
    (1 / 16 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1, -1)

/-- Definitional expansion of `outlierDataDist`. -/
lemma outlierDataDist_def :
    outlierDataDist = (15 / 16 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1, 1) +
      (1 / 16 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1, -1) := by rw [outlierDataDist]

/-- `outlierDataDist` satisfies `TelgarskyAssumptions` with `ε = 1 / 16`, `γ = 1 / 2`. -/
theorem telgarskyAssumptions_outlierDataDist :
    TelgarskyAssumptions outlierDataDist (1 / 16) (1 / 2) :=
  have : IsProbabilityMeasure outlierDataDist := ⟨by
    rw [outlierDataDist_def]
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.add_div, show (15 + 1 : ℝ≥0∞) = 16 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  telgarsky_of_single_atom 0 outlierDataDist
    (by rw [ae_iff, outlierDataDist_def]; simp [PiLp.norm_single])
    (by rw [ae_iff, outlierDataDist_def]; simp) (by rw [outlierDataDist_def]; simp)

/-- Counterexample to `claim::concen-2` (`text.tex:2191-2196`) for general `β ∈ [0, 1]^n`:
under `outlierDataDist`, any sample with outlier `(e₀, -1)` admits `β = 1_{i₀}` giving sum `≤ 0`
while `r (γ - 4 ε₀) ∑ β_i > 0`; if both `(e₀, ±1)` appear, no `vbar` avoids failure. -/
theorem counterexample_claim_concen_2_outlier_beta :
    TelgarskyAssumptions outlierDataDist (1 / 16) (1 / 2) ∧
    (∀ {n M : ℕ}, 0 < M → ∀ {x : Fin n → EuclideanSpace ℝ (Fin 1)} {y : Fin n → ℝ}
      (i0 : Fin n), x i0 = EuclideanSpace.single 0 1 ∧ y i0 = -1 →
      ∀ (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) {r eps0 : ℝ},
      0 < r → eps0 < 1 / 8 →
      let β : Fin n → ℝ := fun i ↦ if i = i0 then 1 else 0
      let vbar : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → EuclideanSpace ℝ (Fin 1) :=
        fun _ ↦ EuclideanSpace.single 0 1
      (∀ i, β i ∈ Set.Icc 0 1) ∧
      ∑ i : Fin n, y i * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin 1)), x i⟫_ℝ then ⟪vbar (ω j), x i⟫_ℝ else 0) ≤
        0 ∧ 0 < r * ((1 / 2 : ℝ) - 4 * eps0) * ∑ i : Fin n, β i) ∧
    (∀ {n M : ℕ}, 0 < M → ∀ {x : Fin n → EuclideanSpace ℝ (Fin 1)} {y : Fin n → ℝ}
      (iPos iNeg : Fin n), x iPos = EuclideanSpace.single 0 1 ∧ y iPos = 1 →
      x iNeg = EuclideanSpace.single 0 1 ∧ y iNeg = -1 →
      ∀ (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (vbar : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → EuclideanSpace ℝ (Fin 1))
      {r eps0 : ℝ}, 0 < r → eps0 < 1 / 8 →
      ∃ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) ∧
      ∑ i : Fin n, y i * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin 1)), x i⟫_ℝ then ⟪vbar (ω j), x i⟫_ℝ else 0) ≤
        0 ∧ 0 < r * ((1 / 2 : ℝ) - 4 * eps0) * ∑ i : Fin n, β i) := by
  refine ⟨telgarskyAssumptions_outlierDataDist, ?_, ?_⟩
  · intro n M _ x y i0 hi0 ω r eps0 hr heps0 β vbar
    have hb1 : ∑ i : Fin n, β i = 1 := by
      rw [sum_eq_single_zero i0 fun i hi ↦ by simp [β, hi]]; simp [β]
    refine ⟨fun i ↦ by dsimp [β]; split_ifs <;> norm_num, ?_,
      by rw [hb1, mul_one]; exact mul_pos hr (by linarith)⟩
    rw [sum_eq_single_zero i0 fun i hi ↦ by simp [β, hi]]; simp only [β, ↓reduceIte, mul_one,
      hi0.1, hi0.2]
    have hnn : 0 ≤ (r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin 1)), EuclideanSpace.single 0 1⟫_ℝ then
          ⟪vbar (ω j), EuclideanSpace.single 0 1⟫_ℝ else 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp [vbar])
    linarith
  · intro n M _ x y iPos iNeg hPos hNeg ω vbar r eps0 hr heps0
    set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    set S : ℝ := (r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
      if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin 1)), e0⟫_ℝ then ⟪vbar (ω j), e0⟫_ℝ else 0
    have hmk : ∀ i1 : Fin n, ∑ i : Fin n, (if i = i1 then (1 : ℝ) else 0) = 1 := fun i1 ↦ by
      rw [sum_eq_single_zero i1 fun i hi ↦ by simp [hi]]; simp
    rcases le_total 0 S with hS | hS
    · exact ⟨fun i ↦ if i = iNeg then 1 else 0, fun i ↦ by dsimp; split_ifs <;> norm_num,
        by rw [sum_eq_single_zero iNeg fun i hi ↦ by simp [hi]]; simp [hNeg.1, hNeg.2]; linarith,
        by rw [hmk, mul_one]; exact mul_pos hr (by linarith)⟩
    · exact ⟨fun i ↦ if i = iPos then 1 else 0, fun i ↦ by dsimp; split_ifs <;> norm_num,
        by
          rw [sum_eq_single_zero iPos fun i hi ↦ by simp [hi]]
          simpa [hPos.1, hPos.2, e0, S] using hS,
        by rw [hmk, mul_one]; exact mul_pos hr (by linarith)⟩

/-- Concrete `2`-dimensional distribution with `15/16` mass on `(e₁, 1)` and `1/32` mass each on
`(e₀, 1)` and `(e₀, -1)`. -/
@[nolint defsWithUnderscore]
def cancelDataDist : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (15 / 16 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 1 1, 1) +
    (1 / 32 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1, 1) +
    (1 / 32 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1, -1)

/-- Definitional expansion of `cancelDataDist`. -/
lemma cancelDataDist_def :
    cancelDataDist = (15 / 16 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 1 1, 1) +
      (1 / 32 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1, 1) +
      (1 / 32 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1, -1) := by rw [cancelDataDist]

/-- `cancelDataDist` satisfies `TelgarskyAssumptions` with `ε = 1 / 16`, `γ = 1 / 2`. -/
theorem telgarskyAssumptions_cancelDataDist :
    TelgarskyAssumptions cancelDataDist (1 / 16) (1 / 2) :=
  have : IsProbabilityMeasure cancelDataDist := ⟨by
    rw [cancelDataDist_def]
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [add_assoc, ← ENNReal.add_div, show (1 + 1 : ℝ≥0∞) = 2 by norm_num]
    have h2 : (2 : ℝ≥0∞) / 32 = 1 / 16 := by
      rw [show (2 : ℝ≥0∞) = 2 * 1 by norm_num, show (32 : ℝ≥0∞) = 2 * 16 by norm_num,
        ENNReal.mul_div_mul_left 1 16 (by norm_num) (by norm_num)]
    rw [h2, ← ENNReal.add_div, show (15 + 1 : ℝ≥0∞) = 16 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  telgarsky_of_single_atom 1 cancelDataDist
    (by rw [ae_iff, cancelDataDist_def]; simp [PiLp.norm_single])
    (by rw [ae_iff, cancelDataDist_def]; simp)
    (by rw [cancelDataDist_def]; simp [le_trans le_self_add le_self_add])

/-- Counterexample to the `∑ β_i` lower bound in `text.tex:2253` (`cor::2`): under
`cancelDataDist`, pairing `(e₀, 1)` and `(e₀, -1)` with `β_i = 1` gives `∑ β_i = 2` yet
`∑ i, y_i β_i relu ⟪w, x_i⟫ = 0` identically for EVERY `w : EuclideanSpace ℝ (Fin 2)`. -/
theorem counterexample_algo_performance_cancellation :
    TelgarskyAssumptions cancelDataDist (1 / 16) (1 / 2) ∧
    (∀ {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)} {y : Fin n → ℝ}
      (i1 i2 : Fin n), x i1 = EuclideanSpace.single 0 1 ∧ y i1 = 1 →
      x i2 = EuclideanSpace.single 0 1 ∧ y i2 = -1 →
      ∀ {r eps0 : ℝ}, 0 < r → eps0 < 1 / 8 →
      let β : Fin n → ℝ := fun i ↦ if i = i1 ∨ i = i2 then 1 else 0
      (∀ i, β i ∈ Set.Icc 0 1) ∧ ∑ i : Fin n, β i = 2 ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), ∑ i : Fin n, y i * β i * relu ⟪w, x i⟫_ℝ = 0) ∧
      (0 : ℝ) < (r * ((1 / 2 : ℝ) - 4 * eps0) / 8) * ∑ i : Fin n, β i) := by
  refine ⟨telgarskyAssumptions_cancelDataDist, ?_⟩
  intro n x y i1 i2 h1 h2 r eps0 hr heps0 β
  have hne : i1 ≠ i2 := fun h ↦ by linarith [congrArg y h, h1.2, h2.2]
  have hb : ∑ i : Fin n, β i = 2 := by
    rw [sum_eq_add_of_pair hne fun i hi1 hi2 ↦ by simp [β, hi1, hi2]]; simp [β]; norm_num
  exact ⟨fun i ↦ by dsimp [β]; split_ifs <;> norm_num, hb,
    fun w ↦ by rw [sum_eq_add_of_pair hne fun i hi1 hi2 ↦ by simp [β, hi1, hi2],
      h1.1, h1.2, h2.1, h2.2]; simp [β],
    by rw [hb]; exact mul_pos (div_pos (mul_pos hr (by linarith)) (by norm_num)) (by norm_num)⟩

/-! ### 6. Counterexamples for `lemma::perturbation` (`S = 0`) and `algo::main` (`K + 1`) -/

/-- Counterexample to the `sgn S` formula in `lemma::perturbation` (`text.tex:1366-1367`):
when `S = 0`, `sgn S • v = 0` has norm `0 ≠ 1`, violating unit norm (whereas `perturbationSign`
preserves norm `1`). -/
theorem counterexample_perturbation_zero_sgn :
    (∀ {d : ℕ} (v : EuclideanSpace ℝ (Fin d)), sgn (0 : ℝ) • v = 0 ∧ ‖sgn (0 : ℝ) • v‖ ≠ 1) ∧
    (let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
     let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
     let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, -e0]; let y : Fin 2 → ℝ := ![1, -1]
     let u : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![e0]; let a : Fin 1 → ℝ := ![0]; let v := e1
     let S : ℝ := ∑ i : Fin 2, deriv scaledLogisticLoss
       (-(y i * reluNet (fnnMasks 2) (mkBalancedParams a u) (x i))) * y i *
       relu ⟪v, maskProd (x i) (fnnMasks 2 0)⟫_ℝ
     LossAssumptions scaledLogisticLoss 4 ∧ DatasetAssumptions (fnnMasks 2) x y 0 (1 / 2) ∧
     (∀ j : Fin 1, ‖u j‖ = 1) ∧ |a 0| ≤ 1 / Real.sqrt (4 * (2 : ℝ)) ∧ ‖v‖ = 1 ∧
     S = 0 ∧ ‖sgn S • v‖ = 0 ∧ ‖sgn S • v‖ ≠ 1 ∧ ‖perturbationSign S • v‖ = 1) := by
  refine ⟨fun v ↦ ⟨by simp, by simp⟩, ?_⟩; intro e0 e1 x y u a v S
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  have hS : S = 0 := by
    dsimp [S]; rw [Fin.sum_univ_two]; simp [x, v, maskProd_fnn, inner_neg_right,
      show ⟪e1, e0⟫_ℝ = 0 by simp [e1, e0, EuclideanSpace.inner_single_left], relu_def]
  exact ⟨lossAssumptions_scaledLogisticLoss, datasetAssumptions_pm_e0,
    fun j ↦ by fin_cases j; exact he0, by simp [a], he1, hS,
    by simp [hS], by simp [hS], by simp [hS, v, he1]⟩

/-- Counterexample to the loop-index bound in `algo::main` (`text.tex:603, 607, 614, 2024`):
when `L₀ = 2n = K` is an integer, `k = 0..K` makes `K + 1` updates of `λ₀ / (2K)`, dropping `λ`
below `λ₀ / 2`. Witnessed algebraically and concretely at `n = 1, L₀ = 2, K = 2`. -/
theorem counterexample_algo_coeff_k_plus_one_updates :
    (∀ {K : ℕ}, 0 < K → ∀ {lambda0 : ℝ}, 0 < lambda0 →
      lambda0 - ((K + 1 : ℕ) : ℝ) * (lambda0 / (2 * (K : ℝ))) < lambda0 / 2) ∧
    (let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
     let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![e0]; let y : Fin 1 → ℝ := ![1]
     let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e0]; let a0 : Fin 2 → ℝ := ![1, 0]
     let lambda0 : ℝ := 2 - scaledLogisticLoss (-1)
     let L0 := balancedEmpiricalLoss scaledLogisticLoss (fnnMasks 2) x y (fun _ ↦ lambda0) u a0
     LossAssumptions scaledLogisticLoss 4 ∧ DatasetAssumptions (fnnMasks 2) x y 0 1 ∧
     (∀ j : Fin 2, |a0 j| ≤ 1) ∧ (∀ j : Fin 2, ‖u j‖ = 1) ∧ Real.sqrt (1 : ℝ) ≤ lambda0 ∧
     L0 = 2 * (1 : ℝ) ∧ max (Nat.ceil L0) (2 * 1) = 2 ∧
     lambda0 - (3 : ℝ) * (lambda0 / (2 * (2 : ℝ))) = lambda0 / 4 ∧
     lambda0 - (3 : ℝ) * (lambda0 / (2 * (2 : ℝ))) < lambda0 / 2) := by
  refine ⟨fun {K} hK {lambda0} hlam0 ↦ by
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have : lambda0 / 2 - (lambda0 - ((K + 1 : ℕ) : ℝ) * (lambda0 / (2 * (K : ℝ)))) =
        lambda0 / (2 * (K : ℝ)) := by push_cast; field_simp; ring
    linarith [show 0 < lambda0 / (2 * (K : ℝ)) by positivity], ?_⟩
  intro e0 x y u a0 lambda0 L0
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hloss := lossAssumptions_scaledLogisticLoss
  have hlam0_ge : Real.sqrt (1 : ℝ) ≤ lambda0 := by
    rw [Real.sqrt_one]; dsimp [lambda0]
    linarith [hloss.monotone (show (-1 : ℝ) ≤ 0 by norm_num),
      scaledLogisticLoss_zero, real_log_two_lt_one]
  have hL0 : L0 = 2 * (1 : ℝ) := by
    have hnet0 : reluNet (fnnMasks 2) (mkBalancedParams a0 u) (x 0) = 1 := by
      rw [reluNet_def, Fin.sum_univ_two]; simp [a0, u, x, maskProd_fnn, e0, relu_def]
    dsimp [L0]; rw [balancedEmpiricalLoss_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [y, hnet0, a0, lambda0]
  exact ⟨hloss, datasetAssumptions_const_single x y 1 (Or.inl rfl)
      (fun i ↦ by fin_cases i; simp [x, e0]) (fun i ↦ by fin_cases i; simp [y]),
    fun j ↦ by fin_cases j <;> norm_num [a0], fun j ↦ by fin_cases j <;> exact he0,
    hlam0_ge, hL0, by rw [hL0]; norm_num, by ring,
    by linarith [show (1 : ℝ) ≤ lambda0 by simpa using hlam0_ge]⟩

end Papers.arxiv_2104_11895
