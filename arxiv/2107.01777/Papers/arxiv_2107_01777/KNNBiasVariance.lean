module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2107_01777.KNNDefs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic

/-!
# Sample Law, Smoothing-Bias, and Label-Noise Variance Bounds for $k$NN Regression

Constructs the joint $n$-sample product law for $(X_1, \dots, X_n, Y_1, \dots, Y_n)$ as a
composition product of $P_X^{\otimes n}$ with the conditional Bernoulli label kernel (proving
exact equality with the $n$-fold i.i.d. measure `Measure.pi (fun _ => PXY)`), and proves the
uniform smoothing-bias tail bound (`appendix.tex:705-717`) and conditional Bernstein variance
bounds (`appendix.tex:720-767`) used in Theorem 15 (`thm:unif_convergence`) of Singh and Khim,
*Optimal Binary Classification Beyond Accuracy* (`arXiv:2107.01777`).

## Main declarations

- `condBernoulliLaw`, `piCondBernoulliLaw`, `piCondBernoulliKernel`, `knnSampleMeasure`,
  `map_pi_eq_knnSampleMeasure`: conditional Bernoulli label kernel, joint $n$-sample law, and
  exact identification with i.i.d. sampling from `PXY`.
- `knn_bias_measurable_bad_event`, `knn_bias_uniform_bound`: uniform smoothing-bias bound via
  `Metric.openCoveringNumber` and `MultiplicativeChernoff`.
- `knn_fixed_subset_bernstein`, `knn_variance_finset_union_bound`,
  `knn_variance_conditional_bound_ballRealizable`, `knn_variance_conditional_bound`,
  `bernstein_quadratic_inversion`: conditional Bernstein concentration via
  `PaperLib.Probability.Concentration.Bennett` and its quadratic inversion.

## Source correspondence

- `appendix.tex:705-767` (Proof of `thm:unif_convergence`, smoothing bias and label-noise
  variance steps).

## Formalization Notes

See `Papers/arxiv_2107_01777/KNNTieErratum.lean` and `README.md#formalization-notes` for
the $|\Sigma| \le S(n)$ tie-breaking erratum (`appendix.tex:722`).
-/

public section

namespace Papers.arxiv_2107_01777

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Conditional Bernoulli Kernel and Joint i.i.d. Sample Measure -/

section SampleMeasure

/-- Conditional Bernoulli label distribution on `Bool` given covariate `x : X`. -/
noncomputable def condBernoulliLaw {X : Type*} (η : X → ℝ)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (x : X) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨η x, hηI x⟩

instance instIsProbabilityMeasureCondBernoulliLaw {X : Type*} (η : X → ℝ)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    IsProbabilityMeasure (condBernoulliLaw η hηI x) := by
  dsimp [condBernoulliLaw]; infer_instance

/-- Conditional product Bernoulli distribution of labels `ys : Fin n → Bool` given covariates
`xs : Fin n → X`. -/
noncomputable def piCondBernoulliLaw {X : Type*} {n : ℕ} (η : X → ℝ)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (xs : Fin n → X) : Measure (Fin n → Bool) :=
  Measure.pi fun i : Fin n => condBernoulliLaw η hηI (xs i)

theorem piCondBernoulliLaw_def {X : Type*} {n : ℕ} (η : X → ℝ)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (xs : Fin n → X) :
    piCondBernoulliLaw η hηI xs =
      Measure.pi fun i : Fin n => condBernoulliLaw η hηI (xs i) := by rfl

instance instIsProbabilityMeasurePiCondBernoulliLaw {X : Type*} {n : ℕ} (η : X → ℝ)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (xs : Fin n → X) :
    IsProbabilityMeasure (piCondBernoulliLaw η hηI xs) := by
  rw [piCondBernoulliLaw_def]; infer_instance

private lemma condBernoulliLaw_singleton {X : Type*} (η : X → ℝ)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (x : X) (b : Bool) :
    condBernoulliLaw η hηI x {b} = ENNReal.ofReal (if b then η x else 1 - η x) := by
  cases b
  · rw [condBernoulliLaw, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) (by simp)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (hηI x).2)]
    congr 1
  · rw [condBernoulliLaw, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (by simp) (by simp)]
    simp only [↓reduceIte]
    rw [ENNReal.ofReal_eq_coe_nnreal (hηI x).1]
    congr 1

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_condBernoulliLaw_singleton (η : X → ℝ) (hη : Measurable η)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    Measurable fun x : X => condBernoulliLaw η hηI x {b} := by
  simp_rw [condBernoulliLaw_singleton]
  cases b
  · exact ENNReal.measurable_ofReal.comp (measurable_const.sub hη)
  · exact ENNReal.measurable_ofReal.comp hη

/-- Markov kernel mapping covariate tuples `xs : Fin n → X` to their conditional product Bernoulli
label distribution `piCondBernoulliLaw η hηI xs`. -/
noncomputable def piCondBernoulliKernel (n : ℕ) (η : X → ℝ) (hη : Measurable η)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.Kernel (Fin n → X) (Fin n → Bool) where
  toFun := piCondBernoulliLaw η hηI
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    let S : Finset (Fin n → Bool) := Finset.univ.filter fun ys : Fin n → Bool => ys ∈ s
    have heq : (fun xs : Fin n → X => piCondBernoulliLaw η hηI xs s) =
        fun xs => ∑ ys ∈ S, ∏ i : Fin n, condBernoulliLaw η hηI (xs i) {ys i} := by
      funext xs
      have hs : s = ⋃ ys ∈ S, ({ys} : Set (Fin n → Bool)) := by
        ext ys; simp [S]
      have hdisj : (S : Set (Fin n → Bool)).PairwiseDisjoint
          fun ys => ({ys} : Set (Fin n → Bool)) :=
        fun _ _ _ _ hne => Set.disjoint_singleton.mpr hne
      conv_lhs => rw [hs]
      rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_singleton _]
      refine Finset.sum_congr rfl fun ys _ => ?_
      rw [piCondBernoulliLaw_def, Measure.pi_singleton]
    rw [heq]
    refine Finset.measurable_sum _ fun ys _ => Finset.measurable_prod _ fun i _ => ?_
    exact (measurable_condBernoulliLaw_singleton η hη hηI (ys i)).comp (measurable_pi_apply i)

theorem piCondBernoulliKernel_apply (n : ℕ) (η : X → ℝ) (hη : Measurable η)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (xs : Fin n → X) :
    piCondBernoulliKernel n η hη hηI xs = piCondBernoulliLaw η hηI xs := by rfl

instance instIsMarkovKernelPiCondBernoulliKernel (n : ℕ) (η : X → ℝ) (hη : Measurable η)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (piCondBernoulliKernel n η hη hηI) where
  isProbabilityMeasure xs := by
    rw [piCondBernoulliKernel_apply]; infer_instance

/-- Joint $n$-sample distribution on `(Fin n → X) × (Fin n → Bool)` generated by i.i.d. covariates
from `PX` and conditional Bernoulli labels with regression function `η`. -/
noncomputable def knnSampleMeasure (PX : Measure X) (n : ℕ) (η : X → ℝ) (hη : Measurable η)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    Measure ((Fin n → X) × (Fin n → Bool)) :=
  (Measure.pi fun _ : Fin n => PX) ⊗ₘ piCondBernoulliKernel n η hη hηI

theorem knnSampleMeasure_def (PX : Measure X) (n : ℕ) (η : X → ℝ) (hη : Measurable η)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    knnSampleMeasure PX n η hη hηI =
      (Measure.pi fun _ : Fin n => PX) ⊗ₘ piCondBernoulliKernel n η hη hηI := by rfl

instance instIsProbabilityMeasureKnnSampleMeasure (PX : Measure X) [IsProbabilityMeasure PX]
    (n : ℕ) (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (knnSampleMeasure PX n η hη hηI) := by
  rw [knnSampleMeasure_def]; infer_instance

private lemma lintegral_pi_prod_eq_prod (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ {n : ℕ} (f : Fin n → X → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ xs : Fin n → X, (∏ i : Fin n, f i (xs i)) ∂(Measure.pi fun _ : Fin n => μ) =
        ∏ i : Fin n, ∫⁻ x : X, f i x ∂μ
  | 0, f, _ => by simp
  | n + 1, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    let g : X × (Fin n → X) → ℝ≥0∞ := fun p => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
    have hg : Measurable g := ((hf 0).comp measurable_fst).mul
      (Finset.measurable_prod _ fun j _ =>
        (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
    have hmap := lintegral_map (μ := Measure.pi fun _ : Fin (n + 1) => μ) hg e.measurable
    rw [hmp.map_eq] at hmap
    have hcomp : (fun xs : Fin (n + 1) → X => ∏ i : Fin (n + 1), f i (xs i)) =
        fun xs => g (e xs) := by funext xs; simp [g, e, Fin.prod_univ_succ, Fin.tail]
    rw [hcomp, ← hmap]
    dsimp only [g]
    rw [lintegral_prod_mul (f := f 0) (g := fun xs : Fin n → X => ∏ j : Fin n, f j.succ (xs j))
        (hf 0).aemeasurable
        (Finset.measurable_prod _ fun j _ =>
          (hf j.succ).comp (measurable_pi_apply j)).aemeasurable,
      lintegral_pi_prod_eq_prod μ (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

/-- Exact identification between the $n$-fold i.i.d. law `Measure.pi (fun _ : Fin n => PXY)` on
`Fin n → X × Bool` and `knnSampleMeasure (PXY.map Prod.fst) n η hη hηI`. -/
theorem map_pi_eq_knnSampleMeasure (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (n : ℕ) (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ A : Set X, MeasurableSet A →
      PXY.real (A ×ˢ {true}) = ∫ x in A, η x ∂(PXY.map Prod.fst)) :
    (Measure.pi fun _ : Fin n => PXY).map
        (fun xy : Fin n → X × Bool => (fun i => (xy i).1, fun i => (xy i).2)) =
      knnSampleMeasure (PXY.map Prod.fst) n η hη hηI := by
  let PX : Measure X := PXY.map Prod.fst
  have : IsProbabilityMeasure PX :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let split : (Fin n → X × Bool) → (Fin n → X) × (Fin n → Bool) :=
    fun xy => (fun i => (xy i).1, fun i => (xy i).2)
  have hsplit_meas : Measurable split :=
    (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))
  have hsingle : ∀ (A : Set X) (hA : MeasurableSet A) (b : Bool),
      PXY (A ×ˢ {b}) = ∫⁻ x in A, condBernoulliLaw η hηI x {b} ∂PX := by
    intro A hA b
    have htrue : PXY (A ×ˢ {true}) = ∫⁻ x in A, ENNReal.ofReal (η x) ∂PX := by
      have hfin : PXY (A ×ˢ {true}) ≠ ⊤ := measure_ne_top PXY _
      have hint : IntegrableOn η A PX :=
        (Integrable.of_mem_Icc 0 1 hη.aemeasurable (ae_of_all _ hηI)).integrableOn
      have hnn : 0 ≤ᵐ[PX.restrict A] η := ae_of_all _ fun x => (hηI x).1
      rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hcond A hA,
        ofReal_integral_eq_lintegral_ofReal hint hnn]
    cases b
    · have hdisj : Disjoint (A ×ˢ ({true} : Set Bool)) (A ×ˢ {false}) :=
        Set.disjoint_iff.mpr fun p ⟨h1, h2⟩ => by
          have h1' : p.2 = true := h1.2
          have h2' : p.2 = false := h2.2
          exact Bool.noConfusion (h1'.symm.trans h2')
      have hunion : A ×ˢ ({true} : Set Bool) ∪ A ×ˢ {false} = Prod.fst ⁻¹' A := by
        ext ⟨x, y⟩; cases y <;> simp
      have hsum : PXY (A ×ˢ {true}) + PXY (A ×ˢ {false}) = PX A := by
        rw [← measure_union hdisj (hA.prod (measurableSet_singleton false)), hunion,
          Measure.map_apply measurable_fst hA]
      have hsum_int :
          (∫⁻ x in A, ENNReal.ofReal (η x) ∂PX) + (∫⁻ x in A, ENNReal.ofReal (1 - η x) ∂PX) =
            PX A := by
        rw [← lintegral_add_left (f := fun x => ENNReal.ofReal (η x))
          (ENNReal.measurable_ofReal.comp hη)]
        have h1 : (fun x => ENNReal.ofReal (η x) + ENNReal.ofReal (1 - η x)) = fun _ => 1 := by
          funext x
          rw [← ENNReal.ofReal_add (hηI x).1 (sub_nonneg.mpr (hηI x).2), add_sub_cancel,
            ENNReal.ofReal_one]
        simp [h1]
      have hlt : PXY (A ×ˢ {true}) ≠ ⊤ := measure_ne_top PXY _
      simp_rw [condBernoulliLaw_singleton]
      exact (ENNReal.add_right_inj hlt).mp (by rw [hsum, ← hsum_int, htrue]; rfl)
    · simp_rw [condBernoulliLaw_singleton]; exact htrue
  have hslice : ∀ (ys : Fin n → Bool) (S : Set (Fin n → X)), MeasurableSet S →
      ((Measure.pi fun _ : Fin n => PXY).map split) (S ×ˢ {ys}) =
        (knnSampleMeasure PX n η hη hηI) (S ×ˢ {ys}) := by
    intro ys
    let f : Fin n → X → ℝ≥0∞ := fun i x => condBernoulliLaw η hηI x {ys i}
    have hf : ∀ i, Measurable (f i) := fun i =>
      measurable_condBernoulliLaw_singleton η hη hηI (ys i)
    let μi : Fin n → Measure X := fun i => PX.withDensity (f i)
    have hfin_μi : ∀ i, IsFiniteMeasure (μi i) := fun i => by
      refine ⟨?_⟩
      have hle : μi i Set.univ ≤ PX Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        calc ∫⁻ x, f i x ∂PX ≤ ∫⁻ _x, 1 ∂PX := lintegral_mono fun x => prob_le_one
          _ = PX Set.univ := by simp
      exact hle.trans_lt (measure_lt_top PX _)
    have hν₁_eq : Measure.pi μi =
        Measure.ofMeasurable
          (fun S _ => ((Measure.pi fun _ : Fin n => PXY).map split) (S ×ˢ {ys}))
          (by simp)
          (fun g hg hdisj => by
            have hprod : (⋃ k, g k) ×ˢ ({ys} : Set (Fin n → Bool)) = ⋃ k, g k ×ˢ {ys} := by
              ext ⟨xs, y⟩; simp
            rw [hprod, measure_iUnion]
            · intro i j hij
              exact Set.disjoint_iff.mpr fun p ⟨h1, h2⟩ =>
                Set.disjoint_left.mp (hdisj hij) h1.1 h2.1
            · exact fun k => (hg k).prod (measurableSet_singleton ys)) := by
      refine Measure.pi_eq fun A hA => ?_
      rw [Measure.ofMeasurable_apply _ (MeasurableSet.univ_pi hA),
        Measure.map_apply hsplit_meas
          ((MeasurableSet.univ_pi hA).prod (measurableSet_singleton ys))]
      have hpre : split ⁻¹' (Set.univ.pi A ×ˢ {ys}) = Set.univ.pi fun i => A i ×ˢ {ys i} := by
        ext xy
        simp only [split, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Set.mem_singleton_iff,
          funext_iff]
        exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hsingle (A i) (hA i) (ys i), withDensity_apply _ (hA i)]
    have hν₂_eq : Measure.pi μi =
        Measure.ofMeasurable
          (fun S _ => (knnSampleMeasure PX n η hη hηI) (S ×ˢ {ys}))
          (by simp)
          (fun g hg hdisj => by
            have hprod : (⋃ k, g k) ×ˢ ({ys} : Set (Fin n → Bool)) = ⋃ k, g k ×ˢ {ys} := by
              ext ⟨xs, y⟩; simp
            rw [hprod, measure_iUnion]
            · intro i j hij
              exact Set.disjoint_iff.mpr fun p ⟨h1, h2⟩ =>
                Set.disjoint_left.mp (hdisj hij) h1.1 h2.1
            · exact fun k => (hg k).prod (measurableSet_singleton ys)) := by
      refine Measure.pi_eq fun A hA => ?_
      rw [Measure.ofMeasurable_apply _ (MeasurableSet.univ_pi hA), knnSampleMeasure_def,
        Measure.compProd_apply_prod (MeasurableSet.univ_pi hA) (measurableSet_singleton ys)]
      have hprod_ind :
          (fun xs : Fin n → X =>
              (Set.univ.pi A).indicator (fun xs => ∏ i : Fin n, f i (xs i)) xs) =
            fun xs => ∏ i : Fin n, (A i).indicator (f i) (xs i) := by
        funext xs
        by_cases hxs : xs ∈ Set.univ.pi A
        · rw [Set.indicator_of_mem hxs]
          exact Finset.prod_congr rfl fun i _ =>
            (Set.indicator_of_mem (hxs i (Set.mem_univ i)) _).symm
        · rw [Set.indicator_of_notMem hxs]
          simp only [Set.mem_univ_pi, not_forall] at hxs
          rcases hxs with ⟨i, hi⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
      calc ∫⁻ xs in Set.univ.pi A,
              piCondBernoulliKernel n η hη hηI xs {ys} ∂(Measure.pi fun _ => PX)
          = ∫⁻ xs in Set.univ.pi A, (∏ i : Fin n, f i (xs i)) ∂(Measure.pi fun _ => PX) := by
              refine setLIntegral_congr_fun (MeasurableSet.univ_pi hA) fun xs _ => ?_
              rw [piCondBernoulliKernel_apply, piCondBernoulliLaw_def, Measure.pi_singleton]
        _ = ∫⁻ xs, (Set.univ.pi A).indicator (fun xs => ∏ i : Fin n, f i (xs i)) xs
              ∂(Measure.pi fun _ => PX) := (lintegral_indicator (MeasurableSet.univ_pi hA) _).symm
        _ = ∫⁻ xs, (∏ i : Fin n, (A i).indicator (f i) (xs i)) ∂(Measure.pi fun _ => PX) := by
              rw [hprod_ind]
        _ = ∏ i : Fin n, ∫⁻ x, (A i).indicator (f i) x ∂PX :=
              lintegral_pi_prod_eq_prod PX (fun i => (A i).indicator (f i))
                fun i => (hf i).indicator (hA i)
        _ = ∏ i : Fin n, μi i (A i) := Finset.prod_congr rfl fun i _ => by
              rw [lintegral_indicator (hA i), withDensity_apply _ (hA i)]
    intro S hS
    have hEq := hν₁_eq.symm.trans hν₂_eq
    have happ := congrArg (fun m : Measure (Fin n → X) => m S) hEq
    simpa [Measure.ofMeasurable_apply _ hS] using happ
  ext E hE
  have hE_union : E = ⋃ ys ∈ (Finset.univ : Finset (Fin n → Bool)),
      ({xs : Fin n → X | (xs, ys) ∈ E} ×ˢ ({ys} : Set (Fin n → Bool))) := by
    ext ⟨xs, ys⟩; simp
  have hdisj : ((Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)).PairwiseDisjoint
      fun ys => {xs : Fin n → X | (xs, ys) ∈ E} ×ˢ ({ys} : Set (Fin n → Bool)) :=
    fun y₁ _ y₂ _ hne => Set.disjoint_iff.mpr fun p ⟨h1, h2⟩ => hne (h1.2.symm.trans h2.2)
  have hmeas_slice : ∀ ys : Fin n → Bool, MeasurableSet {xs : Fin n → X | (xs, ys) ∈ E} :=
    fun ys => measurable_prodMk_right hE
  conv_lhs => rw [hE_union]
  conv_rhs => rw [hE_union]
  rw [measure_biUnion_finset hdisj fun ys _ => (hmeas_slice ys).prod (measurableSet_singleton ys),
    measure_biUnion_finset hdisj fun ys _ => (hmeas_slice ys).prod (measurableSet_singleton ys)]
  exact Finset.sum_congr rfl fun ys _ => hslice ys _ (hmeas_slice ys)

end SampleMeasure

/-! ### Uniform Smoothing-Bias Bound (`appendix.tex:705-717`) -/

section BiasBound

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Explicit measurable bad-coverage event for the smoothing-bias proof (`appendix.tex:705-717`). -/
theorem knn_bias_measurable_bad_event {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d r : ℝ} {L α : ℝ≥0} {η ζ : X → ℝ} {n k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ n)
    (hdense : IsDenseCovariates PX pStar epsStar d)
    (huci : IsUniformClassImbalance η ζ r)
    (hholder : IsHolderReg ζ L α)
    (hkn : (k : ℝ) / (n : ℝ) ≤ pStar * epsStar ^ d / 2) :
    let ρ₀ : ℝ := (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ (1 / d)
    ∃ E : Set (Fin n → X), MeasurableSet E ∧
      (Measure.pi fun _ : Fin n => PX).real E ≤
        ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) ∧
      ∀ xs : Fin n → X, xs ∉ E → ∀ x : X,
        |η x - knnSmoothMean k hk xs η x| ≤
          (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r * (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) := by
  intro ρ₀
  obtain ⟨hp, heps, hd, hlow⟩ := (isDenseCovariates_def PX pStar epsStar d).mp hdense
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hk_pos.trans_le hk
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have harg_pos : 0 < 2 * (k : ℝ) / (pStar * (n : ℝ)) := by positivity
  have hρ₀_pos : 0 < ρ₀ := Real.rpow_pos_of_pos harg_pos _
  have harg_le : 2 * (k : ℝ) / (pStar * (n : ℝ)) ≤ epsStar ^ d := by
    rw [div_le_iff₀ (mul_pos hp hn_pos)]
    have hkn' : (k : ℝ) ≤ (pStar * epsStar ^ d / 2) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hkn
    linarith
  have hρ₀_le : ρ₀ ≤ epsStar := by
    calc ρ₀ ≤ (epsStar ^ d) ^ (1 / d) :=
          Real.rpow_le_rpow harg_pos.le harg_le (by positivity)
      _ = epsStar := by
          rw [← Real.rpow_mul heps.le, mul_one_div_cancel hd.ne', Real.rpow_one]
  have hρ₀_pow : pStar * ρ₀ ^ d = 2 * (k : ℝ) / (n : ℝ) := by
    have hpow : ρ₀ ^ d = 2 * (k : ℝ) / (pStar * (n : ℝ)) := by
      dsimp only [ρ₀]
      rw [← Real.rpow_mul harg_pos.le, one_div_mul_cancel hd.ne', Real.rpow_one]
    rw [hpow]
    field_simp [hp.ne', hn_pos.ne']
  have hcov_lt : coveringNumber X ρ₀ < ⊤ := hdense.coveringNumber_lt_top hρ₀_pos
  obtain ⟨s, hs_card, hs_cov⟩ := exists_finset_ball_cover_of_coveringNumber_lt_top hcov_lt
  let PXn : Measure (Fin n → X) := Measure.pi fun _ : Fin n => PX
  let ind (c : X) (i : Fin n) (xs : Fin n → X) : ℝ :=
    (Metric.ball c ρ₀).indicator (fun _ => (1 : ℝ)) (xs i)
  let E : Set (Fin n → X) := ⋃ c ∈ s, { xs : Fin n → X | ∑ i : Fin n, ind c i xs < (k : ℝ) }
  have hmeas_ind : ∀ c i, Measurable (ind c i) := fun c i =>
    (measurable_const.indicator isOpen_ball.measurableSet).comp (measurable_pi_apply i)
  have hE_meas : MeasurableSet E :=
    Finset.measurableSet_biUnion s fun c _ =>
      measurableSet_lt (Finset.measurable_sum _ fun i _ => hmeas_ind c i) measurable_const
  have hball_prob : ∀ c : X,
      PXn.real { xs : Fin n → X | ∑ i : Fin n, ind c i xs < (k : ℝ) } ≤
        Real.exp (-(k : ℝ) / 4) := by
    intro c
    have hindep : iIndepFun (ind c) PXn :=
      iIndepFun_pi fun _ => (measurable_const.indicator isOpen_ball.measurableSet).aemeasurable
    have h01 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ∀ᵐ xs ∂PXn, ind c i xs ∈ Set.Icc (0 : ℝ) 1 := fun i _ =>
      ae_of_all _ fun xs => by
        dsimp only [ind]
        by_cases h : xs i ∈ Metric.ball c ρ₀ <;> simp [h]
    have hmean_i : ∀ i : Fin n, PXn[ind c i] = PX.real (Metric.ball c ρ₀) := fun i => by
      have hmp : MeasurePreserving (Function.eval i) PXn PX :=
        measurePreserving_eval (fun _ : Fin n => PX) i
      have hmap := integral_map (μ := PXn) (φ := Function.eval i)
        (f := (Metric.ball c ρ₀).indicator (fun _ => (1 : ℝ)))
        (measurable_pi_apply i).aemeasurable
        (measurable_const.indicator isOpen_ball.measurableSet).aestronglyMeasurable
      rw [hmp.map_eq] at hmap
      change ∫ xs, (Metric.ball c ρ₀).indicator (fun _ => (1 : ℝ)) (xs i) ∂PXn = _
      rw [← hmap, integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
        mul_one]
    set m : ℝ := ∑ i ∈ (Finset.univ : Finset (Fin n)), PXn[ind c i]
    have hm_eq : m = (n : ℝ) * PX.real (Metric.ball c ρ₀) := by simp [m, hmean_i]
    have hm_ge : 2 * (k : ℝ) ≤ m := by
      rw [hm_eq]
      have hlow_c := hlow c ρ₀ hρ₀_pos hρ₀_le
      rw [hρ₀_pow] at hlow_c
      have hmul := mul_le_mul_of_nonneg_left hlow_c hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    have hsub : { xs : Fin n → X | ∑ i : Fin n, ind c i xs < (k : ℝ) } ⊆
        { xs : Fin n → X |
          ∑ i ∈ (Finset.univ : Finset (Fin n)), ind c i xs ≤ (1 - 1 / 2) * m } :=
      fun xs hxs => by
        simp only [Set.mem_ofPred_eq] at hxs ⊢
        linarith
    have hchernoff := hindep.measureReal_sum_le_one_sub_mul_le_exp
      (s := Finset.univ) (δ := 1 / 2) (fun i _ => (hmeas_ind c i).aemeasurable) h01 (by norm_num)
    calc PXn.real { xs : Fin n → X | ∑ i : Fin n, ind c i xs < (k : ℝ) }
        ≤ PXn.real { xs : Fin n → X |
            ∑ i ∈ (Finset.univ : Finset (Fin n)), ind c i xs ≤ (1 - 1 / 2) * m } :=
          measureReal_mono hsub
      _ ≤ Real.exp (-m * (1 / 2 : ℝ) ^ 2 / 2) := hchernoff
      _ ≤ Real.exp (-(k : ℝ) / 4) := Real.exp_le_exp.mpr (by linarith)
  have hE_prob : PXn.real E ≤ ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) := by
    have hs_toNat : s.card = (coveringNumber X ρ₀).toNat := by rw [← hs_card]; simp
    calc PXn.real E
        ≤ ∑ c ∈ s, PXn.real { xs : Fin n → X | ∑ i : Fin n, ind c i xs < (k : ℝ) } :=
          measureReal_biUnion_finset_le s _
      _ ≤ ∑ _c ∈ s, Real.exp (-(k : ℝ) / 4) := Finset.sum_le_sum fun c _ => hball_prob c
      _ = (s.card : ℝ) * Real.exp (-(k : ℝ) / 4) := by simp
      _ = ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) := by rw [hs_toNat]
  refine ⟨E, hE_meas, hE_prob, fun xs hxs x => ?_⟩
  classical
  rcases mem_iUnion₂.mp (hs_cov (mem_univ x)) with ⟨c, hc, hxc⟩
  have hnot_c : ¬ ∑ i : Fin n, ind c i xs < (k : ℝ) := fun hlt =>
    hxs (mem_iUnion₂.mpr ⟨c, hc, hlt⟩)
  have hge_k : (k : ℝ) ≤ ∑ i : Fin n, ind c i xs := not_lt.mp hnot_c
  have hsum_card : ∑ i : Fin n, ind c i xs =
      ((Finset.univ.filter fun i : Fin n => xs i ∈ Metric.ball c ρ₀).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [ind]
    by_cases hi : xs i ∈ Metric.ball c ρ₀ <;> simp [hi]
  have hcard_c : k ≤ (Finset.univ.filter fun i : Fin n => xs i ∈ Metric.ball c ρ₀).card := by
    exact_mod_cast (hsum_card ▸ hge_k)
  have hcard_x : k ≤ (Finset.univ.filter fun i : Fin n => dist (xs i) x < 2 * ρ₀).card := by
    refine hcard_c.trans (Finset.card_le_card fun i hi => ?_)
    have hic : dist (xs i) c < ρ₀ := Metric.mem_ball.mp (Finset.mem_filter.mp hi).2
    have hcx : dist c x < ρ₀ := by rw [dist_comm]; exact Metric.mem_ball.mp hxc
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (dist_triangle (xs i) c x).trans_lt (by linarith)⟩
  have hdist : ∀ i ∈ knnSet k hk xs x, dist x (xs i) ≤ 2 * ρ₀ := fun i hi => by
    rw [dist_comm]
    exact (knnSet_dist_lt_of_le_card hk xs x hcard_x i hi).le
  have hterm : ∀ i ∈ knnSet k hk xs x,
      |η x - η (xs i)| ≤ (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r * ρ₀ ^ (α : ℝ) := fun i hi => by
    rw [huci.eta_eq x, huci.eta_eq (xs i), ← mul_sub, abs_mul, abs_of_pos huci.r_pos]
    have hhol := hholder.abs_sub_le x (xs i)
    have hpow := Real.rpow_le_rpow dist_nonneg (hdist i hi) α.coe_nonneg
    rw [Real.mul_rpow (by norm_num) hρ₀_pos.le] at hpow
    have hle : |ζ x - ζ (xs i)| ≤ (L : ℝ) * ((2 : ℝ) ^ (α : ℝ) * ρ₀ ^ (α : ℝ)) :=
      hhol.trans (mul_le_mul_of_nonneg_left hpow L.coe_nonneg)
    have hmul := mul_le_mul_of_nonneg_left hle huci.r_pos.le
    linarith [show r * ((L : ℝ) * ((2 : ℝ) ^ (α : ℝ) * ρ₀ ^ (α : ℝ))) =
      (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r * ρ₀ ^ (α : ℝ) by ring]
  have havg_eq : η x - knnSmoothMean k hk xs η x =
      (1 / (k : ℝ)) * ∑ i ∈ knnSet k hk xs x, (η x - η (xs i)) := by
    rw [knnSmoothMean_def, Finset.sum_sub_distrib, Finset.sum_const, knnSet_card, nsmul_eq_mul,
      mul_sub, ← mul_assoc, one_div_mul_cancel hk_rpos.ne', one_mul]
  have hρ₀_α : ρ₀ ^ (α : ℝ) = (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d) := by
    dsimp only [ρ₀]
    rw [← Real.rpow_mul harg_pos.le, one_div_mul_eq_div]
  rw [havg_eq, abs_mul, abs_of_pos (one_div_pos.mpr hk_rpos), ← hρ₀_α]
  calc (1 / (k : ℝ)) * |∑ i ∈ knnSet k hk xs x, (η x - η (xs i))|
      ≤ (1 / (k : ℝ)) * ∑ i ∈ knnSet k hk xs x, |η x - η (xs i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (k : ℝ)) * ∑ _i ∈ knnSet k hk xs x,
          ((2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r * ρ₀ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r * ρ₀ ^ (α : ℝ) := by
        rw [Finset.sum_const, knnSet_card, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hk_rpos.ne', one_mul]

/-- **Uniform smoothing-bias bound (`appendix.tex:705-717`)**: with probability at least
$1 - N(\rho_0) e^{-k/4}$ under $P_X^{\otimes n}$,
$\sup_{x \in X} |\eta(x) - \tilde\eta_k(x)| \le 2^\alpha L r (2k / (p_* n))^{\alpha/d}$. -/
theorem knn_bias_uniform_bound {PX : Measure X} [IsProbabilityMeasure PX]
    {pStar epsStar d r : ℝ} {L α : ℝ≥0} {η ζ : X → ℝ} {n k : ℕ}
    (hk_pos : 0 < k) (hk : k ≤ n)
    (hdense : IsDenseCovariates PX pStar epsStar d)
    (huci : IsUniformClassImbalance η ζ r)
    (hholder : IsHolderReg ζ L α)
    (hkn : (k : ℝ) / (n : ℝ) ≤ pStar * epsStar ^ d / 2) :
    let ρ₀ : ℝ := (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ (1 / d)
    let B : ℝ :=
      (2 : ℝ) ^ (α : ℝ) * (L : ℝ) * r * (2 * (k : ℝ) / (pStar * (n : ℝ))) ^ ((α : ℝ) / d)
    (Measure.pi fun _ : Fin n => PX).real
        { xs : Fin n → X | ∃ x : X, B < |η x - knnSmoothMean k hk xs η x| } ≤
      ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) ∧
    1 - ((coveringNumber X ρ₀).toNat : ℝ) * Real.exp (-(k : ℝ) / 4) ≤
      (Measure.pi fun _ : Fin n => PX).real
        { xs : Fin n → X | ∀ x : X, |η x - knnSmoothMean k hk xs η x| ≤ B } := by
  intro ρ₀ B
  obtain ⟨E, hE_meas, hE_prob, hE_good⟩ :=
    knn_bias_measurable_bad_event hk_pos hk hdense huci hholder hkn
  have hbad_sub : { xs : Fin n → X | ∃ x : X, B < |η x - knnSmoothMean k hk xs η x| } ⊆ E := by
    intro xs ⟨x, hx⟩
    by_contra hnot
    linarith [hE_good xs hnot x]
  have hgood_sub : Eᶜ ⊆ { xs : Fin n → X | ∀ x : X, |η x - knnSmoothMean k hk xs η x| ≤ B } :=
    fun xs hxs => hE_good xs hxs
  refine ⟨(measureReal_mono hbad_sub).trans hE_prob, ?_⟩
  have hcompl : (Measure.pi fun _ : Fin n => PX).real Eᶜ =
      1 - (Measure.pi fun _ : Fin n => PX).real E := by
    rw [probReal_compl_eq_one_sub hE_meas]
  linarith [measureReal_mono (μ := Measure.pi fun _ : Fin n => PX) hgood_sub]

end BiasBound

/-! ### Conditional Bernstein and Label-Noise Variance Bounds (`appendix.tex:720-767`) -/

section VarianceBound

variable {X : Type*} [PseudoMetricSpace X]

omit [PseudoMetricSpace X] in
/-- Conditional Bernstein inequality (`ineq:bernstein`, `appendix.tex:724-729`) for a fixed
`k`-element index subset `I`, proved from `PaperLib.Probability.Concentration.Bennett`. -/
theorem knn_fixed_subset_bernstein {n k : ℕ} (hk_pos : 0 < k) (xs : Fin n → X)
    {I : Finset (Fin n)} (hI : I.card = k) {η : X → ℝ} {r ε : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1) (hη_r : ∀ x, η x ∈ Set.Icc (0 : ℝ) r) (hε : 0 < ε) :
    let hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := fun x => ⟨(hη_r x).1, (hη_r x).2.trans hr_le⟩
    (piCondBernoulliLaw η hηI xs).real
        { ys : Fin n → Bool |
          ε ≤ |(1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0) -
                (1 / (k : ℝ)) * (∑ i ∈ I, η (xs i))| } ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) := by
  intro hηI
  let μY : Measure (Fin n → Bool) := piCondBernoulliLaw η hηI xs
  let fZ : Fin n → Bool → ℝ := fun i b => (if b then (1 : ℝ) else 0) - η (xs i)
  let Z : Fin n → (Fin n → Bool) → ℝ := fun i ys => fZ i (ys i)
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hset_eq :
      { ys : Fin n → Bool |
        ε ≤ |(1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0) -
              (1 / (k : ℝ)) * (∑ i ∈ I, η (xs i))| } =
        { ys : Fin n → Bool | (k : ℝ) * ε ≤ |∑ i ∈ I, Z i ys| } := by
    ext ys
    simp only [Set.mem_ofPred_eq, Z, fZ, Finset.sum_sub_distrib]
    rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hk_rpos), one_div_mul_eq_div,
      le_div_iff₀' hk_rpos]
  rw [hset_eq]
  have hindep : iIndepFun Z μY := by
    simpa [μY, piCondBernoulliLaw_def, Z] using
      (iIndepFun_pi (μ := fun i : Fin n => condBernoulliLaw η hηI (xs i)) (X := fZ)
        fun _ => Measurable.of_discrete.aemeasurable)
  have hmeas : ∀ i ∈ I, AEMeasurable (Z i) μY := fun i _ =>
    ((Measurable.of_discrete (f := fZ i)).comp (measurable_pi_apply i)).aemeasurable
  have hmp_eval : ∀ i : Fin n,
      MeasurePreserving (Function.eval i) μY (condBernoulliLaw η hηI (xs i)) := fun i => by
    dsimp only [μY]; rw [piCondBernoulliLaw_def]; exact measurePreserving_eval _ i
  have hmean : ∀ i ∈ I, μY[Z i] = 0 := fun i _ => by
    have hmap := integral_map (μ := μY) (φ := Function.eval i) (f := fZ i)
      (measurable_pi_apply i).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [(hmp_eval i).map_eq] at hmap
    change ∫ ys, fZ i (ys i) ∂μY = 0
    rw [← hmap, condBernoulliLaw, ProbabilityTheory.integral_bernoulliMeasure]; simp [fZ]; ring
  have hbdd : ∀ i ∈ I, ∀ᵐ ys ∂μY, |Z i ys| ≤ (1 : ℝ) := fun i _ => ae_of_all _ fun ys => by
    dsimp only [Z, fZ]
    have h0 := (hηI (xs i)).1; have h1 := (hηI (xs i)).2
    cases ys i
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
      rw [abs_le]; constructor <;> linarith
    · simp only [↓reduceIte]; rw [abs_le]; constructor <;> linarith
  have hvar_i : ∀ i : Fin n, ∫ ys, (Z i ys) ^ 2 ∂μY = η (xs i) * (1 - η (xs i)) := fun i => by
    have hmap := integral_map (μ := μY) (φ := Function.eval i) (f := fun b => (fZ i b) ^ 2)
      (measurable_pi_apply i).aemeasurable Measurable.of_discrete.aestronglyMeasurable
    rw [(hmp_eval i).map_eq] at hmap
    change ∫ ys, (fZ i (ys i)) ^ 2 ∂μY = _
    rw [← hmap, condBernoulliLaw, ProbabilityTheory.integral_bernoulliMeasure]; simp [fZ]; ring
  set v : ℝ := ∑ i ∈ I, ∫ ys, (Z i ys) ^ 2 ∂μY
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hv_le : v ≤ (k : ℝ) * r := by
    calc v = ∑ i ∈ I, η (xs i) * (1 - η (xs i)) := Finset.sum_congr rfl fun i _ => hvar_i i
      _ ≤ ∑ _i ∈ I, r := Finset.sum_le_sum fun i _ => by
          have h0 := (hη_r (xs i)).1; have hr := (hη_r (xs i)).2; nlinarith [(hηI (xs i)).2]
      _ = (k : ℝ) * r := by simp [hI]
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hL2 : ∀ i ∈ I, MemLp (Z i) 2 μY := fun i hi =>
      MemLp.of_bound (hmeas i hi).aestronglyMeasurable 1 (by simpa using hbdd i hi)
    have hneg_indep : iIndepFun (fun i ys => -Z i ys) μY :=
      hindep.comp (fun _ => Neg.neg) fun _ => measurable_neg
    have hup := hindep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm
      (mul_pos hk_rpos hε)
    have hlo := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (fun i hi => (hL2 i hi).neg) (by simpa [neg_sq] using hv0.symm) (mul_pos hk_rpos hε)
    simp only [Finset.sum_neg_distrib] at hlo
    have hle0 : μY.real { ys : Fin n → Bool | (k : ℝ) * ε ≤ |∑ i ∈ I, Z i ys| } ≤ 0 := by
      have hsub : { ys : Fin n → Bool | (k : ℝ) * ε ≤ |∑ i ∈ I, Z i ys| } ⊆
          { ys | (k : ℝ) * ε ≤ ∑ i ∈ I, Z i ys } ∪ { ys | (k : ℝ) * ε ≤ -∑ i ∈ I, Z i ys } :=
        fun ys hys => by
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hys ⊢
          rcases le_total 0 (∑ i ∈ I, Z i ys) with h | h
          · left; rwa [abs_of_nonneg h] at hys
          · right; rwa [abs_of_nonpos h] at hys
      calc μY.real { ys | (k : ℝ) * ε ≤ |∑ i ∈ I, Z i ys| }
          ≤ μY.real ({ ys | (k : ℝ) * ε ≤ ∑ i ∈ I, Z i ys } ∪
              { ys | (k : ℝ) * ε ≤ -∑ i ∈ I, Z i ys }) :=
            measureReal_mono hsub (measure_ne_top μY _)
        _ ≤ μY.real { ys | (k : ℝ) * ε ≤ ∑ i ∈ I, Z i ys } +
              μY.real { ys | (k : ℝ) * ε ≤ -∑ i ∈ I, Z i ys } := measureReal_union_le _ _
        _ = 0 := by rw [hup, hlo, add_zero]
    exact hle0.trans (by positivity)
  · have hben := hindep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      hmeas hmean hbdd zero_lt_one hv_pos (mul_pos hk_rpos hε).le
    have hbern :=
      exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one hv_pos (mul_pos hk_rpos hε).le
    have hden1 : 0 < 2 * (v + 1 * ((k : ℝ) * ε) / 3) := by positivity
    have hden2 : 0 < 2 * ((k : ℝ) * r + 1 * ((k : ℝ) * ε) / 3) := by positivity
    have hmono : -((k : ℝ) * ε) ^ 2 / (2 * (v + 1 * ((k : ℝ) * ε) / 3)) ≤
        -(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3)) := by
      have hdiv : ((k : ℝ) * ε) ^ 2 / (2 * ((k : ℝ) * r + 1 * ((k : ℝ) * ε) / 3)) ≤
          ((k : ℝ) * ε) ^ 2 / (2 * (v + 1 * ((k : ℝ) * ε) / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden1 (by linarith)
      have halg : ((k : ℝ) * ε) ^ 2 / (2 * ((k : ℝ) * r + 1 * ((k : ℝ) * ε) / 3)) =
          (k : ℝ) * ε ^ 2 / (2 * (r + ε / 3)) := by
        have hden3 : 2 * (r + ε / 3) ≠ 0 := by positivity
        field_simp [hk_rpos.ne', hden2.ne', hden3]
      rw [halg] at hdiv
      rw [neg_div, show -(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3)) =
        -((k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) by ring]
      linarith
    exact hben.trans (mul_le_mul_of_nonneg_left (hbern.trans (Real.exp_le_exp.mpr hmono))
      zero_le_two)

omit [PseudoMetricSpace X] in
/-- Conditional Bernstein union bound over an arbitrary finite collection `ℱ` of `k`-element index
subsets. -/
theorem knn_variance_finset_union_bound {n k : ℕ} (hk_pos : 0 < k) (xs : Fin n → X)
    (ℱ : Finset (Finset (Fin n))) (hcard : ∀ I ∈ ℱ, I.card = k) {η : X → ℝ} {r ε : ℝ}
    (hr_pos : 0 < r) (hr_le : r ≤ 1) (hη_r : ∀ x, η x ∈ Set.Icc (0 : ℝ) r) (hε : 0 < ε) :
    let hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := fun x => ⟨(hη_r x).1, (hη_r x).2.trans hr_le⟩
    (piCondBernoulliLaw η hηI xs).real
        { ys : Fin n → Bool | ∃ I ∈ ℱ,
          ε < |(1 / (k : ℝ)) * (∑ i ∈ I, η (xs i)) -
                (1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0)| } ≤
      2 * (ℱ.card : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) := by
  intro hηI
  let μY := piCondBernoulliLaw η hηI xs
  have hsub :
      { ys : Fin n → Bool | ∃ I ∈ ℱ,
        ε < |(1 / (k : ℝ)) * (∑ i ∈ I, η (xs i)) -
              (1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0)| } ⊆
        ⋃ I ∈ ℱ, { ys : Fin n → Bool |
          ε ≤ |(1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0) -
                (1 / (k : ℝ)) * (∑ i ∈ I, η (xs i))| } := by
    rintro ys ⟨I, hI, hlt⟩
    refine mem_iUnion₂.mpr ⟨I, hI, ?_⟩
    rw [Set.mem_ofPred_eq, abs_sub_comm]
    exact hlt.le
  calc μY.real _
      ≤ μY.real (⋃ I ∈ ℱ, _) := measureReal_mono hsub (measure_ne_top μY _)
    _ ≤ ∑ I ∈ ℱ, μY.real _ := measureReal_biUnion_finset_le ℱ _
    _ ≤ ∑ _I ∈ ℱ, 2 * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) :=
        Finset.sum_le_sum fun I hI =>
          knn_fixed_subset_bernstein hk_pos xs (hcard I hI) hr_pos hr_le hη_r hε
    _ = 2 * (ℱ.card : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) := by
        simp [Finset.sum_const]; ring

/-- Conditional uniform label-noise bound when all $k$-NN index sets of `xs` are open-ball
realizable (`appendix.tex:753-757`, exact `2 * S(n)` union factor). -/
theorem knn_variance_conditional_bound_ballRealizable {n k : ℕ} (hk_pos : 0 < k) (hk : k ≤ n)
    (xs : Fin n → X)
    (hreal : ∀ x : X, knnSet k hk xs x ∈ ProbabilityTheory.tupleTrace (openBallClass X) xs)
    {η : X → ℝ} {r ε : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1)
    (hη_r : ∀ x, η x ∈ Set.Icc (0 : ℝ) r) (hε : 0 < ε) :
    let hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := fun x => ⟨(hη_r x).1, (hη_r x).2.trans hr_le⟩
    (piCondBernoulliLaw η hηI xs).real
        { ys : Fin n → Bool | ∃ x : X,
          ε < |knnSmoothMean k hk xs η x - knnRegressor k hk xs ys x| } ≤
      2 * (ballShatteringCoeff X n : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) := by
  intro hηI
  let μY := piCondBernoulliLaw η hηI xs
  have hsub :
      { ys : Fin n → Bool | ∃ x : X,
        ε < |knnSmoothMean k hk xs η x - knnRegressor k hk xs ys x| } ⊆
      { ys : Fin n → Bool | ∃ I ∈ knnImage k hk xs,
        ε < |(1 / (k : ℝ)) * (∑ i ∈ I, η (xs i)) -
              (1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0)| } := by
    rintro ys ⟨x, hx⟩
    rw [knnSmoothMean_def, knnRegressor_def] at hx
    exact ⟨knnSet k hk xs x, (mem_knnImage_iff hk xs _).mpr ⟨x, rfl⟩, hx⟩
  have hcard : ∀ I ∈ knnImage k hk xs, I.card = k := fun I hI => by
    rcases (mem_knnImage_iff hk xs I).mp hI with ⟨x, rfl⟩
    exact knnSet_card k hk xs x
  have hle_card : ((knnImage k hk xs).card : ℝ) ≤ (ballShatteringCoeff X n : ℝ) := by
    exact_mod_cast card_knnImage_le_ballShatteringCoeff_of_ballRealizable hk xs hreal
  calc μY.real _
      ≤ μY.real _ := measureReal_mono hsub (measure_ne_top μY _)
    _ ≤ 2 * ((knnImage k hk xs).card : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) :=
        knn_variance_finset_union_bound hk_pos xs (knnImage k hk xs) hcard hr_pos hr_le hη_r hε
    _ ≤ 2 * (ballShatteringCoeff X n : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) := by
        gcongr

/-- Unconditional conditional-variance bound for deterministic distance-then-index tie-breaking
in any pseudometric space (with sharp `2 * S(n)^2` union factor). -/
theorem knn_variance_conditional_bound {n k : ℕ} (hk_pos : 0 < k) (hk : k ≤ n) (xs : Fin n → X)
    {η : X → ℝ} {r ε : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1)
    (hη_r : ∀ x, η x ∈ Set.Icc (0 : ℝ) r) (hε : 0 < ε) :
    let hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1 := fun x => ⟨(hη_r x).1, (hη_r x).2.trans hr_le⟩
    (piCondBernoulliLaw η hηI xs).real
        { ys : Fin n → Bool | ∃ x : X,
          ε < |knnSmoothMean k hk xs η x - knnRegressor k hk xs ys x| } ≤
      2 * ((ballShatteringCoeff X n : ℝ) ^ 2) *
        Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) := by
  intro hηI
  let μY := piCondBernoulliLaw η hηI xs
  have hsub :
      { ys : Fin n → Bool | ∃ x : X,
        ε < |knnSmoothMean k hk xs η x - knnRegressor k hk xs ys x| } ⊆
      { ys : Fin n → Bool | ∃ I ∈ knnImage k hk xs,
        ε < |(1 / (k : ℝ)) * (∑ i ∈ I, η (xs i)) -
              (1 / (k : ℝ)) * (∑ i ∈ I, if ys i then (1 : ℝ) else 0)| } := by
    rintro ys ⟨x, hx⟩
    rw [knnSmoothMean_def, knnRegressor_def] at hx
    exact ⟨knnSet k hk xs x, (mem_knnImage_iff hk xs _).mpr ⟨x, rfl⟩, hx⟩
  have hcard : ∀ I ∈ knnImage k hk xs, I.card = k := fun I hI => by
    rcases (mem_knnImage_iff hk xs I).mp hI with ⟨x, rfl⟩
    exact knnSet_card k hk xs x
  have hle_card : ((knnImage k hk xs).card : ℝ) ≤ (ballShatteringCoeff X n : ℝ) ^ 2 := by
    exact_mod_cast card_knnImage_le_ballShatteringCoeff_sq hk xs
  calc μY.real _
      ≤ μY.real _ := measureReal_mono hsub (measure_ne_top μY _)
    _ ≤ 2 * ((knnImage k hk xs).card : ℝ) * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) :=
        knn_variance_finset_union_bound hk_pos xs (knnImage k hk xs) hcard hr_pos hr_le hη_r hε
    _ ≤ 2 * ((ballShatteringCoeff X n : ℝ) ^ 2) *
          Real.exp (-(k : ℝ) * ε ^ 2 / (2 * (r + ε / 3))) := by
        gcongr

/-- Quadratic inversion of Bernstein's exponent (`appendix.tex:762-766`). -/
theorem bernstein_quadratic_inversion {k : ℕ} (hk_pos : 0 < k) {r δ : ℝ} (hr_pos : 0 < r)
    (hδ_pos : 0 < δ) {M : ℕ} (hM : 1 ≤ M) (hδ1 : δ < 1) :
    let Llog : ℝ := Real.log (2 * (M : ℝ) / δ)
    let ε₀ : ℝ := Llog / (3 * (k : ℝ)) +
      Real.sqrt ((Llog / (3 * (k : ℝ))) ^ 2 + 2 * r * Llog / (k : ℝ))
    0 < ε₀ ∧
    ε₀ ≤ 2 / (3 * (k : ℝ)) * Llog + Real.sqrt (2 * r / (k : ℝ) * Llog) ∧
    2 * (M : ℝ) * Real.exp (-(k : ℝ) * ε₀ ^ 2 / (2 * (r + ε₀ / 3))) = δ := by
  intro Llog ε₀
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hratio_gt : 1 < 2 * (M : ℝ) / δ := by
    rw [one_lt_div hδ_pos]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hLlog_pos : 0 < Llog := Real.log_pos hratio_gt
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le : ε₀ ≤ 2 / (3 * (k : ℝ)) * Llog + Real.sqrt (2 * r / (k : ℝ) * Llog) := by
    have hsq : Real.sqrt ((Llog / (3 * (k : ℝ))) ^ 2 + 2 * r * Llog / (k : ℝ)) ≤
        Llog / (3 * (k : ℝ)) + Real.sqrt (2 * r / (k : ℝ) * Llog) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hprod_nn : 0 ≤ 2 * (Llog / (3 * (k : ℝ))) * Real.sqrt (2 * r / (k : ℝ) * Llog) := by
        positivity
      have hsq_r : Real.sqrt (2 * r / (k : ℝ) * Llog) ^ 2 = 2 * r / (k : ℝ) * Llog :=
        Real.sq_sqrt (by positivity)
      have hrew : 2 * r * Llog / (k : ℝ) = 2 * r / (k : ℝ) * Llog := by ring
      nlinarith
    have h2 : 2 / (3 * (k : ℝ)) * Llog = Llog / (3 * (k : ℝ)) + Llog / (3 * (k : ℝ)) := by ring
    dsimp only [ε₀]; linarith
  have hquad : (k : ℝ) * ε₀ ^ 2 / (2 * (r + ε₀ / 3)) = Llog := by
    have hrad_nn : 0 ≤ (Llog / (3 * (k : ℝ))) ^ 2 + 2 * r * Llog / (k : ℝ) := by positivity
    have hdiff : (ε₀ - Llog / (3 * (k : ℝ))) ^ 2 =
        (Llog / (3 * (k : ℝ))) ^ 2 + 2 * r * Llog / (k : ℝ) := by
      have hsub : ε₀ - Llog / (3 * (k : ℝ)) =
          Real.sqrt ((Llog / (3 * (k : ℝ))) ^ 2 + 2 * r * Llog / (k : ℝ)) := by
        dsimp only [ε₀]; ring
      rw [hsub, Real.sq_sqrt hrad_nn]
    have hden : 2 * (r + ε₀ / 3) ≠ 0 := by positivity
    rw [div_eq_iff hden]
    have hcleared : (k : ℝ) * (ε₀ ^ 2 - 2 * (Llog / (3 * (k : ℝ))) * ε₀) = 2 * r * Llog := by
      have h1 : ε₀ ^ 2 - 2 * (Llog / (3 * (k : ℝ))) * ε₀ = 2 * r * Llog / (k : ℝ) := by linarith
      rw [h1, mul_div_cancel₀ _ hk_rpos.ne']
    have hmul : (k : ℝ) * (2 * (Llog / (3 * (k : ℝ))) * ε₀) = 2 * Llog * (ε₀ / 3) := by
      field_simp [hk_rpos.ne']
    linarith
  refine ⟨hε₀_pos, hε₀_le, ?_⟩
  rw [show -(k : ℝ) * ε₀ ^ 2 / (2 * (r + ε₀ / 3)) = -((k : ℝ) * ε₀ ^ 2 / (2 * (r + ε₀ / 3))) by
    ring, hquad, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hM_rpos.ne', hδ_pos.ne']

end VarianceBound

end Papers.arxiv_2107_01777
