module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Kozbur, "Dimension-Free
   Anticoncentration Bounds for Gaussian Order Statistics with Discussion of Applications to
   Multiple Testing", arXiv:2107.10766, https://arxiv.org/abs/2107.10766. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.MultipleTesting.RomanoWolf
public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2107_10766.MultipleTesting

import PaperLib.Probability.Gaussian.OrderStat.Defs
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Source Erratum 5: Kolmogorov Closeness vs. Quantile Deviation

Formal counterexample and repaired finite-sample quantile, exceedance, and `k-FWER` theorems for
line 459 of Damian Kozbur, *Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics
with Discussion of Applications to Multiple Testing*, `arXiv:2107.10766`
(`Anticoncentration_kmax.tex`):

- **Line 459 (Kolmogorov closeness vs. quantile deviation)**:
  Line 459 states that $\Pr(\sup_{y \in \mathbb{R}} |\Pr(k\text{-}\max(T_I) < y) -
  \Pr^*(k\text{-}\max(T_I^*) < y \mid U)| < \gamma) \ge 1 - \delta$ implies
  $\Pr(q_{1-\alpha} - \hat{c}_I(1-\alpha, k) \ge \gamma) \le \delta$. For $n = 2$, $p = 1$,
  $k = 1$, $U_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, 1)$, $\alpha = 1/10$,
  $\gamma = 3/5$, $\delta = 0$, the uniform Kolmogorov distance is at most $1/2 < 3/5$
  pointwise for every sample $u$, yet $q_{9/10} - \hat{c}_I \ge 3/5$ with strictly positive
  probability (`erratum5_counterexample`). Kolmogorov closeness at level $(\gamma, \delta)$
  instead shifts the *quantile level* to $1 - \alpha - \gamma$, yielding
  $\Pr(\hat{c}_I < q_{1-\alpha-\gamma}) \le \delta$ (`erratum5_repaired_quantile`),
  $\Pr(\hat{c}_I < k\text{-}\max(T_I)) \le \alpha + \gamma + \delta$
  (`erratum5_repaired_exceedance`), and `k-FWER` $\le \alpha + \gamma + \delta$
  (`erratum5_repaired_kFWER`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Statistics PaperLib.Statistics Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2107_10766

/-! ### Shared Gaussian and Bootstrap Helpers -/

section Helpers

private lemma hasGaussianLaw_pi_gaussianReal {m : ℕ} (μ : Fin m → ℝ) :
    HasGaussianLaw (id : (Fin m → ℝ) → Fin m → ℝ)
      (Measure.pi fun j : Fin m ↦ gaussianReal (μ j) 1) := by
  let P₀ : Measure (Fin m → ℝ) := Measure.pi fun j : Fin m ↦ gaussianReal (μ j) 1
  have hcoord : ∀ j : Fin m, HasGaussianLaw (fun x : Fin m → ℝ ↦ x j) P₀ := fun j ↦
    (measurePreserving_eval (fun j ↦ gaussianReal (μ j) 1) j).hasLaw.hasGaussianLaw
  exact (iIndepFun_pi fun _ ↦ aemeasurable_id).hasGaussianLaw hcoord

private lemma integral_eval_pi_gaussianReal {m : ℕ} (μ : Fin m → ℝ) (j : Fin m) :
    ∫ x : Fin m → ℝ, x j ∂(Measure.pi fun i : Fin m ↦ gaussianReal (μ i) 1) = μ j := by
  have mp := measurePreserving_eval (fun i : Fin m ↦ gaussianReal (μ i) 1) j
  have h : (∫ x : Fin m → ℝ, x j ∂Measure.pi fun i : Fin m ↦ gaussianReal (μ i) 1) =
      ∫ y : ℝ, y ∂((Measure.pi fun i : Fin m ↦ gaussianReal (μ i) 1).map
        (Function.eval j)) :=
    (integral_map mp.measurable.aemeasurable aestronglyMeasurable_id).symm
  rw [h, mp.map_eq, integral_id_gaussianReal]

private lemma variance_eval_pi_gaussianReal {m : ℕ} (μ : Fin m → ℝ) (j : Fin m) :
    Var[fun x : Fin m → ℝ ↦ x j; Measure.pi fun i : Fin m ↦ gaussianReal (μ i) 1] = 1 := by
  have mp := measurePreserving_eval (fun i : Fin m ↦ gaussianReal (μ i) 1) j
  rw [← variance_id_map mp.measurable.aemeasurable, mp.map_eq, variance_id_gaussianReal]
  norm_num

private lemma hasGaussianLaw_iid_pi_gaussianReal {n m : ℕ} [NeZero n] (μ : Fin m → ℝ) :
    let P : Measure (Fin n → Fin m → ℝ) :=
      Measure.pi fun _ : Fin n ↦ Measure.pi fun j : Fin m ↦ gaussianReal (μ j) 1
    iIndepFun (fun i (ω : Fin n → Fin m → ℝ) ↦ ω i) P ∧
      (∀ i : Fin n, HasLaw (fun ω : Fin n → Fin m → ℝ ↦ ω i)
        (P.map fun ω ↦ ω 0) P) ∧
      HasGaussianLaw (fun ω : Fin n → Fin m → ℝ ↦ ω 0) P ∧
      (∀ j : Fin m, ∫ ω : Fin n → Fin m → ℝ, ω 0 j ∂P = μ j) ∧
      (∀ j : Fin m, Var[fun ω : Fin n → Fin m → ℝ ↦ ω 0 j; P] = 1) := by
  intro P
  let ν : Measure (Fin m → ℝ) := Measure.pi fun j : Fin m ↦ gaussianReal (μ j) 1
  have hmp : ∀ i : Fin n, MeasurePreserving (fun ω : Fin n → Fin m → ℝ ↦ ω i) P ν := fun i ↦
    measurePreserving_eval (fun _ : Fin n ↦ ν) i
  have hind : iIndepFun (fun i (ω : Fin n → Fin m → ℝ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hident : ∀ i : Fin n, HasLaw (fun ω : Fin n → Fin m → ℝ ↦ ω i)
      (P.map fun ω ↦ ω 0) P := fun i ↦
    ⟨(hmp i).measurable.aemeasurable, by rw [(hmp i).map_eq, (hmp 0).map_eq]⟩
  have hGν : HasGaussianLaw (id : (Fin m → ℝ) → Fin m → ℝ) ν :=
    hasGaussianLaw_pi_gaussianReal μ
  have hgauss : HasGaussianLaw (fun ω : Fin n → Fin m → ℝ ↦ ω 0) P := by
    have : IsGaussian ν := by simpa [Measure.map_id] using hGν.isGaussian_map
    exact (hmp 0).hasLaw.hasGaussianLaw
  have hmean : ∀ j : Fin m, ∫ ω : Fin n → Fin m → ℝ, ω 0 j ∂P = μ j := fun j ↦ by
    change (∫ ω : Fin n → Fin m → ℝ, (fun x : Fin m → ℝ ↦ x j) (ω 0) ∂P) = μ j
    rw [← integral_map (hmp 0).measurable.aemeasurable
        (measurable_pi_apply j).aestronglyMeasurable, (hmp 0).map_eq]
    exact integral_eval_pi_gaussianReal μ j
  have hvar : ∀ j : Fin m, Var[fun ω : Fin n → Fin m → ℝ ↦ ω 0 j; P] = 1 := fun j ↦ by
    have hv := variance_map (measurable_pi_apply j).aemeasurable
      (hmp 0).measurable.aemeasurable (μ := P)
    rw [(hmp 0).map_eq, variance_eval_pi_gaussianReal] at hv
    exact hv.symm
  exact ⟨hind, hident, hgauss, hmean, hvar⟩

private lemma gaussianReal_Iio_eq_cdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    (gaussianReal μ v).real (Set.Iio y) = cdf (gaussianReal μ v) y := by
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  have hdiff : Set.Iic y \ Set.Iio y = {y} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
  have hs := measureReal_sdiff (Set.Iio_subset_Iic_self (a := y)) measurableSet_Iio
    (μ := gaussianReal μ v)
  rw [hdiff, measureReal_def, measure_singleton, ENNReal.toReal_zero] at hs
  have hs' : (gaussianReal μ v).real (Set.Iio y) = (gaussianReal μ v).real (Set.Iic y) := by
    linarith
  rw [hs', ← cdf_eq_real]

private lemma descOrderStat_singleton {ι : Type*} (j₀ : ι) (T : ι → ℝ) :
    descOrderStat (fun j : ({j₀} : Finset ι) ↦ T j.1) 1 = T j₀ := by
  have : Nonempty ({j₀} : Finset ι) := ⟨⟨j₀, Finset.mem_singleton_self j₀⟩⟩
  rw [descOrderStat_one]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
    (Finset.le_sup' (fun j : ({j₀} : Finset ι) ↦ T j.1)
      (Finset.mem_univ ⟨j₀, Finset.mem_singleton_self j₀⟩))
  rw [Finset.mem_singleton.mp j.2]

private lemma finTwo_bootstrap_singleton_eval {ι : Type*} (j₀ : ι) (u : Fin 2 → ι → ℝ)
    (sel : Fin 2 → Fin 2) :
    descOrderStat (fun j : ({j₀} : Finset ι) ↦
        bootstrapTestStat 2 u (fun i ↦ u (sel i)) j.1) 1 =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (u (sel 0) j₀ + u (sel 1) j₀ - (u 0 j₀ + u 1 j₀)) := by
  rw [descOrderStat_singleton, bootstrapTestStat_def]
  simp only [Fin.sum_univ_two, Nat.cast_ofNat]
  ring

private lemma finTwo_bootstrap_four_values {ι : Type*} (j₀ : ι) (u : Fin 2 → ι → ℝ) :
    let f : (Fin 2 → Fin 2) → ℝ := fun sel ↦
      descOrderStat (fun j : ({j₀} : Finset ι) ↦
        bootstrapTestStat 2 u (fun i ↦ u (sel i)) j.1) 1
    let d : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (u 0 j₀ - u 1 j₀)
    f ![0, 0] = d ∧ f ![1, 1] = -d ∧ f ![0, 1] = 0 ∧ f ![1, 0] = 0 := by
  intro f d
  have hf := finTwo_bootstrap_singleton_eval j₀ u
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [f]; rw [hf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, d]; ring
  · dsimp only [f]; rw [hf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, d]; ring
  · dsimp only [f]; rw [hf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · dsimp only [f]; rw [hf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private lemma sum_finTwo_fun (g : (Fin 2 → Fin 2) → ℝ) :
    ∑ sel : Fin 2 → Fin 2, g sel = g ![0, 0] + g ![0, 1] + (g ![1, 0] + g ![1, 1]) := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun sel ↦ (sel 0, sel 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun sel ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv e _ (fun p : Fin 2 × Fin 2 ↦ g ![p.1, p.2])
    (fun sel ↦ by simp [e, show ![sel 0, sel 1] = sel by ext i; fin_cases i <;> rfl]),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

private lemma bootstrapLaw_eq_map_uniformOn_fin {ι : Type*} {n : ℕ} [NeZero n]
    (u : Fin n → ι → ℝ) (I : Finset ι) (k : ℕ) :
    bootstrapLaw (Fin n)
        (fun uStar ↦ descOrderStat (fun j : I ↦ bootstrapTestStat n u uStar j.1) k) u =
      (uniformOn (Set.univ : Set (Fin n → Fin n))).map
        fun sel ↦ descOrderStat
          (fun j : I ↦ bootstrapTestStat n u (fun i ↦ u (sel i)) j.1) k := by
  rw [bootstrapLaw_def, bootstrapSampleLaw_eq_map_uniformOn]
  have hsel : Measurable (fun (sel : Fin n → Fin n) (i : Fin n) ↦ u (sel i)) :=
    measurable_of_finite _
  have hstat : Measurable fun uStar ↦
      descOrderStat (fun j : I ↦ bootstrapTestStat n u uStar j.1) k :=
    (measurable_descOrderStat_subtype I k).comp (measurable_bootstrapTestStat n u)
  rw [Measure.map_map hstat hsel]
  rfl

private lemma bootstrapCriticalValue_zero_eq_sup' {ι : Type*} {n : ℕ} [NeZero n]
    (u : Fin n → ι → ℝ) (I : Finset ι) (k : ℕ) :
    bootstrapCriticalValue n 0 k u I =
      Finset.univ.sup' Finset.univ_nonempty
        fun sel : Fin n → Fin n ↦ descOrderStat
          (fun j : I ↦ bootstrapTestStat n u (fun i ↦ u (sel i)) j.1) k := by
  let ν : Measure (Fin n → Fin n) := uniformOn (Set.univ : Set (Fin n → Fin n))
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let f : (Fin n → Fin n) → ℝ := fun sel ↦
    descOrderStat (fun j : I ↦ bootstrapTestStat n u (fun i ↦ u (sel i)) j.1) k
  have hboot : bootstrapCriticalValue n 0 k u I = (ν.map f).quantile 1 := by
    rw [bootstrapCriticalValue_def, sub_zero, bootstrapLaw_eq_map_uniformOn_fin]
  rw [hboot, Measure.quantile_def]
  have hset : {x : ℝ | 1 ≤ cdf (ν.map f) x} =
      Set.Ici (Finset.univ.sup' Finset.univ_nonempty f) := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_Ici, TauCeti.Probability.cdf_map_uniformOn_univ]
    have hpos : (0 : ℝ) < Fintype.card (Fin n → Fin n) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ hpos, one_mul, Nat.cast_le]
    constructor
    · intro hcard
      rw [Finset.sup'_le_iff]
      intro sel _
      have huniv : Finset.univ.filter (fun s : Fin n → Fin n ↦ f s ≤ x) = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_filter_le _ _) hcard)
      have hmem : sel ∈ Finset.univ.filter (fun s : Fin n → Fin n ↦ f s ≤ x) := by
        rw [huniv]
        exact Finset.mem_univ sel
      exact (Finset.mem_filter.mp hmem).2
    · intro hx
      have hsub : Finset.univ ⊆ Finset.univ.filter (fun s : Fin n → Fin n ↦ f s ≤ x) :=
        fun sel _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ sel, (Finset.le_sup' f (Finset.mem_univ sel)).trans hx⟩
      simpa using Finset.card_le_card hsub
  rw [hset, csInf_Ici]

private lemma sampleTestStat_finTwo_map_eq {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {U : Ω → Fin 2 → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin 2, HasLaw (fun ω ↦ U ω i) (P.map fun ω ↦ U ω 0) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P)
    (hvar : ∀ j : ι, Var[fun ω ↦ U ω 0 j; P] = 1) (j : ι) {m : ℝ}
    (hm : ∫ ω, U ω 0 j ∂P = m) :
    P.map (fun ω ↦ sampleTestStat 2 (U ω) j) = gaussianReal (m * Real.sqrt 2) 1 := by
  have := hgauss.isProbabilityMeasure
  have : IsGaussian (P.map fun ω ↦ U ω 0) := hgauss.isGaussian_map
  have hT := sampleTestStat_hasGaussianLaw hind hident hgauss
  have hTj : HasGaussianLaw (fun ω ↦ sampleTestStat 2 (U ω) j) P :=
    hT.eval (X := fun l ω ↦ sampleTestStat 2 (U ω) l) j
  have hUi_int : ∀ i : Fin 2, Integrable (fun ω ↦ U ω i j) P := fun i ↦
    ((hident i).hasGaussianLaw.eval (X := fun l ω ↦ U ω i l) j).integrable
  have hUi_mean : ∀ i : Fin 2, ∫ ω, U ω i j ∂P = m := fun i ↦ by
    have hi := integral_map (hident i).aemeasurable (measurable_pi_apply j).aestronglyMeasurable
    rw [(hident i).map_eq] at hi
    have h0 := integral_map hgauss.aemeasurable (measurable_pi_apply j).aestronglyMeasurable
    exact hi.symm.trans (h0.trans hm)
  have hmean_Tj : ∫ ω, sampleTestStat 2 (U ω) j ∂P = m * Real.sqrt 2 := by
    simp_rw [sampleTestStat_def, integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ ↦ hUi_int i), hUi_mean]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, show (-(1 / 2 : ℝ)) = -1 + 1 / 2 by norm_num,
        Real.rpow_add two_pos, Real.rpow_neg_one]
      ring
    calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * m) = m * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2) := by ring
      _ = m * Real.sqrt 2 := by rw [h2]
  have hvar_Tj : Var[fun ω ↦ sampleTestStat 2 (U ω) j; P] = 1 :=
    sampleTestStat_variance_eq_one hind hident hgauss hvar j
  rw [hTj.map_eq_gaussianReal, hmean_Tj, hvar_Tj, Real.toNNReal_one]

end Helpers

/-! ### Erratum 5: Kolmogorov Closeness vs. Quantile Deviation -/

section Erratum5

private lemma bddAbove_abs_sub_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {κ : Type*} [MeasurableSpace κ] (Q : Measure κ)
    [IsProbabilityMeasure Q] (f : Ω → ℝ) (g : κ → ℝ) :
    BddAbove (Set.range fun y : ℝ ↦ |P.real {ω | f ω < y} - Q.real {u | g u < y}|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hf0 : 0 ≤ P.real {ω | f ω < y} := measureReal_nonneg
  have hf1 : P.real {ω | f ω < y} ≤ 1 := measureReal_le_one
  have hg0 : 0 ≤ Q.real {u | g u < y} := measureReal_nonneg
  have hg1 : Q.real {u | g u < y} ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> linarith

private lemma bootstrapCriticalValue_finTwo_singleton_le {ι : Type*} (α : ℝ) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1 / 2) (j₀ : ι) (u : Fin 2 → ι → ℝ) :
    bootstrapCriticalValue 2 α 1 u ({j₀} : Finset ι) ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * |u 0 j₀ - u 1 j₀| := by
  let ν : Measure (Fin 2 → Fin 2) := uniformOn (Set.univ : Set (Fin 2 → Fin 2))
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let f : (Fin 2 → Fin 2) → ℝ := fun sel ↦
    descOrderStat (fun j : ({j₀} : Finset ι) ↦ bootstrapTestStat 2 u (fun i ↦ u (sel i)) j.1) 1
  have hboot : bootstrapCriticalValue 2 α 1 u ({j₀} : Finset ι) = (ν.map f).quantile (1 - α) := by
    rw [bootstrapCriticalValue_def, bootstrapLaw_eq_map_uniformOn_fin]
  let B : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * |u 0 j₀ - u 1 j₀|
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hf_le : ∀ sel : Fin 2 → Fin 2, f sel ≤ B := fun sel ↦ by
    dsimp only [f]
    rw [finTwo_bootstrap_singleton_eval]
    have hpow_nn : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hdiff : |u (sel 0) j₀ + u (sel 1) j₀ - (u 0 j₀ + u 1 j₀)| ≤ |u 0 j₀ - u 1 j₀| := by
      rcases h01 (sel 0) with h0 | h0 <;> rcases h01 (sel 1) with h1 | h1
      · rw [h0, h1, show u 0 j₀ + u 0 j₀ - (u 0 j₀ + u 1 j₀) = u 0 j₀ - u 1 j₀ by ring]
      · rw [h0, h1, show u 0 j₀ + u 1 j₀ - (u 0 j₀ + u 1 j₀) = 0 by ring, abs_zero]
        exact abs_nonneg _
      · rw [h0, h1, show u 1 j₀ + u 0 j₀ - (u 0 j₀ + u 1 j₀) = 0 by ring, abs_zero]
        exact abs_nonneg _
      · rw [h0, h1, show u 1 j₀ + u 1 j₀ - (u 0 j₀ + u 1 j₀) = -(u 0 j₀ - u 1 j₀) by ring,
          abs_neg]
    calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (u (sel 0) j₀ + u (sel 1) j₀ - (u 0 j₀ + u 1 j₀))
        ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * |u (sel 0) j₀ + u (sel 1) j₀ - (u 0 j₀ + u 1 j₀)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hpow_nn
      _ ≤ B := mul_le_mul_of_nonneg_left hdiff hpow_nn
  rw [hboot, Measure.quantile_le_iff _ (by linarith) (by linarith),
    TauCeti.Probability.cdf_map_uniformOn_univ]
  have hcard : Finset.univ.filter (fun sel : Fin 2 → Fin 2 ↦ f sel ≤ B) = Finset.univ := by
    rw [Finset.filter_eq_self]
    exact fun sel _ ↦ hf_le sel
  rw [hcard, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  linarith

private lemma bootstrapSampleLaw_finTwo_finOne_lt_bounds (u : Fin 2 → Fin 1 → ℝ) (y : ℝ) :
    (y ≤ 0 → (bootstrapSampleLaw (Fin 2) u).real
      {uStar | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
        bootstrapTestStat 2 u uStar j.1) 1 < y} ≤ 1 / 2) ∧
    (0 < y → 1 / 2 ≤ (bootstrapSampleLaw (Fin 2) u).real
      {uStar | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
        bootstrapTestStat 2 u uStar j.1) 1 < y}) := by
  let ν : Measure (Fin 2 → Fin 2) := uniformOn (Set.univ : Set (Fin 2 → Fin 2))
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let f : (Fin 2 → Fin 2) → ℝ := fun sel ↦
    descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
      bootstrapTestStat 2 u (fun i ↦ u (sel i)) j.1) 1
  have hmeas_eq : (bootstrapSampleLaw (Fin 2) u).real
      {uStar | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
        bootstrapTestStat 2 u uStar j.1) 1 < y} =
      (#(Finset.univ.filter fun sel : Fin 2 → Fin 2 ↦ f sel < y) : ℝ) / 4 := by
    have hmap : bootstrapSampleLaw (Fin 2) u =
        ν.map (fun (sel : Fin 2 → Fin 2) (i : Fin 2) ↦ u (sel i)) :=
      bootstrapSampleLaw_eq_map_uniformOn (ι := Fin 2) u
    have hpre : ((fun (sel : Fin 2 → Fin 2) (i : Fin 2) ↦ u (sel i)) ⁻¹'
        {uStar | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          bootstrapTestStat 2 u uStar j.1) 1 < y}) =
        ((Finset.univ.filter fun sel : Fin 2 → Fin 2 ↦ f sel < y) : Finset (Fin 2 → Fin 2)) := by
      ext sel; simp [f]
    have hm : MeasurableSet
        {uStar | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          bootstrapTestStat 2 u uStar j.1) 1 < y} :=
      measurableSet_lt
        ((measurable_descOrderStat_subtype {0} 1).comp (measurable_bootstrapTestStat 2 u))
        measurable_const
    rw [hmap, map_measureReal_apply (measurable_of_finite _) hm, hpre,
      Finset.uniformOn_univ_real_finset]
    norm_num [Fintype.card_fun, Fintype.card_fin]
  obtain ⟨h00, h11, h01, h10⟩ := finTwo_bootstrap_four_values (0 : Fin 1) u
  let d : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (u 0 0 - u 1 0)
  have hcard_eq :
      (#(Finset.univ.filter fun sel : Fin 2 → Fin 2 ↦ f sel < y) : ℝ) =
        (if d < y then (1 : ℝ) else 0) + (if (0 : ℝ) < y then 1 else 0) +
          ((if (0 : ℝ) < y then 1 else 0) + (if -d < y then 1 else 0)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    dsimp only at h00 h11 h01 h10
    rw [sum_finTwo_fun (fun sel ↦ if f sel < y then (1 : ℝ) else 0)]
    dsimp only [f, d]
    simp_rw [h00, h01, h10, h11]
  rw [hmeas_eq, hcard_eq]
  constructor
  · intro hy
    have h0y : ¬ (0 : ℝ) < y := not_lt.mpr hy
    have hnotboth : ¬ (d < y ∧ -d < y) := fun h ↦ by linarith
    have hle1 :
        (if d < y then (1 : ℝ) else 0) + (if (0 : ℝ) < y then 1 else 0) +
          ((if (0 : ℝ) < y then 1 else 0) + (if -d < y then 1 else 0)) ≤ 1 := by
      by_cases hd1 : d < y <;> by_cases hd2 : -d < y
      · exact absurd ⟨hd1, hd2⟩ hnotboth
      · simp [h0y, hd1, hd2]
      · simp [h0y, hd1, hd2]
      · simp [h0y, hd1, hd2]
    linarith
  · intro hy
    have hd1_nn : (0 : ℝ) ≤ if d < y then 1 else 0 := by split_ifs <;> norm_num
    have hd2_nn : (0 : ℝ) ≤ if -d < y then 1 else 0 := by split_ifs <;> norm_num
    simp only [hy, ↓reduceIte]
    linarith

private lemma one_lt_quantile_gaussianReal_zero_one_nine_tenths :
    (1 : ℝ) < (gaussianReal 0 1).quantile (1 - 1 / 10) := by
  rw [Measure.lt_quantile_iff _ (by norm_num) (by norm_num),
    show cdf (gaussianReal 0 1) 1 = 1 - gaussianQ 1 by rw [gaussianQ_eq_one_sub_cdf]; ring]
  have hbirn := birnbaum_lt_millsRatio 1; norm_num at hbirn
  have hsqrt5 : (11 : ℝ) / 5 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmills : (3 : ℝ) / 5 < millsRatio 1 := by linarith
  have hsqrt2pi : Real.sqrt (2 * Real.pi) < 13 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 5)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d2])
  have hinv_2pi : (5 : ℝ) / 13 < (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) = 1 :=
      inv_mul_cancel₀ hpos.ne'
    nlinarith [inv_pos.mpr hpos]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 < (17 / 10 : ℝ) ^ 2 := by
      have hlt := Real.exp_one_lt_d9; norm_num at hlt ⊢; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_neg_half : (10 : ℝ) / 17 < Real.exp (-1 / 2 : ℝ) := by
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 / 2 : ℝ)]
  have hpdf : (50 : ℝ) / 221 < gaussianPDFReal 0 1 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -((1 : ℝ) ^ 2 / 2) = -1 / 2 by norm_num]
    nlinarith [(by positivity : (0 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹)]
  have hq : (1 : ℝ) / 10 < gaussianQ 1 := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    nlinarith [millsRatio_pos 1, gaussianPDFReal_pos 0 1 1 one_ne_zero]
  linarith

private lemma two_rpow_neg_half_lt_four_fifths : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 4 / 5 := by
  have hsqrt2 : (5 : ℝ) / 4 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmul : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ hpos.ne'
  have hinv : (Real.sqrt 2)⁻¹ < 4 / 5 := by nlinarith [inv_pos.mpr hpos]
  rwa [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]

private lemma pi_Icc_zero_half_pos :
    let ν₁ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    let P : Measure (Fin 2 → Fin 1 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ν₁
    0 < P.real (Set.pi Set.univ fun _ : Fin 2 ↦
      Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (1 / 2)) := by
  intro ν₁ P
  let A₁ : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (1 / 2)
  have hA₁_pos : 0 < ν₁.real A₁ := by
    rw [measureReal_def, show ν₁ A₁ = gaussianReal 0 1 (Set.Icc 0 (1 / 2)) by
      dsimp only [ν₁, A₁]; rw [Measure.pi_pi]; simp, ← measureReal_def]
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := (0 : ℝ)) (r := ((1 / 2 : ℝ) : EReal)) (by norm_num) ?_
    intro x hx
    simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_Icc] at hx ⊢
    exact ⟨by exact_mod_cast hx.1.le, by exact_mod_cast hx.2.le⟩
  rw [measureReal_def, show P (Set.pi Set.univ fun _ : Fin 2 ↦ A₁) = ν₁ A₁ * ν₁ A₁ by
    dsimp only [P]; rw [Measure.pi_pi, Fin.prod_univ_two], ENNReal.toReal_mul, ← measureReal_def]
  exact mul_pos hA₁_pos hA₁_pos

/-- Counterexample showing that uniform Kolmogorov closeness at level `(γ, δ)` does not imply
`Pr(q_{1 - α} - cHat_I ≥ γ) ≤ δ`: for `n = 2`, `ι = Fin 1`, `k = 1`, `α = 1 / 10`, `γ = 3 / 5`,
`δ = 0`, and i.i.d. `N(0, 1)` observations, the Kolmogorov distance is strictly below `3 / 5`
(in fact `≤ 1 / 2`) for every sample `u`, yet `q_{1 - α} - cHat_I ≥ 3 / 5` with strictly positive
probability. -/
theorem erratum5_counterexample :
    let P : Measure (Fin 2 → Fin 1 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    let U : (Fin 2 → Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := id
    iIndepFun (fun i ω ↦ U ω i) P ∧
    (∀ i : Fin 2, HasLaw (fun ω ↦ U ω i) (P.map fun ω ↦ U ω 0) P) ∧
    HasGaussianLaw (fun ω ↦ U ω 0) P ∧
    (∀ j : Fin 1, Var[fun ω ↦ U ω 0 j; P] = 1) ∧
    trueNulls (meanNonposNull 2) (P.map U) = {0} ∧
    (∀ u : Fin 2 → Fin 1 → ℝ,
      (⨆ y : ℝ, |P.real {ω | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω) j.1) 1 < y} -
        (bootstrapSampleLaw (Fin 2) u).real {uStar | descOrderStat
          (fun j : ({0} : Finset (Fin 1)) ↦ bootstrapTestStat 2 u uStar j.1) 1 < y}|) < 3 / 5) ∧
    1 - (0 : ℝ) ≤ P.real {ω | (⨆ y : ℝ,
      |P.real {ω' | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω') j.1) 1 < y} -
        (bootstrapSampleLaw (Fin 2) (U ω)).real {uStar | descOrderStat
          (fun j : ({0} : Finset (Fin 1)) ↦ bootstrapTestStat 2 (U ω) uStar j.1) 1 < y}|) <
      3 / 5} ∧
    (0 : ℝ) < P.real {ω | (3 / 5 : ℝ) ≤
      (P.map fun ω' ↦ descOrderStat
        (fun j : ({0} : Finset (Fin 1)) ↦ sampleTestStat 2 (U ω') j.1) 1).quantile (1 - 1 / 10) -
        bootstrapCriticalValue 2 (1 / 10) 1 (U ω) {0}} := by
  intro P U
  obtain ⟨hind, hident, hgauss, hmean, hvar⟩ :=
    hasGaussianLaw_iid_pi_gaussianReal (n := 2) (m := 1) (fun _ ↦ 0)
  have hind' : iIndepFun (fun i ω ↦ U ω i) P := hind
  have hident' : ∀ i : Fin 2, HasLaw (fun ω ↦ U ω i) (P.map fun ω ↦ U ω 0) P := hident
  have hgauss' : HasGaussianLaw (fun ω ↦ U ω 0) P := hgauss
  have hvar' : ∀ j : Fin 1, Var[fun ω ↦ U ω 0 j; P] = 1 := hvar
  have hmean0 : ∫ ω, U ω 0 0 ∂P = 0 := hmean 0
  have htrue : trueNulls (meanNonposNull 2) (P.map U) = {0} := by
    ext j; fin_cases j
    simp only [Fin.zero_eta, Finset.mem_singleton, iff_true]
    rw [mem_trueNulls_meanNonposNull_iff hident' hgauss', hmean0]
  have hlaw_T0 : P.map (fun ω' ↦ sampleTestStat 2 (U ω') 0) = gaussianReal 0 1 := by
    have h := sampleTestStat_finTwo_map_eq hind' hident' hgauss' hvar' 0 hmean0
    rwa [zero_mul] at h
  have hlaw_S : P.map (fun ω' ↦
      descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦ sampleTestStat 2 (U ω') j.1) 1) =
      gaussianReal 0 1 := by
    simp_rw [descOrderStat_singleton]
    exact hlaw_T0
  have hkol_pt : ∀ u : Fin 2 → Fin 1 → ℝ,
      (⨆ y : ℝ, |P.real {ω | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω) j.1) 1 < y} -
        (bootstrapSampleLaw (Fin 2) u).real {uStar | descOrderStat
          (fun j : ({0} : Finset (Fin 1)) ↦ bootstrapTestStat 2 u uStar j.1) 1 < y}|) ≤ 1 / 2 := by
    intro u
    refine ciSup_le fun y ↦ ?_
    have hS_lt : P.real {ω | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
        sampleTestStat 2 (U ω) j.1) 1 < y} = cdf (gaussianReal 0 1) y := by
      have hpre : {ω | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω) j.1) 1 < y} =
          (fun ω ↦ descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
            sampleTestStat 2 (U ω) j.1) 1) ⁻¹' Set.Iio y := rfl
      have hS_meas : Measurable fun ω ↦
          descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦ sampleTestStat 2 (U ω) j.1) 1 :=
        (measurable_descOrderStat_subtype ({0} : Finset (Fin 1)) 1).comp
          (measurable_sampleTestStat 2)
      rw [hpre, ← map_measureReal_apply hS_meas measurableSet_Iio, hlaw_S,
        gaussianReal_Iio_eq_cdf 0 one_ne_zero y]
    have hbounds := bootstrapSampleLaw_finTwo_finOne_lt_bounds u y
    rcases le_or_gt y 0 with hy | hy
    · have hS0 : 0 ≤ P.real {ω | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω) j.1) 1 < y} := measureReal_nonneg
      have hS1 : P.real {ω | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω) j.1) 1 < y} ≤ 1 / 2 := by
        rw [hS_lt, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        exact monotone_cdf (gaussianReal 0 1) hy
      have hB0 : 0 ≤ (bootstrapSampleLaw (Fin 2) u).real {uStar | descOrderStat
          (fun j : ({0} : Finset (Fin 1)) ↦ bootstrapTestStat 2 u uStar j.1) 1 < y} :=
        measureReal_nonneg
      have hB1 := hbounds.1 hy
      rw [abs_le]; constructor <;> linarith
    · have hS0 : 1 / 2 ≤ P.real {ω | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω) j.1) 1 < y} := by
        rw [hS_lt, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
        exact monotone_cdf (gaussianReal 0 1) hy.le
      have hS1 : P.real {ω | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω) j.1) 1 < y} ≤ 1 := measureReal_le_one
      have hB0 := hbounds.2 hy
      have hB1 : (bootstrapSampleLaw (Fin 2) u).real {uStar | descOrderStat
          (fun j : ({0} : Finset (Fin 1)) ↦ bootstrapTestStat 2 u uStar j.1) 1 < y} ≤ 1 :=
        measureReal_le_one
      rw [abs_le]; constructor <;> linarith
  have hkol_lt : ∀ u : Fin 2 → Fin 1 → ℝ,
      (⨆ y : ℝ, |P.real {ω | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω) j.1) 1 < y} -
        (bootstrapSampleLaw (Fin 2) u).real {uStar | descOrderStat
          (fun j : ({0} : Finset (Fin 1)) ↦ bootstrapTestStat 2 u uStar j.1) 1 < y}|) < 3 / 5 :=
    fun u ↦ (hkol_pt u).trans_lt (by norm_num)
  have hkol_prob : 1 - (0 : ℝ) ≤ P.real {ω | (⨆ y : ℝ,
      |P.real {ω' | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
          sampleTestStat 2 (U ω') j.1) 1 < y} -
        (bootstrapSampleLaw (Fin 2) (U ω)).real {uStar | descOrderStat
          (fun j : ({0} : Finset (Fin 1)) ↦ bootstrapTestStat 2 (U ω) uStar j.1) 1 < y}|) <
      3 / 5} := by
    have huniv : {ω : Fin 2 → Fin 1 → ℝ | (⨆ y : ℝ,
        |P.real {ω' | descOrderStat (fun j : ({0} : Finset (Fin 1)) ↦
            sampleTestStat 2 (U ω') j.1) 1 < y} -
          (bootstrapSampleLaw (Fin 2) (U ω)).real {uStar | descOrderStat
            (fun j : ({0} : Finset (Fin 1)) ↦ bootstrapTestStat 2 (U ω) uStar j.1) 1 < y}|) <
        3 / 5} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hkol_lt (U ω)
    rw [huniv, probReal_univ]; norm_num
  have hq_gt : 1 < (P.map fun ω' ↦ descOrderStat
      (fun j : ({0} : Finset (Fin 1)) ↦ sampleTestStat 2 (U ω') j.1) 1).quantile (1 - 1 / 10) := by
    rw [hlaw_S]; exact one_lt_quantile_gaussianReal_zero_one_nine_tenths
  let E : Set (Fin 2 → Fin 1 → ℝ) :=
    Set.pi Set.univ fun _ : Fin 2 ↦ Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (1 / 2)
  have hE_sub : E ⊆ {ω | (3 / 5 : ℝ) ≤
      (P.map fun ω' ↦ descOrderStat
        (fun j : ({0} : Finset (Fin 1)) ↦ sampleTestStat 2 (U ω') j.1) 1).quantile (1 - 1 / 10) -
        bootstrapCriticalValue 2 (1 / 10) 1 (U ω) {0}} := by
    intro ω hω
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, E] at hω
    have h0 := hω 0 0; have h1 := hω 1 0
    have hdiff : |ω 0 0 - ω 1 0| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hc_le := bootstrapCriticalValue_finTwo_singleton_le (1 / 10) (by norm_num) (by norm_num)
      (0 : Fin 1) (U ω)
    have hc_lt : bootstrapCriticalValue 2 (1 / 10) 1 (U ω) {0} < 2 / 5 := by
      calc bootstrapCriticalValue 2 (1 / 10) 1 (U ω) {0}
          ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * |ω 0 0 - ω 1 0| := hc_le
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ < (4 / 5) * (1 / 2) := by linarith [two_rpow_neg_half_lt_four_fifths]
        _ = 2 / 5 := by norm_num
    simp only [Set.mem_ofPred_eq]; linarith
  exact ⟨hind, hident, hgauss, hvar, htrue, hkol_lt, hkol_prob,
    pi_Icc_zero_half_pos.trans_le (measureReal_mono hE_sub)⟩

private lemma le_cdf_bootstrapLaw {ι : Type*} {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 ≤ α)
    (u : Fin n → ι → ℝ) (I : Finset ι) (k : ℕ) :
    1 - α ≤ cdf (bootstrapLaw (Fin n)
      (fun uStar ↦ descOrderStat (fun j : I ↦ bootstrapTestStat n u uStar j.1) k) u)
      (bootstrapCriticalValue n α k u I) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [sub_zero, bootstrapLaw_eq_map_uniformOn_fin, bootstrapCriticalValue_zero_eq_sup',
      TauCeti.Probability.cdf_map_uniformOn_univ]
    have hfilt : Finset.univ.filter (fun sel : Fin n → Fin n ↦
        descOrderStat (fun j : I ↦ bootstrapTestStat n u (fun i ↦ u (sel i)) j.1) k ≤
          Finset.univ.sup' Finset.univ_nonempty fun sel : Fin n → Fin n ↦
            descOrderStat (fun j : I ↦ bootstrapTestStat n u (fun i ↦ u (sel i)) j.1) k) =
        Finset.univ := by
      rw [Finset.filter_eq_self]
      intro sel _
      exact Finset.le_sup' (fun sel : Fin n → Fin n ↦
        descOrderStat (fun j : I ↦ bootstrapTestStat n u (fun i ↦ u (sel i)) j.1) k)
        (Finset.mem_univ sel)
    rw [hfilt, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · rw [bootstrapCriticalValue_def]
    exact Measure.le_cdf_quantile _ (sub_lt_self 1 hα_pos)

private lemma bootstrapCriticalValue_mono_nonneg {ι : Type*} {n : ℕ} [NeZero n] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {k : ℕ} (hk₁ : 1 ≤ k) (u : Fin n → ι → ℝ)
    {K₁ K₂ : Finset ι} (hK : K₁ ⊆ K₂) (hkK₁ : k ≤ #K₁) :
    bootstrapCriticalValue n α k u K₁ ≤ bootstrapCriticalValue n α k u K₂ := by
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · rw [bootstrapCriticalValue_zero_eq_sup', bootstrapCriticalValue_zero_eq_sup',
      Finset.sup'_le_iff]
    intro sel _
    exact (descOrderStat_subtype_mono hK hk₁ hkK₁ _).trans
      (Finset.le_sup' (fun s : Fin n → Fin n ↦
        descOrderStat (fun j : K₂ ↦ bootstrapTestStat n u (fun i ↦ u (s i)) j.1) k)
        (Finset.mem_univ sel))
  · exact bootstrapCriticalValue_mono hα_pos hα₁ hk₁ u hK hkK₁

private lemma good_kolmogorov_imp_quantile_le {Ω ι : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → Fin n → ι → ℝ} (hU : AEMeasurable U P) (I : Finset ι) (k : ℕ)
    {α γ : ℝ} (hα : 0 ≤ α) (hαγ : α + γ < 1) {ω : Ω}
    (hkol : (⨆ y : ℝ,
      |P.real {ω' | descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k < y} -
        (bootstrapSampleLaw (Fin n) (U ω)).real
          {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y}|) < γ) :
    (P.map fun ω' ↦ descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k).quantile
        (1 - α - γ) ≤
      bootstrapCriticalValue n α k (U ω) I := by
  let S : Ω → ℝ := fun ω' ↦ descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k
  have hS_aem : AEMeasurable S P :=
    ((measurable_descOrderStat_subtype I k).comp (measurable_sampleTestStat n)).comp_aemeasurable
      hU
  have hbdd : BddAbove (Set.range fun y : ℝ ↦
      |P.real {ω' | S ω' < y} -
        (bootstrapSampleLaw (Fin n) (U ω)).real
          {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y}|) :=
    bddAbove_abs_sub_prob P (bootstrapSampleLaw (Fin n) (U ω)) S
      (fun uStar ↦ descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k)
  have hγ_pos : 0 < γ :=
    lt_of_le_of_lt ((abs_nonneg _).trans (le_ciSup hbdd 0)) hkol
  have h0_lt : 0 < 1 - α - γ := by linarith
  have h_lt_1 : 1 - α - γ < 1 := by linarith
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hc_lt_y, hy_lt_q⟩ := exists_between hlt
  have hS_lt : P.real {ω' | S ω' < y} < 1 - α - γ := by
    have hle : P.real {ω' | S ω' < y} ≤ P.real {ω' | S ω' ≤ y} :=
      measureReal_mono fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
    have hcdf : P.real {ω' | S ω' ≤ y} = cdf (P.map S) y := by
      have hpre : {ω' | S ω' ≤ y} = S ⁻¹' Set.Iic y := rfl
      rw [hpre, ← map_measureReal_apply_of_aemeasurable hS_aem measurableSet_Iic, ← cdf_eq_real]
    have hlt_cdf : cdf (P.map S) y < 1 - α - γ :=
      (Measure.lt_quantile_iff (P.map S) h0_lt h_lt_1).mp hy_lt_q
    linarith
  have hc_lt_boot : 1 - α ≤ (bootstrapSampleLaw (Fin n) (U ω)).real
      {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y} := by
    have hcdf_c := le_cdf_bootstrapLaw hα (U ω) I k
    have hstat_meas : Measurable fun uStar ↦
        descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k :=
      (measurable_descOrderStat_subtype I k).comp (measurable_bootstrapTestStat n (U ω))
    have hlaw_eq :
        cdf (bootstrapLaw (Fin n) (fun uStar ↦
            descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k) (U ω))
            (bootstrapCriticalValue n α k (U ω) I) ≤
          (bootstrapSampleLaw (Fin n) (U ω)).real
            {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k ≤
              bootstrapCriticalValue n α k (U ω) I} := by
      rw [bootstrapLaw_def, Measure.cdf_map _ _ hstat_meas.aemeasurable]; rfl
    have hsub : {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k ≤
          bootstrapCriticalValue n α k (U ω) I} ⊆
        {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y} :=
      fun _ h ↦ h.trans_lt hc_lt_y
    exact (hlaw_eq.trans (measureReal_mono hsub)).trans' hcdf_c
  have hle_diff : (bootstrapSampleLaw (Fin n) (U ω)).real
      {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y} -
      P.real {ω' | S ω' < y} ≤
      |P.real {ω' | S ω' < y} - (bootstrapSampleLaw (Fin n) (U ω)).real
        {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y}| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have hy_lt := hle_diff.trans_lt ((le_ciSup hbdd y).trans_lt hkol)
  linarith

/-- Repaired quantile bound from Kolmogorov closeness: under uniform Kolmogorov distance `< γ`
outside a set of probability at most `δ`, the bootstrap critical value `cHat_I(1 - α, k)` falls
below the shifted true quantile `q_{1 - α - γ}` with probability at most `δ`. -/
theorem erratum5_repaired_quantile {Ω ι : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → Fin n → ι → ℝ} (hU : AEMeasurable U P) (I : Finset ι) (k : ℕ)
    {α γ δ : ℝ} (hα : 0 ≤ α) (hαγ : α + γ < 1)
    (hkol : P.real {ω | (⨆ y : ℝ,
      |P.real {ω' | descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k < y} -
        (bootstrapSampleLaw (Fin n) (U ω)).real
          {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y}|) <
      γ}ᶜ ≤ δ) :
    P.real {ω | bootstrapCriticalValue n α k (U ω) I <
      (P.map fun ω' ↦ descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k).quantile
        (1 - α - γ)} ≤ δ := by
  have hsub : {ω | bootstrapCriticalValue n α k (U ω) I <
      (P.map fun ω' ↦ descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k).quantile
        (1 - α - γ)} ⊆
      {ω | (⨆ y : ℝ,
        |P.real {ω' | descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k < y} -
          (bootstrapSampleLaw (Fin n) (U ω)).real
            {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y}|) <
        γ}ᶜ := by
    intro ω hω hgood
    exact not_le_of_gt hω (good_kolmogorov_imp_quantile_le hU I k hα hαγ hgood)
  exact (measureReal_mono hsub).trans hkol

/-- Repaired exceedance probability bound from Kolmogorov closeness: under uniform Kolmogorov
distance `< γ` outside a set of probability at most `δ`, the bootstrap critical value is exceeded
by `descOrderStat (fun j : I ↦ sampleTestStat n (U ω) j.1) k` with probability at most
`α + γ + δ`. -/
theorem erratum5_repaired_exceedance {Ω ι : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → Fin n → ι → ℝ} (hU : AEMeasurable U P) (I : Finset ι) (k : ℕ)
    {α γ δ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hαγ : α + γ < 1)
    (hkol : P.real {ω | (⨆ y : ℝ,
      |P.real {ω' | descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k < y} -
        (bootstrapSampleLaw (Fin n) (U ω)).real
          {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y}|) <
      γ}ᶜ ≤ δ) :
    P.real {ω | bootstrapCriticalValue n α k (U ω) I <
      descOrderStat (fun j : I ↦ sampleTestStat n (U ω) j.1) k} ≤ α + γ + δ := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have hempty : {ω | (⨆ y : ℝ,
        |P.real {ω' | descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k < y} -
          (bootstrapSampleLaw (Fin n) (U ω)).real
            {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y}|) <
        0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hbdd := bddAbove_abs_sub_prob P (bootstrapSampleLaw (Fin n) (U ω))
        (fun ω' ↦ descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k)
        (fun uStar ↦ descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k)
      exact (abs_nonneg _).trans (le_ciSup hbdd 0)
    rw [hempty, Set.compl_empty, probReal_univ] at hkol
    exact measureReal_le_one.trans (by linarith)
  · let S : Ω → ℝ := fun ω ↦ descOrderStat (fun j : I ↦ sampleTestStat n (U ω) j.1) k
    let q : ℝ := (P.map S).quantile (1 - α - γ)
    have hS_aem : AEMeasurable S P :=
      ((measurable_descOrderStat_subtype I k).comp (measurable_sampleTestStat n)).comp_aemeasurable
        hU
    have hq_tail : P.real {ω | q < S ω} ≤ α + γ := by
      have hpre : {ω | q < S ω} = S ⁻¹' Set.Ioi q := rfl
      rw [hpre, ← map_measureReal_apply_of_aemeasurable hS_aem measurableSet_Ioi,
        Measure.measureReal_Ioi_eq_one_sub_cdf]
      have hle : 1 - α - γ ≤ cdf (P.map S) q := Measure.le_cdf_quantile (P.map S) (by linarith)
      linarith
    have hq_dev : P.real {ω | bootstrapCriticalValue n α k (U ω) I < q} ≤ δ :=
      erratum5_repaired_quantile hU I k hα hαγ hkol
    have hsub : {ω | bootstrapCriticalValue n α k (U ω) I < S ω} ⊆
        {ω | bootstrapCriticalValue n α k (U ω) I < q} ∪ {ω | q < S ω} := by
      intro ω hω
      rcases lt_or_ge (bootstrapCriticalValue n α k (U ω) I) q with hc | hc
      · exact Or.inl hc
      · exact Or.inr (hc.trans_lt hω)
    calc P.real {ω | bootstrapCriticalValue n α k (U ω) I < S ω}
        ≤ P.real ({ω | bootstrapCriticalValue n α k (U ω) I < q} ∪ {ω | q < S ω}) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | bootstrapCriticalValue n α k (U ω) I < q} + P.real {ω | q < S ω} :=
          measureReal_union_le _ _
      _ ≤ δ + (α + γ) := add_le_add hq_dev hq_tail
      _ = α + γ + δ := by ring

/-- Repaired `k-FWER` bound from Kolmogorov closeness: under uniform Kolmogorov distance `< γ`
outside a set of probability at most `δ` at the true-null subset `I`, the Romano–Wolf bootstrap
step-down procedure controls `kFWER` at level `α + γ + δ`. -/
theorem erratum5_repaired_kFWER {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → Fin n → ι → ℝ} (hU : AEMeasurable U P) {k : ℕ} (hk₁ : 1 ≤ k)
    {α γ δ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hαγ : α + γ < 1)
    (hkol : P.real {ω | (⨆ y : ℝ,
      |P.real {ω' | descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
          sampleTestStat n (U ω') j.1) k < y} -
        (bootstrapSampleLaw (Fin n) (U ω)).real {uStar | descOrderStat
          (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
            bootstrapTestStat n (U ω) uStar j.1) k < y}|) < γ}ᶜ ≤ δ) :
    kFWER (meanNonposNull n) (P.map U) k (rejectionSet n α k) ≤ α + γ + δ := by
  by_cases hlt : #(trueNulls (meanNonposNull n) (P.map U)) < k
  · rw [kFWER_eq_zero_of_card_trueNulls_lt _ _ hlt]
    have hδ : 0 ≤ δ := measureReal_nonneg.trans hkol
    linarith
  · have hkI : k ≤ #(trueNulls (meanNonposNull n) (P.map U)) := Nat.le_of_not_lt hlt
    have hα₁ : α < 1 := by linarith
    have hmono : ∀ (u : Fin n → ι → ℝ) (K : Finset ι),
        trueNulls (meanNonposNull n) (P.map U) ⊆ K → k ≤ #K →
          bootstrapCriticalValue n α k u (trueNulls (meanNonposNull n) (P.map U)) ≤
            bootstrapCriticalValue n α k u K :=
      fun u K hK _ ↦ bootstrapCriticalValue_mono_nonneg hα hα₁ hk₁ u hK hkI
    have hrw := kFWER_romanoWolfRejectionSet_le (meanNonposNull n) (P.map U) hk₁
      (sampleTestStat n) (bootstrapCriticalValue n α k) hmono
    have hm : MeasurableSet
        {u : Fin n → ι → ℝ |
          bootstrapCriticalValue n α k u (trueNulls (meanNonposNull n) (P.map U)) <
            descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
              sampleTestStat n u j.1) k} :=
      measurableSet_lt
        (measurable_bootstrapCriticalValue n α k (trueNulls (meanNonposNull n) (P.map U)))
        ((measurable_descOrderStat_subtype (trueNulls (meanNonposNull n) (P.map U)) k).comp
          (measurable_sampleTestStat n))
    rw [show rejectionSet n α k = fun u ↦
        romanoWolfRejectionSet k (sampleTestStat n u) (bootstrapCriticalValue n α k u) from
      funext (rejectionSet_def n α k)]
    have hmap : (P.map U).real {u : Fin n → ι → ℝ |
        bootstrapCriticalValue n α k u (trueNulls (meanNonposNull n) (P.map U)) <
          descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
            sampleTestStat n u j.1) k} =
        P.real {ω | bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) <
          descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
            sampleTestStat n (U ω) j.1) k} :=
      map_measureReal_apply_of_aemeasurable hU hm
    exact (hrw.trans_eq hmap).trans
      (erratum5_repaired_exceedance hU (trueNulls (meanNonposNull n) (P.map U)) k hα hγ hαγ
        hkol)

end Erratum5

end Papers.arxiv_2107_10766
