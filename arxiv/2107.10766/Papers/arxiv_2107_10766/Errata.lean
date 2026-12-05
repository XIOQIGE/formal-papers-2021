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

public import PaperLib.Probability.Gaussian.OrderStat.Defs
public import PaperLib.Probability.Gaussian.OrderStat.Density
public import PaperLib.Probability.Gaussian.OrderStat.TieBreaking
public import PaperLib.Statistics.MultipleTesting.RomanoWolf
public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2107_10766.MultipleTesting

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Formalization Notes and Repaired Statements (Items 1–4)

Formal counterexamples on genuine Gaussian and empirical-bootstrap carriers, together with
proved repaired statements, for four discrepancies in Damian Kozbur, *Dimension-Free
Anticoncentration Bounds for Gaussian Order Statistics with Discussion of Applications to Multiple
Testing*, `arXiv:2107.10766` (`Anticoncentration_kmax.tex`)
(see `Papers.arxiv_2107_10766.ErrataKolmogorov` for Erratum 5 at line 459):

1. **Line 385 (marginal domination of `kTildeMax`)**:
   The proof of Lemma 1 states $\Pr(k\text{-}\widetilde{\max}(X) \in B) \le k \Pr(X_j \in B)$ for
   any single coordinate $j$ and Borel set $B$. This fails already for $k = 1$, $p = 2$,
   $X \sim \mathcal{N}(0, I_2)$, $j = 0$, and $B = [0, \infty)$, where the left-hand side is $3/4$
   and the right-hand side is $1/2$ (`erratum1_counterexample`). The repaired statement sums the
   marginals, $\Pr(k\text{-}\widetilde{\max}(X) \in B) \le k^{-1} \sum_{j} \Pr(X_j \in B)
   \le \sum_j \Pr(X_j \in B)$ (`erratum1_repaired_sum_inv`, `erratum1_repaired_sum`), which
   still yields absolute continuity with respect to Lebesgue measure.
2. **Line 392 (unadjusted tie indicator in slice representation)**:
   The proof of Lemma 1 equates $\Pr(j \in A^* \mid X_j = y)$ with the unadjusted exceedance
   probability $\Pr(\forall |A| = k,\, \min_{l \in A} X_l \le X_j \mid X_j = y)$. On perfectly
   correlated $(Z, Z)$ with $k = 1$, $j = 0$, the tie-broken inclusion probability is $1/2$ at
   every slice $y$ (and unconditionally), whereas the unadjusted indicator probability is $1$
   (`erratum2_counterexample`). The repaired formulation uses the tie-inclusion-weighted slice
   function `gaussianOrderStatSliceWeight` (`erratum2_repaired`).
3. **Line 425 (sense of `k-FWER`)**:
   The text defines $k\text{-}\mathsf{FWER}$ as the probability that *at most* $k$ true nulls are
   rejected (`paperKFwerDef`), under which the trivial empty rejection rule yields error rate $1 >
   \alpha$ (`erratum3_counterexample`). The intended definition (*at least* $k$ true nulls
   rejected, `Statistics.kFWER`) gives $0$ for the empty rule and satisfies the Romano–Wolf finite-
   sample control bound (`erratum3_repaired_empty`, `erratum3_repaired`).
4. **Lines 449, 453–454 (whole-vector vs. true-null subset order statistic; citation typo)**:
   Line 449 writes $\Pr(k\text{-}\max(T) \ge \hat{c}_I(1-\alpha, k))$ for the *full* statistic
   vector $T$ instead of the true-null subset $k$-max `descOrderStat (fun j : I ↦ T j.1) k`,
   and line 453 cites Theorem 2.2 rather than Theorem 2.1 of Romano and Wolf (2007). Under
   $U_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}((10, 0), I_2)$ with $n = 2$, $k = 1$,
   $\alpha = 1/2$, $\gamma = 1/100$, $\delta = 0$, the true-null set is $I = \{1\}$ and the
   quantile deviation condition holds with $\delta = 0$, yet the full-vector exceedance probability
   strictly exceeds $\alpha + 2 k \gamma (1 + \mathbb{E}[\|U_0\|_\infty]) + \delta$
   (`erratum4_counterexample`). Restricting to the true-null subset gives both the quantile
   exceedance bound and `k-FWER` control (`erratum4_repaired`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Statistics PaperLib.Statistics Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2107_10766

/-! ### Shared Gaussian, Order-Statistic, and Bootstrap Helpers -/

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

/-! ### 1. Erratum 1: Marginal Bound for `kTildeMax` -/

section Erratum1

private lemma kTildeMax_one_finTwo (x : Fin 2 → ℝ) (t : OrderStatTieSpace (Fin 2) 1) :
    kTildeMax 1 x t = max (x 0) (x 1) := by
  have hk1 : (1 : ℕ) ≤ 1 := le_rfl
  have hk2 : 1 ≤ Fintype.card (Fin 2) := by decide
  have hset : randomArgmaxSet 1 x t ∈ kSubsetArgmax 1 x :=
    randomArgmaxSet_mem_kSubsetArgmax hk2 x t
  have hcard : #(randomArgmaxSet 1 x t) = 1 := (mem_kSubsetArgmax.mp hset).1
  have hidx : randomArgmaxIndex 1 x t ∈ randomArgmaxSet 1 x t :=
    randomArgmaxIndex_mem_randomArgmaxSet hk1 hk2 x t
  have hne : (randomArgmaxSet 1 x t).Nonempty := ⟨_, hidx⟩
  have h_eq : kTildeMax 1 x t = (randomArgmaxSet 1 x t).inf' hne x := by
    rw [kTildeMax_def]
    refine le_antisymm (Finset.le_inf' hne x fun j hj ↦ ?_) (Finset.inf'_le x hidx)
    rw [Finset.card_le_one.mp hcard.le j hj _ hidx]
  rw [h_eq, inf'_mem_kSubsetArgmax hk1 hk2 hset hne, descOrderStat_one]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty x fun i _ ↦ ?_)
    (max_le (Finset.le_sup' x (Finset.mem_univ 0)) (Finset.le_sup' x (Finset.mem_univ 1)))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma gaussianReal_Iio_zero :
    (gaussianReal 0 1).real (Set.Iio 0) = 1 / 2 := by
  rw [gaussianReal_Iio_eq_cdf 0 one_ne_zero 0,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

private lemma gaussianReal_Ici_zero :
    (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2 := by
  have hcompl : (Set.Iio (0 : ℝ))ᶜ = Set.Ici 0 := by ext x; simp [Set.mem_Ici]
  rw [← hcompl, measureReal_compl measurableSet_Iio, probReal_univ, gaussianReal_Iio_zero]
  norm_num

/-- Counterexample showing that the marginal domination inequality fails even for `k = 1`,
`ι = Fin 2`, and `X ~ N(0, I_2)` at `j = 0`, `B = [0, ∞)` (LHS `1 / 2`, RHS `3 / 4`). -/
theorem erratum1_counterexample :
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
    let X : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let B : Set ℝ := Set.Ici 0
    HasGaussianLaw X P ∧
    Measurable X ∧
    (∀ i : Fin 2, ∫ ω, X ω i ∂P = 0) ∧
    (∀ i : Fin 2, ∫ ω, (X ω i) ^ 2 ∂P = 1) ∧
    (∀ i : Fin 2, Var[fun ω ↦ X ω i; P] = 1) ∧
    MeasurableSet B ∧
    1 ≤ (1 : ℕ) ∧
    1 ≤ Fintype.card (Fin 2) ∧
    P.real {ω | X ω 0 ∈ B} = 1 / 2 ∧
    (P.prod (tieMeasure (Fin 2) 1)).real {p | kTildeMax 1 (X p.1) p.2 ∈ B} = 3 / 4 ∧
    (1 : ℝ) * P.real {ω | X ω 0 ∈ B} <
      (P.prod (tieMeasure (Fin 2) 1)).real {p | kTildeMax 1 (X p.1) p.2 ∈ B} := by
  intro P X B
  have hG : HasGaussianLaw X P := hasGaussianLaw_pi_gaussianReal (fun _ ↦ 0)
  have hmean : ∀ i : Fin 2, ∫ ω, X ω i ∂P = 0 := fun i ↦
    integral_eval_pi_gaussianReal (fun _ ↦ 0) i
  have hvar : ∀ i : Fin 2, Var[fun ω ↦ X ω i; P] = 1 := fun i ↦
    variance_eval_pi_gaussianReal (fun _ ↦ 0) i
  have hsq : ∀ i : Fin 2, ∫ ω, (X ω i) ^ 2 ∂P = 1 := fun i ↦ by
    have hXi : AEMeasurable (fun ω ↦ X ω i) P :=
      (HasGaussianLaw.eval (X := fun l ω ↦ X ω l) hG i).aemeasurable
    rw [← variance_of_integral_eq_zero hXi (hmean i), hvar i]
  have hLHS : P.real {ω | X ω 0 ∈ B} = 1 / 2 := by
    have mp := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
    have hpre : {ω : Fin 2 → ℝ | X ω 0 ∈ B} = (fun ω ↦ ω 0) ⁻¹' B := rfl
    rw [hpre, ← map_measureReal_apply mp.measurable measurableSet_Ici, mp.map_eq]
    exact gaussianReal_Ici_zero
  have hRHS :
      (P.prod (tieMeasure (Fin 2) 1)).real {p | kTildeMax 1 (X p.1) p.2 ∈ B} = 3 / 4 := by
    have hev : {p : (Fin 2 → ℝ) × OrderStatTieSpace (Fin 2) 1 | kTildeMax 1 (X p.1) p.2 ∈ B} =
        {ω : Fin 2 → ℝ | 0 ≤ max (ω 0) (ω 1)} ×ˢ Set.univ := by
      ext ⟨ω, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, X, B,
        kTildeMax_one_finTwo, Set.mem_Ici]
      rfl
    rw [hev, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    have hcompl : {ω : Fin 2 → ℝ | 0 ≤ max (ω 0) (ω 1)} =
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Iio (0 : ℝ))ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
        Set.mem_Iio, true_implies, not_forall, not_lt]
      constructor
      · intro h
        rcases le_max_iff.mp h with h0 | h1
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact hi.trans (le_max_left _ _)
        · exact hi.trans (le_max_right _ _)
    have hm_pi : MeasurableSet (Set.pi (Set.univ : Set (Fin 2)) fun _ : Fin 2 ↦ Set.Iio (0 : ℝ)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
    rw [hcompl, measureReal_compl hm_pi, probReal_univ, measureReal_def, Measure.pi_pi]
    simp only [Fin.prod_univ_two, ENNReal.toReal_mul, ← measureReal_def, gaussianReal_Iio_zero]
    norm_num
  refine ⟨hG, measurable_id, hmean, hsq, hvar, measurableSet_Ici, le_rfl, by decide,
    hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

/-- Repaired marginal domination bound with the `k⁻¹` factor: the law of `kTildeMax k (X ·)` is
bounded above by `k⁻¹` times the sum of all marginal laws of `X`. -/
theorem erratum1_repaired_sum_inv {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 1 ≤ k)
    (hkp : k ≤ Fintype.card ι) {X : Ω → ι → ℝ} (hX : Measurable X) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B} ≤
      (k : ℝ)⁻¹ * ∑ j : ι, P.real {ω | X ω j ∈ B} := by
  rw [measureReal_kTildeMax_mem_eq_sum P hk hkp hX hB]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  have hj_meas : MeasurableSet {ω | X ω j ∈ B} := ((measurable_pi_apply j).comp hX) hB
  have hind_int : Integrable (fun ω ↦ B.indicator (1 : ℝ → ℝ) (X ω j)) P := by
    refine Integrable.of_bound
      (((measurable_one.indicator hB).comp ((measurable_pi_apply j).comp hX)).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : X ω j ∈ B <;> simp [h]
  have hw_int :
      Integrable (fun ω ↦ B.indicator (1 : ℝ → ℝ) (X ω j) * tieInclusionWeight k (X ω) j) P := by
    refine Integrable.of_bound
      ((((measurable_one.indicator hB).comp ((measurable_pi_apply j).comp hX)).mul
        ((measurable_tieInclusionWeight k j).comp hX)).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 : 0 ≤ B.indicator (1 : ℝ → ℝ) (X ω j) :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2 : B.indicator (1 : ℝ → ℝ) (X ω j) ≤ 1 := by
      by_cases h : X ω j ∈ B <;> simp [h]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (tieInclusionWeight_nonneg k (X ω) j))]
    exact (mul_le_mul_of_nonneg_left (tieInclusionWeight_le_one k (X ω) j) h1).trans (by linarith)
  have hmono :
      ∫ ω, B.indicator (1 : ℝ → ℝ) (X ω j) * tieInclusionWeight k (X ω) j ∂P ≤
        ∫ ω, B.indicator (1 : ℝ → ℝ) (X ω j) ∂P :=
    integral_mono hw_int hind_int fun ω ↦ mul_le_of_le_one_right
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (tieInclusionWeight_le_one k (X ω) j)
  have hind_eq : ∫ ω, B.indicator (1 : ℝ → ℝ) (X ω j) ∂P = P.real {ω | X ω j ∈ B} := by
    have hpre : (fun ω ↦ B.indicator (1 : ℝ → ℝ) (X ω j)) =
        {ω | X ω j ∈ B}.indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : X ω j ∈ B <;> simp [h]
    rw [hpre, integral_indicator_one hj_meas]
  exact hmono.trans_eq hind_eq

/-- Repaired marginal domination bound: the law of `kTildeMax k (X ·)` is bounded above by the
sum of all marginal laws of `X`, implying absolute continuity with respect to Lebesgue measure. -/
theorem erratum1_repaired_sum {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 1 ≤ k)
    (hkp : k ≤ Fintype.card ι) {X : Ω → ι → ℝ} (hX : Measurable X) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B} ≤
      ∑ j : ι, P.real {ω | X ω j ∈ B} := by
  refine (erratum1_repaired_sum_inv P hk hkp hX hB).trans ?_
  have hkinv : (k : ℝ)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; exact_mod_cast hk
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) hkinv

end Erratum1

/-! ### 2. Erratum 2: Tie-Weighted vs. Unadjusted Indicator Slice Probability -/

section Erratum2

private lemma tieInclusionWeight_const_finTwo (y : ℝ) :
    tieInclusionWeight 1 (fun _ : Fin 2 ↦ y) 0 = 1 / 2 := by
  classical
  rw [tieInclusionWeight_eq le_rfl (by decide) (fun _ : Fin 2 ↦ y) 0]
  have hg : #{l : Fin 2 | y < y} = 0 := by simp
  have hh : #{l : Fin 2 | y ≤ y} = 2 := by simp
  rw [hg, hh]
  norm_num

/-- Counterexample on perfectly correlated `(Z, Z)` (`Z ~ N(0, 1)`, `ι = Fin 2`, `k = 1`, `j = 0`):
the true tie-weighted slice probability is `1 / 2` everywhere (and `1 / 2` unconditionally), while
the unadjusted condition `∀ |A| = 1, min_{l ∈ A} X_l ≤ X_0` holds with probability `1`. -/
theorem erratum2_counterexample :
    let P : Measure ℝ := gaussianReal 0 1
    let X : ℝ → Fin 2 → ℝ := fun z _ ↦ z
    HasGaussianLaw X P ∧
    Measurable X ∧
    (∀ i : Fin 2, ∫ z, X z i ∂P = 0) ∧
    (∀ i : Fin 2, ∫ z, (X z i) ^ 2 ∂P = 1) ∧
    (∀ i : Fin 2, Var[fun z ↦ X z i; P] = 1) ∧
    1 ≤ (1 : ℕ) ∧
    1 ≤ Fintype.card (Fin 2) ∧
    (∀ y : ℝ, gaussianOrderStatSliceWeight P X 1 0 y = 1 / 2) ∧
    (∀ y : ℝ, (P.map (gaussianResidual X P 0)).real
      {v | ∀ A : Finset (Fin 2), #A = 1 → ∀ hA : A.Nonempty,
        A.inf' hA (fun l ↦ v l + gaussianResidualCoeff X P l 0 * y) ≤ y} = 1) ∧
    (P.prod (tieMeasure (Fin 2) 1)).real {p | (0 : Fin 2) ∈ randomArgmaxSet 1 (X p.1) p.2} =
      1 / 2 ∧
    P.real {z | ∀ A : Finset (Fin 2), #A = 1 → ∀ hA : A.Nonempty,
      A.inf' hA (X z) ≤ X z 0} = 1 := by
  intro P X
  let L : ℝ →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.pi fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ ℝ
  have hG_id : HasGaussianLaw (id : ℝ → ℝ) P := IsGaussian.hasGaussianLaw_id
  have hG : HasGaussianLaw X P := hG_id.map L
  have hXm : Measurable X := L.continuous.measurable
  have hmean : ∀ i : Fin 2, ∫ z, X z i ∂P = 0 := fun _ ↦ integral_id_gaussianReal
  have hvar : ∀ i : Fin 2, Var[fun z ↦ X z i; P] = 1 := fun _ ↦ by
    change Var[fun z : ℝ ↦ z; gaussianReal 0 1] = 1
    simp [variance_fun_id_gaussianReal]
  have hsq : ∀ i : Fin 2, ∫ z, (X z i) ^ 2 ∂P = 1 := fun i ↦ by
    have hXi : AEMeasurable (fun z ↦ X z i) P :=
      (HasGaussianLaw.eval (X := fun l z ↦ X z l) hG i).aemeasurable
    rw [← variance_of_integral_eq_zero hXi (hmean i), hvar i]
  have hcoeff : ∀ l : Fin 2, gaussianResidualCoeff X P l 0 = 1 := fun l ↦ by
    rw [gaussianResidualCoeff_def]
    change cov[id, id; P] = 1
    rw [covariance_self aemeasurable_id]
    exact hvar 0
  have hres0 : gaussianResidual X P 0 = fun _ _ ↦ 0 := by
    ext z l; rw [gaussianResidual_def, hcoeff l]; simp [X]
  have hmap_res : P.map (gaussianResidual X P 0) = Measure.dirac 0 := by
    have hres' : gaussianResidual X P 0 = fun _ ↦ (0 : Fin 2 → ℝ) := hres0
    rw [hres', Measure.map_const, measure_univ, one_smul]
  have hslice : ∀ y : ℝ, gaussianOrderStatSliceWeight P X 1 0 y = 1 / 2 := fun y ↦ by
    have hsm : StronglyMeasurable fun v : Fin 2 → ℝ ↦
        tieInclusionWeight 1 (fun l ↦ y * gaussianResidualCoeff X P l 0 + v l) 0 :=
      ((measurable_tieInclusionWeight 1 0).comp
        (Measurable.of_eval fun l ↦
          measurable_const.add (measurable_pi_apply l))).stronglyMeasurable
    rw [gaussianOrderStatSliceWeight_def, hmap_res, integral_dirac' _ 0 hsm]
    have hfun : (fun l : Fin 2 ↦ y * gaussianResidualCoeff X P l 0 + (0 : Fin 2 → ℝ) l) =
        fun _ : Fin 2 ↦ y := by ext l; rw [hcoeff l]; simp
    rw [hfun]
    exact tieInclusionWeight_const_finTwo y
  have hslice_unadj : ∀ y : ℝ, (P.map (gaussianResidual X P 0)).real
      {v | ∀ A : Finset (Fin 2), #A = 1 → ∀ hA : A.Nonempty,
        A.inf' hA (fun l ↦ v l + gaussianResidualCoeff X P l 0 * y) ≤ y} = 1 := by
    intro y
    let S : Set (Fin 2 → ℝ) := {v | ∀ A : Finset (Fin 2), #A = 1 → ∀ hA : A.Nonempty,
      A.inf' hA (fun l ↦ v l + gaussianResidualCoeff X P l 0 * y) ≤ y}
    have hm : MeasurableSet S := by
      have heq : S = ⋂ (A : Finset (Fin 2)) (_ : #A = 1) (hA : A.Nonempty),
          {v : Fin 2 → ℝ | A.inf' hA (fun l ↦ v l + gaussianResidualCoeff X P l 0 * y) ≤ y} := by
        ext v; simp [S]
      rw [heq]
      refine MeasurableSet.iInter fun A ↦ MeasurableSet.iInter fun hA1 ↦
        MeasurableSet.iInter fun hA ↦ ?_
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
      simp_rw [Finset.inf'_singleton]
      exact measurableSet_le ((measurable_pi_apply a).add measurable_const) measurable_const
    have hmem : (0 : Fin 2 → ℝ) ∈ S := fun A _ hA ↦ by
      have hc : (fun l : Fin 2 ↦ (0 : Fin 2 → ℝ) l + gaussianResidualCoeff X P l 0 * y) =
          fun _ ↦ y := by ext l; rw [hcoeff l]; simp
      rw [hc, Finset.inf'_const]
    change (P.map (gaussianResidual X P 0)).real S = 1
    rw [hmap_res, measureReal_def, Measure.dirac_apply' _ hm, Set.indicator_of_mem hmem,
      Pi.one_apply, ENNReal.toReal_one]
  have hjoint :
      (P.prod (tieMeasure (Fin 2) 1)).real {p | (0 : Fin 2) ∈ randomArgmaxSet 1 (X p.1) p.2} =
        1 / 2 := by
    have hev :
        {p : ℝ × OrderStatTieSpace (Fin 2) 1 | (0 : Fin 2) ∈ randomArgmaxSet 1 (X p.1) p.2} =
          {p | (0 : Fin 2) ∈ randomArgmaxSet 1 (X p.1) p.2 ∧ X p.1 0 ∈ Set.univ} := by
      ext p; simp
    rw [hev, measureReal_mem_randomArgmaxSet_and_eval_mem_eq (by decide) hG hXm hvar 0
      MeasurableSet.univ, Measure.restrict_univ, hmean 0]
    simp_rw [hslice, integral_mul_const, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    norm_num
  have hunadj :
      P.real {z | ∀ A : Finset (Fin 2), #A = 1 → ∀ hA : A.Nonempty,
        A.inf' hA (X z) ≤ X z 0} = 1 := by
    have huniv :
        {z : ℝ | ∀ A : Finset (Fin 2), #A = 1 → ∀ hA : A.Nonempty,
          A.inf' hA (X z) ≤ X z 0} = Set.univ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro A _ hA
      have hc : X z = fun _ : Fin 2 ↦ z := rfl
      rw [hc, Finset.inf'_const]
    rw [huniv, probReal_univ]
  exact ⟨hG, hXm, hmean, hsq, hvar, le_rfl, by decide, hslice, hslice_unadj, hjoint, hunadj⟩

/-- Repaired slice formulation: the Gaussian order-statistic slice weight is monotone nondecreasing
and bounded in `[0, 1]`, and the joint event `j ∈ randomArgmaxSet k (X p.1) p.2 ∧ X p.1 j ∈ B`
integrates the product of the marginal Gaussian density and `gaussianOrderStatSliceWeight`. -/
theorem erratum2_repaired {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : Ω → ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (hX : HasGaussianLaw X P) (hXm : Measurable X)
    (hvar : ∀ i, Var[fun ω ↦ X ω i; P] = 1) (j : ι) {B : Set ℝ} (hB : MeasurableSet B) :
    Monotone (gaussianOrderStatSliceWeight P X k j) ∧
      (∀ y, 0 ≤ gaussianOrderStatSliceWeight P X k j y ∧
        gaussianOrderStatSliceWeight P X k j y ≤ 1) ∧
      (P.prod (tieMeasure ι k)).real
        {p | j ∈ randomArgmaxSet k (X p.1) p.2 ∧ X p.1 j ∈ B} =
          ∫ y in B, gaussianPDFReal (∫ ω, X ω j ∂P) 1 y *
            gaussianOrderStatSliceWeight P X k j y ∂volume := by
  have := hX.isProbabilityMeasure
  have hL2 : ∀ i, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦
    (HasGaussianLaw.eval (X := fun l ω ↦ X ω l) hX i).memLp_two
  exact ⟨monotone_gaussianOrderStatSliceWeight hk hkp hL2 hvar j,
    fun y ↦ ⟨gaussianOrderStatSliceWeight_nonneg P X k j y,
      gaussianOrderStatSliceWeight_le_one P X k j y⟩,
    measureReal_mem_randomArgmaxSet_and_eval_mem_eq hkp hX hXm hvar j hB⟩

end Erratum2

/-! ### 3. Erratum 3: Definition of `k-FWER` ("at most `k`" vs. "at least `k`") -/

section Erratum3

/-- The inverted `k-FWER` formulation appearing in the source prose: the probability that *at most*
`k` true null hypotheses are rejected. -/
noncomputable def paperKFwerDef {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (k : ℕ) (R : 𝒳 → Finset ι) : ℝ :=
  μ.real {x | falseDiscoveries H μ (R x) ≤ k}

/-- Definitional equality for `paperKFwerDef`. -/
theorem paperKFwerDef_def {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (k : ℕ) (R : 𝒳 → Finset ι) :
    paperKFwerDef H μ k R = μ.real {x | falseDiscoveries H μ (R x) ≤ k} := by
  dsimp only [paperKFwerDef]

/-- Counterexample on the canonical i.i.d. `N(0, I_2)` model (`n = 2`, `ι = Fin 2`, `k = 1`): the
empty rejection rule commits `0` false discoveries everywhere, so `paperKFwerDef` equals `1`
(failing control at every level `α < 1`), whereas `kFWER` equals `0`. -/
theorem erratum3_counterexample :
    let P : Measure (Fin 2 → Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let U : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := id
    let R : (Fin 2 → Fin 2 → ℝ) → Finset (Fin 2) := fun _ ↦ ∅
    IsProbabilityMeasure P ∧
    iIndepFun (fun i ω ↦ U ω i) P ∧
    (∀ i : Fin 2, HasLaw (fun ω ↦ U ω i) (P.map fun ω ↦ U ω 0) P) ∧
    HasGaussianLaw (fun ω ↦ U ω 0) P ∧
    (∀ j : Fin 2, Var[fun ω ↦ U ω 0 j; P] = 1) ∧
    trueNulls (meanNonposNull 2) (P.map U) = Finset.univ ∧
    paperKFwerDef (meanNonposNull 2) (P.map U) 1 R = 1 ∧
    (∀ α : ℝ, α < 1 → α < paperKFwerDef (meanNonposNull 2) (P.map U) 1 R) ∧
    kFWER (meanNonposNull 2) (P.map U) 1 R = 0 := by
  intro P U R
  obtain ⟨hind, hident, hgauss, hmean, hvar⟩ :=
    hasGaussianLaw_iid_pi_gaussianReal (n := 2) (m := 2) (fun _ ↦ 0)
  have hP : IsProbabilityMeasure P := inferInstance
  have hident' : ∀ i : Fin 2, HasLaw (fun ω ↦ U ω i) (P.map fun ω ↦ U ω 0) P := hident
  have hgauss' : HasGaussianLaw (fun ω ↦ U ω 0) P := hgauss
  have hmean' : ∀ j : Fin 2, ∫ ω, U ω 0 j ∂P = 0 := hmean
  have htrue : trueNulls (meanNonposNull 2) (P.map U) = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    rw [mem_trueNulls_meanNonposNull_iff hident' hgauss', hmean' j]
  have hpaper : paperKFwerDef (meanNonposNull 2) (P.map U) 1 R = 1 := by
    rw [paperKFwerDef_def]
    have huniv : {x : Fin 2 → Fin 2 → ℝ |
        falseDiscoveries (meanNonposNull 2) (P.map U) (R x) ≤ 1} = Set.univ := by
      ext x; simp [R]
    rw [huniv, show P.map U = P from Measure.map_id, probReal_univ]
  have hkfw : kFWER (meanNonposNull 2) (P.map U) 1 R = 0 := by
    rw [kFWER_def]
    have hempty : {x : Fin 2 → Fin 2 → ℝ |
        1 ≤ falseDiscoveries (meanNonposNull 2) (P.map U) (R x)} = ∅ := by
      ext x; simp [R]
    rw [hempty, measureReal_empty]
  exact ⟨hP, hind, hident, hgauss, hvar, htrue, hpaper, fun α hα ↦ hpaper ▸ hα, hkfw⟩

/-- Under the standard definition of `kFWER` ("at least `k` true nulls rejected"), the empty
rejection rule has `kFWER = 0` for every `k ≥ 1`. -/
theorem erratum3_repaired_empty {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) {k : ℕ} (hk : 1 ≤ k) :
    kFWER H μ k (fun _ ↦ ∅) = 0 := by
  have hempty : {x : 𝒳 | k ≤ falseDiscoveries H μ (∅ : Finset ι)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, falseDiscoveries_empty, Set.mem_empty_iff_false, iff_false,
      not_le]
    exact hk
  rw [kFWER_def, hempty, measureReal_empty]

/-- Repaired `k-FWER` properties under the standard definition: the empty rejection rule has
`kFWER = 0` at `k = 1`, and the Romano–Wolf bootstrap step-down rule satisfies the finite-sample
`kFWER` upper bound. -/
theorem erratum3_repaired {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P)
    (hvar : ∀ j : ι, Var[fun ω ↦ U ω 0 j; P] = 1)
    {α γ δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {k : ℕ} (hk₁ : 1 ≤ k)
    (hdev : P.real {ω | γ ≤
      (P.map fun ω' ↦ descOrderStat
        (fun j : trueNulls (meanNonposNull n) (P.map U) ↦ sampleTestStat n (U ω') j.1) k).quantile
          (1 - α) -
        bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U))} ≤ δ) :
    kFWER (meanNonposNull n) (P.map U) 1 (fun _ ↦ ∅) = 0 ∧
      kFWER (meanNonposNull n) (P.map U) k (rejectionSet n α k) ≤
        α + 2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) + δ :=
  ⟨erratum3_repaired_empty (meanNonposNull n) (P.map U) le_rfl,
    kFWER_rejectionSet_bound hind hident hgauss hvar hα₀ hα₁ hγ hδ hk₁ hdev⟩

end Erratum3

/-! ### 4. Erratum 4: Whole-Vector vs. True-Null Subset `descOrderStat` -/

section Erratum4

private lemma bootstrapCriticalValue_finTwo_half_eq_zero {ι : Type*} (j₀ : ι)
    (u : Fin 2 → ι → ℝ) :
    bootstrapCriticalValue 2 (1 / 2) 1 u ({j₀} : Finset ι) = 0 := by
  let ν : Measure (Fin 2 → Fin 2) := uniformOn (Set.univ : Set (Fin 2 → Fin 2))
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let f : (Fin 2 → Fin 2) → ℝ := fun sel ↦
    descOrderStat (fun j : ({j₀} : Finset ι) ↦ bootstrapTestStat 2 u (fun i ↦ u (sel i)) j.1) 1
  have hboot : bootstrapCriticalValue 2 (1 / 2) 1 u ({j₀} : Finset ι) =
      (ν.map f).quantile (1 - 1 / 2) := by
    rw [bootstrapCriticalValue_def, bootstrapLaw_eq_map_uniformOn_fin]
  obtain ⟨h00, h11, h01, h10⟩ := finTwo_bootstrap_four_values j₀ u
  let d : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (u 0 j₀ - u 1 j₀)
  have hset : {x : ℝ | 1 - 1 / 2 ≤ cdf (ν.map f) x} = Set.Ici (0 : ℝ) := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_Ici, TauCeti.Probability.cdf_map_uniformOn_univ]
    have hcard_tot : (Fintype.card (Fin 2 → Fin 2) : ℝ) = 4 := by norm_num
    have hsum_ind : (#(Finset.univ.filter fun sel : Fin 2 → Fin 2 ↦ f sel ≤ x) : ℝ) =
        ∑ sel : Fin 2 → Fin 2, (if f sel ≤ x then (1 : ℝ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]; simp
    dsimp only at h00 h11 h01 h10
    rw [hcard_tot, hsum_ind, sum_finTwo_fun (fun sel ↦ if f sel ≤ x then (1 : ℝ) else 0)]
    dsimp only [f]
    simp_rw [h00, h01, h10, h11]
    change 1 - 1 / 2 ≤ ((if d ≤ x then (1 : ℝ) else 0) + (if (0 : ℝ) ≤ x then 1 else 0) +
      ((if (0 : ℝ) ≤ x then 1 else 0) + (if -d ≤ x then 1 else 0))) / 4 ↔ 0 ≤ x
    constructor
    · intro hle
      by_contra hlt
      rw [not_le] at hlt
      have h0x : ¬ (0 : ℝ) ≤ x := not_le.mpr hlt
      have hnotboth : ¬ (d ≤ x ∧ -d ≤ x) := fun h ↦ by linarith
      have hsum_le1 :
          (if d ≤ x then (1 : ℝ) else 0) + (if (0 : ℝ) ≤ x then 1 else 0) +
            ((if (0 : ℝ) ≤ x then 1 else 0) + (if -d ≤ x then 1 else 0)) ≤ 1 := by
        by_cases hd1 : d ≤ x <;> by_cases hd2 : -d ≤ x
        · exact absurd ⟨hd1, hd2⟩ hnotboth
        · simp [h0x, hd1, hd2]
        · simp [h0x, hd1, hd2]
        · simp [h0x, hd1, hd2]
      linarith
    · intro hx
      have hd1_nn : (0 : ℝ) ≤ if d ≤ x then 1 else 0 := by split_ifs <;> norm_num
      have hd2_nn : (0 : ℝ) ≤ if -d ≤ x then 1 else 0 := by split_ifs <;> norm_num
      simp only [hx, ↓reduceIte]
      linarith
  rw [hboot, Measure.quantile_def, hset, csInf_Ici]

private lemma integral_abs_sub_le_one_of_var_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hvar : Var[Z; P] = 1) :
    ∫ ω, |Z ω - ∫ ω', Z ω' ∂P| ∂P ≤ 1 := by
  let m : ℝ := ∫ ω', Z ω' ∂P
  have hInt : Integrable (fun ω ↦ |Z ω - m|) P :=
    (hZ.integrable one_le_two |>.sub (integrable_const m)).abs
  have hsub_sq : Integrable (fun ω ↦ (Z ω - m) ^ 2) P :=
    (hZ.sub (memLp_const m)).integrable_sq
  have hSqInt : Integrable (fun ω ↦ (1 + (Z ω - m) ^ 2) / 2) P :=
    ((integrable_const (1 : ℝ)).add hsub_sq).div_const 2
  have hpt : ∀ ω, |Z ω - m| ≤ (1 + (Z ω - m) ^ 2) / 2 := fun ω ↦ by
    have hsq : 0 ≤ (1 - |Z ω - m|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (Z ω - m)]
  calc ∫ ω, |Z ω - m| ∂P
      ≤ ∫ ω, (1 + (Z ω - m) ^ 2) / 2 ∂P := integral_mono hInt hSqInt hpt
    _ = (∫ ω, (1 + (Z ω - m) ^ 2) ∂P) / 2 := integral_div 2 _
    _ = ((∫ _ : Ω, (1 : ℝ) ∂P) + ∫ ω, (Z ω - m) ^ 2 ∂P) / 2 := by
        rw [integral_add (integrable_const (1 : ℝ)) hsub_sq]
    _ = (1 + Var[Z; P]) / 2 := by
        rw [integral_const, probReal_univ, one_smul, ← variance_eq_integral hZ.aemeasurable]
    _ = 1 := by rw [hvar]; norm_num

private lemma integral_norm_finTwo_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → Fin 2 → ℝ} (hV : HasGaussianLaw V P)
    (hvar : ∀ j : Fin 2, Var[fun ω ↦ V ω j; P] = 1) (hm0 : ∫ ω, V ω 0 ∂P = 10)
    (hm1 : ∫ ω, V ω 1 ∂P = 0) :
    ∫ ω, ‖V ω‖ ∂P ≤ 12 := by
  have hV_L2 : ∀ j : Fin 2, MemLp (fun ω ↦ V ω j) 2 P := fun j ↦
    (HasGaussianLaw.eval (X := fun l ω ↦ V ω l) hV j).memLp_two
  have h0_le : ∫ ω, |V ω 0| ∂P ≤ 11 := by
    have htri : ∀ ω, |V ω 0| ≤ |V ω 0 - 10| + 10 := fun ω ↦ by
      calc |V ω 0| = |(V ω 0 - 10) + 10| := by ring_nf
        _ ≤ |V ω 0 - 10| + |10| := abs_add_le _ _
        _ = |V ω 0 - 10| + 10 := by norm_num
    have hint1 : Integrable (fun ω ↦ |V ω 0|) P := (hV_L2 0).integrable one_le_two |>.abs
    have hint_sub : Integrable (fun ω ↦ |V ω 0 - 10|) P :=
      ((hV_L2 0).integrable one_le_two |>.sub (integrable_const 10)).abs
    have h1 : ∫ ω, |V ω 0 - 10| ∂P ≤ 1 := by
      have h := integral_abs_sub_le_one_of_var_one (hV_L2 0) (hvar 0)
      rwa [hm0] at h
    calc ∫ ω, |V ω 0| ∂P
        ≤ ∫ ω, (|V ω 0 - 10| + 10) ∂P :=
          integral_mono hint1 (hint_sub.add (integrable_const 10)) htri
      _ = ∫ ω, |V ω 0 - 10| ∂P + 10 := by
          rw [integral_add hint_sub (integrable_const 10), integral_const, probReal_univ, one_smul]
      _ ≤ 11 := by linarith
  have h1_le : ∫ ω, |V ω 1| ∂P ≤ 1 := by
    have h := integral_abs_sub_le_one_of_var_one (hV_L2 1) (hvar 1)
    rw [hm1] at h; simpa only [sub_zero] using h
  have hpt : ∀ ω, ‖V ω‖ ≤ |V ω 0| + |V ω 1| := fun ω ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j; rw [Real.norm_eq_abs]
    fin_cases j <;> dsimp <;> linarith [abs_nonneg (V ω 0), abs_nonneg (V ω 1)]
  calc ∫ ω, ‖V ω‖ ∂P
      ≤ ∫ ω, (|V ω 0| + |V ω 1|) ∂P :=
        integral_mono (integrable_norm hV)
          (((hV_L2 0).integrable one_le_two |>.abs).add
            ((hV_L2 1).integrable one_le_two |>.abs)) hpt
    _ = ∫ ω, |V ω 0| ∂P + ∫ ω, |V ω 1| ∂P :=
        integral_add ((hV_L2 0).integrable one_le_two |>.abs)
          ((hV_L2 1).integrable one_le_two |>.abs)
    _ ≤ 12 := by linarith

private lemma gaussianReal_ten_sqrt_two_Ioi_zero :
    (4 : ℝ) / 5 < (gaussianReal (10 * Real.sqrt 2) 1).real (Set.Ioi 0) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ one_ne_zero 0]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
  rw [show cdf (gaussianReal 0 1) (10 * Real.sqrt 2) = 1 - gaussianQ (10 * Real.sqrt 2) by
    rw [gaussianQ_eq_one_sub_cdf]; ring]
  have hch := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 10 * Real.sqrt 2) (by positivity)
  have hsq : -(10 * Real.sqrt 2) ^ 2 / 2 = -100 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have h101 : (101 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hexp : Real.exp (-100 : ℝ) ≤ 1 / 101 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h101
  rw [hsq] at hch
  linarith

/-- Counterexample showing that replacing the true-null subset order statistic by the whole-vector
order statistic `descOrderStat (sampleTestStat 2 (U ω)) 1` makes the exceedance bound false:
for `n = 2`, `ι = Fin 2`, `k = 1`, `α = 1 / 2`, `γ = 1 / 100`, `δ = 0`, and i.i.d.
`N((10, 0), I_2)` observations (`trueNulls = {1}`), the quantile-deviation condition holds with
`δ = 0`, yet `P(cHat_{1} ≤ descOrderStat T 1) > α + 2 k γ (1 + E[‖U_0‖]) + δ`. -/
theorem erratum4_counterexample :
    let μ : Fin 2 → ℝ := ![10, 0]
    let P : Measure (Fin 2 → Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ Measure.pi fun j : Fin 2 ↦ gaussianReal (μ j) 1
    let U : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := id
    iIndepFun (fun i ω ↦ U ω i) P ∧
    (∀ i : Fin 2, HasLaw (fun ω ↦ U ω i) (P.map fun ω ↦ U ω 0) P) ∧
    HasGaussianLaw (fun ω ↦ U ω 0) P ∧
    (∀ j : Fin 2, Var[fun ω ↦ U ω 0 j; P] = 1) ∧
    trueNulls (meanNonposNull 2) (P.map U) = {1} ∧
    P.real {ω | (1 / 100 : ℝ) ≤
      (P.map fun ω' ↦ descOrderStat
        (fun j : ({1} : Finset (Fin 2)) ↦ sampleTestStat 2 (U ω') j.1) 1).quantile (1 - 1 / 2) -
        bootstrapCriticalValue 2 (1 / 2) 1 (U ω) {1}} ≤ 0 ∧
    (1 / 2 : ℝ) + 2 * (1 : ℝ) * (1 / 100 : ℝ) * (1 + ∫ ω, ‖U ω 0‖ ∂P) + 0 <
      P.real {ω | bootstrapCriticalValue 2 (1 / 2) 1 (U ω) {1} ≤
        descOrderStat (sampleTestStat 2 (U ω)) 1} := by
  intro μ P U
  obtain ⟨hind, hident, hgauss, hmean, hvar⟩ :=
    hasGaussianLaw_iid_pi_gaussianReal (n := 2) (m := 2) μ
  have hind' : iIndepFun (fun i ω ↦ U ω i) P := hind
  have hident' : ∀ i : Fin 2, HasLaw (fun ω ↦ U ω i) (P.map fun ω ↦ U ω 0) P := hident
  have hgauss' : HasGaussianLaw (fun ω ↦ U ω 0) P := hgauss
  have hvar' : ∀ j : Fin 2, Var[fun ω ↦ U ω 0 j; P] = 1 := hvar
  have hmean0 : ∫ ω, U ω 0 0 ∂P = 10 := hmean 0
  have hmean1 : ∫ ω, U ω 0 1 ∂P = 0 := hmean 1
  have htrue : trueNulls (meanNonposNull 2) (P.map U) = {1} := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Finset.mem_singleton, Fin.reduceEq, iff_false]
      rw [mem_trueNulls_meanNonposNull_iff hident' hgauss', hmean0]
      norm_num
    · simp only [Fin.mk_one, Finset.mem_singleton, iff_true]
      rw [mem_trueNulls_meanNonposNull_iff hident' hgauss', hmean1]
  have hlaw_T1 : P.map (fun ω' ↦ sampleTestStat 2 (U ω') 1) = gaussianReal 0 1 := by
    have h := sampleTestStat_finTwo_map_eq hind' hident' hgauss' hvar' 1 hmean1
    rwa [zero_mul] at h
  have hq :
      (P.map fun ω' ↦ descOrderStat
        (fun j : ({1} : Finset (Fin 2)) ↦ sampleTestStat 2 (U ω') j.1) 1).quantile
          (1 - 1 / 2) = 0 := by
    simp_rw [descOrderStat_singleton]
    rw [hlaw_T1]
    norm_num
    exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero) (by norm_num)
  have hboot : ∀ ω, bootstrapCriticalValue 2 (1 / 2) 1 (U ω) ({1} : Finset (Fin 2)) = 0 :=
    fun ω ↦ bootstrapCriticalValue_finTwo_half_eq_zero 1 (U ω)
  have hdev : P.real {ω | (1 / 100 : ℝ) ≤
      (P.map fun ω' ↦ descOrderStat
        (fun j : ({1} : Finset (Fin 2)) ↦ sampleTestStat 2 (U ω') j.1) 1).quantile (1 - 1 / 2) -
        bootstrapCriticalValue 2 (1 / 2) 1 (U ω) {1}} ≤ 0 := by
    simp_rw [hq, hboot, sub_zero]
    have hempty : {ω : Fin 2 → Fin 2 → ℝ | (1 / 100 : ℝ) ≤ 0} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; norm_num
    rw [hempty, measureReal_empty]
  have hlinf_le : ∫ ω, ‖U ω 0‖ ∂P ≤ 12 :=
    integral_norm_finTwo_le hgauss' hvar' hmean0 hmean1
  have hRHS_lt :
      (1 / 2 : ℝ) + 2 * (1 : ℝ) * (1 / 100 : ℝ) * (1 + ∫ ω, ‖U ω 0‖ ∂P) + 0 < 4 / 5 := by
    linarith
  have hlaw_T0 : P.map (fun ω ↦ sampleTestStat 2 (U ω) 0) = gaussianReal (10 * Real.sqrt 2) 1 :=
    sampleTestStat_finTwo_map_eq hind' hident' hgauss' hvar' 0 hmean0
  have hT0 := (sampleTestStat_hasGaussianLaw hind' hident' hgauss').eval
    (X := fun m ω ↦ sampleTestStat 2 (U ω) m) 0
  have hsub : {ω | 0 < sampleTestStat 2 (U ω) 0} ⊆
      {ω | bootstrapCriticalValue 2 (1 / 2) 1 (U ω) {1} ≤
        descOrderStat (sampleTestStat 2 (U ω)) 1} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hboot ω, descOrderStat_one]
    exact hω.le.trans (Finset.le_sup' (sampleTestStat 2 (U ω)) (Finset.mem_univ 0))
  have hT0_tail : 4 / 5 < P.real {ω | 0 < sampleTestStat 2 (U ω) 0} := by
    have hpre : {ω | 0 < sampleTestStat 2 (U ω) 0} =
        (fun ω ↦ sampleTestStat 2 (U ω) 0) ⁻¹' Set.Ioi 0 := rfl
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hT0.aemeasurable measurableSet_Ioi, hlaw_T0]
    exact gaussianReal_ten_sqrt_two_Ioi_zero
  exact ⟨hind, hident, hgauss, hvar, htrue, hdev,
    hRHS_lt.trans (hT0_tail.trans_le (measureReal_mono hsub))⟩

/-- Repaired formulation for the multiple-testing exceedance and `k-FWER` bounds: restricting
`descOrderStat` to the true-null subset `I = trueNulls (meanNonposNull n) (P.map U)` recovers both
the quantile exceedance bound and finite-sample `k-FWER` control. -/
theorem erratum4_repaired {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P)
    (hvar : ∀ j : ι, Var[fun ω ↦ U ω 0 j; P] = 1)
    {α γ δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {k : ℕ} (hk₁ : 1 ≤ k)
    (hdev : P.real {ω | γ ≤
      (P.map fun ω' ↦ descOrderStat
        (fun j : trueNulls (meanNonposNull n) (P.map U) ↦ sampleTestStat n (U ω') j.1) k).quantile
          (1 - α) -
        bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U))} ≤ δ) :
    (k ≤ #(trueNulls (meanNonposNull n) (P.map U)) →
      P.real {ω | bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) ≤
          descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
            sampleTestStat n (U ω) j.1) k} ≤
        α + 2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) + δ) ∧
      kFWER (meanNonposNull n) (P.map U) k (rejectionSet n α k) ≤
        α + 2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) + δ :=
  ⟨fun hkI ↦ prob_descOrderStat_ge_bootstrapCriticalValue_le hind hident hgauss hvar hα₀ hα₁ hγ hδ
      hk₁ hkI hdev,
    kFWER_rejectionSet_bound hind hident hgauss hvar hα₀ hα₁ hγ hδ hk₁ hdev⟩

end Erratum4
end Papers.arxiv_2107_10766
