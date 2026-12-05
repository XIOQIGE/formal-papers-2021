module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Cutoff for non-negatively
   curved Markov chains", arXiv:2102.05597, https://arxiv.org/abs/2102.05597. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.OllivierRicci
public import PaperLib.Probability.MarkovChain.RandomAbelianCayley
public import PaperLib.Probability.MarkovProcess.LocalPoincare
public import Papers.arxiv_2102_05597.Setup
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Discrete Curvature, Local Concentration, and Abelian Cayley Walks

Formalization of Section 1.2 (Ollivier–Ricci curvature, Bakry–Émery curvature, non-negatively
curved Markov chains, and their semigroup characterizations), the local concentration
inequality, positive-curvature refinement, the
varentropy–Lipschitz bound, and non-negative Ollivier–Ricci curvature of
symmetric random walks on finite abelian Cayley graphs from Justin Salez, *Cutoff for
non-negatively curved Markov chains* (`arXiv:2102.05597v2`).

## Main declarations

* **Ollivier–Ricci curvature & Wasserstein duality**: `graphMetricRowMeasure`,
  `wassersteinDist`, `abs_sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist`,
  `exists_lipNorm_le_one_sum_mul_sub_eq_wassersteinDist`,
  `wassersteinDist_eq_sSup_lipNorm_le_one`, `HasOllivierRicciLowerBound`,
  `hasOllivierRicciLowerBound_iff_lipNorm_contraction`,
  `hasOllivierRicciLowerBound_of_one_step`.
* **Bakry–Émery curvature**: `HasBakryEmeryLowerBound`,
  `hasBakryEmeryLowerBound_iff_subcomm`.
* **Unified curvature & local concentration**: `HasCurvatureLowerBound`,
  `HasNonnegCurvature`, `localConcFactor`, `local_concentration_of_curvature`,
  `local_concentration_of_nonneg_curvature`, `local_concentration_of_pos_curvature`,
  `maxRelVarentropy_le_two_mul_mul_lipNorm_sq`,
  `maxRelVarentropy_le_two_mul_sup_lipNorm_sq`,
  `maxRelVarentropy_le_inv_kappa_mul_lipNorm_sq`.
* **Abelian Cayley random walks**: `hasOllivierRicciLowerBound_zero_cayleyWalkMatrix`,
  `hasNonnegCurvature_cayleyWalkMatrix`.

## Source correspondence

Compiled source: `draft.tex` (`arXiv:2102.05597v2`), Section 1.2
and Section 2.3 (`\label{lm:concentration}`, and `\label{key:k}`):
* Section 1.2 (Ollivier–Ricci curvature): `graphMetricRowMeasure`,
  `wassersteinDist`, `HasOllivierRicciLowerBound`,
  `hasOllivierRicciLowerBound_iff_lipNorm_contraction`,
  `hasOllivierRicciLowerBound_of_one_step`.
* Section 1.2 (Bakry–Émery curvature): `HasBakryEmeryLowerBound`,
  `hasBakryEmeryLowerBound_iff_subcomm`.
* Section 1.2 (Non-negatively curved chains & abelian group walks):
  `HasCurvatureLowerBound`, `HasNonnegCurvature`,
  `hasOllivierRicciLowerBound_zero_cayleyWalkMatrix`,
  `hasNonnegCurvature_cayleyWalkMatrix`.
* Section 2.3:
  `localConcFactor`, `local_concentration_of_curvature`,
  `local_concentration_of_nonneg_curvature`, `local_concentration_of_pos_curvature`,
  `maxRelVarentropy_le_two_mul_mul_lipNorm_sq`,
  `maxRelVarentropy_le_two_mul_sup_lipNorm_sq`,
  `maxRelVarentropy_le_inv_kappa_mul_lipNorm_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05597

open Matrix
open scoped BigOperators Matrix NNReal ENNReal Topology ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory



/-! ### 1. Support-graph Wasserstein distance and Kantorovich–Rubinstein duality -/

section WassersteinAndOllivierRicci

variable {X : Type*}

/-- Measure on `SimpleGraph.WithGraphMetric (P.supportGraph hSymm)` assigning mass
`ENNReal.ofReal (μ y)` to `toGraphMetric _ y` for each `y : X`. -/
noncomputable def graphMetricRowMeasure (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P))
    (μ : X → ℝ) : Measure (SimpleGraph.WithGraphMetric ((supportGraph P) hSymm)) :=
  Measure.sum fun y : X ↦
    ENNReal.ofReal (μ y) • Measure.dirac (SimpleGraph.toGraphMetric ((supportGraph P) hSymm) y)

/-- Definitional unfolding of `graphMetricRowMeasure`. -/
lemma graphMetricRowMeasure_def (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (μ : X → ℝ) :
    (graphMetricRowMeasure P) hSymm μ =
      Measure.sum fun y : X ↦
        ENNReal.ofReal (μ y) •
          Measure.dirac (SimpleGraph.toGraphMetric ((supportGraph P) hSymm) y) := rfl

/-- Evaluation of `graphMetricRowMeasure` on a singleton `{toGraphMetric _ x}`. -/
@[simp, grind =]
lemma graphMetricRowMeasure_singleton (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P))
    (μ : X → ℝ) (x : X) :
    (graphMetricRowMeasure P) hSymm μ
      {SimpleGraph.toGraphMetric ((supportGraph P) hSymm) x} = ENNReal.ofReal (μ x) := by
  classical
  rw [graphMetricRowMeasure_def, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single x]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · intro y hyx
    have hne : SimpleGraph.toGraphMetric ((supportGraph P) hSymm) y ≠
        SimpleGraph.toGraphMetric ((supportGraph P) hSymm) x := fun h ↦
      hyx ((SimpleGraph.toGraphMetric ((supportGraph P) hSymm)).injective h)
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]

/-- $L^1$-Wasserstein distance between two distributions on the support graph of $P$. -/
noncomputable def wassersteinDist (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P))
    (μ ν : X → ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 1
    ((graphMetricRowMeasure P) hSymm μ) ((graphMetricRowMeasure P) hSymm ν)).toReal

/-- Definitional unfolding of `wassersteinDist`. -/
lemma wassersteinDist_def (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (μ ν : X → ℝ) :
    (wassersteinDist P) hSymm μ ν =
      (TauCeti.wassersteinEDist 1
        ((graphMetricRowMeasure P) hSymm μ) ((graphMetricRowMeasure P) hSymm ν)).toReal := rfl

/-- Nonnegativity of `wassersteinDist`. -/
lemma wassersteinDist_nonneg (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (μ ν : X → ℝ) :
    0 ≤ (wassersteinDist P) hSymm μ ν := ENNReal.toReal_nonneg

variable [Fintype X]

private lemma graphMetricRowMeasure_eq_finiteProbMeasure (P : Matrix X X ℝ)
    (hSymm : (HasSymmSupport P)) (μ : X → ℝ) :
    (graphMetricRowMeasure P) hSymm μ =
      MeasureTheory.finiteProbMeasure (SimpleGraph.toGraphMetric ((supportGraph P) hSymm)) μ := by
  rw [graphMetricRowMeasure_def, MeasureTheory.finiteProbMeasure_def, Measure.sum_fintype]

/-- For a probability distribution `μ`, `P.graphMetricRowMeasure hSymm μ` is a probability
measure. -/
theorem isProbabilityMeasure_graphMetricRowMeasure (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P))
    {μ : X → ℝ} (hμ : IsProbDist μ) :
    IsProbabilityMeasure ((graphMetricRowMeasure P) hSymm μ) := by
  rw [graphMetricRowMeasure_eq_finiteProbMeasure]
  exact MeasureTheory.isProbabilityMeasure_finiteProbMeasure
    (SimpleGraph.toGraphMetric ((supportGraph P) hSymm)) ⟨hμ.nonneg, hμ.sum_eq_one⟩

omit [Fintype X] in
/-- Every real function is integrable against `P.graphMetricRowMeasure hSymm μ`. -/
lemma integrable_graphMetricRowMeasure [Finite X] (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P))
    (μ : X → ℝ) (f : SimpleGraph.WithGraphMetric ((supportGraph P) hSymm) → ℝ) :
    Integrable f ((graphMetricRowMeasure P) hSymm μ) := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [graphMetricRowMeasure_eq_finiteProbMeasure]
  exact MeasureTheory.integrable_finiteProbMeasure
    (SimpleGraph.toGraphMetric ((supportGraph P) hSymm)) μ f

/-- Bochner integral against `P.graphMetricRowMeasure hSymm μ` for nonnegative `μ`. -/
lemma integral_graphMetricRowMeasure (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (f : SimpleGraph.WithGraphMetric ((supportGraph P) hSymm) → ℝ) :
    ∫ z, f z ∂((graphMetricRowMeasure P) hSymm μ) =
      ∑ x : X, μ x * f (SimpleGraph.toGraphMetric ((supportGraph P) hSymm) x) := by
  rw [graphMetricRowMeasure_eq_finiteProbMeasure,
    MeasureTheory.integral_finiteProbMeasure
      (SimpleGraph.toGraphMetric ((supportGraph P) hSymm)) hμ f]
  exact Finset.sum_congr rfl fun x _ ↦ smul_eq_mul _ _

private lemma sum_ofReal_mul_edist_eq_ofReal_cost {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hIrr : P.IsIrreducible) {W : X → X → ℝ} (hW : ∀ x y, 0 ≤ W x y) :
    (∑ x : X, ∑ y : X, ENNReal.ofReal (W x y) *
      EDist.edist (SimpleGraph.toGraphMetric ((supportGraph P) hSymm) x)
        (SimpleGraph.toGraphMetric ((supportGraph P) hSymm) y)) =
      ENNReal.ofReal (∑ x : X, ∑ y : X, ((supportDist P) hSymm x y : ℝ) * W x y) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hW x y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (Nat.cast_nonneg _) (hW x y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have : Nonempty X := ⟨x⟩
  have hreach : ((supportGraph P) hSymm).Reachable x y :=
    (supportGraph_connected_of_isIrreducible hSymm hIrr) x y
  rw [SimpleGraph.edist_withGraphMetric, SimpleGraph.ofGraphMetric_toGraphMetric,
    SimpleGraph.ofGraphMetric_toGraphMetric, ← hreach.coe_dist_eq_edist, ENat.toENNReal_coe,
    supportDist_def, mul_comm (((supportGraph P) hSymm).dist x y : ℝ), ENNReal.ofReal_mul (hW x y),
    ENNReal.ofReal_natCast]

/-- On an irreducible support graph, `W₁(μ, ν)` is finite for any probability distributions `μ`,
`ν`. -/
theorem wassersteinEDist_graphMetricRowMeasure_ne_top {P : Matrix X X ℝ}
    (hSymm : (HasSymmSupport P)) (hIrr : P.IsIrreducible) {μ ν : X → ℝ} (hμ : IsProbDist μ)
    (hν : IsProbDist ν) :
    TauCeti.wassersteinEDist 1
      ((graphMetricRowMeasure P) hSymm μ) ((graphMetricRowMeasure P) hSymm ν) ≠ ⊤ := by
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (SimpleGraph.toGraphMetric ((supportGraph P) hSymm))
    (SimpleGraph.toGraphMetric ((supportGraph P) hSymm))
    (MeasureTheory.isDiscreteCoupling_mul ⟨hμ.nonneg, hμ.sum_eq_one⟩ ⟨hν.nonneg, hν.sum_eq_one⟩)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  rw [← graphMetricRowMeasure_eq_finiteProbMeasure P hSymm μ,
    ← graphMetricRowMeasure_eq_finiteProbMeasure P hSymm ν,
    sum_ofReal_mul_edist_eq_ofReal_cost hSymm hIrr
      (fun x y ↦ mul_nonneg (hμ.nonneg x) (hν.nonneg y))] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Weak Kantorovich–Rubinstein inequality on the support graph: for probability distributions `μ`,
`ν` on an irreducible chain and any observable `f : X → ℝ`,
`∑ x, μ x * f x - ∑ x, ν x * f x ≤ ‖f‖_lip * W₁(μ, ν)`. -/
theorem sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist {P : Matrix X X ℝ}
    (hSymm : (HasSymmSupport P)) (hIrr : P.IsIrreducible) {μ ν : X → ℝ} (hμ : IsProbDist μ)
    (hν : IsProbDist ν) (f : X → ℝ) :
    (∑ x : X, μ x * f x) - (∑ x : X, ν x * f x) ≤
      (lipNorm P) hSymm f * (wassersteinDist P) hSymm μ ν := by
  set L : ℝ := (lipNorm P) hSymm f with hL_def
  rcases (lipNorm_nonneg P hSymm f).eq_or_lt with hL0 | hLpos
  · have hL0' : L = 0 := hL0.symm
    have hconst : ∀ x y : X, f x = f y := fun x y ↦ by
      have : Nonempty X := ⟨x⟩
      have hle := abs_sub_le_lipNorm_mul_supportDist f
        ((supportGraph_connected_of_isIrreducible hSymm hIrr) x y)
      rw [← hL0, zero_mul] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    obtain ⟨x₀⟩ := hμ.nonempty
    have hμf : ∑ x : X, μ x * f x = f x₀ := by
      simp_rw [hconst _ x₀, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]
    have hνf : ∑ x : X, ν x * f x = f x₀ := by
      simp_rw [hconst _ x₀, ← Finset.sum_mul, hν.sum_eq_one, one_mul]
    rw [hμf, hνf, sub_self, hL0', zero_mul]
  · have hLpos' : 0 < L := hLpos
    let g : SimpleGraph.WithGraphMetric ((supportGraph P) hSymm) → ℝ :=
      fun z ↦ L⁻¹ * f (SimpleGraph.ofGraphMetric ((supportGraph P) hSymm) z)
    have hlip : LipschitzWith 1 g := (SimpleGraph.lipschitzWith_one_withGraphMetric_iff _).mpr
      fun x y hadj ↦ by
        simp only [g, SimpleGraph.ofGraphMetric_toGraphMetric, ← mul_sub, abs_mul]
        rw [abs_of_pos (inv_pos.mpr hLpos'), inv_mul_le_iff₀ hLpos', mul_one, hL_def]
        exact abs_sub_le_lipNorm_of_adj f hadj
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
      (integrable_graphMetricRowMeasure P hSymm μ g)
      (integrable_graphMetricRowMeasure P hSymm ν g)
    have hreal := (ENNReal.ofReal_le_iff_le_toReal
      (wassersteinEDist_graphMetricRowMeasure_ne_top hSymm hIrr hμ hν)).mp hkr
    rw [integral_graphMetricRowMeasure P hSymm hμ.nonneg g,
      integral_graphMetricRowMeasure P hSymm hν.nonneg g] at hreal
    have hfac : (∑ x : X, μ x * g (SimpleGraph.toGraphMetric ((supportGraph P) hSymm) x)) -
        (∑ x : X, ν x * g (SimpleGraph.toGraphMetric ((supportGraph P) hSymm) x)) =
        L⁻¹ * ((∑ x : X, μ x * f x) - (∑ x : X, ν x * f x)) := by
      simp only [g, SimpleGraph.ofGraphMetric_toGraphMetric]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hfac, ← wassersteinDist_def, inv_mul_le_iff₀ hLpos'] at hreal
    exact hreal

/-- Two-sided weak Kantorovich–Rubinstein inequality:
`|∑ x, μ x * f x - ∑ x, ν x * f x| ≤ ‖f‖_lip * W₁(μ, ν)`. -/
theorem abs_sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist {P : Matrix X X ℝ}
    (hSymm : (HasSymmSupport P)) (hIrr : P.IsIrreducible) {μ ν : X → ℝ} (hμ : IsProbDist μ)
    (hν : IsProbDist ν) (f : X → ℝ) :
    |(∑ x : X, μ x * f x) - (∑ x : X, ν x * f x)| ≤
      (lipNorm P) hSymm f * (wassersteinDist P) hSymm μ ν := by
  refine abs_le.mpr ⟨?_, sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist hSymm hIrr hμ hν f⟩
  have hneg := sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist hSymm hIrr hμ hν (-f)
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, lipNorm_neg] at hneg
  linarith

/-- **Kantorovich–Rubinstein dual attainment on finite irreducible support graphs**: there exists a
$1$-Lipschitz function $f : X \to \mathbb{R}$ attaining $W_1(\mu, \nu)$. -/
theorem exists_lipNorm_le_one_sum_mul_sub_eq_wassersteinDist {P : Matrix X X ℝ}
    (hSymm : (HasSymmSupport P)) (hIrr : P.IsIrreducible) {μ ν : X → ℝ} (hμ : IsProbDist μ)
    (hν : IsProbDist ν) :
    ∃ f : X → ℝ, (lipNorm P) hSymm f ≤ 1 ∧
      (∑ x : X, μ x * f x) - (∑ x : X, ν x * f x) = (wassersteinDist P) hSymm μ ν := by
  classical
  have : Nonempty X := hμ.nonempty
  obtain ⟨u₀⟩ := ‹Nonempty X›
  have hconn := supportGraph_connected_of_isIrreducible hSymm hIrr
  let c : X × X → ℝ := fun p ↦ ((supportDist P) hSymm p.1 p.2 : ℝ)
  have hμpmf (x : X) : (hμ.toPMF x).toReal = μ x := by
    rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ.nonneg x)]
  have hνpmf (y : X) : (hν.toPMF y).toReal = ν y := by
    rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hν.nonneg y)]
  obtain ⟨A, φ, ψ, hAmin, hfeas, hdualeq⟩ :=
    TauCeti.exists_cost_eq_finiteDualValue c hμ.toPMF hν.toPMF
  obtain ⟨Wopt, hWopt, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (SimpleGraph.toGraphMetric ((supportGraph P) hSymm))
    (SimpleGraph.toGraphMetric ((supportGraph P) hSymm))
    ⟨hμ.nonneg, hμ.sum_eq_one⟩ ⟨hν.nonneg, hν.sum_eq_one⟩
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
  rw [← graphMetricRowMeasure_eq_finiteProbMeasure P hSymm μ,
    ← graphMetricRowMeasure_eq_finiteProbMeasure P hSymm ν] at hWeq
  let Aopt : TauCeti.TransportMatrix hμ.toPMF hν.toPMF :=
    TauCeti.TransportMatrix.ofRealFun (f := fun p ↦ Wopt p.1 p.2)
      ⟨fun p ↦ hWopt.nonneg p.1 p.2,
       fun x ↦ by rw [hμpmf x]; exact hWopt.sum_snd x,
       fun y ↦ by rw [hνpmf y]; exact hWopt.sum_fst y⟩
  have hAopt_cost : Aopt.cost c = (wassersteinDist P) hSymm μ ν := by
    rw [wassersteinDist_def, hWeq, sum_ofReal_mul_edist_eq_ofReal_cost hSymm hIrr hWopt.nonneg,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hWopt.nonneg x y)),
      TauCeti.TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type]
  have hW_le_A : (wassersteinDist P) hSymm μ ν ≤ A.cost c := by
    have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      (p := 1) one_ne_zero ENNReal.one_ne_top
      (SimpleGraph.toGraphMetric ((supportGraph P) hSymm))
      (SimpleGraph.toGraphMetric ((supportGraph P) hSymm))
      (w := μ) (v := ν) (W := fun x y ↦ A.toRealFun (x, y))
      ⟨fun x y ↦ A.toRealFun_nonneg (x, y),
       fun x ↦ by rw [← hμpmf x]; exact A.sum_toRealFun_row x,
       fun y ↦ by rw [← hνpmf y]; exact A.sum_toRealFun_col y⟩
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
    rw [← graphMetricRowMeasure_eq_finiteProbMeasure P hSymm μ,
      ← graphMetricRowMeasure_eq_finiteProbMeasure P hSymm ν,
      sum_ofReal_mul_edist_eq_ofReal_cost hSymm hIrr (fun x y ↦ A.toRealFun_nonneg (x, y))] at hle
    have hnn : 0 ≤ ∑ x : X, ∑ y : X, ((supportDist P) hSymm x y : ℝ) * A.toRealFun (x, y) :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (Nat.cast_nonneg _) (A.toRealFun_nonneg (x, y))
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal hnn, ← wassersteinDist_def] at hreal
    exact hreal.trans_eq (by rw [A.cost_def, Fintype.sum_prod_type])
  have hcost_eq : A.cost c = (wassersteinDist P) hSymm μ ν :=
    le_antisymm (hAopt_cost ▸ hAmin Aopt) hW_le_A
  let f : X → ℝ :=
    ((supportGraph P) hSymm).graphInfPotential Finset.univ_nonempty u₀ (fun y : Finset.univ ↦ ψ y.1)
  have hlip_adj : ∀ x y : X, ((supportGraph P) hSymm).Adj x y → |f x - f y| ≤ 1 :=
    ((supportGraph P) hSymm).lipschitz_graphInfPotential Finset.univ_nonempty u₀ _
  have hlip : (lipNorm P) hSymm f ≤ 1 := (lipNorm_le_iff P hSymm f zero_le_one).mpr hlip_adj
  refine ⟨f, hlip, le_antisymm ?_ ?_⟩
  · exact (sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist hSymm hIrr hμ hν f).trans <|
      (mul_le_mul_of_nonneg_right hlip (wassersteinDist_nonneg P hSymm μ ν)).trans_eq (one_mul _)
  · rw [← hcost_eq, hdualeq, TauCeti.finiteDualValue_def]
    have hφ_le : ∀ x : X, φ x ≤ f x := fun x ↦ by
      dsimp only [f]
      rw [((supportGraph P) hSymm).graphInfPotential_of_reachable Finset.univ_nonempty u₀ _
        (hconn u₀ x)]
      exact Finset.le_inf' _ _ fun y _ ↦ by
        have hxy := hfeas x y.1
        dsimp only [c, supportDist_def] at hxy
        linarith
    have hψ_le : ∀ y : X, ψ y ≤ -f y := fun y ↦ by
      dsimp only [f]
      rw [((supportGraph P) hSymm).graphInfPotential_of_reachable Finset.univ_nonempty u₀ _
        (hconn u₀ y)]
      have hle := Finset.inf'_le (fun z : (Finset.univ : Finset X) ↦
          (((supportGraph P) hSymm).dist y z.1 : ℝ) - ψ z.1)
        (Finset.mem_univ ⟨y, Finset.mem_univ y⟩)
      simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_sub] at hle; linarith
    have h1 : (∑ x : X, (hμ.toPMF x).toReal * φ x) ≤ ∑ x : X, μ x * f x :=
      Finset.sum_le_sum fun x _ ↦ by
        rw [hμpmf]; exact mul_le_mul_of_nonneg_left (hφ_le x) (hμ.nonneg x)
    have h2 : (∑ y : X, (hν.toPMF y).toReal * ψ y) ≤ -(∑ y : X, ν y * f y) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun y _ ↦ by
        rw [hνpmf, ← mul_neg]; exact mul_le_mul_of_nonneg_left (hψ_le y) (hν.nonneg y)
    linarith

/-- **Kantorovich–Rubinstein duality in supremum form**: on an irreducible finite chain,
`W₁(μ, ν) = sup {∑ μ f - ∑ ν f : ‖f‖_lip ≤ 1}`. -/
theorem wassersteinDist_eq_sSup_lipNorm_le_one {P : Matrix X X ℝ} (hSymm : (HasSymmSupport P))
    (hIrr : P.IsIrreducible) {μ ν : X → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    (wassersteinDist P) hSymm μ ν =
      sSup {r : ℝ | ∃ f : X → ℝ, (lipNorm P) hSymm f ≤ 1 ∧
        r = (∑ x : X, μ x * f x) - (∑ x : X, ν x * f x)} := by
  obtain ⟨f, hlip, hf⟩ := exists_lipNorm_le_one_sum_mul_sub_eq_wassersteinDist hSymm hIrr hμ hν
  symm
  refine IsGreatest.csSup_eq ⟨⟨f, hlip, hf.symm⟩, ?_⟩
  rintro r ⟨g, hglip, rfl⟩
  exact (sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist hSymm hIrr hμ hν g).trans <|
    (mul_le_mul_of_nonneg_right hglip (wassersteinDist_nonneg P hSymm μ ν)).trans_eq (one_mul _)

/-! ### 2. Ollivier–Ricci curvature and Lipschitz contraction -/

/-- **Ollivier–Ricci curvature lower bound** $\kappa$: for all $t \ge 0$ and $x, y \in X$,
$W_1(P_t(x, \cdot), P_t(y, \cdot)) \le e^{-\kappa t}\,\mathrm{dist}(x, y)$. -/
def HasOllivierRicciLowerBound [DecidableEq X] (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P))
    (κ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x y : X,
    (wassersteinDist P) hSymm ((heatKernel P) t x) ((heatKernel P) t y) ≤
      Real.exp (-κ * t) * ((supportDist P) hSymm x y : ℝ)

/-- Definitional unfolding of `HasOllivierRicciLowerBound`. -/
lemma hasOllivierRicciLowerBound_def [DecidableEq X] (P : Matrix X X ℝ)
    (hSymm : (HasSymmSupport P)) (κ : ℝ) :
    (HasOllivierRicciLowerBound P) hSymm κ =
      (∀ t : ℝ, 0 ≤ t → ∀ x y : X,
        (wassersteinDist P) hSymm ((heatKernel P) t x) ((heatKernel P) t y) ≤
          Real.exp (-κ * t) * ((supportDist P) hSymm x y : ℝ)) := rfl

/-- Characterization of `HasOllivierRicciLowerBound`. -/
@[simp, grind =]
lemma hasOllivierRicciLowerBound_iff [DecidableEq X] (P : Matrix X X ℝ)
    (hSymm : (HasSymmSupport P)) (κ : ℝ) :
    (HasOllivierRicciLowerBound P) hSymm κ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x y : X,
        (wassersteinDist P) hSymm ((heatKernel P) t x) ((heatKernel P) t y) ≤
          Real.exp (-κ * t) * ((supportDist P) hSymm x y : ℝ) := Iff.rfl

/-- **Semigroup Lipschitz-contraction characterization** (`eq:contract`): Ollivier–Ricci curvature
$\ge \kappa$ is equivalent to $\|P_t f\|_{\mathrm{lip}} \le e^{-\kappa t}\|f\|_{\mathrm{lip}}$
for all $t \ge 0$ and all observables $f : X \to \mathbb{R}$. -/
theorem hasOllivierRicciLowerBound_iff_lipNorm_contraction [DecidableEq X] {P : Matrix X X ℝ}
    (hSymm : (HasSymmSupport P)) (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (κ : ℝ) :
    (HasOllivierRicciLowerBound P) hSymm κ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ f : X → ℝ,
        (lipNorm P) hSymm ((heatKernel P) t *ᵥ f) ≤ Real.exp (-κ * t) * (lipNorm P) hSymm f := by
  constructor
  · intro hOR t ht f
    rw [lipNorm_le_iff P hSymm _ (mul_nonneg (Real.exp_nonneg _) (lipNorm_nonneg P hSymm f))]
    intro x y hadj
    have hmul : |((heatKernel P) t *ᵥ f) x - ((heatKernel P) t *ᵥ f) y| ≤
        (lipNorm P) hSymm f * (wassersteinDist P) hSymm ((heatKernel P) t x)
            ((heatKernel P) t y) := by
      simpa only [mulVec, dotProduct] using
        abs_sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist hSymm hIrr
          (isProbDist_heatKernel_row hP ht x) (isProbDist_heatKernel_row hP ht y) f
    have hdist1 : ((supportDist P) hSymm x y : ℝ) = 1 := by
      rw [(supportDist_eq_one_iff_adj P hSymm).mpr hadj, Nat.cast_one]
    have hW := hOR t ht x y
    rw [hdist1, mul_one] at hW
    calc |((heatKernel P) t *ᵥ f) x - ((heatKernel P) t *ᵥ f) y|
        ≤ (lipNorm P) hSymm f * (wassersteinDist P) hSymm ((heatKernel P) t x)
            ((heatKernel P) t y) := hmul
      _ ≤ (lipNorm P) hSymm f * Real.exp (-κ * t) :=
          mul_le_mul_of_nonneg_left hW (lipNorm_nonneg P hSymm f)
      _ = Real.exp (-κ * t) * (lipNorm P) hSymm f := mul_comm _ _
  · intro hlip t ht x y
    obtain ⟨f, hf_lip, hf_eq⟩ := exists_lipNorm_le_one_sum_mul_sub_eq_wassersteinDist hSymm hIrr
      (isProbDist_heatKernel_row hP ht x) (isProbDist_heatKernel_row hP ht y)
    have : Nonempty X := ⟨x⟩
    have hreach : ((supportGraph P) hSymm).Reachable x y :=
      (supportGraph_connected_of_isIrreducible hSymm hIrr) x y
    calc (wassersteinDist P) hSymm ((heatKernel P) t x) ((heatKernel P) t y)
        = ((heatKernel P) t *ᵥ f) x - ((heatKernel P) t *ᵥ f) y := hf_eq.symm
      _ ≤ |((heatKernel P) t *ᵥ f) x - ((heatKernel P) t *ᵥ f) y| := le_abs_self _
      _ ≤ (lipNorm P) hSymm ((heatKernel P) t *ᵥ f) * ((supportDist P) hSymm x y : ℝ) :=
          abs_sub_le_lipNorm_mul_supportDist ((heatKernel P) t *ᵥ f) hreach
      _ ≤ (Real.exp (-κ * t) * (lipNorm P) hSymm f) * ((supportDist P) hSymm x y : ℝ) :=
          mul_le_mul_of_nonneg_right (hlip t ht f) (Nat.cast_nonneg _)
      _ ≤ (Real.exp (-κ * t) * 1) * ((supportDist P) hSymm x y : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hf_lip (Real.exp_nonneg _)) (Nat.cast_nonneg _)
      _ = Real.exp (-κ * t) * ((supportDist P) hSymm x y : ℝ) := by ring

/-- **One-step sufficiency for Ollivier–Ricci curvature**: if
$W_1(P(x, \cdot), P(y, \cdot)) \le 1 - \kappa$ for every edge $x \sim y$ of the support graph,
then $P$ has Ollivier–Ricci curvature at least $\kappa$. -/
theorem hasOllivierRicciLowerBound_of_one_step [DecidableEq X] {P : Matrix X X ℝ}
    (hSymm : (HasSymmSupport P)) (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {κ : ℝ}
    (hstep : ∀ x y : X, ((supportGraph P) hSymm).Adj x y →
      (wassersteinDist P) hSymm (P x) (P y) ≤ 1 - κ) :
    (HasOllivierRicciLowerBound P) hSymm κ := by
  rw [hasOllivierRicciLowerBound_iff_lipNorm_contraction hSymm hP hIrr κ]
  intro t ht f
  set c : ℝ := max 0 (1 - κ)
  have hc_nn : 0 ≤ c := le_max_left 0 (1 - κ)
  have h1step : ∀ g : X → ℝ, (lipNorm P) hSymm (P *ᵥ g) ≤ c * (lipNorm P) hSymm g := fun g ↦ by
    rw [lipNorm_le_iff P hSymm _ (mul_nonneg hc_nn (lipNorm_nonneg P hSymm g))]
    intro x y hadj
    have hmul : |(P *ᵥ g) x - (P *ᵥ g) y| ≤
        (lipNorm P) hSymm g * (wassersteinDist P) hSymm (P x) (P y) := by
      simpa only [mulVec, dotProduct] using
        abs_sum_mul_sub_sum_mul_le_lipNorm_mul_wassersteinDist hSymm hIrr
          ⟨hP.nonneg x, hP.row_sum x⟩ ⟨hP.nonneg y, hP.row_sum y⟩ g
    calc |(P *ᵥ g) x - (P *ᵥ g) y|
        ≤ (lipNorm P) hSymm g * (wassersteinDist P) hSymm (P x) (P y) := hmul
      _ ≤ (lipNorm P) hSymm g * c :=
          mul_le_mul_of_nonneg_left ((hstep x y hadj).trans (le_max_right 0 (1 - κ)))
            (lipNorm_nonneg P hSymm g)
      _ = c * (lipNorm P) hSymm g := mul_comm _ _
  have hpow : ∀ k : ℕ, (lipNorm P) hSymm ((P ^ k) *ᵥ f) ≤ c ^ k * (lipNorm P) hSymm f := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      calc (lipNorm P) hSymm (P *ᵥ ((P ^ k) *ᵥ f))
          ≤ c * (lipNorm P) hSymm ((P ^ k) *ᵥ f) := h1step _
        _ ≤ c * (c ^ k * (lipNorm P) hSymm f) := mul_le_mul_of_nonneg_left ih hc_nn
        _ = c ^ (k + 1) * (lipNorm P) hSymm f := by rw [pow_succ']; ring
  rw [lipNorm_le_iff P hSymm _ (mul_nonneg (Real.exp_nonneg _) (lipNorm_nonneg P hSymm f))]
  intro x y hadj
  have h1κ_nn : 0 ≤ 1 - κ := (wassersteinDist_nonneg P hSymm (P x) (P y)).trans (hstep x y hadj)
  have hc_eq : c = 1 - κ := max_eq_right h1κ_nn
  let w : ℕ → ℝ := fun k ↦ Real.exp (-t) * (t ^ k / (k.factorial : ℝ))
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦
    mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg ht k) (Nat.cast_nonneg _))
  have hdiff_sum : HasSum (fun k : ℕ ↦ w k * (((P ^ k) *ᵥ f) x - ((P ^ k) *ᵥ f) y))
      (((heatKernel P) t *ᵥ f) x - ((heatKernel P) t *ᵥ f) y) := by
    have hrow : ∀ u : X, HasSum (fun k : ℕ ↦ w k * ((P ^ k) *ᵥ f) u)
        (((heatKernel P) t *ᵥ f) u) := fun u ↦ by
      simp only [mulVec, dotProduct]
      have hfin : ∀ s : Finset X,
          HasSum (fun k : ℕ ↦ ∑ z ∈ s, (w k * (P ^ k) u z) * f z)
            (∑ z ∈ s, (heatKernel P) t u z * f z) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [hasSum_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have h1 := ((hasSum_heatKernel_poisson P t u a).mul_right (f a)).add ih
          refine h1.congr_fun fun k ↦ ?_
          rw [Finset.sum_insert ha]
      refine (hfin Finset.univ).congr_fun fun k ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
    exact ((hrow x).sub (hrow y)).congr_fun fun k ↦ by ring
  have hbound_sum : HasSum (fun k : ℕ ↦ w k * (c ^ k * (lipNorm P) hSymm f))
      (Real.exp (-κ * t) * (lipNorm P) hSymm f) := by
    have hexp_ct : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ : ℝ) • (c * t) ^ k)
        (Real.exp (c * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c * t)
    have hmul := (hexp_ct.mul_left (Real.exp (-t))).mul_right ((lipNorm P) hSymm f)
    have htarget : Real.exp (-t) * Real.exp (c * t) * (lipNorm P) hSymm f =
        Real.exp (-κ * t) * (lipNorm P) hSymm f := by
      rw [← Real.exp_add, hc_eq]; congr 2; ring
    rw [htarget] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    dsimp only [w]; rw [smul_eq_mul, mul_pow, div_eq_mul_inv]; ring
  have hterm_le : ∀ k : ℕ, |w k * (((P ^ k) *ᵥ f) x - ((P ^ k) *ᵥ f) y)| ≤
      w k * (c ^ k * (lipNorm P) hSymm f) := fun k ↦ by
    rw [abs_mul, abs_of_nonneg (hw_nn k)]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub_le_lipNorm_of_adj ((P ^ k) *ᵥ f) hadj).trans (hpow k)) (hw_nn k)
  have habs_sum : Summable (fun k : ℕ ↦ |w k * (((P ^ k) *ᵥ f) x - ((P ^ k) *ᵥ f) y)|) :=
    hbound_sum.summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le
  have hle_tsum : |((heatKernel P) t *ᵥ f) x - ((heatKernel P) t *ᵥ f) y| ≤
      ∑' k : ℕ, |w k * (((P ^ k) *ᵥ f) x - ((P ^ k) *ᵥ f) y)| := by
    rw [← hdiff_sum.tsum_eq]
    exact Real.norm_eq_abs _ ▸
      norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using habs_sum)
  exact hle_tsum.trans <|
    (Summable.tsum_le_tsum hterm_le habs_sum hbound_sum.summable).trans_eq hbound_sum.tsum_eq

end WassersteinAndOllivierRicci

/-! ### 3. Bakry–Émery curvature and semigroup sub-commutativity -/

section BakryEmery

variable {X : Type*} [Fintype X]

/-- **Bakry–Émery curvature lower bound** $\mathrm{CD}(\kappa, \infty)$: for all observables
$f : X \to \mathbb{R}$ and states $x \in X$,
$\Gamma(f, \mathcal{L} f)(x) + \kappa\,\Gamma(f, f)(x) \le \frac{1}{2}\mathcal{L}(\Gamma(f, f))(x)$.
-/
def HasBakryEmeryLowerBound (P : Matrix X X ℝ) (κ : ℝ) : Prop :=
  ∀ f : X → ℝ, ∀ x : X,
    (carreDuChamp P) f ((generator P) f) x + κ * (carreDuChamp P) f f x ≤
      (1 / 2 : ℝ) * (generator P) (fun y ↦ (carreDuChamp P) f f y) x

/-- Definitional unfolding of `HasBakryEmeryLowerBound`. -/
lemma hasBakryEmeryLowerBound_def (P : Matrix X X ℝ) (κ : ℝ) :
    (HasBakryEmeryLowerBound P) κ =
      (∀ f : X → ℝ, ∀ x : X,
        (carreDuChamp P) f ((generator P) f) x + κ * (carreDuChamp P) f f x ≤
          (1 / 2 : ℝ) * (generator P) (fun y ↦ (carreDuChamp P) f f y) x) := rfl

/-- Characterization of `HasBakryEmeryLowerBound`. -/
@[simp, grind =]
lemma hasBakryEmeryLowerBound_iff (P : Matrix X X ℝ) (κ : ℝ) :
    (HasBakryEmeryLowerBound P) κ ↔
      ∀ f : X → ℝ, ∀ x : X,
        (carreDuChamp P) f ((generator P) f) x + κ * (carreDuChamp P) f f x ≤
          (1 / 2 : ℝ) * (generator P) (fun y ↦ (carreDuChamp P) f f y) x := Iff.rfl

/-- Bridge between `HasBakryEmeryLowerBound` and `ProbabilityTheory.markovCarreDuChampIter`.
-/
lemma hasBakryEmeryLowerBound_iff_markovCarreDuChampIter [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (κ : ℝ) :
    (HasBakryEmeryLowerBound P) κ ↔
      ∀ f : X → ℝ, ∀ x : X,
        κ * markovCarreDuChamp (toMarkovKernel hP) f f x ≤
          markovCarreDuChampIter (toMarkovKernel hP) f f x := by
  constructor <;> intro h f x
  · have hx := h f x
    rw [carreDuChamp_eq_markovCarreDuChamp hP, generator_eq_markovDiffGenerator hP,
      carreDuChamp_eq_markovCarreDuChamp hP, generator_eq_markovDiffGenerator hP] at hx
    rw [markovCarreDuChampIter_self_eq]; linarith
  · have hx := h f x
    rw [markovCarreDuChampIter_self_eq] at hx
    rw [carreDuChamp_eq_markovCarreDuChamp hP, generator_eq_markovDiffGenerator hP,
      carreDuChamp_eq_markovCarreDuChamp hP, generator_eq_markovDiffGenerator hP]
    linarith

/-- **Sub-commutativity characterization of Bakry–Émery curvature** (`eq:subco`):
$\mathrm{CD}(\kappa, \infty)$ is equivalent to
$\Gamma(P_t f, P_t f)(x) \le e^{-2\kappa t} (P_t \Gamma(f, f))(x)$ for all $t \ge 0$,
$f : X \to \mathbb{R}$, and $x \in X$. -/
theorem hasBakryEmeryLowerBound_iff_subcomm [DecidableEq X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) (κ : ℝ) :
    (HasBakryEmeryLowerBound P) κ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ f : X → ℝ, ∀ x : X,
        (carreDuChamp P) ((heatKernel P) t *ᵥ f) ((heatKernel P) t *ᵥ f) x ≤
          Real.exp (-2 * κ * t) * ((heatKernel P) t *ᵥ fun y ↦ (carreDuChamp P) f f y) x := by
  let _ : MeasurableSpace X := ⊤
  let K : Kernel X X := toMarkovKernel hP
  constructor
  · intro hBE t ht f x
    have hiter := (hasBakryEmeryLowerBound_iff_markovCarreDuChampIter hP κ).mp hBE
    have hbm : IsBoundedMeasurable f := isBoundedMeasurable_of_discrete f
    have hbound := markovCarreDuChamp_poissonSemigroup_le_of_iter_bound K hbm ht
      (continuousOn_const : ContinuousOn (fun _ ↦ κ) (Set.Icc 0 t))
      (fun s _ y ↦ hiter (poissonSemigroup K (t - s) f) y) x
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      show -2 * (t * κ) = -2 * κ * t by ring,
      poissonSemigroup_toMarkovKernel hP t f,
      ← carreDuChamp_eq_markovCarreDuChamp hP, ← carreDuChamp_eq_markovCarreDuChamp hP,
      poissonSemigroup_toMarkovKernel hP t ((carreDuChamp P) f f)] at hbound
    exact hbound
  · intro hsub
    rw [hasBakryEmeryLowerBound_iff_markovCarreDuChampIter hP κ]
    intro f x
    have hbm : IsBoundedMeasurable f := isBoundedMeasurable_of_discrete f
    let g : ℝ → ℝ := fun t ↦
      Real.exp (2 * κ * t) *
          poissonSemigroup K 0
            (markovCarreDuChamp K (poissonSemigroup K t f) (poissonSemigroup K t f)) x -
        poissonSemigroup K t (markovCarreDuChamp K f f) x
    have hg_eq : ∀ t : ℝ, g t =
        Real.exp (2 * κ * t) *
            (carreDuChamp P) ((heatKernel P) t *ᵥ f) ((heatKernel P) t *ᵥ f) x -
          ((heatKernel P) t *ᵥ fun y ↦ (carreDuChamp P) f f y) x := fun t ↦ by
      dsimp only [g]
      have h0 := poissonSemigroup_zero_time K (f := markovCarreDuChamp K (poissonSemigroup K t f)
        (poissonSemigroup K t f)) Measurable.of_discrete x
      rw [h0, poissonSemigroup_toMarkovKernel hP t f, ← carreDuChamp_eq_markovCarreDuChamp hP,
        ← carreDuChamp_eq_markovCarreDuChamp hP,
        poissonSemigroup_toMarkovKernel hP t ((carreDuChamp P) f f)]
    have hg0 : g 0 = 0 := by rw [hg_eq 0]; simp
    have hg_nonpos : ∀ t : ℝ, 0 ≤ t → g t ≤ 0 := fun t ht ↦ by
      rw [hg_eq t]
      have hmul := mul_le_mul_of_nonneg_left (hsub t ht f x) (Real.exp_nonneg (2 * κ * t))
      rw [← mul_assoc, ← Real.exp_add, show 2 * κ * t + -2 * κ * t = 0 by ring, Real.exp_zero,
        one_mul] at hmul
      linarith
    have hd_rhs : HasDerivAt (fun t ↦ poissonSemigroup K t (markovCarreDuChamp K f f) x)
        (markovDiffGenerator K (markovCarreDuChamp K f f) x) 0 := by
      have h := hasDerivAt_poissonSemigroup K (isBoundedMeasurable_markovCarreDuChamp K hbm hbm) 0 x
      rwa [poissonSemigroup_zero_time K Measurable.of_discrete x] at h
    have hd_Γ : HasDerivAt
        (fun t ↦ markovCarreDuChamp K (poissonSemigroup K t f) (poissonSemigroup K t f) x)
        (2 * markovCarreDuChamp K f (markovDiffGenerator K f) x) 0 := by
      have hform : (fun t ↦ markovCarreDuChamp K (poissonSemigroup K t f)
          (poissonSemigroup K t f) x) =
          fun t ↦ (1 / 2 : ℝ) * ∑ y : X,
            P x y * (poissonSemigroup K t f y - poissonSemigroup K t f x) ^ 2 := by
        ext t
        rw [← carreDuChamp_eq_markovCarreDuChamp hP, carreDuChamp_apply]
        congr 1; exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hform]
      have hd_sum : HasDerivAt
          (fun t ↦ (1 / 2 : ℝ) * ∑ y : X,
            P x y * (poissonSemigroup K t f y - poissonSemigroup K t f x) ^ 2)
          ((1 / 2 : ℝ) * ∑ y : X,
            P x y * (2 * (f y - f x) *
              (markovDiffGenerator K f y - markovDiffGenerator K f x))) 0 := by
        refine (HasDerivAt.fun_sum fun y _ ↦ ?_).const_mul (1 / 2 : ℝ)
        have hdy := hasDerivAt_poissonSemigroup K hbm 0 y
        have hdx := hasDerivAt_poissonSemigroup K hbm 0 x
        rw [poissonSemigroup_zero_time K (f := markovDiffGenerator K f)
          Measurable.of_discrete y] at hdy
        rw [poissonSemigroup_zero_time K (f := markovDiffGenerator K f)
          Measurable.of_discrete x] at hdx
        have hdiff : HasDerivAt
            (fun s ↦ poissonSemigroup K s f y - poissonSemigroup K s f x)
            (markovDiffGenerator K f y - markovDiffGenerator K f x) 0 := hdy.sub hdx
        have hsq := hdiff.pow 2
        have hsq' : HasDerivAt
            (fun s ↦ (poissonSemigroup K s f y - poissonSemigroup K s f x) ^ 2)
            (2 * (f y - f x) * (markovDiffGenerator K f y - markovDiffGenerator K f x)) 0 := by
          refine hsq.congr_deriv ?_
          have hf0 (z : X) : poissonSemigroup K 0 f z = f z :=
            poissonSemigroup_zero_time K Measurable.of_discrete z
          simp only [hf0 y, hf0 x, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        exact (hsq'.const_mul (P x y)).congr_deriv (by ring)
      refine hd_sum.congr_deriv ?_
      rw [← carreDuChamp_eq_markovCarreDuChamp hP, carreDuChamp_apply]
      rw [← mul_assoc, show 2 * (1 / 2 : ℝ) = 1 by ring, one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * κ * t)) (2 * κ) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * κ * t) (2 * κ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * κ)
      simpa using hlin.exp
    have hd_g : HasDerivAt g
        (2 * κ * markovCarreDuChamp K f f x +
          2 * markovCarreDuChamp K f (markovDiffGenerator K f) x -
          markovDiffGenerator K (markovCarreDuChamp K f f) x) 0 := by
      have hgf : g = fun t ↦ Real.exp (2 * κ * t) *
          markovCarreDuChamp K (poissonSemigroup K t f) (poissonSemigroup K t f) x -
          poissonSemigroup K t (markovCarreDuChamp K f f) x := by
        ext t; dsimp only [g]
        rw [poissonSemigroup_zero_time K Measurable.of_discrete x]
      rw [hgf]
      have hprod := hd_exp.mul hd_Γ
      have hf0 : poissonSemigroup K 0 f = f :=
        funext fun y ↦ poissonSemigroup_zero_time K Measurable.of_discrete y
      refine (hprod.sub hd_rhs).congr_deriv ?_
      simp [hf0]
    have htend := hd_g.tendsto_slope_zero_right
    have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (g (0 + t) - g 0) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Ioi] at ht
      rw [zero_add, hg0, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (hg_nonpos t ht.le)
    have hderiv_le : 2 * κ * markovCarreDuChamp K f f x +
        2 * markovCarreDuChamp K f (markovDiffGenerator K f) x -
        markovDiffGenerator K (markovCarreDuChamp K f f) x ≤ 0 :=
      le_of_tendsto htend hnonpos
    rw [markovCarreDuChampIter_self_eq]
    linarith

end BakryEmery

/-! ### 4. Unified curvature, local concentration (`lm:concentration`), and varentropy (`key:k`) -/

section LocalConcentrationAndVarentropy

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Unified curvature lower bound: Ollivier–Ricci curvature $\ge \kappa$ or Bakry–Émery curvature
$\mathrm{CD}(\kappa, \infty)$. -/
def HasCurvatureLowerBound (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (κ : ℝ) : Prop :=
  (HasOllivierRicciLowerBound P) hSymm κ ∨ (HasBakryEmeryLowerBound P) κ

/-- Definitional unfolding of `HasCurvatureLowerBound`. -/
lemma hasCurvatureLowerBound_def (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (κ : ℝ) :
    (HasCurvatureLowerBound P) hSymm κ =
      ((HasOllivierRicciLowerBound P) hSymm κ ∨ (HasBakryEmeryLowerBound P) κ) := rfl

/-- Characterization of `HasCurvatureLowerBound`. -/
@[simp, grind =]
lemma hasCurvatureLowerBound_iff (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) (κ : ℝ) :
    (HasCurvatureLowerBound P) hSymm κ ↔
      (HasOllivierRicciLowerBound P) hSymm κ ∨ (HasBakryEmeryLowerBound P) κ := Iff.rfl

/-- Non-negative curvature in either the Ollivier–Ricci or the Bakry–Émery sense. -/
def HasNonnegCurvature (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) : Prop :=
  (HasCurvatureLowerBound P) hSymm 0

/-- Definitional unfolding of `HasNonnegCurvature`. -/
lemma hasNonnegCurvature_def (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) :
    (HasNonnegCurvature P) hSymm = (HasCurvatureLowerBound P) hSymm 0 := rfl

/-- Characterization of `HasNonnegCurvature`. -/
@[simp, grind =]
lemma hasNonnegCurvature_iff (P : Matrix X X ℝ) (hSymm : (HasSymmSupport P)) :
    (HasNonnegCurvature P) hSymm ↔
      (HasOllivierRicciLowerBound P) hSymm 0 ∨ (HasBakryEmeryLowerBound P) 0 := Iff.rfl

/-- Monotonicity of `HasOllivierRicciLowerBound` in the curvature bound `κ`. -/
lemma HasOllivierRicciLowerBound.mono {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)} {κ₁ κ₂ : ℝ}
    (h : (HasOllivierRicciLowerBound P) hSymm κ₂) (hκ : κ₁ ≤ κ₂) :
    (HasOllivierRicciLowerBound P) hSymm κ₁ := fun t ht x y ↦
  (h t ht x y).trans <| mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith)) (Nat.cast_nonneg _)

omit [DecidableEq X] in
/-- Monotonicity of `HasBakryEmeryLowerBound` in the curvature bound `κ`. -/
lemma HasBakryEmeryLowerBound.mono {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) {κ₁ κ₂ : ℝ}
    (h : (HasBakryEmeryLowerBound P) κ₂) (hκ : κ₁ ≤ κ₂) : (HasBakryEmeryLowerBound P) κ₁
        := fun f x ↦ by
  have h1 := mul_le_mul_of_nonneg_right hκ (carreDuChamp_self_nonneg hP f x)
  linarith [h f x]

/-- Monotonicity of `HasCurvatureLowerBound` in the curvature bound `κ`. -/
lemma HasCurvatureLowerBound.mono {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)}
    (hP : IsStochasticMatrix P) {κ₁ κ₂ : ℝ} (h : (HasCurvatureLowerBound P) hSymm κ₂)
    (hκ : κ₁ ≤ κ₂) : (HasCurvatureLowerBound P) hSymm κ₁ :=
  h.imp (fun hOR ↦ hOR.mono hκ) (fun hBE ↦ hBE.mono hP hκ)

/-- Any chain with curvature lower bound `κ ≥ 0` has non-negative curvature. -/
lemma HasCurvatureLowerBound.hasNonnegCurvature {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)}
    (hP : IsStochasticMatrix P) {κ : ℝ} (h : (HasCurvatureLowerBound P) hSymm κ) (hκ : 0 ≤ κ) :
    (HasNonnegCurvature P) hSymm := h.mono hP hκ

/-- Local concentration prefactor $(1 - e^{-2t\kappa}) / \kappa$ ($2t$ at $\kappa = 0$). -/
noncomputable def localConcFactor (κ t : ℝ) : ℝ :=
  if κ = 0 then 2 * t else (1 - Real.exp (-2 * t * κ)) / κ

/-- Definitional unfolding of `localConcFactor`. -/
lemma localConcFactor_def (κ t : ℝ) :
    localConcFactor κ t = if κ = 0 then 2 * t else (1 - Real.exp (-2 * t * κ)) / κ := rfl

@[simp, grind =]
lemma localConcFactor_zero (t : ℝ) : localConcFactor 0 t = 2 * t := by simp [localConcFactor_def]

lemma localConcFactor_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    localConcFactor κ t = (1 - Real.exp (-2 * t * κ)) / κ := ite_eq_right hκ

/-- Integral formula $2 \int_0^t e^{-2\kappa s}\,\mathrm{d}s = \mathrm{localConcFactor}(\kappa, t)$.
-/
lemma two_mul_integral_exp_eq_localConcFactor (κ t : ℝ) :
    2 * (∫ s in (0 : ℝ)..t, Real.exp (-2 * κ * s)) = localConcFactor κ t := by
  by_cases hκ : κ = 0
  · subst hκ; simp [localConcFactor_zero]
  · rw [localConcFactor_of_ne_zero hκ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ -Real.exp (-2 * κ * s) / (2 * κ))
        (f' := fun s : ℝ ↦ Real.exp (-2 * κ * s))
        (fun s _ ↦ by
          have hd : HasDerivAt (fun r : ℝ ↦ -2 * κ * r) (-2 * κ) s := by
            simpa using (hasDerivAt_id s).const_mul (-2 * κ)
          exact ((hd.exp.neg).div_const (2 * κ)).congr_deriv (by field_simp [hκ]))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
    simp only [mul_zero, Real.exp_zero, show -2 * κ * t = -2 * t * κ by ring]
    field_simp [hκ]; ring

/-- Elementary bound `localConcFactor κ t ≤ 2 * t` for `κ ≥ 0`. -/
lemma localConcFactor_le_two_mul {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    localConcFactor κ t ≤ 2 * t := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · simp [localConcFactor_zero]
  · rw [localConcFactor_of_ne_zero hκpos.ne', div_le_iff₀ hκpos]
    have hexp := Real.add_one_le_exp (-2 * t * κ)
    linarith

/-- Elementary bound `localConcFactor κ t ≤ 1 / κ` for `κ > 0` (`rk:refinement2`). -/
lemma localConcFactor_le_inv {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    localConcFactor κ t ≤ 1 / κ := by
  rw [localConcFactor_of_ne_zero hκ.ne']
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-2 * t * κ)]) hκ.le

/-- **Local concentration inequality** (`lm:concentration`): for any irreducible
stochastic matrix $P$ with symmetric support and curvature lower bound $\kappa$ (Ollivier–Ricci
or Bakry–Émery), any observable $f : X \to \mathbb{R}$, $t \ge 0$, and $x \in X$,
$(P_t(f^2))(x) - ((P_t f)(x))^2 \le \mathrm{localConcFactor}(\kappa, t)\,\|f\|_{\mathrm{lip}}^2$.
-/
theorem local_concentration_of_curvature {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {κ : ℝ}
    (hcurv : (HasCurvatureLowerBound P) hSymm κ) (f : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ((heatKernel P) t *ᵥ fun y ↦ (f y) ^ 2) x - (((heatKernel P) t *ᵥ f) x) ^ 2 ≤
      localConcFactor κ t * ((lipNorm P) hSymm f) ^ 2 := by
  let _ : MeasurableSpace X := ⊤
  let K : Kernel X X := toMarkovKernel hP
  have hbm : IsBoundedMeasurable f := isBoundedMeasurable_of_discrete f
  have hvar := poissonSemigroup_sq_sub_sq_eq_integral K hbm t x
  rw [poissonSemigroup_toMarkovKernel hP t (fun y ↦ (f y) ^ 2),
    poissonSemigroup_toMarkovKernel hP t f] at hvar
  rw [hvar]
  have hΓ_bound : ∀ s : ℝ, 0 ≤ s → ∀ y : X,
      (carreDuChamp P) ((heatKernel P) s *ᵥ f) ((heatKernel P) s *ᵥ f) y ≤
        Real.exp (-2 * κ * s) * ((lipNorm P) hSymm f) ^ 2 := by
    intro s hs y
    rcases hcurv with hOR | hBE
    · have hlip := (hasOllivierRicciLowerBound_iff_lipNorm_contraction hSymm hP hIrr κ).mp hOR
        s hs f
      calc (carreDuChamp P) ((heatKernel P) s *ᵥ f) ((heatKernel P) s *ᵥ f) y
          ≤ ((lipNorm P) hSymm ((heatKernel P) s *ᵥ f)) ^ 2 :=
            carreDuChamp_self_le_lipNorm_sq hSymm hP ((heatKernel P) s *ᵥ f) y
        _ ≤ (Real.exp (-κ * s) * (lipNorm P) hSymm f) ^ 2 :=
            pow_le_pow_left₀ (lipNorm_nonneg P hSymm _) hlip 2
        _ = Real.exp (-2 * κ * s) * ((lipNorm P) hSymm f) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    · have hsub := (hasBakryEmeryLowerBound_iff_subcomm hP κ).mp hBE s hs f y
      have hmono : ((heatKernel P) s *ᵥ fun z ↦ (carreDuChamp P) f f z) y
          ≤ ((lipNorm P) hSymm f) ^ 2 :=
        (heatKernel_mulVec_mono hP hs (carreDuChamp_self_le_lipNorm_sq hSymm hP f) y).trans_eq
          (congrFun (heatKernel_mulVec_const hP s _) y)
      exact hsub.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _))
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) t,
      2 * poissonSemigroup K u
        (markovCarreDuChamp K (poissonSemigroup K (t - u) f)
          (poissonSemigroup K (t - u) f)) x ≤
        2 * Real.exp (-2 * κ * (t - u)) * ((lipNorm P) hSymm f) ^ 2 := by
    intro u hu
    rw [poissonSemigroup_toMarkovKernel hP (t - u) f, ← carreDuChamp_eq_markovCarreDuChamp hP,
      poissonSemigroup_toMarkovKernel hP u]
    have hstep :=
      (heatKernel_mulVec_mono hP hu.1 (hΓ_bound (t - u) (sub_nonneg.mpr hu.2)) x).trans_eq
        (congrFun (heatKernel_mulVec_const hP u _) x)
    linarith
  have hlhs_cont : Continuous (fun u : ℝ ↦
      2 * poissonSemigroup K u
        (markovCarreDuChamp K (poissonSemigroup K (t - u) f)
          (poissonSemigroup K (t - u) f)) x) :=
    continuous_const.mul <| continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_poissonSemigroup_markovCarreDuChamp K hbm t u x).continuousAt
  have hrhs_cont : Continuous (fun u : ℝ ↦
      2 * Real.exp (-2 * κ * (t - u)) * ((lipNorm P) hSymm f) ^ 2) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).mul continuous_const
  refine (intervalIntegral.integral_mono_on ht (hlhs_cont.intervalIntegrable 0 t)
    (hrhs_cont.intervalIntegrable 0 t) hpt).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s ↦ Real.exp (-2 * κ * s)) t,
    sub_self, sub_zero, two_mul_integral_exp_eq_localConcFactor]

/-- **Non-negative curvature local concentration** (`lm:concentration`): if $P$ has curvature
lower bound $\kappa \ge 0$, then $(P_t(f^2))(x) - ((P_t f)(x))^2 \le 2 t \|f\|_{\mathrm{lip}}^2$. -/
theorem local_concentration_of_nonneg_curvature {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hcurv : (HasNonnegCurvature P) hSymm) (f : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ((heatKernel P) t *ᵥ fun y ↦ (f y) ^ 2) x - (((heatKernel P) t *ᵥ f) x) ^ 2 ≤
      2 * t * ((lipNorm P) hSymm f) ^ 2 := by
  simpa [localConcFactor_zero] using local_concentration_of_curvature hP hIrr hcurv f ht x

/-- **Positive-curvature local concentration refinement** (`rk:refinement2`): if $P$ has positive
curvature lower bound $\kappa > 0$, then
$(P_t(f^2))(x) - ((P_t f)(x))^2 \le \kappa^{-1} \|f\|_{\mathrm{lip}}^2$. -/
theorem local_concentration_of_pos_curvature {P : Matrix X X ℝ} {hSymm : (HasSymmSupport P)}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {κ : ℝ} (hκ : 0 < κ)
    (hcurv : (HasCurvatureLowerBound P) hSymm κ) (f : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ((heatKernel P) t *ᵥ fun y ↦ (f y) ^ 2) x - (((heatKernel P) t *ᵥ f) x) ^ 2 ≤
      (1 / κ) * ((lipNorm P) hSymm f) ^ 2 :=
  (local_concentration_of_curvature hP hIrr hcurv f ht x).trans <|
    mul_le_mul_of_nonneg_right (localConcFactor_le_inv hκ t) (sq_nonneg _)

/-- **Varentropy–Lipschitz bound** (`key:k`), uniform-bound form: under non-negative curvature, if
$\|\log(P_t(o, \cdot)/\pi)\|_{\mathrm{lip}} \le B$ for every $o \in X$, then
$\mathscr{V}_{\mathrm{KL}}^\star(t) \le 2 t B^2$. -/
theorem maxRelVarentropy_le_two_mul_mul_lipNorm_sq [Nonempty X] {P : Matrix X X ℝ}
    {hSymm : (HasSymmSupport P)} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hcurv : (HasNonnegCurvature P) hSymm) (π : X → ℝ) {t B : ℝ} (ht : 0 ≤ t)
    (hlip : ∀ o : X, (lipNorm P) hSymm (fun x ↦ Real.log ((heatKernel P) t o x / π x)) ≤ B) :
    (maxRelVarentropy P) π t ≤ 2 * t * B ^ 2 := by
  rw [maxRelVarentropy_le_iff]
  intro o
  rw [relVarentropyVec_heatKernel_eq_sub_sq hP π ht o]
  exact (local_concentration_of_nonneg_curvature hP hIrr hcurv _ ht o).trans <|
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (lipNorm_nonneg P hSymm _) (hlip o) 2) (by positivity)

/-- **Varentropy–Lipschitz bound** (`key:k`), exact `Finset.univ.sup'` form:
$\mathscr{V}_{\mathrm{KL}}^\star(t) \le
2 t \max_{o \in X} \|\log(P_t(o, \cdot)/\pi)\|_{\mathrm{lip}}^2$. -/
theorem maxRelVarentropy_le_two_mul_sup_lipNorm_sq [Nonempty X] {P : Matrix X X ℝ}
    {hSymm : (HasSymmSupport P)} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hcurv : (HasNonnegCurvature P) hSymm) (π : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (maxRelVarentropy P) π t ≤
      2 * t *
        Finset.univ.sup' Finset.univ_nonempty
          (fun o : X ↦ ((lipNorm P) hSymm (fun x ↦ Real.log ((heatKernel P) t o x / π x))) ^ 2)
              := by
  rw [maxRelVarentropy_le_iff]
  intro o
  rw [relVarentropyVec_heatKernel_eq_sub_sq hP π ht o]
  exact (local_concentration_of_nonneg_curvature hP hIrr hcurv _ ht o).trans <|
    mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun u : X ↦
          ((lipNorm P) hSymm (fun x ↦ Real.log ((heatKernel P) t u x / π x))) ^ 2)
        (Finset.mem_univ o)) (by positivity)

/-- **Refined varentropy–Lipschitz bound** (`rk:refinement1` / `rk:refinement2`) under positive
curvature $\kappa > 0$: $\mathscr{V}_{\mathrm{KL}}^\star(t) \le \kappa^{-1} B^2$. -/
theorem maxRelVarentropy_le_inv_kappa_mul_lipNorm_sq [Nonempty X] {P : Matrix X X ℝ}
    {hSymm : (HasSymmSupport P)} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {κ : ℝ} (hκ : 0 < κ) (hcurv : (HasCurvatureLowerBound P) hSymm κ) (π : X → ℝ) {t B : ℝ}
    (ht : 0 ≤ t)
    (hlip : ∀ o : X, (lipNorm P) hSymm (fun x ↦ Real.log ((heatKernel P) t o x / π x)) ≤ B) :
    (maxRelVarentropy P) π t ≤ (1 / κ) * B ^ 2 := by
  rw [maxRelVarentropy_le_iff]
  intro o
  rw [relVarentropyVec_heatKernel_eq_sub_sq hP π ht o]
  exact (local_concentration_of_pos_curvature hP hIrr hκ hcurv _ ht o).trans <|
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (lipNorm_nonneg P hSymm _) (hlip o) 2) (by positivity)

end LocalConcentrationAndVarentropy

/-! ### 5. Non-negative curvature of symmetric abelian Cayley random walks -/

section AbelianCayleyCurvature

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma cayleyWalkMatrix_pow_translate (S : Finset G) :
    ∀ (k : ℕ) (x y z : G),
      (cayleyWalkMatrix S ^ k) (x + z) (y + z) = (cayleyWalkMatrix S ^ k) x y
  | 0, x, y, z => by
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : x = y <;> simp [h]
  | k + 1, x, y, z => by
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addRight z)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Equiv.coe_addRight, cayleyWalkMatrix_pow_translate S k x u z,
      cayleyWalkMatrix_apply, add_sub_add_right_eq_sub]

private lemma cayleyWalkMatrix_heatKernel_translate (S : Finset G) (t : ℝ) (x y z : G) :
    (heatKernel (cayleyWalkMatrix S)) t (x + z) (y + z) =
      (heatKernel (cayleyWalkMatrix S)) t x y := by
  have h1 := hasSum_heatKernel_poisson (cayleyWalkMatrix S) t (x + z) (y + z)
  have h2 := hasSum_heatKernel_poisson (cayleyWalkMatrix S) t x y
  exact h1.unique (h2.congr_fun fun k ↦ by rw [cayleyWalkMatrix_pow_translate S k x y z])

/-- Every irreducible symmetric simple random walk on a finite abelian Cayley graph has
non-negative Ollivier–Ricci curvature (`HasOllivierRicciLowerBound ... 0`). -/
theorem hasOllivierRicciLowerBound_zero_cayleyWalkMatrix {S : Finset G}
    (hSsymm : ∀ s ∈ S, -s ∈ S) (hSne : S.Nonempty)
    (hIrr : (cayleyWalkMatrix S).IsIrreducible) :
    (HasOllivierRicciLowerBound (cayleyWalkMatrix S)) (hasSymmSupport_cayleyWalkMatrix hSsymm) 0
        := by
  set P := cayleyWalkMatrix S
  have hSymm : (HasSymmSupport P) := hasSymmSupport_cayleyWalkMatrix hSsymm
  have hP : IsStochasticMatrix P := isStochasticMatrix_cayleyWalkMatrix hSne
  rw [hasOllivierRicciLowerBound_iff_lipNorm_contraction hSymm hP hIrr 0]
  intro t ht f
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul,
    lipNorm_le_iff P hSymm _ (lipNorm_nonneg P hSymm f)]
  intro x y hadj
  have hshift_adj : ∀ z : G, ((supportGraph P) hSymm).Adj (x + z) (y + z) := fun z ↦ by
    refine ⟨fun h ↦ hadj.1 (add_right_cancel h), ?_⟩
    simpa only [P, cayleyWalkMatrix_apply, add_sub_add_right_eq_sub] using hadj.2
  have hdiff : ((heatKernel P) t *ᵥ f) x - ((heatKernel P) t *ᵥ f) y =
      ∑ z : G, (heatKernel P) t 0 z * (f (x + z) - f (y + z)) := by
    simp only [mulVec, dotProduct]
    have hre (u : G) : ∑ w : G, (heatKernel P) t u w * f w =
        ∑ z : G, (heatKernel P) t 0 z * f (u + z) := by
      rw [← Equiv.sum_comp (Equiv.addLeft u)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have htr : (heatKernel P) t (0 + u) (z + u) = (heatKernel P) t 0 z :=
        cayleyWalkMatrix_heatKernel_translate S t 0 z u
      simp only [Equiv.coe_addLeft, zero_add] at htr ⊢
      rw [add_comm u z, htr]
    rw [hre x, hre y, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hdiff]
  calc |∑ z : G, (heatKernel P) t 0 z * (f (x + z) - f (y + z))|
      ≤ ∑ z : G, |(heatKernel P) t 0 z * (f (x + z) - f (y + z))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : G, (heatKernel P) t 0 z * |f (x + z) - f (y + z)| :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [abs_mul, abs_of_nonneg ((isStochasticMatrix_heatKernel hP ht).nonneg 0 z)]
    _ ≤ ∑ z : G, (heatKernel P) t 0 z * (lipNorm P) hSymm f :=
        Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm_of_adj f (hshift_adj z))
            ((isStochasticMatrix_heatKernel hP ht).nonneg 0 z)
    _ = (lipNorm P) hSymm f := by
        rw [← Finset.sum_mul, (isStochasticMatrix_heatKernel hP ht).row_sum 0, one_mul]

/-- Every irreducible symmetric simple random walk on a finite abelian Cayley graph is
non-negatively curved (`HasNonnegCurvature`). -/
theorem hasNonnegCurvature_cayleyWalkMatrix {S : Finset G} (hSsymm : ∀ s ∈ S, -s ∈ S)
    (hSne : S.Nonempty) (hIrr : (cayleyWalkMatrix S).IsIrreducible) :
    (HasNonnegCurvature (cayleyWalkMatrix S)) (hasSymmSupport_cayleyWalkMatrix hSsymm) :=
  Or.inl (hasOllivierRicciLowerBound_zero_cayleyWalkMatrix hSsymm hSne hIrr)

end AbelianCayleyCurvature


end Papers.arxiv_2102_05597
