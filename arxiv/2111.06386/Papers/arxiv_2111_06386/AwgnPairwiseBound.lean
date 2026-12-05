module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2111_06386.Defs
public import TauCeti.MeasureTheory.Measure.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2111_06386.GaussianLemmas
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# AWGN Channel Capacity Function and Random-Coding Pairwise Error Bound

Defines `awgnChannelCapacity` $C(P, \sigma^2) = \frac{1}{2}\log(1 + P / \sigma^2)$ and its
regularity/concavity properties, proves i.i.d. Gaussian vector convolution and the pairwise
false-acceptance bound, and builds the random codebook ensemble and joint residual/energy decoder
for Graves, Beemer, Kliewer, Kosut, and Yu, *"Keyless Authentication for AWGN Channels"*,
`arXiv:2111.06386`.

## Source correspondence

In `main.tex`:
- Section `sec:opparam`, Remark after `def:cap` (lines 552–557): `awgnChannelCapacity`.
- Appendix `app:cap`, Proof of `thm:cap` (lines 2514–2522): `expected_codeword_score_le`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### 1. AWGN channel capacity function and elementary properties -/

/-- Shannon AWGN channel capacity $C(P, \sigma^2) = \frac{1}{2} \log(1 + P / \sigma^2)$ in nats
per channel use. -/
def awgnChannelCapacity (P σSq : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + P / σSq)

/-- Unfolding identity for `awgnChannelCapacity`. -/
theorem awgnChannelCapacity_def (P σSq : ℝ) :
    awgnChannelCapacity P σSq = (1 / 2 : ℝ) * Real.log (1 + P / σSq) := by
  unfold awgnChannelCapacity; rfl

/-- Nonnegativity of `awgnChannelCapacity` for nonnegative power and positive noise variance. -/
theorem awgnChannelCapacity_nonneg {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    0 ≤ awgnChannelCapacity P σSq := by
  rw [awgnChannelCapacity_def]
  exact mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hP hσ.le)))

/-- Monotonicity of `awgnChannelCapacity` in the power parameter. -/
theorem awgnChannelCapacity_mono {P₁ P₂ σSq : ℝ} (hP₁ : 0 ≤ P₁) (hP₁₂ : P₁ ≤ P₂)
    (hσ : 0 < σSq) : awgnChannelCapacity P₁ σSq ≤ awgnChannelCapacity P₂ σSq := by
  rw [awgnChannelCapacity_def, awgnChannelCapacity_def]
  have hpos : 0 < 1 + P₁ / σSq := by linarith [div_nonneg hP₁ hσ.le]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log hpos (add_le_add_right (div_le_div_of_nonneg_right hP₁₂ hσ.le) 1))
    (by norm_num)

/-- Continuity of `awgnChannelCapacity` in the power parameter on `[0, ∞)`. -/
theorem continuousAt_awgnChannelCapacity {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    ContinuousAt (fun x ↦ awgnChannelCapacity x σSq) P := by
  have hpos : 1 + P / σSq ≠ 0 := by linarith [div_nonneg hP hσ.le]
  have hlin : ContinuousAt (fun x : ℝ ↦ 1 + x / σSq) P :=
    continuousAt_const.add (continuousAt_id.div_const σSq)
  unfold awgnChannelCapacity
  exact continuousAt_const.mul (ContinuousAt.comp (f := fun x : ℝ ↦ 1 + x / σSq)
    (g := Real.log) (Real.continuousAt_log hpos) hlin)

/-- Concavity of `awgnChannelCapacity` in the power parameter on `[0, ∞)`. -/
theorem concaveOn_awgnChannelCapacity {σSq : ℝ} (hσ : 0 < σSq) :
    ConcaveOn ℝ (Set.Ici 0) (fun x ↦ awgnChannelCapacity x σSq) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : 0 < 1 + x / σSq := by linarith [div_nonneg (Set.mem_Ici.mp hx) hσ.le]
  have hy' : 0 < 1 + y / σSq := by linarith [div_nonneg (Set.mem_Ici.mp hy) hσ.le]
  have hlog := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at hlog
  have haff : a * (1 + x / σSq) + b * (1 + y / σSq) = 1 + (a * x + b * y) / σSq := by
    linear_combination hab
  rw [haff] at hlog
  simp only [awgnChannelCapacity_def, smul_eq_mul]
  linarith

/-! ### 2. Gaussian vector convolution and pairwise error bound -/

private lemma map_prodMap_measure {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ : Measure α₁) (ν : Measure α₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α₁ → β₁} {g : α₂ → β₂} (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (Prod.map f g) = (μ.map f).prod (ν.map g) := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (hf.prodMap hg) (hs.prod ht),
    show Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) by ext ⟨x, y⟩; simp,
    Measure.prod_prod, Measure.map_apply hf hs, Measure.map_apply hg ht]

private lemma measurePreserving_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun u : (α × β) × (γ × δ) ↦ ((u.1.1, u.2.1), (u.1.2, u.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (MeasurePreserving.id μa).prod
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μb μc μd))
  have h3 := (MeasurePreserving.id μa).prod
    ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have h4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μa μc (μb.prod μd))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Convolution of independent isotropic Gaussian vector distributions adds their variances. -/
theorem iidGaussian_conv_iidGaussian :
    ∀ (n : ℕ) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      iidGaussian n a ∗ iidGaussian n b = iidGaussian n (a + b)
  | 0, a, b, _, _ => by
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      rw [hs, measure_univ, measure_univ]
  | n + 1, a, b, ha, hb => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp (r : ℝ) : MeasurePreserving e.symm
        ((gaussianReal 0 r.toNNReal).prod (iidGaussian n r)) (iidGaussian (n + 1) r) := by
      rw [iidGaussian_def, iidGaussian_def]
      exact (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ gaussianReal 0 r.toNNReal) 0).symm
    have hcons (p q : ℝ × (Fin n → ℝ)) :
        e.symm p + e.symm q = e.symm (p.1 + q.1, p.2 + q.2) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
    rw [Measure.conv, ← (hmp a).map_eq, ← (hmp b).map_eq,
      ← map_prodMap_measure _ _ (hmp a).measurable (hmp b).measurable,
      Measure.map_map (by fun_prop) ((hmp a).measurable.prodMap (hmp b).measurable)]
    have hcomp : ((fun w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ w.1 + w.2) ∘
        Prod.map e.symm e.symm) =
        e.symm ∘ (fun u : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
          (u.1.1 + u.2.1, u.1.2 + u.2.2)) := by
      funext ⟨p, q⟩; exact hcons p q
    rw [hcomp, ← Measure.map_map e.symm.measurable (by fun_prop), ← (hmp (a + b)).map_eq]
    congr 1
    have hmp_swap := measurePreserving_prodProdProdComm
      (gaussianReal 0 a.toNNReal) (iidGaussian n a) (gaussianReal 0 b.toNNReal) (iidGaussian n b)
    have hadd_prod : (fun u : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
        (u.1.1 + u.2.1, u.1.2 + u.2.2)) =
        Prod.map (fun q : ℝ × ℝ ↦ q.1 + q.2)
          (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ w.1 + w.2) ∘
          fun u ↦ ((u.1.1, u.2.1), (u.1.2, u.2.2)) := rfl
    rw [hadd_prod, ← Measure.map_map (by fun_prop) hmp_swap.measurable, hmp_swap.map_eq,
      map_prodMap_measure _ _ (by fun_prop) (by fun_prop), ← Measure.conv, ← Measure.conv,
      ProbabilityTheory.gaussianReal_conv_gaussianReal, zero_add, ← Real.toNNReal_add ha hb,
      iidGaussian_conv_iidGaussian n ha hb]

/-- Scalar Gaussian exponential moment identity used in the Chernoff pairwise error bound. -/
theorem integral_exp_neg_div_sq_gaussianReal {a' b : ℝ} (ha' : 0 < a') (hb : 0 < b) (y : ℝ) :
    ∫ x : ℝ, Real.exp (-(1 / (2 * b)) * (y - x) ^ 2) ∂gaussianReal 0 a'.toNNReal =
      Real.exp (-awgnChannelCapacity a' b - y ^ 2 / (2 * (a' + b))) := by
  have hmap : gaussianReal 0 a'.toNNReal = (gaussianReal 0 1).map (Real.sqrt a' * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
    exact NNReal.coe_injective
      (by simp only [Real.coe_toNNReal _ ha'.le, NNReal.coe_mk]; exact (Real.sq_sqrt ha'.le).symm)
  rw [hmap, integral_map (measurable_const_mul _).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  let m : ℝ := -y / Real.sqrt a'
  let t : ℝ := -(a' / (2 * b))
  have hsqrt_ne : Real.sqrt a' ≠ 0 := (Real.sqrt_pos.mpr ha').ne'
  have hsq_sqrt : (Real.sqrt a') ^ 2 = a' := Real.sq_sqrt ha'.le
  have harg : ∀ w : ℝ, -(1 / (2 * b)) * (y - Real.sqrt a' * w) ^ 2 = t * (w + m) ^ 2 :=
    fun w ↦ by
      have hlin : y - Real.sqrt a' * w = -Real.sqrt a' * (w + m) := by
        dsimp [m]; field_simp [hsqrt_ne]; ring
      rw [hlin, mul_pow, neg_sq, hsq_sqrt]; dsimp [t]; ring
  simp_rw [harg]
  have hshift : (∫ w : ℝ, Real.exp (t * (w + m) ^ 2) ∂gaussianReal 0 1) =
      mgf (fun x : ℝ ↦ x ^ 2) (gaussianReal m 1) t := by
    have hm1 : gaussianReal m 1 = (gaussianReal 0 1).map (· + m) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [mgf, hm1, integral_map (measurable_add_const m).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  have ht : t < 2⁻¹ := by linarith [show t < 0 from neg_lt_zero.mpr (div_pos ha' (by positivity))]
  rw [hshift, TauCeti.Probability.mgf_sq_gaussianReal_one m ht]
  have h12t : 1 - 2 * t = 1 + a' / b := by dsimp [t]; ring
  have h12t_pos : 0 < 1 - 2 * t := by rw [h12t]; positivity
  have hrpow : (1 - 2 * t) ^ (-1 / 2 : ℝ) = Real.exp (-awgnChannelCapacity a' b) := by
    rw [Real.rpow_def_of_pos h12t_pos, h12t, awgnChannelCapacity_def]; congr 1; ring
  have hexp_arg : m ^ 2 * t / (1 - 2 * t) = -y ^ 2 / (2 * (a' + b)) := by
    rw [h12t]; dsimp [m, t]; rw [div_pow, hsq_sqrt]
    field_simp [ha'.ne', hb.ne', (by positivity : a' + b ≠ 0)]; ring
  rw [hrpow, hexp_arg, ← Real.exp_add]; congr 1; ring

/-- Vector Gaussian exponential moment identity for `iidGaussian n a'`. -/
theorem integral_exp_neg_div_sum_sq_iidGaussian :
    ∀ (n : ℕ) {a' b : ℝ}, 0 < a' → 0 < b → ∀ (y : Fin n → ℝ),
      ∫ x : Fin n → ℝ, Real.exp (-(1 / (2 * b)) * ∑ i : Fin n, (y i - x i) ^ 2)
          ∂iidGaussian n a' =
        Real.exp (-(n : ℝ) * awgnChannelCapacity a' b -
          (∑ i : Fin n, (y i) ^ 2) / (2 * (a' + b)))
  | 0, a', b, _, _, y => by simp
  | n + 1, a', b, ha', hb, y => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm
        ((gaussianReal 0 a'.toNNReal).prod (iidGaussian n a')) (iidGaussian (n + 1) a') := by
      rw [iidGaussian_def, iidGaussian_def]
      exact (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ gaussianReal 0 a'.toNNReal) 0).symm
    rw [← hmp.integral_comp' (g := fun x ↦
      Real.exp (-(1 / (2 * b)) * ∑ i : Fin (n + 1), (y i - x i) ^ 2))]
    have hsplit : (fun p : ℝ × (Fin n → ℝ) ↦
        Real.exp (-(1 / (2 * b)) * ∑ i : Fin (n + 1), (y i - e.symm p i) ^ 2)) =
        fun p ↦ Real.exp (-(1 / (2 * b)) * (y 0 - p.1) ^ 2) *
          Real.exp (-(1 / (2 * b)) * ∑ i : Fin n, (y i.succ - p.2 i) ^ 2) := by
      ext ⟨x₀, x'⟩; rw [Fin.sum_univ_succ, ← Real.exp_add]; congr 1; simp [e]; ring
    rw [hsplit, integral_prod_mul
      (f := fun x₀ : ℝ ↦ Real.exp (-(1 / (2 * b)) * (y 0 - x₀) ^ 2))
      (g := fun x' : Fin n → ℝ ↦
        Real.exp (-(1 / (2 * b)) * ∑ i : Fin n, (y i.succ - x' i) ^ 2)),
      integral_exp_neg_div_sq_gaussianReal ha' hb (y 0),
      integral_exp_neg_div_sum_sq_iidGaussian n ha' hb (fun i ↦ y i.succ), ← Real.exp_add]
    congr 1; rw [Nat.cast_add, Nat.cast_one, Fin.sum_univ_succ]; ring

/-- Pairwise false-acceptance probability bound for an independent Gaussian codeword `x' ~ N(0, a')`
given received vector `y` with energy at least `n (a' + b) (1 - η)`. -/
theorem pairwise_error_prob_le (n : ℕ) {a' b η : ℝ} (ha' : 0 < a') (hb : 0 < b)
    {y : Fin n → ℝ} (hy : (n : ℝ) * (a' + b) * (1 - η) ≤ ∑ i : Fin n, (y i) ^ 2) :
    (iidGaussian n a').real
        {x' : Fin n → ℝ | ∑ i : Fin n, (y i - x' i) ^ 2 ≤ (n : ℝ) * b * (1 + η)} ≤
      Real.exp (-(n : ℝ) * (awgnChannelCapacity a' b - η)) := by
  let S : Set (Fin n → ℝ) := {x' | ∑ i : Fin n, (y i - x' i) ^ 2 ≤ (n : ℝ) * b * (1 + η)}
  have hS_meas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  let f : (Fin n → ℝ) → ℝ := fun x' ↦
    Real.exp ((n : ℝ) * (1 + η) / 2) *
      Real.exp (-(1 / (2 * b)) * ∑ i : Fin n, (y i - x' i) ^ 2)
  have hf_le : ∀ x' : Fin n → ℝ, S.indicator 1 x' ≤ f x' := fun x' ↦ by
    by_cases hx' : x' ∈ S
    · rw [Set.indicator_of_mem hx']; dsimp [S, f] at hx' ⊢
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hdiv : (1 / (2 * b)) * ∑ i : Fin n, (y i - x' i) ^ 2 ≤ (n : ℝ) * (1 + η) / 2 := by
        calc (1 / (2 * b)) * ∑ i : Fin n, (y i - x' i) ^ 2
            ≤ (1 / (2 * b)) * ((n : ℝ) * b * (1 + η)) :=
              mul_le_mul_of_nonneg_left hx' (by positivity)
          _ = (n : ℝ) * (1 + η) / 2 := by field_simp [hb.ne']
      linarith
    · rw [Set.indicator_of_notMem hx']; dsimp [f]; positivity
  have hf_int : Integrable f (iidGaussian n a') := by
    refine (integrable_const (Real.exp ((n : ℝ) * (1 + η) / 2))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x' ↦ ?_)
    dsimp [f]; rw [abs_of_pos (by positivity)]
    have hexp_le : Real.exp (-(1 / (2 * b)) * ∑ i : Fin n, (y i - x' i) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsum_nn : 0 ≤ ∑ i : Fin n, (y i - x' i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [show (0 : ℝ) ≤ 1 / (2 * b) by positivity]
    nlinarith [Real.exp_pos ((n : ℝ) * (1 + η) / 2)]
  rw [← integral_indicator_one hS_meas]
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    hf_int (ae_of_all _ hf_le)).trans ?_
  dsimp [f]
  rw [integral_const_mul, integral_exp_neg_div_sum_sq_iidGaussian n ha' hb y, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hy_div : (n : ℝ) * (1 - η) / 2 ≤ (∑ i : Fin n, (y i) ^ 2) / (2 * (a' + b)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (n : ℝ) * (1 - η) / 2 * (2 * (a' + b)) = (n : ℝ) * (a' + b) * (1 - η) by ring]
  linarith

/-! ### 3. Random codebook ensemble, decoder, and ensemble score bound -/

/-- Random Gaussian codebook ensemble of `K` i.i.d. codewords in `ℝⁿ` with variance `a'`. -/
def randomCodebookMeasure (n K : ℕ) (a' : ℝ) : Measure (Fin K → (Fin n → ℝ)) :=
  Measure.pi fun _ : Fin K ↦ iidGaussian n a'

/-- Unfolding identity for `randomCodebookMeasure`. -/
theorem randomCodebookMeasure_def (n K : ℕ) (a' : ℝ) :
    randomCodebookMeasure n K a' = Measure.pi fun _ : Fin K ↦ iidGaussian n a' := by
  unfold randomCodebookMeasure; rfl

/-- `randomCodebookMeasure n K a'` is a probability measure. -/
scoped instance instIsProbabilityMeasureRandomCodebook (n K : ℕ) (a' : ℝ) :
    IsProbabilityMeasure (randomCodebookMeasure n K a') := by
  unfold randomCodebookMeasure; infer_instance

/-- Marginal law of a single random codeword under `randomCodebookMeasure`. -/
theorem randomCodebookMeasure_map_eval (n K : ℕ) (a' : ℝ) (m : Fin K) :
    (randomCodebookMeasure n K a').map (fun c ↦ c m) = iidGaussian n a' := by
  unfold randomCodebookMeasure; simp [Measure.pi_map_eval]

/-- Joint law of two distinct random codewords `(c m', c m)` under `randomCodebookMeasure`. -/
theorem randomCodebookMeasure_map_pair (n K : ℕ) (a' : ℝ) {m m' : Fin K} (hne : m ≠ m') :
    (randomCodebookMeasure n K a').map (fun c ↦ (c m', c m)) =
      (iidGaussian n a').prod (iidGaussian n a') := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hpre : ((fun c : Fin K → (Fin n → ℝ) ↦ (c m', c m)) ⁻¹' (s ×ˢ t)) =
      Set.univ.pi fun k : Fin K ↦ if k = m' then s else if k = m then t else Set.univ := by
    ext c; simp only [mem_preimage, mem_prod, mem_univ_pi]
    refine ⟨fun ⟨hs', ht'⟩ k ↦ ?_, fun h ↦ ⟨by simpa using h m', by simpa [hne] using h m⟩⟩
    split_ifs with h1 h2
    · exact h1 ▸ hs'
    · exact h2 ▸ ht'
    · trivial
  rw [hpre, randomCodebookMeasure, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m'),
    ← Finset.mul_prod_erase (Finset.univ.erase m') _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m⟩)]
  have hrest : (∏ k ∈ (Finset.univ.erase m').erase m,
      iidGaussian n a' (if k = m' then s else if k = m then t else Set.univ)) = 1 :=
    Finset.prod_eq_one fun (k : Fin K) hk ↦ by
      rcases Finset.mem_erase.mp hk with ⟨hkm, hk'⟩
      rcases Finset.mem_erase.mp hk' with ⟨hkm', _⟩
      simp [hkm, hkm']
  simp [hne, hrest]

/-- Joint energy and residual acceptance predicate for codeword `x` and received vector `y`. -/
def awgnAccept (n : ℕ) (a' b η : ℝ) (x y : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, (y i - x i) ^ 2 ≤ (n : ℝ) * b * (1 + η)) ∧
    ((n : ℝ) * (a' + b) * (1 - η) ≤ ∑ i : Fin n, (y i) ^ 2)

/-- Unfolding identity for `awgnAccept`. -/
theorem awgnAccept_def (n : ℕ) (a' b η : ℝ) (x y : Fin n → ℝ) :
    awgnAccept n a' b η x y =
      ((∑ i : Fin n, (y i - x i) ^ 2 ≤ (n : ℝ) * b * (1 + η)) ∧
        ((n : ℝ) * (a' + b) * (1 - η) ≤ ∑ i : Fin n, (y i) ^ 2)) := by
  unfold awgnAccept; rfl

/-- Joint Borel measurability of the `awgnAccept` predicate. -/
theorem measurableSet_awgnAccept (n : ℕ) (a' b η : ℝ) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | awgnAccept n a' b η p.1 p.2} :=
  (measurableSet_le (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, (p.2 i - p.1 i) ^ 2)
    (by fun_prop) measurable_const).inter
    (measurableSet_le measurable_const
      (g := fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, (p.2 i) ^ 2) (by fun_prop))

/-- Minimum-index decoder choosing the least `m : Fin K` satisfying `awgnAccept` (or `0`). -/
def awgnDecode (n K : ℕ) (hK : 0 < K) (a' b η : ℝ)
    (c : Fin K → (Fin n → ℝ)) (y : Fin n → ℝ) : Fin K := by
  classical
  exact if h : ∃ m : Fin K, awgnAccept n a' b η (c m) y then
    Finset.min' (Finset.univ.filter fun m : Fin K ↦ awgnAccept n a' b η (c m) y)
      (Finset.filter_nonempty_iff.mpr (by simpa using h))
  else ⟨0, hK⟩

/-- If `awgnDecode` does not return `m`, either `m` fails acceptance or another message `m'`
succeeds. -/
theorem awgnDecode_ne_imp (n K : ℕ) (hK : 0 < K) (a' b η : ℝ)
    (c : Fin K → (Fin n → ℝ)) (y : Fin n → ℝ) (m : Fin K)
    (hneq : awgnDecode n K hK a' b η c y ≠ m) :
    ¬ awgnAccept n a' b η (c m) y ∨
      ∃ m' ∈ Finset.univ.erase m, awgnAccept n a' b η (c m') y := by
  classical
  by_cases hacc : awgnAccept n a' b η (c m) y
  · right; by_contra! hall
    have hfilt : (Finset.univ.filter fun m' : Fin K ↦ awgnAccept n a' b η (c m') y) = {m} := by
      ext m'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h' ↦ ?_, fun h' ↦ h' ▸ hacc⟩
      by_contra hne'; exact hall m' (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ m'⟩) h'
    have hex : ∃ m' : Fin K, awgnAccept n a' b η (c m') y := ⟨m, hacc⟩
    exact hneq (by simp only [awgnDecode, hex, ↓reduceDIte, hfilt, Finset.min'_singleton])
  · exact Or.inl hacc

/-- Joint Borel measurability of `awgnDecode` as a function of the codebook and received
vector. -/
theorem measurable_awgnDecode (n K : ℕ) (hK : 0 < K) (a' b η : ℝ) :
    Measurable (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦
      awgnDecode n K hK a' b η p.1 p.2) := by
  classical
  let S_acc : Fin K → Set ((Fin K → (Fin n → ℝ)) × (Fin n → ℝ)) := fun m ↦
    (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦ (p.1 m, p.2)) ⁻¹'
      {p : (Fin n → ℝ) × (Fin n → ℝ) | awgnAccept n a' b η p.1 p.2}
  have hacc : ∀ m : Fin K, MeasurableSet (S_acc m) := fun m ↦
    (measurableSet_awgnAccept n a' b η).preimage
      ((measurable_pi_apply m |>.comp measurable_fst).prodMk measurable_snd)
  let act : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) → Finset (Fin K) :=
    fun p ↦ Finset.univ.filter fun m : Fin K ↦ awgnAccept n a' b η (p.1 m) p.2
  have hact : Measurable act := by
    intro S _
    rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.toFinite S).countable fun T _ ↦ ?_
    have hpre : act ⁻¹' {T} = ⋂ m : Fin K, if m ∈ T then S_acc m else (S_acc m)ᶜ := by
      ext p
      simp only [act, S_acc, mem_preimage, mem_singleton_iff, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_iInter]
      refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
      · by_cases hm : m ∈ T <;> simp [hm, h m]
      · have hm := h m; by_cases hmT : m ∈ T <;> simp_all
    rw [hpre]
    exact MeasurableSet.iInter fun m ↦ by by_cases hm : m ∈ T <;> simp [hm, hacc m, (hacc m).compl]
  have heq : (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦
      awgnDecode n K hK a' b η p.1 p.2) =
      (fun T : Finset (Fin K) ↦ if h : T.Nonempty then T.min' h else ⟨0, hK⟩) ∘ act := by
    ext p; dsimp only [Function.comp_apply]
    by_cases h : ∃ m : Fin K, awgnAccept n a' b η (p.1 m) p.2
    · have hne : (act p).Nonempty := Finset.filter_nonempty_iff.mpr (by simpa [act] using h)
      simp only [awgnDecode, act, h, hne, ↓reduceDIte]
    · have hn : ¬ (act p).Nonempty := by simpa [act, Finset.filter_nonempty_iff] using h
      simp only [awgnDecode, act, h, hn, ↓reduceDIte]
  rw [heq]; exact Measurable.of_discrete.comp hact

private lemma false_accept_other_le (n K : ℕ) {a' b η : ℝ} (ha' : 0 < a') (hb : 0 < b)
    {m m' : Fin K} (hne : m ≠ m') :
    ((randomCodebookMeasure n K a').prod (iidGaussian n b)).real
        {p | awgnAccept n a' b η (p.1 m') (p.1 m + p.2)} ≤
      Real.exp (-(n : ℝ) * (awgnChannelCapacity a' b - η)) := by
  let μP := (randomCodebookMeasure n K a').prod (iidGaussian n b)
  let E_acc : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {q | awgnAccept n a' b η q.1 q.2}
  have hE_acc_meas : MeasurableSet E_acc := measurableSet_awgnAccept n a' b η
  have hlaw : μP.map (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦ (p.1 m', p.1 m + p.2)) =
      (iidGaussian n a').prod (iidGaussian n (a' + b)) := by
    let g₁ : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) → ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) :=
      Prod.map (fun c : Fin K → (Fin n → ℝ) ↦ (c m', c m)) id
    let g₂ : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
      fun q ↦ (q.1.1, q.1.2 + q.2)
    have hg₁ : μP.map g₁ = ((iidGaussian n a').prod (iidGaussian n a')).prod (iidGaussian n b) := by
      dsimp [g₁, μP]
      rw [map_prodMap_measure _ _
        ((measurable_pi_apply m').prodMk (measurable_pi_apply m)) measurable_id,
        randomCodebookMeasure_map_pair n K a' hne, Measure.map_id]
    have hg₂ : (((iidGaussian n a').prod (iidGaussian n a')).prod (iidGaussian n b)).map g₂ =
        (iidGaussian n a').prod (iidGaussian n (a' + b)) := by
      let e_ass : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ≃ᵐ
          (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) := MeasurableEquiv.prodAssoc
      have hmp :=
        measurePreserving_prodAssoc (iidGaussian n a') (iidGaussian n a') (iidGaussian n b)
      rw [show g₂ = Prod.map id (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ w.1 + w.2) ∘ e_ass from rfl,
        ← Measure.map_map (by fun_prop) e_ass.measurable, hmp.map_eq,
        map_prodMap_measure _ _ measurable_id (by fun_prop), Measure.map_id, ← Measure.conv,
        iidGaussian_conv_iidGaussian n ha'.le hb.le]
    rw [show (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦ (p.1 m', p.1 m + p.2)) =
      g₂ ∘ g₁ from rfl, ← Measure.map_map (by fun_prop) (by fun_prop), hg₁, hg₂]
  have hE_acc_int : Integrable (E_acc.indicator (1 : ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ))
      ((iidGaussian n a').prod (iidGaussian n (a' + b))) :=
    (integrable_const (1 : ℝ)).indicator hE_acc_meas
  rw [show {p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) |
      awgnAccept n a' b η (p.1 m') (p.1 m + p.2)} =
      (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦ (p.1 m', p.1 m + p.2)) ⁻¹' E_acc from rfl,
    ← map_measureReal_apply (by fun_prop) hE_acc_meas, hlaw,
    ← integral_indicator_one hE_acc_meas, integral_prod_symm _ hE_acc_int]
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrable_const (Real.exp (-(n : ℝ) * (awgnChannelCapacity a' b - η))))
    (ae_of_all _ fun y ↦ ?_)).trans_eq (by simp)
  let S₁ : Set (Fin n → ℝ) := {x' | ∑ i : Fin n, (y i - x' i) ^ 2 ≤ (n : ℝ) * b * (1 + η)}
  let S₂ : Set (Fin n → ℝ) := {x' | (n : ℝ) * (a' + b) * (1 - η) ≤ ∑ i : Fin n, (y i) ^ 2}
  have hslice : (∫ x' : Fin n → ℝ, E_acc.indicator (fun _ ↦ (1 : ℝ)) (x', y) ∂iidGaussian n a') =
      (iidGaussian n a').real (S₁ ∩ S₂) := by
    rw [← integral_indicator_one ((measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le measurable_const (by fun_prop)))]
    congr 1 with x'
  dsimp only; rw [hslice]
  by_cases hy : (n : ℝ) * (a' + b) * (1 - η) ≤ ∑ i : Fin n, (y i) ^ 2
  · rw [show S₁ ∩ S₂ = S₁ by ext x'; simp [S₂, hy]]
    exact pairwise_error_prob_le n ha' hb hy
  · rw [show S₁ ∩ S₂ = ∅ by ext x'; simp [S₂, hy], measureReal_empty]
    exact Real.exp_nonneg _

/-- Ensemble upper bound on the expected codeword score (power-violation indicator plus AWGN
decoding error probability) under `randomCodebookMeasure`. -/
theorem expected_codeword_score_le (n K : ℕ) (hK : 0 < K) {a a' b η R : ℝ}
    (ha' : 0 < a') (haa' : a' < a) (hb : 0 < b) (hη0 : 0 < η) (_hη1 : η < 1)
    (hK_le : (K : ℝ) ≤ 4 * Real.exp ((n : ℝ) * R)) (m : Fin K) :
    ∫ c : Fin K → (Fin n → ℝ),
      ((if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) +
        (iidGaussian n b).real {z : Fin n → ℝ | awgnDecode n K hK a' b η c (c m + z) ≠ m})
      ∂randomCodebookMeasure n K a' ≤
      Real.exp (-(1 / 8 : ℝ) *
        (if a / a' - 1 ≤ 1 then (a / a' - 1) ^ 2 * (n : ℝ) else (a / a' - 1) * (n : ℝ))) +
      Real.exp (-(1 / 8 : ℝ) * (if η ≤ 1 then η ^ 2 * (n : ℝ) else η * (n : ℝ))) +
      Real.exp (-(1 / 8 : ℝ) * (if η ≤ 1 then η ^ 2 * (n : ℝ) else η * (n : ℝ))) +
      4 * Real.exp (-(n : ℝ) * (awgnChannelCapacity a' b - η - R)) := by
  let μC := randomCodebookMeasure n K a'
  let μZ := iidGaussian n b
  let μP := μC.prod μZ
  let E_pow : Set (Fin K → (Fin n → ℝ)) := {c | (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2}
  have hE_pow_meas : MeasurableSet E_pow := measurableSet_lt measurable_const (by fun_prop)
  have hpow_int : Integrable
      (fun c ↦ if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) μC := by
    rw [show (fun c : Fin K → (Fin n → ℝ) ↦
        if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) = E_pow.indicator 1 from by
      ext c; simp [E_pow, Set.indicator]]
    exact (integrable_const (1 : ℝ)).indicator hE_pow_meas
  let E_err : Set ((Fin K → (Fin n → ℝ)) × (Fin n → ℝ)) :=
    {p | awgnDecode n K hK a' b η p.1 (p.1 m + p.2) ≠ m}
  have hE_err_meas : MeasurableSet E_err := by
    have hmg : Measurable (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦
        (awgnDecode n K hK a' b η p.1 (p.1 m + p.2), m)) :=
      ((measurable_awgnDecode n K hK a' b η).comp (measurable_fst.prodMk
        ((measurable_pi_apply m |>.comp measurable_fst).add measurable_snd))).prodMk
        measurable_const
    exact hmg (Set.toFinite {q : Fin K × Fin K | q.1 ≠ q.2}).measurableSet
  have herr_eq : (fun c : Fin K → (Fin n → ℝ) ↦
      μZ.real {z : Fin n → ℝ | awgnDecode n K hK a' b η c (c m + z) ≠ m}) =
      fun c ↦ ∫ z : Fin n → ℝ, E_err.indicator (fun _ ↦ (1 : ℝ)) (c, z) ∂μZ := by
    ext c; symm
    exact (integral_indicator_one
      (hE_err_meas.preimage (measurable_const.prodMk measurable_id))).trans rfl
  have herr_int : Integrable (fun c ↦
      μZ.real {z : Fin n → ℝ | awgnDecode n K hK a' b η c (c m + z) ≠ m}) μC := by
    rw [herr_eq]; exact ((integrable_const (1 : ℝ)).indicator hE_err_meas).integral_prod_left
  rw [integral_add hpow_int herr_int]
  have hpow_le : (∫ c, (if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) ∂μC) ≤
      Real.exp (-(1 / 8 : ℝ) *
        (if a / a' - 1 ≤ 1 then (a / a' - 1) ^ 2 * (n : ℝ) else (a / a' - 1) * (n : ℝ))) := by
    have heq : (∫ c, (if (n : ℝ) * a < ∑ i : Fin n, (c m i) ^ 2 then (1 : ℝ) else 0) ∂μC) =
        μC.real E_pow := by rw [← integral_indicator_one hE_pow_meas]; congr 1 with c
    have hpre : E_pow = (fun c : Fin K → (Fin n → ℝ) ↦ c m) ⁻¹'
        {x : Fin n → ℝ | (n : ℝ) * (1 + (a / a' - 1)) * a' < ∑ i, (x i) ^ 2} := by
      ext c; simp only [E_pow, mem_ofPred_eq, mem_preimage]
      rw [show (n : ℝ) * (1 + (a / a' - 1)) * a' = (n : ℝ) * a by field_simp [ha'.ne']; ring]
    rw [heq, hpre, ← map_measureReal_apply (measurable_pi_apply m)
      (measurableSet_lt measurable_const (by fun_prop)), randomCodebookMeasure_map_eval]
    exact chiSq_upper_tail n ha' (sub_pos.mpr ((one_lt_div ha').mpr haa')).le
  have herr_le : (∫ c, μZ.real {z : Fin n → ℝ | awgnDecode n K hK a' b η c (c m + z) ≠ m} ∂μC) ≤
      Real.exp (-(1 / 8 : ℝ) * (if η ≤ 1 then η ^ 2 * (n : ℝ) else η * (n : ℝ))) +
      Real.exp (-(1 / 8 : ℝ) * (if η ≤ 1 then η ^ 2 * (n : ℝ) else η * (n : ℝ))) +
      4 * Real.exp (-(n : ℝ) * (awgnChannelCapacity a' b - η - R)) := by
    have hind : (∫ z, E_err.indicator (fun _ ↦ (1 : ℝ)) z ∂μP) = μP.real E_err :=
      integral_indicator_one hE_err_meas
    rw [herr_eq, ← integral_prod _ ((integrable_const (1 : ℝ)).indicator hE_err_meas), hind]
    let A₁ : Set ((Fin K → (Fin n → ℝ)) × (Fin n → ℝ)) :=
      {p | (n : ℝ) * b * (1 + η) < ∑ i : Fin n, (p.2 i) ^ 2}
    let A₂ : Set ((Fin K → (Fin n → ℝ)) × (Fin n → ℝ)) :=
      {p | ∑ i : Fin n, (p.1 m i + p.2 i) ^ 2 < (n : ℝ) * (a' + b) * (1 - η)}
    let B : Fin K → Set ((Fin K → (Fin n → ℝ)) × (Fin n → ℝ)) := fun m' ↦
      {p | awgnAccept n a' b η (p.1 m') (p.1 m + p.2)}
    have hsub : E_err ⊆ A₁ ∪ (A₂ ∪ ⋃ m' ∈ Finset.univ.erase m, B m') := by
      intro ⟨c, z⟩ hcz
      rcases awgnDecode_ne_imp n K hK a' b η c (c m + z) m hcz with hnacc | ⟨m', hm', hacc'⟩
      · rw [awgnAccept_def] at hnacc; simp only [Pi.add_apply, add_sub_cancel_left] at hnacc
        by_cases h1 : ∑ i : Fin n, (z i) ^ 2 ≤ (n : ℝ) * b * (1 + η)
        · right; left; simp only [A₂, mem_ofPred_eq]; by_contra! h2; exact hnacc ⟨h1, h2⟩
        · left; simp only [A₁, mem_ofPred_eq]; linarith
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨m', hm', hacc'⟩))
    have hA₁_le : μP.real A₁ ≤
        Real.exp (-(1 / 8 : ℝ) * (if η ≤ 1 then η ^ 2 * (n : ℝ) else η * (n : ℝ))) := by
      have hpre : A₁ = Prod.snd ⁻¹'
          {z : Fin n → ℝ | (n : ℝ) * (1 + η) * b < ∑ i : Fin n, (z i) ^ 2} := by
        ext p; simp only [A₁, mem_ofPred_eq, mem_preimage]; ring_nf
      rw [hpre, ← map_measureReal_apply measurable_snd
        (measurableSet_lt measurable_const (by fun_prop)), Measure.map_snd_prod,
        measure_univ, one_smul]
      exact chiSq_upper_tail n hb hη0.le
    have hA₂_le : μP.real A₂ ≤
        Real.exp (-(1 / 8 : ℝ) * (if η ≤ 1 then η ^ 2 * (n : ℝ) else η * (n : ℝ))) := by
      have hpre : A₂ = (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦ p.1 m + p.2) ⁻¹'
          {y : Fin n → ℝ | ∑ i : Fin n, (y i) ^ 2 < (n : ℝ) * (1 - η) * (a' + b)} := by
        ext p; simp only [A₂, mem_ofPred_eq, mem_preimage, Pi.add_apply]; ring_nf
      have hadd_m : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 + q.2) := by fun_prop
      have hlaw : μP.map (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦ p.1 m + p.2) =
          iidGaussian n (a' + b) := by
        rw [show (fun p : (Fin K → (Fin n → ℝ)) × (Fin n → ℝ) ↦ p.1 m + p.2) =
            (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 + q.2) ∘
              Prod.map (fun c : Fin K → (Fin n → ℝ) ↦ c m) id from rfl,
          ← Measure.map_map hadd_m ((measurable_pi_apply m).prodMap measurable_id),
          map_prodMap_measure _ _ (measurable_pi_apply m) measurable_id,
          randomCodebookMeasure_map_eval, Measure.map_id, ← Measure.conv,
          iidGaussian_conv_iidGaussian n ha'.le hb.le]
      rw [hpre, ← map_measureReal_apply (by fun_prop)
        (measurableSet_lt (by fun_prop) measurable_const), hlaw]
      exact chiSq_lower_tail n (by positivity) hη0.le
    have hunion1 := (measureReal_mono hsub (measure_ne_top μP _)).trans (measureReal_union_le A₁ _)
    have hunion2 := (measureReal_union_le (μ := μP) A₂ _).trans
      (add_le_add le_rfl (measureReal_biUnion_finset_le (μ := μP) (Finset.univ.erase m) B))
    have hsum_B : (∑ m' ∈ Finset.univ.erase m, μP.real (B m')) ≤
        4 * Real.exp (-(n : ℝ) * (awgnChannelCapacity a' b - η - R)) := by
      have hB1 : (∑ m' ∈ Finset.univ.erase m, μP.real (B m')) ≤
          (K : ℝ) * Real.exp (-(n : ℝ) * (awgnChannelCapacity a' b - η)) := by
        refine (Finset.sum_le_sum fun m' hm' ↦
          false_accept_other_le n K ha' hb (Finset.mem_erase.mp hm').1.symm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.univ.erase m).card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin K)
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      refine hB1.trans ((mul_le_mul_of_nonneg_right hK_le (Real.exp_nonneg _)).trans_eq ?_)
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  linarith

end Papers.arxiv_2111_06386

end
