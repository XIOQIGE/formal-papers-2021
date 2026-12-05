module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Deen Bastian, Grzegorz Rempala,
   Herschel Rabitz, "The Jacobi Theta Distribution", arXiv:2111.05336,
   https://arxiv.org/abs/2111.05336. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2111_05336.RandomMeasure

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Product Random Measures, Higher Moments, and Canonical Exponential Product Space

Product random measures, higher-moment expansions (`\eqref{eq:Nn}`, line 161), counterexample to
the product Laplace functional formula on line 161, and the canonical infinite-product unit
exponential space (`csch.tex`, Section 2, ``).

## Main declarations

- **Product random measures and higher-moment expansions**:
  `MeasureTheory.Measure.productRandomMeasure`, `MeasureTheory.Measure.piRandomMeasure`,
  `MeasureTheory.Measure.lintegral_productRandomMeasure_fixedAtomRandomMeasure`,
  `MeasureTheory.Measure.lintegral_piRandomMeasure_prod_eq_pow`,
  `MeasureTheory.Measure.lintegral_pow_tsum_fixedAtomRandomMeasure`,
  `MeasureTheory.Measure.integral_pow_tsum_fixedAtomRandomMeasure`,
  `ProbabilityTheory.exists_productRandomMeasure_laplaceFunctional_ne_prod`.
- **Canonical infinite-product exponential probability space**:
  `ProbabilityTheory.iidExpSpace`, `ProbabilityTheory.iidExpMeasure`,
  `ProbabilityTheory.iidExpCoord`, `ProbabilityTheory.isProbabilityMeasure_iidExpMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_iidExpMeasure_of_pos`,
  `ProbabilityTheory.iIndepFun_iidExpCoord`, `ProbabilityTheory.hasLaw_iidExpCoord`.

## Source correspondence

Anchored to `csch.tex` (Section 2, line 161, `\eqref{eq:Nn}`):

- `\eqref{eq:product}` and `\eqref{eq:Nn}`:
  `MeasureTheory.Measure.productRandomMeasure`, `MeasureTheory.Measure.piRandomMeasure`,
  `MeasureTheory.Measure.lintegral_productRandomMeasure_fixedAtomRandomMeasure`,
  `MeasureTheory.Measure.lintegral_piRandomMeasure_prod_eq_pow`,
  `MeasureTheory.Measure.lintegral_pow_tsum_fixedAtomRandomMeasure`,
  `MeasureTheory.Measure.integral_pow_tsum_fixedAtomRandomMeasure`.
- Line 161 product Laplace counterexample:
  `ProbabilityTheory.exists_productRandomMeasure_laplaceFunctional_ne_prod`.

## Source discrepancies

- **Line 161 (product Laplace functional)**: the unnumbered formula
  `E[exp (- Mf)] = ∏_{(x, y) ∈ D²} F_{xy}(f(x, y))` treats the weights `W_x W_y` as mutually
  independent across `(x, y) ∈ D²`. Because diagonal terms `W_x²` and off-diagonal terms
  `W_x W_y` share factors, the equality fails in general even for `D = Fin 2`, i.i.d.
  Bernoulli(`1/2`) weights, and `f ≡ 1`
  (`ProbabilityTheory.exists_productRandomMeasure_laplaceFunctional_ne_prod`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2111_05336

open Papers.arxiv_2111_05336.MeasureTheory.Measure

namespace MeasureTheory.Measure

/-! ### 1. Product random measures and higher-moment expansions -/

section ProductRandomMeasure

variable {Ω E ι : Type*} [MeasurableSpace E]

/-- Binary product random measure `ω ↦ (N ω).prod (N ω)` on `E × E`. -/
def productRandomMeasure (N : Ω → Measure E) (ω : Ω) : Measure (E × E) :=
  (N ω).prod (N ω)

/-- Defining identity for `MeasureTheory.Measure.productRandomMeasure`. -/
theorem productRandomMeasure_def (N : Ω → Measure E) (ω : Ω) :
    productRandomMeasure N ω = (N ω).prod (N ω) := rfl

/-- Evaluation formula for `productRandomMeasure` on a measurable rectangle `A ×ˢ B`. -/
@[simp, grind =]
theorem productRandomMeasure_apply_prod (N : Ω → Measure E) (ω : Ω)
    [SFinite (N ω)] (A B : Set E) :
    productRandomMeasure N ω (A ×ˢ B) = N ω A * N ω B :=
  Measure.prod_prod A B

/-- `n`-fold product random measure `ω ↦ Measure.pi fun _ : Fin n ↦ N ω` on `Fin n → E`. -/
def piRandomMeasure (n : ℕ) (N : Ω → Measure E) (ω : Ω) : Measure (Fin n → E) :=
  Measure.pi fun _ : Fin n ↦ N ω

/-- Defining identity for `MeasureTheory.Measure.piRandomMeasure`. -/
theorem piRandomMeasure_def (n : ℕ) (N : Ω → Measure E) (ω : Ω) :
    piRandomMeasure n N ω = Measure.pi fun _ : Fin n ↦ N ω := rfl

/-- Evaluation formula for `piRandomMeasure` on a measurable box `Set.univ.pi A` when each
realization `N ω` is sigma-finite. -/
@[simp, grind =]
theorem piRandomMeasure_apply_pi (n : ℕ) (N : Ω → Measure E) (ω : Ω)
    [SigmaFinite (N ω)] (A : Fin n → Set E) :
    piRandomMeasure n N ω (Set.univ.pi A) = ∏ k : Fin n, N ω (A k) :=
  Measure.pi_pi (fun _ : Fin n ↦ N ω) A

/-- Measurability of `productRandomMeasure (fixedAtomRandomMeasure d W)` when `ι` is countable
and each weight `W i` is measurable. -/
@[fun_prop]
theorem measurable_productRandomMeasure_fixedAtomRandomMeasure [MeasurableSpace Ω] [Countable ι]
    (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i)) :
    Measurable (productRandomMeasure (fixedAtomRandomMeasure d W)) := by
  have heq : productRandomMeasure (fixedAtomRandomMeasure d W) =
      fun ω ↦ Measure.sum fun p : ι × ι ↦
        (ENNReal.ofReal (W p.1 ω) * ENNReal.ofReal (W p.2 ω)) • Measure.dirac (d p.1, d p.2) := by
    funext ω
    rw [productRandomMeasure_def, fixedAtomRandomMeasure_def, Measure.prod_sum]
    refine congrArg Measure.sum (funext fun p ↦ ?_)
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.dirac_prod_dirac]
  rw [heq]
  exact TauCeti.MeasureTheory.measurable_sum_smul_dirac
    (g := fun p : ι × ι ↦ (d p.1, d p.2))
    fun p ↦ (hW p.1).ennreal_ofReal.mul (hW p.2).ennreal_ofReal

/-- Expansion of `∫⁻ p, f p ∂productRandomMeasure (fixedAtomRandomMeasure d W) ω` as a countable
sum over `ι × ι` (`\eqref{eq:product}`). -/
theorem lintegral_productRandomMeasure_fixedAtomRandomMeasure [Countable ι]
    (d : ι → E) (W : ι → Ω → ℝ) (ω : Ω) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂productRandomMeasure (fixedAtomRandomMeasure d W) ω =
      ∑' p : ι × ι, ENNReal.ofReal (W p.1 ω) * ENNReal.ofReal (W p.2 ω) * f (d p.1, d p.2) := by
  rw [productRandomMeasure_def, fixedAtomRandomMeasure_def, Measure.prod_sum, lintegral_sum_measure]
  refine tsum_congr fun p ↦ ?_
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.dirac_prod_dirac,
    lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hf]

/-- For a sigma-finite realization `N ω`, integrating the `n`-fold product test `x ↦ ∏ k, g (x k)`
against `piRandomMeasure n N ω` equals `(∫⁻ x, g x ∂N ω) ^ n`. -/
theorem lintegral_piRandomMeasure_prod_eq_pow (n : ℕ) (N : Ω → Measure E) (ω : Ω)
    [SigmaFinite (N ω)] {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Fin n → E, (∏ k : Fin n, g (x k)) ∂piRandomMeasure n N ω =
      (∫⁻ x, g x ∂N ω) ^ n := by
  rw [piRandomMeasure_def, TauCeti.lintegral_fintype_prod_eq_prod _ (fun _ ↦ hg),
    Finset.prod_const, Finset.card_fin]

/-- Fubini/Tonelli expansion of `(∫⁻ x, f x ∂fixedAtomRandomMeasure d W ω) ^ n` as a sum over
`Fin n → ι`. -/
theorem lintegral_pow_tsum_fixedAtomRandomMeasure [MeasurableSpace Ω] (P : Measure Ω)
    [Countable ι] (d : ι → E) {W : ι → Ω → ℝ} (hW : ∀ i, Measurable (W i))
    {f : E → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    ∫⁻ ω, (∫⁻ x, f x ∂fixedAtomRandomMeasure d W ω) ^ n ∂P =
      ∑' p : Fin n → ι,
        ∫⁻ ω, (∏ k : Fin n, ENNReal.ofReal (W (p k) ω) * f (d (p k))) ∂P := by
  have hpow (ω : Ω) :
      (∫⁻ x, f x ∂fixedAtomRandomMeasure d W ω) ^ n =
        ∑' p : Fin n → ι, ∏ k : Fin n, ENNReal.ofReal (W (p k) ω) * f (d (p k)) := by
    rw [lintegral_fixedAtomRandomMeasure d W ω hf]
    induction n with
    | zero =>
      simp
    | succ m ih =>
      have hmul_eq :
          (∑' p : Fin m → ι, ∏ k : Fin m, ENNReal.ofReal (W (p k) ω) * f (d (p k))) *
              (∑' i : ι, ENNReal.ofReal (W i ω) * f (d i)) =
            ∑' q : (Fin m → ι) × ι,
              (∏ k : Fin m, ENNReal.ofReal (W (q.1 k) ω) * f (d (q.1 k))) *
                (ENNReal.ofReal (W q.2 ω) * f (d q.2)) := by
        calc
          (∑' p : Fin m → ι, ∏ k : Fin m, ENNReal.ofReal (W (p k) ω) * f (d (p k))) *
              (∑' i : ι, ENNReal.ofReal (W i ω) * f (d i)) =
              ∑' p : Fin m → ι, (∏ k : Fin m, ENNReal.ofReal (W (p k) ω) * f (d (p k))) *
                (∑' i : ι, ENNReal.ofReal (W i ω) * f (d i)) := ENNReal.tsum_mul_right.symm
          _ = ∑' p : Fin m → ι, ∑' i : ι,
                (∏ k : Fin m, ENNReal.ofReal (W (p k) ω) * f (d (p k))) *
                  (ENNReal.ofReal (W i ω) * f (d i)) := by
                refine tsum_congr fun p ↦ ENNReal.tsum_mul_left.symm
          _ = ∑' q : (Fin m → ι) × ι,
                (∏ k : Fin m, ENNReal.ofReal (W (q.1 k) ω) * f (d (q.1 k))) *
                  (ENNReal.ofReal (W q.2 ω) * f (d q.2)) :=
                (tsum_prod' (f := fun q : (Fin m → ι) × ι ↦
                  (∏ k : Fin m, ENNReal.ofReal (W (q.1 k) ω) * f (d (q.1 k))) *
                    (ENNReal.ofReal (W q.2 ω) * f (d q.2)))).symm
      rw [pow_succ, ih, hmul_eq]
      let e : (Fin m → ι) × ι ≃ (Fin (m + 1) → ι) :=
        { toFun := fun q ↦ Fin.snoc q.1 q.2
          invFun := fun p ↦ (Fin.init p, p (Fin.last m))
          left_inv := fun q ↦ by
            ext k
            · simp [Fin.init_snoc]
            · simp [Fin.snoc_last]
          right_inv := fun p ↦ Fin.snoc_init_self p }
      rw [← e.tsum_eq]
      refine tsum_congr fun q ↦ ?_
      dsimp only [e]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
  simp_rw [hpow]
  refine lintegral_tsum fun p ↦ ?_
  exact (Finset.measurable_prod Finset.univ fun k _ ↦
    ((hW (p k)).ennreal_ofReal.mul_const _)).aemeasurable

private lemma pow_tsum_eq_tsum_pi {α : Type*} (a : α → ℝ)
    (ha : Summable fun i : α ↦ |a i|) (n : ℕ) :
    (∑' i : α, a i) ^ n = ∑' p : Fin n → α, ∏ k : Fin n, a (p k) ∧
      Summable fun p : Fin n → α ↦ |∏ k : Fin n, a (p k)| := by
  induction n with
  | zero =>
    refine ⟨?_, Summable.of_finite⟩
    simp
  | succ m ih =>
    rcases ih with ⟨ih_eq, ih_abs⟩
    let e : (Fin m → α) × α ≃ (Fin (m + 1) → α) :=
      { toFun := fun q ↦ Fin.snoc q.1 q.2
        invFun := fun p ↦ (Fin.init p, p (Fin.last m))
        left_inv := fun q ↦ by
          ext k
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun p ↦ Fin.snoc_init_self p }
    have h1_norm : Summable fun p : Fin m → α ↦ ‖∏ k : Fin m, a (p k)‖ := by
      simpa only [Real.norm_eq_abs] using ih_abs
    have h2_norm : Summable fun i : α ↦ ‖a i‖ := by
      simpa only [Real.norm_eq_abs] using ha
    have hprod_norm : Summable fun q : (Fin m → α) × α ↦
        ‖(∏ k : Fin m, a (q.1 k)) * a q.2‖ := by
      have hmul_norm : Summable fun q : (Fin m → α) × α ↦
          ‖∏ k : Fin m, a (q.1 k)‖ * ‖a q.2‖ :=
        (summable_mul_of_summable_norm h1_norm h2_norm).norm.congr fun q ↦ by
          simp [norm_mul]
      refine hmul_norm.congr fun q ↦ ?_
      rw [norm_mul]
    have hprod_abs : Summable fun q : (Fin m → α) × α ↦
        |(∏ k : Fin m, a (q.1 k)) * a q.2| := by
      simpa only [Real.norm_eq_abs] using hprod_norm
    have hprod_sum : Summable fun q : (Fin m → α) × α ↦ (∏ k : Fin m, a (q.1 k)) * a q.2 :=
      Summable.of_norm hprod_norm
    have hprod_pi_abs : Summable fun p : Fin (m + 1) → α ↦ |∏ k : Fin (m + 1), a (p k)| := by
      rw [← e.summable_iff]
      refine hprod_abs.congr fun q ↦ ?_
      simp [e, Fin.prod_univ_castSucc]
    refine ⟨?_, hprod_pi_abs⟩
    have hm_sum : Summable fun p : Fin m → α ↦ ∏ k : Fin m, a (p k) := Summable.of_norm h1_norm
    have ha_sum : Summable a := Summable.of_norm h2_norm
    rw [pow_succ, ih_eq, hm_sum.tsum_mul_tsum ha_sum hprod_sum, ← e.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp [e, Fin.prod_univ_castSucc]

omit [MeasurableSpace E] in
/-- Real `n`-th moment expansion (`\eqref{eq:Nn}`) for `Nf = ∑' i, W i ω * f (d i)` when
`∑' p : Fin n → ι, ∫ ω, ‖∏ k, W (p k) ω * f (d (p k))‖ ∂P` is summable. -/
theorem integral_pow_tsum_fixedAtomRandomMeasure [MeasurableSpace Ω] (P : Measure Ω)
    [Countable ι] (d : ι → E) {W : ι → Ω → ℝ} (_hW : ∀ i, Measurable (W i))
    (f : E → ℝ) (n : ℕ)
    (hs_term : ∀ p : Fin n → ι, Integrable (fun ω ↦ ∏ k : Fin n, W (p k) ω * f (d (p k))) P)
    (hs_sum : Summable fun p : Fin n → ι ↦ ∫ ω, ‖∏ k : Fin n, W (p k) ω * f (d (p k))‖ ∂P)
    (hs_ω : ∀ᵐ ω ∂P, Summable fun i : ι ↦ |W i ω * f (d i)|) :
    ∫ ω, (∑' i : ι, W i ω * f (d i)) ^ n ∂P =
      ∑' p : Fin n → ι, ∫ ω, (∏ k : Fin n, W (p k) ω) * (∏ k : Fin n, f (d (p k))) ∂P := by
  have hpow_ae :
      (fun ω ↦ (∑' i : ι, W i ω * f (d i)) ^ n) =ᵐ[P]
        fun ω ↦ ∑' p : Fin n → ι, ∏ k : Fin n, W (p k) ω * f (d (p k)) := by
    filter_upwards [hs_ω] with ω hω
    exact (pow_tsum_eq_tsum_pi (fun i ↦ W i ω * f (d i)) hω n).1
  rw [integral_congr_ae hpow_ae, ← integral_tsum_of_summable_integral_norm hs_term hs_sum]
  refine tsum_congr fun p ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  exact Finset.prod_mul_distrib

end ProductRandomMeasure

end MeasureTheory.Measure

namespace ProbabilityTheory

section ProductCounterexampleAndCanonicalExp

/-- Counterexample for line 161 (product Laplace functional):
for `D = Fin 2`, i.i.d. weights `W 0, W 1` taking values `0` and `1` with probability `1/2` each,
and `f ≡ 1`, the true product Laplace functional `E[exp (- M(1))] = (1 + 2 e⁻¹ + e⁻⁴) / 4` differs
strictly from the independent-factor formula `((1 + e⁻¹) / 2)² * ((3 + e⁻¹) / 4)²`. -/
theorem exists_productRandomMeasure_laplaceFunctional_ne_prod :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : Fin 2 → Ω → ℝ) (d : Fin 2 → Fin 2) (f : Fin 2 × Fin 2 → ℝ≥0∞),
      Function.Injective d ∧
      (∀ i, Measurable (W i)) ∧ iIndepFun W P ∧ (∀ i, ∀ᵐ ω ∂P, 0 ≤ W i ω) ∧
      Measurable f ∧
      P.laplaceFunctional (productRandomMeasure (fixedAtomRandomMeasure d W)) f ≠
        ∏' p : Fin 2 × Fin 2,
          ∫⁻ z : ℝ, (ENNReal.expNeg (ENNReal.ofReal z * f (d p.1, d p.2)) : ℝ≥0∞)
            ∂(P.map fun ω ↦ W p.1 ω * W p.2 ω) := by
  let Ω := Fin 2 → Bool
  let μB : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hμB_prob : IsProbabilityMeasure μB := by
    refine ⟨?_⟩
    simp [μB, ENNReal.inv_two_add_inv_two]
  let P : Measure Ω := Measure.pi fun _ : Fin 2 ↦ μB
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let W : Fin 2 → Ω → ℝ := fun i ω ↦ if ω i then 1 else 0
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦
    Measurable.ite (MeasurableSet.preimage (measurableSet_singleton true) (measurable_pi_apply i))
      measurable_const measurable_const
  have hW_indep : iIndepFun W P := by
    have hcoord : iIndepFun (fun i (ω : Ω) ↦ ω i) P :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact hcoord.comp (fun _ b ↦ if b then (1 : ℝ) else 0) fun _ ↦ Measurable.of_discrete
  have hW0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ W i ω := fun i ↦ ae_of_all _ fun ω ↦ by
    dsimp [W]
    split_ifs <;> norm_num
  let d : Fin 2 → Fin 2 := id
  let f : Fin 2 × Fin 2 → ℝ≥0∞ := fun _ ↦ 1
  have hf_meas : Measurable f := measurable_const
  have hP_single (ω : Ω) : P {ω} = ENNReal.ofReal (1 / 4) := by
    rw [Measure.pi_singleton]
    have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hval (i : Fin 2) : μB {ω i} = ENNReal.ofReal (1 / 2) := by
      rw [← hhalf]
      cases ω i <;> simp [μB]
    rw [Fin.prod_univ_two, hval 0, hval 1, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hlint_fin (g : Ω → ℝ≥0∞) : ∫⁻ ω, g ω ∂P = ENNReal.ofReal (1 / 4) * ∑ ω : Ω, g ω := by
    rw [lintegral_fintype]
    simp_rw [hP_single, mul_comm _ (ENNReal.ofReal (1 / 4)), ← Finset.mul_sum]
  have hexp_eval (x : ℝ) (hx : 0 ≤ x) :
      (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
    set xNN : ℝ≥0 := x.toNNReal
    have hxNN : ENNReal.ofReal x = (xNN : ℝ≥0∞) := rfl
    have hxreal : (xNN : ℝ) = x := Real.coe_toNNReal x hx
    rw [hxNN, ENNReal.expNeg_coe]
    change ((Real.toNNReal (Real.exp (-(xNN : ℝ))) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x))
    rw [hxreal]
    rfl
  let eB : Ω ≃ Bool × Bool :=
    { toFun := fun ω ↦ (ω 0, ω 1)
      invFun := fun q i ↦ if i = 0 then q.1 else q.2
      left_inv := fun ω ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun q ↦ by ext <;> rfl }
  have hLHS :
      P.laplaceFunctional (productRandomMeasure (fixedAtomRandomMeasure d W)) f =
        ENNReal.ofReal ((1 + 2 * Real.exp (-1) + Real.exp (-4)) / 4) := by
    rw [_root_.MeasureTheory.Measure.laplaceFunctional_def]
    have hterm (ω : Ω) :
        (ENNReal.expNeg (∫⁻ p, f p ∂productRandomMeasure
            (fixedAtomRandomMeasure d W) ω) : ℝ≥0∞) =
          ENNReal.ofReal (Real.exp (-((W 0 ω + W 1 ω) ^ 2))) := by
      rw [lintegral_productRandomMeasure_fixedAtomRandomMeasure d W ω hf_meas]
      simp only [f, mul_one, tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hsq : ENNReal.ofReal (W 0 ω) * ENNReal.ofReal (W 0 ω) +
            ENNReal.ofReal (W 0 ω) * ENNReal.ofReal (W 1 ω) +
            (ENNReal.ofReal (W 1 ω) * ENNReal.ofReal (W 0 ω) +
              ENNReal.ofReal (W 1 ω) * ENNReal.ofReal (W 1 ω)) =
          ENNReal.ofReal ((W 0 ω + W 1 ω) ^ 2) := by
        have hw0 : 0 ≤ W 0 ω := by dsimp [W]; split_ifs <;> norm_num
        have hw1 : 0 ≤ W 1 ω := by dsimp [W]; split_ifs <;> norm_num
        simp only [← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw1]
        rw [← ENNReal.ofReal_add (mul_nonneg hw0 hw0) (mul_nonneg hw0 hw1),
          ← ENNReal.ofReal_add (mul_nonneg hw1 hw0) (mul_nonneg hw1 hw1),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hw0 hw0) (mul_nonneg hw0 hw1))
            (add_nonneg (mul_nonneg hw1 hw0) (mul_nonneg hw1 hw1))]
        congr 1
        ring
      rw [hsq]
      exact hexp_eval _ (sq_nonneg _)
    simp_rw [hterm]
    rw [hlint_fin]
    have hsum_ω : (∑ ω : Ω, ENNReal.ofReal (Real.exp (-((W 0 ω + W 1 ω) ^ 2)))) =
        ENNReal.ofReal (1 + 2 * Real.exp (-1) + Real.exp (-4)) := by
      have hcongr (ω : Ω) :
          ENNReal.ofReal (Real.exp (-((W 0 ω + W 1 ω) ^ 2))) =
            ENNReal.ofReal (Real.exp (-(((if (eB ω).1 then (1 : ℝ) else 0) +
              (if (eB ω).2 then (1 : ℝ) else 0)) ^ 2))) := by
        simp [eB, W]
      simp_rw [hcongr]
      rw [Fintype.sum_equiv eB _ (fun q : Bool × Bool ↦
          ENNReal.ofReal (Real.exp (-(((if q.1 then (1 : ℝ) else 0) +
            (if q.2 then (1 : ℝ) else 0)) ^ 2)))) (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      norm_num
      ring
    rw [hsum_ω, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hRHS :
      (∏' p : Fin 2 × Fin 2,
          ∫⁻ z : ℝ, (ENNReal.expNeg (ENNReal.ofReal z * f (d p.1, d p.2)) : ℝ≥0∞)
            ∂(P.map fun ω ↦ W p.1 ω * W p.2 ω)) =
        ENNReal.ofReal (((1 + Real.exp (-1)) / 2) ^ 2 * ((3 + Real.exp (-1)) / 4) ^ 2) := by
    have hfac (p : Fin 2 × Fin 2) :
        ∫⁻ z : ℝ, (ENNReal.expNeg (ENNReal.ofReal z * f (d p.1, d p.2)) : ℝ≥0∞)
            ∂(P.map fun ω ↦ W p.1 ω * W p.2 ω) =
          ENNReal.ofReal (1 / 4) * ∑ ω : Ω, ENNReal.ofReal (Real.exp (-(W p.1 ω * W p.2 ω))) := by
      have hm_mul : Measurable fun ω : Ω ↦ W p.1 ω * W p.2 ω := (hW_meas p.1).mul (hW_meas p.2)
      rw [lintegral_map (by fun_prop) hm_mul, hlint_fin]
      congr 1
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hnn : 0 ≤ W p.1 ω * W p.2 ω := by dsimp [W]; split_ifs <;> norm_num
      simp only [f, mul_one]
      exact hexp_eval _ hnn
    have h00 :
        ∫⁻ z : ℝ, (ENNReal.expNeg (ENNReal.ofReal z * f (d 0, d 0)) : ℝ≥0∞)
            ∂(P.map fun ω ↦ W 0 ω * W 0 ω) = ENNReal.ofReal ((1 + Real.exp (-1)) / 2) := by
      rw [hfac (0, 0)]
      have hs : (∑ ω : Ω, ENNReal.ofReal (Real.exp (-(W 0 ω * W 0 ω)))) =
          ENNReal.ofReal (2 + 2 * Real.exp (-1)) := by
        have hcongr (ω : Ω) :
            ENNReal.ofReal (Real.exp (-(W 0 ω * W 0 ω))) =
              ENNReal.ofReal (Real.exp (-((if (eB ω).1 then (1 : ℝ) else 0) *
                (if (eB ω).1 then 1 else 0)))) := by
          simp [eB, W]
        simp_rw [hcongr]
        rw [Fintype.sum_equiv eB _ (fun q : Bool × Bool ↦
            ENNReal.ofReal (Real.exp (-((if q.1 then (1 : ℝ) else 0) *
              (if q.1 then 1 else 0))))) (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        norm_num
        ring
      rw [hs, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have h11 :
        ∫⁻ z : ℝ, (ENNReal.expNeg (ENNReal.ofReal z * f (d 1, d 1)) : ℝ≥0∞)
            ∂(P.map fun ω ↦ W 1 ω * W 1 ω) = ENNReal.ofReal ((1 + Real.exp (-1)) / 2) := by
      rw [hfac (1, 1)]
      have hs : (∑ ω : Ω, ENNReal.ofReal (Real.exp (-(W 1 ω * W 1 ω)))) =
          ENNReal.ofReal (2 + 2 * Real.exp (-1)) := by
        have hcongr (ω : Ω) :
            ENNReal.ofReal (Real.exp (-(W 1 ω * W 1 ω))) =
              ENNReal.ofReal (Real.exp (-((if (eB ω).2 then (1 : ℝ) else 0) *
                (if (eB ω).2 then 1 else 0)))) := by
          simp [eB, W]
        simp_rw [hcongr]
        rw [Fintype.sum_equiv eB _ (fun q : Bool × Bool ↦
            ENNReal.ofReal (Real.exp (-((if q.2 then (1 : ℝ) else 0) *
              (if q.2 then 1 else 0))))) (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        norm_num
        ring
      rw [hs, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have h01 :
        ∫⁻ z : ℝ, (ENNReal.expNeg (ENNReal.ofReal z * f (d 0, d 1)) : ℝ≥0∞)
            ∂(P.map fun ω ↦ W 0 ω * W 1 ω) = ENNReal.ofReal ((3 + Real.exp (-1)) / 4) := by
      rw [hfac (0, 1)]
      have hs : (∑ ω : Ω, ENNReal.ofReal (Real.exp (-(W 0 ω * W 1 ω)))) =
          ENNReal.ofReal (3 + Real.exp (-1)) := by
        have hcongr (ω : Ω) :
            ENNReal.ofReal (Real.exp (-(W 0 ω * W 1 ω))) =
              ENNReal.ofReal (Real.exp (-((if (eB ω).1 then (1 : ℝ) else 0) *
                (if (eB ω).2 then 1 else 0)))) := by
          simp [eB, W]
        simp_rw [hcongr]
        rw [Fintype.sum_equiv eB _ (fun q : Bool × Bool ↦
            ENNReal.ofReal (Real.exp (-((if q.1 then (1 : ℝ) else 0) *
              (if q.2 then 1 else 0))))) (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        norm_num
        ring
      rw [hs, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have h10 :
        ∫⁻ z : ℝ, (ENNReal.expNeg (ENNReal.ofReal z * f (d 1, d 0)) : ℝ≥0∞)
            ∂(P.map fun ω ↦ W 1 ω * W 0 ω) = ENNReal.ofReal ((3 + Real.exp (-1)) / 4) := by
      simpa only [mul_comm] using h01
    rw [tprod_fintype, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two, h00, h01, h10, h11]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨Ω, inferInstance, P, hP_prob, W, d, f, Function.injective_id, hW_meas, hW_indep, hW0,
    hf_meas, ?_⟩
  rw [hLHS, hRHS]
  intro heq
  have heq_real : (1 + 2 * Real.exp (-1) + Real.exp (-4)) / 4 =
      ((1 + Real.exp (-1)) / 2) ^ 2 * ((3 + Real.exp (-1)) / 4) ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp heq
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; linarith)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp4 : Real.exp (-4) = Real.exp (-1) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp4] at heq_real
  set t := Real.exp (-1)
  have hdiff : 64 * ((1 + 2 * t + t ^ 4) / 4 - ((1 + t) / 2) ^ 2 * ((3 + t) / 4) ^ 2) =
      7 + 8 * t - 22 * t ^ 2 - 8 * t ^ 3 + 15 * t ^ 4 := by ring
  have hpos_poly : 0 < 7 + 8 * t - 22 * t ^ 2 - 8 * t ^ 3 + 15 * t ^ 4 := by
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  nlinarith

/-! ### 4. Canonical infinite-product exponential probability space -/

/-- Canonical sample space `ℕ → ℝ` for an i.i.d. sequence of exponential random variables. -/
abbrev iidExpSpace : Type := ℕ → ℝ

/-- Canonical infinite-product measure of i.i.d. exponential random variables of rate `r` on
`ℕ → ℝ`. -/
def iidExpMeasure (r : ℝ) : Measure iidExpSpace :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure r

/-- Defining identity for `ProbabilityTheory.iidExpMeasure`. -/
theorem iidExpMeasure_def (r : ℝ) :
    iidExpMeasure r = Measure.infinitePi fun _ : ℕ ↦ expMeasure r := rfl

/-- Coordinate projection `ω ↦ ω k` on `iidExpSpace`. -/
def iidExpCoord (k : ℕ) (ω : iidExpSpace) : ℝ := ω k

/-- Defining identity for `ProbabilityTheory.iidExpCoord`. -/
theorem iidExpCoord_def (k : ℕ) (ω : iidExpSpace) :
    iidExpCoord k ω = ω k := rfl

/-- Evaluation lemma for `ProbabilityTheory.iidExpCoord`. -/
@[simp, grind =]
theorem iidExpCoord_apply (k : ℕ) (ω : iidExpSpace) :
    iidExpCoord k ω = ω k := rfl

/-- Measurability of `ProbabilityTheory.iidExpCoord k`. -/
@[fun_prop]
theorem measurable_iidExpCoord (k : ℕ) : Measurable (iidExpCoord k) :=
  measurable_pi_apply k

/-- For `0 < r`, `iidExpMeasure r` is a probability measure. -/
instance isProbabilityMeasure_iidExpMeasure (r : ℝ) [Fact (0 < r)] :
    IsProbabilityMeasure (iidExpMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure Fact.out
  rw [iidExpMeasure_def]
  infer_instance

/-- For `0 < r`, `iidExpMeasure r` is a probability measure (explicit positivity hypothesis). -/
theorem isProbabilityMeasure_iidExpMeasure_of_pos {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (iidExpMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [iidExpMeasure_def]
  infer_instance

/-- For `0 < r`, the coordinate projections `iidExpCoord` are mutually independent under
`iidExpMeasure r`. -/
theorem iIndepFun_iidExpCoord {r : ℝ} (hr : 0 < r) :
    iIndepFun iidExpCoord (iidExpMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [iidExpMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- For `0 < r`, every coordinate `iidExpCoord k` has law `expMeasure r` under `iidExpMeasure r`. -/
theorem hasLaw_iidExpCoord {r : ℝ} (hr : 0 < r) (k : ℕ) :
    HasLaw (iidExpCoord k) (expMeasure r) (iidExpMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [iidExpMeasure_def]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure r) k).hasLaw

end ProductCounterexampleAndCanonicalExp

end ProbabilityTheory

end Papers.arxiv_2111_05336

