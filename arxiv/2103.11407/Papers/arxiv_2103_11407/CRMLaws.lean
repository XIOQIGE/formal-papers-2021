module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.RandomMeasure.CoxProcess
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Distributions.Poisson.Laplace
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Canonical Completely Random Measures, Subordinator Laws, and Extended Fixed-Atom Measures

Foundational completely random measure (CRM), subordinator, and extended fixed-atom laws on
`Measure X` and `ℝ≥0∞`, together with the Giry-measurable finite-base CRM Markov kernel
`crmKernel` and shared measure-theoretic and Laplace-transform helper lemmas.

## Main declarations

- Shared measure-theoretic and Laplace helpers: `sigmaFinite_compProd_of_isMarkovKernel`,
  `measure_ennreal_eq_of_forall_laplace_eq`, `lintegral_pi_prod_of_isProbabilityMeasure`,
  `lintegral_expNeg_tsum_infinitePi`, `measurable_expNeg_mul_nnreal`,
  `measurable_one_sub_expNeg_mul`, `lintegral_poissonMark_expNeg`,
  `lintegral_poisson_real_singleton`, `multinomial_coe_eq_div`.
- Canonical CRM laws and Giry-measurable kernel: `crmLaw`, `isProbabilityMeasure_crmLaw`,
  `isCompletelyRandomMeasure_crmLaw`, `crmLaplaceFunctional`, `laplaceFunctional_crmLaw`,
  `laplaceFunctional_crmLaw_eq`, `crmKernel`, `isMarkovKernel_crmKernel`,
  `crmKernel_apply_of_isFiniteMeasure`.
- Subordinator marginal laws: `subordinatorLaw`, `isProbabilityMeasure_subordinatorLaw`,
  `laplace_subordinatorLaw`, `subordinatorLaw_eq_map_lintegral_poissonLaw`,
  `subordinatorLaw_zero`, `subordinatorLaw_add`, `ae_lt_top_subordinatorLaw`,
  `subordinatorLawNNReal`, `map_coe_subordinatorLawNNReal`, `laplace_subordinatorLawNNReal`,
  `measurable_subordinatorLaw`, `crmLaw_map_univ_eq_subordinatorLaw`, `crmLaw_map_univ_lt_top`,
  `ae_isFiniteMeasure_crmLaw`.
- Extended fixed-atom random measures: `fixedAtomMeasureENNReal`,
  `fixedAtomMeasureENNReal_apply`, `lintegral_fixedAtomMeasureENNReal`,
  `measurable_fixedAtomMeasureENNReal`, `fixedAtomLawENNReal`,
  `isProbabilityMeasure_fixedAtomLawENNReal`, `laplaceFunctional_fixedAtomLawENNReal`.

## Source correspondence

Formalizes Sections 1.2 and 2.1 (``, ``) of
`arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`), together with the Giry-measurable
finite-base CRM Markov kernel `crmKernel` and shared measure-theoretic helpers.

## Formalization notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

/-! ### Shared Measure-Theoretic and Laplace Helpers -/

/-- The composition-product of a `σ`-finite measure and a Markov kernel is `σ`-finite. -/
theorem sigmaFinite_compProd_of_isMarkovKernel {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [SigmaFinite μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    SigmaFinite (μ ⊗ₘ κ) := by
  refine ⟨⟨⟨fun n ↦ spanningSets μ n ×ˢ Set.univ, fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [Measure.compProd_apply_prod (measurableSet_spanningSets μ n) MeasurableSet.univ]
    simp only [measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
    exact measure_spanningSets_lt_top μ n
  · ext ⟨x, y⟩; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
    exact mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial)

/-- Two finite measures on `ℝ≥0∞` with equal Laplace transforms at every `u : ℝ≥0∞` are equal. -/
theorem measure_ennreal_eq_of_forall_laplace_eq {μ ν : Measure ℝ≥0∞}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ u : ℝ≥0∞, ∫⁻ v, (ENNReal.expNeg (u * v) : ℝ≥0∞) ∂μ =
      ∫⁻ v, (ENNReal.expNeg (u * v) : ℝ≥0∞) ∂ν) : μ = ν := by
  let e : ℝ≥0∞ ≃ᵐ (Unit → ℝ≥0∞) := (MeasurableEquiv.funUnique Unit ℝ≥0∞).symm
  refine e.measurableEmbedding.map_injective ?_
  refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun n ↦ ?_
  have hm : Measurable fun x : Unit → ℝ≥0∞ ↦ ∏ i, EReal.exp (-(x i : EReal)) ^ n i := by
    fun_prop
  rw [lintegral_map hm e.measurable, lintegral_map hm e.measurable]
  have hpt (v : ℝ≥0∞) : ∏ i : Unit, EReal.exp (-(e v i : EReal)) ^ n i =
      (ENNReal.expNeg ((n () : ℝ≥0∞) * v) : ℝ≥0∞) := by
    simp only [Fintype.prod_unique, PUnit.default_eq_unit, e,
      MeasurableEquiv.funUnique_symm_apply, uniqueElim_const, mul_comm _ v,
      ENNReal.expNeg_mul_natCast, ENNReal.coe_pow, ENNReal.coe_expNeg]
  simp_rw [hpt]; exact h (n ())

/-- Lebesgue integral of a coordinatewise product over a finite product of probability measures
factors as the product of the coordinate integrals. -/
theorem lintegral_pi_prod_of_isProbabilityMeasure {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {g : ∀ i, α i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, g i y ∂μ i := by
  have hind : iIndepFun (fun i (x : ∀ j, α j) ↦ g i (x i)) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := g) fun i ↦ (hg i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    fun i ↦ (hg i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦ (measurePreserving_eval μ i).lintegral_comp (hg i)

/-- For a countable family of probability measures, the expectation of `exp (-∑' i, g i (x i))`
under `Measure.infinitePi ν` equals the infinite product of marginal expectations. -/
theorem lintegral_expNeg_tsum_infinitePi {ι : Type*} [Countable ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (ν : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (ν i)] {g : ∀ i, α i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, (ENNReal.expNeg (∑' i, g i (x i)) : ℝ≥0∞) ∂Measure.infinitePi ν =
      ∏' i, ∫⁻ y, (ENNReal.expNeg (g i y) : ℝ≥0∞) ∂ν i := by
  have hind : iIndepFun (fun i (x : ∀ j, α j) ↦ g i (x i) • Measure.dirac ())
      (Measure.infinitePi ν) :=
    iIndepFun_infinitePi (P := ν) (X := fun i y ↦ g i y • Measure.dirac ())
      fun i ↦ (hg i).smul_measure (Measure.dirac ())
  have hsum := hind.laplaceFunctional_sum (f := fun _ : Unit ↦ (1 : ℝ≥0∞))
    (fun i ↦ ((hg i).comp (measurable_pi_apply i)).smul_measure (Measure.dirac ()))
    measurable_const
  simp only [Measure.laplaceFunctional_def, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_dirac' () measurable_const, smul_eq_mul, mul_one] at hsum
  rw [hsum]
  exact tprod_congr fun i ↦ (measurePreserving_eval_infinitePi ν i).lintegral_comp
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp (hg i)))

/-- Measurability of `s ↦ exp (-(s * u))` on `ℝ≥0` for any `u : ℝ≥0∞`. -/
theorem measurable_expNeg_mul_nnreal (u : ℝ≥0∞) :
    Measurable fun s : ℝ≥0 ↦ (ENNReal.expNeg ((s : ℝ≥0∞) * u) : ℝ≥0∞) :=
  measurable_coe_nnreal_ennreal.comp
    (ENNReal.measurable_expNeg.comp (measurable_coe_nnreal_ennreal.mul_const u))

/-- Joint measurability of `(x, s) ↦ 1 - exp (-(s * f x))` on `X × ℝ≥0` for measurable `f`. -/
theorem measurable_one_sub_expNeg_mul {X : Type*} [MeasurableSpace X]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : X × ℝ≥0 ↦ 1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f p.1) : ℝ≥0∞) :=
  measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
    ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul (hf.comp measurable_fst))))

/-- Laplace transform of a `ℕ → ℝ≥0`-cast Poisson mark with rate `r * s` at `u : ℝ≥0∞`. -/
theorem lintegral_poissonMark_expNeg (r s : ℝ≥0) (u : ℝ≥0∞) :
    ∫⁻ a, (ENNReal.expNeg ((a : ℝ≥0∞) * u) : ℝ≥0∞)
        ∂((poissonMeasure (r * s)).map (Nat.cast : ℕ → ℝ≥0)) =
      (ENNReal.expNeg ((s : ℝ≥0∞) * ((r : ℝ≥0∞) * (1 - (ENNReal.expNeg u : ℝ≥0∞)))) :
        ℝ≥0∞) := by
  rw [lintegral_map (measurable_expNeg_mul_nnreal u) Measurable.of_discrete]
  have hcomm (n : ℕ) : (((n : ℝ≥0) : ℝ≥0∞) * u) = u * (n : ℝ≥0∞) := by
    rw [ENNReal.coe_natCast, mul_comm]
  simp_rw [hcomm]
  rw [lintegral_expNeg_mul_natCast_poissonMeasure, ENNReal.coe_mul, mul_comm (r : ℝ≥0∞) s,
    mul_assoc]

/-- Real-valued expectation of the Poisson singleton probability `(poissonMeasure (c * σ)) {m}`
against any measure `ρ` on `ℝ≥0`. -/
theorem lintegral_poisson_real_singleton (ρ : Measure ℝ≥0) (c : ℝ≥0) (m : ℕ) :
    (∫⁻ σ, poissonMeasure (c * σ) {m} ∂ρ).toReal =
      (∫ σ, ((c * σ : ℝ≥0) : ℝ) ^ m * Real.exp (-((c * σ : ℝ≥0) : ℝ)) ∂ρ) /
        (m.factorial : ℝ) := by
  have hmP : Measurable fun σ : ℝ≥0 ↦ poissonMeasure (c * σ) {m} :=
    (Measure.measurable_coe (measurableSet_singleton m)).comp
      (TauCeti.Probability.measurable_poissonMeasure.comp (measurable_const.mul measurable_id))
  rw [← integral_toReal hmP.aemeasurable (ae_of_all _ fun σ ↦
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_lt ENNReal.one_lt_top)]
  have hpt (σ : ℝ≥0) : (poissonMeasure (c * σ) {m}).toReal =
      ((c * σ : ℝ≥0) : ℝ) ^ m * Real.exp (-((c * σ : ℝ≥0) : ℝ)) / (m.factorial : ℝ) := by
    rw [← measureReal_def, poissonMeasure_real_singleton]; ring
  simp_rw [hpt, integral_div]

/-- Multinomial coefficient `(Nat.multinomial Finset.univ k : ℝ)` written as a factorial ratio. -/
theorem multinomial_coe_eq_div {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    (Nat.multinomial Finset.univ k : ℝ) =
      ((∑ i, k i).factorial : ℝ) / ∏ i, ((k i).factorial : ℝ) := by
  have hspec : (Nat.multinomial Finset.univ k : ℝ) * ∏ i, ((k i).factorial : ℝ) =
      ((∑ i, k i).factorial : ℝ) := by
    rw [mul_comm]; exact_mod_cast Nat.multinomial_spec Finset.univ k
  exact eq_div_of_mul_eq (by positivity) hspec

/-! ### Section 1: Canonical CRM, Subordinator, and Extended Fixed-Atom Laws -/

section CanonicalCRM
variable {X : Type*} [MeasurableSpace X]

/-- Canonical homogeneous completely random measure (CRM) law on `Measure X` with Lévy jump
measure `ν` on `ℝ≥0` and base measure `B` on `X`. -/
def crmLaw (ν : Measure ℝ≥0) [SigmaFinite ν] (B : Measure X) [SigmaFinite B] :
    Measure (Measure X) :=
  (B.prod ν).poissonLaw.map (Measure.levyItoJumpMeasure 0)

/-- Defining equation for `Papers.arxiv_2103_11407.crmLaw`. -/
theorem crmLaw_def (ν : Measure ℝ≥0) [SigmaFinite ν] (B : Measure X) [SigmaFinite B] :
    crmLaw ν B = (B.prod ν).poissonLaw.map (Measure.levyItoJumpMeasure 0) := (rfl)

/-- Every canonical CRM law is a probability measure on `Measure X`. -/
instance isProbabilityMeasure_crmLaw (ν : Measure ℝ≥0) [SigmaFinite ν]
    (B : Measure X) [SigmaFinite B] : IsProbabilityMeasure (crmLaw ν B) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measure.measurable_levyItoJumpMeasure 0).aemeasurable).mpr inferInstance

/-- The canonical identity random measure under `crmLaw ν B` is completely random. -/
theorem isCompletelyRandomMeasure_crmLaw (ν : Measure ℝ≥0) [SigmaFinite ν]
    (B : Measure X) [SigmaFinite B] : IsCompletelyRandomMeasure (crmLaw ν B) id :=
  ((isPoissonRandomMeasure_poissonLaw (B.prod ν)).isCompletelyRandomMeasure_levyItoJumpMeasure
    0).of_identDistrib measurable_id
    ⟨(Measure.measurable_levyItoJumpMeasure 0).aemeasurable, measurable_id.aemeasurable, by
      rw [crmLaw_def, Measure.map_id]; rfl⟩

/-- Lévy–Khintchine Laplace functional expression associated to jump measure `ν` and base measure
`B`, defined for arbitrary `B : Measure X`. -/
def crmLaplaceFunctional (ν : Measure ℝ≥0) (B : Measure X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.expNeg (∫⁻ x, ∫⁻ s,
    (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * f x) : ℝ≥0∞)) ∂ν ∂B) : ℝ≥0∞)

/-- Defining equation for `Papers.arxiv_2103_11407.crmLaplaceFunctional`. -/
theorem crmLaplaceFunctional_def (ν : Measure ℝ≥0) (B : Measure X) (f : X → ℝ≥0∞) :
    crmLaplaceFunctional ν B f =
      (ENNReal.expNeg (∫⁻ x, ∫⁻ s,
        (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * f x) : ℝ≥0∞)) ∂ν ∂B) : ℝ≥0∞) := (rfl)

/-- **Lévy–Khintchine Laplace functional** of `crmLaw ν B` for measurable `f : X → ℝ≥0∞`. -/
theorem laplaceFunctional_crmLaw (ν : Measure ℝ≥0) [SigmaFinite ν]
    (B : Measure X) [SigmaFinite B] {f : X → ℝ≥0∞} (hf : Measurable f) :
    (crmLaw ν B).laplaceFunctional id f =
      (ENNReal.expNeg (∫⁻ x, ∫⁻ s,
        (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * f x) : ℝ≥0∞)) ∂ν ∂B) : ℝ≥0∞) := by
  rw [crmLaw_def, Measure.laplaceFunctional_map _ (Measure.measurable_levyItoJumpMeasure 0)
    measurable_id hf]
  have hL := (isPoissonRandomMeasure_poissonLaw (B.prod ν)).laplaceFunctional_levyItoJumpMeasure
    0 hf
  rw [lintegral_zero_measure, zero_add,
    lintegral_prod _ (measurable_one_sub_expNeg_mul hf).aemeasurable] at hL
  exact hL

/-- For `σ`-finite `ν` and `B`, `crmLaplaceFunctional ν B f` matches the Laplace functional. -/
theorem laplaceFunctional_crmLaw_eq (ν : Measure ℝ≥0) [SigmaFinite ν]
    (B : Measure X) [SigmaFinite B] {f : X → ℝ≥0∞} (hf : Measurable f) :
    (crmLaw ν B).laplaceFunctional id f = crmLaplaceFunctional ν B f :=
  laplaceFunctional_crmLaw ν B hf

/-- Canonical Giry-measurable finite-base CRM Markov kernel on `Measure X` for a `σ`-finite
Lévy measure `ν` on `ℝ≥0`, agreeing with `crmLaw ν B` on finite base measures `B` and defaulting
to `crmLaw ν 0` outside finite measures. -/
def crmKernel (ν : Measure ℝ≥0) [SigmaFinite ν] : Kernel (Measure X) (Measure X) where
  toFun B :=
    let BF : FiniteMeasure X :=
      @dite _ (IsFiniteMeasure B) (Classical.propDecidable _) (fun hB ↦ ⟨B, hB⟩) (fun _ ↦ 0)
    (Measure.infinitePi fun n : ℕ ↦
        ((BF : Measure X).prod (ν.poissonPiece n)).finitePoissonLawOf).map
      fun N : ℕ → Measure (X × ℝ≥0) ↦ Measure.levyItoJumpMeasure 0 (Measure.sum N)
  measurable' := by
    classical
    let toFin : Measure X → FiniteMeasure X :=
      fun B ↦ @dite _ (IsFiniteMeasure B) (Classical.propDecidable _)
        (fun hB ↦ ⟨B, hB⟩) (fun _ ↦ 0)
    have htoFin_coe : (fun B : Measure X ↦ (toFin B).val) =
        fun B ↦ if IsFiniteMeasure B then B else 0 := by
      funext B; by_cases hB : IsFiniteMeasure B <;> simp [toFin, hB]
    have htoFin_val : Measurable fun B : Measure X ↦ (toFin B).val := by
      rw [htoFin_coe]
      exact Measurable.ite FiniteMeasure.measurableSet_isFiniteMeasure
        measurable_id measurable_const
    have htoFin : Measurable toFin := htoFin_val.subtype_mk
    let piece (n : ℕ) : FiniteMeasure ℝ≥0 := ⟨ν.poissonPiece n, inferInstance⟩
    let pieceLaw (n : ℕ) (B : Measure X) : ProbabilityMeasure (Measure (X × ℝ≥0)) :=
      ⟨((toFin B : Measure X).prod (ν.poissonPiece n)).finitePoissonLawOf, inferInstance⟩
    have hpieceLaw (n : ℕ) : Measurable (pieceLaw n) := by
      refine Measurable.subtype_mk ?_
      have hprod : Measurable fun B : Measure X ↦
          (toFin B : Measure X).prod (ν.poissonPiece n) :=
        FiniteMeasure.measurable_fun_prod.comp (htoFin.prodMk (measurable_const (a := piece n)))
      exact Measure.measurable_finitePoissonLawOf.comp hprod
    have hpi : Measurable fun B : Measure X ↦
        Measure.infinitePi fun n : ℕ ↦ (pieceLaw n B : Measure (Measure (X × ℝ≥0))) :=
      TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval hpieceLaw)
    have hjump : Measurable fun N : ℕ → Measure (X × ℝ≥0) ↦
        Measure.levyItoJumpMeasure (0 : Measure X) (Measure.sum N) :=
      (Measure.measurable_levyItoJumpMeasure 0).comp Measure.measurable_sum
    exact (Measure.measurable_map _ hjump).comp hpi

private lemma crmKernel_eq_crmLaw_of_finite (ν : Measure ℝ≥0) [SigmaFinite ν]
    (B : Measure X) [IsFiniteMeasure B] :
    (Measure.infinitePi fun n : ℕ ↦ (B.prod (ν.poissonPiece n)).finitePoissonLawOf).map
        (fun N : ℕ → Measure (X × ℝ≥0) ↦ Measure.levyItoJumpMeasure 0 (Measure.sum N)) =
      crmLaw ν B := by
  let P : Measure (ℕ → Measure (X × ℝ≥0)) :=
    Measure.infinitePi fun n : ℕ ↦ (B.prod (ν.poissonPiece n)).finitePoissonLawOf
  have hsum_eq : P.map Measure.sum = (B.prod ν).poissonLaw := by
    have hid : (B.prod ν).poissonLaw = (B.prod ν).poissonLaw.map id := Measure.map_id.symm
    rw [hid]
    refine Measure.map_eq_of_laplaceFunctional_eq Measure.measurable_sum.aemeasurable
      measurable_id.aemeasurable fun g hg ↦ ?_
    have hL (n : ℕ) :
        P.laplaceFunctional (fun N ↦ N n) g =
          (ENNReal.expNeg (∫⁻ p, 1 - (ENNReal.expNeg (g p) : ℝ≥0∞)
            ∂B.prod (ν.poissonPiece n)) : ℝ≥0∞) := by
      calc P.laplaceFunctional (fun N ↦ N n) g
          = ((B.prod (ν.poissonPiece n)).finitePoissonLawOf).laplaceFunctional id g := by
            simpa only [Measure.laplaceFunctional_def, Function.comp_apply, id_eq] using
              (measurePreserving_eval_infinitePi
                (fun k : ℕ ↦ (B.prod (ν.poissonPiece k)).finitePoissonLawOf) n).lintegral_comp
                (Measure.measurable_expNeg_lintegral measurable_id hg)
        _ = _ := Measure.laplaceFunctional_finitePoissonLawOf _ hg
    have hsum :=
      (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
        (fun n ↦ measurable_pi_apply n) hg hL
    change P.laplaceFunctional Measure.sum g = _ at hsum
    rw [hsum, Measure.laplaceFunctional_poissonLaw _ hg]
    congr 2
    have hh : Measurable fun p : X × ℝ≥0 ↦ 1 - (ENNReal.expNeg (g p) : ℝ≥0∞) := by fun_prop
    rw [lintegral_sum_measure]
    have hprod (n : ℕ) :
        ∫⁻ p, 1 - (ENNReal.expNeg (g p) : ℝ≥0∞) ∂B.prod (ν.poissonPiece n) =
          ∫⁻ x, ∫⁻ s, 1 - (ENNReal.expNeg (g (x, s)) : ℝ≥0∞) ∂ν.poissonPiece n ∂B :=
      lintegral_prod _ hh.aemeasurable
    simp_rw [hprod]
    rw [← lintegral_tsum fun n ↦ (hh.lintegral_prod_right').aemeasurable]
    have hinner (x : X) :
        ∑' n, ∫⁻ s, 1 - (ENNReal.expNeg (g (x, s)) : ℝ≥0∞) ∂ν.poissonPiece n =
          ∫⁻ s, 1 - (ENNReal.expNeg (g (x, s)) : ℝ≥0∞) ∂ν := by
      rw [← lintegral_sum_measure, Measure.sum_poissonPiece]
    simp_rw [hinner, ← lintegral_prod _ hh.aemeasurable]
  rw [crmLaw_def, ← hsum_eq,
    Measure.map_map (Measure.measurable_levyItoJumpMeasure 0) Measure.measurable_sum]
  rfl

/-- On every finite base measure `B`, `crmKernel ν B` agrees with `crmLaw ν B`. -/
theorem crmKernel_apply_of_isFiniteMeasure (ν : Measure ℝ≥0) [SigmaFinite ν]
    (B : Measure X) [IsFiniteMeasure B] : crmKernel ν B = crmLaw ν B := by
  have hB : IsFiniteMeasure B := inferInstance
  change (Measure.infinitePi fun n : ℕ ↦
      (((@dite _ (IsFiniteMeasure B) (Classical.propDecidable _)
          (fun h ↦ ⟨B, h⟩) (fun _ ↦ (0 : FiniteMeasure X)) : FiniteMeasure X) :
        Measure X).prod (ν.poissonPiece n)).finitePoissonLawOf).map
      (fun N : ℕ → Measure (X × ℝ≥0) ↦ Measure.levyItoJumpMeasure 0 (Measure.sum N)) =
    crmLaw ν B
  simp only [hB, ↓reduceDIte, FiniteMeasure.toMeasure_mk]
  exact crmKernel_eq_crmLaw_of_finite ν B

/-- On every non-finite base measure `B`, `crmKernel ν B` defaults to `crmLaw ν 0`. -/
theorem crmKernel_apply_of_not_isFiniteMeasure (ν : Measure ℝ≥0) [SigmaFinite ν]
    {B : Measure X} (hB : ¬ IsFiniteMeasure B) : crmKernel ν B = crmLaw ν 0 := by
  change (Measure.infinitePi fun n : ℕ ↦
      (((@dite _ (IsFiniteMeasure B) (Classical.propDecidable _)
          (fun h ↦ ⟨B, h⟩) (fun _ ↦ (0 : FiniteMeasure X)) : FiniteMeasure X) :
        Measure X).prod (ν.poissonPiece n)).finitePoissonLawOf).map
      (fun N : ℕ → Measure (X × ℝ≥0) ↦ Measure.levyItoJumpMeasure 0 (Measure.sum N)) =
    crmLaw ν 0
  simp only [hB, ↓reduceDIte, FiniteMeasure.toMeasure_zero]
  exact crmKernel_eq_crmLaw_of_finite ν 0

/-- `crmKernel ν` is a Markov kernel on `Measure X`. -/
instance isMarkovKernel_crmKernel (ν : Measure ℝ≥0) [SigmaFinite ν] :
    IsMarkovKernel (crmKernel (X := X) ν) :=
  ⟨fun B ↦ by
    classical
    by_cases hB : IsFiniteMeasure B
    · rw [crmKernel_apply_of_isFiniteMeasure ν B]; infer_instance
    · rw [crmKernel_apply_of_not_isFiniteMeasure ν hB]; infer_instance⟩
end CanonicalCRM

section SubordinatorLaw

/-- Marginal law on `ℝ≥0∞` at time `t : ℝ≥0` of the zero-drift subordinator with Lévy measure `ν`,
obtained as the total mass of `crmLaw ν (t • δ_())`. -/
def subordinatorLaw (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0) : Measure ℝ≥0∞ :=
  (crmLaw ν (t • (Measure.dirac () : Measure Unit))).map (fun μ ↦ μ Set.univ)

/-- Defining equation for `Papers.arxiv_2103_11407.subordinatorLaw`. -/
theorem subordinatorLaw_def (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0) :
    subordinatorLaw ν t =
      (crmLaw ν (t • (Measure.dirac () : Measure Unit))).map (fun μ ↦ μ Set.univ) := (rfl)

/-- Every subordinator marginal law is a probability measure on `ℝ≥0∞`. -/
instance isProbabilityMeasure_subordinatorLaw (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0) :
    IsProbabilityMeasure (subordinatorLaw ν t) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measure.measurable_coe MeasurableSet.univ).aemeasurable).mpr inferInstance

/-- **Lévy–Khintchine Laplace transform** of `subordinatorLaw ν t` at any `u : ℝ≥0∞`. -/
theorem laplace_subordinatorLaw (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0) (u : ℝ≥0∞) :
    ∫⁻ v, (ENNReal.expNeg (u * v) : ℝ≥0∞) ∂subordinatorLaw ν t =
      (ENNReal.expNeg ((t : ℝ≥0∞) *
        ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u) : ℝ≥0∞)) ∂ν) : ℝ≥0∞) := by
  have hm : Measurable fun v : ℝ≥0∞ ↦ (ENNReal.expNeg (u * v) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp (measurable_const.mul
      measurable_id))
  rw [subordinatorLaw_def, lintegral_map hm (Measure.measurable_coe MeasurableSet.univ)]
  have hlf : ∫⁻ μ : Measure Unit, (ENNReal.expNeg (u * μ Set.univ) : ℝ≥0∞)
        ∂crmLaw ν (t • Measure.dirac ()) =
      (crmLaw ν (t • Measure.dirac ())).laplaceFunctional id (fun _ ↦ u) := by
    simp only [Measure.laplaceFunctional_def, id_eq, lintegral_const]
  rw [hlf, laplaceFunctional_crmLaw ν (t • Measure.dirac ()) measurable_const,
    lintegral_smul_measure, lintegral_dirac' () measurable_const, ENNReal.smul_def, smul_eq_mul]

/-- `subordinatorLaw ν t` equals the law of `∫⁻ s, (s : ℝ≥0∞) ∂N` for `N ~ (t • ν).poissonLaw`. -/
theorem subordinatorLaw_eq_map_lintegral_poissonLaw (ν : Measure ℝ≥0) [SigmaFinite ν]
    (t : ℝ≥0) :
    subordinatorLaw ν t =
      (t • ν).poissonLaw.map (fun N : Measure ℝ≥0 ↦ ∫⁻ s, (s : ℝ≥0∞) ∂N) := by
  have hM : Measurable fun N : Measure ℝ≥0 ↦ ∫⁻ s, (s : ℝ≥0∞) ∂N :=
    Measure.measurable_lintegral measurable_coe_nnreal_ennreal
  let _ : IsProbabilityMeasure
      ((t • ν).poissonLaw.map fun N : Measure ℝ≥0 ↦ ∫⁻ s, (s : ℝ≥0∞) ∂N) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  refine measure_ennreal_eq_of_forall_laplace_eq fun u ↦ ?_
  rw [laplace_subordinatorLaw, lintegral_map (by fun_prop) hM]
  have hmul (N : Measure ℝ≥0) : u * ∫⁻ s, (s : ℝ≥0∞) ∂N = ∫⁻ s, (s : ℝ≥0∞) * u ∂N := by
    rw [← lintegral_const_mul _ measurable_coe_nnreal_ennreal]
    exact lintegral_congr fun s ↦ mul_comm u (s : ℝ≥0∞)
  simp_rw [hmul]
  have hL := Measure.laplaceFunctional_poissonLaw (t • ν)
    (measurable_coe_nnreal_ennreal.mul_const u)
  rw [Measure.laplaceFunctional_def] at hL
  simpa only [id_eq, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul] using hL.symm

/-- At time `0`, `subordinatorLaw ν 0` is the point mass at `0`. -/
@[simp] theorem subordinatorLaw_zero (ν : Measure ℝ≥0) [SigmaFinite ν] :
    subordinatorLaw ν 0 = Measure.dirac 0 := by
  refine measure_ennreal_eq_of_forall_laplace_eq fun u ↦ ?_
  rw [laplace_subordinatorLaw, lintegral_dirac' 0 (by fun_prop)]; simp

/-- **Convolution semigroup property**: adding subordinator time parameters convolves their
marginal laws on `ℝ≥0∞`. -/
theorem subordinatorLaw_add (ν : Measure ℝ≥0) [SigmaFinite ν] (t₁ t₂ : ℝ≥0) :
    subordinatorLaw ν (t₁ + t₂) =
      ((subordinatorLaw ν t₁).prod (subordinatorLaw ν t₂)).map (fun p ↦ p.1 + p.2) := by
  let _ : IsProbabilityMeasure
      (((subordinatorLaw ν t₁).prod (subordinatorLaw ν t₂)).map (fun p ↦ p.1 + p.2)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_add.aemeasurable).mpr inferInstance
  refine measure_ennreal_eq_of_forall_laplace_eq fun u ↦ ?_
  rw [laplace_subordinatorLaw, lintegral_map (by fun_prop) measurable_add]
  have hsplit (p : ℝ≥0∞ × ℝ≥0∞) : (ENNReal.expNeg (u * (p.1 + p.2)) : ℝ≥0∞) =
      (ENNReal.expNeg (u * p.1) : ℝ≥0∞) * (ENNReal.expNeg (u * p.2) : ℝ≥0∞) := by
    rw [mul_add, ENNReal.expNeg_add, ENNReal.coe_mul]
  simp_rw [hsplit]
  have hm : Measurable fun v : ℝ≥0∞ ↦ (ENNReal.expNeg (u * v) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp (measurable_const.mul
      measurable_id))
  rw [lintegral_prod_mul hm.aemeasurable hm.aemeasurable, laplace_subordinatorLaw,
    laplace_subordinatorLaw, ← ENNReal.coe_mul, ← ENNReal.expNeg_add, ← add_mul, ENNReal.coe_add]

/-- When `∫⁻ s, (1 - exp (-s)) ∂ν < ∞`, `subordinatorLaw ν t` is almost surely finite. -/
theorem ae_lt_top_subordinatorLaw (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0)
    (hν : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν < ∞) :
    ∀ᵐ v ∂subordinatorLaw ν t, v < ∞ := by
  let a (n : ℕ) : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have ha_le (n : ℕ) : a n ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_pos n)
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hcont : Continuous fun x : ℝ≥0∞ ↦ (ENNReal.expNeg x : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp ENNReal.continuous_expNeg
  have hmset : MeasurableSet {v : ℝ≥0∞ | v < ∞} := measurableSet_lt measurable_id measurable_const
  have hLHS : Tendsto (fun n ↦ ∫⁻ v, (ENNReal.expNeg (a n * v) : ℝ≥0∞) ∂subordinatorLaw ν t)
      atTop (𝓝 (subordinatorLaw ν t {v | v < ∞})) := by
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := subordinatorLaw ν t)
      (fun _ ↦ (1 : ℝ≥0∞)) (F := fun n (v : ℝ≥0∞) ↦ (ENNReal.expNeg (a n * v) : ℝ≥0∞))
      (f := ({v : ℝ≥0∞ | v < ∞}).indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (fun n ↦ measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_id)))
      (fun n ↦ ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      (by simp) (ae_of_all _ fun v ↦ ?_)
    · simpa only [lintegral_indicator_const hmset, one_mul] using hdom
    · by_cases hv : v < ∞
      · rw [indicator_of_mem hv]
        have hmul := ENNReal.Tendsto.mul_const ha_lim (Or.inr hv.ne); rw [zero_mul] at hmul
        simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hmul
      · rw [indicator_of_notMem hv]
        have hz (n : ℕ) : (ENNReal.expNeg (a n * v) : ℝ≥0∞) = 0 := by
          rw [top_unique (not_lt.mp hv),
            ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)),
            ENNReal.expNeg_top, ENNReal.coe_zero]
        simp_rw [hz]; exact tendsto_const_nhds
  have hRHS : Tendsto (fun n ↦ ∫⁻ v, (ENNReal.expNeg (a n * v) : ℝ≥0∞) ∂subordinatorLaw ν t)
      atTop (𝓝 1) := by
    simp_rw [laplace_subordinatorLaw]
    have hinner : Tendsto
        (fun n ↦ ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * a n) : ℝ≥0∞)) ∂ν) atTop (𝓝 0) := by
      have hdom := tendsto_lintegral_of_dominated_convergence (μ := ν)
        (fun s ↦ 1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞))
        (F := fun n (s : ℝ≥0) ↦ 1 - (ENNReal.expNeg ((s : ℝ≥0∞) * a n) : ℝ≥0∞))
        (f := fun _ ↦ (0 : ℝ≥0∞))
        (fun n ↦ measurable_const.sub (measurable_expNeg_mul_nnreal (a n)))
        (fun n ↦ ae_of_all _ fun s ↦ ENNReal.monotone_one_sub_expNeg
          (by simpa only [mul_one] using mul_le_mul_right (ha_le n) (s : ℝ≥0∞)))
        hν.ne (ae_of_all _ fun s ↦ by
          have hmul : Tendsto (fun n ↦ (s : ℝ≥0∞) * a n) atTop (𝓝 ((s : ℝ≥0∞) * 0)) :=
            ENNReal.Tendsto.const_mul ha_lim (Or.inr ENNReal.coe_ne_top)
          rw [mul_zero] at hmul
          simpa [Function.comp_def] using
            (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp
              (hcont.continuousAt.tendsto.comp hmul))
      simpa using hdom
    have hmul : Tendsto (fun n ↦ (t : ℝ≥0∞) *
        ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * a n) : ℝ≥0∞)) ∂ν) atTop (𝓝 ((t : ℝ≥0∞) * 0)) :=
      ENNReal.Tendsto.const_mul hinner (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hmul; simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hmul
  rw [ae_iff]; change subordinatorLaw ν t {v | v < ∞}ᶜ = 0
  rw [measure_compl hmset (measure_ne_top _ _), measure_univ, tendsto_nhds_unique hLHS hRHS,
    tsub_self]

/-- Nonnegative-real (`ℝ≥0`) pushforward of `subordinatorLaw ν t` via `ENNReal.toNNReal`. -/
def subordinatorLawNNReal (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0) : Measure ℝ≥0 :=
  (subordinatorLaw ν t).map ENNReal.toNNReal

/-- Defining equation for `Papers.arxiv_2103_11407.subordinatorLawNNReal`. -/
theorem subordinatorLawNNReal_def (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0) :
    subordinatorLawNNReal ν t = (subordinatorLaw ν t).map ENNReal.toNNReal := (rfl)

/-- `subordinatorLawNNReal ν t` is a probability measure on `ℝ≥0`. -/
instance isProbabilityMeasure_subordinatorLawNNReal (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0) :
    IsProbabilityMeasure (subordinatorLawNNReal ν t) :=
  (Measure.isProbabilityMeasure_map_iff
    ENNReal.measurable_toNNReal.aemeasurable).mpr inferInstance

/-- Under Lévy integrability, embedding `subordinatorLawNNReal ν t` into `ℝ≥0∞` recovers
`subordinatorLaw ν t`. -/
theorem map_coe_subordinatorLawNNReal (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0)
    (hν : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν < ∞) :
    (subordinatorLawNNReal ν t).map ((↑) : ℝ≥0 → ℝ≥0∞) = subordinatorLaw ν t := by
  rw [subordinatorLawNNReal_def, Measure.map_map measurable_coe_nnreal_ennreal
    ENNReal.measurable_toNNReal]
  have hae : (((↑) : ℝ≥0 → ℝ≥0∞) ∘ ENNReal.toNNReal) =ᵐ[subordinatorLaw ν t] id :=
    (ae_lt_top_subordinatorLaw ν t hν).mono fun v hv ↦ ENNReal.coe_toNNReal hv.ne
  rw [Measure.map_congr hae, Measure.map_id]

/-- Laplace transform of `subordinatorLawNNReal ν t` under Lévy integrability. -/
theorem laplace_subordinatorLawNNReal (ν : Measure ℝ≥0) [SigmaFinite ν] (t : ℝ≥0)
    (hν : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν < ∞) (u : ℝ≥0∞) :
    ∫⁻ σ, (ENNReal.expNeg (u * (σ : ℝ≥0∞)) : ℝ≥0∞) ∂subordinatorLawNNReal ν t =
      (ENNReal.expNeg ((t : ℝ≥0∞) *
        ∫⁻ s, (1 - (ENNReal.expNeg ((s : ℝ≥0∞) * u) : ℝ≥0∞)) ∂ν) : ℝ≥0∞) := by
  have hm : Measurable fun v : ℝ≥0∞ ↦ (ENNReal.expNeg (u * v) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp (measurable_const.mul
      measurable_id))
  rw [← lintegral_map hm measurable_coe_nnreal_ennreal, map_coe_subordinatorLawNNReal ν t hν,
    laplace_subordinatorLaw]

/-- For any `σ`-finite Lévy measure `ν`, `t ↦ subordinatorLaw ν t` is Giry-measurable. -/
@[fun_prop] theorem measurable_subordinatorLaw (ν : Measure ℝ≥0) [SigmaFinite ν] :
    Measurable (subordinatorLaw ν) := by
  let e : ℝ≥0∞ → ↥(Set.Icc (0 : ℝ) 1) := fun v ↦
    ⟨((ENNReal.expNeg v : ℝ≥0) : ℝ), NNReal.coe_nonneg _,
      by exact_mod_cast ENNReal.expNeg_le_one v⟩
  let einv : ↥(Set.Icc (0 : ℝ) 1) → ℝ≥0∞ := fun y ↦
    if (y : ℝ) = 0 then ∞ else ENNReal.ofReal (-Real.log (y : ℝ))
  have he_meas : Measurable e := (Continuous.subtype_mk
    (NNReal.continuous_coe.comp ENNReal.continuous_expNeg) _).measurable
  have heinv_meas : Measurable einv :=
    Measurable.ite (measurable_subtype_coe (measurableSet_singleton (0 : ℝ)))
      measurable_const
      (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp measurable_subtype_coe).neg)
  have hleft (v : ℝ≥0∞) : einv (e v) = v := by
    induction v using ENNReal.recTopCoe with
    | top => simp [e, einv]
    | coe x =>
      have hexp : 0 < Real.exp (-(x : ℝ)) := Real.exp_pos _
      have he0 : ((e (x : ℝ≥0∞) : ↥(Set.Icc (0 : ℝ) 1)) : ℝ) ≠ 0 := by
        simp [e, (Real.coe_toNNReal _ hexp.le), hexp.ne']
      dsimp [einv]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h he0]
      simp [e, (Real.coe_toNNReal _ hexp.le), Real.log_exp, ENNReal.ofReal_coe_nnreal]
  let μ : ℝ≥0 → Measure ↥(Set.Icc (0 : ℝ) 1) := fun t ↦ (subordinatorLaw ν t).map e
  have hμ_prob (t : ℝ≥0) : IsProbabilityMeasure (μ t) :=
    (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
  have hmom (n : ℕ) : Measurable fun t ↦ ∫ y, ((y : ℝ)) ^ n ∂(μ t) := by
    have heq (t : ℝ≥0) : ∫ y, ((y : ℝ)) ^ n ∂(μ t) =
        (∫⁻ v, (ENNReal.expNeg ((n : ℝ≥0∞) * v) : ℝ≥0∞) ∂subordinatorLaw ν t).toReal := by
      rw [integral_map he_meas.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      have hpt (v : ℝ≥0∞) :
          (e v : ℝ) ^ n = ((ENNReal.expNeg ((n : ℝ≥0∞) * v) : ℝ≥0∞)).toReal := by
        simp only [e, mul_comm (n : ℝ≥0∞) v, ENNReal.expNeg_mul_natCast, ENNReal.coe_pow,
          ENNReal.toReal_pow, ENNReal.coe_toReal]
      simp_rw [hpt]
      refine integral_toReal (by fun_prop) (ae_of_all _ fun v ↦ ?_)
      exact (ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans_lt ENNReal.one_lt_top
    simp_rw [heq, laplace_subordinatorLaw]
    exact ENNReal.measurable_toReal.comp (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_coe_nnreal_ennreal.mul_const _)))
  have hμ_meas : Measurable μ :=
    measurable_measure_of_measurable_integral_boundedContinuousFunction fun g ↦
      measurable_integral_continuousMap_Icc_of_measurable_integral_pow hmom g.toContinuousMap
  have hrec : subordinatorLaw ν = fun t ↦ (μ t).map einv := by
    funext t; rw [Measure.map_map heinv_meas he_meas]
    simpa only [Function.comp_def, hleft] using Measure.map_id'.symm
  rw [hrec]; exact (Measure.measurable_map einv heinv_meas).comp hμ_meas

/-- Total mass `μ Set.univ` under `crmLaw ν B` for finite `B` equals
`subordinatorLaw ν (B univ).toNNReal`. -/
theorem crmLaw_map_univ_eq_subordinatorLaw {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (B : Measure X) [IsFiniteMeasure B] :
    (crmLaw ν B).map (fun μ ↦ μ Set.univ) = subordinatorLaw ν (B Set.univ).toNNReal := by
  have hmUniv : Measurable (fun μ : Measure X ↦ μ Set.univ) :=
    Measure.measurable_coe MeasurableSet.univ
  let _ : IsProbabilityMeasure ((crmLaw ν B).map (fun μ ↦ μ Set.univ)) :=
    (Measure.isProbabilityMeasure_map_iff hmUniv.aemeasurable).mpr inferInstance
  refine measure_ennreal_eq_of_forall_laplace_eq fun u ↦ ?_
  have hmExp : Measurable fun v : ℝ≥0∞ ↦ (ENNReal.expNeg (u * v) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_const.mul measurable_id))
  rw [lintegral_map hmExp hmUniv, laplace_subordinatorLaw]
  have hlf : ∫⁻ μ : Measure X, (ENNReal.expNeg (u * μ Set.univ) : ℝ≥0∞) ∂crmLaw ν B =
      (crmLaw ν B).laplaceFunctional id (fun _ ↦ u) := by
    simp only [Measure.laplaceFunctional_def, id_eq, lintegral_const]
  rw [hlf, laplaceFunctional_crmLaw ν B measurable_const, lintegral_const,
    ENNReal.coe_toNNReal (measure_ne_top B Set.univ), mul_comm]

/-- Under `IsFiniteMeasure B` and Lévy integrability, total mass under `crmLaw ν B` is
almost surely finite. -/
theorem crmLaw_map_univ_lt_top {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (B : Measure X) [IsFiniteMeasure B]
    (hν : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν < ∞) :
    ∀ᵐ v ∂((crmLaw ν B).map (fun μ ↦ μ Set.univ)), v < ∞ := by
  rw [crmLaw_map_univ_eq_subordinatorLaw]
  exact ae_lt_top_subordinatorLaw ν (B Set.univ).toNNReal hν

/-- Under `IsFiniteMeasure B` and Lévy integrability `∫⁻ s, (1 - exp (-s)) ∂ν < ∞`,
`crmLaw ν B` is almost surely supported on finite measures (`IsFiniteMeasure μ`). -/
theorem ae_isFiniteMeasure_crmLaw {X : Type*} [MeasurableSpace X]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (B : Measure X) [IsFiniteMeasure B]
    (hν : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂ν < ∞) :
    ∀ᵐ μ ∂crmLaw ν B, IsFiniteMeasure μ := by
  have hmUniv : Measurable (fun μ : Measure X ↦ μ Set.univ) :=
    Measure.measurable_coe MeasurableSet.univ
  have hmSet : MeasurableSet {v : ℝ≥0∞ | v < ∞} := measurableSet_lt measurable_id measurable_const
  exact ((ae_map_iff hmUniv.aemeasurable hmSet).mp (crmLaw_map_univ_lt_top ν B hν)).mono
    fun μ hμ ↦ ⟨hμ⟩
end SubordinatorLaw

section FixedAtomENNReal
variable {X ι : Type*} [MeasurableSpace X]

/-- Purely atomic measure placing `ℝ≥0∞`-valued weights `w` at fixed locations `loc`. -/
def fixedAtomMeasureENNReal (loc : ι → X) (w : ι → ℝ≥0∞) : Measure X :=
  Measure.sum fun i ↦ w i • Measure.dirac (loc i)

/-- Defining equation for `Papers.arxiv_2103_11407.fixedAtomMeasureENNReal`. -/
theorem fixedAtomMeasureENNReal_def (loc : ι → X) (w : ι → ℝ≥0∞) :
    fixedAtomMeasureENNReal loc w = Measure.sum fun i ↦ w i • Measure.dirac (loc i) := (rfl)

/-- Set evaluation formula for `fixedAtomMeasureENNReal`. -/
@[simp, grind =] theorem fixedAtomMeasureENNReal_apply (loc : ι → X) (w : ι → ℝ≥0∞)
    {A : Set X} (hA : MeasurableSet A) :
    fixedAtomMeasureENNReal loc w A = ∑' i, w i * A.indicator 1 (loc i) := by
  rw [fixedAtomMeasureENNReal_def, Measure.sum_apply _ hA]
  exact tsum_congr fun i ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (loc i) hA]

/-- Lebesgue integration against `fixedAtomMeasureENNReal`. -/
theorem lintegral_fixedAtomMeasureENNReal (loc : ι → X) (w : ι → ℝ≥0∞)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂fixedAtomMeasureENNReal loc w = ∑' i, w i * f (loc i) := by
  rw [fixedAtomMeasureENNReal_def, lintegral_sum_measure]
  exact tsum_congr fun i ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' (loc i) hf, smul_eq_mul]

/-- `fixedAtomMeasureENNReal loc` is Giry-measurable in `w : ι → ℝ≥0∞` for countable `ι`. -/
@[fun_prop] theorem measurable_fixedAtomMeasureENNReal [Countable ι] (loc : ι → X) :
    Measurable (fixedAtomMeasureENNReal loc) :=
  TauCeti.MeasureTheory.measurable_sum_smul_dirac fun i ↦ measurable_pi_apply i

/-- Law on `Measure X` of the extended fixed-atom random measure with independent `ℝ≥0∞` weights
distributed as `ν i`. -/
def fixedAtomLawENNReal (loc : ι → X) (ν : ι → Measure ℝ≥0∞) : Measure (Measure X) :=
  (Measure.infinitePi ν).map (fixedAtomMeasureENNReal loc)

/-- Defining equation for `Papers.arxiv_2103_11407.fixedAtomLawENNReal`. -/
theorem fixedAtomLawENNReal_def (loc : ι → X) (ν : ι → Measure ℝ≥0∞) :
    fixedAtomLawENNReal loc ν = (Measure.infinitePi ν).map (fixedAtomMeasureENNReal loc) := (rfl)

/-- `fixedAtomLawENNReal loc ν` is a probability measure whenever each `ν i` is. -/
instance isProbabilityMeasure_fixedAtomLawENNReal [Countable ι] (loc : ι → X)
    (ν : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (fixedAtomLawENNReal loc ν) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fixedAtomMeasureENNReal loc).aemeasurable).mpr inferInstance

/-- Laplace functional of a countable extended fixed-atom random measure law. -/
theorem laplaceFunctional_fixedAtomLawENNReal [Countable ι] (loc : ι → X)
    (ν : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (ν i)]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    (fixedAtomLawENNReal loc ν).laplaceFunctional id f =
      ∏' i, ∫⁻ x, (ENNReal.expNeg (x * f (loc i)) : ℝ≥0∞) ∂ν i := by
  rw [fixedAtomLawENNReal_def, Measure.laplaceFunctional_map _
    (measurable_fixedAtomMeasureENNReal loc) measurable_id hf]
  have hind : iIndepFun (fun i (w : ι → ℝ≥0∞) ↦ w i • Measure.dirac (loc i))
      (Measure.infinitePi ν) :=
    iIndepFun_infinitePi (P := ν) (X := fun i (x : ℝ≥0∞) ↦ x • Measure.dirac (loc i))
      fun i ↦ measurable_id.smul_measure (Measure.dirac (loc i))
  have hcomp : id ∘ fixedAtomMeasureENNReal loc =
      fun w ↦ Measure.sum fun i ↦ w i • Measure.dirac (loc i) := rfl
  rw [hcomp, hind.laplaceFunctional_sum (fun i ↦ (measurable_pi_apply i).smul_measure _) hf]
  refine tprod_congr fun i ↦ ?_; rw [Measure.laplaceFunctional_def]
  simp_rw [lintegral_smul_measure, lintegral_dirac' (loc i) hf, smul_eq_mul]
  exact (measurePreserving_eval_infinitePi ν i).lintegral_comp
    (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_id.mul_const (f (loc i)))))
end FixedAtomENNReal

end Papers.arxiv_2103_11407
