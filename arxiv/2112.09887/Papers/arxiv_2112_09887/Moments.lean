module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: González, M., Martín-Chávez, P., del
   Puerto, I, "Diffusion approximation of controlled branching processes using limit theorems
   for random step processes", arXiv:2112.09887, https://arxiv.org/abs/2112.09887, DOI:
   https://doi.org/10.1080/15326349.2022.2066131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09887.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Probability.Independence.Integration

/-!
# Conditional Mean and Variance Identities for Controlled Branching Processes

This module proves disjoint-block innovation independence, deterministic and random offspring-sum
Wald identities, and the general conditional expectation and conditional variance formulas
(eqs. (2)–(3)) from Section 2 of González,
Martín-Chávez, and del Puerto (`arXiv:2112.09887`, *Stochastic Models* 39(1), 2023, 232–248)
under standard Lean axioms:

1. **Independence of future innovations & Wald identities**:
   `ControlledBranchingProcess.indep_futureSigma_natFiltration`,
   `ControlledBranchingProcess.integral_fixedOffspringSum`,
   `ControlledBranchingProcess.integral_sq_fixedOffspringSum_sub`,
   `ControlledBranchingProcess.integral_randomOffspringSum`,
   `ControlledBranchingProcess.integral_sq_randomOffspringSum_sub`.
2. **Conditional mean and conditional variance (eqs. (2)–(3))**:
   `ControlledBranchingProcess.condExp_genReal_succ_of_integrable` and
   `ControlledBranchingProcess.condExp_sq_sub_condExp_genReal_succ_of_integrable`.

## Main declarations

* `Papers.arxiv_2112_09887.ControlledBranchingProcess.centeredOffspring`: centered offspring
  random variable $X_{n,j} - m$.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.fixedOffspringSum` and
  `Papers.arxiv_2112_09887.ControlledBranchingProcess.randomOffspringSum`.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.condExp_genReal_succ_of_integrable`:
  $E[Z_{n+1} \mid \mathcal{F}_n] = m \varepsilon(Z_n)$ a.s.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess`
  `.condExp_sq_sub_condExp_genReal_succ_of_integrable`:
  $\mathrm{Var}[Z_{n+1} \mid \mathcal{F}_n] = \sigma^2 \varepsilon(Z_n) + m^2 \nu^2(Z_n)$ a.s.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09887`):
* Section 2, eqs. (2)–(3):
  `ControlledBranchingProcess.condExp_genReal_succ_of_integrable`,
  `ControlledBranchingProcess.condExp_sq_sub_condExp_genReal_succ_of_integrable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2112_09887

namespace Papers.arxiv_2112_09887

namespace ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### 1. Disjoint-block independence and innovation $\sigma$-algebras -/

section BlockIndependence

/-- Bundled ingredient map indexing all offspring variables, per-generation control families
$k \mapsto \phi_n(k)$, and the initial population $Z_0$. -/
def ingredient (cbp : ControlledBranchingProcess Ω P) (i : CBPIngredientIdx) (ω : Ω) :
    CBPIngredientVal i :=
  match i with
  | Sum.inl (n, j) => cbp.offspring n j ω
  | Sum.inr (Sum.inl n) => fun k ↦ cbp.control n k ω
  | Sum.inr (Sum.inr ()) => cbp.initPop ω

/-- Measurability of every coordinate `cbp.ingredient i`. -/
theorem measurable_ingredient (cbp : ControlledBranchingProcess Ω P)
    (i : CBPIngredientIdx) : Measurable (cbp.ingredient i) := by
  rcases i with ⟨n, j⟩ | ⟨n | ⟨⟩⟩
  · exact cbp.measurable_offspring n j
  · exact measurable_pi_iff.mpr fun k ↦ cbp.measurable_control n k
  · exact cbp.measurable_initPop

/-- Measurability of `cbp.control r k` with respect to any block $\sigma$-algebra containing the
generation-$r$ control index `Sum.inr (Sum.inl r)`. -/
theorem measurable_control_blockSigma (cbp : ControlledBranchingProcess Ω P)
    {S : Set CBPIngredientIdx} {r : ℕ} (hr : Sum.inr (Sum.inl r) ∈ S) (k : ℕ) :
    Measurable[TauCeti.Probability.blockSigma cbp.ingredient S] (cbp.control r k) :=
  (measurable_pi_apply k).comp
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
      (S := S) (i := Sum.inr (Sum.inl r)) hr)

/-- Index set of initial population and generations `r < n`. -/
def pastIdx (n : ℕ) : Set CBPIngredientIdx :=
  {i | match i with
    | Sum.inl (r, _) => r < n
    | Sum.inr (Sum.inl r) => r < n
    | Sum.inr (Sum.inr _) => True}

/-- Index set of generation `n` offspring and control variables. -/
def futureIdx (n : ℕ) : Set CBPIngredientIdx :=
  {i | match i with
    | Sum.inl (r, _) => r = n
    | Sum.inr (Sum.inl r) => r = n
    | Sum.inr (Sum.inr _) => False}

private lemma disjoint_pastIdx_futureIdx (n : ℕ) : Disjoint (pastIdx n) (futureIdx n) := by
  rw [Set.disjoint_left]
  rintro (⟨r, j⟩ | ⟨r | ⟨⟩⟩) hp hf
  · exact Nat.ne_of_lt hp hf
  · exact Nat.ne_of_lt hp hf
  · exact hf

/-- The $\sigma$-algebra generated by the initial population and all generation-$r$ offspring and
control variables for $r < n$. -/
@[implicit_reducible]
noncomputable def pastSigma (cbp : ControlledBranchingProcess Ω P) (n : ℕ) : MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma cbp.ingredient (pastIdx n)

/-- The $\sigma$-algebra generated by all generation-$n$ offspring and control variables. -/
@[implicit_reducible]
noncomputable def futureSigma (cbp : ControlledBranchingProcess Ω P) (n : ℕ) :
    MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma cbp.ingredient (futureIdx n)

private lemma measurable_gen_pastSigma (cbp : ControlledBranchingProcess Ω P) :
    ∀ (r n : ℕ), r ≤ n → Measurable[cbp.pastSigma n] (cbp.gen r)
  | 0, n, _ =>
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
        (S := pastIdx n) (i := Sum.inr (Sum.inr ())) trivial
  | r + 1, n, hrn => by
      have hr : r < n := Nat.lt_of_succ_le hrn
      have ih : Measurable[cbp.pastSigma n] (cbp.gen r) :=
        measurable_gen_pastSigma cbp r n hr.le
      have h_id_past : @Measurable Ω Ω (cbp.pastSigma n) (cbp.pastSigma n) id := measurable_id
      have hctrl : Measurable[cbp.pastSigma n] (fun ω ↦ cbp.control r (cbp.gen r ω) ω) := by
        have hpair : @Measurable Ω (ℕ × Ω) (cbp.pastSigma n)
            (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.pastSigma n))
            (fun ω ↦ (cbp.gen r ω, ω)) :=
          Measurable.prodMk (m := cbp.pastSigma n) ih h_id_past
        have heval : @Measurable (ℕ × Ω) ℕ
            (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.pastSigma n)) inferInstance
            (fun p ↦ cbp.control r p.1 p.2) :=
          measurable_from_prod_countable_right (mβ := cbp.pastSigma n) fun (k : ℕ) ↦
            cbp.measurable_control_blockSigma (S := pastIdx n) hr k
        exact heval.comp hpair
      have h_off : ∀ j, Measurable[cbp.pastSigma n] (cbp.offspring r j) := fun j ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
          (S := pastIdx n) (i := Sum.inl (r, j)) hr
      have hsum : @Measurable (ℕ × Ω) ℕ
          (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.pastSigma n)) inferInstance
          (fun p ↦ ∑ j ∈ Finset.range p.1, cbp.offspring r j p.2) :=
        measurable_from_prod_countable_right (mβ := cbp.pastSigma n) fun (m : ℕ) ↦
          Finset.measurable_sum (Finset.range m) (f := fun j ω ↦ cbp.offspring r j ω)
            fun j _ ↦ h_off j
      have hpair2 : @Measurable Ω (ℕ × Ω) (cbp.pastSigma n)
          (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.pastSigma n))
          (fun ω ↦ (cbp.control r (cbp.gen r ω) ω, ω)) :=
        Measurable.prodMk (m := cbp.pastSigma n) hctrl h_id_past
      exact hsum.comp hpair2

/-- The natural filtration `cbp.natFiltration n` is contained in `cbp.pastSigma n`. -/
theorem natFiltration_le_pastSigma (cbp : ControlledBranchingProcess Ω P) (n : ℕ) :
    cbp.natFiltration n ≤ cbp.pastSigma n := by
  rw [natFiltration_def, Filtration.natural_eq_comap]
  refine Measurable.comap_le ?_
  rw [@measurable_pi_iff _ _ _ (cbp.pastSigma n)]
  intro ⟨r, hrn⟩
  exact measurable_from_top.comp (measurable_gen_pastSigma cbp r n hrn)

/-- The generation-$n$ innovation $\sigma$-algebra `cbp.futureSigma n` is independent of
`cbp.natFiltration n`. -/
theorem indep_futureSigma_natFiltration (cbp : ControlledBranchingProcess Ω P) (n : ℕ) :
    Indep (cbp.futureSigma n) (cbp.natFiltration n) P :=
  indep_of_indep_of_le_right
    (TauCeti.Probability.indep_blockSigma_of_disjoint cbp.iIndep
      (cbp.measurable_ingredient) (disjoint_pastIdx_futureIdx n).symm)
    (cbp.natFiltration_le_pastSigma n)

end BlockIndependence

/-! ### 2. Fixed-size and random-size offspring sum moments (Wald identities) -/

section WaldIdentities

/-- Centered offspring random variable $X_{n,j} - m$. -/
noncomputable def centeredOffspring (cbp : ControlledBranchingProcess Ω P) (n j : ℕ) (ω : Ω) : ℝ :=
  (cbp.offspring n j ω : ℝ) - cbp.offspringMean

/-- Definitional unfolding of `ControlledBranchingProcess.centeredOffspring`. -/
lemma centeredOffspring_def (cbp : ControlledBranchingProcess Ω P) (n j : ℕ) (ω : Ω) :
    cbp.centeredOffspring n j ω = (cbp.offspring n j ω : ℝ) - cbp.offspringMean := rfl

/-- Measurability of `cbp.centeredOffspring n j`. -/
theorem measurable_centeredOffspring (cbp : ControlledBranchingProcess Ω P) (n j : ℕ) :
    Measurable (cbp.centeredOffspring n j) :=
  (measurable_from_top.comp (cbp.measurable_offspring n j)).sub measurable_const

/-- Square-integrability of `cbp.centeredOffspring n j`. -/
theorem memLp_centeredOffspring (cbp : ControlledBranchingProcess Ω P)
    [IsFiniteMeasure P] (n j : ℕ) :
    MemLp (cbp.centeredOffspring n j) 2 P :=
  (cbp.memLp_offspring_at n j).sub (memLp_const cbp.offspringMean)

/-- Zero expectation of `cbp.centeredOffspring n j`. -/
theorem integral_centeredOffspring (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n j : ℕ) :
    ∫ ω, cbp.centeredOffspring n j ω ∂P = 0 := by
  simp only [centeredOffspring]
  rw [integral_sub ((cbp.memLp_offspring_at n j).integrable one_le_two) (integrable_const _),
    integral_const, probReal_univ, one_smul, cbp.integral_offspring_eq, sub_self]

/-- Second moment $E[(X_{n,j} - m)^2] = \sigma^2$. -/
theorem integral_sq_centeredOffspring (cbp : ControlledBranchingProcess Ω P) (n j : ℕ) :
    ∫ ω, (cbp.centeredOffspring n j ω) ^ 2 ∂P = cbp.offspringVar := by
  have hvar := cbp.variance_offspring_eq n j
  have h_ae : AEMeasurable (fun ω ↦ (cbp.offspring n j ω : ℝ)) P :=
    (measurable_from_top.comp (cbp.measurable_offspring n j)).aemeasurable
  rw [variance_eq_integral h_ae, cbp.integral_offspring_eq] at hvar
  exact hvar

/-- Distinct centered offspring variables are independent. -/
theorem indepFun_centeredOffspring (cbp : ControlledBranchingProcess Ω P)
    {n₁ j₁ n₂ j₂ : ℕ} (hne : (n₁, j₁) ≠ (n₂, j₂)) :
    IndepFun (cbp.centeredOffspring n₁ j₁) (cbp.centeredOffspring n₂ j₂) P := by
  have hind : IndepFun (cbp.ingredient (Sum.inl (n₁, j₁)))
      (cbp.ingredient (Sum.inl (n₂, j₂))) P :=
    cbp.iIndep.indepFun fun h ↦ hne (Sum.inl.inj h)
  exact hind.comp ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).sub measurable_const)
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).sub measurable_const)

/-- Uncorrelatedness of distinct centered offspring variables:
$E[(X_{n_1,j_1} - m)(X_{n_2,j_2} - m)] = 0$. -/
theorem integral_mul_centeredOffspring_eq_zero (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] {n₁ j₁ n₂ j₂ : ℕ} (hne : (n₁, j₁) ≠ (n₂, j₂)) :
    ∫ ω, cbp.centeredOffspring n₁ j₁ ω * cbp.centeredOffspring n₂ j₂ ω ∂P = 0 := by
  change ∫ ω, (cbp.centeredOffspring n₁ j₁ * cbp.centeredOffspring n₂ j₂) ω ∂P = 0
  rw [(cbp.indepFun_centeredOffspring hne).integral_mul_eq_mul_integral
    ((cbp.memLp_centeredOffspring n₁ j₁).integrable one_le_two).aestronglyMeasurable
    ((cbp.memLp_centeredOffspring n₂ j₂).integrable one_le_two).aestronglyMeasurable,
    cbp.integral_centeredOffspring, zero_mul]

/-- Fixed-size offspring sum $\sum_{j=0}^{l-1} X_{n,j}$. -/
def fixedOffspringSum (cbp : ControlledBranchingProcess Ω P) (n l : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range l, (cbp.offspring n j ω : ℝ)

/-- Definitional unfolding of `ControlledBranchingProcess.fixedOffspringSum`. -/
lemma fixedOffspringSum_def (cbp : ControlledBranchingProcess Ω P) (n l : ℕ) (ω : Ω) :
    cbp.fixedOffspringSum n l ω = ∑ j ∈ Finset.range l, (cbp.offspring n j ω : ℝ) := rfl

private lemma measurable_fixedOffspringSum (cbp : ControlledBranchingProcess Ω P) (n l : ℕ) :
    Measurable (cbp.fixedOffspringSum n l) :=
  Finset.measurable_sum (Finset.range l) fun j _ ↦
    measurable_from_top.comp (cbp.measurable_offspring n j)

/-- `cbp.fixedOffspringSum n l` belongs to $L^2(P)$. -/
theorem memLp_fixedOffspringSum (cbp : ControlledBranchingProcess Ω P) (n l : ℕ) :
    MemLp (cbp.fixedOffspringSum n l) 2 P :=
  memLp_finsetSum (Finset.range l) fun j _ ↦ cbp.memLp_offspring_at n j

/-- Mean of a deterministic-size offspring sum: $E[\sum_{j < l} X_{n,j}] = l m$. -/
theorem integral_fixedOffspringSum (cbp : ControlledBranchingProcess Ω P)
    [IsFiniteMeasure P] (n l : ℕ) :
    ∫ ω, cbp.fixedOffspringSum n l ω ∂P = (l : ℝ) * cbp.offspringMean := by
  simp only [fixedOffspringSum]
  rw [integral_finsetSum _ fun j _ ↦ (cbp.memLp_offspring_at n j).integrable one_le_two]
  simp [cbp.integral_offspring_eq]

/-- Centered variance of a deterministic-size offspring sum:
$E[(\sum_{j < l} X_{n,j} - l m)^2] = l \sigma^2$. -/
theorem integral_sq_fixedOffspringSum_sub (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n l : ℕ) :
    ∫ ω, (cbp.fixedOffspringSum n l ω - (l : ℝ) * cbp.offspringMean) ^ 2 ∂P =
      (l : ℝ) * cbp.offspringVar := by
  have hsub : ∀ ω, cbp.fixedOffspringSum n l ω - (l : ℝ) * cbp.offspringMean =
      ∑ j ∈ Finset.range l, cbp.centeredOffspring n j ω := fun ω ↦ by
    simp [fixedOffspringSum, centeredOffspring, Finset.sum_sub_distrib]
  simp_rw [hsub, sq, Finset.sum_mul_sum]
  have hint_prod : ∀ i ∈ Finset.range l, ∀ j ∈ Finset.range l,
      Integrable (fun ω ↦ cbp.centeredOffspring n i ω * cbp.centeredOffspring n j ω) P :=
    fun i _ j _ ↦ (cbp.memLp_centeredOffspring n i).integrable_mul
      (cbp.memLp_centeredOffspring n j)
  rw [integral_finsetSum _
    fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint_prod i hi j hj]
  have hrow : ∀ i ∈ Finset.range l,
      (∫ ω, ∑ j ∈ Finset.range l,
        cbp.centeredOffspring n i ω * cbp.centeredOffspring n j ω ∂P) =
        cbp.offspringVar := fun i hi ↦ by
    rw [integral_finsetSum _ fun j hj ↦ hint_prod i hi j hj,
      Finset.sum_eq_single i
        (fun j _ hji ↦
          cbp.integral_mul_centeredOffspring_eq_zero fun h ↦ hji (Prod.mk.inj h).2.symm)
        (fun hni ↦ absurd hi hni)]
    simp_rw [← sq]
    exact cbp.integral_sq_centeredOffspring n i
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma integral_sq_fixedOffspringSum (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n l : ℕ) :
    ∫ ω, (cbp.fixedOffspringSum n l ω) ^ 2 ∂P =
      (l : ℝ) * cbp.offspringVar + ((l : ℝ) * cbp.offspringMean) ^ 2 := by
  have hid : ∀ ω, (cbp.fixedOffspringSum n l ω) ^ 2 =
      (cbp.fixedOffspringSum n l ω - (l : ℝ) * cbp.offspringMean) ^ 2 +
        2 * ((l : ℝ) * cbp.offspringMean) * cbp.fixedOffspringSum n l ω -
        ((l : ℝ) * cbp.offspringMean) ^ 2 := fun _ ↦ by ring
  have h1 : Integrable
      (fun ω ↦ (cbp.fixedOffspringSum n l ω - (l : ℝ) * cbp.offspringMean) ^ 2) P :=
    ((cbp.memLp_fixedOffspringSum n l).sub (memLp_const _)).integrable_sq
  have h2 : Integrable
      (fun ω ↦ 2 * ((l : ℝ) * cbp.offspringMean) * cbp.fixedOffspringSum n l ω) P :=
    ((cbp.memLp_fixedOffspringSum n l).integrable one_le_two).const_mul _
  have h12 : Integrable (fun ω ↦
      (cbp.fixedOffspringSum n l ω - (l : ℝ) * cbp.offspringMean) ^ 2 +
        2 * ((l : ℝ) * cbp.offspringMean) * cbp.fixedOffspringSum n l ω) P := h1.add h2
  simp_rw [hid]
  rw [integral_sub h12 (integrable_const _), integral_add h1 h2, integral_const_mul,
    integral_const, probReal_univ, one_smul, cbp.integral_sq_fixedOffspringSum_sub n l,
    cbp.integral_fixedOffspringSum n l]
  ring

/-- Random-size offspring sum $\sum_{j=0}^{\phi_n(z)-1} X_{n,j}$. -/
def randomOffspringSum (cbp : ControlledBranchingProcess Ω P) (n z : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (cbp.control n z ω), (cbp.offspring n j ω : ℝ)

private lemma measurable_randomOffspringSum (cbp : ControlledBranchingProcess Ω P) (n z : ℕ) :
    Measurable (cbp.randomOffspringSum n z) := by
  have hsum : Measurable (fun p : ℕ × Ω ↦ cbp.fixedOffspringSum n p.1 p.2) :=
    measurable_from_prod_countable_right fun l ↦ cbp.measurable_fixedOffspringSum n l
  exact hsum.comp ((cbp.measurable_control n z).prodMk measurable_id)

private lemma indepFun_fixedOffspringSum_control (cbp : ControlledBranchingProcess Ω P)
    (n z l : ℕ) :
    IndepFun (cbp.fixedOffspringSum n l) (cbp.control n z) P := by
  have hdisj : Disjoint ({i | ∃ j ∈ Finset.range l, i = Sum.inl (n, j)} : Set CBPIngredientIdx)
      {Sum.inr (Sum.inl n)} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨j, _, h⟩
    cases h
  have hm1 : Measurable[TauCeti.Probability.blockSigma cbp.ingredient
      {i | ∃ j ∈ Finset.range l, i = Sum.inl (n, j)}] (cbp.fixedOffspringSum n l) :=
    Finset.measurable_sum (Finset.range l) fun j hj ↦
      measurable_from_top.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
          (S := {i | ∃ j ∈ Finset.range l, i = Sum.inl (n, j)})
          (i := Sum.inl (n, j)) ⟨j, hj, rfl⟩)
  have hm2 : Measurable[TauCeti.Probability.blockSigma cbp.ingredient
      {Sum.inr (Sum.inl n)}] (cbp.control n z) :=
    cbp.measurable_control_blockSigma (S := {Sum.inr (Sum.inl n)}) (mem_singleton _) z
  exact indep_of_indep_of_le
    (TauCeti.Probability.indep_blockSigma_of_disjoint cbp.iIndep cbp.measurable_ingredient hdisj)
    hm1.comap_le hm2.comap_le

private lemma setIntegral_fixedOffspringSum_control (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n z l : ℕ) :
    ∫ ω in {ω | cbp.control n z ω = l}, cbp.fixedOffspringSum n l ω ∂P =
      P.real {ω | cbp.control n z ω = l} * ((l : ℝ) * cbp.offspringMean) := by
  have hm_set : MeasurableSet {ω | cbp.control n z ω = l} :=
    cbp.measurable_control n z (measurableSet_singleton l)
  have hind : IndepFun (Set.indicator {ω | cbp.control n z ω = l} (fun _ ↦ (1 : ℝ)))
      (cbp.fixedOffspringSum n l) P :=
    (cbp.indepFun_fixedOffspringSum_control n z l).symm.comp
      (measurable_const.indicator (measurableSet_singleton l)) measurable_id
  have hmul : ∫ ω, ((Set.indicator {ω | cbp.control n z ω = l} (fun _ ↦ (1 : ℝ))) *
      cbp.fixedOffspringSum n l) ω ∂P =
      ∫ ω in {ω | cbp.control n z ω = l}, cbp.fixedOffspringSum n l ω ∂P := by
    rw [← integral_indicator hm_set]
    congr 1 with ω
    simp only [Pi.mul_apply]
    by_cases hω : ω ∈ {ω | cbp.control n z ω = l} <;> simp [hω]
  rw [← hmul, hind.integral_mul_eq_mul_integral
    (measurable_const.indicator hm_set).aestronglyMeasurable
    (cbp.measurable_fixedOffspringSum n l).aestronglyMeasurable,
    integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one,
    cbp.integral_fixedOffspringSum n l]

private lemma setIntegral_sq_fixedOffspringSum_control (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n z l : ℕ) :
    ∫ ω in {ω | cbp.control n z ω = l}, (cbp.fixedOffspringSum n l ω) ^ 2 ∂P =
      P.real {ω | cbp.control n z ω = l} *
        ((l : ℝ) * cbp.offspringVar + ((l : ℝ) * cbp.offspringMean) ^ 2) := by
  have hm_set : MeasurableSet {ω | cbp.control n z ω = l} :=
    cbp.measurable_control n z (measurableSet_singleton l)
  have hind : IndepFun (Set.indicator {ω | cbp.control n z ω = l} (fun _ ↦ (1 : ℝ)))
      (fun ω ↦ (cbp.fixedOffspringSum n l ω) ^ 2) P :=
    (cbp.indepFun_fixedOffspringSum_control n z l).symm.comp
      (measurable_const.indicator (measurableSet_singleton l)) (measurable_id.pow_const 2)
  have hmul : ∫ ω, ((Set.indicator {ω | cbp.control n z ω = l} (fun _ ↦ (1 : ℝ))) *
      (fun ω' ↦ (cbp.fixedOffspringSum n l ω') ^ 2)) ω ∂P =
      ∫ ω in {ω | cbp.control n z ω = l}, (cbp.fixedOffspringSum n l ω) ^ 2 ∂P := by
    rw [← integral_indicator hm_set]
    congr 1 with ω
    simp only [Pi.mul_apply]
    by_cases hω : ω ∈ {ω | cbp.control n z ω = l} <;> simp [hω]
  rw [← hmul, hind.integral_mul_eq_mul_integral
    (measurable_const.indicator hm_set).aestronglyMeasurable
    ((cbp.measurable_fixedOffspringSum n l).pow_const 2).aestronglyMeasurable,
    integral_indicator hm_set, setIntegral_const, smul_eq_mul, mul_one,
    cbp.integral_sq_fixedOffspringSum n l]

private lemma hasSum_integral_controlLevel (cbp : ControlledBranchingProcess Ω P)
    (n z : ℕ) {f : Ω → ℝ} (hf : Integrable f P) :
    HasSum (fun l : ℕ ↦ ∫ ω in {ω | cbp.control n z ω = l}, f ω ∂P) (∫ ω, f ω ∂P) := by
  have huniv : (⋃ l : ℕ, {ω | cbp.control n z ω = l}) = Set.univ := by ext ω; simp
  have hdisj : Pairwise fun i j ↦
      Disjoint {ω | cbp.control n z ω = i} {ω | cbp.control n z ω = j} := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hm_set : ∀ l : ℕ, MeasurableSet {ω | cbp.control n z ω = l} := fun l ↦
    cbp.measurable_control n z (measurableSet_singleton l)
  have hs := hasSum_integral_iUnion hm_set hdisj (by rw [huniv]; exact hf.integrableOn)
  rwa [huniv, setIntegral_univ] at hs

private lemma integrable_of_summable_controlLevel (cbp : ControlledBranchingProcess Ω P)
    (n z : ℕ) {f : Ω → ℝ}
    (hf_on : ∀ l : ℕ, IntegrableOn f {ω | cbp.control n z ω = l} P)
    (hf_sum : Summable (fun l : ℕ ↦ ∫ ω in {ω | cbp.control n z ω = l}, ‖f ω‖ ∂P)) :
    Integrable f P := by
  have huniv : (⋃ l : ℕ, {ω | cbp.control n z ω = l}) = Set.univ := by ext ω; simp
  have hdisj : Pairwise fun i j ↦
      Disjoint {ω | cbp.control n z ω = i} {ω | cbp.control n z ω = j} := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)
  rw [← integrableOn_univ, ← huniv]
  exact integrableOn_iUnion_of_summable_integral_norm hf_on hf_sum

private lemma hasSum_control_tsum (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n z : ℕ) :
    HasSum (fun l : ℕ ↦ P.real {ω | cbp.control n z ω = l} * (l : ℝ)) (cbp.controlMean z) ∧
      HasSum (fun l : ℕ ↦ P.real {ω | cbp.control n z ω = l} * (l : ℝ) ^ 2)
        (cbp.controlVar z + (cbp.controlMean z) ^ 2) := by
  have hmem2 : MemLp (fun ω ↦ (cbp.control n z ω : ℝ)) 2 P := cbp.memLp_control_at n z
  have hint1 : Integrable (fun ω ↦ (cbp.control n z ω : ℝ)) P := hmem2.integrable one_le_two
  have hint2 : Integrable (fun ω ↦ (cbp.control n z ω : ℝ) ^ 2) P := hmem2.integrable_sq
  have hm_set : ∀ l : ℕ, MeasurableSet {ω | cbp.control n z ω = l} := fun l ↦
    cbp.measurable_control n z (measurableSet_singleton l)
  have hs1 := cbp.hasSum_integral_controlLevel n z hint1
  have hs2 := cbp.hasSum_integral_controlLevel n z hint2
  rw [cbp.integral_control_eq] at hs1
  have hvar2 : ∫ ω, (cbp.control n z ω : ℝ) ^ 2 ∂P =
      cbp.controlVar z + (cbp.controlMean z) ^ 2 := by
    have hv := cbp.variance_control_eq n z
    have h_ae : AEMeasurable (fun ω ↦ (cbp.control n z ω : ℝ)) P :=
      (measurable_from_top.comp (cbp.measurable_control n z)).aemeasurable
    rw [variance_eq_integral h_ae, cbp.integral_control_eq] at hv
    have hsq_id : ∀ ω, (cbp.control n z ω : ℝ) ^ 2 =
        ((cbp.control n z ω : ℝ) - cbp.controlMean z) ^ 2 +
          2 * cbp.controlMean z * (cbp.control n z ω : ℝ) -
          (cbp.controlMean z) ^ 2 := fun _ ↦ by ring
    have h12 : Integrable (fun ω ↦ ((cbp.control n z ω : ℝ) - cbp.controlMean z) ^ 2 +
        2 * cbp.controlMean z * (cbp.control n z ω : ℝ)) P :=
      ((hmem2.sub (memLp_const _)).integrable_sq).add (hint1.const_mul _)
    simp_rw [hsq_id]
    rw [integral_sub h12 (integrable_const _),
      integral_add (f := fun ω ↦ ((cbp.control n z ω : ℝ) - cbp.controlMean z) ^ 2)
        (g := fun ω ↦ 2 * cbp.controlMean z * (cbp.control n z ω : ℝ))
        ((hmem2.sub (memLp_const _)).integrable_sq) (hint1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hv,
      cbp.integral_control_eq]
    ring
  rw [hvar2] at hs2
  refine ⟨hs1.congr_fun fun l ↦ ?_, hs2.congr_fun fun l ↦ ?_⟩
  · rw [setIntegral_congr_fun (hm_set l) (g := fun _ ↦ (l : ℝ))
        fun ω (hω : cbp.control n z ω = l) ↦ by simp [hω],
      setIntegral_const, smul_eq_mul]
  · rw [setIntegral_congr_fun (hm_set l) (g := fun _ ↦ (l : ℝ) ^ 2)
        fun ω (hω : cbp.control n z ω = l) ↦ by simp [hω],
      setIntegral_const, smul_eq_mul]

/-- The random offspring sum `cbp.randomOffspringSum n z` belongs to $L^2(P)$. -/
theorem memLp_randomOffspringSum (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n z : ℕ) :
    MemLp (cbp.randomOffspringSum n z) 2 P := by
  rw [memLp_two_iff_integrable_sq (cbp.measurable_randomOffspringSum n z).aestronglyMeasurable]
  have hm_set : ∀ l : ℕ, MeasurableSet {ω | cbp.control n z ω = l} := fun l ↦
    cbp.measurable_control n z (measurableSet_singleton l)
  obtain ⟨hs1, hs2⟩ := cbp.hasSum_control_tsum n z
  have hterm : ∀ l : ℕ,
      ∫ ω in {ω | cbp.control n z ω = l}, ‖(cbp.randomOffspringSum n z ω) ^ 2‖ ∂P =
      cbp.offspringVar * (P.real {ω | cbp.control n z ω = l} * (l : ℝ)) +
        cbp.offspringMean ^ 2 * (P.real {ω | cbp.control n z ω = l} * (l : ℝ) ^ 2) := fun l ↦ by
    rw [setIntegral_congr_fun (hm_set l) (g := fun ω ↦ (cbp.fixedOffspringSum n l ω) ^ 2)
        fun ω (hω : cbp.control n z ω = l) ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          simp [randomOffspringSum, fixedOffspringSum, hω],
      cbp.setIntegral_sq_fixedOffspringSum_control n z l]
    ring
  refine cbp.integrable_of_summable_controlLevel n z
    (fun l ↦ ((cbp.memLp_fixedOffspringSum n l).integrable_sq.integrableOn).congr_fun
      (fun ω (hω : cbp.control n z ω = l) ↦ by simp [randomOffspringSum, fixedOffspringSum, hω])
      (hm_set l)) ?_
  simp_rw [hterm]
  exact (hs1.summable.mul_left _).add (hs2.summable.mul_left _)

/-- Wald's first identity: $E[\sum_{j < \phi_n(z)} X_{n,j}] = m \varepsilon(z)$. -/
theorem integral_randomOffspringSum (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n z : ℕ) :
    ∫ ω, cbp.randomOffspringSum n z ω ∂P = cbp.offspringMean * cbp.controlMean z := by
  have hint := (cbp.memLp_randomOffspringSum n z).integrable one_le_two
  have hm_set : ∀ l : ℕ, MeasurableSet {ω | cbp.control n z ω = l} := fun l ↦
    cbp.measurable_control n z (measurableSet_singleton l)
  have hs := cbp.hasSum_integral_controlLevel n z hint
  obtain ⟨hs1, _⟩ := cbp.hasSum_control_tsum n z
  have hterm : ∀ l : ℕ, ∫ ω in {ω | cbp.control n z ω = l}, cbp.randomOffspringSum n z ω ∂P =
      cbp.offspringMean * (P.real {ω | cbp.control n z ω = l} * (l : ℝ)) := fun l ↦ by
    rw [setIntegral_congr_fun (hm_set l) (g := cbp.fixedOffspringSum n l)
        fun ω (hω : cbp.control n z ω = l) ↦ by
          simp [randomOffspringSum, fixedOffspringSum, hω],
      cbp.setIntegral_fixedOffspringSum_control n z l]
    ring
  simp_rw [hterm] at hs
  exact hs.unique (hs1.mul_left cbp.offspringMean)

/-- Wald's second identity:
$E[(\sum_{j < \phi_n(z)} X_{n,j} - m \varepsilon(z))^2] =
\sigma^2 \varepsilon(z) + m^2 \nu^2(z)$. -/
theorem integral_sq_randomOffspringSum_sub (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n z : ℕ) :
    ∫ ω, (cbp.randomOffspringSum n z ω - cbp.offspringMean * cbp.controlMean z) ^ 2 ∂P =
      cbp.offspringVar * cbp.controlMean z + cbp.offspringMean ^ 2 * cbp.controlVar z := by
  have hint2 := (cbp.memLp_randomOffspringSum n z).integrable_sq
  have hint1 := (cbp.memLp_randomOffspringSum n z).integrable one_le_two
  have hm_set : ∀ l : ℕ, MeasurableSet {ω | cbp.control n z ω = l} := fun l ↦
    cbp.measurable_control n z (measurableSet_singleton l)
  have hs := cbp.hasSum_integral_controlLevel n z hint2
  obtain ⟨hs1, hs2⟩ := cbp.hasSum_control_tsum n z
  have hterm : ∀ l : ℕ, ∫ ω in {ω | cbp.control n z ω = l}, (cbp.randomOffspringSum n z ω) ^ 2 ∂P =
      cbp.offspringVar * (P.real {ω | cbp.control n z ω = l} * (l : ℝ)) +
        cbp.offspringMean ^ 2 * (P.real {ω | cbp.control n z ω = l} * (l : ℝ) ^ 2) := fun l ↦ by
    rw [setIntegral_congr_fun (hm_set l) (g := fun ω ↦ (cbp.fixedOffspringSum n l ω) ^ 2)
        fun ω (hω : cbp.control n z ω = l) ↦ by
          simp [randomOffspringSum, fixedOffspringSum, hω],
      cbp.setIntegral_sq_fixedOffspringSum_control n z l]
    ring
  simp_rw [hterm] at hs
  have hsq_mean : ∫ ω, (cbp.randomOffspringSum n z ω) ^ 2 ∂P =
      cbp.offspringVar * cbp.controlMean z +
        cbp.offspringMean ^ 2 * (cbp.controlVar z + (cbp.controlMean z) ^ 2) :=
    hs.unique ((hs1.mul_left cbp.offspringVar).add (hs2.mul_left (cbp.offspringMean ^ 2)))
  have hexpand : ∀ ω, (cbp.randomOffspringSum n z ω - cbp.offspringMean * cbp.controlMean z) ^ 2 =
      (cbp.randomOffspringSum n z ω) ^ 2 -
        2 * (cbp.offspringMean * cbp.controlMean z) * cbp.randomOffspringSum n z ω +
        (cbp.offspringMean * cbp.controlMean z) ^ 2 := fun _ ↦ by ring
  have hsub_int : Integrable (fun ω ↦ (cbp.randomOffspringSum n z ω) ^ 2 -
      2 * (cbp.offspringMean * cbp.controlMean z) * cbp.randomOffspringSum n z ω) P :=
    hint2.sub (hint1.const_mul _)
  simp_rw [hexpand]
  rw [integral_add hsub_int (integrable_const _),
    integral_sub hint2 (hint1.const_mul _), integral_const_mul, integral_const, probReal_univ,
    one_smul, hsq_mean, cbp.integral_randomOffspringSum n z]
  ring

end WaldIdentities

/-! ### 3. Conditional mean and conditional variance (eqs. (2)–(3)) -/

section ConditionalMoments

private lemma setIntegral_randomOffspringSum_of_natFiltration (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n z : ℕ) {A : Set Ω} (hA : MeasurableSet[cbp.natFiltration n] A) :
    ∫ ω in A, cbp.randomOffspringSum n z ω ∂P =
      P.real A * (cbp.offspringMean * cbp.controlMean z) := by
  have hind : IndepFun (Set.indicator A (fun _ ↦ (1 : ℝ))) (cbp.randomOffspringSum n z) P := by
    have hblock : Indep (cbp.futureSigma n) (cbp.natFiltration n) P :=
      cbp.indep_futureSigma_natFiltration n
    have h_meas_fut : Measurable[cbp.futureSigma n] (cbp.randomOffspringSum n z) := by
      have h_off : ∀ j, Measurable[cbp.futureSigma n] (fun ω ↦ (cbp.offspring n j ω : ℝ)) :=
        fun j ↦ measurable_from_top.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
            (S := futureIdx n) (i := Sum.inl (n, j)) rfl)
      have hsum : @Measurable (ℕ × Ω) ℝ
          (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.futureSigma n)) inferInstance
          (fun p ↦ ∑ j ∈ Finset.range p.1, (cbp.offspring n j p.2 : ℝ)) :=
        measurable_from_prod_countable_right (mβ := cbp.futureSigma n) fun (m : ℕ) ↦
          Finset.measurable_sum (Finset.range m)
            (f := fun j ω ↦ (cbp.offspring n j ω : ℝ)) fun j _ ↦ h_off j
      have hctrl : Measurable[cbp.futureSigma n] (cbp.control n z) :=
        cbp.measurable_control_blockSigma (S := futureIdx n) rfl z
      have h_id_fut : @Measurable Ω Ω (cbp.futureSigma n) (cbp.futureSigma n) id := measurable_id
      have hpair : @Measurable Ω (ℕ × Ω) (cbp.futureSigma n)
          (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.futureSigma n))
          (fun ω ↦ (cbp.control n z ω, ω)) :=
        Measurable.prodMk (m := cbp.futureSigma n) hctrl h_id_fut
      exact hsum.comp hpair
    have h_ind_raw : Indep (MeasurableSpace.comap (cbp.randomOffspringSum n z) inferInstance)
        (cbp.natFiltration n) P :=
      indep_of_indep_of_le_left hblock h_meas_fut.comap_le
    have h_ind_fun : IndepFun (cbp.randomOffspringSum n z)
        (Set.indicator A (fun _ ↦ (1 : ℝ))) P :=
      indep_of_indep_of_le_right h_ind_raw ((measurable_const.indicator hA).comap_le)
    exact h_ind_fun.symm
  have hA_amb : MeasurableSet A := (cbp.natFiltration.le n) A hA
  have hmul : ∫ ω, ((Set.indicator A (fun _ ↦ (1 : ℝ))) * cbp.randomOffspringSum n z) ω ∂P =
      ∫ ω in A, cbp.randomOffspringSum n z ω ∂P := by
    rw [← integral_indicator hA_amb]
    congr 1 with ω
    simp only [Pi.mul_apply]
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [← hmul, hind.integral_mul_eq_mul_integral
    (measurable_const.indicator hA_amb).aestronglyMeasurable
    (cbp.measurable_randomOffspringSum n z).aestronglyMeasurable,
    integral_indicator hA_amb, setIntegral_const, smul_eq_mul, mul_one,
    cbp.integral_randomOffspringSum n z]

private lemma setIntegral_sq_randomOffspringSum_sub_of_natFiltration
    (cbp : ControlledBranchingProcess Ω P) [IsProbabilityMeasure P] (n z : ℕ)
    {A : Set Ω} (hA : MeasurableSet[cbp.natFiltration n] A) :
    ∫ ω in A, (cbp.randomOffspringSum n z ω - cbp.offspringMean * cbp.controlMean z) ^ 2 ∂P =
      P.real A *
        (cbp.offspringVar * cbp.controlMean z + cbp.offspringMean ^ 2 * cbp.controlVar z) := by
  have hind : IndepFun (Set.indicator A (fun _ ↦ (1 : ℝ)))
      (fun ω ↦ (cbp.randomOffspringSum n z ω - cbp.offspringMean * cbp.controlMean z) ^ 2) P := by
    have hblock : Indep (cbp.futureSigma n) (cbp.natFiltration n) P :=
      cbp.indep_futureSigma_natFiltration n
    have h_meas_fut : Measurable[cbp.futureSigma n]
        (fun ω ↦ (cbp.randomOffspringSum n z ω - cbp.offspringMean * cbp.controlMean z) ^ 2) := by
      have h_off : ∀ j, Measurable[cbp.futureSigma n] (fun ω ↦ (cbp.offspring n j ω : ℝ)) :=
        fun j ↦ measurable_from_top.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
            (S := futureIdx n) (i := Sum.inl (n, j)) rfl)
      have hsum : @Measurable (ℕ × Ω) ℝ
          (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.futureSigma n)) inferInstance
          (fun p ↦ ∑ j ∈ Finset.range p.1, (cbp.offspring n j p.2 : ℝ)) :=
        measurable_from_prod_countable_right (mβ := cbp.futureSigma n) fun (m : ℕ) ↦
          Finset.measurable_sum (Finset.range m)
            (f := fun j ω ↦ (cbp.offspring n j ω : ℝ)) fun j _ ↦ h_off j
      have hctrl : Measurable[cbp.futureSigma n] (cbp.control n z) :=
        cbp.measurable_control_blockSigma (S := futureIdx n) rfl z
      have h_id_fut : @Measurable Ω Ω (cbp.futureSigma n) (cbp.futureSigma n) id := measurable_id
      have hpair : @Measurable Ω (ℕ × Ω) (cbp.futureSigma n)
          (@MeasurableSpace.prod ℕ Ω inferInstance (cbp.futureSigma n))
          (fun ω ↦ (cbp.control n z ω, ω)) :=
        Measurable.prodMk (m := cbp.futureSigma n) hctrl h_id_fut
      exact ((hsum.comp hpair).sub measurable_const).pow_const 2
    have h_ind_raw : Indep
        (MeasurableSpace.comap
          (fun ω ↦ (cbp.randomOffspringSum n z ω - cbp.offspringMean * cbp.controlMean z) ^ 2)
          inferInstance)
        (cbp.natFiltration n) P :=
      indep_of_indep_of_le_left hblock h_meas_fut.comap_le
    have h_ind_fun : IndepFun
        (fun ω ↦ (cbp.randomOffspringSum n z ω - cbp.offspringMean * cbp.controlMean z) ^ 2)
        (Set.indicator A (fun _ ↦ (1 : ℝ))) P :=
      indep_of_indep_of_le_right h_ind_raw ((measurable_const.indicator hA).comap_le)
    exact h_ind_fun.symm
  have hA_amb : MeasurableSet A := (cbp.natFiltration.le n) A hA
  have hmul : ∫ ω, ((Set.indicator A (fun _ ↦ (1 : ℝ))) *
      (fun ω' ↦ (cbp.randomOffspringSum n z ω' -
        cbp.offspringMean * cbp.controlMean z) ^ 2)) ω ∂P =
      ∫ ω in A, (cbp.randomOffspringSum n z ω - cbp.offspringMean * cbp.controlMean z) ^ 2 ∂P := by
    rw [← integral_indicator hA_amb]
    congr 1 with ω
    simp only [Pi.mul_apply]
    by_cases hω : ω ∈ A <;> simp [hω]
  have hmeas_sq : Measurable
      (fun ω ↦ (cbp.randomOffspringSum n z ω - cbp.offspringMean * cbp.controlMean z) ^ 2) :=
    ((cbp.measurable_randomOffspringSum n z).sub measurable_const).pow_const 2
  rw [← hmul, hind.integral_mul_eq_mul_integral
    (measurable_const.indicator hA_amb).aestronglyMeasurable
    hmeas_sq.aestronglyMeasurable,
    integral_indicator hA_amb, setIntegral_const, smul_eq_mul, mul_one,
    cbp.integral_sq_randomOffspringSum_sub n z]

/-- **Conditional expectation formula (eq. (2))**:
$E[Z_{n+1} \mid \mathcal{F}_n] = m \varepsilon(Z_n)$ almost surely whenever
$\varepsilon(Z_n)$ is integrable. -/
theorem condExp_genReal_succ_of_integrable (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n : ℕ)
    (hint_ε : Integrable (fun ω ↦ cbp.controlMean (cbp.gen n ω)) P) :
    Integrable (cbp.genReal (n + 1)) P ∧
      P[cbp.genReal (n + 1) | cbp.natFiltration n] =ᵐ[P]
        fun ω ↦ cbp.offspringMean * cbp.controlMean (cbp.gen n ω) := by
  have huniv : (⋃ z : ℕ, {ω | cbp.gen n ω = z}) = Set.univ := by ext ω; simp
  have hdisj : Pairwise fun i j ↦
      Disjoint {ω | cbp.gen n ω = i} {ω | cbp.gen n ω = j} := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hm_set : ∀ z : ℕ, MeasurableSet {ω | cbp.gen n ω = z} := fun z ↦
    cbp.measurable_gen n (measurableSet_singleton z)
  have hm_fil : ∀ z : ℕ, MeasurableSet[cbp.natFiltration n] {ω | cbp.gen n ω = z} := fun z ↦
    cbp.measurable_gen_natFiltration n (measurableSet_singleton z)
  have h_sum_ε : Summable (fun z : ℕ ↦ P.real {ω | cbp.gen n ω = z} * cbp.controlMean z) := by
    have hs := hasSum_integral_iUnion hm_set hdisj (by rw [huniv]; exact hint_ε.integrableOn)
    refine (hs.congr_fun fun z ↦ ?_).summable
    rw [setIntegral_congr_fun (hm_set z) (g := fun _ ↦ cbp.controlMean z)
        fun ω (hω : cbp.gen n ω = z) ↦ by simp [hω],
      setIntegral_const, smul_eq_mul]
  have hint_succ : Integrable (cbp.genReal (n + 1)) P := by
    rw [← integrableOn_univ, ← huniv]
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun z ↦ (((cbp.memLp_randomOffspringSum n z).integrable one_le_two).integrableOn).congr_fun
        (fun ω (hω : cbp.gen n ω = z) ↦ by simp [genReal_succ, randomOffspringSum, hω])
        (hm_set z)) ?_
    have hterm : ∀ z : ℕ, ∫ ω in {ω | cbp.gen n ω = z}, ‖cbp.genReal (n + 1) ω‖ ∂P =
        cbp.offspringMean * (P.real {ω | cbp.gen n ω = z} * cbp.controlMean z) := fun z ↦ by
      rw [setIntegral_congr_fun (hm_set z) (g := cbp.randomOffspringSum n z)
          fun ω (hω : cbp.gen n ω = z) ↦ by
            rw [Real.norm_of_nonneg (cbp.genReal_nonneg _ _)]
            simp [genReal_succ, randomOffspringSum, hω],
        cbp.setIntegral_randomOffspringSum_of_natFiltration n z (hm_fil z)]
      ring
    simp_rw [hterm]
    exact h_sum_ε.mul_left cbp.offspringMean
  refine ⟨hint_succ, (ae_eq_condExp_of_forall_setIntegral_eq (cbp.natFiltration.le n) hint_succ
    (fun A _ _ ↦ (hint_ε.const_mul cbp.offspringMean).integrableOn) (fun A hA _ ↦ ?_) ?_).symm⟩
  · have hA_amb : MeasurableSet A := (cbp.natFiltration.le n) A hA
    have hpart : (⋃ z : ℕ, A ∩ {ω | cbp.gen n ω = z}) = A := by ext ω; simp
    have hdisjA : Pairwise fun i j ↦
        Disjoint (A ∩ {ω | cbp.gen n ω = i}) (A ∩ {ω | cbp.gen n ω = j}) := fun _ _ hij ↦
      (hdisj hij).mono inter_subset_right inter_subset_right
    have hmA : ∀ z : ℕ, MeasurableSet (A ∩ {ω | cbp.gen n ω = z}) := fun z ↦
      hA_amb.inter (hm_set z)
    have hs_lhs := hasSum_integral_iUnion hmA hdisjA
      (by rw [hpart]; exact (hint_ε.const_mul cbp.offspringMean).integrableOn)
    have hs_rhs := hasSum_integral_iUnion hmA hdisjA
      (by rw [hpart]; exact hint_succ.integrableOn)
    rw [hpart] at hs_lhs hs_rhs
    refine hs_lhs.unique (hs_rhs.congr_fun fun z ↦ ?_)
    have hset_z : MeasurableSet[cbp.natFiltration n] (A ∩ {ω | cbp.gen n ω = z}) :=
      hA.inter (hm_fil z)
    have h_lhs_z : ∫ ω in A ∩ {ω | cbp.gen n ω = z},
        cbp.offspringMean * cbp.controlMean (cbp.gen n ω) ∂P =
        P.real (A ∩ {ω | cbp.gen n ω = z}) * (cbp.offspringMean * cbp.controlMean z) := by
      rw [setIntegral_congr_fun (hmA z)
          (g := fun _ ↦ cbp.offspringMean * cbp.controlMean z)
          fun ω (hω : ω ∈ A ∩ {ω | cbp.gen n ω = z}) ↦ by
            simp [show cbp.gen n ω = z from hω.2],
        setIntegral_const, smul_eq_mul]
    have h_rhs_z : ∫ ω in A ∩ {ω | cbp.gen n ω = z}, cbp.genReal (n + 1) ω ∂P =
        P.real (A ∩ {ω | cbp.gen n ω = z}) * (cbp.offspringMean * cbp.controlMean z) := by
      rw [setIntegral_congr_fun (hmA z) (g := cbp.randomOffspringSum n z)
          fun ω (hω : ω ∈ A ∩ {ω | cbp.gen n ω = z}) ↦ by
            simp [genReal_succ, randomOffspringSum, show cbp.gen n ω = z from hω.2],
        cbp.setIntegral_randomOffspringSum_of_natFiltration n z hset_z]
    rw [h_lhs_z, h_rhs_z]
  · have hmeas_ε : Measurable[cbp.natFiltration n] (fun ω ↦ cbp.controlMean (cbp.gen n ω)) :=
      (measurable_from_top : Measurable cbp.controlMean).comp (cbp.measurable_gen_natFiltration n)
    exact (measurable_const.mul hmeas_ε).aestronglyMeasurable

/-- **Conditional variance formula (eq. (3))**:
$\mathrm{Var}[Z_{n+1} \mid \mathcal{F}_n] = \sigma^2 \varepsilon(Z_n) + m^2 \nu^2(Z_n)$ almost
surely whenever $\varepsilon(Z_n)$, $\nu^2(Z_n)$, and $\varepsilon(Z_n)^2$ are integrable. -/
theorem condExp_sq_sub_condExp_genReal_succ_of_integrable (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n : ℕ)
    (hint_ε : Integrable (fun ω ↦ cbp.controlMean (cbp.gen n ω)) P)
    (hint_ν : Integrable (fun ω ↦ cbp.controlVar (cbp.gen n ω)) P)
    (hint_ε2 : Integrable (fun ω ↦ (cbp.controlMean (cbp.gen n ω)) ^ 2) P) :
    MemLp (cbp.genReal (n + 1)) 2 P ∧
      P[(fun ω ↦ (cbp.genReal (n + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen n ω)) ^ 2) |
        cbp.natFiltration n] =ᵐ[P]
        fun ω ↦ cbp.offspringVar * cbp.controlMean (cbp.gen n ω) +
          cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen n ω) := by
  have huniv : (⋃ z : ℕ, {ω | cbp.gen n ω = z}) = Set.univ := by ext ω; simp
  have hdisj : Pairwise fun i j ↦
      Disjoint {ω | cbp.gen n ω = i} {ω | cbp.gen n ω = j} := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)
  have hm_set : ∀ z : ℕ, MeasurableSet {ω | cbp.gen n ω = z} := fun z ↦
    cbp.measurable_gen n (measurableSet_singleton z)
  have hm_fil : ∀ z : ℕ, MeasurableSet[cbp.natFiltration n] {ω | cbp.gen n ω = z} := fun z ↦
    cbp.measurable_gen_natFiltration n (measurableSet_singleton z)
  have h_sum_ε : Summable (fun z : ℕ ↦ P.real {ω | cbp.gen n ω = z} * cbp.controlMean z) := by
    have hs := hasSum_integral_iUnion hm_set hdisj (by rw [huniv]; exact hint_ε.integrableOn)
    refine (hs.congr_fun fun z ↦ ?_).summable
    rw [setIntegral_congr_fun (hm_set z) (g := fun _ ↦ cbp.controlMean z)
        fun ω (hω : cbp.gen n ω = z) ↦ by simp [hω],
      setIntegral_const, smul_eq_mul]
  have h_sum_ν : Summable (fun z : ℕ ↦ P.real {ω | cbp.gen n ω = z} * cbp.controlVar z) := by
    have hs := hasSum_integral_iUnion hm_set hdisj (by rw [huniv]; exact hint_ν.integrableOn)
    refine (hs.congr_fun fun z ↦ ?_).summable
    rw [setIntegral_congr_fun (hm_set z) (g := fun _ ↦ cbp.controlVar z)
        fun ω (hω : cbp.gen n ω = z) ↦ by simp [hω],
      setIntegral_const, smul_eq_mul]
  have hint_cvar : Integrable
      (fun ω ↦ (cbp.genReal (n + 1) ω -
        cbp.offspringMean * cbp.controlMean (cbp.gen n ω)) ^ 2) P := by
    rw [← integrableOn_univ, ← huniv]
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun z ↦ (((cbp.memLp_randomOffspringSum n z).sub
        (memLp_const (cbp.offspringMean * cbp.controlMean z))).integrable_sq.integrableOn).congr_fun
        (fun ω (hω : cbp.gen n ω = z) ↦ by simp [genReal_succ, randomOffspringSum, hω])
        (hm_set z)) ?_
    have hterm : ∀ z : ℕ, ∫ ω in {ω | cbp.gen n ω = z},
        ‖(cbp.genReal (n + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen n ω)) ^ 2‖ ∂P =
        cbp.offspringVar * (P.real {ω | cbp.gen n ω = z} * cbp.controlMean z) +
          cbp.offspringMean ^ 2 * (P.real {ω | cbp.gen n ω = z} * cbp.controlVar z) := fun z ↦ by
      rw [setIntegral_congr_fun (hm_set z)
          (g := fun ω ↦ (cbp.randomOffspringSum n z ω -
            cbp.offspringMean * cbp.controlMean z) ^ 2)
          fun ω (hω : cbp.gen n ω = z) ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            simp [genReal_succ, randomOffspringSum, hω],
        cbp.setIntegral_sq_randomOffspringSum_sub_of_natFiltration n z (hm_fil z)]
      ring
    simp_rw [hterm]
    exact (h_sum_ε.mul_left cbp.offspringVar).add (h_sum_ν.mul_left (cbp.offspringMean ^ 2))
  have hmem2 : MemLp (cbp.genReal (n + 1)) 2 P := by
    rw [memLp_two_iff_integrable_sq (cbp.measurable_genReal (n + 1)).aestronglyMeasurable]
    have hbound : ∀ ω, (cbp.genReal (n + 1) ω) ^ 2 ≤
        2 * (cbp.genReal (n + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen n ω)) ^ 2 +
          2 * cbp.offspringMean ^ 2 * (cbp.controlMean (cbp.gen n ω)) ^ 2 := fun ω ↦ by
      have hsq : 0 ≤ (cbp.genReal (n + 1) ω -
          2 * (cbp.offspringMean * cbp.controlMean (cbp.gen n ω))) ^ 2 := sq_nonneg _
      nlinarith
    refine Integrable.mono'
      ((hint_cvar.const_mul 2).add (hint_ε2.const_mul (2 * cbp.offspringMean ^ 2)))
      ((cbp.measurable_genReal (n + 1)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound ω
  have hint_rhs : Integrable (fun ω ↦ cbp.offspringVar * cbp.controlMean (cbp.gen n ω) +
      cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen n ω)) P :=
    (hint_ε.const_mul _).add (hint_ν.const_mul _)
  refine ⟨hmem2, (ae_eq_condExp_of_forall_setIntegral_eq (cbp.natFiltration.le n) hint_cvar
    (fun A _ _ ↦ hint_rhs.integrableOn) (fun A hA _ ↦ ?_) ?_).symm⟩
  · have hA_amb : MeasurableSet A := (cbp.natFiltration.le n) A hA
    have hpart : (⋃ z : ℕ, A ∩ {ω | cbp.gen n ω = z}) = A := by ext ω; simp
    have hdisjA : Pairwise fun i j ↦
        Disjoint (A ∩ {ω | cbp.gen n ω = i}) (A ∩ {ω | cbp.gen n ω = j}) := fun _ _ hij ↦
      (hdisj hij).mono inter_subset_right inter_subset_right
    have hmA : ∀ z : ℕ, MeasurableSet (A ∩ {ω | cbp.gen n ω = z}) := fun z ↦
      hA_amb.inter (hm_set z)
    have hs_lhs := hasSum_integral_iUnion hmA hdisjA (by rw [hpart]; exact hint_rhs.integrableOn)
    have hs_rhs := hasSum_integral_iUnion hmA hdisjA (by rw [hpart]; exact hint_cvar.integrableOn)
    rw [hpart] at hs_lhs hs_rhs
    refine hs_lhs.unique (hs_rhs.congr_fun fun z ↦ ?_)
    have hset_z : MeasurableSet[cbp.natFiltration n] (A ∩ {ω | cbp.gen n ω = z}) :=
      hA.inter (hm_fil z)
    have h_lhs_z : ∫ ω in A ∩ {ω | cbp.gen n ω = z},
        (cbp.offspringVar * cbp.controlMean (cbp.gen n ω) +
          cbp.offspringMean ^ 2 * cbp.controlVar (cbp.gen n ω)) ∂P =
        P.real (A ∩ {ω | cbp.gen n ω = z}) *
          (cbp.offspringVar * cbp.controlMean z +
            cbp.offspringMean ^ 2 * cbp.controlVar z) := by
      rw [setIntegral_congr_fun (hmA z)
          (g := fun _ ↦ cbp.offspringVar * cbp.controlMean z +
            cbp.offspringMean ^ 2 * cbp.controlVar z)
          fun ω (hω : ω ∈ A ∩ {ω | cbp.gen n ω = z}) ↦ by
            simp [show cbp.gen n ω = z from hω.2],
        setIntegral_const, smul_eq_mul]
    have h_rhs_z : ∫ ω in A ∩ {ω | cbp.gen n ω = z},
        (cbp.genReal (n + 1) ω - cbp.offspringMean * cbp.controlMean (cbp.gen n ω)) ^ 2 ∂P =
        P.real (A ∩ {ω | cbp.gen n ω = z}) *
          (cbp.offspringVar * cbp.controlMean z +
            cbp.offspringMean ^ 2 * cbp.controlVar z) := by
      rw [setIntegral_congr_fun (hmA z)
          (g := fun ω ↦ (cbp.randomOffspringSum n z ω -
            cbp.offspringMean * cbp.controlMean z) ^ 2)
          fun ω (hω : ω ∈ A ∩ {ω | cbp.gen n ω = z}) ↦ by
            simp [genReal_succ, randomOffspringSum, show cbp.gen n ω = z from hω.2],
        cbp.setIntegral_sq_randomOffspringSum_sub_of_natFiltration n z hset_z]
    rw [h_lhs_z, h_rhs_z]
  · have hmeas_ε : Measurable[cbp.natFiltration n] (fun ω ↦ cbp.controlMean (cbp.gen n ω)) :=
      (measurable_from_top : Measurable cbp.controlMean).comp (cbp.measurable_gen_natFiltration n)
    have hmeas_ν : Measurable[cbp.natFiltration n] (fun ω ↦ cbp.controlVar (cbp.gen n ω)) :=
      (measurable_from_top : Measurable cbp.controlVar).comp (cbp.measurable_gen_natFiltration n)
    exact ((measurable_const.mul hmeas_ε).add (measurable_const.mul hmeas_ν)).aestronglyMeasurable

end ConditionalMoments

end ControlledBranchingProcess

end Papers.arxiv_2112_09887
