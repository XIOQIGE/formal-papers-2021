module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.Comp
public import Papers.arxiv_2110_00800.Defs
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Strategic Classification: Best Response, Controlled Markov Chain, and Algorithm 2

Formalization of the strategic classification empirical distribution, exact agent best response,
random block coordinate gradient ascent (`RBCD`) controlled Markov chain, path-space realization,
and Algorithm 2 (with minibatch learner SA updates) from Sections 2.1, Appendix A.2, and
Appendix D of Qiang Li and Hoi-To Wai, *"State Dependent Performative
Prediction with Stochastic Approximation"* (`arXiv:2110.00800v1`).

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_00800.empiricalDist`, `Papers.arxiv_2110_00800.bestResponse`,
  `Papers.arxiv_2110_00800.existsUnique_isMaxOn_utility`,
  `Papers.arxiv_2110_00800.rbcdObjective`, `Papers.arxiv_2110_00800.bestResponseVec`,
  `Papers.arxiv_2110_00800.shiftedEmpiricalDist`,
  `Papers.arxiv_2110_00800.isMaxOn_rbcdObjective_iff`.
- `Papers.arxiv_2110_00800.batchSubsets`, `Papers.arxiv_2110_00800.choose_pred_div_choose`,
  `Papers.arxiv_2110_00800.abrNextD`, `Papers.arxiv_2110_00800.abrNextState`,
  `Papers.arxiv_2110_00800.iteratedKernelExpect`, `Papers.arxiv_2110_00800.abrDKernel`,
  `Papers.arxiv_2110_00800.abrKernel`,
  `Papers.arxiv_2110_00800.exists_abr_isControlledMarkovSA`,
  `Papers.arxiv_2110_00800.alg2NextX`, `Papers.arxiv_2110_00800.minibatchSAStep`,
  `Papers.arxiv_2110_00800.sum_minibatchSAStep_eq`.

## Source correspondence

- `main.tex`: §2.1 lines 290–326, Appendix A.2 lines 675–718, Appendix D lines 1459–1542.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Empirical Distribution, Exact Best Response, and Separable Objective -/

/-- Uniform empirical distribution `(m : ℝ≥0∞)⁻¹ • ∑ i : Fin m, Measure.dirac (d i)`
of `m` agents. -/
def empiricalDist {Z : Type*} [MeasurableSpace Z] {m : ℕ} (d : Fin m → Z) : Measure Z :=
  (m : ℝ≥0∞)⁻¹ • ∑ i : Fin m, Measure.dirac (d i)

theorem empiricalDist_def {Z : Type*} [MeasurableSpace Z] {m : ℕ} (d : Fin m → Z) :
    empiricalDist d = (m : ℝ≥0∞)⁻¹ • ∑ i : Fin m, Measure.dirac (d i) := by rfl

/-- When `m ≠ 0`, `empiricalDist d` is a probability measure on `Z`. -/
instance instIsProbabilityMeasureEmpiricalDist {Z : Type*} [MeasurableSpace Z] {m : ℕ}
    [NeZero m] (d : Fin m → Z) : IsProbabilityMeasure (empiricalDist d) where
  measure_univ := by
    rw [empiricalDist_def, smul_apply, FunLike.coe_sum, Finset.sum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)

/-- Bochner expectation under `empiricalDist d` equals `(m : ℝ)⁻¹ • ∑ i : Fin m, f (d i)`. -/
@[simp]
theorem integral_empiricalDist {Z F : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} (d : Fin m → Z)
    (f : Z → F) :
    ∫ z, f z ∂(empiricalDist d) = (m : ℝ)⁻¹ • ∑ i : Fin m, f (d i) := by
  rw [empiricalDist_def, integral_smul_measure,
    integral_finsetSum_measure (fun i _ ↦ MeasureTheory.integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Coordinatewise coupling upper bound on `1`-Wasserstein distance between empirical laws. -/
theorem wassersteinEDist_empiricalDist_le {Z : Type*} [MeasurableSpace Z] [PseudoMetricSpace Z]
    (hd : Measurable fun p : Z × Z ↦ edist p.1 p.2) {m : ℕ} (d₁ d₂ : Fin m → Z) :
    TauCeti.wassersteinEDist 1 (empiricalDist d₁) (empiricalDist d₂) ≤
      (m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, edist (d₁ i) (d₂ i) := by
  have hsum : ∀ s : Finset (Fin m),
      TauCeti.IsCoupling (∑ i ∈ s, Measure.dirac (d₁ i, d₂ i))
        (∑ i ∈ s, Measure.dirac (d₁ i)) (∑ i ∈ s, Measure.dirac (d₂ i)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [TauCeti.isCoupling_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      exact (TauCeti.isCoupling_dirac_dirac (d₁ a) (d₂ a)).add ih
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral hd one_ne_zero ENNReal.one_ne_top
    ((hsum Finset.univ).smul (m : ℝ≥0∞)⁻¹)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine hle.trans_eq ?_
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  exact congrArg ((m : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ lintegral_dirac' _ hd)

/-- Agent exact best response `argmax_{z'} U(z'; d₀, θ)`, defaulting to `0` if none exists. -/
def bestResponse {Z E : Type*} [Zero Z] (U : Z → Z → E → ℝ) (d₀ : Z) (θ : E) : Z :=
  @dite Z (∃ zStar : Z, IsMaxOn (fun z' ↦ U z' d₀ θ) Set.univ zStar)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem bestResponse_def {Z E : Type*} [Zero Z] (U : Z → Z → E → ℝ) (d₀ : Z) (θ : E) :
    bestResponse U d₀ θ =
      @dite Z (∃ zStar : Z, IsMaxOn (fun z' ↦ U z' d₀ θ) Set.univ zStar)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

private lemma isMaxOn_iff_isMinOn_neg {Z : Type*} {f : Z → ℝ} {z : Z} :
    IsMaxOn f Set.univ z ↔ IsMinOn (fun x ↦ -f x) Set.univ z := by
  simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, eventually_principal, Set.mem_univ,
    true_implies, neg_le_neg_iff]

/-- Separable `m`-agent maximization objective `∑ i : Fin m, U (d i) (d_bar i) θ`. -/
def rbcdObjective {Z E : Type*} {m : ℕ} (U : Z → Z → E → ℝ) (d_bar : Fin m → Z) (θ : E)
    (d : Fin m → Z) : ℝ :=
  ∑ i : Fin m, U (d i) (d_bar i) θ

@[simp, grind =]
theorem rbcdObjective_apply {Z E : Type*} {m : ℕ} (U : Z → Z → E → ℝ) (d_bar : Fin m → Z) (θ : E)
    (d : Fin m → Z) : rbcdObjective U d_bar θ d = ∑ i : Fin m, U (d i) (d_bar i) θ := by rfl

/-- Coordinatewise exact best-response dataset `i ↦ bestResponse U (d_bar i) θ`. -/
def bestResponseVec {Z E : Type*} [Zero Z] {m : ℕ} (U : Z → Z → E → ℝ) (d_bar : Fin m → Z)
    (θ : E) : Fin m → Z :=
  fun i ↦ bestResponse U (d_bar i) θ

@[simp, grind =]
theorem bestResponseVec_apply {Z E : Type*} [Zero Z] {m : ℕ} (U : Z → Z → E → ℝ)
    (d_bar : Fin m → Z) (θ : E) (i : Fin m) :
    bestResponseVec U d_bar θ i = bestResponse U (d_bar i) θ := by rfl

section BestResponse

variable {Z E : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Existence and uniqueness of the exact agent best response under strong concavity and
smoothness. -/
theorem existsUnique_isMaxOn_utility {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {μ_U L_U : ℝ}
    {d₀ : Z} {θ : E} (hμ : 0 < μ_U)
    (hconv : StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' d₀ θ))
    (hsmooth : TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' d₀ θ) (fun z' ↦ -gradU z' d₀ θ)) :
    ∃! zStar : Z, IsMaxOn (fun z' ↦ U z' d₀ θ) Set.univ zStar := by
  simp_rw [isMaxOn_iff_isMinOn_neg]
  exact Performative.existsUnique_isMinOn_univ_of_strongConvexOn_hasLipschitzGrad hμ hconv hsmooth

/-- Under strong concavity and smoothness, `bestResponse U d₀ θ` maximizes `z' ↦ U z' d₀ θ`. -/
theorem isMaxOn_bestResponse {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {μ_U L_U : ℝ}
    {d₀ : Z} {θ : E} (hμ : 0 < μ_U)
    (hconv : StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' d₀ θ))
    (hsmooth : TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' d₀ θ) (fun z' ↦ -gradU z' d₀ θ)) :
    IsMaxOn (fun z' ↦ U z' d₀ θ) Set.univ (bestResponse U d₀ θ) := by
  obtain ⟨zStar, hz, _⟩ := existsUnique_isMaxOn_utility hμ hconv hsmooth
  have hex : ∃ z' : Z, IsMaxOn (fun z'' ↦ U z'' d₀ θ) Set.univ z' := ⟨zStar, hz⟩
  rw [bestResponse_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- Uniqueness characterization `IsMaxOn (U · d₀ θ) Set.univ z' ↔ z' = bestResponse U d₀ θ`. -/
theorem isMaxOn_iff_eq_bestResponse {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {μ_U L_U : ℝ}
    {d₀ z' : Z} {θ : E} (hμ : 0 < μ_U)
    (hconv : StrongConvexOn Set.univ μ_U (fun z'' ↦ -U z'' d₀ θ))
    (hsmooth : TauCeti.HasLipschitzGrad L_U (fun z'' ↦ -U z'' d₀ θ)
      (fun z'' ↦ -gradU z'' d₀ θ)) :
    IsMaxOn (fun z'' ↦ U z'' d₀ θ) Set.univ z' ↔ z' = bestResponse U d₀ θ := by
  obtain ⟨zStar, _, huniq⟩ := existsUnique_isMaxOn_utility hμ hconv hsmooth
  have hbr := huniq _ (isMaxOn_bestResponse hμ hconv hsmooth)
  exact ⟨fun h ↦ (huniq z' h).trans hbr.symm, fun h ↦ h ▸ isMaxOn_bestResponse hμ hconv hsmooth⟩

/-- First-order optimality `gradU (bestResponse U d₀ θ) d₀ θ = 0` at the exact best response. -/
theorem gradU_bestResponse_eq_zero {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z} {μ_U L_U : ℝ}
    {d₀ : Z} {θ : E} (hμ : 0 < μ_U)
    (hconv : StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' d₀ θ))
    (hsmooth : TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' d₀ θ) (fun z' ↦ -gradU z' d₀ θ)) :
    gradU (bestResponse U d₀ θ) d₀ θ = 0 :=
  neg_eq_zero.mp (hsmooth.grad_eq_zero_of_isMin
    (isMaxOn_iff_isMinOn_neg.mp (isMaxOn_bestResponse hμ hconv hsmooth)))

/-- Unique global maximization of `rbcdObjective`: `d` is optimal iff
`d = bestResponseVec U d_bar θ`. -/
theorem isMaxOn_rbcdObjective_iff {m : ℕ} {U : Z → Z → E → ℝ} {gradU : Z → Z → E → Z}
    {μ_U L_U : ℝ} {d_bar d : Fin m → Z} {θ : E} (hμ : 0 < μ_U)
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ μ_U (fun z' ↦ -U z' (d_bar i) θ))
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad L_U (fun z' ↦ -U z' (d_bar i) θ)
      (fun z' ↦ -gradU z' (d_bar i) θ)) :
    IsMaxOn (rbcdObjective U d_bar θ) Set.univ d ↔ d = bestResponseVec U d_bar θ := by
  simp only [IsMaxOn, IsMaxFilter, eventually_principal, Set.mem_univ, true_implies,
    rbcdObjective_apply]
  have hbr : ∀ i : Fin m, ∀ z' : Z,
      U z' (d_bar i) θ ≤ U (bestResponse U (d_bar i) θ) (d_bar i) θ :=
    fun i z' ↦ isMaxOn_bestResponse hμ (hconv i) (hsmooth i) (Set.mem_univ z')
  refine ⟨fun hmax ↦ funext fun j ↦ by_contra fun hne ↦ ?_, fun h d' ↦ ?_⟩
  · have hlt_j : U (d j) (d_bar j) θ < U (bestResponse U (d_bar j) θ) (d_bar j) θ :=
      lt_of_le_of_ne (hbr j (d j)) fun heq ↦ hne <|
        (isMaxOn_iff_eq_bestResponse hμ (hconv j) (hsmooth j)).mp fun z' _ ↦
          (hbr j z').trans heq.symm.le
    exact (not_le_of_gt
        (Finset.sum_lt_sum (fun i _ ↦ hbr i (d i)) ⟨j, Finset.mem_univ j, hlt_j⟩))
      (hmax (bestResponseVec U d_bar θ))
  · subst h; exact Finset.sum_le_sum fun i _ ↦ hbr i (d' i)

end BestResponse

/-- Shifted empirical performative distribution `𝒟(θ)` supported on
`bestResponseVec U d_bar θ`. -/
def shiftedEmpiricalDist {Z E : Type*} [Zero Z] [MeasurableSpace Z] {m : ℕ}
    (U : Z → Z → E → ℝ) (d_bar : Fin m → Z) (θ : E) : Measure Z :=
  empiricalDist (bestResponseVec U d_bar θ)

theorem shiftedEmpiricalDist_def {Z E : Type*} [Zero Z] [MeasurableSpace Z] {m : ℕ}
    (U : Z → Z → E → ℝ) (d_bar : Fin m → Z) :
    shiftedEmpiricalDist U d_bar = fun θ ↦ empiricalDist (bestResponseVec U d_bar θ) := by rfl

@[simp, grind =]
theorem shiftedEmpiricalDist_apply {Z E : Type*} [Zero Z] [MeasurableSpace Z] {m : ℕ}
    (U : Z → Z → E → ℝ) (d_bar : Fin m → Z) (θ : E) :
    shiftedEmpiricalDist U d_bar θ = empiricalDist (bestResponseVec U d_bar θ) := by rfl

instance instIsProbabilityMeasureShiftedEmpiricalDist {Z E : Type*} [Zero Z] [MeasurableSpace Z]
    {m : ℕ} [NeZero m] (U : Z → Z → E → ℝ) (d_bar : Fin m → Z) (θ : E) :
    IsProbabilityMeasure (shiftedEmpiricalDist U d_bar θ) := by
  rw [shiftedEmpiricalDist_apply]; infer_instance

/-! ### 2. Adapted Best-Response Controlled Markov Chain and Algorithm 2 -/

/-- Family of all `b`-element agent subsets `ℐ ⊆ Fin m`. -/
def batchSubsets (m b : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard b

theorem batchSubsets_def (m b : ℕ) :
    batchSubsets m b = (Finset.univ : Finset (Fin m)).powersetCard b := by rfl

@[simp]
theorem card_batchSubsets (m b : ℕ) : (batchSubsets m b).card = m.choose b := by
  rw [batchSubsets_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact number of `b`-element subsets of `Fin m` containing a given coordinate `j : Fin m`. -/
theorem card_filter_mem_batchSubsets {m b : ℕ} (hb1 : 1 ≤ b) (j : Fin m) :
    ((batchSubsets m b).filter (fun I ↦ j ∈ I)).card = (m - 1).choose (b - 1) := by
  have herase : ((Finset.univ : Finset (Fin m)).erase j).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [← herase, ← Finset.card_powersetCard (b - 1)]
  refine Finset.card_bij (fun I _ ↦ I.erase j) (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
    (fun J hJ ↦ ?_)
  · rw [Finset.mem_filter, batchSubsets_def, Finset.mem_powersetCard] at hI
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase j hI.1.1,
      by rw [Finset.card_erase_of_mem hI.2, hI.1.2]⟩
  · rw [Finset.mem_filter] at hI₁ hI₂
    rw [← Finset.insert_erase hI₁.2, heq, Finset.insert_erase hI₂.2]
  · rw [Finset.mem_powersetCard] at hJ
    have hjJ : j ∉ J := fun hj ↦ (Finset.notMem_erase j Finset.univ) (hJ.1 hj)
    refine ⟨insert j J, ?_, Finset.erase_insert hjJ⟩
    rw [Finset.mem_filter, batchSubsets_def, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjJ, hJ.2]; omega⟩,
      Finset.mem_insert_self j J⟩

/-- Coordinate inclusion probability `((m - 1).choose (b - 1)) / (m.choose b) = b / m`. -/
theorem choose_pred_div_choose {m b : ℕ} (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    ((m - 1).choose (b - 1) : ℝ) / (m.choose b : ℝ) = (b : ℝ) / (m : ℝ) := by
  have hnat : m * (m - 1).choose (b - 1) = m.choose b * b := by
    have h := Nat.add_one_mul_choose_eq (m - 1) (b - 1)
    rwa [show (m - 1) + 1 = m by omega, show (b - 1) + 1 = b by omega] at h
  have hreal : (m : ℝ) * ((m - 1).choose (b - 1) : ℝ) = (m.choose b : ℝ) * (b : ℝ) := by
    exact_mod_cast hnat
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (m.choose b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbm).ne'
  rw [div_eq_div_iff hch_ne hm_ne]; linarith

/-- One-step adapted best-response dataset update for selected subset `I`. -/
def abrNextD {Z E : Type*} [Add Z] [SMul ℝ Z] {m : ℕ} (gradU : Z → Z → E → Z)
    (d_bar : Fin m → Z) (α : ℝ) (θ : E) (d : Fin m → Z) (I : Finset (Fin m)) : Fin m → Z :=
  fun j ↦ if j ∈ I then d j + α • gradU (d j) (d_bar j) θ else d j

@[simp, grind =]
theorem abrNextD_apply {Z E : Type*} [Add Z] [SMul ℝ Z] {m : ℕ} (gradU : Z → Z → E → Z)
    (d_bar : Fin m → Z) (α : ℝ) (θ : E) (d : Fin m → Z) (I : Finset (Fin m)) (j : Fin m) :
    abrNextD gradU d_bar α θ d I j =
      if j ∈ I then d j + α • gradU (d j) (d_bar j) θ else d j := by rfl

/-- Joint controlled Markov state update `(d', d'_i)` on `(Fin m → Z) × Z`. -/
def abrNextState {Z E : Type*} [Add Z] [SMul ℝ Z] {m : ℕ} (gradU : Z → Z → E → Z)
    (d_bar : Fin m → Z) (α : ℝ) (θ : E) (s : (Fin m → Z) × Z)
    (p : Finset (Fin m) × Fin m) : (Fin m → Z) × Z :=
  (abrNextD gradU d_bar α θ s.1 p.1, abrNextD gradU d_bar α θ s.1 p.1 p.2)

@[simp, grind =]
theorem abrNextState_apply {Z E : Type*} [Add Z] [SMul ℝ Z] {m : ℕ} (gradU : Z → Z → E → Z)
    (d_bar : Fin m → Z) (α : ℝ) (θ : E) (s : (Fin m → Z) × Z) (p : Finset (Fin m) × Fin m) :
    abrNextState gradU d_bar α θ s p =
      (abrNextD gradU d_bar α θ s.1 p.1, abrNextD gradU d_bar α θ s.1 p.1 p.2) := by rfl

private def uniformDiracKernel {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (S : Finset ι) (F : ι → α → β) (hF : ∀ i ∈ S, Measurable (F i)) : Kernel α β where
  toFun a := (S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (F i a)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have hsum : ∀ a, ((S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (F i a)) s =
        (S.card : ℝ≥0∞)⁻¹ * ∑ i ∈ S, s.indicator 1 (F i a) := fun a ↦ by
      rw [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      exact congrArg ((S.card : ℝ≥0∞)⁻¹ * ·)
        (Finset.sum_congr rfl fun i _ ↦ Measure.dirac_apply' (F i a) hs)
    simp_rw [hsum]
    exact (Finset.measurable_fun_sum S fun i hi ↦
      measurable_one.indicator (hF i hi hs)).const_mul _

private lemma uniformDiracKernel_apply {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (S : Finset ι) (F : ι → α → β) (hF : ∀ i ∈ S, Measurable (F i)) (a : α) :
    uniformDiracKernel S F hF a = (S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, Measure.dirac (F i a) := by rfl

private lemma isMarkovKernel_uniformDiracKernel {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {S : Finset ι} (hS : S.Nonempty) (F : ι → α → β)
    (hF : ∀ i ∈ S, Measurable (F i)) : IsMarkovKernel (uniformDiracKernel S F hF) := by
  refine ⟨fun a ↦ ⟨?_⟩⟩
  rw [uniformDiracKernel_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)

private lemma uniformDiracKernel_pow_succ_apply {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (F : ι → α → α) (hF : ∀ i ∈ S, Measurable (F i)) (k : ℕ) (a : α) :
    ((uniformDiracKernel S F hF) ^ (k + 1)) a =
      (S.card : ℝ≥0∞)⁻¹ • ∑ i ∈ S, ((uniformDiracKernel S F hF) ^ k) (F i a) := by
  rw [Kernel.pow_add _ k 1, pow_one, Kernel.comp_apply]
  ext s hs
  rw [Measure.bind_apply hs ((uniformDiracKernel S F hF) ^ k).aemeasurable,
    uniformDiracKernel_apply, lintegral_smul_measure, lintegral_finsetSum_measure,
    smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  exact congrArg ((S.card : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦
    lintegral_dirac' (F i a) (Kernel.measurable_coe ((uniformDiracKernel S F hF) ^ k) hs))

private lemma integrable_uniformDiracKernel_pow {α ι F_sp : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp] (S : Finset ι)
    (F : ι → α → α) (hF : ∀ i ∈ S, Measurable (F i)) (g : α → F_sp) :
    ∀ (k : ℕ) (a : α), Integrable g (((uniformDiracKernel S F hF) ^ k) a)
  | 0, a => by
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    exact MeasureTheory.integrable_dirac (by simp)
  | k + 1, a => by
    by_cases hS : S.Nonempty
    · rw [uniformDiracKernel_pow_succ_apply]
      exact (integrable_finsetSum_measure.mpr fun i _ ↦
        integrable_uniformDiracKernel_pow S F hF g k (F i a)).smul_measure
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS.card_pos.ne'))
    · have hsum0 : ∑ i ∈ S, (uniformDiracKernel S F hF ^ k) (F i a) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ False.elim (hS ⟨i, hi⟩)
      rw [uniformDiracKernel_pow_succ_apply, hsum0, smul_zero]
      exact integrable_zero_measure

private lemma integral_uniformDiracKernel_pow_succ {α ι F_sp : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]
    (S : Finset ι) (F : ι → α → α) (hF : ∀ i ∈ S, Measurable (F i))
    (g : α → F_sp) (k : ℕ) (a : α) :
    ∫ x, g x ∂(((uniformDiracKernel S F hF) ^ (k + 1)) a) =
      (S.card : ℝ)⁻¹ • ∑ i ∈ S, ∫ x, g x ∂(((uniformDiracKernel S F hF) ^ k) (F i a)) := by
  rw [uniformDiracKernel_pow_succ_apply, integral_smul_measure,
    integral_finsetSum_measure (fun i _ ↦ integrable_uniformDiracKernel_pow S F hF g k (F i a))]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- `k`-step iterated Markov transition expectation `(κ ^ k) f s`. -/
def iteratedKernelExpect {S F : Type*} [MeasurableSpace S] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (κ : Kernel S S) (k : ℕ) (f : S → F) (s : S) : F :=
  kernelExpect (κ ^ k) f s

theorem iteratedKernelExpect_def {S F : Type*} [MeasurableSpace S] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (κ : Kernel S S) (k : ℕ) (f : S → F) :
    iteratedKernelExpect κ k f = kernelExpect (κ ^ k) f := by rfl

@[simp, grind =]
theorem iteratedKernelExpect_apply {S F : Type*} [MeasurableSpace S] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (κ : Kernel S S) (k : ℕ) (f : S → F) (s : S) :
    iteratedKernelExpect κ k f s = ∫ s', f s' ∂((κ ^ k) s) :=
  kernelExpect_apply (κ ^ k) f s

theorem iteratedKernelExpect_zero {S F : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (κ : Kernel S S) (f : S → F)
    (s : S) : iteratedKernelExpect κ 0 f s = f s := by
  rw [iteratedKernelExpect_apply, pow_zero, Kernel.one_def, Kernel.id_apply, integral_dirac]

section ABRKernels

variable {Z E : Type*} [MeasurableSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

private lemma measurable_abrNextD {m : ℕ} {gradU : Z → Z → E → Z} {d_bar : Fin m → Z}
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ)
    (I : Finset (Fin m)) :
    Measurable fun q : E × (Fin m → Z) ↦ abrNextD gradU d_bar α q.1 q.2 I := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : j ∈ I <;> simp only [abrNextD_apply, hj, ↓reduceIte]
  · have hd_j : Measurable fun q : E × (Fin m → Z) ↦ q.2 j :=
      (measurable_pi_apply j).comp measurable_snd
    exact hd_j.add (((hgrad_m j).comp (measurable_fst.prodMk hd_j)).const_smul α)
  · exact (measurable_pi_apply j).comp measurable_snd

/-- Joint measurability of the one-step state transition `abrNextState` with respect to
`(θ, s)`. -/
theorem measurable_abrNextState_joint {m : ℕ} {gradU : Z → Z → E → Z} {d_bar : Fin m → Z}
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ)
    (p : Finset (Fin m) × Fin m) :
    Measurable fun q : E × ((Fin m → Z) × Z) ↦ abrNextState gradU d_bar α q.1 q.2 p := by
  have hd' : Measurable fun q : E × ((Fin m → Z) × Z) ↦
      abrNextD gradU d_bar α q.1 q.2.1 p.1 :=
    (measurable_abrNextD hgrad_m α p.1).comp (measurable_fst.prodMk measurable_snd.fst)
  exact hd'.prodMk ((measurable_pi_apply p.2).comp hd')

private lemma measurable_abrNextState_slice {m : ℕ} {gradU : Z → Z → E → Z} {d_bar : Fin m → Z}
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ) (θ : E)
    (p : Finset (Fin m) × Fin m) :
    Measurable fun s : (Fin m → Z) × Z ↦ abrNextState gradU d_bar α θ s p :=
  (measurable_abrNextState_joint hgrad_m α p).comp (measurable_const.prodMk measurable_id)

/-- Frozen-parameter RBCD transition kernel on `Fin m → Z`. -/
def abrDKernel {m : ℕ} (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    (α : ℝ) (θ : E) : Kernel (Fin m → Z) (Fin m → Z) :=
  uniformDiracKernel (batchSubsets m b) (fun I d ↦ abrNextD gradU d_bar α θ d I)
    (fun I _ ↦ (measurable_abrNextD hgrad_m α I).comp (measurable_const.prodMk measurable_id))

theorem abrDKernel_apply {m : ℕ} (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    (α : ℝ) (θ : E) (d : Fin m → Z) :
    abrDKernel gradU d_bar b hgrad_m α θ d =
      (m.choose b : ℝ≥0∞)⁻¹ • ∑ I ∈ batchSubsets m b,
        Measure.dirac (abrNextD gradU d_bar α θ d I) := by
  change uniformDiracKernel _ _ _ d = _; rw [uniformDiracKernel_apply, card_batchSubsets]

theorem isMarkovKernel_abrDKernel {m b : ℕ} (hbm : b ≤ m) (gradU : Z → Z → E → Z)
    (d_bar : Fin m → Z)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    (α : ℝ) (θ : E) :
    IsMarkovKernel (abrDKernel gradU d_bar b hgrad_m α θ) := by
  refine isMarkovKernel_uniformDiracKernel ?_ _ _
  rw [← Finset.card_pos, card_batchSubsets]; exact Nat.choose_pos hbm

/-- Integrability of any observable against `((abrDKernel ...) ^ k) d`. -/
theorem integrable_abrDKernel_pow {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    (α : ℝ) (θ : E) (g : (Fin m → Z) → F) (k : ℕ) (d : Fin m → Z) :
    Integrable g (((abrDKernel gradU d_bar b hgrad_m α θ) ^ k) d) :=
  integrable_uniformDiracKernel_pow _ _ _ g k d

/-- One-step recursion for `iteratedKernelExpect` under `abrDKernel`. -/
theorem iteratedKernelExpect_abrDKernel_succ {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    (α : ℝ) (θ : E) (g : (Fin m → Z) → F) (k : ℕ) (d : Fin m → Z) :
    iteratedKernelExpect (abrDKernel gradU d_bar b hgrad_m α θ) (k + 1) g d =
      (m.choose b : ℝ)⁻¹ • ∑ I ∈ batchSubsets m b,
        iteratedKernelExpect (abrDKernel gradU d_bar b hgrad_m α θ) k g
          (abrNextD gradU d_bar α θ d I) := by
  have h := integral_uniformDiracKernel_pow_succ (batchSubsets m b)
    (fun I d' ↦ abrNextD gradU d_bar α θ d' I)
    (fun I _ ↦ (measurable_abrNextD hgrad_m α I).comp (measurable_const.prodMk measurable_id))
    g k d
  simp_rw [iteratedKernelExpect_apply]
  rw [card_batchSubsets] at h
  exact h

/-- Controlled Markov transition kernel `P` for Strategic Classification with Adapted Best
Response, assigning mass `1 / (m.choose b * m)` to each `(I, i) ∈ batchSubsets m b ×ˢ univ`. -/
def abrKernel {m : ℕ} (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ) :
    Kernel (E × ((Fin m → Z) × Z)) ((Fin m → Z) × Z) :=
  uniformDiracKernel (batchSubsets m b ×ˢ (Finset.univ : Finset (Fin m)))
    (fun p q ↦ abrNextState gradU d_bar α q.1 q.2 p)
    (fun p _ ↦ measurable_abrNextState_joint hgrad_m α p)

theorem abrKernel_apply {m : ℕ} (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ)
    (q : E × ((Fin m → Z) × Z)) :
    abrKernel gradU d_bar b hgrad_m α q = ((m.choose b * m : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ p ∈ batchSubsets m b ×ˢ (Finset.univ : Finset (Fin m)),
        Measure.dirac (abrNextState gradU d_bar α q.1 q.2 p) := by
  change uniformDiracKernel _ _ _ q = _
  rw [uniformDiracKernel_apply, Finset.card_product, card_batchSubsets, Finset.card_univ,
    Fintype.card_fin]

/-- Whenever `m > 0` (`[NeZero m]`) and `b ≤ m`, `abrKernel` is a Markov kernel. -/
theorem isMarkovKernel_abrKernel {m b : ℕ} [NeZero m] (hbm : b ≤ m) (gradU : Z → Z → E → Z)
    (d_bar : Fin m → Z)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ) :
    IsMarkovKernel (abrKernel gradU d_bar b hgrad_m α) := by
  refine isMarkovKernel_uniformDiracKernel ?_ _ _
  rw [← Finset.card_pos, Finset.card_product, card_batchSubsets, Finset.card_univ,
    Fintype.card_fin]
  exact Nat.mul_pos (Nat.choose_pos hbm) (Nat.pos_of_ne_zero (NeZero.ne m))

private lemma sliceKernel_abrKernel_eq_uniformDirac {m : ℕ} (gradU : Z → Z → E → Z)
    (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ) (θ : E) :
    sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ =
      uniformDiracKernel (batchSubsets m b ×ˢ (Finset.univ : Finset (Fin m)))
        (fun p s ↦ abrNextState gradU d_bar α θ s p)
        (fun p _ ↦ measurable_abrNextState_slice hgrad_m α θ p) := by
  ext s t ht; rw [sliceKernel_apply]; rfl

/-- Integrability of any observable against `((sliceKernel (abrKernel ...) θ) ^ k) s`. -/
theorem integrable_sliceKernel_abrKernel_pow {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1)
    (α : ℝ) (θ : E) (f : ((Fin m → Z) × Z) → F) (k : ℕ) (s : (Fin m → Z) × Z) :
    Integrable f (((sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) ^ k) s) := by
  rw [sliceKernel_abrKernel_eq_uniformDirac]
  exact integrable_uniformDiracKernel_pow _ _ _ f k s

/-- One-step recursion for `iteratedKernelExpect` under `sliceKernel (abrKernel ...) θ`. -/
theorem iteratedKernelExpect_sliceKernel_abrKernel_succ {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (gradU : Z → Z → E → Z)
    (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ) (θ : E)
    (f : ((Fin m → Z) × Z) → F) (k : ℕ) (s : (Fin m → Z) × Z) :
    iteratedKernelExpect (sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) (k + 1) f s =
      ((m.choose b * m : ℕ) : ℝ)⁻¹ •
        ∑ p ∈ batchSubsets m b ×ˢ (Finset.univ : Finset (Fin m)),
          iteratedKernelExpect (sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) k f
            (abrNextState gradU d_bar α θ s p) := by
  have h := integral_uniformDiracKernel_pow_succ
    (batchSubsets m b ×ˢ (Finset.univ : Finset (Fin m)))
    (fun p s' ↦ abrNextState gradU d_bar α θ s' p)
    (fun p _ ↦ measurable_abrNextState_slice hgrad_m α θ p) f k s
  rw [iteratedKernelExpect_apply, sliceKernel_abrKernel_eq_uniformDirac, h, Finset.card_product,
    card_batchSubsets, Finset.card_univ, Fintype.card_fin]
  simp_rw [← sliceKernel_abrKernel_eq_uniformDirac gradU d_bar b hgrad_m α θ,
    ← iteratedKernelExpect_apply]

/-- Exact one-step expectation formula for `abrKernel`. -/
theorem kernelExpect_sliceKernel_abrKernel {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (gradU : Z → Z → E → Z) (d_bar : Fin m → Z) (b : ℕ)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ) (θ : E)
    (f : ((Fin m → Z) × Z) → F) (s : (Fin m → Z) × Z) :
    kernelExpect (sliceKernel (abrKernel gradU d_bar b hgrad_m α) θ) f s =
      ((m.choose b * m : ℕ) : ℝ)⁻¹ •
        ∑ p ∈ batchSubsets m b ×ˢ (Finset.univ : Finset (Fin m)),
          f (abrNextState gradU d_bar α θ s p) := by
  have h := iteratedKernelExpect_sliceKernel_abrKernel_succ gradU d_bar b hgrad_m α θ f 0 s
  simp_rw [iteratedKernelExpect_zero] at h
  rw [zero_add, iteratedKernelExpect_apply, pow_one, ← kernelExpect_apply] at h
  exact h

/-- Path-space realization of the adapted best-response state-dependent SA process
(`IsControlledMarkovSA`). -/
theorem exists_abr_isControlledMarkovSA {m b : ℕ} [NeZero m] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [BorelSpace E] (hbm : b ≤ m)
    (gradU : Z → Z → E → Z) (d_bar : Fin m → Z)
    (hgrad_m : ∀ j : Fin m, Measurable fun q : E × Z ↦ gradU q.2 (d_bar j) q.1) (α : ℝ)
    (gradL : E → Z → E) (hgradL_m : StronglyMeasurable (Function.uncurry gradL))
    (γ : ℕ → ℝ) (θ₀ : E) (s₀ : (Fin m → Z) × Z) :
    ∃ (P_Ω : Measure (ℕ → (Fin m → Z) × Z)) (_ : IsProbabilityMeasure P_Ω)
      (θ : ℕ → (ℕ → (Fin m → Z) × Z) → E) (S : ℕ → (ℕ → (Fin m → Z) × Z) → (Fin m → Z) × Z),
      (∀ ω, θ 0 ω = θ₀) ∧ (∀ ω, S 0 ω = s₀) ∧
        IsControlledMarkovSA P_Ω Filtration.piLE (abrKernel gradU d_bar b hgrad_m α)
          (fun θ' s' ↦ gradL θ' s'.2) γ θ S := by
  let _ := isMarkovKernel_abrKernel hbm gradU d_bar hgrad_m α
  have hsm : StronglyMeasurable (Function.uncurry fun (θ' : E) (s' : (Fin m → Z) × Z) ↦
      gradL θ' s'.2) := hgradL_m.comp_measurable (measurable_fst.prodMk measurable_snd.snd)
  exact exists_isControlledMarkovSA (abrKernel gradU d_bar b hgrad_m α) hsm γ θ₀ s₀

end ABRKernels

/-- **Algorithm 2 feature-only agent update**: adapts features `x_i` while keeping labels
`y_i`. -/
def alg2NextX {X Y E : Type*} [Add X] [SMul ℝ X] {m : ℕ} (gradUX : X → X × Y → E → X)
    (z_bar : Fin m → X × Y) (α : ℝ) (θ : E) (x : Fin m → X) (I : Finset (Fin m)) : Fin m → X :=
  fun j ↦ if j ∈ I then x j + α • gradUX (x j) (z_bar j) θ else x j

@[simp, grind =]
theorem alg2NextX_apply {X Y E : Type*} [Add X] [SMul ℝ X] {m : ℕ} (gradUX : X → X × Y → E → X)
    (z_bar : Fin m → X × Y) (α : ℝ) (θ : E) (x : Fin m → X) (I : Finset (Fin m)) (j : Fin m) :
    alg2NextX gradUX z_bar α θ x I j =
      if j ∈ I then x j + α • gradUX (x j) (z_bar j) θ else x j := by rfl

/-- Embedding `(x_i, y_i)` into `X × Y` with zero label gradient identifies `alg2NextX` with
`abrNextD`. -/
theorem abrNextD_alg2_eq {X Y E : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] {m : ℕ} (gradUX : X → X × Y → E → X) (z_bar : Fin m → X × Y) (α : ℝ) (θ : E)
    (x : Fin m → X) (I : Finset (Fin m)) :
    abrNextD (fun z z₀ θ' ↦ (gradUX z.1 z₀ θ', (0 : Y))) z_bar α θ
      (fun j ↦ (x j, (z_bar j).2)) I =
      fun j ↦ (alg2NextX gradUX z_bar α θ x I j, (z_bar j).2) := by
  ext j <;> by_cases hj : j ∈ I <;> simp [abrNextD_apply, alg2NextX_apply, hj]

/-- **Minibatch learner SA update** `θ - (γ / |I_hat|) • ∑ j ∈ I_hat, gradL θ (d j)`
(Appendix D, `main.tex:1525-1527`). -/
def minibatchSAStep {E Z : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (gradL : E → Z → E) (γ : ℝ) (θ : E) (d : Fin m → Z) (I_hat : Finset (Fin m)) : E :=
  θ - (γ / (I_hat.card : ℝ)) • ∑ j ∈ I_hat, gradL θ (d j)

@[simp, grind =]
theorem minibatchSAStep_apply {E Z : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (gradL : E → Z → E) (γ : ℝ) (θ : E) (d : Fin m → Z) (I_hat : Finset (Fin m)) :
    minibatchSAStep gradL γ θ d I_hat =
      θ - (γ / (I_hat.card : ℝ)) • ∑ j ∈ I_hat, gradL θ (d j) := by rfl

/-- Singleton minibatch `{i}` (`b_hat = 1`) recovers the standard single-sample `saStep`. -/
theorem minibatchSAStep_singleton {E Z : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (gradL : E → Z → E) (γ : ℝ) (θ : E) (d : Fin m → Z) (i : Fin m) :
    minibatchSAStep gradL γ θ d {i} = saStep gradL γ θ (d i) := by
  simp [minibatchSAStep_apply, saStep_apply]

/-- Uniform average of `minibatchSAStep` over `batchSubsets m b_hat` equals single-agent SA
expectation. -/
theorem sum_minibatchSAStep_eq {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m b_hat : ℕ} (hb1 : 1 ≤ b_hat) (hbm : b_hat ≤ m) (gradL : E → Z → E) (γ : ℝ) (θ : E)
    (d : Fin m → Z) :
    (m.choose b_hat : ℝ)⁻¹ • ∑ I_hat ∈ batchSubsets m b_hat, minibatchSAStep gradL γ θ d I_hat =
      θ - (γ / (m : ℝ)) • ∑ j : Fin m, gradL θ (d j) := by
  have hch_ne : (m.choose b_hat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbm).ne'
  have hb_ne : (b_hat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hswap : ∑ I_hat ∈ batchSubsets m b_hat, ∑ j ∈ I_hat, gradL θ (d j) =
      ((m - 1).choose (b_hat - 1) : ℝ) • ∑ j : Fin m, gradL θ (d j) := by
    trans ∑ I_hat ∈ batchSubsets m b_hat, ∑ j : Fin m, if j ∈ I_hat then gradL θ (d j) else 0
    · refine Finset.sum_congr rfl fun I_hat _ ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_mem_batchSubsets hb1 j,
        ← Nat.cast_smul_eq_nsmul ℝ]
  have hsum : ∑ I_hat ∈ batchSubsets m b_hat, minibatchSAStep gradL γ θ d I_hat =
      (m.choose b_hat : ℝ) • θ -
        (γ / (b_hat : ℝ)) • ∑ I_hat ∈ batchSubsets m b_hat, ∑ j ∈ I_hat, gradL θ (d j) := by
    rw [Finset.sum_congr rfl (fun I_hat hI ↦ by
      rw [minibatchSAStep_apply, (Finset.mem_powersetCard.mp hI).2]),
      Finset.sum_sub_distrib, Finset.sum_const, card_batchSubsets, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum]
  rw [hsum, hswap, smul_sub, smul_smul, inv_mul_cancel₀ hch_ne, one_smul, smul_smul, smul_smul]
  congr 2
  calc
    (m.choose b_hat : ℝ)⁻¹ * (γ / (b_hat : ℝ)) * ((m - 1).choose (b_hat - 1) : ℝ)
        = (γ / (b_hat : ℝ)) * (((m - 1).choose (b_hat - 1) : ℝ) / (m.choose b_hat : ℝ)) := by ring
    _ = (γ / (b_hat : ℝ)) * ((b_hat : ℝ) / (m : ℝ)) := by rw [choose_pred_div_choose hb1 hbm]
    _ = γ / (m : ℝ) := by field_simp [hb_ne]

end Papers.arxiv_2110_00800
end
