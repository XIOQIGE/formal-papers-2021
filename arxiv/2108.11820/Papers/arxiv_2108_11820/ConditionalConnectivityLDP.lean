module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. K. Boahen, T. Katsekpor, K.
   Doku-Amponsah, "Large deviations for spatial telecommunication systems: The boolean
   model", arXiv:2108.11820v1, https://arxiv.org/abs/2108.11820. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.InverseContraction
public import PaperLib.Probability.LargeDeviations.PoissonMeasureEntropy
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2108_11820.Model
public import Papers.arxiv_2108_11820.ConditionalAndJoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.EReal.Operations

/-!
# Conditional Large Deviation Principle for the Empirical Connectivity Measure

This module proves Lemma `\label{thm:Main2}` of A. K. Boahen, T. Katsekpor, and K. Doku-Amponsah,
*Large deviations for spatial telecommunication systems: The boolean model* (`arXiv:2108.11820`,
Section 4, `main.tex:588-685`), under the standard Lean axioms:

1. **Symmetric edge-integral and MGF identities** (`integral_connFiniteMeasureOfEdges_symm`,
   `half_mul_lam_mul_integral_connFiniteMeasureOfEdges_symm`,
   `integral_exp_condConnectivityLaw_symm`).
2. **Asymptotic edge-sum limit** (`tendsto_inv_mul_sum_clamp01_mul`).
3. **Weak and full conditional LDPs** (`hasWeakLDP_condConnectivityLaw`,
   `hasLDP_condConnectivityLaw`, `hasLDP_condConnectivityLaw_markSpace`) at speed `invSpeed lam`
   with good symmetric rate `conditionalSymmRate (symmConnRefMeasure ψ ω)`.
4. **Source erratum disproof** (`not_hasLDP_condConnectivityLaw_conditionalRate`,
   `not_hasLDP_condConnectivityLaw_conditionalRate_markSpace`): standard-Lean-axioms refutation of
   omitting endpoint swap symmetry in Equations `(6)`/`(8)` (`main.tex:594, 678`), with a 3D
   spatial Boolean model witness.

## Source correspondence

- `main.tex`: Section 4, Lemma
  `\label{thm:Main2}` (`main.tex:588-602`), Equations `\label{6}`, `\label{8}`
  (`main.tex:594-685`).

## Formalization Notes

Equations `\label{6}` (`main.tex:594`) and `\label{8}` (`main.tex:678`) omit the constraint that
`π` is swap-symmetric (`π.map Prod.swap = π`) in `I_ω(π)` for undirected empirical connectivity
measures `L_2^o`. The true rate function is `conditionalSymmRate`, whereas `conditionalRate` fails
`HasLDP` whenever `symmConnRefMeasure ψ ω` charges an off-diagonal point.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
  TauCeti.Probability BoundedContinuousFunction
open scoped ENNReal NNReal BoundedContinuousFunction Pointwise

namespace Papers.arxiv_2108_11820

/-! ### 1. Symmetric edge-integral and MGF identities -/

section SymmetricEdgeMGF

variable {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- Exact integral of a swap-symmetric bounded continuous function against
`connFiniteMeasureOfEdges`. -/
theorem integral_connFiniteMeasureOfEdges_symm (lam : ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) (f : BoundedSymmBCF Z) :
    ∫ q, f.1 q ∂(connFiniteMeasureOfEdges lam k z A : Measure (Z × Z)) =
      (Real.toNNReal lam⁻¹ : ℝ) * ∑ e : {e : Fin k × Fin k // e.1 < e.2},
        if A e then 2 * f.1 (z e.1.1, z e.1.2) else 0 := by
  rw [integral_connFiniteMeasureOfEdges lam k z A f.1.continuous.measurable]
  congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs
  · rw [show (z e.1.2, z e.1.1) = (z e.1.1, z e.1.2).swap from rfl, f.2, two_mul]
  · rfl

/-- Scaled symmetric edge-sum identity for `0 < lam`. -/
theorem half_mul_lam_mul_integral_connFiniteMeasureOfEdges_symm {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) (z : ℕ → Z) (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) (f : BoundedSymmBCF Z) :
    2⁻¹ * (lam * ∫ q, f.1 q ∂(connFiniteMeasureOfEdges lam k z A : Measure (Z × Z))) =
      ∑ e : {e : Fin k × Fin k // e.1 < e.2}, if A e then f.1 (z e.1.1, z e.1.2) else 0 := by
  rw [integral_connFiniteMeasureOfEdges_symm, Real.coe_toNNReal _ (inv_nonneg.2 hlam.le),
    ← mul_assoc lam, mul_inv_cancel₀ hlam.ne', one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> [ring; simp]

/-- Conditional MGF of `lam * ∫ f.1 dπ` under `condConnectivityLaw` for `f : BoundedSymmBCF Z`. -/
theorem integral_exp_condConnectivityLaw_symm {lam : ℝ} (hlam : 0 < lam) (p : Z → Z → ℝ)
    (k : ℕ) (z : ℕ → Z) (f : BoundedSymmBCF Z) :
    ∫ nu, Real.exp (lam * ∫ q, f.1 q ∂(nu : Measure (Z × Z))) ∂(condConnectivityLaw lam p k z) =
      ∏ e : {e : Fin k × Fin k // e.1 < e.2}, (1 - clamp01 (p (z e.1.1) (z e.1.2)) +
        clamp01 (p (z e.1.1) (z e.1.2)) * Real.exp (2 * f.1 (z e.1.1, z e.1.2))) := by
  rw [integral_exp_condConnectivityLaw hlam p k z f.1.continuous.measurable]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [show (z e.1.2, z e.1.1) = (z e.1.1, z e.1.2).swap from rfl, f.2, two_mul]

private def symmBCF (f : (Z × Z) →ᵇ ℝ) : BoundedSymmBCF Z :=
  ⟨(2⁻¹ : ℝ) • (f + f.compContinuous ⟨Prod.swap, continuous_swap⟩), fun p ↦ by
    simp only [smul_apply, add_apply, compContinuous_apply, ContinuousMap.coe_mk,
      Prod.swap_swap, smul_eq_mul]; ring⟩

private lemma integral_symmBCF_of_symm (τ : FiniteMeasure (Z × Z))
    (hτ : IsSymmetricFiniteMeasure τ) (g : (Z × Z) →ᵇ ℝ) :
    ∫ p, (symmBCF g).1 p ∂(τ : Measure (Z × Z)) = ∫ p, g p ∂(τ : Measure (Z × Z)) := by
  have hswap : ∫ p, g p.swap ∂(τ : Measure (Z × Z)) = ∫ p, g p ∂(τ : Measure (Z × Z)) := by
    have h := integral_map measurable_swap.aemeasurable g.continuous.aestronglyMeasurable
      (μ := (τ : Measure (Z × Z)))
    rwa [(isSymmetricFiniteMeasure_iff τ).mp hτ, eq_comm] at h
  have hadd := integral_add (g.integrable (τ : Measure (Z × Z)))
    ((g.compContinuous ⟨Prod.swap, continuous_swap⟩).integrable (τ : Measure (Z × Z)))
  change ∫ p, (2⁻¹ : ℝ) * (g p + (g.compContinuous ⟨Prod.swap, continuous_swap⟩) p)
    ∂(τ : Measure (Z × Z)) = _
  rw [integral_const_mul, hadd]
  change (2⁻¹ : ℝ) * (∫ p, g p ∂(τ : Measure (Z × Z)) +
    ∫ p, g p.swap ∂(τ : Measure (Z × Z))) = _
  rw [hswap]; ring

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (f : β → Measure α) (S : Set α) : (∑ b ∈ s, f b) S = ∑ b ∈ s, f b S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private lemma eventually_mul_clamp01_le {Z : Type*} {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ} {B : ℝ} (hB : ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop) :
    ∀ᶠ n in atTop, ∀ u v, lam n * clamp01 (p n u v) ≤ max B 0 + 1 := by
  filter_upwards [Metric.tendstoUniformly_iff.1
    (tendstoUniformly_mul_clamp01 hlam hB hp_unif) 1 zero_lt_one] with n hn u v
  have h1 := hn (u, v); rw [Real.dist_eq, abs_sub_comm] at h1
  change |lam n * clamp01 (p n u v) - ψ u v| < 1 at h1
  linarith [(abs_lt.1 h1).2, (hB u v).2.trans (le_max_left B 0)]

end SymmetricEdgeMGF

/-! ### 2. Asymptotic edge-sum limit and analytic estimates -/

section AsymptoticEdgeSum

private lemma card_offDiag_le_sq (k : ℕ) :
    (Fintype.card {e : Fin k × Fin k // e.1 < e.2} : ℝ) ≤ (k : ℝ) ^ 2 := by
  rw [card_offDiagPairs]
  exact (simpleGraph_edgeCount_le_sq_div_two k).trans (half_le_self (sq_nonneg _))

private def prodTriEquiv (k : ℕ) :
    (Fin k ⊕ {e : Fin k × Fin k // e.1 < e.2} ⊕ {e : Fin k × Fin k // e.1 < e.2}) ≃
      Fin k × Fin k where
  toFun := fun | Sum.inl i => (i, i)
               | Sum.inr (Sum.inl e) => (e.1.1, e.1.2)
               | Sum.inr (Sum.inr e) => (e.1.2, e.1.1)
  invFun := fun q ↦ if h1 : q.1 < q.2 then Sum.inr (Sum.inl ⟨q, h1⟩)
    else if h2 : q.2 < q.1 then Sum.inr (Sum.inr ⟨(q.2, q.1), h2⟩) else Sum.inl q.1
  left_inv := fun | Sum.inl _ => by simp | Sum.inr (Sum.inl e) => by simp [e.2]
                  | Sum.inr (Sum.inr e) => by simp [not_lt_of_gt e.2, e.2]
  right_inv := fun ⟨_, _⟩ ↦ by
    dsimp only; split_ifs with h1 h2
    · rfl
    · rfl
    · exact Prod.ext rfl (le_antisymm (not_lt.1 h2) (not_lt.1 h1))

private lemma sum_offDiag_of_symm {k : ℕ} (a : Fin k → Fin k → ℝ) (ha : ∀ i j, a j i = a i j) :
    ∑ e : {e : Fin k × Fin k // e.1 < e.2}, a e.1.1 e.1.2 =
      2⁻¹ * (∑ i : Fin k, ∑ j : Fin k, a i j - ∑ i : Fin k, a i i) := by
  have hprod : ∑ q : Fin k × Fin k, a q.1 q.2 = (∑ i : Fin k, a i i) +
      (∑ e : {e : Fin k × Fin k // e.1 < e.2}, a e.1.1 e.1.2) +
      (∑ e : {e : Fin k × Fin k // e.1 < e.2}, a e.1.2 e.1.1) := by
    rw [← (prodTriEquiv k).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]; rfl
  have hsym : ∑ e : {e : Fin k × Fin k // e.1 < e.2}, a e.1.2 e.1.1 =
      ∑ e : {e : Fin k × Fin k // e.1 < e.2}, a e.1.1 e.1.2 :=
    Finset.sum_congr rfl fun e _ ↦ ha e.1.1 e.1.2
  rw [Fintype.sum_prod_type] at hprod; rw [hsym] at hprod; linarith

private lemma integral_empiricalMarkFiniteMeasure {Z : Type*} [MeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (z : ℕ → Z) {φ : Z → ℝ} (hφ : Measurable φ) :
    ∫ x, φ x ∂(empiricalMarkFiniteMeasure lam k z : Measure Z) =
      lam⁻¹ * ∑ i : Fin k, φ (z i) := by
  classical
  have hdir : ∀ s : Finset (Fin k), Integrable φ (∑ i ∈ s, Measure.dirac (z i)) ∧
      ∫ a, φ a ∂(∑ i ∈ s, Measure.dirac (z i)) = ∑ i ∈ s, φ (z i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have h0 : Integrable φ (Measure.dirac (z i)) :=
        integrable_dirac' hφ.stronglyMeasurable (by simp)
      rw [Finset.sum_insert hi, Finset.sum_insert hi, integral_add_measure h0 ih.1,
        integral_dirac' φ (z i) hφ.stronglyMeasurable, ih.2]
      exact ⟨h0.add_measure ih.1, rfl⟩
  rw [empiricalMarkFiniteMeasure_toMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 hlam.le), smul_eq_mul,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ Measure.dirac (z i)) k, (hdir Finset.univ).2]

private lemma integral_prod_empiricalMark {Z : Type*} [TopologicalSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (z : ℕ → Z) (F : (Z × Z) →ᵇ ℝ) :
    ∫ q, F q ∂((empiricalMarkFiniteMeasure lam k z).prod
        (empiricalMarkFiniteMeasure lam k z) : Measure (Z × Z)) =
      (lam⁻¹) ^ 2 * ∑ i : Fin k, ∑ j : Fin k, F (z i, z j) := by
  let ω := empiricalMarkFiniteMeasure lam k z
  rw [FiniteMeasure.toMeasure_prod,
    integral_prod F (F.integrable ((ω : Measure Z).prod (ω : Measure Z)))]
  have hin : ∀ x : Z, ∫ y, F (x, y) ∂(ω : Measure Z) = lam⁻¹ * ∑ j : Fin k, F (x, z j) :=
    fun x ↦ integral_empiricalMarkFiniteMeasure hlam k z
      (F.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  simp_rw [hin]
  have hm : Measurable (fun x : Z ↦ lam⁻¹ * ∑ j : Fin k, F (x, z j)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      (F.continuous.comp (continuous_id.prodMk continuous_const)).measurable)
  rw [integral_empiricalMarkFiniteMeasure hlam k z hm, ← Finset.mul_sum, ← mul_assoc, ← sq]

private lemma inv_mul_card_eq_mass {Z : Type*} [MeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (z : ℕ → Z) :
    lam⁻¹ * (k : ℝ) = ((empiricalMarkFiniteMeasure lam k z).mass : ℝ) := by
  have h1 := integral_empiricalMarkFiniteMeasure hlam k z
    (φ := fun _ : Z ↦ (1 : ℝ)) measurable_const
  simp only [integral_const, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  rw [Measure.real, ← (empiricalMarkFiniteMeasure lam k z).ennreal_mass, ENNReal.coe_toReal] at h1
  exact h1.symm

/-- Asymptotic edge-sum limit for `BoundedSymmBCF Z`:
`(lam n)⁻¹ * ∑_{i < j} clamp01 (p n (z n i) (z n j)) * h (z n i, z n j) →
  2⁻¹ * ∫ q, h.1 q ∂(symmConnRefMeasure ψ ω)`. -/
theorem tendsto_inv_mul_sum_clamp01_mul {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop)
    {k : ℕ → ℕ} {z : ℕ → ℕ → Z} {ω : FiniteMeasure Z}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω))
    (h : BoundedSymmBCF Z) :
    Tendsto (fun n ↦ (lam n)⁻¹ * ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
        clamp01 (p n (z n e.1.1) (z n e.1.2)) * h.1 (z n e.1.1, z n e.1.2))
      atTop (𝓝 (2⁻¹ * ∫ q, h.1 q ∂(symmConnRefMeasure ψ ω : Measure (Z × Z)))) := by
  obtain ⟨B, hB⟩ := hψ_bdd
  let ψB : (Z × Z) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨Function.uncurry ψ, hψ_cont⟩ (max B 0) fun q₁ q₂ ↦ by
      rw [Real.dist_eq]; change |ψ q₁.1 q₁.2 - ψ q₂.1 q₂.2| ≤ max B 0
      exact abs_sub_le_iff.2 ⟨by linarith [(hB q₁.1 q₁.2).2, le_max_left B 0, (hB q₂.1 q₂.2).1],
        by linarith [(hB q₂.1 q₂.2).2, le_max_left B 0, (hB q₁.1 q₁.2).1]⟩
  let ωSeq : ℕ → FiniteMeasure Z := fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)
  let diag : ℕ → ℝ := fun n ↦
    2⁻¹ * (lam n)⁻¹ ^ 2 * ∑ i : Fin (k n), ψ (z n i) (z n i) * h.1 (z n i, z n i)
  let main : ℕ → ℝ := fun n ↦ 2⁻¹ * ∫ q, h.1 q ∂(symmConnRefMeasure ψ (ωSeq n) : Measure (Z × Z))
  let psiSum : ℕ → ℝ := fun n ↦ (lam n)⁻¹ ^ 2 *
    ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
      ψ (z n e.1.1) (z n e.1.2) * h.1 (z n e.1.1, z n e.1.2)
  let empSum : ℕ → ℝ := fun n ↦ (lam n)⁻¹ *
    ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
      clamp01 (p n (z n e.1.1) (z n e.1.2)) * h.1 (z n e.1.1, z n e.1.2)
  have hmain_lim : Tendsto main atTop
      (𝓝 (2⁻¹ * ∫ q, h.1 q ∂(symmConnRefMeasure ψ ω : Measure (Z × Z)))) :=
    (((FiniteMeasure.continuous_integral_boundedContinuousFunction h.1).comp
      (continuous_symmConnRefMeasure hψ_cont ⟨B, hB⟩)).continuousAt.tendsto.comp hω).const_mul 2⁻¹
  have hmass_lim : Tendsto (fun n ↦ ((ωSeq n).mass : ℝ)) atTop (𝓝 (ω.mass : ℝ)) :=
    (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.tendsto.comp hω
  have hdiag_lim : Tendsto diag atTop (𝓝 0) := by
    have hbd0 : Tendsto (fun n ↦ 2⁻¹ * (max B 0 * ‖h.1‖) *
        ((lam n)⁻¹ * ((ωSeq n).mass : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (((tendsto_inv_atTop_zero.comp hlam).mul hmass_lim).const_mul (2⁻¹ * (max B 0 * ‖h.1‖)))
    refine squeeze_zero_norm' ?_ hbd0
    filter_upwards [hlam.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs]; dsimp only [diag]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hsum_le : |∑ i : Fin (k n), ψ (z n i) (z n i) * h.1 (z n i, z n i)| ≤
        (k n : ℝ) * (max B 0 * ‖h.1‖) := by
      calc |∑ i : Fin (k n), ψ (z n i) (z n i) * h.1 (z n i, z n i)|
          ≤ ∑ i : Fin (k n), |ψ (z n i) (z n i) * h.1 (z n i, z n i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (k n), max B 0 * ‖h.1‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (hB _ _).1]
            exact mul_le_mul ((hB _ _).2.trans (le_max_left B 0))
              (Real.norm_eq_abs _ ▸ h.1.norm_coe_le_norm _) (abs_nonneg _) (le_max_right B 0)
        _ = (k n : ℝ) * (max B 0 * ‖h.1‖) := by simp
    calc 2⁻¹ * (lam n)⁻¹ ^ 2 * |∑ i : Fin (k n), ψ (z n i) (z n i) * h.1 (z n i, z n i)|
        ≤ 2⁻¹ * (lam n)⁻¹ ^ 2 * ((k n : ℝ) * (max B 0 * ‖h.1‖)) := by gcongr
      _ = 2⁻¹ * (max B 0 * ‖h.1‖) * ((lam n)⁻¹ * ((lam n)⁻¹ * (k n : ℝ))) := by ring
      _ = _ := by rw [inv_mul_card_eq_mass hn (k n) (z n)]
  have hpsi_eq : ∀ᶠ n in atTop, psiSum n = main n - diag n := by
    filter_upwards [hlam.eventually_gt_atTop 0] with n hn
    have href : ∫ q, h.1 q ∂(symmConnRefMeasure ψ (ωSeq n) : Measure (Z × Z)) =
        ∫ q, (ψB * h.1) q ∂((ωSeq n).prod (ωSeq n) : Measure (Z × Z)) := by
      have hm : Measurable (fun q : Z × Z ↦ ENNReal.ofReal (ψ q.1 q.2)) :=
        ENNReal.measurable_ofReal.comp hψ_cont.measurable
      rw [symmConnRefMeasure_toMeasure ψ (ωSeq n) ⟨B, hB⟩,
        integral_withDensity_eq_integral_toReal_smul hm
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
        simp [ψB, ENNReal.toReal_ofReal (hB q.1 q.2).1, smul_eq_mul, Function.uncurry])
    have href2 : ∫ q, h.1 q ∂(symmConnRefMeasure ψ (ωSeq n) : Measure (Z × Z)) =
        (lam n)⁻¹ ^ 2 * ∑ i : Fin (k n), ∑ j : Fin (k n),
          ψ (z n i) (z n j) * h.1 (z n i, z n j) := by
      rw [href, integral_prod_empiricalMark hn (k n) (z n) (ψB * h.1)]; simp [ψB, Function.uncurry]
    have htri := sum_offDiag_of_symm (fun i j : Fin (k n) ↦
      ψ (z n i) (z n j) * h.1 (z n i, z n j)) fun i j ↦ by
        rw [hψ_symm, show (z n j, z n i) = (z n i, z n j).swap from rfl, h.2]
    dsimp only [psiSum, main, diag]; rw [htri, href2]; ring
  have hpsi_lim : Tendsto psiSum atTop
      (𝓝 (2⁻¹ * ∫ q, h.1 q ∂(symmConnRefMeasure ψ ω : Measure (Z × Z)))) := by
    have h0 := hmain_lim.sub hdiag_lim; rw [sub_zero] at h0
    exact h0.congr' (hpsi_eq.mono fun _ h ↦ h.symm)
  have hdiff_lim : Tendsto (fun n ↦ empSum n - psiSum n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := (‖h.1‖ + 1) * ((ω.mass : ℝ) + 1) ^ 2 + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let δ : ℝ := ε / M; have hδ : 0 < δ := div_pos hε hM
    filter_upwards [hlam.eventually_gt_atTop 0,
      Metric.tendstoUniformly_iff.1 (tendstoUniformly_mul_clamp01 hlam hB hp_unif) δ hδ,
      hmass_lim.eventually (Iic_mem_nhds (lt_add_of_pos_right _ zero_lt_one))] with n hn hlam_u hmn
    let E := {e : Fin (k n) × Fin (k n) // e.1 < e.2}
    rw [Real.dist_eq, sub_zero]
    have hemp_eq : empSum n = (lam n)⁻¹ ^ 2 * ∑ e : E,
        (lam n * clamp01 (p n (z n e.1.1) (z n e.1.2))) * h.1 (z n e.1.1, z n e.1.2) := by
      dsimp only [empSum]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by field_simp [hn.ne']
    rw [hemp_eq]; dsimp only [psiSum]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    have hterm_le : ∀ e : E, |(lam n * clamp01 (p n (z n e.1.1) (z n e.1.2))) *
        h.1 (z n e.1.1, z n e.1.2) -
        ψ (z n e.1.1) (z n e.1.2) * h.1 (z n e.1.1, z n e.1.2)| ≤ δ * ‖h.1‖ := fun e ↦ by
      rw [← sub_mul, abs_mul]
      have hdist := hlam_u (z n e.1.1, z n e.1.2); rw [Real.dist_eq, abs_sub_comm] at hdist
      exact mul_le_mul hdist.le (Real.norm_eq_abs _ ▸ h.1.norm_coe_le_norm _) (abs_nonneg _) hδ.le
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e _ ↦ hterm_le e)) (by positivity)) ?_
    calc (lam n)⁻¹ ^ 2 * ∑ _e : E, (δ * ‖h.1‖)
        = (lam n)⁻¹ ^ 2 * (Fintype.card E : ℝ) * (δ * ‖h.1‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (lam n)⁻¹ ^ 2 * (k n : ℝ) ^ 2 * (δ * ‖h.1‖) := by gcongr; exact card_offDiag_le_sq (k n)
      _ = ((ωSeq n).mass : ℝ) ^ 2 * (δ * ‖h.1‖) := by
          rw [← inv_mul_card_eq_mass hn (k n) (z n)]; ring
      _ ≤ ((ω.mass : ℝ) + 1) ^ 2 * (δ * (‖h.1‖ + 1)) := by gcongr; linarith
      _ < δ * M := by have := mul_pos hδ zero_lt_one; dsimp [M]; nlinarith
      _ = ε := div_mul_cancel₀ ε hM.ne'
  simpa only [sub_add_cancel, zero_add] using hdiff_lim.add hpsi_lim

private lemma abs_log_one_add_sub_le_sq {x : ℝ} (hx : |x| ≤ 2⁻¹) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hx0 : 0 ≤ 1 + x := by linarith [(abs_le.1 hx).1]
  have hz : ‖(x : ℂ)‖ ≤ 2⁻¹ := by simpa [Real.norm_eq_abs] using hx
  have h1 := Complex.norm_log_one_add_sub_self_le (hz.trans_lt (by norm_num))
  have heq : Complex.log (1 + (x : ℂ)) - (x : ℂ) = ((Real.log (1 + x) - x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hx0, Complex.ofReal_sub]
  rw [heq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h1
  have hinv : (1 - |x|)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc |Real.log (1 + x) - x| ≤ x ^ 2 * (1 - |x|)⁻¹ / 2 := h1
    _ ≤ x ^ 2 * 2 / 2 := by gcongr
    _ = x ^ 2 := by ring

end AsymptoticEdgeSum

/-! ### 3. Compact-set weak LDP upper bound -/

section CompactUpperBound

private lemma integrable_condConnectivityLaw {Z : Type*} [MeasurableSpace Z]
    (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    {F : FiniteMeasure (Z × Z) → ℝ} (hF : Measurable F) :
    Integrable F (condConnectivityLaw lam p k z) := by
  classical
  rw [condConnectivityLaw_def]
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha]
  exact ((integrable_dirac' hF.stronglyMeasurable (by simp)).smul_measure
    ENNReal.ofReal_ne_top).add_measure ih

private lemma markov_condConnectivityLaw_exp_bcf {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] {lam : ℝ} (hlam : 0 ≤ lam)
    (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z) (g : (Z × Z) →ᵇ ℝ) (thresh : ℝ) :
    condConnectivityLaw lam p k z
      {nu : FiniteMeasure (Z × Z) | thresh ≤ ∫ q, g q ∂(nu : Measure (Z × Z))} ≤
      ENNReal.ofReal (Real.exp (-lam * thresh)) *
        ENNReal.ofReal (∫ nu, Real.exp (lam * ∫ q, g q ∂(nu : Measure (Z × Z)))
          ∂(condConnectivityLaw lam p k z)) := by
  have hm : Measurable (fun nu : FiniteMeasure (Z × Z) ↦
      lam * ∫ q, g q ∂(nu : Measure (Z × Z))) :=
    measurable_const.mul (FiniteMeasure.continuous_integral_boundedContinuousFunction g).measurable
  set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * thresh))
  have hsub : {nu : FiniteMeasure (Z × Z) | thresh ≤ ∫ q, g q ∂(nu : Measure (Z × Z))} ⊆
      {nu | a ≤ ENNReal.ofReal (Real.exp (lam * ∫ q, g q ∂(nu : Measure (Z × Z))))} :=
    fun _ hnu ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnu hlam))
  have hmgf := (ofReal_integral_eq_lintegral_ofReal
    (integrable_condConnectivityLaw lam p k z hm.exp)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  have hdc : ENNReal.ofReal (Real.exp (-lam * thresh)) * a = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  refine (measure_mono hsub).trans ?_
  calc condConnectivityLaw lam p k z _
      ≤ ENNReal.ofReal (Real.exp (-lam * thresh)) * (a * condConnectivityLaw lam p k z _) := by
        rw [← mul_assoc, hdc, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_meas_ge_le_lintegral₀ hm.exp.ennreal_ofReal.aemeasurable a).trans hmgf.le) bot_le

private lemma integral_exp_condConnectivityLaw_symm_le_exp_sum {Z : Type*} [TopologicalSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z) (f : BoundedSymmBCF Z) :
    ∫ nu, Real.exp (lam * ∫ q, f.1 q ∂(nu : Measure (Z × Z))) ∂(condConnectivityLaw lam p k z) ≤
      Real.exp (∑ e : {e : Fin k × Fin k // e.1 < e.2},
        clamp01 (p (z e.1.1) (z e.1.2)) * (Real.exp (2 * f.1 (z e.1.1, z e.1.2)) - 1)) := by
  rw [integral_exp_condConnectivityLaw_symm hlam p k z f, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun e _ ↦ ?_) (fun e _ ↦ ?_)
  · have hc0 := clamp01_nonneg (p (z e.1.1) (z e.1.2))
    have hc1 := clamp01_le_one (p (z e.1.1) (z e.1.2))
    have hexp := (Real.exp_pos (2 * f.1 (z e.1.1, z e.1.2))).le; nlinarith
  · rw [show 1 - clamp01 (p (z e.1.1) (z e.1.2)) + clamp01 (p (z e.1.1) (z e.1.2)) *
        Real.exp (2 * f.1 (z e.1.1, z e.1.2)) =
      clamp01 (p (z e.1.1) (z e.1.2)) * (Real.exp (2 * f.1 (z e.1.1, z e.1.2)) - 1) + 1 by ring]
    exact Real.add_one_le_exp _

private lemma condConnectivityLaw_not_symm_eq_zero {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z) :
    condConnectivityLaw lam p k z {pi : FiniteMeasure (Z × Z) | IsSymmetricFiniteMeasure pi}ᶜ =
      0 :=
  condConnectivityLaw_compl_eq_zero lam p k z
    (isClosed_isSymmetricFiniteMeasure (α := Z)).measurableSet
    fun A ↦ (isSymmetricFiniteMeasure_iff _).2 (map_swap_connFiniteMeasureOfEdges lam k z A)

private lemma limsup_condConnectivityLaw_isCompact_le {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop)
    {k : ℕ → ℕ} {z : ℕ → ℕ → Z} {ω : FiniteMeasure Z}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω))
    {K : Set (FiniteMeasure (Z × Z))} (hK : IsCompact K) :
    limsup (fun n ↦ ((invSpeed lam n : ℝ) : EReal) *
        ENNReal.log (condConnectivityLaw (lam n) (p n) (k n) (z n) K)) atTop ≤
      -((⨅ pi ∈ K, conditionalSymmRate (symmConnRefMeasure ψ ω) pi : ℝ≥0∞) : EReal) := by
  let ν := symmConnRefMeasure ψ ω
  have hν_symm := isSymmetricFiniteMeasure_symmConnRefMeasure ψ ω hψ_cont.measurable hψ_symm
  let Symm : Set (FiniteMeasure (Z × Z)) := {pi | IsSymmetricFiniteMeasure pi}
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_
  rcases le_or_gt 0 r with hr0 | hr_neg
  · have hle0 : ∀ n, ((invSpeed lam n : ℝ) : EReal) *
        ENNReal.log (condConnectivityLaw (lam n) (p n) (k n) (z n) K) ≤ (0 : EReal) := fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (invSpeed lam n).2)
        ((ENNReal.log_monotone prob_le_one).trans_eq ENNReal.log_one)
    exact (limsup_le_of_le (h := Filter.Eventually.of_forall hle0)).trans (EReal.coe_nonneg.2 hr0)
  · set a : ℝ := -r; have ha : 0 < a := neg_pos.2 hr_neg
    have hinf_gt : ENNReal.ofReal a < ⨅ pi ∈ K, conditionalSymmRate ν pi := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left ha.le,
        EReal.coe_neg]
      simpa [a] using EReal.neg_lt_neg_iff.2 hr
    let U : BoundedSymmBCF Z → Set (FiniteMeasure (Z × Z)) := fun f ↦
      {tau | a + 2⁻¹ * ∫ q, (Real.exp (2 * f.1 q) - 1) ∂(ν : Measure (Z × Z)) <
        ∫ q, f.1 q ∂(tau : Measure (Z × Z))}
    have hcov : K ∩ Symm ⊆ ⋃ f : BoundedSymmBCF Z, U f := by
      intro pi ⟨hpiK, hpiS⟩
      have hpi_gt := lt_of_lt_of_le hinf_gt (biInf_le (fun tau ↦ conditionalSymmRate ν tau) hpiK)
      rw [← conditionalSymmRate_eq_iSup_symm_half_exp_two_mul ν pi hν_symm hpiS, lt_iSup_iff]
        at hpi_gt
      obtain ⟨f, hf⟩ := hpi_gt; refine mem_iUnion.2 ⟨f, ?_⟩
      change a + 2⁻¹ * ∫ q, (Real.exp (2 * f.1 q) - 1) ∂(ν : Measure (Z × Z)) <
        ∫ q, f.1 q ∂(pi : Measure (Z × Z))
      linarith [(ENNReal.ofReal_lt_ofReal_iff'.1 hf).1]
    obtain ⟨F, hF⟩ := (hK.inter_right isClosed_isSymmetricFiniteMeasure).elim_finite_subcover U
      (fun f ↦ isOpen_lt continuous_const
        (FiniteMeasure.continuous_integral_boundedContinuousFunction f.1)) hcov
    have hmeas_le : ∀ n, condConnectivityLaw (lam n) (p n) (k n) (z n) K ≤
        condConnectivityLaw (lam n) (p n) (k n) (z n) (⋃ f ∈ F, U f) := fun n ↦ by
      have hsub : K ⊆ (K ∩ Symm) ∪ Symmᶜ := fun pi hpi ↦ (em (pi ∈ Symm)).imp (⟨hpi, ·⟩) id
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [condConnectivityLaw_not_symm_eq_zero, add_zero]; exact measure_mono hF
    have hsup_eq := limsup_mul_log_measure_biUnion_finset (tendsto_invSpeed_zero hlam)
      (eventually_invSpeed_pos hlam) (fun n ↦ condConnectivityLaw (lam n) (p n) (k n) (z n)) F U
    refine ((limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (hmeas_le n)) (EReal.coe_nonneg.2 (invSpeed lam n).2))).trans_eq
      hsup_eq).trans (Finset.sup_le fun f _ ↦ EReal.le_of_forall_lt_iff_le.1 fun w hw ↦ ?_)
    have hε : 0 < w + a := by
      linarith [EReal.coe_lt_coe_iff.1 (by simpa [a] using hw : (-a : EReal) < w)]
    let h_exp : BoundedSymmBCF Z := ⟨expSubOneBCF ((2 : ℝ) • f.1), fun q ↦ by
      simp [expSubOneBCF_apply, smul_eq_mul, f.2 q]⟩
    let m : ℝ := 2⁻¹ * ∫ q, (Real.exp (2 * f.1 q) - 1) ∂(ν : Measure (Z × Z))
    have htarget : 2⁻¹ * ∫ q, h_exp.1 q ∂(ν : Measure (Z × Z)) < m + (w + a) := by
      have heq : ∫ q, h_exp.1 q ∂(ν : Measure (Z × Z)) =
          ∫ q, (Real.exp (2 * f.1 q) - 1) ∂(ν : Measure (Z × Z)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by simp [h_exp, smul_eq_mul])
      dsimp [m]; linarith
    have hev_sum := ((tendsto_inv_mul_sum_clamp01_mul hlam hψ_cont hψ_bdd hψ_symm hp_unif hω
      h_exp).eventually (Iio_mem_nhds htarget)).mono fun _ hn ↦ hn.le
    refine limsup_mul_ennrealLog_le_of_eventually_le_exp (eventually_invSpeed_pos hlam) ?_
    filter_upwards [hlam.eventually_gt_atTop 0, hev_sum] with n hn hsum
    have hsum_lam : ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
        clamp01 (p n (z n e.1.1) (z n e.1.2)) * (Real.exp (2 * f.1 (z n e.1.1, z n e.1.2)) - 1) ≤
        lam n * (m + (w + a)) := by
      have heq : ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
          clamp01 (p n (z n e.1.1) (z n e.1.2)) * h_exp.1 (z n e.1.1, z n e.1.2) =
          ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
          clamp01 (p n (z n e.1.1) (z n e.1.2)) * (Real.exp (2 * f.1 (z n e.1.1, z n e.1.2)) - 1) :=
        Finset.sum_congr rfl fun e _ ↦ by simp [h_exp, smul_eq_mul]
      rw [← heq]; exact (inv_mul_le_iff₀ hn).1 hsum
    calc condConnectivityLaw (lam n) (p n) (k n) (z n) (U f)
        ≤ condConnectivityLaw (lam n) (p n) (k n) (z n)
            {tau : FiniteMeasure (Z × Z) | a + m ≤ ∫ q, f.1 q ∂(tau : Measure (Z × Z))} :=
          measure_mono fun _ htau ↦ le_of_lt (show a + m < _ from htau)
      _ ≤ ENNReal.ofReal (Real.exp (-lam n * (a + m))) *
            ENNReal.ofReal (∫ tau, Real.exp (lam n * ∫ q, f.1 q ∂(tau : Measure (Z × Z)))
              ∂(condConnectivityLaw (lam n) (p n) (k n) (z n))) :=
          markov_condConnectivityLaw_exp_bcf hn.le (p n) (k n) (z n) f.1 (a + m)
      _ ≤ ENNReal.ofReal (Real.exp (-lam n * (a + m))) *
            ENNReal.ofReal (Real.exp (lam n * (m + (w + a)))) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
            ((integral_exp_condConnectivityLaw_symm_le_exp_sum hn (p n) (k n) (z n) f).trans
              (Real.exp_le_exp.2 hsum_lam))) bot_le
      _ = ENNReal.ofReal (Real.exp (w / (invSpeed lam n : ℝ))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            coe_invSpeed_of_nonneg hn.le]
          congr 2; field_simp [hn.ne']; ring

end CompactUpperBound

/-! ### 4. Open-set weak LDP lower bound -/

section OpenLowerBound

private def pTilted {Z : Type*} [TopologicalSpace Z] (p : ℕ → Z → Z → ℝ)
    (f : BoundedSymmBCF Z) (n : ℕ) (x y : Z) : ℝ :=
  clamp01 (p n x y) * Real.exp (f.1 (x, y)) /
    (1 - clamp01 (p n x y) + clamp01 (p n x y) * Real.exp (f.1 (x, y)))

private lemma one_sub_add_mul_exp_ge {Z : Type*} [TopologicalSpace Z] (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (f : BoundedSymmBCF Z) (q : Z × Z) :
    Real.exp (-‖f.1‖) ≤ 1 - c + c * Real.exp (f.1 q) := by
  have h1 : Real.exp (-‖f.1‖) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (norm_nonneg _))
  have h2 : Real.exp (-‖f.1‖) ≤ Real.exp (f.1 q) :=
    Real.exp_le_exp.2 (abs_le.1 (Real.norm_eq_abs _ ▸ f.1.norm_coe_le_norm q)).1
  nlinarith

private lemma tendstoUniformly_mul_pTilted {Z : Type*} [TopologicalSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ}
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop) (f : BoundedSymmBCF Z) :
    TendstoUniformly (fun n (q : Z × Z) ↦ lam n * pTilted p f n q.1 q.2)
      (fun q ↦ Real.exp (f.1 q) * ψ q.1 q.2) atTop := by
  obtain ⟨B, hB⟩ := hψ_bdd
  let B' := max B 0; let B_p := B' + 1; let E₀ := Real.exp (-‖f.1‖); let E₁ := Real.exp ‖f.1‖
  let K := E₁ / E₀ + 1; let C₂ := B' * E₁ * (E₁ + 1) * B_p / E₀
  have hE₀ : 0 < E₀ := Real.exp_pos _; have hK : 0 < K := by dsimp [K]; positivity
  have hBp : 0 < B_p := by dsimp [B_p, B']; positivity
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  let δ := min 1 (ε / (2 * K)); have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [hlam.eventually_gt_atTop 0,
    Metric.tendstoUniformly_iff.1 (tendstoUniformly_mul_clamp01 hlam hB hp_unif) δ hδ,
    hlam.eventually_gt_atTop (2 * C₂ / ε)] with n hn hcu hlam_big q
  have hdist_c : |lam n * clamp01 (p n q.1 q.2) - ψ q.1 q.2| < δ := by
    have h := hcu q; rwa [Real.dist_eq, abs_sub_comm] at h
  have hc0 := clamp01_nonneg (p n q.1 q.2); have hc1 := clamp01_le_one (p n q.1 q.2)
  have hc_le : clamp01 (p n q.1 q.2) ≤ B_p / lam n := (le_div_iff₀' hn).2 <| by
    have := (abs_lt.1 (hdist_c.trans_le (min_le_left _ _))).2
    have := (hB q.1 q.2).2.trans (le_max_left B 0); dsimp [B_p, B']; linarith
  have hw_le : Real.exp (f.1 q) ≤ E₁ :=
    Real.exp_le_exp.2 ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ f.1.norm_coe_le_norm q))
  have hd_ge := one_sub_add_mul_exp_ge _ hc0 hc1 f q
  have hd_pos : 0 < 1 - clamp01 (p n q.1 q.2) + clamp01 (p n q.1 q.2) * Real.exp (f.1 q) :=
    hE₀.trans_le hd_ge
  have hdiff_eq : lam n * pTilted p f n q.1 q.2 - Real.exp (f.1 q) * ψ q.1 q.2 =
      ((lam n * clamp01 (p n q.1 q.2) - ψ q.1 q.2) * Real.exp (f.1 q) -
        ψ q.1 q.2 * Real.exp (f.1 q) * clamp01 (p n q.1 q.2) * (Real.exp (f.1 q) - 1)) /
        (1 - clamp01 (p n q.1 q.2) + clamp01 (p n q.1 q.2) * Real.exp (f.1 q)) := by
    dsimp only [pTilted]; field_simp [hd_pos.ne']; ring
  have hw1_le : |Real.exp (f.1 q) - 1| ≤ E₁ + 1 :=
    (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one]; linarith)
  have hnum_le : |(lam n * clamp01 (p n q.1 q.2) - ψ q.1 q.2) * Real.exp (f.1 q) -
        ψ q.1 q.2 * Real.exp (f.1 q) * clamp01 (p n q.1 q.2) * (Real.exp (f.1 q) - 1)| ≤
      δ * E₁ + B' * E₁ * (E₁ + 1) * (B_p / lam n) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hdist_c.le hw_le (Real.exp_pos _).le hδ.le
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hB _ _).1, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hc0]
      have hψ_le : ψ q.1 q.2 ≤ B' := (hB q.1 q.2).2.trans (le_max_left B 0)
      calc ψ q.1 q.2 * Real.exp (f.1 q) * clamp01 (p n q.1 q.2) * |Real.exp (f.1 q) - 1|
          ≤ B' * E₁ * (B_p / lam n) * (E₁ + 1) := by gcongr
        _ = B' * E₁ * (E₁ + 1) * (B_p / lam n) := by ring
  have hdiv1 : δ * E₁ / E₀ < ε / 2 := by
    calc δ * E₁ / E₀ ≤ (ε / (2 * K)) * (E₁ / E₀) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_left (by dsimp [K]; linarith) (by positivity)
      _ = ε / 2 := by field_simp [hK.ne']
  have hdiv2 : B' * E₁ * (E₁ + 1) * (B_p / lam n) / E₀ < ε / 2 := by
    rw [show B' * E₁ * (E₁ + 1) * (B_p / lam n) / E₀ = C₂ / lam n by dsimp [C₂]; ring,
      div_lt_iff₀ hn]
    have hmul : 2 * C₂ < lam n * ε := (div_lt_iff₀ hε).1 hlam_big; linarith
  rw [Real.dist_eq, abs_sub_comm, hdiff_eq, abs_div, abs_of_pos hd_pos]
  calc _ ≤ (δ * E₁ + B' * E₁ * (E₁ + 1) * (B_p / lam n)) / E₀ :=
        div_le_div₀ (by positivity) hnum_le hE₀ hd_ge
    _ = δ * E₁ / E₀ + B' * E₁ * (E₁ + 1) * (B_p / lam n) / E₀ := add_div _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiv1 hdiv2
    _ = ε := add_halves ε

private lemma symmConnRefMeasure_exp_mul_eq_withDensity {Z : Type*} [TopologicalSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (ω : FiniteMeasure Z)
    (f : BoundedSymmBCF Z) :
    symmConnRefMeasure (fun x y ↦ Real.exp (f.1 (x, y)) * ψ x y) ω =
      ⟨(symmConnRefMeasure ψ ω : Measure (Z × Z)).withDensity
        (fun q ↦ ENNReal.ofReal (Real.exp (f.1 q))),
        isFiniteMeasure_withDensity_ofReal_exp (symmConnRefMeasure ψ ω) f.1⟩ := by
  obtain ⟨B, hB⟩ := hψ_bdd
  have hbdd' : ∃ B' : ℝ, ∀ u v, 0 ≤ Real.exp (f.1 (u, v)) * ψ u v ∧
      Real.exp (f.1 (u, v)) * ψ u v ≤ B' :=
    ⟨Real.exp ‖f.1‖ * max B 0, fun u v ↦ ⟨mul_nonneg (Real.exp_pos _).le (hB u v).1,
      mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans
        (Real.norm_eq_abs _ ▸ f.1.norm_coe_le_norm (u, v))))
        ((hB u v).2.trans (le_max_left B 0)) (hB u v).1 (Real.exp_pos _).le⟩⟩
  apply FiniteMeasure.toMeasure_injective
  rw [symmConnRefMeasure_toMeasure _ ω hbdd']
  change _ = (symmConnRefMeasure ψ ω : Measure (Z × Z)).withDensity _
  have hm : Measurable (fun q : Z × Z ↦ ENNReal.ofReal (ψ q.1 q.2)) :=
    ENNReal.measurable_ofReal.comp hψ_cont.measurable
  rw [symmConnRefMeasure_toMeasure ψ ω ⟨B, hB⟩,
    ← withDensity_mul _ hm f.1.continuous.measurable.exp.ennreal_ofReal]
  congr 1; ext q; simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hB q.1 q.2).1, mul_comm]

private lemma edgeGraphWeight_eq_exp_mul_tilted {Z : Type*} [TopologicalSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) (f : BoundedSymmBCF Z) :
    edgeGraphWeight p k z A =
      Real.exp (∑ e : {e : Fin k × Fin k // e.1 < e.2},
        Real.log (1 - clamp01 (p (z e.1.1) (z e.1.2)) +
          clamp01 (p (z e.1.1) (z e.1.2)) * Real.exp (f.1 (z e.1.1, z e.1.2))) -
        2⁻¹ * (lam * ∫ q, f.1 q ∂(connFiniteMeasureOfEdges lam k z A : Measure (Z × Z)))) *
      edgeGraphWeight (fun x y ↦ clamp01 (p x y) * Real.exp (f.1 (x, y)) /
        (1 - clamp01 (p x y) + clamp01 (p x y) * Real.exp (f.1 (x, y)))) k z A := by
  let c : {e : Fin k × Fin k // e.1 < e.2} → ℝ := fun e ↦ clamp01 (p (z e.1.1) (z e.1.2))
  let fe : {e : Fin k × Fin k // e.1 < e.2} → ℝ := fun e ↦ f.1 (z e.1.1, z e.1.2)
  let d : {e : Fin k × Fin k // e.1 < e.2} → ℝ := fun e ↦ 1 - c e + c e * Real.exp (fe e)
  have hd_pos : ∀ e, 0 < d e := fun e ↦ lt_of_lt_of_le (Real.exp_pos _)
    (one_sub_add_mul_exp_ge (c e) (clamp01_nonneg _) (clamp01_le_one _) f (z e.1.1, z e.1.2))
  have hpt_Icc : ∀ e, 0 ≤ c e * Real.exp (fe e) / d e ∧ c e * Real.exp (fe e) / d e ≤ 1 :=
    fun e ↦ ⟨div_nonneg (mul_nonneg (clamp01_nonneg _) (Real.exp_pos _).le) (hd_pos e).le,
      (div_le_one (hd_pos e)).2 (by dsimp [d]; linarith [clamp01_le_one (p (z e.1.1) (z e.1.2))])⟩
  rw [half_mul_lam_mul_integral_connFiniteMeasureOfEdges_symm hlam k z A f,
    sub_eq_add_neg, Real.exp_add, Real.exp_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
    edgeGraphWeight_def, edgeGraphWeight_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Real.exp_log (hd_pos e), clamp01_of_mem_Icc (hpt_Icc e).1 (hpt_Icc e).2]
  cases hAe : A e <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · change 1 - c e = d e * Real.exp (-0) * (1 - c e * Real.exp (fe e) / d e)
    rw [neg_zero, Real.exp_zero, mul_one]; field_simp [(hd_pos e).ne']; dsimp [d]; ring
  · change c e = d e * Real.exp (-(fe e)) * (c e * Real.exp (fe e) / d e)
    rw [Real.exp_neg]; field_simp [(hd_pos e).ne', (Real.exp_pos (fe e)).ne']

private lemma tendsto_inv_mul_sum_log_tilted {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop)
    {k : ℕ → ℕ} {z : ℕ → ℕ → Z} {ω : FiniteMeasure Z}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω))
    (f : BoundedSymmBCF Z) :
    Tendsto (fun n ↦ (lam n)⁻¹ * ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
        Real.log (1 - clamp01 (p n (z n e.1.1) (z n e.1.2)) +
          clamp01 (p n (z n e.1.1) (z n e.1.2)) * Real.exp (f.1 (z n e.1.1, z n e.1.2))))
      atTop (𝓝 (2⁻¹ * ∫ q, (Real.exp (f.1 q) - 1)
        ∂(symmConnRefMeasure ψ ω : Measure (Z × Z)))) := by
  obtain ⟨B, hB⟩ := hψ_bdd
  let B_p : ℝ := max B 0 + 1; let M_f : ℝ := B_p * (Real.exp ‖f.1‖ + 1)
  have hBp : 0 < B_p := by have := le_max_right B 0; dsimp [B_p]; positivity
  have hMf : 0 ≤ M_f := by dsimp [M_f]; positivity
  let h_exp : BoundedSymmBCF Z := ⟨expSubOneBCF f.1, fun q ↦ by simp [f.2 q]⟩
  have hmain : Tendsto (fun n ↦ (lam n)⁻¹ * ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
        clamp01 (p n (z n e.1.1) (z n e.1.2)) * h_exp.1 (z n e.1.1, z n e.1.2))
      atTop (𝓝 (2⁻¹ * ∫ q, (Real.exp (f.1 q) - 1)
        ∂(symmConnRefMeasure ψ ω : Measure (Z × Z)))) := by
    simpa only [h_exp, expSubOneBCF_apply] using
      tendsto_inv_mul_sum_clamp01_mul hlam hψ_cont ⟨B, hB⟩ hψ_symm hp_unif hω h_exp
  let ωSeq : ℕ → FiniteMeasure Z := fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)
  have hmass_lim : Tendsto (fun n ↦ ((ωSeq n).mass : ℝ)) atTop (𝓝 (ω.mass : ℝ)) :=
    (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.tendsto.comp hω
  have herr_bd : Tendsto (fun n ↦ (lam n)⁻¹ * ((ωSeq n).mass : ℝ) ^ 2 * M_f ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      ((tendsto_inv_atTop_zero.comp hlam).mul (hmass_lim.pow 2)).mul_const (M_f ^ 2)
  have herr_lim : Tendsto (fun n ↦
      (lam n)⁻¹ * ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
        Real.log (1 - clamp01 (p n (z n e.1.1) (z n e.1.2)) +
          clamp01 (p n (z n e.1.1) (z n e.1.2)) * Real.exp (f.1 (z n e.1.1, z n e.1.2))) -
      (lam n)⁻¹ * ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
        clamp01 (p n (z n e.1.1) (z n e.1.2)) * h_exp.1 (z n e.1.1, z n e.1.2))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_bd
    filter_upwards [hlam.eventually_gt_atTop 0, hlam.eventually_ge_atTop (2 * M_f),
      eventually_mul_clamp01_le hlam hB hp_unif] with n hn hlam_big hBp_n
    let E := {e : Fin (k n) × Fin (k n) // e.1 < e.2}
    rw [Real.norm_eq_abs, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (inv_nonneg.2 hn.le)]
    have hterm : ∀ e : E, |Real.log (1 - clamp01 (p n (z n e.1.1) (z n e.1.2)) +
            clamp01 (p n (z n e.1.1) (z n e.1.2)) * Real.exp (f.1 (z n e.1.1, z n e.1.2))) -
          clamp01 (p n (z n e.1.1) (z n e.1.2)) * h_exp.1 (z n e.1.1, z n e.1.2)| ≤
          (M_f / lam n) ^ 2 := fun e ↦ by
      let c := clamp01 (p n (z n e.1.1) (z n e.1.2))
      let x := c * (Real.exp (f.1 (z n e.1.1, z n e.1.2)) - 1)
      have hx_abs : |x| ≤ M_f / lam n := by
        dsimp only [x]; rw [abs_mul, abs_of_nonneg (clamp01_nonneg _)]
        have hexp_le : |Real.exp (f.1 (z n e.1.1, z n e.1.2)) - 1| ≤ Real.exp ‖f.1‖ + 1 :=
          (abs_sub _ _).trans (by
            rw [abs_of_pos (Real.exp_pos _), abs_one]; gcongr
            exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ f.1.norm_coe_le_norm _))
        exact (mul_le_mul ((le_div_iff₀' hn).2 (hBp_n _ _)) hexp_le (abs_nonneg _)
          (by positivity)).trans_eq (by dsimp [M_f]; ring)
      have heq1 : 1 - c + c * Real.exp (f.1 (z n e.1.1, z n e.1.2)) = 1 + x := by dsimp [x]; ring
      have heq2 : c * h_exp.1 (z n e.1.1, z n e.1.2) = x := by simp [x, h_exp]
      rw [show clamp01 (p n (z n e.1.1) (z n e.1.2)) = c from rfl, heq1, heq2]
      exact (abs_log_one_add_sub_le_sq (hx_abs.trans ((div_le_iff₀ hn).2 (by linarith)))).trans
        ((sq_abs x).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hx_abs 2))
    calc _ ≤ (lam n)⁻¹ * ∑ _e : E, (M_f / lam n) ^ 2 :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun e _ ↦ hterm e)) (inv_nonneg.2 hn.le)
      _ = (lam n)⁻¹ * (Fintype.card E : ℝ) * (M_f / lam n) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (lam n)⁻¹ * (k n : ℝ) ^ 2 * (M_f / lam n) ^ 2 := by gcongr; exact card_offDiag_le_sq (k n)
      _ = (lam n)⁻¹ * ((lam n)⁻¹ * (k n : ℝ)) ^ 2 * M_f ^ 2 := by field_simp [hn.ne']
      _ = (lam n)⁻¹ * ((ωSeq n).mass : ℝ) ^ 2 * M_f ^ 2 := by
          rw [inv_mul_card_eq_mass hn (k n) (z n)]
  simpa only [sub_add_cancel, zero_add] using herr_lim.add hmain

private lemma tendsto_condConnectivityLaw_abs_integral_ge_zero {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop)
    {k : ℕ → ℕ} {z : ℕ → ℕ → Z} {ω : FiniteMeasure Z}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω))
    (g : (Z × Z) →ᵇ ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ condConnectivityLaw (lam n) (p n) (k n) (z n)
      {nu : FiniteMeasure (Z × Z) |
        η ≤ |∫ q, g q ∂(nu : Measure (Z × Z)) -
          ∫ q, g q ∂(symmConnRefMeasure ψ ω : Measure (Z × Z))|}) atTop (𝓝 0) := by
  let ν := symmConnRefMeasure ψ ω
  have hν_symm := isSymmetricFiniteMeasure_symmConnRefMeasure ψ ω hψ_cont.measurable hψ_symm
  obtain ⟨B, hB⟩ := hψ_bdd
  let B_p : ℝ := max B 0 + 1; let B_mass : ℝ := (ω.mass : ℝ) + 1
  have hBp : 0 < B_p := by have := le_max_right B 0; dsimp [B_p]; positivity
  have hBmass : 0 < B_mass := by dsimp [B_mass]; positivity
  let ωSeq : ℕ → FiniteMeasure Z := fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)
  have hmass_ev : ∀ᶠ n in atTop, ((ωSeq n).mass : ℝ) ≤ B_mass :=
    ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.tendsto.comp
      hω).eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one)) |>.mono fun _ h ↦ h.le
  have hone_tail : ∀ φ : (Z × Z) →ᵇ ℝ, Tendsto (fun n ↦ condConnectivityLaw (lam n) (p n) (k n)
      (z n) {nu : FiniteMeasure (Z × Z) |
        η ≤ ∫ q, φ q ∂(nu : Measure (Z × Z)) - ∫ q, φ q ∂(ν : Measure (Z × Z))})
      atTop (𝓝 0) := fun φ ↦ by
    let h := symmBCF φ
    let c := min (1 / (2 * (‖h.1‖ + 1)))
      (η / (16 * ((‖h.1‖ + 1) ^ 2 * B_p * B_mass ^ 2 + 1)))
    have hc_pos : 0 < c := lt_min (div_pos one_pos (by positivity)) (div_pos hη (by positivity))
    let ch : BoundedSymmBCF Z := ⟨c • h.1, fun q ↦ by simp [smul_eq_mul, h.2 q]⟩
    have hc_one : ∀ q, |2 * ch.1 q| ≤ 1 := fun q ↦ by
      have h1 : c ≤ 1 / (2 * (‖h.1‖ + 1)) := min_le_left _ _
      calc |2 * ch.1 q| = 2 * c * |h.1 q| := by
            change |2 * (c * h.1 q)| = _; rw [← mul_assoc, abs_mul, abs_of_pos (by positivity)]
        _ ≤ 2 * c * (‖h.1‖ + 1) := mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _ ▸ h.1.norm_coe_le_norm q).trans (by linarith)) (by positivity)
        _ ≤ 2 * (1 / (2 * (‖h.1‖ + 1))) * (‖h.1‖ + 1) := by gcongr
        _ = 1 := by field_simp [show ‖h.1‖ + 1 ≠ 0 by positivity]
    have hc_quad : 4 * c ^ 2 * (‖h.1‖ + 1) ^ 2 * B_p * B_mass ^ 2 ≤ c * (η / 4) := by
      have h1 : c ≤ η / (16 * ((‖h.1‖ + 1) ^ 2 * B_p * B_mass ^ 2 + 1)) := min_le_right _ _
      calc 4 * c ^ 2 * (‖h.1‖ + 1) ^ 2 * B_p * B_mass ^ 2
          = c * (4 * c * ((‖h.1‖ + 1) ^ 2 * B_p * B_mass ^ 2)) := by ring
        _ ≤ c * (4 * (η / (16 * ((‖h.1‖ + 1) ^ 2 * B_p * B_mass ^ 2 + 1))) *
              ((‖h.1‖ + 1) ^ 2 * B_p * B_mass ^ 2 + 1)) := by gcongr; linarith
        _ = c * (η / 4) := by
            congr 1
            field_simp [show (‖h.1‖ + 1) ^ 2 * B_p * B_mass ^ 2 + 1 ≠ 0 by positivity]; ring
    have hsum_ev := ((tendsto_inv_mul_sum_clamp01_mul hlam hψ_cont ⟨B, hB⟩ hψ_symm hp_unif hω
      h).eventually (Iio_mem_nhds (lt_add_of_pos_right
        (2⁻¹ * ∫ q, h.1 q ∂(ν : Measure (Z × Z))) (by positivity : (0 : ℝ) < η / 8)))).mono
      fun _ hn ↦ hn.le
    let thresh := c * (∫ q, h.1 q ∂(ν : Measure (Z × Z)) + η)
    have hbound_ev : ∀ᶠ n in atTop, condConnectivityLaw (lam n) (p n) (k n) (z n)
        {nu : FiniteMeasure (Z × Z) |
          η ≤ ∫ q, φ q ∂(nu : Measure (Z × Z)) - ∫ q, φ q ∂(ν : Measure (Z × Z))} ≤
        ENNReal.ofReal (Real.exp (-lam n * (c * (η / 2)))) := by
      filter_upwards [hlam.eventually_gt_atTop 0, hmass_ev,
        eventually_mul_clamp01_le hlam hB hp_unif, hsum_ev] with n hn hmn hBpn hsn
      let E := {e : Fin (k n) × Fin (k n) // e.1 < e.2}
      let ce : E → ℝ := fun e ↦ clamp01 (p n (z n e.1.1) (z n e.1.2))
      let Symm : Set (FiniteMeasure (Z × Z)) := {nu | IsSymmetricFiniteMeasure nu}
      have hsub1 : {nu : FiniteMeasure (Z × Z) |
            η ≤ ∫ q, φ q ∂(nu : Measure (Z × Z)) - ∫ q, φ q ∂(ν : Measure (Z × Z))} ⊆
          {nu : FiniteMeasure (Z × Z) | thresh ≤ ∫ q, ch.1 q ∂(nu : Measure (Z × Z))} ∪ Symmᶜ := by
        intro nu hnu; by_cases hnuS : nu ∈ Symm
        · left; rw [mem_ofPred_eq] at hnu ⊢
          have := integral_symmBCF_of_symm nu hnuS φ
          have := integral_symmBCF_of_symm ν hν_symm φ
          have hint_ch : ∫ q, ch.1 q ∂(nu : Measure (Z × Z)) =
              c * ∫ q, h.1 q ∂(nu : Measure (Z × Z)) := by
            change ∫ q, c * h.1 q ∂(nu : Measure (Z × Z)) = _; exact integral_const_mul c _
          rw [hint_ch]; dsimp only [thresh]; exact mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        · exact Or.inr hnuS
      have hsum_c_le : ∑ e : E, ce e ≤ lam n * (B_p * B_mass ^ 2) := calc
        _ ≤ ∑ _e : E, (B_p / lam n) := Finset.sum_le_sum fun _ _ ↦ (le_div_iff₀' hn).2 (hBpn _ _)
        _ = (Fintype.card E : ℝ) * (B_p / lam n) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (k n : ℝ) ^ 2 * (B_p / lam n) := by gcongr; exact card_offDiag_le_sq (k n)
        _ = lam n * (B_p * ((lam n)⁻¹ * (k n : ℝ)) ^ 2) := by field_simp [hn.ne']
        _ = lam n * (B_p * ((ωSeq n).mass : ℝ) ^ 2) := by rw [inv_mul_card_eq_mass hn (k n) (z n)]
        _ ≤ lam n * (B_p * B_mass ^ 2) := by gcongr
      have hexp_sum_le : ∑ e : E, ce e * (Real.exp (2 * ch.1 (z n e.1.1, z n e.1.2)) - 1) ≤
          lam n * (c * ∫ q, h.1 q ∂(ν : Measure (Z × Z)) + c * (η / 2)) := by
        have hlin : 2 * c * ∑ e : E, ce e * h.1 (z n e.1.1, z n e.1.2) ≤
            lam n * (c * ∫ q, h.1 q ∂(ν : Measure (Z × Z)) + c * (η / 4)) := by
          have h1 := (inv_mul_le_iff₀ hn).1 hsn
          calc _ ≤ 2 * c * (lam n * (2⁻¹ * ∫ q, h.1 q ∂(ν : Measure (Z × Z)) + η / 8)) := by gcongr
            _ = _ := by ring
        have hquad : 4 * c ^ 2 * ‖h.1‖ ^ 2 * ∑ e : E, ce e ≤ lam n * (c * (η / 4)) := by
          have := pow_le_pow_left₀ (norm_nonneg h.1) (show ‖h.1‖ ≤ ‖h.1‖ + 1 by linarith) 2
          calc _ ≤ 4 * c ^ 2 * (‖h.1‖ + 1) ^ 2 * (lam n * (B_p * B_mass ^ 2)) := by
                gcongr; exact Finset.sum_nonneg fun _ _ ↦ clamp01_nonneg _
            _ = lam n * (4 * c ^ 2 * (‖h.1‖ + 1) ^ 2 * B_p * B_mass ^ 2) := by ring
            _ ≤ lam n * (c * (η / 4)) := by gcongr
        calc _ ≤ ∑ e : E, (2 * c * (ce e * h.1 (z n e.1.1, z n e.1.2)) +
                  4 * c ^ 2 * ‖h.1‖ ^ 2 * ce e) := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              have hle := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le
                (hc_one (z n e.1.1, z n e.1.2)))).2
              have hsq1 : h.1 (z n e.1.1, z n e.1.2) ^ 2 ≤ ‖h.1‖ ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (Real.norm_eq_abs _ ▸ h.1.norm_coe_le_norm _) 2
              have hch : 2 * ch.1 (z n e.1.1, z n e.1.2) =
                  2 * c * h.1 (z n e.1.1, z n e.1.2) := by simp [ch, smul_eq_mul]; ring
              rw [hch] at hle
              have hsq2 : (2 * c * h.1 (z n e.1.1, z n e.1.2)) ^ 2 ≤ 4 * c ^ 2 * ‖h.1‖ ^ 2 := by
                rw [show (2 * c * h.1 (z n e.1.1, z n e.1.2)) ^ 2 =
                  4 * c ^ 2 * h.1 (z n e.1.1, z n e.1.2) ^ 2 by ring]
                exact mul_le_mul_of_nonneg_left hsq1 (by positivity)
              have hpt : Real.exp (2 * ch.1 (z n e.1.1, z n e.1.2)) - 1 ≤
                  2 * c * h.1 (z n e.1.1, z n e.1.2) + 4 * c ^ 2 * ‖h.1‖ ^ 2 := by
                rw [hch]; linarith
              exact (mul_le_mul_of_nonneg_left hpt (clamp01_nonneg _ : 0 ≤ ce e)).trans_eq
                (by ring)
          _ = 2 * c * ∑ e : E, ce e * h.1 (z n e.1.1, z n e.1.2) +
                4 * c ^ 2 * ‖h.1‖ ^ 2 * ∑ e : E, ce e := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ lam n * (c * ∫ q, h.1 q ∂(ν : Measure (Z × Z)) + c * (η / 4)) +
                lam n * (c * (η / 4)) := add_le_add hlin hquad
          _ = _ := by ring
      calc condConnectivityLaw (lam n) (p n) (k n) (z n)
            {nu : FiniteMeasure (Z × Z) |
              η ≤ ∫ q, φ q ∂(nu : Measure (Z × Z)) - ∫ q, φ q ∂(ν : Measure (Z × Z))}
          ≤ condConnectivityLaw (lam n) (p n) (k n) (z n)
              {nu : FiniteMeasure (Z × Z) | thresh ≤ ∫ q, ch.1 q ∂(nu : Measure (Z × Z))} +
            condConnectivityLaw (lam n) (p n) (k n) (z n) Symmᶜ :=
              (measure_mono hsub1).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (Real.exp (-lam n * thresh)) *
              ENNReal.ofReal (∫ nu, Real.exp (lam n * ∫ q, ch.1 q ∂(nu : Measure (Z × Z)))
                ∂(condConnectivityLaw (lam n) (p n) (k n) (z n))) := by
              rw [condConnectivityLaw_not_symm_eq_zero, add_zero]
              exact markov_condConnectivityLaw_exp_bcf hn.le (p n) (k n) (z n) ch.1 thresh
        _ ≤ ENNReal.ofReal (Real.exp (-lam n * thresh)) * ENNReal.ofReal (Real.exp
                (lam n * (c * ∫ q, h.1 q ∂(ν : Measure (Z × Z)) + c * (η / 2)))) :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
                ((integral_exp_condConnectivityLaw_symm_le_exp_sum hn (p n) (k n) (z n) ch).trans
                  (Real.exp_le_exp.2 hexp_sum_le))) bot_le
        _ = ENNReal.ofReal (Real.exp (-lam n * (c * (η / 2)))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 2; dsimp only [thresh]; ring
    have htend0 : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-lam n * (c * (η / 2)))))
        atTop (𝓝 0) := by
      have hmul := tendsto_neg_atTop_atBot.comp
        (hlam.atTop_mul_const (by positivity : 0 < c * (η / 2)))
      simpa only [Function.comp_def, neg_mul, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp hmul)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
      (Filter.Eventually.of_forall fun _ ↦ bot_le) hbound_ev
  have hsub_union : ∀ n, condConnectivityLaw (lam n) (p n) (k n) (z n)
        {nu : FiniteMeasure (Z × Z) |
          η ≤ |∫ q, g q ∂(nu : Measure (Z × Z)) - ∫ q, g q ∂(ν : Measure (Z × Z))|} ≤
      condConnectivityLaw (lam n) (p n) (k n) (z n)
        {nu : FiniteMeasure (Z × Z) |
          η ≤ ∫ q, g q ∂(nu : Measure (Z × Z)) - ∫ q, g q ∂(ν : Measure (Z × Z))} +
      condConnectivityLaw (lam n) (p n) (k n) (z n)
        {nu : FiniteMeasure (Z × Z) |
          η ≤ ∫ q, (-g) q ∂(nu : Measure (Z × Z)) - ∫ q, (-g) q ∂(ν : Measure (Z × Z))} :=
    fun n ↦ (measure_mono fun nu hnu ↦ by
      rw [mem_ofPred_eq, le_abs] at hnu; rcases hnu with h1 | h2
      · exact Or.inl h1
      · right; rw [mem_ofPred_eq]
        change η ≤ (∫ q, -(g q) ∂(nu : Measure (Z × Z))) - ∫ q, -(g q) ∂(ν : Measure (Z × Z))
        rw [integral_neg, integral_neg]; linarith).trans (measure_union_le _ _)
  have hsum0 := by simpa only [add_zero] using (hone_tail g).add (hone_tail (-g))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
    (Filter.Eventually.of_forall fun _ ↦ bot_le) (Filter.Eventually.of_forall hsub_union)

private lemma exists_finset_bcf_integral_nhds_subset {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : FiniteMeasure E)
    {G : Set (FiniteMeasure E)} (hG : IsOpen G) (hμG : μ ∈ G) :
    ∃ (I : Finset (E →ᵇ ℝ)) (η : ℝ), 0 < η ∧
      {ω : FiniteMeasure E | ∀ g ∈ I,
        |∫ x, g x ∂(ω : Measure E) - ∫ x, g x ∂(μ : Measure E)| < η} ⊆ G := by
  classical
  let Φ : FiniteMeasure E → (E →ᵇ ℝ≥0) → ℝ≥0 := fun ω h ↦ ω.toWeakDualBCNN h
  have hΦ : Topology.IsInducing Φ :=
    (Topology.IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (E →ᵇ ℝ≥0) ↦
      (φ : (E →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp ⟨rfl⟩
  obtain ⟨W, hW, hGW⟩ := hΦ.isOpen_iff.1 hG
  obtain ⟨J, u, hu, hJu⟩ := isOpen_pi_iff.1 hW (Φ μ) (by rwa [← mem_preimage, hGW])
  choose r hr_pos hr_ball using fun h : J ↦
    Metric.isOpen_iff.1 (hu h.1 h.2).1 (Φ μ h.1) (hu h.1 h.2).2
  let toRealBCF : (E →ᵇ ℝ≥0) → (E →ᵇ ℝ) := fun h ↦
    h.comp (fun x : ℝ≥0 ↦ (x : ℝ)) (LipschitzWith.mk_one fun _ _ ↦ le_rfl)
  have hcoe_int : ∀ (ω : FiniteMeasure E) (h : E →ᵇ ℝ≥0),
      (Φ ω h : ℝ) = ∫ x, toRealBCF h x ∂(ω : Measure E) := fun ω h ↦ by
    change ((ω.testAgainstNN h : ℝ≥0) : ℝ) = ∫ x, (h x : ℝ) ∂(ω : Measure E)
    have hm : Measurable fun x : E ↦ (h x : ℝ) :=
      NNReal.continuous_coe.measurable.comp h.continuous.measurable
    rw [← ENNReal.coe_toReal, FiniteMeasure.testAgainstNN_coe_eq]
    simp_rw [← ENNReal.ofReal_coe_nnreal]
    exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ (h x).2)
      hm.aestronglyMeasurable).symm
  by_cases hJ : J.Nonempty
  · refine ⟨J.image toRealBCF, J.attach.inf' (Finset.attach_nonempty_iff.2 hJ) r,
      (Finset.lt_inf'_iff _).2 fun h _ ↦ hr_pos h, fun ω hω ↦ ?_⟩
    rw [← hGW]; refine hJu fun h hhJ ↦ hr_ball ⟨h, hhJ⟩ ?_
    rw [Metric.mem_ball, NNReal.dist_eq, hcoe_int ω h, hcoe_int μ h]
    exact (hω (toRealBCF h) (Finset.mem_image_of_mem toRealBCF hhJ)).trans_le
      (Finset.inf'_le r (Finset.mem_attach J ⟨h, hhJ⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    refine ⟨∅, 1, zero_lt_one, fun ω _ ↦ ?_⟩; rw [← hGW]; exact hJu (by simp [hJ])

private lemma le_liminf_condConnectivityLaw_isOpen {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop)
    {k : ℕ → ℕ} {z : ℕ → ℕ → Z} {ω : FiniteMeasure Z}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω))
    {G : Set (FiniteMeasure (Z × Z))} (hG : IsOpen G) :
    -((⨅ pi ∈ G, conditionalSymmRate (symmConnRefMeasure ψ ω) pi : ℝ≥0∞) : EReal) ≤
      liminf (fun n ↦ ((invSpeed lam n : ℝ) : EReal) *
        ENNReal.log (condConnectivityLaw (lam n) (p n) (k n) (z n) G)) atTop := by
  let ν := symmConnRefMeasure ψ ω
  have hν_symm := isSymmetricFiniteMeasure_symmConnRefMeasure ψ ω hψ_cont.measurable hψ_symm
  suffices hpt : ∀ pi₀ ∈ G, -(conditionalSymmRate ν pi₀ : EReal) ≤
      liminf (fun n ↦ ((invSpeed lam n : ℝ) : EReal) *
        ENNReal.log (condConnectivityLaw (lam n) (p n) (k n) (z n) G)) atTop by
    by_contra hlt; push Not at hlt; obtain ⟨r, hrL, hrI⟩ := EReal.exists_between_coe_real hlt
    have hr_neg : (0 : ℝ) < -r := EReal.coe_pos.1 ((EReal.coe_ennreal_nonneg _).trans_lt
      (by rw [EReal.coe_neg]; exact EReal.lt_neg_of_lt_neg hrI))
    have hI_lt : (⨅ pi ∈ G, conditionalSymmRate ν pi) < ENNReal.ofReal (-r) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr_neg.le,
        EReal.coe_neg]
      exact EReal.lt_neg_of_lt_neg hrI
    simp only [iInf_lt_iff, exists_prop] at hI_lt; obtain ⟨pi₀, hpi₀, hrate_lt⟩ := hI_lt
    have hneg_gt : (r : EReal) < -(conditionalSymmRate ν pi₀ : EReal) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr_neg.le,
        EReal.coe_neg] at hrate_lt
      exact EReal.lt_neg_of_lt_neg hrate_lt
    exact (hrL.trans hneg_gt).not_ge (hpt pi₀ hpi₀)
  intro pi₀ hpi₀G
  rcases eq_or_ne (conditionalSymmRate ν pi₀) ∞ with htop | hfin
  · simp [htop]
  · have hpi₀_symm : IsSymmetricFiniteMeasure pi₀ := by
      by_contra hnot; exact hfin (conditionalSymmRate_of_not_symm hnot)
    have hkl : klDiv (pi₀ : Measure (Z × Z)) (ν : Measure (Z × Z)) ≠ ∞ := fun htop ↦
      hfin (by rw [conditionalSymmRate_of_symm hpi₀_symm, conditionalRate_def, htop,
        ENNReal.mul_top (by norm_num)])
    set c₀ : ℝ := (conditionalSymmRate ν pi₀).toReal
    have hc₀_ereal : -(conditionalSymmRate ν pi₀ : EReal) = ((-c₀ : ℝ) : EReal) := by
      rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, EReal.coe_neg]
    rw [hc₀_ereal]
    suffices hstep : ∀ δ : ℝ, 0 < δ → ((-c₀ - δ : ℝ) : EReal) ≤
        liminf (fun n ↦ ((invSpeed lam n : ℝ) : EReal) *
          ENNReal.log (condConnectivityLaw (lam n) (p n) (k n) (z n) G)) atTop by
      set L := liminf (fun n ↦ ((invSpeed lam n : ℝ) : EReal) *
        ENNReal.log (condConnectivityLaw (lam n) (p n) (k n) (z n) G)) atTop
      by_contra hlt; push Not at hlt
      rcases eq_or_ne L ⊥ with hbot | hbot
      · exact (EReal.bot_lt_coe (-c₀ - 1)).not_ge (hbot ▸ hstep 1 zero_lt_one)
      · set Lr : ℝ := L.toReal
        have hL_eq : L = (Lr : EReal) :=
          (EReal.coe_toReal (hlt.trans (EReal.coe_lt_top _)).ne hbot).symm
        rw [hL_eq, EReal.coe_lt_coe_iff] at hlt
        have h1 := hstep ((-c₀ - Lr) / 2) (by linarith)
        rw [hL_eq, EReal.coe_le_coe_iff] at h1; linarith
    intro δ hδ
    obtain ⟨f, hμG, hkl_μ⟩ := exists_symm_boundedContinuous_exp_withDensity_klDiv_lt ν pi₀
      hν_symm hpi₀_symm hkl hG hpi₀G (show (0 : ℝ) < δ / 2 by positivity)
    set μ : FiniteMeasure (Z × Z) := ⟨(ν : Measure (Z × Z)).withDensity
      (fun q ↦ ENNReal.ofReal (Real.exp (f.1 q))), isFiniteMeasure_withDensity_ofReal_exp ν f.1⟩
    have hμ_to : (μ : Measure (Z × Z)) =
        (ν : Measure (Z × Z)).withDensity (fun q ↦ ENNReal.ofReal (Real.exp (f.1 q))) := rfl
    have hrate_val : 2⁻¹ * (∫ q, f.1 q ∂(μ : Measure (Z × Z)) -
        ∫ q, (Real.exp (f.1 q) - 1) ∂(ν : Measure (Z × Z))) ≤ c₀ + δ / 4 := by
      have hle_real :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hkl, ENNReal.ofReal_ne_top⟩) hkl_μ
      rw [klDiv_withDensity_expBCF_eq ν f.1, ← hμ_to, ENNReal.toReal_add hkl ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (show 0 ≤ δ / 2 by positivity), ENNReal.toReal_ofReal'] at hle_real
      have hle' : ∫ q, f.1 q ∂(μ : Measure (Z × Z)) -
          ∫ q, (Real.exp (f.1 q) - 1) ∂(ν : Measure (Z × Z)) ≤
          (klDiv (pi₀ : Measure (Z × Z)) (ν : Measure (Z × Z))).toReal + δ / 2 :=
        (le_max_left _ 0).trans hle_real
      have hc₀_eq : 2⁻¹ * (klDiv (pi₀ : Measure (Z × Z)) (ν : Measure (Z × Z))).toReal = c₀ := by
        dsimp only [c₀]; rw [conditionalSymmRate_of_symm hpi₀_symm, conditionalRate_def,
          ENNReal.toReal_mul]; norm_num
      linarith
    obtain ⟨B, hB⟩ := hψ_bdd
    let ψ' : Z → Z → ℝ := fun x y ↦ Real.exp (f.1 (x, y)) * ψ x y
    have hψ'_cont : Continuous (Function.uncurry ψ') :=
      (Real.continuous_exp.comp f.1.continuous).mul hψ_cont
    have hψ'_bdd : ∃ B' : ℝ, ∀ u v, 0 ≤ ψ' u v ∧ ψ' u v ≤ B' :=
      ⟨Real.exp ‖f.1‖ * max B 0, fun u v ↦ ⟨mul_nonneg (Real.exp_pos _).le (hB u v).1,
        mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans
          (Real.norm_eq_abs _ ▸ f.1.norm_coe_le_norm (u, v))))
          ((hB u v).2.trans (le_max_left B 0)) (hB u v).1 (Real.exp_pos _).le⟩⟩
    have hψ'_symm : ∀ u v, ψ' u v = ψ' v u := fun u v ↦ by
      dsimp only [ψ']; rw [show (v, u) = (u, v).swap from rfl, f.2, hψ_symm u v]
    have hp'_unif := tendstoUniformly_mul_pTilted hlam ⟨B, hB⟩ hp_unif f
    have hμ_eq := symmConnRefMeasure_exp_mul_eq_withDensity hψ_cont ⟨B, hB⟩ ω f
    let A : Set (FiniteMeasure (Z × Z)) :=
      G ∩ {tau | |∫ q, f.1 q ∂(tau : Measure (Z × Z)) - ∫ q, f.1 q ∂(μ : Measure (Z × Z))| < δ / 4}
    have hA_open : IsOpen A := hG.inter (isOpen_lt
      (((FiniteMeasure.continuous_integral_boundedContinuousFunction f.1).sub continuous_const).abs)
      continuous_const)
    obtain ⟨I, η, hη, hIA⟩ := exists_finset_bcf_integral_nhds_subset μ hA_open
      ⟨hμG, by simp [show (0 : ℝ) < δ / 4 by positivity]⟩
    have hprob_A : ∀ᶠ n in atTop,
        (2 : ℝ≥0∞)⁻¹ ≤ condConnectivityLaw (lam n) (pTilted p f n) (k n) (z n) A := by
      classical
      have hcompl_sub : Aᶜ ⊆ ⋃ g ∈ I, {tau : FiniteMeasure (Z × Z) |
          η ≤ |∫ q, g q ∂(tau : Measure (Z × Z)) - ∫ q, g q ∂(μ : Measure (Z × Z))|} := by
        intro tau htauA
        have hnot : ¬ ∀ g ∈ I, |∫ q, g q ∂(tau : Measure (Z × Z)) -
            ∫ q, g q ∂(μ : Measure (Z × Z))| < η := fun h ↦ htauA (hIA h)
        push Not at hnot; obtain ⟨g, hgI, hg_ge⟩ := hnot; exact mem_biUnion hgI hg_ge
      have htend_sum : ∀ J : Finset ((Z × Z) →ᵇ ℝ), Tendsto (fun n ↦ ∑ g ∈ J,
          condConnectivityLaw (lam n) (pTilted p f n) (k n) (z n)
            {tau : FiniteMeasure (Z × Z) |
              η ≤ |∫ q, g q ∂(tau : Measure (Z × Z)) - ∫ q, g q ∂(μ : Measure (Z × Z))|})
          atTop (𝓝 0) := fun J ↦ by
        induction J using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | insert g J hg ih =>
          simp only [Finset.sum_insert hg]
          have ht := tendsto_condConnectivityLaw_abs_integral_ge_zero hlam hψ'_cont hψ'_bdd
            hψ'_symm hp'_unif hω g hη
          rw [hμ_eq] at ht; simpa only [zero_add] using ht.add ih
      have hev_lt : ∀ᶠ n in atTop,
          condConnectivityLaw (lam n) (pTilted p f n) (k n) (z n) Aᶜ < (2 : ℝ≥0∞)⁻¹ := by
        filter_upwards [(htend_sum I).eventually
          (Iio_mem_nhds (ENNReal.inv_pos.2 (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ∞)))] with n hn
        exact ((measure_mono hcompl_sub).trans (measure_biUnion_finset_le I _)).trans_lt hn
      filter_upwards [hev_lt] with n hn
      by_contra hlt; push Not at hlt
      have h1 := prob_add_prob_compl
        (μ := condConnectivityLaw (lam n) (pTilted p f n) (k n) (z n)) hA_open.measurableSet
      have h2 := ENNReal.add_lt_add hlt hn
      rw [h1, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top] at h2
      exact lt_irrefl _ h2
    have hlog_ev := (tendsto_inv_mul_sum_log_tilted hlam hψ_cont ⟨B, hB⟩ hψ_symm hp_unif hω
      f).eventually (Ioi_mem_nhds (sub_lt_self _ (by positivity : (0 : ℝ) < δ / 8)))
    have hlam_big : ∀ᶠ n in atTop, (lam n)⁻¹ * Real.log 2 ≤ δ / 2 := by
      have ht : Tendsto (fun n ↦ (lam n)⁻¹ * Real.log 2) atTop (𝓝 0) := by
        simpa only [Function.comp_def, zero_mul] using
          (tendsto_inv_atTop_zero.comp hlam).mul_const (Real.log 2)
      exact (ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2))).mono fun _ h ↦ h.le
    refine coe_le_liminf_mul_ennrealLog_of_eventually_exp_le (eventually_invSpeed_pos hlam) ?_
    filter_upwards [hlam.eventually_gt_atTop 0, hprob_A, hlog_ev, hlam_big] with
      n hn hprob hi_log hlam_log
    let S_n : ℝ := ∑ e : {e : Fin (k n) × Fin (k n) // e.1 < e.2},
      Real.log (1 - clamp01 (p n (z n e.1.1) (z n e.1.2)) +
        clamp01 (p n (z n e.1.1) (z n e.1.2)) * Real.exp (f.1 (z n e.1.1, z n e.1.2)))
    have hA_tilt : ENNReal.ofReal (Real.exp (-lam n * (c₀ + δ / 2))) *
          condConnectivityLaw (lam n) (pTilted p f n) (k n) (z n) A ≤
        condConnectivityLaw (lam n) (p n) (k n) (z n) G := by
      refine le_trans ?_ (measure_mono (inter_subset_left : A ⊆ G))
      rw [condConnectivityLaw_def, condConnectivityLaw_def, finset_sum_measure_apply,
        finset_sum_measure_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun B_g _ ↦ ?_
      simp only [smul_apply, smul_eq_mul]; rw [← mul_assoc]
      let conn := connFiniteMeasureOfEdges (lam n) (k n) (z n) B_g
      by_cases hconn : conn ∈ A
      · rw [Measure.dirac_apply_of_mem hconn, mul_one, mul_one,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [edgeGraphWeight_eq_exp_mul_tilted hn (p n) (k n) (z n) B_g f]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (edgeGraphWeight_nonneg _ _ _ _)
        have hconn_mem : |∫ q, f.1 q ∂(conn : Measure (Z × Z)) -
            ∫ q, f.1 q ∂(μ : Measure (Z × Z))| < δ / 4 := hconn.2
        have hconn_f : ∫ q, f.1 q ∂(conn : Measure (Z × Z)) <
            ∫ q, f.1 q ∂(μ : Measure (Z × Z)) + δ / 4 := by linarith [(abs_lt.1 hconn_mem).2]
        have hSn_gt : lam n * (2⁻¹ * ∫ q, (Real.exp (f.1 q) - 1) ∂(ν : Measure (Z × Z)) - δ / 8) ≤
            S_n := ((lt_inv_mul_iff₀ hn).1 hi_log).le
        have hdiff_le : 2⁻¹ * (lam n * ∫ q, f.1 q ∂(conn : Measure (Z × Z))) ≤
            lam n * (2⁻¹ * ∫ q, f.1 q ∂(μ : Measure (Z × Z)) + δ / 8) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left (show -(c₀ + δ / 2) ≤
          (2⁻¹ * ∫ q, (Real.exp (f.1 q) - 1) ∂(ν : Measure (Z × Z)) - δ / 8) -
            (2⁻¹ * ∫ q, f.1 q ∂(μ : Measure (Z × Z)) + δ / 8) by linarith) hn.le]
      · rw [Measure.dirac_apply' _ hA_open.measurableSet, Set.indicator_of_notMem hconn,
          mul_zero, mul_zero]
    calc ENNReal.ofReal (Real.exp ((-c₀ - δ) / (invSpeed lam n : ℝ)))
        ≤ ENNReal.ofReal (Real.exp (-lam n * (c₀ + δ / 2))) * (2 : ℝ≥0∞)⁻¹ := by
          rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Real.exp (-Real.log 2)) by
              rw [Real.exp_neg, Real.exp_log zero_lt_two, ENNReal.ofReal_inv_of_pos zero_lt_two,
                ENNReal.ofReal_ofNat],
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            coe_invSpeed_of_nonneg hn.le, div_eq_mul_inv, inv_inv]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have hlog_lam : Real.log 2 ≤ lam n * (δ / 2) := (inv_mul_le_iff₀ hn).1 hlam_log
          nlinarith
      _ ≤ ENNReal.ofReal (Real.exp (-lam n * (c₀ + δ / 2))) *
            condConnectivityLaw (lam n) (pTilted p f n) (k n) (z n) A :=
          mul_le_mul_of_nonneg_left hprob bot_le
      _ ≤ condConnectivityLaw (lam n) (p n) (k n) (z n) G := hA_tilt

end OpenLowerBound

/-! ### 5. Conditional connectivity LDP (`thm:Main2`) and source erratum disproof -/

section MainTheorems

private lemma markSpaceKernelProps {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {muLam : ℝ → Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {qLam : ℝ → CoverageBall D → ℝ≥0∞}
    {mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {q : CoverageBall D → ℝ≥0∞}
    (hmu_symm : ∀ S : Set (EuclideanSpace ℝ (Fin d)), mu (-S) = mu S)
    (hψ_cont : Continuous (fun p : CoverageBall D × CoverageBall D ↦
      asymptoticConnectionKernel mu q p.1 p.2))
    (hmu_unif : TendstoUniformly (fun r (p : CoverageBall D × CoverageBall D) ↦
      r ^ (-3 : ℝ) * (muLam r (p.1.toSet - p.2.toSet)).toReal)
      (fun p ↦ (mu (p.1.toSet - p.2.toSet)).toReal) atTop)
    (hq_unif : TendstoUniformly (fun r (b : CoverageBall D) ↦ r ^ (2 : ℝ) * (qLam r b).toReal)
      (fun b ↦ (q b).toReal) atTop)
    (hmu_bdd : ∃ M : ℝ, ∀ b₁ b₂ : CoverageBall D, (mu (b₁.toSet - b₂.toSet)).toReal ≤ M)
    (hq_bdd : ∃ K : ℝ, ∀ b : CoverageBall D, (q b).toReal ≤ K) :
    let ψ : MarkSpace d D → MarkSpace d D → ℝ := fun x y ↦ asymptoticConnectionKernel mu q x.2 y.2
    Continuous (Function.uncurry ψ) ∧ (∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) ∧
      (∀ u v, ψ u v = ψ v u) ∧
      TendstoUniformly (fun n (q' : MarkSpace d D × MarkSpace d D) ↦
        lam n * connectionProb (muLam (lam n)) (qLam (lam n)) q'.1.2 q'.2.2)
        (Function.uncurry ψ) atTop := by
  obtain ⟨M, hM⟩ := hmu_bdd; obtain ⟨K, hK⟩ := hq_bdd
  refine ⟨hψ_cont.comp (continuous_snd.prodMap continuous_snd),
    ⟨max M 0 * (max K 0) ^ 2, fun u v ↦ ⟨asymptoticConnectionKernel_nonneg _ _ _ _, by
      dsimp only; rw [asymptoticConnectionKernel_def]
      calc (mu (u.2.toSet - v.2.toSet)).toReal * (q u.2).toReal * (q v.2).toReal
          ≤ max M 0 * max K 0 * max K 0 := mul_le_mul (mul_le_mul ((hM _ _).trans (le_max_left _ _))
            ((hK _).trans (le_max_left _ _)) ENNReal.toReal_nonneg (le_max_right _ _))
            ((hK _).trans (le_max_left _ _)) ENNReal.toReal_nonneg (by positivity)
        _ = max M 0 * (max K 0) ^ 2 := by ring⟩⟩,
    fun u v ↦ by
      dsimp only; rw [asymptoticConnectionKernel_def, asymptoticConnectionKernel_def,
        show v.2.toSet - u.2.toSet = -(u.2.toSet - v.2.toSet) from (neg_sub _ _).symm,
        hmu_symm]; ring,
    ?_⟩
  have hU := (tendstoUniformly_mul_connectionProb hmu_unif hq_unif ⟨M, hM⟩ ⟨K, hK⟩).comp
    (fun p : MarkSpace d D × MarkSpace d D ↦ (p.1.2, p.2.2))
  rw [Metric.tendstoUniformly_iff] at hU ⊢
  exact fun ε hε ↦ hlam.eventually (hU ε hε)

/-- **Weak conditional LDP (`Lemma \label{thm:Main2}`)**: given `lam n → ∞`, uniform
critical scaling `lam n * p n → ψ` to a continuous bounded symmetric kernel `ψ`, and weak
convergence of the empirical mark measure `ω_n → ω`, the conditional connectivity law satisfies the
weak LDP on `FiniteMeasure (Z × Z)` at speed `invSpeed lam` with rate `conditionalSymmRate`. -/
theorem hasWeakLDP_condConnectivityLaw {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop)
    {k : ℕ → ℕ} {z : ℕ → ℕ → Z} {ω : FiniteMeasure Z}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω)) :
    HasWeakLDP atTop (invSpeed lam) (fun n ↦ condConnectivityLaw (lam n) (p n) (k n) (z n))
      (conditionalSymmRate (symmConnRefMeasure ψ ω)) :=
  hasWeakLDP_iff_biInf.2 ⟨lowerSemicontinuous_conditionalSymmRate _,
    fun _ hG ↦ le_liminf_condConnectivityLaw_isOpen hlam hψ_cont hψ_bdd hψ_symm hp_unif hω hG,
    fun _ hK ↦ limsup_condConnectivityLaw_isCompact_le hlam hψ_cont hψ_bdd hψ_symm hp_unif hω hK⟩

/-- **Full conditional LDP (`Lemma \label{thm:Main2}`)**: under the same hypotheses,
`condConnectivityLaw` satisfies the full LDP on `FiniteMeasure (Z × Z)` at speed `invSpeed lam`
with good symmetric rate function `conditionalSymmRate (symmConnRefMeasure ψ ω)`. -/
theorem hasLDP_condConnectivityLaw {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop)
    {k : ℕ → ℕ} {z : ℕ → ℕ → Z} {ω : FiniteMeasure Z}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω)) :
    HasLDP atTop (invSpeed lam) (fun n ↦ condConnectivityLaw (lam n) (p n) (k n) (z n))
      (conditionalSymmRate (symmConnRefMeasure ψ ω)) := by
  have hsp : (fun n ↦ Real.toNNReal (lam n)⁻¹) = invSpeed lam :=
    funext fun n ↦ (invSpeed_def lam n).symm
  exact (hasWeakLDP_condConnectivityLaw hlam hψ_cont hψ_bdd hψ_symm hp_unif
    hω).hasLDP_of_isExponentiallyTight (tendsto_invSpeed_zero hlam)
      (hsp ▸ isExponentiallyTight_condConnectivityLaw hlam hψ_bdd.choose_spec hp_unif hω)

/-- **Spatial Boolean mark-space specialization of `Lemma \label{thm:Main2}`**:
for `Z = MarkSpace d D`, `connectionProb (muLam (lam n)) (qLam (lam n))`, and limiting kernel
`asymptoticConnectionKernel mu q`, the conditional connectivity law satisfies the full LDP with good
rate function `conditionalSymmRate`. -/
theorem hasLDP_condConnectivityLaw_markSpace {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {muLam : ℝ → Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {qLam : ℝ → CoverageBall D → ℝ≥0∞}
    {mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {q : CoverageBall D → ℝ≥0∞}
    (hmu_symm : ∀ S : Set (EuclideanSpace ℝ (Fin d)), mu (-S) = mu S)
    (hψ_cont : Continuous (fun p : CoverageBall D × CoverageBall D ↦
      asymptoticConnectionKernel mu q p.1 p.2))
    (hmu_unif : TendstoUniformly (fun r (p : CoverageBall D × CoverageBall D) ↦
      r ^ (-3 : ℝ) * (muLam r (p.1.toSet - p.2.toSet)).toReal)
      (fun p ↦ (mu (p.1.toSet - p.2.toSet)).toReal) atTop)
    (hq_unif : TendstoUniformly (fun r (b : CoverageBall D) ↦ r ^ (2 : ℝ) * (qLam r b).toReal)
      (fun b ↦ (q b).toReal) atTop)
    (hmu_bdd : ∃ M : ℝ, ∀ b₁ b₂ : CoverageBall D, (mu (b₁.toSet - b₂.toSet)).toReal ≤ M)
    (hq_bdd : ∃ K : ℝ, ∀ b : CoverageBall D, (q b).toReal ≤ K)
    {k : ℕ → ℕ} {z : ℕ → ℕ → MarkSpace d D} {ω : FiniteMeasure (MarkSpace d D)}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω)) :
    HasLDP atTop (invSpeed lam)
      (fun n ↦ condConnectivityLaw (lam n)
        (fun x y ↦ connectionProb (muLam (lam n)) (qLam (lam n)) x.2 y.2) (k n) (z n))
      (conditionalSymmRate (symmConnRefMeasure
        (fun x y : MarkSpace d D ↦ asymptoticConnectionKernel mu q x.2 y.2) ω)) := by
  obtain ⟨hc, hb, hs, hu⟩ :=
    markSpaceKernelProps hlam hmu_symm hψ_cont hmu_unif hq_unif hmu_bdd hq_bdd
  exact hasLDP_condConnectivityLaw hlam hc hb hs hu hω

/-- **Source erratum disproof**: whenever `symmConnRefMeasure ψ ω` charges an off-diagonal point
`q₀` (`q₀.1 ≠ q₀.2`), the unrestricted rate function `conditionalRate` fails to govern `HasLDP`
for `condConnectivityLaw` because restricting `ν_ω` to a small open rectangle around `q₀` yields
an asymmetric measure with finite `conditionalRate` but infinite true rate `conditionalSymmRate`. -/
theorem not_hasLDP_condConnectivityLaw_conditionalRate {Z : Type*} [TopologicalSpace Z]
    [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) {p : ℕ → Z → Z → ℝ} {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop)
    {k : ℕ → ℕ} {z : ℕ → ℕ → Z} {ω : FiniteMeasure Z}
    (hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω))
    {q₀ : Z × Z} (hq₀_ne : q₀.1 ≠ q₀.2)
    (hq₀_supp : q₀ ∈ (symmConnRefMeasure ψ ω : Measure (Z × Z)).support) :
    ¬ HasLDP atTop (invSpeed lam)
      (fun n ↦ condConnectivityLaw (lam n) (p n) (k n) (z n))
      (fun pi ↦ conditionalRate
        (symmConnRefMeasure ψ ω : Measure (Z × Z)) (pi : Measure (Z × Z))) := by
  intro hLDP_bad
  let ν : FiniteMeasure (Z × Z) := symmConnRefMeasure ψ ω
  have hrate_eq := (hasLDP_condConnectivityLaw hlam hψ_cont hψ_bdd hψ_symm hp_unif hω).rate_unique
    hLDP_bad
  obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := t2_separation hq₀_ne
  let S : Set (Z × Z) := U ×ˢ V; have hS_open : IsOpen S := hU.prod hV
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hνS_pos : 0 < (ν : Measure (Z × Z)) S :=
    (Measure.mem_support_iff_forall q₀).1 hq₀_supp S (hS_open.mem_nhds ⟨hqU, hqV⟩)
  let piS : FiniteMeasure (Z × Z) := ⟨(ν : Measure (Z × Z)).restrict S, inferInstance⟩
  have hpiS_not_symm : ¬ IsSymmetricFiniteMeasure piS := by
    intro hsym
    have hdisj : S ∩ Prod.swap ⁻¹' S = ∅ := by
      ext ⟨x, y⟩; simp only [S, mem_inter_iff, mem_prod, mem_preimage, Prod.swap_prod_mk,
        mem_empty_iff_false, iff_false, not_and]
      intro ⟨hxU, _⟩ _ hxV; exact hUV.le_bot ⟨hxU, hxV⟩
    have hmap0 : ((piS : Measure (Z × Z)).map Prod.swap) S = 0 := by
      rw [Measure.map_apply measurable_swap hS_meas]
      change ((ν : Measure (Z × Z)).restrict S) (Prod.swap ⁻¹' S) = 0
      rw [Measure.restrict_apply (measurable_swap hS_meas), Set.inter_comm _ S, hdisj,
        measure_empty]
    have hpiS_val : (piS : Measure (Z × Z)) S = (ν : Measure (Z × Z)) S := by
      change ((ν : Measure (Z × Z)).restrict S) S = (ν : Measure (Z × Z)) S
      rw [Measure.restrict_apply hS_meas, Set.inter_self]
    rw [(isSymmetricFiniteMeasure_iff piS).1 hsym, hpiS_val] at hmap0; exact hνS_pos.ne' hmap0
  have hkl_le : klDiv (piS : Measure (Z × Z)) (ν : Measure (Z × Z)) ≤
      (ν : Measure (Z × Z)) Set.univ := by
    change klDiv ((ν : Measure (Z × Z)).restrict S) (ν : Measure (Z × Z)) ≤ _
    rw [klDiv_eq_lintegral_klFun_of_ac
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)]
    have h_ae : (fun q ↦ ENNReal.ofReal
        (klFun (((ν : Measure (Z × Z)).restrict S).rnDeriv (ν : Measure (Z × Z)) q).toReal)) =ᵐ[
          (ν : Measure (Z × Z))]
        fun q ↦ ENNReal.ofReal (klFun (S.indicator (1 : Z × Z → ℝ≥0∞) q).toReal) :=
      (Measure.rnDeriv_restrict_self (ν : Measure (Z × Z)) hS_meas).mono fun q hq ↦ by
        simp only [hq]
    rw [lintegral_congr_ae h_ae]
    calc ∫⁻ q, ENNReal.ofReal (klFun (S.indicator (1 : Z × Z → ℝ≥0∞) q).toReal)
          ∂(ν : Measure (Z × Z))
        ≤ ∫⁻ _q, (1 : ℝ≥0∞) ∂(ν : Measure (Z × Z)) := lintegral_mono fun q ↦ by
          by_cases hq : q ∈ S <;> simp [hq, klFun_one, klFun_zero]
      _ = (ν : Measure (Z × Z)) Set.univ := by simp
  have hbad_ne_top : conditionalRate (ν : Measure (Z × Z)) (piS : Measure (Z × Z)) ≠ ∞ := by
    rw [conditionalRate_def]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
      (lt_of_le_of_lt hkl_le (measure_lt_top _ _)).ne
  exact hbad_ne_top
    ((congrFun hrate_eq piS).symm.trans (conditionalSymmRate_of_not_symm hpiS_not_symm))

private def unitBall3 (c : ℝ) (hc : |c| < 9) :
    CoverageBall (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10) :=
  ⟨EuclideanSpace.single 0 c, 1,
    by rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]; linarith,
    zero_lt_one, fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      have hd : dist (EuclideanSpace.single (0 : Fin 3) c) 0 = |c| := by
        rw [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
      linarith [dist_triangle y (EuclideanSpace.single 0 c) 0]⟩

private lemma empiricalMark_alternating_eq {Z : Type*} [MeasurableSpace Z] (z₀ z₁ : Z)
    (n : ℕ) :
    empiricalMarkFiniteMeasure ((n : ℝ) + 1) (2 * (n + 1))
      (fun i ↦ if i % 2 = 0 then z₀ else z₁) =
      ⟨Measure.dirac z₀ + Measure.dirac z₁, inferInstance⟩ := by
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range (2 * m),
      Measure.dirac (if i % 2 = 0 then z₀ else z₁) =
      (m : ℝ≥0∞) • (Measure.dirac z₀ + Measure.dirac z₁) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      have h0 : (2 * m) % 2 = 0 := by omega
      simp [h0, add_assoc]
  apply FiniteMeasure.toMeasure_injective
  rw [empiricalMarkFiniteMeasure_toMeasure, hsum (n + 1), smul_smul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)), Nat.cast_add, Nat.cast_one,
    inv_mul_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0), ENNReal.ofReal_one, one_smul]; rfl

/-- Concrete 3D spatial Boolean model witness in `Metric.ball 0 10` satisfying all hypotheses of
`hasLDP_condConnectivityLaw_markSpace` and refuting the unrestricted `conditionalRate`. -/
theorem not_hasLDP_condConnectivityLaw_conditionalRate_markSpace :
    ∃ (lam : ℕ → ℝ) (muLam : ℝ → Set (EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞)
      (qLam : ℝ → CoverageBall (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10) → ℝ≥0∞)
      (mu : Set (EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞)
      (q : CoverageBall (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10) → ℝ≥0∞)
      (k : ℕ → ℕ) (z : ℕ → ℕ → MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10))
      (ω : FiniteMeasure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10))),
      HasLDP atTop (invSpeed lam)
        (fun n ↦ condConnectivityLaw (lam n)
          (fun x y ↦ connectionProb (muLam (lam n)) (qLam (lam n)) x.2 y.2) (k n) (z n))
        (conditionalSymmRate (symmConnRefMeasure
          (fun x y : MarkSpace 3 (Metric.ball 0 10) ↦ asymptoticConnectionKernel mu q x.2 y.2) ω)) ∧
      ¬ HasLDP atTop (invSpeed lam)
        (fun n ↦ condConnectivityLaw (lam n)
          (fun x y ↦ connectionProb (muLam (lam n)) (qLam (lam n)) x.2 y.2) (k n) (z n))
        (fun pi : FiniteMeasure (MarkSpace 3 (Metric.ball 0 10) × MarkSpace 3 (Metric.ball 0 10)) ↦
          conditionalRate (symmConnRefMeasure
            (fun x y : MarkSpace 3 (Metric.ball 0 10) ↦ asymptoticConnectionKernel mu q x.2 y.2) ω :
            Measure (MarkSpace 3 (Metric.ball 0 10) × MarkSpace 3 (Metric.ball 0 10)))
            (pi : Measure _)) := by
  let D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 10
  let b₀ := unitBall3 0 (by norm_num); let b₁ := unitBall3 1 (by norm_num)
  let z₀ : MarkSpace 3 D := (b₀.center, b₀); let z₁ : MarkSpace 3 D := (b₁.center, b₁)
  let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let muLam : ℝ → Set (EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞ :=
    fun r S ↦ ENNReal.ofReal (r ^ (3 : ℝ)) * volume S
  let qLam : ℝ → CoverageBall D → ℝ≥0∞ := fun r b ↦ ENNReal.ofReal (r ^ (-2 : ℝ) * b.radius)
  let mu : Set (EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞ := fun S ↦ volume S
  let q : CoverageBall D → ℝ≥0∞ := fun b ↦ ENNReal.ofReal b.radius
  let k : ℕ → ℕ := fun n ↦ 2 * (n + 1)
  let z : ℕ → ℕ → MarkSpace 3 D := fun _ i ↦ if i % 2 = 0 then z₀ else z₁
  let ω : FiniteMeasure (MarkSpace 3 D) := ⟨Measure.dirac z₀ + Measure.dirac z₁, inferInstance⟩
  have hlam : Tendsto lam atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hmu_symm : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), mu (-S) = mu S := fun S ↦ by
    dsimp only [mu]; rw [show -S = (-1 : ℝ) • S by ext x; simp, Measure.addHaar_smul]; simp
  have hψ_cont : Continuous (fun p : CoverageBall D × CoverageBall D ↦
      asymptoticConnectionKernel mu q p.1 p.2) := by
    have heq : (fun p : CoverageBall D × CoverageBall D ↦
        asymptoticConnectionKernel mu q p.1 p.2) = fun p ↦
        4 / 3 * Real.pi * (p.1.radius + p.2.radius) ^ 3 * p.1.radius * p.2.radius := by
      ext ⟨u, v⟩; have := Real.pi_pos; have := u.radius_pos; have := v.radius_pos
      rw [asymptoticConnectionKernel_def, show mu (u.toSet - v.toSet) =
        ENNReal.ofReal (4 / 3 * Real.pi * (u.radius + v.radius) ^ 3) from
          u.volume_toSet_sub_toSet_fin_three v,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal u.radius_pos.le,
        ENNReal.toReal_ofReal v.radius_pos.le]
    rw [heq]
    have hr₁ : Continuous (fun p : CoverageBall D × CoverageBall D ↦ p.1.radius) :=
      CoverageBall.continuous_radius.comp continuous_fst
    have hr₂ : Continuous (fun p : CoverageBall D × CoverageBall D ↦ p.2.radius) :=
      CoverageBall.continuous_radius.comp continuous_snd
    exact ((continuous_const.mul ((hr₁.add hr₂).pow 3)).mul hr₁).mul hr₂
  have hmu_unif : TendstoUniformly (fun r (p : CoverageBall D × CoverageBall D) ↦
      r ^ (-3 : ℝ) * (muLam r (p.1.toSet - p.2.toSet)).toReal)
      (fun p ↦ (mu (p.1.toSet - p.2.toSet)).toReal) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr ⟨u, v⟩
    have hvol : (muLam r (u.toSet - v.toSet)).toReal =
        r ^ (3 : ℝ) * (mu (u.toSet - v.toSet)).toReal := by
      dsimp only [muLam, mu]; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [Real.dist_eq, hvol, ← mul_assoc, ← Real.rpow_add hr, show (-3 : ℝ) + 3 = 0 by norm_num,
      Real.rpow_zero, one_mul, sub_self, abs_zero]
    exact hε
  have hq_unif : TendstoUniformly (fun r (b : CoverageBall D) ↦ r ^ (2 : ℝ) * (qLam r b).toReal)
      (fun b ↦ (q b).toReal) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr b
    have hqb : (qLam r b).toReal = r ^ (-2 : ℝ) * (q b).toReal := by
      dsimp only [qLam, q]
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) b.radius_pos.le),
        ENNReal.toReal_ofReal b.radius_pos.le]
    rw [Real.dist_eq, hqb, ← mul_assoc, ← Real.rpow_add hr, show (2 : ℝ) + -2 = 0 by norm_num,
      Real.rpow_zero, one_mul, sub_self, abs_zero]
    exact hε
  have hmu_bdd : ∃ M : ℝ, ∀ b₁ b₂ : CoverageBall D, (mu (b₁.toSet - b₂.toSet)).toReal ≤ M :=
    ⟨4 / 3 * Real.pi * (2 * Metric.diam D) ^ 3, fun u v ↦ by
      have := Real.pi_pos; have := u.radius_pos; have := v.radius_pos
      dsimp only [mu]
      rw [u.volume_toSet_sub_toSet_fin_three v, ENNReal.toReal_ofReal (by positivity)]
      have h1 := u.radius_le_diam Metric.isBounded_ball
      have h2 := v.radius_le_diam Metric.isBounded_ball
      gcongr; linarith⟩
  have hq_bdd : ∃ K : ℝ, ∀ b : CoverageBall D, (q b).toReal ≤ K :=
    ⟨Metric.diam D, fun b ↦ by
      dsimp only [q]; rw [ENNReal.toReal_ofReal b.radius_pos.le]
      exact b.radius_le_diam Metric.isBounded_ball⟩
  have hω : Tendsto (fun n ↦ empiricalMarkFiniteMeasure (lam n) (k n) (z n)) atTop (𝓝 ω) := by
    simp_rw [show ∀ n, empiricalMarkFiniteMeasure (lam n) (k n) (z n) = ω from
      empiricalMark_alternating_eq z₀ z₁]
    exact tendsto_const_nhds
  obtain ⟨hψ_c, hψ_b, hψ_s, hp_u⟩ :=
    markSpaceKernelProps hlam hmu_symm hψ_cont hmu_unif hq_unif hmu_bdd hq_bdd
  let ψ : MarkSpace 3 D → MarkSpace 3 D → ℝ := fun x y ↦ asymptoticConnectionKernel mu q x.2 y.2
  have hne : z₀ ≠ z₁ := fun h ↦ by
    have h0 := congrArg (fun p : MarkSpace 3 D ↦ p.1 0) h
    norm_num [z₀, z₁, b₀, b₁, unitBall3] at h0
  have hsupp : (z₀, z₁) ∈
      (symmConnRefMeasure ψ ω : Measure (MarkSpace 3 D × MarkSpace 3 D)).support := by
    rw [Measure.mem_support_iff_forall]; intro U hU
    have h0 : 0 < (symmConnRefMeasure ψ ω : Measure _) {(z₀, z₁)} := by
      have hm : Measurable (fun a : MarkSpace 3 D × MarkSpace 3 D ↦
          ENNReal.ofReal (ψ a.1 a.2)) := ENNReal.measurable_ofReal.comp hψ_c.measurable
      rw [symmConnRefMeasure_toMeasure ψ ω hψ_b, withDensity_apply _ (MeasurableSet.singleton _),
        Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac' (z₀, z₁) hm]
      have hprod_pos : 0 < ((ω.prod ω : FiniteMeasure (MarkSpace 3 D × MarkSpace 3 D)) :
          Measure _) {(z₀, z₁)} := by
        rw [FiniteMeasure.toMeasure_prod, ← Set.singleton_prod_singleton, Measure.prod_prod]
        have hω0 : (1 : ℝ≥0∞) ≤ (ω : Measure _) {z₀} := by
          change 1 ≤ (Measure.dirac z₀ + Measure.dirac z₁) {z₀}; simp
        have hω1 : (1 : ℝ≥0∞) ≤ (ω : Measure _) {z₁} := by
          change 1 ≤ (Measure.dirac z₀ + Measure.dirac z₁) {z₁}; simp
        exact ENNReal.mul_pos (zero_lt_one.trans_le hω0).ne' (zero_lt_one.trans_le hω1).ne'
      have hψ_pos : 0 < ψ z₀ z₁ := by
        have := Real.pi_pos; have := b₀.radius_pos; have := b₁.radius_pos
        dsimp only [ψ, z₀, z₁]; rw [asymptoticConnectionKernel_def]; dsimp only [mu, q]
        rw [b₀.volume_toSet_sub_toSet_fin_three b₁, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal b₀.radius_pos.le, ENNReal.toReal_ofReal b₁.radius_pos.le]
        have hr0 : b₀.radius = 1 := rfl; have hr1 : b₁.radius = 1 := rfl; rw [hr0, hr1]; positivity
      exact ENNReal.mul_pos hprod_pos.ne' (ENNReal.ofReal_pos.2 hψ_pos).ne'
    exact h0.trans_le (measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)))
  exact ⟨lam, muLam, qLam, mu, q, k, z, ω,
    hasLDP_condConnectivityLaw_markSpace hlam hmu_symm hψ_cont hmu_unif hq_unif hmu_bdd hq_bdd hω,
    not_hasLDP_condConnectivityLaw_conditionalRate hlam hψ_c hψ_b hψ_s hp_u hω hne hsupp⟩

end MainTheorems

end Papers.arxiv_2108_11820
