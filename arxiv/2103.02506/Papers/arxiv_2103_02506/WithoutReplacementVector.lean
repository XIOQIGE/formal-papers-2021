module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Michael Lingzhi Li,
   "Stochastic Cutting Planes for Data-Driven Optimization", arXiv:2103.02506,
   https://arxiv.org/abs/2103.02506. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.NormSubgaussianVector.SumConcentration
public import Papers.arxiv_2103_02506.Defs

import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Dimension-Free Vector Concentration for Sampling Without Replacement

Derives Hoeffding's (1963, Theorem 4) convex ordering comparing sampling without replacement to
i.i.d. sampling with replacement in arbitrary real normed spaces from
`ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_univ`, and combines it with
`PaperLib.Probability.NormSubgaussianVector.SumConcentration` to establish dimension-free
without-replacement concentration for empirical averages of bounded vectors in `EuclideanSpace ℝ`.

## Main declarations

* `Papers.«arxiv-2103.02506».hoeffding_without_le_with_replacement`: for every convex function `Φ`
  on a real normed space, the uniform average of `Φ (n⁻¹ • ∑ i ∈ S, x i)` over `n`-subsets `S`
  is at most the uniform average over `n`-tuples `k : Fin n → Fin N`.
* `Papers.«arxiv-2103.02506».uniformSubsetMeasure_norm_avg_tail`: exponential tail bound for the
  empirical average norm under `uniformSubsetMeasure (Fin N) n`.
* `Papers.«arxiv-2103.02506».uniformSubsetMeasure_norm_avg_le`: high-probability bound
  `1 - ε ≤ (uniformSubsetMeasure (Fin N) n).real {S | ‖...‖ ≤ 12 * σ * √(log (2 / ε) / n)}` for
  `1 ≤ n ≤ N` and `0 < ε ≤ 1`.
* `Papers.«arxiv-2103.02506».uniformSubsetMeasure_norm_avg_le_of_norm_le`: high-probability bound
  with constant `24 * B` from uniform norm bounds `‖v i‖ ≤ B`.

## Source correspondence

* Supports `Stochastic_Cutting_Planes.tex`, Section 2.1 (`\label{lem:riskmin}`) and
  Appendix A (`\label{lem:matvecconcentration}`) via W. Hoeffding (1963), *Probability inequalities
  for sums of bounded random variables*, Theorem 4.
-/

public section

namespace Papers.arxiv_2103_02506

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

section CombinatorialConvexOrdering

private def permToSubset {N n : ℕ} (hnN : n ≤ N) (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.image fun t : Fin n ↦ π (Fin.castLEEmb hnN t)

private lemma permToSubset_mem {N n : ℕ} (hnN : n ≤ N) (π : Equiv.Perm (Fin N)) :
    permToSubset hnN π ∈ (Finset.univ : Finset (Fin N)).powersetCard n := by
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
  rw [permToSubset, Finset.card_image_of_injective _
    (fun _ _ h ↦ (Fin.castLEEmb hnN).injective (π.injective h)),
    Finset.card_univ, Fintype.card_fin]

private lemma sum_permToSubset {E : Type*} [AddCommMonoid E] {N n : ℕ} (hnN : n ≤ N)
    (π : Equiv.Perm (Fin N)) (x : Fin N → E) :
    ∑ i ∈ permToSubset hnN π, x i = ∑ t : Fin n, x (π (Fin.castLEEmb hnN t)) :=
  Finset.sum_image fun _ _ _ _ h ↦ (π.injective.comp (Fin.castLEEmb hnN).injective) h

private def finSumSplit {N n : ℕ} (hnN : n ≤ N) : Fin n ⊕ Fin (N - n) ≃ Fin N where
  toFun
    | Sum.inl i => Fin.castLEEmb hnN i
    | Sum.inr j => ⟨n + j.1, by omega⟩
  invFun k := if hk : k.1 < n then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - n, by omega⟩
  left_inv
    | Sum.inl i => by simp [Fin.castLEEmb]
    | Sum.inr j => by simp [show ¬ n + j.1 < n by omega]
  right_inv k := by
    by_cases hk : k.1 < n
    · simp [hk, Fin.castLEEmb]
    · simp [hk, Fin.ext_iff]; omega

private def finsetSumCompl {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    ↥S ⊕ ↥Sᶜ ≃ α where
  toFun
    | Sum.inl a => a.1
    | Sum.inr b => b.1
  invFun x := if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
  left_inv
    | Sum.inl a => by simp [a.2]
    | Sum.inr b => by simp [Finset.mem_compl.mp b.2]
  right_inv x := by by_cases hx : x ∈ S <;> simp [hx]

private noncomputable def permFiberEquiv {N n : ℕ} (hnN : n ≤ N) {S : Finset (Fin N)}
    (hScard : S.card = n) :
    {π : Equiv.Perm (Fin N) // permToSubset hnN π = S} ≃
      (Fin n ≃ ↥S) × (Fin (N - n) ≃ ↥Sᶜ) where
  toFun p :=
    let π := p.1
    let hπ := p.2
    let f₁ : Fin n → ↥S := fun t ↦
      ⟨π (Fin.castLEEmb hnN t), hπ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    have hf₁ : Function.Bijective f₁ := (Fintype.bijective_iff_injective_and_card f₁).mpr
      ⟨fun _ _ h ↦ (π.injective.comp (Fin.castLEEmb hnN).injective) (congrArg Subtype.val h),
        by simp [hScard]⟩
    let f₂ : Fin (N - n) → ↥Sᶜ := fun u ↦
      ⟨π (finSumSplit hnN (Sum.inr u)), Finset.mem_compl.mpr fun hmem ↦ by
        rw [← hπ] at hmem
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
        have h1 : finSumSplit hnN (Sum.inl t) = finSumSplit hnN (Sum.inr u) :=
          p.1.injective ht
        exact absurd ((finSumSplit hnN).injective h1) (by simp)⟩
    have hf₂ : Function.Bijective f₂ := (Fintype.bijective_iff_injective_and_card f₂).mpr
      ⟨fun _ _ h ↦ by
        have hinj := (finSumSplit hnN).injective (π.injective (congrArg Subtype.val h))
        exact Sum.inr.inj hinj,
        by simp [hScard]⟩
    (Equiv.ofBijective f₁ hf₁, Equiv.ofBijective f₂ hf₂)
  invFun e :=
    let π : Equiv.Perm (Fin N) :=
      (finSumSplit hnN).symm.trans ((Equiv.sumCongr e.1 e.2).trans (finsetSumCompl S))
    have hπ : permToSubset hnN π = S := by
      ext s
      simp only [permToSubset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        change (finsetSumCompl S ((Equiv.sumCongr e.1 e.2)
          ((finSumSplit hnN).symm (finSumSplit hnN (Sum.inl t))))) ∈ S
        simp [finsetSumCompl]
      · intro hs
        refine ⟨e.1.symm ⟨s, hs⟩, ?_⟩
        change (finsetSumCompl S ((Equiv.sumCongr e.1 e.2)
          ((finSumSplit hnN).symm (finSumSplit hnN (Sum.inl (e.1.symm ⟨s, hs⟩)))))) = s
        simp [finsetSumCompl]
    ⟨π, hπ⟩
  left_inv p := Subtype.ext (Equiv.ext fun k ↦ by
    obtain ⟨q, rfl⟩ := (finSumSplit hnN).surjective k
    cases q with
    | inl t => simp [Equiv.ofBijective, finsetSumCompl]; rfl
    | inr u => simp [Equiv.ofBijective, finsetSumCompl])
  right_inv e := Prod.ext
    (Equiv.ext fun t ↦ Subtype.ext (by
      change (finsetSumCompl S ((Equiv.sumCongr e.1 e.2)
        ((finSumSplit hnN).symm (finSumSplit hnN (Sum.inl t))))) = (e.1 t).1
      simp [finsetSumCompl]))
    (Equiv.ext fun u ↦ Subtype.ext (by
      change (finsetSumCompl S ((Equiv.sumCongr e.1 e.2)
        ((finSumSplit hnN).symm (finSumSplit hnN (Sum.inr u))))) = (e.2 u).1
      simp [finsetSumCompl]))

private lemma card_permFiber {N n : ℕ} (hnN : n ≤ N) {S : Finset (Fin N)}
    (hScard : S.card = n) :
    #((Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π ↦ permToSubset hnN π = S) =
      n.factorial * (N - n).factorial := by
  let eS : ↥S ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hScard])
  let eSc : ↥Sᶜ ≃ Fin (N - n) := Fintype.equivFinOfCardEq (by simp [hScard])
  let eProd : (Fin n ≃ ↥S) × (Fin (N - n) ≃ ↥Sᶜ) ≃
      Equiv.Perm (Fin n) × Equiv.Perm (Fin (N - n)) :=
    Equiv.prodCongr (Equiv.equivCongr (Equiv.refl _) eS) (Equiv.equivCongr (Equiv.refl _) eSc)
  rw [← Fintype.card_coe]
  calc Fintype.card {π : Equiv.Perm (Fin N) //
        π ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))).filter fun π ↦ permToSubset hnN π = S}
      = Fintype.card {π : Equiv.Perm (Fin N) // permToSubset hnN π = S} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    _ = Fintype.card ((Fin n ≃ ↥S) × (Fin (N - n) ≃ ↥Sᶜ)) :=
        Fintype.card_congr (permFiberEquiv hnN hScard)
    _ = Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (N - n))) :=
        Fintype.card_congr eProd
    _ = n.factorial * (N - n).factorial := by
        simp [Fintype.card_perm]

/-- **Hoeffding's (1963, Theorem 4) convex ordering for sampling without replacement**: for any
`1 ≤ n ≤ N`, population `x : Fin N → E`, and convex function `Φ : E → ℝ`, the expectation of
`Φ (n⁻¹ • ∑ i ∈ S, x i)` under sampling without replacement is at most its expectation under
i.i.d. uniform sampling with replacement. -/
theorem hoeffding_without_le_with_replacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N n : ℕ} (_hn1 : 1 ≤ n) (hnN : n ≤ N) (x : Fin N → E)
    {Φ : E → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) :
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        Φ ((n : ℝ)⁻¹ • ∑ i ∈ S, x i)) / (N.choose n : ℝ) ≤
      (∑ k : Fin n → Fin N, Φ ((n : ℝ)⁻¹ • ∑ t : Fin n, x (k t))) / ((N : ℝ) ^ n) := by
  have hcomp := ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_univ
    hΦ (Fin.castLEEmb hnN) (fun i ↦ (n : ℝ)⁻¹ • x i)
  have hfib : ∑ π : Equiv.Perm (Fin N), Φ (∑ t : Fin n, (n : ℝ)⁻¹ • x (π (Fin.castLEEmb hnN t))) =
      ((n.factorial * (N - n).factorial : ℕ) : ℝ) *
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, Φ ((n : ℝ)⁻¹ • ∑ i ∈ S, x i) := by
    have hsum := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin N))))
      (t := (Finset.univ : Finset (Fin N)).powersetCard n)
      (g := permToSubset hnN) (fun π _ ↦ permToSubset_mem hnN π)
      (fun π ↦ Φ ((n : ℝ)⁻¹ • ∑ i ∈ permToSubset hnN π, x i))
    have hcongr : ∀ π : Equiv.Perm (Fin N),
        Φ (∑ t : Fin n, (n : ℝ)⁻¹ • x (π (Fin.castLEEmb hnN t))) =
          Φ ((n : ℝ)⁻¹ • ∑ i ∈ permToSubset hnN π, x i) := fun π ↦ by
      rw [sum_permToSubset hnN π x, Finset.smul_sum]
    simp_rw [hcongr, ← hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = n := (Finset.mem_powersetCard.mp hS).2
    have hconst : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))).filter
        (fun π ↦ permToSubset hnN π = S),
        Φ ((n : ℝ)⁻¹ • ∑ i ∈ permToSubset hnN π, x i) = Φ ((n : ℝ)⁻¹ • ∑ i ∈ S, x i) :=
      fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_permFiber hnN hScard, nsmul_eq_mul]
  have hrhs : ((N : ℝ) ^ n)⁻¹ * ∑ k : Fin n → Fin N, Φ (∑ t : Fin n, (n : ℝ)⁻¹ • x (k t)) =
      (∑ k : Fin n → Fin N, Φ ((n : ℝ)⁻¹ • ∑ t : Fin n, x (k t))) / ((N : ℝ) ^ n) := by
    rw [inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.smul_sum]
  have hfact_eq : (Nat.factorial N : ℝ)⁻¹ * ((n.factorial * (N - n).factorial : ℕ) : ℝ) =
      (N.choose n : ℝ)⁻¹ := by
    have hbin : (N.choose n : ℝ) * ((n.factorial * (N - n).factorial : ℕ) : ℝ) =
        (Nat.factorial N : ℝ) := by
      exact_mod_cast (Nat.mul_assoc (N.choose n) n.factorial (N - n).factorial).symm.trans
        (Nat.choose_mul_factorial_mul_factorial hnN)
    have hNpos : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hchpos : (N.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnN).ne'
    field_simp [hNpos, hchpos]
    linarith
  rw [hfib, ← mul_assoc, hfact_eq, inv_mul_eq_div, hrhs] at hcomp
  exact hcomp

end CombinatorialConvexOrdering

section SubsetSampleVectorConcentration

private lemma convexOn_sqrt_one_add_sq_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) :
    ConvexOn ℝ Set.univ (fun x : H ↦ Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : |lam| * ‖a • x + b • y‖ ≤ a * (|lam| * ‖x‖) + b * (|lam| * ‖y‖) := by
    calc |lam| * ‖a • x + b • y‖ ≤ |lam| * (‖a • x‖ + ‖b • y‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg lam)
      _ = a * (|lam| * ‖x‖) + b * (|lam| * ‖y‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
  set u := |lam| * ‖x‖
  set v := |lam| * ‖y‖
  have hsq1 : 1 + lam ^ 2 * ‖a • x + b • y‖ ^ 2 ≤ 1 + (a * u + b * v) ^ 2 := by
    have hpow := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hnorm 2
    rw [mul_pow, sq_abs] at hpow
    linarith
  have hrad_le : (a * Real.sqrt (1 + u ^ 2) + b * Real.sqrt (1 + v ^ 2)) ^ 2 -
      (1 + (a * u + b * v) ^ 2) =
      2 * a * b * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) - (1 + u * v)) := by
    have hsq_u : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have hsq_v : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    have h_ab : a ^ 2 + b ^ 2 - 1 = -(2 * a * b) := by
      have h1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
      linarith
    calc (a * Real.sqrt (1 + u ^ 2) + b * Real.sqrt (1 + v ^ 2)) ^ 2 -
          (1 + (a * u + b * v) ^ 2)
        = a ^ 2 * Real.sqrt (1 + u ^ 2) ^ 2 +
            2 * (a * Real.sqrt (1 + u ^ 2)) * (b * Real.sqrt (1 + v ^ 2)) +
            b ^ 2 * Real.sqrt (1 + v ^ 2) ^ 2 - (1 + (a * u + b * v) ^ 2) := by
          rw [add_pow_two, mul_pow a, mul_pow b]
      _ = a ^ 2 * (1 + u ^ 2) + b ^ 2 * (1 + v ^ 2) +
            2 * a * b * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) -
            (1 + (a * u + b * v) ^ 2) := by
          rw [hsq_u, hsq_v]; ring
      _ = (a ^ 2 + b ^ 2 - 1) +
            2 * a * b * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) - u * v) := by ring
      _ = 2 * a * b * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) - (1 + u * v)) := by
          rw [h_ab]; ring
  have hcs2 : 1 + u * v ≤ Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := by
    have hnn : 0 ≤ Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := by positivity
    refine le_of_sq_le_sq ?_ hnn
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (u - v)]
  have hfin : 1 + (a * u + b * v) ^ 2 ≤
      (a * Real.sqrt (1 + u ^ 2) + b * Real.sqrt (1 + v ^ 2)) ^ 2 := by
    have hterm : 0 ≤ 2 * a * b * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) - (1 + u * v)) :=
      mul_nonneg (mul_nonneg (by positivity) hb) (sub_nonneg.mpr hcs2)
    linarith
  have hsq_u' : lam ^ 2 * ‖x‖ ^ 2 = u ^ 2 := by dsimp [u]; rw [mul_pow, sq_abs]
  have hsq_v' : lam ^ 2 * ‖y‖ ^ 2 = v ^ 2 := by dsimp [v]; rw [mul_pow, sq_abs]
  dsimp only
  rw [hsq_u', hsq_v']
  exact (Real.sqrt_le_sqrt hsq1).trans
    (Real.sqrt_le_iff.mpr ⟨by positivity, hfin⟩)

private lemma convexOn_normSubgaussianExpPot {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (lam : ℝ) : ConvexOn ℝ Set.univ (normSubgaussianExpPot lam : H → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [normSubgaussianExpPot_def]
  have hr := (convexOn_sqrt_one_add_sq_norm lam (H := H)).2 (Set.mem_univ x) (Set.mem_univ y)
    ha hb hab
  have hexp := convexOn_exp.2 (Set.mem_univ (Real.sqrt (1 + lam ^ 2 * ‖x‖ ^ 2)))
    (Set.mem_univ (Real.sqrt (1 + lam ^ 2 * ‖y‖ ^ 2))) ha hb hab
  exact (Real.exp_le_exp.mpr hr).trans hexp

private lemma convexOn_exp_mul_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (fun x : H ↦ Real.exp (lam * ‖x‖)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hn := (convexOn_norm convex_univ (E := H)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hm : lam * ‖a • x + b • y‖ ≤ a * (lam * ‖x‖) + b * (lam * ‖y‖) := by
    calc lam * ‖a • x + b • y‖ ≤ lam * (a * ‖x‖ + b * ‖y‖) :=
          mul_le_mul_of_nonneg_left hn hlam
      _ = a * (lam * ‖x‖) + b * (lam * ‖y‖) := by ring
  exact (Real.exp_le_exp.mpr hm).trans (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

private lemma measureReal_uniformSubset_ge_le_of_exp {N n : ℕ} {f : Finset (Fin N) → ℝ}
    {lam t M : ℝ} (hlam : 0 ≤ lam)
    (hint_le : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n, Real.exp (lam * f S)) /
        (N.choose n : ℝ) ≤ M)
    (hnN : n ≤ N) :
    (uniformSubsetMeasure (Fin N) n).real {S | t ≤ f S} ≤ Real.exp (-lam * t) * M := by
  have := isProbabilityMeasure_uniformSubsetMeasure (U := Fin N) (by simpa using hnN)
  let PS := (Finset.univ : Finset (Fin N)).powersetCard n
  have hPS_ne : PS.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hnN
  have hint_eq : ∫ S, Real.exp (lam * f S) ∂(uniformSubsetMeasure (Fin N) n) =
      (∑ S ∈ PS, Real.exp (lam * f S)) / (N.choose n : ℝ) := by
    rw [uniformSubsetMeasure_def, Finset.integral_uniformOn_finset]
    simp only [smul_eq_mul, inv_mul_eq_div, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, PS]
  have hint : Integrable (fun S ↦ Real.exp (lam * f S)) (uniformSubsetMeasure (Fin N) n) := by
    rw [uniformSubsetMeasure_def]
    exact Finset.integrable_uniformOn_finset _ _
  have hsub : {S | t ≤ f S} ⊆ {S | Real.exp (lam * t) ≤ Real.exp (lam * f S)} := fun S hS ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hlam)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (lam * t))
  have h1 : Real.exp (lam * t) * (uniformSubsetMeasure (Fin N) n).real {S | t ≤ f S} ≤ M :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans (hint_eq ▸ hint_le))
  have h2 := (le_div_iff₀' (Real.exp_pos (lam * t))).mpr h1
  simpa [div_eq_inv_mul, ← Real.exp_neg, neg_mul] using h2

/-- **Dimension-free tail bound for empirical averages under `uniformSubsetMeasure (Fin N) n`**:
for `1 ≤ n ≤ N`, vectors `v : Fin N → EuclideanSpace ℝ (Fin d)` with mean
`μ = (N : ℝ)⁻¹ • ∑ i, v i` and deviation bound `∀ i, ‖v i - μ‖ ≤ σ` (`0 < σ`), and every
`r ≥ 0`:
`(uniformSubsetMeasure (Fin N) n).real {S | r ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ S, v i - μ‖} ≤`
`Real.exp (1 - (n : ℝ) * r ^ 2 / (36 * σ ^ 2))`. -/
theorem uniformSubsetMeasure_norm_avg_tail {N n d : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) {σ r : ℝ} (hσ : 0 < σ)
    (hbound : ∀ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ≤ σ) (hr : 0 ≤ r) :
    (uniformSubsetMeasure (Fin N) n).real
        {S | r ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ S, v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖} ≤
      Real.exp (1 - (n : ℝ) * r ^ 2 / (36 * σ ^ 2)) := by
  have hNpos : 0 < N := lt_of_lt_of_le hn1 hnN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let μ : EuclideanSpace ℝ (Fin d) := (N : ℝ)⁻¹ • ∑ j : Fin N, v j
  let x : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ v i - μ
  have hx_sum : ∑ i : Fin N, x i = 0 := by
    simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul, mul_inv_cancel₀ hNr, one_smul, sub_self]
  have h_eq_avg : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
      (n : ℝ)⁻¹ • ∑ i ∈ S, v i - μ = (n : ℝ)⁻¹ • ∑ i ∈ S, x i := fun S hS ↦ by
    have hSc : S.card = n := (Finset.mem_powersetCard.mp hS).2
    simp only [x, Finset.sum_sub_distrib, Finset.sum_const, hSc, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub]
    rw [smul_smul, inv_mul_cancel₀ hnr, one_smul]
  have hprob_subset : {S | r ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ S, v i - μ‖} ∩
      ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N))) ⊆
      {S | r ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ S, x i‖} := fun S ⟨hS1, hS2⟩ ↦ by
    rw [Set.mem_ofPred_eq, ← h_eq_avg S (Finset.mem_coe.mp hS2)]
    exact hS1
  have hmeas_eq : (uniformSubsetMeasure (Fin N) n).real
        {S | r ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ S, v i - μ‖} ≤
      (uniformSubsetMeasure (Fin N) n).real {S | r ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ S, x i‖} := by
    have := isProbabilityMeasure_uniformSubsetMeasure (U := Fin N) (by simpa using hnN)
    simp only [Measure.real_def, uniformSubsetMeasure_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [← uniformOn_inter_self ((Finset.univ : Finset (Fin N)).powersetCard n).finite_toSet,
      Set.inter_comm]
    exact measure_mono hprob_subset
  refine hmeas_eq.trans ?_
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hNpos
  let P_unif : Measure (Fin N) := uniformOn Set.univ
  have hP_unif : IsProbabilityMeasure P_unif :=
    isProbabilityMeasure_uniformOn (Set.finite_univ) Set.univ_nonempty
  let Q : Measure (Fin n → Fin N) := Measure.pi (fun _ : Fin n ↦ P_unif)
  have hQ_unif : Q = uniformOn (Set.univ : Set (Fin n → Fin N)) := by
    dsimp only [Q, P_unif]
    rw [← uniformOn_pi, Set.pi_univ]
  let Y : Fin n → (Fin n → Fin N) → EuclideanSpace ℝ (Fin d) := fun t k ↦ x (k t)
  have hY_indep : iIndepFun Y Q := iIndepFun_pi fun _ ↦ (measurable_of_countable x).aemeasurable
  have hY_meas : ∀ t ∈ (Finset.univ : Finset (Fin n)), AEStronglyMeasurable (Y t) Q :=
    fun t _ ↦ ((measurable_of_countable (fun k : Fin n → Fin N ↦ x (k t)))).aestronglyMeasurable
  have hY_mean : ∀ t ∈ (Finset.univ : Finset (Fin n)), ∫ k, Y t k ∂Q = 0 := fun t _ ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P_unif) t
    calc ∫ k, x (k t) ∂Q
        = ∫ u, x u ∂P_unif := by
          rw [← hmp.map_eq,
            integral_map hmp.measurable.aemeasurable
              (measurable_of_countable x).aestronglyMeasurable]
      _ = (N : ℝ)⁻¹ • ∑ u : Fin N, x u := by
          rw [show P_unif = uniformOn (Finset.univ : Finset (Fin N)) by simp [P_unif],
            Finset.integral_uniformOn_finset]
          simp
      _ = 0 := by rw [hx_sum, smul_zero]
  have hY_nsg : ∀ t ∈ (Finset.univ : Finset (Fin n)), HasNormSubgaussian (Y t) σ Q := fun t _ ↦
    HasNormSubgaussian.of_norm_le hσ (hY_meas t (Finset.mem_univ t)) (ae_of_all _ fun k ↦ hbound _)
  have hQ_int : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
      ∫ k, g ((n : ℝ)⁻¹ • ∑ t : Fin n, x (k t)) ∂Q =
        (∑ k : Fin n → Fin N, g ((n : ℝ)⁻¹ • ∑ t : Fin n, x (k t))) / ((N : ℝ) ^ n) := fun g ↦ by
    rw [hQ_unif, show (Set.univ : Set (Fin n → Fin N)) = (Finset.univ : Finset (Fin n → Fin N))
      by simp, Finset.integral_uniformOn_finset]
    simp [smul_eq_mul, inv_mul_eq_div]
  rcases le_or_gt r (18 * σ) with hr_small | hr_large
  · let lam : ℝ := r / (18 * σ ^ 2)
    have hlam0 : 0 ≤ lam := div_nonneg hr (by positivity)
    have hlam1 : lam ≤ 1 / σ := by
      rw [div_le_div_iff₀ (by positivity) hσ]
      nlinarith
    have hPhi : ConvexOn ℝ Set.univ
        (fun u : EuclideanSpace ℝ (Fin d) ↦ normSubgaussianExpPot lam ((n : ℝ) • u)) := by
      refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
      dsimp only
      rw [smul_add, smul_comm (n : ℝ) a u, smul_comm (n : ℝ) b w]
      exact (convexOn_normSubgaussianExpPot lam (H := EuclideanSpace ℝ (Fin d))).2
        (Set.mem_univ ((n : ℝ) • u)) (Set.mem_univ ((n : ℝ) • w)) ha hb hab
    have hord := hoeffding_without_le_with_replacement hn1 hnN x hPhi
    have hmgf := hY_indep.integral_normSubgaussianExpPot_sum_le hY_meas hY_mean hY_nsg hlam0 hlam1
    have h_n_smul : ∀ u : EuclideanSpace ℝ (Fin d), (n : ℝ) • ((n : ℝ)⁻¹ • u) = u := fun u ↦ by
      rw [smul_smul, mul_inv_cancel₀ hnr, one_smul]
    simp_rw [h_n_smul] at hord
    have hQ_eq : (∑ k : Fin n → Fin N, normSubgaussianExpPot lam (∑ t : Fin n, x (k t))) /
        ((N : ℝ) ^ n) =
        ∫ k, normSubgaussianExpPot lam (∑ t : Fin n, Y t k) ∂Q := by
      rw [hQ_unif, show (Set.univ : Set (Fin n → Fin N)) = (Finset.univ : Finset (Fin n → Fin N))
        by simp, Finset.integral_uniformOn_finset]
      simp [smul_eq_mul, inv_mul_eq_div, Y]
    have hpot_le : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          Real.exp ((n : ℝ) * lam * ‖(n : ℝ)⁻¹ • ∑ i ∈ S, x i‖)) / (N.choose n : ℝ) ≤
        Real.exp (1 + 9 * (n : ℝ) * lam ^ 2 * σ ^ 2) := by
      have hdom : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
            Real.exp ((n : ℝ) * lam * ‖(n : ℝ)⁻¹ • ∑ i ∈ S, x i‖) ≤
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
            normSubgaussianExpPot lam (∑ i ∈ S, x i) := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        have hnrm : (n : ℝ) * lam * ‖(n : ℝ)⁻¹ • ∑ i ∈ S, x i‖ = lam * ‖∑ i ∈ S, x i‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          field_simp [hnr]
        rw [hnrm]
        exact exp_mul_norm_le_normSubgaussianExpPot hlam0 _
      have h1 := div_le_div_of_nonneg_right hdom (Nat.cast_nonneg (N.choose n))
      have h2 := h1.trans (hord.trans (hQ_eq ▸ hmgf.2))
      simpa using h2
    have htail := measureReal_uniformSubset_ge_le_of_exp (t := r)
      (mul_nonneg (Nat.cast_nonneg n) hlam0) hpot_le hnN
    refine htail.trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    have hσ_ne : σ ≠ 0 := hσ.ne'
    dsimp only [lam]
    field_simp
    ring
  · let lam : ℝ := 2 * r / σ ^ 2
    have hlam0 : 0 ≤ lam := div_nonneg (by positivity) (by positivity)
    have hPhi : ConvexOn ℝ Set.univ
        (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (lam * ‖(n : ℝ) • u‖)) := by
      refine ⟨convex_univ, fun u _ w _ a b ha hb hab ↦ ?_⟩
      dsimp only
      rw [smul_add, smul_comm (n : ℝ) a u, smul_comm (n : ℝ) b w]
      exact (convexOn_exp_mul_norm hlam0 (H := EuclideanSpace ℝ (Fin d))).2
        (Set.mem_univ ((n : ℝ) • u)) (Set.mem_univ ((n : ℝ) • w)) ha hb hab
    have hord := hoeffding_without_le_with_replacement hn1 hnN x hPhi
    have hmgf := hY_indep.integral_exp_mul_norm_sum_le_general hY_meas hY_nsg hlam0
    have h_n_smul : ∀ u : EuclideanSpace ℝ (Fin d), (n : ℝ) • ((n : ℝ)⁻¹ • u) = u := fun u ↦ by
      rw [smul_smul, mul_inv_cancel₀ hnr, one_smul]
    simp_rw [h_n_smul] at hord
    have hQ_eq : (∑ k : Fin n → Fin N, Real.exp (lam * ‖∑ t : Fin n, x (k t)‖)) /
        ((N : ℝ) ^ n) =
        ∫ k, Real.exp (lam * ‖∑ t : Fin n, Y t k‖) ∂Q := by
      rw [hQ_unif, show (Set.univ : Set (Fin n → Fin N)) = (Finset.univ : Finset (Fin n → Fin N))
        by simp, Finset.integral_uniformOn_finset]
      simp [smul_eq_mul, inv_mul_eq_div, Y]
    have hpot_le : (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
          Real.exp ((n : ℝ) * lam * ‖(n : ℝ)⁻¹ • ∑ i ∈ S, x i‖)) / (N.choose n : ℝ) ≤
        Real.exp ((n : ℝ) * (1 + lam ^ 2 * σ ^ 2 / 4)) := by
      have heq_l : ∀ S, Real.exp ((n : ℝ) * lam * ‖(n : ℝ)⁻¹ • ∑ i ∈ S, x i‖) =
          Real.exp (lam * ‖∑ i ∈ S, x i‖) := fun S ↦ by
        congr 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        field_simp [hnr]
      simp_rw [heq_l]
      have h2 := hord.trans (hQ_eq ▸ hmgf.2)
      simpa using h2
    have htail := measureReal_uniformSubset_ge_le_of_exp (t := r)
      (mul_nonneg (Nat.cast_nonneg n) hlam0) hpot_le hnN
    refine htail.trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have h_eq : -((n : ℝ) * lam) * r + (n : ℝ) * (1 + lam ^ 2 * σ ^ 2 / 4) =
        (n : ℝ) - (n : ℝ) * r ^ 2 / σ ^ 2 := by
      dsimp only [lam]
      field_simp
      ring
    rw [h_eq]
    have hr_sq : 324 * σ ^ 2 < r ^ 2 := by
      have h1 := pow_lt_pow_left₀ hr_large (by positivity) two_ne_zero
      linarith [show (18 * σ) ^ 2 = 324 * σ ^ 2 by ring]
    have hdiv_gt : 324 < r ^ 2 / σ ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hσ)]
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsplit : (n : ℝ) - (n : ℝ) * r ^ 2 / σ ^ 2 =
        (n : ℝ) - (35 / 36 : ℝ) * ((n : ℝ) * r ^ 2 / σ ^ 2) -
          (n : ℝ) * r ^ 2 / (36 * σ ^ 2) := by
      field_simp
      ring
    rw [hsplit]
    nlinarith [mul_lt_mul_of_pos_left hdiv_gt hn_pos,
      show (n : ℝ) * (r ^ 2 / σ ^ 2) = (n : ℝ) * r ^ 2 / σ ^ 2 by ring]

/-- **High-probability without-replacement vector concentration** under
`uniformSubsetMeasure (Fin N) n` for `1 ≤ n ≤ N`, `0 < σ`, `∀ i, ‖v i - μ‖ ≤ σ`, and
`0 < ε ≤ 1`. -/
theorem uniformSubsetMeasure_norm_avg_le {N n d : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) {σ ε : ℝ} (hσ : 0 < σ)
    (hbound : ∀ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ≤ σ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ (uniformSubsetMeasure (Fin N) n).real
      {S | ‖(n : ℝ)⁻¹ • ∑ i ∈ S, v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ≤
        12 * σ * Real.sqrt (Real.log (2 / ε) / (n : ℝ))} := by
  have := isProbabilityMeasure_uniformSubsetMeasure (U := Fin N) (by simpa using hnN)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log (2 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  let r : ℝ := 12 * σ * Real.sqrt (Real.log (2 / ε) / (n : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  let A : Set (Finset (Fin N)) :=
    {S | ‖(n : ℝ)⁻¹ • ∑ i ∈ S, v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ≤ r}
  have hsub : Aᶜ ⊆ {S | r ≤ ‖(n : ℝ)⁻¹ • ∑ i ∈ S, v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖} := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A] at hS ⊢
    exact hS.le
  have htail := (measureReal_mono hsub).trans
    (uniformSubsetMeasure_norm_avg_tail hn1 hnN v hσ hbound hr_nn)
  have hexp_eq : 1 - (n : ℝ) * r ^ 2 / (36 * σ ^ 2) = 1 + 4 * Real.log (ε / 2) := by
    have hlog_inv : -Real.log (2 / ε) = Real.log (ε / 2) := by rw [← Real.log_inv, inv_div]
    have hr_sq : r ^ 2 = 144 * σ ^ 2 * (Real.log (2 / ε) / (n : ℝ)) := by
      dsimp only [r]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    rw [hr_sq, show (n : ℝ) * (144 * σ ^ 2 * (Real.log (2 / ε) / (n : ℝ))) / (36 * σ ^ 2) =
      4 * Real.log (2 / ε) by field_simp; ring, sub_eq_add_neg, ← mul_neg, hlog_inv]
  have hbound_ε : Real.exp (1 + 4 * Real.log (ε / 2)) ≤ ε := by
    rw [Real.exp_add, show (4 : ℝ) * Real.log (ε / 2) = ↑(4 : ℕ) * Real.log (ε / 2) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hexp1 : Real.exp 1 < 16 := Real.exp_one_lt_three.trans (by norm_num)
    have hε4 : ε ^ 4 ≤ ε := by
      have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
      nlinarith
    calc Real.exp 1 * (ε / 2) ^ 4 = (Real.exp 1 / 16) * ε ^ 4 := by ring
      _ ≤ 1 * ε := mul_le_mul (div_le_one_of_le₀ hexp1.le (by norm_num)) hε4 (by positivity)
          zero_le_one
      _ = ε := one_mul ε
  have huniv : (1 : ℝ) ≤ (uniformSubsetMeasure (Fin N) n).real A +
      (uniformSubsetMeasure (Fin N) n).real Aᶜ := by
    calc (1 : ℝ) = (uniformSubsetMeasure (Fin N) n).real Set.univ := probReal_univ.symm
      _ = (uniformSubsetMeasure (Fin N) n).real (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ (uniformSubsetMeasure (Fin N) n).real A + (uniformSubsetMeasure (Fin N) n).real Aᶜ :=
          measureReal_union_le A Aᶜ
  have hAc : (uniformSubsetMeasure (Fin N) n).real Aᶜ ≤ ε := htail.trans (hexp_eq ▸ hbound_ε)
  linarith

/-- **High-probability without-replacement vector concentration from absolute norm bound**:
if `∀ i, ‖v i‖ ≤ B` (`0 ≤ B`), then with probability at least `1 - ε`,
`‖(n : ℝ)⁻¹ • ∑ i ∈ S, v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ≤ 24 * B * √(log (2 / ε) / n)`. -/
theorem uniformSubsetMeasure_norm_avg_le_of_norm_le {N n d : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) {B ε : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i : Fin N, ‖v i‖ ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ (uniformSubsetMeasure (Fin N) n).real
      {S | ‖(n : ℝ)⁻¹ • ∑ i ∈ S, v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ≤
        24 * B * Real.sqrt (Real.log (2 / ε) / (n : ℝ))} := by
  have := isProbabilityMeasure_uniformSubsetMeasure (U := Fin N) (by simpa using hnN)
  have hNpos : 0 < N := lt_of_lt_of_le hn1 hnN
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hv0 : ∀ i : Fin N, v i = 0 := fun i ↦ norm_le_zero_iff.mp (hbound i)
    simp only [hv0, Finset.sum_const_zero, smul_zero, sub_self, norm_zero, mul_zero, zero_mul]
    have huniv : {S : Finset (Fin N) | (0 : ℝ) ≤ 0} = Set.univ := by ext S; simp
    rw [huniv, probReal_univ]
    linarith
  · have hμ : ‖(N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ≤ B := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      calc (N : ℝ)⁻¹ * ‖∑ j : Fin N, v j‖
          ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, ‖v j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hbound j) (by positivity)
        _ = B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [(Nat.cast_pos.mpr hNpos).ne']
    have hdev : ∀ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ j : Fin N, v j‖ ≤ 2 * B := fun i ↦
      (norm_sub_le _ _).trans (by linarith [hbound i, hμ])
    have hconc := uniformSubsetMeasure_norm_avg_le hn1 hnN v (by linarith : 0 < 2 * B) hdev hε0 hε1
    rw [show 12 * (2 * B) * Real.sqrt (Real.log (2 / ε) / (n : ℝ)) =
      24 * B * Real.sqrt (Real.log (2 / ε) / (n : ℝ)) by ring] at hconc
    exact hconc

end SubsetSampleVectorConcentration

end Papers.arxiv_2103_02506
