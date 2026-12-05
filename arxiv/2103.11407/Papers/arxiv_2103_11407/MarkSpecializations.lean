module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2103_11407.JumpPosteriors
public import Papers.arxiv_2103_11407.SubclusterDefs
public import TauCeti.Probability.Distributions.Beta.Basic

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson and Bernoulli HIBP Mark Specializations, Conjugate Laws, and Collapsed-Count Erratum

## Main declarations

Poisson and Bernoulli specializations of post-thinning Lévy measures, inclusion rates,
zero-truncated mark laws, unnormalized mark likelihoods, posterior group-jump kernels,
Gamma--Negative-Binomial and Beta--Bernoulli predictive laws, and the Gamma--Poisson
collapsed-count counterexample, proved under standard Lean axioms.

## Source correspondence

Section 3.6 (``, ``, ``,
``, ``, ``,
``, `arXiv:2103.11407v1`, L826--L902), Section 3.6.1
(``, Corollary 3.7 `\Delta(\mathbf{a})`, Gamma--NB predictive laws,
L909--L937), and Section 3.7 (``, ``,
``, ``, ``, L938--L988).

## Formalization notes

Propositions ``, ``, and ``
condition on subcluster counts `N_{j,k} = n_{j,k}` rather than collapsed atom counts
`Z_j(\{\tilde{Y}_k\}) = \sum_{l=1}^{N_{j,k}} \tilde{X}_{j,k,l}` when marks exceed `1`; see
`collapsed_atom_count_two_branches_pos` and `collapsed_atom_count_two_posterior_not_single_gamma`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2103_11407

private lemma pos_rpow_finset_sum {ι : Type*} {c : ℝ} (hc : 0 < c) (s : Finset ι) (f : ι → ℝ) :
    c ^ (∑ x ∈ s, f x) = ∏ x ∈ s, c ^ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih => rw [Finset.sum_insert hat, Real.rpow_add hc, Finset.prod_insert hat, ih]

private lemma ofReal_setIntegral {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hint : IntegrableOn f s) (hnn : ∀ x ∈ s, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in s, f x) = ∫⁻ x in s, ENNReal.ofReal (f x) :=
  ofReal_integral_eq_lintegral_ofReal hint <| (ae_restrict_mem hs).mono fun _ hx ↦ hnn _ hx

private lemma measurable_pow_mul_expNeg (κ : ℝ≥0) (m : ℕ) :
    Measurable fun s : ℝ≥0 ↦
      (s : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞) :=
  (measurable_coe_nnreal_ennreal.pow_const m).mul (measurable_coe_nnreal_ennreal.comp
    (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_coe_nnreal_ennreal)))

private lemma measurable_prod_bernoulli (M : ℕ) (a : Fin M → ℝ≥0) :
    Measurable fun s : ℝ≥0 ↦ ∏ i : Fin M, bernoulliMarkKernel s {a i} :=
  Finset.measurable_prod _ fun _ _ ↦
    (Measure.measurable_coe (measurableSet_singleton _)).comp bernoulliMarkKernel.measurable

private lemma active_mem_of_sum_pos {M : ℕ} {a : Fin M → ℕ} (ha : 0 < ∑ i, a i) :
    (fun i ↦ (a i : ℝ≥0)) ∈ activeMarkEvent M :=
  let ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp ha
  mem_activeMarkEvent_iff.mpr ⟨i, Nat.cast_ne_zero.mpr hi.ne'⟩

private lemma toNNReal_le_one_of_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : p.toNNReal ≤ 1 :=
  NNReal.coe_le_coe.mp (by rw [NNReal.coe_one, Real.coe_toNNReal p hp.1.le]; exact hp.2.le)

private lemma integrableOn_of_pos_integral {f : ℝ → ℝ} {s : Set ℝ}
    (hpos : 0 < ∫ x in s, f x) : IntegrableOn f s := by
  by_contra h; rw [integral_undef h] at hpos; exact lt_irrefl 0 hpos

private lemma lintegral_pushRealToNNReal_of_vanish {S : Set ℝ} (hS : MeasurableSet S)
    {ρ : ℝ → ℝ} (hρ_m : Measurable ρ) (hρ_out : ∀ x ∉ S, ρ x = 0) (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x)
    {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ}
    (hg : ∀ x ∈ S, F x.toNNReal = ENNReal.ofReal (g x)) :
    ∫⁻ s, F s ∂((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) =
      ∫⁻ x in S, ENNReal.ofReal (g x * ρ x) := by
  rw [lintegral_map hF measurable_real_toNNReal,
    lintegral_withDensity_eq_lintegral_mul (g := fun a ↦ F a.toNNReal) _ hρ_m.ennreal_ofReal
      (hF.comp measurable_real_toNNReal),
    ← lintegral_add_compl _ hS, setLIntegral_eq_zero hS.compl
      (fun x hx ↦ by simp [hρ_out x hx]), add_zero]
  exact setLIntegral_congr_fun hS fun x hx ↦ by
    simp [hg x hx, ← ENNReal.ofReal_mul (hρ_nn x hx), mul_comm]

private lemma lintegral_pushRealToNNReal_eq_ofReal_integral {S : Set ℝ} (hS : MeasurableSet S)
    {ρ g : ℝ → ℝ} (hρ_m : Measurable ρ) (hρ_out : ∀ x ∉ S, ρ x = 0)
    (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x) {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F)
    (hg : ∀ x ∈ S, F x.toNNReal = ENNReal.ofReal (g x))
    (hint : IntegrableOn (fun x ↦ g x * ρ x) S) (hgnn : ∀ x ∈ S, 0 ≤ g x) :
    ∫⁻ s, F s ∂((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) =
      ENNReal.ofReal (∫ x in S, g x * ρ x) := by
  rw [lintegral_pushRealToNNReal_of_vanish hS hρ_m hρ_out hρ_nn hF hg,
    ← ofReal_setIntegral hS hint fun x hx ↦ mul_nonneg (hgnn x hx) (hρ_nn x hx)]

private lemma smul_withDensity_pushRealToNNReal_eq {S : Set ℝ} (hS : MeasurableSet S)
    {ρ g : ℝ → ℝ} {Z : ℝ} {F : ℝ≥0 → ℝ≥0∞} {F_out : ℝ → ℝ≥0∞}
    (hρ_m : Measurable ρ) (hρ_out : ∀ x ∉ S, ρ x = 0) (hρ_nn : ∀ x ∈ S, 0 ≤ ρ x)
    (hF : Measurable F) (hg : ∀ x ∈ S, F x.toNNReal = ENNReal.ofReal (g x)) (hZ : 0 < Z)
    (hf : ∀ x ∈ S, ENNReal.ofReal (Z⁻¹ * (g x * ρ x)) = F_out x) :
    (ENNReal.ofReal Z)⁻¹ •
        (((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal).withDensity F) =
      ((volume.restrict S).withDensity F_out).map Real.toNNReal := by
  ext B hB; have hmB := measurable_real_toNNReal hB
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hB, ← lintegral_indicator hB,
    lintegral_pushRealToNNReal_of_vanish hS hρ_m hρ_out hρ_nn (hF.indicator hB)
      (g := fun x ↦ B.indicator (fun _ ↦ g x) x.toNNReal) fun x hx ↦ by
        by_cases h : x.toNNReal ∈ B <;> simp [h, hg x hx],
    Measure.map_apply measurable_real_toNNReal hB, withDensity_apply _ hmB,
    Measure.restrict_restrict hmB, ← ENNReal.ofReal_inv_of_pos hZ,
    ← lintegral_const_mul' (ENNReal.ofReal Z⁻¹) _ ENNReal.ofReal_ne_top]
  have hL : ∫⁻ x in S, ENNReal.ofReal Z⁻¹ *
        ENNReal.ofReal (B.indicator (fun _ ↦ g x) x.toNNReal * ρ x) =
      ∫⁻ x in Real.toNNReal ⁻¹' B ∩ S, ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (g x * ρ x) := by
    rw [← lintegral_indicator hS, ← lintegral_indicator (hmB.inter hS)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxS : x ∈ S <;> by_cases hxB : x.toNNReal ∈ B <;>
      simp [hxS, hxB, indicator_of_mem, indicator_of_notMem]
  rw [hL]; refine setLIntegral_congr_fun (hmB.inter hS) fun x ⟨_, hx⟩ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), hf x hx]

private lemma real_pow_mul_expNeg_coe {κ : ℝ≥0} {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (x.toNNReal : ℝ≥0∞) ^ m *
        (ENNReal.expNeg ((κ : ℝ≥0∞) * (x.toNNReal : ℝ≥0∞)) : ℝ≥0∞) =
      ENNReal.ofReal (x ^ m * Real.exp (-x * (κ : ℝ))) := by
  rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal x hx, ← ENNReal.ofReal_pow hx,
    ← ENNReal.ofReal_mul (pow_nonneg hx m), mul_comm (κ : ℝ) x,
    Real.coe_toNNReal _ (Real.exp_nonneg _), neg_mul]

/-! ## Section 1: Poisson Mark and Jump Kernel Specializations -/

/-- Singleton mass of `poissonMarkKernel r s` at `(n : ℝ≥0)`. -/
theorem poissonMarkKernel_singleton_natCast (r s : ℝ≥0) (n : ℕ) :
    poissonMarkKernel r s {(n : ℝ≥0)} = poissonMeasure (r * s) {n} := by
  rw [poissonMarkKernel_apply, Measure.map_apply .of_discrete (measurableSet_singleton _),
    show (Nat.cast : ℕ → ℝ≥0) ⁻¹' {(n : ℝ≥0)} = {n} from Set.ext fun _ ↦ by simp]

private lemma poissonMarkKernel_zero_pow (r s : ℝ≥0) (M : ℕ) :
    (poissonMarkKernel r s {0}) ^ M =
      (ENNReal.expNeg ((((M : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [poissonMarkKernel_singleton_zero, ← ENNReal.coe_pow, ← ENNReal.expNeg_mul_natCast]
  congr 2; push_cast; ring

/-- Post-thinning Lévy measure under `poissonMarkKernel r` is `tiltedLevyMeasure ν (M * r)`. -/
theorem postThinnedLevyMeasure_poissonMarkKernel (ν : Measure ℝ≥0) (r : ℝ≥0) (M : ℕ) :
    postThinnedLevyMeasure ν (poissonMarkKernel r) M = tiltedLevyMeasure ν ((M : ℝ≥0) * r) :=
  (postThinnedLevyMeasure_def _ _ _).trans <| (tiltedLevyMeasure_def _ _).symm ▸
    congr_arg _ (funext fun s ↦ poissonMarkKernel_zero_pow r s M)

/-- Total active-feature rate under `poissonMarkKernel r` equals `mtpTotalRate ν (M * r)`. -/
theorem ibpRate_poissonMarkKernel (ν : Measure ℝ≥0) (r : ℝ≥0) (M : ℕ) :
    ibpRate ν (poissonMarkKernel r) M = mtpTotalRate ν ((M : ℝ≥0) * r) :=
  (ibpRate_def _ _ _).trans <| (mtpTotalRate_def _ _).symm ▸
    lintegral_congr fun s ↦ by rw [poissonMarkKernel_zero_pow]

/-- Incremental active-feature rate under `poissonMarkKernel r` equals
`mtpTotalRate (tiltedLevyMeasure ν (M * r)) r`. -/
theorem ibpRateStep_poissonMarkKernel (ν : Measure ℝ≥0) (r : ℝ≥0) (M : ℕ) :
    ibpRateStep ν (poissonMarkKernel r) M =
      mtpTotalRate (tiltedLevyMeasure ν ((M : ℝ≥0) * r)) r := by
  rw [← ibpRate_postThinnedLevyMeasure_one, postThinnedLevyMeasure_poissonMarkKernel,
    ibpRate_poissonMarkKernel, Nat.cast_one, one_mul]

private lemma prod_poissonMarkKernel_singleton_natCast (r s : ℝ≥0) {M : ℕ} (a : Fin M → ℕ) :
    (∏ i : Fin M, poissonMarkKernel r s {(a i : ℝ≥0)}) =
      (∏ i : Fin M, ENNReal.ofReal ((r : ℝ) ^ a i / (a i).factorial)) *
        ((s : ℝ≥0∞) ^ (∑ i, a i) *
          (ENNReal.expNeg ((((M : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) := by
  simp_rw [poissonMarkKernel_singleton_natCast, poissonMeasure_singleton]
  rw [show (s : ℝ≥0∞) ^ (∑ i, a i) = ENNReal.ofReal ((s : ℝ) ^ (∑ i, a i)) by
      rw [ENNReal.ofReal_pow s.coe_nonneg, ENNReal.ofReal_coe_nnreal],
    ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_mul (pow_nonneg s.coe_nonneg _),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
  congr 1; simp_rw [show ∀ i : Fin M, Real.exp (-((r * s : ℝ≥0) : ℝ)) *
      ((r * s : ℝ≥0) : ℝ) ^ a i / (a i).factorial = ((r : ℝ) ^ a i / (a i).factorial) *
        ((s : ℝ) ^ a i * Real.exp (-((r : ℝ) * (s : ℝ)))) from
      fun i ↦ by rw [NNReal.coe_mul, mul_pow]; ring,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul]; push_cast; congr 2; ring_nf

/-- Factorization of `markSingletonIntegral ν (poissonMarkKernel r)` at `fun i ↦ (a i : ℝ≥0)`. -/
theorem markSingletonIntegral_poissonMarkKernel (ν : Measure ℝ≥0) (r : ℝ≥0) {M : ℕ}
    (a : Fin M → ℕ) :
    markSingletonIntegral ν (poissonMarkKernel r) (fun i ↦ (a i : ℝ≥0)) =
      (∏ i : Fin M, ENNReal.ofReal ((r : ℝ) ^ a i / (a i).factorial)) *
        baseJumpMoment ν ((M : ℝ≥0) * r) (∑ i, a i) := by
  rw [markSingletonIntegral_def, baseJumpMoment_def]
  simp_rw [prod_poissonMarkKernel_singleton_natCast]
  exact lintegral_const_mul _ (measurable_pow_mul_expNeg ((M : ℝ≥0) * r) (∑ i, a i))

/-- Joint zero-truncated mark law under `poissonMarkKernel r`. -/
theorem jointTruncMarkMeasure_poissonMarkKernel (ν : Measure ℝ≥0) (r : ℝ≥0) (M : ℕ) :
    jointTruncMarkMeasure ν (poissonMarkKernel r) M =
      (mtpMeasureNNReal ν (fun _ : Fin M ↦ r)).map (fun k i ↦ (k i : ℝ≥0)) := by
  ext A hA
  rw [jointTruncMarkMeasure_def, ibpRate_poissonMarkKernel, smul_apply, smul_eq_mul,
    activeMarkMeasure_def, Measure.restrict_apply hA,
    Measure.bind_apply (hA.inter (measurableSet_activeMarkEvent M))
      (piMarkKernel (poissonMarkKernel r) M).measurable.aemeasurable,
    Measure.map_apply .of_discrete hA, mtpMeasureNNReal_def,
    show (∑ _ : Fin M, r) = (M : ℝ≥0) * r by simp [nsmul_eq_mul], smul_apply, smul_eq_mul,
    Measure.restrict_apply .of_discrete]
  have hm_po : Measurable fun lam : ℝ≥0 ↦ Measure.pi fun _ : Fin M ↦ poissonMeasure (r * lam) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun _ ↦ measurable_const.mul measurable_id)
  rw [Measure.bind_apply (MeasurableSet.of_discrete.inter .of_discrete) hm_po.aemeasurable]
  congr 1; refine lintegral_congr fun s ↦ ?_
  have hmap : (Measure.pi fun _ : Fin M ↦ poissonMeasure (r * s)).map
      (fun k i ↦ (k i : ℝ≥0)) = piMarkKernel (poissonMarkKernel r) M s := by
    rw [piMarkKernel_apply]; simp_rw [poissonMarkKernel_apply]
    exact Measure.pi_map_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  rw [← hmap, Measure.map_apply .of_discrete (hA.inter (measurableSet_activeMarkEvent M))]
  congr 1; ext k; simp [mem_activeMarkEvent_iff, Finset.sum_eq_zero_iff, pos_iff_ne_zero]

private lemma mtpTotalRate_pushRealToNNReal {ρ : ℝ → ℝ} (hρ_m : Measurable ρ)
    (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x) (κ : ℝ≥0)
    (hint : IntegrableOn (fun x ↦ (1 - Real.exp (-x * (κ : ℝ))) * ρ x) (Ioi 0)) :
    mtpTotalRate ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) κ =
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * (κ : ℝ))) * ρ x) := by
  rw [mtpTotalRate_def]
  refine lintegral_pushRealToNNReal_eq_ofReal_integral measurableSet_Ioi hρ_m
    (fun x hx ↦ hρ_zero x (not_lt.mp hx)) hρ_nn (measurable_const.sub
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (measurable_const.mul measurable_coe_nnreal_ennreal)))) (fun x hx ↦ by
      rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _), NNReal.coe_mul,
        Real.coe_toNNReal x hx.le, mul_comm (κ : ℝ) x, neg_mul]) hint
    fun x hx ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) κ.coe_nonneg))

/-- Singleton mass of `jointTruncMarkMeasure` in the Poisson case for a real Lévy density `ρ`. -/
theorem jointTruncMarkMeasure_poissonMarkKernel_singleton {M : ℕ} [NeZero M] {ρ : ℝ → ℝ}
    (hρ_m : Measurable ρ) (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x)
    (r : ℝ≥0) {a : Fin M → ℕ} (ha : 0 < ∑ i, a i)
    (hint_mom : IntegrableOn
      (fun x ↦ x ^ (∑ i, a i) * Real.exp (-x * ((M : ℝ) * (r : ℝ))) * ρ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ((M : ℝ) * (r : ℝ)))) * ρ x) :
    jointTruncMarkMeasure
        ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal)
        (poissonMarkKernel r) M {fun i ↦ (a i : ℝ≥0)} =
      ENNReal.ofReal
        ((((∑ i, a i).factorial : ℝ) / ∏ i : Fin M, ((a i).factorial : ℝ)) *
          (1 / (M : ℝ)) ^ (∑ i, a i) *
          mtpUnivariatePMF ρ ((M : ℝ) * (r : ℝ)) (∑ i, a i)) := by
  have hMr : (((M : ℝ≥0) * r : ℝ≥0) : ℝ) = (M : ℝ) * (r : ℝ) := by push_cast; rfl
  rw [jointTruncMarkMeasure_singleton_of_mem _ _ (active_mem_of_sum_pos ha),
    ibpRate_poissonMarkKernel, mtpTotalRate_pushRealToNNReal hρ_m hρ_zero hρ_nn ((M : ℝ≥0) * r)
      (hMr ▸ integrableOn_of_pos_integral hpos), hMr,
    markSingletonIntegral_poissonMarkKernel, baseJumpMoment_def,
    lintegral_pushRealToNNReal_eq_ofReal_integral measurableSet_Ioi hρ_m
      (fun x hx ↦ hρ_zero x (not_lt.mp hx)) hρ_nn
      (measurable_pow_mul_expNeg ((M : ℝ≥0) * r) (∑ i, a i))
      (fun _ hx ↦ real_pow_mul_expNeg_coe hx.le) (by rwa [hMr])
      (fun x hx ↦ mul_nonneg (pow_nonneg hx.le _) (Real.exp_nonneg _)),
    ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    mtpUnivariatePMF_of_ne_zero ρ ((M : ℝ) * (r : ℝ)) ha.ne']
  congr 1; simp_rw [hMr]
  set D := ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ((M : ℝ) * (r : ℝ)))) * ρ x
  set N := ∫ x in Ioi (0 : ℝ), x ^ (∑ i, a i) * Real.exp (-x * ((M : ℝ) * (r : ℝ))) * ρ x
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M); have hD : D ≠ 0 := hpos.ne'
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, mul_pow, one_div, inv_pow]
  field_simp [hM, hD]

/-- Univariate predictive zero-truncated mark law under `poissonMarkKernel r`. -/
theorem univariateTruncMarkMeasure_poissonMarkKernel (ν : Measure ℝ≥0) (r : ℝ≥0) (M : ℕ) :
    univariateTruncMarkMeasure ν (poissonMarkKernel r) M =
      (mtpMeasureNNReal (tiltedLevyMeasure ν ((M : ℝ≥0) * r))
        (fun _ : Fin 1 ↦ r)).map (fun k ↦ (k 0 : ℝ≥0)) := by
  rw [univariateTruncMarkMeasure_def, postThinnedLevyMeasure_poissonMarkKernel,
    jointTruncMarkMeasure_poissonMarkKernel,
    Measure.map_map (measurable_pi_apply 0) .of_discrete]; rfl

/-- Real-density evaluation of `univariateTruncMarkMeasure` under `poissonMarkKernel r`. -/
theorem univariateTruncMarkMeasure_poissonMarkKernel_pushRealToNNReal {ρ : ℝ → ℝ}
    (hρ_m : Measurable ρ) (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x)
    {r : ℝ≥0} (hr : 0 < r) (M : ℕ)
    (hpos : 0 < ∫ s in Ioi (0 : ℝ),
      (1 - Real.exp (-s * (r : ℝ))) * (Real.exp (-s * ((M : ℝ) * (r : ℝ))) * ρ s)) :
    univariateTruncMarkMeasure
        ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal)
        (poissonMarkKernel r) M =
      (mtpUnivariateMeasure (fun s ↦ Real.exp (-s * ((M : ℝ) * (r : ℝ))) * ρ s) (r : ℝ)).map
        (Nat.cast : ℕ → ℝ≥0) := by
  let τ : ℝ → ℝ := fun s ↦ Real.exp (-s * ((M : ℝ) * (r : ℝ))) * ρ s
  have hτ_m : Measurable τ := (by fun_prop : Measurable fun s ↦ Real.exp (-s * _)).mul hρ_m
  have hτ_zero : ∀ x ≤ 0, τ x = 0 := fun x hx ↦ by simp [τ, hρ_zero x hx]
  have hτ_nn : ∀ x > 0, 0 ≤ τ x := fun x hx ↦ mul_nonneg (Real.exp_nonneg _) (hρ_nn x hx)
  rw [univariateTruncMarkMeasure_poissonMarkKernel,
    tiltedLevyMeasure_pushRealToNNReal hρ_m hρ_zero hρ_nn ((M : ℝ≥0) * r)]
  simp_rw [NNReal.coe_mul, NNReal.coe_natCast, show (fun x : ℝ ↦
    Real.exp (-x * ((M : ℝ) * (r : ℝ))) * ρ x) = τ from rfl]
  change ((mtpMeasureNNReal _ (fun _ : Fin 1 ↦ r)).map
      ((Nat.cast : ℕ → ℝ≥0) ∘ fun k : Fin 1 → ℕ ↦ k 0)) = _
  rw [← Measure.map_map (g := (Nat.cast : ℕ → ℝ≥0)) .of_discrete (measurable_pi_apply 0)]
  congr 1; apply Measure.ext_of_singleton; intro n
  rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton n),
    show (fun k : Fin 1 → ℕ ↦ k 0) ⁻¹' {n} = {fun _ : Fin 1 ↦ n} from
      Set.ext fun k ↦ by simp [funext_iff, Fin.forall_fin_one]]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change mtpMeasureNNReal _ _ {0} = _; simp
  · have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    rw [mtpMeasureNNReal_singleton_of_pos _ _ (by simp [hn] : 0 < ∑ _ : Fin 1, n),
      show (∑ _ : Fin 1, r) = r by simp,
      mtpTotalRate_pushRealToNNReal hτ_m hτ_zero hτ_nn r (integrableOn_of_pos_integral hpos),
      ← ENNReal.ofReal_inv_of_pos hpos]
    simp_rw [Fin.prod_univ_one]
    have hlhs : ∫⁻ lam : ℝ≥0, poissonMeasure (r * lam) {n}
          ∂((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((r : ℝ) ^ n / (n.factorial : ℝ) *
            (x ^ n * Real.exp (-x * (r : ℝ))) * τ x) :=
      lintegral_pushRealToNNReal_of_vanish measurableSet_Ioi hτ_m
        (fun x hx ↦ hτ_zero x (not_lt.mp hx)) hτ_nn (((Measure.measurable_coe
          (measurableSet_singleton n)).comp TauCeti.Probability.measurable_poissonMeasure).comp
          (measurable_const.mul measurable_id)) fun x hx ↦ by
          change poissonMeasure (r * x.toNNReal) {n} = _
          rw [poissonMeasure_singleton, NNReal.coe_mul, Real.coe_toNNReal x hx.le, mul_pow]
          congr 1; ring_nf
    have hdens : Measurable fun x : ℝ ↦ ENNReal.ofReal (mtpMixingDensity τ (r : ℝ) x) := by
      simp_rw [mtpMixingDensity_def]
      exact (Measurable.ite measurableSet_Ioi (((by fun_prop : Measurable fun x : ℝ ↦
        1 - Real.exp (-x * (r : ℝ))).mul hτ_m).div_const _) measurable_const).ennreal_ofReal
    rw [hlhs, ← lintegral_const_mul _ (by fun_prop), mtpUnivariateMeasure_def]
    erw [Measure.bind_apply (measurableSet_singleton n)
      (measurable_zeroTruncPoissonMeasure.comp (measurable_id.mul_const (r : ℝ))).aemeasurable]
    change _ = ∫⁻ a : ℝ, zeroTruncPoissonMeasure (a * (r : ℝ)) {n} ∂mtpMixingMeasure τ (r : ℝ)
    simp_rw [zeroTruncPoissonMeasure_singleton, mtpMixingMeasure_def]
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens
        (by refine ENNReal.measurable_ofReal.comp ?_
            simp_rw [zeroTruncPoissonPMF_of_ne_zero _ hn.ne']; fun_prop),
      show (∫⁻ a : ℝ, ((fun x ↦ ENNReal.ofReal (mtpMixingDensity τ (r : ℝ) x)) *
          fun a ↦ ENNReal.ofReal (zeroTruncPoissonPMF (a * (r : ℝ)) n)) a) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (mtpMixingDensity τ (r : ℝ) x) *
          ENNReal.ofReal (zeroTruncPoissonPMF (x * (r : ℝ)) n) from by
        rw [← lintegral_add_compl _ measurableSet_Ioi,
          setLIntegral_eq_zero measurableSet_Ioi.compl
            (fun x hx ↦ by simp [mtpMixingDensity_of_nonpos _ _ (not_lt.mp hx)]), add_zero]; rfl]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have h1 : 0 < 1 - Real.exp (-x * (r : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.out, hrR]))
    have hneg : -(x * (r : ℝ)) = -x * (r : ℝ) := by ring
    have h1' : 1 - Real.exp (-(x * (r : ℝ))) ≠ 0 := hneg ▸ h1.ne'
    rw [mtpMixingDensity_of_pos τ (r : ℝ) hx, zeroTruncPoissonPMF_of_ne_zero _ hn.ne',
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg h1.le (hτ_nn x hx)) hpos.le)]
    congr 1; set ψ := ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-s * (r : ℝ))) * τ s
    have hψ : ψ ≠ 0 := hpos.ne'; rw [mul_pow, ← hneg]; field_simp [h1', hψ]

/-- Posterior group-jump distribution under `poissonMarkKernel r` equals
`baseJumpPosteriorMeasure ν (M * r) (∑ i, a i)`. -/
theorem groupJumpPosteriorKernel_poissonMarkKernel (ν : Measure ℝ≥0) [SigmaFinite ν]
    {r : ℝ≥0} (hr : 0 < r) {M : ℕ} (htop : ibpRate ν (poissonMarkKernel r) M < ∞)
    {a : Fin M → ℕ} (ha : 0 < ∑ i, a i)
    (hmom : 0 < baseJumpMoment ν ((M : ℝ≥0) * r) (∑ i, a i)) :
    groupJumpPosteriorKernel ν (poissonMarkKernel r) M (fun i ↦ (a i : ℝ≥0)) =
      baseJumpPosteriorMeasure ν ((M : ℝ≥0) * r) (∑ i, a i) := by
  set C : ℝ≥0∞ := ∏ i : Fin M, ENNReal.ofReal ((r : ℝ) ^ a i / (a i).factorial)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hC_eq : C = ENNReal.ofReal (∏ i : Fin M, (r : ℝ) ^ a i / (a i).factorial) :=
    (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity).symm
  have hC0 : C ≠ 0 :=
    hC_eq ▸ ENNReal.ofReal_ne_zero_iff.mpr (Finset.prod_pos fun _ _ ↦ by positivity)
  have hCtop : C ≠ ∞ := hC_eq ▸ ENNReal.ofReal_ne_top
  have hsing := markSingletonIntegral_poissonMarkKernel ν r a
  rw [groupJumpPosteriorKernel_apply_of_singleton_ne_zero ν (poissonMarkKernel r) htop
    (active_mem_of_sum_pos ha) (hsing ▸ mul_ne_zero hC0 hmom.ne'), hsing,
    baseJumpPosteriorMeasure_def]
  ext B hB; rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, withDensity_apply _ hB,
    withDensity_apply _ hB]; simp_rw [prod_poissonMarkKernel_singleton_natCast]
  rw [lintegral_const_mul C (measurable_pow_mul_expNeg ((M : ℝ≥0) * r) (∑ i, a i)),
    ENNReal.mul_inv (Or.inl hC0) (Or.inl hCtop), mul_comm C⁻¹, mul_assoc, ← mul_assoc C⁻¹ C,
    ENNReal.inv_mul_cancel hC0 hCtop, one_mul]

/-! ## Section 2: Generalized Gamma--Poisson Specializations and Gamma--NB Laws -/

private lemma ofReal_prod_nested_eq {J r_cl : ℕ} {n : Fin J → Fin r_cl → ℕ}
    {f : ∀ j : Fin J, ∀ k : Fin r_cl, Fin (n j k) → ℝ} (hf : ∀ j k l, 0 ≤ f j k l) :
    (∏ j : Fin J, ∏ k : Fin r_cl, ∏ l : Fin (n j k), ENNReal.ofReal (f j k l)) =
      ENNReal.ofReal (∏ j : Fin J, ∏ k : Fin r_cl, ∏ l : Fin (n j k), f j k l) := by
  have hk j k : (∏ l, ENNReal.ofReal (f j k l)) = ENNReal.ofReal (∏ l, f j k l) :=
    (ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hf j k l).symm
  have hj j : (∏ k, ∏ l, ENNReal.ofReal (f j k l)) = ENNReal.ofReal (∏ k, ∏ l, f j k l) := by
    simp_rw [hk]; exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦
      Finset.prod_nonneg fun l _ ↦ hf j k l).symm
  simp_rw [hj]; exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦
    Finset.prod_nonneg fun k _ ↦ Finset.prod_nonneg fun l _ ↦ hf j k l).symm

/-- Closed-form `m`-th exponentially tilted moment of `ggLevyMeasureNNReal α ζ θ`. -/
theorem baseJumpMoment_ggLevyMeasureNNReal {α ζ θ : ℝ} (hα : α < 1) (hθ : 0 ≤ θ)
    (κ : ℝ≥0) {m : ℕ} (hm : 1 ≤ m) (hκζ : 0 < (κ : ℝ) + ζ) :
    baseJumpMoment (ggLevyMeasureNNReal α ζ θ) κ m =
      ENNReal.ofReal
        (θ / Real.Gamma (1 - α) * ((κ : ℝ) + ζ) ^ (α - (m : ℝ)) * Real.Gamma ((m : ℝ) - α)) := by
  rw [baseJumpMoment_def, ggLevyMeasureNNReal_def,
    lintegral_pushRealToNNReal_of_vanish measurableSet_Ioi (measurable_ggLevyDensity α ζ θ)
      (fun x hx ↦ ggLevyDensity_of_nonpos α ζ θ (not_lt.mp hx))
      (fun x _ ↦ ggLevyDensity_nonneg hα hθ x) (measurable_pow_mul_expNeg κ m)
      (fun _ hx ↦ real_pow_mul_expNeg_coe hx.le),
    ← ofReal_setIntegral measurableSet_Ioi (integrableOn_pow_exp_mul_ggLevyDensity hα hm hκζ)
      fun x hx ↦ mul_nonneg (mul_nonneg (pow_nonneg hx.le m) (Real.exp_nonneg _))
        (ggLevyDensity_nonneg hα hθ x),
    integral_pow_exp_mul_ggLevyDensity hα hm hκζ]

/-- Closed-form mark singleton integral for `ggLevyMeasureNNReal α ζ θ` under
`poissonMarkKernel r`. -/
theorem markSingletonIntegral_ggLevyMeasureNNReal_poissonMarkKernel {α ζ θ : ℝ}
    (hα : α < 1) (hθ : 0 ≤ θ) (r : ℝ≥0) {M : ℕ}
    (hκζ : 0 < (M : ℝ) * (r : ℝ) + ζ) {a : Fin M → ℕ} (ha : 1 ≤ ∑ i, a i) :
    markSingletonIntegral (ggLevyMeasureNNReal α ζ θ) (poissonMarkKernel r)
        (fun i ↦ (a i : ℝ≥0)) =
      ENNReal.ofReal
        (θ * (r : ℝ) ^ (∑ i, a i) /
          (((M : ℝ) * (r : ℝ) + ζ) ^ (((∑ i, a i : ℕ) : ℝ) - α)) *
          (Real.Gamma (((∑ i, a i : ℕ) : ℝ) - α) /
            (Real.Gamma (1 - α) * ∏ i : Fin M, ((a i).factorial : ℝ)))) := by
  have hMr : (((M : ℝ≥0) * r : ℝ≥0) : ℝ) = (M : ℝ) * (r : ℝ) := by push_cast; rfl
  rw [markSingletonIntegral_poissonMarkKernel,
    baseJumpMoment_ggLevyMeasureNNReal hα hθ ((M : ℝ≥0) * r) ha (by rwa [hMr]),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
  congr 1; rw [hMr, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    show ((M : ℝ) * (r : ℝ) + ζ) ^ (α - ((∑ i, a i : ℕ) : ℝ)) =
      (((M : ℝ) * (r : ℝ) + ζ) ^ (((∑ i, a i : ℕ) : ℝ) - α))⁻¹ from by
      rw [← Real.rpow_neg hκζ.le]; congr 1; ring]
  ring

/-- Closed-form multi-group unnormalized mark likelihood for generalized Gamma group Lévy
measures and Poisson mark kernels. -/
theorem unnormalizedMarkLikelihood_ggLevyMeasureNNReal_poissonMarkKernel {J r_cl : ℕ}
    {α ζ θ : Fin J → ℝ} (hα : ∀ j, α j < 1) (hθ : ∀ j, 0 ≤ θ j)
    (r : Fin J → ℝ≥0) (M : Fin J → ℕ)
    (hrate : ∀ j, 0 < (r j : ℝ) * (M j : ℝ) + ζ j)
    (n : Fin J → Fin r_cl → ℕ)
    {a : ∀ j : Fin J, ∀ k : Fin r_cl, Fin (n j k) → Fin (M j) → ℕ}
    (ha : ∀ j k l, 1 ≤ ∑ i, a j k l i) :
    unnormalizedMarkLikelihood (fun j ↦ ggLevyMeasureNNReal (α j) (ζ j) (θ j))
        (fun j ↦ poissonMarkKernel (r j)) M n (fun j k l i ↦ (a j k l i : ℝ≥0)) =
      let d : Fin J → ℕ := fun j ↦ ∑ k : Fin r_cl, n j k
      let a_tot : Fin J → ℕ :=
        fun j ↦ ∑ k : Fin r_cl, ∑ l : Fin (n j k), ∑ i : Fin (M j), a j k l i
      ENNReal.ofReal (∏ j : Fin J,
        ((θ j) ^ (d j) * (r j : ℝ) ^ (a_tot j) /
          (((r j : ℝ) * (M j : ℝ) + ζ j) ^ ((a_tot j : ℝ) - α j * (d j : ℝ)))) *
        ∏ k : Fin r_cl, ∏ l : Fin (n j k),
          Real.Gamma (((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) - α j) /
            (Real.Gamma (1 - α j) * ∏ i : Fin (M j), ((a j k l i).factorial : ℝ))) := by
  let d : Fin J → ℕ := fun j ↦ ∑ k : Fin r_cl, n j k
  let a_tot : Fin J → ℕ :=
    fun j ↦ ∑ k : Fin r_cl, ∑ l : Fin (n j k), ∑ i : Fin (M j), a j k l i
  dsimp only; rw [unnormalizedMarkLikelihood_def]
  have hpt j k l : markSingletonIntegral (ggLevyMeasureNNReal (α j) (ζ j) (θ j))
      (poissonMarkKernel (r j)) (fun i ↦ (a j k l i : ℝ≥0)) =
      ENNReal.ofReal ((θ j * (r j : ℝ) ^ (∑ i, a j k l i) /
        (((r j : ℝ) * (M j : ℝ) + ζ j) ^ (((∑ i, a j k l i : ℕ) : ℝ) - α j))) *
        (Real.Gamma (((∑ i, a j k l i : ℕ) : ℝ) - α j) /
          (Real.Gamma (1 - α j) * ∏ i : Fin (M j), ((a j k l i).factorial : ℝ)))) := by
    rw [markSingletonIntegral_ggLevyMeasureNNReal_poissonMarkKernel (hα j) (hθ j) (r j)
      (by linarith [hrate j]) (ha j k l), mul_comm (M j : ℝ) (r j : ℝ)]
  simp_rw [hpt]; rw [ofReal_prod_nested_eq fun j k l ↦ by
    have hm1 : (1 : ℝ) ≤ ((∑ i, a j k l i : ℕ) : ℝ) := by exact_mod_cast ha j k l
    have := Real.Gamma_pos_of_pos (by linarith [hα j] : 0 < ((∑ i, a j k l i : ℕ) : ℝ) - α j)
    have := Real.Gamma_pos_of_pos (by linarith [hα j] : 0 < 1 - α j)
    have := hθ j; have := hrate j; positivity]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib]; congr 1
  simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, ← pos_rpow_finset_sum (hrate j)]
  rw [show (∑ k : Fin r_cl, ∑ l : Fin (n j k), (((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) - α j)) =
    (a_tot j : ℝ) - α j * (d j : ℝ) by
    simp only [a_tot, d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum, Finset.mul_sum, mul_comm _ (α j)]]

/-- Posterior jump measure for `ggLevyMeasureNNReal α ζ θ` equals
`(gammaMeasure (m - α) (κ + ζ)).map Real.toNNReal`. -/
theorem baseJumpPosteriorMeasure_ggLevyMeasureNNReal_of_add_pos {α ζ θ : ℝ}
    (hα : α < 1) (hθ : 0 < θ) (κ : ℝ≥0) {m : ℕ} (hm : 1 ≤ m) (hκζ : 0 < (κ : ℝ) + ζ) :
    baseJumpPosteriorMeasure (ggLevyMeasureNNReal α ζ θ) κ m =
      (gammaMeasure ((m : ℝ) - α) ((κ : ℝ) + ζ)).map Real.toNNReal := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)
  have hGm := Real.Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) - α)
  have hZ : 0 < θ / Real.Gamma (1 - α) * ((κ : ℝ) + ζ) ^ (α - (m : ℝ)) *
      Real.Gamma ((m : ℝ) - α) := by positivity
  rw [baseJumpPosteriorMeasure_def, baseJumpMoment_ggLevyMeasureNNReal hα hθ.le κ hm hκζ,
    ggLevyMeasureNNReal_def, gammaMeasure_eq_withDensity_restrict_Ioi]
  exact smul_withDensity_pushRealToNNReal_eq measurableSet_Ioi
    (measurable_ggLevyDensity α ζ θ) (fun x hx ↦ ggLevyDensity_of_nonpos α ζ θ (not_lt.mp hx))
    (fun x _ ↦ ggLevyDensity_nonneg hα hθ.le x) (measurable_pow_mul_expNeg κ m)
    (fun _ hx ↦ real_pow_mul_expNeg_coe hx.le) hZ fun x hx ↦ by
      rw [ggLevyDensity_of_pos α ζ θ hx, gammaPDF_of_nonneg hx.le]; congr 1
      have hpow : x ^ m * x ^ (-α - 1) = x ^ ((m : ℝ) - α - 1) := by
        rw [← Real.rpow_natCast x m, ← Real.rpow_add hx]; congr 1; ring
      have hexp : Real.exp (-x * (κ : ℝ)) * Real.exp (-ζ * x) =
          Real.exp (-(((κ : ℝ) + ζ) * x)) := by rw [← Real.exp_add]; congr 1; ring
      have hrpow_inv : (((κ : ℝ) + ζ) ^ (α - (m : ℝ)))⁻¹ = ((κ : ℝ) + ζ) ^ ((m : ℝ) - α) := by
        rw [← Real.rpow_neg hκζ.le]; congr 1; ring
      rw [show (θ / Real.Gamma (1 - α) * ((κ : ℝ) + ζ) ^ (α - (m : ℝ)) *
          Real.Gamma ((m : ℝ) - α))⁻¹ * (x ^ m * Real.exp (-x * (κ : ℝ)) *
          (θ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x))) =
          ((x ^ m * x ^ (-α - 1)) * (Real.exp (-x * (κ : ℝ)) * Real.exp (-ζ * x)) *
          (θ / Real.Gamma (1 - α))) / ((θ / Real.Gamma (1 - α)) *
          Real.Gamma ((m : ℝ) - α)) * (((κ : ℝ) + ζ) ^ (α - (m : ℝ)))⁻¹ by ring,
        hpow, hexp, hrpow_inv]
      field_simp [hθ.ne', hG1.ne', hGm.ne']

/-- Posterior group-jump distribution for `ggLevyMeasureNNReal α ζ θ` under `poissonMarkKernel r`
equals `(gammaMeasure ((∑ i, a i) - α) (M * r + ζ)).map Real.toNNReal`. -/
theorem groupJumpPosteriorKernel_ggLevyMeasureNNReal_poissonMarkKernel {α ζ θ : ℝ}
    (hα : α < 1) (hζ : 0 ≤ ζ) (hζ_pos : α ≤ 0 → 0 < ζ) (hθ : 0 < θ)
    {r : ℝ≥0} (hr : 0 < r) {M : ℕ} {a : Fin M → ℕ} (ha : 1 ≤ ∑ i, a i) :
    groupJumpPosteriorKernel (ggLevyMeasureNNReal α ζ θ) (poissonMarkKernel r) M
        (fun i ↦ (a i : ℝ≥0)) =
      (gammaMeasure (((∑ i, a i : ℕ) : ℝ) - α) ((M : ℝ) * (r : ℝ) + ζ)).map Real.toNNReal := by
  have htop : ibpRate (ggLevyMeasureNNReal α ζ θ) (poissonMarkKernel r) M < ∞ := by
    rw [ibpRate_poissonMarkKernel, mtpTotalRate_def]
    simp_rw [mul_comm (((M : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) _]
    exact (lintegral_one_sub_expNeg_ggLevyMeasureNNReal hα hζ hζ_pos hθ.le _).symm ▸
      ENNReal.ofReal_lt_top
  have hκζ : 0 < (((M : ℝ≥0) * r : ℝ≥0) : ℝ) + ζ := by
    push_cast; rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · simp at ha
    · have : (0 : ℝ) < (M : ℝ) * (r : ℝ) :=
        mul_pos (by exact_mod_cast hMpos) (by exact_mod_cast hr)
      linarith
  have hmom : 0 < baseJumpMoment (ggLevyMeasureNNReal α ζ θ) ((M : ℝ≥0) * r) (∑ i, a i) := by
    rw [baseJumpMoment_ggLevyMeasureNNReal hα hθ.le ((M : ℝ≥0) * r) ha hκζ, ENNReal.ofReal_pos]
    have hm1 : (1 : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast ha
    have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - α)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < ((∑ i, a i : ℕ) : ℝ) - α); positivity
  rw [groupJumpPosteriorKernel_poissonMarkKernel _ hr htop (lt_of_lt_of_le Nat.zero_lt_one ha)
    hmom, baseJumpPosteriorMeasure_ggLevyMeasureNNReal_of_add_pos hα hθ ((M : ℝ≥0) * r) ha hκζ]
  simp_rw [NNReal.coe_mul, NNReal.coe_natCast]

/-- Sum of a nonempty finite family of independent Gamma random variables has law
`gammaMeasure (∑ i ∈ s, shapes i) rate`. -/
theorem finset_sum_gammaMeasure {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ} {shapes : ι → ℝ} {rate : ℝ}
    (hshapes : ∀ i ∈ s, 0 < shapes i) (hrate : 0 < rate)
    (hindep : iIndepFun X P)
    (hlaw : ∀ i ∈ s, HasLaw (X i) (gammaMeasure (shapes i) rate) P) :
    HasLaw (∑ i ∈ s, X i) (gammaMeasure (∑ i ∈ s, shapes i) rate) P := by
  classical
  let Y : ↥s → Ω → ℝ := fun j ↦ X j.val
  have hindY : iIndepFun Y P := hindep.precomp Subtype.coe_injective
  have hmY : ∀ j : ↥s, AEMeasurable (Y j) P := fun j ↦ (hlaw j.val j.prop).aemeasurable
  suffices hsub : ∀ (t : Finset ↥s) (ht : t.Nonempty),
      HasLaw (∑ j ∈ t, Y j) (gammaMeasure (∑ j ∈ t, shapes j.val) rate) P by
    obtain ⟨i₀, hi₀⟩ := hs
    have h := hsub Finset.univ ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩
    rwa [Finset.sum_coe_sort s X, Finset.sum_coe_sort s shapes] at h
  intro t ht; induction ht using Finset.Nonempty.cons_induction with
  | singleton j => simpa only [Finset.sum_singleton] using hlaw j.val j.prop
  | cons j t hjt ht ih =>
    have hadd := IndepFun.hasLaw_add ih (hlaw j.val j.prop)
      (hindY.indepFun_finsetSum_of_notMem₀ hmY hjt)
    rw [gammaMeasure_conv_gammaMeasure (Finset.sum_pos (fun k _ ↦ hshapes k.val k.prop) ht)
      (hshapes j.val j.prop) hrate, add_comm (∑ k ∈ t, shapes k.val)] at hadd
    simpa only [Finset.sum_cons, add_comm (Y j)] using hadd

/-- Pushforward of `n ≥ 1` independent `gammaMeasure (a l - α) rate` variables under summation
equals `gammaMeasure ((∑ l, a l) - n * α) rate`. -/
theorem map_sum_pi_gammaMeasure {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ l, 1 ≤ a l)
    {α rate : ℝ} (hα : α < 1) (hrate : 0 < rate) :
    (Measure.pi fun l : Fin n ↦ gammaMeasure ((a l : ℝ) - α) rate).map (fun s ↦ ∑ l, s l) =
      gammaMeasure (((∑ l, a l : ℕ) : ℝ) - (n : ℝ) * α) rate := by
  have hpos (l : Fin n) : 0 < (a l : ℝ) - α := by
    linarith [show (1 : ℝ) ≤ (a l : ℝ) by exact_mod_cast ha l]
  let μ : Fin n → Measure ℝ := fun l ↦ gammaMeasure ((a l : ℝ) - α) rate
  let _ : ∀ l : Fin n, IsProbabilityMeasure (μ l) := fun l ↦
    isProbabilityMeasure_gammaMeasure (hpos l) hrate
  have hsum := finset_sum_gammaMeasure ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun l _ ↦ hpos l) hrate
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
    fun l _ ↦ (measurePreserving_eval μ l).hasLaw
  rw [show (∑ l : Fin n, ((a l : ℝ) - α)) = ((∑ l, a l : ℕ) : ℝ) - (n : ℝ) * α by
    simp [Finset.sum_sub_distrib, Nat.cast_sum]] at hsum
  simpa only [Finset.sum_fn, id_eq] using hsum.map_eq

/-- Mixing `poissonMeasure (r * ·.toNNReal)` against the sum of `n ≥ 1` independent
`gammaMeasure (a l - α) (M * r + ζ)` yields
`negativeBinomialMeasure ((∑ l, a l) - n * α) ((M * r + ζ) / ((M + 1) * r + ζ))`. -/
theorem bind_sum_pi_gammaMeasure_poissonMeasure {n M : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ l, 1 ≤ a l) {α ζ : ℝ} (hα : α < 1)
    (r : ℝ≥0) (hrate : 0 < (M : ℝ) * (r : ℝ) + ζ) :
    ((Measure.pi fun l : Fin n ↦ gammaMeasure ((a l : ℝ) - α) ((M : ℝ) * (r : ℝ) + ζ)).map
        (fun s ↦ ∑ l, s l)).bind (fun s ↦ poissonMeasure (r * s.toNNReal)) =
      negativeBinomialMeasure (((∑ l, a l : ℕ) : ℝ) - (n : ℝ) * α)
        (((M : ℝ) * (r : ℝ) + ζ) / (((M : ℝ) + 1) * (r : ℝ) + ζ)) := by
  have hshape : 0 < ((∑ l, a l : ℕ) : ℝ) - (n : ℝ) * α := by
    have hpos (l : Fin n) : 0 < (a l : ℝ) - α := by
      linarith [show (1 : ℝ) ≤ (a l : ℝ) by exact_mod_cast ha l]
    simpa [Finset.sum_sub_distrib, Nat.cast_sum] using
      Finset.sum_pos (fun l _ ↦ hpos l) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [map_sum_pi_gammaMeasure hn ha hα hrate,
    bind_gammaMeasure_poissonMeasure_mul_toNNReal hshape hrate r]; congr 2; ring

/-! ## Section 3: Bernoulli Mark and Jump Kernel Specializations -/

/-- For `p ≤ 1`, `bernoulliMarkKernel p` assigns mass `p` to `{1}`. -/
@[simp, grind =]
theorem bernoulliMarkKernel_singleton_one {p : ℝ≥0} (hp : p ≤ 1) :
    bernoulliMarkKernel p {1} = (p : ℝ≥0∞) := by
  rw [bernoulliMarkKernel_apply_of_le_one hp]; simp

private lemma prod_bernoulliMarkKernel_Ioo_eval {M : ℕ} {a : Fin M → ℕ} (hbin : ∀ i, a i ≤ 1)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∏ i : Fin M, bernoulliMarkKernel p.toNNReal {(a i : ℝ≥0)}) =
      ENNReal.ofReal (p ^ (∑ i, a i) * (1 - p) ^ (M - ∑ i, a i)) := by
  classical
  have hp1 := toNNReal_le_one_of_mem_Ioo hp
  let S₁ : Finset (Fin M) := Finset.univ.filter (a · = 1)
  have hc1 : S₁.card = ∑ i : Fin M, a i := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hbin i; split_ifs <;> omega
  have hc0 : (Finset.univ \ S₁).card = M - ∑ i : Fin M, a i := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hc1]
  have h1 : ∏ i ∈ S₁, bernoulliMarkKernel p.toNNReal {(a i : ℝ≥0)} =
      (p.toNNReal : ℝ≥0∞) ^ (∑ i, a i) := by
    rw [← hc1, ← Finset.prod_const]; exact Finset.prod_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, Nat.cast_one, bernoulliMarkKernel_singleton_one hp1]
  have h0 : ∏ i ∈ Finset.univ \ S₁, bernoulliMarkKernel p.toNNReal {(a i : ℝ≥0)} =
      (1 - (p.toNNReal : ℝ≥0∞)) ^ (M - ∑ i, a i) := by
    rw [← hc0, ← Finset.prod_const]; exact Finset.prod_congr rfl fun i hi ↦ by
      have ha0 : a i = 0 := by
        have := (Finset.mem_sdiff.mp hi).2
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at this
        have := hbin i; omega
      rw [ha0, Nat.cast_zero, bernoulliMarkKernel_singleton_zero hp1]
  rw [← Finset.prod_sdiff (Finset.subset_univ S₁), h1, h0,
    ENNReal.ofReal_mul (pow_nonneg hp.1.le _), ENNReal.ofReal_pow hp.1.le,
    ENNReal.ofReal_pow (sub_nonneg.mpr hp.2.le), ENNReal.ofReal_sub 1 hp.1.le,
    ENNReal.ofReal_one, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal p hp.1.le,
    mul_comm ((1 - ENNReal.ofReal p) ^ _)]

private lemma ibpRate_bernoulli_pushRealToNNReal {ρ : ℝ → ℝ} (hρ_m : Measurable ρ)
    (hρ_out : ∀ p ∉ Ioo (0 : ℝ) 1, ρ p = 0) (hρ_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ p) {M : ℕ}
    (hint : IntegrableOn (fun p ↦ (1 - (1 - p) ^ M) * ρ p) (Ioo 0 1)) :
    ibpRate ((volume.withDensity fun p ↦ ENNReal.ofReal (ρ p)).map Real.toNNReal)
        bernoulliMarkKernel M =
      ENNReal.ofReal (∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p) := by
  have hm1 : Measurable fun s : ℝ≥0 ↦ 1 - (bernoulliMarkKernel s {0}) ^ M :=
    measurable_const.sub (((Measure.measurable_coe (measurableSet_singleton 0)).comp
      bernoulliMarkKernel.measurable).pow_const M)
  rw [ibpRate_def, lintegral_pushRealToNNReal_of_vanish measurableSet_Ioo hρ_m hρ_out hρ_nn hm1
    (g := fun p ↦ 1 - (1 - p) ^ M) (fun p hp ↦ by
      rw [bernoulliMarkKernel_singleton_zero (toNNReal_le_one_of_mem_Ioo hp),
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal p hp.1.le, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hp.1.le, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp.2.le),
        ← ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr hp.2.le) M)]),
    ← ofReal_setIntegral measurableSet_Ioo hint fun p hp ↦ mul_nonneg (sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr hp.2.le) (sub_le_self 1 hp.1.le))) (hρ_nn p hp)]

/-- Joint zero-truncated mark law under `bernoulliMarkKernel` for a Lévy density `ρ` supported on
`(0, 1)` equals the `ℝ≥0`-cast pushforward of `bernoulliJointTruncMeasure ρ M`. -/
theorem jointTruncMarkMeasure_bernoulliMarkKernel {ρ : ℝ → ℝ}
    (hρ_m : Measurable ρ) (hρ_out : ∀ p ∉ Ioo (0 : ℝ) 1, ρ p = 0)
    (hρ_nn : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ ρ p) {M : ℕ}
    (hint : ∀ m ∈ Finset.Icc 1 M,
      IntegrableOn (fun p ↦ p ^ m * (1 - p) ^ (M - m) * ρ p) (Ioo 0 1))
    (hpos : 0 < ∫ p in Ioo (0 : ℝ) 1, (1 - (1 - p) ^ M) * ρ p) :
    jointTruncMarkMeasure
        ((volume.withDensity fun p ↦ ENNReal.ofReal (ρ p)).map Real.toNNReal)
        bernoulliMarkKernel M =
      (bernoulliJointTruncMeasure ρ M).map (fun a i ↦ (a i : ℝ≥0)) := by
  classical
  let ν := (volume.withDensity fun p ↦ ENNReal.ofReal (ρ p)).map Real.toNNReal
  let castVec : (Fin M → ℕ) → (Fin M → ℝ≥0) := fun a i ↦ (a i : ℝ≥0)
  let F : Finset (Fin M → ℝ≥0) :=
    (Fintype.piFinset fun _ : Fin M ↦ ({0, 1} : Finset ℕ)).image castVec
  have hF_set : (F : Set (Fin M → ℝ≥0)) = Set.pi .univ fun _ : Fin M ↦ ({0, 1} : Set ℝ≥0) := by
    ext x; simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_univ_pi, Set.mem_insert_iff,
      Set.mem_singleton_iff, castVec]
    exact ⟨fun ⟨a, ha, e⟩ i ↦ e ▸ (ha i).elim (fun h ↦ .inl (by simp [h]))
        (fun h ↦ .inr (by simp [h])),
      fun hx ↦ ⟨fun i ↦ if x i = 0 then 0 else 1, fun i ↦ by dsimp; split_ifs <;> simp,
        funext fun i ↦ (hx i).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩⟩
  have hmF : MeasurableSet (F : Set (Fin M → ℝ≥0)) := hF_set ▸ .univ_pi fun _ ↦
    (measurableSet_singleton 0).union (measurableSet_singleton 1)
  have hae_le1 : ∀ᵐ s ∂ν, s ≤ 1 := by
    rw [ae_iff, show {s : ℝ≥0 | ¬ s ≤ 1} = Ioi (1 : ℝ≥0) from Set.ext fun _ ↦ by simp,
      Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,
      withDensity_apply _ (measurable_real_toNNReal measurableSet_Ioi)]
    refine setLIntegral_eq_zero (measurable_real_toNNReal measurableSet_Ioi) fun x hx ↦ ?_
    have hx1 : 1 < x := by
      by_contra hle; push Not at hle; apply not_le_of_gt hx
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [Real.toNNReal_of_nonpos hx0]; exact zero_le_one
      · exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal x hx0.le]; exact hle)
    simp [hρ_out x fun h ↦ not_lt_of_ge hx1.le h.2]
  have hμ₁_compl : jointTruncMarkMeasure ν bernoulliMarkKernel M (F : Set _)ᶜ = 0 := by
    rw [jointTruncMarkMeasure_def, smul_apply, smul_eq_mul, activeMarkMeasure_def,
      Measure.restrict_apply hmF.compl]
    have hzero : (ν.bind (piMarkKernel bernoulliMarkKernel M)) (F : Set _)ᶜ = 0 := by
      rw [Measure.bind_apply hmF.compl (piMarkKernel _ M).measurable.aemeasurable]
      refine (lintegral_eq_zero_iff ((Measure.measurable_coe hmF.compl).comp
        (piMarkKernel _ M).measurable)).mpr (hae_le1.mono fun s hs ↦ ?_)
      have huniv : piMarkKernel bernoulliMarkKernel M s (F : Set (Fin M → ℝ≥0)) = 1 := by
        rw [hF_set, piMarkKernel_apply, Measure.pi_pi]
        refine Finset.prod_eq_one fun _ _ ↦ ?_
        rw [bernoulliMarkKernel_apply_of_le_one hs]
        simp [tsub_add_cancel_of_le (ENNReal.coe_le_one_iff.mpr hs)]
      change piMarkKernel bernoulliMarkKernel M s (F : Set (Fin M → ℝ≥0))ᶜ = 0
      rw [measure_compl hmF (measure_ne_top _ _), measure_univ, huniv, tsub_self]
    rw [nonpos_iff_eq_zero.mp ((measure_mono inter_subset_left).trans_eq hzero), mul_zero]
  have hμ₂_compl : ((bernoulliJointTruncMeasure ρ M).map castVec) (F : Set _)ᶜ = 0 := by
    rw [Measure.map_apply .of_discrete hmF.compl, bernoulliJointTruncMeasure_def,
      Measure.sum_apply _ .of_discrete, tsum_eq_zero_iff]
    intro a; simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete]
    by_cases ha : (∀ i, a i ≤ 1) ∧ 0 < ∑ i, a i
    · have hmem : castVec a ∈ (F : Set (Fin M → ℝ≥0)) := hF_set.symm ▸ fun i ↦ by
        have := ha.1 i; simp only [mem_insert_iff, mem_singleton_iff, castVec, Nat.cast_eq_zero,
          Nat.cast_eq_one]; omega
      rw [Set.indicator_of_notMem (by simpa [Finset.mem_coe] using hmem), mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_mul]
  have hibp := ibpRate_bernoulli_pushRealToNNReal hρ_m hρ_out hρ_nn
    (integrableOn_of_pos_integral hpos)
  ext A hA
  have hfin_eval (μ : Measure (Fin M → ℝ≥0)) (hμ : μ (F : Set (Fin M → ℝ≥0))ᶜ = 0) :
      μ A = ∑ x ∈ F.filter (· ∈ A), μ {x} := by
    conv_lhs =>
      rw [show A = (A ∩ (F : Set (Fin M → ℝ≥0))) ∪ (A ∩ (F : Set (Fin M → ℝ≥0))ᶜ) by
        rw [← inter_union_distrib_left, union_compl_self, inter_univ],
        measure_union (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right)
          (hA.inter hmF.compl), measure_mono_null inter_subset_right hμ, add_zero,
        show A ∩ (F : Set (Fin M → ℝ≥0)) = ⋃ x ∈ F.filter (· ∈ A), ({x} : Set (Fin M → ℝ≥0)) from
          Set.ext fun _ ↦ by simp [and_comm],
        measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          fun _ _ ↦ measurableSet_singleton _]
  rw [hfin_eval _ hμ₁_compl, hfin_eval _ hμ₂_compl]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  have hbin : ∀ i, a i ≤ 1 := fun i ↦ by
    have := Fintype.mem_piFinset.mp haF i
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with h | h <;> omega
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _),
    show castVec ⁻¹' {castVec a} = {a} from Set.ext fun _ ↦ by
      simp [funext_iff, castVec, Nat.cast_inj], bernoulliJointTruncMeasure_singleton]
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hm_pos
  · have ha0 : a = 0 := funext fun i ↦ Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
    subst ha0; rw [show castVec 0 = 0 from funext fun _ ↦ by simp [castVec],
      jointTruncMarkMeasure_singleton_zero,
      ite_eq_right_iff.mpr fun h ↦ (lt_irrefl 0 (by simpa using h.2)).elim]
  · have hmM : ∑ i, a i ≤ M := (Finset.sum_le_sum fun i _ ↦ hbin i).trans_eq (by simp)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hbin, hm_pos⟩ h,
      jointTruncMarkMeasure_singleton_of_mem _ _ (active_mem_of_sum_pos hm_pos), hibp,
      ← ENNReal.ofReal_inv_of_pos hpos, markSingletonIntegral_def,
      lintegral_pushRealToNNReal_of_vanish measurableSet_Ioo hρ_m hρ_out hρ_nn
        (measurable_prod_bernoulli M (castVec a))
        (g := fun p ↦ p ^ (∑ i, a i) * (1 - p) ^ (M - ∑ i, a i))
        (fun _ hp ↦ prod_bernoulliMarkKernel_Ioo_eval hbin hp),
      ← ofReal_setIntegral measurableSet_Ioo (hint (∑ i, a i) (Finset.mem_Icc.mpr ⟨hm_pos, hmM⟩))
        (fun p hp ↦ mul_nonneg (mul_nonneg (pow_nonneg hp.1.le _)
          (pow_nonneg (sub_nonneg.mpr hp.2.le) _)) (hρ_nn p hp)),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), bernoulliJointTruncWeight_def,
      div_eq_inv_mul]

/-- Univariate predictive zero-truncated mark law under `bernoulliMarkKernel` collapses to the
point mass `Measure.dirac 1` whenever `ν` is supported on `[0, 1]` and `0 < ibpRateStep < ∞`. -/
theorem univariateTruncMarkMeasure_bernoulliMarkKernel {ν : Measure ℝ≥0}
    (hsupp : ν (Ioi (1 : ℝ≥0)) = 0) {M : ℕ}
    (hpos : 0 < ibpRateStep ν bernoulliMarkKernel M)
    (htop : ibpRateStep ν bernoulliMarkKernel M < ∞) :
    univariateTruncMarkMeasure ν bernoulliMarkKernel M = Measure.dirac 1 := by
  have hae_le1 : ∀ᵐ s ∂postThinnedLevyMeasure ν bernoulliMarkKernel M, s ≤ 1 := by
    rw [ae_iff, show {s : ℝ≥0 | ¬ s ≤ 1} = Ioi (1 : ℝ≥0) from Set.ext fun _ ↦ by simp,
      postThinnedLevyMeasure_def, withDensity_apply _ measurableSet_Ioi]
    exact setLIntegral_measure_zero _ _ hsupp
  ext B hB
  conv_lhs =>
    rw [show B = (B \ {0}) ∪ (B ∩ {0}) from (sdiff_union_inter B {0}).symm,
      measure_union disjoint_sdiff_inter (hB.inter (measurableSet_singleton 0)),
      measure_mono_null inter_subset_right (univariateTruncMarkMeasure_singleton_zero _ _ _),
      add_zero, univariateTruncMarkMeasure_apply_of_notMem_zero ν bernoulliMarkKernel M
        (hB.diff (measurableSet_singleton 0)) (·.2 rfl)]
  by_cases h1 : (1 : ℝ≥0) ∈ B
  · have hcongr : (fun s : ℝ≥0 ↦ bernoulliMarkKernel s (B \ {0})) =ᵐ[
        postThinnedLevyMeasure ν bernoulliMarkKernel M] fun s ↦ bernoulliMarkKernel s ({0}ᶜ) := by
      filter_upwards [hae_le1] with s hs
      rw [bernoulliMarkKernel_apply_of_le_one hs]
      simp [show (1 : ℝ≥0) ∈ B \ ({0} : Set ℝ≥0) from ⟨h1, one_ne_zero⟩]
    have hm0 : Measurable fun s : ℝ≥0 ↦ (bernoulliMarkKernel s {0}) ^ M :=
      ((Measure.measurable_coe (measurableSet_singleton 0)).comp
        bernoulliMarkKernel.measurable).pow_const M
    have hm1 : Measurable fun s : ℝ≥0 ↦ bernoulliMarkKernel s ({0}ᶜ) :=
      (Measure.measurable_coe (measurableSet_singleton 0).compl).comp
        bernoulliMarkKernel.measurable
    rw [lintegral_congr_ae hcongr, postThinnedLevyMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ hm0 hm1]
    change (ibpRateStep ν bernoulliMarkKernel M)⁻¹ *
        ∫⁻ s, (bernoulliMarkKernel s {0}) ^ M * bernoulliMarkKernel s ({0}ᶜ) ∂ν = _
    rw [← ibpRateStep_def, ENNReal.inv_mul_cancel hpos.ne' htop.ne, Measure.dirac_apply' 1 hB,
      Set.indicator_of_mem h1, Pi.one_apply]
  · have hcongr : (fun s : ℝ≥0 ↦ bernoulliMarkKernel s (B \ {0})) =ᵐ[
        postThinnedLevyMeasure ν bernoulliMarkKernel M] fun _ ↦ 0 := by
      filter_upwards [hae_le1] with s hs
      rw [bernoulliMarkKernel_apply_of_le_one hs]
      simp [show (1 : ℝ≥0) ∉ B \ ({0} : Set ℝ≥0) from fun h ↦ h1 h.1]
    rw [lintegral_congr_ae hcongr, lintegral_zero, mul_zero,
      Measure.dirac_apply' 1 hB, Set.indicator_of_notMem h1]

/-- Closed-form unnormalized mark singleton integral for `sbpLevyMeasureNNReal α β θ` under
`bernoulliMarkKernel` at an active binary vector `a : Fin M → ℕ`. -/
theorem markSingletonIntegral_sbpLevyMeasureNNReal_bernoulliMarkKernel {α β θ : ℝ}
    (hα : α < 1) (hβα : 0 < β + α) (hθ : 0 ≤ θ) {M : ℕ}
    {a : Fin M → ℕ} (hbin : ∀ i, a i ≤ 1) (hm : 1 ≤ ∑ i, a i) :
    markSingletonIntegral (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel
        (fun i ↦ (a i : ℝ≥0)) =
      ENNReal.ofReal
        (θ * Real.Gamma (((∑ i, a i : ℕ) : ℝ) - α) *
          Real.Gamma ((M : ℝ) - ((∑ i, a i : ℕ) : ℝ) + α + β) /
          Real.Gamma ((M : ℝ) + β)) := by
  have hmM : ∑ i, a i ≤ M := (Finset.sum_le_sum fun i _ ↦ hbin i).trans_eq (by simp)
  rw [markSingletonIntegral_def, sbpLevyMeasureNNReal_def,
    lintegral_pushRealToNNReal_of_vanish measurableSet_Ioo (measurable_sbpLevyDensity α β θ)
      (fun p hp ↦ sbpLevyDensity_of_notMem α β θ hp) (fun p _ ↦ sbpLevyDensity_nonneg hθ p)
      (measurable_prod_bernoulli M (fun i ↦ (a i : ℝ≥0)))
      (g := fun p ↦ p ^ (∑ i, a i) * (1 - p) ^ (M - ∑ i, a i))
      (fun _ hp ↦ prod_bernoulliMarkKernel_Ioo_eval hbin hp),
    ← ofReal_setIntegral measurableSet_Ioo
      (integrableOn_pow_mul_one_sub_pow_mul_sbpLevyDensity hα hβα hm hmM)
      (fun p hp ↦ mul_nonneg (mul_nonneg (pow_nonneg hp.1.le _)
        (pow_nonneg (sub_nonneg.mpr hp.2.le) _)) (sbpLevyDensity_nonneg hθ p)),
    integral_pow_mul_one_sub_pow_mul_sbpLevyDensity_eq_gamma hα hβα hm hmM]
  congr 1; ring_nf

/-- Closed-form multi-group unnormalized mark likelihood `unnormalizedMarkLikelihood` for
stable-Beta group Lévy measures and Bernoulli mark kernels. -/
theorem unnormalizedMarkLikelihood_sbpLevyMeasureNNReal_bernoulliMarkKernel {J r_cl : ℕ}
    {α β θ : Fin J → ℝ} (hα : ∀ j, α j < 1) (hβα : ∀ j, 0 < β j + α j)
    (hθ : ∀ j, 0 ≤ θ j) (M : Fin J → ℕ) (n : Fin J → Fin r_cl → ℕ)
    {a : ∀ j : Fin J, ∀ k : Fin r_cl, Fin (n j k) → Fin (M j) → ℕ}
    (hbin : ∀ j k l i, a j k l i ≤ 1)
    (ha : ∀ j k l, 1 ≤ ∑ i, a j k l i) :
    unnormalizedMarkLikelihood (fun j ↦ sbpLevyMeasureNNReal (α j) (β j) (θ j))
        (fun _ ↦ bernoulliMarkKernel) M n (fun j k l i ↦ (a j k l i : ℝ≥0)) =
      let d : Fin J → ℕ := fun j ↦ ∑ k : Fin r_cl, n j k
      ENNReal.ofReal (∏ j : Fin J, (θ j) ^ (d j) *
        ∏ k : Fin r_cl, ∏ l : Fin (n j k),
          Real.Gamma (((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) - α j) *
            Real.Gamma ((M j : ℝ) - ((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) + α j + β j) /
            Real.Gamma ((M j : ℝ) + β j)) := by
  let d : Fin J → ℕ := fun j ↦ ∑ k : Fin r_cl, n j k
  dsimp only; rw [unnormalizedMarkLikelihood_def]
  have hpt j k l : markSingletonIntegral (sbpLevyMeasureNNReal (α j) (β j) (θ j))
      bernoulliMarkKernel (fun i ↦ (a j k l i : ℝ≥0)) = ENNReal.ofReal (θ j *
        (Real.Gamma (((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) - α j) *
          Real.Gamma ((M j : ℝ) - ((∑ i : Fin (M j), a j k l i : ℕ) : ℝ) + α j + β j) /
          Real.Gamma ((M j : ℝ) + β j))) := by
    rw [markSingletonIntegral_sbpLevyMeasureNNReal_bernoulliMarkKernel (hα j) (hβα j) (hθ j)
      (hbin j k l) (ha j k l)]; congr 1; ring
  simp_rw [hpt]; rw [ofReal_prod_nested_eq fun j k l ↦ by
    have hm1 : (1 : ℝ) ≤ ((∑ i, a j k l i : ℕ) : ℝ) := by exact_mod_cast ha j k l
    have hmM : ((∑ i, a j k l i : ℕ) : ℝ) ≤ (M j : ℝ) := by
      exact_mod_cast ((Finset.sum_le_sum fun i _ ↦ hbin j k l i).trans_eq (by simp) :
        ∑ i : Fin (M j), a j k l i ≤ M j)
    have := Real.Gamma_pos_of_pos (by linarith [hα j] : 0 < ((∑ i, a j k l i : ℕ) : ℝ) - α j)
    have := Real.Gamma_pos_of_pos
      (by linarith [hβα j] : 0 < (M j : ℝ) - ((∑ i, a j k l i : ℕ) : ℝ) + α j + β j)
    have := Real.Gamma_pos_of_pos (by linarith [hα j, hβα j] : 0 < (M j : ℝ) + β j)
    have := hθ j; positivity]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

/-- Posterior group-jump distribution for `sbpLevyMeasureNNReal α β θ` under `bernoulliMarkKernel`
at an active binary vector `a : Fin M → ℕ` equals
`(ProbabilityTheory.betaMeasure (m - α) (M - m + α + β)).map Real.toNNReal` for `m = ∑ i, a i`. -/
theorem groupJumpPosteriorKernel_sbpLevyMeasureNNReal_bernoulliMarkKernel {α β θ : ℝ}
    (hα : α < 1) (hβα : 0 < β + α) (hθ : 0 < θ) {M : ℕ}
    {a : Fin M → ℕ} (hbin : ∀ i, a i ≤ 1) (hm : 1 ≤ ∑ i, a i) :
    groupJumpPosteriorKernel (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M
        (fun i ↦ (a i : ℝ≥0)) =
      (ProbabilityTheory.betaMeasure (((∑ i, a i : ℕ) : ℝ) - α)
        ((M : ℝ) - ((∑ i, a i : ℕ) : ℝ) + α + β)).map Real.toNNReal := by
  let m := ∑ i, a i
  have hmM : m ≤ M := (Finset.sum_le_sum fun i _ ↦ hbin i).trans_eq (by simp)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmMR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
  have htop : ibpRate (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M < ∞ := by
    rw [sbpLevyMeasureNNReal_def, ibpRate_bernoulli_pushRealToNNReal
      (measurable_sbpLevyDensity α β θ) (fun p hp ↦ sbpLevyDensity_of_notMem α β θ hp)
      (fun p _ ↦ sbpLevyDensity_nonneg hθ.le p)
      (integrableOn_one_sub_one_sub_pow_mul_sbpLevyDensity M hα hβα)]
    exact ENNReal.ofReal_lt_top
  have hsing_beta : markSingletonIntegral (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel
      (fun i ↦ (a i : ℝ≥0)) =
      ENNReal.ofReal (θ * ProbabilityTheory.beta ((m : ℝ) - α) ((M : ℝ) - (m : ℝ) + α + β)) := by
    rw [markSingletonIntegral_sbpLevyMeasureNNReal_bernoulliMarkKernel hα hβα hθ.le hbin hm,
      ProbabilityTheory.beta,
      show ((m : ℝ) - α) + ((M : ℝ) - (m : ℝ) + α + β) = (M : ℝ) + β by ring]
    congr 1; ring
  have hZ_pos : 0 < θ * ProbabilityTheory.beta ((m : ℝ) - α) ((M : ℝ) - (m : ℝ) + α + β) :=
    mul_pos hθ (ProbabilityTheory.beta_pos (by linarith) (by linarith))
  rw [groupJumpPosteriorKernel_apply_of_singleton_ne_zero _ bernoulliMarkKernel htop
    (active_mem_of_sum_pos (lt_of_lt_of_le Nat.zero_lt_one hm))
    (hsing_beta ▸ ENNReal.ofReal_ne_zero_iff.mpr hZ_pos), hsing_beta, sbpLevyMeasureNNReal_def,
    betaMeasure_eq_withDensity_restrict_Ioo]
  exact smul_withDensity_pushRealToNNReal_eq measurableSet_Ioo (measurable_sbpLevyDensity α β θ)
    (fun p hp ↦ sbpLevyDensity_of_notMem α β θ hp) (fun p _ ↦ sbpLevyDensity_nonneg hθ.le p)
    (measurable_prod_bernoulli M (fun i ↦ (a i : ℝ≥0)))
    (fun _ hp ↦ prod_bernoulliMarkKernel_Ioo_eval hbin hp) hZ_pos fun p hp ↦ by
      rw [sbpLevyDensity_of_mem α β θ hp, betaPDF_of_pos_lt_one hp.1 hp.2]; congr 1
      have hp_pow : p ^ (∑ i, a i) * p ^ (-α - 1) = p ^ (((m : ℝ) - α) - 1) := by
        rw [← Real.rpow_natCast p (∑ i, a i), ← Real.rpow_add hp.1]; congr 1; ring
      have hq_pow : (1 - p) ^ (M - ∑ i, a i) * (1 - p) ^ (β + α - 1) =
          (1 - p) ^ (((M : ℝ) - (m : ℝ) + α + β) - 1) := by
        rw [← Real.rpow_natCast (1 - p) (M - m), ← Real.rpow_add (sub_pos.mpr hp.2),
          Nat.cast_sub hmM]; congr 1; ring
      rw [show (θ * ProbabilityTheory.beta ((m : ℝ) - α) ((M : ℝ) - (m : ℝ) + α + β))⁻¹ *
        ((p ^ ∑ i, a i) * (1 - p) ^ (M - ∑ i, a i) *
        (θ * p ^ (-α - 1) * (1 - p) ^ (β + α - 1))) =
        θ * ((p ^ (∑ i, a i) * p ^ (-α - 1)) *
        ((1 - p) ^ (M - ∑ i, a i) * (1 - p) ^ (β + α - 1))) /
        (θ * ProbabilityTheory.beta ((m : ℝ) - α) ((M : ℝ) - (m : ℝ) + α + β)) by ring,
        hp_pow, hq_pow, mul_div_mul_left _ _ hθ.ne']
      ring

/-- Beta--Bernoulli conjugacy on `ℝ≥0`: mixing `bernoulliMarkKernel` against
`(ProbabilityTheory.betaMeasure a_shape b_shape).map Real.toNNReal` (`0 < a_shape`, `0 < b_shape`)
yields the Bernoulli distribution with weight `a_shape / (a_shape + b_shape)` on `{1}` and
`b_shape / (a_shape + b_shape)` on `{0}`. -/
theorem bind_map_toNNReal_betaMeasure_bernoulliMarkKernel {a_shape b_shape : ℝ}
    (ha : 0 < a_shape) (hb : 0 < b_shape) :
    ((ProbabilityTheory.betaMeasure a_shape b_shape).map Real.toNNReal).bind bernoulliMarkKernel =
      ENNReal.ofReal (b_shape / (a_shape + b_shape)) • Measure.dirac 0 +
        ENNReal.ofReal (a_shape / (a_shape + b_shape)) • Measure.dirac 1 := by
  let μ := ProbabilityTheory.betaMeasure a_shape b_shape
  let _ : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := by
    simpa only [pow_one] using integrable_pow_betaMeasure ha hb 1
  have hint_sub : Integrable (fun x : ℝ ↦ 1 - x) μ := (integrable_const 1).sub hint_id
  have hae := ae_mem_Ioo_betaMeasure a_shape b_shape
  have hl_id : ∫⁻ x, ENNReal.ofReal x ∂μ = ENNReal.ofReal (a_shape / (a_shape + b_shape)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_id (hae.mono fun _ hx ↦ hx.1.le),
      integral_id_betaMeasure ha hb]
  have hl_sub : ∫⁻ x, ENNReal.ofReal (1 - x) ∂μ =
      ENNReal.ofReal (b_shape / (a_shape + b_shape)) := by
    have hnn : ∀ᵐ x ∂μ, 0 ≤ 1 - x := by filter_upwards [hae] with x hx; linarith [hx.2]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hnn,
      integral_sub (integrable_const 1) hint_id, integral_const, probReal_univ, one_smul,
      integral_id_betaMeasure ha hb]
    congr 1; field_simp [(add_pos ha hb).ne']; ring
  ext B hB
  rw [Measure.bind_apply hB bernoulliMarkKernel.measurable.aemeasurable,
    lintegral_map (f := fun s : ℝ≥0 ↦ bernoulliMarkKernel s B)
      ((Measure.measurable_coe hB).comp bernoulliMarkKernel.measurable) measurable_real_toNNReal,
    add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul]
  have hcongr : (fun x : ℝ ↦ bernoulliMarkKernel x.toNNReal B) =ᵐ[μ] fun x : ℝ ↦
      ENNReal.ofReal (1 - x) * Measure.dirac 0 B + ENNReal.ofReal x * Measure.dirac 1 B := by
    filter_upwards [hae] with x hx
    rw [bernoulliMarkKernel_apply_of_le_one (toNNReal_le_one_of_mem_Ioo hx), add_apply,
      smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal x hx.1.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hx.1.le]
  rw [lintegral_congr_ae hcongr,
    lintegral_add_left (f := fun x : ℝ ↦ ENNReal.ofReal (1 - x) * Measure.dirac 0 B)
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul_const _),
    lintegral_mul_const (f := fun x : ℝ ↦ ENNReal.ofReal (1 - x)) (Measure.dirac 0 B)
      (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)),
    lintegral_mul_const (f := fun x : ℝ ↦ ENNReal.ofReal x) (Measure.dirac 1 B)
      ENNReal.measurable_ofReal, hl_sub, hl_id]

/-- Singleton masses at `{1}` and `{0}` of the Beta--Bernoulli predictive mixture
`((ProbabilityTheory.betaMeasure a_shape b_shape).map Real.toNNReal).bind bernoulliMarkKernel`. -/
theorem bind_map_toNNReal_betaMeasure_bernoulliMarkKernel_singletons {a_shape b_shape : ℝ}
    (ha : 0 < a_shape) (hb : 0 < b_shape) :
    (((ProbabilityTheory.betaMeasure a_shape b_shape).map Real.toNNReal).bind
        bernoulliMarkKernel) {1} = ENNReal.ofReal (a_shape / (a_shape + b_shape)) ∧
      (((ProbabilityTheory.betaMeasure a_shape b_shape).map Real.toNNReal).bind
        bernoulliMarkKernel) {0} = ENNReal.ofReal (b_shape / (a_shape + b_shape)) := by
  rw [bind_map_toNNReal_betaMeasure_bernoulliMarkKernel ha hb]; simp

/-- Predictive Bernoulli probabilities at `{1}` and `{0}` for a previously observed feature in the
stable-Beta Bernoulli HIBP with count sum `m = ∑ i, a i`: `(m - α) / (M + β)` and
`(M - m + α + β) / (M + β)`. -/
theorem bind_groupJumpPosteriorKernel_sbp_bernoulliMarkKernel_singletons {α β θ : ℝ}
    (hα : α < 1) (hβα : 0 < β + α) (hθ : 0 < θ) {M : ℕ}
    {a : Fin M → ℕ} (hbin : ∀ i, a i ≤ 1) (hm : 1 ≤ ∑ i, a i) :
    ((groupJumpPosteriorKernel (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M
        (fun i ↦ (a i : ℝ≥0))).bind bernoulliMarkKernel) {1} =
      ENNReal.ofReal ((((∑ i, a i : ℕ) : ℝ) - α) / ((M : ℝ) + β)) ∧
    ((groupJumpPosteriorKernel (sbpLevyMeasureNNReal α β θ) bernoulliMarkKernel M
        (fun i ↦ (a i : ℝ≥0))).bind bernoulliMarkKernel) {0} =
      ENNReal.ofReal (((M : ℝ) - ((∑ i, a i : ℕ) : ℝ) + α + β) / ((M : ℝ) + β)) := by
  have hmM : ((∑ i, a i : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast ((Finset.sum_le_sum fun i _ ↦ hbin i).trans_eq (by simp) : ∑ i, a i ≤ M)
  have hm1 : (1 : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast hm
  rw [groupJumpPosteriorKernel_sbpLevyMeasureNNReal_bernoulliMarkKernel hα hβα hθ hbin hm]
  obtain ⟨h1, h0⟩ := bind_map_toNNReal_betaMeasure_bernoulliMarkKernel_singletons
    (by linarith : 0 < ((∑ i, a i : ℕ) : ℝ) - α)
    (by linarith : 0 < (M : ℝ) - ((∑ i, a i : ℕ) : ℝ) + α + β)
  rw [show (((∑ i, a i : ℕ) : ℝ) - α) + ((M : ℝ) - ((∑ i, a i : ℕ) : ℝ) + α + β) =
    (M : ℝ) + β by ring] at h1 h0
  exact ⟨h1, h0⟩

/-! ## Section 4: Collapsed-Count vs Subcluster Observation Counterexample -/

/-- Markov kernel sending `t : ℝ` to `poissonMeasure (ψ * t.toNNReal)`. -/
def poissonCountKernel (ψ : ℝ≥0) : Kernel ℝ ℕ where
  toFun t := poissonMeasure (ψ * t.toNNReal)
  measurable' := TauCeti.Probability.measurable_poissonMeasure.comp
    (measurable_const.mul measurable_real_toNNReal)

/-- Pointwise evaluation of `poissonCountKernel`. -/
@[simp, grind =] theorem poissonCountKernel_apply (ψ : ℝ≥0) (t : ℝ) :
    poissonCountKernel ψ t = poissonMeasure (ψ * t.toNNReal) := (rfl)

/-- `poissonCountKernel ψ` is a Markov kernel. -/
instance isMarkovKernel_poissonCountKernel (ψ : ℝ≥0) : IsMarkovKernel (poissonCountKernel ψ) :=
  ⟨fun t ↦ by rw [poissonCountKernel_apply]; infer_instance⟩

/-- Under `ggLevyDensity 0 1 1` and rate `1`, `mtpUnivariateMeasure` equals
`logarithmicSeriesMeasure (1 / 2)`. -/
theorem mtpUnivariateMeasure_gamma_one_eq_logarithmicSeries :
    mtpUnivariateMeasure (ggLevyDensity 0 1 1) 1 = logarithmicSeriesMeasure (1 / 2) := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 : ℝ) / 2 < 1 := by norm_num
  let _ := isProbabilityMeasure_logarithmicSeriesMeasure hq0 hq1
  apply Measure.ext_of_singleton; intro m
  rw [mtpUnivariateMeasure_gg_singleton zero_lt_one zero_lt_one zero_le_one zero_lt_one
    (fun _ ↦ zero_lt_one) m, ggMtpPMF_zero_eq_logarithmicSeries zero_lt_one zero_lt_one m]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [logarithmicSeriesWeightReal_zero]
  · have hlt : logarithmicSeriesWeight (1 / 2) m ≠ ∞ := by
      rw [← logarithmicSeriesMeasure_singleton hq0 hq1 m]; exact measure_ne_top _ _
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, logarithmicSeriesMeasure_singleton hq0 hq1 m,
      ← ENNReal.ofReal_toReal hlt, logarithmicSeriesWeight_toReal hq0 hq1 m]

private noncomputable def unitGammaAtomLMeasure : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (ggLevyDensity 0 1 1 t)

private noncomputable def unitGammaMtpMeasure : Measure ℕ :=
  mtpUnivariateMeasure (ggLevyDensity 0 1 1) 1

private lemma sigmaFinite_unitGammaAtomLMeasure : SigmaFinite unitGammaAtomLMeasure :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top

private lemma unitGammaAtomLMeasure_compl_Ioi : unitGammaAtomLMeasure (Ioi (0 : ℝ))ᶜ = 0 :=
  (withDensity_apply _ measurableSet_Ioi.compl).trans <|
    setLIntegral_eq_zero measurableSet_Ioi.compl fun x hx ↦ by
      simp [ggLevyDensity_of_nonpos _ _ _ (not_lt.mp hx)]

private lemma prob_unitGammaMtpMeasure : IsProbabilityMeasure unitGammaMtpMeasure :=
  isProbabilityMeasure_mtpUnivariateMeasure zero_lt_one (isProbabilityMeasure_mtpMixingMeasure_gg
    zero_lt_one zero_le_one (fun _ ↦ zero_lt_one) zero_lt_one zero_lt_one)

private lemma unitGamma_log_pos :
    0 < Real.log 2 ∧ 0 < 1 + Real.log 2 ∧ 0 < Real.log (1 + Real.log 2) :=
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  ⟨h, by linarith, Real.log_pos (by linarith)⟩

/-- Single-atom Palm intensity of `(L̃, N₁, X̃)` in the unit Gamma--Poisson model. -/
def gammaPoissonAtomIntensity : Measure ((ℝ × ℕ) × (ℕ → ℕ)) :=
  let μ_L : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (ggLevyDensity 0 1 1 t)
  let _ : SigmaFinite μ_L := SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  (μ_L ⊗ₘ poissonCountKernel (Real.toNNReal (Real.log 2))).prod
    (Measure.infinitePi fun _ : ℕ ↦ mtpUnivariateMeasure (ggLevyDensity 0 1 1) 1)

/-- Defining equation for `gammaPoissonAtomIntensity`. -/
theorem gammaPoissonAtomIntensity_def :
    gammaPoissonAtomIntensity =
      let μ_L : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (ggLevyDensity 0 1 1 t)
      let _ : SigmaFinite μ_L := SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
      (μ_L ⊗ₘ poissonCountKernel (Real.toNNReal (Real.log 2))).prod
        (Measure.infinitePi fun _ : ℕ ↦ mtpUnivariateMeasure (ggLevyDensity 0 1 1) 1) := (rfl)

/-- Joint probability law of `(L̃, N₁, X̃)` at an active base atom (`0 < N₁`). -/
def gammaPoissonActiveAtomLaw : Measure ((ℝ × ℕ) × (ℕ → ℕ)) :=
  cond gammaPoissonAtomIntensity {ω | 0 < ω.1.2}

/-- Defining equation for `gammaPoissonActiveAtomLaw`. -/
theorem gammaPoissonActiveAtomLaw_def :
    gammaPoissonActiveAtomLaw = cond gammaPoissonAtomIntensity {ω | 0 < ω.1.2} := (rfl)

private lemma gammaPoissonAtomIntensity_eq_helpers :
    let _ : SigmaFinite unitGammaAtomLMeasure := sigmaFinite_unitGammaAtomLMeasure
    gammaPoissonAtomIntensity =
      (unitGammaAtomLMeasure ⊗ₘ poissonCountKernel (Real.toNNReal (Real.log 2))).prod
        (Measure.infinitePi fun _ : ℕ ↦ unitGammaMtpMeasure) := (rfl)

private lemma gammaPoissonAtomIntensity_active_mass :
    gammaPoissonAtomIntensity {ω | 0 < ω.1.2} = ENNReal.ofReal (Real.log (1 + Real.log 2)) := by
  let _ := sigmaFinite_unitGammaAtomLMeasure; let _ := prob_unitGammaMtpMeasure
  have hmP : MeasurableSet {p : ℝ × ℕ | 0 < p.2} :=
    measurable_snd (MeasurableSet.of_discrete (s := {n : ℕ | 0 < n}))
  have hlog2 := unitGamma_log_pos.1
  rw [gammaPoissonAtomIntensity_eq_helpers,
    show ({ω : (ℝ × ℕ) × (ℕ → ℕ) | 0 < ω.1.2} : Set _) = {p : ℝ × ℕ | 0 < p.2} ×ˢ .univ from
      Set.ext fun _ ↦ by simp,
    Measure.prod_prod, measure_univ, mul_one, Measure.compProd_apply hmP,
    ← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr unitGammaAtomLMeasure_compl_Ioi)]
  change ∫⁻ t in Ioi (0 : ℝ), poissonCountKernel (Real.toNNReal (Real.log 2)) t
      (Prod.mk t ⁻¹' {p | 0 < p.2}) ∂unitGammaAtomLMeasure = _
  rw [unitGammaAtomLMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_ggLevyDensity 0 1 1).ennreal_ofReal
    ((poissonCountKernel (Real.toNNReal (Real.log 2))).measurable_kernel_prodMk_left hmP)
    measurableSet_Ioi]
  have hcongr : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ggLevyDensity 0 1 1 t) *
        poissonCountKernel (Real.toNNReal (Real.log 2)) t (Prod.mk t ⁻¹' {p | 0 < p.2}) =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - Real.exp (-t * Real.log 2)) * ggLevyDensity 0 1 1 t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [poissonCountKernel_apply, show Prod.mk t ⁻¹' {p : ℝ × ℕ | 0 < p.2} = ({0} : Set ℕ)ᶜ from
          Set.ext fun _ ↦ by simp [Nat.pos_iff_ne_zero],
        measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
        poissonMeasure_singleton, NNReal.coe_mul, Real.coe_toNNReal _ hlog2.le,
        Real.coe_toNNReal t ht.le]
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (ggLevyDensity_nonneg zero_lt_one zero_le_one t),
        mul_comm (Real.log 2) t, neg_mul, mul_comm]
  simp only [Pi.mul_apply]; rw [hcongr, ← ofReal_setIntegral measurableSet_Ioi
    (integrableOn_one_sub_exp_mul_ggLevyDensity zero_lt_one zero_le_one (fun _ ↦ zero_lt_one)
      hlog2.le)
    (fun t ht ↦ mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.out])))
      (ggLevyDensity_nonneg zero_lt_one zero_le_one t)),
    integral_one_sub_exp_mul_ggLevyDensity zero_lt_one zero_le_one (fun _ ↦ zero_lt_one) hlog2.le,
    ggLaplaceExponent_zero, one_mul, div_one]

/-- `gammaPoissonActiveAtomLaw` is a probability measure. -/
instance isProbabilityMeasure_gammaPoissonActiveAtomLaw :
    IsProbabilityMeasure gammaPoissonActiveAtomLaw := by
  rw [gammaPoissonActiveAtomLaw_def]
  exact cond_isProbabilityMeasure_of_finite
    (gammaPoissonAtomIntensity_active_mass ▸ ENNReal.ofReal_ne_zero_iff.mpr unitGamma_log_pos.2.2)
    (gammaPoissonAtomIntensity_active_mass ▸ ENNReal.ofReal_ne_top)

private lemma gammaPoisson_compProd_singleton (B : Set ℝ) (hB : MeasurableSet B)
    {n : ℕ} (hn : 1 ≤ n) :
    let _ : SigmaFinite unitGammaAtomLMeasure := sigmaFinite_unitGammaAtomLMeasure
    (unitGammaAtomLMeasure ⊗ₘ poissonCountKernel (Real.toNNReal (Real.log 2))) (B ×ˢ {n}) =
      ENNReal.ofReal ((Real.log 2) ^ n / ((n : ℝ) * (1 + Real.log 2) ^ n)) *
        gammaMeasure (n : ℝ) (1 + Real.log 2) B := by
  intro _; obtain ⟨hlog2, hrate, _⟩ := unitGamma_log_pos
  have hsec (t : ℝ) : poissonCountKernel (Real.toNNReal (Real.log 2)) t
      (Prod.mk t ⁻¹' (B ×ˢ ({n} : Set ℕ))) =
      B.indicator (fun u ↦ poissonMeasure (Real.toNNReal (Real.log 2) * u.toNNReal) {n}) t := by
    by_cases ht : t ∈ B
    · rw [indicator_of_mem ht, poissonCountKernel_apply]; congr 1; ext m; simp [ht]
    · rw [indicator_of_notMem ht, show Prod.mk t ⁻¹' (B ×ˢ ({n} : Set ℕ)) = ∅ by ext; simp [ht],
        measure_empty]
  have hmPois : Measurable fun t : ℝ ↦
      poissonMeasure (Real.toNNReal (Real.log 2) * t.toNNReal) {n} :=
    ((Measure.measurable_coe (measurableSet_singleton n)).comp
      TauCeti.Probability.measurable_poissonMeasure).comp
      (measurable_const.mul measurable_real_toNNReal)
  rw [Measure.compProd_apply (hB.prod (measurableSet_singleton n))]
  simp_rw [hsec]; rw [lintegral_indicator hB]
  have hres : unitGammaAtomLMeasure.restrict B = unitGammaAtomLMeasure.restrict (B ∩ Ioi 0) := by
    conv_lhs =>
      rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr unitGammaAtomLMeasure_compl_Ioi)]
    rw [Measure.restrict_restrict hB]
  rw [hres, unitGammaAtomLMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_ggLevyDensity 0 1 1).ennreal_ofReal hmPois (hB.inter measurableSet_Ioi),
    gammaMeasure_eq_withDensity_restrict_Ioi, withDensity_apply _ hB,
    Measure.restrict_restrict hB]
  simp_rw [gammaPDF]
  rw [← lintegral_const_mul _ ((measurable_gammaPDFReal (n : ℝ) (1 + Real.log 2)).ennreal_ofReal)]
  refine setLIntegral_congr_fun (hB.inter measurableSet_Ioi) fun t ⟨_, ht⟩ ↦ ?_
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hGn : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hn]; ring,
      Real.Gamma_nat_eq_factorial]
  have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hn0).symm
  have ht_pow : t ^ n * t⁻¹ = t ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_natCast t n, ← Real.rpow_neg_one t, ← Real.rpow_add ht, sub_eq_add_neg]
  have hexp : Real.exp (-t) * Real.exp (-(Real.log 2 * t)) =
      Real.exp (-((1 + Real.log 2) * t)) := by rw [← Real.exp_add]; congr 1; ring
  have hmR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hfp : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  simp only [Pi.mul_apply, ggLevyDensity_of_pos 0 1 1 ht, poissonMeasure_singleton,
    NNReal.coe_mul, Real.coe_toNNReal _ hlog2.le, Real.coe_toNNReal t ht.le,
    sub_zero, neg_zero, zero_sub, Real.Gamma_one, div_one, Real.rpow_neg_one, neg_one_mul]
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_one (inv_nonneg.mpr ht.le))
      (Real.exp_nonneg _)), ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hlog2.le n)
      (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hrate.le n))),
    gammaPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd ht.le h, Real.rpow_natCast, hGn]
  congr 1; rw [mul_pow, hfac_n, one_mul]
  calc t⁻¹ * Real.exp (-t) * (Real.exp (-(Real.log 2 * t)) * ((Real.log 2) ^ n * t ^ n) /
          ((n : ℝ) * ((n - 1).factorial : ℝ)))
      = (Real.log 2) ^ n / ((n : ℝ) * ((n - 1).factorial : ℝ)) *
          ((t ^ n * t⁻¹) * (Real.exp (-t) * Real.exp (-(Real.log 2 * t)))) := by ring
    _ = _ := by rw [ht_pow, hexp]; field_simp [hmR, hfp, hrate.ne']

private lemma unitGammaMtpMeasure_singleton_of_pos {k : ℕ} (hk : 1 ≤ k) :
    unitGammaMtpMeasure {k} = ENNReal.ofReal (1 / ((k : ℝ) * 2 ^ k * Real.log 2)) := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  rw [unitGammaMtpMeasure, mtpUnivariateMeasure_gg_singleton zero_lt_one zero_lt_one zero_le_one
      zero_lt_one (fun _ ↦ zero_lt_one) k,
    ggMtpPMF_zero_eq_logarithmicSeries zero_lt_one zero_lt_one k,
    logarithmicSeriesWeightReal_eq_div,
    show (1 : ℝ) - 1 / (1 + 1) = 2⁻¹ by norm_num, Real.log_inv, neg_neg,
    show (1 : ℝ) / (1 + 1) = 2⁻¹ by norm_num, inv_pow]
  congr 1; field_simp

private lemma gammaPoissonAtomIntensity_branch (B : Set ℝ) (hB : MeasurableSet B) :
    gammaPoissonAtomIntensity {ω | ω.1.1 ∈ B ∧ ω.1.2 = 1 ∧ ω.2 0 = 2} =
      ENNReal.ofReal (1 / (8 * (1 + Real.log 2))) * gammaMeasure 1 (1 + Real.log 2) B ∧
    gammaPoissonAtomIntensity {ω | ω.1.1 ∈ B ∧ ω.1.2 = 2 ∧ ω.2 0 = 1 ∧ ω.2 1 = 1} =
      ENNReal.ofReal (1 / (8 * (1 + Real.log 2) ^ 2)) * gammaMeasure 2 (1 + Real.log 2) B := by
  let _ := sigmaFinite_unitGammaAtomLMeasure; let _ := prob_unitGammaMtpMeasure
  obtain ⟨hlog2, hrate, _⟩ := unitGamma_log_pos
  rw [gammaPoissonAtomIntensity_eq_helpers]; constructor
  · rw [show ({ω : (ℝ × ℕ) × (ℕ → ℕ) | ω.1.1 ∈ B ∧ ω.1.2 = 1 ∧ ω.2 0 = 2}) =
        (B ×ˢ ({1} : Set ℕ)) ×ˢ Set.pi ({0} : Finset ℕ) (fun _ ↦ ({2} : Set ℕ)) from
          Set.ext fun _ ↦ by simp [and_assoc],
      Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ unitGammaMtpMeasure)
        (fun _ _ ↦ measurableSet_singleton 2), Finset.prod_singleton,
      unitGammaMtpMeasure_singleton_of_pos (by decide),
      gammaPoisson_compProd_singleton B hB le_rfl,
      mul_right_comm _ _ (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), Nat.cast_one,
      pow_one, pow_one, one_mul]
    congr 2; field_simp [hlog2.ne', hrate.ne']; ring
  · rw [show ({ω : (ℝ × ℕ) × (ℕ → ℕ) | ω.1.1 ∈ B ∧ ω.1.2 = 2 ∧ ω.2 0 = 1 ∧ ω.2 1 = 1}) =
        (B ×ˢ ({2} : Set ℕ)) ×ˢ Set.pi ({0, 1} : Finset ℕ) (fun _ ↦ ({1} : Set ℕ)) from
          Set.ext fun _ ↦ by simp [and_assoc],
      Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ unitGammaMtpMeasure)
        (fun _ _ ↦ measurableSet_singleton 1), Finset.prod_pair (by decide : (0 : ℕ) ≠ 1),
      unitGammaMtpMeasure_singleton_of_pos le_rfl, ← ENNReal.ofReal_mul (by positivity),
      gammaPoisson_compProd_singleton B hB (by decide : 1 ≤ 2),
      mul_right_comm _ (gammaMeasure (2 : ℕ) (1 + Real.log 2) B),
      ← ENNReal.ofReal_mul (by positivity), Nat.cast_ofNat]
    congr 2; field_simp [hlog2.ne', hrate.ne']; ring

private lemma measurableSet_collapsed_two (B : Set ℝ) (hB : MeasurableSet B) :
    MeasurableSet {ω : (ℝ × ℕ) × (ℕ → ℕ) |
      ω.1.1 ∈ B ∧ ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2} := by
  rw [show {ω : (ℝ × ℕ) × (ℕ → ℕ) | ω.1.1 ∈ B ∧ ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2} =
      ((Prod.fst ∘ Prod.fst) ⁻¹' B) ∩ ⋃ n : ℕ, ((Prod.snd ∘ Prod.fst) ⁻¹' {n}) ∩
        ((fun ω : (ℝ × ℕ) × (ℕ → ℕ) ↦ ∑ l ∈ Finset.range n, ω.2 l) ⁻¹' {2}) from
      Set.ext fun _ ↦ by simp]
  refine ((measurable_fst.comp measurable_fst) hB).inter (.iUnion fun n ↦
    ((measurable_snd.comp measurable_fst) (measurableSet_singleton n)).inter
      ((Finset.measurable_sum _ fun l _ ↦
        (measurable_pi_apply l).comp measurable_snd) (measurableSet_singleton 2)))

private lemma gammaPoissonAtomIntensity_collapsed_two (B : Set ℝ) (hB : MeasurableSet B) :
    gammaPoissonAtomIntensity {ω | ω.1.1 ∈ B ∧ ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2} =
      ENNReal.ofReal (1 / (8 * (1 + Real.log 2))) * gammaMeasure 1 (1 + Real.log 2) B +
        ENNReal.ofReal (1 / (8 * (1 + Real.log 2) ^ 2)) * gammaMeasure 2 (1 + Real.log 2) B := by
  let _ := sigmaFinite_unitGammaAtomLMeasure; let _ := prob_unitGammaMtpMeasure
  let S₁ : Set ((ℝ × ℕ) × (ℕ → ℕ)) := {ω | ω.1.1 ∈ B ∧ ω.1.2 = 1 ∧ ω.2 0 = 2}
  let S₂ : Set ((ℝ × ℕ) × (ℕ → ℕ)) := {ω | ω.1.1 ∈ B ∧ ω.1.2 = 2 ∧ ω.2 0 = 1 ∧ ω.2 1 = 1}
  let N₀ : Set ((ℝ × ℕ) × (ℕ → ℕ)) := ⋃ l : ℕ, {ω | ω.2 l = 0}
  have hmS₂ : MeasurableSet S₂ := ((measurable_fst.comp measurable_fst) hB).inter
    (((measurable_snd.comp measurable_fst) (measurableSet_singleton 2)).inter
      ((((measurable_pi_apply 0).comp measurable_snd) (measurableSet_singleton 1)).inter
        (((measurable_pi_apply 1).comp measurable_snd) (measurableSet_singleton 1))))
  have hN₀_null : gammaPoissonAtomIntensity N₀ = 0 :=
    measure_iUnion_null_iff.mpr fun l ↦ by
      rw [gammaPoissonAtomIntensity_eq_helpers, show ({ω : (ℝ × ℕ) × (ℕ → ℕ) | ω.2 l = 0}) =
          .univ ×ˢ Set.pi ({l} : Finset ℕ) (fun _ ↦ ({0} : Set ℕ)) from Set.ext fun _ ↦ by simp,
        Measure.prod_prod, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ unitGammaMtpMeasure)
          (fun _ _ ↦ measurableSet_singleton 0), Finset.prod_singleton, unitGammaMtpMeasure,
        mtpUnivariateMeasure_singleton_zero, mul_zero]
  have hsub1 : S₁ ∪ S₂ ⊆ {ω | ω.1.1 ∈ B ∧ ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2} ∪ N₀ := by
    rintro ω (⟨hBω, hn, hx⟩ | ⟨hBω, hn, hx0, hx1⟩)
    · exact .inl ⟨hBω, by simp [hn, hx]⟩
    · exact .inl ⟨hBω, by simp [hn, Finset.sum_range_succ, hx0, hx1]⟩
  have hsub2 : {ω | ω.1.1 ∈ B ∧ ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2} ⊆ (S₁ ∪ S₂) ∪ N₀ := by
    intro ω ⟨hBω, hsum⟩
    by_cases hz : ∃ l, ω.2 l = 0
    · exact .inr (mem_iUnion.mpr hz)
    · push Not at hz; have hpos l := Nat.one_le_iff_ne_zero.mpr (hz l)
      match hn : ω.1.2 with
      | 0 => simp [hn] at hsum
      | 1 => simp only [hn, Finset.sum_range_one] at hsum; exact .inl (.inl ⟨hBω, hn, hsum⟩)
      | 2 =>
        simp only [hn, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          zero_add] at hsum
        have h0 := hpos 0; have h1 := hpos 1; exact .inl (.inr ⟨hBω, hn, by omega, by omega⟩)
      | n + 3 =>
        have hge := (by simp : n + 3 = ∑ _ ∈ Finset.range (n + 3), 1).trans_le
          (Finset.sum_le_sum fun l _ ↦ hpos l)
        rw [hn] at hsum; linarith
  have hle1 : gammaPoissonAtomIntensity {ω | ω.1.1 ∈ B ∧ ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2} ≤
      gammaPoissonAtomIntensity (S₁ ∪ S₂) :=
    (measure_mono hsub2).trans ((measure_union_le _ _).trans_eq (by rw [hN₀_null, add_zero]))
  have hle2 : gammaPoissonAtomIntensity (S₁ ∪ S₂) ≤
      gammaPoissonAtomIntensity {ω | ω.1.1 ∈ B ∧ ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2} :=
    (measure_mono hsub1).trans ((measure_union_le _ _).trans_eq (by rw [hN₀_null, add_zero]))
  rw [le_antisymm hle1 hle2,
    measure_union (Set.disjoint_left.mpr fun ω h1 h2 ↦ by linarith [h1.2.1, h2.2.1]) hmS₂,
    (gammaPoissonAtomIntensity_branch B hB).1, (gammaPoissonAtomIntensity_branch B hB).2]

/-- Under `gammaPoissonActiveAtomLaw`, a collapsed total count of `2` arises with positive
probability from both `(N₁ = 1, X̃₀ = 2)` and `(N₁ = 2, X̃₀ = 1, X̃₁ = 1)`. -/
theorem collapsed_atom_count_two_branches_pos :
    0 < gammaPoissonActiveAtomLaw {ω | ω.1.2 = 1 ∧ ω.2 0 = 2} ∧
      0 < gammaPoissonActiveAtomLaw {ω | ω.1.2 = 2 ∧ ω.2 0 = 1 ∧ ω.2 1 = 1} := by
  obtain ⟨_, hrate, hlog_pos⟩ := unitGamma_log_pos
  let _ := isProbabilityMeasure_gammaMeasure zero_lt_one hrate
  let _ := isProbabilityMeasure_gammaMeasure two_pos hrate
  have hmAct : MeasurableSet {ω : (ℝ × ℕ) × (ℕ → ℕ) | 0 < ω.1.2} :=
    (measurable_snd.comp measurable_fst) (MeasurableSet.of_discrete (s := {n : ℕ | 0 < n}))
  have hb := gammaPoissonAtomIntensity_branch .univ .univ
  constructor <;> rw [gammaPoissonActiveAtomLaw_def, cond_apply hmAct,
      gammaPoissonAtomIntensity_active_mass]
  · rw [show ({ω : (ℝ × ℕ) × (ℕ → ℕ) | 0 < ω.1.2} ∩ {ω | ω.1.2 = 1 ∧ ω.2 0 = 2}) =
        {ω | ω.1.1 ∈ (Set.univ : Set ℝ) ∧ ω.1.2 = 1 ∧ ω.2 0 = 2} from Set.ext fun ω ↦
          ⟨fun h ↦ ⟨trivial, h.2⟩, fun h ↦ ⟨show 0 < ω.1.2 by rw [h.2.1]; decide, h.2⟩⟩,
      hb.1, measure_univ, mul_one, ← ENNReal.ofReal_inv_of_pos hlog_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hlog_pos.le), ENNReal.ofReal_pos]; positivity
  · rw [show ({ω : (ℝ × ℕ) × (ℕ → ℕ) | 0 < ω.1.2} ∩
          {ω | ω.1.2 = 2 ∧ ω.2 0 = 1 ∧ ω.2 1 = 1}) =
        {ω | ω.1.1 ∈ (Set.univ : Set ℝ) ∧ ω.1.2 = 2 ∧ ω.2 0 = 1 ∧ ω.2 1 = 1} from
          Set.ext fun ω ↦ ⟨fun h ↦ ⟨trivial, h.2⟩,
            fun h ↦ ⟨show 0 < ω.1.2 by rw [h.2.1]; decide, h.2⟩⟩,
      hb.2, measure_univ, mul_one, ← ENNReal.ofReal_inv_of_pos hlog_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hlog_pos.le), ENNReal.ofReal_pos]; positivity

/-- Conditioning `gammaPoissonActiveAtomLaw` on `{ω | ∑ l ∈ range ω.1.2, ω.2 l = 2}` gives a
strict two-component Gamma mixture `w₁ • Γ(1, 1 + log 2) + w₂ • Γ(2, 1 + log 2)`, unequal to
`gammaMeasure n (1 + Real.log 2)` for every `n ≥ 1`. -/
theorem collapsed_atom_count_two_posterior_not_single_gamma :
    let w₁ : ℝ := (1 + Real.log 2) / (2 + Real.log 2)
    let w₂ : ℝ := 1 / (2 + Real.log 2)
    let μ_post : Measure ℝ :=
      (cond gammaPoissonActiveAtomLaw
        {ω | ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2}).map (Prod.fst ∘ Prod.fst)
    0 < w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧
      μ_post = ENNReal.ofReal w₁ • gammaMeasure 1 (1 + Real.log 2) +
        ENNReal.ofReal w₂ • gammaMeasure 2 (1 + Real.log 2) ∧
      ∀ n : ℕ, 1 ≤ n → μ_post ≠ gammaMeasure (n : ℝ) (1 + Real.log 2) := by
  intro w₁ w₂ μ_post; obtain ⟨_, hrate, hlog_pos⟩ := unitGamma_log_pos
  have hden : 0 < 2 + Real.log 2 := by linarith
  have hw1 : 0 < w₁ := div_pos hrate hden; have hw2 : 0 < w₂ := div_pos zero_lt_one hden
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hden.ne']; ring
  let _ := isProbabilityMeasure_gammaMeasure zero_lt_one hrate
  let _ := isProbabilityMeasure_gammaMeasure two_pos hrate
  have hμ_eq : μ_post = ENNReal.ofReal w₁ • gammaMeasure 1 (1 + Real.log 2) +
      ENNReal.ofReal w₂ • gammaMeasure 2 (1 + Real.log 2) := by
    let E : Set ((ℝ × ℕ) × (ℕ → ℕ)) := {ω | ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2}
    have hmE : MeasurableSet E := by
      simpa only [E, mem_univ, true_and] using measurableSet_collapsed_two .univ .univ
    have hmAct : MeasurableSet {ω : (ℝ × ℕ) × (ℕ → ℕ) | 0 < ω.1.2} :=
      (measurable_snd.comp measurable_fst) (MeasurableSet.of_discrete (s := {n : ℕ | 0 < n}))
    have hE_sub : E ⊆ {ω | 0 < ω.1.2} := fun ω hω ↦ by
      by_contra hle; simp [E, Nat.eq_zero_of_not_pos hle] at hω
    have hA0 : gammaPoissonAtomIntensity {ω | 0 < ω.1.2} ≠ 0 :=
      gammaPoissonAtomIntensity_active_mass ▸ ENNReal.ofReal_ne_zero_iff.mpr hlog_pos
    have hAtop : gammaPoissonAtomIntensity {ω | 0 < ω.1.2} ≠ ∞ :=
      gammaPoissonAtomIntensity_active_mass ▸ ENNReal.ofReal_ne_top
    have hc_tot : 0 < 1 / (8 * (1 + Real.log 2)) + 1 / (8 * (1 + Real.log 2) ^ 2) := by positivity
    have hE_mass : gammaPoissonAtomIntensity E =
        ENNReal.ofReal (1 / (8 * (1 + Real.log 2)) + 1 / (8 * (1 + Real.log 2) ^ 2)) := by
      have h := gammaPoissonAtomIntensity_collapsed_two .univ .univ
      simp only [mem_univ, true_and, measure_univ, mul_one] at h
      rw [show E = {ω | ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2} from rfl, h,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hEtop : gammaPoissonAtomIntensity E ≠ ∞ := hE_mass ▸ ENNReal.ofReal_ne_top
    ext B hB
    have hcond_eq (S : Set _) (hS : S ⊆ {ω | 0 < ω.1.2}) : gammaPoissonActiveAtomLaw S =
        (gammaPoissonAtomIntensity {ω | 0 < ω.1.2})⁻¹ * gammaPoissonAtomIntensity S := by
      rw [gammaPoissonActiveAtomLaw_def, cond_apply hmAct, Set.inter_eq_right.mpr hS]
    rw [show μ_post = _ from rfl, Measure.map_apply (measurable_fst.comp measurable_fst) hB,
      cond_apply hmE, hcond_eq E hE_sub,
      hcond_eq (E ∩ (Prod.fst ∘ Prod.fst) ⁻¹' B) (inter_subset_left.trans hE_sub),
      ENNReal.mul_inv (Or.inr hEtop) (Or.inl (ENNReal.inv_ne_top.mpr hA0)), inv_inv,
      mul_assoc, mul_left_comm (gammaPoissonAtomIntensity E)⁻¹,
      ← mul_assoc (gammaPoissonAtomIntensity {ω | 0 < ω.1.2}),
      ENNReal.mul_inv_cancel hA0 hAtop, one_mul, hE_mass, ← ENNReal.ofReal_inv_of_pos hc_tot,
      show E ∩ (Prod.fst ∘ Prod.fst) ⁻¹' B =
        {ω | ω.1.1 ∈ B ∧ ∑ l ∈ Finset.range ω.1.2, ω.2 l = 2} from Set.ext fun _ ↦ by
          simp [E, and_comm],
      gammaPoissonAtomIntensity_collapsed_two B hB, add_apply, smul_apply, smul_eq_mul,
      smul_apply, smul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_tot.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_tot.le)]
    congr 2
    · congr 1; dsimp [w₁]; field_simp [hrate.ne', hden.ne', hc_tot.ne']; ring
    · congr 1; dsimp [w₂]; field_simp [hrate.ne', hden.ne', hc_tot.ne']; ring
  refine ⟨hw1, hw2, hw_sum, hμ_eq, fun n hn heq ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hint1 : Integrable (fun t : ℝ ↦ t) (gammaMeasure 1 (1 + Real.log 2)) := by
    simpa only [pow_one] using integrable_pow_gammaMeasure zero_lt_one hrate 1
  have hint2 : Integrable (fun t : ℝ ↦ t) (gammaMeasure 2 (1 + Real.log 2)) := by
    simpa only [pow_one] using integrable_pow_gammaMeasure two_pos hrate 1
  have hmean_mix : ∫ t, t ∂μ_post = (1 + w₂) / (1 + Real.log 2) := by
    rw [hμ_eq, integral_add_measure (hint1.smul_measure ENNReal.ofReal_ne_top)
        (hint2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hw1.le,
      ENNReal.toReal_ofReal hw2.le, smul_eq_mul, smul_eq_mul,
      integral_id_gammaMeasure zero_lt_one hrate, integral_id_gammaMeasure two_pos hrate]
    linear_combination (1 / (1 + Real.log 2)) * hw_sum
  have hn_eq : (n : ℝ) = 1 + w₂ := (div_left_inj₀ hrate.ne').mp
    ((by rw [heq, integral_id_gammaMeasure hn_pos hrate] :
      ∫ t, t ∂μ_post = (n : ℝ) / (1 + Real.log 2)).symm.trans hmean_mix)
  have hw2_lt1 : w₂ < 1 := by linarith
  have hn_gt1 : 1 < n := by exact_mod_cast (by linarith : (1 : ℝ) < (n : ℝ))
  have hn_lt2 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < (2 : ℝ))
  omega

end Papers.arxiv_2103_11407
