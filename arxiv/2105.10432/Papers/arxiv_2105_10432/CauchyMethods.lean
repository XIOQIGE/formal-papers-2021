module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Petr N. Vabishchevich, "Some methods for solving equations
with an operator function and applications for problems with a fractional power
of an operator", arXiv:2105.10432 (2021-05-21), https://arxiv.org/abs/2105.10432.
Original paper copyright (c) 2021 Petr N. Vabishchevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_10432.IntegralRepresentations
public import Papers.arxiv_2105_10432.RationalAndExpSums

/-!
# Auxiliary Evolutionary Cauchy Problems for Fractional Operator Powers

Formalization of Section 5 (``–``) of `arXiv:2105.10432v1`: auxiliary
evolutionary Cauchy problems derived from the integral representations of $A^{-\alpha}$ for a
strictly positive self-adjoint operator $A$ on a finite-dimensional real Hilbert space, covering
rational, exponential-sum (ES), and exponential-product (EP) Cauchy methods, existence,
uniqueness, asymptotic limits, and discrete time-stepping equivalence.

## Main declarations

- Section 5.1 (Rational Cauchy methods): `balakrishnanCauchy`, `balakrishnanCauchy_def`,
  `balakrishnanCauchy_zero`, `tendsto_balakrishnanCauchy`, `hasDerivAt_balakrishnanCauchy`,
  `balakrishnanCauchy_ode`, `eq_balakrishnanCauchy_of_ode`, `integrableOn_balakrishnan_desing`,
  `rpow_neg_eq_balakrishnan_desing`, `balakrishnanDesingCauchy`, `balakrishnanDesingCauchy_def`,
  `balakrishnanDesingCauchy_zero`, `tendsto_balakrishnanDesingCauchy`,
  `hasDerivAt_balakrishnanDesingCauchy`, `hasDerivWithinAt_balakrishnanDesingCauchy_zero`,
  `balakrishnanDesingCauchy_ode`, `eq_balakrishnanDesingCauchy_of_ode`,
  `balakrishnanDesing_midpoint_eq_rationalApproxOp`, `smoothBalakrishnanCauchy`,
  `smoothBalakrishnanCauchy_def`, `smoothBalakrishnanCauchy_zero`, `smoothBalakrishnanCauchy_one`,
  `hasDerivWithinAt_smoothBalakrishnanCauchy`, `hasDerivAt_smoothBalakrishnanCauchy`,
  `smoothBalakrishnanCauchy_ode`, `eq_smoothBalakrishnanCauchy_of_ode`.
- Section 5.2 (ES Cauchy methods): `semigroupCauchy`, `semigroupCauchy_def`,
  `semigroupCauchy_zero`, `tendsto_semigroupCauchy`, `hasDerivAt_semigroupCauchy`,
  `semigroupCauchy_system`, `eq_semigroupCauchy_of_system`, `shiftedSemigroupCauchy`,
  `shiftedSemigroupCauchy_def`, `shiftedSemigroupCauchy_zero`,
  `shiftedSemigroupCauchy_eq_semigroupCauchy`, `tendsto_shiftedSemigroupCauchy`,
  `shiftedSemigroupCauchy_system`, `eq_shiftedSemigroupCauchy_of_system`,
  `semigroup_partial_discretization_eq_expSumOp`, `integrableOn_semigroup_power`,
  `rpow_neg_eq_semigroup_power`, `semigroupPowerCauchy`, `semigroupPowerCauchy_def`,
  `semigroupPowerCauchy_zero`, `tendsto_semigroupPowerCauchy`, `hasDerivAt_semigroupPowerCauchy`,
  `hasDerivWithinAt_semigroupPowerCauchy_zero`, `hasDerivAt_deriv_semigroupPowerCauchy`,
  `semigroupPowerCauchy_second_order_ode`, `eq_semigroupPowerCauchy_of_ode`.
- Section 5.3 (EP Cauchy method): `epCauchy`, `epCauchy_def`, `epCauchy_zero`, `epCauchy_one`,
  `hasDerivWithinAt_epCauchy`, `hasDerivAt_epCauchy`, `epCauchy_ode`, `eq_epCauchy_of_ode`.

## Source correspondence

`apprOper.tex` (Section 5, `arXiv:2105.10432v1`):
- ``–``: `balakrishnanCauchy`, `balakrishnanCauchy_zero`,
  `tendsto_balakrishnanCauchy`, `balakrishnanCauchy_ode`, `eq_balakrishnanCauchy_of_ode`.
- Repaired ``–``: `integrableOn_balakrishnan_desing`,
  `rpow_neg_eq_balakrishnan_desing`, `balakrishnanDesingCauchy`, `balakrishnanDesingCauchy_ode`,
  `eq_balakrishnanDesingCauchy_of_ode`.
- Lines 673–685 (from ``): `smoothBalakrishnanCauchy`, `smoothBalakrishnanCauchy_zero`,
  `smoothBalakrishnanCauchy_one`, `smoothBalakrishnanCauchy_ode`,
  `eq_smoothBalakrishnanCauchy_of_ode`.
- Repaired ``: `balakrishnanDesing_midpoint_eq_rationalApproxOp`.
- ``–``: `semigroupCauchy`, `semigroupCauchy_zero`,
  `tendsto_semigroupCauchy`, `semigroupCauchy_system`, `eq_semigroupCauchy_of_system`.
- Lines 726–737: `shiftedSemigroupCauchy`, `shiftedSemigroupCauchy_zero`,
  `tendsto_shiftedSemigroupCauchy`, `shiftedSemigroupCauchy_system`,
  `eq_shiftedSemigroupCauchy_of_system`.
- Lines 742–752: `semigroup_partial_discretization_eq_expSumOp`.
- Lines 757–759 & ``–``: `integrableOn_semigroup_power`,
  `rpow_neg_eq_semigroup_power`, `semigroupPowerCauchy`, `hasDerivAt_semigroupPowerCauchy`,
  `hasDerivWithinAt_semigroupPowerCauchy_zero`, `semigroupPowerCauchy_second_order_ode`,
  `eq_semigroupPowerCauchy_of_ode`.
- ``–``: `epCauchy`, `epCauchy_zero`, `epCauchy_one`, `epCauchy_ode`,
  `eq_epCauchy_of_ode`.

## Formalization Notes

- ``–`` (lines 664–701): the source prints the substitution
  $t \to t^{1+\alpha}$, yielding exponent $1/(1+\alpha) < 1$ and prefactor $\sin(\alpha\pi)/\pi$,
  under which `` is non-integrable and ``–`` diverge as $t \to
  \infty$; the sharp repair uses $t \to t^{1/(1-\alpha)}$, exponent $1/(1-\alpha)$, and prefactor
  $\sin(\alpha\pi)/((1-\alpha)\pi)$.
- `` (line 772): the factor $\alpha^{-1}$ is omitted in front of
  $t^{(1-\alpha)/\alpha} A \frac{dv}{dt}$; the sharp second-order ODE is
  $v'' + \alpha^{-1} t^{(1-\alpha)/\alpha} A v' = 0$.
- `` (line 791): the leading coefficient prints $\theta$ instead of $t$ in
  $(\theta(A - \delta I) + \delta I) \frac{dv}{dt} + \alpha(A - \delta I) v = 0$; the sharp
  equation uses $t$.
- Lines 752 and 755 cite `` where the semigroup representation `` is meant.
-/

@[expose] public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_10432

section Helpers

private lemma constant_on_Ici_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_deriv : ∀ t : ℝ, 0 < t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · have hconst : ∀ ε ∈ Set.Ioo 0 t, f t = f ε := fun ε hε ↦
      constant_of_has_deriv_right_zero
        (hf_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hε.1.le)))
        (fun s hs ↦ (hf_deriv s (hε.1.trans_le hs.1)).hasDerivWithinAt) t
        (Set.right_mem_Icc.mpr hε.2.le)
    have hlim_const : Tendsto f (𝓝[>] 0) (𝓝 (f t)) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos) hconst)
    have hlim_zero : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hf_cont 0 Set.self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    exact tendsto_nhds_unique hlim_const hlim_zero

private lemma constant_on_Icc_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : ℝ} (hb : 0 < b) {f : ℝ → E} (hf_cont : ContinuousOn f (Set.Icc 0 b))
    (hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) b, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) b) :
    f t = f 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · have hconst : ∀ ε ∈ Set.Ioo 0 t, f t = f ε := fun ε hε ↦
      constant_of_has_deriv_right_zero (hf_cont.mono (Set.Icc_subset_Icc hε.1.le ht.2))
        (fun s hs ↦ (hf_deriv s ⟨hε.1.trans_le hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
        t (Set.right_mem_Icc.mpr hε.2.le)
    have hlim_const : Tendsto f (𝓝[>] 0) (𝓝 (f t)) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_pos) hconst)
    have hlim_zero : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hf_cont 0 (Set.left_mem_Icc.mpr hb.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_nhdsGT_iff_exists_Ioo_subset.mpr
          ⟨b, hb, Set.Ioo_subset_Icc_self⟩))
    exact tendsto_nhds_unique hlim_const hlim_zero

private lemma isUnit_smul_one_add_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {θ : ℝ} (hθ : 0 ≤ θ) : IsUnit (θ • (1 : H →L[ℝ] H) + A) := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · simpa using hsp.isUnit
  · exact ((IsStrictlyPositive.smul hθ_pos isStrictlyPositive_one).add_nonneg_real
      hsp.nonneg).isUnit

private lemma eq_on_Ici_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hg_cont : ContinuousOn g (Set.Ici 0)) (h0 : f 0 = g 0)
    (hderiv : ∀ t : ℝ, 0 < t → ∃ w, HasDerivAt f w t ∧ HasDerivAt g w t) :
    ∀ t : ℝ, 0 ≤ t → f t = g t := fun t ht ↦ by
  have hdiff : ∀ s : ℝ, 0 < s → HasDerivAt (fun u ↦ f u - g u) 0 s := fun s hs ↦ by
    obtain ⟨w, hf, hg⟩ := hderiv s hs
    have hsub : HasDerivAt (fun u ↦ f u - g u) (w - w) s := hf.sub hg
    rwa [sub_self] at hsub
  have heq0 : f t - g t = f 0 - g 0 :=
    constant_on_Ici_of_hasDerivAt_zero (hf_cont.sub hg_cont) hdiff ht
  rw [h0, sub_self] at heq0
  exact sub_eq_zero.mp heq0

private lemma eq_on_Icc_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) (h0 : f 0 = g 0)
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ w, HasDerivAt f w t ∧ HasDerivAt g w t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t := fun t ht ↦ by
  have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun u ↦ f u - g u) 0 s := fun s hs ↦ by
    obtain ⟨w, hf, hg⟩ := hderiv s hs
    have hsub : HasDerivAt (fun u ↦ f u - g u) (w - w) s := hf.sub hg
    rwa [sub_self] at hsub
  have heq0 : f t - g t = f 0 - g 0 :=
    constant_on_Icc_of_hasDerivAt_zero zero_lt_one (hf_cont.sub hg_cont) hdiff ht
  rw [h0, sub_self] at heq0
  exact sub_eq_zero.mp heq0

private lemma continuousWithinAt_smul_primitive_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (c : ℝ) (hf : IntervalIntegrable f volume 0 1) :
    ContinuousWithinAt (fun s : ℝ ↦ c • ∫ θ in (0 : ℝ)..s, f θ) (Set.Ici 0) 0 := by
  have hprim : ContinuousOn (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..s, f θ) (Set.Icc 0 1) := by
    simpa [min_eq_left zero_le_one] using intervalIntegral.continuousOn_primitive_interval' hf
      (Set.left_mem_Icc.mpr (min_le_max : min (0 : ℝ) 1 ≤ max 0 1))
  exact ((hprim 0 (Set.left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE zero_lt_one)).const_smul c

private lemma hasDerivWithinAt_smul_primitive_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (c : ℝ) (hf : ContinuousOn f (Set.Ici 0)) :
    HasDerivWithinAt (fun u : ℝ ↦ c • ∫ θ in (0 : ℝ)..u, f θ) (c • f 0) (Set.Ici 0) 0 :=
  (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici 0) (t := Set.Ioi 0)
    IntervalIntegrable.refl
    ((hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici 0).filter_mono
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
    ((hf 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))).const_smul c

private lemma hasDerivAt_smul_primitive_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (c : ℝ) (hf : ContinuousOn f (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ c • ∫ θ in (0 : ℝ)..u, f θ) (c • f t) t :=
  (intervalIntegral.integral_hasDerivAt_right
    ((hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
    ((hf.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    ((hf t ht.le).continuousAt (Ici_mem_nhds ht))).const_smul c

private lemma hasDerivAt_smul_primitive_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (c : ℝ) (hf : ContinuousOn f (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) (hint : IntervalIntegrable f volume 0 t) :
    HasDerivAt (fun u : ℝ ↦ c • ∫ θ in (0 : ℝ)..u, f θ) (c • f t) t :=
  (intervalIntegral.integral_hasDerivAt_right hint (hf.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hf.continuousAt (Ioi_mem_nhds ht))).const_smul c

private lemma tendsto_smul_primitive_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F : ℝ → H →L[ℝ] H}
    (hF : IntegrableOn F (Set.Ioi 0)) (c : ℝ) (φ : H) :
    Tendsto (fun t : ℝ ↦ c • ∫ θ in (0 : ℝ)..t, F θ φ) atTop
      (𝓝 ((c • ∫ θ in Set.Ioi (0 : ℝ), F θ) φ)) := by
  have hint : (∫ θ in Set.Ioi (0 : ℝ), F θ φ) = (∫ θ in Set.Ioi (0 : ℝ), F θ) φ :=
    (ContinuousLinearMap.apply ℝ H φ).integral_comp_comm hF
  rw [smul_apply, ← hint]
  exact (intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    ((ContinuousLinearMap.apply ℝ H φ).integrable_comp hF) tendsto_id).const_smul c

private lemma telescoping_eq_sum {E : Type*} [AddCommGroup E] {m : ℕ} {v : ℕ → E}
    (hv0 : v 0 = 0) {d : ℕ → E} (hstep : ∀ k < m, v (k + 1) - v k = d k) :
    v m = ∑ i : Fin m, d i.1 := by
  have h : ∀ k ≤ m, v k = ∑ i : Fin k, d i.1 := by
    intro k hk
    induction k with
    | zero => simp [hv0]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hk), ← hstep k (Nat.lt_of_succ_le hk)]
      abel
  exact h m le_rfl

private lemma exp_neg_smul_eq_real_mul_shifted {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (δ s : ℝ) (φ : H) :
    Real.exp (-(δ * s)) • NormedSpace.exp (-(s • (A - δ • (1 : H →L[ℝ] H)))) φ =
      NormedSpace.exp (-(s • A)) φ := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  have hsplit : -(s • A) =
      (-(δ * s)) • (1 : H →L[ℝ] H) + -(s • (A - δ • (1 : H →L[ℝ] H))) := by
    rw [smul_sub, smul_smul, neg_sub, mul_comm s δ]
    module
  have hcomm : Commute ((-(δ * s)) • (1 : H →L[ℝ] H)) (-(s • (A - δ • (1 : H →L[ℝ] H)))) :=
    (Commute.one_left _).smul_left _
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
    smul_mul_assoc, one_mul, smul_apply]

end Helpers

section Section5_Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variable-upper-limit Balakrishnan Cauchy function (``):
`v(t) = (sin(απ) / π) • ∫ θ in 0..t, θ^(-α) • (θ I + A)⁻¹ φ`. -/
noncomputable def balakrishnanCauchy (A : H →L[ℝ] H) (α : ℝ) (φ : H) (t : ℝ) : H :=
  (Real.sin (α * Real.pi) / Real.pi) •
    ∫ θ in (0 : ℝ)..t, (θ ^ (-α)) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A) φ

/-- Definitional expansion of `Papers.arxiv_2105_10432.balakrishnanCauchy`. -/
theorem balakrishnanCauchy_def (A : H →L[ℝ] H) (α : ℝ) (φ : H) (t : ℝ) :
    balakrishnanCauchy A α φ t =
      (Real.sin (α * Real.pi) / Real.pi) •
        ∫ θ in (0 : ℝ)..t, (θ ^ (-α)) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A) φ :=
  rfl

/-- Initial condition (``): `balakrishnanCauchy A α φ 0 = 0`. -/
@[simp, grind =]
theorem balakrishnanCauchy_zero (A : H →L[ℝ] H) (α : ℝ) (φ : H) :
    balakrishnanCauchy A α φ 0 = 0 := by
  rw [balakrishnanCauchy_def, intervalIntegral.integral_same, smul_zero]

/-- Repaired desingularized Balakrishnan Cauchy function (``):
`v(t) = (sin(απ) / ((1 - α)π)) • ∫ θ in 0..t, (θ^(1/(1-α)) I + A)⁻¹ φ`. -/
noncomputable def balakrishnanDesingCauchy (A : H →L[ℝ] H) (α : ℝ) (φ : H) (t : ℝ) : H :=
  (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) •
    ∫ θ in (0 : ℝ)..t, Ring.inverse ((θ ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) φ

/-- Definitional expansion of `Papers.arxiv_2105_10432.balakrishnanDesingCauchy`. -/
theorem balakrishnanDesingCauchy_def (A : H →L[ℝ] H) (α : ℝ) (φ : H) (t : ℝ) :
    balakrishnanDesingCauchy A α φ t =
      (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) •
        ∫ θ in (0 : ℝ)..t, Ring.inverse ((θ ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) φ :=
  rfl

/-- Initial condition (``) for `balakrishnanDesingCauchy`:
`balakrishnanDesingCauchy A α φ 0 = 0`. -/
@[simp, grind =]
theorem balakrishnanDesingCauchy_zero (A : H →L[ℝ] H) (α : ℝ) (φ : H) :
    balakrishnanDesingCauchy A α φ 0 = 0 := by
  rw [balakrishnanDesingCauchy_def, intervalIntegral.integral_same, smul_zero]

/-- Variable-upper-limit smooth bounded-interval Balakrishnan Cauchy function (lines 675–677). -/
noncomputable def smoothBalakrishnanCauchy (A : H →L[ℝ] H) (α κ : ℝ) (φ : H) (t : ℝ) : H :=
  (Real.sin (Real.pi * α) / ((1 - α) * Real.pi)) •
    ∫ η in (0 : ℝ)..t,
      ((1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) •
        Ring.inverse ((η ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - η) ^ (κ / α)) • A) φ

/-- Definitional expansion of `Papers.arxiv_2105_10432.smoothBalakrishnanCauchy`. -/
theorem smoothBalakrishnanCauchy_def (A : H →L[ℝ] H) (α κ : ℝ) (φ : H) (t : ℝ) :
    smoothBalakrishnanCauchy A α κ φ t =
      (Real.sin (Real.pi * α) / ((1 - α) * Real.pi)) •
        ∫ η in (0 : ℝ)..t,
          ((1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) •
            Ring.inverse
              ((η ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - η) ^ (κ / α)) • A) φ :=
  rfl

/-- Initial condition (``) for `smoothBalakrishnanCauchy`:
`smoothBalakrishnanCauchy A α κ φ 0 = 0`. -/
@[simp, grind =]
theorem smoothBalakrishnanCauchy_zero (A : H →L[ℝ] H) (α κ : ℝ) (φ : H) :
    smoothBalakrishnanCauchy A α κ φ 0 = 0 := by
  rw [smoothBalakrishnanCauchy_def, intervalIntegral.integral_same, smul_zero]

/-- Semigroup Cauchy function (``):
`v(t) = (Gamma α)⁻¹ • ∫ θ in 0..t, θ ^ (α - 1) • exp (-(θ • A)) φ`. -/
noncomputable def semigroupCauchy (A : H →L[ℝ] H) (α : ℝ) (φ : H) (t : ℝ) : H :=
  (Real.Gamma α)⁻¹ • ∫ θ in (0 : ℝ)..t, θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) φ

/-- Definitional expansion of `Papers.arxiv_2105_10432.semigroupCauchy`. -/
theorem semigroupCauchy_def (A : H →L[ℝ] H) (α : ℝ) (φ : H) (t : ℝ) :
    semigroupCauchy A α φ t =
      (Real.Gamma α)⁻¹ • ∫ θ in (0 : ℝ)..t, θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) φ :=
  rfl

/-- Initial condition (``): `semigroupCauchy A α φ 0 = 0`. -/
@[simp, grind =]
theorem semigroupCauchy_zero (A : H →L[ℝ] H) (α : ℝ) (φ : H) :
    semigroupCauchy A α φ 0 = 0 := by
  rw [semigroupCauchy_def, intervalIntegral.integral_same, smul_zero]

/-- Shifted semigroup Cauchy function (lines 726–729):
`v(t) = (Gamma α)⁻¹ • ∫ θ in 0..t, (θ^(α-1) * exp (-(δ * θ))) • exp (-(θ • (A - δ • 1))) φ`. -/
noncomputable def shiftedSemigroupCauchy (A : H →L[ℝ] H) (α δ : ℝ) (φ : H) (t : ℝ) : H :=
  (Real.Gamma α)⁻¹ •
    ∫ θ in (0 : ℝ)..t,
      (θ ^ (α - 1) * Real.exp (-(δ * θ))) •
        NormedSpace.exp (-(θ • (A - δ • (1 : H →L[ℝ] H)))) φ

/-- Definitional expansion of `Papers.arxiv_2105_10432.shiftedSemigroupCauchy`. -/
theorem shiftedSemigroupCauchy_def (A : H →L[ℝ] H) (α δ : ℝ) (φ : H) (t : ℝ) :
    shiftedSemigroupCauchy A α δ φ t =
      (Real.Gamma α)⁻¹ •
        ∫ θ in (0 : ℝ)..t,
          (θ ^ (α - 1) * Real.exp (-(δ * θ))) •
            NormedSpace.exp (-(θ • (A - δ • (1 : H →L[ℝ] H)))) φ :=
  rfl

/-- Initial condition for `shiftedSemigroupCauchy`: `shiftedSemigroupCauchy A α δ φ 0 = 0`. -/
@[simp, grind =]
theorem shiftedSemigroupCauchy_zero (A : H →L[ℝ] H) (α δ : ℝ) (φ : H) :
    shiftedSemigroupCauchy A α δ φ 0 = 0 := by
  rw [shiftedSemigroupCauchy_def, intervalIntegral.integral_same, smul_zero]

/-- Power-time semigroup Cauchy function (``):
`v(t) = (α * Gamma α)⁻¹ • ∫ θ in 0..t, exp (-((θ ^ (1 / α)) • A)) φ`. -/
noncomputable def semigroupPowerCauchy (A : H →L[ℝ] H) (α : ℝ) (φ : H) (t : ℝ) : H :=
  (α * Real.Gamma α)⁻¹ •
    ∫ θ in (0 : ℝ)..t, NormedSpace.exp (-((θ ^ (1 / α)) • A)) φ

/-- Definitional expansion of `Papers.arxiv_2105_10432.semigroupPowerCauchy`. -/
theorem semigroupPowerCauchy_def (A : H →L[ℝ] H) (α : ℝ) (φ : H) (t : ℝ) :
    semigroupPowerCauchy A α φ t =
      (α * Real.Gamma α)⁻¹ •
        ∫ θ in (0 : ℝ)..t, NormedSpace.exp (-((θ ^ (1 / α)) • A)) φ :=
  rfl

/-- Initial condition (``) for `semigroupPowerCauchy`:
`semigroupPowerCauchy A α φ 0 = 0`. -/
@[simp, grind =]
theorem semigroupPowerCauchy_zero (A : H →L[ℝ] H) (α : ℝ) (φ : H) :
    semigroupPowerCauchy A α φ 0 = 0 := by
  rw [semigroupPowerCauchy_def, intervalIntegral.integral_same, smul_zero]

/-- Exponential-product (EP) Cauchy function (``):
`v(t) = exp (-((α * log δ) • 1 + α • ∫ θ in 0..t, (A - δ • 1) * (θ • (A - δ • 1) + δ • 1)⁻¹)) φ`. -/
noncomputable def epCauchy (A : H →L[ℝ] H) (α δ : ℝ) (φ : H) (t : ℝ) : H :=
  NormedSpace.exp (-((α * Real.log δ) • (1 : H →L[ℝ] H) +
    α • ∫ θ in (0 : ℝ)..t,
      (A - δ • (1 : H →L[ℝ] H)) * Ring.inverse (θ • (A - δ • 1) + δ • 1))) φ

/-- Definitional expansion of `Papers.arxiv_2105_10432.epCauchy`. -/
theorem epCauchy_def (A : H →L[ℝ] H) (α δ : ℝ) (φ : H) (t : ℝ) :
    epCauchy A α δ φ t =
      NormedSpace.exp (-((α * Real.log δ) • (1 : H →L[ℝ] H) +
        α • ∫ θ in (0 : ℝ)..t,
          (A - δ • (1 : H →L[ℝ] H)) * Ring.inverse (θ • (A - δ • 1) + δ • 1))) φ :=
  rfl

/-- Initial condition (``): `epCauchy A α δ φ 0 = (δ ^ (-α)) • φ` for `0 < δ`. -/
@[simp, grind =]
theorem epCauchy_zero (A : H →L[ℝ] H) (α : ℝ) {δ : ℝ} (hδ : 0 < δ) (φ : H) :
    epCauchy A α δ φ 0 = (δ ^ (-α)) • φ := by
  rw [epCauchy_def, intervalIntegral.integral_same, smul_zero, add_zero, ← neg_smul,
    NormedSpace.exp_real_smul_one, smul_apply, one_apply_eq_self, Real.rpow_def_of_pos hδ,
    mul_comm (Real.log δ), ← neg_mul]

end Section5_Defs

section Section5_1_Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma continuousOn_ringInverse_smul_one_add {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A) :
    ContinuousOn (fun θ : ℝ ↦ Ring.inverse (θ • (1 : H →L[ℝ] H) + A)) (Set.Ici 0) := by
  have hcont_pencil : Continuous (fun θ : ℝ ↦ θ • (1 : H →L[ℝ] H) + A) :=
    (continuous_id.smul continuous_const).add continuous_const
  intro θ hθ
  have hunit := isUnit_smul_one_add_of_nonneg hsp hθ
  have hci : ContinuousAt Ring.inverse (θ • (1 : H →L[ℝ] H) + A) := by
    rw [← hunit.unit_spec]
    exact NormedRing.inverse_continuousAt hunit.unit
  exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
    (f := fun s : ℝ ↦ s • (1 : H →L[ℝ] H) + A) hci hcont_pencil.continuousWithinAt

private lemma continuousOn_balakrishnan_integrand {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) (φ : H) :
    ContinuousOn
      (fun θ : ℝ ↦ (θ ^ (-α)) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A) φ) (Set.Ioi 0) := by
  have hpow : ContinuousOn (fun θ : ℝ ↦ θ ^ (-α)) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun θ (hθ : 0 < θ) ↦ Or.inl hθ.ne'
  have hinv : ContinuousOn (fun θ : ℝ ↦ Ring.inverse (θ • (1 : H →L[ℝ] H) + A) φ) (Set.Ioi 0) :=
    ((continuousOn_ringInverse_smul_one_add hsp).mono Set.Ioi_subset_Ici_self).clm_apply
      continuousOn_const
  exact hpow.smul hinv

private lemma integrableOn_balakrishnan_vec {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (φ : H) :
    IntegrableOn
      (fun θ : ℝ ↦ (θ ^ (-α)) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A) φ) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    ((ContinuousLinearMap.apply ℝ H φ).integrable_comp (integrableOn_balakrishnan hsp hα0 hα1))
    (fun θ _ ↦ by simp) measurableSet_Ioi

private lemma intervalIntegrable_balakrishnan_on_Icc {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (φ : H) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun θ : ℝ ↦ (θ ^ (-α)) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A) φ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact (integrableOn_balakrishnan_vec hsp hα0 hα1 φ).mono_set Set.Ioc_subset_Ioi_self

/-- Asymptotic convergence (``): `balakrishnanCauchy A α φ t → (A ^ (-α)) φ`
as `t → ∞`. -/
theorem tendsto_balakrishnanCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (φ : H) :
    Tendsto (balakrishnanCauchy A α φ) atTop (𝓝 ((A ^ (-α)) φ)) := by
  rw [rpow_neg_eq_balakrishnan hsp hα0 hα1]
  exact (tendsto_smul_primitive_apply (integrableOn_balakrishnan hsp hα0 hα1)
    (Real.sin (α * Real.pi) / Real.pi) φ).congr fun t ↦ by simp [balakrishnanCauchy_def]

/-- Derivative of `balakrishnanCauchy A α φ` for `0 < t`. -/
theorem hasDerivAt_balakrishnanCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (φ : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (balakrishnanCauchy A α φ)
      ((Real.sin (α * Real.pi) / Real.pi) •
        ((t ^ (-α)) • Ring.inverse (t • (1 : H →L[ℝ] H) + A) φ)) t :=
  hasDerivAt_smul_primitive_Ioi _ (continuousOn_balakrishnan_integrand hsp α φ) ht
    (intervalIntegrable_balakrishnan_on_Icc hsp hα0 hα1 φ ht.le)

/-- Ordinary differential equation (``) satisfied by `balakrishnanCauchy A α φ`
for every `t > 0`: `t ^ α • ((t • 1 + A) (deriv v t)) = (sin(απ) / π) • φ`. -/
theorem balakrishnanCauchy_ode {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (φ : H) {t : ℝ} (ht : 0 < t) :
    (t ^ α) • ((t • (1 : H →L[ℝ] H) + A) (deriv (balakrishnanCauchy A α φ) t)) =
      (Real.sin (α * Real.pi) / Real.pi) • φ := by
  rw [(hasDerivAt_balakrishnanCauchy hsp hα0 hα1 φ ht).deriv, map_smul, map_smul,
    ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (isUnit_smul_one_add_of_nonneg hsp ht.le),
    one_apply_eq_self, smul_comm (Real.sin (α * Real.pi) / Real.pi), smul_smul,
    ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_smul]

/-- Uniqueness for the Cauchy problem (``–``): any continuous function
`v` on `[0, ∞)` with `v 0 = 0` solving `(t ^ α) • ((t • 1 + A) v') = (sin(απ) / π) • φ`
for `t > 0` equals `balakrishnanCauchy A α φ` on `[0, ∞)`. -/
theorem eq_balakrishnanCauchy_of_ode {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {φ : H} {v : ℝ → H}
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hv_zero : v 0 = 0)
    (hv_ode : ∀ t : ℝ, 0 < t →
      ∃ v', HasDerivAt v v' t ∧
        (t ^ α) • ((t • (1 : H →L[ℝ] H) + A) v') = (Real.sin (α * Real.pi) / Real.pi) • φ) :
    ∀ t : ℝ, 0 ≤ t → v t = balakrishnanCauchy A α φ t := by
  have hv_sol_cont : ContinuousOn (balakrishnanCauchy A α φ) (Set.Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact continuousWithinAt_smul_primitive_zero _
        (intervalIntegrable_balakrishnan_on_Icc hsp hα0 hα1 φ zero_le_one)
    · exact (hasDerivAt_balakrishnanCauchy hsp hα0 hα1 φ ht_pos).continuousAt.continuousWithinAt
  refine eq_on_Ici_of_hasDerivAt hv_cont hv_sol_cont
    (by rw [hv_zero, balakrishnanCauchy_zero]) fun t ht ↦ ?_
  obtain ⟨v', hv', hode⟩ := hv_ode t ht
  have hunit := isUnit_smul_one_add_of_nonneg hsp ht.le
  have hv'_eq : v' = (Real.sin (α * Real.pi) / Real.pi) •
      ((t ^ (-α)) • Ring.inverse (t • (1 : H →L[ℝ] H) + A) φ) := by
    have h1 : (t • (1 : H →L[ℝ] H) + A) v' =
        t ^ (-α) • ((Real.sin (α * Real.pi) / Real.pi) • φ) := by
      have h' := congrArg (fun x : H ↦ (t ^ (-α)) • x) hode
      change (t ^ (-α)) • ((t ^ α) • ((t • (1 : H →L[ℝ] H) + A) v')) =
          (t ^ (-α)) • ((Real.sin (α * Real.pi) / Real.pi) • φ) at h'
      rwa [smul_smul, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_smul] at h'
    have h2 : (t • (1 : H →L[ℝ] H) + A)
        ((Real.sin (α * Real.pi) / Real.pi) •
          ((t ^ (-α)) • Ring.inverse (t • (1 : H →L[ℝ] H) + A) φ)) =
        t ^ (-α) • ((Real.sin (α * Real.pi) / Real.pi) • φ) := by
      rw [map_smul, map_smul, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit,
        one_apply_eq_self, smul_comm]
    exact (isUnit_iff_bijective.mp hunit).injective (h1.trans h2.symm)
  exact ⟨_, hv'.congr_deriv hv'_eq, hasDerivAt_balakrishnanCauchy hsp hα0 hα1 φ ht⟩

/-! ### 5.1.2 Repaired Desingularized Balakrishnan Problem (``–``) -/

omit [FiniteDimensional ℝ H] in
private lemma balakrishnan_desing_integrand_eq {A : H →L[ℝ] H} {α : ℝ} (hα1 : α < 1)
    {θ : ℝ} (hθ : 0 < θ) :
    (1 / (1 - α) * θ ^ (1 / (1 - α) - 1)) •
        ((θ ^ (1 / (1 - α))) ^ (-α) •
          Ring.inverse ((θ ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A)) =
      (1 - α)⁻¹ • Ring.inverse ((θ ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [smul_smul, ← Real.rpow_mul hθ.le, mul_assoc, mul_comm (θ ^ (1 / (1 - α) - 1)),
    ← mul_assoc, mul_assoc (1 / (1 - α)), ← Real.rpow_add hθ]
  have hexp : 1 / (1 - α) * (-α) + (1 / (1 - α) - 1) = 0 := by
    field_simp [h1α.ne']
    ring
  rw [hexp, Real.rpow_zero, mul_one, one_div]

/-- Integrability of the repaired desingularized Balakrishnan integrand
$(\theta^{1/(1-\alpha)} I + A)^{-1}$ on $(0, \infty)$ for $0 < \alpha < 1$ and strictly
positive $A$. -/
theorem integrableOn_balakrishnan_desing {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun θ : ℝ ↦ Ring.inverse ((θ ^ (1 / (1 - α))) • 1 + A)) (Set.Ioi 0) := by
  have hp : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα1)
  let g : ℝ → (H →L[ℝ] H) := fun u ↦ u ^ (-α) • Ring.inverse (u • (1 : H →L[ℝ] H) + A)
  have hcomp :=
    (integrableOn_Ioi_comp_rpow_iff g hp.ne').mpr (integrableOn_balakrishnan hsp hα0 hα1)
  have h1 : IntegrableOn
      (fun θ : ℝ ↦ (1 - α)⁻¹ • Ring.inverse ((θ ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A))
      (Set.Ioi 0) := by
    refine hcomp.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hp]
    exact balakrishnan_desing_integrand_eq hα1 hθ
  exact (integrable_smul_iff (inv_pos.mpr (sub_pos.mpr hα1)).ne' _).mp h1

/-- Repaired integral representation (``) via the desingularizing substitution
$\theta \to \theta^{1/(1-\alpha)}$:
$A^{-\alpha} = \frac{\sin(\alpha \pi)}{(1 - \alpha)\pi} \int_0^\infty
(\theta^{1/(1-\alpha)} I + A)^{-1}\, d\theta$. -/
theorem rpow_neg_eq_balakrishnan_desing {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    A ^ (-α) = (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) •
      ∫ θ in Set.Ioi (0 : ℝ), Ring.inverse ((θ ^ (1 / (1 - α))) • 1 + A) := by
  have hp : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα1)
  let g : ℝ → (H →L[ℝ] H) := fun u ↦ u ^ (-α) • Ring.inverse (u • (1 : H →L[ℝ] H) + A)
  have hcov := integral_comp_rpow_Ioi_of_pos (g := g) hp
  have hcongr :
      ∫ θ in Set.Ioi (0 : ℝ), (1 / (1 - α) * θ ^ (1 / (1 - α) - 1)) • g (θ ^ (1 / (1 - α))) =
        (1 - α)⁻¹ •
          ∫ θ in Set.Ioi (0 : ℝ), Ring.inverse ((θ ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦
      balakrishnan_desing_integrand_eq hα1 hθ
  rw [hcongr] at hcov
  rw [rpow_neg_eq_balakrishnan hsp hα0 hα1, ← hcov, smul_smul]
  congr 1
  field_simp

private lemma continuousOn_balakrishnan_desing_integrand {A : H →L[ℝ] H}
    (hsp : IsStrictlyPositive A) {α : ℝ} (hα1 : α < 1) (φ : H) :
    ContinuousOn (fun θ : ℝ ↦ Ring.inverse ((θ ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) φ)
      (Set.Ici 0) := by
  have hp : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα1)
  have hpow : ContinuousOn (fun θ : ℝ ↦ θ ^ (1 / (1 - α))) (Set.Ici 0) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp.le).continuousOn
  exact ((continuousOn_ringInverse_smul_one_add hsp).comp hpow
    fun θ (hθ : 0 ≤ θ) ↦ Real.rpow_nonneg hθ _).clm_apply continuousOn_const

/-- Asymptotic convergence for `balakrishnanDesingCauchy`:
`balakrishnanDesingCauchy A α φ t → (A ^ (-α)) φ` as `t → ∞`. -/
theorem tendsto_balakrishnanDesingCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (φ : H) :
    Tendsto (balakrishnanDesingCauchy A α φ) atTop (𝓝 ((A ^ (-α)) φ)) := by
  rw [rpow_neg_eq_balakrishnan_desing hsp hα0 hα1]
  exact tendsto_smul_primitive_apply (integrableOn_balakrishnan_desing hsp hα0 hα1)
    (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) φ

/-- Derivative of `balakrishnanDesingCauchy A α φ` for `0 < t`. -/
theorem hasDerivAt_balakrishnanDesingCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα1 : α < 1) (φ : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (balakrishnanDesingCauchy A α φ)
      ((Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) •
        Ring.inverse ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) φ) t :=
  hasDerivAt_smul_primitive_Ici _ (continuousOn_balakrishnan_desing_integrand hsp hα1 φ) ht

/-- Right derivative at `t = 0` for `balakrishnanDesingCauchy A α φ`, confirming the
desingularized equation holds up to the initial point `t = 0`. -/
theorem hasDerivWithinAt_balakrishnanDesingCauchy_zero {A : H →L[ℝ] H}
    (hsp : IsStrictlyPositive A) {α : ℝ} (hα1 : α < 1) (φ : H) :
    HasDerivWithinAt (balakrishnanDesingCauchy A α φ)
      ((Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) • Ring.inverse A φ) (Set.Ici 0) 0 := by
  have hp : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα1)
  have hd := hasDerivWithinAt_smul_primitive_zero
    (Real.sin (α * Real.pi) / ((1 - α) * Real.pi))
    (continuousOn_balakrishnan_desing_integrand hsp hα1 φ)
  have hval : (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) •
      Ring.inverse (((0 : ℝ) ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) φ =
      (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) • Ring.inverse A φ := by
    rw [Real.zero_rpow hp.ne', zero_smul, zero_add]
  rwa [hval] at hd

/-- Repaired desingularized ODE (``) satisfied by `balakrishnanDesingCauchy A α φ`
for every `t > 0`. -/
theorem balakrishnanDesingCauchy_ode {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα1 : α < 1) (φ : H) {t : ℝ} (ht : 0 < t) :
    ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) (deriv (balakrishnanDesingCauchy A α φ) t) =
      (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) • φ := by
  rw [(hasDerivAt_balakrishnanDesingCauchy hsp hα1 φ ht).deriv, map_smul, ← mul_apply_eq_comp,
    Ring.mul_inverse_cancel _ (isUnit_smul_one_add_of_nonneg hsp
      (Real.rpow_nonneg ht.le (1 / (1 - α)))), one_apply_eq_self]

/-- Uniqueness for the repaired desingularized Cauchy problem (``, ``):
any continuous `v` on `[0, ∞)` with `v 0 = 0` solving the repaired `` on `t > 0`
equals `balakrishnanDesingCauchy A α φ` on `[0, ∞)`. -/
theorem eq_balakrishnanDesingCauchy_of_ode {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα1 : α < 1) {φ : H} {v : ℝ → H}
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hv_zero : v 0 = 0)
    (hv_ode : ∀ t : ℝ, 0 < t →
      ∃ v', HasDerivAt v v' t ∧
        ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) v' =
          (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) • φ) :
    ∀ t : ℝ, 0 ≤ t → v t = balakrishnanDesingCauchy A α φ t := by
  have hv_sol_cont : ContinuousOn (balakrishnanDesingCauchy A α φ) (Set.Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact (hasDerivWithinAt_balakrishnanDesingCauchy_zero hsp hα1 φ).continuousWithinAt
    · exact (hasDerivAt_balakrishnanDesingCauchy hsp hα1 φ ht_pos).continuousAt.continuousWithinAt
  refine eq_on_Ici_of_hasDerivAt hv_cont hv_sol_cont
    (by rw [hv_zero, balakrishnanDesingCauchy_zero]) fun t ht ↦ ?_
  obtain ⟨v', hv', hode⟩ := hv_ode t ht
  have hunit := isUnit_smul_one_add_of_nonneg hsp (Real.rpow_nonneg ht.le (1 / (1 - α)))
  have hv'_eq : v' = (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) •
      Ring.inverse ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) φ := by
    have h2 : ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A)
        ((Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) •
          Ring.inverse ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) φ) =
        (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) • φ := by
      rw [map_smul, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
    exact (isUnit_iff_bijective.mp hunit).injective (hode.trans h2.symm)
  exact ⟨_, hv'.congr_deriv hv'_eq, hasDerivAt_balakrishnanDesingCauchy hsp hα1 φ ht⟩

omit [FiniteDimensional ℝ H] in
/-- Repaired midpoint difference scheme (``): given strictly increasing grid nodes
`t 0 = 0 < t 1 < ... < t m`, solving
`((tMid n ^ (1 / (1 - α))) • 1 + A) ((t (n + 1) - t n)⁻¹ • (v (n + 1) - v n))`
`= (sin(απ) / ((1 - α)π)) • φ` from `v 0 = 0` produces `v m = rationalApproxOp a b A φ` with
`a i = (sin(απ) / ((1 - α)π)) * (t (i + 1) - t i)` and `b i = tMid i ^ (1 / (1 - α))`. -/
theorem balakrishnanDesing_midpoint_eq_rationalApproxOp [CompleteSpace H] {A : H →L[ℝ] H}
    (hsp : IsStrictlyPositive A) {m : ℕ} (α : ℝ)
    {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht_mono : ∀ n < m, t n < t (n + 1))
    (φ : H) {v : ℕ → H} (hv0 : v 0 = 0)
    (hv_step : ∀ n < m,
      ((((t (n + 1) + t n) / 2) ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A)
        ((t (n + 1) - t n)⁻¹ • (v (n + 1) - v n)) =
        (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) • φ) :
    v m = rationalApproxOp
      (fun i : Fin m ↦ (Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) * (t (i.1 + 1) - t i.1))
      (fun i : Fin m ↦ ((t (i.1 + 1) + t i.1) / 2) ^ (1 / (1 - α))) A φ := by
  have ht_nonneg : ∀ k ≤ m, 0 ≤ t k := by
    intro k hk
    induction k with
    | zero => rw [ht0]
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (ht_mono k (Nat.lt_of_succ_le hk)).le
  rw [rationalApproxOp_apply]
  refine telescoping_eq_sum (m := m) (d := fun k ↦
    (Real.sin (α * Real.pi) / ((1 - α) * Real.pi) * (t (k + 1) - t k)) •
      Ring.inverse ((((t (k + 1) + t k) / 2) ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) φ)
    hv0 fun k hk ↦ ?_
  have hdt : t (k + 1) - t k ≠ 0 := sub_ne_zero.mpr (ht_mono k hk).ne'
  have hmid : 0 ≤ (t (k + 1) + t k) / 2 := by linarith [ht_nonneg k hk.le, ht_nonneg (k + 1) hk]
  have hunit := isUnit_smul_one_add_of_nonneg hsp (Real.rpow_nonneg hmid (1 / (1 - α)))
  have h1 := congrArg
    (fun x : H ↦ Ring.inverse ((((t (k + 1) + t k) / 2) ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) x)
    (hv_step k hk)
  change Ring.inverse ((((t (k + 1) + t k) / 2) ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A)
      (((((t (k + 1) + t k) / 2) ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A)
        ((t (k + 1) - t k)⁻¹ • (v (k + 1) - v k))) =
    Ring.inverse ((((t (k + 1) + t k) / 2) ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A)
      ((Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) • φ) at h1
  rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hunit, one_apply_eq_self, map_smul] at h1
  have h2 := congrArg (fun x : H ↦ (t (k + 1) - t k) • x) h1
  change (t (k + 1) - t k) • ((t (k + 1) - t k)⁻¹ • (v (k + 1) - v k)) =
    (t (k + 1) - t k) • ((Real.sin (α * Real.pi) / ((1 - α) * Real.pi)) •
      Ring.inverse ((((t (k + 1) + t k) / 2) ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + A) φ) at h2
  rwa [smul_smul, mul_inv_cancel₀ hdt, one_smul, smul_smul, mul_comm (t (k + 1) - t k)] at h2

/-! ### 5.1.3 Smooth Bounded-Interval Balakrishnan Cauchy Problem (Lines 673–685) -/

/-- Terminal value (line 684): `smoothBalakrishnanCauchy A α κ φ 1 = (A ^ (-α)) φ`. -/
theorem smoothBalakrishnanCauchy_one {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) (φ : H) :
    smoothBalakrishnanCauchy A α κ φ 1 = (A ^ (-α)) φ := by
  have hint := intervalIntegrable_balakrishnan_smooth hsp hα0 hα1 hκ
  have hcomm := ((ContinuousLinearMap.apply ℝ H φ).intervalIntegral_comp_comm hint).symm
  rw [smoothBalakrishnanCauchy_def, rpow_neg_eq_balakrishnan_smooth hsp hα0 hα1 hκ, smul_apply]
  congr 1
  simpa [smul_apply] using hcomm.symm

private lemma continuousOn_smooth_vec {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) (φ : H) :
    ContinuousOn (fun η : ℝ ↦
      ((1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) •
        Ring.inverse
          ((η ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - η) ^ (κ / α)) • A) φ)
      (Set.Icc 0 1) := by
  have hc := (continuousOn_balakrishnan_smooth hsp hα0 hα1 hκ).clm_apply
    (continuousOn_const (c := φ))
  simpa [smul_apply] using hc

/-- Within-`[0, 1]` derivative of `smoothBalakrishnanCauchy A α κ φ` at every `t ∈ [0, 1]`. -/
theorem hasDerivWithinAt_smoothBalakrishnanCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) (φ : H)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (smoothBalakrishnanCauchy A α κ φ)
      ((Real.sin (Real.pi * α) / ((1 - α) * Real.pi)) •
        (((1 - t) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * t)) •
          Ring.inverse
            ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - t) ^ (κ / α)) • A) φ))
      (Set.Icc 0 1) t := by
  have hcont := continuousOn_smooth_vec hsp hα0 hα1 hκ φ
  have hint : IntervalIntegrable _ volume 0 t :=
    (hcont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hmeas : StronglyMeasurableAtFilter _ (𝓝[Set.Icc 0 1] t) :=
    hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hfact : Fact (t ∈ Set.Icc (0 : ℝ) 1) := ⟨ht⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hcont t ht)).const_smul _

/-- Derivative of `smoothBalakrishnanCauchy A α κ φ` on `(0, 1)`. -/
theorem hasDerivAt_smoothBalakrishnanCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) (φ : H)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (smoothBalakrishnanCauchy A α κ φ)
      ((Real.sin (Real.pi * α) / ((1 - α) * Real.pi)) •
        (((1 - t) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * t)) •
          Ring.inverse
            ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - t) ^ (κ / α)) • A) φ))
      t :=
  (hasDerivWithinAt_smoothBalakrishnanCauchy hsp hα0 hα1 hκ φ
    (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Smooth bounded-interval ODE (lines 681–682) satisfied by `smoothBalakrishnanCauchy`
on `(0, 1)`. -/
theorem smoothBalakrishnanCauchy_ode {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) (φ : H)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - t) ^ (κ / α)) • A)
        (deriv (smoothBalakrishnanCauchy A α κ φ) t) =
      ((1 - t) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * t) *
        (Real.sin (Real.pi * α) / ((1 - α) * Real.pi))) • φ := by
  have hunit := (isStrictlyPositive_smoothSubst_pencil hsp hα0 hα1 (by linarith)
    (Set.Ioo_subset_Icc_self ht)).isUnit
  rw [(hasDerivAt_smoothBalakrishnanCauchy hsp hα0 hα1 hκ φ ht).deriv, map_smul, map_smul,
    ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit, one_apply_eq_self, smul_smul, mul_comm]

/-- Uniqueness for the smooth bounded-interval Cauchy problem (lines 681–684) on `[0, 1]`. -/
theorem eq_smoothBalakrishnanCauchy_of_ode {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) {φ : H} {v : ℝ → H}
    (hv_cont : ContinuousOn v (Set.Icc 0 1)) (hv_zero : v 0 = 0)
    (hv_ode : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ v', HasDerivAt v v' t ∧
        ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - t) ^ (κ / α)) • A) v' =
          ((1 - t) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * t) *
            (Real.sin (Real.pi * α) / ((1 - α) * Real.pi))) • φ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = smoothBalakrishnanCauchy A α κ φ t := by
  have hv_sol_cont : ContinuousOn (smoothBalakrishnanCauchy A α κ φ) (Set.Icc 0 1) :=
    fun t ht ↦ (hasDerivWithinAt_smoothBalakrishnanCauchy hsp hα0 hα1 hκ φ ht).continuousWithinAt
  refine eq_on_Icc_of_hasDerivAt hv_cont hv_sol_cont
    (by rw [hv_zero, smoothBalakrishnanCauchy_zero]) fun t ht ↦ ?_
  obtain ⟨v', hv', hode⟩ := hv_ode t ht
  have hunit := (isStrictlyPositive_smoothSubst_pencil hsp hα0 hα1 (by linarith)
    (Set.Ioo_subset_Icc_self ht)).isUnit
  have hv'_eq : v' = (Real.sin (Real.pi * α) / ((1 - α) * Real.pi)) •
      (((1 - t) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * t)) •
        Ring.inverse
          ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - t) ^ (κ / α)) • A) φ) := by
    have h2 : ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - t) ^ (κ / α)) • A)
        ((Real.sin (Real.pi * α) / ((1 - α) * Real.pi)) •
          (((1 - t) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * t)) •
            Ring.inverse
              ((t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - t) ^ (κ / α)) • A) φ)) =
        ((1 - t) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * t) *
          (Real.sin (Real.pi * α) / ((1 - α) * Real.pi))) • φ := by
      rw [map_smul, map_smul, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit,
        one_apply_eq_self, smul_smul, mul_comm]
    exact (isUnit_iff_bijective.mp hunit).injective (hode.trans h2.symm)
  exact ⟨_, hv'.congr_deriv hv'_eq, hasDerivAt_smoothBalakrishnanCauchy hsp hα0 hα1 hκ φ ht⟩

end Section5_1_Analysis

section Section5_2_Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma integrableOn_semigroup_vec {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (φ : H) :
    IntegrableOn (fun θ : ℝ ↦ θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) φ) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    ((ContinuousLinearMap.apply ℝ H φ).integrable_comp (integrableOn_semigroup_rpow_neg hsp hα))
    (fun θ _ ↦ by simp) measurableSet_Ioi

private lemma intervalIntegrable_semigroup_on_Icc {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (φ : H) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun θ : ℝ ↦ θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) φ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact (integrableOn_semigroup_vec hsp hα φ).mono_set Set.Ioc_subset_Ioi_self

/-- Asymptotic convergence (``): `semigroupCauchy A α φ t → (A ^ (-α)) φ` as `t → ∞`. -/
theorem tendsto_semigroupCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (φ : H) :
    Tendsto (semigroupCauchy A α φ) atTop (𝓝 ((A ^ (-α)) φ)) := by
  rw [rpow_neg_eq_semigroup hsp hα]
  exact (tendsto_smul_primitive_apply (integrableOn_semigroup_rpow_neg hsp hα)
    (Real.Gamma α)⁻¹ φ).congr fun t ↦ by simp [semigroupCauchy_def]

private lemma continuousOn_semigroup_vec (A : H →L[ℝ] H) (α : ℝ) (φ : H) :
    ContinuousOn (fun θ : ℝ ↦ θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) φ) (Set.Ioi 0) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  have hpow : ContinuousOn (fun θ : ℝ ↦ θ ^ (α - 1)) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun θ (hθ : 0 < θ) ↦ Or.inl hθ.ne'
  have hexp : Continuous (fun θ : ℝ ↦ NormedSpace.exp (-(θ • A)) φ) :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg).clm_apply
      continuous_const
  exact hpow.smul hexp.continuousOn

/-- Derivative of `semigroupCauchy A α φ` for `0 < t`. -/
theorem hasDerivAt_semigroupCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (φ : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (semigroupCauchy A α φ)
      ((Real.Gamma α)⁻¹ • (t ^ (α - 1) • NormedSpace.exp (-(t • A)) φ)) t :=
  hasDerivAt_smul_primitive_Ioi _ (continuousOn_semigroup_vec A α φ) ht
    (intervalIntegrable_semigroup_on_Icc hsp hα φ ht.le)

/-- Coupled Cauchy system (``–``): with `w t := NormedSpace.exp (-(t • A)) φ`,
`v := semigroupCauchy A α φ` and `w` satisfy `v 0 = 0`, `w 0 = φ`, `dw/dt + A w = 0`, and
`(Gamma α * t ^ (1 - α)) • deriv v t - w t = 0` for all `t > 0`. -/
theorem semigroupCauchy_system {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (φ : H) :
    let v : ℝ → H := semigroupCauchy A α φ
    let w : ℝ → H := fun t ↦ NormedSpace.exp (-(t • A)) φ
    v 0 = 0 ∧ w 0 = φ ∧
      (∀ t : ℝ, deriv w t + A (w t) = 0) ∧
      (∀ t : ℝ, 0 < t → (Real.Gamma α * t ^ (1 - α)) • deriv v t - w t = 0) := by
  intro v w
  refine ⟨semigroupCauchy_zero A α φ, by simp [w], fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [(hasDerivAt_exp_neg_smul_apply A φ t).deriv, neg_add_cancel]
  · have hgam : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    rw [(hasDerivAt_semigroupCauchy hsp hα φ ht).deriv, smul_smul, smul_smul,
      show Real.Gamma α * t ^ (1 - α) * (Real.Gamma α)⁻¹ * t ^ (α - 1) =
        (Real.Gamma α * (Real.Gamma α)⁻¹) * (t ^ (1 - α) * t ^ (α - 1)) by ring,
      mul_inv_cancel₀ hgam, one_mul, ← Real.rpow_add ht,
      show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero, one_smul, sub_self]

/-- Uniqueness for the coupled semigroup Cauchy system (``–``): any pair
`(v, w)` continuous on `[0, ∞)` with `v 0 = 0`, `w 0 = φ`, solving `w' + A w = 0` and
`(Gamma α * t ^ (1 - α)) • v' - w = 0` for `t > 0`, agrees with
`(semigroupCauchy A α φ, fun t ↦ NormedSpace.exp (-(t • A)) φ)` on `[0, ∞)`. -/
theorem eq_semigroupCauchy_of_system {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) {φ : H} {v w : ℝ → H}
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hw_cont : ContinuousOn w (Set.Ici 0))
    (hv_zero : v 0 = 0) (hw_zero : w 0 = φ)
    (hw_ode : ∀ t : ℝ, 0 < t → HasDerivAt w (-A (w t)) t)
    (hv_ode : ∀ t : ℝ, 0 < t →
      ∃ v', HasDerivAt v v' t ∧ (Real.Gamma α * t ^ (1 - α)) • v' - w t = 0) :
    ∀ t : ℝ, 0 ≤ t →
      v t = semigroupCauchy A α φ t ∧ w t = NormedSpace.exp (-(t • A)) φ := by
  have hw_eq : ∀ t : ℝ, 0 ≤ t → w t = NormedSpace.exp (-(t • A)) φ := fun t ht ↦
    eq_exp_neg_smul_apply_of_hasDerivAt (hw_cont.mono Set.Icc_subset_Ici_self) hw_zero
      (fun s hs ↦ hw_ode s hs.1) t ⟨ht, le_rfl⟩
  have hv_sol_cont : ContinuousOn (semigroupCauchy A α φ) (Set.Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact continuousWithinAt_smul_primitive_zero _
        (intervalIntegrable_semigroup_on_Icc hsp hα φ zero_le_one)
    · exact (hasDerivAt_semigroupCauchy hsp hα φ ht_pos).continuousAt.continuousWithinAt
  intro t ht
  refine ⟨?_, hw_eq t ht⟩
  refine eq_on_Ici_of_hasDerivAt hv_cont hv_sol_cont
    (by rw [hv_zero, semigroupCauchy_zero]) (fun s hs ↦ ?_) t ht
  obtain ⟨v', hv', hode⟩ := hv_ode s hs
  have hgam : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hcoeff_ne : Real.Gamma α * s ^ (1 - α) ≠ 0 :=
    mul_ne_zero hgam (Real.rpow_pos_of_pos hs _).ne'
  have hode' : (Real.Gamma α * s ^ (1 - α)) • v' = NormedSpace.exp (-(s • A)) φ := by
    rw [sub_eq_zero.mp hode, hw_eq s hs.le]
  have hv'_eq : v' = (Real.Gamma α)⁻¹ • (s ^ (α - 1) • NormedSpace.exp (-(s • A)) φ) := by
    have h' := congrArg (fun x : H ↦ (Real.Gamma α * s ^ (1 - α))⁻¹ • x) hode'
    change (Real.Gamma α * s ^ (1 - α))⁻¹ • ((Real.Gamma α * s ^ (1 - α)) • v') =
      (Real.Gamma α * s ^ (1 - α))⁻¹ • NormedSpace.exp (-(s • A)) φ at h'
    rw [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at h'
    rw [h', smul_smul, mul_inv_rev, ← Real.rpow_neg hs.le, neg_sub, mul_comm (s ^ (α - 1))]
  exact ⟨_, hv'.congr_deriv hv'_eq, hasDerivAt_semigroupCauchy hsp hα φ hs⟩

omit [FiniteDimensional ℝ H] in
/-- Equality between `shiftedSemigroupCauchy A α δ φ` and `semigroupCauchy A α φ` for any
shift `δ : ℝ`. -/
theorem shiftedSemigroupCauchy_eq_semigroupCauchy [CompleteSpace H] (A : H →L[ℝ] H)
    (α δ : ℝ) (φ : H) (t : ℝ) :
    shiftedSemigroupCauchy A α δ φ t = semigroupCauchy A α φ t := by
  rw [shiftedSemigroupCauchy_def, semigroupCauchy_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [mul_smul, exp_neg_smul_eq_real_mul_shifted A δ θ φ]

/-- Asymptotic convergence (lines 726–729):
`shiftedSemigroupCauchy A α δ φ t → (A ^ (-α)) φ` as `t → ∞`. -/
theorem tendsto_shiftedSemigroupCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (δ : ℝ) (φ : H) :
    Tendsto (shiftedSemigroupCauchy A α δ φ) atTop (𝓝 ((A ^ (-α)) φ)) := by
  have hfun : shiftedSemigroupCauchy A α δ φ = semigroupCauchy A α φ :=
    funext (shiftedSemigroupCauchy_eq_semigroupCauchy A α δ φ)
  rw [hfun]
  exact tendsto_semigroupCauchy hsp hα φ

/-- Coupled shifted Cauchy system (lines 731–737): with
`w t := NormedSpace.exp (-(t • (A - δ • 1))) φ`, `v := shiftedSemigroupCauchy A α δ φ` and `w`
satisfy `v 0 = 0`, `w 0 = φ`, `dw/dt + (A - δ I) w = 0`, and
`(Gamma α * t ^ (1 - α)) • deriv v t - Real.exp (-(δ * t)) • w t = 0` for `t > 0`. -/
theorem shiftedSemigroupCauchy_system {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (δ : ℝ) (φ : H) :
    let v : ℝ → H := shiftedSemigroupCauchy A α δ φ
    let w : ℝ → H := fun t ↦ NormedSpace.exp (-(t • (A - δ • (1 : H →L[ℝ] H)))) φ
    v 0 = 0 ∧ w 0 = φ ∧
      (∀ t : ℝ, deriv w t + (A - δ • (1 : H →L[ℝ] H)) (w t) = 0) ∧
      (∀ t : ℝ, 0 < t →
        (Real.Gamma α * t ^ (1 - α)) • deriv v t - Real.exp (-(δ * t)) • w t = 0) := by
  intro v w
  refine ⟨shiftedSemigroupCauchy_zero A α δ φ, by simp [w], fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [(hasDerivAt_exp_neg_smul_sub_smul_one_apply A δ φ t).deriv, neg_add_cancel]
  · have hv_eq : v = semigroupCauchy A α φ :=
      funext (shiftedSemigroupCauchy_eq_semigroupCauchy A α δ φ)
    rw [hv_eq, exp_neg_smul_eq_real_mul_shifted A δ t φ]
    exact (semigroupCauchy_system hsp hα φ).2.2.2 t ht

/-- Uniqueness for the shifted coupled semigroup Cauchy system (lines 731–737). -/
theorem eq_shiftedSemigroupCauchy_of_system {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (δ : ℝ) {φ : H} {v w : ℝ → H}
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hw_cont : ContinuousOn w (Set.Ici 0))
    (hv_zero : v 0 = 0) (hw_zero : w 0 = φ)
    (hw_ode : ∀ t : ℝ, 0 < t → HasDerivAt w (-((A - δ • (1 : H →L[ℝ] H)) (w t))) t)
    (hv_ode : ∀ t : ℝ, 0 < t →
      ∃ v', HasDerivAt v v' t ∧
        (Real.Gamma α * t ^ (1 - α)) • v' - Real.exp (-(δ * t)) • w t = 0) :
    ∀ t : ℝ, 0 ≤ t →
      v t = shiftedSemigroupCauchy A α δ φ t ∧
        w t = NormedSpace.exp (-(t • (A - δ • (1 : H →L[ℝ] H)))) φ := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  have hw_eq : ∀ t : ℝ, 0 ≤ t →
      w t = NormedSpace.exp (-(t • (A - δ • (1 : H →L[ℝ] H)))) φ := fun t ht ↦
    eq_exp_neg_smul_apply_of_hasDerivAt (hw_cont.mono Set.Icc_subset_Ici_self) hw_zero
      (fun s hs ↦ hw_ode s hs.1) t ⟨ht, le_rfl⟩
  let w₀ : ℝ → H := fun t ↦ NormedSpace.exp (-(t • A)) φ
  have hw₀_cont : ContinuousOn w₀ (Set.Ici 0) :=
    ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg).clm_apply
      continuous_const).continuousOn
  have hv_eq : ∀ t : ℝ, 0 ≤ t → v t = semigroupCauchy A α φ t := by
    refine fun t ht ↦ (eq_semigroupCauchy_of_system hsp hα hv_cont hw₀_cont hv_zero
      (by simp [w₀]) (fun s _ ↦ hasDerivAt_exp_neg_smul_apply A φ s) ?_ t ht).1
    intro s hs
    obtain ⟨v', hv', hode⟩ := hv_ode s hs
    refine ⟨v', hv', ?_⟩
    rw [hw_eq s hs.le, exp_neg_smul_eq_real_mul_shifted A δ s φ] at hode
    exact hode
  intro t ht
  rw [shiftedSemigroupCauchy_eq_semigroupCauchy]
  exact ⟨hv_eq t ht, hw_eq t ht⟩

omit [FiniteDimensional ℝ H] in
/-- Partial discretization of the semigroup Cauchy system (lines 742–752):
solving `(Gamma α * tMid n ^ (1 - α)) • ((t (n + 1) - t n)⁻¹ • (v (n + 1) - v n))`
`= exp (-(tMid n • A)) φ` from `v 0 = 0` yields `v m = expSumOp a b A φ` with
`a i = (Gamma α)⁻¹ * tMid i ^ (α - 1) * (t (i + 1) - t i)` and `b i = tMid i`. -/
theorem semigroup_partial_discretization_eq_expSumOp (A : H →L[ℝ] H) {α : ℝ} (hα : 0 < α)
    {m : ℕ} {t : ℕ → ℝ} (ht0 : t 0 = 0) (ht_mono : ∀ n < m, t n < t (n + 1)) (φ : H)
    {v : ℕ → H} (hv0 : v 0 = 0)
    (hv_step : ∀ n < m,
      (Real.Gamma α * ((t (n + 1) + t n) / 2) ^ (1 - α)) •
        ((t (n + 1) - t n)⁻¹ • (v (n + 1) - v n)) =
          NormedSpace.exp (-(((t (n + 1) + t n) / 2) • A)) φ) :
    v m = expSumOp
      (fun i : Fin m ↦
        (Real.Gamma α)⁻¹ * ((t (i.1 + 1) + t i.1) / 2) ^ (α - 1) * (t (i.1 + 1) - t i.1))
      (fun i : Fin m ↦ (t (i.1 + 1) + t i.1) / 2) A φ := by
  have ht_nonneg : ∀ k ≤ m, 0 ≤ t k := by
    intro k hk
    induction k with
    | zero => rw [ht0]
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (ht_mono k (Nat.lt_of_succ_le hk)).le
  have hgam : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [expSumOp_apply]
  refine telescoping_eq_sum (m := m) (d := fun k ↦
    ((Real.Gamma α)⁻¹ * ((t (k + 1) + t k) / 2) ^ (α - 1) * (t (k + 1) - t k)) •
      NormedSpace.exp (-(((t (k + 1) + t k) / 2) • A)) φ) hv0 fun k hk ↦ ?_
  have hdt : t (k + 1) - t k ≠ 0 := sub_ne_zero.mpr (ht_mono k hk).ne'
  have hmid : 0 < (t (k + 1) + t k) / 2 := by linarith [ht_nonneg k hk.le, ht_mono k hk]
  have hcoeff : Real.Gamma α * ((t (k + 1) + t k) / 2) ^ (1 - α) ≠ 0 :=
    mul_ne_zero hgam (Real.rpow_pos_of_pos hmid _).ne'
  have h1 := congrArg
    (fun x : H ↦ (Real.Gamma α * ((t (k + 1) + t k) / 2) ^ (1 - α))⁻¹ • x) (hv_step k hk)
  change (Real.Gamma α * ((t (k + 1) + t k) / 2) ^ (1 - α))⁻¹ •
      ((Real.Gamma α * ((t (k + 1) + t k) / 2) ^ (1 - α)) •
        ((t (k + 1) - t k)⁻¹ • (v (k + 1) - v k))) =
    (Real.Gamma α * ((t (k + 1) + t k) / 2) ^ (1 - α))⁻¹ •
      NormedSpace.exp (-(((t (k + 1) + t k) / 2) • A)) φ at h1
  rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at h1
  have h2 := congrArg (fun x : H ↦ (t (k + 1) - t k) • x) h1
  change (t (k + 1) - t k) • ((t (k + 1) - t k)⁻¹ • (v (k + 1) - v k)) =
    (t (k + 1) - t k) • ((Real.Gamma α * ((t (k + 1) + t k) / 2) ^ (1 - α))⁻¹ •
      NormedSpace.exp (-(((t (k + 1) + t k) / 2) • A)) φ) at h2
  rw [smul_smul, mul_inv_cancel₀ hdt, one_smul, smul_smul, mul_inv_rev,
    ← Real.rpow_neg hmid.le, neg_sub] at h2
  rwa [show (t (k + 1) - t k) * (((t (k + 1) + t k) / 2) ^ (α - 1) * (Real.Gamma α)⁻¹) =
    (Real.Gamma α)⁻¹ * ((t (k + 1) + t k) / 2) ^ (α - 1) * (t (k + 1) - t k) by ring] at h2

/-! ### 5.2.3 Power-Time Semigroup Substitution and Second-Order ODE (``–``) -/

omit [FiniteDimensional ℝ H] in
private lemma semigroup_power_integrand_eq {A : H →L[ℝ] H} {α : ℝ} (hα : 0 < α)
    {θ : ℝ} (hθ : 0 < θ) :
    (α⁻¹ * θ ^ (α⁻¹ - 1)) • ((θ ^ α⁻¹) ^ (α - 1) • NormedSpace.exp (-((θ ^ α⁻¹) • A))) =
      α⁻¹ • NormedSpace.exp (-((θ ^ (1 / α)) • A)) := by
  rw [smul_smul, ← Real.rpow_mul hθ.le, mul_assoc, mul_comm (θ ^ (α⁻¹ - 1)), ← mul_assoc,
    mul_assoc α⁻¹, ← Real.rpow_add hθ]
  have hexp : α⁻¹ * (α - 1) + (α⁻¹ - 1) = 0 := by
    field_simp [hα.ne']
    ring
  rw [hexp, Real.rpow_zero, mul_one, one_div]

/-- Integrability on `(0, ∞)` of `θ ↦ NormedSpace.exp (-((θ ^ (1 / α)) • A))` for
`0 < α` and strictly positive self-adjoint `A`. -/
theorem integrableOn_semigroup_power {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun θ : ℝ ↦ NormedSpace.exp (-((θ ^ (1 / α)) • A))) (Set.Ioi 0) := by
  have hp : 0 < 1 / α := one_div_pos.mpr hα
  let g : ℝ → (H →L[ℝ] H) := fun u ↦ u ^ (α - 1) • NormedSpace.exp (-(u • A))
  have hcomp :=
    (integrableOn_Ioi_comp_rpow_iff g hp.ne').mpr (integrableOn_semigroup_rpow_neg hsp hα)
  have h1 : IntegrableOn
      (fun θ : ℝ ↦ α⁻¹ • NormedSpace.exp (-((θ ^ (1 / α)) • A))) (Set.Ioi 0) := by
    refine hcomp.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hp]
    simpa only [one_div] using semigroup_power_integrand_eq (A := A) hα hθ
  exact (integrable_smul_iff (inv_pos.mpr hα).ne' _).mp h1

/-- Power-time semigroup integral representation (lines 757–759):
`A ^ (-α) = (α * Real.Gamma α)⁻¹ • ∫ θ in Set.Ioi 0, NormedSpace.exp (-((θ ^ (1 / α)) • A))`. -/
theorem rpow_neg_eq_semigroup_power {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) :
    A ^ (-α) = (α * Real.Gamma α)⁻¹ •
      ∫ θ in Set.Ioi (0 : ℝ), NormedSpace.exp (-((θ ^ (1 / α)) • A)) := by
  have hp : 0 < 1 / α := one_div_pos.mpr hα
  let g : ℝ → (H →L[ℝ] H) := fun u ↦ u ^ (α - 1) • NormedSpace.exp (-(u • A))
  have hcov := integral_comp_rpow_Ioi_of_pos (g := g) hp
  have hcongr :
      ∫ θ in Set.Ioi (0 : ℝ), (1 / α * θ ^ (1 / α - 1)) • g (θ ^ (1 / α)) =
        α⁻¹ • ∫ θ in Set.Ioi (0 : ℝ), NormedSpace.exp (-((θ ^ (1 / α)) • A)) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    simpa [one_div] using semigroup_power_integrand_eq (A := A) hα hθ
  rw [hcongr] at hcov
  rw [rpow_neg_eq_semigroup hsp hα, ← hcov, smul_smul, mul_inv_rev, mul_comm (Real.Gamma α)⁻¹ α⁻¹]

private lemma continuousOn_semigroupPower_vec (A : H →L[ℝ] H) {α : ℝ} (hα : 0 < α) (φ : H) :
    ContinuousOn (fun θ : ℝ ↦ NormedSpace.exp (-((θ ^ (1 / α)) • A)) φ) (Set.Ici 0) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  have hpow : Continuous (fun θ : ℝ ↦ θ ^ (1 / α)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hα).le
  exact ((NormedSpace.exp_continuous.comp (hpow.smul continuous_const).neg).clm_apply
    continuous_const).continuousOn

/-- Asymptotic convergence (``):
`semigroupPowerCauchy A α φ t → (A ^ (-α)) φ` as `t → ∞`. -/
theorem tendsto_semigroupPowerCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (φ : H) :
    Tendsto (semigroupPowerCauchy A α φ) atTop (𝓝 ((A ^ (-α)) φ)) := by
  rw [rpow_neg_eq_semigroup_power hsp hα]
  exact tendsto_smul_primitive_apply (integrableOn_semigroup_power hsp hα) (α * Real.Gamma α)⁻¹ φ

/-- First derivative (``) of `semigroupPowerCauchy A α φ` for every `t > 0`. -/
theorem hasDerivAt_semigroupPowerCauchy (A : H →L[ℝ] H) {α : ℝ} (hα : 0 < α) (φ : H)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (semigroupPowerCauchy A α φ)
      ((α * Real.Gamma α)⁻¹ • NormedSpace.exp (-((t ^ (1 / α)) • A)) φ) t :=
  hasDerivAt_smul_primitive_Ici _ (continuousOn_semigroupPower_vec A hα φ) ht

/-- Right derivative at `t = 0` (``):
`HasDerivWithinAt (semigroupPowerCauchy A α φ) ((α * Real.Gamma α)⁻¹ • φ) (Set.Ici 0) 0`. -/
theorem hasDerivWithinAt_semigroupPowerCauchy_zero (A : H →L[ℝ] H) {α : ℝ} (hα : 0 < α)
    (φ : H) :
    HasDerivWithinAt (semigroupPowerCauchy A α φ) ((α * Real.Gamma α)⁻¹ • φ) (Set.Ici 0) 0 := by
  have hp : 0 < 1 / α := one_div_pos.mpr hα
  have hd := hasDerivWithinAt_smul_primitive_zero (α * Real.Gamma α)⁻¹
    (continuousOn_semigroupPower_vec A hα φ)
  have hval : (α * Real.Gamma α)⁻¹ • NormedSpace.exp (-(((0 : ℝ) ^ (1 / α)) • A)) φ =
      (α * Real.Gamma α)⁻¹ • φ := by
    rw [Real.zero_rpow hp.ne', zero_smul, neg_zero, NormedSpace.exp_zero, one_apply_eq_self]
  rwa [hval] at hd

omit [FiniteDimensional ℝ H] in
private lemma hasDerivAt_exp_neg_rpow_smul [CompleteSpace H] (A : H →L[ℝ] H)
    {α : ℝ} (hα : 0 < α) (φ : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-((s ^ (1 / α)) • A)) φ)
      (-((α⁻¹ * t ^ ((1 - α) / α)) • A (NormedSpace.exp (-((t ^ (1 / α)) • A)) φ))) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ -(s ^ (1 / α))) (-(α⁻¹ * t ^ ((1 - α) / α))) t := by
    have hp := (Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl ht.ne')).neg
    refine hp.congr_deriv ?_
    rw [one_div, show α⁻¹ - 1 = (1 - α) / α by field_simp [hα.ne']]
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) φ)
      (A (NormedSpace.exp ((-(t ^ (1 / α))) • A) φ)) (-(t ^ (1 / α))) := by
    simpa [mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const' A (-(t ^ (1 / α)))).clm_apply (hasDerivAt_const _ φ)
  refine ((hexp.scomp t hpow).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [neg_smul])).congr_deriv ?_
  rw [neg_smul, neg_smul]

/-- Second derivative of `semigroupPowerCauchy A α φ` for `0 < t` (``–``). -/
theorem hasDerivAt_deriv_semigroupPowerCauchy (A : H →L[ℝ] H) {α : ℝ} (hα : 0 < α) (φ : H)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ deriv (semigroupPowerCauchy A α φ) s)
      (-((α⁻¹ * t ^ ((1 - α) / α)) • A (deriv (semigroupPowerCauchy A α φ) t))) t := by
  have hderiv_eq : (fun s ↦ deriv (semigroupPowerCauchy A α φ) s) =ᶠ[𝓝 t]
      fun s ↦ (α * Real.Gamma α)⁻¹ • NormedSpace.exp (-((s ^ (1 / α)) • A)) φ := by
    filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
    exact (hasDerivAt_semigroupPowerCauchy A hα φ hs).deriv
  have hd :=
    ((hasDerivAt_exp_neg_rpow_smul A hα φ ht).const_smul (α * Real.Gamma α)⁻¹).congr_of_eventuallyEq
      hderiv_eq
  refine hd.congr_deriv ?_
  rw [(hasDerivAt_semigroupPowerCauchy A hα φ ht).deriv, map_smul, smul_neg,
    smul_comm (α * Real.Gamma α)⁻¹]

/-- Repaired second-order ODE (``):
`deriv (deriv v) t + (α⁻¹ * t ^ ((1 - α) / α)) • A (deriv v t) = 0` for every `t > 0`. -/
theorem semigroupPowerCauchy_second_order_ode (A : H →L[ℝ] H) {α : ℝ} (hα : 0 < α) (φ : H)
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv (semigroupPowerCauchy A α φ)) t +
        (α⁻¹ * t ^ ((1 - α) / α)) • A (deriv (semigroupPowerCauchy A α φ) t) = 0 := by
  rw [(hasDerivAt_deriv_semigroupPowerCauchy A hα φ ht).deriv, neg_add_cancel]

/-- Uniqueness for the repaired second-order Cauchy problem (``–``):
any `v` continuous on `[0, ∞)` with `v 0 = 0`, whose first derivative `v'` is continuous on
`[0, ∞)` with `v' 0 = (α * Gamma α)⁻¹ • φ` and solves
`HasDerivAt v' (-((α⁻¹ * t ^ ((1 - α) / α)) • A (v' t))) t` for `t > 0`, satisfies
`v t = semigroupPowerCauchy A α φ t` for all `t ≥ 0`. -/
theorem eq_semigroupPowerCauchy_of_ode (A : H →L[ℝ] H) {α : ℝ} (hα : 0 < α) {φ : H}
    {v v' : ℝ → H}
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hv'_cont : ContinuousOn v' (Set.Ici 0))
    (hv_zero : v 0 = 0) (hv'_zero : v' 0 = (α * Real.Gamma α)⁻¹ • φ)
    (hvv' : ∀ t : ℝ, 0 < t → HasDerivAt v (v' t) t)
    (hv'_ode : ∀ t : ℝ, 0 < t →
      HasDerivAt v' (-((α⁻¹ * t ^ ((1 - α) / α)) • A (v' t))) t) :
    ∀ t : ℝ, 0 ≤ t → v t = semigroupPowerCauchy A α φ t := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  let y : ℝ → H := fun t ↦ NormedSpace.exp ((t ^ (1 / α)) • A) (v' t)
  have hp : 0 < 1 / α := one_div_pos.mpr hα
  have hy_cont : ContinuousOn y (Set.Ici 0) := by
    have hpow : Continuous (fun t : ℝ ↦ t ^ (1 / α)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hp.le
    exact (NormedSpace.exp_continuous.comp (hpow.smul continuous_const)).continuousOn.clm_apply
      hv'_cont
  have hy_deriv : ∀ t : ℝ, 0 < t → HasDerivAt y 0 t := by
    intro t ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (1 / α)) (α⁻¹ * t ^ ((1 - α) / α)) t := by
      refine (Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl ht.ne')).congr_deriv ?_
      rw [one_div, show α⁻¹ - 1 = (1 - α) / α by field_simp [hα.ne']]
    have hexp_s : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s ^ (1 / α)) • A))
        ((α⁻¹ * t ^ ((1 - α) / α)) • (NormedSpace.exp ((t ^ (1 / α)) • A) * A)) t :=
      HasDerivAt.scomp t (g₁ := fun u : ℝ ↦ NormedSpace.exp (u • A))
        (hasDerivAt_exp_smul_const A (t ^ (1 / α))) hpow
    refine (hexp_s.clm_apply (hv'_ode t ht)).congr_deriv ?_
    rw [smul_apply, mul_apply_eq_comp, map_neg, map_smul, add_neg_cancel]
  have hv'_eq : ∀ t : ℝ, 0 ≤ t →
      v' t = (α * Real.Gamma α)⁻¹ • NormedSpace.exp (-((t ^ (1 / α)) • A)) φ := by
    intro t ht
    have hy_eq : y t = y 0 := constant_on_Ici_of_hasDerivAt_zero hy_cont hy_deriv ht
    have hy0 : y 0 = (α * Real.Gamma α)⁻¹ • φ := by
      have h0pow : (0 : ℝ) ^ (1 / α) = 0 := Real.zero_rpow hp.ne'
      simp only [y, h0pow, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hv'_zero]
    rw [hy0] at hy_eq
    have hexp_inv : NormedSpace.exp (-((t ^ (1 / α)) • A)) *
        NormedSpace.exp ((t ^ (1 / α)) • A) = 1 := by
      rw [← neg_smul, ← NormedSpace.exp_add_smul A (-(t ^ (1 / α))) (t ^ (1 / α)),
        neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    calc
      v' t = (1 : H →L[ℝ] H) (v' t) := rfl
      _ = (NormedSpace.exp (-((t ^ (1 / α)) • A)) *
            NormedSpace.exp ((t ^ (1 / α)) • A)) (v' t) := by rw [hexp_inv]
      _ = NormedSpace.exp (-((t ^ (1 / α)) • A)) (y t) := by rw [mul_apply_eq_comp]
      _ = (α * Real.Gamma α)⁻¹ • NormedSpace.exp (-((t ^ (1 / α)) • A)) φ := by
        rw [hy_eq, map_smul]
  have hv_sol_cont : ContinuousOn (semigroupPowerCauchy A α φ) (Set.Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact (hasDerivWithinAt_semigroupPowerCauchy_zero A hα φ).continuousWithinAt
    · exact (hasDerivAt_semigroupPowerCauchy A hα φ ht_pos).continuousAt.continuousWithinAt
  refine eq_on_Ici_of_hasDerivAt hv_cont hv_sol_cont
    (by rw [hv_zero, semigroupPowerCauchy_zero]) fun t ht ↦ ?_
  exact ⟨_, (hvv' t ht).congr_deriv (hv'_eq t ht.le), hasDerivAt_semigroupPowerCauchy A hα φ ht⟩

end Section5_2_Analysis

section Section5_3_Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Terminal value (line 788): `epCauchy A α δ φ 1 = (A ^ (-α)) φ` for `0 < δ` and strictly
positive self-adjoint `A`. -/
theorem epCauchy_one {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) (φ : H) :
    epCauchy A α δ φ 1 = (A ^ (-α)) φ := by
  rw [epCauchy_def, ← log_rpow_eq_integral hsp α hδ]
  have h1 : A ^ (-α) = NormedSpace.exp (-(CFC.log (A ^ α))) := by
    rw [CFC.rpow_eq_exp_smul_log A (-α) hsp, log_rpow hsp α, neg_smul]
  rw [← h1]

private lemma isUnit_ep_pencil {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {δ : ℝ} (hδ : 0 < δ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (θ • (A - δ • (1 : H →L[ℝ] H)) + δ • 1) := by
  have hrew : θ • (A - δ • (1 : H →L[ℝ] H)) + δ • 1 =
      (δ * (1 - θ)) • (1 : H →L[ℝ] H) + θ • A := by
    ext x
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
    module
  rw [hrew]
  exact (isStrictlyPositive_log_rpow_pencil hsp hδ hθ).isUnit

private lemma ep_den_pos {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hμ : μ ∈ spectrum ℝ A) :
    0 < t * (μ - δ) + δ := by
  have hrew : t * (μ - δ) + δ = (1 - t) * δ + t * μ := by ring
  rw [hrew]
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simpa using hδ
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hδ.le)
      (mul_pos h0 (hsp.spectrum_pos hμ))

private lemma cfc_sub_smul_one {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (δ : ℝ) :
    A - δ • (1 : H →L[ℝ] H) = cfc (fun μ : ℝ ↦ μ - δ) A := by
  rw [cfc_sub (fun μ : ℝ ↦ μ) (fun _ : ℝ ↦ δ) A ((A.finite_spectrum ℝ).continuousOn _)
    ((A.finite_spectrum ℝ).continuousOn _), cfc_id' ℝ A, cfc_const δ A hA,
    Algebra.algebraMap_eq_smul_one]

private lemma cfc_ep_step {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (A - δ • (1 : H →L[ℝ] H)) * Ring.inverse (t • (A - δ • 1) + δ • 1) =
      cfc (fun μ : ℝ ↦ (μ - δ) / (t * (μ - δ) + δ)) A := by
  have hA := hsp.isSelfAdjoint
  have hsub := cfc_sub_smul_one hA δ
  have hden : t • (A - δ • (1 : H →L[ℝ] H)) + δ • 1 =
      cfc (fun μ : ℝ ↦ t * (μ - δ) + δ) A := by
    rw [cfc_add A (fun μ : ℝ ↦ t * (μ - δ)) (fun _ : ℝ ↦ δ)
        ((A.finite_spectrum ℝ).continuousOn _) ((A.finite_spectrum ℝ).continuousOn _),
      cfc_const_mul t (fun μ : ℝ ↦ μ - δ) A ((A.finite_spectrum ℝ).continuousOn _),
      ← hsub, cfc_const δ A hA, Algebra.algebraMap_eq_smul_one]
  have hinv : Ring.inverse (t • (A - δ • (1 : H →L[ℝ] H)) + δ • 1) =
      cfc (fun μ : ℝ ↦ (t * (μ - δ) + δ)⁻¹) A := by
    rw [hden]
    exact ringInverse_cfc_eq hA fun μ hμ ↦ (ep_den_pos hsp hδ ht hμ).ne'
  rw [hinv, hsub, ← cfc_mul _ _ A ((A.finite_spectrum ℝ).continuousOn _)
    ((A.finite_spectrum ℝ).continuousOn _)]
  simp_rw [div_eq_mul_inv]

private lemma epCauchy_eq_cfc {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    NormedSpace.exp (-((α * Real.log δ) • (1 : H →L[ℝ] H) +
      α • ∫ θ in (0 : ℝ)..t,
        (A - δ • (1 : H →L[ℝ] H)) * Ring.inverse (θ • (A - δ • 1) + δ • 1))) =
      cfc (fun μ : ℝ ↦
        Real.exp (-(α * Real.log δ + α * ∫ θ in (0 : ℝ)..t, (μ - δ) / (θ * (μ - δ) + δ)))) A := by
  have hA := hsp.isSelfAdjoint
  have hint_sc : ∀ μ ∈ spectrum ℝ A,
      IntervalIntegrable (fun θ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) volume 0 t := by
    intro μ hμ
    have hcont : ContinuousOn (fun θ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) (Set.Icc 0 t) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ ↦
        (ep_den_pos hsp hδ ⟨hθ.1, hθ.2.trans ht.2⟩ hμ).ne'
    exact hcont.intervalIntegrable_of_Icc ht.1
  have hcongr :
      ∫ θ in (0 : ℝ)..t,
          (A - δ • (1 : H →L[ℝ] H)) * Ring.inverse (θ • (A - δ • 1) + δ • 1) =
        ∫ θ in (0 : ℝ)..t, cfc (fun μ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) A := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le ht.1] at hθ
    exact cfc_ep_step hsp hδ ⟨hθ.1.le, hθ.2.trans ht.2⟩
  rw [hcongr, cfc_intervalIntegral_of_intervalIntegrable hA hint_sc,
    ← cfc_const_mul α _ A ((A.finite_spectrum ℝ).continuousOn _),
    ← Algebra.algebraMap_eq_smul_one, ← cfc_const (α * Real.log δ) A hA,
    ← cfc_add A _ _ ((A.finite_spectrum ℝ).continuousOn _) ((A.finite_spectrum ℝ).continuousOn _),
    ← cfc_neg _ A, ← cfc_exp_eq_normedSpace_exp hA]

private lemma epCauchy_scalar_eq {α δ μ t : ℝ} (hδ : 0 < δ) (hμ : 0 < μ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    α * Real.log δ + α * ∫ θ in (0 : ℝ)..t, (μ - δ) / (θ * (μ - δ) + δ) =
      α * Real.log (t * (μ - δ) + δ) := by
  have hden : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < θ * (μ - δ) + δ := fun θ hθ ↦ by
    rw [show θ * (μ - δ) + δ = (1 - θ) * δ + θ * μ by ring]
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · simpa using hδ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2) hδ.le) (mul_pos h0 hμ)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ Real.log (s * (μ - δ) + δ)) ((μ - δ) / (θ * (μ - δ) + δ)) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le ht.1] at hθ
    exact (by simpa using ((hasDerivAt_id θ).mul_const (μ - δ)).add_const δ :
      HasDerivAt (fun s : ℝ ↦ s * (μ - δ) + δ) (μ - δ) θ).log
      (hden θ ⟨hθ.1, hθ.2.trans ht.2⟩).ne'
  have hcont : ContinuousOn (fun θ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht.1]
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ ↦
      (hden θ ⟨hθ.1, hθ.2.trans ht.2⟩).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [zero_mul, zero_add] at hint
  rw [hint]
  ring

private lemma epCauchy_eq_rpow_neg {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) (φ : H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    epCauchy A α δ φ t = cfc (fun μ : ℝ ↦ (t * (μ - δ) + δ) ^ (-α)) A φ := by
  rw [epCauchy_def, epCauchy_eq_cfc hsp α hδ ht]
  congr 1
  refine cfc_congr fun μ hμ ↦ ?_
  rw [epCauchy_scalar_eq hδ (hsp.spectrum_pos hμ) ht,
    Real.rpow_def_of_pos (ep_den_pos hsp hδ ht hμ), mul_comm (Real.log _), ← neg_mul]

private lemma hasDerivAt_ep_scalar_rpow {p δ μ t : ℝ} (hpos : 0 < t * (μ - δ) + δ) :
    HasDerivAt (fun s : ℝ ↦ (s * (μ - δ) + δ) ^ p)
      (p * ((μ - δ) / (t * (μ - δ) + δ) * (t * (μ - δ) + δ) ^ p)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s * (μ - δ) + δ) (μ - δ) t := by
    simpa using ((hasDerivAt_id t).mul_const (μ - δ)).add_const δ
  have hrpow := Real.hasDerivAt_rpow_const (x := t * (μ - δ) + δ) (p := p) (Or.inl hpos.ne')
  refine (hrpow.comp t hlin).congr_deriv ?_
  have hsplit : (t * (μ - δ) + δ) ^ (p - 1) =
      (t * (μ - δ) + δ) ^ p * (t * (μ - δ) + δ)⁻¹ := by
    rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]
  rw [hsplit]
  ring

/-- Within-`[0, 1]` derivative of `epCauchy A α δ φ` at every `t ∈ [0, 1]`. -/
theorem hasDerivWithinAt_epCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) (φ : H) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (epCauchy A α δ φ)
      (-(α • ((A - δ • (1 : H →L[ℝ] H)) *
        Ring.inverse (t • (A - δ • 1) + δ • 1)) (epCauchy A α δ φ t)))
      (Set.Icc 0 1) t := by
  have hA := hsp.isSelfAdjoint
  let g : ℝ → ℝ → ℝ := fun s μ ↦ (s * (μ - δ) + δ) ^ (-α)
  let g' : ℝ → ℝ → ℝ := fun s μ ↦ -(α * ((μ - δ) / (s * (μ - δ) + δ) * (s * (μ - δ) + δ) ^ (-α)))
  have hg : ∀ μ ∈ spectrum ℝ A, HasDerivWithinAt (fun s ↦ g s μ) (g' t μ) (Set.Icc 0 1) t :=
    fun μ hμ ↦ by
      have hd := (hasDerivAt_ep_scalar_rpow (p := -α) (ep_den_pos hsp hδ ht hμ)).hasDerivWithinAt
        (s := Set.Icc 0 1)
      simpa only [g, g', neg_mul] using hd
  have hvec_deriv : HasDerivWithinAt (fun s ↦ cfc (g s) A φ) (cfc (g' t) A φ) (Set.Icc 0 1) t := by
    simpa only [map_zero, add_zero] using
      (hasDerivWithinAt_cfc hA hg).clm_apply (hasDerivWithinAt_const t _ φ)
  have heq_on : Set.EqOn (epCauchy A α δ φ) (fun s ↦ cfc (g s) A φ) (Set.Icc 0 1) :=
    fun s hs ↦ epCauchy_eq_rpow_neg hsp α hδ φ hs
  have hd_ep := hvec_deriv.congr heq_on (heq_on ht)
  have hrhs : cfc (g' t) A φ =
      -(α • ((A - δ • (1 : H →L[ℝ] H)) *
        Ring.inverse (t • (A - δ • 1) + δ • 1)) (epCauchy A α δ φ t)) := by
    rw [epCauchy_eq_rpow_neg hsp α hδ φ ht, cfc_ep_step hsp hδ ht, ← mul_apply_eq_comp,
      ← cfc_mul (fun μ : ℝ ↦ (μ - δ) / (t * (μ - δ) + δ)) (fun μ : ℝ ↦ (t * (μ - δ) + δ) ^ (-α))
        A ((A.finite_spectrum ℝ).continuousOn _) ((A.finite_spectrum ℝ).continuousOn _),
      ← smul_apply, ← cfc_const_mul α _ A ((A.finite_spectrum ℝ).continuousOn _),
      ← neg_apply, ← cfc_neg _ A]
  rwa [hrhs] at hd_ep

/-- Derivative of `epCauchy A α δ φ` on `(0, 1)`. -/
theorem hasDerivAt_epCauchy {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) (φ : H) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (epCauchy A α δ φ)
      (-(α • ((A - δ • (1 : H →L[ℝ] H)) *
        Ring.inverse (t • (A - δ • 1) + δ • 1)) (epCauchy A α δ φ t))) t :=
  (hasDerivWithinAt_epCauchy hsp α hδ φ (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private lemma ep_pencil_mul_step {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : H) :
    (t • (A - δ • (1 : H →L[ℝ] H)) + δ • 1)
        (α • ((A - δ • (1 : H →L[ℝ] H)) * Ring.inverse (t • (A - δ • 1) + δ • 1)) w) =
      α • (A - δ • (1 : H →L[ℝ] H)) w := by
  have hunit := isUnit_ep_pencil hsp hδ ht
  have hcomm : (t • (A - δ • (1 : H →L[ℝ] H)) + δ • 1) * (A - δ • 1) =
      (A - δ • 1) * (t • (A - δ • 1) + δ • 1) :=
    (((Commute.refl (A - δ • (1 : H →L[ℝ] H))).smul_left t).add_left
      ((Commute.one_left _).smul_left δ)).eq
  rw [map_smul, ← mul_apply_eq_comp, ← mul_assoc, hcomm, mul_assoc,
    Ring.mul_inverse_cancel _ hunit, mul_one]

/-- Repaired EP ODE (``):
`(t • (A - δ • 1) + δ • 1) (deriv (epCauchy A α δ φ) t) + α • (A - δ • 1) (epCauchy A α δ φ t) = 0`
for every `t ∈ (0, 1)`. -/
theorem epCauchy_ode {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) (φ : H) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (t • (A - δ • (1 : H →L[ℝ] H)) + δ • 1) (deriv (epCauchy A α δ φ) t) +
        α • (A - δ • (1 : H →L[ℝ] H)) (epCauchy A α δ φ t) = 0 := by
  rw [(hasDerivAt_epCauchy hsp α hδ φ ht).deriv, map_neg,
    ep_pencil_mul_step hsp α hδ (Set.Ioo_subset_Icc_self ht), neg_add_cancel]

/-- Uniqueness for the repaired EP Cauchy problem (``–``) on `[0, 1]`:
any continuous `v` on `[0, 1]` with `v 0 = (δ ^ (-α)) • φ` solving
`(t • (A - δ • 1) + δ • 1) v' + α • (A - δ • 1) (v t) = 0` on `(0, 1)` equals
`epCauchy A α δ φ` on `[0, 1]`. -/
theorem eq_epCauchy_of_ode {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) {φ : H} {v : ℝ → H}
    (hv_cont : ContinuousOn v (Set.Icc 0 1)) (hv_zero : v 0 = (δ ^ (-α)) • φ)
    (hv_ode : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ v', HasDerivAt v v' t ∧
        (t • (A - δ • (1 : H →L[ℝ] H)) + δ • 1) v' +
          α • (A - δ • (1 : H →L[ℝ] H)) (v t) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, v t = epCauchy A α δ φ t := by
  have hA := hsp.isSelfAdjoint
  let zFun : ℝ → H →L[ℝ] H := fun t ↦ cfc (fun μ : ℝ ↦ (t * (μ - δ) + δ) ^ α) A
  have hz_cont : ContinuousOn (fun t ↦ zFun t (v t)) (Set.Icc 0 1) := by
    have hz_op_cont : ContinuousOn zFun (Set.Icc 0 1) := by
      simp_rw [zFun, cfc_eq_sum_rankOne hA]
      refine continuousOn_finsetSum _ fun i _ ↦ ?_
      have hμ : hA.isSymmetric.eigenvalues rfl i ∈ spectrum ℝ A :=
        (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩
      exact (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (ep_den_pos hsp hδ ht hμ).ne').smul continuousOn_const
    exact hz_op_cont.clm_apply hv_cont
  have hz_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ zFun s (v s)) 0 t := by
    intro t ht
    obtain ⟨v', hv', hode⟩ := hv_ode t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hunit := isUnit_ep_pencil hsp hδ ht_icc
    have hv'_eq : v' = -(α • ((A - δ • (1 : H →L[ℝ] H)) *
        Ring.inverse (t • (A - δ • 1) + δ • 1)) (v t)) := by
      have hmatch : (t • (A - δ • (1 : H →L[ℝ] H)) + δ • 1)
          (-(α • ((A - δ • (1 : H →L[ℝ] H)) *
            Ring.inverse (t • (A - δ • 1) + δ • 1)) (v t))) =
          -(α • (A - δ • (1 : H →L[ℝ] H)) (v t)) := by
        rw [map_neg, ep_pencil_mul_step hsp α hδ ht_icc]
      exact (isUnit_iff_bijective.mp hunit).injective
        ((eq_neg_of_add_eq_zero_left hode).trans hmatch.symm)
    have hz_op_deriv : HasDerivAt zFun
        (cfc (fun μ : ℝ ↦ α * ((μ - δ) / (t * (μ - δ) + δ) * (t * (μ - δ) + δ) ^ α)) A) t :=
      hasDerivAt_cfc hA (g := fun s μ ↦ (s * (μ - δ) + δ) ^ α)
        (g' := fun s μ ↦ α * ((μ - δ) / (s * (μ - δ) + δ) * (s * (μ - δ) + δ) ^ α))
        fun μ hμ ↦ hasDerivAt_ep_scalar_rpow (p := α) (ep_den_pos hsp hδ ht_icc hμ)
    have hz_op_deriv_eq :
        cfc (fun μ : ℝ ↦ α * ((μ - δ) / (t * (μ - δ) + δ) * (t * (μ - δ) + δ) ^ α)) A =
          α • (zFun t * ((A - δ • (1 : H →L[ℝ] H)) *
            Ring.inverse (t • (A - δ • 1) + δ • 1))) := by
      rw [cfc_ep_step hsp hδ ht_icc]
      change _ = α • (cfc (fun μ : ℝ ↦ (t * (μ - δ) + δ) ^ α) A *
          cfc (fun μ : ℝ ↦ (μ - δ) / (t * (μ - δ) + δ)) A)
      rw [← cfc_mul _ _ A ((A.finite_spectrum ℝ).continuousOn _)
        ((A.finite_spectrum ℝ).continuousOn _), ← cfc_const_mul α _ A
        ((A.finite_spectrum ℝ).continuousOn _)]
      exact cfc_congr fun μ _ ↦ by ring
    rw [hz_op_deriv_eq] at hz_op_deriv
    refine (hz_op_deriv.clm_apply (hv'.congr_deriv hv'_eq)).congr_deriv ?_
    rw [smul_apply, mul_apply_eq_comp, map_neg, map_smul, add_neg_cancel]
  intro t ht
  have hconst := constant_on_Icc_of_hasDerivAt_zero zero_lt_one hz_cont hz_deriv ht
  have hz0 : zFun 0 (v 0) = φ := by
    have hz0_op : zFun 0 = (δ ^ α) • (1 : H →L[ℝ] H) := by
      simp only [zFun, zero_mul, zero_add]
      rw [cfc_const (δ ^ α) A hA, Algebra.algebraMap_eq_smul_one]
    rw [hz0_op, smul_apply, one_apply_eq_self, hv_zero, smul_smul,
      ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, one_smul]
  rw [hz0] at hconst
  have hinv_op : cfc (fun μ : ℝ ↦ (t * (μ - δ) + δ) ^ (-α)) A * zFun t = 1 := by
    change cfc (fun μ : ℝ ↦ (t * (μ - δ) + δ) ^ (-α)) A *
        cfc (fun μ : ℝ ↦ (t * (μ - δ) + δ) ^ α) A = 1
    rw [← cfc_mul _ _ A ((A.finite_spectrum ℝ).continuousOn _)
      ((A.finite_spectrum ℝ).continuousOn _), ← cfc_one ℝ A]
    refine cfc_congr fun μ hμ ↦ ?_
    rw [← Real.rpow_add (ep_den_pos hsp hδ ht hμ), neg_add_cancel, Real.rpow_zero]; rfl
  have hv_id : v t = (1 : H →L[ℝ] H) (v t) := rfl
  rw [hv_id, ← hinv_op, mul_apply_eq_comp, hconst, ← epCauchy_eq_rpow_neg hsp α hδ φ ht]

end Section5_3_Analysis

end Papers.arxiv_2105_10432
