module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marta Kossaczká and Luděk Zajíček, "On the set of points
at which an increasing continuous singular function has a nonzero finite
derivative", arXiv:2111.14519v2 (2021-12-07), https://arxiv.org/abs/2111.14519v2.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.LeftRightLim

/-!
# Fubini's Theorem on Termwise Differentiation of Monotone Series (`arXiv:2111.14519v2`)

Formalizes Fubini's theorem on termwise differentiation of convergent series of monotone functions
on `ℝ` in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), via the
Stieltjes measure and Radon–Nikodym derivative of a monotone function.

## Main declarations

* `setLIntegral_ofReal_deriv_Ioo_le`: Lebesgue integral bound for the nonnegative
  derivative of a monotone real function over an open interval `(a, b)`.
* `ae_hasDerivAt_tsum_of_monotone`: Fubini's theorem on termwise almost-everywhere
  differentiation of a pointwise convergent series of monotone functions on `ℝ`.
* `ae_hasDerivAt_tsum_zero_of_monotone_of_ae_hasDerivAt_zero`: specialization to series of
  monotone functions whose derivatives vanish almost everywhere on `(a, b)`.

## Source correspondence

* `arXiv:2111.14519v2` (2021-12-07; `main.tex`, Section 2, proof of
  Theorem 1.1, invoking Fubini's theorem on termwise differentiation of monotone
  series): `setLIntegral_ofReal_deriv_Ioo_le`, `ae_hasDerivAt_tsum_of_monotone`,
  `ae_hasDerivAt_tsum_zero_of_monotone_of_ae_hasDerivAt_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2111_14519

/-- For a monotone function `h : ℝ → ℝ` and `a ≤ b`, the Lebesgue integral of `ENNReal.ofReal
(deriv h x)` over `Set.Ioo a b` is at most `ENNReal.ofReal (h b - h a)`. -/
theorem setLIntegral_ofReal_deriv_Ioo_le {h : ℝ → ℝ} (hh : Monotone h)
    {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (deriv h x) ∂MeasureTheory.volume ≤
      ENNReal.ofReal (h b - h a) := by
  rcases hab.eq_or_lt with rfl | _
  · simp
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
      deriv h x = (hh.stieltjesFunction.measure.rnDeriv volume x).toReal := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hh.ae_hasDerivAt] with x hx
    exact hx.deriv
  have h_congr :
      ∫⁻ x in Ioo a b, ENNReal.ofReal (deriv h x) ∂volume =
        ∫⁻ x in Ioo a b,
          ENNReal.ofReal (hh.stieltjesFunction.measure.rnDeriv volume x).toReal ∂volume :=
    lintegral_congr_ae (hae.mono fun _ hx ↦ congrArg ENNReal.ofReal hx)
  have h_le_rn :
      ∫⁻ x in Ioo a b,
          ENNReal.ofReal (hh.stieltjesFunction.measure.rnDeriv volume x).toReal ∂volume ≤
        ∫⁻ x in Ioo a b, hh.stieltjesFunction.measure.rnDeriv volume x ∂volume :=
    lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
  have h_rn_le :
      ∫⁻ x in Ioo a b, hh.stieltjesFunction.measure.rnDeriv volume x ∂volume ≤
        hh.stieltjesFunction.measure (Ioo a b) :=
    Measure.setLIntegral_rnDeriv_le (Ioo a b)
  have h_left_le : Function.leftLim hh.stieltjesFunction b ≤ h b := by
    have h_eq : (hh.stieltjesFunction : ℝ → ℝ) = Function.rightLim h :=
      funext hh.stieltjesFunction_eq
    rw [h_eq, _root_.leftLim_rightLim (hh.tendsto_leftLim b)]
    exact hh.leftLim_le le_rfl
  have h_right_ge : h a ≤ hh.stieltjesFunction a := by
    rw [hh.stieltjesFunction_eq a]
    exact hh.le_rightLim le_rfl
  have h_meas_le :
      hh.stieltjesFunction.measure (Ioo a b) ≤ ENNReal.ofReal (h b - h a) := by
    rw [StieltjesFunction.measure_Ioo]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub h_left_le h_right_ge)
  exact h_congr.trans_le (h_le_rn.trans (h_rn_le.trans h_meas_le))

private lemma monotone_tail_sum {f : ℕ → ℝ → ℝ} {s : ℝ → ℝ}
    (hf_mono : ∀ n, Monotone (f n)) (hf_sum : ∀ x, HasSum (fun n ↦ f n x) (s x)) (N : ℕ) :
    Monotone (fun x ↦ s x - ∑ n ∈ Finset.range N, f n x) := by
  have h_tail : ∀ x, s x - ∑ n ∈ Finset.range N, f n x = ∑' k : ℕ, f (k + N) x := by
    intro x
    have h_eq := (hf_sum x).summable.sum_add_tsum_nat_add N
    rw [(hf_sum x).tsum_eq] at h_eq
    linarith
  intro x y hxy
  dsimp only
  rw [h_tail x, h_tail y]
  have hx_sum : Summable (fun k : ℕ ↦ f (k + N) x) :=
    (hf_sum x).summable.comp_injective (add_left_injective N)
  have hy_sum : Summable (fun k : ℕ ↦ f (k + N) y) :=
    (hf_sum y).summable.comp_injective (add_left_injective N)
  exact hx_sum.tsum_le_tsum (fun k ↦ hf_mono (k + N) hxy) hy_sum

private lemma monotone_partial_sum_diff {f : ℕ → ℝ → ℝ}
    (hf_mono : ∀ n, Monotone (f n)) {N M : ℕ} (hNM : N ≤ M) :
    Monotone (fun x ↦ (∑ n ∈ Finset.range M, f n x) - ∑ n ∈ Finset.range N, f n x) := by
  intro x y hxy
  simp_rw [← Finset.sum_Ico_eq_sub _ hNM]
  exact Finset.sum_le_sum fun n _ ↦ hf_mono n hxy

private lemma ae_hasDerivAt_tsum_of_monotone_Ioo {f : ℕ → ℝ → ℝ} {s : ℝ → ℝ}
    (hf_mono : ∀ n, Monotone (f n)) (hf_sum : ∀ x, HasSum (fun n ↦ f n x) (s x))
    {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo a b)),
      Summable (fun n ↦ deriv (f n) x) ∧ HasDerivAt s (∑' n : ℕ, deriv (f n) x) x := by
  let sN : ℕ → ℝ → ℝ := fun N x ↦ ∑ n ∈ Finset.range N, f n x
  let r : ℕ → ℝ → ℝ := fun N x ↦ s x - sN N x
  have hr_mono : ∀ N, Monotone (r N) := monotone_tail_sum hf_mono hf_sum
  have hs_mono : Monotone s := fun x y hxy ↦ by
    rw [← (hf_sum x).tsum_eq, ← (hf_sum y).tsum_eq]
    exact (hf_sum x).summable.tsum_le_tsum (fun n ↦ hf_mono n hxy) (hf_sum y).summable
  have h_tendsto_r : Tendsto (fun M ↦ r M b - r M a) atTop (𝓝 0) := by
    have ha : Tendsto (fun M ↦ r M a) atTop (𝓝 0) := by
      simpa [r, sN, sub_self] using
        (tendsto_const_nhds (x := s a)).sub (hf_sum a).tendsto_sum_nat
    have hb : Tendsto (fun M ↦ r M b) atTop (𝓝 0) := by
      simpa [r, sN, sub_self] using
        (tendsto_const_nhds (x := s b)).sub (hf_sum b).tendsto_sum_nat
    simpa using hb.sub ha
  have h_step : ∀ k : ℕ, ∃ M : ℕ, r M b - r M a ≤ (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    have h_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 h_tendsto_r).2 _ h_pos)
    exact ⟨M, (hM M le_rfl).le⟩
  let N : ℕ → ℕ := fun k ↦ (h_step k).choose
  have hN_bound : ∀ k, r (N k) b - r (N k) a ≤ (2 : ℝ)⁻¹ ^ k := fun k ↦ (h_step k).choose_spec
  have h_int_bound :
      ∀ k, ∫⁻ x in Ioo a b, ENNReal.ofReal (deriv (r (N k)) x) ∂volume ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    refine (setLIntegral_ofReal_deriv_Ioo_le (hr_mono (N k)) hab).trans ?_
    refine (ENNReal.ofReal_le_ofReal (hN_bound k)).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have h_meas_term : ∀ k, Measurable fun x ↦ ENNReal.ofReal (deriv (r (N k)) x) := fun k ↦
    ENNReal.continuous_ofReal.measurable.comp (measurable_deriv (r (N k)))
  have h_lint_sum :
      ∫⁻ x in Ioo a b, ∑' k : ℕ, ENNReal.ofReal (deriv (r (N k)) x) ∂volume ≠ ⊤ := by
    rw [lintegral_tsum fun k ↦ (h_meas_term k).aemeasurable]
    have h_le_two :
        (∑' k : ℕ, ∫⁻ x in Ioo a b, ENNReal.ofReal (deriv (r (N k)) x) ∂volume) ≤ 2 := by
      calc (∑' k : ℕ, ∫⁻ x in Ioo a b, ENNReal.ofReal (deriv (r (N k)) x) ∂volume)
          ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum h_int_bound
        _ = 2 := ENNReal.tsum_geometric_two
    exact ne_top_of_le_ne_top ENNReal.ofNat_ne_top h_le_two
  have h_meas_sum : Measurable fun x ↦ ∑' k : ℕ, ENNReal.ofReal (deriv (r (N k)) x) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s' ↦ Finset.measurable_fun_sum s' fun k _ ↦ h_meas_term k
  have hae_fin :
      ∀ᵐ x ∂(volume.restrict (Ioo a b)),
        (∑' k : ℕ, ENNReal.ofReal (deriv (r (N k)) x)) < ⊤ :=
    ae_lt_top h_meas_sum h_lint_sum
  have hae_f : ∀ᵐ x ∂(volume.restrict (Ioo a b)), ∀ n : ℕ, DifferentiableAt ℝ (f n) x :=
    ae_restrict_of_ae (ae_all_iff.mpr fun n ↦ (hf_mono n).ae_differentiableAt)
  have hae_s : ∀ᵐ x ∂(volume.restrict (Ioo a b)), DifferentiableAt ℝ s x :=
    ae_restrict_of_ae hs_mono.ae_differentiableAt
  filter_upwards [hae_fin, hae_f, hae_s] with x hx_fin hx_f hx_s
  have hsN_diff : ∀ M, DifferentiableAt ℝ (sN M) x := fun M ↦
    DifferentiableAt.fun_sum fun n _ ↦ hx_f n
  have hr_diff : ∀ M, DifferentiableAt ℝ (r M) x := fun M ↦
    hx_s.fun_sub (hsN_diff M)
  have hr_deriv_eq : ∀ M, deriv (r M) x = deriv s x - ∑ n ∈ Finset.range M, deriv (f n) x := by
    intro M
    simp only [r, sN]
    rw [deriv_fun_sub hx_s (hsN_diff M), deriv_fun_sum fun n _ ↦ hx_f n]
  have h_nn_tendsto : Tendsto (fun k ↦ deriv (r (N k)) x) atTop (𝓝 0) := by
    let g : ℕ → ℝ≥0 := fun k ↦ ⟨deriv (r (N k)) x, (hr_mono (N k)).deriv_nonneg⟩
    have hg_sum : Summable g := by
      have h_eq : (fun k ↦ (g k : ℝ≥0∞)) = fun k ↦ ENNReal.ofReal (deriv (r (N k)) x) :=
        funext fun k ↦ (ENNReal.ofReal_eq_coe_nnreal (hr_mono (N k)).deriv_nonneg).symm
      rw [← ENNReal.tsum_coe_ne_top_iff_summable, h_eq]
      exact hx_fin.ne
    exact (NNReal.summable_coe.2 hg_sum).tendsto_atTop_zero
  have hr_antitone : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → deriv (r M₂) x ≤ deriv (r M₁) x := by
    intro M₁ M₂ hM
    have h_diff_mono : Monotone (fun y ↦ r M₁ y - r M₂ y) := by
      have h_eq : (fun y ↦ r M₁ y - r M₂ y) = (fun y ↦ sN M₂ y - sN M₁ y) := by
        ext y; simp only [r]; ring
      rw [h_eq]
      exact monotone_partial_sum_diff hf_mono hM
    have h_nonneg : 0 ≤ deriv (fun y ↦ r M₁ y - r M₂ y) x := h_diff_mono.deriv_nonneg
    rw [deriv_fun_sub (hr_diff M₁) (hr_diff M₂)] at h_nonneg
    linarith
  have hr_tendsto_zero : Tendsto (fun M ↦ deriv (r M) x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 h_nn_tendsto) ε hε
    refine ⟨N K, fun M hM ↦ ?_⟩
    have h_nk : dist (deriv (r (N K)) x) 0 < ε := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_mono (N K)).deriv_nonneg] at h_nk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_mono M).deriv_nonneg]
    exact (hr_antitone hM).trans_lt h_nk
  have h_partial_tendsto :
      Tendsto (fun M ↦ ∑ n ∈ Finset.range M, deriv (f n) x) atTop (𝓝 (deriv s x)) := by
    have h_eq : (fun M ↦ ∑ n ∈ Finset.range M, deriv (f n) x) =
        (fun M ↦ deriv s x - deriv (r M) x) := by
      ext M
      rw [hr_deriv_eq M]
      ring
    rw [h_eq]
    simpa using tendsto_const_nhds.sub hr_tendsto_zero
  have h_hasSum : HasSum (fun n ↦ deriv (f n) x) (deriv s x) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ (hf_mono n).deriv_nonneg) (deriv s x)).2
      h_partial_tendsto
  refine ⟨h_hasSum.summable, ?_⟩
  rw [h_hasSum.tsum_eq]
  exact hx_s.hasDerivAt

/-- **Fubini's theorem on termwise differentiation of monotone series**: if each `f n : ℝ → ℝ` is
monotone and `∑' n, f n x = s x` pointwise, then Lebesgue-almost everywhere on `ℝ`, the series of
derivatives `∑' n, deriv (f n) x` converges and equals the derivative of `s` at `x`. -/
theorem ae_hasDerivAt_tsum_of_monotone {f : ℕ → ℝ → ℝ} {s : ℝ → ℝ}
    (hf_mono : ∀ n, Monotone (f n)) (hf_sum : ∀ x, HasSum (fun n ↦ f n x) (s x)) :
    ∀ᵐ x ∂MeasureTheory.volume,
      Summable (fun n ↦ deriv (f n) x) ∧ HasDerivAt s (∑' n : ℕ, deriv (f n) x) x := by
  have h_cover :
      ∀ᵐ x ∂volume, ∀ m : ℕ, x ∈ Ioo (-(m : ℝ)) (m : ℝ) →
        Summable (fun n ↦ deriv (f n) x) ∧ HasDerivAt s (∑' n : ℕ, deriv (f n) x) x := by
    rw [ae_all_iff]
    intro m
    rw [← ae_restrict_iff' measurableSet_Ioo]
    exact ae_hasDerivAt_tsum_of_monotone_Ioo hf_mono hf_sum (by linarith : -(m : ℝ) ≤ m)
  filter_upwards [h_cover] with x hx
  obtain ⟨m, hm⟩ := exists_nat_gt |x|
  have hx_mem : x ∈ Ioo (-(m : ℝ)) (m : ℝ) := by
    have h_abs := abs_lt.1 hm
    exact ⟨h_abs.1, h_abs.2⟩
  exact hx m hx_mem

/-- If `f n : ℝ → ℝ` are monotone functions with `HasSum (fun n ↦ f n x) (s x)` everywhere and
each `f n` has zero derivative almost everywhere on `Set.Ioo a b`, then `s` has zero derivative
almost everywhere on `Set.Ioo a b`. -/
theorem ae_hasDerivAt_tsum_zero_of_monotone_of_ae_hasDerivAt_zero
    {f : ℕ → ℝ → ℝ} {s : ℝ → ℝ} {a b : ℝ} (hf_mono : ∀ n, Monotone (f n))
    (hf_sum : ∀ x, HasSum (fun n ↦ f n x) (s x))
    (hf_deriv : ∀ n, ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo a b)), HasDerivAt (f n) 0 x) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioo a b)), HasDerivAt s 0 x := by
  have h_fubini := ae_restrict_of_ae (s := Ioo a b) (ae_hasDerivAt_tsum_of_monotone hf_mono hf_sum)
  have h_all : ∀ᵐ x ∂(volume.restrict (Ioo a b)), ∀ n, HasDerivAt (f n) 0 x :=
    ae_all_iff.mpr hf_deriv
  filter_upwards [h_fubini, h_all] with x hx_fub hx_d
  have h_zero : (∑' n : ℕ, deriv (f n) x) = 0 := by
    have h_eq : (fun n ↦ deriv (f n) x) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ (hx_d n).deriv
    rw [h_eq, tsum_zero]
  simpa [h_zero] using hx_fub.2

end Papers.arxiv_2111_14519
