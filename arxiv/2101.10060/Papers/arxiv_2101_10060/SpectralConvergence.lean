module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Nikitin, Carlos Canudas-de-Wit, Paolo
   Frasca, "A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
   Round Trip", arXiv:2101.10060 (v1), https://arxiv.org/abs/2101.10060. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2101_10060.LinearContinuation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Convergence and Stability of Linear Continuations

This module formalizes Section II-E of Nikitin, Canudas-de-Wit, and Frasca, `arXiv:2101.10060v1`
(`ODE_to_PDE_paper.tex`, lines 529–615), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.10060».linearOdeConv`, `Papers.«arxiv-2101.10060».angularFourierTransform`,
  `Papers.«arxiv-2101.10060».odeSpectrum`, `Papers.«arxiv-2101.10060».odeCircleSymbol`,
  `Papers.«arxiv-2101.10060».pdeSpectrum`: shift convolution, angular Fourier transform, Laurent
  ODE symbol, unit-circle symbol, and continued PDE symbol.
* `Papers.«arxiv-2101.10060».tendsto_pdeSpectrum`,
  `Papers.«arxiv-2101.10060».tendstoUniformlyOn_pdeSpectrum`,
  `Papers.«arxiv-2101.10060».not_isBounded_range_pdeSpectrum`,
  `Papers.«arxiv-2101.10060».not_tendstoUniformly_pdeSpectrum_transport`: pointwise convergence,
  uniform convergence on bounded frequency sets, polynomial unboundedness, and non-uniformity on
  `ℝ`.
* `Papers.«arxiv-2101.10060».IsSpectrallyStable`, `Papers.«arxiv-2101.10060».IsSpectrallyUnstable`,
  `Papers.«arxiv-2101.10060».eventually_unstable_pdeSpectrum`,
  `Papers.«arxiv-2101.10060».isSpectrallyStable_pdeSpectrum_odd_iff`,
  `Papers.«arxiv-2101.10060».isSpectrallyUnstable_pdeSpectrum_of_lastEvenOrder`: spectral stability,
  persistence of ODE instability, odd-order equivalence, and high-frequency artificial instability.
* `Papers.«arxiv-2101.10060».odeSpectrum_transport`,
  `Papers.«arxiv-2101.10060».pdeSpectrum_transport`,
  `Papers.«arxiv-2101.10060».cos_taylor_even_le_cos`,
  `Papers.«arxiv-2101.10060».isSpectrallyStable_pdeSpectrum_transport_iff`: complete spectral
  stability classification for continuations of the 1D transport ODE.

## Source correspondence

* `\label{linear_ODE_conv}`, `\label{spectrum_ODE}`, `\label{spectrum_PDE}`,
  `\label{spectrum_PDE_exp}` (`L533–569`): `linearOdeConv`, `linearOdeConv_grid_eq_linearOdeRhs`,
  `angularFourierTransform`, `odeSpectrum`, `angularFourierTransform_linearOdeConv`,
  `odeCircleSymbol`, `odeSpectrum_eq_odeCircleSymbol`, `range_odeSpectrum_eq_range_odeCircleSymbol`,
  `isCompact_range_odeSpectrum`, `isBounded_range_odeSpectrum`, `pdeSpectrum`,
  `angularFourierTransform_iteratedDeriv`, `angularFourierTransform_linearPdeRhs`,
  `pdeSpectrum_eq_exp_taylor`.
* Theorem 2 and Corollary 1 (`L565–575`): `tendsto_pdeSpectrum`, `tendstoUniformlyOn_pdeSpectrum`,
  `tendsto_norm_pdeSpectrum_atTop`, `not_isBounded_range_pdeSpectrum`,
  `not_tendstoUniformly_pdeSpectrum`, `not_tendstoUniformly_pdeSpectrum_transport`.
* Corollaries 2–4 (`L582–600`): `IsSpectrallyStable`, `IsSpectrallyUnstable`,
  `eventually_unstable_pdeSpectrum`, `re_pdeSpectrum_of_odd`,
  `isSpectrallyStable_pdeSpectrum_odd_iff`, `isSpectrallyUnstable_pdeSpectrum_odd_iff`,
  `re_pdeSpectrum_eq_even_sum`, `lastEvenOrder`, `tendsto_re_pdeSpectrum_atTop_of_highest_even`,
  `isSpectrallyUnstable_pdeSpectrum_of_highest_even`,
  `tendsto_re_pdeSpectrum_atTop_of_lastEvenOrder`,
  `isSpectrallyUnstable_pdeSpectrum_of_lastEvenOrder`.
* `\label{Transport_ODE_2}`, `\label{Transport_PDE_2}`, `FIG_transport_PDE_spectrum` (`L602–614`):
  `odeSpectrum_transport`, `isSpectrallyStable_odeSpectrum_transport`, `pdeSpectrum_transport`,
  `cos_taylor_even_le_cos`, `cos_le_cos_taylor_even`,
  `re_pdeSpectrum_transport_four_mul_add_two_le`, `isSpectrallyStable_pdeSpectrum_transport_iff`,
  `isSpectrallyStable_pdeSpectrum_transport_two`, `isSpectrallyUnstable_pdeSpectrum_transport_four`,
  `isSpectrallyUnstable_pdeSpectrum_transport_five`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10060

/-! ### Frequency-Domain ODE and Continued PDE Symbols -/

/-- Continuous-space shift convolution $(a \star \rho)(x) = \sum_j a_j \rho(x + s_j \Delta x)$. -/
def linearOdeConv {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, a j * ρ (x + (s j : ℝ) * Δx)
theorem linearOdeConv_def {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) :
    linearOdeConv Δx s a = fun ρ x ↦ ∑ j : Fin N, a j * ρ (x + (s j : ℝ) * Δx) := by rfl
@[simp] theorem linearOdeConv_apply {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (ρ : ℝ → ℝ)
    (x : ℝ) : linearOdeConv Δx s a ρ x = ∑ j : Fin N, a j * ρ (x + (s j : ℝ) * Δx) := by rfl

/-- Restricting `linearOdeConv` to the uniform grid $x_i = i \Delta x$ recovers `linearOdeRhs`. -/
theorem linearOdeConv_grid_eq_linearOdeRhs {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ)
    (ρ : ℝ → ℝ) (i : ℤ) :
    linearOdeConv Δx s a ρ ((i : ℝ) * Δx) =
      linearOdeRhs s a (fun k : ℤ ↦ ρ ((k : ℝ) * Δx)) i := by
  rw [linearOdeConv_apply, linearOdeRhs_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring_nf

/-- Angular-frequency Fourier transform $\hat f(\omega) = \int_{\mathbb{R}} f(x) e^{-i x \omega} dx$
of a real-valued spatial profile. -/
noncomputable def angularFourierTransform (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))
theorem angularFourierTransform_def (f : ℝ → ℝ) : angularFourierTransform f =
    fun ω : ℝ ↦ ∫ x : ℝ, (f x : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) := by rfl
@[simp] theorem angularFourierTransform_apply (f : ℝ → ℝ) (ω : ℝ) :
    angularFourierTransform f ω =
      ∫ x : ℝ, (f x : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) := by rfl

/-- Frequency-domain Laurent symbol $\hat a(\omega) = \sum_j a_j e^{i s_j \Delta x \omega}$ of the
1D spatially invariant linear ODE. -/
noncomputable def odeSpectrum {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (ω : ℝ) : ℂ :=
  ∑ j : Fin N, (a j : ℂ) * Complex.exp (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ))
theorem odeSpectrum_def {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) : odeSpectrum Δx s a =
    fun ω : ℝ ↦ ∑ j : Fin N, (a j : ℂ) * Complex.exp (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)) :=
  by rfl
@[simp] theorem odeSpectrum_apply {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (ω : ℝ) :
    odeSpectrum Δx s a ω =
      ∑ j : Fin N, (a j : ℂ) * Complex.exp (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)) := by rfl

private lemma norm_exp_neg_I_mul (x ω : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) * (ω : ℂ) = ((-(x * ω) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_mul_exp_neg_I {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (ω : ℝ) :
    MeasureTheory.Integrable
      (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) := by
  have hmeas : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) := by fun_prop
  simpa [mul_comm] using hf.ofReal.bdd_mul hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_exp_neg_I_mul x ω).le)

private lemma integral_finset_sum_complex {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ S, MeasureTheory.Integrable (g i)) :
    (∫ x : ℝ, ∑ i ∈ S, g i x) = ∑ i ∈ S, ∫ x : ℝ, g i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    have hmem : ∀ i ∈ s, MeasureTheory.Integrable (g i) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : MeasureTheory.Integrable (fun x : ℝ ↦ ∑ i ∈ s, g i x) := by
      clear hi₀ ih hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j t hj iht =>
        simp_rw [Finset.sum_insert hj]
        exact (hmem j (Finset.mem_insert_self j t)).add
          (iht fun k hk ↦ hmem k (Finset.mem_insert_of_mem hk))
    simp_rw [Finset.sum_insert hi₀]
    rw [MeasureTheory.integral_add (hg i₀ (Finset.mem_insert_self i₀ s)) hsum, ih hmem]

/-- The Fourier transform converts `linearOdeConv` on any integrable profile into multiplication by
`odeSpectrum`. -/
theorem angularFourierTransform_linearOdeConv {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ)
    {ρ : ℝ → ℝ} (hρ : MeasureTheory.Integrable ρ) (ω : ℝ) :
    angularFourierTransform (linearOdeConv Δx s a ρ) ω =
      odeSpectrum Δx s a ω * angularFourierTransform ρ ω := by
  have hshift : ∀ j : Fin N, MeasureTheory.Integrable (fun x : ℝ ↦
      (a j : ℂ) * (ρ (x + (s j : ℝ) * Δx) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) :=
    fun j ↦ by
      simpa [mul_assoc] using
        (integrable_mul_exp_neg_I (hρ.comp_add_right ((s j : ℝ) * Δx)) ω).const_mul (a j : ℂ)
  rw [angularFourierTransform_apply, odeSpectrum_apply, Finset.sum_mul,
    show (fun x : ℝ ↦ (linearOdeConv Δx s a ρ x : ℂ) *
        Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) = fun x : ℝ ↦ ∑ j : Fin N,
        (a j : ℂ) * (ρ (x + (s j : ℝ) * Δx) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) by
      ext x; simp [linearOdeConv_apply, Finset.sum_mul, mul_assoc],
    integral_finset_sum_complex _ _ (fun j _ ↦ hshift j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let shift : ℝ := (s j : ℝ) * Δx
  have htrans := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
    (fun y : ℝ ↦ (a j : ℂ) * (ρ y : ℂ) *
      Complex.exp (-Complex.I * ((y - shift : ℝ) : ℂ) * (ω : ℂ))) shift
  simp only [add_sub_cancel_right] at htrans
  rw [htrans]
  have hexp : ∀ y : ℝ, (a j : ℂ) * (ρ y : ℂ) *
      Complex.exp (-Complex.I * ((y - shift : ℝ) : ℂ) * (ω : ℂ)) =
      ((a j : ℂ) * Complex.exp (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ))) *
        ((ρ y : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (ω : ℂ))) := fun y ↦ by
    rw [show -Complex.I * ((y - shift : ℝ) : ℂ) * (ω : ℂ) =
        Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ) + (-Complex.I * (y : ℂ) * (ω : ℂ)) by
      simp only [shift]; push_cast; ring, Complex.exp_add]
    ring
  simp_rw [hexp, MeasureTheory.integral_const_mul, angularFourierTransform_apply]

/-- Unit-circle Laurent polynomial $\sum_j a_j z^{s_j}$ parameterizing the ODE spectrum. -/
noncomputable def odeCircleSymbol {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) (z : Circle) : ℂ :=
  ∑ j : Fin N, (a j : ℂ) * (z : ℂ) ^ (s j)
theorem odeCircleSymbol_def {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) :
    odeCircleSymbol s a = fun z : Circle ↦ ∑ j : Fin N, (a j : ℂ) * (z : ℂ) ^ (s j) := by rfl
@[simp] theorem odeCircleSymbol_apply {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) (z : Circle) :
    odeCircleSymbol s a z = ∑ j : Fin N, (a j : ℂ) * (z : ℂ) ^ (s j) := by rfl

/-- `odeSpectrum Δx s a ω` factors through `odeCircleSymbol s a` via `Circle.exp (Δx * ω)`. -/
theorem odeSpectrum_eq_odeCircleSymbol {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (ω : ℝ) :
    odeSpectrum Δx s a ω = odeCircleSymbol s a (Circle.exp (Δx * ω)) := by
  rw [odeSpectrum_apply, odeCircleSymbol_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Circle.coe_exp, show Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ) =
    (s j : ℤ) * (((Δx * ω : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_int_mul]

/-- The image of the unit circle under `odeCircleSymbol s a` is compact. -/
theorem isCompact_range_odeCircleSymbol {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) :
    IsCompact (Set.range (odeCircleSymbol s a)) := by
  refine isCompact_range ?_
  rw [odeCircleSymbol_def]
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp [continuous_const]) ?_
  intro j S hj ih
  simp_rw [Finset.sum_insert hj]
  exact (continuous_const.mul
    (Continuous.zpow₀ continuous_subtype_val (s j) (fun z ↦ Or.inl (Circle.coe_ne_zero z)))).add ih

/-- The ODE spectrum is contained in the unit-circle image `Set.range (odeCircleSymbol s a)`. -/
theorem range_odeSpectrum_subset_range_odeCircleSymbol {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ)
    (a : Fin N → ℝ) : Set.range (odeSpectrum Δx s a) ⊆ Set.range (odeCircleSymbol s a) := by
  rintro _ ⟨ω, rfl⟩
  exact ⟨Circle.exp (Δx * ω), (odeSpectrum_eq_odeCircleSymbol Δx s a ω).symm⟩

/-- For $\Delta x \ne 0$, `Set.range (odeSpectrum Δx s a)` equals the exact unit-circle image
`Set.range (odeCircleSymbol s a)`. -/
theorem range_odeSpectrum_eq_range_odeCircleSymbol {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0)
    (s : Fin N → ℤ) (a : Fin N → ℝ) :
    Set.range (odeSpectrum Δx s a) = Set.range (odeCircleSymbol s a) := by
  refine Set.Subset.antisymm (range_odeSpectrum_subset_range_odeCircleSymbol Δx s a) ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  exact ⟨θ / Δx, by rw [odeSpectrum_eq_odeCircleSymbol, mul_div_cancel₀ θ hΔx]⟩

/-- The ODE spectrum `Set.range (odeSpectrum Δx s a)` is a compact subset of `ℂ`. -/
theorem isCompact_range_odeSpectrum {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) :
    IsCompact (Set.range (odeSpectrum Δx s a)) := by
  by_cases hΔx : Δx = 0
  · subst hΔx
    have hconst : odeSpectrum 0 s a = fun _ : ℝ ↦ ∑ j : Fin N, (a j : ℂ) := by
      ext ω; simp [odeSpectrum_apply]
    rw [hconst, Set.range_const]
    exact isCompact_singleton
  · rw [range_odeSpectrum_eq_range_odeCircleSymbol hΔx]
    exact isCompact_range_odeCircleSymbol s a

/-- The ODE spectrum `Set.range (odeSpectrum Δx s a)` is bounded in `ℂ`. -/
theorem isBounded_range_odeSpectrum {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) :
    Bornology.IsBounded (Set.range (odeSpectrum Δx s a)) :=
  (isCompact_range_odeSpectrum Δx s a).isBounded

/-- Frequency-domain polynomial symbol
$\hat c(\omega) = \sum_{k=0}^d c_k \frac{\Delta x^k}{k!} (i \omega)^k$ of the continued PDE. -/
noncomputable def pdeSpectrum {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (d : ℕ) (ω : ℝ) :
    ℂ :=
  ∑ k : Fin (d + 1), (continuationCoeffs d s a k : ℂ) *
    ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) * (Complex.I * (ω : ℂ)) ^ (k : ℕ)
theorem pdeSpectrum_def {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (d : ℕ) :
    pdeSpectrum Δx s a d = fun ω : ℝ ↦ ∑ k : Fin (d + 1), (continuationCoeffs d s a k : ℂ) *
      ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) * (Complex.I * (ω : ℂ)) ^ (k : ℕ) := by rfl
@[simp] theorem pdeSpectrum_apply {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (d : ℕ)
    (ω : ℝ) : pdeSpectrum Δx s a d ω = ∑ k : Fin (d + 1), (continuationCoeffs d s a k : ℂ) *
      ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) * (Complex.I * (ω : ℂ)) ^ (k : ℕ) := by rfl

private lemma tendsto_zero_atTop_of_deriv_integrable {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hdg_cont : Continuous (deriv g)) (hg : MeasureTheory.Integrable g)
    (hdg : MeasureTheory.Integrable (deriv g)) : Filter.Tendsto g Filter.atTop (nhds 0) := by
  let L : ℝ := g 0 + ∫ x in Set.Ioi (0 : ℝ), deriv g x
  have hftc : g = fun b : ℝ ↦ g 0 + ∫ x in (0 : ℝ)..b, deriv g x := funext fun b ↦ by
    linarith [intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ hg_diff.differentiableAt) (hdg_cont.intervalIntegrable 0 b)]
  have hlim : Filter.Tendsto g Filter.atTop (nhds L) := by
    rw [hftc]
    exact tendsto_const_nhds.add
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hdg.integrableOn Filter.tendsto_id)
  suffices hL : L = 0 by rwa [hL] at hlim
  by_contra hL
  have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hL)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp
    (hlim.abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.mpr hL))))
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ |L| / 2) (Set.Ici A) := by
    refine hg.norm.integrableOn.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
    exact hA x hx
  rcases (MeasureTheory.integrableOn_const_iff).mp hconst with hzero | hfin
  · exact hpos.ne' (by simpa [eNorm_eq_zero] using hzero)
  · simp [Real.volume_Ici] at hfin

private lemma tendsto_zero_atBot_of_deriv_integrable {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hdg_cont : Continuous (deriv g)) (hg : MeasureTheory.Integrable g)
    (hdg : MeasureTheory.Integrable (deriv g)) : Filter.Tendsto g Filter.atBot (nhds 0) := by
  have hderiv_gNeg : deriv (g ∘ Neg.neg) = fun x ↦ -deriv g (-x) := funext fun x ↦ by
    simpa using (hg_diff.differentiableAt.hasDerivAt.comp x (hasDerivAt_neg x)).deriv
  have htop := tendsto_zero_atTop_of_deriv_integrable (hg_diff.comp differentiable_neg)
    (by rw [hderiv_gNeg]; exact (hdg_cont.comp continuous_neg).neg) hg.comp_neg
    (hderiv_gNeg ▸ hdg.comp_neg.neg)
  simpa [Function.comp_def] using htop.comp Filter.tendsto_neg_atBot_atTop

private lemma angularFourierTransform_deriv {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hdg_cont : Continuous (deriv g)) (hg : MeasureTheory.Integrable g)
    (hdg : MeasureTheory.Integrable (deriv g)) (ω : ℝ) :
    angularFourierTransform (deriv g) ω = (Complex.I * (ω : ℂ)) * angularFourierTransform g ω := by
  let u : ℝ → ℂ := fun x ↦ (g x : ℂ)
  let u' : ℝ → ℂ := fun x ↦ ((deriv g x : ℝ) : ℂ)
  let v : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))
  let v' : ℝ → ℂ := fun x ↦ (-Complex.I * (ω : ℂ)) * v x
  have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦
    hg_diff.differentiableAt.hasDerivAt.ofReal_comp
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ -Complex.I * (y : ℂ) * (ω : ℂ)) (-Complex.I * (ω : ℂ)) x :=
      by simpa [mul_assoc, mul_comm, mul_left_comm] using
        (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (ω : ℂ))
    simpa [v, v', mul_comm] using hlin.cexp
  have hint_u'v : MeasureTheory.Integrable (u' * v) := integrable_mul_exp_neg_I hdg ω
  have hint_uv' : MeasureTheory.Integrable (u * v') := by
    rw [show u * v' = fun x ↦ (-Complex.I * (ω : ℂ)) * (u x * v x) by
      ext x; simp [Pi.mul_apply, v', mul_left_comm]]
    exact (integrable_mul_exp_neg_I hg ω).const_mul (-Complex.I * (ω : ℂ))
  have hnorm_uv : (fun x ↦ ‖(u * v) x‖) = fun x ↦ |g x| := funext fun x ↦ by
    simp only [Pi.mul_apply, norm_mul, u, v, norm_exp_neg_I_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_one]
  have hbot : Filter.Tendsto (u * v) Filter.atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, hnorm_uv]
    simpa using (tendsto_zero_atBot_of_deriv_integrable hg_diff hdg_cont hg hdg).abs
  have htop : Filter.Tendsto (u * v) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, hnorm_uv]
    simpa using (tendsto_zero_atTop_of_deriv_integrable hg_diff hdg_cont hg hdg).abs
  have hibp := MeasureTheory.integral_deriv_mul_eq_sub (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    (hint_u'v.add hint_uv') hbot htop
  change (∫ x : ℝ, (u' * v) x + (u * v') x) = 0 - 0 at hibp
  rw [MeasureTheory.integral_add hint_u'v hint_uv', sub_zero,
    show (∫ x : ℝ, (u * v') x) = (-Complex.I * (ω : ℂ)) * angularFourierTransform g ω by
      rw [show u * v' = fun x ↦ (-Complex.I * (ω : ℂ)) * (u x * v x) by
        ext x; simp [Pi.mul_apply, v', mul_left_comm],
        MeasureTheory.integral_const_mul, angularFourierTransform_apply],
    show (∫ x : ℝ, (u' * v) x) = angularFourierTransform (deriv g) ω by
      simp [Pi.mul_apply, u', v, angularFourierTransform_apply]] at hibp
  linear_combination hibp

/-- For a $C^d$ profile with integrable derivatives up to order `d`, the Fourier transform of the
$k$-th spatial derivative multiplies the Fourier transform by $(i \omega)^k$. -/
theorem angularFourierTransform_iteratedDeriv {d : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ d ρ)
    (hint : ∀ k ≤ d, MeasureTheory.Integrable (iteratedDeriv k ρ)) {k : ℕ} (hk : k ≤ d) (ω : ℝ) :
    angularFourierTransform (iteratedDeriv k ρ) ω =
      (Complex.I * (ω : ℂ)) ^ k * angularFourierTransform ρ ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ d := Nat.le_of_succ_le hk
    have hk_diff : Differentiable ℝ (iteratedDeriv k ρ) :=
      hρ.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < d))
    have hk1_cont : Continuous (deriv (iteratedDeriv k ρ)) := by
      rw [← iteratedDeriv_succ]; exact hρ.continuous_iteratedDeriv (k + 1) (by exact_mod_cast hk)
    have hk1_int : MeasureTheory.Integrable (deriv (iteratedDeriv k ρ)) := by
      rw [← iteratedDeriv_succ]; exact hint (k + 1) hk
    rw [iteratedDeriv_succ,
      angularFourierTransform_deriv hk_diff hk1_cont (hint k hk_le) hk1_int, ih hk_le, pow_succ']
    ring

/-- The Fourier transform converts the continued PDE operator `linearPdeRhs` into multiplication by
`pdeSpectrum`. -/
theorem angularFourierTransform_linearPdeRhs {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ)
    {d : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ d ρ)
    (hint : ∀ k ≤ d, MeasureTheory.Integrable (iteratedDeriv k ρ)) (ω : ℝ) :
    angularFourierTransform (linearPdeRhs d Δx (continuationCoeffs d s a) ρ) ω =
      pdeSpectrum Δx s a d ω * angularFourierTransform ρ ω := by
  let c := continuationCoeffs d s a
  have hterm : ∀ k : Fin (d + 1), MeasureTheory.Integrable (fun x : ℝ ↦
      (c k : ℂ) * ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) *
        ((iteratedDeriv (k : ℕ) ρ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) :=
    fun k ↦ by
      simpa [mul_assoc] using (integrable_mul_exp_neg_I
        (hint (k : ℕ) (Nat.le_of_lt_succ k.isLt)) ω).const_mul
        ((c k : ℂ) * ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)))
  rw [angularFourierTransform_apply, pdeSpectrum_apply, Finset.sum_mul,
    show (fun x : ℝ ↦ (linearPdeRhs d Δx c ρ x : ℂ) *
        Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) = fun x : ℝ ↦ ∑ k : Fin (d + 1),
        (c k : ℂ) * ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) *
          ((iteratedDeriv (k : ℕ) ρ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) by
      ext x; simp [linearPdeRhs_apply, Finset.sum_mul, mul_assoc],
    integral_finset_sum_complex _ _ (fun k _ ↦ hterm k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun x : ℝ ↦ (c k : ℂ) * ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) *
      ((iteratedDeriv (k : ℕ) ρ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) =
      fun x : ℝ ↦ ((c k : ℂ) * ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ))) *
        (((iteratedDeriv (k : ℕ) ρ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ))) by
    ext x; ring, MeasureTheory.integral_const_mul, ← angularFourierTransform_apply,
    angularFourierTransform_iteratedDeriv hρ hint (Nat.le_of_lt_succ k.isLt) ω]
  simp only [c]; ring

/-- Rewriting `pdeSpectrum` by substituting `continuationCoeffs` yields the degree-`d` exponential
Taylor sum of `odeSpectrum`. -/
theorem pdeSpectrum_eq_exp_taylor {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (d : ℕ)
    (ω : ℝ) : pdeSpectrum Δx s a d ω = ∑ j : Fin N, (a j : ℂ) *
      ∑ k ∈ Finset.range (d + 1),
        (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)) ^ k / (k.factorial : ℂ) := by
  have hsum_range : (∑ j : Fin N, (a j : ℂ) * ∑ k ∈ Finset.range (d + 1),
      (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)) ^ k / (k.factorial : ℂ)) =
      ∑ k : Fin (d + 1), ∑ j : Fin N, (a j : ℂ) *
        ((Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  rw [hsum_range, pdeSpectrum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [continuationCoeffs_apply]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_pow, mul_pow]; ring

/-! ### Pointwise Convergence, Bounded Uniform Convergence, and Polynomial Unboundedness -/

private lemma hasSum_exp_complex (z : ℂ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z

private lemma tendsto_finset_sum_atTop {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (S : Finset ι) (f : ι → α → E) (g : ι → E) {l : Filter α}
    (hf : ∀ i ∈ S, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (nhds (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (hf i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise convergence of the continued PDE spectrum `pdeSpectrum` to `odeSpectrum` as
$d \to \infty$ at every frequency $\omega \in \mathbb{R}$. -/
theorem tendsto_pdeSpectrum {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (ω : ℝ) :
    Filter.Tendsto (fun d ↦ pdeSpectrum Δx s a d ω) Filter.atTop (nhds (odeSpectrum Δx s a ω)) := by
  simp_rw [pdeSpectrum_eq_exp_taylor, odeSpectrum_apply]
  refine tendsto_finset_sum_atTop Finset.univ _ _ fun j _ ↦ ?_
  have hsum := (hasSum_exp_complex (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ))).tendsto_sum_nat
  exact (hsum.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (a j : ℂ)

/-- Uniform convergence of `pdeSpectrum` to `odeSpectrum` as $d \to \infty$ on every bounded subset
`B` of frequencies. -/
theorem tendstoUniformlyOn_pdeSpectrum {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ)
    {B : Set ℝ} (hB : Bornology.IsBounded B) :
    TendstoUniformlyOn (fun d (ω : ℝ) ↦ pdeSpectrum Δx s a d ω) (odeSpectrum Δx s a)
      Filter.atTop B := by
  obtain ⟨R, hR⟩ := hB.exists_pos_norm_le
  have hterm : ∀ j : Fin N, TendstoUniformlyOn
      (fun (d : ℕ) (ω : ℝ) ↦ (a j : ℂ) * ∑ k ∈ Finset.range (d + 1),
        (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)) ^ k / (k.factorial : ℂ))
      (fun ω : ℝ ↦ (a j : ℂ) * Complex.exp (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)))
      Filter.atTop B := fun j ↦ by
    let f : ℕ → ℝ → ℂ := fun k ω ↦
      (a j : ℂ) * ((Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)) ^ k / (k.factorial : ℂ))
    let u : ℕ → ℝ := fun k ↦ |(a j : ℝ)| * ((|(s j : ℝ)| * |Δx| * R) ^ k / (k.factorial : ℝ))
    have hu : Summable u :=
      (Real.summable_pow_div_factorial (|(s j : ℝ)| * |Δx| * R)).mul_left |(a j : ℝ)|
    have hbound : ∀ (k : ℕ), ∀ ω ∈ B, ‖f k ω‖ ≤ u k := fun k ω hω ↦ by
      have hωR : |ω| ≤ R := by simpa [Real.norm_eq_abs] using hR.2 ω hω
      have hbase : ‖Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)‖ ≤ |(s j : ℝ)| * |Δx| * R := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs]
        simpa [Int.cast_abs] using
          mul_le_mul_of_nonneg_left hωR (mul_nonneg (abs_nonneg (s j : ℝ)) (abs_nonneg Δx))
      rw [show ‖f k ω‖ = |(a j : ℝ)| *
          (‖Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)‖ ^ k / (k.factorial : ℝ)) by
        simp only [f, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast,
          Real.norm_eq_abs]]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbase k) (Nat.cast_nonneg _))
        (abs_nonneg _)
    have hunif := tendstoUniformlyOn_tsum_nat hu hbound
    rw [show (fun ω : ℝ ↦ ∑' k : ℕ, f k ω) =
        fun ω : ℝ ↦ (a j : ℂ) * Complex.exp (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)) by
      ext ω; exact ((hasSum_exp_complex _).mul_left (a j : ℂ)).tsum_eq] at hunif
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    simpa [f, Finset.mul_sum] using (Filter.tendsto_add_atTop_nat 1).eventually (hunif ε hε)
  have hsum : ∀ S : Finset (Fin N), TendstoUniformlyOn
      (fun (d : ℕ) (ω : ℝ) ↦ ∑ j ∈ S, (a j : ℂ) * ∑ k ∈ Finset.range (d + 1),
        (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)) ^ k / (k.factorial : ℂ))
      (fun ω : ℝ ↦ ∑ j ∈ S, (a j : ℂ) *
        Complex.exp (Complex.I * (s j : ℂ) * (Δx : ℂ) * (ω : ℂ)))
      Filter.atTop B := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Metric.tendstoUniformlyOn_iff]
      exact fun ε hε ↦ Filter.Eventually.of_forall fun _ _ _ ↦ by simp [hε]
    | @insert j₀ s hj₀ ih =>
      simpa [Finset.sum_insert hj₀, Pi.add_def] using (hterm j₀).add ih
  have hfull := hsum Finset.univ
  rwa [← funext₂ fun d ω ↦ pdeSpectrum_eq_exp_taylor Δx s a d ω, ← odeSpectrum_def] at hfull

private lemma tendsto_norm_poly_atTop {M : ℕ} (α : ℕ → ℂ) {k₀ : ℕ} (hk₀_pos : 0 < k₀)
    (hk₀_lt : k₀ < M) (hα₀ : α k₀ ≠ 0) (hhigh : ∀ m, k₀ < m → m < M → α m = 0) :
    Filter.Tendsto (fun ω : ℝ ↦ ‖∑ m ∈ Finset.range M, α m * (ω : ℂ) ^ m‖)
      Filter.atTop Filter.atTop := by
  have htrunc : ∀ ω : ℝ, (∑ m ∈ Finset.range M, α m * (ω : ℂ) ^ m) =
      ∑ m ∈ Finset.range (k₀ + 1), α m * (ω : ℂ) ^ m := fun ω ↦ by
    refine (Finset.sum_subset (Finset.range_mono (by omega : k₀ + 1 ≤ M)) ?_).symm
    intro m hmM hm_not; rw [Finset.mem_range] at hmM hm_not; rw [hhigh m (by omega) hmM, zero_mul]
  have htail_zero : Filter.Tendsto
      (fun ω : ℝ ↦ ∑ m ∈ Finset.range k₀, α m * ((ω : ℂ) ^ (k₀ - m))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_finset_sum_atTop (Finset.range k₀)
      (fun m (ω : ℝ) ↦ α m * ((ω : ℂ) ^ (k₀ - m))⁻¹) (fun _ ↦ 0) fun m hm ↦ by
      rw [Finset.mem_range] at hm
      have hinv : Filter.Tendsto (fun ω : ℝ ↦ ((ω : ℂ) ^ (k₀ - m))⁻¹) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero, show (fun ω : ℝ ↦ ‖((ω : ℂ) ^ (k₀ - m))⁻¹‖) =
          fun ω : ℝ ↦ (|ω| ^ (k₀ - m))⁻¹ by ext ω; simp [norm_pow]]
        exact tendsto_inv_atTop_zero.comp
          ((Filter.tendsto_pow_atTop (by omega)).comp Filter.tendsto_abs_atTop_atTop)
      simpa using hinv.const_mul (α m)
  have hprod : Filter.Tendsto
      (fun ω : ℝ ↦ ω ^ k₀ * ‖α k₀ + ∑ m ∈ Finset.range k₀, α m * ((ω : ℂ) ^ (k₀ - m))⁻¹‖)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_pos (norm_pos_iff.mpr hα₀) (Filter.tendsto_pow_atTop hk₀_pos.ne')
      (by simpa using (tendsto_const_nhds.add htail_zero).norm)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ω hω
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hfac : (∑ m ∈ Finset.range k₀, α m * (ω : ℂ) ^ m) + α k₀ * (ω : ℂ) ^ k₀ =
      (ω : ℂ) ^ k₀ * (α k₀ + ∑ m ∈ Finset.range k₀, α m * ((ω : ℂ) ^ (k₀ - m))⁻¹) := by
    rw [mul_add, mul_comm (α k₀) ((ω : ℂ) ^ k₀), add_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hsplit : (ω : ℂ) ^ k₀ = (ω : ℂ) ^ m * (ω : ℂ) ^ (k₀ - m) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hm)]
    calc
      α m * (ω : ℂ) ^ m = α m * ((ω : ℂ) ^ m * ((ω : ℂ) ^ (k₀ - m) * ((ω : ℂ) ^ (k₀ - m))⁻¹)) := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hω_ne), mul_one]
      _ = (ω : ℂ) ^ k₀ * (α m * ((ω : ℂ) ^ (k₀ - m))⁻¹) := by rw [hsplit]; ring
  rw [htrunc ω, Finset.sum_range_succ, hfac, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hω_pos]

/-- Any continued PDE symbol with $\Delta x \ne 0$ and at least one nonzero positive-order moment
diverges in norm as $\omega \to +\infty$. -/
theorem tendsto_norm_pdeSpectrum_atTop {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0) (s : Fin N → ℤ)
    (a : Fin N → ℝ) {d : ℕ}
    (hc : ∃ k : Fin (d + 1), 0 < (k : ℕ) ∧ continuationCoeffs d s a k ≠ 0) :
    Filter.Tendsto (fun ω : ℝ ↦ ‖pdeSpectrum Δx s a d ω‖) Filter.atTop Filter.atTop := by
  let S : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun k ↦ 0 < (k : ℕ) ∧ continuationCoeffs d s a k ≠ 0
  obtain ⟨kw, hkw_pos, hkw_ne⟩ := hc
  have hS : S.Nonempty := ⟨kw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkw_pos, hkw_ne⟩⟩
  let k₀ : Fin (d + 1) := S.max' hS
  have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hS
  have hk₀_pos : 0 < (k₀ : ℕ) := (Finset.mem_filter.mp hk₀_mem).2.1
  have hk₀_ne : continuationCoeffs d s a k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2.2
  let α : ℕ → ℂ := fun m ↦ if h : m < d + 1 then
      (continuationCoeffs d s a ⟨m, h⟩ : ℂ) * ((Δx : ℂ) ^ m / (m.factorial : ℂ)) * Complex.I ^ m
    else 0
  have hα₀ : α (k₀ : ℕ) ≠ 0 := by
    simp only [α, k₀.isLt, ↓reduceDIte]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk₀_ne)
      (div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hΔx))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))) (pow_ne_zero _ Complex.I_ne_zero)
  have hhigh : ∀ m, (k₀ : ℕ) < m → m < d + 1 → α m = 0 := fun m hgt hlt ↦ by
    have hc_zero : continuationCoeffs d s a ⟨m, hlt⟩ = 0 := by
      by_contra hne
      exact not_le_of_gt hgt (Finset.le_max' S ⟨m, hlt⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hk₀_pos hgt, hne⟩))
    simp only [α, hlt, ↓reduceDIte, hc_zero, Complex.ofReal_zero, zero_mul]
  rw [show (fun ω : ℝ ↦ ‖pdeSpectrum Δx s a d ω‖) =
      fun ω : ℝ ↦ ‖∑ m ∈ Finset.range (d + 1), α m * (ω : ℂ) ^ m‖ by
    ext ω; congr 1; rw [pdeSpectrum_apply, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [α, k.isLt, ↓reduceDIte, mul_pow]; ring]
  exact tendsto_norm_poly_atTop α hk₀_pos k₀.isLt hα₀ hhigh

/-- Any non-constant continued PDE symbol is unbounded over $\omega \in \mathbb{R}$. -/
theorem not_isBounded_range_pdeSpectrum {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0) (s : Fin N → ℤ)
    (a : Fin N → ℝ) {d : ℕ}
    (hc : ∃ k : Fin (d + 1), 0 < (k : ℕ) ∧ continuationCoeffs d s a k ≠ 0) :
    ¬ Bornology.IsBounded (Set.range (pdeSpectrum Δx s a d)) := by
  intro hbnd
  obtain ⟨M, hM⟩ := hbnd.exists_pos_norm_le
  obtain ⟨ω, hω⟩ :=
    ((tendsto_norm_pdeSpectrum_atTop hΔx s a hc).eventually (Filter.eventually_gt_atTop M)).exists
  exact not_le_of_gt hω (hM.2 _ ⟨ω, rfl⟩)

/-- Whenever $\Delta x \ne 0$ and at least one positive-order stencil moment is nonzero,
`pdeSpectrum` fails to converge uniformly to `odeSpectrum` on all of `ℝ`. -/
theorem not_tendstoUniformly_pdeSpectrum {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0) (s : Fin N → ℤ)
    (a : Fin N → ℝ) {m : ℕ} (hm : 0 < m) (hmom : (∑ j : Fin N, a j * (s j : ℝ) ^ m) ≠ 0) :
    ¬ TendstoUniformly (fun d (ω : ℝ) ↦ pdeSpectrum Δx s a d ω) (odeSpectrum Δx s a)
      Filter.atTop := by
  intro hunif
  obtain ⟨M, hM⟩ := (isBounded_range_odeSpectrum Δx s a).exists_pos_norm_le
  obtain ⟨D, hD⟩ :=
    Filter.eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hunif) 1 zero_lt_one)
  let d : ℕ := max D m
  have hc : ∃ k : Fin (d + 1), 0 < (k : ℕ) ∧ continuationCoeffs d s a k ≠ 0 :=
    ⟨⟨m, by omega⟩, hm, by simpa [continuationCoeffs_apply] using hmom⟩
  refine not_isBounded_range_pdeSpectrum hΔx s a hc (isBounded_iff_forall_norm_le.mpr ⟨M + 1, ?_⟩)
  rintro _ ⟨ω, rfl⟩
  have hlt := hD d (le_max_left D m) ω
  rw [dist_comm, dist_eq_norm] at hlt
  have hode : ‖odeSpectrum Δx s a ω‖ ≤ M := hM.2 _ ⟨ω, rfl⟩
  have htri := norm_add_le (pdeSpectrum Δx s a d ω - odeSpectrum Δx s a ω) (odeSpectrum Δx s a ω)
  rw [sub_add_cancel] at htri
  linarith

/-- The continued PDE spectrum of the motivating transport ODE ($\Delta x = 1$) does not converge
uniformly on all of `ℝ`. -/
theorem not_tendstoUniformly_pdeSpectrum_transport :
    ¬ TendstoUniformly (fun d (ω : ℝ) ↦ pdeSpectrum 1 transportStencil (transportGains 1) d ω)
        (odeSpectrum 1 transportStencil (transportGains 1)) Filter.atTop :=
  not_tendstoUniformly_pdeSpectrum one_ne_zero transportStencil (transportGains 1) zero_lt_one
    (by simp [Fin.sum_univ_two])

/-! ### Spectral Stability, Persistence of Instability, and High-Frequency Guidelines -/

/-- Spectral stability of a frequency symbol $\sigma : \mathbb{R} \to \mathbb{C}$: nonpositive real
part across all frequencies $\omega \in \mathbb{R}$. -/
def IsSpectrallyStable (σ : ℝ → ℂ) : Prop := ∀ ω : ℝ, (σ ω).re ≤ 0
@[simp] theorem isSpectrallyStable_iff (σ : ℝ → ℂ) :
    IsSpectrallyStable σ ↔ ∀ ω : ℝ, (σ ω).re ≤ 0 := by rfl

/-- Spectral instability of a frequency symbol $\sigma : \mathbb{R} \to \mathbb{C}$: strictly
positive real part at some frequency $\omega \in \mathbb{R}$. -/
def IsSpectrallyUnstable (σ : ℝ → ℂ) : Prop := ∃ ω : ℝ, 0 < (σ ω).re
@[simp] theorem isSpectrallyUnstable_iff (σ : ℝ → ℂ) :
    IsSpectrallyUnstable σ ↔ ∃ ω : ℝ, 0 < (σ ω).re := by rfl

/-- Spectral instability is the exact negation of spectral stability. -/
theorem isSpectrallyUnstable_iff_not_stable (σ : ℝ → ℂ) :
    IsSpectrallyUnstable σ ↔ ¬ IsSpectrallyStable σ := by simp [IsSpectrallyUnstable]

/-- Spectral stability is the exact negation of spectral instability. -/
theorem isSpectrallyStable_iff_not_unstable (σ : ℝ → ℂ) :
    IsSpectrallyStable σ ↔ ¬ IsSpectrallyUnstable σ := by simp [IsSpectrallyUnstable]

/-- If the original linear ODE is spectrally unstable, then there exists a threshold order `D` such
that every continued PDE of order $d \ge D$ is also spectrally unstable. -/
theorem eventually_unstable_pdeSpectrum {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ)
    (hunst : IsSpectrallyUnstable (odeSpectrum Δx s a)) :
    ∃ D : ℕ, ∀ d ≥ D, IsSpectrallyUnstable (pdeSpectrum Δx s a d) := by
  obtain ⟨ω₀, hω₀⟩ := hunst
  have hre :=
    (Complex.continuous_re.tendsto (odeSpectrum Δx s a ω₀)).comp (tendsto_pdeSpectrum Δx s a ω₀)
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp (hre.eventually (Ioi_mem_nhds hω₀))
  exact ⟨D, fun d hd ↦ ⟨ω₀, hD d hd⟩⟩

private lemma re_I_mul_ofReal_pow_odd {r : ℕ} (ω : ℝ) :
    ((Complex.I * (ω : ℂ)) ^ (2 * r + 1)).re = 0 := by
  have h : (Complex.I * (ω : ℂ)) ^ (2 * r + 1) =
      (((-1 : ℝ) ^ r * ω ^ (2 * r + 1) : ℝ) : ℂ) * Complex.I := by
    rw [pow_add, pow_mul, pow_one, mul_pow, Complex.I_sq, neg_one_mul]
    push_cast
    rw [show (-(ω : ℂ) ^ 2) = (-1 : ℂ) * (ω : ℂ) ^ 2 by ring, mul_pow, ← pow_mul]
    ring
  rw [h, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

private lemma re_I_mul_ofReal_pow_even (r : ℕ) (ω : ℝ) :
    ((Complex.I * (ω : ℂ)) ^ (2 * r)).re = (-1 : ℝ) ^ r * ω ^ (2 * r) := by
  have h : (Complex.I * (ω : ℂ)) ^ (2 * r) = (((-1 : ℝ) ^ r * ω ^ (2 * r) : ℝ) : ℂ) := by
    rw [pow_mul, mul_pow, Complex.I_sq, neg_one_mul]
    push_cast
    rw [show (-(ω : ℂ) ^ 2) = (-1 : ℂ) * (ω : ℂ) ^ 2 by ring, mul_pow, ← pow_mul]
  rw [h, Complex.ofReal_re]

/-- For odd continuation order $d$, the real part of `pdeSpectrum` at order $d$ coincides
identically with the real part at order $d - 1$. -/
theorem re_pdeSpectrum_of_odd {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) {d : ℕ}
    (hd : Odd d) (ω : ℝ) :
    (pdeSpectrum Δx s a d ω).re = (pdeSpectrum Δx s a (d - 1) ω).re := by
  obtain ⟨m, rfl⟩ := hd
  rw [Nat.add_sub_cancel, pdeSpectrum_apply, pdeSpectrum_apply, Fin.sum_univ_castSucc,
    Complex.add_re]
  have hlast : ((continuationCoeffs (2 * m + 1) s a (Fin.last (2 * m + 1)) : ℂ) *
      ((Δx : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) *
      (Complex.I * (ω : ℂ)) ^ (2 * m + 1)).re = 0 := by
    rw [show (continuationCoeffs (2 * m + 1) s a (Fin.last (2 * m + 1)) : ℂ) *
        ((Δx : ℂ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℂ)) =
        ((continuationCoeffs (2 * m + 1) s a (Fin.last (2 * m + 1)) *
          (Δx ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, re_I_mul_ofReal_pow_odd, mul_zero]
  rw [Fin.val_last, hlast, add_zero]
  refine congrArg Complex.re (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [Fin.val_castSucc, continuationCoeffs_apply]

/-- Odd continuation order $d$ has the exact same spectral stability as order $d - 1$. -/
theorem isSpectrallyStable_pdeSpectrum_odd_iff {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ)
    {d : ℕ} (hd : Odd d) :
    IsSpectrallyStable (pdeSpectrum Δx s a d) ↔
      IsSpectrallyStable (pdeSpectrum Δx s a (d - 1)) := by
  simp_rw [isSpectrallyStable_iff, re_pdeSpectrum_of_odd Δx s a hd]

/-- Odd continuation order $d$ has the exact same spectral instability as order $d - 1$. -/
theorem isSpectrallyUnstable_pdeSpectrum_odd_iff {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ)
    {d : ℕ} (hd : Odd d) :
    IsSpectrallyUnstable (pdeSpectrum Δx s a d) ↔
      IsSpectrallyUnstable (pdeSpectrum Δx s a (d - 1)) := by
  simp_rw [isSpectrallyUnstable_iff, re_pdeSpectrum_of_odd Δx s a hd]

/-- Exact real-part expansion of `pdeSpectrum` over even derivative orders $2r \le d$. -/
theorem re_pdeSpectrum_eq_even_sum {N : ℕ} (Δx : ℝ) (s : Fin N → ℤ) (a : Fin N → ℝ) (d : ℕ)
    (ω : ℝ) : (pdeSpectrum Δx s a d ω).re = ∑ r : Fin (d / 2 + 1),
      (-1 : ℝ) ^ (r : ℕ) * continuationCoeffs d s a ⟨2 * (r : ℕ), by omega⟩ *
        (Δx ^ (2 * (r : ℕ)) / ((2 * (r : ℕ)).factorial : ℝ)) * ω ^ (2 * (r : ℕ)) := by
  classical
  rw [pdeSpectrum_apply, Complex.re_sum]
  let Seven : Finset (Fin (d + 1)) := Finset.univ.filter fun k : Fin (d + 1) ↦ Even (k : ℕ)
  have hsub : (∑ k : Fin (d + 1), ((continuationCoeffs d s a k : ℂ) *
      ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) * (Complex.I * (ω : ℂ)) ^ (k : ℕ)).re) =
      ∑ k ∈ Seven, ((continuationCoeffs d s a k : ℂ) *
        ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) * (Complex.I * (ω : ℂ)) ^ (k : ℕ)).re := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro k _ hk_not
    have hodd : Odd (k : ℕ) := Nat.not_even_iff_odd.mp fun he ↦
      hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, he⟩)
    obtain ⟨m, hm⟩ := hodd
    rw [show (continuationCoeffs d s a k : ℂ) * ((Δx : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) =
      ((continuationCoeffs d s a k * (Δx ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) : ℝ) : ℂ) by
      push_cast; rfl, Complex.re_ofReal_mul, hm, re_I_mul_ofReal_pow_odd, mul_zero]
  rw [hsub]
  refine (Finset.sum_nbij' (fun r : Fin (d / 2 + 1) ↦ (⟨2 * (r : ℕ), by omega⟩ : Fin (d + 1)))
    (fun k : Fin (d + 1) ↦ (⟨(k : ℕ) / 2, by omega⟩ : Fin (d / 2 + 1)))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, by ring⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r _ ↦ Fin.ext (by simp))
    (fun k hk ↦ by
      obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hk).2
      exact Fin.ext (by simp; omega))
    fun r _ ↦ ?_).symm
  rw [show (continuationCoeffs d s a ⟨2 * (r : ℕ), by omega⟩ : ℂ) *
      ((Δx : ℂ) ^ (2 * (r : ℕ)) / ((2 * (r : ℕ)).factorial : ℂ)) =
      ((continuationCoeffs d s a ⟨2 * (r : ℕ), by omega⟩ *
        (Δx ^ (2 * (r : ℕ)) / ((2 * (r : ℕ)).factorial : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, re_I_mul_ofReal_pow_even]
  ring

/-- Largest even natural number not exceeding `d`. -/
def lastEvenOrder (d : ℕ) : ℕ := 2 * (d / 2)
@[simp] theorem lastEvenOrder_def (d : ℕ) : lastEvenOrder d = 2 * (d / 2) := by rfl

/-- `lastEvenOrder d` never exceeds `d`. -/
theorem lastEvenOrder_le (d : ℕ) : lastEvenOrder d ≤ d := by rw [lastEvenOrder_def]; omega

/-- `lastEvenOrder d` is always even. -/
theorem even_lastEvenOrder (d : ℕ) : Even (lastEvenOrder d) :=
  ⟨d / 2, by rw [lastEvenOrder_def]; ring⟩

private lemma tendsto_real_poly_atTop {M : ℕ} (β : ℕ → ℝ) {r₀ : ℕ} (hr₀_pos : 0 < r₀)
    (hr₀_lt : r₀ < M) (hβ₀ : 0 < β r₀) (hhigh : ∀ r, r₀ < r → r < M → β r = 0) :
    Filter.Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range M, β r * t ^ r) Filter.atTop Filter.atTop := by
  have htrunc : ∀ t : ℝ, (∑ r ∈ Finset.range M, β r * t ^ r) =
      ∑ r ∈ Finset.range (r₀ + 1), β r * t ^ r := fun t ↦ by
    refine (Finset.sum_subset (Finset.range_mono (by omega : r₀ + 1 ≤ M)) ?_).symm
    intro r hrM hr_not; rw [Finset.mem_range] at hrM hr_not; rw [hhigh r (by omega) hrM, zero_mul]
  have htail_zero : Filter.Tendsto
      (fun t : ℝ ↦ ∑ r ∈ Finset.range r₀, β r * (t ^ (r₀ - r))⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_finset_sum_atTop (Finset.range r₀)
      (fun r (t : ℝ) ↦ β r * (t ^ (r₀ - r))⁻¹) (fun _ ↦ 0) fun r hr ↦ by
      rw [Finset.mem_range] at hr
      simpa using
        (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by omega))).const_mul (β r)
  have hprod : Filter.Tendsto
      (fun t : ℝ ↦ t ^ r₀ * (β r₀ + ∑ r ∈ Finset.range r₀, β r * (t ^ (r₀ - r))⁻¹))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_pos hβ₀ (Filter.tendsto_pow_atTop hr₀_pos.ne')
      (by simpa using tendsto_const_nhds.add htail_zero)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
  have ht_ne : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht).ne'
  rw [htrunc t, Finset.sum_range_succ, mul_add, mul_comm (β r₀) (t ^ r₀), add_comm, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hsplit : t ^ r₀ = t ^ r * t ^ (r₀ - r) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hr)]
  calc
    t ^ r₀ * (β r * (t ^ (r₀ - r))⁻¹) =
        β r * (t ^ r * (t ^ (r₀ - r) * (t ^ (r₀ - r))⁻¹)) := by rw [hsplit]; ring
    _ = β r * t ^ r := by rw [mul_inv_cancel₀ (pow_ne_zero _ ht_ne), mul_one]

/-- When $\Delta x \ne 0$ and the highest nonzero even-order moment $c_k$ ($k > 0$) satisfies
$c_k > 0$ for $k = 4m$ or $c_k < 0$ for $k = 4m + 2$, the real part of `pdeSpectrum` diverges to
$+\infty$ as $\omega \to +\infty$. -/
theorem tendsto_re_pdeSpectrum_atTop_of_highest_even {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0)
    (s : Fin N → ℤ) (a : Fin N → ℝ) {d : ℕ} {k : Fin (d + 1)} (hk_pos : 0 < (k : ℕ))
    (hk_even : Even (k : ℕ))
    (hhigh : ∀ k' : Fin (d + 1), (k : ℕ) < (k' : ℕ) → Even (k' : ℕ) →
      continuationCoeffs d s a k' = 0)
    (hsign : (∃ m : ℕ, (k : ℕ) = 4 * m ∧ 0 < continuationCoeffs d s a k) ∨
      (∃ m : ℕ, (k : ℕ) = 4 * m + 2 ∧ continuationCoeffs d s a k < 0)) :
    Filter.Tendsto (fun ω : ℝ ↦ (pdeSpectrum Δx s a d ω).re) Filter.atTop Filter.atTop := by
  obtain ⟨r₀, hr₀_eq⟩ : ∃ r₀ : ℕ, (k : ℕ) = 2 * r₀ := by
    obtain ⟨r₀, hr₀⟩ := hk_even; exact ⟨r₀, by omega⟩
  have hr₀_pos : 0 < r₀ := by omega
  have hr₀_lt : r₀ < d / 2 + 1 := by have := k.isLt; omega
  let β : ℕ → ℝ := fun r ↦ if hr : r < d / 2 + 1 then
      (-1 : ℝ) ^ r * continuationCoeffs d s a ⟨2 * r, by omega⟩ *
        (Δx ^ (2 * r) / ((2 * r).factorial : ℝ))
    else 0
  have hfac_pos : 0 < Δx ^ (2 * r₀) / ((2 * r₀).factorial : ℝ) := by
    rw [pow_mul]
    exact div_pos (pow_pos (sq_pos_of_ne_zero hΔx) r₀) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hk_fin : (⟨2 * r₀, by omega⟩ : Fin (d + 1)) = k := Fin.ext hr₀_eq.symm
  have hβ₀ : 0 < β r₀ := by
    simp only [β, hr₀_lt, ↓reduceDIte, hk_fin]
    rcases hsign with ⟨m, hm, hc_pos⟩ | ⟨m, hm, hc_neg⟩
    · have h1 : (-1 : ℝ) ^ r₀ = 1 := by rw [show r₀ = 2 * m by omega, pow_mul]; norm_num
      rw [h1, one_mul]; exact mul_pos hc_pos hfac_pos
    · have h1 : (-1 : ℝ) ^ r₀ = -1 := by
        rw [show r₀ = 2 * m + 1 by omega, pow_add, pow_mul]; norm_num
      rw [h1, neg_one_mul]; exact mul_pos (neg_pos.mpr hc_neg) hfac_pos
  have hβ_high : ∀ r, r₀ < r → r < d / 2 + 1 → β r = 0 := fun r hgt hlt ↦ by
    have hc_zero : continuationCoeffs d s a ⟨2 * r, by omega⟩ = 0 :=
      hhigh ⟨2 * r, by omega⟩ (by simp [hr₀_eq]; omega) ⟨r, by ring⟩
    simp only [β, hlt, ↓reduceDIte, hc_zero, mul_zero, zero_mul]
  have hpoly := (tendsto_real_poly_atTop β hr₀_pos hr₀_lt hβ₀ hβ_high).comp
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
  refine hpoly.congr fun ω ↦ ?_
  simp only [Function.comp_def]
  rw [re_pdeSpectrum_eq_even_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [β, r.isLt, ↓reduceDIte, pow_mul]

/-- High-frequency artificial instability under the highest-nonzero-even-moment sign condition. -/
theorem isSpectrallyUnstable_pdeSpectrum_of_highest_even {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0)
    (s : Fin N → ℤ) (a : Fin N → ℝ) {d : ℕ} {k : Fin (d + 1)} (hk_pos : 0 < (k : ℕ))
    (hk_even : Even (k : ℕ))
    (hhigh : ∀ k' : Fin (d + 1), (k : ℕ) < (k' : ℕ) → Even (k' : ℕ) →
      continuationCoeffs d s a k' = 0)
    (hsign : (∃ m : ℕ, (k : ℕ) = 4 * m ∧ 0 < continuationCoeffs d s a k) ∨
      (∃ m : ℕ, (k : ℕ) = 4 * m + 2 ∧ continuationCoeffs d s a k < 0)) :
    IsSpectrallyUnstable (pdeSpectrum Δx s a d) :=
  ((tendsto_re_pdeSpectrum_atTop_of_highest_even hΔx s a hk_pos hk_even hhigh hsign).eventually
    (Filter.eventually_gt_atTop 0)).exists

/-- When $\Delta x \ne 0$ and the last even continuation coefficient $c_k$ ($k = 2 \lfloor d/2
\rfloor$) satisfies $c_k > 0$ for $k = 4m$ ($m \ge 1$) or $c_k < 0$ for $k = 4m + 2$, the real part
of `pdeSpectrum` diverges to $+\infty$ as $\omega \to +\infty$. -/
theorem tendsto_re_pdeSpectrum_atTop_of_lastEvenOrder {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0)
    (s : Fin N → ℤ) (a : Fin N → ℝ) {d : ℕ}
    (hsign : (∃ m : ℕ, 0 < m ∧ lastEvenOrder d = 4 * m ∧
        0 < continuationCoeffs d s a ⟨lastEvenOrder d, Nat.lt_succ_of_le (lastEvenOrder_le d)⟩) ∨
      (∃ m : ℕ, lastEvenOrder d = 4 * m + 2 ∧
        continuationCoeffs d s a ⟨lastEvenOrder d, Nat.lt_succ_of_le (lastEvenOrder_le d)⟩ < 0)) :
    Filter.Tendsto (fun ω : ℝ ↦ (pdeSpectrum Δx s a d ω).re) Filter.atTop Filter.atTop := by
  let k : Fin (d + 1) := ⟨lastEvenOrder d, Nat.lt_succ_of_le (lastEvenOrder_le d)⟩
  have hk_pos : 0 < (k : ℕ) := by
    rcases hsign with ⟨m, hm, heq, -⟩ | ⟨m, heq, -⟩ <;> simp only [k] <;> omega
  have hhigh : ∀ k' : Fin (d + 1), (k : ℕ) < (k' : ℕ) → Even (k' : ℕ) →
      continuationCoeffs d s a k' = 0 := fun k' hgt ⟨r, hr⟩ ↦ by
    exfalso; have := k'.isLt; simp only [k, lastEvenOrder_def] at hgt; omega
  refine tendsto_re_pdeSpectrum_atTop_of_highest_even hΔx s a hk_pos (even_lastEvenOrder d) hhigh ?_
  rcases hsign with ⟨m, _, heq, hc⟩ | ⟨m, heq, hc⟩
  · exact Or.inl ⟨m, heq, hc⟩
  · exact Or.inr ⟨m, heq, hc⟩

/-- Artificial spectral instability of the continued PDE when the last even term $c_k$ has $c_k > 0$
for $k = 4m$ ($m \ge 1$) or $c_k < 0$ for $k = 4m + 2$. -/
theorem isSpectrallyUnstable_pdeSpectrum_of_lastEvenOrder {N : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0)
    (s : Fin N → ℤ) (a : Fin N → ℝ) {d : ℕ}
    (hsign : (∃ m : ℕ, 0 < m ∧ lastEvenOrder d = 4 * m ∧
        0 < continuationCoeffs d s a ⟨lastEvenOrder d, Nat.lt_succ_of_le (lastEvenOrder_le d)⟩) ∨
      (∃ m : ℕ, lastEvenOrder d = 4 * m + 2 ∧
        continuationCoeffs d s a ⟨lastEvenOrder d, Nat.lt_succ_of_le (lastEvenOrder_le d)⟩ < 0)) :
    IsSpectrallyUnstable (pdeSpectrum Δx s a d) :=
  ((tendsto_re_pdeSpectrum_atTop_of_lastEvenOrder hΔx s a hsign).eventually
    (Filter.eventually_gt_atTop 0)).exists

/-! ### Transport ODE Spectral Benchmark -/

/-- The frequency symbol of the motivating transport ODE ($\Delta x = 1$) equals $e^{i \omega} - 1$.
-/
theorem odeSpectrum_transport (ω : ℝ) :
    odeSpectrum 1 transportStencil (transportGains 1) ω =
      Complex.exp (Complex.I * (ω : ℂ)) - 1 := by
  rw [odeSpectrum_apply, Fin.sum_univ_two]
  simp only [transportGains_zero, transportStencil_zero, transportGains_one, transportStencil_one]
  norm_num; ring

/-- The motivating transport ODE ($\Delta x = 1$) is spectrally stable. -/
theorem isSpectrallyStable_odeSpectrum_transport :
    IsSpectrallyStable (odeSpectrum 1 transportStencil (transportGains 1)) := by
  intro ω
  rw [odeSpectrum_transport, Complex.sub_re, Complex.one_re,
    show Complex.I * (ω : ℂ) = (ω : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im]
  linarith [Real.cos_le_one ω]

/-- The $d$-th order continued PDE symbol of the motivating transport ODE ($\Delta x = 1$) equals
$\sum_{k=1}^d (i \omega)^k / k!$. -/
theorem pdeSpectrum_transport (d : ℕ) (ω : ℝ) :
    pdeSpectrum 1 transportStencil (transportGains 1) d ω =
      ∑ k ∈ Finset.Icc 1 d, (Complex.I * (ω : ℂ)) ^ k / (k.factorial : ℂ) := by
  rw [pdeSpectrum_apply]
  induction d with
  | zero =>
    rw [Fin.sum_univ_one, continuationCoeffs_transport_zero]
    simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, show (∑ i : Fin (d + 1),
        (continuationCoeffs (d + 1) transportStencil (transportGains 1) i.castSucc : ℂ) *
          (((1 : ℝ) : ℂ) ^ (i.castSucc : ℕ) / ((i.castSucc : ℕ).factorial : ℂ)) *
          (Complex.I * (ω : ℂ)) ^ (i.castSucc : ℕ)) = ∑ k : Fin (d + 1),
        (continuationCoeffs d transportStencil (transportGains 1) k : ℂ) *
          (((1 : ℝ) : ℂ) ^ (k : ℕ) / ((k : ℕ).factorial : ℂ)) * (Complex.I * (ω : ℂ)) ^ (k : ℕ) by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_castSucc, continuationCoeffs_apply],
      ih, continuationCoeffs_transport_pos 1 (k := Fin.last (d + 1)) (by simp),
      show Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    simp only [Fin.val_last, Complex.ofReal_one, one_pow, div_one, one_mul]; ring

private lemma nonneg_of_hasDerivAt_nonneg {F F' : ℝ → ℝ} (h0 : F 0 = 0)
    (hd : ∀ x : ℝ, HasDerivAt F (F' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ F' x) {ω : ℝ}
    (hω : 0 ≤ ω) : 0 ≤ F ω := by
  have hmono : MonotoneOn F (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd x).deriv]; exact hpos x (le_of_lt (by simpa [interior_Ici] using hx)))
  simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) hω hω

private noncomputable def cosRem (n : ℕ) (ω : ℝ) : ℝ :=
  Real.cos ω - ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * ω ^ (2 * j) / ((2 * j).factorial : ℝ)

private noncomputable def sinRem (n : ℕ) (ω : ℝ) : ℝ :=
  Real.sin ω -
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * ω ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

private lemma hasDerivAt_sinRem (n : ℕ) (x : ℝ) : HasDerivAt (sinRem n) (cosRem n x) x := by
  unfold sinRem cosRem
  refine (Real.hasDerivAt_sin x).sub (HasDerivAt.fun_sum fun j _ ↦ ?_)
  have hp := (hasDerivAt_pow (2 * j + 1) x).const_mul
    ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ))
  have hfac : ((2 * j + 1).factorial : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * ((2 * j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * j)
  have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_fac : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ by ring)).congr_deriv ?_
  rw [Nat.add_sub_cancel, hfac]; field_simp [hne, hne_fac]

private lemma hasDerivAt_cosRem_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cosRem (n + 1)) (-sinRem n x) x := by
  rw [show cosRem (n + 1) = fun ω : ℝ ↦ Real.cos ω - 1 - ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (j + 1) * ω ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ) by
    ext ω; unfold cosRem; rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      Nat.mul_add]; ring]
  have hsum : HasDerivAt (fun ω : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (j + 1) * ω ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ))
      (∑ j ∈ Finset.range (n + 1),
        -((-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) x :=
    HasDerivAt.fun_sum fun j _ ↦ by
      have hp := (hasDerivAt_pow (2 * j + 2) x).const_mul
        ((-1 : ℝ) ^ (j + 1) / ((2 * j + 2).factorial : ℝ))
      have hfac : ((2 * j + 2).factorial : ℝ) =
          ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (2 * j + 1)
      have hne : ((2 * j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne_fac : ((2 * j + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ by ring)).congr_deriv ?_
      rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, hfac, pow_succ (-1 : ℝ)]
      field_simp [hne, hne_fac]
  refine (((Real.hasDerivAt_cos x).sub_const (1 : ℝ)).sub hsum).congr_deriv ?_
  unfold sinRem; rw [Finset.sum_neg_distrib]; ring

private lemma sinRem_zero (n : ℕ) : sinRem n 0 = 0 := by
  unfold sinRem; rw [Real.sin_zero, zero_sub, neg_eq_zero]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [zero_pow (by omega : 2 * j + 1 ≠ 0)]

private lemma cosRem_succ_zero (n : ℕ) : cosRem (n + 1) 0 = 0 := by
  unfold cosRem; rw [Finset.sum_range_succ' _ (n + 1), Real.cos_zero]
  rw [Finset.sum_eq_zero fun k _ ↦ by simp [zero_pow (by omega : 2 * (k + 1) ≠ 0)]]
  simp

private lemma cosRem_sign_nonneg (m : ℕ) :
    (∀ ω : ℝ, 0 ≤ ω → cosRem (2 * m) ω ≤ 0) ∧ (∀ ω : ℝ, 0 ≤ ω → 0 ≤ cosRem (2 * m + 1) ω) := by
  induction m with
  | zero =>
    have hc0 : ∀ ω : ℝ, 0 ≤ ω → cosRem 0 ω ≤ 0 := fun ω _ ↦ by
      unfold cosRem; simp [Real.cos_le_one ω]
    have hs0 : ∀ ω : ℝ, 0 ≤ ω → sinRem 0 ω ≤ 0 := fun ω hω ↦ by
      linarith [nonneg_of_hasDerivAt_nonneg (F := fun x ↦ -sinRem 0 x) (by simp [sinRem_zero])
        (fun x ↦ (hasDerivAt_sinRem 0 x).neg) (fun x hx ↦ neg_nonneg.mpr (hc0 x hx)) hω]
    exact ⟨hc0, fun ω hω ↦ nonneg_of_hasDerivAt_nonneg (cosRem_succ_zero 0)
      (hasDerivAt_cosRem_succ 0) (fun x hx ↦ neg_nonneg.mpr (hs0 x hx)) hω⟩
  | succ m ih =>
    have hs1 : ∀ ω : ℝ, 0 ≤ ω → 0 ≤ sinRem (2 * m + 1) ω := fun ω hω ↦
      nonneg_of_hasDerivAt_nonneg (sinRem_zero (2 * m + 1)) (hasDerivAt_sinRem (2 * m + 1)) ih.2 hω
    have hc2 : ∀ ω : ℝ, 0 ≤ ω → cosRem (2 * (m + 1)) ω ≤ 0 := fun ω hω ↦ by
      have h := nonneg_of_hasDerivAt_nonneg (F := fun x ↦ -cosRem (2 * m + 2) x)
        (by simp [cosRem_succ_zero (2 * m + 1)])
        (fun x ↦ (hasDerivAt_cosRem_succ (2 * m + 1) x).neg)
        (fun x hx ↦ by simpa using hs1 x hx) hω
      rw [Nat.mul_add]; linarith
    have hs2 : ∀ ω : ℝ, 0 ≤ ω → sinRem (2 * (m + 1)) ω ≤ 0 := fun ω hω ↦ by
      linarith [nonneg_of_hasDerivAt_nonneg (F := fun x ↦ -sinRem (2 * (m + 1)) x)
        (by simp [sinRem_zero]) (fun x ↦ (hasDerivAt_sinRem (2 * (m + 1)) x).neg)
        (fun x hx ↦ neg_nonneg.mpr (hc2 x hx)) hω]
    exact ⟨hc2, fun ω hω ↦ nonneg_of_hasDerivAt_nonneg (cosRem_succ_zero (2 * (m + 1)))
      (hasDerivAt_cosRem_succ (2 * (m + 1))) (fun x hx ↦ neg_nonneg.mpr (hs2 x hx)) hω⟩

private lemma cosRem_neg (n : ℕ) (ω : ℝ) : cosRem n (-ω) = cosRem n ω := by
  unfold cosRem; rw [Real.cos_neg]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul, neg_sq, ← pow_mul]

/-- Odd-count alternating Taylor partial sums of cosine bound $\cos \omega$ from below on all of
`ℝ`. -/
theorem cos_taylor_even_le_cos (m : ℕ) (ω : ℝ) :
    ∑ j ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ j * ω ^ (2 * j) / ((2 * j).factorial : ℝ) ≤
      Real.cos ω := by
  suffices h : 0 ≤ cosRem (2 * m + 1) ω by unfold cosRem at h; linarith
  rcases le_total 0 ω with hω | hω
  · exact (cosRem_sign_nonneg m).2 ω hω
  · rw [← cosRem_neg (2 * m + 1) ω]; exact (cosRem_sign_nonneg m).2 (-ω) (neg_nonneg.mpr hω)

/-- Even-count alternating Taylor partial sums of cosine bound $\cos \omega$ from above on all of
`ℝ`. -/
theorem cos_le_cos_taylor_even (m : ℕ) (ω : ℝ) :
    Real.cos ω ≤
      ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * ω ^ (2 * j) / ((2 * j).factorial : ℝ) := by
  suffices h : cosRem (2 * m) ω ≤ 0 by unfold cosRem at h; linarith
  rcases le_total 0 ω with hω | hω
  · exact (cosRem_sign_nonneg m).1 ω hω
  · rw [← cosRem_neg (2 * m) ω]; exact (cosRem_sign_nonneg m).1 (-ω) (neg_nonneg.mpr hω)

/-- At continuation order $d = 4m + 2$, the real part of the transport PDE spectrum is bounded
above by $\cos \omega - 1 \le 0$. -/
theorem re_pdeSpectrum_transport_four_mul_add_two_le (m : ℕ) (ω : ℝ) :
    (pdeSpectrum 1 transportStencil (transportGains 1) (4 * m + 2) ω).re ≤ Real.cos ω - 1 := by
  rw [re_pdeSpectrum_eq_even_sum]
  let f : ℕ → ℝ := fun r ↦ if hr : r < (4 * m + 2) / 2 + 1 then
      (-1 : ℝ) ^ r * continuationCoeffs (4 * m + 2) transportStencil (transportGains 1)
        ⟨2 * r, by omega⟩ * ((1 : ℝ) ^ (2 * r) / ((2 * r).factorial : ℝ)) * ω ^ (2 * r)
    else 0
  have hrew : (∑ r : Fin ((4 * m + 2) / 2 + 1),
      (-1 : ℝ) ^ (r : ℕ) * continuationCoeffs (4 * m + 2) transportStencil (transportGains 1)
        ⟨2 * (r : ℕ), by omega⟩ * ((1 : ℝ) ^ (2 * (r : ℕ)) / ((2 * (r : ℕ)).factorial : ℝ)) *
        ω ^ (2 * (r : ℕ))) = ∑ r ∈ Finset.range (2 * m + 2), f r := by
    rw [show 2 * m + 2 = (4 * m + 2) / 2 + 1 by omega, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [f, r.isLt, ↓reduceDIte]
  rw [hrew, Finset.sum_range_succ' _ (2 * m + 1)]
  have hf0 : f 0 = 0 := by
    simp only [f, show 0 < (4 * m + 2) / 2 + 1 by omega, ↓reduceDIte, Fin.zero_eta,
      continuationCoeffs_transport_zero, mul_zero, zero_mul]
  have hf_succ : ∀ k ∈ Finset.range (2 * m + 1), f (k + 1) =
      (-1 : ℝ) ^ (k + 1) * ω ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hlt : k + 1 < (4 * m + 2) / 2 + 1 := by omega
    simp only [f, hlt, ↓reduceDIte]
    rw [continuationCoeffs_transport_pos 1 (k := ⟨2 * (k + 1), by omega⟩) (by simp)]
    simp only [div_one, mul_one, one_pow]; ring
  rw [hf0, add_zero, Finset.sum_congr rfl hf_succ]
  have hcos := cos_taylor_even_le_cos m ω
  rw [Finset.sum_range_succ' _ (2 * m + 1)] at hcos
  simp only [pow_zero, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hcos
  linarith

/-- Complete characterization of spectrally stable valid continuations ($d \ge 1$) of the
motivating transport ODE ($\Delta x = 1$): the continued PDE is spectrally stable if and only if
$d = 1$ or $d \equiv 2, 3 \pmod 4$. -/
theorem isSpectrallyStable_pdeSpectrum_transport_iff {d : ℕ} (hd : 1 ≤ d) :
    IsSpectrallyStable (pdeSpectrum 1 transportStencil (transportGains 1) d) ↔
      d = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by
  refine ⟨fun hstab ↦ ?_, fun hmod ↦ ?_⟩
  · by_contra hbad
    push Not at hbad
    rcases hbad with ⟨hne1, hne2, hne3⟩
    have h4 : ∀ m : ℕ, 0 < m →
        IsSpectrallyUnstable (pdeSpectrum 1 transportStencil (transportGains 1) (4 * m)) :=
      fun m hm ↦ by
        refine isSpectrallyUnstable_pdeSpectrum_of_lastEvenOrder one_ne_zero transportStencil
          (transportGains 1) (Or.inl ⟨m, hm, by rw [lastEvenOrder_def]; omega, ?_⟩)
        rw [continuationCoeffs_transport_pos 1 (by simp [lastEvenOrder_def]; omega)]; norm_num
    rcases (by omega : d % 4 = 0 ∨ d % 4 = 1) with h0 | h1
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = 4 * m := ⟨d / 4, by omega⟩
      exact (isSpectrallyUnstable_iff_not_stable _).mp (h4 m (by omega)) hstab
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = 4 * m + 1 := ⟨d / 4, by omega⟩
      have hodd : Odd (4 * m + 1) := ⟨2 * m, by ring⟩
      have hstab_even : IsSpectrallyStable
          (pdeSpectrum 1 transportStencil (transportGains 1) (4 * m)) := by
        simpa using (isSpectrallyStable_pdeSpectrum_odd_iff 1 transportStencil (transportGains 1)
          hodd).mp hstab
      exact (isSpectrallyUnstable_iff_not_stable _).mp (h4 m (by omega)) hstab_even
  · rcases hmod with rfl | h2 | h3
    · have hodd1 : Odd 1 := ⟨0, rfl⟩
      rw [isSpectrallyStable_pdeSpectrum_odd_iff 1 transportStencil (transportGains 1) hodd1]
      intro ω; rw [pdeSpectrum_transport]; simp
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = 4 * m + 2 := ⟨d / 4, by omega⟩
      exact fun ω ↦ by
        linarith [re_pdeSpectrum_transport_four_mul_add_two_le m ω, Real.cos_le_one ω]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = 4 * m + 3 := ⟨d / 4, by omega⟩
      have hodd : Odd (4 * m + 3) := ⟨2 * m + 1, by ring⟩
      rw [isSpectrallyStable_pdeSpectrum_odd_iff 1 transportStencil (transportGains 1) hodd]
      change IsSpectrallyStable (pdeSpectrum 1 transportStencil (transportGains 1) (4 * m + 2))
      exact fun ω ↦ by
        linarith [re_pdeSpectrum_transport_four_mul_add_two_le m ω, Real.cos_le_one ω]

/-- Second-order continuation ($d = 2$) of the transport ODE is spectrally stable. -/
theorem isSpectrallyStable_pdeSpectrum_transport_two :
    IsSpectrallyStable (pdeSpectrum 1 transportStencil (transportGains 1) 2) :=
  (isSpectrallyStable_pdeSpectrum_transport_iff (by decide)).mpr (by decide)

/-- Fourth-order continuation ($d = 4$) of the transport ODE is spectrally unstable. -/
theorem isSpectrallyUnstable_pdeSpectrum_transport_four :
    IsSpectrallyUnstable (pdeSpectrum 1 transportStencil (transportGains 1) 4) := by
  rw [isSpectrallyUnstable_iff_not_stable,
    isSpectrallyStable_pdeSpectrum_transport_iff (by decide)]
  decide

/-- Fifth-order continuation ($d = 5$) of the transport ODE is spectrally unstable. -/
theorem isSpectrallyUnstable_pdeSpectrum_transport_five :
    IsSpectrallyUnstable (pdeSpectrum 1 transportStencil (transportGains 1) 5) := by
  rw [isSpectrallyUnstable_iff_not_stable,
    isSpectrallyStable_pdeSpectrum_transport_iff (by decide)]
  decide

end Papers.arxiv_2101_10060
