module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Gatto, "Information theoretic
   results for stationary time series and the Gaussian-generalized von Mises time series",
   arXiv:2101.08529, https://arxiv.org/abs/2101.08529. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08529.Defs
public import PaperLib.Probability.Process.SpectralRepresentation.CramerRozanov
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Stationary Complex Gaussian Time Series and Spectral Representation (Section 2.1)

Formalization of Section 2.1 (`arxiv.tex:434-540`) and the existence construction in Theorem `t200`
(`arxiv.tex:881-921, 998-1074`) of Riccardo Gatto (2021), *Information theoretic results for
stationary time series and the Gaussian-generalized von Mises time series* (`arXiv:2101.08529`):

- Herglotz representation theorem on `(-π, π]` (`herglotz_iff_existsUnique_measure_Ioc`).
- Real block covariance kernel `radSymmCovKernel`, `2n × 2n` block covariance matrix
  `realBlockCovMatrix`, `(2(k+1)) × (2(k+1))` constraint covariance matrix `sigmaK`, shift
  invariance, positive semidefiniteness, and strict positive definiteness for strictly positive
  spectral densities.
- Existence of strictly stationary centered radially symmetric complex Gaussian time series
  `radSymmGaussianLaw` / `radSymmGaussianSeries`, characterization of a.c.v.f.s
  (`acvf_iff_isPositiveDefiniteSub`), vanishing pseudo-covariance under radial symmetry
  (`pseudoCov_eq_zero_of_radiallySymmetric`), and componentwise stationarity equivalences
  (`strictStationary_iff_cov_pseudoCov_eq`).
- Cramér–Rozanov spectral representation of the Gaussian-`GvM_k` time series
  (`gaussianGvM_cramerRozanov`).

## Main declarations

- `Papers.«arxiv-2101.08529».herglotz_iff_existsUnique_measure_Ioc`
- `Papers.«arxiv-2101.08529».radSymmCovKernel`
- `Papers.«arxiv-2101.08529».realBlockCovMatrix`
- `Papers.«arxiv-2101.08529».sigmaK`
- `Papers.«arxiv-2101.08529».doubleVec`
- `Papers.«arxiv-2101.08529».radSymmGaussianLaw`
- `Papers.«arxiv-2101.08529».radSymmGaussianSeries`
- `Papers.«arxiv-2101.08529».acvf_iff_isPositiveDefiniteSub`
- `Papers.«arxiv-2101.08529».pseudoCov_eq_zero_of_radiallySymmetric`
- `Papers.«arxiv-2101.08529».strictStationary_iff_cov_pseudoCov_eq`
- `Papers.«arxiv-2101.08529».gaussianGvM_cramerRozanov`
-/

public section

namespace Papers.arxiv_2101_08529

open MeasureTheory PaperLib ProbabilityTheory Real Set Filter Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix RealInnerProductSpace

/-! ### Auxiliary private helpers -/

private theorem integral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (F : ι → α → E) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x => ∑ i ∈ s, F i x) μ ∧
      ∑ i ∈ s, ∫ x, F i x ∂μ = ∫ x, (∑ i ∈ s, F i x) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haF := hF a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun b hb => hF b (Finset.mem_insert_of_mem hb)
    refine ⟨(haF.add hs_int).congr (Eventually.of_forall fun x => by simp [Finset.sum_insert ha]),
      ?_⟩
    rw [Finset.sum_insert ha, hs_eq]
    simpa only [Finset.sum_insert ha] using (integral_add haF hs_int).symm

private theorem integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ)

private theorem integrable_mul_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P :=
  hf.integrable_mul hg

/-! ### 1. Herglotz Theorem on `(-π, π]` (`arxiv.tex:437-456`) -/

private noncomputable def circleToIoc (z : Circle) : ℝ :=
  ((@AddCircle.measurableEquivIoc (2 * π) ⟨Real.two_pi_pos⟩ (-π)
    (AddCircle.homeomorphCircle'.symm z)) : ℝ)

private theorem measurable_circleToIoc : Measurable circleToIoc :=
  measurable_subtype_coe.comp
    ((@AddCircle.measurableEquivIoc (2 * π) ⟨Real.two_pi_pos⟩ (-π)).measurable.comp
      AddCircle.homeomorphCircle'.symm.continuous.measurable)

private theorem circleToIoc_mem_Ioc (z : Circle) : circleToIoc z ∈ Set.Ioc (-π) π := by
  dsimp only [circleToIoc]
  rcases ((@AddCircle.measurableEquivIoc (2 * π) ⟨Real.two_pi_pos⟩ (-π))
    (AddCircle.homeomorphCircle'.symm z)).2 with ⟨h1, h2⟩
  exact ⟨h1, by linarith⟩

private theorem exp_circleToIoc (z : Circle) : Circle.exp (circleToIoc z) = z := by
  let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  change AddCircle.homeomorphCircle'
    ((AddCircle.equivIoc (2 * π) (-π) (AddCircle.homeomorphCircle'.symm z) : ℝ) :
      AddCircle (2 * π)) = z
  rw [AddCircle.coe_equivIoc, Homeomorph.apply_symm_apply]

private theorem circleToIoc_exp {v : ℝ} (hv : v ∈ Set.Ioc (-π) π) :
    circleToIoc (Circle.exp v) = v := by
  let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hv' : v ∈ Set.Ioc (-π) (-π + 2 * π) := ⟨hv.1, by linarith [hv.2]⟩
  have hsymm : AddCircle.homeomorphCircle'.symm (Circle.exp v) = (v : AddCircle (2 * π)) := by
    apply AddCircle.homeomorphCircle'.injective
    rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
  change (AddCircle.equivIoc (2 * π) (-π)
    (AddCircle.homeomorphCircle'.symm (Circle.exp v)) : ℝ) = v
  rw [hsymm]
  exact AddCircle.equivIoc_coe_of_mem hv'

private theorem circle_exp_zpow_eq (v : ℝ) (r : ℤ) :
    ((Circle.exp v : ℂ) ^ r) = Complex.exp (Complex.I * (r : ℂ) * (v : ℂ)) := by
  rw [Circle.coe_exp, ← Complex.exp_int_mul]
  congr 1; ring

private theorem continuous_circle_zpow (r : ℤ) : Continuous fun z : Circle => (z : ℂ) ^ r :=
  (continuous_subtype_val.comp (continuous_zpow (G := Circle) r)).congr
    fun z => Circle.coe_zpow z r

/-- **Herglotz theorem on `(-π, π]`** (`arxiv.tex:437-456`): a function `ψ : ℤ → ℂ` is
nonnegative definite (`TauCeti.IsPositiveDefiniteSub`) if and only if there exists a unique finite
Borel measure `μ` concentrated on `(-π, π]` whose Fourier coefficients are `ψ r`. -/
theorem herglotz_iff_existsUnique_measure_Ioc (ψ : ℤ → ℂ) :
    TauCeti.IsPositiveDefiniteSub ψ ↔
      ∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Ioc (-π) π)ᶜ = 0 ∧
        ∀ r : ℤ, ψ r = ∫ v, Complex.exp (Complex.I * (r : ℂ) * (v : ℂ)) ∂μ := by
  constructor
  · intro hψ
    let μ : Measure ℝ := (TauCeti.herglotzMeasure ψ).map circleToIoc
    refine ⟨μ, ⟨Measure.isFiniteMeasure_map _ _, ?_, ?_⟩, ?_⟩
    · rw [Measure.map_apply measurable_circleToIoc measurableSet_Ioc.compl]
      have hpre : circleToIoc ⁻¹' (Set.Ioc (-π) π)ᶜ = ∅ := by
        ext z; simp [circleToIoc_mem_Ioc z]
      rw [hpre, measure_empty]
    · intro r
      symm
      rw [integral_map measurable_circleToIoc.aemeasurable (by fun_prop)]
      have heq : (fun z : Circle => Complex.exp (Complex.I * (r : ℂ) * (circleToIoc z : ℂ))) =
          fun z : Circle => (z : ℂ) ^ r := by
        ext z; rw [← circle_exp_zpow_eq, exp_circleToIoc]
      rw [heq]
      exact TauCeti.integral_zpow_herglotzMeasure hψ r
    · rintro μ' ⟨hfin', hsupp', hrep'⟩
      let ν : Measure Circle := μ'.map Circle.exp
      have _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ' Circle.exp
      have hν_eq : ν = TauCeti.herglotzMeasure ψ := by
        apply TauCeti.eq_herglotzMeasure
        intro r
        rw [hrep' r]
        symm
        rw [integral_map Circle.exp.continuous.aemeasurable
          (continuous_circle_zpow r).aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall fun v => circle_exp_zpow_eq v r)
      have hmap : ν.map circleToIoc = μ' := by
        dsimp only [ν]
        rw [Measure.map_map measurable_circleToIoc Circle.exp.continuous.measurable]
        have hae : (circleToIoc ∘ Circle.exp) =ᵐ[μ'] id := by
          filter_upwards [ae_iff.2 hsupp'] with v hv
          exact circleToIoc_exp hv
        rw [Measure.map_congr hae, Measure.map_id]
      rw [← hmap, hν_eq]
  · rintro ⟨μ, ⟨hfin, _, hrep⟩, _⟩
    let ν : Measure Circle := μ.map Circle.exp
    have _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ Circle.exp
    have hrepν : ∀ r : ℤ, ψ r = ∫ z : Circle, (z : ℂ) ^ r ∂ν := by
      intro r
      rw [hrep r]
      symm
      rw [integral_map Circle.exp.continuous.aemeasurable
        (continuous_circle_zpow r).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun v => circle_exp_zpow_eq v r)
    exact (TauCeti.herglotz_existsUnique ψ).2
      ⟨ν, ⟨inferInstance, hrepν⟩, fun ν' ⟨hfin', hrep'⟩ =>
        Measure.ext_of_forall_integral_zpow_eq fun r => by rw [← hrep' r, ← hrepν r]⟩

/-! ### 2. Real Block Covariance Kernel and Matrices (`arxiv.tex:881-902, 985-990, 1005-1045`) -/

/-- Real block covariance kernel on `ℤ ⊕ ℤ` for a radially symmetric complex time series with
autocovariance function `ψ` (`arxiv.tex:1038-1045`, eq. `e122`). -/
noncomputable def radSymmCovKernel (ψ : ℤ → ℂ) : (ℤ ⊕ ℤ) → (ℤ ⊕ ℤ) → ℝ
  | Sum.inl j, Sum.inl m => (ψ (j - m)).re / 2
  | Sum.inr j, Sum.inr m => (ψ (j - m)).re / 2
  | Sum.inl j, Sum.inr m => -(ψ (j - m)).im / 2
  | Sum.inr j, Sum.inl m => (ψ (j - m)).im / 2

/-- Definitional unfolding of `radSymmCovKernel`. -/
theorem radSymmCovKernel_def (ψ : ℤ → ℂ) (a b : ℤ ⊕ ℤ) :
    radSymmCovKernel ψ a b =
      match a, b with
      | Sum.inl j, Sum.inl m => (ψ (j - m)).re / 2
      | Sum.inr j, Sum.inr m => (ψ (j - m)).re / 2
      | Sum.inl j, Sum.inr m => -(ψ (j - m)).im / 2
      | Sum.inr j, Sum.inl m => (ψ (j - m)).im / 2 := by
  cases a <;> cases b <;> rfl

@[simp]
theorem radSymmCovKernel_inl_inl (ψ : ℤ → ℂ) (j m : ℤ) :
    radSymmCovKernel ψ (Sum.inl j) (Sum.inl m) = (ψ (j - m)).re / 2 := by rfl

@[simp]
theorem radSymmCovKernel_inr_inr (ψ : ℤ → ℂ) (j m : ℤ) :
    radSymmCovKernel ψ (Sum.inr j) (Sum.inr m) = (ψ (j - m)).re / 2 := by rfl

@[simp]
theorem radSymmCovKernel_inl_inr (ψ : ℤ → ℂ) (j m : ℤ) :
    radSymmCovKernel ψ (Sum.inl j) (Sum.inr m) = -(ψ (j - m)).im / 2 := by rfl

@[simp]
theorem radSymmCovKernel_inr_inl (ψ : ℤ → ℂ) (j m : ℤ) :
    radSymmCovKernel ψ (Sum.inr j) (Sum.inl m) = (ψ (j - m)).im / 2 := by rfl

/-- The `2n × 2n` real covariance matrix `Σ_{j₁,...,jₙ}` (`arxiv.tex:881-899`, eq. `e97`) for a
centered radially symmetric stationary complex time series with a.c.v.f. `ψ`. -/
noncomputable def realBlockCovMatrix (ψ : ℤ → ℂ) {n : ℕ} (j : Fin n → ℤ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun a b => radSymmCovKernel ψ (Sum.map j j a) (Sum.map j j b)

/-- Definitional unfolding of `realBlockCovMatrix`. -/
theorem realBlockCovMatrix_def (ψ : ℤ → ℂ) {n : ℕ} (j : Fin n → ℤ) :
    realBlockCovMatrix ψ j =
      Matrix.of fun a b => radSymmCovKernel ψ (Sum.map j j a) (Sum.map j j b) := by rfl

@[simp]
theorem realBlockCovMatrix_apply (ψ : ℤ → ℂ) {n : ℕ} (j : Fin n → ℤ)
    (a b : Fin n ⊕ Fin n) :
    realBlockCovMatrix ψ j a b = radSymmCovKernel ψ (Sum.map j j a) (Sum.map j j b) := by rfl

/-- Shift invariance `Σ^{l₁,...,l_{n-1}} = Σ_{j₁,...,jₙ}` (`arxiv.tex:900-902`). -/
theorem realBlockCovMatrix_shift (ψ : ℤ → ℂ) {n : ℕ} (j : Fin n → ℤ) (r : ℤ) :
    realBlockCovMatrix ψ (fun l => j l + r) = realBlockCovMatrix ψ j := by
  ext a b; cases a <;> cases b <;> simp

/-- The `2(k + 1) × 2(k + 1)` real covariance matrix `Σ(k) = Σ_{1,...,k+1}` appearing in
Theorem `t200` (`arxiv.tex:984-990`). -/
noncomputable def sigmaK (ψ : ℤ → ℂ) (k : ℕ) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) ℝ :=
  realBlockCovMatrix ψ (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)

/-- Definitional unfolding of `sigmaK`. -/
theorem sigmaK_def (ψ : ℤ → ℂ) (k : ℕ) :
    sigmaK ψ k = realBlockCovMatrix ψ (fun l : Fin (k + 1) => (l.1 : ℤ) + 1) := by rfl

@[simp]
theorem sigmaK_apply (ψ : ℤ → ℂ) (k : ℕ) (a b : Fin (k + 1) ⊕ Fin (k + 1)) :
    sigmaK ψ k a b =
      radSymmCovKernel ψ
        (Sum.map (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)
          (fun l : Fin (k + 1) => (l.1 : ℤ) + 1) a)
        (Sum.map (fun l : Fin (k + 1) => (l.1 : ℤ) + 1)
          (fun l : Fin (k + 1) => (l.1 : ℤ) + 1) b) := by rfl

private theorem radSymmCovKernel_symm {ψ : ℤ → ℂ} (hneg : ∀ r : ℤ, ψ (-r) = conj (ψ r))
    (a b : ℤ ⊕ ℤ) : radSymmCovKernel ψ b a = radSymmCovKernel ψ a b := by
  cases a with
  | inl t =>
    cases b with
    | inl s =>
      have h := congrArg Complex.re (hneg (t - s))
      rw [show -(t - s) = s - t by ring, Complex.conj_re] at h
      simp [h]
    | inr s =>
      have h := congrArg Complex.im (hneg (t - s))
      rw [show -(t - s) = s - t by ring, Complex.conj_im] at h
      simp [h]
  | inr t =>
    cases b with
    | inl s =>
      have h := congrArg Complex.im (hneg (t - s))
      rw [show -(t - s) = s - t by ring, Complex.conj_im] at h
      simp [h]
    | inr s =>
      have h := congrArg Complex.re (hneg (t - s))
      rw [show -(t - s) = s - t by ring, Complex.conj_re] at h
      simp [h]

/-- The real block kernel `radSymmCovKernel ψ` is a valid real covariance kernel whenever `ψ` is
nonnegative definite (`arxiv.tex:1005-1015`, eq. `e382`). -/
theorem isCovarianceKernel_radSymmCovKernel {ψ : ℤ → ℂ}
    (hψ : TauCeti.IsPositiveDefiniteSub ψ) :
    ProbabilityTheory.IsCovarianceKernel (radSymmCovKernel ψ) := by
  intro I
  have hsymm : (Matrix.of fun a b : I => radSymmCovKernel ψ a.1 b.1).IsHermitian :=
    Matrix.IsHermitian.ext fun a b => by
      simpa [star_trivial] using radSymmCovKernel_symm hψ.map_neg a.1 b.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun w => ?_
  let v : I → ℤ := fun a => match a.1 with | Sum.inl t => t | Sum.inr t => t
  let c : I → ℂ := fun a =>
    match a.1 with | Sum.inl _ => (w a : ℂ) | Sum.inr _ => -Complex.I * (w a : ℂ)
  have hterm : ∀ a b : I,
      w a * (radSymmCovKernel ψ a.1 b.1 * w b) =
        (c a * conj (c b) * ψ (v a - v b)).re / 2 := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    cases a <;> cases b <;>
      simp only [c, v, radSymmCovKernel_inl_inl, radSymmCovKernel_inl_inr,
        radSymmCovKernel_inr_inl, radSymmCovKernel_inr_inr, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      ring
  have hquad : star w ⬝ᵥ ((Matrix.of fun a b : I => radSymmCovKernel ψ a.1 b.1) *ᵥ w) =
      (∑ a : I, ∑ b : I, c a * conj (c b) * ψ (v a - v b)).re / 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, Complex.re_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
  rw [hquad]
  have hnonneg : 0 ≤ (∑ a : I, ∑ b : I, c a * conj (c b) * ψ (v a - v b)).re :=
    (Complex.nonneg_iff.1 (hψ.sum_nonneg c v)).1
  linarith

/-- `realBlockCovMatrix ψ j` is positive semidefinite whenever `ψ` is nonnegative definite. -/
theorem posSemidef_realBlockCovMatrix {ψ : ℤ → ℂ} (hψ : TauCeti.IsPositiveDefiniteSub ψ)
    {n : ℕ} (j : Fin n → ℤ) :
    (realBlockCovMatrix ψ j).PosSemidef := by
  let I : Finset (ℤ ⊕ ℤ) := Finset.image (Sum.map j j) Finset.univ
  exact (isCovarianceKernel_radSymmCovKernel hψ I).submatrix fun a : Fin n ⊕ Fin n =>
    ⟨Sum.map j j a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩

private theorem realBlockCovMatrix_quadForm (ψ : ℤ → ℂ) {n : ℕ} (j : Fin n → ℤ)
    (w : Fin n ⊕ Fin n → ℝ) :
    star w ⬝ᵥ (realBlockCovMatrix ψ j *ᵥ w) =
      (∑ l : Fin n, ∑ m : Fin n,
        conj ((w (Sum.inl l) : ℂ) + Complex.I * (w (Sum.inr l) : ℂ)) *
          ψ (j l - j m) * ((w (Sum.inl m) : ℂ) + Complex.I * (w (Sum.inr m) : ℂ))).re / 2 := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fintype.sum_sum_type,
    realBlockCovMatrix_apply, Sum.map_inl, Sum.map_inr, radSymmCovKernel_inl_inl,
    radSymmCovKernel_inl_inr, radSymmCovKernel_inr_inl, radSymmCovKernel_inr_inr,
    Complex.re_sum, Finset.sum_div]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem isHermitian_quadForm_im_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (z : ι → ℂ) :
    (star z ⬝ᵥ (A *ᵥ z)).im = 0 := by
  have hconj : conj (star z ⬝ᵥ (A *ᵥ z)) = star z ⬝ᵥ (A *ᵥ z) := by
    calc conj (star z ⬝ᵥ (A *ᵥ z))
        = ∑ i : ι, ∑ j : ι, z i * conj (A i j) * conj (z j) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum,
            Finset.mul_sum, map_mul, Complex.conj_conj]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : ι, ∑ i : ι, conj (z j) * A j i * z i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hij : conj (A i j) = A j i := by simpa [Complex.star_def] using hA.apply j i
          rw [hij]; ring
      _ = star z ⬝ᵥ (A *ᵥ z) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith

/-- The real `2n × 2n` block covariance matrix `realBlockCovMatrix ψ j` is positive definite if and
only if the complex `n × n` covariance matrix `(ψ (j l - j m))` is positive definite. -/
theorem posDef_realBlockCovMatrix_iff (ψ : ℤ → ℂ) {n : ℕ} (j : Fin n → ℤ) :
    (realBlockCovMatrix ψ j).PosDef ↔ (Matrix.of fun l m : Fin n => ψ (j l - j m)).PosDef := by
  have hdot : ∀ z : Fin n → ℂ,
      star z ⬝ᵥ ((Matrix.of fun l m : Fin n => ψ (j l - j m)) *ᵥ z) =
        ∑ l : Fin n, ∑ m : Fin n, conj (z l) * ψ (j l - j m) * z m := fun z => by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  constructor
  · intro hB
    have hAherm : (Matrix.of fun l m : Fin n => ψ (j l - j m)).IsHermitian := by
      refine Matrix.IsHermitian.ext fun l m => ?_
      have hre := hB.isHermitian.apply (Sum.inl l) (Sum.inl m)
      have him := hB.isHermitian.apply (Sum.inl l) (Sum.inr m)
      simp only [realBlockCovMatrix_apply, Sum.map_inl, Sum.map_inr, radSymmCovKernel_inl_inl,
        radSymmCovKernel_inl_inr, radSymmCovKernel_inr_inl, star_trivial] at hre him
      simp only [Matrix.of_apply, Complex.star_def]
      apply Complex.ext
      · rw [Complex.conj_re]; linarith
      · rw [Complex.conj_im]; linarith
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hAherm, fun z hz => ?_⟩
    let w : Fin n ⊕ Fin n → ℝ := Sum.elim (fun l => (z l).re) (fun l => (z l).im)
    have hw : w ≠ 0 := fun h0 => hz <| funext fun l =>
      Complex.ext (by simpa [w] using congrFun h0 (Sum.inl l))
        (by simpa [w] using congrFun h0 (Sum.inr l))
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hB).2 hw
    have hq := realBlockCovMatrix_quadForm ψ j w
    have hzeq : ∀ l : Fin n, (w (Sum.inl l) : ℂ) + Complex.I * (w (Sum.inr l) : ℂ) = z l :=
      fun l => Complex.ext (by simp [w]) (by simp [w])
    simp_rw [hzeq] at hq
    rw [Complex.pos_iff]
    exact ⟨by rw [hdot]; linarith, (isHermitian_quadForm_im_zero hAherm z).symm⟩
  · intro hA
    have hBherm : (realBlockCovMatrix ψ j).IsHermitian := by
      refine Matrix.IsHermitian.ext fun a b => ?_
      simp only [star_trivial]
      cases a with
      | inl l =>
        cases b with
        | inl m =>
          have h := congrArg Complex.re (hA.isHermitian.apply l m)
          simp only [Matrix.of_apply, Complex.star_def, Complex.conj_re] at h
          simp [realBlockCovMatrix_apply, h]
        | inr m =>
          have h := congrArg Complex.im (hA.isHermitian.apply l m)
          simp only [Matrix.of_apply, Complex.star_def, Complex.conj_im] at h
          simp only [realBlockCovMatrix_apply, Sum.map_inl, Sum.map_inr, radSymmCovKernel_inl_inr,
            radSymmCovKernel_inr_inl]
          linarith
      | inr l =>
        cases b with
        | inl m =>
          have h := congrArg Complex.im (hA.isHermitian.apply l m)
          simp only [Matrix.of_apply, Complex.star_def, Complex.conj_im] at h
          simp only [realBlockCovMatrix_apply, Sum.map_inl, Sum.map_inr, radSymmCovKernel_inl_inr,
            radSymmCovKernel_inr_inl]
          linarith
        | inr m =>
          have h := congrArg Complex.re (hA.isHermitian.apply l m)
          simp only [Matrix.of_apply, Complex.star_def, Complex.conj_re] at h
          simp [realBlockCovMatrix_apply, h]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hBherm, fun w hw => ?_⟩
    let z : Fin n → ℂ := fun l => (w (Sum.inl l) : ℂ) + Complex.I * (w (Sum.inr l) : ℂ)
    have hz : z ≠ 0 := fun h0 => hw <| funext fun a => by
      cases a with
      | inl l => simpa [z] using congrArg Complex.re (congrFun h0 l)
      | inr l => simpa [z] using congrArg Complex.im (congrFun h0 l)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hA).2 hz
    rw [realBlockCovMatrix_quadForm]
    have hre : 0 < (∑ l : Fin n, ∑ m : Fin n, conj (z l) * ψ (j l - j m) * z m).re := by
      rw [← hdot]; exact (Complex.pos_iff.1 hpos).1
    dsimp only [z] at hre
    linarith

/-- If a spectral density `f` is strictly positive everywhere, then `sigmaK (acvfOfSpectral f) k`
is strictly positive definite for every `k : ℕ`. -/
theorem posDef_sigmaK_of_strictPos_spectralDensity {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) (hpos : ∀ θ, 0 < f θ) (k : ℕ) :
    (sigmaK (acvfOfSpectral f) k).PosDef := by
  rw [sigmaK_def, posDef_realBlockCovMatrix_iff]
  have hAherm : (Matrix.of fun l m : Fin (k + 1) =>
      acvfOfSpectral f (((l.1 : ℤ) + 1) - ((m.1 : ℤ) + 1))).IsHermitian :=
    Matrix.IsHermitian.ext fun l m => by
      simp only [Matrix.of_apply, Complex.star_def]
      rw [show ((m.1 : ℤ) + 1) - ((l.1 : ℤ) + 1) = -(((l.1 : ℤ) + 1) - ((m.1 : ℤ) + 1)) by ring,
        acvfOfSpectral_neg hf, Complex.conj_conj]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hAherm, fun z hz => ?_⟩
  have hle : (-π : ℝ) ≤ π := by linarith [pi_pos]
  let c : Fin (k + 1) → ℂ := fun l => conj (z l)
  let g : ℝ → ℝ := fun θ =>
    ‖∑ l : Fin (k + 1), c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 * f θ
  have hsum_eq :
      star z ⬝ᵥ ((Matrix.of fun l m : Fin (k + 1) =>
          acvfOfSpectral f (((l.1 : ℤ) + 1) - ((m.1 : ℤ) + 1))) *ᵥ z) =
        ((∫ θ in Ioc (-π) π, g θ : ℝ) : ℂ) := by
    have hrew :
        star z ⬝ᵥ ((Matrix.of fun l m : Fin (k + 1) =>
            acvfOfSpectral f (((l.1 : ℤ) + 1) - ((m.1 : ℤ) + 1))) *ᵥ z) =
          ∑ l : Fin (k + 1), ∑ m : Fin (k + 1),
            c l * conj (c m) * acvfOfSpectral f ((l.1 : ℤ) - (m.1 : ℤ)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
        Finset.mul_sum, c, Complex.conj_conj]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [show ((l.1 : ℤ) + 1) - ((m.1 : ℤ) + 1) = (l.1 : ℤ) - (m.1 : ℤ) by ring]; ring
    rw [hrew]
    have hterm : ∀ l m : Fin (k + 1),
        c l * conj (c m) * acvfOfSpectral f ((l.1 : ℤ) - (m.1 : ℤ)) =
          ∫ θ in Ioc (-π) π,
            (c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)) *
              conj (c m * Complex.exp ((m.1 : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ) := by
      intro l m
      rw [acvfOfSpectral_def, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [map_mul, ← Complex.exp_conj,
        show conj ((m.1 : ℂ) * (θ : ℂ) * Complex.I) = -((m.1 : ℂ) * (θ : ℂ) * Complex.I) by
          simp [mul_comm],
        show Complex.exp ((((l.1 : ℤ) - (m.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp (-((m.1 : ℂ) * (θ : ℂ) * Complex.I)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    simp_rw [hterm]
    have hint_lm : ∀ l m : Fin (k + 1),
        IntegrableOn
          (fun θ : ℝ => (c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)) *
            conj (c m * Complex.exp ((m.1 : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ))
          (Ioc (-π) π) volume := fun l m => by
      have hcont : Continuous (fun θ : ℝ =>
          (c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)) *
            conj (c m * Complex.exp ((m.1 : ℂ) * (θ : ℂ) * Complex.I))) := by fun_prop
      have h1 : IntervalIntegrable (fun θ : ℝ => (f θ : ℂ)) volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 <|
          hf.integrableOn_Ioc.norm.mono'
            (Complex.continuous_ofReal.measurable.comp hf.measurable).aestronglyMeasurable
            (Eventually.of_forall fun θ => by simp)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1
        (h1.continuousOn_mul hcont.continuousOn)
    have hinner : ∀ l : Fin (k + 1),
        IntegrableOn (fun θ : ℝ => ∑ m : Fin (k + 1),
          (c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)) *
            conj (c m * Complex.exp ((m.1 : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ))
          (Ioc (-π) π) volume ∧
        ∑ m : Fin (k + 1), ∫ θ in Ioc (-π) π,
          (c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)) *
            conj (c m * Complex.exp ((m.1 : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ) =
        ∫ θ in Ioc (-π) π, ∑ m : Fin (k + 1),
          (c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)) *
            conj (c m * Complex.exp ((m.1 : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ) :=
      fun l => integral_finset_sum_aux Finset.univ _ fun m _ => hint_lm l m
    simp_rw [(hinner _).2]
    rw [(integral_finset_sum_aux Finset.univ _ fun l _ => (hinner l).1).2,
      ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    set S : ℂ := ∑ l : Fin (k + 1), c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)
    have hexpand :
        ∑ l : Fin (k + 1), ∑ m : Fin (k + 1),
          (c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)) *
            conj (c m * Complex.exp ((m.1 : ℂ) * (θ : ℂ) * Complex.I)) * (f θ : ℂ) =
          S * conj S * (f θ : ℂ) := by
      simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    rw [hexpand, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [g, S, Complex.ofReal_mul]
  rw [hsum_eq, Complex.zero_lt_real]
  have hg_int : IntegrableOn g (Ioc (-π) π) volume := by
    have hcont : Continuous (fun θ : ℝ =>
        ‖∑ l : Fin (k + 1), c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2) := by
      fun_prop
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1
      (hf.intervalIntegrable.continuousOn_mul hcont.continuousOn)
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ioc (-π) π)] g :=
    Eventually.of_forall fun θ => mul_nonneg (sq_nonneg _) (hf.nonneg θ)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
  let P : Polynomial ℂ := ∑ l : Fin (k + 1), Polynomial.C (c l) * Polynomial.X ^ l.1
  have hP_ne : P ≠ 0 := by
    have hex : ∃ l₀ : Fin (k + 1), z l₀ ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    rcases hex with ⟨l₀, hl₀⟩
    intro hP0
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff l₀.1) hP0
    have hsum_coeff : P.coeff l₀.1 = c l₀ := by
      calc P.coeff l₀.1
          = (Polynomial.lcoeff ℂ l₀.1) P := rfl
        _ = ∑ l : Fin (k + 1), (Polynomial.C (c l) * Polynomial.X ^ l.1).coeff l₀.1 :=
            map_sum (Polynomial.lcoeff ℂ l₀.1) _ _
        _ = ∑ l : Fin (k + 1), if l₀.1 = l.1 then c l else 0 :=
            Finset.sum_congr rfl fun l _ => by simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        _ = c l₀ := by
            rw [Finset.sum_eq_single l₀]
            · simp
            · intro l _ hne; simp [show l₀.1 ≠ l.1 from fun heq => hne (Fin.ext heq.symm)]
            · intro h; exact absurd (Finset.mem_univ l₀) h
    rw [hsum_coeff, Polynomial.coeff_zero] at hcoeff
    exact hl₀ (by simpa [c] using congrArg conj hcoeff)
  have hzero_fin : ({θ ∈ Ioc (-π) π | g θ = 0}).Finite := by
    let φ : Ioc (-π) π → ℂ := fun x => (Circle.exp x.1 : ℂ)
    have hφ_inj : Function.Injective φ := fun x y hxy => by
      have := congrArg circleToIoc (Subtype.ext hxy : Circle.exp x.1 = Circle.exp y.1)
      rw [circleToIoc_exp x.2, circleToIoc_exp y.2] at this
      exact Subtype.ext this
    have hfin_pre : (φ ⁻¹' (P.roots.toFinset : Set ℂ)).Finite :=
      (Finset.finite_toSet P.roots.toFinset).preimage hφ_inj.injOn
    refine (hfin_pre.image Subtype.val).subset fun θ ⟨hθ, hg0⟩ => ⟨⟨θ, hθ⟩, ?_, rfl⟩
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
      Polynomial.IsRoot.def, φ]
    have hS0 : ∑ l : Fin (k + 1), c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I) = 0 :=
      norm_eq_zero.1 <| sq_eq_zero_iff.1 <| (mul_eq_zero.1 hg0).resolve_right (ne_of_gt (hpos θ))
    rw [← hS0]
    calc P.eval (Circle.exp θ : ℂ)
        = (Polynomial.evalRingHom (Circle.exp θ : ℂ)) P := rfl
      _ = ∑ l : Fin (k + 1), (Polynomial.C (c l) * Polynomial.X ^ l.1).eval (Circle.exp θ : ℂ) :=
          map_sum (Polynomial.evalRingHom (Circle.exp θ : ℂ)) _ _
      _ = ∑ l : Fin (k + 1), c l * Complex.exp ((l.1 : ℂ) * (θ : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, Circle.coe_exp, ← Complex.exp_nat_mul]
          congr 2; ring
  have hvol : volume (Function.support g ∩ Ioc (-π) π) = volume (Ioc (-π) π) := by
    have hmeas0 : volume (Ioc (-π) π \ (Function.support g ∩ Ioc (-π) π)) = 0 := by
      have hdiff : Ioc (-π) π \ (Function.support g ∩ Ioc (-π) π) = {θ ∈ Ioc (-π) π | g θ = 0} := by
        ext θ; simp [Function.mem_support]
      rw [hdiff]; exact hzero_fin.measure_zero volume
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    have hunion : Ioc (-π) π ⊆
        (Function.support g ∩ Ioc (-π) π) ∪ (Ioc (-π) π \ (Function.support g ∩ Ioc (-π) π)) :=
      fun θ hθ => by
        by_cases h : θ ∈ Function.support g ∩ Ioc (-π) π
        · exact Or.inl h
        · exact Or.inr ⟨hθ, h⟩
    calc volume (Ioc (-π) π)
        ≤ volume ((Function.support g ∩ Ioc (-π) π) ∪
            (Ioc (-π) π \ (Function.support g ∩ Ioc (-π) π))) := measure_mono hunion
      _ ≤ volume (Function.support g ∩ Ioc (-π) π) +
            volume (Ioc (-π) π \ (Function.support g ∩ Ioc (-π) π)) := measure_union_le _ _
      _ = volume (Function.support g ∩ Ioc (-π) π) := by rw [hmeas0, add_zero]
  rw [hvol, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.2 (by linarith [pi_pos])

/-! ### 3. Strictly Stationary Centered Radially Symmetric Complex Gaussian Time Series -/

/-- The `2n`-dimensional real double vector `(Re X_{j₁}, ..., Re X_{jₙ}, Im X_{j₁}, ..., Im X_{jₙ})`
in `EuclideanSpace ℝ (Fin n ⊕ Fin n)` (`arxiv.tex:216-220, 877-888`, eq. `e42`). -/
def doubleVec {Ω : Type*} (X : ℤ → Ω → ℂ) {n : ℕ} (j : Fin n → ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun l => (X (j l) ω).re) (fun l => (X (j l) ω).im))

/-- Definitional unfolding of `doubleVec`. -/
theorem doubleVec_def {Ω : Type*} (X : ℤ → Ω → ℂ) {n : ℕ} (j : Fin n → ℤ) (ω : Ω) :
    doubleVec X j ω =
      WithLp.toLp 2 (Sum.elim (fun l => (X (j l) ω).re) (fun l => (X (j l) ω).im)) := by rfl

@[simp]
theorem doubleVec_inl {Ω : Type*} (X : ℤ → Ω → ℂ) {n : ℕ} (j : Fin n → ℤ) (ω : Ω)
    (l : Fin n) :
    doubleVec X j ω (Sum.inl l) = (X (j l) ω).re := by rfl

@[simp]
theorem doubleVec_inr {Ω : Type*} (X : ℤ → Ω → ℂ) {n : ℕ} (j : Fin n → ℤ) (ω : Ω)
    (l : Fin n) :
    doubleVec X j ω (Sum.inr l) = (X (j l) ω).im := by rfl

theorem measurable_doubleVec {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℂ}
    (hX : ∀ t, Measurable (X t)) {n : ℕ} (j : Fin n → ℤ) :
    Measurable (doubleVec X j) := by
  refine (MeasurableEquiv.toLp 2 (Fin n ⊕ Fin n → ℝ)).measurable.comp ?_
  refine Measurable.of_eval fun a => ?_
  cases a with
  | inl l => exact Complex.continuous_re.measurable.comp (hX (j l))
  | inr l => exact Complex.continuous_im.measurable.comp (hX (j l))

/-- Canonical law on `(ℤ ⊕ ℤ) → ℝ` of a strictly stationary centered radially symmetric complex
Gaussian time series with autocovariance function `ψ` (`arxiv.tex:998-1074`). -/
noncomputable def radSymmGaussianLaw (ψ : ℤ → ℂ) (hψ : TauCeti.IsPositiveDefiniteSub ψ) :
    Measure ((ℤ ⊕ ℤ) → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw 0 (radSymmCovKernel ψ)
    (isCovarianceKernel_radSymmCovKernel hψ)

/-- Definitional unfolding of `radSymmGaussianLaw`. -/
theorem radSymmGaussianLaw_def (ψ : ℤ → ℂ) (hψ : TauCeti.IsPositiveDefiniteSub ψ) :
    radSymmGaussianLaw ψ hψ =
      ProbabilityTheory.gaussianProcessLaw 0 (radSymmCovKernel ψ)
        (isCovarianceKernel_radSymmCovKernel hψ) := by rfl

theorem isProbabilityMeasure_radSymmGaussianLaw (ψ : ℤ → ℂ)
    (hψ : TauCeti.IsPositiveDefiniteSub ψ) :
    IsProbabilityMeasure (radSymmGaussianLaw ψ hψ) := by
  rw [radSymmGaussianLaw_def]; infer_instance

/-- Coordinate complex Gaussian time series `X_j(ω) = ω(inl j) + i ω(inr j)` on `(ℤ ⊕ ℤ) → ℝ`. -/
def radSymmGaussianSeries (j : ℤ) (ω : (ℤ ⊕ ℤ) → ℝ) : ℂ :=
  (ω (Sum.inl j) : ℂ) + Complex.I * (ω (Sum.inr j) : ℂ)

/-- Definitional unfolding of `radSymmGaussianSeries`. -/
theorem radSymmGaussianSeries_def (j : ℤ) (ω : (ℤ ⊕ ℤ) → ℝ) :
    radSymmGaussianSeries j ω = (ω (Sum.inl j) : ℂ) + Complex.I * (ω (Sum.inr j) : ℂ) := by rfl

@[simp]
theorem radSymmGaussianSeries_re (j : ℤ) (ω : (ℤ ⊕ ℤ) → ℝ) :
    (radSymmGaussianSeries j ω).re = ω (Sum.inl j) := by simp [radSymmGaussianSeries_def]

@[simp]
theorem radSymmGaussianSeries_im (j : ℤ) (ω : (ℤ ⊕ ℤ) → ℝ) :
    (radSymmGaussianSeries j ω).im = ω (Sum.inr j) := by simp [radSymmGaussianSeries_def]

theorem measurable_radSymmGaussianSeries (j : ℤ) : Measurable (radSymmGaussianSeries j) := by
  unfold radSymmGaussianSeries
  exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (Sum.inl j))).add
    (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (Sum.inr j))))

private theorem memLp_eval_radSymmGaussianLaw (ψ : ℤ → ℂ)
    (hψ : TauCeti.IsPositiveDefiniteSub ψ) (a : ℤ ⊕ ℤ) :
    MemLp (fun ω : (ℤ ⊕ ℤ) → ℝ => ω a) 2 (radSymmGaussianLaw ψ hψ) := by
  rw [radSymmGaussianLaw_def]
  have hlaw := ProbabilityTheory.hasLaw_eval_gaussianProcessLaw 0 (radSymmCovKernel ψ)
    (isCovarianceKernel_radSymmCovKernel hψ) a
  have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (radSymmCovKernel ψ a a).toNNReal) :=
    IsGaussian.memLp_two_id
  have hid_map : MemLp (id : ℝ → ℝ) 2
      ((ProbabilityTheory.gaussianProcessLaw 0 (radSymmCovKernel ψ)
        (isCovarianceKernel_radSymmCovKernel hψ)).map (fun ω => ω a)) :=
    hlaw.map_eq.symm ▸ hid
  exact (memLp_map_measure_iff hid_map.aestronglyMeasurable hlaw.aemeasurable).1 hid_map

theorem memLp_radSymmGaussianSeries (ψ : ℤ → ℂ) (hψ : TauCeti.IsPositiveDefiniteSub ψ) (j : ℤ) :
    MemLp (radSymmGaussianSeries j) 2 (radSymmGaussianLaw ψ hψ) :=
  ((memLp_eval_radSymmGaussianLaw ψ hψ (Sum.inl j)).continuousLinearMap_comp Complex.ofRealCLM).add
    (((memLp_eval_radSymmGaussianLaw ψ hψ (Sum.inr j)).continuousLinearMap_comp
      Complex.ofRealCLM).const_mul Complex.I)

theorem integral_radSymmGaussianSeries (ψ : ℤ → ℂ) (hψ : TauCeti.IsPositiveDefiniteSub ψ)
    (j : ℤ) :
    ∫ ω, radSymmGaussianSeries j ω ∂(radSymmGaussianLaw ψ hψ) = 0 := by
  have _ := isProbabilityMeasure_radSymmGaussianLaw ψ hψ
  have h1 : Integrable (fun ω : (ℤ ⊕ ℤ) → ℝ => (ω (Sum.inl j) : ℂ)) (radSymmGaussianLaw ψ hψ) :=
    ((memLp_eval_radSymmGaussianLaw ψ hψ (Sum.inl j)).integrable one_le_two).ofReal
  have h2 : Integrable (fun ω : (ℤ ⊕ ℤ) → ℝ => Complex.I * (ω (Sum.inr j) : ℂ))
      (radSymmGaussianLaw ψ hψ) :=
    (((memLp_eval_radSymmGaussianLaw ψ hψ (Sum.inr j)).integrable one_le_two).ofReal).const_mul _
  simp_rw [radSymmGaussianSeries_def]
  rw [integral_add h1 h2, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  have he1 : ∫ ω, ω (Sum.inl j) ∂(radSymmGaussianLaw ψ hψ) = 0 :=
    ProbabilityTheory.integral_eval_gaussianProcessLaw 0 (radSymmCovKernel ψ)
      (isCovarianceKernel_radSymmCovKernel hψ) (Sum.inl j)
  have he2 : ∫ ω, ω (Sum.inr j) ∂(radSymmGaussianLaw ψ hψ) = 0 :=
    ProbabilityTheory.integral_eval_gaussianProcessLaw 0 (radSymmCovKernel ψ)
      (isCovarianceKernel_radSymmCovKernel hψ) (Sum.inr j)
  simp [he1, he2]

private theorem integral_mul_eval_radSymmGaussianLaw (ψ : ℤ → ℂ)
    (hψ : TauCeti.IsPositiveDefiniteSub ψ) (a b : ℤ ⊕ ℤ) :
    ∫ ω, ω a * ω b ∂(radSymmGaussianLaw ψ hψ) = radSymmCovKernel ψ a b := by
  have _ := isProbabilityMeasure_radSymmGaussianLaw ψ hψ
  have hcov : cov[fun ω => ω a, fun ω => ω b; radSymmGaussianLaw ψ hψ] =
      radSymmCovKernel ψ a b :=
    ProbabilityTheory.covariance_eval_gaussianProcessLaw 0 (radSymmCovKernel ψ)
      (isCovarianceKernel_radSymmCovKernel hψ) a b
  have hcov_eq := covariance_eq_sub
    (memLp_eval_radSymmGaussianLaw ψ hψ a) (memLp_eval_radSymmGaussianLaw ψ hψ b)
  have hma : ∫ ω, ω a ∂(radSymmGaussianLaw ψ hψ) = 0 :=
    ProbabilityTheory.integral_eval_gaussianProcessLaw 0 (radSymmCovKernel ψ)
      (isCovarianceKernel_radSymmCovKernel hψ) a
  have hmb : ∫ ω, ω b ∂(radSymmGaussianLaw ψ hψ) = 0 :=
    ProbabilityTheory.integral_eval_gaussianProcessLaw 0 (radSymmCovKernel ψ)
      (isCovarianceKernel_radSymmCovKernel hψ) b
  simp only [Pi.mul_apply, hma, hmb, mul_zero, sub_zero] at hcov_eq
  linarith

/-- Autocovariance function of `radSymmGaussianSeries`:
`E[X_j conj(X_m)] = ψ(j - m)` (`arxiv.tex:1051-1059`). -/
theorem acvf_radSymmGaussianSeries (ψ : ℤ → ℂ) (hψ : TauCeti.IsPositiveDefiniteSub ψ) (j m : ℤ) :
    ∫ ω, radSymmGaussianSeries j ω * conj (radSymmGaussianSeries m ω)
        ∂(radSymmGaussianLaw ψ hψ) = ψ (j - m) := by
  have _ := isProbabilityMeasure_radSymmGaussianLaw ψ hψ
  have hint : ∀ a b : ℤ ⊕ ℤ, Integrable (fun ω : (ℤ ⊕ ℤ) → ℝ => ω a * ω b)
      (radSymmGaussianLaw ψ hψ) := fun a b =>
    integrable_mul_fun (memLp_eval_radSymmGaussianLaw ψ hψ a)
      (memLp_eval_radSymmGaussianLaw ψ hψ b)
  have hfun : (fun ω : (ℤ ⊕ ℤ) → ℝ =>
      radSymmGaussianSeries j ω * conj (radSymmGaussianSeries m ω)) =
      fun ω => ((ω (Sum.inl j) * ω (Sum.inl m) + ω (Sum.inr j) * ω (Sum.inr m) : ℝ) : ℂ) +
        Complex.I * ((ω (Sum.inr j) * ω (Sum.inl m) - ω (Sum.inl j) * ω (Sum.inr m) : ℝ) : ℂ) := by
    ext ω
    simp only [radSymmGaussianSeries_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf; simp [Complex.I_sq]
  rw [hfun, integral_add
    ((hint (Sum.inl j) (Sum.inl m)).add (hint (Sum.inr j) (Sum.inr m))).ofReal
    (((hint (Sum.inr j) (Sum.inl m)).sub (hint (Sum.inl j) (Sum.inr m))).ofReal.const_mul _),
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_add (hint (Sum.inl j) (Sum.inl m)) (hint (Sum.inr j) (Sum.inr m)),
    integral_sub (hint (Sum.inr j) (Sum.inl m)) (hint (Sum.inl j) (Sum.inr m)),
    integral_mul_eval_radSymmGaussianLaw, integral_mul_eval_radSymmGaussianLaw,
    integral_mul_eval_radSymmGaussianLaw, integral_mul_eval_radSymmGaussianLaw]
  simp only [radSymmCovKernel_inl_inl, radSymmCovKernel_inr_inr, radSymmCovKernel_inr_inl,
    radSymmCovKernel_inl_inr]
  apply Complex.ext
  · simp
  · simp; ring

/-- Vanishing pseudo-covariance of `radSymmGaussianSeries`:
`E[X_j X_m] = 0` (`arxiv.tex:1062-1070`). -/
theorem pseudoCov_radSymmGaussianSeries (ψ : ℤ → ℂ) (hψ : TauCeti.IsPositiveDefiniteSub ψ)
    (j m : ℤ) :
    ∫ ω, radSymmGaussianSeries j ω * radSymmGaussianSeries m ω
        ∂(radSymmGaussianLaw ψ hψ) = 0 := by
  have _ := isProbabilityMeasure_radSymmGaussianLaw ψ hψ
  have hint : ∀ a b : ℤ ⊕ ℤ, Integrable (fun ω : (ℤ ⊕ ℤ) → ℝ => ω a * ω b)
      (radSymmGaussianLaw ψ hψ) := fun a b =>
    integrable_mul_fun (memLp_eval_radSymmGaussianLaw ψ hψ a)
      (memLp_eval_radSymmGaussianLaw ψ hψ b)
  have hfun : (fun ω : (ℤ ⊕ ℤ) → ℝ =>
      radSymmGaussianSeries j ω * radSymmGaussianSeries m ω) =
      fun ω => ((ω (Sum.inl j) * ω (Sum.inl m) - ω (Sum.inr j) * ω (Sum.inr m) : ℝ) : ℂ) +
        Complex.I * ((ω (Sum.inr j) * ω (Sum.inl m) + ω (Sum.inl j) * ω (Sum.inr m) : ℝ) : ℂ) := by
    ext ω
    simp only [radSymmGaussianSeries_def]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [hfun, integral_add
    ((hint (Sum.inl j) (Sum.inl m)).sub (hint (Sum.inr j) (Sum.inr m))).ofReal
    (((hint (Sum.inr j) (Sum.inl m)).add (hint (Sum.inl j) (Sum.inr m))).ofReal.const_mul _),
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_sub (hint (Sum.inl j) (Sum.inl m)) (hint (Sum.inr j) (Sum.inr m)),
    integral_add (hint (Sum.inr j) (Sum.inl m)) (hint (Sum.inl j) (Sum.inr m)),
    integral_mul_eval_radSymmGaussianLaw, integral_mul_eval_radSymmGaussianLaw,
    integral_mul_eval_radSymmGaussianLaw, integral_mul_eval_radSymmGaussianLaw]
  simp only [radSymmCovKernel_inl_inl, radSymmCovKernel_inr_inr, radSymmCovKernel_inr_inl,
    radSymmCovKernel_inl_inr]
  apply Complex.ext
  · simp
  · simp; ring

/-- The double finite-dimensional vector `(Re X_{j₁}, ..., Im X_{jₙ})` of `radSymmGaussianSeries`
has law `multivariateGaussian 0 (realBlockCovMatrix ψ j)` (`arxiv.tex:879-899, 1018-1043`). -/
theorem hasLaw_doubleVec_radSymmGaussianSeries (ψ : ℤ → ℂ)
    (hψ : TauCeti.IsPositiveDefiniteSub ψ) {n : ℕ} (j : Fin n → ℤ) :
    HasLaw (doubleVec radSymmGaussianSeries j)
      (multivariateGaussian 0 (realBlockCovMatrix ψ j)) (radSymmGaussianLaw ψ hψ) := by
  have _ := isProbabilityMeasure_radSymmGaussianLaw ψ hψ
  have hmeas : Measurable (doubleVec radSymmGaussianSeries j) :=
    measurable_doubleVec measurable_radSymmGaussianSeries j
  refine ⟨hmeas.aemeasurable, ?_⟩
  let I : Finset (ℤ ⊕ ℤ) := Finset.image (Sum.map j j) Finset.univ
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => WithLp.toLp 2 (fun a : Fin n ⊕ Fin n =>
          y ⟨Sum.map j j a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
        map_add' := fun _ _ => by ext a; rfl
        map_smul' := fun _ _ => by ext a; rfl }
  have hcomp : doubleVec radSymmGaussianSeries j = L ∘ I.restrict := by
    ext ω a; cases a <;> simp [L, doubleVec_def, radSymmGaussianSeries_def]
  have hmap_eq : (radSymmGaussianLaw ψ hψ).map (doubleVec radSymmGaussianSeries j) =
      (gaussianProjectiveFamily 0 (radSymmCovKernel ψ) I).map L := by
    rw [hcomp, ← Measure.map_map L.continuous.measurable (Finset.measurable_restrict I),
      radSymmGaussianLaw_def, ProbabilityTheory.map_restrict_gaussianProcessLaw]
  have _ : IsGaussian ((radSymmGaussianLaw ψ hψ).map (doubleVec radSymmGaussianSeries j)) := by
    rw [hmap_eq]; infer_instance
  have hmemLp : MemLp id 2 ((radSymmGaussianLaw ψ hψ).map (doubleVec radSymmGaussianSeries j)) :=
    IsGaussian.memLp_two_id
  have _ : IsProbabilityMeasure
      ((radSymmGaussianLaw ψ hψ).map (doubleVec radSymmGaussianSeries j)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian',
      integral_map hmeas.aemeasurable aestronglyMeasurable_id]
    have hint_dv : Integrable (doubleVec radSymmGaussianSeries j) (radSymmGaussianLaw ψ hψ) :=
      ((memLp_map_measure_iff hmemLp.aestronglyMeasurable hmeas.aemeasurable).1 hmemLp).integrable
        one_le_two
    ext a
    change (EuclideanSpace.proj (𝕜 := ℝ) a)
      (∫ ω, doubleVec radSymmGaussianSeries j ω ∂(radSymmGaussianLaw ψ hψ)) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm hint_dv]
    have hcoord : (fun ω => (EuclideanSpace.proj (𝕜 := ℝ) a)
          (doubleVec radSymmGaussianSeries j ω)) = fun ω => ω (Sum.map j j a) := by
      ext ω; cases a <;> simp [doubleVec_def, radSymmGaussianSeries_def]
    rw [hcoord]
    exact ProbabilityTheory.integral_eval_gaussianProcessLaw 0 (radSymmCovKernel ψ)
      (isCovarianceKernel_radSymmCovKernel hψ) (Sum.map j j a)
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix _ hmemLp,
      covarianceBilin_multivariateGaussian (posSemidef_realBlockCovMatrix hψ j)]
    have hcov_eq : TauCeti.covMatrix
        ((radSymmGaussianLaw ψ hψ).map (doubleVec radSymmGaussianSeries j)) =
        realBlockCovMatrix ψ j := by
      ext a b
      rw [TauCeti.covMatrix_apply,
        covariance_map (by fun_prop) (by fun_prop) hmeas.aemeasurable]
      have ha : (fun ω => doubleVec radSymmGaussianSeries j ω a) =
          fun ω => ω (Sum.map j j a) := by
        ext ω; cases a <;> simp [doubleVec_def, radSymmGaussianSeries_def]
      have hb : (fun ω => doubleVec radSymmGaussianSeries j ω b) =
          fun ω => ω (Sum.map j j b) := by
        ext ω; cases b <;> simp [doubleVec_def, radSymmGaussianSeries_def]
      change cov[fun ω => doubleVec radSymmGaussianSeries j ω a,
          fun ω => doubleVec radSymmGaussianSeries j ω b; radSymmGaussianLaw ψ hψ] =
        realBlockCovMatrix ψ j a b
      rw [ha, hb, realBlockCovMatrix_apply]
      exact ProbabilityTheory.covariance_eval_gaussianProcessLaw 0 (radSymmCovKernel ψ)
        (isCovarianceKernel_radSymmCovKernel hψ) (Sum.map j j a) (Sum.map j j b)
    rw [hcov_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl

/-- Strict stationarity (shift invariance of double f.d.d., `arxiv.tex:216-220`, eq. `e42`) of
`radSymmGaussianSeries`. -/
theorem strictStationary_radSymmGaussianSeries (ψ : ℤ → ℂ)
    (hψ : TauCeti.IsPositiveDefiniteSub ψ) {n : ℕ} (j : Fin n → ℤ) (r : ℤ) :
    (radSymmGaussianLaw ψ hψ).map (doubleVec radSymmGaussianSeries (fun l => j l + r)) =
      (radSymmGaussianLaw ψ hψ).map (doubleVec radSymmGaussianSeries j) := by
  rw [(hasLaw_doubleVec_radSymmGaussianSeries ψ hψ (fun l => j l + r)).map_eq,
    (hasLaw_doubleVec_radSymmGaussianSeries ψ hψ j).map_eq, realBlockCovMatrix_shift]

private theorem cov_linComb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f₁ f₂ g₁ g₂ : Ω → ℝ}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ)
    (a₁ a₂ b₁ b₂ : ℝ) :
    cov[fun ω => a₁ * f₁ ω + a₂ * f₂ ω, fun ω => b₁ * g₁ ω + b₂ * g₂ ω; μ] =
      a₁ * b₁ * cov[f₁, g₁; μ] + a₁ * b₂ * cov[f₁, g₂; μ] +
        a₂ * b₁ * cov[f₂, g₁; μ] + a₂ * b₂ * cov[f₂, g₂; μ] := by
  change cov[(fun ω => a₁ * f₁ ω) + (fun ω => a₂ * f₂ ω),
      (fun ω => b₁ * g₁ ω) + (fun ω => b₂ * g₂ ω); μ] = _
  rw [covariance_add_left (hf₁.const_mul a₁) (hf₂.const_mul a₂)
      ((hg₁.const_mul b₁).add (hg₂.const_mul b₂)),
    covariance_add_right (hf₁.const_mul a₁) (hg₁.const_mul b₁) (hg₂.const_mul b₂),
    covariance_add_right (hf₂.const_mul a₂) (hg₁.const_mul b₁) (hg₂.const_mul b₂)]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- Radial symmetry (`e^{iθ} X ~ X`, `arxiv.tex:917-921`) of `radSymmGaussianSeries` for all
angles `θ : ℝ`. -/
theorem radiallySymmetric_radSymmGaussianSeries (ψ : ℤ → ℂ)
    (hψ : TauCeti.IsPositiveDefiniteSub ψ) (θ : ℝ) {n : ℕ} (j : Fin n → ℤ) :
    (radSymmGaussianLaw ψ hψ).map
        (doubleVec (fun l ω => Complex.exp ((θ : ℂ) * Complex.I) * radSymmGaussianSeries l ω) j) =
      (radSymmGaussianLaw ψ hψ).map (doubleVec radSymmGaussianSeries j) := by
  let R : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 (Sum.elim
          (fun l => Real.cos θ * x (Sum.inl l) + (-Real.sin θ) * x (Sum.inr l))
          (fun l => Real.sin θ * x (Sum.inl l) + Real.cos θ * x (Sum.inr l)))
        map_add' := fun _ _ => by ext a; cases a <;> simp <;> ring
        map_smul' := fun _ _ => by ext a; cases a <;> simp <;> ring }
  have hcomp :
      doubleVec (fun l ω => Complex.exp ((θ : ℂ) * Complex.I) * radSymmGaussianSeries l ω) j =
        R ∘ doubleVec radSymmGaussianSeries j := by
    ext ω a
    cases a with
    | inl l =>
      simp only [doubleVec_inl, Function.comp_apply, R, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inl, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        doubleVec_inr, radSymmGaussianSeries_re, radSymmGaussianSeries_im]
      ring
    | inr l =>
      simp only [doubleVec_inr, Function.comp_apply, R, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Sum.elim_inr, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        doubleVec_inl, radSymmGaussianSeries_re, radSymmGaussianSeries_im]
      ring
  have hlaw := hasLaw_doubleVec_radSymmGaussianSeries ψ hψ j
  rw [hcomp, ← Measure.map_map R.continuous.measurable
    (measurable_doubleVec measurable_radSymmGaussianSeries j), hlaw.map_eq]
  set μ := multivariateGaussian 0 (realBlockCovMatrix ψ j)
  have _ : IsGaussian (μ.map R) := inferInstance
  have hmemR : MemLp id 2 (μ.map R) := IsGaussian.memLp_two_id
  have hmemμ : MemLp id 2 μ := IsGaussian.memLp_two_id
  have _ : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff R.continuous.aemeasurable).2 inferInstance
  apply IsGaussian.ext
  · rw [integral_map R.continuous.aemeasurable aestronglyMeasurable_id]
    change ∫ x, R (id x) ∂μ = μ[id]
    rw [R.integral_comp_comm (hmemμ.integrable one_le_two), integral_id_multivariateGaussian']
    exact map_zero R
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix _ hmemR,
      covarianceBilin_multivariateGaussian (posSemidef_realBlockCovMatrix hψ j)]
    have hS : (realBlockCovMatrix ψ j).PosSemidef := posSemidef_realBlockCovMatrix hψ j
    have hcoord : ∀ a : Fin n ⊕ Fin n,
        MemLp (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) => z a) 2 μ := fun a =>
      hmemμ.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) a)
    have hcov_μ : ∀ a b : Fin n ⊕ Fin n,
        cov[fun z => z a, fun z => z b; μ] = realBlockCovMatrix ψ j a b :=
      fun a b => covariance_eval_multivariateGaussian hS a b
    have hcov_eq : TauCeti.covMatrix (μ.map R) = realBlockCovMatrix ψ j := by
      ext a b
      rw [TauCeti.covMatrix_apply,
        covariance_map (by fun_prop) (by fun_prop) R.continuous.aemeasurable]
      change cov[fun z => R z a, fun z => R z b; μ] = realBlockCovMatrix ψ j a b
      have hc2 := Real.cos_sq_add_sin_sq θ
      cases a <;> cases b <;>
        (dsimp only [R, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr]
         rw [cov_linComb (hcoord _) (hcoord _) (hcoord _) (hcoord _)]
         simp only [hcov_μ, realBlockCovMatrix_apply, Sum.map_inl, Sum.map_inr,
           radSymmCovKernel_inl_inl, radSymmCovKernel_inl_inr, radSymmCovKernel_inr_inl,
           radSymmCovKernel_inr_inr])
      · linear_combination ((ψ (j _ - j _)).re / 2) * hc2
      · linear_combination (-(ψ (j _ - j _)).im / 2) * hc2
      · linear_combination ((ψ (j _ - j _)).im / 2) * hc2
      · linear_combination ((ψ (j _ - j _)).re / 2) * hc2
    rw [hcov_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl

/-- **Characterization of autocovariance functions** (`arxiv.tex:457-464`): a function `ψ : ℤ → ℂ`
is the a.c.v.f. of a strictly stationary centered `L²` complex-valued time series if and only if
`ψ` is nonnegative definite (`TauCeti.IsPositiveDefiniteSub`). -/
theorem acvf_iff_isPositiveDefiniteSub (ψ : ℤ → ℂ) :
    TauCeti.IsPositiveDefiniteSub ψ ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℤ → Ω → ℂ),
        (∀ j, MemLp (X j) 2 P) ∧
        (∀ j, ∫ ω, X j ω ∂P = 0) ∧
        (∀ (n : ℕ) (j : Fin n → ℤ) (r : ℤ),
          P.map (doubleVec X (fun l => j l + r)) = P.map (doubleVec X j)) ∧
        (∀ j m, ∫ ω, X j ω * conj (X m ω) ∂P = ψ (j - m)) := by
  constructor
  · intro hψ
    exact ⟨(ℤ ⊕ ℤ) → ℝ, inferInstance, radSymmGaussianLaw ψ hψ,
      isProbabilityMeasure_radSymmGaussianLaw ψ hψ, radSymmGaussianSeries,
      memLp_radSymmGaussianSeries ψ hψ, integral_radSymmGaussianSeries ψ hψ,
      fun _ j r => strictStationary_radSymmGaussianSeries ψ hψ j r,
      acvf_radSymmGaussianSeries ψ hψ⟩
  · rintro ⟨Ω, mΩ, P, hP, X, hL2, _, _, hacvf⟩
    rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro n c v
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun ω => c i * conj (c j) * (X (v i) ω * conj (X (v j) ω))) P := fun i j =>
      ((hL2 (v i)).integrable_mul
        ((hL2 (v j)).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap)).const_mul _
    have hsum :
        ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * ψ (v i - v j) =
          ∫ ω, ((‖∑ i : Fin n, c i * X (v i) ω‖ ^ 2 : ℝ) : ℂ) ∂P := by
      have hterm : ∀ i j : Fin n,
          c i * conj (c j) * ψ (v i - v j) =
            ∫ ω, c i * conj (c j) * (X (v i) ω * conj (X (v j) ω)) ∂P := fun i j => by
        rw [← hacvf (v i) (v j), integral_const_mul]
      simp_rw [hterm]
      have hinner : ∀ i : Fin n,
          Integrable (fun ω => ∑ j : Fin n, c i * conj (c j) * (X (v i) ω * conj (X (v j) ω))) P ∧
          ∑ j : Fin n, ∫ ω, c i * conj (c j) * (X (v i) ω * conj (X (v j) ω)) ∂P =
            ∫ ω, ∑ j : Fin n, c i * conj (c j) * (X (v i) ω * conj (X (v j) ω)) ∂P :=
        fun i => integral_finset_sum_aux Finset.univ _ fun j _ => hint_ij i j
      simp_rw [(hinner _).2]
      rw [(integral_finset_sum_aux Finset.univ _ fun i _ => (hinner i).1).2]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      set S : ℂ := ∑ i : Fin n, c i * X (v i) ω
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [S, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, integral_complex_ofReal]
    exact Complex.zero_le_real.2 (integral_nonneg fun ω => sq_nonneg _)

/-- Vanishing pseudo-covariance under radial symmetry (`arxiv.tex:915-920`): if a complex random
vector `X` satisfies `e^{i π / 2} X ~ X` (in particular, `e^{iθ} X ~ X` for all `θ`),
then its pseudo-covariance vanishes: `E[X_l X_m] = 0`. -/
theorem pseudoCov_eq_zero_of_radiallySymmetric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℂ} (hX_meas : ∀ l, Measurable (X l))
    (hrad : P.map (fun ω l => Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) * X l ω) =
      P.map (fun ω l => X l ω)) (l m : Fin n) :
    ∫ ω, X l ω * X m ω ∂P = 0 := by
  have hpi2 : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hf_meas : Measurable (fun ω (a : Fin n) => X a ω) := Measurable.of_eval hX_meas
  have hrot_meas : Measurable (fun ω (a : Fin n) =>
      Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) * X a ω) :=
    Measurable.of_eval fun a => measurable_const.mul (hX_meas a)
  have hcont : Continuous (fun z : Fin n → ℂ => z l * z m) :=
    (continuous_apply l).mul (continuous_apply m)
  have h1 : ∫ z, z l * z m ∂(P.map (fun ω a => X a ω)) = ∫ ω, X l ω * X m ω ∂P :=
    integral_map hf_meas.aemeasurable hcont.aestronglyMeasurable
  have h2 : ∫ z, z l * z m ∂(P.map (fun ω a =>
        Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) * X a ω)) =
      ∫ ω, (Complex.I * X l ω) * (Complex.I * X m ω) ∂P := by
    rw [integral_map hrot_meas.aemeasurable hcont.aestronglyMeasurable]; simp only [hpi2]
  have heq : ∫ ω, X l ω * X m ω ∂P = -∫ ω, X l ω * X m ω ∂P := by
    calc ∫ ω, X l ω * X m ω ∂P
        = ∫ z, z l * z m ∂(P.map (fun ω a => X a ω)) := h1.symm
      _ = ∫ z, z l * z m ∂(P.map (fun ω a =>
            Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) * X a ω)) := by rw [hrad]
      _ = ∫ ω, (Complex.I * X l ω) * (Complex.I * X m ω) ∂P := h2
      _ = ∫ ω, -(X l ω * X m ω) ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω => by ring_nf; simp [Complex.I_sq])
      _ = -∫ ω, X l ω * X m ω ∂P := integral_neg _
  have h2eq : (2 : ℂ) * ∫ ω, X l ω * X m ω ∂P = 0 := by
    calc (2 : ℂ) * ∫ ω, X l ω * X m ω ∂P
        = (∫ ω, X l ω * X m ω ∂P) + (∫ ω, X l ω * X m ω ∂P) := by ring
      _ = (∫ ω, X l ω * X m ω ∂P) + (-∫ ω, X l ω * X m ω ∂P) := by nth_rw 2 [heq]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.1 h2eq).resolve_left two_ne_zero

/-- Equivalence of shift-invariance of complex covariance & pseudo-covariance with shift-invariance
of the four real cross-moments `ψ_UU, ψ_VV, ψ_UV, ψ_VU` (`arxiv.tex:486-502`, eq. `e129`). -/
theorem strictStationary_iff_cov_pseudoCov_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℂ} (hL2 : ∀ j, MemLp (X j) 2 P) :
    ((∀ j r, ∫ ω, X (j + r) ω * conj (X j ω) ∂P = ∫ ω, X r ω * conj (X 0 ω) ∂P) ∧
      (∀ j r, ∫ ω, X (j + r) ω * X j ω ∂P = ∫ ω, X r ω * X 0 ω ∂P)) ↔
    ((∀ j r, ∫ ω, (X (j + r) ω).re * (X j ω).re ∂P = ∫ ω, (X r ω).re * (X 0 ω).re ∂P) ∧
      (∀ j r, ∫ ω, (X (j + r) ω).im * (X j ω).im ∂P = ∫ ω, (X r ω).im * (X 0 ω).im ∂P) ∧
      (∀ j r, ∫ ω, (X (j + r) ω).re * (X j ω).im ∂P = ∫ ω, (X r ω).re * (X 0 ω).im ∂P) ∧
      (∀ j r, ∫ ω, (X (j + r) ω).im * (X j ω).re ∂P = ∫ ω, (X r ω).im * (X 0 ω).re ∂P)) := by
  have hU : ∀ j, MemLp (fun ω => (X j ω).re) 2 P :=
    fun j => (hL2 j).continuousLinearMap_comp Complex.reCLM
  have hV : ∀ j, MemLp (fun ω => (X j ω).im) 2 P :=
    fun j => (hL2 j).continuousLinearMap_comp Complex.imCLM
  have hre_cov : ∀ a b : ℤ,
      (∫ ω, X a ω * conj (X b ω) ∂P).re =
        (∫ ω, (X a ω).re * (X b ω).re ∂P) + (∫ ω, (X a ω).im * (X b ω).im ∂P) := fun a b => by
    have hint : Integrable (fun ω => X a ω * conj (X b ω)) P :=
      (hL2 a).integrable_mul
        ((hL2 b).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint,
      ← integral_add (integrable_mul_fun (hU a) (hU b)) (integrable_mul_fun (hV a) (hV b))]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [Complex.mul_re])
  have him_cov : ∀ a b : ℤ,
      (∫ ω, X a ω * conj (X b ω) ∂P).im =
        (∫ ω, (X a ω).im * (X b ω).re ∂P) - (∫ ω, (X a ω).re * (X b ω).im ∂P) := fun a b => by
    have hint : Integrable (fun ω => X a ω * conj (X b ω)) P :=
      (hL2 a).integrable_mul
        ((hL2 b).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint,
      ← integral_sub (integrable_mul_fun (hV a) (hU b)) (integrable_mul_fun (hU a) (hV b))]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [Complex.mul_im]; ring)
  have hre_pc : ∀ a b : ℤ,
      (∫ ω, X a ω * X b ω ∂P).re =
        (∫ ω, (X a ω).re * (X b ω).re ∂P) - (∫ ω, (X a ω).im * (X b ω).im ∂P) := fun a b => by
    have hint : Integrable (fun ω => X a ω * X b ω) P := (hL2 a).integrable_mul (hL2 b)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint,
      ← integral_sub (integrable_mul_fun (hU a) (hU b)) (integrable_mul_fun (hV a) (hV b))]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [Complex.mul_re])
  have him_pc : ∀ a b : ℤ,
      (∫ ω, X a ω * X b ω ∂P).im =
        (∫ ω, (X a ω).im * (X b ω).re ∂P) + (∫ ω, (X a ω).re * (X b ω).im ∂P) := fun a b => by
    have hint : Integrable (fun ω => X a ω * X b ω) P := (hL2 a).integrable_mul (hL2 b)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint,
      ← integral_add (integrable_mul_fun (hV a) (hU b)) (integrable_mul_fun (hU a) (hV b))]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [Complex.mul_im]; ring)
  constructor
  · rintro ⟨hcov, hpc⟩
    refine ⟨fun j r => ?_, fun j r => ?_, fun j r => ?_, fun j r => ?_⟩
    · have h1 := congrArg Complex.re (hcov j r); have h2 := congrArg Complex.re (hpc j r)
      rw [hre_cov, hre_cov] at h1; rw [hre_pc, hre_pc] at h2; linarith
    · have h1 := congrArg Complex.re (hcov j r); have h2 := congrArg Complex.re (hpc j r)
      rw [hre_cov, hre_cov] at h1; rw [hre_pc, hre_pc] at h2; linarith
    · have h1 := congrArg Complex.im (hcov j r); have h2 := congrArg Complex.im (hpc j r)
      rw [him_cov, him_cov] at h1; rw [him_pc, him_pc] at h2; linarith
    · have h1 := congrArg Complex.im (hcov j r); have h2 := congrArg Complex.im (hpc j r)
      rw [him_cov, him_cov] at h1; rw [him_pc, him_pc] at h2; linarith
  · rintro ⟨hUU, hVV, hUV, hVU⟩
    exact ⟨fun j r => Complex.ext (by rw [hre_cov, hre_cov, hUU j r, hVV j r])
        (by rw [him_cov, him_cov, hVU j r, hUV j r]),
      fun j r => Complex.ext (by rw [hre_pc, hre_pc, hUU j r, hVV j r])
        (by rw [him_pc, him_pc, hVU j r, hUV j r])⟩

/-- Symmetry `ψ_VU(r) = ψ_UV(-r)` (`arxiv.tex:501-502`) under shift-invariance of `E[U_{j+r} V_j]`.
-/
theorem psiVU_eq_psiUV_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℤ → Ω → ℂ}
    (hUV : ∀ j r, ∫ ω, (X (j + r) ω).re * (X j ω).im ∂P = ∫ ω, (X r ω).re * (X 0 ω).im ∂P)
    (r : ℤ) :
    ∫ ω, (X r ω).im * (X 0 ω).re ∂P = ∫ ω, (X (-r) ω).re * (X 0 ω).im ∂P := by
  have h1 : (fun ω => (X r ω).im * (X 0 ω).re) = fun ω => (X (r + (-r)) ω).re * (X r ω).im := by
    ext ω; rw [add_neg_cancel, mul_comm]
  rw [h1]
  exact hUV r (-r)

/-! ### 4. Cramér–Rozanov Spectral Representation of the Gaussian-`GvM_k` Series
(`arxiv.tex:511-531`, eqs. `e145`, `e184`) -/

/-- `radSymmGaussianSeries` viewed as a `1`-dimensional wide-sense stationary sequence in
`ProbabilityTheory.IsMultiWideSenseStationarySeq`. -/
theorem isMultiWideSenseStationarySeq_radSymmGaussianSeries (ψ : ℤ → ℂ)
    (hψ : TauCeti.IsPositiveDefiniteSub ψ) :
    ProbabilityTheory.IsMultiWideSenseStationarySeq
      (fun (_ : Fin 1) j ω => radSymmGaussianSeries j ω) (radSymmGaussianLaw ψ hψ) := by
  rw [ProbabilityTheory.isMultiWideSenseStationarySeq_iff]
  refine ⟨fun _ j => memLp_radSymmGaussianSeries ψ hψ j, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩
  · rw [integral_radSymmGaussianSeries, integral_radSymmGaussianSeries]
  · rw [acvf_radSymmGaussianSeries, acvf_radSymmGaussianSeries]; congr 1; ring

/-- The spectral measure on `[0, 2π)` with Lebesgue density `f`. -/
noncomputable def spectralMeasureIco (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ico 0 (2 * π))).withDensity (fun θ => ENNReal.ofReal (f θ))

theorem spectralMeasureIco_def (f : ℝ → ℝ) :
    spectralMeasureIco f =
      (volume.restrict (Set.Ico 0 (2 * π))).withDensity (fun θ => ENNReal.ofReal (f θ)) := by rfl

theorem isFiniteMeasure_spectralMeasureIco {σ : ℝ} {f : ℝ → ℝ} (hf : IsSpectralDensity σ f) :
    IsFiniteMeasure (spectralMeasureIco f) := by
  refine ⟨?_⟩
  rw [spectralMeasureIco_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn f (Set.Ico 0 (2 * π)) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1
      hf.intervalIntegrable_zero_two_pi).congr_set_ae Ico_ae_eq_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf.nonneg)]
  exact ENNReal.ofReal_lt_top

theorem spectralControlMeasure_radSymmGaussianSeries_eq {σ : ℝ} {f : ℝ → ℝ}
    (hf : IsSpectralDensity σ f) :
    ProbabilityTheory.spectralControlMeasure
        (isMultiWideSenseStationarySeq_radSymmGaussianSeries (acvfOfSpectral f)
          (isPositiveDefiniteSub_acvfOfSpectral hf)) 0 =
      spectralMeasureIco f := by
  have hψ := isPositiveDefiniteSub_acvfOfSpectral hf
  have _ := isFiniteMeasure_spectralMeasureIco hf
  rw [ProbabilityTheory.spectralControlMeasure_eq_herglotzIcoMeasure]
  have hcorr :
      (fun τ : ℤ => ProbabilityTheory.stationaryCorrMatrix
        (fun (_ : Fin 1) j ω => radSymmGaussianSeries j ω)
        (radSymmGaussianLaw (acvfOfSpectral f) hψ) τ 0 0) =
      acvfOfSpectral f := by
    ext τ; rw [ProbabilityTheory.stationaryCorrMatrix_apply, acvf_radSymmGaussianSeries]; simp
  rw [hcorr]
  symm
  apply ProbabilityTheory.eq_herglotzIcoMeasure
  · rw [spectralMeasureIco_def, withDensity_apply _ measurableSet_Ico.compl,
      Measure.restrict_restrict measurableSet_Ico.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  · intro τ
    rw [spectralMeasureIco_def,
      integral_withDensity_eq_integral_toReal_smul (hf.measurable.ennreal_ofReal)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : (fun θ : ℝ =>
          (ENNReal.ofReal (f θ)).toReal • Complex.exp (Complex.I * (θ : ℂ) * (τ : ℂ))) =
        fun θ : ℝ => Complex.exp ((τ : ℂ) * (θ : ℂ) * Complex.I) * (f θ : ℂ) := by
      ext θ
      rw [ENNReal.toReal_ofReal (hf.nonneg θ), Complex.real_smul,
        show Complex.I * (θ : ℂ) * (τ : ℂ) = (τ : ℂ) * (θ : ℂ) * Complex.I by ring, mul_comm]
    rw [hcongr, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by positivity)]
    have hper : Function.Periodic
        (fun θ : ℝ => Complex.exp ((τ : ℂ) * (θ : ℂ) * Complex.I) * (f θ : ℂ)) (2 * π) := by
      intro θ
      dsimp only
      rw [hf.periodic θ]
      congr 1
      rw [show (τ : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * Complex.I =
          (τ : ℂ) * (θ : ℂ) * Complex.I + (τ : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hshift := hper.intervalIntegral_add_eq (0 : ℝ) (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at hshift
    rw [hshift, acvfOfSpectral_def]

/-- Map a frequency subset `Δ ⊆ (-π, π]` into `[0, 2π)` by translating negative frequencies by
`+2π`, preserving `2π`-periodic spectral integrals. -/
noncomputable def freqIocToIco (Δ : Set ℝ) : Set ℝ :=
  (Δ ∩ Set.Icc 0 π) ∪ ((fun θ => θ - 2 * π) ⁻¹' (Δ ∩ Set.Ioo (-π) 0))

theorem freqIocToIco_def (Δ : Set ℝ) :
    freqIocToIco Δ =
      (Δ ∩ Set.Icc 0 π) ∪ ((fun θ => θ - 2 * π) ⁻¹' (Δ ∩ Set.Ioo (-π) 0)) := by rfl

theorem measurableSet_freqIocToIco {Δ : Set ℝ} (hΔ : MeasurableSet Δ) :
    MeasurableSet (freqIocToIco Δ) :=
  (hΔ.inter measurableSet_Icc).union
    ((hΔ.inter measurableSet_Ioo).preimage (measurable_id.sub_const _))

theorem freqIocToIco_subset_Ico (Δ : Set ℝ) : freqIocToIco Δ ⊆ Set.Ico 0 (2 * π) := by
  rintro θ (⟨_, h0, hπ⟩ | ⟨_, h1, h2⟩)
  · exact ⟨h0, by linarith [pi_pos]⟩
  · exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- **Cramér–Rozanov spectral representation of the Gaussian-`GvM_k` time series**
(`arxiv.tex:511-531`, eqs. `e145`, `e184`): for `σ > 0`, `1 ≤ k`, `μ κ : Fin k → ℝ`, the
canonical radially symmetric Gaussian-`GvM_k` time series admits a mean-square spectral
representation with orthogonally scattered spectral measure `Z`, satisfying
`X_j =ᵐ ∫ e^{i θ j} dZ_θ`, zero mean `E[Z(Δ)] = 0` for all measurable `Δ`, orthogonal increments
on disjoint measurable sets, `E[|Z(Δ)|^2] = ∫_{θ ∈ Δ} f_σ^{(k)}(θ) dθ` for measurable
`Δ ⊆ [0, 2π)`, and the distribution function increment identity
`E[|Z(freqIocToIco (Ioc θ₁ θ₂))|^2] = F_σ^{(k)}(θ₂) - F_σ^{(k)}(θ₁)` for `-π ≤ θ₁ ≤ θ₂ ≤ π`. -/
theorem gaussianGvM_cramerRozanov {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (μ κ : Fin k → ℝ) :
    let f := gvmSpectralDensity σ μ κ
    let hf := isSpectralDensity_gvmSpectralDensity hσ hk μ κ
    let ψ := acvfOfSpectral f
    let hψ := isPositiveDefiniteSub_acvfOfSpectral hf
    let P := radSymmGaussianLaw ψ hψ
    let hη := isMultiWideSenseStationarySeq_radSymmGaussianSeries ψ hψ
    let Z := ProbabilityTheory.cramerRozanovMeasure hη 0
    (∀ j : ℤ,
      (((Z.stochIntegral
          (ProbabilityTheory.fourierModeLp (ProbabilityTheory.spectralControlMeasure hη 0) j) :
          Lp ℂ 2 P) : ((ℤ ⊕ ℤ) → ℝ) → ℂ) =ᵐ[P] radSymmGaussianSeries j)) ∧
    (∀ {Δ : Set ℝ}, MeasurableSet Δ → ∫ ω, (Z.toVectorMeasure Δ) ω ∂P = 0) ∧
    (∀ {Δ₁ Δ₂ : Set ℝ}, MeasurableSet Δ₁ → MeasurableSet Δ₂ → Disjoint Δ₁ Δ₂ →
      ∫ ω, (Z.toVectorMeasure Δ₁) ω * conj ((Z.toVectorMeasure Δ₂) ω) ∂P = 0) ∧
    (∀ {Δ : Set ℝ}, MeasurableSet Δ → Δ ⊆ Set.Ico 0 (2 * π) →
      ∫ ω, ‖(Z.toVectorMeasure Δ) ω‖ ^ 2 ∂P = ∫ θ in Δ, f θ) ∧
    (∀ {θ₁ θ₂ : ℝ}, -π ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ π →
      ∫ ω, ‖(Z.toVectorMeasure (freqIocToIco (Set.Ioc θ₁ θ₂))) ω‖ ^ 2 ∂P =
        gvmSpectralDF σ μ κ θ₂ - gvmSpectralDF σ μ κ θ₁) := by
  intro f hf ψ hψ P hη Z
  have hctrl : ProbabilityTheory.spectralControlMeasure hη 0 = spectralMeasureIco f :=
    spectralControlMeasure_radSymmGaussianSeries_eq hf
  have hzero_mean : ∀ {Δ : Set ℝ}, MeasurableSet Δ → ∫ ω, (Z.toVectorMeasure Δ) ω ∂P = 0 := by
    have : IsProbabilityMeasure P := isProbabilityMeasure_radSymmGaussianLaw ψ hψ
    let μ₀ : Measure ℝ := ProbabilityTheory.spectralControlMeasure hη 0
    let e1 : Lp ℂ 2 P := (memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))
    let L : Lp ℂ 2 μ₀ →L[ℂ] ℂ :=
      (innerSL ℂ e1).comp Z.stochIntegral.toContinuousLinearMap
    have hinner_eq : ∀ g : Lp ℂ 2 P, innerSL ℂ e1 g = ∫ ω, g ω ∂P := fun g => by
      rw [innerSL_apply_apply, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with ω hω
      rw [hω, RCLike.inner_apply, map_one, mul_one]
    have hL_fourier : ∀ n : ℤ, L (ProbabilityTheory.fourierModeLp μ₀ n) = 0 := fun n => by
      change innerSL ℂ e1 (Z.stochIntegral (ProbabilityTheory.fourierModeLp μ₀ n)) = 0
      rw [hinner_eq]
      have hae := ProbabilityTheory.cramerRozanovMeasure_stochIntegral_fourierModeLp hη 0 n
      rw [integral_congr_ae hae]
      exact integral_radSymmGaussianSeries ψ hψ n
    have hspan_le : Submodule.span ℂ (Set.range (ProbabilityTheory.fourierModeLp μ₀)) ≤
        LinearMap.ker L.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact hL_fourier n
    have htop_le : (⊤ : Submodule ℂ (Lp ℂ 2 μ₀)) ≤ LinearMap.ker L.toLinearMap := by
      rw [← ProbabilityTheory.span_fourierModeLp_closure_eq_top
        (ProbabilityTheory.spectralControlMeasure_compl_Ico hη 0)]
      exact Submodule.topologicalClosure_minimal _ hspan_le L.isClosed_ker
    intro Δ hΔ
    have h1 : L (indicatorConstLp 2 hΔ (measure_ne_top μ₀ Δ) (1 : ℂ)) = 0 :=
      htop_le Submodule.mem_top
    change innerSL ℂ e1
        (Z.stochIntegral (indicatorConstLp 2 hΔ (measure_ne_top μ₀ Δ) (1 : ℂ))) = 0 at h1
    rw [Z.stochIntegral_indicatorConstLp hΔ (measure_ne_top μ₀ Δ) (1 : ℂ), one_smul,
      hinner_eq] at h1
    exact h1
  have hnorm_sq : ∀ {Δ : Set ℝ}, MeasurableSet Δ → Δ ⊆ Set.Ico 0 (2 * π) →
      ∫ ω, ‖(Z.toVectorMeasure Δ) ω‖ ^ 2 ∂P = ∫ θ in Δ, f θ := by
    intro Δ hΔ hΔsub
    have hself := ProbabilityTheory.integral_mul_conj_cramerRozanovMeasure_self hη 0 0 hΔ
    rw [ProbabilityTheory.spectralDistMatrix_diag_apply hη 0 hΔ] at hself
    have hmul : (fun ω => (Z.toVectorMeasure Δ) ω * conj ((Z.toVectorMeasure Δ) ω)) =
        fun ω => ((‖(Z.toVectorMeasure Δ) ω‖ ^ 2 : ℝ) : ℂ) := by
      ext ω; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, integral_complex_ofReal] at hself
    have hre := congrArg Complex.re hself
    simp only [Complex.ofReal_re] at hre
    rw [hre, hctrl, Measure.real, spectralMeasureIco_def, withDensity_apply _ hΔ,
      Measure.restrict_restrict hΔ, Set.inter_eq_left.2 hΔsub]
    have hint : IntegrableOn f Δ volume :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1
        hf.intervalIntegrable_zero_two_pi).congr_set_ae Ico_ae_eq_Ioc).mono_set hΔsub
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf.nonneg),
      ENNReal.toReal_ofReal (setIntegral_nonneg hΔ fun θ _ => hf.nonneg θ)]
  refine ⟨fun j => ProbabilityTheory.cramerRozanovMeasure_stochIntegral_fourierModeLp hη 0 j,
    fun hΔ => hzero_mean hΔ,
    fun hΔ₁ hΔ₂ hdisj =>
      ProbabilityTheory.integral_mul_conj_cramerRozanovMeasure_of_disjoint hη 0 0 hΔ₁ hΔ₂ hdisj,
    fun hΔ hΔsub => hnorm_sq hΔ hΔsub, ?_⟩
  intro θ₁ θ₂ h1 h12 h2
  rw [hnorm_sq (measurableSet_freqIocToIco measurableSet_Ioc)
    (freqIocToIco_subset_Ico _)]
  have hcont : Continuous f := by
    have hf_eq : f = fun θ => σ ^ 2 * gvmCircularDensity μ κ θ :=
      funext (gvmSpectralDensity_def σ μ κ)
    rw [hf_eq]
    exact continuous_const.mul (continuous_gvmCircularDensity μ κ)
  have hint_pos : IntegrableOn f (Set.Ioc θ₁ θ₂ ∩ Set.Icc 0 π) volume :=
    (hcont.integrableOn_Icc (a := 0) (b := π)).mono_set Set.inter_subset_right
  have hint_neg : IntegrableOn f ((fun θ => θ - 2 * π) ⁻¹' (Set.Ioc θ₁ θ₂ ∩ Set.Ioo (-π) 0))
      volume := by
    have hsub : (fun θ => θ - 2 * π) ⁻¹' (Set.Ioc θ₁ θ₂ ∩ Set.Ioo (-π) 0) ⊆
        Set.Icc π (2 * π) := by rintro θ ⟨_, hgt, hlt⟩; exact ⟨by linarith, by linarith⟩
    exact (hcont.integrableOn_Icc (a := π) (b := 2 * π)).mono_set hsub
  have hdisj : Disjoint (Set.Ioc θ₁ θ₂ ∩ Set.Icc 0 π)
      ((fun θ => θ - 2 * π) ⁻¹' (Set.Ioc θ₁ θ₂ ∩ Set.Ioo (-π) 0)) := by
    rw [Set.disjoint_left]; rintro θ ⟨_, _, hπ⟩ ⟨_, hgt, _⟩; linarith
  rw [freqIocToIco_def, setIntegral_union hdisj
    ((measurableSet_Ioc.inter measurableSet_Ioo).preimage (measurable_id.sub_const _))
    hint_pos hint_neg]
  have htrans :
      (∫ θ in (fun θ => θ - 2 * π) ⁻¹' (Set.Ioc θ₁ θ₂ ∩ Set.Ioo (-π) 0), f θ) =
        ∫ u in Set.Ioc θ₁ θ₂ ∩ Set.Ioo (-π) 0, f u := by
    have hmp : MeasurePreserving (fun θ : ℝ => θ - 2 * π) volume volume :=
      measurePreserving_sub_right volume (2 * π)
    have hper_eq : (fun θ : ℝ => f θ) = fun θ => f (θ - 2 * π) := by
      ext θ
      have hp := hf.periodic (θ - 2 * π)
      have hadd : θ - 2 * π + 2 * π = θ := sub_add_cancel θ (2 * π)
      rw [hadd] at hp
      exact hp
    conv_lhs => rw [hper_eq]
    exact hmp.setIntegral_preimage_emb (measurableEmbedding_subRight (2 * π)) f _
  rw [htrans, ← setIntegral_union]
  · have hunion : (Set.Ioc θ₁ θ₂ ∩ Set.Icc 0 π) ∪ (Set.Ioc θ₁ θ₂ ∩ Set.Ioo (-π) 0) =
        Set.Ioc θ₁ θ₂ := by
      ext θ
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, Set.mem_Ioo]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rintro ⟨ha, hb⟩
        by_cases h0 : 0 ≤ θ
        · exact Or.inl ⟨⟨ha, hb⟩, h0, by linarith⟩
        · exact Or.inr ⟨⟨ha, hb⟩, by linarith, by linarith⟩
    rw [hunion, ← intervalIntegral.integral_of_le h12, gvmSpectralDF_def, gvmSpectralDF_def]
    have hsub := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-π) θ₁)
      (hcont.intervalIntegrable (μ := volume) θ₁ θ₂)
    linarith
  · rw [Set.disjoint_left]; rintro θ ⟨_, h0, _⟩ ⟨_, _, hlt⟩; linarith
  · exact measurableSet_Ioc.inter measurableSet_Ioo
  · exact hint_pos
  · exact (hcont.integrableOn_Icc (μ := volume) (a := -π) (b := 0)).mono_set
      (Set.inter_subset_right.trans Set.Ioo_subset_Icc_self)

end Papers.arxiv_2101_08529
