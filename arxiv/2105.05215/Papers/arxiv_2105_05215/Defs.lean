module

public import PaperLib.Analysis.Fourier.BesicovitchSpace
public import PaperLib.Analysis.Fourier.BohrCharacters
public import PaperLib.Analysis.InvariantSubspace.WienerDoublyInvariant

/-!
# Definitions for Doubly Invariant Subspaces of the Besicovitch Space

Core definitions and canonical carrier recalls for Amol Sasane,
*Doubly invariant subspaces of the Besicovitch space* (`arXiv:2105.05215`),
built on `PaperLib.Analysis.Fourier.BohrCharacters`,
`PaperLib.Analysis.Fourier.BesicovitchSpace`, and
`PaperLib.Analysis.InvariantSubspace.WienerDoublyInvariant`.

## Main declarations

* `Papers.arxiv_2105_05215.IsDoublyInvariant`, `Papers.arxiv_2105_05215.shiftCircleOp`:
  doubly invariant subspaces and the bilateral shift $M_z$ on $L^2_\mu(\mathbb{T})$.
* `Papers.arxiv_2105_05215.TrigPoly`, `Papers.arxiv_2105_05215.besicovitchInner`,
  `Papers.arxiv_2105_05215.BesicovitchSpace`, `Papers.arxiv_2105_05215.besicovitchToL2Bohr`:
  trigonometric polynomials $\mathcal{T}$, the Besicovitch inner product, the Besicovitch Hilbert
  space $AP^2(\mathbb{R})$, and the unitary isomorphism
  $\iota : AP^2(\mathbb{R}) \simeqₗᵢ[ℂ] L^2_\mu(\mathbb{R}_B)$.
* `Papers.arxiv_2105_05215.almostPeriodicSubalgebra`, `Papers.arxiv_2105_05215.apBohrEquiv`,
  `Papers.arxiv_2105_05215.apToBesicovitch`:
  the $C^*$-algebra $AP(\mathbb{R}) \simeq⋆ₐ[ℂ] C(\mathbb{R}_B, \mathbb{C})$ and its
  continuous embedding into $AP^2(\mathbb{R})$.
* `Papers.arxiv_2105_05215.meanValue`, `Papers.arxiv_2105_05215.bohrSpectrum`,
  `Papers.arxiv_2105_05215.shiftEll2`, `Papers.arxiv_2105_05215.bohrTransform`:
  mean value $\mathbf{m}$, Bohr spectrum $\Sigma$, translation shift $S_\lambda$, and unitary
  Bohr transform $\mathcal{F} : \ell^2(\mathbb{R}) \simeqₗᵢ[ℂ] AP^2(\mathbb{R})$.
* `Papers.arxiv_2105_05215.linftyToL2`, `Papers.arxiv_2105_05215.indicatorBohrCoeff`,
  `Papers.arxiv_2105_05215.section2ExamplePoly`:
  canonical inclusion $L^\infty_\mu(\mathbb{R}_B) \to L^2_\mu(\mathbb{R}_B)$, Bohr coefficient
  sequence $\widehat{\sigma} \in \ell^2(\mathbb{R})$, and the Section 2 trigonometric polynomial
  sequence $q_n(x) = \sum_{k=1}^n \frac{1}{k} e^{i \frac{1}{k} x}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05215

open Filter MeasureTheory Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction

/-! ### 1. Section 1: Doubly invariant subspaces and the unit-circle shift -/

/-- Double invariance of a closed subspace under a bounded linear operator and its adjoint. -/
public abbrev IsDoublyInvariant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (E : Submodule ℂ H) : Prop :=
  ContinuousLinearMap.IsDoublyInvariant T E

/-- Pointwise multiplication operator $M_\varphi : L^2_\mu(\alpha) \to L^2_\mu(\alpha)$. -/
public abbrev mulL2Op {alpha : Type*} [MeasurableSpace alpha] {mu : Measure alpha}
    (phi : Lp ℂ ⊤ mu) : Lp ℂ 2 mu →L[ℂ] Lp ℂ 2 mu :=
  MeasureTheory.Lp.multiplicationOperator phi

/-- Characteristic function $\mathbf{1}_\sigma \in L^\infty_\mu(\alpha)$ of a measurable set. -/
public abbrev indicatorLinfty {alpha : Type*} [MeasurableSpace alpha] (mu : Measure alpha)
    {sigma : Set alpha} (hsigma : MeasurableSet sigma) (hfin : mu sigma ≠ ⊤ := by finiteness) :
    Lp ℂ ⊤ mu :=
  MeasureTheory.indicatorConstLp ⊤ hsigma hfin (1 : ℂ)

/-- Characteristic function $\mathbf{1}_\sigma \in L^2_\mu(\alpha)$ of a measurable set. -/
public abbrev indicatorL2 {alpha : Type*} [MeasurableSpace alpha] (mu : Measure alpha)
    {sigma : Set alpha} (hsigma : MeasurableSet sigma) (hfin : mu sigma ≠ ⊤ := by finiteness) :
    Lp ℂ 2 mu :=
  MeasureTheory.indicatorConstLp 2 hsigma hfin (1 : ℂ)

/-- Bilateral shift operator $M_z : L^2_\mu(\mathbb{T}) \to L^2_\mu(\mathbb{T})$ on `Circle`. -/
public abbrev shiftCircleOp {mC : MeasurableSpace Circle} [@BorelSpace Circle _ mC]
    (mu : Measure Circle) [IsFiniteMeasure mu] : Lp ℂ 2 mu →L[ℂ] Lp ℂ 2 mu :=
  MeasureTheory.shiftCircleOp mu

/-! ### 2. Section 2: Besicovitch space $AP^2$, Bohr compactification, $AP$, and Bohr transform -/

/-- Bohr compactification $\mathbb{R}_B$ of the topological real line. -/
public abbrev BohrReal : Type := Fourier.BohrReal

/-- Canonical continuous homomorphism $\mathbb{R} \to \mathbb{R}_B$ with dense range. -/
public abbrev realToBohr (x : ℝ) : BohrReal := Fourier.realToBohr x

/-- Normalized Haar probability measure $\mu$ on `BohrReal`. -/
public abbrev bohrMeasure : Measure BohrReal :=
  Fourier.bohrMeasure

/-- Real-line exponential character $e_\lambda(x) = e^{i\lambda x}$. -/
public abbrev realExpChar (lam : ℝ) (x : ℝ) : ℂ :=
  Fourier.realExpChar lam x

/-- Bounded continuous real-line character $e_\lambda \in (\mathbb{R} \toᵇ \mathbb{C})$. -/
public abbrev realExpCharBCF (lam : ℝ) : ℝ →ᵇ ℂ :=
  Fourier.realExpCharBCF lam

/-- Continuous character $\chi_\lambda \in \widehat{\mathbb{R}_B}$ corresponding to $e_\lambda$. -/
public abbrev bohrChar (lam : ℝ) : PontryaginDual BohrReal :=
  Fourier.bohrChar lam

/-- Continuous character $\chi_\lambda$ viewed in $C(\mathbb{R}_B, \mathbb{C})$. -/
public abbrev bohrCharCts (lam : ℝ) : C(BohrReal, ℂ) :=
  Fourier.bohrCharCts lam

/-- Character $\chi_\lambda$ viewed in $L^2_\mu(\mathbb{R}_B)$. -/
public abbrev bohrCharLp (lam : ℝ) : Lp ℂ 2 bohrMeasure :=
  Fourier.bohrCharLp lam

/-- Character $\chi_\lambda$ viewed in $L^\infty_\mu(\mathbb{R}_B)$. -/
public abbrev bohrCharLinfty (lam : ℝ) : Lp ℂ ⊤ bohrMeasure :=
  Fourier.bohrCharLinfty lam

/-- Definitional unfolding of `bohrCharLinfty`. -/
theorem bohrCharLinfty_def (lam : ℝ) :
    bohrCharLinfty lam = ContinuousMap.toLp ⊤ bohrMeasure ℂ (bohrCharCts lam) :=
  rfl

/-- $*$-subalgebra of $C(\mathbb{R}_B, \mathbb{C})$ generated by the Bohr characters. -/
public abbrev bohrCharStarSubalgebra : StarSubalgebra ℂ C(BohrReal, ℂ) :=
  Fourier.bohrCharStarSubalgebra

/-- Subspace $\mathcal{T} \subset (\mathbb{R} \to \mathbb{C})$ of trigonometric polynomials. -/
public abbrev trigPolySubmodule : Submodule ℂ (ℝ → ℂ) :=
  Fourier.trigPolySubmodule

/-- Trigonometric polynomial associated with finitely supported coefficients `a : ℝ →₀ ℂ`. -/
public abbrev trigPolyOfFinsupp (a : ℝ →₀ ℂ) (x : ℝ) : ℂ :=
  Fourier.trigPolyOfFinsupp a x

/-- Bundled carrier $\mathcal{T}$ of trigonometric polynomials equipped with the Besicovitch
inner product. -/
public abbrev TrigPoly : Type :=
  Fourier.TrigPoly

/-- Besicovitch inner product
$\langle p, q \rangle = \lim_{R \to \infty} \frac{1}{2R} \int_{-R}^R p(x)\overline{q(x)}\,dx$. -/
public abbrev besicovitchInner (p q : ℝ → ℂ) : ℂ :=
  Fourier.besicovitchInner p q

/-- Besicovitch Hilbert space $AP^2(\mathbb{R})$, completion of $\mathcal{T}$. -/
public abbrev BesicovitchSpace : Type :=
  Fourier.BesicovitchSpace

/-- Canonical isometric embedding $\mathcal{T} \toₗᵢ[ℂ] AP^2(\mathbb{R})$. -/
public abbrev trigPolyToBesicovitch : TrigPoly →ₗᵢ[ℂ] BesicovitchSpace :=
  Fourier.trigPolyToBesicovitch

/-- Hilbert space isomorphism $\iota : AP^2(\mathbb{R}) \simeqₗᵢ[ℂ] L^2_\mu(\mathbb{R}_B)$. -/
public abbrev besicovitchToL2Bohr : BesicovitchSpace ≃ₗᵢ[ℂ] Lp ℂ 2 bohrMeasure :=
  Fourier.besicovitchToL2Bohr

/-- Almost periodic $C^*$-algebra $AP(\mathbb{R}) \subset (\mathbb{R} \toᵇ \mathbb{C})$. -/
public abbrev almostPeriodicSubalgebra : StarSubalgebra ℂ (ℝ →ᵇ ℂ) :=
  Fourier.almostPeriodicSubalgebra

/-- Isometric $*$-algebra isomorphism
$\iota|_{AP} : AP(\mathbb{R}) \simeq⋆ₐ[ℂ] C(\mathbb{R}_B, \mathbb{C})$. -/
public abbrev apBohrEquiv : almostPeriodicSubalgebra ≃⋆ₐ[ℂ] C(BohrReal, ℂ) :=
  Fourier.apBohrEquiv

/-- Canonical continuous embedding $AP(\mathbb{R}) \toL[ℂ] AP^2(\mathbb{R})$. -/
public abbrev apToBesicovitch : almostPeriodicSubalgebra →L[ℂ] BesicovitchSpace :=
  Fourier.apToBesicovitch

/-- Mean value functional $\mathbf{m} : AP^2(\mathbb{R}) \toL[ℂ] \mathbb{C}$. -/
public abbrev meanValue : BesicovitchSpace →L[ℂ] ℂ :=
  Fourier.meanValue

/-- Mean value on $L^2_\mu(\mathbb{R}_B)$. -/
public abbrev meanValueL2 (f : Lp ℂ 2 bohrMeasure) : ℂ :=
  Fourier.meanValueL2 f

/-- $\lambda$-th Bohr coefficient of $f \in L^2_\mu(\mathbb{R}_B)$. -/
public abbrev bohrCoeffL2 (f : Lp ℂ 2 bohrMeasure) (lam : ℝ) : ℂ :=
  Fourier.bohrCoeffL2 f lam

/-- Definitional unfolding of `bohrCoeffL2`. -/
theorem bohrCoeffL2_def (f : Lp ℂ 2 bohrMeasure) (lam : ℝ) :
    bohrCoeffL2 f lam = ∫ xi, (f : BohrReal → ℂ) xi * star (bohrCharCts lam xi) ∂bohrMeasure :=
  Fourier.bohrCoeffL2_def f lam

/-- Bohr spectrum $\Sigma(f) = \{\lambda \in \mathbb{R} : \mathbf{m}(e_{-\lambda} f) \neq 0\}$
for $f \in AP^2(\mathbb{R})$. -/
public abbrev bohrSpectrum (f : BesicovitchSpace) : Set ℝ :=
  Fourier.BesicovitchSpace.bohrSpectrum f

/-- Bohr spectrum on $L^2_\mu(\mathbb{R}_B)$. -/
public abbrev bohrSpectrumL2 (f : Lp ℂ 2 bohrMeasure) : Set ℝ :=
  Fourier.bohrSpectrumL2 f

/-- Translation operator $S_\lambda : \ell^2(\mathbb{R}) \simeqₗᵢ[ℂ] \ell^2(\mathbb{R})$ given by
$(S_\lambda f)(\alpha) = f(\alpha - \lambda)$. -/
public abbrev shiftEll2 (lam : ℝ) : lp (fun _ : ℝ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℝ ↦ ℂ) 2 :=
  Fourier.shiftEll2 lam

/-- Unitary Bohr transform on $L^2_\mu(\mathbb{R}_B)$. -/
public abbrev bohrTransformL2 : lp (fun _ : ℝ ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 bohrMeasure :=
  Fourier.bohrTransformL2

/-- Unitary Bohr transform $\mathcal{F} : \ell^2(\mathbb{R}) \simeqₗᵢ[ℂ] AP^2(\mathbb{R})$. -/
public abbrev bohrTransform : lp (fun _ : ℝ ↦ ℂ) 2 ≃ₗᵢ[ℂ] BesicovitchSpace :=
  Fourier.bohrTransform

/-- Unitary modulation operator $M_{e_\lambda} : AP^2(\mathbb{R}) \simeqₗᵢ[ℂ] AP^2(\mathbb{R})$. -/
public abbrev mulRealExpCharBesicovitch (lam : ℝ) : BesicovitchSpace ≃ₗᵢ[ℂ] BesicovitchSpace :=
  Fourier.mulRealExpCharBesicovitch lam

/-- Canonical inclusion $L^\infty_\mu(\mathbb{R}_B) \to L^2_\mu(\mathbb{R}_B)$ on the finite
probability space $(\mathbb{R}_B, \mu)$. -/
@[expose] def linftyToL2 (f : Lp ℂ ⊤ bohrMeasure) : Lp ℂ 2 bohrMeasure :=
  ((Lp.memLp f).mono_exponent le_top).toLp (f : BohrReal → ℂ)

/-- Almost-everywhere pointwise agreement of `linftyToL2 f` with `f`. -/
theorem linftyToL2_coeFn (f : Lp ℂ ⊤ bohrMeasure) :
    (linftyToL2 f : BohrReal → ℂ) =ᵐ[bohrMeasure] (f : BohrReal → ℂ) :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top)

/-- Finitely supported coefficient sequence for
$q_n(x) = \sum_{k=1}^n \frac{1}{k} e^{i \frac{1}{k} x}$. -/
@[expose] def section2ExampleFinsupp (n : ℕ) : ℝ →₀ ℂ :=
  ∑ k ∈ Finset.Icc 1 n,
    Finsupp.single (1 / (k : ℝ)) ((1 / (k : ℝ) : ℝ) : ℂ)

/-- Trigonometric polynomial sequence
$q_n(x) = \sum_{k=1}^n \frac{1}{k} e^{i \frac{1}{k} x}$. -/
@[expose] def section2ExamplePoly (n : ℕ) : TrigPoly :=
  Fourier.TrigPoly.ofFinsupp (section2ExampleFinsupp n)

/-! ### 3. Section 3: Bohr coefficients $\widehat{\sigma} \in \ell^2(\mathbb{R})$ -/

/-- The Bohr coefficient sequence
$\widehat{\sigma} = \mathcal{F}^{-1}\iota^{-1}(\mathbf{1}_\sigma) \in \ell^2(\mathbb{R})$ of a
measurable subset $\sigma \subset \mathbb{R}_B$. -/
@[expose] def indicatorBohrCoeff {sigma : Set BohrReal} (hsigma : MeasurableSet sigma) :
    lp (fun _ : ℝ ↦ ℂ) 2 :=
  bohrTransform.symm (besicovitchToL2Bohr.symm (indicatorL2 bohrMeasure hsigma))

/-- Definitional unfolding of `indicatorBohrCoeff`. -/
theorem indicatorBohrCoeff_def {sigma : Set BohrReal} (hsigma : MeasurableSet sigma) :
    indicatorBohrCoeff hsigma =
      bohrTransform.symm (besicovitchToL2Bohr.symm (indicatorL2 bohrMeasure hsigma)) :=
  rfl

end Papers.arxiv_2105_05215
