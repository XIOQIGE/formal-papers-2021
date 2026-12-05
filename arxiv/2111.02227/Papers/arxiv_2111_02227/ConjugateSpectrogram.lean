module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "On
   foundational discretization barriers in STFT phase retrieval", arXiv:2111.02227,
   https://arxiv.org/abs/2111.02227, DOI: https://doi.org/10.1007/s00041-022-09935-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.FractionalFourier
public import PaperLib.Analysis.InnerProductSpace.BesselCharacterization
public import Papers.arxiv_2111_02227.LatticeGeometry

/-!
# Conjugate Spectrograms on Parallel Lines and Non-Equivalence Conditions

Section 2 preliminary correspondences and Section 3.1 results on conjugate spectrogram equality
along parallel lines and global-phase non-equivalence for `arXiv:2111.02227`:

1. **Section 2 correspondences (`Papers.arxiv_2111_02227`)**: commutation and STFT covariance
   relations (`comm_relations`), fractional Fourier transform properties (`fracft_properties`),
   STFT planar rotation (`stft_rotPlane`), Hilbert-space Bessel unconditional convergence
   (`bessel_unconditional_convergence`), and unconditional synthesis in fractional
   shift-invariant subspaces (`fractionalShift_unconditional_convergence`).
2. **Conjugate sequences and spectrogram equality on parallel lines (`Papers.arxiv_2111_02227`)**:
   termwise conjugate sequences `conjSeq` and `conjFinsupp`, finite fractional synthesis
   `finsuppFractionalSynthesis`, the core unitary inner-product identity giving
   `norm_stft_parallelLines_of_hasSum` and `image_norm_stft_parallelLines_eq_of_hasSum`, and both
   the finitely supported (`parallelLines_spectr_eq_finsupp`) and Bessel-sequence
   (`parallelLines_spectr_eq_bessel`, `exists_parallelLines_spectr_eq_bessel`) forms of spectrogram
   equality along `parallelLines θ (1 / s)`.
3. **Non-equivalence conditions (`Papers.arxiv_2111_02227`)**: failure of global phase equivalence
   between a signal and its sequence-conjugate partner under finite support
   (`not_lpPhaseEquiv_of_hasSum_finiteSupport`, `not_lpPhaseEquiv_finsuppFractionalSynthesis`),
   under `ω`-independence (`not_lpPhaseEquiv_of_hasSum_omegaIndependent`,
   `exists_not_lpPhaseEquiv_of_bessel_omegaIndependent`), and an explicit Gaussian two-point
   parallel-line witness (`gaussian_twoPoint_parallelLines_witness`).

## Main declarations

- **Section 2 correspondences (`Papers.arxiv_2111_02227`)**: `comm_relations`, `fracft_properties`,
  `stft_rotPlane`, `bessel_unconditional_convergence`, `fractionalShift_unconditional_convergence`.
- **Conjugate sequences & finite synthesis (`Papers.arxiv_2111_02227`)**: `conjSeq`, `conjSeq_def`,
  `conjSeq_apply`, `conjSeq_conjSeq`, `isNonCollinearL2Seq_conjSeq_iff`,
  `isHermitianL2Seq_conjSeq_iff`, `conjFinsupp`, `conjFinsupp_def`, `conjFinsupp_apply`,
  `conjFinsupp_conjFinsupp`, `coe_conjFinsupp`, `isNonCollinearL2Seq_conjFinsupp_iff`,
  `isHermitianL2Seq_conjFinsupp_iff`, `finsuppFractionalSynthesis`,
  `finsuppFractionalSynthesis_def`, `finsuppFractionalSynthesis_mem_subspace`,
  `finsuppFractionalSynthesis_hasSum`, `finsuppFractionalSynthesis_smul_real`.
- **Parallel-line spectrogram equality (`Papers.arxiv_2111_02227`)**:
  `norm_stft_parallelLines_of_hasSum`, `image_norm_stft_parallelLines_eq_of_hasSum`,
  `parallelLines_spectr_eq_finsupp`, `parallelLines_spectr_eq_bessel`,
  `exists_parallelLines_spectr_eq_bessel`.
- **Non-equivalence & witness (`Papers.arxiv_2111_02227`)**:
  `omegaIndependent_fractionalFourierShift_ne_zero`,
  `not_lpPhaseEquiv_of_hasSum_finiteSupport`, `not_lpPhaseEquiv_finsuppFractionalSynthesis`,
  `not_lpPhaseEquiv_of_hasSum_omegaIndependent`,
  `exists_not_lpPhaseEquiv_of_bessel_omegaIndependent`,
  `omegaIndependent_fractionalFourierShift_iff`, `isBesselFamily_fractionalFourierShift_iff`,
  `omegaIndependent_bessel_fractionalFourierShift_iff`, `gaussian_twoPoint_parallelLines_witness`.

## Source correspondence

From `main.tex`:
- Section 2.1 (lines 285–298, `\label{lemma:comm_relations}`): `comm_relations`.
- Section 2.2 (lines 313–321, `\label{lemma:fracft_properties}`): `fracft_properties`.
- Section 2.2 (lines 332–338, `\label{thm:frac_rotation}`): `stft_rotPlane`.
- Section 2.3 (lines 354–356, `\label{thm:bessel}`): `bessel_unconditional_convergence`.
- Section 2.3 (lines 391–393, `\label{cor:uncond_convergence}`):
  `fractionalShift_unconditional_convergence`.
- Section 3.1 (lines 402–459, `\label{theorem:parallel_lines}`): `conjSeq`, `conjFinsupp`,
  `finsuppFractionalSynthesis`, `norm_stft_parallelLines_of_hasSum`,
  `image_norm_stft_parallelLines_eq_of_hasSum`, `parallelLines_spectr_eq_finsupp`,
  `parallelLines_spectr_eq_bessel`, `exists_parallelLines_spectr_eq_bessel`.
- Section 3.1 (lines 537–621, `\label{theorem:non_uniqueness}`):
  `not_lpPhaseEquiv_of_hasSum_finiteSupport`, `not_lpPhaseEquiv_finsuppFractionalSynthesis`,
  `not_lpPhaseEquiv_of_hasSum_omegaIndependent`,
  `exists_not_lpPhaseEquiv_of_bessel_omegaIndependent`, `gaussian_twoPoint_parallelLines_witness`.
- Section 3.1 (lines 623–625, unitary equivalence in the `ω`-independent Bessel remark):
  `omegaIndependent_fractionalFourierShift_iff`, `isBesselFamily_fractionalFourierShift_iff`,
  `omegaIndependent_bessel_fractionalFourierShift_iff`.

## Formalization notes

In `main.tex` (Section 3.1, lines 623–633), the remark on
necessary and sufficient conditions formalizes the unitary-conjugation equivalence reducing
`{T_{s k}^θ u}` to `{T_{s k} (F_θ u)}` (`omegaIndependent_bessel_fractionalFourierShift_iff`),
while the two external literature characterizations cited for `s = 1` (periodization in
`L∞[0, 1]` and Wiener amalgam `W₀` `ℓ∞`-independence) remain unformalized background citations.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2111_02227

/-! ### 1. Section 2 paper correspondences -/

/-- Elementary commutation, Fourier intertwining, reflection, conjugation, and STFT covariance
relations on `L²(ℝ, ℂ)`. -/
theorem comm_relations (τ ν x ω : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.translateLp τ (Gabor.modulateLp ν f) =
        Complex.exp (-2 * Real.pi * Complex.I * τ * ν) •
          Gabor.modulateLp ν (Gabor.translateLp τ f) ∧
      Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.translateLp τ f) =
        Gabor.modulateLp (-τ) (Lp.fourierTransformₗᵢ ℝ ℂ f) ∧
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm (Gabor.translateLp τ f) =
        Gabor.modulateLp τ ((Lp.fourierTransformₗᵢ ℝ ℂ).symm f) ∧
      Gabor.translateLp τ (Gabor.reflectLp f) =
        Gabor.reflectLp (Gabor.translateLp (-τ) f) ∧
      star (Lp.fourierTransformₗᵢ ℝ ℂ f) =
        Gabor.reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ (star f)) ∧
      Gabor.stft g (Gabor.translateLp τ (Gabor.modulateLp ν f)) x ω =
        Complex.exp (-2 * Real.pi * Complex.I * τ * ω) *
          Gabor.stft g f (x - τ) (ω - ν) := by
  refine ⟨?_, Gabor.fourierTransform_translateLp τ f, Gabor.fourierInv_translateLp τ f,
    Gabor.translateLp_reflectLp τ f, Gabor.star_fourierTransform f,
    Gabor.stft_translateLp_modulateLp g f τ ν x ω⟩
  simpa only [Gabor.timeFreqShiftLp_apply] using Gabor.translateLp_modulateLp_comm τ ν f

/-- Fundamental properties of the fractional Fourier transform `Gabor.fractionalFourier` on
`L²(ℝ, ℂ)`: special angles `0`, `π / 2`, `-(π / 2)`, `π`, additivity in order, commutation with
`Gabor.reflectLp`, and conjugation reversal. -/
theorem fracft_properties (θ ξ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Gabor.fractionalFourier 0 =
        LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure ℝ)) ∧
      Gabor.fractionalFourier (Real.pi / 2) = Lp.fourierTransformₗᵢ ℝ ℂ ∧
      Gabor.fractionalFourier (-(Real.pi / 2)) = (Lp.fourierTransformₗᵢ ℝ ℂ).symm ∧
      Gabor.fractionalFourier Real.pi = Gabor.reflectLp) ∧
      Gabor.fractionalFourier (θ + ξ) f =
        Gabor.fractionalFourier θ (Gabor.fractionalFourier ξ f) ∧
      Gabor.fractionalFourier θ (Gabor.reflectLp f) =
        Gabor.reflectLp (Gabor.fractionalFourier θ f) ∧
      star (Gabor.fractionalFourier θ f) = Gabor.fractionalFourier (-θ) (star f) :=
  ⟨⟨Gabor.fractionalFourier_zero, Gabor.fractionalFourier_pi_div_two,
      Gabor.fractionalFourier_neg_pi_div_two, Gabor.fractionalFourier_pi⟩,
    Gabor.fractionalFourier_add θ ξ f, Gabor.fractionalFourier_reflectLp θ f,
    Gabor.star_fractionalFourier θ f⟩

/-- **STFT rotation identity**: evaluating `Gabor.stft g f` at `Gabor.rotPlane θ (x, ω)` equals
`Gabor.stft (Gabor.fractionalFourier θ g) (Gabor.fractionalFourier θ f) x ω` up to unimodular
chirp factors. -/
theorem stft_rotPlane (θ : ℝ) (g f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    Gabor.stft g f (Gabor.rotPlane θ (x, ω)).1 (Gabor.rotPlane θ (x, ω)).2 =
      Complex.exp (-Real.pi * Complex.I *
          ((Gabor.rotPlane θ (x, ω)).1 * (Gabor.rotPlane θ (x, ω)).2)) *
        Complex.exp (Real.pi * Complex.I * x * ω) *
        Gabor.stft (Gabor.fractionalFourier θ g) (Gabor.fractionalFourier θ f) x ω := by
  rw [Gabor.rotPlane_apply]
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add] using
    Gabor.stft_rot θ g f x ω

/-- Unconditional convergence of `∑' k : ℤ, c k • x k` in a complete complex Hilbert space `H`
whenever `x : ℤ → H` is a Bessel sequence (`∀ h : H, Summable fun k : ℤ ↦ ‖⟪h, x k⟫_ℂ‖ ^ 2`)
and `c : ℤ → ℂ` is square-summable. -/
theorem bessel_unconditional_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : ℤ → H)
    (hx : ∀ h : H, Summable fun k : ℤ ↦ ‖⟪h, x k⟫_ℂ‖ ^ 2) {c : ℤ → ℂ}
    (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    Summable fun k : ℤ ↦ c k • x k := by
  have hx' : ∀ h : H, Summable fun k : ℤ ↦ ‖⟪x k, h⟫_ℂ‖ ^ 2 := fun h ↦ by
    simpa only [norm_inner_symm] using hx h
  obtain ⟨B, hv⟩ := InnerProductSpace.isBesselFamily_iff_forall_summable_inner.mpr hx'
  exact (hv.hasSum_of_summable_norm_sq hc).summable

/-- Unconditional convergence of `∑' k : ℤ, c k • Gabor.fractionalFourierShift (s * k) θ u` to
an element of `Gabor.fractionalShiftInvariantSubspace s θ u` for any `s θ : ℝ` whenever the
fractional shifts form a Bessel sequence and `c : ℤ → ℂ` is square-summable. -/
theorem fractionalShift_unconditional_convergence (u : Lp ℂ 2 (volume : Measure ℝ))
    (s θ : ℝ)
    (hu : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
      Summable fun k : ℤ ↦ ‖⟪h, Gabor.fractionalFourierShift (s * k) θ u⟫_ℂ‖ ^ 2)
    {c : ℤ → ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    ∃ f ∈ Gabor.fractionalShiftInvariantSubspace s θ u,
      HasSum (fun k : ℤ ↦ c k • Gabor.fractionalFourierShift (s * k) θ u) f :=
  Gabor.hasSum_fractionalFourierShift_of_forall_summable_inner
    (fun h ↦ by simpa only [norm_inner_symm] using hu h) hc

/-! ### 2. Conjugate sequences, finite synthesis, and parallel-line spectrogram equality -/

/-- Termwise complex conjugate `k ↦ star (c k)` of a sequence `c : ℤ → ℂ`. -/
def conjSeq (c : ℤ → ℂ) : ℤ → ℂ := fun k ↦ star (c k)

/-- Definitional unfolding of `conjSeq`. -/
theorem conjSeq_def (c : ℤ → ℂ) : conjSeq c = fun k ↦ star (c k) := by rfl

/-- Coordinate evaluation of `conjSeq`. -/
@[simp, grind =]
theorem conjSeq_apply (c : ℤ → ℂ) (k : ℤ) : conjSeq c k = star (c k) := by rfl

/-- Termwise complex conjugation of sequences is an involution. -/
@[simp]
theorem conjSeq_conjSeq (c : ℤ → ℂ) : conjSeq (conjSeq c) = c := by
  ext k
  simp [conjSeq_apply]

/-- `conjSeq` preserves and reflects membership in `ℓ²_O(ℤ)`. -/
theorem isNonCollinearL2Seq_conjSeq_iff {c : ℤ → ℂ} :
    IsNonCollinearL2Seq (conjSeq c) ↔ IsNonCollinearL2Seq c := by
  simpa only [conjSeq_def] using IsNonCollinearL2Seq.star_iff (c := c)

/-- `conjSeq` preserves and reflects membership in `ℓ²_H(ℤ)`. -/
theorem isHermitianL2Seq_conjSeq_iff {c : ℤ → ℂ} :
    IsHermitianL2Seq (conjSeq c) ↔ IsHermitianL2Seq c := by
  simpa only [conjSeq_def] using IsHermitianL2Seq.star_iff (c := c)

/-- Termwise complex conjugate of a finitely supported sequence `c : ℤ →₀ ℂ`. -/
def conjFinsupp (c : ℤ →₀ ℂ) : ℤ →₀ ℂ := c.mapRange star (star_zero ℂ)

/-- Definitional unfolding of `conjFinsupp`. -/
theorem conjFinsupp_def (c : ℤ →₀ ℂ) :
    conjFinsupp c = c.mapRange star (star_zero ℂ) := by rfl

/-- Coordinate evaluation of `conjFinsupp`. -/
@[simp, grind =]
theorem conjFinsupp_apply (c : ℤ →₀ ℂ) (k : ℤ) : conjFinsupp c k = star (c k) := by
  rw [conjFinsupp_def, Finsupp.mapRange_apply]

/-- `conjFinsupp` is an involution on `ℤ →₀ ℂ`. -/
@[simp]
theorem conjFinsupp_conjFinsupp (c : ℤ →₀ ℂ) : conjFinsupp (conjFinsupp c) = c := by
  ext k
  simp

/-- Function-coercion characterization of `conjFinsupp`. -/
theorem coe_conjFinsupp (c : ℤ →₀ ℂ) :
    (conjFinsupp c : ℤ → ℂ) = fun k ↦ star (c k) := by
  funext k
  exact conjFinsupp_apply c k

/-- `conjFinsupp` preserves and reflects membership in `ℓ²_O(ℤ)`. -/
theorem isNonCollinearL2Seq_conjFinsupp_iff {c : ℤ →₀ ℂ} :
    IsNonCollinearL2Seq (conjFinsupp c) ↔ IsNonCollinearL2Seq c := by
  simpa only [coe_conjFinsupp] using IsNonCollinearL2Seq.star_iff (c := (c : ℤ → ℂ))

/-- `conjFinsupp` preserves and reflects membership in `ℓ²_H(ℤ)`. -/
theorem isHermitianL2Seq_conjFinsupp_iff {c : ℤ →₀ ℂ} :
    IsHermitianL2Seq (conjFinsupp c) ↔ IsHermitianL2Seq c := by
  simpa only [coe_conjFinsupp] using IsHermitianL2Seq.star_iff (c := (c : ℤ → ℂ))

/-- Finite fractional-shift synthesis `∑ k, c k • Gabor.fractionalFourierShift (s * k) θ u`
for a finitely supported sequence `c : ℤ →₀ ℂ`. -/
def finsuppFractionalSynthesis (s θ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ →₀ ℂ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  c.sum fun k ck ↦ ck • Gabor.fractionalFourierShift (s * k) θ u

/-- Definitional unfolding of `finsuppFractionalSynthesis`. -/
theorem finsuppFractionalSynthesis_def (s θ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ))
    (c : ℤ →₀ ℂ) :
    finsuppFractionalSynthesis s θ u c =
      c.sum fun k ck ↦ ck • Gabor.fractionalFourierShift (s * k) θ u := by rfl

/-- Every finite fractional-shift synthesis lies in `Gabor.fractionalShiftInvariantSubspace`. -/
theorem finsuppFractionalSynthesis_mem_subspace (s θ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ))
    (c : ℤ →₀ ℂ) :
    finsuppFractionalSynthesis s θ u c ∈ Gabor.fractionalShiftInvariantSubspace s θ u := by
  rw [finsuppFractionalSynthesis_def, Finsupp.sum]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ (c k)
      (Gabor.fractionalFourierShift_mem_fractionalShiftInvariantSubspace s θ u k)

/-- Unconditional `HasSum` representation of `finsuppFractionalSynthesis`. -/
theorem finsuppFractionalSynthesis_hasSum (s θ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ))
    (c : ℤ →₀ ℂ) :
    HasSum (fun k : ℤ ↦ c k • Gabor.fractionalFourierShift (s * k) θ u)
      (finsuppFractionalSynthesis s θ u c) := by
  rw [finsuppFractionalSynthesis_def, Finsupp.sum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hk, zero_smul]

/-- Real scalar multiplication commutes with `finsuppFractionalSynthesis`. -/
theorem finsuppFractionalSynthesis_smul_real (κ s θ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ))
    (c : ℤ →₀ ℂ) :
    (κ : ℂ) • finsuppFractionalSynthesis s θ u c =
      finsuppFractionalSynthesis s θ u (κ • c) := by
  have h1 : HasSum (fun k : ℤ ↦ (κ : ℂ) • (c k • Gabor.fractionalFourierShift (s * k) θ u))
      ((κ : ℂ) • finsuppFractionalSynthesis s θ u c) :=
    (finsuppFractionalSynthesis_hasSum s θ u c).const_smul (κ : ℂ)
  have h2 : HasSum (fun k : ℤ ↦ (κ • c) k • Gabor.fractionalFourierShift (s * k) θ u)
      (finsuppFractionalSynthesis s θ u (κ • c)) :=
    finsuppFractionalSynthesis_hasSum s θ u (κ • c)
  have heq : (fun k : ℤ ↦ (κ : ℂ) • (c k • Gabor.fractionalFourierShift (s * k) θ u)) =
      fun k : ℤ ↦ (κ • c) k • Gabor.fractionalFourierShift (s * k) θ u := by
    funext k
    rw [smul_smul, Finsupp.coe_smul, Pi.smul_apply, Complex.real_smul]
  rw [heq] at h1
  exact h1.unique h2

private lemma star_inner_timeFreqShiftLp_translateLp_reflectLp
    (A : Lp ℂ 2 (volume : Measure ℝ)) (x ω τ : ℝ) :
    star ⟪Gabor.timeFreqShiftLp x ω A, Gabor.translateLp τ (Gabor.reflectLp A)⟫_ℂ =
      Complex.exp (2 * Real.pi * Complex.I * x * ω + 2 * Real.pi * Complex.I * τ * ω) *
        ⟪Gabor.timeFreqShiftLp x ω A, Gabor.translateLp τ (Gabor.reflectLp A)⟫_ℂ := by
  have hconj : star ⟪Gabor.timeFreqShiftLp x ω A, Gabor.translateLp τ (Gabor.reflectLp A)⟫_ℂ =
      ⟪Gabor.translateLp τ (Gabor.reflectLp A), Gabor.timeFreqShiftLp x ω A⟫_ℂ := by
    simpa only [starRingEnd_apply] using
      inner_conj_symm (𝕜 := ℂ) (Gabor.translateLp τ (Gabor.reflectLp A))
        (Gabor.timeFreqShiftLp x ω A)
  have hrefl1 : Gabor.reflectLp (Gabor.translateLp τ (Gabor.reflectLp A)) =
      Gabor.translateLp (-τ) A := by
    rw [Gabor.translateLp_reflectLp, Gabor.reflectLp_reflectLp]
  have hrefl2 : Gabor.reflectLp (Gabor.timeFreqShiftLp x ω A) =
      Gabor.timeFreqShiftLp (-x) (-ω) (Gabor.reflectLp A) := by
    have h := Gabor.timeFreqShiftLp_reflectLp (-x) (-ω) A
    simpa only [neg_neg] using h.symm
  have hmod2 : Gabor.modulateLp ω (Gabor.timeFreqShiftLp (-x) (-ω) (Gabor.reflectLp A)) =
      Gabor.translateLp (-x) (Gabor.reflectLp A) := by
    rw [Gabor.timeFreqShiftLp_apply, ← Gabor.modulateLp_add, add_neg_cancel, Gabor.modulateLp_zero]
  have htr1 : Gabor.translateLp (x + τ) (Gabor.modulateLp ω (Gabor.translateLp (-τ) A)) =
      Complex.exp (-2 * Real.pi * Complex.I * (x + τ) * ω) •
        Gabor.timeFreqShiftLp x ω A := by
    rw [Gabor.translateLp_modulateLp_comm, Gabor.timeFreqShiftLp_apply,
      Gabor.timeFreqShiftLp_apply, ← Gabor.translateLp_add, add_neg_cancel_right]
    push_cast
    rfl
  have htr2 : Gabor.translateLp (x + τ) (Gabor.translateLp (-x) (Gabor.reflectLp A)) =
      Gabor.translateLp τ (Gabor.reflectLp A) := by
    rw [← Gabor.translateLp_add, add_neg_cancel_comm]
  rw [hconj, ← Gabor.reflectLp.inner_map_map, hrefl1, hrefl2,
    ← (Gabor.modulateLp ω).inner_map_map, hmod2,
    ← (Gabor.translateLp (x + τ)).inner_map_map, htr1, htr2, inner_smul_left,
    starRingEnd_apply, Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_add, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma fractionalFourier_fractionalFourierShift_reflectLp
    (τ θ : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.fractionalFourier θ (Gabor.fractionalFourierShift τ θ (Gabor.reflectLp g)) =
      Gabor.translateLp τ (Gabor.reflectLp (Gabor.fractionalFourier θ g)) := by
  rw [Gabor.fractionalFourierShift_apply, ← Gabor.fractionalFourier_add, add_neg_cancel,
    Gabor.fractionalFourier_zero_apply, Gabor.fractionalFourier_reflectLp]

/-- Pointwise spectrogram equality along the parallel lines `parallelLines θ (1 / s)` for any
two `HasSum` syntheses with conjugate coefficient sequences `c` and `star ∘ c` against
`{T_{s k}^θ (R g)}_{k ∈ ℤ}`. -/
theorem norm_stft_parallelLines_of_hasSum (g f fx : Lp ℂ 2 (volume : Measure ℝ))
    {s : ℝ} (hs : 0 < s) (θ : ℝ) (c : ℤ → ℂ)
    (hf : HasSum (fun k : ℤ ↦ c k • Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)) f)
    (hfx : HasSum
      (fun k : ℤ ↦ star (c k) • Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)) fx) :
    ∀ p ∈ parallelLines θ (1 / s),
      ‖Gabor.stft g f p.1 p.2‖ = ‖Gabor.stft g fx p.1 p.2‖ := by
  intro p hp
  rw [mem_parallelLines_iff] at hp
  obtain ⟨x, n, rfl⟩ := hp
  let ω : ℝ := (n : ℝ) / s
  have hω : (n : ℝ) * (1 / s) = ω := by simp [ω, div_eq_mul_inv]
  rw [hω, Gabor.norm_stft_rot, Gabor.norm_stft_rot]
  let A : Lp ℂ 2 (volume : Measure ℝ) := Gabor.fractionalFourier θ g
  let L : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] ℂ :=
    (innerSL ℂ (Gabor.timeFreqShiftLp x ω A)).comp
      (Gabor.fractionalFourier θ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL_apply : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
      L h = Gabor.stft A (Gabor.fractionalFourier θ h) x ω := fun h ↦ by
    simp [L, Gabor.stft_apply, A]
  have hf_sum :
      HasSum (fun k : ℤ ↦ c k * ⟪Gabor.timeFreqShiftLp x ω A,
        Gabor.translateLp (s * k) (Gabor.reflectLp A)⟫_ℂ)
        (Gabor.stft A (Gabor.fractionalFourier θ f) x ω) := by
    have hm := hf.map L L.continuous
    rw [hL_apply] at hm
    refine hm.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, L, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      map_smul, innerSL_apply_apply, smul_eq_mul,
      fractionalFourier_fractionalFourierShift_reflectLp]
    rfl
  have hfx_sum :
      HasSum (fun k : ℤ ↦ star (c k) * ⟪Gabor.timeFreqShiftLp x ω A,
        Gabor.translateLp (s * k) (Gabor.reflectLp A)⟫_ℂ)
        (Gabor.stft A (Gabor.fractionalFourier θ fx) x ω) := by
    have hm := hfx.map L L.continuous
    rw [hL_apply] at hm
    refine hm.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, L, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      map_smul, innerSL_apply_apply, smul_eq_mul,
      fractionalFourier_fractionalFourierShift_reflectLp]
    rfl
  have hfx_conj :
      HasSum (fun k : ℤ ↦ star (star (c k) * ⟪Gabor.timeFreqShiftLp x ω A,
        Gabor.translateLp (s * k) (Gabor.reflectLp A)⟫_ℂ))
        (star (Gabor.stft A (Gabor.fractionalFourier θ fx) x ω)) := by
    simpa only [Function.comp_def, Complex.conjCLE_apply, starRingEnd_apply] using
      hfx_sum.map Complex.conjCLE Complex.conjCLE.continuous
  have hexp_per : ∀ k : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * ((s * (k : ℝ) : ℝ) : ℂ) * ω) = 1 := fun k ↦ by
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * ((s * (k : ℝ) : ℝ) : ℂ) * (ω : ℂ) =
        ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [ω]
      push_cast
      field_simp [hs.ne']
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hfx_rewritten :
      HasSum (fun k : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * x * ω) *
        (c k * ⟪Gabor.timeFreqShiftLp x ω A,
          Gabor.translateLp (s * k) (Gabor.reflectLp A)⟫_ℂ))
        (star (Gabor.stft A (Gabor.fractionalFourier θ fx) x ω)) := by
    refine hfx_conj.congr_fun fun k ↦ ?_
    rw [star_mul, star_star, mul_comm,
      star_inner_timeFreqShiftLp_translateLp_reflectLp A x ω (s * k),
      Complex.exp_add, hexp_per k, mul_one]
    ring
  have hf_scaled := hf_sum.mul_left (Complex.exp (2 * Real.pi * Complex.I * x * ω))
  have heq := hfx_rewritten.unique hf_scaled
  have hnorm := congrArg norm heq
  rw [norm_star, norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ω : ℂ) =
      ((2 * Real.pi * x * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul] at hnorm
  exact hnorm.symm

/-- Equality of spectrogram image sets over `parallelLines θ (1 / s)` for `HasSum` syntheses
with conjugate coefficients `c` and `star ∘ c`. -/
theorem image_norm_stft_parallelLines_eq_of_hasSum (g f fx : Lp ℂ 2 (volume : Measure ℝ))
    {s : ℝ} (hs : 0 < s) (θ : ℝ) (c : ℤ → ℂ)
    (hf : HasSum (fun k : ℤ ↦ c k • Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)) f)
    (hfx : HasSum
      (fun k : ℤ ↦ star (c k) • Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)) fx) :
    (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f p.1 p.2‖) '' parallelLines θ (1 / s) =
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft g fx p.1 p.2‖) '' parallelLines θ (1 / s) :=
  Set.image_congr (norm_stft_parallelLines_of_hasSum g f fx hs θ c hf hfx)

/-- Finite-support parallel-line spectrogram equality: for any window `g`, step-size `s > 0`,
order `θ : ℝ`, and `c : ℤ →₀ ℂ`, the finite syntheses `f` and `f_×` against `T_{s k}^θ (R g)`
have identical STFT magnitudes at every point of `parallelLines θ (1 / s)` and identical
spectrogram image sets over `parallelLines θ (1 / s)`. -/
theorem parallelLines_spectr_eq_finsupp (g : Lp ℂ 2 (volume : Measure ℝ))
    {s : ℝ} (hs : 0 < s) (θ : ℝ) (c : ℤ →₀ ℂ) :
    (∀ p ∈ parallelLines θ (1 / s),
      ‖Gabor.stft g (finsuppFractionalSynthesis s θ (Gabor.reflectLp g) c) p.1 p.2‖ =
        ‖Gabor.stft g
          (finsuppFractionalSynthesis s θ (Gabor.reflectLp g) (conjFinsupp c)) p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦
          ‖Gabor.stft g (finsuppFractionalSynthesis s θ (Gabor.reflectLp g) c) p.1 p.2‖) ''
          parallelLines θ (1 / s) =
        (fun p : ℝ × ℝ ↦
          ‖Gabor.stft g
            (finsuppFractionalSynthesis s θ (Gabor.reflectLp g) (conjFinsupp c)) p.1 p.2‖) ''
          parallelLines θ (1 / s) := by
  have hf := finsuppFractionalSynthesis_hasSum s θ (Gabor.reflectLp g) c
  have hfx : HasSum
      (fun k : ℤ ↦ star (c k) • Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g))
      (finsuppFractionalSynthesis s θ (Gabor.reflectLp g) (conjFinsupp c)) := by
    simpa only [conjFinsupp_apply] using
      finsuppFractionalSynthesis_hasSum s θ (Gabor.reflectLp g) (conjFinsupp c)
  exact ⟨norm_stft_parallelLines_of_hasSum g _ _ hs θ (c : ℤ → ℂ) hf hfx,
    image_norm_stft_parallelLines_eq_of_hasSum g _ _ hs θ (c : ℤ → ℂ) hf hfx⟩

/-- Bessel-sequence parallel-line spectrogram equality: if `{T_{s k}^θ (R g)}_{k ∈ ℤ}` is a
Bessel sequence, `c : ℤ → ℂ` is square-summable, and `f, fx` are the unconditional `HasSum`
syntheses with coefficients `c` and `star ∘ c`, then `f, fx ∈ V_s^θ (R g)` and their
spectrograms agree pointwise and as image sets on `parallelLines θ (1 / s)`. -/
theorem parallelLines_spectr_eq_bessel (g f fx : Lp ℂ 2 (volume : Measure ℝ))
    {s : ℝ} (hs : 0 < s) (θ : ℝ)
    (hu : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
      Summable fun k : ℤ ↦
        ‖⟪h, Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)⟫_ℂ‖ ^ 2)
    {c : ℤ → ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2)
    (hf : HasSum (fun k : ℤ ↦ c k • Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)) f)
    (hfx : HasSum
      (fun k : ℤ ↦ star (c k) • Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)) fx) :
    f ∈ Gabor.fractionalShiftInvariantSubspace s θ (Gabor.reflectLp g) ∧
      fx ∈ Gabor.fractionalShiftInvariantSubspace s θ (Gabor.reflectLp g) ∧
      (∀ p ∈ parallelLines θ (1 / s), ‖Gabor.stft g f p.1 p.2‖ = ‖Gabor.stft g fx p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f p.1 p.2‖) '' parallelLines θ (1 / s) =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g fx p.1 p.2‖) '' parallelLines θ (1 / s) := by
  obtain ⟨f', hf'mem, hf'sum⟩ :=
    fractionalShift_unconditional_convergence (Gabor.reflectLp g) s θ hu hc
  have hc_star : Summable fun k : ℤ ↦ ‖star (c k)‖ ^ 2 := by
    simpa only [norm_star] using hc
  obtain ⟨fx', hfx'mem, hfx'sum⟩ :=
    fractionalShift_unconditional_convergence (Gabor.reflectLp g) s θ hu hc_star
  rw [hf.unique hf'sum, hfx.unique hfx'sum]
  exact ⟨hf'mem, hfx'mem,
    norm_stft_parallelLines_of_hasSum g f' fx' hs θ c hf'sum hfx'sum,
    image_norm_stft_parallelLines_eq_of_hasSum g f' fx' hs θ c hf'sum hfx'sum⟩

/-- Existential Bessel-sequence synthesis for parallel-line spectrogram equality: if
`{T_{s k}^θ (R g)}_{k ∈ ℤ}` is a Bessel sequence and `c : ℤ → ℂ` is square-summable, then
there exist `f, fx ∈ V_s^θ (R g)` synthesized unconditionally by `c` and `star ∘ c` whose
spectrograms agree pointwise and as image sets on `parallelLines θ (1 / s)`. -/
theorem exists_parallelLines_spectr_eq_bessel (g : Lp ℂ 2 (volume : Measure ℝ))
    {s : ℝ} (hs : 0 < s) (θ : ℝ)
    (hu : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
      Summable fun k : ℤ ↦
        ‖⟪h, Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)⟫_ℂ‖ ^ 2)
    {c : ℤ → ℂ} (hc : Summable fun k : ℤ ↦ ‖c k‖ ^ 2) :
    ∃ f fx : Lp ℂ 2 (volume : Measure ℝ),
      f ∈ Gabor.fractionalShiftInvariantSubspace s θ (Gabor.reflectLp g) ∧
      fx ∈ Gabor.fractionalShiftInvariantSubspace s θ (Gabor.reflectLp g) ∧
      HasSum (fun k : ℤ ↦ c k • Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)) f ∧
      HasSum
        (fun k : ℤ ↦ star (c k) • Gabor.fractionalFourierShift (s * k) θ (Gabor.reflectLp g)) fx ∧
      (∀ p ∈ parallelLines θ (1 / s), ‖Gabor.stft g f p.1 p.2‖ = ‖Gabor.stft g fx p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f p.1 p.2‖) '' parallelLines θ (1 / s) =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g fx p.1 p.2‖) '' parallelLines θ (1 / s) := by
  obtain ⟨f, hfmem, hf⟩ :=
    fractionalShift_unconditional_convergence (Gabor.reflectLp g) s θ hu hc
  have hc_star : Summable fun k : ℤ ↦ ‖star (c k)‖ ^ 2 := by
    simpa only [norm_star] using hc
  obtain ⟨fx, hfxmem, hfx⟩ :=
    fractionalShift_unconditional_convergence (Gabor.reflectLp g) s θ hu hc_star
  exact ⟨f, fx, hfmem, hfxmem, hf, hfx,
    norm_stft_parallelLines_of_hasSum g f fx hs θ c hf hfx,
    image_norm_stft_parallelLines_eq_of_hasSum g f fx hs θ c hf hfx⟩

/-! ### 3. Non-equivalence conditions and Gaussian parallel-line witness -/

private lemma isNonCollinearL2Seq_absurd_of_eq_mul_star {c : ℤ → ℂ} (hc : IsNonCollinearL2Seq c)
    {ν : ℂ} (hν : ‖ν‖ = 1) (hrel : ∀ k : ℤ, c k = ν * star (c k)) : False := by
  have hpe : Gabor.PhaseEquiv c (fun k ↦ star (c k)) :=
    Gabor.phaseEquiv_of_const_mul_unit_norm hν hrel
  have hcol : IsCollinearComplexMap c := (phaseEquiv_star_iff_isCollinearComplexMap c).mp hpe
  exact (isNonCollinearL2Seq_iff.mp hc).2 hcol

/-- Non-equivalence for `HasSum` syntheses with finitely supported non-collinear coefficients
`c ∈ ℓ²_O(ℤ) ∩ c₀₀(ℤ)`: for `u ≠ 0` and `s > 0`, the signals `f` and `f_×` are not globally
phase-equivalent. -/
theorem not_lpPhaseEquiv_of_hasSum_finiteSupport
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : u ≠ 0) {s : ℝ} (hs : 0 < s) (θ : ℝ)
    {c : ℤ → ℂ} (hfin : (Function.support c).Finite) (hc : IsNonCollinearL2Seq c)
    {f fx : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : HasSum (fun k : ℤ ↦ c k • Gabor.fractionalFourierShift (s * k) θ u) f)
    (hfx : HasSum (fun k : ℤ ↦ star (c k) • Gabor.fractionalFourierShift (s * k) θ u) fx) :
    ¬ Gabor.LpPhaseEquiv f fx := by
  intro hpe
  obtain ⟨ν, hν, hfeq⟩ := lpPhaseEquiv_iff_exists_norm_eq_one.mp hpe
  let J : Finset ℤ := hfin.toFinset
  have hf_sum : f = ∑ k ∈ J, c k • Gabor.fractionalFourierShift (s * k) θ u := by
    refine hf.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
    have hk0 : c k = 0 := by
      simpa only [J, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
    rw [hk0, zero_smul]
  have hfx_sum : fx = ∑ k ∈ J, star (c k) • Gabor.fractionalFourierShift (s * k) θ u := by
    refine hfx.unique (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
    have hk0 : c k = 0 := by
      simpa only [J, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
    rw [hk0, star_zero, zero_smul]
  have hzero : ∑ k ∈ J, (c k - ν * star (c k)) • Gabor.fractionalFourierShift (s * k) θ u = 0 := by
    calc ∑ k ∈ J, (c k - ν * star (c k)) • Gabor.fractionalFourierShift (s * k) θ u
        = ∑ k ∈ J, c k • Gabor.fractionalFourierShift (s * k) θ u -
            ν • ∑ k ∈ J, star (c k) • Gabor.fractionalFourierShift (s * k) θ u := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sub_smul, smul_smul]
      _ = f - ν • fx := by rw [← hf_sum, ← hfx_sum]
      _ = 0 := sub_eq_zero.mpr hfeq
  have hli := Gabor.linearIndependent_fractionalFourierShift_scaled θ hu hs.ne'
  have hcoeff := linearIndependent_iff'.mp hli J (fun k ↦ c k - ν * star (c k)) hzero
  refine isNonCollinearL2Seq_absurd_of_eq_mul_star hc hν fun k ↦ ?_
  by_cases hkJ : k ∈ J
  · exact sub_eq_zero.mp (hcoeff k hkJ)
  · have hk0 : c k = 0 := by
      simpa only [J, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hkJ
    rw [hk0, star_zero, mul_zero]

/-- Finite-support non-equivalence theorem: for `u ≠ 0`, `s > 0`, `θ : ℝ`, and `c : ℤ →₀ ℂ`
in `ℓ²_O(ℤ)`, the finite fractional syntheses `finsuppFractionalSynthesis s θ u c` and
`finsuppFractionalSynthesis s θ u (conjFinsupp c)` are not globally phase-equivalent. -/
theorem not_lpPhaseEquiv_finsuppFractionalSynthesis
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : u ≠ 0) {s : ℝ} (hs : 0 < s) (θ : ℝ)
    {c : ℤ →₀ ℂ} (hc : IsNonCollinearL2Seq c) :
    ¬ Gabor.LpPhaseEquiv (finsuppFractionalSynthesis s θ u c)
      (finsuppFractionalSynthesis s θ u (conjFinsupp c)) := by
  have hfin : (Function.support (c : ℤ → ℂ)).Finite :=
    c.support.finite_toSet.subset fun k hk ↦ Finsupp.mem_support_iff.mpr hk
  have hf := finsuppFractionalSynthesis_hasSum s θ u c
  have hfx : HasSum (fun k : ℤ ↦ star (c k) • Gabor.fractionalFourierShift (s * k) θ u)
      (finsuppFractionalSynthesis s θ u (conjFinsupp c)) := by
    simpa only [conjFinsupp_apply] using
      finsuppFractionalSynthesis_hasSum s θ u (conjFinsupp c)
  exact not_lpPhaseEquiv_of_hasSum_finiteSupport hu hs θ hfin hc hf hfx

/-- Any `ω`-independent family of discrete fractional shifts `{T_{s k}^θ u}_{k ∈ ℤ}`
automatically has `u ≠ 0` and `s ≠ 0`. -/
theorem omegaIndependent_fractionalFourierShift_ne_zero
    {u : Lp ℂ 2 (volume : Measure ℝ)} {s θ : ℝ}
    (hω : InnerProductSpace.OmegaIndependent ℂ
      (fun k : ℤ ↦ Gabor.fractionalFourierShift (s * k) θ u)) :
    u ≠ 0 ∧ s ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have h0 := hω.ne_zero 0
    simpa only [Int.cast_zero, mul_zero, Gabor.fractionalFourierShift_zero_shift] using h0
  · intro hs0
    have hinj := hω.injective (a₁ := (0 : ℤ)) (a₂ := (1 : ℤ))
    have h01 : (0 : ℤ) ≠ (1 : ℤ) := zero_ne_one
    exact h01 (hinj (by simp [hs0]))

/-- `ω`-independent non-equivalence theorem: if `{T_{s k}^θ u}_{k ∈ ℤ}` is `ω`-independent
(which automatically implies `u ≠ 0` and `s ≠ 0`), `c ∈ ℓ²_O(ℤ)`, and `f, fx` are the
unconditional `HasSum` syntheses with coefficients `c` and `star ∘ c`, then `f` and `fx` are not
globally phase-equivalent. -/
theorem not_lpPhaseEquiv_of_hasSum_omegaIndependent
    {u : Lp ℂ 2 (volume : Measure ℝ)} (s θ : ℝ)
    (hω : InnerProductSpace.OmegaIndependent ℂ
      (fun k : ℤ ↦ Gabor.fractionalFourierShift (s * k) θ u))
    {c : ℤ → ℂ} (hc : IsNonCollinearL2Seq c) {f fx : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : HasSum (fun k : ℤ ↦ c k • Gabor.fractionalFourierShift (s * k) θ u) f)
    (hfx : HasSum (fun k : ℤ ↦ star (c k) • Gabor.fractionalFourierShift (s * k) θ u) fx) :
    ¬ Gabor.LpPhaseEquiv f fx := by
  intro hpe
  obtain ⟨ν, hν, hfeq⟩ := lpPhaseEquiv_iff_exists_norm_eq_one.mp hpe
  have hfx_smul : HasSum
      (fun k : ℤ ↦ (ν * star (c k)) • Gabor.fractionalFourierShift (s * k) θ u) (ν • fx) := by
    simpa only [smul_smul] using hfx.const_smul ν
  have hdiff : HasSum
      (fun k : ℤ ↦ (c k - ν * star (c k)) • Gabor.fractionalFourierShift (s * k) θ u) 0 := by
    have hsub := hf.sub hfx_smul
    rw [hfeq, sub_self] at hsub
    refine hsub.congr_fun fun k ↦ ?_
    rw [sub_smul]
  have hzero := (InnerProductSpace.omegaIndependent_iff.mp hω) (fun k ↦ c k - ν * star (c k)) hdiff
  exact isNonCollinearL2Seq_absurd_of_eq_mul_star hc hν fun k ↦ sub_eq_zero.mp (hzero k)

/-- Combined Bessel and `ω`-independent non-equivalence existence theorem: if
`{T_{s k}^θ u}_{k ∈ ℤ}` is an `ω`-independent Bessel sequence (which automatically implies
`u ≠ 0` and `s ≠ 0`), then every `c ∈ ℓ²_O(ℤ)` synthesizes a pair `f, fx ∈ V_s^θ(u)` with
`¬ Gabor.LpPhaseEquiv f fx`. -/
theorem exists_not_lpPhaseEquiv_of_bessel_omegaIndependent
    {u : Lp ℂ 2 (volume : Measure ℝ)} (s θ : ℝ)
    (hbes : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
      Summable fun k : ℤ ↦ ‖⟪h, Gabor.fractionalFourierShift (s * k) θ u⟫_ℂ‖ ^ 2)
    (hω : InnerProductSpace.OmegaIndependent ℂ
      (fun k : ℤ ↦ Gabor.fractionalFourierShift (s * k) θ u))
    {c : ℤ → ℂ} (hc : IsNonCollinearL2Seq c) :
    ∃ f fx : Lp ℂ 2 (volume : Measure ℝ),
      f ∈ Gabor.fractionalShiftInvariantSubspace s θ u ∧
      fx ∈ Gabor.fractionalShiftInvariantSubspace s θ u ∧
      HasSum (fun k : ℤ ↦ c k • Gabor.fractionalFourierShift (s * k) θ u) f ∧
      HasSum (fun k : ℤ ↦ star (c k) • Gabor.fractionalFourierShift (s * k) θ u) fx ∧
      ¬ Gabor.LpPhaseEquiv f fx := by
  obtain ⟨f, hfmem, hf⟩ := fractionalShift_unconditional_convergence u s θ hbes hc.summable_sq
  have hc_star : Summable fun k : ℤ ↦ ‖star (c k)‖ ^ 2 := by
    simpa only [norm_star] using hc.summable_sq
  obtain ⟨fx, hfxmem, hfx⟩ := fractionalShift_unconditional_convergence u s θ hbes hc_star
  exact ⟨f, fx, hfmem, hfxmem, hf, hfx,
    not_lpPhaseEquiv_of_hasSum_omegaIndependent s θ hω hc hf hfx⟩

private lemma fractionalFourier_fractionalFourierShift
    (τ θ : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.fractionalFourier θ (Gabor.fractionalFourierShift τ θ u) =
      Gabor.translateLp τ (Gabor.fractionalFourier θ u) := by
  rw [Gabor.fractionalFourierShift_apply, ← Gabor.fractionalFourier_add, add_neg_cancel,
    Gabor.fractionalFourier_zero_apply]

/-- Unitary conjugation invariance of `ω`-independence for fractional Fourier shifts:
`{T_{s k}^θ u}_{k ∈ ℤ}` is `ω`-independent iff `{T_{s k} (F_θ u)}_{k ∈ ℤ}` is
`ω`-independent. -/
theorem omegaIndependent_fractionalFourierShift_iff
    (u : Lp ℂ 2 (volume : Measure ℝ)) (s θ : ℝ) :
    InnerProductSpace.OmegaIndependent ℂ
        (fun k : ℤ ↦ Gabor.fractionalFourierShift (s * k) θ u) ↔
      InnerProductSpace.OmegaIndependent ℂ
        (fun k : ℤ ↦ Gabor.translateLp (s * k) (Gabor.fractionalFourier θ u)) := by
  have hcomp :
      (fun k : ℤ ↦ Gabor.fractionalFourier θ (Gabor.fractionalFourierShift (s * k) θ u)) =
        fun k : ℤ ↦ Gabor.translateLp (s * k) (Gabor.fractionalFourier θ u) :=
    funext fun k ↦ fractionalFourier_fractionalFourierShift (s * k) θ u
  simpa only [hcomp] using
    (InnerProductSpace.omegaIndependent_map_linearIsometryEquiv_iff
      (v := fun k : ℤ ↦ Gabor.fractionalFourierShift (s * k) θ u)
      (Gabor.fractionalFourier θ)).symm

/-- Unitary conjugation invariance of the Bessel sequence property for fractional Fourier shifts:
`{T_{s k}^θ u}_{k ∈ ℤ}` is a Bessel sequence iff `{T_{s k} (F_θ u)}_{k ∈ ℤ}` is a Bessel
sequence. -/
theorem isBesselFamily_fractionalFourierShift_iff
    (u : Lp ℂ 2 (volume : Measure ℝ)) (s θ : ℝ) :
    (∀ h : Lp ℂ 2 (volume : Measure ℝ),
        Summable fun k : ℤ ↦ ‖⟪h, Gabor.fractionalFourierShift (s * k) θ u⟫_ℂ‖ ^ 2) ↔
      (∀ h : Lp ℂ 2 (volume : Measure ℝ),
        Summable fun k : ℤ ↦
          ‖⟪h, Gabor.translateLp (s * k) (Gabor.fractionalFourier θ u)⟫_ℂ‖ ^ 2) := by
  constructor
  · intro hu h
    refine (hu ((Gabor.fractionalFourier θ).symm h)).congr fun k ↦ ?_
    rw [← (Gabor.fractionalFourier θ).inner_map_map ((Gabor.fractionalFourier θ).symm h)
        (Gabor.fractionalFourierShift (s * k) θ u),
      LinearIsometryEquiv.apply_symm_apply, fractionalFourier_fractionalFourierShift]
  · intro hu h
    refine (hu (Gabor.fractionalFourier θ h)).congr fun k ↦ ?_
    rw [← fractionalFourier_fractionalFourierShift,
      (Gabor.fractionalFourier θ).inner_map_map h (Gabor.fractionalFourierShift (s * k) θ u)]

/-- Unitary conjugation equivalence for `ω`-independent Bessel sequences: `{T_{s k}^θ u}_{k ∈ ℤ}`
is both `ω`-independent and Bessel iff `{T_{s k} (F_θ u)}_{k ∈ ℤ}` is both `ω`-independent and
Bessel. -/
theorem omegaIndependent_bessel_fractionalFourierShift_iff
    (u : Lp ℂ 2 (volume : Measure ℝ)) (s θ : ℝ) :
    (InnerProductSpace.OmegaIndependent ℂ
          (fun k : ℤ ↦ Gabor.fractionalFourierShift (s * k) θ u) ∧
        ∀ h : Lp ℂ 2 (volume : Measure ℝ),
          Summable fun k : ℤ ↦ ‖⟪h, Gabor.fractionalFourierShift (s * k) θ u⟫_ℂ‖ ^ 2) ↔
      (InnerProductSpace.OmegaIndependent ℂ
          (fun k : ℤ ↦ Gabor.translateLp (s * k) (Gabor.fractionalFourier θ u)) ∧
        ∀ h : Lp ℂ 2 (volume : Measure ℝ),
          Summable fun k : ℤ ↦
            ‖⟪h, Gabor.translateLp (s * k) (Gabor.fractionalFourier θ u)⟫_ℂ‖ ^ 2) :=
  (omegaIndependent_fractionalFourierShift_iff u s θ).and
    (isBesselFamily_fractionalFourierShift_iff u s θ)

/-- Concrete intended-domain witness combining `parallelLines_spectr_eq_finsupp` and
`not_lpPhaseEquiv_finsuppFractionalSynthesis` for `Gabor.gaussianWindowLp` and
`twoPointNonCollinearFinsupp`: for every `s > 0` and `θ : ℝ`, the synthesized pair `f, fx` in
`Gabor.fractionalShiftInvariantSubspace s θ (Gabor.reflectLp Gabor.gaussianWindowLp)` has
identical STFT magnitudes along `parallelLines θ (1 / s)`, fails global phase equivalence, and
witnesses that `(Gabor.gaussianWindowLp, parallelLines θ (1 / s))` is not an STFT uniqueness
pair. -/
theorem gaussian_twoPoint_parallelLines_witness {s : ℝ} (hs : 0 < s) (θ : ℝ) :
    let u := Gabor.reflectLp Gabor.gaussianWindowLp
    let f := finsuppFractionalSynthesis s θ u twoPointNonCollinearFinsupp
    let fx := finsuppFractionalSynthesis s θ u (conjFinsupp twoPointNonCollinearFinsupp)
    f ∈ Gabor.fractionalShiftInvariantSubspace s θ u ∧
      fx ∈ Gabor.fractionalShiftInvariantSubspace s θ u ∧
      (∀ p ∈ parallelLines θ (1 / s),
        ‖Gabor.stft Gabor.gaussianWindowLp f p.1 p.2‖ =
          ‖Gabor.stft Gabor.gaussianWindowLp fx p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft Gabor.gaussianWindowLp f p.1 p.2‖) ''
          parallelLines θ (1 / s) =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft Gabor.gaussianWindowLp fx p.1 p.2‖) ''
          parallelLines θ (1 / s) ∧
      ¬ Gabor.LpPhaseEquiv f fx ∧
      ¬ IsStftUniquenessPair Gabor.gaussianWindowLp (parallelLines θ (1 / s)) := by
  intro u f fx
  have hu : u ≠ 0 := by
    dsimp only [u]
    rw [Gabor.reflectLp_gaussianWindowLp]
    exact Gabor.gaussianWindowLp_ne_zero
  have hspec := parallelLines_spectr_eq_finsupp Gabor.gaussianWindowLp hs θ
    twoPointNonCollinearFinsupp
  have hne : ¬ Gabor.LpPhaseEquiv f fx :=
    not_lpPhaseEquiv_finsuppFractionalSynthesis hu hs θ
      twoPointNonCollinearFinsupp_isNonCollinearL2Seq
  have huniq : ¬ IsStftUniquenessPair Gabor.gaussianWindowLp (parallelLines θ (1 / s)) :=
    (not_isStftUniquenessPair_of_same_spectrogram hspec.1 hne).1
  exact ⟨finsuppFractionalSynthesis_mem_subspace s θ u twoPointNonCollinearFinsupp,
    finsuppFractionalSynthesis_mem_subspace s θ u (conjFinsupp twoPointNonCollinearFinsupp),
    hspec.1, hspec.2, hne, huniq⟩

end Papers.arxiv_2111_02227
