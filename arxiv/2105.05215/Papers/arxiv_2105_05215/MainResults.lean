module

public import Papers.arxiv_2105_05215.DoublyInvariant
public import Papers.arxiv_2105_05215.Preliminaries

/-!
# Characterization of Doubly Invariant Subspaces of $\ell^2(\mathbb{R})$

Main convolution characterization of translation-invariant closed subspaces of $\ell^2(\mathbb{R})$
for Amol Sasane, *Doubly invariant subspaces of the Besicovitch space* (`arXiv:2105.05215`),
combining Theorem 3.1 (`doublyInvariant_L2Bohr_iff`) and Lemma 2.2 (`bohrCoeff_mul_eq_tsum`).
All proofs use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_05215.indicatorBohrCoeff`: the Bohr coefficient sequence
  $\widehat{\sigma} \in \ell^2(\mathbb{R})$ of a measurable subset $\sigma \subset \mathbb{R}_B$,
  satisfying $\widehat{\sigma}(\lambda) =
  \int_{\mathbb{R}_B} \mathbf{1}_\sigma \overline{\chi_\lambda}\,d\mu
  = \int_\sigma \overline{\chi_\lambda}\,d\mu$.
* `Papers.arxiv_2105_05215.doublyInvariant_ell2Real_iff`: Corollary 3.2 of
  `arXiv:2105.05215`, characterizing closed subspaces $E \subset \ell^2(\mathbb{R})$ satisfying
  $S_\lambda E = E$ for all $\lambda \in \mathbb{R}$ both as
  $(\mathcal{F}^{-1}\iota^{-1} M_{\mathbf{1}_\sigma} \iota \mathcal{F})\ell^2(\mathbb{R})$ and as
  the convolution range
  $\{\lambda \mapsto \sum_{\alpha \in \mathbb{R}} \widehat{\sigma}(\lambda - \alpha)\varphi(\alpha)
  : \varphi \in \ell^2(\mathbb{R})\}$ for a $\mu$-a.e. unique measurable set
  $\sigma \subset \mathbb{R}_B$.
* `Papers.arxiv_2105_05215.exists_proper_nontrivial_doublyInvariant_ell2Real`: explicit witness
  of a proper nontrivial closed doubly shift-invariant subspace of $\ell^2(\mathbb{R})$.

## Source correspondence

From `main.tex` (`arXiv:2105.05215`), Section 3:
* `main.tex:609-614`: `indicatorBohrCoeff`, `indicatorBohrCoeff_eq_bohrTransformL2_symm`,
  `indicatorBohrCoeff_apply`, `indicatorBohrCoeff_apply_setIntegral`.
* `main.tex:620-635` (``):
  `bohrTransformL2_symm_mul_indicator_apply`, `doublyInvariant_ell2Real_iff`,
  `doublyInvariant_ell2Real_besicovitch_iff`,
  `exists_proper_nontrivial_doublyInvariant_ell2Real`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05215

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

/-! ### 1. Bohr coefficients $\widehat{\sigma} \in \ell^2(\mathbb{R})$ of measurable subsets -/

/-- Identification of `indicatorBohrCoeff hsigma` ($\mathcal{F}^{-1}\iota^{-1}\mathbf{1}_\sigma$)
with `bohrTransformL2.symm (indicatorL2 bohrMeasure hsigma)`. -/
theorem indicatorBohrCoeff_eq_bohrTransformL2_symm {sigma : Set BohrReal}
    (hsigma : MeasurableSet sigma) :
    indicatorBohrCoeff hsigma = bohrTransformL2.symm (indicatorL2 bohrMeasure hsigma) := by
  rw [indicatorBohrCoeff_def]
  apply bohrTransform.injective
  rw [LinearIsometryEquiv.apply_symm_apply, bohrTransform_eq_besicovitchToL2Bohr_symm_comp,
    Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Evaluation of $\widehat{\sigma}(\lambda)$ as an integral against $\mathbf{1}_\sigma$. -/
theorem indicatorBohrCoeff_apply {sigma : Set BohrReal} (hsigma : MeasurableSet sigma) (lam : ℝ) :
    indicatorBohrCoeff hsigma lam =
      ∫ xi, (indicatorLinfty bohrMeasure hsigma : BohrReal → ℂ) xi *
        star (bohrCharCts lam xi) ∂bohrMeasure := by
  rw [indicatorBohrCoeff_eq_bohrTransformL2_symm, bohrTransformL2_symm_apply, bohrCoeffL2_def]
  refine integral_congr_ae ?_
  filter_upwards
    [MeasureTheory.indicatorConstLp_coeFn (p := 2) (hs := hsigma) (c := (1 : ℂ)),
      MeasureTheory.indicatorConstLp_coeFn (p := ⊤) (hs := hsigma) (c := (1 : ℂ))] with xi h2 hinf
  rw [h2, hinf]

/-- Evaluation of $\widehat{\sigma}(\lambda)$ as a set integral over $\sigma$. -/
theorem indicatorBohrCoeff_apply_setIntegral {sigma : Set BohrReal} (hsigma : MeasurableSet sigma)
    (lam : ℝ) :
    indicatorBohrCoeff hsigma lam =
      ∫ xi in sigma, star (bohrCharCts lam xi) ∂bohrMeasure := by
  rw [indicatorBohrCoeff_apply hsigma lam, ← integral_indicator hsigma]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := ⊤) (hs := hsigma) (c := (1 : ℂ))]
    with xi hinf
  rw [hinf]
  by_cases hx : xi ∈ sigma <;> simp [hx]

private theorem indicatorLinfty_toLp_two_eq {sigma : Set BohrReal} (hsigma : MeasurableSet sigma) :
    linftyToL2 (indicatorLinfty bohrMeasure hsigma) = indicatorL2 bohrMeasure hsigma := by
  ext
  filter_upwards [linftyToL2_coeFn (indicatorLinfty bohrMeasure hsigma),
    MeasureTheory.indicatorConstLp_coeFn (p := ⊤) (hs := hsigma) (c := (1 : ℂ)),
    MeasureTheory.indicatorConstLp_coeFn (p := 2) (hs := hsigma) (c := (1 : ℂ))]
    with xi h1 hinf h2
  rw [h1, hinf, h2]

/-- Convolution formula for indicator multiplication: for $\varphi \in \ell^2(\mathbb{R})$ and
$\lambda \in \mathbb{R}$,
$(\mathcal{F}^{-1}\iota^{-1} M_{\mathbf{1}_\sigma} \iota \mathcal{F} \varphi)(\lambda) =
\sum_{\alpha \in \mathbb{R}} \widehat{\sigma}(\lambda - \alpha)\,\varphi(\alpha)$. -/
theorem bohrTransformL2_symm_mul_indicator_apply {sigma : Set BohrReal}
    (hsigma : MeasurableSet sigma) (phi : lp (fun _ : ℝ ↦ ℂ) 2) (lam : ℝ) :
    Summable (fun alpha : ℝ ↦ indicatorBohrCoeff hsigma (lam - alpha) * phi alpha) ∧
    bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure hsigma) (bohrTransformL2 phi)) lam =
      ∑' alpha : ℝ, indicatorBohrCoeff hsigma (lam - alpha) * phi alpha := by
  obtain ⟨hsumm, htsum⟩ :=
    bohrCoeff_mul_eq_tsum (indicatorLinfty bohrMeasure hsigma) (bohrTransformL2 phi) lam
  have hterm : ∀ alpha : ℝ,
      bohrCoeffL2 (linftyToL2 (indicatorLinfty bohrMeasure hsigma)) alpha *
        bohrCoeffL2 (bohrTransformL2 phi) (lam - alpha) =
      indicatorBohrCoeff hsigma alpha * phi (lam - alpha) := by
    intro alpha
    rw [indicatorLinfty_toLp_two_eq hsigma, ← bohrTransformL2_symm_apply,
      ← bohrTransformL2_symm_apply, LinearIsometryEquiv.symm_apply_apply,
      ← indicatorBohrCoeff_eq_bohrTransformL2_symm hsigma]
  simp_rw [hterm] at hsumm htsum
  have heq : (fun alpha : ℝ ↦ indicatorBohrCoeff hsigma alpha * phi (lam - alpha)) ∘
      (Equiv.subLeft lam) =
      fun alpha : ℝ ↦ indicatorBohrCoeff hsigma (lam - alpha) * phi alpha := by
    ext alpha
    simp
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact (Equiv.subLeft lam).summable_iff.mpr hsumm
  · rw [bohrTransformL2_symm_apply, htsum, ← heq]
    exact ((Equiv.subLeft lam).tsum_eq fun alpha ↦
      indicatorBohrCoeff hsigma alpha * phi (lam - alpha)).symm

/-! ### 2. Main characterization theorem for $\ell^2(\mathbb{R})$ (Corollary 3.2) -/

private theorem shiftEll2_image_eq_iff (E : Submodule ℂ (lp (fun _ : ℝ ↦ ℂ) 2)) (lam : ℝ) :
    Set.image (shiftEll2 lam) (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) ↔
    Set.image (mulL2Op (bohrCharLinfty lam))
        ((E.map bohrTransformL2.toLinearMap : Submodule ℂ (Lp ℂ 2 bohrMeasure)) :
          Set (Lp ℂ 2 bohrMeasure)) =
      ((E.map bohrTransformL2.toLinearMap : Submodule ℂ (Lp ℂ 2 bohrMeasure)) :
        Set (Lp ℂ 2 bohrMeasure)) := by
  have himg_coe : ((E.map bohrTransformL2.toLinearMap : Submodule ℂ (Lp ℂ 2 bohrMeasure)) :
      Set (Lp ℂ 2 bohrMeasure)) =
      Set.image bohrTransformL2 (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) := by
    ext g
    simp
  rw [himg_coe]
  have hconj : ∀ f : lp (fun _ : ℝ ↦ ℂ) 2,
      mulL2Op (bohrCharLinfty lam) (bohrTransformL2 f) =
        bohrTransformL2 (shiftEll2 lam f) := by
    intro f
    apply bohrTransformL2.symm.injective
    rw [bohrTransformL2_symm_mul_bohrChar, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  have hcomp : Set.image (mulL2Op (bohrCharLinfty lam))
      (Set.image bohrTransformL2 (E : Set (lp (fun _ : ℝ ↦ ℂ) 2))) =
      Set.image bohrTransformL2 (Set.image (shiftEll2 lam) (E : Set (lp (fun _ : ℝ ↦ ℂ) 2))) := by
    ext g
    simp only [Set.mem_image, exists_exists_and_eq_and, hconj]
  rw [hcomp, bohrTransformL2.injective.image_injective.eq_iff]

/-- Characterization of doubly shift-invariant closed subspaces of $\ell^2(\mathbb{R})$:
a closed subspace $E \subset \ell^2(\mathbb{R})$ satisfies $S_\lambda E = E$ for all
$\lambda \in \mathbb{R}$ if and only if there exists a measurable set $\sigma \subset \mathbb{R}_B$,
unique up to a set of $\mu$-measure $0$, such that
$$E = (\mathcal{F}^{-1}\iota^{-1} M_{\mathbf{1}_\sigma} \iota \mathcal{F})\ell^2(\mathbb{R}) =
\left\{f \in \ell^2(\mathbb{R}) \;\middle|\; f(\lambda) =
\sum_{\alpha \in \mathbb{R}} \widehat{\sigma}(\lambda - \alpha)\,\varphi(\alpha),\
\varphi \in \ell^2(\mathbb{R})\right\}.$$ -/
theorem doublyInvariant_ell2Real_iff (E : Submodule ℂ (lp (fun _ : ℝ ↦ ℂ) 2))
    (hE : IsClosed (E : Set (lp (fun _ : ℝ ↦ ℂ) 2))) :
    (∀ lam : ℝ,
      Set.image (shiftEll2 lam) (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        (E : Set (lp (fun _ : ℝ ↦ ℂ) 2))) ↔
    (∃ (sigma : Set BohrReal) (hsigma : MeasurableSet sigma),
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
          bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure hsigma)
            (bohrTransformL2 phi))) ∧
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        {f : lp (fun _ : ℝ ↦ ℂ) 2 |
          ∃ phi : lp (fun _ : ℝ ↦ ℂ) 2, ∀ lam : ℝ,
            f lam = ∑' alpha : ℝ, indicatorBohrCoeff hsigma (lam - alpha) * phi alpha}) ∧
    (∀ (sigma1 sigma2 : Set BohrReal) (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
          bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure h1)
            (bohrTransformL2 phi))) →
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
          bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure h2)
            (bohrTransformL2 phi))) →
      sigma1 =ᵐ[bohrMeasure] sigma2) := by
  let E' : Submodule ℂ (Lp ℂ 2 bohrMeasure) := E.map bohrTransformL2.toLinearMap
  have hE'_coe : (E' : Set (Lp ℂ 2 bohrMeasure)) =
      Set.image bohrTransformL2 (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) := by
    ext g
    simp [E']
  have hE'_closed : IsClosed (E' : Set (Lp ℂ 2 bohrMeasure)) := by
    rw [hE'_coe]
    exact bohrTransformL2.toHomeomorph.isClosed_image.mpr hE
  have hrange_iff : ∀ (sigma : Set BohrReal) (hsigma : MeasurableSet sigma),
      ((E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
          bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure hsigma)
            (bohrTransformL2 phi)))) ↔
      ((E' : Set (Lp ℂ 2 bohrMeasure)) =
        Set.range (mulL2Op (indicatorLinfty bohrMeasure hsigma))) := by
    intro sigma hsigma
    rw [hE'_coe]
    constructor
    · intro hEq
      ext g
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨f, hfE, rfl⟩
        have hfR : f ∈ Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
            bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure hsigma)
              (bohrTransformL2 phi))) := hEq ▸ hfE
        obtain ⟨phi, rfl⟩ := hfR
        exact ⟨bohrTransformL2 phi,
          (LinearIsometryEquiv.apply_symm_apply bohrTransformL2
            (mulL2Op (indicatorLinfty bohrMeasure hsigma) (bohrTransformL2 phi))).symm⟩
      · rintro ⟨psi, rfl⟩
        refine ⟨bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure hsigma) psi), ?_,
          LinearIsometryEquiv.apply_symm_apply bohrTransformL2
            (mulL2Op (indicatorLinfty bohrMeasure hsigma) psi)⟩
        rw [hEq]
        refine ⟨bohrTransformL2.symm psi, ?_⟩
        dsimp only
        rw [LinearIsometryEquiv.apply_symm_apply]
    · intro hEq
      ext f
      simp only [Set.mem_range]
      constructor
      · intro hfE
        have hgE' : bohrTransformL2 f ∈ Set.image bohrTransformL2
            (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) := ⟨f, hfE, rfl⟩
        rw [hEq] at hgE'
        obtain ⟨psi, hpsi⟩ := hgE'
        refine ⟨bohrTransformL2.symm psi, ?_⟩
        rw [LinearIsometryEquiv.apply_symm_apply, hpsi, LinearIsometryEquiv.symm_apply_apply]
      · rintro ⟨phi, rfl⟩
        have hgR : mulL2Op (indicatorLinfty bohrMeasure hsigma) (bohrTransformL2 phi) ∈
            Set.range (mulL2Op (indicatorLinfty bohrMeasure hsigma)) :=
          ⟨bohrTransformL2 phi, rfl⟩
        rw [← hEq] at hgR
        obtain ⟨f0, hf0E, hf0⟩ := hgR
        have hfeq : bohrTransformL2.symm
            (mulL2Op (indicatorLinfty bohrMeasure hsigma) (bohrTransformL2 phi)) = f0 := by
          rw [← hf0, LinearIsometryEquiv.symm_apply_apply]
        rwa [hfeq]
  have hconv_eq : ∀ (sigma : Set BohrReal) (hsigma : MeasurableSet sigma),
      Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
        bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure hsigma)
          (bohrTransformL2 phi))) =
      {f : lp (fun _ : ℝ ↦ ℂ) 2 |
        ∃ phi : lp (fun _ : ℝ ↦ ℂ) 2, ∀ lam : ℝ,
          f lam = ∑' alpha : ℝ, indicatorBohrCoeff hsigma (lam - alpha) * phi alpha} := by
    intro sigma hsigma
    ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨phi, rfl⟩
      exact ⟨phi, fun lam ↦ (bohrTransformL2_symm_mul_indicator_apply hsigma phi lam).2⟩
    · rintro ⟨phi, hphi⟩
      refine ⟨phi, ?_⟩
      ext lam
      rw [(bohrTransformL2_symm_mul_indicator_apply hsigma phi lam).2, hphi lam]
  constructor
  · intro hinv
    have hinv' : ∀ lam : ℝ,
        Set.image (mulL2Op (bohrCharLinfty lam)) (E' : Set (Lp ℂ 2 bohrMeasure)) =
          (E' : Set (Lp ℂ 2 bohrMeasure)) :=
      fun lam ↦ (shiftEll2_image_eq_iff E lam).mp (hinv lam)
    obtain ⟨⟨sigma, hsigma, hE'_range, _⟩, huniq⟩ :=
      (doublyInvariant_L2Bohr_iff E' hE'_closed).mp hinv'
    have hE_range : (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
          bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure hsigma)
            (bohrTransformL2 phi))) :=
      (hrange_iff sigma hsigma).mpr hE'_range
    exact ⟨⟨sigma, hsigma, hE_range, hE_range.trans (hconv_eq sigma hsigma)⟩,
      fun s1 s2 h1 h2 hr1 hr2 ↦
        huniq s1 s2 h1 h2 ((hrange_iff s1 h1).mp hr1) ((hrange_iff s2 h2).mp hr2)⟩
  · rintro ⟨⟨sigma, hsigma, hE_range, _⟩, _⟩ lam
    rw [shiftEll2_image_eq_iff]
    have hE'_range : (E' : Set (Lp ℂ 2 bohrMeasure)) =
        Set.range (mulL2Op (indicatorLinfty bohrMeasure hsigma)) :=
      (hrange_iff sigma hsigma).mp hE_range
    have hcomm : ∀ (a b : Lp ℂ ⊤ bohrMeasure) (x : Lp ℂ 2 bohrMeasure),
        mulL2Op a (mulL2Op b x) = mulL2Op b (mulL2Op a x) :=
      fun a b x ↦ DFunLike.congr_fun (Lp.commute_multiplicationOperator a b) x
    rw [hE'_range]
    ext g
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨psi, rfl⟩, rfl⟩
      exact ⟨mulL2Op (bohrCharLinfty lam) psi,
        (hcomm (bohrCharLinfty lam) (indicatorLinfty bohrMeasure hsigma) psi).symm⟩
    · rintro ⟨psi, rfl⟩
      refine ⟨mulL2Op (indicatorLinfty bohrMeasure hsigma) (mulL2Op (bohrCharLinfty (-lam)) psi),
        ⟨mulL2Op (bohrCharLinfty (-lam)) psi, rfl⟩, ?_⟩
      rw [hcomm (bohrCharLinfty lam) (indicatorLinfty bohrMeasure hsigma)]
      congr 1
      ext
      rw [bohrCharLinfty_def, bohrCharLinfty_def]
      filter_upwards
        [MeasureTheory.Lp.multiplicationOperator_ae
            (ContinuousMap.toLp ⊤ bohrMeasure ℂ (bohrCharCts lam))
            (mulL2Op (ContinuousMap.toLp ⊤ bohrMeasure ℂ (bohrCharCts (-lam))) psi),
          MeasureTheory.Lp.multiplicationOperator_ae
            (ContinuousMap.toLp ⊤ bohrMeasure ℂ (bohrCharCts (-lam))) psi,
          ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) bohrMeasure (bohrCharCts lam),
          ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) bohrMeasure (bohrCharCts (-lam))]
        with xi h1 h2 hl hnl
      rw [h1, smul_eq_mul, h2, smul_eq_mul, hl, hnl, ← mul_assoc, ← ContinuousMap.mul_apply,
        ← Fourier.bohrCharCts_add, add_neg_cancel, Fourier.bohrCharCts_zero,
        ContinuousMap.one_apply, one_mul]

/-- Characterization of doubly shift-invariant closed subspaces of $\ell^2(\mathbb{R})$ via the
explicit Besicovitch factorization
$\mathcal{F}^{-1} \iota^{-1} M_{\mathbf{1}_\sigma} \iota \mathcal{F}$: a closed subspace
$E \subset \ell^2(\mathbb{R})$ satisfies $S_\lambda E = E$ for all $\lambda \in \mathbb{R}$ if
and only if there exists a $\mu$-a.e. unique measurable set $\sigma \subset \mathbb{R}_B$ such
that $E = (\mathcal{F}^{-1}\iota^{-1} M_{\mathbf{1}_\sigma} \iota \mathcal{F})\ell^2(\mathbb{R})$
and equivalently $E$ is the convolution range of $\ell^2(\mathbb{R})$ with kernel
$\widehat{\sigma}$. -/
theorem doublyInvariant_ell2Real_besicovitch_iff (E : Submodule ℂ (lp (fun _ : ℝ ↦ ℂ) 2))
    (hE : IsClosed (E : Set (lp (fun _ : ℝ ↦ ℂ) 2))) :
    (∀ lam : ℝ,
      Set.image (shiftEll2 lam) (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        (E : Set (lp (fun _ : ℝ ↦ ℂ) 2))) ↔
    (∃ (sigma : Set BohrReal) (hsigma : MeasurableSet sigma),
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
          bohrTransform.symm (besicovitchToL2Bohr.symm
            (mulL2Op (indicatorLinfty bohrMeasure hsigma)
              (besicovitchToL2Bohr (bohrTransform phi))))) ∧
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        {f : lp (fun _ : ℝ ↦ ℂ) 2 |
          ∃ phi : lp (fun _ : ℝ ↦ ℂ) 2, ∀ lam : ℝ,
            f lam = ∑' alpha : ℝ, indicatorBohrCoeff hsigma (lam - alpha) * phi alpha}) ∧
    (∀ (sigma1 sigma2 : Set BohrReal) (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
          bohrTransform.symm (besicovitchToL2Bohr.symm
            (mulL2Op (indicatorLinfty bohrMeasure h1)
              (besicovitchToL2Bohr (bohrTransform phi))))) →
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
          bohrTransform.symm (besicovitchToL2Bohr.symm
            (mulL2Op (indicatorLinfty bohrMeasure h2)
              (besicovitchToL2Bohr (bohrTransform phi))))) →
      sigma1 =ᵐ[bohrMeasure] sigma2) := by
  have heq : ∀ (sigma : Set BohrReal) (hsigma : MeasurableSet sigma)
      (phi : lp (fun _ : ℝ ↦ ℂ) 2),
      bohrTransform.symm (besicovitchToL2Bohr.symm
        (mulL2Op (indicatorLinfty bohrMeasure hsigma)
          (besicovitchToL2Bohr (bohrTransform phi)))) =
      bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure hsigma)
        (bohrTransformL2 phi)) := by
    intro sigma hsigma phi
    have h1 : besicovitchToL2Bohr (bohrTransform phi) = bohrTransformL2 phi := by
      rw [bohrTransform_eq_besicovitchToL2Bohr_symm_comp, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [h1]
    apply bohrTransform.injective
    rw [LinearIsometryEquiv.apply_symm_apply, bohrTransform_eq_besicovitchToL2Bohr_symm_comp,
      Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  simp_rw [heq]
  exact doublyInvariant_ell2Real_iff E hE

/-! ### 3. Concrete proper nontrivial witness on $\ell^2(\mathbb{R})$ -/

/-- Explicit witness of a proper nontrivial closed doubly shift-invariant subspace
$E \subset \ell^2(\mathbb{R})$ ($\bot \neq E \neq \top$) with $S_\lambda E = E$ for all
$\lambda \in \mathbb{R}$ and convolution kernel $\widehat{\sigma} \in \ell^2(\mathbb{R})$. -/
theorem exists_proper_nontrivial_doublyInvariant_ell2Real :
    ∃ (E : Submodule ℂ (lp (fun _ : ℝ ↦ ℂ) 2)) (sigma : Set BohrReal)
      (hsigma : MeasurableSet sigma),
      IsClosed (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) ∧
      E ≠ ⊥ ∧
      E ≠ ⊤ ∧
      (∀ lam : ℝ,
        Set.image (shiftEll2 lam) (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
          (E : Set (lp (fun _ : ℝ ↦ ℂ) 2))) ∧
      (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        {f : lp (fun _ : ℝ ↦ ℂ) 2 |
          ∃ phi : lp (fun _ : ℝ ↦ ℂ) 2, ∀ lam : ℝ,
            f lam = ∑' alpha : ℝ, indicatorBohrCoeff hsigma (lam - alpha) * phi alpha} := by
  obtain ⟨E', sigma, hsigma, hE'_closed, hE'_ne_bot, hE'_ne_top, _, _, hE'_inv, hE'_range⟩ :=
    exists_proper_nontrivial_doublyInvariant_L2Bohr
  let E : Submodule ℂ (lp (fun _ : ℝ ↦ ℂ) 2) := E'.map bohrTransformL2.symm.toLinearMap
  have hE_coe : (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
      Set.image bohrTransformL2.symm (E' : Set (Lp ℂ 2 bohrMeasure)) := by
    ext f
    simp [E]
  have hE_closed : IsClosed (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) := by
    rw [hE_coe]
    exact bohrTransformL2.symm.toHomeomorph.isClosed_image.mpr hE'_closed
  have hE_ne_bot : E ≠ ⊥ := by
    intro hbot
    apply hE'_ne_bot
    rw [Submodule.eq_bot_iff] at hbot ⊢
    intro g hg
    have hm : bohrTransformL2.symm g ∈ E := ⟨g, hg, rfl⟩
    have h0 := hbot _ hm
    exact bohrTransformL2.symm.injective (by simpa using h0)
  have hE_ne_top : E ≠ ⊤ := by
    intro htop
    apply hE'_ne_top
    rw [Submodule.eq_top_iff'] at htop ⊢
    intro g
    obtain ⟨g0, hg0, hEq⟩ := htop (bohrTransformL2.symm g)
    have hgg0 : g0 = g := bohrTransformL2.symm.injective hEq
    rwa [← hgg0]
  have hE_range : (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
      Set.range (fun phi : lp (fun _ : ℝ ↦ ℂ) 2 ↦
        bohrTransformL2.symm (mulL2Op (indicatorLinfty bohrMeasure hsigma)
          (bohrTransformL2 phi))) := by
    rw [hE_coe, hE'_range]
    ext f
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨psi, rfl⟩, rfl⟩
      exact ⟨bohrTransformL2.symm psi, by rw [LinearIsometryEquiv.apply_symm_apply]⟩
    · rintro ⟨phi, rfl⟩
      exact ⟨mulL2Op (indicatorLinfty bohrMeasure hsigma) (bohrTransformL2 phi),
        ⟨bohrTransformL2 phi, rfl⟩, rfl⟩
  have hE_conv : (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
      {f : lp (fun _ : ℝ ↦ ℂ) 2 |
        ∃ phi : lp (fun _ : ℝ ↦ ℂ) 2, ∀ lam : ℝ,
          f lam = ∑' alpha : ℝ, indicatorBohrCoeff hsigma (lam - alpha) * phi alpha} := by
    rw [hE_range]
    ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨phi, rfl⟩
      exact ⟨phi, fun lam ↦ (bohrTransformL2_symm_mul_indicator_apply hsigma phi lam).2⟩
    · rintro ⟨phi, hphi⟩
      refine ⟨phi, ?_⟩
      ext lam
      rw [(bohrTransformL2_symm_mul_indicator_apply hsigma phi lam).2, hphi lam]
  have hE_inv : ∀ lam : ℝ,
      Set.image (shiftEll2 lam) (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) =
        (E : Set (lp (fun _ : ℝ ↦ ℂ) 2)) := by
    intro lam
    have hmap : E.map bohrTransformL2.toLinearMap = E' := by
      ext g
      simp only [E, Submodule.mem_map]
      change (∃ x, (∃ g0 ∈ E', bohrTransformL2.symm g0 = x) ∧ bohrTransformL2 x = g) ↔ g ∈ E'
      constructor
      · rintro ⟨_, ⟨g0, hg0, rfl⟩, rfl⟩
        simpa using hg0
      · intro hg
        exact ⟨bohrTransformL2.symm g, ⟨g, hg, rfl⟩,
          LinearIsometryEquiv.apply_symm_apply bohrTransformL2 g⟩
    rw [shiftEll2_image_eq_iff, hmap]
    exact hE'_inv lam
  exact ⟨E, sigma, hsigma, hE_closed, hE_ne_bot, hE_ne_top, hE_inv, hE_conv⟩

end Papers.arxiv_2105_05215
