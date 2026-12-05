module

public import Papers.arxiv_2105_05215.Defs
public import PaperLib.Analysis.Fourier.BochnerFejer

import Mathlib.Analysis.PSeries

/-!
# Preliminaries on the Besicovitch Space $AP^2$

Section 2 preliminaries for Amol Sasane, *Doubly invariant subspaces of the Besicovitch space*
(`arXiv:2105.05215`), streamlined via `PaperLib.Analysis.Fourier.BesicovitchSpace` and
`PaperLib.Analysis.Fourier.BochnerFejer`. All proofs use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_05215.bohrHilbertBasis`,
  `Papers.arxiv_2105_05215.bohrTransformL2_symm_mul_bohrChar`: orthonormal Bohr character basis
  of $L^2_\mu(\mathbb{R}_B)$ and shift-modulation intertwining under the inverse Bohr transform.
* `Papers.arxiv_2105_05215.tendsto_section2ExamplePoly_besicovitch`,
  `Papers.arxiv_2105_05215.not_convergent_section2ExamplePoly_pointwise`: $AP^2$-convergence and
  everywhere pointwise divergence of $q_n(x) = \sum_{k=1}^n \frac{1}{k} e^{i\frac{1}{k} x}$.
* `Papers.arxiv_2105_05215.norm_tsum_bohrCoeff_mul_conj_sq_le`: Cauchy–Schwarz inequality for
  Bohr coefficients in $L^2_\mu(\mathbb{R}_B)$.
* `Papers.arxiv_2105_05215.exists_trigPoly_tendsto_of_mem_AP`,
  `Papers.arxiv_2105_05215.exists_trigPoly_tendsto_of_mem_almostPeriodicSubalgebra`: uniform
  trigonometric-polynomial approximation in $AP(\mathbb{R})$ preserving the Bohr spectrum.
* `Papers.arxiv_2105_05215.bohrCoeff_mul_eq_tsum`,
  `Papers.arxiv_2105_05215.bohrTransform_symm_mul_eq_tsum`: convolution formula for Bohr
  coefficients of $fg$ with $f \in L^\infty_\mu(\mathbb{R}_B)$ and $g \in L^2_\mu(\mathbb{R}_B)$.
* `Papers.arxiv_2105_05215.not_forall_Linfty_tendsto_trigPoly_Linfty`,
  `Papers.arxiv_2105_05215.exists_trigPoly_tendsto_L2_of_mem_Linfty`: counterexample to uniform
  trigonometric-polynomial approximation in $L^\infty_\mu(\mathbb{R}_B)$ and its sharp
  $L^2_\mu(\mathbb{R}_B)$ repair.

## Source correspondence

From `main.tex` (`arXiv:2105.05215`), Section 2:
* `main.tex:251-258`: `section2ExamplePoly_apply`, `tendsto_section2ExamplePoly_besicovitch`,
  `not_convergent_section2ExamplePoly_pointwise`.
* `main.tex:375-383`: `norm_tsum_bohrCoeff_mul_conj_sq_le`.
* `main.tex:386-392` (Approximation Proposition): `exists_trigPoly_tendsto_of_mem_AP`,
  `exists_trigPoly_tendsto_of_mem_almostPeriodicSubalgebra`.
* `main.tex:396-489` (Lemma 2.2, ``): `bohrCoeff_mul_eq_tsum`,
  `bohrTransform_symm_mul_eq_tsum`.
* `main.tex:458-464` (Lemma 2.2 uniform-approximation proof step):
  `not_forall_Linfty_tendsto_trigPoly_Linfty`, `exists_trigPoly_tendsto_L2_of_mem_Linfty`.

## Formalization notes

In the proof of Lemma 2.2 (`main.tex:458-464`, `arXiv:2105.05215`), an intermediate step invokes
the Approximation Proposition for $f \in L^\infty_\mu(\mathbb{R}_B)$ to approximate $f$ in
$L^\infty_\mu(\mathbb{R}_B)$ by trigonometric polynomials in $\iota\mathcal{T}$. Because
$\iota\mathcal{T} \subset C(\mathbb{R}_B, \mathbb{C})$ and the embedding
$C(\mathbb{R}_B, \mathbb{C}) \hookrightarrow L^\infty_\mu(\mathbb{R}_B)$ is isometric on the
connected space $\mathbb{R}_B$, discontinuous indicators such as
$\mathbf{1}_{\{\mathrm{Re}\,\chi_1 > 0\}}$ admit no such $L^\infty$-approximation
(`not_forall_Linfty_tendsto_trigPoly_Linfty`). The Lemma 2.2 conclusion itself is true and proved
directly via Parseval's identity in $L^2_\mu(\mathbb{R}_B)$ (`bohrCoeff_mul_eq_tsum`,
`bohrTransform_symm_mul_eq_tsum`), alongside the sharp $L^2$-approximation repair
`exists_trigPoly_tendsto_L2_of_mem_Linfty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05215

open Filter MeasureTheory Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction

/-! ### 1. Orthonormal Hilbert basis and Bohr transform recalls -/

/-- Orthogonality of Bohr characters in $L^2_\mu(\mathbb{R}_B)$. -/
theorem inner_bohrCharLp (alpha beta : ℝ) :
    ⟪bohrCharLp alpha, bohrCharLp beta⟫_ℂ = by classical exact if alpha = beta then 1 else 0 :=
  Fourier.inner_bohrCharLp alpha beta

/-- The Bohr characters $\{\chi_\lambda : \lambda \in \mathbb{R}\}$ are orthonormal in $L^2$. -/
theorem orthonormal_bohrCharLp : Orthonormal ℂ bohrCharLp := Fourier.orthonormal_bohrCharLp

/-- The linear span of the Bohr characters is dense in $L^2_\mu(\mathbb{R}_B)$. -/
theorem span_bohrCharLp_orthogonal_eq_bot : (Submodule.span ℂ (Set.range bohrCharLp))ᗮ = ⊥ :=
  Fourier.span_bohrCharLp_orthogonal_eq_bot

/-- Orthonormal Hilbert basis of $L^2_\mu(\mathbb{R}_B)$ formed by the Bohr characters. -/
public abbrev bohrHilbertBasis : HilbertBasis ℝ ℂ (Lp ℂ 2 bohrMeasure) := Fourier.bohrHilbertBasis

/-- Evaluation of the Bohr Hilbert basis at a frequency $\lambda \in \mathbb{R}$. -/
theorem bohrHilbertBasis_apply (lam : ℝ) : bohrHilbertBasis lam = bohrCharLp lam :=
  Fourier.bohrHilbertBasis_apply lam

/-- Coordinates in the Bohr Hilbert basis coincide with Bohr coefficients. -/
theorem bohrHilbertBasis_repr_apply (f : Lp ℂ 2 bohrMeasure) (lam : ℝ) :
    bohrHilbertBasis.repr f lam = bohrCoeffL2 f lam := Fourier.bohrHilbertBasis_repr_apply f lam

/-- Action of `bohrTransformL2` on a standard basis vector of $\ell^2(\mathbb{R})$. -/
theorem bohrTransformL2_single (lam : ℝ) :
    bohrTransformL2 (lp.single (E := fun _ : ℝ ↦ ℂ) 2 lam (1 : ℂ)) = bohrCharLp lam :=
  Fourier.bohrTransformL2_single lam

/-- Action of `bohrTransformL2` on a scaled standard basis vector of $\ell^2(\mathbb{R})$. -/
theorem bohrTransformL2_single_smul (lam : ℝ) (c : ℂ) :
    bohrTransformL2 (lp.single (E := fun _ : ℝ ↦ ℂ) 2 lam c) = c • bohrCharLp lam :=
  Fourier.bohrTransformL2_single_smul lam c

/-- Evaluation of the inverse Bohr transform on $L^2_\mu(\mathbb{R}_B)$. -/
theorem bohrTransformL2_symm_apply (f : Lp ℂ 2 bohrMeasure) (lam : ℝ) :
    bohrTransformL2.symm f lam = bohrCoeffL2 f lam := Fourier.bohrTransformL2_symm_apply f lam

/-- The inverse Bohr transform intertwines multiplication by $\chi_\lambda$ with $S_\lambda$. -/
theorem bohrTransformL2_symm_mul_bohrChar (lam : ℝ) (f : Lp ℂ 2 bohrMeasure) :
    bohrTransformL2.symm (mulL2Op (bohrCharLinfty lam) f) =
      shiftEll2 lam (bohrTransformL2.symm f) := by
  refine Fourier.bohrTransformL2_symm_mul_bohrChar lam f (mulL2Op (bohrCharLinfty lam) f) ?_
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (bohrCharLinfty lam) f,
    ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) bohrMeasure (bohrCharCts lam)] with xi hmul hlam
  rw [hmul, smul_eq_mul]; exact congrArg (· * (f : BohrReal → ℂ) xi) hlam

/-- Action of `bohrTransform` on a standard basis vector of $\ell^2(\mathbb{R})$. -/
theorem bohrTransform_single (lam : ℝ) :
    bohrTransform (lp.single (E := fun _ : ℝ ↦ ℂ) 2 lam (1 : ℂ)) =
      trigPolyToBesicovitch (Fourier.TrigPoly.expChar lam) := Fourier.bohrTransform_single lam

/-- Evaluation of the inverse Bohr transform $\mathcal{F}^{-1} : AP^2 \to \ell^2(\mathbb{R})$. -/
theorem bohrTransform_symm_apply (f : BesicovitchSpace) (lam : ℝ) :
    bohrTransform.symm f lam = meanValue (mulRealExpCharBesicovitch (-lam) f) :=
  Fourier.bohrTransform_symm_apply f lam

/-- Factorization $\mathcal{F} = \iota^{-1} \circ \mathcal{F}_{L^2}$. -/
theorem bohrTransform_eq_besicovitchToL2Bohr_symm_comp :
    (bohrTransform : lp (fun _ : ℝ ↦ ℂ) 2 → BesicovitchSpace) =
      besicovitchToL2Bohr.symm ∘ bohrTransformL2 :=
  Fourier.bohrTransform_eq_besicovitchToL2Bohr_symm_comp

private theorem bohrTransform_symm_besicovitchToL2Bohr_symm (f : Lp ℂ 2 bohrMeasure) :
    bohrTransform.symm (besicovitchToL2Bohr.symm f) = bohrTransformL2.symm f := by
  apply bohrTransform.injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    congr_fun bohrTransform_eq_besicovitchToL2Bohr_symm_comp (bohrTransformL2.symm f),
    Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Intertwining identity
$\mathcal{F}^{-1}\iota^{-1}(M_{\iota(e_\lambda)} f) = S_\lambda(\mathcal{F}^{-1}\iota^{-1} f)$. -/
theorem bohrTransform_symm_besicovitchToL2Bohr_symm_mul_bohrChar (lam : ℝ)
    (f : Lp ℂ 2 bohrMeasure) :
    bohrTransform.symm (besicovitchToL2Bohr.symm (mulL2Op (bohrCharLinfty lam) f)) =
      shiftEll2 lam (bohrTransform.symm (besicovitchToL2Bohr.symm f)) := by
  rw [bohrTransform_symm_besicovitchToL2Bohr_symm, bohrTransform_symm_besicovitchToL2Bohr_symm]
  exact bohrTransformL2_symm_mul_bohrChar lam f

/-! ### 2. Besicovitch inner product, $AP^2$, $AP$, mean value, and Bohr spectrum -/

/-- Orthogonality of real-line characters under the Besicovitch inner product. -/
theorem besicovitchInner_realExpChar (alpha beta : ℝ) :
    besicovitchInner (realExpChar alpha) (realExpChar beta) =
      by classical exact if alpha = beta then 1 else 0 :=
  Fourier.besicovitchInner_realExpChar alpha beta

/-- Identification of the Besicovitch inner product on trigonometric polynomials with $L^2$. -/
theorem besicovitchInner_trigPoly_eq_inner_bohr (a b : ℝ →₀ ℂ) :
    besicovitchInner (trigPolyOfFinsupp a) (trigPolyOfFinsupp b) =
      ⟪∑ lam ∈ b.support, b lam • bohrCharLp lam, ∑ lam ∈ a.support, a lam • bohrCharLp lam⟫_ℂ :=
  Fourier.besicovitchInner_trigPoly_eq_inner_bohr a b

/-- Image of a trigonometric polynomial under $\iota : AP^2 \simeq L^2_\mu(\mathbb{R}_B)$. -/
theorem besicovitchToL2Bohr_trigPoly (a : ℝ →₀ ℂ) :
    besicovitchToL2Bohr (trigPolyToBesicovitch (Fourier.TrigPoly.ofFinsupp a)) =
      ∑ lam ∈ a.support, a lam • bohrCharLp lam := Fourier.besicovitchToL2Bohr_trigPoly a

/-- Image of an exponential character $e_\lambda$ under $\iota$. -/
theorem besicovitchToL2Bohr_expChar (lam : ℝ) :
    besicovitchToL2Bohr (trigPolyToBesicovitch (Fourier.TrigPoly.expChar lam)) = bohrCharLp lam :=
  Fourier.besicovitchToL2Bohr_expChar lam

/-- The Besicovitch inner product agrees with the $L^2_\mu(\mathbb{R}_B)$ inner product. -/
theorem besicovitchInner_eq_inner_besicovitchToL2Bohr (p q : TrigPoly) :
    besicovitchInner p q =
      ⟪besicovitchToL2Bohr (trigPolyToBesicovitch q),
        besicovitchToL2Bohr (trigPolyToBesicovitch p)⟫_ℂ :=
  Fourier.besicovitchInner_eq_inner_besicovitchToL2Bohr p q

/-- The $*$-algebra isomorphism $\iota|_{AP} : AP(\mathbb{R}) \simeq⋆ₐ[ℂ] C(\mathbb{R}_B)$
is isometric. -/
theorem norm_apBohrEquiv (f : almostPeriodicSubalgebra) : ‖apBohrEquiv f‖ = ‖f‖ :=
  Fourier.norm_apBohrEquiv f

/-- Image of a real-line character $e_\lambda \in AP(\mathbb{R})$ under $\iota|_{AP}$. -/
theorem apBohrEquiv_realExpCharBCF (lam : ℝ) :
    apBohrEquiv (Fourier.mkAP (realExpCharBCF lam)
      (subset_closure (StarAlgebra.subset_adjoin (R := ℂ) (s := Set.range realExpCharBCF)
        (⟨lam, rfl⟩ : realExpCharBCF lam ∈ Set.range realExpCharBCF)))) = bohrCharCts lam :=
  Fourier.apBohrEquiv_realExpCharBCF lam

/-- Evaluating $\iota(f)$ along `realToBohr x` recovers $f(x)$. -/
theorem apBohrEquiv_apply_realToBohr (f : almostPeriodicSubalgebra) (x : ℝ) :
    apBohrEquiv f (realToBohr x) = (f : ℝ →ᵇ ℂ) x :=
  Fourier.apBohrEquiv_apply_realToBohr f x

/-- Compatibility of `apToBesicovitch` and `apBohrEquiv` under `besicovitchToL2Bohr`. -/
theorem besicovitchToL2Bohr_apToBesicovitch (f : almostPeriodicSubalgebra) :
    besicovitchToL2Bohr (apToBesicovitch f) = ContinuousMap.toLp 2 bohrMeasure ℂ (apBohrEquiv f) :=
  Fourier.besicovitchToL2Bohr_apToBesicovitch f

/-- Contraction bound $\|f\|_{AP^2} \le \|f\|_\infty$ for $f \in AP(\mathbb{R})$. -/
theorem norm_apToBesicovitch_le (f : almostPeriodicSubalgebra) : ‖apToBesicovitch f‖ ≤ ‖f‖ :=
  Fourier.norm_apToBesicovitch_le f

/-- Multiplicativity $\iota(fg) = (\iota f)(\iota g)$ for $f, g \in AP(\mathbb{R})$. -/
theorem apBohrEquiv_mul (f g : almostPeriodicSubalgebra) :
    apBohrEquiv (f * g) = apBohrEquiv f * apBohrEquiv g := map_mul apBohrEquiv f g

/-- Normalization $\iota(e_0) = 1$ in $C(\mathbb{R}_B, \mathbb{C})$. -/
theorem apBohrEquiv_e0 :
    apBohrEquiv (Fourier.mkAP (realExpCharBCF 0)
      (subset_closure (StarAlgebra.subset_adjoin (R := ℂ) (s := Set.range realExpCharBCF)
        (⟨0, rfl⟩ : realExpCharBCF 0 ∈ Set.range realExpCharBCF)))) = 1 := by
  rw [apBohrEquiv_realExpCharBCF]; exact Fourier.bohrCharCts_zero

/-- Conjugation identity $\overline{\iota(e_\lambda)} = \iota(e_{-\lambda})$. -/
theorem apBohrEquiv_conj_e (lam : ℝ) :
    star (apBohrEquiv (Fourier.mkAP (realExpCharBCF lam)
      (subset_closure (StarAlgebra.subset_adjoin (R := ℂ) (s := Set.range realExpCharBCF)
        (⟨lam, rfl⟩ : realExpCharBCF lam ∈ Set.range realExpCharBCF))))) =
      apBohrEquiv (Fourier.mkAP (realExpCharBCF (-lam))
        (subset_closure (StarAlgebra.subset_adjoin (R := ℂ) (s := Set.range realExpCharBCF)
          (⟨-lam, rfl⟩ : realExpCharBCF (-lam) ∈ Set.range realExpCharBCF)))) := by
  rw [apBohrEquiv_realExpCharBCF, apBohrEquiv_realExpCharBCF]
  exact (Fourier.bohrCharCts_neg lam).symm

/-- Integral representation $\mathbf{m}(f) = \int_{\mathbb{R}_B} (\iota f)\,d\mu$. -/
theorem meanValue_eq_integral (f : BesicovitchSpace) :
    meanValue f = ∫ xi, (besicovitchToL2Bohr f : BohrReal → ℂ) xi ∂bohrMeasure :=
  Fourier.meanValue_eq_integral f

/-- Inner product representation $\mathbf{m}(f) = \langle e_0, f \rangle_{AP^2}$. -/
theorem meanValue_eq_inner_e0 (f : BesicovitchSpace) :
    meanValue f = ⟪trigPolyToBesicovitch (Fourier.TrigPoly.expChar 0), f⟫_ℂ :=
  Fourier.meanValue_eq_inner_e0 f

/-- Equality of Bohr spectra on $AP^2(\mathbb{R})$ and $L^2_\mu(\mathbb{R}_B)$. -/
theorem bohrSpectrum_eq_bohrSpectrumL2 (f : BesicovitchSpace) :
    bohrSpectrum f = bohrSpectrumL2 (besicovitchToL2Bohr f) :=
  Fourier.bohrSpectrum_eq_bohrSpectrumL2 f

/-- The Bohr spectrum of every element of $AP^2(\mathbb{R})$ is at most countable. -/
theorem countable_bohrSpectrum (f : BesicovitchSpace) : (bohrSpectrum f).Countable :=
  Fourier.countable_bohrSpectrum f

/-! ### 3. Section 2 example: $AP^2$-convergent, everywhere pointwise divergent sequence -/

private theorem finsupp_sum_finset_sum {ι α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (s : Finset ι) (f : ι → α →₀ M) (h : α → M → N)
    (h0 : ∀ a, h a 0 = 0) (hadd : ∀ a b₁ b₂, h a (b₁ + b₂) = h a b₁ + h a b₂) :
    (∑ i ∈ s, f i).sum h = ∑ i ∈ s, (f i).sum h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finsupp.sum_zero_index]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.sum_add_index' h0 hadd, ih]

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-- Explicit evaluation of $q_n(x) = \sum_{k=1}^n \frac{1}{k} e^{i \frac{1}{k} x}$. -/
theorem section2ExamplePoly_apply (n : ℕ) (x : ℝ) :
    section2ExamplePoly n x =
      ∑ k ∈ Finset.Icc 1 n, ((1 / (k : ℝ) : ℝ) : ℂ) * realExpChar (1 / (k : ℝ)) x := by
  change (∑ k ∈ Finset.Icc 1 n, Finsupp.single (1 / (k : ℝ)) ((1 / (k : ℝ) : ℝ) : ℂ)).sum
      (fun lam c ↦ c * realExpChar lam x) = _
  rw [finsupp_sum_finset_sum _ _ (fun lam c ↦ c * realExpChar lam x)
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_single_index (zero_mul _)

private theorem besicovitchToL2Bohr_section2ExamplePoly (n : ℕ) :
    besicovitchToL2Bohr (trigPolyToBesicovitch (section2ExamplePoly n)) =
      ∑ k ∈ Finset.Icc 1 n, ((1 / (k : ℝ) : ℝ) : ℂ) • bohrCharLp (1 / (k : ℝ)) := by
  have h1 := besicovitchToL2Bohr_trigPoly (section2ExampleFinsupp n)
  change besicovitchToL2Bohr (trigPolyToBesicovitch (section2ExamplePoly n)) =
    (∑ k ∈ Finset.Icc 1 n, Finsupp.single (1 / (k : ℝ)) ((1 / (k : ℝ) : ℝ) : ℂ)).sum
      (fun lam c ↦ c • bohrCharLp lam) at h1
  rw [h1, finsupp_sum_finset_sum _ _ (fun lam c ↦ c • bohrCharLp lam)
    (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_single_index (zero_smul _ _)

/-- The sequence $q_n(x) = \sum_{k=1}^n \frac{1}{k} e^{i\frac{1}{k} x}$ converges in $AP^2$. -/
theorem tendsto_section2ExamplePoly_besicovitch :
    ∃ f : BesicovitchSpace,
      Tendsto (fun n ↦ trigPolyToBesicovitch (section2ExamplePoly n)) atTop (𝓝 f) := by
  let v : ℕ → Lp ℂ 2 bohrMeasure := fun k ↦ ((1 / (k : ℝ) : ℝ) : ℂ) • bohrCharLp (1 / (k : ℝ))
  let S : ℕ → Lp ℂ 2 bohrMeasure := fun n ↦ ∑ k ∈ Finset.Icc 1 n, v k
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ^ 2
  have hs_summ : Summable (fun k : ℕ ↦ (1 / (k : ℝ)) ^ 2) := by
    simpa only [one_div, inv_pow] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hs_cauchy : CauchySeq s := by
    have hseq : s = fun n ↦ ∑ k ∈ Finset.range (n + 1), (1 / (k : ℝ)) ^ 2 := by
      ext n
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]; simp [s]
    rw [hseq]; exact ((hs_summ.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).cauchySeq
  have horth : ∀ k j : ℕ, k ≠ j → ⟪v k, v j⟫_ℂ = 0 := fun k j hkj ↦ by
    have hne : (1 / (k : ℝ)) ≠ (1 / (j : ℝ)) := fun heq ↦ hkj <|
      Nat.cast_injective (by simpa only [one_div, inv_inv] using congrArg Inv.inv heq)
    rw [inner_smul_left, inner_smul_right, inner_bohrCharLp,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, mul_zero]
  have hdiff_sq : ∀ {n m : ℕ}, n ≤ m → ‖S m - S n‖ ^ 2 = s m - s n := by
    intro n m hnm
    have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right hnm
    let D := Finset.Icc 1 m \ Finset.Icc 1 n
    have hS : S m - S n = ∑ k ∈ D, v k := by
      simp only [S, D]; rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hs : s m - s n = ∑ k ∈ D, (1 / (k : ℝ)) ^ 2 := by
      simp only [s, D]; rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    rw [hS, hs]; apply Complex.ofReal_injective
    have hself : ((‖∑ k ∈ D, v k‖ ^ 2 : ℝ) : ℂ) = ⟪∑ k ∈ D, v k, ∑ k ∈ D, v k⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hself, sum_inner, Complex.ofReal_sum]; simp_rw [inner_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ horth k j hjk.symm) (fun h ↦ absurd hk h),
      inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), orthonormal_bohrCharLp.1 (1 / (k : ℝ)), mul_one]
    norm_cast
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]; intro eps heps
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs_cauchy (eps ^ 2) (sq_pos_of_pos heps)
    refine ⟨N, fun m hm n hn ↦ lt_of_pow_lt_pow_left₀ 2 heps.le ?_⟩
    rcases le_total n m with hnm | hmn
    · rw [dist_eq_norm, hdiff_sq hnm]
      exact lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.dist_eq] using hN m hm n hn)
    · rw [dist_comm, dist_eq_norm, hdiff_sq hmn]
      exact lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.dist_eq] using hN n hn m hm)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  refine ⟨besicovitchToL2Bohr.symm g,
    (besicovitchToL2Bohr.symm.continuous.continuousAt.tendsto.comp hg).congr fun n ↦ ?_⟩
  change besicovitchToL2Bohr.symm (S n) = _
  dsimp only [S, v]
  rw [← besicovitchToL2Bohr_section2ExamplePoly n, LinearIsometryEquiv.symm_apply_apply]

/-- For every $x \in \mathbb{R}$, the pointwise sequence $(q_n(x))_{n \in \mathbb{N}}$ diverges. -/
theorem not_convergent_section2ExamplePoly_pointwise (x : ℝ) :
    ¬ ∃ L : ℂ, Tendsto (fun n ↦ section2ExamplePoly n x) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hre : Tendsto (fun n ↦ (section2ExamplePoly n x).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp hL
  let a : ℕ → ℝ := fun k ↦ (1 / (k : ℝ)) * Real.cos ((1 / (k : ℝ)) * x)
  have hterm_re : ∀ n : ℕ, (section2ExamplePoly n x).re = ∑ k ∈ Finset.Icc 1 n, a k := fun n ↦ by
    rw [section2ExamplePoly_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.re_ofReal_mul]
    change (1 / (k : ℝ)) * (Fourier.realExpChar (1 / (k : ℝ)) x).re = a k
    rw [Fourier.realExpChar_def]
    have harg : Complex.I * ((1 / (k : ℝ) : ℝ) : ℂ) * (x : ℂ) =
        (((1 / (k : ℝ)) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hcos : Tendsto (fun k : ℕ ↦ Real.cos ((1 / (k : ℝ)) * x)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ Real.cos ((1 / (k : ℝ)) * x)) atTop (𝓝 (Real.cos 0)) :=
      Real.continuous_cos.continuousAt.tendsto.comp <| by
        simpa only [zero_mul] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
    rwa [Real.cos_zero] at h0
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp
    (hcos.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let K : ℕ := max K0 1
  let C : ℝ := (∑ k ∈ Finset.Icc 1 (K - 1), a k) -
    (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (K - 1), (1 / (k : ℝ))
  have hrange_eq : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) = ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, hsucc, Finset.sum_insert (by simp), ih, add_comm]; push_cast; rfl
  have hlower : ∀ n : ℕ, K ≤ n →
      C + (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) ≤
        (section2ExamplePoly n x).re := fun n hn ↦ by
    rw [hterm_re, hrange_eq]
    have hK1 : 1 ≤ K := le_max_right K0 1
    have h1 : Finset.Icc 1 n = Finset.Icc 1 (K - 1) ∪ Finset.Icc K n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K n) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [h1, Finset.sum_union hd1, Finset.sum_union hd1]
    have htail : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc K n, (1 / (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc K n, a k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (hK0 k (le_trans (le_max_left K0 1) (Finset.mem_Icc.mp hk).1)) (by positivity)
    dsimp only [C]; linarith
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K, hlower⟩)
      (tendsto_atTop_add_const_left atTop C
        (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by norm_num))))
    L.re hre

/-! ### 4. Cauchy–Schwarz inequality on Bohr coefficients -/

/-- Cauchy–Schwarz inequality for Bohr coefficients in $L^2_\mu(\mathbb{R}_B)$. -/
theorem norm_tsum_bohrCoeff_mul_conj_sq_le (f g : Lp ℂ 2 bohrMeasure) :
    Summable (fun lam : ℝ ↦
      bohrTransformL2.symm f lam * star (bohrTransformL2.symm g lam)) ∧
    ‖∑' lam : ℝ,
      bohrTransformL2.symm f lam * star (bohrTransformL2.symm g lam)‖ ^ 2 ≤
      ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  have hterm : ∀ lam : ℝ, ⟪g, bohrHilbertBasis lam⟫_ℂ * ⟪bohrHilbertBasis lam, f⟫_ℂ =
      bohrTransformL2.symm f lam * star (bohrTransformL2.symm g lam) := fun lam ↦ by
    have hf : ⟪bohrHilbertBasis lam, f⟫_ℂ = bohrTransformL2.symm f lam := by
      rw [← HilbertBasis.repr_apply_apply, bohrHilbertBasis_repr_apply, bohrTransformL2_symm_apply]
    have hg : ⟪g, bohrHilbertBasis lam⟫_ℂ = star (bohrTransformL2.symm g lam) := by
      rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, bohrHilbertBasis_repr_apply,
        bohrTransformL2_symm_apply, RCLike.star_def]
    rw [hf, hg, mul_comm]
  refine ⟨by simpa only [hterm] using bohrHilbertBasis.summable_inner_mul_inner g f, ?_⟩
  have hsum : ∑' lam : ℝ, bohrTransformL2.symm f lam * star (bohrTransformL2.symm g lam) =
      ⟪g, f⟫_ℂ := by simpa only [hterm] using bohrHilbertBasis.tsum_inner_mul_inner g f
  rw [hsum]
  calc ‖⟪g, f⟫_ℂ‖ ^ 2 ≤ (‖g‖ * ‖f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm g f) 2
    _ = ‖f‖ ^ 2 * ‖g‖ ^ 2 := by ring

/-! ### 5. Section 2 Approximation Proposition -/

/-- Every almost periodic function $f \in AP(\mathbb{R})$ is the uniform limit on $\mathbb{R}$
of a sequence of trigonometric polynomials $(p_n)_{n \in \mathbb{N}}$ with
$\Sigma(p_n) \subseteq \Sigma(f)$. -/
theorem exists_trigPoly_tendsto_of_mem_AP (f : almostPeriodicSubalgebra) :
    ∃ p : ℕ → TrigPoly,
      (∀ n : ℕ, bohrSpectrum (trigPolyToBesicovitch (p n)) ⊆
        bohrSpectrum (apToBesicovitch f)) ∧
      TendstoUniformly (fun n (x : ℝ) ↦ p n x) (f : ℝ → ℂ) atTop :=
  Fourier.exists_trigPoly_tendsto_of_mem_AP f

/-- Every bounded continuous function $f \in AP(\mathbb{R})$ (in unbundled membership form) is the
uniform limit on $\mathbb{R}$ of a sequence of trigonometric polynomials $(p_n)_{n \in \mathbb{N}}$
with $\Sigma(p_n) \subseteq \Sigma(f)$. -/
theorem exists_trigPoly_tendsto_of_mem_almostPeriodicSubalgebra {f : ℝ →ᵇ ℂ}
    (hf : f ∈ almostPeriodicSubalgebra) :
    ∃ p : ℕ → TrigPoly,
      (∀ n : ℕ, bohrSpectrum (trigPolyToBesicovitch (p n)) ⊆
        bohrSpectrum (apToBesicovitch (Fourier.mkAP f hf))) ∧
      TendstoUniformly (fun n (x : ℝ) ↦ p n x) (f : ℝ → ℂ) atTop :=
  Fourier.exists_trigPoly_tendsto_of_mem_almostPeriodicSubalgebra hf

/-! ### 6. Convolution formula for Bohr coefficients (Lemma 2.2) -/

private theorem bohrCharCts_sub_apply (a b : ℝ) (eta : BohrReal) :
    bohrCharCts (a - b) eta = bohrCharCts a eta * star (bohrCharCts b eta) := by
  change Fourier.bohrCharCts (a - b) eta =
    Fourier.bohrCharCts a eta * star (Fourier.bohrCharCts b eta)
  rw [sub_eq_add_neg, Fourier.bohrCharCts_add, Fourier.bohrCharCts_neg]; rfl

/-- Convolution formula for Bohr coefficients: for $f \in L^\infty_\mu(\mathbb{R}_B)$,
$g \in L^2_\mu(\mathbb{R}_B)$, and $\lambda \in \mathbb{R}$, the series
$\sum_{\alpha \in \mathbb{R}} \widehat{f}(\alpha)\,\widehat{g}(\lambda - \alpha)$ is summable
and equals $\widehat{fg}(\lambda)$. -/
theorem bohrCoeff_mul_eq_tsum (f : Lp ℂ ⊤ bohrMeasure) (g : Lp ℂ 2 bohrMeasure) (lam : ℝ) :
    Summable (fun alpha : ℝ ↦
      bohrCoeffL2 (linftyToL2 f) alpha * bohrCoeffL2 g (lam - alpha)) ∧
    bohrCoeffL2 (mulL2Op f g) lam =
      ∑' alpha : ℝ, bohrCoeffL2 (linftyToL2 f) alpha * bohrCoeffL2 g (lam - alpha) := by
  let f2 : Lp ℂ 2 bohrMeasure := linftyToL2 f
  let gConj : Lp ℂ 2 bohrMeasure := (Lp.memLp g).star.toLp (star (g : BohrReal → ℂ))
  let g' : Lp ℂ 2 bohrMeasure := mulL2Op (bohrCharLinfty lam) gConj
  have hrepr_g' : ∀ alpha : ℝ, ⟪g', bohrHilbertBasis alpha⟫_ℂ = bohrCoeffL2 g (lam - alpha) := by
    intro alpha; dsimp only [g']; rw [bohrHilbertBasis_apply, L2.inner_def]
    change ∫ xi, ⟪(mulL2Op (Fourier.bohrCharLinfty lam) gConj : BohrReal → ℂ) xi,
        (Fourier.bohrCharLp alpha : BohrReal → ℂ) xi⟫_ℂ ∂bohrMeasure =
      Fourier.bohrCoeffL2 g (lam - alpha)
    rw [Fourier.bohrCoeffL2_def, Fourier.bohrCharLp_def, Fourier.bohrCharLinfty_def]
    refine integral_congr_ae ?_
    filter_upwards
      [MeasureTheory.Lp.multiplicationOperator_ae
          (ContinuousMap.toLp ⊤ bohrMeasure ℂ (bohrCharCts lam)) gConj,
        MemLp.coeFn_toLp (Lp.memLp g).star,
        ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) bohrMeasure (bohrCharCts lam),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) bohrMeasure (bohrCharCts alpha)]
      with xi hmul hgconj hlam halpha
    rw [RCLike.inner_apply, hmul, smul_eq_mul, hgconj, Pi.star_apply, hlam, halpha,
      bohrCharCts_sub_apply]
    simp only [RCLike.star_def, map_mul, starRingEnd_self_apply]; ring
  have hterm : ∀ alpha : ℝ, ⟪g', bohrHilbertBasis alpha⟫_ℂ * ⟪bohrHilbertBasis alpha, f2⟫_ℂ =
      bohrCoeffL2 f2 alpha * bohrCoeffL2 g (lam - alpha) := fun alpha ↦ by
    rw [hrepr_g', ← HilbertBasis.repr_apply_apply, bohrHilbertBasis_repr_apply, mul_comm]
  have hinner : ⟪g', f2⟫_ℂ = bohrCoeffL2 (mulL2Op f g) lam := by
    dsimp only [g', f2]; rw [L2.inner_def]
    change ∫ xi, ⟪(mulL2Op (Fourier.bohrCharLinfty lam) gConj : BohrReal → ℂ) xi,
        (linftyToL2 f : BohrReal → ℂ) xi⟫_ℂ ∂bohrMeasure =
      Fourier.bohrCoeffL2 (mulL2Op f g) lam
    rw [Fourier.bohrCoeffL2_def, Fourier.bohrCharLinfty_def]
    refine integral_congr_ae ?_
    filter_upwards
      [MeasureTheory.Lp.multiplicationOperator_ae
          (ContinuousMap.toLp ⊤ bohrMeasure ℂ (bohrCharCts lam)) gConj,
        MemLp.coeFn_toLp (Lp.memLp g).star,
        ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) bohrMeasure (bohrCharCts lam),
        linftyToL2_coeFn f, MeasureTheory.Lp.multiplicationOperator_ae f g]
      with xi hmul hgconj hlam hf2 hfg
    rw [RCLike.inner_apply, hmul, smul_eq_mul, hgconj, Pi.star_apply, hlam, hf2, hfg, smul_eq_mul]
    simp only [RCLike.star_def, map_mul, starRingEnd_self_apply]; ring
  exact ⟨by simpa only [hterm] using bohrHilbertBasis.summable_inner_mul_inner g' f2,
    by simpa only [hterm, hinner] using (bohrHilbertBasis.tsum_inner_mul_inner g' f2).symm⟩

/-- Convolution formula for Bohr coefficients expressed directly via the inverse Bohr transform
$\mathcal{F}^{-1} \iota^{-1}$: for $f \in L^\infty_\mu(\mathbb{R}_B)$,
$g \in L^2_\mu(\mathbb{R}_B)$, and $\lambda \in \mathbb{R}$,
$(\mathcal{F}^{-1}\iota^{-1}(fg))(\lambda) =
\sum_{\alpha \in \mathbb{R}} (\mathcal{F}^{-1}\iota^{-1} f)(\alpha)\,
(\mathcal{F}^{-1}\iota^{-1} g)(\lambda - \alpha)$. -/
theorem bohrTransform_symm_mul_eq_tsum (f : Lp ℂ ⊤ bohrMeasure) (g : Lp ℂ 2 bohrMeasure)
    (lam : ℝ) :
    Summable (fun alpha : ℝ ↦
      bohrTransform.symm (besicovitchToL2Bohr.symm (linftyToL2 f)) alpha *
        bohrTransform.symm (besicovitchToL2Bohr.symm g) (lam - alpha)) ∧
    bohrTransform.symm (besicovitchToL2Bohr.symm (mulL2Op f g)) lam =
      ∑' alpha : ℝ,
        bohrTransform.symm (besicovitchToL2Bohr.symm (linftyToL2 f)) alpha *
          bohrTransform.symm (besicovitchToL2Bohr.symm g) (lam - alpha) := by
  simp only [bohrTransform_symm_besicovitchToL2Bohr_symm, bohrTransformL2_symm_apply]
  exact bohrCoeff_mul_eq_tsum f g lam

/-! ### 7. Counterexample and sharp $L^2$ repair for the Lemma 2.2 proof step -/

private theorem notMem_of_isOpen_ae_notMem {U : Set BohrReal} (hU : IsOpen U)
    (hae : ∀ᵐ xi ∂bohrMeasure, xi ∉ U) {xi : BohrReal} : xi ∉ U := fun hmem ↦
  (hU.measure_pos bohrMeasure ⟨xi, hmem⟩).ne'
    (by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hae)

private theorem norm_toLp_top_continuousMap (g : C(BohrReal, ℂ)) :
    ‖ContinuousMap.toLp ⊤ bohrMeasure ℂ g‖ = ‖g‖ := by
  let fg : Lp ℂ ⊤ bohrMeasure := ContinuousMap.toLp ⊤ bohrMeasure ℂ g
  apply le_antisymm
  · have hle := Lp.norm_le_of_ae_bound (p := ⊤) (μ := bohrMeasure) (f := fg) (norm_nonneg g) <| by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) bohrMeasure g] with xi hxi
      rw [hxi]; exact ContinuousMap.norm_coe_le_norm g xi
    simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] using hle
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro xi
    have hfin : eLpNorm (fg : BohrReal → ℂ) ⊤ bohrMeasure ≠ ⊤ := (Lp.eLpNorm_lt_top fg).ne
    have htop : eLpNorm (fg : BohrReal → ℂ) ⊤ bohrMeasure =
        eLpNormEssSup (fg : BohrReal → ℂ) bohrMeasure :=
      eLpNorm_exponent_top (Lp.aestronglyMeasurable fg)
    have hae : ∀ᵐ eta ∂bohrMeasure, eta ∉ {eta : BohrReal | ‖fg‖ < ‖g eta‖} := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) bohrMeasure g,
        ae_le_eLpNormEssSup (f := (fg : BohrReal → ℂ)) (μ := bohrMeasure)] with eta heta hbd
      refine not_lt.mpr ?_; rw [← heta, ← toReal_eNorm]
      change (‖(fg : BohrReal → ℂ) eta‖ₑ).toReal ≤ ‖fg‖
      rw [Lp.norm_def, htop]; exact ENNReal.toReal_mono (htop ▸ hfin) hbd
    exact not_lt.mp (notMem_of_isOpen_ae_notMem
      (isOpen_lt continuous_const (continuous_norm.comp g.continuous)) hae)

private theorem isPreconnected_univ_bohrReal : IsPreconnected (Set.univ : Set BohrReal) := by
  have hrange : IsPreconnected (Set.range realToBohr) := by
    simpa only [Set.image_univ] using
      isPreconnected_univ.image realToBohr Fourier.continuous_realToBohr.continuousOn
  simpa only [Fourier.denseRange_realToBohr.closure_eq] using hrange.closure

/-- Not every $f \in L^\infty_\mu(\mathbb{R}_B)$ is the $L^\infty_\mu(\mathbb{R}_B)$-limit of a
sequence of trigonometric polynomials in $\iota\mathcal{T}$ (disproved using the indicator of
$\{\xi \in \mathbb{R}_B : \mathrm{Re}\,\chi_1(\xi) > 0\}$ and connectedness of $\mathbb{R}_B$). -/
theorem not_forall_Linfty_tendsto_trigPoly_Linfty :
    ¬ ∀ f : Lp ℂ ⊤ bohrMeasure,
      ∃ p : ℕ → ℝ →₀ ℂ,
        Tendsto
          (fun n ↦ ContinuousMap.toLp ⊤ bohrMeasure ℂ
            (∑ lam ∈ (p n).support, (p n) lam • bohrCharCts lam))
          atTop (𝓝 f) := by
  intro hall
  let sigma : Set BohrReal := {xi : BohrReal | 0 < ((bohrChar 1 xi : Circle) : ℂ).re}
  let sigmaNeg : Set BohrReal := {xi : BohrReal | ((bohrChar 1 xi : Circle) : ℂ).re < 0}
  have hre_cts : Continuous (fun xi : BohrReal ↦ ((bohrChar 1 xi : Circle) : ℂ).re) :=
    Complex.continuous_re.comp (bohrCharCts 1).continuous
  have hsigma_open : IsOpen sigma := isOpen_lt continuous_const hre_cts
  have hsigmaNeg_open : IsOpen sigmaNeg := isOpen_lt hre_cts continuous_const
  obtain ⟨p, hp⟩ := hall (indicatorLinfty bohrMeasure hsigma_open.measurableSet)
  let q : ℕ → C(BohrReal, ℂ) := fun n ↦ ∑ lam ∈ (p n).support, (p n) lam • bohrCharCts lam
  have hisom : Isometry (ContinuousMap.toLp ⊤ bohrMeasure ℂ :
      C(BohrReal, ℂ) → Lp ℂ ⊤ bohrMeasure) :=
    AddMonoidHomClass.isometry_of_norm _ norm_toLp_top_continuousMap
  have hq_cauchy : CauchySeq q := by
    rw [Metric.cauchySeq_iff]; intro eps heps
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hp.cauchySeq eps heps
    exact ⟨N, fun m hm n hn ↦ by simpa only [hisom.dist_eq] using hN m hm n hn⟩
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hq_cauchy
  have htoLp_eq : ContinuousMap.toLp ⊤ bohrMeasure ℂ h =
      indicatorLinfty bohrMeasure hsigma_open.measurableSet :=
    tendsto_nhds_unique (hisom.continuous.continuousAt.tendsto.comp hh) hp
  have hae : (h : BohrReal → ℂ) =ᵐ[bohrMeasure] sigma.indicator (fun _ ↦ (1 : ℂ)) := by
    have h1 := ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) bohrMeasure h
    rw [htoLp_eq] at h1
    exact h1.symm.trans MeasureTheory.indicatorConstLp_coeFn
  have hne_open : ∀ c : ℂ, IsOpen (h ⁻¹' ({c}ᶜ)) :=
    fun c ↦ isClosed_singleton.isOpen_compl.preimage h.continuous
  have h_on_sigma : ∀ xi ∈ sigma, h xi = 1 := fun xi hxi ↦ by
    by_contra hne
    exact notMem_of_isOpen_ae_notMem (hsigma_open.inter (hne_open 1))
      (by filter_upwards [hae] with eta heta; rintro ⟨hm, hn⟩
          exact hn (by simp [heta, Set.indicator_of_mem hm])) ⟨hxi, hne⟩
  have h_on_sigmaNeg : ∀ xi ∈ sigmaNeg, h xi = 0 := fun xi hxi ↦ by
    by_contra hne
    exact notMem_of_isOpen_ae_notMem (hsigmaNeg_open.inter (hne_open 0))
      (by filter_upwards [hae] with eta heta; rintro ⟨hm, hn⟩
          have hnot : eta ∉ sigma :=
            not_lt.mpr (le_of_lt (show ((bohrChar 1 eta : Circle) : ℂ).re < 0 from hm))
          exact hn (by simp [heta, Set.indicator_of_notMem hnot])) ⟨hxi, hne⟩
  have h_vals : ∀ xi : BohrReal, h xi = 0 ∨ h xi = 1 := fun xi ↦ by
    by_contra hboth; push Not at hboth
    exact notMem_of_isOpen_ae_notMem ((hne_open 0).inter (hne_open 1))
      (by filter_upwards [hae] with eta heta; rintro ⟨h0, h1⟩
          by_cases hm : eta ∈ sigma
          · exact h1 (by simp [heta, Set.indicator_of_mem hm])
          · exact h0 (by simp [heta, Set.indicator_of_notMem hm])) hboth
  have h0_mem : realToBohr 0 ∈ sigma := by
    change 0 < ((bohrChar 1 (realToBohr 0) : Circle) : ℂ).re
    rw [Fourier.bohrChar_realToBohr, Fourier.realExpChar_def]; simp
  have hpi_mem : realToBohr Real.pi ∈ sigmaNeg := by
    change ((bohrChar 1 (realToBohr Real.pi) : Circle) : ℂ).re < 0
    rw [Fourier.bohrChar_realToBohr, Fourier.realExpChar_def]
    have harg : Complex.I * ((1 : ℝ) : ℂ) * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]; norm_num
  have hconn := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).mp
    isPreconnected_univ_bohrReal {xi | h xi = 0} {xi | h xi = 1}
    (isClosed_eq h.continuous continuous_const) (isClosed_eq h.continuous continuous_const)
    (fun xi _ ↦ h_vals xi)
    (Set.disjoint_left.mpr fun _ h0 h1 ↦ zero_ne_one (h0.symm.trans h1))
  rcases hconn with hsubA | hsubB
  · exact zero_ne_one ((hsubA (Set.mem_univ _)).symm.trans (h_on_sigma _ h0_mem))
  · exact zero_ne_one ((h_on_sigmaNeg _ hpi_mem).symm.trans (hsubB (Set.mem_univ _)))

/-- Sharp $L^2_\mu(\mathbb{R}_B)$ approximation for bounded measurable functions:
every $f \in L^\infty_\mu(\mathbb{R}_B)$ is approximated in $L^2_\mu(\mathbb{R}_B)$ by a sequence
of trigonometric polynomials $(p_n)_{n \in \mathbb{N}}$ with $\Sigma(p_n) \subseteq \Sigma(f)$. -/
theorem exists_trigPoly_tendsto_L2_of_mem_Linfty (f : Lp ℂ ⊤ bohrMeasure) :
    ∃ p : ℕ → TrigPoly,
      (∀ n : ℕ, bohrSpectrum (trigPolyToBesicovitch (p n)) ⊆
        bohrSpectrumL2 (linftyToL2 f)) ∧
      Tendsto (fun n ↦ besicovitchToL2Bohr (trigPolyToBesicovitch (p n)))
        atTop (𝓝 (linftyToL2 f)) := by
  let f2 : Lp ℂ 2 bohrMeasure := linftyToL2 f
  have hhasSum : HasSum (fun lam : ℝ ↦ bohrCoeffL2 f2 lam • bohrCharLp lam) f2 := by
    simpa only [bohrHilbertBasis_repr_apply, bohrHilbertBasis_apply] using
      bohrHilbertBasis.hasSum_repr f2
  have happrox : ∀ n : ℕ, ∃ F : Finset ℝ,
      dist (∑ lam ∈ F, bohrCoeffL2 f2 lam • bohrCharLp lam) f2 < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨F, hF⟩ :=
      (Metric.tendsto_atTop.mp hhasSum) _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    exact ⟨F, hF F le_rfl⟩
  choose F hF using happrox
  let a : ℕ → ℝ →₀ ℂ := fun n ↦ ∑ lam ∈ F n, Finsupp.single lam (bohrCoeffL2 f2 lam)
  have ha_apply : ∀ (n : ℕ) (mu : ℝ), a n mu = if mu ∈ F n then bohrCoeffL2 f2 mu else 0 := by
    intro n mu; simp only [a, finsupp_finset_sum_apply, Finsupp.single_apply]
    split_ifs with hmem
    · rw [Finset.sum_eq_single mu (fun lam _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun h ↦ absurd hmem h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · exact Finset.sum_eq_zero fun lam hlam ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hlam) hmem
  refine ⟨fun n ↦ Fourier.TrigPoly.ofFinsupp (a n), ?_, ?_⟩
  · intro n mu hmu; dsimp only at hmu
    change mu ∈ Fourier.BesicovitchSpace.bohrSpectrum
      (Fourier.trigPolyToBesicovitch (Fourier.TrigPoly.ofFinsupp (a n))) at hmu
    rw [Fourier.bohrSpectrum_trigPoly_ofFinsupp, Finset.mem_coe, Finsupp.mem_support_iff,
      ha_apply] at hmu
    change mu ∈ Fourier.bohrSpectrumL2 f2; rw [Fourier.bohrSpectrumL2_def, Set.mem_ofPred_eq]
    by_cases hmem : mu ∈ F n
    · rwa [ite_eq_left_iff.mpr fun h ↦ absurd hmem h] at hmu
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem] at hmu; exact absurd rfl hmu
  · have heval : ∀ n : ℕ,
        besicovitchToL2Bohr (trigPolyToBesicovitch (Fourier.TrigPoly.ofFinsupp (a n))) =
          ∑ lam ∈ F n, bohrCoeffL2 f2 lam • bohrCharLp lam := fun n ↦ by
      rw [besicovitchToL2Bohr_trigPoly]; change (a n).sum (fun lam c ↦ c • bohrCharLp lam) = _
      dsimp only [a]
      rw [finsupp_sum_finset_sum _ _ (fun lam c ↦ c • bohrCharLp lam)
        (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_single_index (zero_smul _ _)
    simp_rw [heval]; rw [Metric.tendsto_atTop]; intro eps heps
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / eps)
    refine ⟨N, fun n hn ↦ lt_trans (hF n) ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm, ← div_lt_iff₀ heps]
    exact lt_of_lt_of_le hN (by have := Nat.cast_le (α := ℝ).mpr hn; linarith)

end Papers.arxiv_2105_05215
