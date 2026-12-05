module

public import Papers.arxiv_2105_05215.Defs

/-!
# Doubly Invariant Subspaces of the Besicovitch Space

Formalization of Wiener's theorem for doubly invariant subspaces of $L^2_\mu(\mathbb{T})$ and
Theorem 3.1 of Amol Sasane, *Doubly invariant subspaces of the Besicovitch space*
(`arXiv:2105.05215`), characterizing closed subspaces of $L^2_\mu(\mathbb{R}_B)$ and
$AP^2(\mathbb{R})$ invariant under multiplication by all characters $e_\lambda$
($\lambda \in \mathbb{R}$), together with a proper nontrivial doubly invariant subspace witness on
$\mathbb{R}_B$. All proofs use only the standard Lean axioms.

## Source correspondence

From `main.tex` (`arXiv:2105.05215`):
* Section 1 (`main.tex:220-234`): `isDoublyInvariant_iff_image_eq_of_unitary`,
  `adjoint_shiftCircleOp`, `isDoublyInvariant_shiftCircleOp_iff`, `wiener_doublyInvariant_circle`,
  `wiener_doublyInvariant_circle_doublyInvariant`.
* Section 3 (`main.tex:510-607`, ``):
  `adjoint_mulL2Op_bohrChar`, `isDoublyInvariant_mulL2Op_bohrChar_iff`,
  `doublyInvariant_L2Bohr_iff`, `doublyInvariant_L2Bohr_adjoint_iff`,
  `besicovitchToL2Bohr_mulRealExpChar`, `doublyInvariant_besicovitch_iff`,
  `exists_proper_nontrivial_doublyInvariant_L2Bohr`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_05215

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

/-! ### 1. Double invariance and Wiener's theorem on the unit circle -/

/-- For a unitary operator $T$ ($T^* T = I = T T^*$), $E$ is doubly invariant iff $T(E) = E$. -/
theorem isDoublyInvariant_iff_image_eq_of_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hadj_comp : ContinuousLinearMap.adjoint T ∘L T = ContinuousLinearMap.id ℂ H)
    (hcomp_adj : T ∘L ContinuousLinearMap.adjoint T = ContinuousLinearMap.id ℂ H)
    (E : Submodule ℂ H) :
    IsDoublyInvariant T E ↔ Set.image T (E : Set H) = (E : Set H) :=
  ContinuousLinearMap.isDoublyInvariant_iff_image_eq_of_unitary T hadj_comp hcomp_adj E

/-- The Hilbert-space adjoint of $M_z$ on $L^2_\mu(\mathbb{T})$ is $M_{\overline{z}}$. -/
theorem adjoint_shiftCircleOp {mC : MeasurableSpace Circle} [@BorelSpace Circle _ mC]
    (mu : Measure Circle) [IsFiniteMeasure mu] :
    ContinuousLinearMap.adjoint (shiftCircleOp mu) =
      mulL2Op (ContinuousMap.toLp ⊤ mu ℂ
        (star ⟨fun z : Circle ↦ (z : ℂ), continuous_subtype_val⟩)) :=
  MeasureTheory.adjoint_shiftCircleOp mu

/-- A subspace $E \subset L^2_\mu(\mathbb{T})$ is doubly invariant under $M_z$ iff $M_z E = E$. -/
theorem isDoublyInvariant_shiftCircleOp_iff {mC : MeasurableSpace Circle}
    [@BorelSpace Circle _ mC] (mu : Measure Circle) [IsFiniteMeasure mu]
    (E : Submodule ℂ (Lp ℂ 2 mu)) :
    IsDoublyInvariant (shiftCircleOp mu) E ↔
      Set.image (shiftCircleOp mu) (E : Set (Lp ℂ 2 mu)) = (E : Set (Lp ℂ 2 mu)) :=
  MeasureTheory.isDoublyInvariant_shiftCircleOp_iff mu E

/-- Wiener's theorem on the unit circle: a closed subspace $E \subset L^2_\mu(\mathbb{T})$
satisfies $M_z E = E$ iff $E = M_{\mathbf{1}_\sigma} L^2_\mu(\mathbb{T})$ for a $\mu$-a.e. unique
measurable set $\sigma \subset \mathbb{T}$. -/
theorem wiener_doublyInvariant_circle {mC : MeasurableSpace Circle} [@BorelSpace Circle _ mC]
    (mu : Measure Circle) [IsFiniteMeasure mu]
    (E : Submodule ℂ (Lp ℂ 2 mu)) (hE : IsClosed (E : Set (Lp ℂ 2 mu))) :
    (Set.image (shiftCircleOp mu) (E : Set (Lp ℂ 2 mu)) = (E : Set (Lp ℂ 2 mu))) ↔
    (∃ (sigma : Set Circle) (hsigma : MeasurableSet sigma),
      (E : Set (Lp ℂ 2 mu)) = Set.range (mulL2Op (indicatorLinfty mu hsigma)) ∧
      (E : Set (Lp ℂ 2 mu)) =
        {f : Lp ℂ 2 mu | ∀ᵐ z ∂mu, z ∈ sigmaᶜ → f z = 0}) ∧
    (∀ sigma1 sigma2 : Set Circle,
      ∀ (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
      (E : Set (Lp ℂ 2 mu)) = Set.range (mulL2Op (indicatorLinfty mu h1)) →
      (E : Set (Lp ℂ 2 mu)) = Set.range (mulL2Op (indicatorLinfty mu h2)) →
      sigma1 =ᵐ[mu] sigma2) :=
  MeasureTheory.wiener_doublyInvariant_circle mu E hE

/-- Wiener's theorem on the unit circle in adjoint double-invariance form. -/
theorem wiener_doublyInvariant_circle_doublyInvariant {mC : MeasurableSpace Circle}
    [@BorelSpace Circle _ mC] (mu : Measure Circle) [IsFiniteMeasure mu]
    (E : Submodule ℂ (Lp ℂ 2 mu)) (hE : IsClosed (E : Set (Lp ℂ 2 mu))) :
    IsDoublyInvariant (shiftCircleOp mu) E ↔
      (∃ (sigma : Set Circle) (hsigma : MeasurableSet sigma),
        (E : Set (Lp ℂ 2 mu)) = Set.range (mulL2Op (indicatorLinfty mu hsigma)) ∧
        (E : Set (Lp ℂ 2 mu)) =
          {f : Lp ℂ 2 mu | ∀ᵐ z ∂mu, z ∈ sigmaᶜ → f z = 0}) ∧
      (∀ sigma1 sigma2 : Set Circle,
        ∀ (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
        (E : Set (Lp ℂ 2 mu)) = Set.range (mulL2Op (indicatorLinfty mu h1)) →
        (E : Set (Lp ℂ 2 mu)) = Set.range (mulL2Op (indicatorLinfty mu h2)) →
        sigma1 =ᵐ[mu] sigma2) :=
  MeasureTheory.wiener_doublyInvariant_circle_doublyInvariant mu E hE

/-! ### 2. Private multiplication helpers on $L^2_\mu(\mathbb{R}_B)$ -/

private theorem mulL2Op_bohr_add (a b : Lp ℂ ⊤ bohrMeasure) (g : Lp ℂ 2 bohrMeasure) :
    mulL2Op (a + b) g = mulL2Op a g + mulL2Op b g := by
  exact DFunLike.congr_fun (Lp.multiplicationOperator_add (E := ℂ) a b) g

private theorem mulL2Op_bohr_smul (c : ℂ) (a : Lp ℂ ⊤ bohrMeasure) (g : Lp ℂ 2 bohrMeasure) :
    mulL2Op (c • a) g = c • mulL2Op a g := by
  exact DFunLike.congr_fun (Lp.multiplicationOperator_smul (E := ℂ) c a) g

private theorem mulL2Op_bohr_comm (a b : Lp ℂ ⊤ bohrMeasure) (g : Lp ℂ 2 bohrMeasure) :
    mulL2Op a (mulL2Op b g) = mulL2Op b (mulL2Op a g) :=
  DFunLike.congr_fun (Lp.commute_multiplicationOperator (E := ℂ) a b).eq g

private theorem bohrCharLinfty_coeFn (lam : ℝ) :
    (bohrCharLinfty lam : BohrReal → ℂ) =ᵐ[bohrMeasure] fun xi ↦ bohrCharCts lam xi :=
  ContinuousMap.coeFn_toLp (p := ⊤) (μ := bohrMeasure) (𝕜 := ℂ) (bohrCharCts lam)

private theorem bohrCharLp_coeFn (lam : ℝ) :
    (bohrCharLp lam : BohrReal → ℂ) =ᵐ[bohrMeasure] fun xi ↦ bohrCharCts lam xi :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := bohrMeasure) (𝕜 := ℂ) (bohrCharCts lam)

private theorem mulL2Op_bohrChar_mul (lam1 lam2 : ℝ) (g : Lp ℂ 2 bohrMeasure) :
    mulL2Op (bohrCharLinfty lam1) (mulL2Op (bohrCharLinfty lam2) g) =
      mulL2Op (bohrCharLinfty (lam1 + lam2)) g := by
  ext
  filter_upwards [Lp.multiplicationOperator_ae (bohrCharLinfty lam1)
      (mulL2Op (bohrCharLinfty lam2) g),
    Lp.multiplicationOperator_ae (bohrCharLinfty lam2) g,
    Lp.multiplicationOperator_ae (bohrCharLinfty (lam1 + lam2)) g,
    bohrCharLinfty_coeFn lam1, bohrCharLinfty_coeFn lam2, bohrCharLinfty_coeFn (lam1 + lam2)]
    with xi h1 h2 h3 hl1 hl2 hl12
  rw [h1, h2, h3, hl1, hl2, hl12,
    show bohrCharCts (lam1 + lam2) = bohrCharCts lam1 * bohrCharCts lam2 from
      Fourier.bohrCharCts_add lam1 lam2, ContinuousMap.mul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_assoc]

private theorem mulL2Op_bohrChar_zero (g : Lp ℂ 2 bohrMeasure) :
    mulL2Op (bohrCharLinfty 0) g = g := by
  ext
  filter_upwards [Lp.multiplicationOperator_ae (bohrCharLinfty 0) g,
    bohrCharLinfty_coeFn 0] with xi h1 h0
  rw [h1, h0, show bohrCharCts 0 = 1 from Fourier.bohrCharCts_zero,
    ContinuousMap.one_apply, one_smul]

/-! ### 3. Doubly invariant subspaces of $L^2_\mu(\mathbb{R}_B)$ and $AP^2(\mathbb{R})$ -/

/-- The Hilbert-space adjoint of $M_{\iota(e_\lambda)}$ on $L^2_\mu(\mathbb{R}_B)$ is
$M_{\iota(e_{-\lambda})}$. -/
theorem adjoint_mulL2Op_bohrChar (lam : ℝ) :
    ContinuousLinearMap.adjoint (mulL2Op (bohrCharLinfty lam)) =
      mulL2Op (bohrCharLinfty (-lam)) := by
  refine (Lp.adjoint_multiplicationOperator (E := ℂ) (bohrCharLinfty lam)).trans ?_
  congr 1
  ext
  filter_upwards [Lp.coeFn_star (bohrCharLinfty lam), bohrCharLinfty_coeFn lam,
    bohrCharLinfty_coeFn (-lam)] with xi h1 h2 h3
  rw [h1, Pi.star_apply, h2, h3, show bohrCharCts (-lam) = star (bohrCharCts lam) from
    Fourier.bohrCharCts_neg lam, ContinuousMap.star_apply]

/-- A subspace $E \subset L^2_\mu(\mathbb{R}_B)$ is doubly invariant under $M_{\iota(e_\lambda)}$
if and only if $M_{\iota(e_\lambda)} E = E$. -/
theorem isDoublyInvariant_mulL2Op_bohrChar_iff (lam : ℝ)
    (E : Submodule ℂ (Lp ℂ 2 bohrMeasure)) :
    IsDoublyInvariant (mulL2Op (bohrCharLinfty lam)) E ↔
      Set.image (mulL2Op (bohrCharLinfty lam)) (E : Set (Lp ℂ 2 bohrMeasure)) =
        (E : Set (Lp ℂ 2 bohrMeasure)) := by
  refine isDoublyInvariant_iff_image_eq_of_unitary (mulL2Op (bohrCharLinfty lam)) ?_ ?_ E
  · refine ContinuousLinearMap.ext fun g ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, adjoint_mulL2Op_bohrChar,
      mulL2Op_bohrChar_mul, neg_add_cancel, mulL2Op_bohrChar_zero]
  · refine ContinuousLinearMap.ext fun g ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, adjoint_mulL2Op_bohrChar,
      mulL2Op_bohrChar_mul, add_neg_cancel, mulL2Op_bohrChar_zero]

/-- Characterization of doubly invariant subspaces of $L^2_\mu(\mathbb{R}_B)$: a closed subspace
$E \subset L^2_\mu(\mathbb{R}_B)$ satisfies $M_{\iota(e_\lambda)} E = E$ for all
$\lambda \in \mathbb{R}$ iff $E = M_{\mathbf{1}_\sigma} L^2_\mu(\mathbb{R}_B)$ for a $\mu$-a.e.
unique measurable set $\sigma \subset \mathbb{R}_B$. -/
theorem doublyInvariant_L2Bohr_iff (E : Submodule ℂ (Lp ℂ 2 bohrMeasure))
    (hE : IsClosed (E : Set (Lp ℂ 2 bohrMeasure))) :
    (∀ lam : ℝ, Set.image (mulL2Op (bohrCharLinfty lam)) (E : Set (Lp ℂ 2 bohrMeasure)) =
      (E : Set (Lp ℂ 2 bohrMeasure))) ↔
    (∃ (sigma : Set BohrReal) (hsigma : MeasurableSet sigma),
      (E : Set (Lp ℂ 2 bohrMeasure)) =
        Set.range (mulL2Op (indicatorLinfty bohrMeasure hsigma)) ∧
      (E : Set (Lp ℂ 2 bohrMeasure)) =
        {f : Lp ℂ 2 bohrMeasure | ∀ᵐ xi ∂bohrMeasure, xi ∈ sigmaᶜ → f xi = 0}) ∧
    (∀ sigma1 sigma2 : Set BohrReal,
      ∀ (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
      (E : Set (Lp ℂ 2 bohrMeasure)) = Set.range (mulL2Op (indicatorLinfty bohrMeasure h1)) →
      (E : Set (Lp ℂ 2 bohrMeasure)) = Set.range (mulL2Op (indicatorLinfty bohrMeasure h2)) →
      sigma1 =ᵐ[bohrMeasure] sigma2) := by
  constructor
  · intro hinv
    have hinv_span : ∀ p ∈ bohrCharStarSubalgebra,
        ∀ g ∈ E, mulL2Op (ContinuousMap.toLp ⊤ bohrMeasure ℂ p) g ∈ E := by
      intro p hp
      have hspan : p ∈ Submodule.span ℂ (Set.range bohrCharCts) :=
        Fourier.mem_span_bohrCharCts_of_mem_bohrCharStarSubalgebra hp
      clear hp
      induction hspan using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨lam, rfl⟩ := hx
        intro g hg
        have hmem : mulL2Op (bohrCharLinfty lam) g ∈
            Set.image (mulL2Op (bohrCharLinfty lam)) (E : Set (Lp ℂ 2 bohrMeasure)) :=
          ⟨g, hg, rfl⟩
        rw [hinv lam] at hmem
        exact hmem
      | zero =>
        intro g _
        rw [map_zero,
          show mulL2Op (0 : Lp ℂ ⊤ bohrMeasure) g = 0 from
            DFunLike.congr_fun (Lp.multiplicationOperator_zero (E := ℂ) (μ := bohrMeasure)) g]
        exact E.zero_mem
      | add x y _ _ ihx ihy =>
        intro g hg; rw [map_add, mulL2Op_bohr_add]; exact E.add_mem (ihx g hg) (ihy g hg)
      | smul c x _ ihx =>
        intro g hg; rw [map_smul, mulL2Op_bohr_smul]; exact E.smul_mem c (ihx g hg)
    exact MeasureTheory.doublyInvariant_of_starSubalgebra_dense bohrMeasure E hE
      Fourier.bohrCharStarSubalgebra_topologicalClosure_eq_top hinv_span
  · rintro ⟨⟨sigma, hsigma, hrange, -⟩, -⟩ lam
    ext f
    simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨g, hg, rfl⟩
      rw [← SetLike.mem_coe, hrange] at hg ⊢
      obtain ⟨phi, rfl⟩ := hg
      exact ⟨mulL2Op (bohrCharLinfty lam) phi,
        (mulL2Op_bohr_comm (bohrCharLinfty lam) (indicatorLinfty bohrMeasure hsigma) phi).symm⟩
    · rw [← SetLike.mem_coe, hrange] at hf
      obtain ⟨phi, rfl⟩ := hf
      let psi : Lp ℂ 2 bohrMeasure := mulL2Op (bohrCharLinfty (-lam)) phi
      refine ⟨mulL2Op (indicatorLinfty bohrMeasure hsigma) psi,
        by rw [← SetLike.mem_coe, hrange]; exact ⟨psi, rfl⟩, ?_⟩
      rw [mulL2Op_bohr_comm (bohrCharLinfty lam) (indicatorLinfty bohrMeasure hsigma) psi,
        mulL2Op_bohrChar_mul, add_neg_cancel, mulL2Op_bohrChar_zero]

/-- Adjoint double-invariance characterization of closed subspaces of $L^2_\mu(\mathbb{R}_B)$. -/
theorem doublyInvariant_L2Bohr_adjoint_iff (E : Submodule ℂ (Lp ℂ 2 bohrMeasure))
    (hE : IsClosed (E : Set (Lp ℂ 2 bohrMeasure))) :
    (∀ lam : ℝ, IsDoublyInvariant (mulL2Op (bohrCharLinfty lam)) E) ↔
    (∃ (sigma : Set BohrReal) (hsigma : MeasurableSet sigma),
      (E : Set (Lp ℂ 2 bohrMeasure)) =
        Set.range (mulL2Op (indicatorLinfty bohrMeasure hsigma)) ∧
      (E : Set (Lp ℂ 2 bohrMeasure)) =
        {f : Lp ℂ 2 bohrMeasure | ∀ᵐ xi ∂bohrMeasure, xi ∈ sigmaᶜ → f xi = 0}) ∧
    (∀ sigma1 sigma2 : Set BohrReal,
      ∀ (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
      (E : Set (Lp ℂ 2 bohrMeasure)) = Set.range (mulL2Op (indicatorLinfty bohrMeasure h1)) →
      (E : Set (Lp ℂ 2 bohrMeasure)) = Set.range (mulL2Op (indicatorLinfty bohrMeasure h2)) →
      sigma1 =ᵐ[bohrMeasure] sigma2) :=
  (forall_congr' fun lam ↦ isDoublyInvariant_mulL2Op_bohrChar_iff lam E).trans
    (doublyInvariant_L2Bohr_iff E hE)

/-- The unitary isomorphism $\iota : AP^2(\mathbb{R}) \simeqₗᵢ[ℂ] L^2_\mu(\mathbb{R}_B)$
intertwines $M_{e_\lambda}$ on $AP^2(\mathbb{R})$ with $M_{\iota(e_\lambda)}$ on
$L^2_\mu(\mathbb{R}_B)$. -/
theorem besicovitchToL2Bohr_mulRealExpChar (lam : ℝ) (f : BesicovitchSpace) :
    besicovitchToL2Bohr (mulRealExpCharBesicovitch lam f) =
      mulL2Op (bohrCharLinfty lam) (besicovitchToL2Bohr f) := by
  let L : BesicovitchSpace →ₗ[ℂ] Lp ℂ 2 bohrMeasure :=
    besicovitchToL2Bohr.toLinearMap.comp (mulRealExpCharBesicovitch lam).toLinearMap
  let R : BesicovitchSpace →ₗ[ℂ] Lp ℂ 2 bohrMeasure :=
    (mulL2Op (bohrCharLinfty lam)).toLinearMap.comp besicovitchToL2Bohr.toLinearMap
  have heq_on : ∀ p : TrigPoly, L (trigPolyToBesicovitch p) = R (trigPolyToBesicovitch p) := by
    rintro ⟨g, hg⟩
    change g ∈ Submodule.span ℂ (Set.range realExpChar) at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨mu, rfl⟩ := hx
      change besicovitchToL2Bohr
          (mulRealExpCharBesicovitch lam (trigPolyToBesicovitch (Fourier.TrigPoly.expChar mu))) =
        mulL2Op (bohrCharLinfty lam)
          (besicovitchToL2Bohr (trigPolyToBesicovitch (Fourier.TrigPoly.expChar mu)))
      rw [Fourier.mulRealExpCharBesicovitch_expChar, Fourier.besicovitchToL2Bohr_expChar,
        Fourier.besicovitchToL2Bohr_expChar]
      ext
      filter_upwards [Lp.multiplicationOperator_ae (bohrCharLinfty lam) (bohrCharLp mu),
        bohrCharLinfty_coeFn lam, bohrCharLp_coeFn mu, bohrCharLp_coeFn (lam + mu)]
        with xi hmul hlam hmu hadd
      rw [hmul, hlam, hmu, hadd,
        show bohrCharCts (lam + mu) = bohrCharCts lam * bohrCharCts mu from
          Fourier.bohrCharCts_add lam mu, ContinuousMap.mul_apply, smul_eq_mul]
    | zero => exact show L (trigPolyToBesicovitch 0) = R (trigPolyToBesicovitch 0) by simp
    | add x y hx hy ihx ihy =>
      exact show L (trigPolyToBesicovitch (⟨x, hx⟩ + ⟨y, hy⟩)) =
        R (trigPolyToBesicovitch (⟨x, hx⟩ + ⟨y, hy⟩)) by simp only [map_add, ihx, ihy]
    | smul c x hx ihx =>
      exact show L (trigPolyToBesicovitch (c • (⟨x, hx⟩ : TrigPoly))) =
        R (trigPolyToBesicovitch (c • (⟨x, hx⟩ : TrigPoly))) by simp only [map_smul, ihx]
  exact congrFun (Fourier.denseRange_trigPolyToBesicovitch.equalizer
    (besicovitchToL2Bohr.continuous.comp (mulRealExpCharBesicovitch lam).continuous)
    ((mulL2Op (bohrCharLinfty lam)).continuous.comp besicovitchToL2Bohr.continuous)
    (funext heq_on)) f

/-- Characterization of doubly invariant subspaces directly in $AP^2(\mathbb{R})$: a closed
subspace $E \subset AP^2(\mathbb{R})$ satisfies $M_{e_\lambda} E = E$ for all
$\lambda \in \mathbb{R}$ iff $E = \iota^{-1}(M_{\mathbf{1}_\sigma} L^2_\mu(\mathbb{R}_B))$ for a
$\mu$-a.e. unique measurable set $\sigma \subset \mathbb{R}_B$. -/
theorem doublyInvariant_besicovitch_iff (E : Submodule ℂ BesicovitchSpace)
    (hE : IsClosed (E : Set BesicovitchSpace)) :
    (∀ lam : ℝ,
      Set.image (mulRealExpCharBesicovitch lam) (E : Set BesicovitchSpace) =
        (E : Set BesicovitchSpace)) ↔
    (∃ (sigma : Set BohrReal) (hsigma : MeasurableSet sigma),
      (E : Set BesicovitchSpace) =
        besicovitchToL2Bohr.symm '' Set.range (mulL2Op (indicatorLinfty bohrMeasure hsigma)) ∧
      (E : Set BesicovitchSpace) =
        {f : BesicovitchSpace |
          ∀ᵐ xi ∂bohrMeasure, xi ∈ sigmaᶜ → (besicovitchToL2Bohr f : BohrReal → ℂ) xi = 0}) ∧
    (∀ sigma1 sigma2 : Set BohrReal,
      ∀ (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
      (E : Set BesicovitchSpace) =
        besicovitchToL2Bohr.symm '' Set.range (mulL2Op (indicatorLinfty bohrMeasure h1)) →
      (E : Set BesicovitchSpace) =
        besicovitchToL2Bohr.symm '' Set.range (mulL2Op (indicatorLinfty bohrMeasure h2)) →
      sigma1 =ᵐ[bohrMeasure] sigma2) := by
  let E' : Submodule ℂ (Lp ℂ 2 bohrMeasure) := E.map besicovitchToL2Bohr.toLinearMap
  have hE'_coe : (E' : Set (Lp ℂ 2 bohrMeasure)) =
      besicovitchToL2Bohr '' (E : Set BesicovitchSpace) := by ext g; simp [E']
  have hE'_closed : IsClosed (E' : Set (Lp ℂ 2 bohrMeasure)) :=
    hE'_coe ▸ besicovitchToL2Bohr.toHomeomorph.isClosed_image.mpr hE
  have hinv_iff : ∀ lam : ℝ,
      Set.image (mulRealExpCharBesicovitch lam) (E : Set BesicovitchSpace) =
        (E : Set BesicovitchSpace) ↔
      Set.image (mulL2Op (bohrCharLinfty lam)) (E' : Set (Lp ℂ 2 bohrMeasure)) =
        (E' : Set (Lp ℂ 2 bohrMeasure)) := fun lam ↦ by
    rw [hE'_coe, show Set.image (mulL2Op (bohrCharLinfty lam))
        (besicovitchToL2Bohr '' (E : Set BesicovitchSpace)) =
        besicovitchToL2Bohr ''
          Set.image (mulRealExpCharBesicovitch lam) (E : Set BesicovitchSpace) from by
      ext g
      simp only [Set.mem_image, exists_exists_and_eq_and, besicovitchToL2Bohr_mulRealExpChar]]
    exact besicovitchToL2Bohr.injective.image_injective.eq_iff.symm
  have hset_iff : ∀ S : Set (Lp ℂ 2 bohrMeasure),
      (E : Set BesicovitchSpace) = besicovitchToL2Bohr.symm '' S ↔
        (E' : Set (Lp ℂ 2 bohrMeasure)) = S := fun S ↦ by
    rw [hE'_coe]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, ← Set.image_comp, show (besicovitchToL2Bohr ∘ besicovitchToL2Bohr.symm) = id from
        funext besicovitchToL2Bohr.apply_symm_apply, Set.image_id]
    · rw [← h, ← Set.image_comp, show (besicovitchToL2Bohr.symm ∘ besicovitchToL2Bohr) = id from
        funext besicovitchToL2Bohr.symm_apply_apply, Set.image_id]
  have hvan_iff : ∀ sigma : Set BohrReal,
      (E : Set BesicovitchSpace) =
        {f : BesicovitchSpace |
          ∀ᵐ xi ∂bohrMeasure, xi ∈ sigmaᶜ → (besicovitchToL2Bohr f : BohrReal → ℂ) xi = 0} ↔
      (E' : Set (Lp ℂ 2 bohrMeasure)) =
        {g : Lp ℂ 2 bohrMeasure | ∀ᵐ xi ∂bohrMeasure, xi ∈ sigmaᶜ → g xi = 0} := fun sigma ↦ by
    rw [← hset_iff]
    refine Eq.to_iff (congrArg ((E : Set BesicovitchSpace) = ·) ?_)
    ext f; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun hf ↦ ⟨besicovitchToL2Bohr f, hf, besicovitchToL2Bohr.symm_apply_apply f⟩,
      fun ⟨g, hg, hgf⟩ ↦ hgf ▸ by simpa using hg⟩
  rw [forall_congr' hinv_iff, doublyInvariant_L2Bohr_iff E' hE'_closed]
  simp only [hset_iff, hvan_iff]

/-! ### 4. Proper nontrivial doubly invariant subspace witness on $\mathbb{R}_B$ -/

/-- Explicit witness of a proper nontrivial closed doubly invariant subspace of
$L^2_\mu(\mathbb{R}_B)$ given by $\sigma = \{\xi \in \mathbb{R}_B : \mathrm{Re}\,\chi_1(\xi) > 0\}$,
with $0 < \mu(\sigma) < 1$ and $\{0\} \subsetneq M_{\mathbf{1}_\sigma} L^2_\mu(\mathbb{R}_B)
\subsetneq L^2_\mu(\mathbb{R}_B)$. -/
theorem exists_proper_nontrivial_doublyInvariant_L2Bohr :
    ∃ (E : Submodule ℂ (Lp ℂ 2 bohrMeasure)) (sigma : Set BohrReal)
      (hsigma : MeasurableSet sigma),
      IsClosed (E : Set (Lp ℂ 2 bohrMeasure)) ∧
      E ≠ ⊥ ∧ E ≠ ⊤ ∧
      0 < bohrMeasure sigma ∧ bohrMeasure sigma < 1 ∧
      (∀ lam : ℝ, Set.image (mulL2Op (bohrCharLinfty lam)) (E : Set (Lp ℂ 2 bohrMeasure)) =
        (E : Set (Lp ℂ 2 bohrMeasure))) ∧
      (E : Set (Lp ℂ 2 bohrMeasure)) =
        Set.range (mulL2Op (indicatorLinfty bohrMeasure hsigma)) := by
  let sigma : Set BohrReal := {xi : BohrReal | 0 < ((bohrChar 1 xi : Circle) : ℂ).re}
  have hcont_re : Continuous (fun xi : BohrReal ↦ ((bohrChar 1 xi : Circle) : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp (map_continuous (bohrChar 1)))
  have hsigma_open : IsOpen sigma := isOpen_lt continuous_const hcont_re
  have hsigma : MeasurableSet sigma := hsigma_open.measurableSet
  have hpos : 0 < bohrMeasure sigma := hsigma_open.measure_pos bohrMeasure ⟨1, by simp [sigma]⟩
  let tau : BohrReal := realToBohr Real.pi
  let sigmaNeg : Set BohrReal := {xi : BohrReal | ((bohrChar 1 xi : Circle) : ℂ).re < 0}
  have hmeas_neg : bohrMeasure sigmaNeg = bohrMeasure sigma := by
    have htau_eval : ((bohrChar 1 tau : Circle) : ℂ) = -1 := by
      rw [Fourier.bohrChar_realToBohr 1 Real.pi, Fourier.realExpChar_def]
      have harg : Complex.I * ((1 : ℝ) : ℂ) * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    have hpre : (fun xi : BohrReal ↦ tau * xi) ⁻¹' sigma = sigmaNeg := by
      ext xi
      simp only [sigma, sigmaNeg, Set.mem_preimage, Set.mem_ofPred_eq, map_mul (bohrChar 1),
        Circle.coe_mul, htau_eval, neg_one_mul, Complex.neg_re, neg_pos]
    rw [← hpre, measure_preimage_mul bohrMeasure tau sigma]
  have hlt1 : bohrMeasure sigma < 1 := by
    have hdisj : Disjoint sigma sigmaNeg := Set.disjoint_left.mpr fun _ hx1 hx2 ↦
      not_lt_of_gt (show 0 < ((bohrChar 1 _ : Circle) : ℂ).re from hx1) hx2
    have htwo : bohrMeasure sigma + bohrMeasure sigma ≤ 1 := by
      calc bohrMeasure sigma + bohrMeasure sigma
          = bohrMeasure sigma + bohrMeasure sigmaNeg := by rw [hmeas_neg]
        _ = bohrMeasure (sigma ∪ sigmaNeg) :=
          (measure_union hdisj (isOpen_lt hcont_re continuous_const).measurableSet).symm
        _ ≤ bohrMeasure Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hhalf : bohrMeasure sigma ≤ (1 : ℝ≥0∞) / 2 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_two]
      exact htwo
    exact lt_of_le_of_lt hhalf (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)
  let E : Submodule ℂ (Lp ℂ 2 bohrMeasure) :=
    (mulL2Op (indicatorLinfty bohrMeasure hsigma.compl)).ker
  have hE_closed : IsClosed (E : Set (Lp ℂ 2 bohrMeasure)) := ContinuousLinearMap.isClosed_ker _
  have hE_range : (E : Set (Lp ℂ 2 bohrMeasure)) =
      Set.range (mulL2Op (indicatorLinfty bohrMeasure hsigma)) := by
    rw [MeasureTheory.range_multiplicationOperator_indicatorConstLp_eq bohrMeasure hsigma]
    ext g
    simp only [E, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Set.mem_ofPred_eq, Lp.ext_iff]
    refine ⟨fun hker ↦ ?_, fun hcompl ↦ ?_⟩
    · filter_upwards [hker,
        Lp.multiplicationOperator_ae (indicatorLinfty bohrMeasure hsigma.compl) g,
        indicatorConstLp_coeFn (p := ⊤) (μ := bohrMeasure) (s := sigmaᶜ) (hs := hsigma.compl)
          (hμs := measure_ne_top bohrMeasure sigmaᶜ) (c := (1 : ℂ)),
        Lp.coeFn_zero ℂ 2 bohrMeasure] with xi h1 h2 h3 h4 hxc
      rw [h2, h3, Set.indicator_of_mem hxc, one_smul] at h1; rwa [h4] at h1
    · filter_upwards [hcompl,
        Lp.multiplicationOperator_ae (indicatorLinfty bohrMeasure hsigma.compl) g,
        indicatorConstLp_coeFn (p := ⊤) (μ := bohrMeasure) (s := sigmaᶜ) (hs := hsigma.compl)
          (hμs := measure_ne_top bohrMeasure sigmaᶜ) (c := (1 : ℂ)),
        Lp.coeFn_zero ℂ 2 bohrMeasure] with xi h1 h2 h3 h4
      rw [h2, h3, h4]
      by_cases hxc : xi ∈ sigmaᶜ
      · rw [Set.indicator_of_mem hxc, one_smul]; exact h1 hxc
      · simp [hxc]
  have hE_ne_bot : E ≠ ⊥ := fun hbot ↦ by
    have hre : Set.range (mulL2Op (indicatorLinfty bohrMeasure hsigma)) =
        Set.range (mulL2Op (indicatorLinfty bohrMeasure MeasurableSet.empty)) := by
      rw [← hE_range, hbot,
        MeasureTheory.range_multiplicationOperator_indicatorConstLp_eq bohrMeasure
          MeasurableSet.empty]
      ext g; simp only [Submodule.bot_coe, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.compl_empty, Set.mem_univ, forall_const, Lp.ext_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · filter_upwards [h, Lp.coeFn_zero ℂ 2 bohrMeasure] with xi h1 h2; rwa [h2] at h1
      · filter_upwards [h, Lp.coeFn_zero ℂ 2 bohrMeasure] with xi h1 h2
        rw [h1, h2, Pi.zero_apply]
    exact ne_of_gt hpos ((measure_congr
      (MeasureTheory.indicatorConstLp_ae_eq_of_range_eq bohrMeasure
        hsigma MeasurableSet.empty hre)).trans measure_empty)
  have hE_ne_top : E ≠ ⊤ := fun htop ↦ ne_of_lt hlt1 ((measure_congr
    (MeasureTheory.indicatorConstLp_ae_eq_of_range_eq bohrMeasure hsigma MeasurableSet.univ (by
      rw [← hE_range, htop,
        MeasureTheory.range_multiplicationOperator_indicatorConstLp_eq bohrMeasure
          MeasurableSet.univ]
      ext g; simp))).trans measure_univ)
  exact ⟨E, sigma, hsigma, hE_closed, hE_ne_bot, hE_ne_top, hpos, hlt1,
    (doublyInvariant_L2Bohr_iff E hE_closed).mpr
      ⟨⟨sigma, hsigma, hE_range,
          hE_range.trans
            (MeasureTheory.range_multiplicationOperator_indicatorConstLp_eq bohrMeasure hsigma)⟩,
        fun _ _ h1 h2 hr1 hr2 ↦
          MeasureTheory.indicatorConstLp_ae_eq_of_range_eq bohrMeasure h1 h2
            (hr1.symm.trans hr2)⟩,
    hE_range⟩

end Papers.arxiv_2105_05215
