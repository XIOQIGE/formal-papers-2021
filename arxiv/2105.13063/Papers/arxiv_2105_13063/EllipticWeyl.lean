module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2105_13063.EllipticPDE
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Complex.Beltrami.Linear
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Weyl's Regularity Lemma for the Canonical Perturbation Elliptic Operator

Formalization of Weyl's regularity lemma for the canonical second-order perturbation operator
`∂ (conj ∂ f) + τ ∂² f` (`0 ≤ τ < 1`) from Astamur Bagapsh, *The perturbation method for the
skew-symmetric strongly elliptic systems of PDEs* (`arXiv:2105.13063v1`).

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `IsClassicalEllipticSol.isDistributionalEllipticSol`:
  every classical `C²` solution on an open set `Ω` is a distributional solution on `Ω`.
* `contDiffOn_and_isClassicalEllipticSol_of_isDistributionalEllipticSol`:
  every continuous distributional solution on an open set `Ω` (`0 ≤ τ < 1`) is `C^∞` on `Ω`
  and a classical solution.
* `isClassicalEllipticSol_iff_isDistributionalEllipticSol_of_continuousOn`:
  equivalence between classical and distributional solutions for continuous functions on an open
  set `Ω` when `0 ≤ τ < 1`.

## Source correspondence

* Section 3 (`arXiv:2105.13063v1`), Weyl's lemma invocation for `\mathcal L f = 0`
  (`contDiffOn_and_isClassicalEllipticSol_of_isDistributionalEllipticSol`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_13063

open Complex MeasureTheory Metric Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff Real Matrix ComplexConjugate Distributions Convolution

private noncomputable def dirComb (s : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + s * fderiv ℝ f w Complex.I)

private theorem dirComb_neg_I (f : ℂ → ℂ) (w : ℂ) :
    dirComb (-Complex.I) f w = TauCeti.wirtingerDeriv f w 1 := by
  rw [dirComb, TauCeti.wirtingerDeriv_apply]; simp [smul_eq_mul, sub_eq_add_neg, neg_mul]

private theorem dirComb_I (f : ℂ → ℂ) (w : ℂ) :
    dirComb Complex.I f w = TauCeti.conjWirtingerDeriv f w 1 := by
  rw [dirComb, TauCeti.conjWirtingerDeriv_apply]; simp [smul_eq_mul]

private theorem fderiv_dirComb_apply_one (s : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (v : ℂ) :
    fderiv ℝ (dirComb s f) z v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z v +
        s * fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z v) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd : HasFDerivAt (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + s * fderiv ℝ f w Complex.I))
      ((2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z +
        s • fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z)) z :=
    ((hD.clm_apply (differentiableAt_const _)).hasFDerivAt.add
      ((hD.clm_apply (differentiableAt_const _)).hasFDerivAt.const_mul s)).const_mul (2 : ℂ)⁻¹
  change fderiv ℝ (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + s * fderiv ℝ f w Complex.I)) z v = _
  rw [hd.fderiv]; simp only [smul_apply, add_apply, smul_eq_mul]

private theorem sndFDeriv_symm_one_I {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (fun w ↦ fderiv ℝ f w 1) z Complex.I =
      fderiv ℝ (fun w ↦ fderiv ℝ f w Complex.I) z 1 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hD (differentiableAt_const _),
    fderiv_clm_apply hD (differentiableAt_const _)]
  simpa using ((hf.isSymmSndFDerivAt (by simp)).eq 1 Complex.I).symm

private theorem integral_mul_fderiv_eq_neg {u ψ : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : ℂ) :
    ∫ w, ψ w * fderiv ℝ u w v = -∫ w, fderiv ℝ ψ w v * u w := by
  have hu' : Continuous fun w ↦ fderiv ℝ u w v :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ' : Continuous fun w ↦ fderiv ℝ ψ w v :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hψ'.mul hu.continuous).integrable_of_hasCompactSupport
      ((hψc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) (zero_apply v) |>.mul_right))
    ((hψ.continuous.mul hu').integrable_of_hasCompactSupport hψc.mul_right)
    ((hψ.continuous.mul hu.continuous).integrable_of_hasCompactSupport hψc.mul_right)
    (fun w _ ↦ hψ.differentiable one_ne_zero w) (fun w _ ↦ hu.differentiable one_ne_zero w)

private theorem integral_mul_dirComb_eq_neg (s : ℂ) {u ψ : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ w, ψ w * dirComb s u w = -∫ w, dirComb s ψ w * u w := by
  have iu (v : ℂ) : Integrable (fun w ↦ ψ w * fderiv ℝ u w v) :=
    (hψ.continuous.mul ((hu.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hψc.mul_right
  have iψ (v : ℂ) : Integrable (fun w ↦ fderiv ℝ ψ w v * u w) :=
    (((hψ.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).mul hu.continuous).integrable_of_hasCompactSupport
      ((hψc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v) (zero_apply v) |>.mul_right)
  rw [show (fun w ↦ ψ w * dirComb s u w) = fun w ↦
      (2 : ℂ)⁻¹ * (ψ w * fderiv ℝ u w 1 + s * (ψ w * fderiv ℝ u w Complex.I)) by
      funext w; dsimp [dirComb]; ring,
    show (fun w ↦ dirComb s ψ w * u w) = fun w ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ ψ w 1 * u w + s * (fderiv ℝ ψ w Complex.I * u w)) by
      funext w; dsimp [dirComb]; ring,
    integral_const_mul, integral_add (iu 1) ((iu Complex.I).const_mul s), integral_const_mul,
    integral_const_mul, integral_add (iψ 1) ((iψ Complex.I).const_mul s), integral_const_mul,
    integral_mul_fderiv_eq_neg hu hψ hψc 1, integral_mul_fderiv_eq_neg hu hψ hψc Complex.I]
  ring

private theorem wirtingerDeriv_conjWirtingerDeriv_comm {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv f w 1) z 1 =
      TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv f w 1) z 1 := by
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul, mul_one]; simp_rw [← dirComb_I, ← dirComb_neg_I]
  rw [fderiv_dirComb_apply_one (-Complex.I) hf 1,
    fderiv_dirComb_apply_one (-Complex.I) hf Complex.I,
    fderiv_dirComb_apply_one Complex.I hf 1, fderiv_dirComb_apply_one Complex.I hf Complex.I,
    sndFDeriv_symm_one_I hf]
  ring

private theorem contDiff_dirComb (s : ℂ) {f : ℂ → ℂ} {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n)
    (hf : ContDiff ℝ n f) : ContDiff ℝ m (dirComb s f) :=
  contDiff_const.mul (((hf.fderiv_right hmn).clm_apply contDiff_const).add
    (contDiff_const.mul ((hf.fderiv_right hmn).clm_apply contDiff_const)))

private theorem contDiffOn_dirComb (s : ℂ) {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {m n : WithTop ℕ∞} (hmn : m + 1 ≤ n) (hf : ContDiffOn ℝ n f Ω) :
    ContDiffOn ℝ m (dirComb s f) Ω :=
  contDiffOn_const.mul (((hf.fderiv_of_isOpen hΩ hmn).clm_apply contDiffOn_const).add
    (contDiffOn_const.mul ((hf.fderiv_of_isOpen hΩ hmn).clm_apply contDiffOn_const)))

private theorem hasCompactSupport_dirComb (s : ℂ) {f : ℂ → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (dirComb s f) :=
  (((hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L 1) (zero_apply 1)).add
    (((hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L Complex.I)
      (zero_apply Complex.I)).mul_left)).mul_left

private theorem tsupport_perturbationEllipticOp_subset (τ : ℝ) (φ : ℂ → ℂ) :
    tsupport (perturbationEllipticOp τ φ) ⊆ tsupport φ := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport φ); by_contra hz'
  have hD : fderiv ℝ φ =ᶠ[𝓝 z] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hz').eventually_nhds.mono fun _ hw ↦
      (Filter.EventuallyEq.fderiv_eq hw).trans (by simp)
  have h1 : (fun w ↦ TauCeti.conjWirtingerDeriv φ w 1) =ᶠ[𝓝 z] 0 :=
    hD.mono fun _ hw ↦ by dsimp only; rw [TauCeti.conjWirtingerDeriv_apply, hw]; simp
  have h2 : (fun w ↦ TauCeti.wirtingerDeriv φ w 1) =ᶠ[𝓝 z] 0 :=
    hD.mono fun _ hw ↦ by dsimp only; rw [TauCeti.wirtingerDeriv_apply, hw]; simp
  exact hz (by rw [perturbationEllipticOp_def, h1.wirtingerDeriv_eq, h2.wirtingerDeriv_eq]; simp)

private theorem integral_mul_dbar_add_tau_dz_eq (τ : ℝ) {u ψ : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ w, ψ w * (TauCeti.conjWirtingerDeriv u w 1 + (τ : ℂ) * TauCeti.wirtingerDeriv u w 1) =
      -∫ w, (TauCeti.conjWirtingerDeriv ψ w 1 +
        (τ : ℂ) * TauCeti.wirtingerDeriv ψ w 1) * u w := by
  have hi (s : ℂ) : Integrable (fun w ↦ ψ w * dirComb s u w) :=
    (hψ.continuous.mul (contDiff_dirComb s (m := 0) (by norm_num)
      hu).continuous).integrable_of_hasCompactSupport hψc.mul_right
  have hj (s : ℂ) : Integrable (fun w ↦ dirComb s ψ w * u w) :=
    ((contDiff_dirComb s (m := 0) (by norm_num) hψ).continuous.mul
      hu.continuous).integrable_of_hasCompactSupport ((hasCompactSupport_dirComb s hψc).mul_right)
  simp_rw [← dirComb_I, ← dirComb_neg_I, mul_add, add_mul]
  rw [integral_add (hi Complex.I) ((hi (-Complex.I)).const_mul (τ : ℂ) |> fun h ↦ by
      convert h using 2; ring),
    integral_add (hj Complex.I) ((hj (-Complex.I)).const_mul (τ : ℂ) |> fun h ↦ by
      convert h using 2; ring),
    show ∫ w, ψ w * ((τ : ℂ) * dirComb (-Complex.I) u w) =
      (τ : ℂ) * ∫ w, ψ w * dirComb (-Complex.I) u w by
      rw [← integral_const_mul]; congr 1 with w; ring,
    show ∫ w, (τ : ℂ) * dirComb (-Complex.I) ψ w * u w =
      (τ : ℂ) * ∫ w, dirComb (-Complex.I) ψ w * u w by
      rw [← integral_const_mul]; congr 1 with w; ring,
    integral_mul_dirComb_eq_neg Complex.I hu hψ hψc,
    integral_mul_dirComb_eq_neg (-Complex.I) hu hψ hψc]
  ring

private theorem integral_mul_perturbationEllipticOp_eq (τ : ℝ) {u ψ : ℂ → ℂ}
    (hu : ContDiff ℝ 2 u) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∫ w, ψ w * perturbationEllipticOp τ u w = ∫ w, u w * perturbationEllipticOp τ ψ w := by
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hψ1 := hψ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hψ_dz := contDiff_dirComb (-Complex.I) (m := 1) le_rfl hψ
  have hψ_dzc := hasCompactSupport_dirComb (-Complex.I) hψc
  have h1 : ∫ w, ψ w * dirComb (-Complex.I) (dirComb Complex.I u) w =
      ∫ w, dirComb (-Complex.I) (dirComb Complex.I ψ) w * u w := by
    rw [integral_mul_dirComb_eq_neg (-Complex.I) (contDiff_dirComb Complex.I (m := 1) le_rfl hu)
        hψ1 hψc, integral_mul_dirComb_eq_neg Complex.I hu1 hψ_dz hψ_dzc, neg_neg]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [dirComb_I, dirComb_neg_I,
      show dirComb (-Complex.I) ψ = fun t ↦ TauCeti.wirtingerDeriv ψ t 1 from
        funext fun t ↦ dirComb_neg_I ψ t,
      show dirComb Complex.I ψ = fun t ↦ TauCeti.conjWirtingerDeriv ψ t 1 from
        funext fun t ↦ dirComb_I ψ t,
      wirtingerDeriv_conjWirtingerDeriv_comm hψ.contDiffAt]
  have h2 : ∫ w, ψ w * dirComb (-Complex.I) (dirComb (-Complex.I) u) w =
      ∫ w, dirComb (-Complex.I) (dirComb (-Complex.I) ψ) w * u w := by
    rw [integral_mul_dirComb_eq_neg (-Complex.I) (contDiff_dirComb (-Complex.I) (m := 1) le_rfl hu)
        hψ1 hψc, integral_mul_dirComb_eq_neg (-Complex.I) hu1 hψ_dz hψ_dzc, neg_neg]
  have hi (s₁ s₂ : ℂ) : Integrable (fun w ↦ ψ w * dirComb s₁ (dirComb s₂ u) w) :=
    (hψ.continuous.mul (contDiff_dirComb s₁ (m := 0) (by norm_num)
      (contDiff_dirComb s₂ (m := 1) le_rfl hu)).continuous).integrable_of_hasCompactSupport
        hψc.mul_right
  have hj (s₁ s₂ : ℂ) : Integrable (fun w ↦ dirComb s₁ (dirComb s₂ ψ) w * u w) :=
    ((contDiff_dirComb s₁ (m := 0) (by norm_num)
      (contDiff_dirComb s₂ (m := 1) le_rfl hψ)).continuous.mul
        hu.continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_dirComb s₁ (hasCompactSupport_dirComb s₂ hψc)).mul_right)
  have hLHS : (fun w ↦ ψ w * perturbationEllipticOp τ u w) = fun w ↦
      ψ w * dirComb (-Complex.I) (dirComb Complex.I u) w +
        (τ : ℂ) * (ψ w * dirComb (-Complex.I) (dirComb (-Complex.I) u) w) := by
    funext w; rw [perturbationEllipticOp_def]; simp_rw [← dirComb_I, ← dirComb_neg_I]; ring
  have hRHS : (fun w ↦ u w * perturbationEllipticOp τ ψ w) = fun w ↦
      dirComb (-Complex.I) (dirComb Complex.I ψ) w * u w +
        (τ : ℂ) * (dirComb (-Complex.I) (dirComb (-Complex.I) ψ) w * u w) := by
    funext w; rw [perturbationEllipticOp_def]; simp_rw [← dirComb_I, ← dirComb_neg_I]; ring
  rw [hLHS, hRHS,
    integral_add (hi (-Complex.I) Complex.I) ((hi (-Complex.I) (-Complex.I)).const_mul _),
    integral_add (hj (-Complex.I) Complex.I) ((hj (-Complex.I) (-Complex.I)).const_mul _),
    integral_const_mul, integral_const_mul, h1, h2]

private theorem integral_mul_perturbationEllipticOp_on_open {τ : ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {u ψ : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u Ω) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) :
    ∫ w in Ω, ψ w * perturbationEllipticOp τ u w =
      ∫ w in Ω, u w * perturbationEllipticOp τ ψ w := by
  obtain ⟨χ, hχ, -, hχ1, _, hχΩ⟩ := hψc.isCompact.exists_contDiff_cutoff hΩ hψΩ
  let ucut : ℂ → ℂ := fun w ↦ (χ w : ℝ) • u w
  have hucut := hu.contDiff_smul_of_tsupport_subset hΩ (hχ.of_le (by simp)).contDiffOn hχΩ
  have hev : ∀ w ∈ tsupport ψ, ucut =ᶠ[𝓝 w] u := fun w hw ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ1 hw)] with y hy
    have hy1 : χ y = 1 := interior_subset hy; simp [ucut, hy1]
  have hL : ∫ w in Ω, ψ w * perturbationEllipticOp τ u w =
      ∫ w, ψ w * perturbationEllipticOp τ ucut w := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
      by_cases hw : w ∈ tsupport ψ
      · have hD : fderiv ℝ ucut =ᶠ[𝓝 w] fderiv ℝ u :=
          (hev w hw).eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy
        have hdb : (fun y ↦ TauCeti.conjWirtingerDeriv ucut y 1) =ᶠ[𝓝 w]
            fun y ↦ TauCeti.conjWirtingerDeriv u y 1 :=
          hD.mono fun _ hy ↦ by dsimp only; rw [TauCeti.conjWirtingerDeriv_apply,
            TauCeti.conjWirtingerDeriv_apply, hy]
        have hdz : (fun y ↦ TauCeti.wirtingerDeriv ucut y 1) =ᶠ[𝓝 w]
            fun y ↦ TauCeti.wirtingerDeriv u y 1 :=
          hD.mono fun _ hy ↦ by dsimp only; rw [TauCeti.wirtingerDeriv_apply,
            TauCeti.wirtingerDeriv_apply, hy]
        rw [perturbationEllipticOp_def, perturbationEllipticOp_def, hdb.wirtingerDeriv_eq,
          hdz.wirtingerDeriv_eq]
      · simp [image_eq_zero_of_notMem_tsupport hw]
    · exact fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hψΩ h))]
  have hR : ∫ w in Ω, u w * perturbationEllipticOp τ ψ w =
      ∫ w, ucut w * perturbationEllipticOp τ ψ w := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
      by_cases hw : w ∈ tsupport ψ
      · rw [(hev w hw).eq_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport
          (fun h ↦ hw (tsupport_perturbationEllipticOp_subset τ ψ h))]
    · exact fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport
        (fun h ↦ hw (hψΩ (tsupport_perturbationEllipticOp_subset τ ψ h)))]
  rw [hL, hR, integral_mul_perturbationEllipticOp_eq τ hucut hψ hψc]

/-- Every classical solution of `perturbationEllipticOp τ f = 0` on an open set `Ω` is a
distributional solution on `Ω`. -/
theorem IsClassicalEllipticSol.isDistributionalEllipticSol {τ : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : IsClassicalEllipticSol τ f Ω) :
    IsDistributionalEllipticSol τ f Ω := by
  refine ⟨hf.1.continuousOn.locallyIntegrableOn hΩ.measurableSet, fun φ hφ hφc hφΩ ↦ ?_⟩
  rw [← integral_mul_perturbationEllipticOp_on_open hΩ hf.1 hφ hφc hφΩ]
  exact setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by rw [hf.2 w hw, mul_zero]

private noncomputable def radialBump (R : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖z‖ ^ 2) / ((3 / 4 : ℝ) * R ^ 2)) /
    ∫ w : ℂ, Real.smoothTransition ((R ^ 2 - ‖w‖ ^ 2) / ((3 / 4 : ℝ) * R ^ 2))

private theorem contDiff_radialBump (R : ℝ) : ContDiff ℝ ∞ (radialBump R) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)).div_const _

private theorem radialBump_eq_zero {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : R ≤ ‖z‖) :
    radialBump R z = 0 := by
  rw [radialBump, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by positivity)), zero_div]

private theorem hasCompactSupport_radialBump {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialBump R) :=
  (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun z hz ↦ by
      rw [mem_closedBall, dist_zero_right]; by_contra hlt
      exact hz (radialBump_eq_zero hR (not_le.mp hlt).le)) isClosed_closedBall)

private theorem integral_radialBump {R : ℝ} (hR : 0 < R) : ∫ z, radialBump R z = 1 := by
  set raw : ℂ → ℝ := fun z ↦ Real.smoothTransition ((R ^ 2 - ‖z‖ ^ 2) / ((3 / 4 : ℝ) * R ^ 2))
  have hraw_supp : tsupport raw ⊆ closedBall 0 R := closure_minimal (fun z hz ↦ by
    rw [mem_closedBall, dist_zero_right]; by_contra hlt
    exact hz (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z, not_le.mp hlt])
        (by positivity)))) isClosed_closedBall
  have hraw_int : Integrable raw := (Real.smoothTransition.continuous.comp
    (((continuous_const.sub (continuous_norm.pow 2)).div_const _))).integrable_of_hasCompactSupport
    ((isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) hraw_supp)
  have hvol : 0 < volume.real (ball (0 : ℂ) (R / 2)) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (half_pos hR)).ne' measure_ball_lt_top.ne
  have hpos : 0 < ∫ z, raw z := calc
    0 < volume.real (ball (0 : ℂ) (R / 2)) := hvol
    _ = ∫ _ in ball (0 : ℂ) (R / 2), (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ z in ball (0 : ℂ) (R / 2), raw z := setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz
        exact (Real.smoothTransition.one_of_one_le
          ((le_div_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg z]))).symm
    _ ≤ ∫ z, raw z :=
        setIntegral_le_integral hraw_int (ae_of_all _ fun z ↦ Real.smoothTransition.nonneg _)
  simp_rw [radialBump, div_eq_mul_inv, integral_mul_const]; exact mul_inv_cancel₀ hpos.ne'

private theorem integral_radialBump_mul_harmonic {z₀ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ ball z₀ R) {h : ℂ → ℂ} (hh : HarmonicOnNhd h (ball z₀ (2 * R))) :
    ∫ w, (radialBump R (z - w) : ℂ) * h w = h z := by
  have hneg (y : ℂ) : radialBump R (-y) = radialBump R y := by simp [radialBump]
  have hsph {r : ℝ} (hr : 0 ≤ r) (θ : Metric.sphere (0 : ℂ) 1) :
      radialBump R (r • (θ : ℂ)) = radialBump R (r : ℂ) := by
    simp only [radialBump, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr]
  have hshift : ∫ w, (radialBump R (z - w) : ℂ) * h w = ∫ y, (radialBump R y : ℂ) * h (z + y) := by
    calc ∫ w, (radialBump R (z - w) : ℂ) * h w
        = ∫ y, (radialBump R (z - y) : ℂ) * h y := rfl
      _ = ∫ y, (radialBump R y : ℂ) * h (z - y) := by
          rw [← integral_sub_left_eq_self (fun y ↦ (radialBump R y : ℂ) * h (z - y)) volume z]
          congr 1 with y; simp only [sub_sub_cancel]
      _ = ∫ y, (radialBump R y : ℂ) * h (z + y) := by
          rw [← integral_neg_eq_self (fun y ↦ (radialBump R y : ℂ) * h (z + y)) volume]
          congr 1 with y; rw [hneg, sub_eq_add_neg]
  rw [hshift]; set F : ℂ → ℂ := fun y ↦ (radialBump R y : ℂ) * h (z + y)
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ closedBall (0 : ℂ) R
    · have hyB : z + y ∈ ball z₀ (2 * R) := by
        rw [mem_closedBall_zero_iff] at hy; rw [mem_ball_iff_norm] at hz ⊢
        rw [show z + y - z₀ = (z - z₀) + y by ring]; linarith [norm_add_le (z - z₀) y]
      exact ((Complex.ofRealCLM.continuous.comp
        (contDiff_radialBump R).continuous).continuousAt).mul
        ((hh.continuousOn.continuousAt (isOpen_ball.mem_nhds hyB)).comp
          (continuous_const.add continuous_id).continuousAt)
    · have h0 : F =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with t ht
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at ht
        simp [F, radialBump_eq_zero hR ht.le]
      exact continuousAt_const.congr h0.symm
  have hFint : Integrable F := hFcont.integrable_of_hasCompactSupport
    (((hasCompactSupport_radialBump hR).comp_left Complex.ofReal_zero).mul_right)
  have hρint : Integrable (radialBump R) :=
    (contDiff_radialBump R).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialBump hR)
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere F hFint]
  have hinner (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (Module.finrank ℝ ℂ - 1) •
          ∫ θ : Metric.sphere (0 : ℂ) 1, F (r • (θ : ℂ)) ∂volume.toSphere =
        (r ^ (Module.finrank ℝ ℂ - 1) •
          ∫ θ : Metric.sphere (0 : ℂ) 1, radialBump R (r • (θ : ℂ)) ∂volume.toSphere) • h z := by
    have hr0 : 0 < r := hr
    by_cases hrR : r < R
    · have hsub : closedBall z r ⊆ ball z₀ (2 * R) := fun w hw ↦ by
        rw [mem_closedBall] at hw; rw [mem_ball] at hz ⊢; linarith [dist_triangle w z z₀]
      have heq : (fun θ : Metric.sphere (0 : ℂ) 1 ↦ F (r • (θ : ℂ))) =
          fun θ : Metric.sphere (0 : ℂ) 1 ↦ radialBump R (r : ℂ) • h (z + r • (θ : ℂ)) :=
        funext fun θ ↦ by
          dsimp only [F]; rw [hsph hr0.le θ]
          exact (@Complex.real_smul (radialBump R (r : ℂ)) (h (z + r • (θ : ℂ)))).symm
      have hsph' : ∫ θ : Metric.sphere (0 : ℂ) 1, radialBump R (r • (θ : ℂ)) ∂volume.toSphere =
          radialBump R (r : ℂ) * Measure.real (volume.toSphere : Measure (Metric.sphere (0 : ℂ) 1))
            Set.univ := by
        simp_rw [hsph hr0.le]; rw [integral_const, smul_eq_mul, mul_comm]
      have hmean := (hh.mono hsub).integral_toSphere_eq (μ := volume) hr0.le
      rw [heq, integral_smul, hmean, hsph', smul_smul, smul_smul, smul_eq_mul]; congr 1; ring
    · have hRle : R ≤ r := not_lt.mp hrR
      have hF0 : ∀ θ : Metric.sphere (0 : ℂ) 1, F (r • (θ : ℂ)) = 0 := fun θ ↦ by
        dsimp only [F]; rw [hsph hr0.le θ,
          radialBump_eq_zero hR (by simpa [Real.norm_of_nonneg hr0.le] using hRle)]
        simp [Complex.real_smul]
      have hρ0 : ∀ θ : Metric.sphere (0 : ℂ) 1, radialBump R (r • (θ : ℂ)) = 0 := fun θ ↦ by
        rw [hsph hr0.le θ, radialBump_eq_zero hR (by simpa [Real.norm_of_nonneg hr0.le] using hRle)]
      simp only [hF0, hρ0, integral_zero, smul_zero, zero_smul]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_smul_const,
    ← TauCeti.integral_eq_integral_Ioi_integral_toSphere (radialBump R) hρint,
    integral_radialBump hR, one_smul]

private theorem norm_integral_sub_mul_le {f₁ f₂ K : ℂ → ℂ} {z z₀ : ℂ} {R ε : ℝ}
    (hKcont : Continuous K) (hKsupp : tsupport K ⊆ closedBall 0 R) (hz : z ∈ ball z₀ R)
    (hdiff : ∀ w ∈ ball z₀ (2 * R), ‖f₁ w - f₂ w‖ ≤ ε) :
    ‖∫ w, K (z - w) * (f₁ w - f₂ w)‖ ≤ ε * ∫ y, ‖K y‖ := by
  have hKc : HasCompactSupport K :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) hKsupp
  have hbound : ∀ w, ‖K (z - w) * (f₁ w - f₂ w)‖ ≤ ε * ‖K (z - w)‖ := fun w ↦ by
    by_cases hw : K (z - w) = 0
    · simp [hw]
    have hzw : ‖z - w‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hKsupp (subset_tsupport K hw)
    have hwB : w ∈ ball z₀ (2 * R) := by
      rw [mem_ball_iff_norm] at hz ⊢
      rw [show w - z₀ = (z - z₀) - (z - w) by ring]; linarith [norm_sub_le (z - z₀) (z - w)]
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hdiff w hwB) (norm_nonneg _)
  calc ‖∫ w, K (z - w) * (f₁ w - f₂ w)‖
      ≤ ∫ w, ε * ‖K (z - w)‖ := norm_integral_le_of_norm_le
        (((hKcont.norm.integrable_of_hasCompactSupport hKc.norm).comp_sub_left z).const_mul ε)
        (ae_of_all _ hbound)
    _ = ε * ∫ y, ‖K y‖ := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ ‖K y‖) volume z]

private theorem tendsto_integral_mul_of_tendstoUniformlyOn {K s : Set ℂ} (hs : IsOpen s)
    (hKc : IsCompact K) (hKs : K ⊆ s) {M : ℂ → ℂ} (hMc : Continuous M) (hMs : tsupport M ⊆ K)
    {Fₙ : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hFc : ContinuousOn F s) (hFₙc : ∀ n, ContinuousOn (Fₙ n) s)
    (hunif : TendstoUniformlyOn Fₙ F atTop s) :
    Tendsto (fun n ↦ ∫ w, M w * Fₙ n w) atTop (𝓝 (∫ w, M w * F w)) := by
  have hMcpt : HasCompactSupport M := hKc.of_isClosed_subset (isClosed_tsupport M) hMs
  have hint {G : ℂ → ℂ} (hGc : ContinuousOn G s) : Integrable (fun w ↦ M w * G w) := by
    have hcont : Continuous (fun w ↦ M w * G w) := by
      rw [continuous_iff_continuousAt]; intro w
      by_cases hw : w ∈ tsupport M
      · exact hMc.continuousAt.mul (hGc.continuousAt (hs.mem_nhds (hKs (hMs hw))))
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with y hy; simp [hy]
    exact hcont.integrable_of_hasCompactSupport hMcpt.mul_right
  obtain ⟨B, hB⟩ := hMc.norm.bddAbove_range_of_hasCompactSupport hMcpt.norm
  have hB0 : 0 ≤ B := (norm_nonneg (M 0)).trans (hB ⟨0, rfl⟩)
  rw [Metric.tendsto_nhds]; intro ε hε
  set V := volume.real K; have hV0 : 0 ≤ V := measureReal_nonneg
  set δ := ε / (2 * (B + 1) * (V + 1)); have hδ : 0 < δ := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ hδ] with n hn
  have hdiff : (∫ w, M w * Fₙ n w) - ∫ w, M w * F w = ∫ w in K, M w * (Fₙ n w - F w) := by
    rw [← integral_sub (hint (hFₙc n)) (hint hFc),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact setIntegral_congr_fun hKc.measurableSet fun _ _ ↦ by ring
    · exact fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hMs h))]
  have hle : ‖∫ w in K, M w * (Fₙ n w - F w)‖ ≤ (B * δ) * V := by
    refine norm_setIntegral_le_of_norm_le_const hKc.measure_lt_top fun w hw ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (hB ⟨w, rfl⟩) (by rw [← dist_eq_norm, dist_comm]; exact (hn w (hKs hw)).le)
      (norm_nonneg _) hB0
  rw [dist_eq_norm, hdiff]
  refine hle.trans_lt ?_
  calc (B * δ) * V ≤ (B + 1) * δ * V := by gcongr; linarith
    _ < (B + 1) * δ * (V + 1) := mul_lt_mul_of_pos_left (lt_add_one V) (by positivity)
    _ = ε / 2 := by dsimp [δ]; field_simp
    _ < ε := half_lt_self hε

private theorem fderiv_ofReal_sub_left {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (z t v : ℂ) :
    fderiv ℝ (fun s ↦ (χ (z - s) : ℂ)) t v = -(fderiv ℝ χ (z - t) v : ℂ) := by
  have hfd : HasFDerivAt (fun s ↦ (χ (z - s) : ℂ))
      ((Complex.ofRealCLM.comp (fderiv ℝ χ (z - t))).comp (-ContinuousLinearMap.id ℝ ℂ)) t := by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp t
      ((hχ.differentiable (by simp) (z - t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub z))
  change fderiv ℝ (fun s ↦ (χ (z - s) : ℂ)) t v = _; rw [hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg,
    Complex.ofRealCLM_apply]

private theorem perturbationEllipticOp_mollify_eq_zero {τ : ℝ} {f f₀ : ℂ → ℂ} {Ω : Set ℂ}
    {z₀ : ℂ} {R : ℝ} (hb4R : ball z₀ (4 * R) ⊆ Ω) (hf₀_int : Integrable f₀)
    (hf₀_eq : EqOn f₀ f (ball z₀ (4 * R))) (hf : IsDistributionalEllipticSol τ f Ω)
    (ρ : ContDiffBump (0 : ℂ)) (hρR : ρ.rOut ≤ R) {z : ℂ} (hz : z ∈ ball z₀ (2 * R)) :
    perturbationEllipticOp τ (f₀ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ.normed volume)
      z = 0 := by
  have hR : 0 < R := ρ.rOut_pos.trans_le hρR
  let u := f₀ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ.normed volume
  have hu_smooth : ContDiff ℝ ∞ u :=
    (ρ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ).flip hf₀_int.locallyIntegrable
      (ρ.contDiff_normed (μ := volume))
  let ψz : ℂ → ℂ := fun w ↦ (ρ.normed volume (z - w) : ℂ)
  have hψz_smooth : ContDiff ℝ ∞ ψz :=
    Complex.ofRealCLM.contDiff.comp (ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id))
  have hψz_cpt : HasCompactSupport ψz := ((ρ.hasCompactSupport_normed (μ := volume)).comp_homeomorph
    (Homeomorph.subLeft z)).comp_left Complex.ofReal_zero
  have hψz_sub : tsupport ψz ⊆ closedBall z₀ (3 * R) := closure_minimal (fun w hw ↦ by
    have hzw : z - w ∈ closedBall (0 : ℂ) ρ.rOut := by
      rw [← ρ.tsupport_normed_eq (μ := volume)]
      exact subset_tsupport _ fun h0 ↦ hw (by simp [ψz, h0])
    rw [mem_closedBall_zero_iff] at hzw; rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hz
    have : w - z₀ = (z - z₀) - (z - w) := by ring
    linarith [this ▸ norm_sub_le (z - z₀) (z - w), hρR]) isClosed_closedBall
  have hψz_4R : tsupport ψz ⊆ ball z₀ (4 * R) :=
    hψz_sub.trans (closedBall_subset_ball (by linarith))
  have hψz_Ω : tsupport ψz ⊆ Ω := hψz_4R.trans hb4R
  have hconv2 (v₁ v₂ : ℂ) : fderiv ℝ (fun y ↦ fderiv ℝ u y v₁) z v₂ =
      ∫ w, fderiv ℝ (fun t ↦ fderiv ℝ ψz t v₁) w v₂ * f₀ w := by
    have h1 := (ρ.hasCompactSupport_normed (μ := volume)).fderiv_fderiv_convolution_right_apply
      (ContinuousLinearMap.lsmul ℝ ℝ).flip hf₀_int.locallyIntegrable
      (ρ.contDiff_normed (n := 2) (μ := volume)) z v₂ v₁
    simp only [u, convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
      Complex.real_smul] at h1 ⊢
    rw [h1]; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
    rw [show (fun t ↦ fderiv ℝ ψz t v₁) = fun t ↦ -(fderiv ℝ (ρ.normed volume) (z - t) v₁ : ℂ)
      from funext fun t ↦ fderiv_ofReal_sub_left ρ.contDiff_normed z t v₁]
    have hcd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (ρ.normed volume) y v₁) :=
      ((ρ.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiff_const
    rw [show (fun t ↦ -(fderiv ℝ (ρ.normed volume) (z - t) v₁ : ℂ)) =
        -fun t ↦ (fderiv ℝ (ρ.normed volume) (z - t) v₁ : ℂ) from rfl,
      fderiv_neg, neg_apply, fderiv_ofReal_sub_left hcd z w v₂, neg_neg]
  have hi_term (v₁ v₂ : ℂ) :
      Integrable (fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ ψz t v₁) w v₂ * f₀ w) := by
    have hcont : Continuous (fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ ψz t v₁) w v₂) :=
      (((hψz_smooth.fderiv_right (by simp)).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    have hcs := (((hψz_cpt.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v₁)
      (zero_apply v₁)).fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ ↦ L v₂) (zero_apply v₂)
    obtain ⟨C, hC⟩ := hcont.norm.bddAbove_range_of_hasCompactSupport hcs.norm
    exact (hf₀_int.norm.const_mul C).mono'
      (hcont.aestronglyMeasurable.mul hf₀_int.aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ⟨w, rfl⟩) (norm_nonneg _))
  have h4 : 4 * perturbationEllipticOp τ u z =
      4 * ∫ w in Ω, f w * perturbationEllipticOp τ ψz w := by
    have hsum : 4 * perturbationEllipticOp τ u z =
        ∫ w, 4 * perturbationEllipticOp τ ψz w * f₀ w := by
      rw [four_mul_perturbationEllipticOp_eq τ (hu_smooth.of_le (by simp)).contDiffAt,
        secondOrderComplexPDE_def, hconv2 1 1, hconv2 Complex.I 1, hconv2 Complex.I Complex.I,
        ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add, ← integral_add]
      · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
        rw [four_mul_perturbationEllipticOp_eq τ (hψz_smooth.of_le (by simp)).contDiffAt,
          secondOrderComplexPDE_def]; ring
      · exact ((hi_term 1 1).const_mul _).add ((hi_term Complex.I 1).const_mul _)
      · exact (hi_term Complex.I Complex.I).const_mul _
      · exact (hi_term 1 1).const_mul _
      · exact (hi_term Complex.I 1).const_mul _
    rw [hsum, ← integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
      by_cases hw : w ∈ tsupport ψz
      · rw [hf₀_eq (hψz_4R hw)]; ring
      · simp [image_eq_zero_of_notMem_tsupport
          (fun h ↦ hw (tsupport_perturbationEllipticOp_subset τ ψz h))]
    · exact fun w hw ↦ by
        simp [image_eq_zero_of_notMem_tsupport
          (fun h ↦ hw (hψz_Ω (tsupport_perturbationEllipticOp_subset τ ψz h)))]
  rw [hf.2 ψz (hψz_smooth.of_le (by simp)) hψz_cpt hψz_Ω, mul_zero] at h4
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

private theorem mollify_grad_eq_conv_kernel (τ : ℝ) {u : ℂ → ℂ} {z₀ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : z ∈ ball z₀ R) (hu : ContDiff ℝ ∞ u)
    (hsol : ∀ w ∈ ball z₀ (2 * R), perturbationEllipticOp τ u w = 0) :
    (TauCeti.conjWirtingerDeriv u z 1 + (τ : ℂ) * TauCeti.wirtingerDeriv u z 1) =
      ∫ w, (TauCeti.conjWirtingerDeriv (fun t ↦ (radialBump R t : ℂ)) (z - w) 1 +
        (τ : ℂ) * TauCeti.wirtingerDeriv (fun t ↦ (radialBump R t : ℂ)) (z - w) 1) * u w := by
  let g : ℂ → ℂ := fun w ↦
    TauCeti.conjWirtingerDeriv u w 1 + (τ : ℂ) * TauCeti.wirtingerDeriv u w 1
  have hu_db : ContDiff ℝ ∞ (fun w ↦ TauCeti.conjWirtingerDeriv u w 1) := by
    rw [show (fun w ↦ TauCeti.conjWirtingerDeriv u w 1) = dirComb Complex.I u from
      funext fun w ↦ (dirComb_I u w).symm]
    exact contDiff_dirComb Complex.I (m := ∞) le_rfl hu
  have hu_dz : ContDiff ℝ ∞ (fun w ↦ TauCeti.wirtingerDeriv u w 1) := by
    rw [show (fun w ↦ TauCeti.wirtingerDeriv u w 1) = dirComb (-Complex.I) u from
      funext fun w ↦ (dirComb_neg_I u w).symm]
    exact contDiff_dirComb (-Complex.I) (m := ∞) le_rfl hu
  have hgs : ContDiff ℝ ∞ g := hu_db.add (contDiff_const.mul hu_dz)
  have hgh : HarmonicOnNhd g (ball z₀ (2 * R)) := fun w hw ↦ ⟨(hgs.of_le (by simp)).contDiffAt, by
    filter_upwards [isOpen_ball.mem_nhds hw] with t ht
    have hdz : (fun y ↦ TauCeti.wirtingerDeriv g y 1) =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_ball.mem_nhds ht] with y hy
      have hd1 := hu_db.differentiable (by simp) y; have hd2 := hu_dz.differentiable (by simp) y
      have hsm : TauCeti.wirtingerDeriv (fun s ↦ (τ : ℂ) * TauCeti.wirtingerDeriv u s 1) y 1 =
          (τ : ℂ) * TauCeti.wirtingerDeriv (fun s ↦ TauCeti.wirtingerDeriv u s 1) y 1 := by
        simpa using TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const (τ : ℂ)) hd2 1
      rw [Pi.zero_apply, show g = (fun s ↦ TauCeti.conjWirtingerDeriv u s 1) +
          (fun s ↦ (τ : ℂ) * TauCeti.wirtingerDeriv u s 1) from rfl,
        TauCeti.wirtingerDeriv_add hd1 (hd2.const_mul _), add_apply, hsm,
        ← perturbationEllipticOp_def, hsol y hy]
    have h4 : 4 * TauCeti.conjWirtingerDeriv
        (fun y ↦ TauCeti.wirtingerDeriv g y 1) t 1 = Δ g t := by
      rw [wirtingerDeriv_conjWirtingerDeriv_comm (hgs.of_le (by simp)).contDiffAt]
      simpa [perturbationEllipticOp_def] using
        four_mul_perturbationEllipticOp_zero_eq_laplacian (hgs.of_le (by simp)).contDiffAt
    rw [hdz.conjWirtingerDeriv_eq] at h4; simpa [TauCeti.conjWirtingerDeriv_apply] using h4.symm⟩
  let ηz : ℂ → ℂ := fun w ↦ (radialBump R (z - w) : ℂ)
  have hη_smooth : ContDiff ℝ ∞ ηz :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_radialBump R).comp (contDiff_const.sub contDiff_id))
  have hη_cpt : HasCompactSupport ηz :=
    ((hasCompactSupport_radialBump hR).comp_homeomorph (Homeomorph.subLeft z)).comp_left
      Complex.ofReal_zero
  have hη_fderiv (w v : ℂ) :
      fderiv ℝ ηz w v = -fderiv ℝ (fun t ↦ (radialBump R t : ℂ)) (z - w) v := by
    have hbase := Complex.ofRealCLM.hasFDerivAt.comp (z - w)
      ((contDiff_radialBump R).differentiable (by simp) (z - w)).hasFDerivAt
    have heq : fderiv ℝ ηz w v = -(fderiv ℝ (radialBump R) (z - w) v : ℂ) :=
      fderiv_ofReal_sub_left (contDiff_radialBump R) z w v
    change _ = -(fderiv ℝ (Complex.ofRealCLM ∘ radialBump R) (z - w) v)
    rw [heq, hbase.fderiv]; rfl
  have hmean := integral_radialBump_mul_harmonic hR hz hgh
  have hIBP :=
    integral_mul_dbar_add_tau_dz_eq τ (hu.of_le (by simp)) (hη_smooth.of_le (by simp)) hη_cpt
  dsimp only [g] at hmean
  rw [← hmean, show (fun w ↦ (radialBump R (z - w) : ℂ) *
    (TauCeti.conjWirtingerDeriv u w 1 + (τ : ℂ) * TauCeti.wirtingerDeriv u w 1)) =
    fun w ↦ ηz w * (TauCeti.conjWirtingerDeriv u w 1 + (τ : ℂ) * TauCeti.wirtingerDeriv u w 1)
    from rfl, hIBP, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
  have hdir (s : ℂ) : dirComb s ηz w = -dirComb s (fun t ↦ (radialBump R t : ℂ)) (z - w) := by
    simp only [dirComb, hη_fderiv]; ring
  rw [← dirComb_I, ← dirComb_neg_I, hdir Complex.I, hdir (-Complex.I), dirComb_I, dirComb_neg_I]
  ring

private theorem hasWeakConjWirtingerDerivOn_beltrami_pullback {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {z₀ : ℂ} {R : ℝ} {Ω : Set ℂ} (hBΩ : ball z₀ R ⊆ Ω)
    {f g : ℂ → ℂ} (hfc : ContinuousOn f Ω) (hgc : Continuous g)
    (hlim : ∀ ψ : 𝓓(⟨ball z₀ R, isOpen_ball⟩, ℝ),
      ∫ w, ((1 + (τ : ℂ)) * lineDeriv ℝ (ψ : ℂ → ℝ) w 1 +
        Complex.I * (1 - (τ : ℂ)) * lineDeriv ℝ (ψ : ℂ → ℝ) w Complex.I) * f w =
        -(2 : ℂ) * ∫ w, (ψ w : ℂ) * g w) :
    let hτsq : Complex.normSq (-τ : ℂ) ≠ 1 := by
      rw [Complex.normSq_neg, Complex.normSq_ofReal]; nlinarith
    let L := TauCeti.Beltrami.linearEquiv (-τ : ℂ) hτsq
    let U : TopologicalSpace.Opens ℂ := ⟨L '' ball z₀ R, L.toHomeomorph.isOpenMap _ isOpen_ball⟩
    TauCeti.HasWeakConjWirtingerDerivOn volume U (f ∘ L.symm)
      (fun y ↦ ((1 - τ ^ 2 : ℝ)⁻¹ : ℂ) * g (L.symm y)) := by
  have hτsq : Complex.normSq (-τ : ℂ) ≠ 1 := by
    rw [Complex.normSq_neg, Complex.normSq_ofReal]; nlinarith
  let L := TauCeti.Beltrami.linearEquiv (-τ : ℂ) hτsq
  let U : TopologicalSpace.Opens ℂ := ⟨L '' ball z₀ R, L.toHomeomorph.isOpenMap _ isOpen_ball⟩
  let f_tilde : ℂ → ℂ := f ∘ L.symm
  let h_tilde : ℂ → ℂ := fun y ↦ ((1 - τ ^ 2 : ℝ)⁻¹ : ℂ) * g (L.symm y)
  have hf_cont : ContinuousOn f_tilde U := (hfc.mono hBΩ).comp L.symm.continuous.continuousOn
    fun y ⟨w, hw, heq⟩ ↦ by rw [← heq, L.symm_apply_apply]; exact hw
  have hh_cont : Continuous h_tilde := continuous_const.mul (hgc.comp L.symm.continuous)
  refine TauCeti.hasWeakConjWirtingerDerivOn_iff.mpr
    ⟨inferInstance, hf_cont.locallyIntegrableOn U.isOpen.measurableSet,
      hh_cont.locallyIntegrable.locallyIntegrableOn U, fun χ ↦ ?_⟩
  have hψ_supp : tsupport (χ ∘ L) ⊆ ball z₀ R :=
    (tsupport_comp_subset_preimage χ L.continuous).trans fun w hw ↦ by
      rcases χ.tsupport_subset hw with ⟨w', hw', hww'⟩; rwa [← L.injective hww']
  let ψ : 𝓓(⟨ball z₀ R, isOpen_ball⟩, ℝ) :=
    ⟨χ ∘ L, χ.contDiff.comp L.contDiff, χ.hasCompactSupport.comp_homeomorph L.toHomeomorph, hψ_supp⟩
  have hline (v : ℂ) (c : ℝ) (hLv : (L : ℂ →L[ℝ] ℂ) v = c • v) (w : ℂ) :
      lineDeriv ℝ (ψ : ℂ → ℝ) w v = c * lineDeriv ℝ (χ : ℂ → ℝ) (L w) v := by
    change lineDeriv ℝ (χ ∘ L) w v = c * lineDeriv ℝ (χ : ℂ → ℝ) (L w) v
    have hd := (χ.contDiff.differentiable (by simp) (L w)).hasFDerivAt.comp w L.hasFDerivAt
    rw [(hd.hasLineDerivAt v).lineDeriv, ContinuousLinearMap.comp_apply, hLv, map_smul, smul_eq_mul,
      (χ.contDiff.differentiable (by simp) (L w)).lineDeriv_eq_fderiv]
  have hL1 : (L : ℂ →L[ℝ] ℂ) 1 = (1 - τ) • (1 : ℂ) := by
    change L 1 = _; rw [TauCeti.Beltrami.linearEquiv_apply]; simp [sub_eq_add_neg]
  have hLI : (L : ℂ →L[ℝ] ℂ) Complex.I = (1 + τ) • Complex.I := by
    change L Complex.I = _
    rw [TauCeti.Beltrami.linearEquiv_apply]; apply Complex.ext <;> simp
  have hτ2_ne : (1 - (τ : ℂ) ^ 2) ≠ 0 := by
    have : (1 - τ ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  have hL_eq (w : ℂ) :
      ((1 + (τ : ℂ)) * lineDeriv ℝ (ψ : ℂ → ℝ) w 1 +
        Complex.I * (1 - (τ : ℂ)) * lineDeriv ℝ (ψ : ℂ → ℝ) w Complex.I) * f w =
      (1 - (τ : ℂ) ^ 2) * (lineDeriv ℝ (χ : ℂ → ℝ) (L w) 1 • f_tilde (L w) +
        Complex.I • (lineDeriv ℝ (χ : ℂ → ℝ) (L w) Complex.I • f_tilde (L w))) := by
    rw [hline 1 (1 - τ) hL1 w, hline Complex.I (1 + τ) hLI w,
      show f w = f_tilde (L w) by simp [f_tilde]]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]; ring
  have hR_eq (w : ℂ) : (ψ w : ℂ) * g w =
      (1 - (τ : ℂ) ^ 2) * ((χ (L w) : ℝ) • h_tilde (L w)) := by
    have hg : g w = (1 - (τ : ℂ) ^ 2) * h_tilde (L w) := by
      dsimp [h_tilde]; simp only [ContinuousLinearEquiv.symm_apply_apply]; push_cast
      rw [← mul_assoc, mul_inv_cancel₀ hτ2_ne, one_mul]
    have hψw : ψ w = χ (L w) := rfl; rw [hψw, hg, Complex.real_smul]; ring
  have hlim_ψ := hlim ψ
  simp_rw [hL_eq, hR_eq] at hlim_ψ
  rw [integral_const_mul, integral_const_mul,
    mul_left_comm (-(2 : ℂ)) (1 - (τ : ℂ) ^ 2)] at hlim_ψ
  have hcancel := mul_left_cancel₀ hτ2_ne hlim_ψ
  have hmap : Measure.map L volume =
      ENNReal.ofReal |(LinearMap.det (L : ℂ →ₗ[ℝ] ℂ))⁻¹| • (volume : Measure ℂ) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (LinearEquiv.isUnit_det' _).ne_zero
  have hcov1 := integral_map_equiv (μ := volume) L.toHomeomorph.toMeasurableEquiv fun y ↦
    lineDeriv ℝ (χ : ℂ → ℝ) y 1 • f_tilde y +
      Complex.I • (lineDeriv ℝ (χ : ℂ → ℝ) y Complex.I • f_tilde y)
  have hcov2 := integral_map_equiv (μ := volume) L.toHomeomorph.toMeasurableEquiv
    fun y ↦ (χ y : ℝ) • h_tilde y
  simp only [Homeomorph.toMeasurableEquiv_coe,
    ContinuousLinearEquiv.coe_toHomeomorph] at hcov1 hcov2
  rw [← hcov1, ← hcov2, hmap, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul, Complex.real_smul, abs_inv] at hcancel
  have hdet_ne : (((|LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)| : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (abs_pos.mpr (LinearEquiv.isUnit_det' _).ne_zero).ne')
  have hcancel' := mul_left_cancel₀ hdet_ne (by
    calc _ = ((|LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)| : ℝ) : ℂ)⁻¹ *
        ∫ x, lineDeriv ℝ (χ : ℂ → ℝ) x 1 • f_tilde x +
          Complex.I • lineDeriv ℝ (χ : ℂ → ℝ) x Complex.I • f_tilde x := rfl
      _ = -(2 : ℂ) * (((|LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)| : ℝ) : ℂ)⁻¹ *
          ∫ x, (χ x : ℝ) • h_tilde x) := by simpa [smul_eq_mul] using hcancel
      _ = ((|LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)| : ℝ) : ℂ)⁻¹ *
          (-(2 : ℂ) * ∫ x, (χ x : ℝ) • h_tilde x) := by ring)
  have hi1 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn (μ := volume)
    (hf_cont.locallyIntegrableOn U.isOpen.measurableSet) χ 1
  have hiI := (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn (μ := volume)
    (hf_cont.locallyIntegrableOn U.isOpen.measurableSet) χ Complex.I).const_mul Complex.I
  simp only [Complex.real_smul, smul_eq_mul, neg_mul] at hcancel' hi1 hiI ⊢
  rw [integral_add hi1 hiI, integral_const_mul] at hcancel'
  exact hcancel'

private theorem contDiffOn_of_hasWeakConjWirtingerDerivOn_smooth
    {U : TopologicalSpace.Opens ℂ} {w₀ : ℂ} (hw₀ : w₀ ∈ (U : Set ℂ))
    {f_tilde h_tilde : ℂ → ℂ} (hf_cont : ContinuousOn f_tilde U) (hh_smooth : ContDiff ℝ ∞ h_tilde)
    (hweak : TauCeti.HasWeakConjWirtingerDerivOn volume U f_tilde h_tilde) :
    ∃ V : Set ℂ, IsOpen V ∧ w₀ ∈ V ∧ ContDiffOn ℝ ∞ f_tilde V := by
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hw₀)
  let χ₀ : ContDiffBump w₀ := ⟨r₁ / 2, r₁, half_pos hr₁, half_lt_self hr₁⟩
  let h_cut : ℂ → ℂ := fun y ↦ χ₀ y • h_tilde y
  let P : ℂ → ℂ := TauCeti.cauchyTransform h_cut
  have hP_smooth : ContDiff ℝ ∞ P := (χ₀.hasCompactSupport.smul_right).contDiff_cauchyTransform
    (χ₀.contDiff.smul hh_smooth)
  have hP_dbar : ∀ w, TauCeti.conjWirtingerDeriv P w 1 = h_cut w :=
    (χ₀.hasCompactSupport.smul_right).conjWirtingerDeriv_cauchyTransform
      ((χ₀.contDiff.smul hh_smooth).of_le (by simp))
  let V : TopologicalSpace.Opens ℂ := ⟨ball w₀ (r₁ / 2), isOpen_ball⟩
  have hVU : V ≤ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (half_le_self hr₁.le))).trans hr₁U
  have hP_weak : TauCeti.HasWeakConjWirtingerDerivOn volume V P h_tilde := by
    refine (TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume) (Ω := V)
      (hP_smooth.of_le (by simp)).contDiffOn).congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    rw [hP_dbar y]; simp [h_cut, χ₀.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hdiff_hol : DifferentiableOn ℂ (f_tilde - P) V :=
    (((hweak.mono hVU).sub hP_weak).congr_ae_deriv (ae_of_all _ fun _ ↦ by simp)).differentiableOn
      ((hf_cont.mono hVU).sub hP_smooth.continuous.continuousOn)
  exact ⟨V, isOpen_ball, mem_ball_self (half_pos hr₁), by
    simpa [sub_add_cancel] using ((hdiff_hol.contDiffOn isOpen_ball).restrict_scalars ℝ).add
      hP_smooth.contDiffOn⟩

private theorem distributional_limit_on_ball {τ : ℝ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    {Ω : Set ℂ} (hb4R : ball z₀ (4 * R) ⊆ Ω) {f f₀ g : ℂ → ℂ} {u g_n : ℕ → ℂ → ℂ}
    (hfc : ContinuousOn f Ω) (hf₀_eq : EqOn f₀ f (ball z₀ (4 * R)))
    (hu_smooth : ∀ n, ContDiff ℝ ∞ (u n)) (hg_smooth : ContDiff ℝ ∞ g)
    (hg_n_smooth : ∀ n, ContDiff ℝ ∞ (g_n n))
    (hg_n_eq : ∀ n w, g_n n w =
      TauCeti.conjWirtingerDeriv (u n) w 1 + (τ : ℂ) * TauCeti.wirtingerDeriv (u n) w 1)
    (hu_unif : TendstoUniformlyOn u f₀ atTop (ball z₀ (2 * R)))
    (hg_unif : TendstoUniformlyOn g_n g atTop (ball z₀ R))
    (ψ : 𝓓(⟨ball z₀ R, isOpen_ball⟩, ℝ)) :
    ∫ w, ((1 + (τ : ℂ)) * lineDeriv ℝ (ψ : ℂ → ℝ) w 1 +
      Complex.I * (1 - (τ : ℂ)) * lineDeriv ℝ (ψ : ℂ → ℝ) w Complex.I) * f w =
      -(2 : ℂ) * ∫ w, (ψ w : ℂ) * g w := by
  let ψℂ : ℂ → ℂ := fun w ↦ (ψ w : ℂ)
  have hψℂ_smooth : ContDiff ℝ ∞ ψℂ := Complex.ofRealCLM.contDiff.comp ψ.contDiff
  have hψ_fderiv (w v : ℂ) : fderiv ℝ ψℂ w v = Complex.ofReal (lineDeriv ℝ (ψ : ℂ → ℝ) w v) := by
    have hcomp := Complex.ofRealCLM.hasFDerivAt.comp w
      (ψ.contDiff.differentiable (by simp) w).hasFDerivAt
    change fderiv ℝ (Complex.ofRealCLM ∘ ψ) w v = _
    rw [hcomp.fderiv, (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv]; simp
  let M : ℂ → ℂ := fun w ↦ (1 + (τ : ℂ)) * lineDeriv ℝ (ψ : ℂ → ℝ) w 1 +
    Complex.I * (1 - (τ : ℂ)) * lineDeriv ℝ (ψ : ℂ → ℝ) w Complex.I
  have hM_eq (w : ℂ) : M w = 2 * (TauCeti.conjWirtingerDeriv ψℂ w 1 +
      (τ : ℂ) * TauCeti.wirtingerDeriv ψℂ w 1) := by
    rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, hψ_fderiv]; dsimp [M]; ring
  have hM_cont : Continuous M := by
    have hld (v : ℂ) : (fun w ↦ lineDeriv ℝ (ψ : ℂ → ℝ) w v) = fun w ↦ fderiv ℝ (ψ : ℂ → ℝ) w v :=
      funext fun w ↦ (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv
    have h1 := (ψ.contDiff.continuous_fderiv (by simp)).clm_apply (continuous_const (y := (1 : ℂ)))
    have hI :=
      (ψ.contDiff.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Complex.I))
    rw [← hld 1] at h1; rw [← hld Complex.I] at hI
    exact (continuous_const.mul (Complex.ofRealCLM.continuous.comp h1)).add
      (continuous_const.mul (Complex.ofRealCLM.continuous.comp hI))
  have hM_supp : tsupport M ⊆ tsupport (ψ : ℂ → ℝ) := by
    refine closure_minimal (fun w hw ↦ ?_) (isClosed_tsupport _); by_contra hnot
    have hD : fderiv ℝ (ψ : ℂ → ℝ) w = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]; simp
    exact hw (by simp [M, (ψ.contDiff.differentiable (by simp) w).lineDeriv_eq_fderiv, hD])
  have hIBP (n : ℕ) : ∫ w, M w * u n w = -(2 : ℂ) * ∫ w, (ψ w : ℂ) * g_n n w := by
    have h0 := integral_mul_dbar_add_tau_dz_eq τ ((hu_smooth n).of_le (by simp))
      (hψℂ_smooth.of_le (by simp)) (ψ.hasCompactSupport.comp_left Complex.ofReal_zero)
    have hL : ∫ w, M w * u n w = 2 * ∫ w, (TauCeti.conjWirtingerDeriv ψℂ w 1 +
        (τ : ℂ) * TauCeti.wirtingerDeriv ψℂ w 1) * u n w := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only; rw [hM_eq w]; ring
    have hR : ∫ w, ψℂ w * (TauCeti.conjWirtingerDeriv (u n) w 1 +
        (τ : ℂ) * TauCeti.wirtingerDeriv (u n) w 1) = ∫ w, (ψ w : ℂ) * g_n n w :=
      integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only [ψℂ]; rw [hg_n_eq])
    have h0' : ∫ w, (TauCeti.conjWirtingerDeriv ψℂ w 1 +
          (τ : ℂ) * TauCeti.wirtingerDeriv ψℂ w 1) * u n w =
        -∫ w, ψℂ w * (TauCeti.conjWirtingerDeriv (u n) w 1 +
          (τ : ℂ) * TauCeti.wirtingerDeriv (u n) w 1) := by
      calc _ = -(-∫ w, (TauCeti.conjWirtingerDeriv ψℂ w 1 +
              (τ : ℂ) * TauCeti.wirtingerDeriv ψℂ w 1) * u n w) := (neg_neg _).symm
        _ = _ := by rw [← h0]
    rw [hL, h0', hR]; ring
  have hf₀_on : ContinuousOn f₀ (ball z₀ R) :=
    (hfc.mono ((ball_subset_ball (by linarith)).trans hb4R)).congr
      (fun w hw ↦ hf₀_eq (ball_subset_ball (by linarith) hw))
  have htL := tendsto_integral_mul_of_tendstoUniformlyOn isOpen_ball ψ.hasCompactSupport.isCompact
    ψ.tsupport_subset hM_cont hM_supp hf₀_on (fun n ↦ (hu_smooth n).continuous.continuousOn)
    (hu_unif.mono (ball_subset_ball (by linarith)))
  have htR : Tendsto (fun n ↦ -(2 : ℂ) * ∫ w, (ψ w : ℂ) * g_n n w) atTop
      (𝓝 (-(2 : ℂ) * ∫ w, (ψ w : ℂ) * g w)) :=
    (tendsto_const_nhds (x := -(2 : ℂ))).mul (tendsto_integral_mul_of_tendstoUniformlyOn
      isOpen_ball ψ.hasCompactSupport.isCompact ψ.tsupport_subset hψℂ_smooth.continuous
      (tsupport_comp_subset Complex.ofRealCLM.map_zero (ψ : ℂ → ℝ))
      hg_smooth.continuous.continuousOn (fun n ↦ (hg_n_smooth n).continuous.continuousOn) hg_unif)
  have heq_lim := tendsto_nhds_unique (htL.congr hIBP) htR
  have hMf : ∫ w, M w * f₀ w = ∫ w, M w * f w := by
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
    by_cases hw : w ∈ tsupport (ψ : ℂ → ℝ)
    · rw [hf₀_eq (ball_subset_ball (by linarith) (ψ.tsupport_subset hw))]
    · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hM_supp h))]
  rwa [← hMf]

private theorem continuousOn_perturbationEllipticOp {τ : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hsmooth : ContDiffOn ℝ ∞ f Ω) :
    ContinuousOn (perturbationEllipticOp τ f) Ω := by
  have hdb : ContDiffOn ℝ 1 (fun w ↦ TauCeti.conjWirtingerDeriv f w 1) Ω := by
    rw [show (fun w ↦ TauCeti.conjWirtingerDeriv f w 1) = dirComb Complex.I f from
      funext fun w ↦ (dirComb_I f w).symm]
    exact contDiffOn_dirComb Complex.I hΩ (m := 1) (by simp) hsmooth
  have hdz : ContDiffOn ℝ 1 (fun w ↦ TauCeti.wirtingerDeriv f w 1) Ω := by
    rw [show (fun w ↦ TauCeti.wirtingerDeriv f w 1) = dirComb (-Complex.I) f from
      funext fun w ↦ (dirComb_neg_I f w).symm]
    exact contDiffOn_dirComb (-Complex.I) hΩ (m := 1) (by simp) hsmooth
  have h1 : ContinuousOn (fun w ↦ TauCeti.wirtingerDeriv
      (fun y ↦ TauCeti.conjWirtingerDeriv f y 1) w 1) Ω := by
    rw [show (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ TauCeti.conjWirtingerDeriv f y 1) w 1) =
        dirComb (-Complex.I) (fun y ↦ TauCeti.conjWirtingerDeriv f y 1) from
      funext fun w ↦ (dirComb_neg_I _ w).symm]
    exact (contDiffOn_dirComb (-Complex.I) hΩ (m := 0) (by simp) hdb).continuousOn
  have h2 : ContinuousOn (fun w ↦ TauCeti.wirtingerDeriv
      (fun y ↦ TauCeti.wirtingerDeriv f y 1) w 1) Ω := by
    rw [show (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ TauCeti.wirtingerDeriv f y 1) w 1) =
        dirComb (-Complex.I) (fun y ↦ TauCeti.wirtingerDeriv f y 1) from
      funext fun w ↦ (dirComb_neg_I _ w).symm]
    exact (contDiffOn_dirComb (-Complex.I) hΩ (m := 0) (by simp) hdz).continuousOn
  exact h1.add (continuousOn_const.mul h2)

/-- **Weyl's lemma for `perturbationEllipticOp τ`**: if `Ω ⊆ ℂ` is open, `0 ≤ τ < 1`,
`f : ℂ → ℂ` is continuous on `Ω`, and `f` is a distributional solution of
`perturbationEllipticOp τ f = 0` on `Ω`, then `f` is `C^∞` on `Ω` and a classical solution. -/
theorem contDiffOn_and_isClassicalEllipticSol_of_isDistributionalEllipticSol {τ : ℝ} {f : ℂ → ℂ}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hfc : ContinuousOn f Ω)
    (hf : IsDistributionalEllipticSol τ f Ω) :
    ContDiffOn ℝ ∞ f Ω ∧ IsClassicalEllipticSol τ f Ω := by
  have hsmooth : ContDiffOn ℝ ∞ f Ω := by
    refine contDiffOn_of_locally_contDiffOn fun z₀ hz₀ ↦ ?_
    obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz₀)
    set R := r / 4; have hR : 0 < R := by positivity
    have h4R : closedBall z₀ (4 * R) ⊆ Ω := by
      simpa [R, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hrΩ
    have hb4R : ball z₀ (4 * R) ⊆ Ω := ball_subset_closedBall.trans h4R
    let f₀ : ℂ → ℂ := (ball z₀ (4 * R)).indicator f
    have hf₀_int : Integrable f₀ := ((hfc.mono h4R).integrableOn_compact
      (isCompact_closedBall z₀ (4 * R))).mono_set ball_subset_closedBall |>.integrable_indicator
      measurableSet_ball
    let ρ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking hR
    have hρ_le (n : ℕ) : (ρ n).rOut ≤ R := by
      simp only [ρ, ContDiffBump.rOut_shrinking]
      exact div_le_self hR.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    let u : ℕ → ℂ → ℂ :=
      fun n ↦ f₀ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (ρ n).normed volume
    have hu_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
      ((ρ n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ).flip hf₀_int.locallyIntegrable
        ((ρ n).contDiff_normed (μ := volume))
    let g_n : ℕ → ℂ → ℂ := fun n z ↦
      TauCeti.conjWirtingerDeriv (u n) z 1 + (τ : ℂ) * TauCeti.wirtingerDeriv (u n) z 1
    have hg_n_smooth (n : ℕ) : ContDiff ℝ ∞ (g_n n) := by
      dsimp only [g_n]; simp_rw [← dirComb_I, ← dirComb_neg_I]
      exact (contDiff_dirComb Complex.I (m := ∞) le_rfl (hu_smooth n)).add
        (contDiff_const.mul (contDiff_dirComb (-Complex.I) (m := ∞) le_rfl (hu_smooth n)))
    let K_R : ℂ → ℂ := fun y ↦
      TauCeti.conjWirtingerDeriv (fun t ↦ (radialBump R t : ℂ)) y 1 +
        (τ : ℂ) * TauCeti.wirtingerDeriv (fun t ↦ (radialBump R t : ℂ)) y 1
    have hK_smooth : ContDiff ℝ ∞ K_R := by
      dsimp only [K_R]; simp_rw [← dirComb_I, ← dirComb_neg_I]
      exact (contDiff_dirComb Complex.I (m := ∞) le_rfl
          (Complex.ofRealCLM.contDiff.comp (contDiff_radialBump R))).add
        (contDiff_const.mul (contDiff_dirComb (-Complex.I) (m := ∞) le_rfl
          (Complex.ofRealCLM.contDiff.comp (contDiff_radialBump R))))
    have hK_supp : tsupport K_R ⊆ closedBall 0 R := closure_minimal (fun y hy ↦ by
      by_contra hyB
      have h0 : (fun t ↦ (radialBump R t : ℂ)) =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hyB] with t ht
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at ht
        simp [radialBump_eq_zero hR ht.le]
      have hD : fderiv ℝ (fun t ↦ (radialBump R t : ℂ)) y = 0 := by rw [h0.fderiv_eq]; simp
      exact hy (by dsimp [K_R]; rw [TauCeti.conjWirtingerDeriv_apply,
        TauCeti.wirtingerDeriv_apply, hD]; simp)) isClosed_closedBall
    have hK_cpt : HasCompactSupport K_R :=
      (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) hK_supp
    let g : ℂ → ℂ := f₀ ⋆[(ContinuousLinearMap.mul ℝ ℂ).flip, volume] K_R
    have hg_smooth : ContDiff ℝ ∞ g :=
      hK_cpt.contDiff_convolution_right _ hf₀_int.locallyIntegrable hK_smooth
    have hu_unif : TendstoUniformlyOn u f₀ atTop (ball z₀ (2 * R)) := by
      simpa [u, f₀, show (4 * R) / 2 = 2 * R by ring] using
        ContDiffBump.tendstoUniformlyOn_convolution_indicator_ball (by positivity : 0 < 4 * R)
          (hfc.mono hb4R) (ContDiffBump.tendsto_rOut_shrinking hR)
    have hg_unif : TendstoUniformlyOn g_n g atTop (ball z₀ R) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      set CK := ∫ y, ‖K_R y‖; have hCK : 0 ≤ CK := integral_nonneg fun _ ↦ norm_nonneg _
      set δ := ε / (2 * (CK + 1)); have hδ : 0 < δ := by positivity
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu_unif δ hδ] with n hn z hz
      have hgn_eq : g_n n z = ∫ w, K_R (z - w) * u n w :=
        mollify_grad_eq_conv_kernel τ hR hz (hu_smooth n) fun w hw ↦
          perturbationEllipticOp_mollify_eq_zero hb4R hf₀_int
            (fun y hy ↦ indicator_of_mem hy f) hf (ρ n) (hρ_le n) hw
      have hKint (h : ℂ → ℂ) (hh : Integrable h) : Integrable (fun w ↦ K_R (z - w) * h w) := by
        obtain ⟨C, hC⟩ := (hK_smooth.continuous.comp
          (continuous_const.sub continuous_id)).norm.bddAbove_range_of_hasCompactSupport
          (hK_cpt.comp_homeomorph (Homeomorph.subLeft z)).norm
        exact (hh.norm.const_mul C).mono' ((hK_smooth.continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hh.aestronglyMeasurable)
          (ae_of_all _ fun w ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC ⟨w, rfl⟩) (norm_nonneg _))
      have hu_int : Integrable (u n) :=
        (hf₀_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ).flip
          ((ρ n).integrable_normed (μ := volume))).congr (ae_of_all _ fun _ ↦ rfl)
      have hdiff_eq : g_n n z - g z = ∫ w, K_R (z - w) * (u n w - f₀ w) := by
        rw [hgn_eq]
        simp only [g, convolution_def, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.mul_apply']
        rw [← integral_sub (hKint (u n) hu_int) (hKint f₀ hf₀_int)]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [dist_comm, dist_eq_norm, hdiff_eq]
      refine (norm_integral_sub_mul_le (ε := δ) hK_smooth.continuous hK_supp hz fun w hw ↦
        ?_).trans_lt ?_
      · rw [← dist_eq_norm, dist_comm]; exact (hn w hw).le
      · calc δ * CK < δ * (CK + 1) := mul_lt_mul_of_pos_left (lt_add_one CK) hδ
          _ = ε / 2 := by dsimp [δ]; field_simp
          _ < ε := half_lt_self hε
    have hweak := hasWeakConjWirtingerDerivOn_beltrami_pullback hτ0 hτ1
      ((ball_subset_ball (by linarith)).trans hb4R) hfc hg_smooth.continuous
      (distributional_limit_on_ball hR hb4R hfc (fun _ hw ↦ indicator_of_mem hw f) hu_smooth
        hg_smooth hg_n_smooth (fun _ _ ↦ rfl) hu_unif hg_unif)
    have hτsq : Complex.normSq (-τ : ℂ) ≠ 1 := by
      rw [Complex.normSq_neg, Complex.normSq_ofReal]; nlinarith
    let L := TauCeti.Beltrami.linearEquiv (-τ : ℂ) hτsq
    obtain ⟨V', hV'_open, hLz_V', hf_V'⟩ := contDiffOn_of_hasWeakConjWirtingerDerivOn_smooth
      (mem_image_of_mem L (mem_ball_self hR))
      ((hfc.mono ((ball_subset_ball (by linarith)).trans hb4R)).comp
        L.symm.continuous.continuousOn fun y hy ↦ by
          rcases hy with ⟨w, hw, heq⟩; rw [← heq, L.symm_apply_apply]; exact hw)
      (contDiff_const.mul (hg_smooth.comp L.symm.contDiff)) hweak
    exact ⟨L ⁻¹' V', hV'_open.preimage L.continuous, hLz_V',
      ((hf_V'.comp L.contDiff.contDiffOn (mapsTo_preimage L V')).congr
        fun _ _ ↦ by simp [Function.comp_def]).mono inter_subset_right⟩
  have hOp_cont := continuousOn_perturbationEllipticOp (τ := τ) hΩ hsmooth
  have hsol_ae : ∀ᵐ z ∂volume, z ∈ Ω → perturbationEllipticOp τ f z = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hOp_cont.locallyIntegrableOn hΩ.measurableSet) fun φ hφ hφc hφΩ ↦ ?_
    let φℂ : ℂ → ℂ := fun w ↦ (φ w : ℂ)
    have hφℂ_s : ContDiff ℝ 2 φℂ := (Complex.ofRealCLM.contDiff.comp hφ).of_le (by simp)
    have hφℂ_c : HasCompactSupport φℂ := hφc.comp_left Complex.ofReal_zero
    have hφℂ_Ω : tsupport φℂ ⊆ Ω := (tsupport_comp_subset Complex.ofRealCLM.map_zero φ).trans hφΩ
    have hibp := integral_mul_perturbationEllipticOp_on_open (τ := τ) hΩ
      (hsmooth.of_le (by simp)) hφℂ_s hφℂ_c hφℂ_Ω
    rw [hf.2 φℂ hφℂ_s hφℂ_c hφℂ_Ω] at hibp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)
      (f := fun w ↦ φ w • perturbationEllipticOp τ f w) fun w hw ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hw (hφΩ h))]]
    simpa [φℂ, Complex.real_smul] using hibp
  have hsol : ∀ z ∈ Ω, perturbationEllipticOp τ f z = 0 :=
    Measure.eqOn_open_of_ae_eq
      (by rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]; exact hsol_ae)
      hΩ hOp_cont continuousOn_const
  exact ⟨hsmooth, hsmooth.of_le (by simp), hsol⟩

/-- Equivalence between classical and distributional solutions of `perturbationEllipticOp τ f = 0`
for continuous functions on an open set `Ω`, when `0 ≤ τ < 1`. -/
theorem isClassicalEllipticSol_iff_isDistributionalEllipticSol_of_continuousOn {τ : ℝ}
    {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hfc : ContinuousOn f Ω) :
    IsClassicalEllipticSol τ f Ω ↔ IsDistributionalEllipticSol τ f Ω :=
  ⟨fun h ↦ h.isDistributionalEllipticSol hΩ,
    fun h ↦ (contDiffOn_and_isClassicalEllipticSol_of_isDistributionalEllipticSol
      hΩ hτ0 hτ1 hfc h).2⟩

end Papers.arxiv_2105_13063
