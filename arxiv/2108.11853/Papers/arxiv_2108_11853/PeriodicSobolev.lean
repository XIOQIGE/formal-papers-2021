module

/-
Source paper attribution (adapted work):
  Title: Lower bounds for integration and recovery in L_2
  Authors: Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral
  Source: arXiv:2108.11853v2, https://arxiv.org/abs/2108.11853v2
    (Journal of Complexity 72 (2022), 101662, DOI: 10.1016/j.jco.2022.101662)
  Copyright © 2022 Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: Provided without warranties of any kind; see Section 5 of CC BY 4.0.
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
  Non-endorsement: Nothing herein constitutes or implies endorsement by the original authors.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2108_11853.RecoverySetup
public import TauCeti.Topology.Order.DecreasingRearrangement

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Univariate Periodic Sobolev Reproducing Kernel Hilbert Spaces $H_\gamma$

This module formalizes the univariate $1$-periodic Sobolev reproducing kernel Hilbert space
$H_\gamma$ on $[0, 1]$ over $\mathbb{C}$ parameterized by $\gamma \in \ell_2(\mathbb{Z})$, its
orthonormal Fourier basis and compact embedding into $L_2([0, 1]; \mathbb{C})$, its reproducing
kernel $K(x, y) = \sum_{j \in \mathbb{Z}} \gamma_j^2 e_j(x - y)$, uniform integration error
$e_n(H_\gamma, \mathrm{INT})$, contractive inclusions, and singular value rearrangements.

## Main declarations

* `Papers.arxiv_2108_11853.periodicExp`, `Papers.arxiv_2108_11853.periodicExp_eq_exp`,
  `Papers.arxiv_2108_11853.periodicExp_sub`, `Papers.arxiv_2108_11853.periodicExp_neg_left`
* `Papers.arxiv_2108_11853.iccFourierBasis`, `Papers.arxiv_2108_11853.coeFn_iccFourierBasis`,
  `Papers.arxiv_2108_11853.inner_iccFourierBasis`
* `Papers.arxiv_2108_11853.PeriodicSobolev`, `Papers.arxiv_2108_11853.fourierCoeffSeq`,
  `Papers.arxiv_2108_11853.ofFourierCoeffs`, `Papers.arxiv_2108_11853.periodicSobolevBasis`,
  `Papers.arxiv_2108_11853.norm_sq_periodicSobolev`,
  `Papers.arxiv_2108_11853.norm_sq_periodicSobolev_eq_tsum_int`
* `Papers.arxiv_2108_11853.kernel_periodicSobolev_apply`,
  `Papers.arxiv_2108_11853.isCompactOperator_toLpCLM_periodicSobolev`
* `Papers.arxiv_2108_11853.periodicApproxNumber`, `Papers.arxiv_2108_11853.periodicSamplingNumber`,
  `Papers.arxiv_2108_11853.periodicOneLp`, `Papers.arxiv_2108_11853.periodicIntFunctional`,
  `Papers.arxiv_2108_11853.periodicIntError`,
  `Papers.arxiv_2108_11853.intRepresenter_periodicOneLp_apply`,
  `Papers.arxiv_2108_11853.norm_sq_intRepresenter_periodicOneLp`,
  `Papers.arxiv_2108_11853.sq_periodicIntError_zero`
* `Papers.arxiv_2108_11853.inclusionCLM`, `Papers.arxiv_2108_11853.periodicIntError_mono_of_sq_le`
* `Papers.arxiv_2108_11853.periodicApproxNumber_eq_decreasingRearrangement_abs`,
  `Papers.arxiv_2108_11853.periodicApproxNumber_eq_decreasingRearrangement`,
  `Papers.arxiv_2108_11853.interleaveSeq`,
  `Papers.arxiv_2108_11853.periodicApproxNumber_interleaveSeq`,
  `Papers.arxiv_2108_11853.nonneg_of_symm_antitone`,
  `Papers.arxiv_2108_11853.periodicApproxNumber_of_symm_antitone`

## Source correspondence

* `main.tex` (arXiv:2108.11853v2):
  - Lines 236–263 (`\label{eq:Hsigma1}`, $H_\gamma$, norm, uniform convergence, kernel, and
    singular values): `Papers.arxiv_2108_11853.periodicExp`,
    `Papers.arxiv_2108_11853.iccFourierBasis`, `Papers.arxiv_2108_11853.PeriodicSobolev`,
    `Papers.arxiv_2108_11853.fourierCoeffSeq`, `Papers.arxiv_2108_11853.continuous_periodicSobolev`,
    `Papers.arxiv_2108_11853.apply_zero_eq_apply_one`,
    `Papers.arxiv_2108_11853.fourierCoeffSeq_eq_integral`,
    `Papers.arxiv_2108_11853.norm_sq_periodicSobolev`,
    `Papers.arxiv_2108_11853.kernel_periodicSobolev_apply`,
    `Papers.arxiv_2108_11853.isCompactOperator_toLpCLM_periodicSobolev`,
    `Papers.arxiv_2108_11853.periodicApproxNumber_eq_decreasingRearrangement`.
  - Lines 283–286 and 535–548 ($\mathrm{INT}$, representer $\gamma_0^2 e_0$, initial error):
    `Papers.arxiv_2108_11853.periodicOneLp`, `Papers.arxiv_2108_11853.periodicIntFunctional`,
    `Papers.arxiv_2108_11853.periodicIntError`,
    `Papers.arxiv_2108_11853.intRepresenter_periodicOneLp_apply`,
    `Papers.arxiv_2108_11853.sq_periodicIntError_zero`.
  - Lines 648–651 (contractive inclusion for $\tilde\gamma_\ell^2 \le \gamma_\ell^2$):
    `inclusionCLM`, `periodicIntError_mono_of_sq_le`.
  - Lines 573–575 and 680–686 (interleaved and symmetric antitone weight sequences):
    `Papers.arxiv_2108_11853.interleaveSeq`,
    `Papers.arxiv_2108_11853.periodicApproxNumber_interleaveSeq`,
    `Papers.arxiv_2108_11853.nonneg_of_symm_antitone`,
    `Papers.arxiv_2108_11853.periodicApproxNumber_of_symm_antitone`.

## Formalization notes

* In `main.tex` lines 249–250, the norm of $f = \sum_{j \in \mathbb{Z}} \alpha_j e_j$ is written
  with $\alpha_j^2 / \gamma_j^2$; for complex coefficients $\alpha_j \in \mathbb{C}$ the Hilbert
  norm uses $\|\alpha_j\|^2 / \gamma_j^2$, formalized in
  `Papers.arxiv_2108_11853.norm_sq_periodicSobolev`.
-/

public section

namespace Papers.arxiv_2108_11853

open Filter MeasureTheory ContinuousLinearMap InnerProductSpace _root_.RKHS
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal Topology lp unitInterval

/-! ### 1. Positive-sign 1-periodic exponential modes -/

/-- Univariate `1`-periodic complex exponential mode `e_j(x) = e^{2π i j x}` (`j : ℤ`, `x : ℝ`). -/
noncomputable def periodicExp (j : ℤ) (x : ℝ) : ℂ :=
  fourier (T := (1 : ℝ)) j (x : AddCircle (1 : ℝ))
/-- Unfolding equation for `Papers.arxiv_2108_11853.periodicExp`. -/
theorem periodicExp_def (j : ℤ) (x : ℝ) :
    periodicExp j x = fourier (T := (1 : ℝ)) j (x : AddCircle (1 : ℝ)) := by rfl

/-- Exponential formula `periodicExp j x = exp (2 * π * I * j * x)`. -/
theorem periodicExp_eq_exp (j : ℤ) (x : ℝ) :
    periodicExp j x = Complex.exp (2 * Real.pi * Complex.I * j * x) := by
  rw [periodicExp_def, fourier_coe_apply, Complex.ofReal_one, div_one]

@[simp] theorem periodicExp_zero_left (x : ℝ) : periodicExp 0 x = 1 := by simp [periodicExp_def]
@[simp] theorem periodicExp_zero_right (j : ℤ) : periodicExp j 0 = 1 := by
  rw [periodicExp_def, QuotientAddGroup.mk_zero, fourier_eval_zero]
@[simp] theorem periodicExp_one_right (j : ℤ) : periodicExp j 1 = 1 := by
  rw [periodicExp_def, AddCircle.coe_period, fourier_eval_zero]

/-- `periodicExp j` is `1`-periodic on `ℝ`. -/
theorem periodicExp_add_one (j : ℤ) (x : ℝ) : periodicExp j (x + 1) = periodicExp j x := by
  rw [periodicExp_def, periodicExp_def, AddCircle.coe_add_period]

/-- `periodicExp j` converts spatial addition into multiplication. -/
theorem periodicExp_add (j : ℤ) (x y : ℝ) :
    periodicExp j (x + y) = periodicExp j x * periodicExp j y := by
  rw [periodicExp_eq_exp, periodicExp_eq_exp, periodicExp_eq_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Negating the frequency conjugates `periodicExp j x`. -/
theorem periodicExp_neg_left (j : ℤ) (x : ℝ) : periodicExp (-j) x = star (periodicExp j x) := by
  rw [periodicExp_def, fourier_neg, RCLike.star_def, periodicExp_def]
private lemma periodicExp_neg_right (j : ℤ) (x : ℝ) : periodicExp j (-x) = periodicExp (-j) x := by
  rw [periodicExp_def, periodicExp_def, QuotientAddGroup.mk_neg, fourier_apply, fourier_apply,
    smul_neg, neg_smul]

/-- `periodicExp j (x - y)` factors as `periodicExp j x * star (periodicExp j y)`. -/
theorem periodicExp_sub (j : ℤ) (x y : ℝ) :
    periodicExp j (x - y) = periodicExp j x * star (periodicExp j y) := by
  rw [sub_eq_add_neg, periodicExp_add, periodicExp_neg_right, periodicExp_neg_left]

@[simp] theorem norm_periodicExp (j : ℤ) (x : ℝ) : ‖periodicExp j x‖ = 1 := by
  rw [periodicExp_def, fourier_apply, Circle.norm_coe]
/-- For every `j : ℤ`, `periodicExp j` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_periodicExp (j : ℤ) : Continuous (periodicExp j) :=
  (fourier (T := (1 : ℝ)) j).continuous.comp (AddCircle.continuous_mk' 1)

/-! ### 2. Orthonormal Fourier basis on $L_2([0, 1]; \mathbb{C})$ -/

private lemma haarAddCircle_one_eq_volume :
    (@AddCircle.haarAddCircle 1 _) = (volume : Measure (AddCircle (1 : ℝ))) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
private def iccToAddCircle (x : Set.Icc (0 : ℝ) 1) : AddCircle (1 : ℝ) := (x.1 : AddCircle (1 : ℝ))
private noncomputable def addCircleToIcc (z : AddCircle (1 : ℝ)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(AddCircle.equivIoc (1 : ℝ) 0 z).1,
    Set.Ioc_subset_Icc_self (by simpa only [zero_add] using (AddCircle.equivIoc (1 : ℝ) 0 z).2)⟩
private lemma restrict_Ioc_zero_add_one :
    volume.restrict (Set.Ioc (0 : ℝ) (0 + 1)) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [zero_add]; exact Measure.restrict_congr_set Ioc_ae_eq_Icc
private lemma measurePreserving_iccToAddCircle :
    MeasurePreserving iccToAddCircle
      (volume : Measure (Set.Icc (0 : ℝ) 1)) (volume : Measure (AddCircle (1 : ℝ))) :=
  (AddCircle.measurePreserving_mk 1 0).comp
    (restrict_Ioc_zero_add_one.symm ▸ unitInterval.measurePreserving_coe)
private lemma measurePreserving_addCircleToIcc :
    MeasurePreserving addCircleToIcc
      (volume : Measure (AddCircle (1 : ℝ))) (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
  have hmeas_emb := unitInterval.measurableEmbedding_coe
  have hcomp_mp : MeasurePreserving (((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ∘ addCircleToIcc)
      (volume : Measure (AddCircle (1 : ℝ))) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    restrict_Ioc_zero_add_one ▸ (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc (T := 1) (a := 0))
  have hmeas : Measurable addCircleToIcc := hmeas_emb.measurable_comp_iff.mp hcomp_mp.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  have himg := hmeas_emb.measurableSet_image' hs
  have hpre : addCircleToIcc ⁻¹' s =
      (((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ∘ addCircleToIcc) ⁻¹' (Subtype.val '' s) := by
    ext z; simp [Subtype.val_injective.mem_set_image]
  rw [Measure.map_apply hmeas hs, unitInterval.volume_apply, hpre,
    ← Measure.map_apply hcomp_mp.measurable himg, hcomp_mp.map_eq, Measure.restrict_apply himg,
    Set.inter_eq_left.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.2)]
private lemma iccToAddCircle_comp_addCircleToIcc :
    iccToAddCircle ∘ addCircleToIcc =ᶠ[ae (volume : Measure (AddCircle (1 : ℝ)))] id :=
  Eventually.of_forall fun z ↦ (AddCircle.equivIoc (1 : ℝ) 0).left_inv z

/-- Orthonormal Fourier basis `(e_j)_{j ∈ ℤ}` of `L_2([0, 1]; ℂ)`. -/
noncomputable def iccFourierBasis :
    HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1))) :=
  (@fourierBasis 1 _).mapₗᵢ
    ((TauCeti.castLpₗᵢ (𝕜 := ℂ) haarAddCircle_one_eq_volume).trans
      (Lp.compMeasurePreservingₗᵢEquiv ℂ measurePreserving_iccToAddCircle
        measurePreserving_addCircleToIcc iccToAddCircle_comp_addCircleToIcc))

/-- Each `iccFourierBasis j` agrees almost everywhere on `[0, 1]` with `x ↦ periodicExp j x.1`. -/
theorem coeFn_iccFourierBasis (j : ℤ) :
    (iccFourierBasis j : Set.Icc (0 : ℝ) 1 → ℂ) =ᶠ[ae volume] fun x ↦ periodicExp j x.1 := by
  rw [iccFourierBasis, HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.trans_apply]
  set u := TauCeti.castLpₗᵢ (𝕜 := ℂ) haarAddCircle_one_eq_volume (@fourierBasis 1 _ j)
  have hu_ae : (u : AddCircle (1 : ℝ) → ℂ) =ᶠ[ae (volume : Measure (AddCircle (1 : ℝ)))]
      fourier (T := (1 : ℝ)) j := by
    let f₀ : AddCircle (1 : ℝ) → ℂ := (@fourierBasis 1 _ j : AddCircle (1 : ℝ) → ℂ)
    have h1 : ∀ᵐ z ∂(@AddCircle.haarAddCircle 1 _), f₀ z = fourier (T := (1 : ℝ)) j z := by
      dsimp only [f₀]; rw [coe_fourierBasis]; exact coeFn_fourierLp 2 j
    have hcast := TauCeti.coeFn_castLpₗᵢ (𝕜 := ℂ) haarAddCircle_one_eq_volume (@fourierBasis 1 _ j)
    rw [haarAddCircle_one_eq_volume] at h1
    filter_upwards [h1] with z hz using (hcast z).trans hz
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ measurePreserving_iccToAddCircle
    measurePreserving_addCircleToIcc iccToAddCircle_comp_addCircleToIcc u,
    measurePreserving_iccToAddCircle.quasiMeasurePreserving.ae_eq_comp hu_ae] with _ hx1 hx2
    using hx1.trans hx2

/-- Inner product against `iccFourierBasis j` computes the `j`-th Fourier integral on `[0, 1]`. -/
theorem inner_iccFourierBasis (j : ℤ) (g : Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1))) :
    ⟪iccFourierBasis j, g⟫_ℂ = ∫ x : Set.Icc (0 : ℝ) 1, star (periodicExp j x.1) * g x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_iccFourierBasis j] with x hx
  rw [hx, RCLike.inner_apply, RCLike.star_def, mul_comm]
private lemma integral_periodicExp_mul_star (k j : ℤ) :
    (∫ x : Set.Icc (0 : ℝ) 1, periodicExp k x.1 * star (periodicExp j x.1)) =
      if j = k then 1 else 0 := by
  rw [← orthonormal_iff_ite.mp iccFourierBasis.orthonormal j k, inner_iccFourierBasis]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_iccFourierBasis k] with x hx using by rw [hx, mul_comm]

/-! ### 3. Periodic Sobolev RKHS `PeriodicSobolev γ` -/

/-- Univariate `1`-periodic Sobolev reproducing kernel Hilbert space `H_γ` on `[0, 1]`,
parameterized by `γ : lp (fun _ : ℤ ↦ ℝ) 2` via normalized nonzero-mode coordinates in `ℓ²`. -/
structure PeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) where
  /-- Normalized coordinates `(α_j / γ_j)` indexed by `{j : ℤ // γ j ≠ 0}`. -/
  coord : lp (fun _ : {j : ℤ // γ j ≠ 0} ↦ ℂ) 2

private lemma coord_injective (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    Function.Injective (PeriodicSobolev.coord (γ := γ)) := by rintro ⟨_⟩ ⟨_⟩ h; congr

/-- Additive group structure on `PeriodicSobolev γ` acting coordinatewise on `coord`. -/
noncomputable instance instAddCommGroupPeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    AddCommGroup (PeriodicSobolev γ) where
  zero := ⟨0⟩; add f g := ⟨f.coord + g.coord⟩; neg f := ⟨-f.coord⟩; sub f g := ⟨f.coord - g.coord⟩
  nsmul n f := ⟨n • f.coord⟩; zsmul n f := ⟨n • f.coord⟩
  add_assoc _ _ _ := by exact coord_injective γ (add_assoc _ _ _)
  zero_add _ := by exact coord_injective γ (zero_add _)
  add_zero _ := by exact coord_injective γ (add_zero _)
  nsmul_zero _ := by exact coord_injective γ (zero_smul ℕ _)
  nsmul_succ n f := by exact coord_injective γ (succ_nsmul f.coord n)
  sub_eq_add_neg _ _ := by exact coord_injective γ (sub_eq_add_neg _ _)
  zsmul_zero' _ := by exact coord_injective γ (zero_smul ℤ _)
  zsmul_succ' n f := by exact coord_injective γ (SubNegMonoid.zsmul_succ' n f.coord)
  zsmul_neg' n f := by exact coord_injective γ (SubNegMonoid.zsmul_neg' n f.coord)
  neg_add_cancel _ := by exact coord_injective γ (neg_add_cancel _)
  add_comm _ _ := by exact coord_injective γ (add_comm _ _)

/-- Complex module structure on `PeriodicSobolev γ` acting coordinatewise on `coord`. -/
noncomputable instance instModulePeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    Module ℂ (PeriodicSobolev γ) where
  smul c f := ⟨c • f.coord⟩
  one_smul _ := by exact coord_injective γ (one_smul ℂ _)
  mul_smul _ _ _ := by exact coord_injective γ (mul_smul _ _ _)
  smul_zero _ := by exact coord_injective γ (smul_zero _)
  smul_add _ _ _ := by exact coord_injective γ (smul_add _ _ _)
  add_smul _ _ _ := by exact coord_injective γ (add_smul _ _ _)
  zero_smul _ := by exact coord_injective γ (zero_smul ℂ _)

/-- Linear equivalence between `PeriodicSobolev γ` and its `ℓ²` coordinate space. -/
noncomputable def PeriodicSobolev.coordLinearEquiv (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    PeriodicSobolev γ ≃ₗ[ℂ] lp (fun _ : {j : ℤ // γ j ≠ 0} ↦ ℂ) 2 :=
  { toFun := PeriodicSobolev.coord, invFun := PeriodicSobolev.mk, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Normed group structure on `PeriodicSobolev γ` induced by `coordLinearEquiv`. -/
noncomputable instance instNormedAddCommGroupPeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    NormedAddCommGroup (PeriodicSobolev γ) :=
  NormedAddCommGroup.induced _ _
    (PeriodicSobolev.coordLinearEquiv γ) (PeriodicSobolev.coordLinearEquiv γ).injective
/-- Complex normed space structure on `PeriodicSobolev γ` induced by `coordLinearEquiv`. -/
noncomputable instance instNormedSpacePeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    NormedSpace ℂ (PeriodicSobolev γ) :=
  NormedSpace.induced ℂ _ _ (PeriodicSobolev.coordLinearEquiv γ)
/-- Complex inner product space structure on `PeriodicSobolev γ` induced by `coordLinearEquiv`. -/
noncomputable instance instInnerProductSpacePeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    InnerProductSpace ℂ (PeriodicSobolev γ) :=
  InnerProductSpace.induced (PeriodicSobolev.coordLinearEquiv γ)

private noncomputable def coordEquivₗᵢ (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    PeriodicSobolev γ ≃ₗᵢ[ℂ] lp (fun _ : {j : ℤ // γ j ≠ 0} ↦ ℂ) 2 :=
  { PeriodicSobolev.coordLinearEquiv γ with norm_map' := fun _ ↦ rfl }
@[simp] private lemma coord_zero {γ : lp (fun _ : ℤ ↦ ℝ) 2} :
    (0 : PeriodicSobolev γ).coord = 0 := by rfl
@[simp] private lemma coord_add {γ : lp (fun _ : ℤ ↦ ℝ) 2} (f g : PeriodicSobolev γ) :
    (f + g).coord = f.coord + g.coord := by rfl
@[simp] private lemma coord_smul {γ : lp (fun _ : ℤ ↦ ℝ) 2} (c : ℂ) (f : PeriodicSobolev γ) :
    (c • f).coord = c • f.coord := by rfl
private lemma norm_coord {γ : lp (fun _ : ℤ ↦ ℝ) 2} (f : PeriodicSobolev γ) :
    ‖f.coord‖ = ‖f‖ := by rfl

/-- `PeriodicSobolev γ` is a complete Hilbert space. -/
instance instCompleteSpacePeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    CompleteSpace (PeriodicSobolev γ) :=
  (coordEquivₗᵢ γ).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- `PeriodicSobolev γ` is separable, hence second-countable. -/
instance instSecondCountableTopologyPeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    SecondCountableTopology (PeriodicSobolev γ) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : {j : ℤ // γ j ≠ 0} ↦ ℂ) 2) :=
    lp.separableSpace (p := 2) (by norm_num)
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set (PeriodicSobolev γ)) := by
    rw [← (coordEquivₗᵢ γ).symm.surjective.range_eq]
    exact TopologicalSpace.isSeparable_range (coordEquivₗᵢ γ).symm.continuous
  have _ := TopologicalSpace.isSeparable_univ_iff.mp hsep
  exact UniformSpace.secondCountable_of_separable (PeriodicSobolev γ)

section FourierSeriesAndRKHS

variable {γ : lp (fun _ : ℤ ↦ ℝ) 2}

private lemma support_subset_gamma_ne_zero {M : Type*} [Zero M] {g : ℤ → M}
    (hg : ∀ j, γ j = 0 → g j = 0) : Function.support g ⊆ {j : ℤ | γ j ≠ 0} :=
  fun j hj h0 ↦ hj (hg j h0)

/-- The `j`-th Fourier coefficient `α_j = coord_j * γ_j` (`0` if `γ_j = 0`) of `f`. -/
noncomputable def fourierCoeffSeq (f : PeriodicSobolev γ) (j : ℤ) : ℂ :=
  if hj : γ j ≠ 0 then f.coord ⟨j, hj⟩ * (γ j : ℂ) else 0
/-- Unfolding equation for `Papers.arxiv_2108_11853.fourierCoeffSeq`. -/
theorem fourierCoeffSeq_def (f : PeriodicSobolev γ) (j : ℤ) :
    fourierCoeffSeq f j = if hj : γ j ≠ 0 then f.coord ⟨j, hj⟩ * (γ j : ℂ) else 0 := by rfl

@[simp] theorem fourierCoeffSeq_zero (j : ℤ) :
    fourierCoeffSeq (0 : PeriodicSobolev γ) j = 0 := by simp [fourierCoeffSeq]
@[simp] theorem fourierCoeffSeq_add (f g : PeriodicSobolev γ) (j : ℤ) :
    fourierCoeffSeq (f + g) j = fourierCoeffSeq f j + fourierCoeffSeq g j := by
  by_cases hj : γ j ≠ 0 <;> simp [fourierCoeffSeq, hj, add_mul]
@[simp] theorem fourierCoeffSeq_smul (c : ℂ) (f : PeriodicSobolev γ) (j : ℤ) :
    fourierCoeffSeq (c • f) j = c * fourierCoeffSeq f j := by
  by_cases hj : γ j ≠ 0 <;> simp [fourierCoeffSeq, hj, mul_assoc]

/-- Whenever `γ j = 0`, `fourierCoeffSeq f j = 0`. -/
theorem fourierCoeffSeq_eq_zero_of_eq_zero (f : PeriodicSobolev γ) {j : ℤ} (hj : γ j = 0) :
    fourierCoeffSeq f j = 0 := by simp [fourierCoeffSeq, hj]
private lemma fourierCoeffSeq_of_ne_zero (f : PeriodicSobolev γ) {j : ℤ} (hj : γ j ≠ 0) :
    fourierCoeffSeq f j = f.coord ⟨j, hj⟩ * (γ j : ℂ) := by simp [fourierCoeffSeq_def, hj]
private noncomputable def gammaSubtypeLp (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    lp (fun _ : {j : ℤ // γ j ≠ 0} ↦ ℝ) 2 :=
  ⟨fun j ↦ γ j.1, (memℓp_gen_iff (by norm_num)).mpr
    (((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp γ)).subtype _)⟩
private lemma gammaSubtypeLp_apply (γ : lp (fun _ : ℤ ↦ ℝ) 2) (j : {j : ℤ // γ j ≠ 0}) :
    gammaSubtypeLp γ j = γ j.1 := by rfl
private lemma norm_gammaSubtypeLp_le (γ : lp (fun _ : ℤ ↦ ℝ) 2) : ‖gammaSubtypeLp γ‖ ≤ ‖γ‖ := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (gammaSubtypeLp γ)
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) γ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, gammaSubtypeLp_apply] at h1 h2
  have hsupp := support_subset_gamma_ne_zero (γ := γ) (g := fun j ↦ ‖γ j‖ ^ 2)
    fun j hj ↦ by simp [hj]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (h1.unique ((hasSum_subtype_iff_of_support_subset hsupp).mpr h2)).le
private lemma support_norm_fourierCoeffSeq_subset (f : PeriodicSobolev γ) :
    Function.support (fun j : ℤ ↦ ‖fourierCoeffSeq f j‖) ⊆ {j : ℤ | γ j ≠ 0} :=
  support_subset_gamma_ne_zero fun _ h0 ↦ by simp [fourierCoeffSeq_eq_zero_of_eq_zero f h0]

/-- The Fourier coefficient norms `j ↦ ‖fourierCoeffSeq f j‖` are summable over `ℤ`. -/
theorem summable_norm_fourierCoeffSeq (f : PeriodicSobolev γ) :
    Summable fun j : ℤ ↦ ‖fourierCoeffSeq f j‖ := by
  have hcs := lp.summable_mul (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two)
    (lp.toNorm f.coord) (lp.toNorm (gammaSubtypeLp γ))
  have hsub : Summable fun j : {j : ℤ // γ j ≠ 0} ↦ ‖fourierCoeffSeq f j.1‖ :=
    hcs.congr fun j ↦ by simp [fourierCoeffSeq, j.2, gammaSubtypeLp_apply]
  exact ((hasSum_subtype_iff_of_support_subset
    (support_norm_fourierCoeffSeq_subset f)).mp hsub.hasSum).summable

/-- The Fourier coefficient sequence `fourierCoeffSeq f` is unconditionally summable in `ℂ`. -/
theorem summable_fourierCoeffSeq (f : PeriodicSobolev γ) : Summable (fourierCoeffSeq f) :=
  .of_norm (summable_norm_fourierCoeffSeq f)

private lemma tsum_norm_fourierCoeffSeq_le (f : PeriodicSobolev γ) :
    ∑' j : ℤ, ‖fourierCoeffSeq f j‖ ≤ ‖γ‖ * ‖f‖ := by
  rw [← tsum_subtype_eq_of_support_subset (support_norm_fourierCoeffSeq_subset f)]
  have hterm (j : {j : ℤ // γ j ≠ 0}) :
      ‖fourierCoeffSeq f j.1‖ = ‖(lp.toNorm f.coord) j‖ * ‖(lp.toNorm (gammaSubtypeLp γ)) j‖ := by
    simp [fourierCoeffSeq, j.2, gammaSubtypeLp_apply]
  simp_rw [hterm]
  calc ∑' j : {j : ℤ // γ j ≠ 0}, ‖(lp.toNorm f.coord) j‖ * ‖(lp.toNorm (gammaSubtypeLp γ)) j‖
      ≤ ‖lp.toNorm f.coord‖ * ‖lp.toNorm (gammaSubtypeLp γ)‖ :=
        lp.tsum_mul_le_mul_norm' (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two)
          (lp.toNorm f.coord) (lp.toNorm (gammaSubtypeLp γ))
    _ = ‖f‖ * ‖gammaSubtypeLp γ‖ := by rw [lp.norm_toNorm, lp.norm_toNorm, norm_coord]
    _ ≤ ‖f‖ * ‖γ‖ := mul_le_mul_of_nonneg_left (norm_gammaSubtypeLp_le γ) (norm_nonneg f)
    _ = ‖γ‖ * ‖f‖ := mul_comm _ _
private lemma summable_fourierCoeffSeq_mul_periodicExp (f : PeriodicSobolev γ) (x : ℝ) :
    Summable fun j : ℤ ↦ fourierCoeffSeq f j * periodicExp j x :=
  .of_norm <| by simpa only [norm_mul, norm_periodicExp, mul_one] using
    summable_norm_fourierCoeffSeq f
private lemma integral_tsum_fourierCoeffSeq_mul_star (f : PeriodicSobolev γ) (j : ℤ) :
    (∫ x : Set.Icc (0 : ℝ) 1,
      (∑' k : ℤ, fourierCoeffSeq f k * periodicExp k x.1) * star (periodicExp j x.1)) =
      fourierCoeffSeq f j := by
  have hexp (x : Set.Icc (0 : ℝ) 1) :
      (∑' k : ℤ, fourierCoeffSeq f k * periodicExp k x.1) * star (periodicExp j x.1) =
        ∑' k : ℤ, fourierCoeffSeq f k * (periodicExp k x.1 * star (periodicExp j x.1)) := by
    rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ mul_assoc _ _ _
  have hint (k : ℤ) : Integrable
      (fun x : Set.Icc (0 : ℝ) 1 ↦
        fourierCoeffSeq f k * (periodicExp k x.1 * star (periodicExp j x.1))) volume :=
    (continuous_const.mul (((continuous_periodicExp k).comp continuous_subtype_val).mul
      (continuous_star.comp ((continuous_periodicExp j).comp continuous_subtype_val))))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm : Summable fun k : ℤ ↦ ∫ x : Set.Icc (0 : ℝ) 1,
      ‖fourierCoeffSeq f k * (periodicExp k x.1 * star (periodicExp j x.1))‖ := by
    simpa [norm_mul] using summable_norm_fourierCoeffSeq f
  have hterm (k : ℤ) :
      (∫ x : Set.Icc (0 : ℝ) 1,
        fourierCoeffSeq f k * (periodicExp k x.1 * star (periodicExp j x.1))) =
        if j = k then fourierCoeffSeq f k else 0 := by
    rw [integral_const_mul, integral_periodicExp_mul_star]; split_ifs <;> simp
  simp_rw [hexp, ← integral_tsum_of_summable_integral_norm hint hnorm, hterm]; simp

/-- Reproducing kernel Hilbert space structure on `PeriodicSobolev γ` over `[0, 1] → ℂ`, acting by
`f x = ∑' j : ℤ, fourierCoeffSeq f j * periodicExp j x.1`. -/
noncomputable instance instRKHSPeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    RKHS ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) ℂ where
  coeCLM := ContinuousLinearMap.pi fun x ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∑' j : ℤ, fourierCoeffSeq f j * periodicExp j x.1
        map_add' := fun f g ↦ by
          simp_rw [fourierCoeffSeq_add, add_mul]
          exact (summable_fourierCoeffSeq_mul_periodicExp f x.1).tsum_add
            (summable_fourierCoeffSeq_mul_periodicExp g x.1)
        map_smul' := fun c f ↦ by
          simp_rw [fourierCoeffSeq_smul, mul_assoc, RingHom.id_apply]; exact tsum_mul_left }
      ‖γ‖ fun f ↦ by
        refine (norm_tsum_le_tsum_norm ?_).trans ?_
        · simpa only [norm_mul, norm_periodicExp, mul_one] using summable_norm_fourierCoeffSeq f
        · simpa only [norm_mul, norm_periodicExp, mul_one] using tsum_norm_fourierCoeffSeq_le f
  coeCLM_injective f g hfg := by
    refine coord_injective γ (lp.ext <| funext fun j ↦ ?_)
    have hcoeff : fourierCoeffSeq f j.1 = fourierCoeffSeq g j.1 := by
      rw [← integral_tsum_fourierCoeffSeq_mul_star f j.1,
        ← integral_tsum_fourierCoeffSeq_mul_star g j.1]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hx : (∑' k : ℤ, fourierCoeffSeq f k * periodicExp k x.1) =
          ∑' k : ℤ, fourierCoeffSeq g k * periodicExp k x.1 := congrFun hfg x
      rw [hx]
    rw [fourierCoeffSeq_of_ne_zero f j.2, fourierCoeffSeq_of_ne_zero g j.2] at hcoeff
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr j.2) hcoeff

/-- Pointwise Fourier series formula for `f : PeriodicSobolev γ` on `[0, 1]`. -/
theorem coe_periodicSobolev_apply (f : PeriodicSobolev γ) (x : Set.Icc (0 : ℝ) 1) :
    f x = ∑' j : ℤ, fourierCoeffSeq f j * periodicExp j x.1 := by rfl
/-- Extensionality for `PeriodicSobolev γ`: functions agreeing pointwise on `[0, 1]` are equal. -/
@[ext] theorem PeriodicSobolev.ext {f g : PeriodicSobolev γ} (h : ∀ x, f x = g x) : f = g :=
  RKHS.ext h
/-- Pointwise unconditional convergence of the Fourier series of `f` to `f x`. -/
theorem hasSum_fourierCoeffSeq (f : PeriodicSobolev γ) (x : Set.Icc (0 : ℝ) 1) :
    HasSum (fun j : ℤ ↦ fourierCoeffSeq f j * periodicExp j x.1) (f x) :=
  (summable_fourierCoeffSeq_mul_periodicExp f x.1).hasSum
/-- Every function in `PeriodicSobolev γ` is continuous on `[0, 1]`. -/
@[fun_prop] theorem continuous_periodicSobolev (f : PeriodicSobolev γ) : Continuous f :=
  continuous_tsum (f := fun (j : ℤ) (x : Set.Icc (0 : ℝ) 1) ↦
      fourierCoeffSeq f j * periodicExp j x.1)
    (fun j ↦ continuous_const.mul ((continuous_periodicExp j).comp continuous_subtype_val))
    (summable_norm_fourierCoeffSeq f) (fun _ _ ↦ by simp)
/-- Every function in `PeriodicSobolev γ` takes equal values at the endpoints `0` and `1`. -/
theorem apply_zero_eq_apply_one (f : PeriodicSobolev γ) :
    f ⟨0, by norm_num⟩ = f ⟨1, by norm_num⟩ := by simp [coe_periodicSobolev_apply]

/-- `PeriodicSobolev γ` is continuously embedded in `L_2([0, 1]; ℂ)`. -/
instance instIsEmbeddedRKHSPeriodicSobolev (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    IsEmbeddedRKHS ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume where
  memLp f := by
    have hf : Continuous f := continuous_periodicSobolev f
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (Set.mem_univ x))

/-- Integral formula recovering the `j`-th Fourier coefficient of `f : PeriodicSobolev γ`. -/
theorem fourierCoeffSeq_eq_integral (f : PeriodicSobolev γ) (j : ℤ) :
    fourierCoeffSeq f j = ∫ x : Set.Icc (0 : ℝ) 1, f x * star (periodicExp j x.1) :=
  (integral_tsum_fourierCoeffSeq_mul_star f j).symm
/-- `L_2([0, 1])` inner product against `iccFourierBasis j` recovers `fourierCoeffSeq f j`. -/
theorem inner_iccFourierBasis_toLpCLM (f : PeriodicSobolev γ) (j : ℤ) :
    ⟪iccFourierBasis j, toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume f⟫_ℂ =
      fourierCoeffSeq f j := by
  rw [inner_iccFourierBasis, fourierCoeffSeq_eq_integral]; refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume f] with x hx
  rw [hx, mul_comm]

private lemma norm_sq_coord_eq_div (f : PeriodicSobolev γ) (j : {j : ℤ // γ j ≠ 0}) :
    ‖f.coord j‖ ^ 2 = ‖fourierCoeffSeq f j.1‖ ^ 2 / (γ j.1) ^ 2 := by
  rw [fourierCoeffSeq_of_ne_zero f j.2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero 2 j.2)).symm

/-- Summability of `j ↦ ‖fourierCoeffSeq f j.1‖ ^ 2 / (γ j.1) ^ 2` over `{j : ℤ // γ j ≠ 0}`. -/
theorem summable_norm_sq_div_gamma_sq (f : PeriodicSobolev γ) :
    Summable fun j : {j : ℤ // γ j ≠ 0} ↦ ‖fourierCoeffSeq f j.1‖ ^ 2 / (γ j.1) ^ 2 := by
  have h := (lp.hasSum_norm (p := 2) (by norm_num) f.coord).summable
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h; exact h.congr (norm_sq_coord_eq_div f)
/-- Norm-squared formula over `{j : ℤ // γ j ≠ 0}` in `PeriodicSobolev γ`. -/
theorem norm_sq_periodicSobolev (f : PeriodicSobolev γ) :
    ‖f‖ ^ 2 = ∑' j : {j : ℤ // γ j ≠ 0}, ‖fourierCoeffSeq f j.1‖ ^ 2 / (γ j.1) ^ 2 := by
  have h := (lp.hasSum_norm (p := 2) (by norm_num) f.coord).tsum_eq.symm
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_coord] at h
  exact h.trans (tsum_congr (norm_sq_coord_eq_div f))
/-- Unconditional `ℤ`-indexed norm-squared formula in `PeriodicSobolev γ` (`γ j = 0` vanish). -/
theorem norm_sq_periodicSobolev_eq_tsum_int (f : PeriodicSobolev γ) :
    ‖f‖ ^ 2 = ∑' j : ℤ, ‖fourierCoeffSeq f j‖ ^ 2 / (γ j) ^ 2 := by
  rw [norm_sq_periodicSobolev]
  have hsupp : Function.support (fun j : ℤ ↦ ‖fourierCoeffSeq f j‖ ^ 2 / (γ j) ^ 2) ⊆
      {j : ℤ | γ j ≠ 0} :=
    support_subset_gamma_ne_zero fun _ h0 ↦ by rw [fourierCoeffSeq_eq_zero_of_eq_zero f h0]; simp
  exact tsum_subtype_eq_of_support_subset hsupp

end FourierSeriesAndRKHS

/-- Construct an element of `PeriodicSobolev γ` from Fourier coefficients `α : ℤ → ℂ` satisfying
`γ j = 0 → α j = 0` and `∑_{γ_j ≠ 0} ‖α_j‖² / γ_j² < ∞`. -/
noncomputable def ofFourierCoeffs (γ : lp (fun _ : ℤ ↦ ℝ) 2) (α : ℤ → ℂ)
    (_h0 : ∀ j, γ j = 0 → α j = 0)
    (hsum : Summable fun j : {j : ℤ // γ j ≠ 0} ↦ ‖α j.1‖ ^ 2 / (γ j.1) ^ 2) :
    PeriodicSobolev γ :=
  ⟨⟨fun j ↦ α j.1 / (γ j.1 : ℂ), (memℓp_gen_iff (by norm_num)).mpr <| hsum.congr fun j ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, Complex.norm_real, Real.norm_eq_abs,
      div_pow, sq_abs]⟩⟩
/-- Unfolding equation for `Papers.arxiv_2108_11853.ofFourierCoeffs`. -/
theorem ofFourierCoeffs_def (γ : lp (fun _ : ℤ ↦ ℝ) 2) (α : ℤ → ℂ) (h0 : ∀ j, γ j = 0 → α j = 0)
    (hsum : Summable fun j : {j : ℤ // γ j ≠ 0} ↦ ‖α j.1‖ ^ 2 / (γ j.1) ^ 2)
    (j : {j : ℤ // γ j ≠ 0}) :
    (ofFourierCoeffs γ α h0 hsum).coord j = α j.1 / (γ j.1 : ℂ) := by rfl

@[simp, grind =] theorem fourierCoeffSeq_ofFourierCoeffs (γ : lp (fun _ : ℤ ↦ ℝ) 2) (α : ℤ → ℂ)
    (h0 : ∀ j, γ j = 0 → α j = 0)
    (hsum : Summable fun j : {j : ℤ // γ j ≠ 0} ↦ ‖α j.1‖ ^ 2 / (γ j.1) ^ 2) (j : ℤ) :
    fourierCoeffSeq (ofFourierCoeffs γ α h0 hsum) j = α j := by
  by_cases hj : γ j = 0
  · rw [fourierCoeffSeq_eq_zero_of_eq_zero _ hj, h0 j hj]
  · rw [fourierCoeffSeq_of_ne_zero _ hj, ofFourierCoeffs_def,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hj)]

/-- Squared Sobolev norm of `ofFourierCoeffs γ α h0 hsum`. -/
theorem norm_sq_ofFourierCoeffs (γ : lp (fun _ : ℤ ↦ ℝ) 2) (α : ℤ → ℂ)
    (h0 : ∀ j, γ j = 0 → α j = 0)
    (hsum : Summable fun j : {j : ℤ // γ j ≠ 0} ↦ ‖α j.1‖ ^ 2 / (γ j.1) ^ 2) :
    ‖ofFourierCoeffs γ α h0 hsum‖ ^ 2 = ∑' j : {j : ℤ // γ j ≠ 0}, ‖α j.1‖ ^ 2 / (γ j.1) ^ 2 := by
  rw [norm_sq_periodicSobolev]; exact tsum_congr fun j ↦ by rw [fourierCoeffSeq_ofFourierCoeffs]

/-! ### 4. Reproducing kernel, compactness, approximation numbers, and uniform integration -/

/-- Constant unit function `1` in `L_2([0, 1]; ℂ)`, realized as `iccFourierBasis 0`. -/
noncomputable def periodicOneLp : Lp ℂ 2 (volume : Measure (Set.Icc (0 : ℝ) 1)) := iccFourierBasis 0
/-- Unfolding equation for `Papers.arxiv_2108_11853.periodicOneLp`. -/
theorem periodicOneLp_def : periodicOneLp = iccFourierBasis 0 := by rfl
@[simp] theorem norm_periodicOneLp : ‖periodicOneLp‖ = 1 := by
  rw [periodicOneLp_def]; exact iccFourierBasis.orthonormal.1 0
/-- `periodicOneLp` agrees almost everywhere on `[0, 1]` with the constant function `1`. -/
theorem coeFn_periodicOneLp :
    (periodicOneLp : Set.Icc (0 : ℝ) 1 → ℂ) =ᶠ[ae volume] fun _ ↦ 1 := by
  rw [periodicOneLp_def]
  filter_upwards [coeFn_iccFourierBasis 0] with x hx using by simpa using hx

section ExplicitGamma

variable (γ : lp (fun _ : ℤ ↦ ℝ) 2)

/-- Canonical Hilbert basis `(γ_j e_j)_{γ_j ≠ 0}` of `PeriodicSobolev γ`. -/
noncomputable def periodicSobolevBasis : HilbertBasis {j : ℤ // γ j ≠ 0} ℂ (PeriodicSobolev γ) :=
  HilbertBasis.ofRepr (coordEquivₗᵢ γ)
private lemma periodicSobolevBasis_repr (f : PeriodicSobolev γ) :
    (periodicSobolevBasis γ).repr f = f.coord := by rfl
private lemma fourierCoeffSeq_periodicSobolevBasis (j : {j : ℤ // γ j ≠ 0}) (k : ℤ) :
    fourierCoeffSeq (periodicSobolevBasis γ j) k = if k = j.1 then (γ j.1 : ℂ) else 0 := by
  classical
  have hcoord : (periodicSobolevBasis γ j).coord =
      lp.single (E := fun _ : {i : ℤ // γ i ≠ 0} ↦ ℂ) 2 j (1 : ℂ) :=
    (periodicSobolevBasis γ).repr_self j
  by_cases hk : γ k = 0
  · simp [fourierCoeffSeq_eq_zero_of_eq_zero _ hk, show k ≠ j.1 from fun h ↦ j.2 (h ▸ hk)]
  · rw [fourierCoeffSeq_of_ne_zero _ hk, hcoord, lp.single_apply]
    by_cases hkj : (⟨k, hk⟩ : {i : ℤ // γ i ≠ 0}) = j
    · cases hkj; simp
    · simp [Pi.single_eq_of_ne hkj, show k ≠ j.1 from fun h ↦ hkj (Subtype.ext h)]

@[simp, grind =] theorem periodicSobolevBasis_apply_apply (j : {j : ℤ // γ j ≠ 0})
    (x : Set.Icc (0 : ℝ) 1) : (periodicSobolevBasis γ j) x = (γ j.1 : ℂ) * periodicExp j.1 x.1 := by
  rw [coe_periodicSobolev_apply]; simp_rw [fourierCoeffSeq_periodicSobolevBasis]
  rw [tsum_eq_single j.1 fun k hk ↦ by simp [hk]]; simp

@[simp, grind =] theorem toLpCLM_periodicSobolevBasis (j : {j : ℤ // γ j ≠ 0}) :
    toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume (periodicSobolevBasis γ j) =
      (γ j.1 : ℂ) • iccFourierBasis j.1 := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
    (periodicSobolevBasis γ j), Lp.coeFn_smul (γ j.1 : ℂ) (iccFourierBasis j.1),
    coeFn_iccFourierBasis j.1] with x hx1 hx2 hx3
  rw [hx1, periodicSobolevBasis_apply_apply, hx2, Pi.smul_apply, hx3, smul_eq_mul]

/-- Series formula for the reproducing kernel of `PeriodicSobolev γ` on `[0, 1]`. -/
theorem kernel_periodicSobolev_apply (x y : Set.Icc (0 : ℝ) 1) :
    kernel (PeriodicSobolev γ) x y 1 =
      ∑' j : ℤ, ((γ j : ℂ) ^ 2) * periodicExp j (x.1 - y.1) := by
  rw [← kerFun_apply, coe_periodicSobolev_apply]; refine tsum_congr fun k ↦ ?_
  by_cases hk : γ k = 0
  · simp [fourierCoeffSeq_eq_zero_of_eq_zero _ hk, hk]
  · have hcoord : (kerFun (PeriodicSobolev γ) y 1).coord ⟨k, hk⟩ =
        (γ k : ℂ) * star (periodicExp k y.1) := by
      have hrepr := (periodicSobolevBasis γ).repr_apply_apply
        (kerFun (PeriodicSobolev γ) y 1) ⟨k, hk⟩
      rw [periodicSobolevBasis_repr, inner_kerFun, periodicSobolevBasis_apply_apply,
        RCLike.inner_apply, one_mul, map_mul, Complex.conj_ofReal, ← RCLike.star_def] at hrepr
      exact hrepr
    rw [fourierCoeffSeq_of_ne_zero _ hk, hcoord, periodicExp_sub]; ring

/-- The natural embedding `PeriodicSobolev γ →L[ℂ] L_2([0, 1]; ℂ)` is a compact operator. -/
theorem isCompactOperator_toLpCLM_periodicSobolev :
    IsCompactOperator (toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume) := by
  set T := toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (b := periodicSobolevBasis γ) ?_
  rw [T.hilbertSchmidtEnergy_ne_top_iff_summable (periodicSobolevBasis γ)]
  have hnorm (j : {j : ℤ // γ j ≠ 0}) :
      ‖T (periodicSobolevBasis γ j)‖ ^ 2 = ‖(gammaSubtypeLp γ) j‖ ^ 2 := by
    rw [toLpCLM_periodicSobolevBasis, norm_smul, iccFourierBasis.orthonormal.1 j.1, mul_one,
      Complex.norm_real, gammaSubtypeLp_apply]
  simp_rw [hnorm]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.hasSum_norm (p := 2) (by norm_num) (gammaSubtypeLp γ)).summable

/-- The `n`-th approximation number `a_n(H_γ, L_2([0, 1]))` of `PeriodicSobolev γ`. -/
noncomputable def periodicApproxNumber (n : ℕ) : ℝ :=
  approxNumber ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume n
/-- Unfolding equation for `Papers.arxiv_2108_11853.periodicApproxNumber`. -/
theorem periodicApproxNumber_def (n : ℕ) :
    periodicApproxNumber γ n = approxNumber ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume n :=
  by rfl
/-- The `n`-th sampling number `g_n(H_γ, L_2([0, 1]))` of `PeriodicSobolev γ`. -/
noncomputable def periodicSamplingNumber (n : ℕ) : ℝ :=
  samplingNumber ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume n
/-- Unfolding equation for `Papers.arxiv_2108_11853.periodicSamplingNumber`. -/
theorem periodicSamplingNumber_def (n : ℕ) :
    periodicSamplingNumber γ n =
      samplingNumber ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume n := by rfl
/-- Uniform integration functional `INT(f) = ∫ x : [0, 1], f x` on `PeriodicSobolev γ`. -/
noncomputable def periodicIntFunctional : PeriodicSobolev γ →L[ℂ] ℂ :=
  intFunctional ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume periodicOneLp
/-- Unfolding equation for `Papers.arxiv_2108_11853.periodicIntFunctional`. -/
theorem periodicIntFunctional_def :
    periodicIntFunctional γ =
      intFunctional ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume periodicOneLp := by rfl
/-- Minimal `n`-point worst-case quadrature error `e_n(H_γ, INT)` on `PeriodicSobolev γ`. -/
noncomputable def periodicIntError (n : ℕ) : ℝ :=
  intQuadError ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume periodicOneLp n
/-- Unfolding equation for `Papers.arxiv_2108_11853.periodicIntError`. -/
theorem periodicIntError_def (n : ℕ) :
    periodicIntError γ n =
      intQuadError ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume periodicOneLp n := by rfl

/-- Uniform integration error bounds sampling numbers: `e_n(H_γ, INT) ≤ g_n(H_γ, L_2)`. -/
theorem periodicIntError_le_periodicSamplingNumber (n : ℕ) :
    periodicIntError γ n ≤ periodicSamplingNumber γ n := by
  rw [periodicIntError_def, periodicSamplingNumber_def]
  exact intQuadError_le_samplingNumber_of_norm_eq_one ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1)
    volume norm_periodicOneLp n
/-- Approximation numbers bound sampling numbers: `a_n(H_γ, L_2) ≤ g_n(H_γ, L_2)`. -/
theorem periodicApproxNumber_le_periodicSamplingNumber (n : ℕ) :
    periodicApproxNumber γ n ≤ periodicSamplingNumber γ n := by
  rw [periodicApproxNumber_def, periodicSamplingNumber_def]
  exact approxNumber_le_samplingNumber ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume n
/-- `n ↦ periodicApproxNumber γ n` is antitone. -/
theorem antitone_periodicApproxNumber : Antitone (periodicApproxNumber γ) :=
  antitone_approxNumber ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
/-- `n ↦ periodicSamplingNumber γ n` is antitone. -/
theorem antitone_periodicSamplingNumber : Antitone (periodicSamplingNumber γ) :=
  antitone_samplingNumber ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
/-- `n ↦ periodicIntError γ n` is antitone. -/
theorem antitone_periodicIntError : Antitone (periodicIntError γ) := fun _ _ hmn ↦ by
  rw [periodicIntError_def, periodicIntError_def, intQuadError_def, intQuadError_def]
  exact antitone_quadError ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) _ hmn
/-- `periodicIntError γ n` is nonnegative. -/
theorem periodicIntError_nonneg (n : ℕ) : 0 ≤ periodicIntError γ n := by
  rw [periodicIntError_def, intQuadError_def]
  exact quadError_nonneg ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) _ n
/-- `periodicSamplingNumber γ n` is nonnegative. -/
theorem periodicSamplingNumber_nonneg (n : ℕ) : 0 ≤ periodicSamplingNumber γ n := by
  rw [periodicSamplingNumber_def]
  exact samplingNumber_nonneg ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume n
/-- `periodicApproxNumber γ n` is nonnegative. -/
theorem periodicApproxNumber_nonneg (n : ℕ) : 0 ≤ periodicApproxNumber γ n := by
  rw [periodicApproxNumber_def]
  exact approxNumber_nonneg ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume n

/-- `a_n(H_γ, L_2)` equals the `n`-th decreasing rearrangement of `j ↦ |γ j|`. -/
theorem periodicApproxNumber_eq_decreasingRearrangement_abs (n : ℕ) :
    periodicApproxNumber γ n = TauCeti.decreasingRearrangement (fun j : ℤ ↦ |γ j|) n := by
  set T := toLpCLM ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume
  have horth : Pairwise fun i j : {j : ℤ // γ j ≠ 0} ↦
      ⟪T (periodicSobolevBasis γ i), T (periodicSobolevBasis γ j)⟫_ℂ = 0 := by
    intro i j hij
    rw [toLpCLM_periodicSobolevBasis, toLpCLM_periodicSobolevBasis, inner_smul_left,
      inner_smul_right, iccFourierBasis.orthonormal.2 (fun h ↦ hij (Subtype.ext h)), mul_zero,
      mul_zero]
  rw [periodicApproxNumber_def, approxNumber_def,
    (periodicSobolevBasis γ).singularValue_eq_decreasingRearrangement horth n]
  have hnorm : (fun j : {j : ℤ // γ j ≠ 0} ↦ ‖T (periodicSobolevBasis γ j)‖) =
      fun j : {j : ℤ // γ j ≠ 0} ↦ |γ j.1| := by
    ext j; rw [toLpCLM_periodicSobolevBasis, norm_smul, iccFourierBasis.orthonormal.1 j.1, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  exact TauCeti.decreasingRearrangement_comp_subtypeVal (S := {j : ℤ | γ j ≠ 0})
    (fun _ hj ↦ abs_pos.mp hj) n

end ExplicitGamma

section IntegrationAPI

variable {γ : lp (fun _ : ℤ ↦ ℝ) 2}

/-- `periodicIntFunctional γ` evaluates the Lebesgue integral of `f` over `[0, 1]`. -/
theorem periodicIntFunctional_apply (f : PeriodicSobolev γ) :
    periodicIntFunctional γ f = ∫ x : Set.Icc (0 : ℝ) 1, f x := by
  rw [periodicIntFunctional_def, intFunctional_apply]; refine integral_congr_ae ?_
  filter_upwards [coeFn_periodicOneLp] with x hx using by rw [hx, map_one, mul_one]
/-- Uniform integration of `f : PeriodicSobolev γ` equals its zeroth Fourier coefficient. -/
theorem periodicIntFunctional_eq_fourierCoeffSeq_zero (f : PeriodicSobolev γ) :
    periodicIntFunctional γ f = fourierCoeffSeq f 0 := by
  rw [periodicIntFunctional_apply, fourierCoeffSeq_eq_integral]; simp

private noncomputable def zeroModeElem (γ : lp (fun _ : ℤ ↦ ℝ) 2) : PeriodicSobolev γ :=
  if h0 : γ 0 = 0 then 0 else (γ 0 : ℂ) • periodicSobolevBasis γ ⟨0, h0⟩
private lemma zeroModeElem_of_ne_zero (h0 : γ 0 ≠ 0) :
    zeroModeElem γ = (γ 0 : ℂ) • periodicSobolevBasis γ ⟨0, h0⟩ := by simp [zeroModeElem, h0]
private lemma intRepresenter_periodicOneLp_eq (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    intRepresenter ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume periodicOneLp =
      zeroModeElem γ := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [inner_intRepresenter, ← periodicIntFunctional_def,
    periodicIntFunctional_eq_fourierCoeffSeq_zero]
  by_cases h0 : γ 0 = 0
  · simp [zeroModeElem, h0, fourierCoeffSeq_eq_zero_of_eq_zero f h0]
  · have hrepr := (periodicSobolevBasis γ).repr_apply_apply f ⟨0, h0⟩
    rw [periodicSobolevBasis_repr] at hrepr
    rw [zeroModeElem_of_ne_zero h0, fourierCoeffSeq_of_ne_zero f h0, inner_smul_left,
      Complex.conj_ofReal, ← hrepr, mul_comm]

/-- The Riesz representer in `PeriodicSobolev γ` of uniform integration is `(γ 0 : ℂ) ^ 2`. -/
@[simp, grind =] theorem intRepresenter_periodicOneLp_apply (x : Set.Icc (0 : ℝ) 1) :
    intRepresenter ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume periodicOneLp x =
      ((γ 0 : ℂ) ^ 2) := by
  rw [intRepresenter_periodicOneLp_eq]
  by_cases h0 : γ 0 = 0
  · simp [zeroModeElem, h0]
  · rw [zeroModeElem_of_ne_zero h0, coe_smul, Pi.smul_apply, periodicSobolevBasis_apply_apply]
    simp [sq]

end IntegrationAPI

/-- Squared Sobolev norm `‖h_rep‖ ^ 2 = (γ 0) ^ 2` of the uniform integration representer. -/
theorem norm_sq_intRepresenter_periodicOneLp (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖intRepresenter ℂ (PeriodicSobolev γ) (Set.Icc (0 : ℝ) 1) volume periodicOneLp‖ ^ 2 =
      (γ 0) ^ 2 := by
  rw [intRepresenter_periodicOneLp_eq]
  by_cases h0 : γ 0 = 0
  · simp [zeroModeElem, h0]
  · rw [zeroModeElem_of_ne_zero h0, norm_smul, (periodicSobolevBasis γ).orthonormal.1 ⟨0, h0⟩,
      mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
/-- Initial squared uniform integration error `(e_0(H_γ, INT)) ^ 2 = (γ 0) ^ 2`. -/
theorem sq_periodicIntError_zero (γ : lp (fun _ : ℤ ↦ ℝ) 2) :
    (periodicIntError γ 0) ^ 2 = (γ 0) ^ 2 := by
  rw [periodicIntError_def, intQuadError_zero, norm_sq_intRepresenter_periodicOneLp]

/-! ### 5. Contractive inclusions and sequence specializations -/

section ContractiveInclusion

variable {γ₁ γ₂ : lp (fun _ : ℤ ↦ ℝ) 2}

private lemma fourierCoeffSeq_zero_of_sq_le (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2)
    (f : PeriodicSobolev γ₁) (j : ℤ) (hj₂ : γ₂ j = 0) : fourierCoeffSeq f j = 0 := by
  have hle := h j; rw [hj₂, zero_pow two_ne_zero] at hle
  exact fourierCoeffSeq_eq_zero_of_eq_zero f (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
private lemma div_gamma₂_sq_le_div_gamma₁_sq (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2)
    (f : PeriodicSobolev γ₁) (j : ℤ) :
    ‖fourierCoeffSeq f j‖ ^ 2 / (γ₂ j) ^ 2 ≤ ‖fourierCoeffSeq f j‖ ^ 2 / (γ₁ j) ^ 2 := by
  by_cases hj₁ : γ₁ j = 0
  · simp [fourierCoeffSeq_eq_zero_of_eq_zero f hj₁]
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_ne_zero hj₁) (h j)
private lemma summable_norm_sq_div_gamma_sq_int {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (f : PeriodicSobolev γ) : Summable fun j : ℤ ↦ ‖fourierCoeffSeq f j‖ ^ 2 / (γ j) ^ 2 := by
  have hsupp := support_subset_gamma_ne_zero (γ := γ)
    (g := fun j ↦ ‖fourierCoeffSeq f j‖ ^ 2 / (γ j) ^ 2) fun _ h0 ↦ by
      rw [fourierCoeffSeq_eq_zero_of_eq_zero f h0]; simp
  exact ((hasSum_subtype_iff_of_support_subset hsupp).mp
    (summable_norm_sq_div_gamma_sq f).hasSum).summable
private lemma summable_inclusion_aux (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2)
    (f : PeriodicSobolev γ₁) :
    Summable fun j : {j : ℤ // γ₂ j ≠ 0} ↦ ‖fourierCoeffSeq f j.1‖ ^ 2 / (γ₂ j.1) ^ 2 :=
  ((summable_norm_sq_div_gamma_sq_int f).subtype _).of_nonneg_of_le (fun _ ↦ by positivity)
    fun j ↦ div_gamma₂_sq_le_div_gamma₁_sq h f j.1
private noncomputable def inclusionLinearMap (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2) :
    PeriodicSobolev γ₁ →ₗ[ℂ] PeriodicSobolev γ₂ where
  toFun f := ofFourierCoeffs γ₂ (fourierCoeffSeq f) (fourierCoeffSeq_zero_of_sq_le h f)
    (summable_inclusion_aux h f)
  map_add' _ _ := coord_injective γ₂ <| lp.ext <| funext fun _ ↦ by
    simp [ofFourierCoeffs_def, add_div]
  map_smul' _ _ := coord_injective γ₂ <| lp.ext <| funext fun _ ↦ by
    simp [ofFourierCoeffs_def, mul_div_assoc]
private lemma inclusionLinearMap_apply (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2)
    (f : PeriodicSobolev γ₁) :
    inclusionLinearMap h f = ofFourierCoeffs γ₂ (fourierCoeffSeq f)
      (fourierCoeffSeq_zero_of_sq_le h f) (summable_inclusion_aux h f) := by rfl

/-- Norm-contractive continuous linear inclusion `PeriodicSobolev γ₁ →L[ℂ] PeriodicSobolev γ₂`
when `(γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2` for every `j : ℤ`. -/
noncomputable def inclusionCLM (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2) :
    PeriodicSobolev γ₁ →L[ℂ] PeriodicSobolev γ₂ :=
  (inclusionLinearMap h).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    have hsum₁ := summable_norm_sq_div_gamma_sq_int f
    have hsum₂ := hsum₁.of_nonneg_of_le (fun _ ↦ by positivity) (div_gamma₂_sq_le_div_gamma₁_sq h f)
    have hsq : ‖inclusionLinearMap h f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [norm_sq_periodicSobolev_eq_tsum_int, norm_sq_periodicSobolev_eq_tsum_int]
      simp_rw [inclusionLinearMap_apply, fourierCoeffSeq_ofFourierCoeffs]
      exact hsum₂.tsum_le_tsum (div_gamma₂_sq_le_div_gamma₁_sq h f) hsum₁
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).mp hsq
private lemma fourierCoeffSeq_inclusionCLM (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2)
    (f : PeriodicSobolev γ₁) (j : ℤ) :
    fourierCoeffSeq (inclusionCLM h f) j = fourierCoeffSeq f j := by
  rw [inclusionCLM, LinearMap.mkContinuous_apply, inclusionLinearMap_apply,
    fourierCoeffSeq_ofFourierCoeffs]

@[simp, grind =] theorem inclusionCLM_apply_apply (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2)
    (f : PeriodicSobolev γ₁) (x : Set.Icc (0 : ℝ) 1) : inclusionCLM h f x = f x := by
  simp [coe_periodicSobolev_apply, fourierCoeffSeq_inclusionCLM]
/-- The inclusion operator `inclusionCLM h` has operator norm at most `1`. -/
theorem norm_inclusionCLM_le (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2) : ‖inclusionCLM h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- Monotonicity of uniform integration error under `(γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2`. -/
theorem periodicIntError_mono_of_sq_le (h : ∀ j : ℤ, (γ₁ j) ^ 2 ≤ (γ₂ j) ^ 2) (n : ℕ) :
    periodicIntError γ₁ n ≤ periodicIntError γ₂ n := by
  have hcomp : (periodicIntFunctional γ₂).comp (inclusionCLM h) = periodicIntFunctional γ₁ := by
    ext1 f; simp [periodicIntFunctional_eq_fourierCoeffSeq_zero, fourierCoeffSeq_inclusionCLM]
  rw [periodicIntError_def, periodicIntError_def, intQuadError_def, intQuadError_def,
    ← periodicIntFunctional_def, ← periodicIntFunctional_def, ← hcomp]
  exact quadError_le_of_clm_coe_eq_norm_le (inclusionCLM_apply_apply h) (norm_inclusionCLM_le h)
    (periodicIntFunctional γ₂) n

end ContractiveInclusion

/-- When `γ ≥ 0` on `ℤ`, `a_n(H_γ, L_2)` equals the `n`-th decreasing rearrangement of `γ`. -/
theorem periodicApproxNumber_eq_decreasingRearrangement {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (hγ : ∀ j : ℤ, 0 ≤ γ j) (n : ℕ) :
    periodicApproxNumber γ n = TauCeti.decreasingRearrangement γ n := by
  rw [periodicApproxNumber_eq_decreasingRearrangement_abs]
  congr 1; ext j; exact abs_of_nonneg (hγ j)

private lemma decreasingRearrangement_comp_equiv {α β : Type*} (e : α ≃ β) (r : β → ℝ) (n : ℕ) :
    TauCeti.decreasingRearrangement (r ∘ e) n = TauCeti.decreasingRearrangement r n := by
  rw [TauCeti.decreasingRearrangement_def, TauCeti.decreasingRearrangement_def]
  congr 2; ext c; refine ⟨?_, ?_⟩
  · rintro ⟨s, hcard, hs⟩
    refine ⟨s.map e.toEmbedding, by simpa using hcard, fun b hb ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb; exact hs a ha
  · rintro ⟨t, hcard, ht⟩
    refine ⟨t.map e.symm.toEmbedding, by simpa using hcard, fun a ha ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha; simpa [Function.comp_apply] using ht b hb
private lemma decreasingRearrangement_of_antitone {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    (ha_anti : Antitone a) (n : ℕ) : TauCeti.decreasingRearrangement a n = a n := by
  have hbdd : BddAbove (Set.range a) := ⟨a 0, by rintro _ ⟨k, rfl⟩; exact ha_anti (Nat.zero_le k)⟩
  refine le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le (ha_nn n) (s := Finset.range n) (by simp)
      fun k hk ↦ ha_anti (Finset.mem_range.not.mp hk |> not_lt.mp))
    (TauCeti.le_decreasingRearrangement hbdd (s := Finset.range (n + 1)) (by simp)
      fun k hk ↦ ha_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
private def interleaveToNat : ℤ → ℕ | Int.ofNat k => 2 * k | Int.negSucc k => 2 * k + 1
private def interleaveOfNat (n : ℕ) : ℤ :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
private def interleaveEquiv : ℤ ≃ ℕ where
  toFun := interleaveToNat
  invFun := interleaveOfNat
  left_inv
    | Int.ofNat k => by
      simp [interleaveToNat, interleaveOfNat, show (2 * k) % 2 = 0 by omega,
        show (2 * k) / 2 = k by omega]
    | Int.negSucc k => by
      simp [interleaveToNat, interleaveOfNat, show (2 * k + 1) / 2 = k by omega]
  right_inv n := by rw [interleaveOfNat]; split_ifs with h <;> simp only [interleaveToNat] <;> omega

/-- Interleaved `ℓ²(ℤ)` weight sequence `(..., a_3, a_1, a_0, a_2, a_4, ...)` for `a ∈ ℓ²(ℕ)`. -/
noncomputable def interleaveSeq (a : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  ⟨fun z ↦ a (interleaveEquiv z), (memℓp_gen_iff (by norm_num)).mpr <|
    interleaveEquiv.summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a))⟩
@[simp] theorem interleaveSeq_natCast (a : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    interleaveSeq a (k : ℤ) = a (2 * k) := by rfl
@[simp] theorem interleaveSeq_neg_succ (a : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    interleaveSeq a (-(k + 1 : ℤ)) = a (2 * k + 1) := by
  rw [show (-(k + 1 : ℤ)) = Int.negSucc k by omega]; rfl

/-- For nonnegative antitone `a ∈ ℓ²(ℕ)`, `periodicApproxNumber (interleaveSeq a) n = a n`. -/
theorem periodicApproxNumber_interleaveSeq {a : lp (fun _ : ℕ ↦ ℝ) 2}
    (ha_nn : ∀ n, 0 ≤ a n) (ha_anti : Antitone a) (n : ℕ) :
    periodicApproxNumber (interleaveSeq a) n = a n := by
  rw [periodicApproxNumber_eq_decreasingRearrangement fun z ↦ ha_nn (interleaveEquiv z)]
  change TauCeti.decreasingRearrangement (a ∘ interleaveEquiv) n = a n
  rw [decreasingRearrangement_comp_equiv interleaveEquiv a n,
    decreasingRearrangement_of_antitone ha_nn ha_anti n]

/-- An even sequence `γ ∈ ℓ²(ℤ)` that is antitone on `ℕ` is nonnegative everywhere on `ℤ`. -/
theorem nonneg_of_symm_antitone {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ j : ℤ, γ (-j) = γ j) (h_anti : Antitone (fun k : ℕ ↦ γ k)) :
    ∀ j : ℤ, 0 ≤ γ j := by
  have hsum : Summable fun k : ℕ ↦ |γ (k : ℤ)| ^ 2 := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp γ)
    exact (h.comp_injective Nat.cast_injective).congr fun _ ↦ by simp [ENNReal.toReal_ofNat]
  have htend : Tendsto (fun k : ℕ ↦ |γ (k : ℤ)|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (show Tendsto (fun k : ℕ ↦ (γ (k : ℤ)) ^ 2) atTop (𝓝 0) by
        simpa only [sq_abs] using hsum.tendsto_atTop_zero).sqrt
  have hnat (k : ℕ) : 0 ≤ γ (k : ℤ) := by
    by_contra! hneg
    have hev : ∀ᶠ m : ℕ in atTop, -γ (k : ℤ) ≤ |γ (m : ℤ)| := by
      filter_upwards [eventually_ge_atTop k] with m hm
      exact (neg_le_neg (h_anti hm)).trans (neg_le_abs _)
    linarith [ge_of_tendsto htend hev]
  intro j
  rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
  · exact hnat k
  · rw [h_symm]; exact hnat k

/-- For even `γ ∈ ℓ²(ℤ)` antitone on `ℕ`, `periodicApproxNumber γ n = γ (((n + 1) / 2 : ℕ) : ℤ)`. -/
theorem periodicApproxNumber_of_symm_antitone {γ : lp (fun _ : ℤ ↦ ℝ) 2}
    (h_symm : ∀ j : ℤ, γ (-j) = γ j) (h_anti : Antitone (fun k : ℕ ↦ γ k)) (n : ℕ) :
    periodicApproxNumber γ n = γ (((n + 1) / 2 : ℕ) : ℤ) := by
  have hnn : ∀ j : ℤ, 0 ≤ γ j := nonneg_of_symm_antitone h_symm h_anti
  have hnatAbs (j : ℤ) : γ j = γ (j.natAbs : ℤ) := by
    rcases Int.natAbs_eq j with hj | hj
    · conv_lhs => rw [hj]
    · conv_lhs => rw [hj, h_symm]
  have hbdd : BddAbove (Set.range γ) := ⟨γ 0, by
    rintro _ ⟨j, rfl⟩; rw [hnatAbs j]; exact h_anti (Nat.zero_le j.natAbs)⟩
  rw [periodicApproxNumber_eq_decreasingRearrangement hnn]
  set k : ℕ := (n + 1) / 2
  refine le_antisymm ?_ ?_
  · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hn0 : n = 0 := by omega
      subst hn0
      refine TauCeti.decreasingRearrangement_le_of_card_le (hnn _) (s := ∅) (by simp) fun j _ ↦ ?_
      rw [hnatAbs j, hk0]; exact h_anti (Nat.zero_le j.natAbs)
    · let s : Finset ℤ := Finset.Icc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
      have hcard : s.card ≤ n := by rw [Int.card_Icc]; omega
      refine TauCeti.decreasingRearrangement_le_of_card_le (hnn _) hcard fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; rw [hnatAbs j]; exact h_anti (by omega)
  · let t : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
    obtain ⟨s, hst, hs_card⟩ := Finset.exists_subset_card_eq
      (show n + 1 ≤ t.card by rw [Int.card_Icc]; omega)
    refine TauCeti.le_decreasingRearrangement hbdd hs_card fun j hj ↦ ?_
    have := Finset.mem_Icc.mp (hst hj); rw [hnatAbs j]; exact h_anti (by omega)

end Papers.arxiv_2108_11853
