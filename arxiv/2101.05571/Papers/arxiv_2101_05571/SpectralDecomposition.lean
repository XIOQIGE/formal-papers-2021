module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Korotyaev, Natalia Saburova, "On
   continuous spectrum of magnetic Schr\"odinger operators on periodic discrete graphs",
   arXiv:2101.05571, https://arxiv.org/abs/2101.05571. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2101_05571.DirectIntegral

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Spectral Decomposition and Flat-Band Eigenvalue Characterization

This module characterizes the full spectrum $\sigma(H_\alpha)$ of the periodic magnetic
Schrödinger operator $H_\alpha = \Delta_\alpha + Q$ on $\ell^2(\mathcal{V})$ via the fiber
operators $H_\alpha(k)$ on $\mathbb{T}^d$, establishes the decomposition
$\sigma(H_\alpha) = \sigma_{\mathrm{ac}}(H_\alpha) \cup \sigma_{\mathrm{fb}}(H_\alpha)$
(`\er{spec}`), and proves Lemma 2.2 (`\lb{Lfbs}`), showing that an eigenvalue of $H_\alpha$
necessarily has infinite multiplicity and coincides with a flat band present across all
$k \in \mathbb{T}^d$.

## Main declarations

* `Papers.arxiv_2101_05571.PeriodicGraph.spectrum_magSchrodingerOp_eq`: full spectrum
  $\sigma(H_\alpha) = \bigcup_{k \in \mathbb{T}^d} \sigma(H_\alpha(k))$ (`\er{spec}`).
* `Papers.arxiv_2101_05571.PeriodicGraph.spectrum_magSchrodingerOp_eq_ac_union_flat`:
  decomposition $\sigma(H_\alpha) = \sigma_{\mathrm{ac}}(H_\alpha) \cup
  \sigma_{\mathrm{fb}}(H_\alpha)$ (`\er{spec}`).
* `Papers.arxiv_2101_05571.PeriodicGraph.det_sub_fiberMatrix_measure_ne_zero_iff`: positive
  Haar measure of $\{k \in \mathbb{T}^d \mid \det(\lambda I - H_\alpha(k)) = 0\}$ implies
  vanishing for all $k \in \mathbb{T}^d$.
* `Papers.arxiv_2101_05571.PeriodicGraph.lemma_Lfbs_tfae` and
  `Papers.arxiv_2101_05571.PeriodicGraph.lemma_Lfbs`: six-way equivalence characterizing
  flat-band / infinite-multiplicity eigenvalues of $H_\alpha$ (`\lb{Lfbs}`).
* `Papers.arxiv_2101_05571.PeriodicGraph.flatSpectrum_eq_infiniteMultiplicity_eigenvalues`:
  identification of $\sigma_{\mathrm{fb}}(H_\alpha)$ with the set of eigenvalues of $H_\alpha$.

## Source correspondence

* `main.tex`, Subsection 1.2 (`\er{spec}`) and Subsection 2.3
  (`Lemma 2.2`, `\lb{Lfbs}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_05571

open scoped Topology ENNReal Papers.arxiv_2101_05571

universe u v

namespace PeriodicGraph

variable {d : ℕ} (G : PeriodicGraph.{u, v} d)

/-! ### Unitary invariance and fiber characterization of $\sigma(H_\alpha)$ (`\er{spec}`) -/

private instance instIsOpenPosMeasureTorus (d : ℕ) :
    MeasureTheory.Measure.IsOpenPosMeasure (torusMeasure d) := by
  rw [torusMeasure_def]
  have : MeasureTheory.Measure.IsOpenPosMeasure
      (AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (2 * Real.pi))) := by
    have hvol : (MeasureTheory.volume : MeasureTheory.Measure (AddCircle (2 * Real.pi))) =
        ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle :=
      AddCircle.volume_eq_smul_haarAddCircle
    have hpos : MeasureTheory.Measure.IsOpenPosMeasure
        (ENNReal.ofReal (2 * Real.pi) •
          (AddCircle.haarAddCircle : MeasureTheory.Measure (AddCircle (2 * Real.pi)))) := by
      rw [← hvol]
      infer_instance
    exact MeasureTheory.Measure.AbsolutelyContinuous.isOpenPosMeasure
      (MeasureTheory.Measure.absolutelyContinuous_of_le_smul
        (c := ENNReal.ofReal (2 * Real.pi)) le_rfl)
  infer_instance

private lemma spectrum_magSchrodingerOp_eq_directIntegral (α : MagneticPotential G)
    (Q : ElectricPotential G) :
    spectrum ℂ (G.magSchrodingerOp α Q) = spectrum ℂ (G.directIntegralFiberOp α Q) := by
  ext z
  simp only [spectrum.mem_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    let U := G.gelfandTransform.toLinearIsometry.toContinuousLinearMap
    let Uinv := G.gelfandTransform.symm.toLinearIsometry.toContinuousLinearMap
    let v : G.DirectIntegralSpace →L[ℂ] G.DirectIntegralSpace := U.comp (u.inv.comp Uinv)
    have h1 : (algebraMap ℂ (G.DirectIntegralSpace →L[ℂ] G.DirectIntegralSpace) z -
        G.directIntegralFiberOp α Q) * v = 1 := by
      refine ContinuousLinearMap.ext fun g => ?_
      rw [ContinuousLinearMap.mul_def]
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        v, U, Uinv, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      have hconj := DFunLike.congr_fun (G.theorem_TFDC_conj α Q)
        (U (u.inv (G.gelfandTransform.symm g)))
      simp only [U, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] at hconj
      rw [← hconj, ← map_smul, ← map_sub]
      have hmul := DFunLike.congr_fun u.val_inv (G.gelfandTransform.symm g)
      rw [hu, ContinuousLinearMap.mul_def] at hmul
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply] at hmul
      rw [hmul, LinearIsometryEquiv.apply_symm_apply]
    have h2 : v * (algebraMap ℂ (G.DirectIntegralSpace →L[ℂ] G.DirectIntegralSpace) z -
        G.directIntegralFiberOp α Q) = 1 := by
      refine ContinuousLinearMap.ext fun g => ?_
      rw [ContinuousLinearMap.mul_def]
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        v, U, Uinv, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      have htf := G.theorem_TFDC α Q (G.gelfandTransform.symm g)
      rw [LinearIsometryEquiv.apply_symm_apply] at htf
      have hsub : z • g - G.directIntegralFiberOp α Q g =
          G.gelfandTransform
            (z • G.gelfandTransform.symm g -
              G.magSchrodingerOp α Q (G.gelfandTransform.symm g)) := by
        rw [map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply, htf]
      rw [hsub, LinearIsometryEquiv.symm_apply_apply]
      have hmul := DFunLike.congr_fun u.inv_val (G.gelfandTransform.symm g)
      rw [hu, ContinuousLinearMap.mul_def] at hmul
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply] at hmul
      rw [hmul, LinearIsometryEquiv.apply_symm_apply]
    exact ⟨⟨(algebraMap ℂ _ z - G.directIntegralFiberOp α Q), v, h1, h2⟩, rfl⟩
  · rintro ⟨v, hv⟩
    let U := G.gelfandTransform.toLinearIsometry.toContinuousLinearMap
    let Uinv := G.gelfandTransform.symm.toLinearIsometry.toContinuousLinearMap
    let u : G.L2Vertex →L[ℂ] G.L2Vertex := Uinv.comp (v.inv.comp U)
    have h1 : (algebraMap ℂ (G.L2Vertex →L[ℂ] G.L2Vertex) z - G.magSchrodingerOp α Q) * u = 1 := by
      refine ContinuousLinearMap.ext fun f => ?_
      rw [ContinuousLinearMap.mul_def]
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        u, U, Uinv, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      apply G.gelfandTransform.injective
      rw [map_sub, map_smul, G.theorem_TFDC, LinearIsometryEquiv.apply_symm_apply]
      have hmul := DFunLike.congr_fun v.val_inv (G.gelfandTransform f)
      rw [hv, ContinuousLinearMap.mul_def] at hmul
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply] at hmul
      exact hmul
    have h2 : u * (algebraMap ℂ (G.L2Vertex →L[ℂ] G.L2Vertex) z - G.magSchrodingerOp α Q) = 1 := by
      refine ContinuousLinearMap.ext fun f => ?_
      rw [ContinuousLinearMap.mul_def]
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        u, U, Uinv, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      rw [map_sub, map_smul, G.theorem_TFDC]
      have hmul := DFunLike.congr_fun v.inv_val (G.gelfandTransform f)
      rw [hv, ContinuousLinearMap.mul_def] at hmul
      simp only [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply] at hmul
      rw [hmul, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨⟨(algebraMap ℂ _ z - G.magSchrodingerOp α Q), u, h1, h2⟩, rfl⟩

private lemma continuous_matrix_adjugate {n : Type*} [Fintype n] [DecidableEq n] {X : Type*}
    [TopologicalSpace X] {A : X → Matrix n n ℂ} (hA : Continuous A) :
    Continuous (fun x => (A x).adjugate) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.adjugate_apply]
  refine Continuous.matrix_det ?_
  refine continuous_pi fun r => continuous_pi fun c => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply c).comp ((continuous_apply r).comp hA)

private noncomputable def fiberResOp (α : MagneticPotential G) (Q : ElectricPotential G)
    (z : ℂ) (k : Torus d) : FiberSpace G →L[ℂ] FiberSpace G :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k)⁻¹)

private lemma continuous_fiberResOp (α : MagneticPotential G) (Q : ElectricPotential G) (z : ℂ)
    (hz : ∀ k : Torus d,
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det ≠ 0) :
    Continuous (G.fiberResOp α Q z) := by
  have hA : Continuous (fun k : Torus d =>
      algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k) :=
    continuous_const.sub (G.continuous_fiberMatrix α Q)
  have hdet : Continuous (fun k : Torus d =>
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det) :=
    hA.matrix_det
  have hinv : Continuous (fun k : Torus d =>
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k)⁻¹) := by
    have heq : (fun k : Torus d =>
        (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k)⁻¹) =
        fun k : Torus d =>
          ((algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det)⁻¹ •
            (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).adjugate := by
      ext k i j
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdet.inv₀ hz).smul (continuous_matrix_adjugate hA)
  let toOp : Matrix G.QuotV G.QuotV ℂ →ₗ[ℂ] (FiberSpace G →L[ℂ] FiberSpace G) :=
    { toFun M := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
      map_add' M₁ M₂ := by ext x i; simp
      map_smul' c M := by ext x i; simp }
  exact toOp.continuous_of_finiteDimensional.comp hinv

private noncomputable def fiberResOpNormBound (α : MagneticPotential G)
    (Q : ElectricPotential G) (z : ℂ) : ℝ :=
  sSup (Set.range fun k : Torus d => ‖G.fiberResOp α Q z k‖)

private lemma bddAbove_range_norm_fiberResOp (α : MagneticPotential G)
    (Q : ElectricPotential G) (z : ℂ)
    (hz : ∀ k : Torus d,
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det ≠ 0) :
    BddAbove (Set.range fun k : Torus d => ‖G.fiberResOp α Q z k‖) := by
  simpa [Function.comp_def] using
    (isCompact_univ.image (continuous_norm.comp (G.continuous_fiberResOp α Q z hz))).bddAbove

private lemma fiberResOpNormBound_nonneg (α : MagneticPotential G)
    (Q : ElectricPotential G) (z : ℂ)
    (hz : ∀ k : Torus d,
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det ≠ 0) :
    0 ≤ G.fiberResOpNormBound α Q z := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty (Torus d))
  exact (norm_nonneg _).trans
    (le_csSup (G.bddAbove_range_norm_fiberResOp α Q z hz) ⟨k₀, rfl⟩)

private lemma norm_fiberResOp_le_bound (α : MagneticPotential G)
    (Q : ElectricPotential G) (z : ℂ)
    (hz : ∀ k : Torus d,
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det ≠ 0)
    (k : Torus d) :
    ‖G.fiberResOp α Q z k‖ ≤ G.fiberResOpNormBound α Q z :=
  le_csSup (G.bddAbove_range_norm_fiberResOp α Q z hz) ⟨k, rfl⟩

private lemma aestronglyMeasurable_fiberResOp_apply (α : MagneticPotential G)
    (Q : ElectricPotential G) (z : ℂ)
    (hz : ∀ k : Torus d,
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det ≠ 0)
    (g : G.DirectIntegralSpace) :
    MeasureTheory.AEStronglyMeasurable (fun k : Torus d => G.fiberResOp α Q z k (g k))
      (torusMeasure d) :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
    (G.continuous_fiberResOp α Q z hz).aestronglyMeasurable
    (MeasureTheory.Lp.aestronglyMeasurable g)

private lemma memLp_fiberResOp_apply (α : MagneticPotential G) (Q : ElectricPotential G)
    (z : ℂ) (hz : ∀ k : Torus d,
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det ≠ 0)
    (g : G.DirectIntegralSpace) :
    MeasureTheory.MemLp (fun k : Torus d => G.fiberResOp α Q z k (g k)) 2
      (torusMeasure d) := by
  refine ((MeasureTheory.Lp.memLp g).norm.const_mul
    (G.fiberResOpNormBound α Q z)).mono'
    (G.aestronglyMeasurable_fiberResOp_apply α Q z hz g)
    (Filter.Eventually.of_forall fun k => ?_)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (G.norm_fiberResOp_le_bound α Q z hz k) (norm_nonneg _))

private noncomputable def directIntegralResOp (α : MagneticPotential G) (Q : ElectricPotential G)
    (z : ℂ) (hz : ∀ k : Torus d,
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det ≠ 0) :
    G.DirectIntegralSpace →L[ℂ] G.DirectIntegralSpace :=
  LinearMap.mkContinuous
    { toFun g := (G.memLp_fiberResOp_apply α Q z hz g).toLp
        (fun k => G.fiberResOp α Q z k (g k))
      map_add' g₁ g₂ := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [(G.memLp_fiberResOp_apply α Q z hz (g₁ + g₂)).coeFn_toLp,
          (G.memLp_fiberResOp_apply α Q z hz g₁).coeFn_toLp,
          (G.memLp_fiberResOp_apply α Q z hz g₂).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add g₁ g₂,
          MeasureTheory.Lp.coeFn_add
            ((G.memLp_fiberResOp_apply α Q z hz g₁).toLp _)
            ((G.memLp_fiberResOp_apply α Q z hz g₂).toLp _)]
          with k hk12 hk1 hk2 ha1 ha2
        rw [hk12, ha2, Pi.add_apply, hk1, hk2, ha1, Pi.add_apply, map_add]
      map_smul' c g := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [(G.memLp_fiberResOp_apply α Q z hz (c • g)).coeFn_toLp,
          (G.memLp_fiberResOp_apply α Q z hz g).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c g,
          MeasureTheory.Lp.coeFn_smul c
            ((G.memLp_fiberResOp_apply α Q z hz g).toLp _)]
          with k hkc hkg hs1 hs2
        simp only [RingHom.id_apply]
        rw [hkc, hs2, Pi.smul_apply, hkg, hs1, Pi.smul_apply, map_smul] }
    (G.fiberResOpNormBound α Q z)
    (fun g => by
      change ‖(G.memLp_fiberResOp_apply α Q z hz g).toLp _‖ ≤ _
      rw [MeasureTheory.Lp.norm_toLp]
      have hC : 0 ≤ G.fiberResOpNormBound α Q z := G.fiberResOpNormBound_nonneg α Q z hz
      have heLp : MeasureTheory.eLpNorm (fun k => G.fiberResOp α Q z k (g k)) 2
          (torusMeasure d) ≤
          MeasureTheory.eLpNorm (fun k => G.fiberResOpNormBound α Q z * ‖g k‖) 2
            (torusMeasure d) := by
        refine MeasureTheory.eLpNorm_mono_ae
          (G.memLp_fiberResOp_apply α Q z hz g).aestronglyMeasurable
          (Filter.Eventually.of_forall fun k => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (G.norm_fiberResOp_le_bound α Q z hz k) (norm_nonneg _))
      have hsmul : MeasureTheory.eLpNorm (fun k => G.fiberResOpNormBound α Q z * ‖g k‖) 2
          (torusMeasure d) =
          ENNReal.ofReal (G.fiberResOpNormBound α Q z) *
            MeasureTheory.eLpNorm g 2 (torusMeasure d) := by
        have h1 := MeasureTheory.eLpNorm_const_smul (G.fiberResOpNormBound α Q z)
          (fun k => ‖g k‖) 2 (torusMeasure d)
        change MeasureTheory.eLpNorm (fun k => G.fiberResOpNormBound α Q z * ‖g k‖) 2
          (torusMeasure d) = _ at h1
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC,
          MeasureTheory.eLpNorm_norm (↑↑g) (MeasureTheory.Lp.aestronglyMeasurable g)] at h1
        exact h1
      refine (ENNReal.toReal_mono ?_ (heLp.trans_eq hsmul)).trans_eq ?_
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (MeasureTheory.Lp.eLpNorm_ne_top g)
      · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, MeasureTheory.Lp.norm_def])

private lemma directIntegralResOp_ae_apply (α : MagneticPotential G) (Q : ElectricPotential G)
    (z : ℂ) (hz : ∀ k : Torus d,
      (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det ≠ 0)
    (g : G.DirectIntegralSpace) :
    ∀ᵐ k ∂torusMeasure d, G.directIntegralResOp α Q z hz g k = G.fiberResOp α Q z k (g k) :=
  (G.memLp_fiberResOp_apply α Q z hz g).coeFn_toLp

private lemma spectrum_directIntegralFiberOp_eq (α : MagneticPotential G)
    (Q : ElectricPotential G) :
    spectrum ℂ (G.directIntegralFiberOp α Q) =
      ⋃ k : Torus d, spectrum ℂ (G.fiberMatrix α Q k) := by
  ext z
  simp only [spectrum.mem_iff, Set.mem_iUnion]
  constructor
  · intro hnotUnit
    by_contra! hall
    have hdet : ∀ k : Torus d,
        (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k).det ≠ 0 := by
      intro k
      simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hall
      exact hall k
    let R := G.directIntegralResOp α Q z hdet
    let T := algebraMap ℂ (G.DirectIntegralSpace →L[ℂ] G.DirectIntegralSpace) z -
      G.directIntegralFiberOp α Q
    have hTR : T * R = 1 := by
      refine ContinuousLinearMap.ext fun g => ?_
      rw [MeasureTheory.Lp.ext_iff, ContinuousLinearMap.mul_def]
      filter_upwards [G.directIntegralFiberOp_ae_apply α Q (R g),
        G.directIntegralResOp_ae_apply α Q z hdet g,
        MeasureTheory.Lp.coeFn_sub (z • R g) (G.directIntegralFiberOp α Q (R g)),
        MeasureTheory.Lp.coeFn_smul z (R g)] with k hk1 hk2 hksub hksmul
      simp only [T, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply]
      rw [hksub, Pi.sub_apply, hksmul, Pi.smul_apply, hk1, hk2]
      let M := algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k
      have hvec :
          (z • G.fiberResOp α Q z k (g k) -
            G.fiberOp α Q k (G.fiberResOp α Q z k (g k))).ofLp = (g k).ofLp := by
        have hres : (G.fiberResOp α Q z k (g k)).ofLp = M⁻¹.mulVec (g k).ofLp := rfl
        have hM : z • (G.fiberResOp α Q z k (g k)).ofLp -
            (G.fiberMatrix α Q k).mulVec (G.fiberResOp α Q z k (g k)).ofLp =
            M.mulVec (G.fiberResOp α Q z k (g k)).ofLp := by
          simp only [M, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        rw [WithLp.ofLp_sub, WithLp.ofLp_smul, G.fiberOp_apply, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, hM, hres, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet k)), Matrix.one_mulVec]
      ext i
      exact congrFun hvec i
    have hRT : R * T = 1 := by
      refine ContinuousLinearMap.ext fun g => ?_
      rw [MeasureTheory.Lp.ext_iff, ContinuousLinearMap.mul_def]
      filter_upwards [G.directIntegralResOp_ae_apply α Q z hdet (T g),
        G.directIntegralFiberOp_ae_apply α Q g,
        MeasureTheory.Lp.coeFn_sub (z • g) (G.directIntegralFiberOp α Q g),
        MeasureTheory.Lp.coeFn_smul z g] with k hk1 hk2 hksub hksmul
      simp only [one_apply_eq_self, ContinuousLinearMap.comp_apply]
      rw [hk1]
      have hT : T g k = z • g k - G.fiberOp α Q k (g k) := by
        simp only [T, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
        rw [hksub, Pi.sub_apply, hksmul, Pi.smul_apply, hk2]
      rw [hT]
      let M := algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k
      have hvec :
          (G.fiberResOp α Q z k (z • g k - G.fiberOp α Q k (g k))).ofLp = (g k).ofLp := by
        have hres :
            (G.fiberResOp α Q z k (z • g k - G.fiberOp α Q k (g k))).ofLp =
              M⁻¹.mulVec (z • g k - G.fiberOp α Q k (g k)).ofLp := rfl
        have hM : z • (g k).ofLp - (G.fiberMatrix α Q k).mulVec (g k).ofLp =
            M.mulVec (g k).ofLp := by
          simp only [M, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        rw [hres, WithLp.ofLp_sub, WithLp.ofLp_smul, G.fiberOp_apply, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, hM, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet k)), Matrix.one_mulVec]
      ext i
      exact congrFun hvec i
    exact hnotUnit ⟨⟨T, R, hTR, hRT⟩, rfl⟩
  · rintro ⟨k₀, hk₀⟩ ⟨u, hu⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not] at hk₀
    obtain ⟨x₀, hx₀_ne, hx₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hk₀
    let v₀ : FiberSpace G := WithLp.toLp 2 x₀
    have hv₀_ne : v₀ ≠ 0 := fun h => hx₀_ne (congrArg WithLp.ofLp h)
    have hv₀_eig : G.fiberOp α Q k₀ v₀ = z • v₀ := by
      have h1 : Matrix.toEuclideanLin
          (algebraMap ℂ (Matrix G.QuotV G.QuotV ℂ) z - G.fiberMatrix α Q k₀) v₀ = 0 := by
        ext i
        exact congrFun hx₀_ker i
      have h2 : z • v₀ - G.fiberOp α Q k₀ v₀ = 0 := by
        ext i
        have hi := congrArg (fun y : FiberSpace G => y.ofLp i) h1
        simpa [G.fiberOp_apply, Matrix.toLpLin_apply, sub_mul, Matrix.algebraMap_eq_diagonal,
          Matrix.mulVec_diagonal] using hi
      exact (sub_eq_zero.mp h2).symm
    let R : G.DirectIntegralSpace →L[ℂ] G.DirectIntegralSpace := u.inv
    let ε : ℝ := 1 / (2 * (‖R‖ + 1))
    have hε : 0 < ε := by positivity
    let U : Set (Torus d) := {k : Torus d | ‖G.fiberOp α Q k v₀ - z • v₀‖ < ε * ‖v₀‖}
    have hU_open : IsOpen U := isOpen_lt
      (((G.continuous_fiberOp α Q).clm_apply continuous_const).sub continuous_const).norm
      continuous_const
    have hk₀_U : k₀ ∈ U := by
      change ‖G.fiberOp α Q k₀ v₀ - z • v₀‖ < ε * ‖v₀‖
      rw [hv₀_eig, sub_self, norm_zero]
      exact mul_pos hε (norm_pos_iff.mpr hv₀_ne)
    have hU_pos : 0 < torusMeasure d U := hU_open.measure_pos (torusMeasure d) ⟨k₀, hk₀_U⟩
    have hU_lt_top : torusMeasure d U < ⊤ :=
      (MeasureTheory.measure_mono (Set.subset_univ U)).trans_lt (MeasureTheory.measure_lt_top _ _)
    let f : Torus d → FiberSpace G := U.indicator (fun _ => v₀)
    have hf_meas : MeasureTheory.StronglyMeasurable f :=
      MeasureTheory.stronglyMeasurable_const.indicator hU_open.measurableSet
    have hf_mem : MeasureTheory.MemLp f 2 (torusMeasure d) :=
      (MeasureTheory.memLp_indicator_const 2 hU_open.measurableSet.nullMeasurableSet v₀
        (Or.inr hU_lt_top.ne))
    let g : G.DirectIntegralSpace := hf_mem.toLp f
    have hg_norm : ‖g‖ = ‖v₀‖ * (torusMeasure d U).toReal ^ ((1 : ℝ) / 2) := by
      change ‖hf_mem.toLp f‖ = _
      rw [MeasureTheory.Lp.norm_toLp,
        MeasureTheory.eLpNorm_indicator_const hU_open.measurableSet.nullMeasurableSet
          (by norm_num) (by norm_num),
        ENNReal.toReal_mul, ENNReal.toReal_rpow]
      simp
    have hg_pos : 0 < ‖g‖ := by
      rw [hg_norm]
      refine mul_pos (norm_pos_iff.mpr hv₀_ne) (Real.rpow_pos_of_pos ?_ _)
      exact ENNReal.toReal_pos hU_pos.ne' hU_lt_top.ne
    let T := algebraMap ℂ (G.DirectIntegralSpace →L[ℂ] G.DirectIntegralSpace) z -
      G.directIntegralFiberOp α Q
    have hTg_norm : ‖T g‖ ≤ ε * ‖g‖ := by
      have hae : (T g : Torus d → FiberSpace G) =ᵐ[torusMeasure d]
          fun k => z • f k - G.fiberOp α Q k (f k) := by
        filter_upwards [G.directIntegralFiberOp_ae_apply α Q g, hf_mem.coeFn_toLp,
          MeasureTheory.Lp.coeFn_sub (z • g) (G.directIntegralFiberOp α Q g),
          MeasureTheory.Lp.coeFn_smul z g] with k hk1 hk2 hksub hksmul
        simp only [T, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
        rw [hksub, Pi.sub_apply, hksmul, Pi.smul_apply, hk1, hk2]
      have hmem2 : MeasureTheory.MemLp (fun k => z • f k - G.fiberOp α Q k (f k)) 2
          (torusMeasure d) := (MeasureTheory.Lp.memLp (T g)).ae_eq hae
      have heq_toLp : T g = hmem2.toLp (fun k => z • f k - G.fiberOp α Q k (f k)) := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [hae, hmem2.coeFn_toLp] with k hk1 hk2
        exact hk1.trans hk2.symm
      rw [heq_toLp, MeasureTheory.Lp.norm_toLp]
      have heLp : MeasureTheory.eLpNorm (fun k => z • f k - G.fiberOp α Q k (f k)) 2
          (torusMeasure d) ≤
          MeasureTheory.eLpNorm (fun k => ε * ‖f k‖) 2 (torusMeasure d) := by
        refine MeasureTheory.eLpNorm_mono_ae hmem2.aestronglyMeasurable
          (Filter.Eventually.of_forall fun k => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg hε.le (norm_nonneg _))]
        by_cases hk : k ∈ U
        · simp only [f, Set.indicator_of_mem hk]
          rw [norm_sub_rev]
          exact hk.le
        · simp [f, Set.indicator_of_notMem hk]
      have hsmul : MeasureTheory.eLpNorm (fun k => ε * ‖f k‖) 2 (torusMeasure d) =
          ENNReal.ofReal ε * MeasureTheory.eLpNorm g 2 (torusMeasure d) := by
        have h1 := MeasureTheory.eLpNorm_const_smul ε (fun k => ‖f k‖) 2 (torusMeasure d)
        change MeasureTheory.eLpNorm (fun k => ε * ‖f k‖) 2 (torusMeasure d) = _ at h1
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hε.le,
          MeasureTheory.eLpNorm_norm f hf_meas.aestronglyMeasurable] at h1
        have hg_eLp : MeasureTheory.eLpNorm g 2 (torusMeasure d) =
            MeasureTheory.eLpNorm f 2 (torusMeasure d) :=
          MeasureTheory.eLpNorm_congr_ae hf_mem.coeFn_toLp
        rw [hg_eLp]
        exact h1
      refine (ENNReal.toReal_mono ?_ (heLp.trans_eq hsmul)).trans_eq ?_
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (MeasureTheory.Lp.eLpNorm_ne_top g)
      · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, MeasureTheory.Lp.norm_def]
    have hRTg : R (T g) = g := by
      have hRT : R * T = 1 := by
        dsimp only [R, T]
        rw [← hu]
        exact u.inv_mul
      exact DFunLike.congr_fun hRT g
    have hcontra : ‖g‖ ≤ ‖R‖ * (ε * ‖g‖) := by
      calc ‖g‖ = ‖R (T g)‖ := by rw [hRTg]
        _ ≤ ‖R‖ * ‖T g‖ := ContinuousLinearMap.le_opNorm R (T g)
        _ ≤ ‖R‖ * (ε * ‖g‖) := mul_le_mul_of_nonneg_left hTg_norm (norm_nonneg R)
    have hlt : ‖R‖ * (ε * ‖g‖) < 1 * ‖g‖ := by
      have hRε : ‖R‖ * ε < 1 := by
        dsimp only [ε]
        rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
        linarith [norm_nonneg R]
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hRε hg_pos
    linarith

private lemma spectrum_complex_fiberMatrix_eq (α : MagneticPotential G)
    (Q : ElectricPotential G) (k : Torus d) :
    spectrum ℂ (G.fiberMatrix α Q k) =
      ((↑) : ℝ → ℂ) '' spectrum ℝ (G.fiberMatrix α Q k) := by
  have hA := G.isHermitian_fiberMatrix α Q k
  rw [hA.spectrum_real_eq_range_eigenvalues]
  ext z
  rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, isUnit_iff_ne_zero, Classical.not_not,
    hA.charpoly_eq, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.mem_univ, true_and,
    sub_eq_zero, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨hA.eigenvalues i, ⟨i, rfl⟩, hi.symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- Full spectrum $\sigma(H_\alpha) = \bigcup_{k \in \mathbb{T}^d} \sigma(H_\alpha(k))$
of the magnetic Schrödinger operator $H_\alpha = \Delta_\alpha + Q$ (`\er{spec}`). -/
theorem spectrum_magSchrodingerOp_eq (α : MagneticPotential G) (Q : ElectricPotential G) :
    spectrum ℂ (G.magSchrodingerOp α Q) =
      ((↑) : ℝ → ℂ) '' (⋃ k : Torus d, spectrum ℝ (G.fiberMatrix α Q k)) := by
  rw [G.spectrum_magSchrodingerOp_eq_directIntegral α Q,
    G.spectrum_directIntegralFiberOp_eq α Q]
  simp_rw [G.spectrum_complex_fiberMatrix_eq α Q]
  rw [Set.image_iUnion]

/-- Spectral decomposition $\sigma(H_\alpha) = \sigma_{\mathrm{ac}}(H_\alpha) \cup
\sigma_{\mathrm{fb}}(H_\alpha)$ into absolutely continuous and flat-band spectra (`\er{spec}`). -/
theorem spectrum_magSchrodingerOp_eq_ac_union_flat (α : MagneticPotential G)
    (Q : ElectricPotential G) :
    spectrum ℂ (G.magSchrodingerOp α Q) =
      ((↑) : ℝ → ℂ) '' (G.acSpectrum α Q ∪ G.flatSpectrum α Q) := by
  rw [G.spectrum_magSchrodingerOp_eq α Q, G.spectrum_eq_acSpectrum_union_flatSpectrum α Q]

/-! ### Trigonometric-polynomial zero sets on $\mathbb{T}^d$ and Lemma `Lfbs` (`\lb{Lfbs}`) -/

private lemma continuous_sum_finset {ι X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] (s : Finset ι) (f : ι → X → F)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private lemma haarAddCircle_nullSingleton :
    MeasureTheory.NullSingletonClass (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  refine ⟨fun t => ?_⟩
  by_contra hpos
  let pts : ℕ → AddCircle (2 * Real.pi) :=
    fun n => t + ((1 / ((n : ℝ) + 2) : ℝ) : AddCircle (2 * Real.pi))
  have hinj_pts : Function.Injective pts := by
    intro m n hmn
    have heq : (((1 / ((m : ℝ) + 2) : ℝ) : AddCircle (2 * Real.pi))) =
        (((1 / ((n : ℝ) + 2) : ℝ) : AddCircle (2 * Real.pi))) := add_left_cancel hmn
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at heq
    obtain ⟨k, hk⟩ := heq
    rw [zsmul_eq_mul] at hk
    have hpi : (2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hm1 : 0 < 1 / ((m : ℝ) + 2) ∧ 1 / ((m : ℝ) + 2) < 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hn1 : 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hk0 : k = 0 := by
      by_contra hk_ne
      rcases Int.lt_or_gt_of_ne hk_ne with hlt | hgt
      · have hle : (k : ℝ) ≤ (-1 : ℤ) := Int.cast_le.mpr (by omega : k ≤ -1)
        push_cast at hle
        nlinarith
      · have hge : ((1 : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr (by omega : (1 : ℤ) ≤ k)
        push_cast at hge
        nlinarith
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    have hdiv_eq : 1 / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := sub_eq_zero.mp hk.symm
    have hnat : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      simpa [one_div] using congrArg Inv.inv hdiv_eq
    exact Nat.cast_injective (add_right_cancel hnat)
  have hmeas_pts : ∀ n : ℕ, AddCircle.haarAddCircle ({pts n} : Set _) =
      AddCircle.haarAddCircle ({t} : Set _) := by
    intro n
    have hpre : (fun h => (-((1 / ((n : ℝ) + 2) : ℝ) : AddCircle (2 * Real.pi))) + h) ⁻¹'
        ({t} : Set _) = {pts n} := by
      ext x
      simp [pts, add_comm]
    rw [← hpre, MeasureTheory.measure_preimage_add]
  have hsum_top : (∑' n : ℕ, AddCircle.haarAddCircle ({pts n} : Set _)) = ⊤ := by
    simp_rw [hmeas_pts]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have hle1 : (∑' n : ℕ, AddCircle.haarAddCircle ({pts n} : Set _)) ≤ 1 := by
    rw [← MeasureTheory.measure_iUnion
      (fun m n hmn => Set.disjoint_singleton.mpr (hinj_pts.ne hmn))
      (fun _ => measurableSet_singleton _)]
    exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq MeasureTheory.measure_univ
  rw [hsum_top] at hle1
  exact absurd hle1 (by simp)

private lemma haarAddCircle_zero_set_ne_zero_iff_forall_zero
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {g : AddCircle (2 * Real.pi) → ℂ}
    (hg : ∀ x : ℝ, g (x : AddCircle (2 * Real.pi)) = F x) :
    AddCircle.haarAddCircle {t : AddCircle (2 * Real.pi) | g t = 0} ≠ 0 ↔
      ∀ t : AddCircle (2 * Real.pi), g t = 0 := by
  constructor
  · intro hne
    by_contra! ⟨t₀, ht₀⟩
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
    have hFx₀ : F x₀ ≠ 0 := by rwa [← hg x₀]
    have hnon_local : ∀ y : ℝ, ¬ ∀ᶠ w in 𝓝 (y : ℂ), F w = 0 := by
      intro y hev
      exact hFx₀ (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun z _ => hF.analyticAt z) isPreconnected_univ (Set.mem_univ (y : ℂ)) hev
        (Set.mem_univ (x₀ : ℂ)))
    have hisol_C : ∀ y : ℝ, ∀ᶠ w in (𝓝[≠] (y : ℂ)), F w ≠ 0 := fun y =>
      ((hF.analyticAt (y : ℂ)).eventually_eq_zero_or_eventually_ne_zero).resolve_left
        (hnon_local y)
    have hisol_R : ∀ y : ℝ, ∃ δ > 0, ∀ x : ℝ, x ≠ y → |x - y| < δ → F x ≠ 0 := by
      intro y
      have htend : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] y) (𝓝[≠] (y : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun x : ℝ => (x : ℂ))
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hx => Complex.ofReal_inj.ne.mpr hx)
      have hevR := eventually_nhdsWithin_iff.mp (htend.eventually (hisol_C y))
      rw [Metric.eventually_nhds_iff] at hevR
      obtain ⟨δ, hδ, hball⟩ := hevR
      exact ⟨δ, hδ, fun x hxy hdist => hball (by simpa [Real.dist_eq] using hdist) hxy⟩
    let Z : Set ℝ := {x : ℝ | F x = 0}
    have hZ_count : Z.Countable := by
      have hex : ∀ y : Z, ∃ q : ℚ × ℚ, (q.1 : ℝ) < y.1 ∧ (y.1 : ℝ) < q.2 ∧
          ∀ x : Z, (q.1 : ℝ) < x.1 → (x.1 : ℝ) < q.2 → x = y := by
        rintro ⟨y, hy⟩
        obtain ⟨δ, hδ, hball⟩ := hisol_R y
        obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (sub_lt_self y hδ)
        obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (lt_add_of_pos_right y hδ)
        refine ⟨(q₁, q₂), hq₁r, hq₂l, fun ⟨x, hx⟩ hx₁ hx₂ => Subtype.ext ?_⟩
        by_contra hxy
        exact hball x hxy (abs_lt.mpr ⟨by linarith, by linarith⟩) hx
      choose φ hφ1 hφ2 hφ_uniq using hex
      have hinj : Function.Injective φ := by
        intro y₁ y₂ heq
        have h1 := hφ1 y₂
        have h2 := hφ2 y₂
        rw [← heq] at h1 h2
        exact (hφ_uniq y₁ y₂ h1 h2).symm
      exact Set.countable_iff_exists_injective.mpr
        ⟨fun y => Encodable.encode (φ y), Encodable.encode_injective.comp hinj⟩
    have hsub : {t : AddCircle (2 * Real.pi) | g t = 0} ⊆
        ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Z := by
      intro t ht
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      refine ⟨x, ?_, rfl⟩
      change F x = 0
      rwa [← hg x]
    have hcount_T : {t : AddCircle (2 * Real.pi) | g t = 0}.Countable :=
      (hZ_count.image _).mono hsub
    have : MeasureTheory.NullSingletonClass (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
      haarAddCircle_nullSingleton
    exact hne (hcount_T.measure_zero _)
  · intro hall
    have huniv : {t : AddCircle (2 * Real.pi) | g t = 0} = Set.univ := by
      ext t
      simp [hall t]
    rw [huniv, MeasureTheory.measure_univ]
    exact one_ne_zero

private theorem torusTrigPoly_measure_zero_ne_iff :
    ∀ {d : ℕ} (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      torusMeasure d {k : Torus d | ∑ m ∈ s, c m * torusChar m k = 0} ≠ 0 ↔
        ∀ k : Torus d, ∑ m ∈ s, c m * torusChar m k = 0
  | 0, s, c => by
    constructor
    · intro hne k
      obtain ⟨k₀, hk₀⟩ := MeasureTheory.nonempty_of_measure_ne_zero hne
      rwa [Subsingleton.elim k k₀]
    · intro hall
      have huniv : {k : Torus 0 | ∑ m ∈ s, c m * torusChar m k = 0} = Set.univ := by
        ext k
        simp [hall k]
      rw [huniv, MeasureTheory.measure_univ]
      exact one_ne_zero
  | d + 1, s, c => by
    constructor
    · intro hne
      let P : Torus (d + 1) → ℂ := fun k => ∑ m ∈ s, c m * torusChar m k
      have hP_cont : Continuous P :=
        continuous_sum_finset s _ fun m _ => continuous_const.mul (continuous_torusChar m)
      have hP_meas : MeasurableSet {k : Torus (d + 1) | P k = 0} :=
        (isClosed_eq hP_cont continuous_const).measurableSet
      let e₀ := (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (d + 1) => AddCircle (2 * Real.pi)) 0).symm
      have hmp : MeasureTheory.MeasurePreserving e₀
          (AddCircle.haarAddCircle.prod (torusMeasure d)) (torusMeasure (d + 1)) := by
        rw [torusMeasure_def, torusMeasure_def]
        exact (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (d + 1) => AddCircle.haarAddCircle) 0).symm
      have hprod_eq : torusMeasure (d + 1) {k : Torus (d + 1) | P k = 0} =
          ∫⁻ t : AddCircle (2 * Real.pi),
            torusMeasure d {k' : Torus d | P (Fin.cons t k') = 0} ∂AddCircle.haarAddCircle := by
        rw [← hmp.map_eq, MeasureTheory.Measure.map_apply hmp.measurable hP_meas,
          MeasureTheory.Measure.prod_apply (hmp.measurable hP_meas)]
        refine MeasureTheory.lintegral_congr fun t => ?_
        congr 1
        ext k'
        simp [e₀]
      rw [hprod_eq] at hne
      have hae_pos : AddCircle.haarAddCircle
          {t : AddCircle (2 * Real.pi) |
            torusMeasure d {k' : Torus d | P (Fin.cons t k') = 0} ≠ 0} ≠ 0 := by
        intro hzero
        apply hne
        have hae0 : (fun t : AddCircle (2 * Real.pi) =>
            torusMeasure d {k' : Torus d | P (Fin.cons t k') = 0}) =ᵐ[AddCircle.haarAddCircle]
            0 := by
          filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hzero] with t ht
          simpa using ht
        rw [MeasureTheory.lintegral_congr_ae hae0]
        exact MeasureTheory.lintegral_zero
      have hcons_expand : ∀ (t : AddCircle (2 * Real.pi)) (k' : Torus d),
          P (Fin.cons t k') =
            ∑ m' ∈ s.image Fin.tail,
              (∑ m ∈ s with Fin.tail m = m',
                c m * @fourier (2 * Real.pi) (-m 0) t) * torusChar m' k' := by
        intro t k'
        simp only [P, torusChar_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [← Finset.sum_fiberwise_of_maps_to (g := Fin.tail) (t := s.image Fin.tail)
          (fun m hm => Finset.mem_image_of_mem _ hm)]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have htail : Fin.tail m = m' := (Finset.mem_filter.mp hm).2
        have htail_val : ∀ j : Fin d, m j.succ = m' j := fun j => congrFun htail j
        simp_rw [htail_val]
        ring
      have hfiber_all : ∀ t ∈ {t : AddCircle (2 * Real.pi) |
          torusMeasure d {k' : Torus d | P (Fin.cons t k') = 0} ≠ 0},
          ∀ k' : Torus d, P (Fin.cons t k') = 0 := by
        intro t ht k'
        have ht' : torusMeasure d {k' : Torus d | P (Fin.cons t k') = 0} ≠ 0 := ht
        have hrew : {k' : Torus d | P (Fin.cons t k') = 0} =
            {k' : Torus d |
              ∑ m' ∈ s.image Fin.tail,
                (∑ m ∈ s with Fin.tail m = m',
                  c m * @fourier (2 * Real.pi) (-m 0) t) * torusChar m' k' = 0} := by
          ext k''
          simp [hcons_expand]
        rw [hrew] at ht'
        rw [hcons_expand]
        exact (torusTrigPoly_measure_zero_ne_iff (s.image Fin.tail) _).mp ht' k'
      intro k
      rw [(Fin.cons_self_tail k).symm]
      have hslice_ne : AddCircle.haarAddCircle
          {t : AddCircle (2 * Real.pi) | P (Fin.cons t (Fin.tail k)) = 0} ≠ 0 := by
        intro hzero
        exact hae_pos (MeasureTheory.measure_mono_null
          (fun t ht => hfiber_all t ht (Fin.tail k)) hzero)
      let F : ℂ → ℂ := fun w =>
        ∑ m ∈ s, (c m * torusChar (Fin.tail m) (Fin.tail k)) *
          Complex.exp (Complex.I * ((-m 0 : ℤ) : ℂ) * w)
      have hF_diff : Differentiable ℂ F :=
        Differentiable.fun_sum fun m _ =>
          (differentiable_const _).mul (((differentiable_const _).mul differentiable_id).cexp)
      have hFg : ∀ x : ℝ, P (Fin.cons (x : AddCircle (2 * Real.pi)) (Fin.tail k)) = F x := by
        intro x
        simp only [F, P, torusChar_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [fourier_coe_apply]
        have harg : 2 * ↑Real.pi * Complex.I * ↑(-m 0) * ↑x / ↑(2 * Real.pi) =
            Complex.I * ↑(-m 0) * ↑x := by
          push_cast
          field_simp [Real.two_pi_pos.ne']
        rw [harg]
        have htail_val : ∀ j : Fin d, m j.succ = Fin.tail m j := fun _ => rfl
        simp_rw [htail_val]
        ring
      exact (haarAddCircle_zero_set_ne_zero_iff_forall_zero hF_diff hFg).mp hslice_ne (k 0)
    · intro hall
      have huniv : {k : Torus (d + 1) | ∑ m ∈ s, c m * torusChar m k = 0} = Set.univ := by
        ext k
        simp [hall k]
      rw [huniv, MeasureTheory.measure_univ]
      exact one_ne_zero

private def IsTrigPoly {d : ℕ} (f : Torus d → ℂ) : Prop :=
  ∃ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
    ∀ k : Torus d, f k = ∑ m ∈ s, c m * torusChar m k

private lemma isTrigPoly_const {d : ℕ} (a : ℂ) : IsTrigPoly (fun _ : Torus d => a) :=
  ⟨{0}, fun _ => a, fun k => by simp⟩

private lemma isTrigPoly_torusChar {d : ℕ} (m : Fin d → ℤ) : IsTrigPoly (torusChar m) :=
  ⟨{m}, fun _ => 1, fun k => by simp⟩

private lemma IsTrigPoly.const_mul {d : ℕ} {f : Torus d → ℂ} (hf : IsTrigPoly f) (a : ℂ) :
    IsTrigPoly (fun k => a * f k) := by
  obtain ⟨s, c, h⟩ := hf
  refine ⟨s, fun m => a * c m, fun k => ?_⟩
  dsimp only
  rw [h k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private lemma IsTrigPoly.add {d : ℕ} {f g : Torus d → ℂ} (hf : IsTrigPoly f) (hg : IsTrigPoly g) :
    IsTrigPoly (fun k => f k + g k) := by
  classical
  obtain ⟨s₁, c₁, h₁⟩ := hf
  obtain ⟨s₂, c₂, h₂⟩ := hg
  refine ⟨s₁ ∪ s₂, fun m => (if m ∈ s₁ then c₁ m else 0) + (if m ∈ s₂ then c₂ m else 0),
    fun k => ?_⟩
  dsimp only
  rw [h₁ k, h₂ k]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_congr rfl fun m hm => show c₁ m * torusChar m k =
        (if m ∈ s₁ then c₁ m else 0) * torusChar m k by simp [hm]]
    exact Finset.sum_subset Finset.subset_union_left (fun m _ hm => by simp [hm])
  · rw [Finset.sum_congr rfl fun m hm => show c₂ m * torusChar m k =
        (if m ∈ s₂ then c₂ m else 0) * torusChar m k by simp [hm]]
    exact Finset.sum_subset Finset.subset_union_right (fun m _ hm => by simp [hm])

private lemma IsTrigPoly.mul {d : ℕ} {f g : Torus d → ℂ} (hf : IsTrigPoly f) (hg : IsTrigPoly g) :
    IsTrigPoly (fun k => f k * g k) := by
  classical
  obtain ⟨s₁, c₁, h₁⟩ := hf
  obtain ⟨s₂, c₂, h₂⟩ := hg
  refine ⟨(s₁ ×ˢ s₂).image (fun p => p.1 + p.2),
    fun m => ∑ p ∈ s₁ ×ˢ s₂ with p.1 + p.2 = m, c₁ p.1 * c₂ p.2, fun k => ?_⟩
  dsimp only
  rw [h₁ k, h₂ k, Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin d → ℤ) × (Fin d → ℤ) => p.1 + p.2)
      (t := (s₁ ×ˢ s₂).image (fun p => p.1 + p.2)) (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hadd : p.1 + p.2 = m := (Finset.mem_filter.mp hp).2
  rw [← hadd, torusChar_add]
  ring

private lemma isTrigPoly_sum {d : ℕ} {ι : Type*} (t : Finset ι) (f : ι → Torus d → ℂ)
    (hf : ∀ i ∈ t, IsTrigPoly (f i)) : IsTrigPoly (fun k => ∑ i ∈ t, f i k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isTrigPoly_const 0
  | @insert a t ha ih =>
    have hfun : (fun k => ∑ i ∈ insert a t, f i k) = fun k => f a k + ∑ i ∈ t, f i k :=
      funext fun _ => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isTrigPoly_prod {d : ℕ} {ι : Type*} (t : Finset ι) (f : ι → Torus d → ℂ)
    (hf : ∀ i ∈ t, IsTrigPoly (f i)) : IsTrigPoly (fun k => ∏ i ∈ t, f i k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isTrigPoly_const 1
  | @insert a t ha ih =>
    have hfun : (fun k => ∏ i ∈ insert a t, f i k) = fun k => f a k * ∏ i ∈ t, f i k :=
      funext fun _ => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isTrigPoly_det_sub_fiberMatrix (α : MagneticPotential G) (Q : ElectricPotential G)
    (lam : ℝ) : IsTrigPoly (fun k : Torus d =>
      Matrix.det (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k)) := by
  classical
  simp_rw [Matrix.det_apply]
  refine isTrigPoly_sum Finset.univ _ fun σ _ => ?_
  have hsmul : (fun k : Torus d => Equiv.Perm.sign σ • ∏ i : G.QuotV,
      (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) (σ i) i) =
    fun k : Torus d => (Equiv.Perm.sign σ : ℂ) * ∏ i : G.QuotV,
      (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) (σ i) i :=
    funext fun _ => zsmul_eq_mul _ _
  rw [hsmul]
  refine (isTrigPoly_prod Finset.univ _ fun i _ => ?_).const_mul _
  have hentry : (fun k : Torus d =>
      (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) (σ i) i) = fun k : Torus d =>
      (Matrix.scalar G.QuotV (lam : ℂ) (σ i) i -
        (if σ i = i then (G.diagPotential Q (σ i) : ℂ) else 0)) +
      ∑ e : {e' : QuotE G // G.quotSrc e' = σ i ∧ G.quotTgt e' = i},
        Complex.exp (Complex.I * (α.quotVal e.1 : ℂ)) * torusChar (-G.quotEdgeIndex e.1) k := by
    ext k
    simp only [Matrix.sub_apply, G.fiberMatrix_apply]
    ring
  rw [hentry]
  exact (isTrigPoly_const _).add (isTrigPoly_sum Finset.univ _ fun e _ =>
    (isTrigPoly_torusChar (-G.quotEdgeIndex e.1)).const_mul _)

/-- If $\det(\lambda I - H_\alpha(k)) = 0$ on a subset of $\mathbb{T}^d$ of positive Haar
measure, then $\det(\lambda I - H_\alpha(k)) = 0$ for every $k \in \mathbb{T}^d$ (`\lb{Lfbs}`). -/
theorem det_sub_fiberMatrix_measure_ne_zero_iff (α : MagneticPotential G) (Q : ElectricPotential G)
    (lam : ℝ) :
    torusMeasure d
        {k : Torus d |
          Matrix.det (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) = 0} ≠ 0 ↔
      ∀ k : Torus d, Matrix.det (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) = 0 := by
  classical
  obtain ⟨s, c, hc⟩ := G.isTrigPoly_det_sub_fiberMatrix α Q lam
  simp_rw [hc]
  exact torusTrigPoly_measure_zero_ne_iff s c

private lemma scalar_eq_algebraMap (n : Type*) [Fintype n] [DecidableEq n] (c : ℂ) :
    Matrix.scalar n c = algebraMap ℂ (Matrix n n ℂ) c := by
  rw [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal]
  rfl

private lemma mem_spectrum_real_fiberMatrix_iff_det_eq_zero (α : MagneticPotential G)
    (Q : ElectricPotential G) (lam : ℝ) (k : Torus d) :
    lam ∈ spectrum ℝ (G.fiberMatrix α Q k) ↔
      Matrix.det (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) = 0 := by
  have hiff : lam ∈ spectrum ℝ (G.fiberMatrix α Q k) ↔
      (lam : ℂ) ∈ spectrum ℂ (G.fiberMatrix α Q k) := by
    rw [G.spectrum_complex_fiberMatrix_eq α Q k]
    exact ⟨fun h => ⟨lam, h, rfl⟩, fun ⟨x, hx, hxeq⟩ => Complex.ofReal_injective hxeq ▸ hx⟩
  rw [hiff, spectrum.mem_iff, ← scalar_eq_algebraMap, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, Classical.not_not]

private lemma bandFun_mem_spectrum_real (α : MagneticPotential G) (Q : ElectricPotential G)
    (j : Fin (Fintype.card G.QuotV)) (k : Torus d) :
    G.bandFun α Q j k ∈ spectrum ℝ (G.fiberMatrix α Q k) := by
  rw [(G.isHermitian_fiberMatrix α Q k).spectrum_real_eq_range_eigenvalues]
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card G.QuotV))) j.rev, ?_⟩
  simp [Matrix.IsHermitian.eigenvalues, G.bandFun_def]

/-- If a band function $\lambda_{\alpha, j}(k)$ takes the constant value $\lambda$ on a subset
of $\mathbb{T}^d$ of positive Haar measure, then $\lambda$ lies in the flat spectrum
$\sigma_{\mathrm{fb}}(H_\alpha)$. -/
theorem mem_flatSpectrum_of_bandFun_eq_on_posMeasure (α : MagneticPotential G)
    (Q : ElectricPotential G) (lam : ℝ)
    (hpos : torusMeasure d {k : Torus d | ∃ j, G.bandFun α Q j k = lam} ≠ 0) :
    lam ∈ G.flatSpectrum α Q := by
  rw [G.mem_flatSpectrum_iff]
  simp_rw [G.mem_spectrum_real_fiberMatrix_iff_det_eq_zero α Q lam]
  rw [← G.det_sub_fiberMatrix_measure_ne_zero_iff α Q lam]
  refine fun hzero => hpos (MeasureTheory.measure_mono_null (fun k hk => ?_) hzero)
  obtain ⟨j, hj⟩ := hk
  rw [Set.mem_ofPred_eq, ← G.mem_spectrum_real_fiberMatrix_iff_det_eq_zero α Q lam k, ← hj]
  exact G.bandFun_mem_spectrum_real α Q j k

private lemma sub_fiberMatrix_mulVec_eq_zero_iff (α : MagneticPotential G)
    (Q : ElectricPotential G) (lam : ℝ) (k : Torus d) (v : G.FiberSpace) :
    (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k).mulVec v.ofLp = 0 ↔
      G.fiberOp α Q k v = (lam : ℂ) • v := by
  have hcoord : ∀ u : G.QuotV,
      ((Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k).mulVec v.ofLp) u =
        (lam : ℂ) * v.ofLp u - (G.fiberOp α Q k v).ofLp u := by
    intro u
    have hdiag : (∑ i : G.QuotV, Matrix.scalar G.QuotV (lam : ℂ) u i * v.ofLp i) =
        (lam : ℂ) * v.ofLp u := by
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      hdiag, G.fiberOp_apply, Matrix.toLpLin_apply]
  constructor
  · intro h
    ext u
    have hu := congrFun h u
    simp only [Pi.zero_apply] at hu
    rw [hcoord u, sub_eq_zero] at hu
    simpa [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hu.symm
  · intro h
    ext u
    have hu := congrArg (fun x : G.FiberSpace => x.ofLp u) h
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hu
    rw [hcoord u, hu, sub_self, Pi.zero_apply]

private lemma det_sub_fiberMatrix_eq_zero_iff_exists_eigenvector (α : MagneticPotential G)
    (Q : ElectricPotential G) (lam : ℝ) (k : Torus d) :
    Matrix.det (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) = 0 ↔
      ∃ v : G.FiberSpace, v ≠ 0 ∧ G.fiberOp α Q k v = (lam : ℂ) • v := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨w, hw0, hw⟩
    refine ⟨(WithLp.equiv 2 (G.QuotV → ℂ)).symm w, ?_, ?_⟩
    · intro hv0
      exact hw0 (congrArg (WithLp.equiv 2 (G.QuotV → ℂ)) hv0)
    · exact (G.sub_fiberMatrix_mulVec_eq_zero_iff α Q lam k _).mp hw
  · rintro ⟨v, hv0, hv⟩
    refine ⟨v.ofLp, ?_, ?_⟩
    · intro hw0
      exact hv0 (by ext u; exact congrFun hw0 u)
    · exact (G.sub_fiberMatrix_mulVec_eq_zero_iff α Q lam k v).mpr hv

private lemma injective_snoc_of_notMem_range {α : Type*} {r : ℕ} (f : Fin r ↪ α)
    {x : α} (hx : x ∉ Set.range f) : Function.Injective (Fin.snoc f x) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast b' =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd ⟨b', hab.symm⟩ hx
  | cast a' =>
    induction b using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd ⟨a', hab⟩ hx
    | cast b' =>
      simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (f.injective hab)

private lemma exists_continuous_fiber_eigenvectorField (α : MagneticPotential G)
    (Q : ElectricPotential G) (lam : ℝ)
    (hdet : ∀ k : Torus d,
      Matrix.det (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) = 0) :
    ∃ v : Torus d → G.FiberSpace,
      Continuous v ∧ (∃ k₀ : Torus d, v k₀ ≠ 0) ∧
        ∀ k : Torus d, G.fiberOp α Q k (v k) = (lam : ℂ) • v k := by
  classical
  let M : Torus d → Matrix G.QuotV G.QuotV ℂ :=
    fun k => Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k
  have hM_cont : Continuous M := continuous_const.sub (G.continuous_fiberMatrix α Q)
  have hrank_bdd : BddAbove (Set.range fun k : Torus d => (M k).rank) :=
    ⟨Fintype.card G.QuotV, by rintro _ ⟨k, rfl⟩; exact Matrix.rank_le_card_height (M k)⟩
  set r : ℕ := sSup (Set.range fun k : Torus d => (M k).rank)
  obtain ⟨k₀, hk₀⟩ := Nat.sSup_mem (Set.range_nonempty _) hrank_bdd
  have hrank_k₀ : (M k₀).rank = r := hk₀
  have hrank_le : ∀ k : Torus d, (M k).rank ≤ r := fun k => le_csSup hrank_bdd ⟨k, rfl⟩
  have hr_lt : r < Fintype.card G.QuotV := by
    by_contra hge
    have hcard : (M k₀).rank = Fintype.card G.QuotV :=
      le_antisymm (Matrix.rank_le_card_height (M k₀))
        (hrank_k₀.symm ▸ Nat.le_of_not_lt hge)
    have hinj : Function.Injective (M k₀).mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective (M k₀)).mp hcard
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hdet k₀)
    exact hu0 (hinj (hu.trans (Matrix.mulVec_zero _).symm))
  obtain ⟨(ρ : Fin r ↪ G.QuotV), (γ : Fin r ↪ G.QuotV), hminor⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (hrank_k₀.symm.le : r ≤ (M k₀).rank)
  have hj₀_ex : ∃ j₀ : G.QuotV, j₀ ∉ Set.range γ := by
    by_contra! hall
    have hcard_univ : Fintype.card G.QuotV ≤ (Finset.univ.image γ).card := by
      rw [← Finset.card_univ]
      refine Finset.card_le_card fun j _ => ?_
      obtain ⟨a, rfl⟩ := hall j
      exact Finset.mem_image_of_mem γ (Finset.mem_univ a)
    have himg_le : (Finset.univ.image γ).card ≤ r := by
      simpa using Finset.card_image_le (f := γ) (s := Finset.univ)
    omega
  obtain ⟨j₀, hj₀⟩ := hj₀_ex
  let γ' : Fin (r + 1) ↪ G.QuotV := ⟨Fin.snoc γ j₀, injective_snoc_of_notMem_range γ hj₀⟩
  let S : Torus d → Matrix (Fin r) (Fin (r + 1)) ℂ := fun k => (M k).submatrix ρ γ'
  let w : Fin (r + 1) → Torus d → ℂ :=
    fun c k => (-1 : ℂ) ^ (r + (c : ℕ)) * ((S k).submatrix id c.succAbove).det
  have hw_cont : ∀ c : Fin (r + 1), Continuous (w c) := by
    intro c
    refine continuous_const.mul (Continuous.matrix_det ?_)
    refine continuous_pi fun a => continuous_pi fun b => ?_
    change Continuous fun k => M k (ρ a) (γ' (c.succAbove b))
    exact (continuous_apply _).comp ((continuous_apply _).comp hM_cont)
  have hw_last : w (Fin.last r) k₀ ≠ 0 := by
    have hsub : (S k₀).submatrix id (Fin.last r).succAbove = (M k₀).submatrix ρ γ := by
      ext a b
      simp [S, γ', Fin.succAbove_last]
    dsimp only [w]
    rw [hsub]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hminor
  let v : Torus d → G.FiberSpace :=
    fun k => ∑ c : Fin (r + 1), w c k • EuclideanSpace.single (γ' c) (1 : ℂ)
  have hv_cont : Continuous v :=
    continuous_sum_finset Finset.univ _ fun c _ => (hw_cont c).smul continuous_const
  have hv_ne : v k₀ ≠ 0 := by
    intro hv0
    have hcoord := congrArg (fun x : G.FiberSpace => x.ofLp j₀) hv0
    have hj₀_eq : j₀ = γ' (Fin.last r) := by simp [γ']
    simp only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, PiLp.single_apply, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
    have hsum_single :
        (∑ c : Fin (r + 1), w c k₀ * if j₀ = γ' c then (1 : ℂ) else 0) = w (Fin.last r) k₀ := by
      rw [Finset.sum_eq_single (Fin.last r)]
      · simp [hj₀_eq]
      · intro c _ hc
        have hne : j₀ ≠ γ' c := by
          rw [hj₀_eq]
          exact fun h => hc (γ'.injective h).symm
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ (Fin.last r)) hmem
    rw [hsum_single] at hcoord
    exact hw_last hcoord
  have hv_eig : ∀ k : Torus d, G.fiberOp α Q k (v k) = (lam : ℂ) • v k := by
    intro k
    rw [← G.sub_fiberMatrix_mulVec_eq_zero_iff α Q lam k (v k)]
    ext i
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := (M k).submatrix (Fin.snoc ρ i) γ'
    have hB_det : B.det = 0 := by
      by_cases hi : i ∈ Set.range ρ
      · obtain ⟨a, ha⟩ := hi
        refine Matrix.det_zero_of_row_eq (Fin.castSucc_lt_last a).ne ?_
        ext b
        dsimp only [B, Matrix.submatrix_apply]
        rw [Fin.snoc_castSucc, Fin.snoc_last, ha]
      · let ρ' : Fin (r + 1) ↪ G.QuotV :=
          ⟨Fin.snoc ρ i, injective_snoc_of_notMem_range ρ hi⟩
        exact Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp (hrank_le k) ρ' γ'
    have hB_adj : ∀ c : Fin (r + 1), B.adjugate c (Fin.last r) = w c k := by
      intro c
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      have hsub : B.submatrix (Fin.last r).succAbove c.succAbove =
          (S k).submatrix id c.succAbove := by
        ext a b
        simp [B, S, Fin.succAbove_last]
      rw [hsub]
      simp [w, Fin.val_last]
    have hmul_adj := congrArg (fun X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ =>
        X (Fin.last r) (Fin.last r)) (Matrix.mul_adjugate B)
    rw [hB_det, zero_smul, Matrix.zero_apply] at hmul_adj
    simp only [Matrix.mul_apply, hB_adj, B, Matrix.submatrix_apply, Fin.snoc_last] at hmul_adj
    have hmv : ((M k).mulVec (v k).ofLp) i = ∑ c : Fin (r + 1), M k i (γ' c) * w c k := by
      simp only [Matrix.mulVec, dotProduct, v, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.single_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    rw [hmv, hmul_adj, Pi.zero_apply]
  exact ⟨v, hv_cont, ⟨k₀, hv_ne⟩, hv_eig⟩

private lemma exists_disjoint_openBalls_subset_torus (hd : 1 ≤ d) {U : Set (Torus d)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ (c : ℕ → Torus d) (ρ : ℕ → ℝ),
      (∀ n, 0 < ρ n) ∧
      (∀ n, Metric.ball (c n) (ρ n) ⊆ U) ∧
      Pairwise fun m n => Disjoint (Metric.ball (c m) (ρ m)) (Metric.ball (c n) (ρ n)) := by
  obtain ⟨k₀, hk₀⟩ := hU_ne
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open k₀ hk₀
  let δ : ℝ := min R (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hR_pos (by positivity)
  have hδ_le_R : δ ≤ R := min_le_left _ _
  have hδ_le_pi : δ ≤ Real.pi / 2 := min_le_right _ _
  let s₀ : Fin d := ⟨0, hd⟩
  let t : ℕ → ℝ := fun n => δ / 2 ^ (n + 1)
  let c : ℕ → Torus d :=
    fun n => Function.update k₀ s₀ (k₀ s₀ + (t n : AddCircle (2 * Real.pi)))
  let ρ : ℕ → ℝ := fun n => δ / 2 ^ (n + 3)
  have ht_pos : ∀ n, 0 < t n := fun n => by positivity
  have ht_le : ∀ n, t n ≤ δ / 2 := fun n => by
    dsimp only [t]
    exact div_le_div_of_nonneg_left hδ_pos.le (by positivity)
      (by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n + 1)))
  have hρ_pos : ∀ n, 0 < ρ n := fun n => by positivity
  have hρ_le : ∀ n, ρ n ≤ δ / 8 := fun n => by
    dsimp only [ρ]
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
    exact div_le_div_of_nonneg_left hδ_pos.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ n + 3))
  have hc_dist_k₀ : ∀ n, dist (c n) k₀ ≤ t n := by
    intro n
    rw [dist_pi_le_iff (ht_pos n).le]
    intro s
    by_cases hs : s = s₀
    · subst hs
      have hnorm_eq : ‖((t n : ℝ) : AddCircle (2 * Real.pi))‖ = |t n| := by
        rw [AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne']
        rw [abs_of_pos (ht_pos n), abs_of_pos Real.two_pi_pos]
        linarith [ht_le n, hδ_le_pi]
      simp only [c, Function.update_self, dist_eq_norm, add_sub_cancel_left, hnorm_eq,
        abs_of_pos (ht_pos n), le_rfl]
    · simp only [c, Function.update_of_ne hs, dist_self, (ht_pos n).le]
  have hsub : ∀ n, Metric.ball (c n) (ρ n) ⊆ U := by
    intro n k hk
    refine hR_sub ?_
    rw [Metric.mem_ball] at hk ⊢
    calc dist k k₀ ≤ dist k (c n) + dist (c n) k₀ := dist_triangle k (c n) k₀
      _ < ρ n + t n := add_lt_add_of_lt_of_le hk (hc_dist_k₀ n)
      _ ≤ δ / 8 + δ / 2 := add_le_add (hρ_le n) (ht_le n)
      _ < δ := by linarith
      _ ≤ R := hδ_le_R
  have hdisj_lt : ∀ {m n : ℕ}, m < n →
      Disjoint (Metric.ball (c m) (ρ m)) (Metric.ball (c n) (ρ n)) := by
    intro m n hmn
    refine Metric.ball_disjoint_ball ?_
    have hpos_diff : 0 < δ / 2 ^ (m + 2) := by positivity
    have htm_half : t m / 2 = δ / 2 ^ (m + 2) := by
      dsimp only [t]
      rw [div_div, ← pow_succ]
    have htn_le : t n ≤ δ / 2 ^ (m + 2) := by
      dsimp only [t]
      exact div_le_div_of_nonneg_left hδ_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : m + 2 ≤ n + 1))
    have hρm_eq : ρ m = (δ / 2 ^ (m + 2)) / 2 := by
      dsimp only [ρ]
      rw [div_div, ← pow_succ]
    have hρn_le : ρ n ≤ (δ / 2 ^ (m + 2)) / 4 := by
      have h1 : ρ n ≤ δ / 2 ^ (m + 4) := by
        dsimp only [ρ]
        exact div_le_div_of_nonneg_left hδ_pos.le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : m + 4 ≤ n + 3))
      refine h1.trans_eq ?_
      rw [div_div, show (2 : ℝ) ^ (m + 2) * 4 = 2 ^ (m + 4) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        ← pow_add]]
    have hdiff_ge : δ / 2 ^ (m + 2) ≤ t m - t n := by linarith
    have habs_le : |t m - t n| ≤ |2 * Real.pi| / 2 := by
      rw [abs_of_nonneg (by linarith), abs_of_pos Real.two_pi_pos]
      linarith [ht_le m, hδ_le_pi, ht_pos n]
    have hcoord_dist : dist (c m s₀) (c n s₀) = |t m - t n| := by
      simp only [c, Function.update_self, dist_eq_norm, add_sub_add_left_eq_sub,
        ← AddCircle.coe_sub]
      exact (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr habs_le
    have hsum_lt : ρ m + ρ n ≤ |t m - t n| := by
      linarith [hρm_eq, hρn_le, hdiff_ge, le_abs_self (t m - t n), hpos_diff]
    exact hsum_lt.trans (hcoord_dist.symm.trans_le (dist_le_pi_dist (c m) (c n) s₀))
  refine ⟨c, ρ, hρ_pos, hsub, fun m n hmn => ?_⟩
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hdisj_lt h
  · exact (hdisj_lt h).symm

/-- **Lemma `Lfbs`** (`\lb{Lfbs}`): six-way equivalence characterizing eigenvalues of $H_\alpha$
of infinite multiplicity, positive-measure fiber zeros, and flat-band eigenvalues when $1 \le d$. -/
theorem lemma_Lfbs_tfae (hd : 1 ≤ d) (α : MagneticPotential G) (Q : ElectricPotential G)
    (lam : ℝ) :
    List.TFAE
      [ ¬ FiniteDimensional ℂ
          (Module.End.eigenspace (G.magSchrodingerOp α Q : Module.End ℂ G.L2Vertex) (lam : ℂ)),
        ∃ f : G.L2Vertex, f ≠ 0 ∧ G.magSchrodingerOp α Q f = (lam : ℂ) • f,
        torusMeasure d
          {k : Torus d |
            Matrix.det (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) = 0} ≠ 0,
        ∀ k : Torus d, Matrix.det (Matrix.scalar G.QuotV (lam : ℂ) - G.fiberMatrix α Q k) = 0,
        lam ∈ G.flatSpectrum α Q,
        ∀ k : Torus d, ∃ v : G.FiberSpace, v ≠ 0 ∧ G.fiberOp α Q k v = (lam : ℂ) • v ] := by
  classical
  tfae_have 1 → 2 := by
    intro hinf
    by_contra! hnone
    let E := Module.End.eigenspace (G.magSchrodingerOp α Q : Module.End ℂ G.L2Vertex) (lam : ℂ)
    have hbot : E = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      by_contra hf0
      exact hnone f hf0 (Module.End.mem_eigenspace_iff.mp hf)
    have hfin : FiniteDimensional ℂ E := by
      rw [hbot]
      infer_instance
    exact hinf hfin
  tfae_have 2 → 3 := by
    rintro ⟨f, hf0, hfeig⟩
    let g : G.DirectIntegralSpace := G.gelfandTransform f
    have hg0 : g ≠ 0 := fun hg =>
      hf0 (G.gelfandTransform.injective (hg.trans (map_zero G.gelfandTransform).symm))
    have hgeig : G.directIntegralFiberOp α Q g = (lam : ℂ) • g := by
      dsimp only [g]
      rw [← G.theorem_TFDC α Q f, hfeig, map_smul]
    have hae_eig : ∀ᵐ k ∂torusMeasure d, G.fiberOp α Q k (g k) = (lam : ℂ) • g k := by
      filter_upwards [G.directIntegralFiberOp_ae_apply α Q g,
        MeasureTheory.Lp.coeFn_smul (lam : ℂ) g] with k hk1 hk2
      rw [← hk1, hgeig, hk2, Pi.smul_apply]
    let A : Set (Torus d) := {k : Torus d | g k ≠ 0}
    let B : Set (Torus d) := {k : Torus d | G.fiberOp α Q k (g k) = (lam : ℂ) • g k}
    have hA_ne : torusMeasure d A ≠ 0 := by
      intro hA0
      apply hg0
      rw [MeasureTheory.Lp.ext_iff]
      have hae0 : ∀ᵐ k ∂torusMeasure d, g k = 0 := MeasureTheory.ae_iff.mpr hA0
      filter_upwards [hae0, MeasureTheory.Lp.coeFn_zero (FiberSpace G) 2 (torusMeasure d)]
        with k hk hz
      rw [hk, hz, Pi.zero_apply]
    have hBc_zero : torusMeasure d Bᶜ = 0 := MeasureTheory.ae_iff.mp hae_eig
    have hAB_ne : torusMeasure d (A ∩ B) ≠ 0 := by
      intro hAB0
      apply hA_ne
      refine MeasureTheory.measure_mono_null (fun k hk => ?_)
        (MeasureTheory.measure_union_null hAB0 hBc_zero)
      by_cases hkB : k ∈ B
      · exact Or.inl ⟨hk, hkB⟩
      · exact Or.inr hkB
    refine fun hzero => hAB_ne (MeasureTheory.measure_mono_null (fun k hk => ?_) hzero)
    rcases hk with ⟨hkA, hkB⟩
    rw [Set.mem_ofPred_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨(g k).ofLp, fun h => hkA (by ext i; exact congrFun h i), ?_⟩
    exact (G.sub_fiberMatrix_mulVec_eq_zero_iff α Q lam k (g k)).mpr hkB
  tfae_have 3 → 4 := (G.det_sub_fiberMatrix_measure_ne_zero_iff α Q lam).mp
  tfae_have 4 → 1 := by
    intro hdet hfin
    obtain ⟨v, hv_cont, ⟨k₀, hv_ne⟩, hv_eig⟩ :=
      G.exists_continuous_fiber_eigenvectorField α Q lam hdet
    let U₀ : Set (Torus d) := {k : Torus d | v k ≠ 0}
    have hU₀_open : IsOpen U₀ := (isClosed_eq hv_cont continuous_const).isOpen_compl
    obtain ⟨c, ρ, hρ_pos, hB_sub, hB_disj⟩ :=
      exists_disjoint_openBalls_subset_torus hd hU₀_open ⟨k₀, hv_ne⟩
    let B : ℕ → Set (Torus d) := fun n => Metric.ball (c n) (ρ n)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv_cont.continuousOn
    let f : ℕ → Torus d → G.FiberSpace := fun n => (B n).indicator v
    have hmem : ∀ n, MeasureTheory.MemLp (f n) 2 (torusMeasure d) := by
      intro n
      refine MeasureTheory.MemLp.of_bound
        (hv_cont.stronglyMeasurable.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
        (max C 0) (Filter.Eventually.of_forall fun k => ?_)
      by_cases hk : k ∈ B n
      · simpa [f, hk] using (hC k (Set.mem_univ k)).trans (le_max_left C 0)
      · simp [f, hk]
    let g : ℕ → G.DirectIntegralSpace := fun n => (hmem n).toLp (f n)
    have hg_ne : ∀ n, g n ≠ 0 := by
      intro n hg0
      have hg0_ae : (g n : Torus d → G.FiberSpace) =ᵐ[torusMeasure d] 0 := by
        rw [hg0]
        exact MeasureTheory.Lp.coeFn_zero (FiberSpace G) 2 (torusMeasure d)
      have hae0 : f n =ᵐ[torusMeasure d] 0 := (hmem n).coeFn_toLp.symm.trans hg0_ae
      have hB_zero : torusMeasure d (B n) = 0 := by
        refine MeasureTheory.measure_mono_null (fun k hk => ?_) (MeasureTheory.ae_iff.mp hae0)
        have hkne : v k ≠ 0 := hB_sub n hk
        simpa [f, hk] using hkne
      have hB_pos : 0 < torusMeasure d (B n) :=
        Metric.isOpen_ball.measure_pos (torusMeasure d) ⟨c n, Metric.mem_ball_self (hρ_pos n)⟩
      exact hB_pos.ne' hB_zero
    have hg_ortho : Pairwise fun m n => inner ℂ (g m) (g n) = 0 := by
      intro m n hmn
      rw [MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [(hmem m).coeFn_toLp, (hmem n).coeFn_toLp] with k hkm hkn
      rw [hkm, hkn]
      by_cases hkm_mem : k ∈ B m
      · have hkn_not : k ∉ B n := Set.disjoint_left.mp (hB_disj hmn) hkm_mem
        simp [f, hkn_not]
      · simp [f, hkm_mem]
    let e : ℕ → G.DirectIntegralSpace := fun n => ((‖g n‖⁻¹ : ℝ) : ℂ) • g n
    have he_ortho : Orthonormal ℂ e := by
      refine ⟨fun n => ?_, fun m n hmn => ?_⟩
      · simp only [e, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg_ne n))
      · simp only [e, inner_smul_left, inner_smul_right, hg_ortho hmn, mul_zero]
    let u : ℕ → G.L2Vertex := fun n => G.gelfandTransform.symm (e n)
    have hu_li : LinearIndependent ℂ u :=
      he_ortho.linearIndependent.map' G.gelfandTransform.symm.toLinearEquiv.toLinearMap
        (LinearEquiv.ker _)
    have hu_eig : ∀ n,
        u n ∈ Module.End.eigenspace (G.magSchrodingerOp α Q : Module.End ℂ G.L2Vertex) (lam : ℂ)
          := by
      intro n
      rw [Module.End.mem_eigenspace_iff]
      have hgeig : G.directIntegralFiberOp α Q (g n) = (lam : ℂ) • g n := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [G.directIntegralFiberOp_ae_apply α Q (g n), (hmem n).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul (lam : ℂ) (g n)] with k hk1 hk2 hk3
        rw [hk1, hk3, Pi.smul_apply, hk2]
        by_cases hk : k ∈ B n
        · simp [f, hk, hv_eig k]
        · simp [f, hk]
      have heeig : G.directIntegralFiberOp α Q (e n) = (lam : ℂ) • e n := by
        dsimp only [e]
        rw [map_smul, hgeig, smul_comm]
      apply G.gelfandTransform.injective
      change G.gelfandTransform (G.magSchrodingerOp α Q (u n)) =
        G.gelfandTransform ((lam : ℂ) • u n)
      rw [G.theorem_TFDC α Q (u n), map_smul]
      dsimp only [u]
      rwa [LinearIsometryEquiv.apply_symm_apply]
    let E := Module.End.eigenspace (G.magSchrodingerOp α Q : Module.End ℂ G.L2Vertex) (lam : ℂ)
    let uE : ℕ → E := fun n => ⟨u n, hu_eig n⟩
    have huE_li : LinearIndependent ℂ uE := LinearIndependent.of_comp E.subtype hu_li
    exact not_le_of_gt (Module.rank_lt_aleph0 (R := ℂ) (M := E)) huE_li.aleph0_le_rank
  tfae_have 4 → 5 := by
    intro hall
    rw [G.mem_flatSpectrum_iff]
    intro k
    exact (G.mem_spectrum_real_fiberMatrix_iff_det_eq_zero α Q lam k).mpr (hall k)
  tfae_have 5 → 4 := by
    intro hmem k
    rw [G.mem_flatSpectrum_iff] at hmem
    exact (G.mem_spectrum_real_fiberMatrix_iff_det_eq_zero α Q lam k).mp (hmem k)
  tfae_have 4 → 6 := fun hall k =>
    (G.det_sub_fiberMatrix_eq_zero_iff_exists_eigenvector α Q lam k).mp (hall k)
  tfae_have 6 → 4 := fun hall k =>
    (G.det_sub_fiberMatrix_eq_zero_iff_exists_eigenvector α Q lam k).mpr (hall k)
  tfae_finish

/-- **Lemma `Lfbs`** (`\lb{Lfbs}`): $\lambda_* \in \mathbb{R}$ is an eigenvalue of infinite
multiplicity of the magnetic Schrödinger operator $H_\alpha$ if and only if $\lambda_*$ is an
eigenvalue of the fiber operator $H_\alpha(k)$ for every $k \in \mathbb{T}^d$. -/
theorem lemma_Lfbs (hd : 1 ≤ d) (α : MagneticPotential G) (Q : ElectricPotential G) (lam : ℝ) :
    ¬ FiniteDimensional ℂ
        (Module.End.eigenspace (G.magSchrodingerOp α Q : Module.End ℂ G.L2Vertex) (lam : ℂ)) ↔
      ∀ k : Torus d, ∃ v : G.FiberSpace, v ≠ 0 ∧ G.fiberOp α Q k v = (lam : ℂ) • v :=
  (G.lemma_Lfbs_tfae hd α Q lam).out 1 6

/-- Identification of the flat spectrum $\sigma_{\mathrm{fb}}(H_\alpha)$ with the set of
infinite-multiplicity eigenvalues of $H_\alpha$ when $1 \le d$. -/
theorem flatSpectrum_eq_infiniteMultiplicity_eigenvalues (hd : 1 ≤ d) (α : MagneticPotential G)
    (Q : ElectricPotential G) :
    G.flatSpectrum α Q =
      {lam : ℝ |
        ¬ FiniteDimensional ℂ
          (Module.End.eigenspace (G.magSchrodingerOp α Q : Module.End ℂ G.L2Vertex) (lam : ℂ))} :=
  Set.ext fun lam => (G.lemma_Lfbs_tfae hd α Q lam).out 5 1

end PeriodicGraph

end Papers.arxiv_2101_05571
