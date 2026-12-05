module

/- Source paper attribution (adapted work):
   Adapted from: Michael Ruzhansky and Bolys Sabitbek, "Hardy and Rellich inequalities with Bessel
   pairs", arXiv:2101.07008 (2021-01-18), https://arxiv.org/abs/2101.07008; published in
   Proc. Edinb. Math. Soc. 68 (2025), 825-842, DOI: 10.1017/S0013091524000051.
   Copyright (c) 2021-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_07008.HardyBessel

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Subelliptic Examples on the Engel and Cartan Groups

Formalization of the Section 2 stratified-group corollaries on the Engel group `\mathbb{E}` and
the Cartan group `\mathcal{B}_5` from Michael Ruzhansky and Bolys Sabitbek, *"Hardy and Rellich
inequalities with Bessel pairs"* (`arXiv:2101.07008`), deriving weighted `L^2` Hardy
inequalities from `hardy_bessel`:

* the Engel group `\mathbb{E}` sub-Laplacian `\mathcal{L}_{\mathbb{E}} = X₁^2 + X₂^2` on `ℝ^4`,
  verifying `(A_{\mathbb{E}} x).PosSemidef`,
  `div(A_{\mathbb{E}} ∇f) = \mathcal{L}_{\mathbb{E}} f`, and the weighted `L^2` Hardy inequality;
* the Cartan group `\mathcal{B}_5` sub-Laplacian `\mathcal{L}_{\mathcal{B}_5} = X₁^2 + X₂^2` on
  `ℝ^5`, verifying `(A_{\mathcal{B}_5} x).PosSemidef`,
  `div(A_{\mathcal{B}_5} ∇f) = \mathcal{L}_{\mathcal{B}_5} f`, and the weighted `L^2` Hardy
  inequality.

## Source correspondence

* `main.tex`, Section 2 (`sec_Hardy`), lines 485–553.
-/

@[expose] public section

namespace Papers.arxiv_2101_07008

open Filter InnerProductSpace Laplacian MeasureTheory Set Topology
open scoped ContDiff Distributions Gradient Laplacian RealInnerProductSpace

section Helpers

private lemma fderiv_coord_eq_inner_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n) :
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = gradient f x i := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp

private lemma differentiableAt_fderiv_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  exact (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero

private lemma contDiff_coord {n : ℕ} (k : WithTop ℕ∞) (i : Fin n) :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma posSemidef_rankTwo {n : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    (Matrix.of fun i j ↦ v₁ i * v₁ j + v₂ i * v₂ j).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
  · ext i j
    simp
    ring
  · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
    have hexp : ∀ a : Fin n → ℝ,
        (∑ r : Fin n, z r * ∑ c : Fin n, a r * a c * z c) = (∑ r : Fin n, z r * a r) ^ 2 :=
      fun a ↦ by
        rw [sq, Finset.sum_mul Finset.univ]
        refine Finset.sum_congr (M := ℝ) (s₁ := (Finset.univ : Finset (Fin n)))
          (s₂ := (Finset.univ : Finset (Fin n))) rfl fun r _ ↦ ?_
        rw [Finset.mul_sum (s := Finset.univ) (f := fun c ↦ z c * a c) (a := z r * a r),
          Finset.mul_sum]
        refine Finset.sum_congr (M := ℝ) (s₁ := (Finset.univ : Finset (Fin n)))
          (s₂ := (Finset.univ : Finset (Fin n))) rfl fun c _ ↦ ?_
        ring
    have hsplit : (∑ r : Fin n, z r * ∑ c : Fin n, (v₁ r * v₁ c + v₂ r * v₂ c) * z c) =
        (∑ r : Fin n, z r * v₁ r) ^ 2 + (∑ r : Fin n, z r * v₂ r) ^ 2 := by
      calc ∑ r : Fin n, z r * ∑ c : Fin n, (v₁ r * v₁ c + v₂ r * v₂ c) * z c
          = ∑ r : Fin n, (z r * ∑ c : Fin n, v₁ r * v₁ c * z c +
              z r * ∑ c : Fin n, v₂ r * v₂ c * z c) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
        _ = (∑ r : Fin n, z r * v₁ r) ^ 2 + (∑ r : Fin n, z r * v₂ r) ^ 2 := by
            rw [Finset.sum_add_distrib, hexp v₁, hexp v₂]
    rw [hsplit]
    positivity

private lemma vecDiv_add {n : ℕ} {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    vecDiv (fun y ↦ F y + G y) x = vecDiv F x + vecDiv G x := by
  simp only [vecDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hFi : DifferentiableAt ℝ (fun y ↦ F y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hF
  have hGi : DifferentiableAt ℝ (fun y ↦ G y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hG
  change fderiv ℝ ((fun y ↦ F y i) + (fun y ↦ G y i)) x (EuclideanSpace.single i (1 : ℝ)) = _
  rw [fderiv_add hFi hGi, add_apply]

private lemma fderiv_coord_zero_of_const_along {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (i : Fin n) (hg : DifferentiableAt ℝ g x)
    (hconst : ∀ t : ℝ, g (x + t • EuclideanSpace.single i (1 : ℝ)) = g x) :
    fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  have h0 : HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i (1 : ℝ))) 0 0 := by
    simpa [hconst] using hasDerivAt_const (0 : ℝ) (g x)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have h1 : HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) 0 :=
    (by simpa using hg.hasFDerivAt :
      HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))).comp_hasDerivAt
      (0 : ℝ) hline
  exact h1.unique h0

end Helpers

section EngelAndCartan

/-- Engel group `\mathbb{E}` coefficient matrix `A(x)` from Section 2 (lines 486–490). -/
noncomputable def engelMatrix (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, -(x 1 / 2), -(x 2 / 2) + x 0 * x 1 / 12;
     0, 1, x 0 / 2, x 0 ^ 2 / 12;
     -(x 1 / 2), x 0 / 2, (x 0 ^ 2 + x 1 ^ 2) / 4,
       (x 1 / 2) * (x 2 / 2 - x 0 * x 1 / 12) + x 0 ^ 3 / 24;
     -(x 2 / 2) + x 0 * x 1 / 12, x 0 ^ 2 / 12,
       (x 1 / 2) * (x 2 / 2 - x 0 * x 1 / 12) + x 0 ^ 3 / 24,
       (x 2 / 2 - x 0 * x 1 / 12) ^ 2 + x 0 ^ 4 / 144]

/-- First Engel horizontal vector field `X₁`. -/
noncomputable def engelX₁ (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single 0 1) - (x 1 / 2) * fderiv ℝ f x (EuclideanSpace.single 2 1) -
    (x 2 / 2 - x 0 * x 1 / 12) * fderiv ℝ f x (EuclideanSpace.single 3 1)

/-- Second Engel horizontal vector field `X₂`. -/
noncomputable def engelX₂ (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single 1 1) + (x 0 / 2) * fderiv ℝ f x (EuclideanSpace.single 2 1) +
    (x 0 ^ 2 / 12) * fderiv ℝ f x (EuclideanSpace.single 3 1)

/-- Squared horizontal gradient `|∇_{\mathbb{E}} f|^2 = (X₁ f)^2 + (X₂ f)^2`. -/
noncomputable def engelGradNormSq (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  engelX₁ f x ^ 2 + engelX₂ f x ^ 2

/-- Complex squared horizontal gradient on `\mathbb{E}`. -/
noncomputable def engelGradNormSqC (u : EuclideanSpace ℝ (Fin 4) → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  engelGradNormSq (fun y ↦ (u y).re) x + engelGradNormSq (fun y ↦ (u y).im) x

/-- Engel sub-Laplacian `\mathcal{L}_{\mathbb{E}} f = X₁^2 f + X₂^2 f`. -/
noncomputable def engelSubLaplacian (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  engelX₁ (engelX₁ f) x + engelX₂ (engelX₂ f) x

private noncomputable def engelV₁ (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 0, -(x 1 / 2), -(x 2 / 2) + x 0 * x 1 / 12]

private noncomputable def engelV₂ (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 1, x 0 / 2, x 0 ^ 2 / 12]

private lemma engelMatrix_eq_rankTwo (x : EuclideanSpace ℝ (Fin 4)) :
    engelMatrix x = Matrix.of fun i j ↦
      engelV₁ x i * engelV₁ x j + engelV₂ x i * engelV₂ x j := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [engelMatrix, engelV₁, engelV₂] <;> ring

/-- `engelMatrix x` is symmetric positive semidefinite at every `x`. -/
theorem engelMatrix_posSemidef (x : EuclideanSpace ℝ (Fin 4)) :
    (engelMatrix x).PosSemidef := by
  rw [engelMatrix_eq_rankTwo]
  exact posSemidef_rankTwo _ _

private lemma contDiff_engelV₁ : ContDiff ℝ 1 engelV₁ := by
  have hc0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) := contDiff_coord 1 0
  have hc1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) := contDiff_coord 1 1
  have hc2 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) := contDiff_coord 1 2
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (hc1.div_const 2).neg
  · exact (hc2.div_const 2).neg.add ((hc0.mul hc1).div_const 12)

private lemma contDiff_engelV₂ : ContDiff ℝ 1 engelV₂ := by
  have hc0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) := contDiff_coord 1 0
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact hc0.div_const 2
  · exact (hc0.pow 2).div_const 12

private lemma contDiff_engelMatrix_entry (i j : Fin 4) :
    ContDiff ℝ 1 (fun x ↦ engelMatrix x i j) := by
  have heq : (fun x ↦ engelMatrix x i j) =
      fun x ↦ engelV₁ x i * engelV₁ x j + engelV₂ x i * engelV₂ x j := by
    ext x
    rw [engelMatrix_eq_rankTwo, Matrix.of_apply]
  rw [heq]
  exact (((contDiff_coord 1 i).comp contDiff_engelV₁).mul
    ((contDiff_coord 1 j).comp contDiff_engelV₁)).add
    (((contDiff_coord 1 i).comp contDiff_engelV₂).mul
      ((contDiff_coord 1 j).comp contDiff_engelV₂))

private lemma continuous_engelMatrix : Continuous engelMatrix :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (contDiff_engelMatrix_entry i j).continuous

private lemma engelApply_eq (x ξ : EuclideanSpace ℝ (Fin 4)) :
    matrixApply (engelMatrix x) ξ =
      (ξ 0 - (x 1 / 2) * ξ 2 - (x 2 / 2 - x 0 * x 1 / 12) * ξ 3) • engelV₁ x +
        (ξ 1 + (x 0 / 2) * ξ 2 + (x 0 ^ 2 / 12) * ξ 3) • engelV₂ x := by
  ext i
  fin_cases i <;>
    simp [engelMatrix, engelV₁, engelV₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

private lemma inner_gradient_engelV₁ (g : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪gradient g x, engelV₁ x⟫_ℝ = engelX₁ g x := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, engelV₁, engelX₁, fderiv_coord_eq_inner_gradient]
  norm_num [Fin.isValue]
  ring

private lemma inner_gradient_engelV₂ (g : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪gradient g x, engelV₂ x⟫_ℝ = engelX₂ g x := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, engelV₂, engelX₂, fderiv_coord_eq_inner_gradient]
  norm_num [Fin.isValue]

/-- The real `A_{\mathbb{E}}`-weighted squared gradient norm equals `(X₁ f)^2 + (X₂ f)^2`. -/
theorem matrixGradNormSqReal_engelMatrix (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    matrixGradNormSqReal engelMatrix f x = engelGradNormSq f x := by
  rw [matrixGradNormSqReal_apply, matrixGradInner_apply, ← inner_matrixApply, engelApply_eq,
    inner_add_right, inner_smul_right, inner_smul_right, inner_gradient_engelV₁,
    inner_gradient_engelV₂]
  simp only [fderiv_coord_eq_inner_gradient, engelX₁, engelX₂, engelGradNormSq]
  ring

/-- The divergence of the `A_{\mathbb{E}}`-weighted flux of a `C^2` function `f` equals
`\mathcal{L}_{\mathbb{E}} f = X₁^2 f + X₂^2 f`. -/
theorem vecDiv_matrixWeightedFlux_engel {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : ContDiffAt ℝ 2 f x) :
    vecDiv (matrixWeightedFlux engelMatrix (fun _ ↦ 1) 2 f) x = engelSubLaplacian f x := by
  have hflux_eq : ∀ y, matrixWeightedFlux engelMatrix (fun _ ↦ 1) 2 f y =
      engelX₁ f y • engelV₁ y + engelX₂ f y • engelV₂ y := fun y ↦ by
    have h1 : gradient f y 0 - (y 1 / 2) * gradient f y 2 -
        (y 2 / 2 - y 0 * y 1 / 12) * gradient f y 3 = engelX₁ f y := by
      rw [← inner_gradient_engelV₁, PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, engelV₁]
      norm_num [Fin.isValue]
      ring
    have h2 : gradient f y 1 + (y 0 / 2) * gradient f y 2 +
        (y 0 ^ 2 / 12) * gradient f y 3 = engelX₂ f y := by
      rw [← inner_gradient_engelV₂, PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, engelV₂]
      norm_num [Fin.isValue]
    rw [matrixWeightedFlux_apply, sub_self, Real.rpow_zero, one_mul, one_smul, engelApply_eq,
      h1, h2]
  rw [funext hflux_eq]
  have hX₁_diff : DifferentiableAt ℝ (engelX₁ f) x := by
    refine ((differentiableAt_fderiv_coord hf 0).sub ?_).sub ?_
    · exact (((contDiff_coord 1 1).div_const 2).differentiable one_ne_zero x).mul
        (differentiableAt_fderiv_coord hf 2)
    · have hc : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
          y 2 / 2 - y 0 * y 1 / 12) x :=
        (((contDiff_coord 1 2).div_const 2).sub
          (((contDiff_coord 1 0).mul (contDiff_coord 1 1)).div_const 12)).differentiable
          one_ne_zero x
      exact hc.mul (differentiableAt_fderiv_coord hf 3)
  have hX₂_diff : DifferentiableAt ℝ (engelX₂ f) x := by
    refine ((differentiableAt_fderiv_coord hf 1).add ?_).add ?_
    · exact (((contDiff_coord 1 0).div_const 2).differentiable one_ne_zero x).mul
        (differentiableAt_fderiv_coord hf 2)
    · have hc : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 ^ 2 / 12) x :=
        (((contDiff_coord 1 0).pow 2).div_const 12).differentiable one_ne_zero x
      exact hc.mul (differentiableAt_fderiv_coord hf 3)
  have hv₁_cd : ContDiff ℝ 1 engelV₁ := contDiff_engelV₁
  have hv₂_cd : ContDiff ℝ 1 engelV₂ := contDiff_engelV₂
  have hv₁_div : vecDiv engelV₁ x = 0 := by
    rw [vecDiv_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine fderiv_coord_zero_of_const_along i
      (((contDiff_coord 1 i).comp hv₁_cd).differentiable one_ne_zero x) fun t ↦ ?_
    fin_cases i <;> simp [engelV₁, PiLp.add_apply, PiLp.smul_apply]
  have hv₂_div : vecDiv engelV₂ x = 0 := by
    rw [vecDiv_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine fderiv_coord_zero_of_const_along i
      (((contDiff_coord 1 i).comp hv₂_cd).differentiable one_ne_zero x) fun t ↦ ?_
    fin_cases i <;> simp [engelV₂, PiLp.add_apply, PiLp.smul_apply]
  have hs1 : DifferentiableAt ℝ (fun y ↦ engelX₁ f y • engelV₁ y) x :=
    hX₁_diff.smul (hv₁_cd.differentiable one_ne_zero x)
  have hs2 : DifferentiableAt ℝ (fun y ↦ engelX₂ f y • engelV₂ y) x :=
    hX₂_diff.smul (hv₂_cd.differentiable one_ne_zero x)
  rw [vecDiv_add hs1 hs2,
    vecDiv_smul hX₁_diff (hv₁_cd.differentiable one_ne_zero x),
    vecDiv_smul hX₂_diff (hv₂_cd.differentiable one_ne_zero x),
    inner_gradient_engelV₁, inner_gradient_engelV₂, hv₁_div, hv₂_div, mul_zero, mul_zero,
    add_zero, add_zero, engelSubLaplacian]

/-- **Engel group `\mathbb{E}` weighted `L^2` Hardy inequality** (Section 2, lines 504–516):
given a `C^2` positive fundamental solution `Φ` solving `\mathcal{L}_{\mathbb{E}} Φ = 0` on
`Ω` and `d(x) = Φ(x)^{1/(2-Q)} > r₀`, together with the Agarwal–Bohner–Li Bessel-pair condition,
`∫ x in Ω, |∇_{\mathbb{E}} d|^2 H_rad(d) |u|^2 ∂μ ≤ ∫ x in Ω, W_rad(d) |∇_{\mathbb{E}} u|^2 ∂μ`. -/
theorem hardy_bessel_engel {Q r₀ : ℝ} (hQ : 2 < Q) (hr₀ : 0 < r₀)
    {μ : Measure (EuclideanSpace ℝ (Fin 4))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4))}
    {Φ : EuclideanSpace ℝ (Fin 4) → ℝ} {W_rad H_rad : ℝ → ℝ}
    (hΦ_cd2 : ContDiffOn ℝ 2 Φ Ω) (hΦ_pos : ∀ x ∈ Ω, 0 < Φ x)
    (hΦ_harm : ∀ x ∈ Ω, engelSubLaplacian Φ x = 0)
    (hW_cont : ContinuousOn W_rad (Set.Ici r₀)) (hW_pos : ∀ r ∈ Set.Ici r₀, 0 < W_rad r)
    (hH_cont : ContinuousOn H_rad (Set.Ici r₀)) (hH_pos : ∀ r ∈ Set.Ici r₀, 0 < H_rad r)
    (hH_int : IntegrableOn (fun s ↦ s ^ (Q - 1) * H_rad s) (Set.Ici r₀))
    (hcond_int : IntegrableOn
      (fun s ↦ ablPhi (fun t ↦ t ^ (Q - 1) * H_rad t) s / (s ^ (Q - 1) * W_rad s))
      (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀,
      ablPhi (fun t ↦ t ^ (Q - 1) * H_rad t) s / (s ^ (Q - 1) * W_rad s) ≤ 1 / 2)
    (hr₀_dom : ∀ x ∈ Ω, r₀ < quasiNorm 2 Q Φ x) (u : 𝓓^{1}(Ω, ℂ)) :
    let d := quasiNorm 2 Q Φ
    ∫ x in (Ω : Set _), engelGradNormSq d x * H_rad (d x) * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set _), W_rad (d x) * engelGradNormSqC (u : _ → ℂ) x ∂μ := by
  intro d
  have hflux_cd : ContDiffOn ℝ 1 (matrixWeightedFlux engelMatrix (fun _ ↦ 1) 2 Φ) Ω :=
    contDiffOn_matrixWeightedFlux_two (fun i j ↦ (contDiff_engelMatrix_entry i j).contDiffOn)
      contDiffOn_const hΦ_cd2 Ω.isOpen
  have hflux_div : ∀ x ∈ Ω, matrixPLaplacian engelMatrix 2 Φ x = 0 := fun x hx ↦ by
    rw [matrixPLaplacian_apply,
      vecDiv_matrixWeightedFlux_engel (hΦ_cd2.contDiffAt (Ω.isOpen.mem_nhds hx)), hΦ_harm x hx,
      neg_zero]
  have hineq := hardy_bessel (μ := μ) (by norm_num : (1 : ℝ) < 2) hQ hr₀
    (fun x _ ↦ engelMatrix_posSemidef x) continuous_engelMatrix.continuousOn
    (hΦ_cd2.of_le (by norm_num)) hΦ_pos hflux_cd hflux_div hW_cont hW_pos hH_cont hH_pos hH_int
    (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hcond_int)
    (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hcond_le) hr₀_dom u
  dsimp only at hineq
  have hL : ∫ x in (Ω : Set _),
      matrixGradNormReal engelMatrix d x ^ (2 : ℝ) * H_rad (d x) * ‖(u : _ → ℂ) x‖ ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _), engelGradNormSq d x * H_rad (d x) * ‖(u : _ → ℂ) x‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [Real.rpow_two, matrixGradNormReal_apply,
      Real.sq_sqrt (matrixGradNormSqReal_nonneg (engelMatrix_posSemidef x) _),
      matrixGradNormSqReal_engelMatrix, Real.rpow_two]
  have hR : ∫ x in (Ω : Set _),
      W_rad (d x) * matrixGradNorm engelMatrix (u : _ → ℂ) x ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _), W_rad (d x) * engelGradNormSqC (u : _ → ℂ) x ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [Real.rpow_two, matrixGradNorm_apply,
      Real.sq_sqrt (matrixGradNormSq_nonneg (engelMatrix_posSemidef x) _),
      matrixGradNormSq_apply, matrixGradNormSqReal_engelMatrix, matrixGradNormSqReal_engelMatrix,
      engelGradNormSqC]
  rw [hL, hR] at hineq
  exact hineq

/-- Cartan group `\mathcal{B}_5` coefficient matrix `A(x)` from Section 2 (lines 520–526). -/
noncomputable def cartanMatrix (x : EuclideanSpace ℝ (Fin 5)) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, 1, -x 0, x 0 ^ 2 / 2, x 0 * x 1;
     0, -x 0, x 0 ^ 2, -(x 0 ^ 3 / 2), -(x 0 ^ 2 * x 1);
     0, x 0 ^ 2 / 2, -(x 0 ^ 3 / 2), x 0 ^ 4 / 4, x 0 ^ 3 * x 1 / 2;
     0, x 0 * x 1, -(x 0 ^ 2 * x 1), x 0 ^ 3 * x 1 / 2, x 0 ^ 2 * x 1 ^ 2]

/-- First Cartan horizontal vector field `X₁ = ∂₁`. -/
noncomputable def cartanX₁ (f : EuclideanSpace ℝ (Fin 5) → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single 0 1)

/-- Second Cartan horizontal vector field `X₂ = ∂₂ - x₁ ∂₃ + (x₁²/2) ∂₄ + x₁ x₂ ∂₅`. -/
noncomputable def cartanX₂ (f : EuclideanSpace ℝ (Fin 5) → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single 1 1) - x 0 * fderiv ℝ f x (EuclideanSpace.single 2 1) +
    (x 0 ^ 2 / 2) * fderiv ℝ f x (EuclideanSpace.single 3 1) +
    (x 0 * x 1) * fderiv ℝ f x (EuclideanSpace.single 4 1)

/-- Squared horizontal gradient `|∇_{\mathcal{B}_5} f|^2 = (X₁ f)^2 + (X₂ f)^2`. -/
noncomputable def cartanGradNormSq (f : EuclideanSpace ℝ (Fin 5) → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  cartanX₁ f x ^ 2 + cartanX₂ f x ^ 2

/-- Complex squared horizontal gradient on `\mathcal{B}_5`. -/
noncomputable def cartanGradNormSqC (u : EuclideanSpace ℝ (Fin 5) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  cartanGradNormSq (fun y ↦ (u y).re) x + cartanGradNormSq (fun y ↦ (u y).im) x

/-- Cartan sub-Laplacian `\mathcal{L}_{\mathcal{B}_5} f = X₁^2 f + X₂^2 f`. -/
noncomputable def cartanSubLaplacian (f : EuclideanSpace ℝ (Fin 5) → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  cartanX₁ (cartanX₁ f) x + cartanX₂ (cartanX₂ f) x

private noncomputable def cartanV₁ : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![1, 0, 0, 0, 0]

private noncomputable def cartanV₂ (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![0, 1, -x 0, x 0 ^ 2 / 2, x 0 * x 1]

private lemma cartanMatrix_eq_rankTwo (x : EuclideanSpace ℝ (Fin 5)) :
    cartanMatrix x = Matrix.of fun i j ↦
      cartanV₁ i * cartanV₁ j + cartanV₂ x i * cartanV₂ x j := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanMatrix, cartanV₁, cartanV₂] <;> ring

/-- `cartanMatrix x` is symmetric positive semidefinite at every `x`. -/
theorem cartanMatrix_posSemidef (x : EuclideanSpace ℝ (Fin 5)) :
    (cartanMatrix x).PosSemidef := by
  rw [cartanMatrix_eq_rankTwo]
  exact posSemidef_rankTwo _ _

private lemma contDiff_cartanV₁ : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 5) ↦ cartanV₁) :=
  contDiff_const

private lemma contDiff_cartanV₂ : ContDiff ℝ 1 cartanV₂ := by
  have hc0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 0) := contDiff_coord 1 0
  have hc1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 5) ↦ x 1) := contDiff_coord 1 1
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact hc0.neg
  · exact (hc0.pow 2).div_const 2
  · exact hc0.mul hc1

private lemma contDiff_cartanMatrix_entry (i j : Fin 5) :
    ContDiff ℝ 1 (fun x ↦ cartanMatrix x i j) := by
  have heq : (fun x ↦ cartanMatrix x i j) =
      fun x ↦ cartanV₁ i * cartanV₁ j + cartanV₂ x i * cartanV₂ x j := by
    ext x
    rw [cartanMatrix_eq_rankTwo, Matrix.of_apply]
  rw [heq]
  exact (((contDiff_coord 1 i).comp contDiff_cartanV₁).mul
    ((contDiff_coord 1 j).comp contDiff_cartanV₁)).add
    (((contDiff_coord 1 i).comp contDiff_cartanV₂).mul
      ((contDiff_coord 1 j).comp contDiff_cartanV₂))

private lemma continuous_cartanMatrix : Continuous cartanMatrix :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (contDiff_cartanMatrix_entry i j).continuous

private lemma cartanApply_eq (x ξ : EuclideanSpace ℝ (Fin 5)) :
    matrixApply (cartanMatrix x) ξ =
      ξ 0 • cartanV₁ +
        (ξ 1 - x 0 * ξ 2 + (x 0 ^ 2 / 2) * ξ 3 + (x 0 * x 1) * ξ 4) • cartanV₂ x := by
  ext i
  fin_cases i <;>
    simp [cartanMatrix, cartanV₁, cartanV₂, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
    ring

private lemma inner_gradient_cartanV₁ (g : EuclideanSpace ℝ (Fin 5) → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    ⟪gradient g x, cartanV₁⟫_ℝ = cartanX₁ g x := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, cartanV₁, cartanX₁, fderiv_coord_eq_inner_gradient]
  norm_num [Fin.isValue]

private lemma inner_gradient_cartanV₂ (g : EuclideanSpace ℝ (Fin 5) → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    ⟪gradient g x, cartanV₂ x⟫_ℝ = cartanX₂ g x := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, cartanV₂, cartanX₂, fderiv_coord_eq_inner_gradient]
  norm_num [Fin.isValue]
  ring

/-- The real `A_{\mathcal{B}_5}`-weighted squared gradient norm equals `(X₁ f)^2 + (X₂ f)^2`. -/
theorem matrixGradNormSqReal_cartanMatrix (f : EuclideanSpace ℝ (Fin 5) → ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    matrixGradNormSqReal cartanMatrix f x = cartanGradNormSq f x := by
  rw [matrixGradNormSqReal_apply, matrixGradInner_apply, ← inner_matrixApply, cartanApply_eq,
    inner_add_right, inner_smul_right, inner_smul_right, inner_gradient_cartanV₁,
    inner_gradient_cartanV₂]
  simp only [fderiv_coord_eq_inner_gradient, cartanX₁, cartanX₂, cartanGradNormSq]
  ring

/-- The divergence of the `A_{\mathcal{B}_5}`-weighted flux of a `C^2` function `f` equals
`\mathcal{L}_{\mathcal{B}_5} f = X₁^2 f + X₂^2 f`. -/
theorem vecDiv_matrixWeightedFlux_cartan {f : EuclideanSpace ℝ (Fin 5) → ℝ}
    {x : EuclideanSpace ℝ (Fin 5)} (hf : ContDiffAt ℝ 2 f x) :
    vecDiv (matrixWeightedFlux cartanMatrix (fun _ ↦ 1) 2 f) x = cartanSubLaplacian f x := by
  have hflux_eq : ∀ y, matrixWeightedFlux cartanMatrix (fun _ ↦ 1) 2 f y =
      cartanX₁ f y • cartanV₁ + cartanX₂ f y • cartanV₂ y := fun y ↦ by
    have h1 : gradient f y 0 = cartanX₁ f y := by
      rw [← inner_gradient_cartanV₁, PiLp.inner_apply, Fin.sum_univ_five]
      simp only [RCLike.inner_apply, conj_trivial, cartanV₁]
      norm_num [Fin.isValue]
    have h2 : gradient f y 1 - y 0 * gradient f y 2 + (y 0 ^ 2 / 2) * gradient f y 3 +
        y 0 * y 1 * gradient f y 4 = cartanX₂ f y := by
      rw [← inner_gradient_cartanV₂, PiLp.inner_apply, Fin.sum_univ_five]
      simp only [RCLike.inner_apply, conj_trivial, cartanV₂]
      norm_num [Fin.isValue]
      ring
    rw [matrixWeightedFlux_apply, sub_self, Real.rpow_zero, one_mul, one_smul, cartanApply_eq,
      h1, h2]
  rw [funext hflux_eq]
  have hX₁_diff : DifferentiableAt ℝ (cartanX₁ f) x := differentiableAt_fderiv_coord hf 0
  have hX₂_diff : DifferentiableAt ℝ (cartanX₂ f) x := by
    refine (((differentiableAt_fderiv_coord hf 1).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt.mul
        (differentiableAt_fderiv_coord hf 2))).add ?_).add ?_
    · have hc : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 5) ↦ y 0 ^ 2 / 2) x :=
        (((contDiff_coord 1 0).pow 2).div_const 2).differentiable one_ne_zero x
      exact hc.mul (differentiableAt_fderiv_coord hf 3)
    · have hc : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 5) ↦ y 0 * y 1) x :=
        ((contDiff_coord 1 0).differentiable one_ne_zero x).mul
          ((contDiff_coord 1 1).differentiable one_ne_zero x)
      exact hc.mul (differentiableAt_fderiv_coord hf 4)
  have hv₂_cd : ContDiff ℝ 1 cartanV₂ := contDiff_cartanV₂
  have hv₁_div : vecDiv (fun _ ↦ cartanV₁) x = 0 := by
    rw [vecDiv_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact fderiv_coord_zero_of_const_along i (differentiableAt_const (cartanV₁ i)) fun _ ↦ rfl
  have hv₂_div : vecDiv cartanV₂ x = 0 := by
    rw [vecDiv_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine fderiv_coord_zero_of_const_along i
      (((contDiff_coord 1 i).comp hv₂_cd).differentiable one_ne_zero x) fun t ↦ ?_
    fin_cases i <;> simp [cartanV₂, PiLp.add_apply, PiLp.smul_apply]
  have hs1 : DifferentiableAt ℝ (fun y ↦ cartanX₁ f y • cartanV₁) x :=
    hX₁_diff.smul (differentiableAt_const cartanV₁)
  have hs2 : DifferentiableAt ℝ (fun y ↦ cartanX₂ f y • cartanV₂ y) x :=
    hX₂_diff.smul (hv₂_cd.differentiable one_ne_zero x)
  rw [vecDiv_add hs1 hs2,
    vecDiv_smul hX₁_diff (differentiableAt_const cartanV₁),
    vecDiv_smul hX₂_diff (hv₂_cd.differentiable one_ne_zero x),
    inner_gradient_cartanV₁, inner_gradient_cartanV₂, hv₁_div, hv₂_div, mul_zero, mul_zero,
    add_zero, add_zero, cartanSubLaplacian]

/-- **Cartan group `\mathcal{B}_5` weighted `L^2` Hardy inequality** (Section 2, lines 541–553):
given a `C^2` positive fundamental solution `Φ` solving `\mathcal{L}_{\mathcal{B}_5} Φ = 0` on
`Ω` and `d(x) = Φ(x)^{1/(2-Q)} > r₀`, together with the Agarwal–Bohner–Li Bessel-pair condition,
`∫ x in Ω, |∇_{\mathcal{B}_5} d|^2 H_rad(d) |u|^2 ∂μ ≤
∫ x in Ω, W_rad(d) |∇_{\mathcal{B}_5} u|^2 ∂μ`. -/
theorem hardy_bessel_cartan {Q r₀ : ℝ} (hQ : 2 < Q) (hr₀ : 0 < r₀)
    {μ : Measure (EuclideanSpace ℝ (Fin 5))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 5))}
    {Φ : EuclideanSpace ℝ (Fin 5) → ℝ} {W_rad H_rad : ℝ → ℝ}
    (hΦ_cd2 : ContDiffOn ℝ 2 Φ Ω) (hΦ_pos : ∀ x ∈ Ω, 0 < Φ x)
    (hΦ_harm : ∀ x ∈ Ω, cartanSubLaplacian Φ x = 0)
    (hW_cont : ContinuousOn W_rad (Set.Ici r₀)) (hW_pos : ∀ r ∈ Set.Ici r₀, 0 < W_rad r)
    (hH_cont : ContinuousOn H_rad (Set.Ici r₀)) (hH_pos : ∀ r ∈ Set.Ici r₀, 0 < H_rad r)
    (hH_int : IntegrableOn (fun s ↦ s ^ (Q - 1) * H_rad s) (Set.Ici r₀))
    (hcond_int : IntegrableOn
      (fun s ↦ ablPhi (fun t ↦ t ^ (Q - 1) * H_rad t) s / (s ^ (Q - 1) * W_rad s))
      (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀,
      ablPhi (fun t ↦ t ^ (Q - 1) * H_rad t) s / (s ^ (Q - 1) * W_rad s) ≤ 1 / 2)
    (hr₀_dom : ∀ x ∈ Ω, r₀ < quasiNorm 2 Q Φ x) (u : 𝓓^{1}(Ω, ℂ)) :
    let d := quasiNorm 2 Q Φ
    ∫ x in (Ω : Set _), cartanGradNormSq d x * H_rad (d x) * ‖u x‖ ^ 2 ∂μ ≤
      ∫ x in (Ω : Set _), W_rad (d x) * cartanGradNormSqC (u : _ → ℂ) x ∂μ := by
  intro d
  have hflux_cd : ContDiffOn ℝ 1 (matrixWeightedFlux cartanMatrix (fun _ ↦ 1) 2 Φ) Ω :=
    contDiffOn_matrixWeightedFlux_two (fun i j ↦ (contDiff_cartanMatrix_entry i j).contDiffOn)
      contDiffOn_const hΦ_cd2 Ω.isOpen
  have hflux_div : ∀ x ∈ Ω, matrixPLaplacian cartanMatrix 2 Φ x = 0 := fun x hx ↦ by
    rw [matrixPLaplacian_apply,
      vecDiv_matrixWeightedFlux_cartan (hΦ_cd2.contDiffAt (Ω.isOpen.mem_nhds hx)), hΦ_harm x hx,
      neg_zero]
  have hineq := hardy_bessel (μ := μ) (by norm_num : (1 : ℝ) < 2) hQ hr₀
    (fun x _ ↦ cartanMatrix_posSemidef x) continuous_cartanMatrix.continuousOn
    (hΦ_cd2.of_le (by norm_num)) hΦ_pos hflux_cd hflux_div hW_cont hW_pos hH_cont hH_pos hH_int
    (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hcond_int)
    (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hcond_le) hr₀_dom u
  dsimp only at hineq
  have hL : ∫ x in (Ω : Set _),
      matrixGradNormReal cartanMatrix d x ^ (2 : ℝ) * H_rad (d x) * ‖(u : _ → ℂ) x‖ ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _), cartanGradNormSq d x * H_rad (d x) * ‖(u : _ → ℂ) x‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [Real.rpow_two, matrixGradNormReal_apply,
      Real.sq_sqrt (matrixGradNormSqReal_nonneg (cartanMatrix_posSemidef x) _),
      matrixGradNormSqReal_cartanMatrix, Real.rpow_two]
  have hR : ∫ x in (Ω : Set _),
      W_rad (d x) * matrixGradNorm cartanMatrix (u : _ → ℂ) x ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _), W_rad (d x) * cartanGradNormSqC (u : _ → ℂ) x ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    rw [Real.rpow_two, matrixGradNorm_apply,
      Real.sq_sqrt (matrixGradNormSq_nonneg (cartanMatrix_posSemidef x) _),
      matrixGradNormSq_apply, matrixGradNormSqReal_cartanMatrix, matrixGradNormSqReal_cartanMatrix,
      cartanGradNormSqC]
  rw [hL, hR] at hineq
  exact hineq

end EngelAndCartan

end Papers.arxiv_2101_07008
