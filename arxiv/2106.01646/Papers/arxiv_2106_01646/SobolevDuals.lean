module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.Energetic

/-!
# Sobolev Boundary Spaces, Duality, and Mapping Properties for the 1D Wave Single-Layer Operator

This module completes Section 2 of Steinbach, Urzúa-Torres, and Zank (`arXiv:2106.01646v1`),
constructing the time-zero boundary Sobolev spaces `H^1_{0,}(0, T)`, `H^1_{,0}(0, T)`,
`H^1_{0,}(\Sigma)`, and `H^1_{,0}(\Sigma)` as Hilbert spaces, proving the isomorphism
`V : L^2(\Sigma) \simeq_L H^1_{0,}(\Sigma)` (Eq. 2.7), the `[H^1_{,0}(\Sigma)]'`-ellipticity
of `-\overline{\partial}_t^{-1} V` (Eq. 2.8), and the extended isomorphism
`V : [H^1_{,0}(\Sigma)]' \simeq_L L^2(\Sigma)` (Eq. 2.9), together with a concrete numerical
witness on `L = 1, T = 2`.

## Main declarations

* `Papers.arxiv_2106_01646.H1LeftZero`, `Papers.arxiv_2106_01646.H1RightZero`,
  `Papers.arxiv_2106_01646.H1LeftZeroSigma`, `Papers.arxiv_2106_01646.H1RightZeroSigma`: Hilbert
  spaces with zero initial or terminal time conditions.
* `Papers.arxiv_2106_01646.singleLayerL2ToH1CLE`: isomorphism
  `V : L^2(\Sigma) \simeq_L H^1_{0,}(\Sigma)`.
* `Papers.arxiv_2106_01646.l2ToH1RightZeroSigmaDual`,
  `Papers.arxiv_2106_01646.h1RightZeroDualRiesz`,
  `Papers.arxiv_2106_01646.norm_volterraSigma_eq_dual_norm`,
  `Papers.arxiv_2106_01646.denseRange_l2ToH1RightZeroSigmaDual`: `L^2(\Sigma)` density and dual
  norm identity in `[H^1_{,0}(\Sigma)]'`.
* `Papers.arxiv_2106_01646.neg_inner_backwardVolterraSigma_singleLayer_ge`,
  `Papers.arxiv_2106_01646.singleLayerDualToL2CLE`,
  `Papers.arxiv_2106_01646.dual_ellipticity_singleLayer`: dual ellipticity (Eq. 2.8) and
  extended isomorphism (Eq. 2.9).
* `Papers.arxiv_2106_01646.concrete_energetic_witness`: explicit witness on `L = 1, T = 2`.

## Source correspondence

* `paper.tex`, Section 2 (`lines 422–546`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### 1. Boundary Sobolev Spaces `H^1_{0,}(0, T)` and `H^1_{,0}(0, T)` -/

/-- Left-zero Sobolev space `H^1_{0,}(0, T) = \{ u \in L^2(0, T) : \exists f \in L^2(0, T),
u = \partial_t^{-1} f \}`, equipped with the Hilbert norm `‖u‖ = ‖\partial_t u‖_{L^2(0, T)}`. -/
@[ext]
structure H1LeftZero {T : ℝ} (hT : 0 < T) : Type where
  /-- Underlying `L^2(0, T)` function. -/
  val : L2Interval T
  /-- Weak time derivative `\partial_t u \in L^2(0, T)` satisfying
  `u = \partial_t^{-1} (\partial_t u)`. -/
  derivVal : L2Interval T
  /-- Characterization `u = \partial_t^{-1} (\partial_t u)`. -/
  val_eq : val = volterraL2 hT derivVal

/-- Right-zero Sobolev space `H^1_{,0}(0, T) = \{ u \in L^2(0, T) : \exists f \in L^2(0, T),
u = \overline{\partial}_t^{-1} f \}`, equipped with the Hilbert norm
`‖u‖ = ‖\partial_t u‖_{L^2(0, T)}`. -/
@[ext]
structure H1RightZero {T : ℝ} (hT : 0 < T) : Type where
  /-- Underlying `L^2(0, T)` function. -/
  val : L2Interval T
  /-- Weak time derivative `\partial_t u \in L^2(0, T)` satisfying
  `u = \overline{\partial}_t^{-1} (\partial_t u)`. -/
  derivVal : L2Interval T
  /-- Characterization `u = \overline{\partial}_t^{-1} (\partial_t u)`. -/
  val_eq : val = backwardVolterraL2 hT derivVal

section H1LeftZeroInstances

variable {T : ℝ} {hT : 0 < T}

theorem H1LeftZero.derivVal_injective :
    Function.Injective (fun u : H1LeftZero hT ↦ u.derivVal) :=
  fun u v h ↦ H1LeftZero.ext (u.val_eq.trans (congr_arg (volterraL2 hT) h) |>.trans v.val_eq.symm) h

instance : Add (H1LeftZero hT) :=
  ⟨fun u v ↦ ⟨u.val + v.val, u.derivVal + v.derivVal, by rw [map_add, u.val_eq, v.val_eq]⟩⟩

instance : Zero (H1LeftZero hT) := ⟨⟨0, 0, by simp⟩⟩

instance : Neg (H1LeftZero hT) :=
  ⟨fun u ↦ ⟨-u.val, -u.derivVal, by rw [map_neg, u.val_eq]⟩⟩

instance : Sub (H1LeftZero hT) :=
  ⟨fun u v ↦ ⟨u.val - v.val, u.derivVal - v.derivVal, by rw [map_sub, u.val_eq, v.val_eq]⟩⟩

instance : SMul ℕ (H1LeftZero hT) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.derivVal, by rw [map_nsmul, u.val_eq]⟩⟩

instance : SMul ℤ (H1LeftZero hT) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.derivVal, by rw [map_zsmul, u.val_eq]⟩⟩

instance : SMul ℝ (H1LeftZero hT) :=
  ⟨fun c u ↦ ⟨c • u.val, c • u.derivVal, by rw [map_smul, u.val_eq]⟩⟩

instance : AddCommGroup (H1LeftZero hT) :=
  (H1LeftZero.derivVal_injective (hT := hT)).addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive-group homomorphism mapping `u ∈ H^1_{0,}(0, T)` to its weak time derivative. -/
@[expose] def H1LeftZero.derivHom {T : ℝ} {hT : 0 < T} : H1LeftZero hT →+ L2Interval T where
  toFun u := u.derivVal
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ (H1LeftZero hT) :=
  (H1LeftZero.derivVal_injective (hT := hT)).module ℝ
    (H1LeftZero.derivHom (hT := hT)) (fun _ _ ↦ rfl)

/-- Linear map mapping `u ∈ H^1_{0,}(0, T)` to its weak time derivative in `L^2(0, T)`. -/
@[expose] def H1LeftZero.derivLin {T : ℝ} {hT : 0 < T} : H1LeftZero hT →ₗ[ℝ] L2Interval T where
  toFun u := u.derivVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : NormedAddCommGroup (H1LeftZero hT) :=
  NormedAddCommGroup.induced (H1LeftZero hT) (L2Interval T)
    (H1LeftZero.derivLin (hT := hT)) (H1LeftZero.derivVal_injective (hT := hT))

instance : InnerProductSpace ℝ (H1LeftZero hT) where
  norm_smul_le c u := norm_smul_le c u.derivVal
  inner u v := ⟪u.derivVal, v.derivVal⟫_ℝ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.derivVal
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left u v w := inner_add_left u.derivVal v.derivVal w.derivVal
  smul_left u v c := inner_smul_left u.derivVal v.derivVal c

@[simp]
theorem H1LeftZero.inner_eq (_u _v : H1LeftZero hT) :
    ⟪_u, _v⟫_ℝ = ⟪_u.derivVal, _v.derivVal⟫_ℝ :=
  rfl

/-- Time derivative `\partial_t : H^1_{0,}(0, T) \simeq_{li} L^2(0, T)` as a linear isometric
isomorphism. -/
def H1LeftZero.timeDeriv : H1LeftZero hT ≃ₗᵢ[ℝ] L2Interval T where
  toFun u := u.derivVal
  invFun f := ⟨volterraL2 hT f, f, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := H1LeftZero.ext u.val_eq.symm rfl
  right_inv _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace (H1LeftZero hT) :=
  (H1LeftZero.timeDeriv (hT := hT)).toIsometryEquiv.completeSpace

@[simp]
theorem H1LeftZero.norm_eq (u : H1LeftZero hT) : ‖u‖ = ‖u.derivVal‖ :=
  rfl

@[simp]
theorem H1LeftZero.timeDeriv_apply (u : H1LeftZero hT) :
    H1LeftZero.timeDeriv (hT := hT) u = u.derivVal := by
  rw [H1LeftZero.timeDeriv]; rfl

@[simp]
theorem H1LeftZero.timeDeriv_symm_val (f : L2Interval T) :
    ((H1LeftZero.timeDeriv (hT := hT)).symm f).val = volterraL2 hT f := by
  rw [H1LeftZero.timeDeriv]; rfl

@[simp]
theorem H1LeftZero.timeDeriv_symm_derivVal (f : L2Interval T) :
    ((H1LeftZero.timeDeriv (hT := hT)).symm f).derivVal = f := by
  rw [H1LeftZero.timeDeriv]; rfl

/-- Continuous inclusion `H^1_{0,}(0, T) \hookrightarrow L^2(0, T)`. -/
def H1LeftZero.coeL2 : H1LeftZero hT →L[ℝ] L2Interval T :=
  (volterraL2 hT).comp
    (H1LeftZero.timeDeriv (hT := hT)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem H1LeftZero.coeL2_apply (u : H1LeftZero hT) : H1LeftZero.coeL2 u = u.val := by
  rw [H1LeftZero.coeL2, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    H1LeftZero.timeDeriv_apply]
  exact u.val_eq.symm

/-- Continuous representative of `u \in H^1_{0,}(0, T)` vanishing at `t = 0`. -/
def H1LeftZero.contRep (u : H1LeftZero hT) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, u.derivVal s

theorem H1LeftZero.contRep_zero (u : H1LeftZero hT) : u.contRep 0 = 0 := by
  simp [H1LeftZero.contRep]

theorem H1LeftZero.continuousOn_contRep (u : H1LeftZero hT) :
    ContinuousOn u.contRep (Set.Icc 0 T) := continuousOn_volterraRaw hT u.derivVal

theorem H1LeftZero.contRep_ae_eq (u : H1LeftZero hT) :
    u.contRep =ᵐ[volume.restrict (Set.Ioo 0 T)] (u.val : ℝ → ℝ) :=
  u.val_eq ▸ (coeFn_volterraL2 hT u.derivVal).symm

end H1LeftZeroInstances

section H1RightZeroInstances

variable {T : ℝ} {hT : 0 < T}

theorem H1RightZero.derivVal_injective :
    Function.Injective (fun u : H1RightZero hT ↦ u.derivVal) :=
  fun u v h ↦
    H1RightZero.ext (u.val_eq.trans (congr_arg (backwardVolterraL2 hT) h) |>.trans v.val_eq.symm) h

instance : Add (H1RightZero hT) :=
  ⟨fun u v ↦ ⟨u.val + v.val, u.derivVal + v.derivVal, by rw [map_add, u.val_eq, v.val_eq]⟩⟩

instance : Zero (H1RightZero hT) := ⟨⟨0, 0, by simp⟩⟩

instance : Neg (H1RightZero hT) :=
  ⟨fun u ↦ ⟨-u.val, -u.derivVal, by rw [map_neg, u.val_eq]⟩⟩

instance : Sub (H1RightZero hT) :=
  ⟨fun u v ↦ ⟨u.val - v.val, u.derivVal - v.derivVal, by rw [map_sub, u.val_eq, v.val_eq]⟩⟩

instance : SMul ℕ (H1RightZero hT) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.derivVal, by rw [map_nsmul, u.val_eq]⟩⟩

instance : SMul ℤ (H1RightZero hT) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.derivVal, by rw [map_zsmul, u.val_eq]⟩⟩

instance : SMul ℝ (H1RightZero hT) :=
  ⟨fun c u ↦ ⟨c • u.val, c • u.derivVal, by rw [map_smul, u.val_eq]⟩⟩

instance : AddCommGroup (H1RightZero hT) :=
  (H1RightZero.derivVal_injective (hT := hT)).addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive-group homomorphism mapping `u ∈ H^1_{,0}(0, T)` to its weak time derivative. -/
@[expose] def H1RightZero.derivHom {T : ℝ} {hT : 0 < T} : H1RightZero hT →+ L2Interval T where
  toFun u := u.derivVal
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ (H1RightZero hT) :=
  (H1RightZero.derivVal_injective (hT := hT)).module ℝ
    (H1RightZero.derivHom (hT := hT)) (fun _ _ ↦ rfl)

/-- Linear map mapping `u ∈ H^1_{,0}(0, T)` to its weak time derivative in `L^2(0, T)`. -/
@[expose] def H1RightZero.derivLin {T : ℝ} {hT : 0 < T} : H1RightZero hT →ₗ[ℝ] L2Interval T where
  toFun u := u.derivVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : NormedAddCommGroup (H1RightZero hT) :=
  NormedAddCommGroup.induced (H1RightZero hT) (L2Interval T)
    (H1RightZero.derivLin (hT := hT)) (H1RightZero.derivVal_injective (hT := hT))

instance : InnerProductSpace ℝ (H1RightZero hT) where
  norm_smul_le c u := norm_smul_le c u.derivVal
  inner u v := ⟪u.derivVal, v.derivVal⟫_ℝ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.derivVal
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left u v w := inner_add_left u.derivVal v.derivVal w.derivVal
  smul_left u v c := inner_smul_left u.derivVal v.derivVal c

@[simp]
theorem H1RightZero.inner_eq (_u _v : H1RightZero hT) :
    ⟪_u, _v⟫_ℝ = ⟪_u.derivVal, _v.derivVal⟫_ℝ :=
  rfl

/-- Time derivative `\partial_t : H^1_{,0}(0, T) \simeq_{li} L^2(0, T)` as a linear isometric
isomorphism. -/
def H1RightZero.timeDeriv : H1RightZero hT ≃ₗᵢ[ℝ] L2Interval T where
  toFun u := u.derivVal
  invFun f := ⟨backwardVolterraL2 hT f, f, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := H1RightZero.ext u.val_eq.symm rfl
  right_inv _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace (H1RightZero hT) :=
  (H1RightZero.timeDeriv (hT := hT)).toIsometryEquiv.completeSpace

@[simp]
theorem H1RightZero.norm_eq (u : H1RightZero hT) : ‖u‖ = ‖u.derivVal‖ :=
  rfl

@[simp]
theorem H1RightZero.timeDeriv_apply (u : H1RightZero hT) :
    H1RightZero.timeDeriv (hT := hT) u = u.derivVal := by
  rw [H1RightZero.timeDeriv]; rfl

@[simp]
theorem H1RightZero.timeDeriv_symm_val (f : L2Interval T) :
    ((H1RightZero.timeDeriv (hT := hT)).symm f).val = backwardVolterraL2 hT f := by
  rw [H1RightZero.timeDeriv]; rfl

@[simp]
theorem H1RightZero.timeDeriv_symm_derivVal (f : L2Interval T) :
    ((H1RightZero.timeDeriv (hT := hT)).symm f).derivVal = f := by
  rw [H1RightZero.timeDeriv]; rfl

/-- Continuous inclusion `H^1_{,0}(0, T) \hookrightarrow L^2(0, T)`. -/
def H1RightZero.coeL2 : H1RightZero hT →L[ℝ] L2Interval T :=
  (backwardVolterraL2 hT).comp
    (H1RightZero.timeDeriv (hT := hT)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem H1RightZero.coeL2_apply (u : H1RightZero hT) : H1RightZero.coeL2 u = u.val := by
  rw [H1RightZero.coeL2, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    H1RightZero.timeDeriv_apply]
  exact u.val_eq.symm

/-- Continuous representative of `u \in H^1_{,0}(0, T)` vanishing at `t = T`. -/
def H1RightZero.contRep (u : H1RightZero hT) (t : ℝ) : ℝ := -∫ s in t..T, u.derivVal s

theorem H1RightZero.contRep_right (u : H1RightZero hT) : u.contRep T = 0 := by
  simp [H1RightZero.contRep]

theorem H1RightZero.continuousOn_contRep (u : H1RightZero hT) :
    ContinuousOn u.contRep (Set.Icc 0 T) := continuousOn_backwardVolterraRaw hT u.derivVal

theorem H1RightZero.contRep_ae_eq (u : H1RightZero hT) :
    u.contRep =ᵐ[volume.restrict (Set.Ioo 0 T)] (u.val : ℝ → ℝ) :=
  u.val_eq ▸ (coeFn_backwardVolterraL2 hT u.derivVal).symm

end H1RightZeroInstances

/-! ### 2. Lateral Boundary Sobolev Spaces, Mapping Properties (2.7), (2.9),
and Ellipticity (2.8) -/

section MappingAndDuality

/-- Lateral boundary Sobolev space `H^1_{0,}(\Sigma) = H^1_{0,}(0, T) \times H^1_{0,}(0, T)`. -/
abbrev H1LeftZeroSigma {T : ℝ} (hT : 0 < T) : Type :=
  WithLp 2 (H1LeftZero hT × H1LeftZero hT)

/-- Lateral boundary Sobolev space `H^1_{,0}(\Sigma) = H^1_{,0}(0, T) \times H^1_{,0}(0, T)`. -/
abbrev H1RightZeroSigma {T : ℝ} (hT : 0 < T) : Type :=
  WithLp 2 (H1RightZero hT × H1RightZero hT)

/-- Componentwise time derivative `\partial_t : H^1_{0,}(\Sigma) \simeq_{li} L^2(\Sigma)`. -/
def timeDerivLeftSigma {T : ℝ} (hT : 0 < T) : H1LeftZeroSigma hT ≃ₗᵢ[ℝ] L2Sigma T :=
  LinearIsometryEquiv.withLpProdCongr 2 (H1LeftZero.timeDeriv (hT := hT))
    (H1LeftZero.timeDeriv (hT := hT))

/-- Componentwise time derivative `\partial_t : H^1_{,0}(\Sigma) \simeq_{li} L^2(\Sigma)`. -/
def timeDerivRightSigma {T : ℝ} (hT : 0 < T) : H1RightZeroSigma hT ≃ₗᵢ[ℝ] L2Sigma T :=
  LinearIsometryEquiv.withLpProdCongr 2 (H1RightZero.timeDeriv (hT := hT))
    (H1RightZero.timeDeriv (hT := hT))

@[simp]
theorem timeDerivRightSigma_symm_fst {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    WithLp.fst ((timeDerivRightSigma hT).symm w) =
      (H1RightZero.timeDeriv (hT := hT)).symm (WithLp.fst w) := by
  rw [timeDerivRightSigma]; rfl

@[simp]
theorem timeDerivRightSigma_symm_snd {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    WithLp.snd ((timeDerivRightSigma hT).symm w) =
      (H1RightZero.timeDeriv (hT := hT)).symm (WithLp.snd w) := by
  rw [timeDerivRightSigma]; rfl

/-- Squared-norm identity `‖u‖_{H^1_{0,}(\Sigma)}^2 = ‖\partial_t u_0‖_{L^2}^2 +
‖\partial_t u_L‖_{L^2}^2`. -/
theorem norm_sq_h1LeftZeroSigma {T : ℝ} (hT : 0 < T) (u : H1LeftZeroSigma hT) :
    ‖u‖ ^ 2 = ‖(WithLp.ofLp u).1.derivVal‖ ^ 2 + ‖(WithLp.ofLp u).2.derivVal‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2 u]
  simp only [WithLp.fst, WithLp.snd, H1LeftZero.norm_eq]

/-- **Mapping property (2.7) (``)**:
`V : L^2(\Sigma) \simeq_L H^1_{0,}(\Sigma)` is a topological linear isomorphism whose `L^2(\Sigma)`
coordinates agree with `singleLayerL2Op`. -/
def singleLayerL2ToH1CLE {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    L2Sigma T ≃L[ℝ] H1LeftZeroSigma hT :=
  (dtSingleLayerCLE hL hT).trans (timeDerivLeftSigma hT).symm.toContinuousLinearEquiv

@[simp]
theorem singleLayerL2ToH1CLE_fst_val {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    (WithLp.fst (singleLayerL2ToH1CLE hL hT w)).val =
      WithLp.fst (singleLayerL2Op hL hT w) := by
  rw [singleLayerL2ToH1CLE, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, dtSingleLayerCLE_apply, singleLayerL2Op_fst,
    timeDerivLeftSigma]
  exact H1LeftZero.timeDeriv_symm_val (WithLp.fst (dtSingleLayerOp hL hT w))

@[simp]
theorem singleLayerL2ToH1CLE_snd_val {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    (WithLp.snd (singleLayerL2ToH1CLE hL hT w)).val =
      WithLp.snd (singleLayerL2Op hL hT w) := by
  rw [singleLayerL2ToH1CLE, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, dtSingleLayerCLE_apply, singleLayerL2Op_snd,
    timeDerivLeftSigma]
  exact H1LeftZero.timeDeriv_symm_val (WithLp.snd (dtSingleLayerOp hL hT w))

/-- Integration-by-parts identity `⟪\overline{\partial}_t^{-1} V w, v⟫_{L^2(\Sigma)} =
-⟪V w, \partial_t^{-1} v⟫_{L^2(\Sigma)}` (line 477). -/
theorem inner_backwardVolterraSigma_singleLayer {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w v : L2Sigma T) :
    ⟪backwardVolterraSigma hT (singleLayerL2Op hL hT w), v⟫_ℝ =
      -⟪singleLayerL2Op hL hT w, volterraSigma hT v⟫_ℝ :=
  inner_backwardVolterraSigma hT (singleLayerL2Op hL hT w) v

/-- Energetic duality identity `⟪\overline{\partial}_t^{-1} V w, v⟫_{L^2(\Sigma)} =
-a(\partial_t^{-1} w, \partial_t^{-1} v)` (lines 488–492). -/
theorem inner_backwardVolterraSigma_singleLayer_eq_neg_energetic {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (w v : L2Sigma T) :
    ⟪backwardVolterraSigma hT (singleLayerL2Op hL hT w), v⟫_ℝ =
      -energeticForm hL hT (volterraSigma hT w) (volterraSigma hT v) := by
  rw [inner_backwardVolterraSigma_singleLayer, energeticForm_apply,
    real_inner_comm (volterraSigma hT v)]
  have hw := DFunLike.congr_fun (dtSingleLayerOp_comp_volterraSigma hL hT) w
  simp only [ContinuousLinearMap.comp_apply] at hw
  rw [hw]

/-- Riesz isomorphism `[H^1_{,0}(0, T)]' \simeq_{li} L^2(0, T)` matching the `L^2(0, T)` pairing. -/
def h1RightZeroDualToL2 {T : ℝ} (hT : 0 < T) :
    StrongDual ℝ (H1RightZero hT) ≃ₗᵢ[ℝ] L2Interval T :=
  ((InnerProductSpace.toDual ℝ (H1RightZero hT)).symm.trans
    (H1RightZero.timeDeriv (hT := hT))).trans (LinearIsometryEquiv.neg ℝ)

/-- Canonical `L^2(0, T)` pairing embedding `L^2(0, T) \to [H^1_{,0}(0, T)]'`. -/
def l2ToH1RightZeroDual {T : ℝ} (hT : 0 < T) :
    L2Interval T →L[ℝ] StrongDual ℝ (H1RightZero hT) :=
  (h1RightZeroDualToL2 hT).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (volterraL2 hT)

/-- Pointwise pairing formula `l2ToH1RightZeroDual hT w \phi = ⟪w, \phi.val⟫_{L^2(0, T)}`. -/
@[simp]
theorem l2ToH1RightZeroDual_apply {T : ℝ} (hT : 0 < T) (w : L2Interval T)
    (φ : H1RightZero hT) :
    l2ToH1RightZeroDual hT w φ = ⟪w, φ.val⟫_ℝ := by
  rw [l2ToH1RightZeroDual, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  change ((InnerProductSpace.toDual ℝ (H1RightZero hT))
    ((H1RightZero.timeDeriv (hT := hT)).symm (-volterraL2 hT w))) φ = ⟪w, φ.val⟫_ℝ
  rw [InnerProductSpace.toDual_apply_apply, H1RightZero.inner_eq,
    H1RightZero.timeDeriv_symm_derivVal, φ.val_eq, inner_neg_left]
  have e := inner_backwardVolterraL2 hT φ.derivVal w
  have c1 : ⟪w, backwardVolterraL2 hT φ.derivVal⟫_ℝ = ⟪backwardVolterraL2 hT φ.derivVal, w⟫_ℝ :=
    real_inner_comm _ _
  have c2 : ⟪volterraL2 hT w, φ.derivVal⟫_ℝ = ⟪φ.derivVal, volterraL2 hT w⟫_ℝ :=
    real_inner_comm _ _
  linarith [e, c1, c2]

/-- Exact dual-norm identity `‖\partial_t^{-1} w‖_{L^2(0, T)} = ‖w‖_{[H^1_{,0}(0, T)]'}`
(lines 529–531). -/
theorem norm_volterraL2_eq_dual_norm {T : ℝ} (hT : 0 < T) (w : L2Interval T) :
    ‖volterraL2 hT w‖ = ‖l2ToH1RightZeroDual hT w‖ := by
  rw [l2ToH1RightZeroDual, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.norm_map]

/-- Riesz isomorphism `[H^1_{,0}(\Sigma)]' \simeq_{li} L^2(\Sigma)` sending
`l2ToH1RightZeroSigmaDual hT w` to `\partial_t^{-1} w`. -/
def h1RightZeroDualRiesz {T : ℝ} (hT : 0 < T) :
    StrongDual ℝ (H1RightZeroSigma hT) ≃ₗᵢ[ℝ] L2Sigma T :=
  ((InnerProductSpace.toDual ℝ (H1RightZeroSigma hT)).symm.trans
    (timeDerivRightSigma hT)).trans (LinearIsometryEquiv.neg ℝ)

/-- Canonical `L^2(\Sigma)` pairing embedding `L^2(\Sigma) \to [H^1_{,0}(\Sigma)]'`. -/
def l2ToH1RightZeroSigmaDual {T : ℝ} (hT : 0 < T) :
    L2Sigma T →L[ℝ] StrongDual ℝ (H1RightZeroSigma hT) :=
  (h1RightZeroDualRiesz hT).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (volterraSigma hT)

/-- Pointwise pairing formula
`l2ToH1RightZeroSigmaDual hT w \phi = ⟪w, (\phi_0, \phi_L)⟫_{L^2(\Sigma)}`. -/
@[simp]
theorem l2ToH1RightZeroSigmaDual_apply {T : ℝ} (hT : 0 < T) (w : L2Sigma T)
    (φ : H1RightZeroSigma hT) :
    l2ToH1RightZeroSigmaDual hT w φ =
      ⟪(WithLp.ofLp w).1, (WithLp.ofLp φ).1.val⟫_ℝ +
      ⟪(WithLp.ofLp w).2, (WithLp.ofLp φ).2.val⟫_ℝ := by
  rw [l2ToH1RightZeroSigmaDual, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  change ((InnerProductSpace.toDual ℝ (H1RightZeroSigma hT))
    ((timeDerivRightSigma hT).symm (-volterraSigma hT w))) φ = _
  rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
    WithLp.ofLp_fst, WithLp.ofLp_snd,
    timeDerivRightSigma_symm_fst, timeDerivRightSigma_symm_snd,
    H1RightZero.inner_eq, H1RightZero.inner_eq, H1RightZero.timeDeriv_symm_derivVal,
    H1RightZero.timeDeriv_symm_derivVal]
  have h1 : WithLp.fst (-volterraSigma hT w) = -volterraL2 hT (WithLp.ofLp w).1 := by
    rw [← WithLp.ofLp_fst, WithLp.ofLp_neg, Prod.fst_neg, WithLp.ofLp_fst, volterraSigma_fst,
      ← WithLp.ofLp_fst]
  have h2 : WithLp.snd (-volterraSigma hT w) = -volterraL2 hT (WithLp.ofLp w).2 := by
    rw [← WithLp.ofLp_snd, WithLp.ofLp_neg, Prod.snd_neg, WithLp.ofLp_snd, volterraSigma_snd,
      ← WithLp.ofLp_snd]
  rw [h1, h2, (WithLp.ofLp φ).1.val_eq, (WithLp.ofLp φ).2.val_eq,
    inner_neg_left, inner_neg_left]
  have e1 := inner_backwardVolterraL2 hT (WithLp.ofLp φ).1.derivVal (WithLp.ofLp w).1
  have e2 := inner_backwardVolterraL2 hT (WithLp.ofLp φ).2.derivVal (WithLp.ofLp w).2
  have c1 := real_inner_comm (WithLp.ofLp w).1 (backwardVolterraL2 hT (WithLp.ofLp φ).1.derivVal)
  have c2 := real_inner_comm (WithLp.ofLp w).2 (backwardVolterraL2 hT (WithLp.ofLp φ).2.derivVal)
  have c3 := real_inner_comm (volterraL2 hT (WithLp.ofLp w).1) (WithLp.ofLp φ).1.derivVal
  have c4 := real_inner_comm (volterraL2 hT (WithLp.ofLp w).2) (WithLp.ofLp φ).2.derivVal
  linarith [e1, e2, c1, c2, c3, c4]

@[simp]
theorem h1RightZeroDualRiesz_l2ToH1RightZeroSigmaDual {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    h1RightZeroDualRiesz hT (l2ToH1RightZeroSigmaDual hT w) = volterraSigma hT w := by
  rw [l2ToH1RightZeroSigmaDual, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply]

/-- Exact dual-norm identity `‖\partial_t^{-1} w‖_{L^2(\Sigma)} = ‖w‖_{[H^1_{,0}(\Sigma)]'}`
(lines 529–531). -/
theorem norm_volterraSigma_eq_dual_norm {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    ‖volterraSigma hT w‖ = ‖l2ToH1RightZeroSigmaDual hT w‖ := by
  rw [l2ToH1RightZeroSigmaDual, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.norm_map]

/-- Density of `L^2(\Sigma)` inside `[H^1_{,0}(\Sigma)]'` (line 539). -/
theorem denseRange_l2ToH1RightZeroSigmaDual {T : ℝ} (hT : 0 < T) :
    DenseRange (l2ToH1RightZeroSigmaDual hT) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)
  have h1 := denseRange_volterraL2 hT
  have hprod : DenseRange (Prod.map (volterraL2 hT) (volterraL2 hT)) := h1.prodMap h1
  have hvis : DenseRange (volterraSigma hT) := by
    have hcomp : ⇑(volterraSigma hT) =
        fun x ↦ e.symm (Prod.map (volterraL2 hT) (volterraL2 hT) (e x)) := by
      funext x
      apply e.injective
      refine Prod.ext ?_ ?_
      · exact volterraSigma_fst hT x
      · exact volterraSigma_snd hT x
    rw [hcomp]
    exact e.symm.surjective.denseRange.comp
      (hprod.comp e.surjective.denseRange (Continuous.prodMap
        (volterraL2 hT).continuous (volterraL2 hT).continuous)) e.symm.continuous
  exact (h1RightZeroDualRiesz hT).symm.surjective.denseRange.comp hvis
    (h1RightZeroDualRiesz hT).symm.continuous

/-- **Dual ellipticity estimate (2.8) (``) on `L^2(\Sigma)`**:
`\sin^2(\pi / (2(n + 1))) ‖w‖_{[H^1_{,0}(\Sigma)]'}^2 \le
-⟪\overline{\partial}_t^{-1} V w, w⟫_{L^2(\Sigma)}`. -/
theorem neg_inner_backwardVolterraSigma_singleLayer_ge {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w : L2Sigma T) :
    Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 *
        ‖l2ToH1RightZeroSigmaDual hT w‖ ^ 2 ≤
      -⟪backwardVolterraSigma hT (singleLayerL2Op hL hT w), w⟫_ℝ := by
  rw [← norm_volterraSigma_eq_dual_norm hT w,
    inner_backwardVolterraSigma_singleLayer_eq_neg_energetic hL hT w w, neg_neg]
  exact theorem_aimi_ellipticity hL hT (volterraSigma hT w)

/-- **Extended single-layer topological linear isomorphism (2.9) (``)**:
`V : [H^1_{,0}(\Sigma)]' \simeq_L L^2(\Sigma)`. -/
def singleLayerDualToL2CLE {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    StrongDual ℝ (H1RightZeroSigma hT) ≃L[ℝ] L2Sigma T :=
  (h1RightZeroDualRiesz hT).toContinuousLinearEquiv.trans (dtSingleLayerCLE hL hT)

/-- `singleLayerDualToL2CLE` extends `singleLayerL2Op` on `L^2(\Sigma)`. -/
@[simp]
theorem singleLayerDualToL2CLE_l2 {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T) :
    singleLayerDualToL2CLE hL hT (l2ToH1RightZeroSigmaDual hT w) = singleLayerL2Op hL hT w := by
  simp only [singleLayerDualToL2CLE, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, h1RightZeroDualRiesz_l2ToH1RightZeroSigmaDual,
    dtSingleLayerCLE_apply]
  exact DFunLike.congr_fun (dtSingleLayerOp_comp_volterraSigma hL hT) w

/-- Topological linear isomorphism `-\overline{\partial}_t^{-1} V : [H^1_{,0}(\Sigma)]' \simeq_L
H^1_{,0}(\Sigma)` (line 541). -/
def negBackwardVolterraSingleLayerCLE {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    StrongDual ℝ (H1RightZeroSigma hT) ≃L[ℝ] H1RightZeroSigma hT :=
  (singleLayerDualToL2CLE hL hT).trans
    ((LinearIsometryEquiv.neg ℝ (E := L2Sigma T)).toContinuousLinearEquiv.trans
      (timeDerivRightSigma hT).symm.toContinuousLinearEquiv)

/-- Dual ellipticity (2.8) extended by continuity to every functional
`\psi \in [H^1_{,0}(\Sigma)]'`:
`\sin^2(\pi / (2(n + 1))) ‖\psi‖^2 \le \psi(-\overline{\partial}_t^{-1} V \psi)`. -/
theorem dual_ellipticity_singleLayer {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (ψ : StrongDual ℝ (H1RightZeroSigma hT)) :
    Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 * ‖ψ‖ ^ 2 ≤
      ψ (negBackwardVolterraSingleLayerCLE hL hT ψ) := by
  let z : L2Sigma T := h1RightZeroDualRiesz hT ψ
  have hnorm : ‖ψ‖ = ‖z‖ := (h1RightZeroDualRiesz hT).norm_map ψ |>.symm
  have heval : ψ (negBackwardVolterraSingleLayerCLE hL hT ψ) = energeticForm hL hT z z := by
    have hψ : ψ = (h1RightZeroDualRiesz hT).symm z :=
      ((h1RightZeroDualRiesz hT).symm_apply_apply ψ).symm
    have hrhs : negBackwardVolterraSingleLayerCLE hL hT ψ =
        (timeDerivRightSigma hT).symm (-dtSingleLayerOp hL hT z) := by
      simp [negBackwardVolterraSingleLayerCLE, singleLayerDualToL2CLE, z]
    rw [hrhs, hψ]
    change ((InnerProductSpace.toDual ℝ (H1RightZeroSigma hT))
      ((timeDerivRightSigma hT).symm (-z)))
        ((timeDerivRightSigma hT).symm (-dtSingleLayerOp hL hT z)) = _
    rw [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.inner_map_map,
      inner_neg_left, inner_neg_right, neg_neg, energeticForm_apply, real_inner_comm]
  rw [hnorm, heval]
  exact theorem_aimi_ellipticity hL hT z

end MappingAndDuality

/-! ### 3. Concrete Non-Vacuity Witness on `L = 1, T = 2` -/

section Witness

/-- Concrete non-vacuity check on `L = 1, T = 2`: `numTimeSlices 2 1 = 2`,
`\sin^2(\pi / (2 (2 + 1))) = 1 / 4`, and for the nonzero constant density `(1, 0) \in L^2(\Sigma)`
we have `‖w‖^2 = 2` and `a(w, w) = 1 \ge (1 / 4) \cdot 2`. -/
theorem concrete_energetic_witness :
    ∃ (L T : ℝ) (hL : 0 < L) (hT : 0 < T) (w : L2Sigma T),
      L = 1 ∧ T = 2 ∧ numTimeSlices T L = 2 ∧
      Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 = 1 / 4 ∧
      w ≠ 0 ∧ ‖w‖ ^ 2 = 2 ∧ energeticForm hL hT w w = 1 := by
  have hL : (0 : ℝ) < 1 := zero_lt_one
  have hT : (0 : ℝ) < 2 := zero_lt_two
  have hn : numTimeSlices 2 1 = 2 := by rw [numTimeSlices_def, div_one]; norm_num
  have hsin : Real.sin (Real.pi / (2 * ((numTimeSlices 2 1 : ℝ) + 1))) ^ 2 = 1 / 4 := by
    rw [hn]
    norm_num [show Real.pi / (2 * ((2 : ℝ) + 1)) = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hfin : volume (Set.Ioo (0 : ℝ) 2) < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  let c₁ : L2Interval 2 := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let w : L2Sigma 2 := WithLp.toLp 2 (c₁, 0)
  have hc₁_sq : ‖c₁‖ ^ 2 = 2 := by
    rw [norm_sq_l2Interval]
    have hcoe : (c₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 2)] fun _ ↦ 1 :=
      MemLp.coeFn_toLp (memLp_const (1 : ℝ))
    rw [integral_congr_ae (hcoe.mono fun _ ht ↦ by rw [ht, one_pow])]
    simp [Real.volume_real_Ioo_of_le hT.le]
  have hw_sq : ‖w‖ ^ 2 = 2 := by
    rw [norm_sq_l2Sigma]
    change ‖c₁‖ ^ 2 + ‖(0 : L2Interval 2)‖ ^ 2 = 2
    simp [hc₁_sq]
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hw_sq
    norm_num at hw_sq
  have ha : energeticForm hL hT w w = 1 := by
    rw [energeticForm_apply, inner_l2Sigma, WithLp.ofLp_fst (dtSingleLayerOp hL hT w),
      WithLp.ofLp_snd (dtSingleLayerOp hL hT w), dtSingleLayerOp_fst, dtSingleLayerOp_snd]
    have hw1 : WithLp.fst w = c₁ := rfl
    have hw2 : WithLp.snd w = 0 := rfl
    have hw1' : (WithLp.ofLp w).1 = c₁ := rfl
    have hw2' : (WithLp.ofLp w).2 = 0 := rfl
    rw [hw1, hw2, hw1', hw2', map_zero, add_zero, inner_zero_left, add_zero, inner_smul_right,
      real_inner_self_eq_norm_sq, hc₁_sq]
    norm_num
  exact ⟨1, 2, hL, hT, w, rfl, rfl, hn, hsin, hw_ne, hw_sq, ha⟩

end Witness

end Papers.arxiv_2106_01646
