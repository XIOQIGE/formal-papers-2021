/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Grafke, Sebastian Scholtes, Alfred
   Wagner, Maria G. Westdickenberg, "Numerics and analysis of Cahn--Hilliard critical points",
   arXiv:2104.03689, https://arxiv.org/abs/2104.03689. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03689.Basic
public import Papers.arxiv_2104_03689.ExtremalTriples

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Base Construction and Bounds for 2D Endpoint Counterexamples

Internal helper module in `namespace Papers.arxiv_2104_03689.EndpointCounterexample` defining the
smooth 2-dimensional function `uCounter` on `Q₄ = (-2, 2)²` (`p = 4`, `c_* = -3`) and proving its
basic regularity, derivative bounds, Steiner symmetry (`isSteinerSymmetricAtOrigin_uCounter`),
superlevel characterization (`superlevelSet_uCounter_eq_ball`), and Hypothesis `(H1)`
(`hypothesisH1_uCounter`), together with cross-module unfolding lemmas (`Rv_def`, `Rs_def`,
`Rcut_def`, `aP_def`, `αP_def`, `βP_def`, `gap0_def`, `uCounter_def`, etc.) used by
`Papers.arxiv_2104_03689.Counterexamples`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2104_03689.EndpointCounterexample

/-! ### Construction of the 2D Counterexample Function -/

/-- Base point `y₀ = (1, 1)` for the 2D endpoint counterexample. -/
def y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
/-- Base point `z₀ = (23/20, 17/20)` for the 2D endpoint counterexample. -/
def z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![23 / 20, 17 / 20]

/-- Transverse Gaussian scale `R_v = 1 / 1000`. -/
def Rv : ℝ := 1 / 1000
/-- Longitudinal Gaussian scale `R_s = 3 / 1000`. -/
def Rs : ℝ := 3 / 1000
/-- Cutoff ball radius `R_cut = 1 / 50` around `z₀`. -/
def Rcut : ℝ := 1 / 50
/-- Constant polynomial coefficient `a_P = 1 / 4000`. -/
def aP : ℝ := 1 / 4000
/-- Linear polynomial coefficient `α_P = 3 / 10`. -/
def αP : ℝ := 3 / 10
/-- Quadratic polynomial coefficient `β_P = 249 / 2`. -/
def βP : ℝ := 249 / 2
/-- Exact extremal triple gap value `181 / 4000`. -/
def gap0 : ℝ := 181 / 4000

@[simp] theorem y₀_0 : y₀ 0 = 1 := by rfl
@[simp] theorem y₀_1 : y₀ 1 = 1 := by rfl
@[simp] theorem z₀_0 : z₀ 0 = 23 / 20 := by rfl
@[simp] theorem z₀_1 : z₀ 1 = 17 / 20 := by rfl

/-- Linear functional `x ↦ x₀ + x₁` aligned with `(1, 1)`. -/
def sLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 1])
/-- Linear functional `x ↦ -x₀ + x₁` aligned with `(-1, 1)`. -/
def vLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![-1, 1])

@[simp] theorem sLin_apply (x : EuclideanSpace ℝ (Fin 2)) : sLin x = x 0 + x 1 := by
  simp [sLin, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]

@[simp] theorem vLin_apply (x : EuclideanSpace ℝ (Fin 2)) : vLin x = -x 0 + x 1 := by
  simp [vLin, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]

/-- Shifted longitudinal coordinate `sLin (x - z₀)`. -/
def sCoord (x : EuclideanSpace ℝ (Fin 2)) : ℝ := sLin (x - z₀)
/-- Shifted transverse coordinate `vLin (x - z₀)`. -/
def vCoord (x : EuclideanSpace ℝ (Fin 2)) : ℝ := vLin (x - z₀)

theorem sCoord_eq (x : EuclideanSpace ℝ (Fin 2)) :
    sCoord x = (x 0 - 23 / 20) + (x 1 - 17 / 20) := by simp [sCoord]

theorem vCoord_eq (x : EuclideanSpace ℝ (Fin 2)) :
    vCoord x = -(x 0 - 23 / 20) + (x 1 - 17 / 20) := by simp [vCoord]

theorem norm_sub_z₀_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - z₀‖ ^ 2 = (sCoord x ^ 2 + vCoord x ^ 2) / 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sCoord_eq, vCoord_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, z₀_0, z₀_1]; ring

/-- Quadratic polynomial `a_P + α_P v + β_P v²`. -/
def polyV (v : ℝ) : ℝ := aP + αP * v + βP * v ^ 2
/-- Longitudinal Gaussian factor `exp(-s² / (2 R_s²))`. -/
def gaussS (s : ℝ) : ℝ := Real.exp (-(s ^ 2 / (2 * Rs ^ 2)))
/-- Transverse Gaussian factor `exp(-v² / (2 R_v²))`. -/
def gaussV (v : ℝ) : ℝ := Real.exp (-(v ^ 2 / (2 * Rv ^ 2)))
/-- Transverse bump profile `polyV v * gaussV v`. -/
def bumpV (v : ℝ) : ℝ := polyV v * gaussV v
/-- Cutoff transition argument `2 - 2 ‖x - z₀‖² / R_cut²`. -/
def cutoffArg (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 - 2 * ‖x - z₀‖ ^ 2 / Rcut ^ 2

/-- Localized single-quadrant bump around `z₀`. -/
def χ₀ (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (cutoffArg x) * gaussS (sCoord x) * bumpV (vCoord x)

private def diagCLM (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![a * x 0, b * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
    · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)

/-- Reflection `(x₀, x₁) ↦ (-x₀, x₁)` across the `x₁`-axis. -/
def refl0CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := diagCLM (-1) 1
/-- Reflection `(x₀, x₁) ↦ (x₀, -x₁)` across the `x₀`-axis. -/
def refl1CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := diagCLM 1 (-1)

/-- Four-fold coordinate-reflection symmetrization of `χ₀`. -/
def χSym (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  χ₀ x + χ₀ (refl0CLM x) + χ₀ (refl1CLM x) + χ₀ (refl0CLM (refl1CLM x))

/-- Smooth Steiner-symmetric 2D counterexample `-‖x‖² - χSym x`. -/
def uCounter (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -‖x‖ ^ 2 - χSym x

@[simp] theorem refl0CLM_0 (x : EuclideanSpace ℝ (Fin 2)) : refl0CLM x 0 = -(x 0) := by
  simp [refl0CLM, diagCLM]
@[simp] theorem refl0CLM_1 (x : EuclideanSpace ℝ (Fin 2)) : refl0CLM x 1 = x 1 := by
  simp [refl0CLM, diagCLM]
@[simp] theorem refl1CLM_0 (x : EuclideanSpace ℝ (Fin 2)) : refl1CLM x 0 = x 0 := by
  simp [refl1CLM, diagCLM]
@[simp] theorem refl1CLM_1 (x : EuclideanSpace ℝ (Fin 2)) : refl1CLM x 1 = -(x 1) := by
  simp [refl1CLM, diagCLM]

private lemma refl0CLM_idem (x : EuclideanSpace ℝ (Fin 2)) : refl0CLM (refl0CLM x) = x := by
  ext i; fin_cases i <;> simp
private lemma refl1CLM_idem (x : EuclideanSpace ℝ (Fin 2)) : refl1CLM (refl1CLM x) = x := by
  ext i; fin_cases i <;> simp
private lemma refl01_comm (x : EuclideanSpace ℝ (Fin 2)) :
    refl0CLM (refl1CLM x) = refl1CLM (refl0CLM x) := by ext i; fin_cases i <;> simp

private lemma χSym_refl0 (x : EuclideanSpace ℝ (Fin 2)) : χSym (refl0CLM x) = χSym x := by
  simp only [χSym, refl0CLM_idem, ← refl01_comm]; ring
private lemma χSym_refl1 (x : EuclideanSpace ℝ (Fin 2)) : χSym (refl1CLM x) = χSym x := by
  simp only [χSym, refl1CLM_idem, refl01_comm]; ring

private lemma norm_sq_refl0 (x : EuclideanSpace ℝ (Fin 2)) : ‖refl0CLM x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
private lemma norm_sq_refl1 (x : EuclideanSpace ℝ (Fin 2)) : ‖refl1CLM x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem uCounter_refl0 (x : EuclideanSpace ℝ (Fin 2)) :
    uCounter (refl0CLM x) = uCounter x := by simp only [uCounter, norm_sq_refl0, χSym_refl0]
theorem uCounter_refl1 (x : EuclideanSpace ℝ (Fin 2)) :
    uCounter (refl1CLM x) = uCounter x := by simp only [uCounter, norm_sq_refl1, χSym_refl1]

/-! ### Smoothness, Support, and Elementary Bounds -/

private lemma contDiff_norm_sq_euc :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ inner ℝ x x := by
    ext x; rw [real_inner_self_eq_norm_sq]
  rw [heq]; exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)

theorem contDiff_χ₀ : ContDiff ℝ ∞ χ₀ := by
  have hcut : ContDiff ℝ ∞ cutoffArg :=
    contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq_euc.comp
      (contDiff_id.sub contDiff_const))).div_const _)
  have hs : ContDiff ℝ ∞ (fun x ↦ gaussS (sCoord x)) :=
    (((sLin.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2).div_const _).neg.exp
  have hvc : ContDiff ℝ ∞ vCoord := vLin.contDiff.comp (contDiff_id.sub contDiff_const)
  have hp : ContDiff ℝ ∞ (fun x ↦ polyV (vCoord x)) :=
    (contDiff_const.add (contDiff_const.mul hvc)).add (contDiff_const.mul (hvc.pow 2))
  have he : ContDiff ℝ ∞ (fun x ↦ gaussV (vCoord x)) := ((hvc.pow 2).div_const _).neg.exp
  exact ((Real.smoothTransition.contDiff.comp hcut).mul hs).mul (hp.mul he)

private lemma contDiff_χSym : ContDiff ℝ ∞ χSym :=
  ((contDiff_χ₀.add (contDiff_χ₀.comp refl0CLM.contDiff)).add
    (contDiff_χ₀.comp refl1CLM.contDiff)).add
    (contDiff_χ₀.comp (refl0CLM.contDiff.comp refl1CLM.contDiff))

theorem contDiff_uCounter : ContDiff ℝ ∞ uCounter :=
  contDiff_norm_sq_euc.neg.sub contDiff_χSym

private lemma polyV_pos (v : ℝ) : 0 < polyV v := by
  simp only [polyV, aP, αP, βP]; nlinarith [sq_nonneg (249 * v + 3 / 10)]

theorem bumpV_pos (v : ℝ) : 0 < bumpV v := mul_pos (polyV_pos v) (Real.exp_pos _)
theorem gaussS_pos (s : ℝ) : 0 < gaussS s := Real.exp_pos _
private lemma gaussV_pos (v : ℝ) : 0 < gaussV v := Real.exp_pos _

theorem gaussS_le_one (s : ℝ) : gaussS s ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by norm_num [Rs])))

private lemma χ₀_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ χ₀ x :=
  mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (gaussS_pos _).le) (bumpV_pos _).le

theorem χSym_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ χSym x :=
  add_nonneg (add_nonneg (add_nonneg (χ₀_nonneg _) (χ₀_nonneg _)) (χ₀_nonneg _)) (χ₀_nonneg _)

theorem χ₀_eq_zero_of_le_norm {x : EuclideanSpace ℝ (Fin 2)} (hx : Rcut ≤ ‖x - z₀‖) :
    χ₀ x = 0 := by
  have hle : cutoffArg x ≤ 0 := by
    simp only [cutoffArg]
    have := pow_le_pow_left₀ (by norm_num [Rcut]) hx 2
    rw [sub_nonpos, le_div_iff₀ (by norm_num [Rcut] : (0 : ℝ) < Rcut ^ 2)]; linarith
  simp [χ₀, Real.smoothTransition.zero_of_nonpos hle]

theorem cutoff_eq_one_of_sq_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - z₀‖ ^ 2 ≤ Rcut ^ 2 / 2) : Real.smoothTransition (cutoffArg x) = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  simp only [cutoffArg]
  have hdiv : 2 * ‖x - z₀‖ ^ 2 / Rcut ^ 2 ≤ 1 :=
    (div_le_one (by norm_num [Rcut] : (0 : ℝ) < Rcut ^ 2)).mpr (by linarith)
  linarith

theorem pos_coords_of_mem_ball_z₀ {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - z₀‖ < Rcut) : 1 < x 0 ∧ 4 / 5 < x 1 := by
  have h0 : |x 0 - z₀ 0| < Rcut := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - z₀) 0).trans_lt hx
  have h1 : |x 1 - z₀ 1| < Rcut := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (x - z₀) 1).trans_lt hx
  rw [abs_lt, z₀_0] at h0; rw [abs_lt, z₀_1] at h1
  norm_num [Rcut] at h0 h1; exact ⟨by linarith, by linarith⟩

private lemma Rcut_lt_norm_sub_of_nonpos_coord {x : EuclideanSpace ℝ (Fin 2)}
    (h : x 0 ≤ 0 ∨ x 1 ≤ 0) : Rcut < ‖x - z₀‖ := by
  have hsq : Rcut ^ 2 < ‖x - z₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rcases h with h0 | h1
    · have : (1 : ℝ) ≤ ‖(x - z₀) 0‖ ^ 2 := by
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, z₀_0]; nlinarith
      linarith [sq_nonneg ‖(x - z₀) 1‖, show Rcut ^ 2 < 1 by norm_num [Rcut]]
    · have : (1 / 2 : ℝ) ≤ ‖(x - z₀) 1‖ ^ 2 := by
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, z₀_1]; nlinarith
      linarith [sq_nonneg ‖(x - z₀) 0‖, show Rcut ^ 2 < 1 / 2 by norm_num [Rcut]]
  nlinarith [norm_nonneg (x - z₀), show (0 : ℝ) ≤ Rcut by norm_num [Rcut]]

theorem χ₀_eq_zero_of_nonpos_coord {x : EuclideanSpace ℝ (Fin 2)}
    (h : x 0 ≤ 0 ∨ x 1 ≤ 0) : χ₀ x = 0 :=
  χ₀_eq_zero_of_le_norm (Rcut_lt_norm_sub_of_nonpos_coord h).le

theorem χSym_eq_χ₀_of_pos_coords {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) : χSym x = χ₀ x := by
  simp [χSym, χ₀_eq_zero_of_nonpos_coord (x := refl0CLM x) (Or.inl (by simp; linarith)),
    χ₀_eq_zero_of_nonpos_coord (x := refl1CLM x) (Or.inr (by simp; linarith)),
    χ₀_eq_zero_of_nonpos_coord (x := refl0CLM (refl1CLM x)) (Or.inl (by simp; linarith))]

private lemma χ₀_eq_zero_eventually_of_le_coord {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ≤ 0 ∨ x 1 ≤ 0) : χ₀ =ᶠ[𝓝 x] 0 := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | Rcut < ‖y - z₀‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  filter_upwards [hopen.mem_nhds (Rcut_lt_norm_sub_of_nonpos_coord hx)] with y hy
  exact χ₀_eq_zero_of_le_norm hy.le

private lemma χSym_eq_zero_eventually_of_coord_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 0 ∨ x 1 = 0) : χSym =ᶠ[𝓝 x] 0 := by
  have hcond : ∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ((L x) 0 ≤ 0 ∨ (L x) 1 ≤ 0) → (fun y ↦ χ₀ (L y)) =ᶠ[𝓝 x] 0 := fun L hLx ↦
    L.continuous.continuousAt.tendsto.eventually (χ₀_eq_zero_eventually_of_le_coord hLx)
  have h0 := hcond (ContinuousLinearMap.id ℝ _)
    (by rcases hx with h | h <;> [left; right] <;> simp [h])
  have h1 := hcond refl0CLM (by rcases hx with h | h <;> [left; right] <;> simp [h])
  have h2 := hcond refl1CLM (by rcases hx with h | h <;> [left; right] <;> simp [h])
  have h3 := hcond (refl0CLM.comp refl1CLM)
    (by rcases hx with h | h <;> [left; right] <;> simp [h])
  filter_upwards [h0, h1, h2, h3] with y hy0 hy1 hy2 hy3
  simpa [χSym] using congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hy0 hy1) hy2) hy3

theorem exp_ge_taylor2 {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hsum; norm_num at hsum; linarith

theorem exp_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hsum; norm_num at hsum; linarith

private lemma exp_ge_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hsum; norm_num at hsum; linarith

theorem exp_neg_le_one_sub_add {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s)
  have hf : ∀ s : ℝ, HasDerivAt f (-1 + s + Real.exp (-s)) s := fun s ↦
    ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
      ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_id s).neg.exp)).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring)
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ ↦ (hf s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
        rw [(hf s).deriv]; linarith [Real.add_one_le_exp (-s)]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [f, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h0
  linarith

theorem bumpV_le (v : ℝ) : bumpV v ≤ 42 / 100000 := by
  set u := 1000 * v with hu_def
  have hv_eq : v = u / 1000 := by rw [hu_def]; ring
  have hpoly : polyV v ≤ (42 / 100000) * (1 + u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2) := by
    rw [hv_eq]; simp only [polyV, aP, αP, βP]
    nlinarith [sq_nonneg (u ^ 2 - 4 / 5), sq_nonneg (u - 100 / 113)]
  have hgauss : gaussV v = (Real.exp (u ^ 2 / 2))⁻¹ := by
    simp only [gaussV, ← Real.exp_neg]; congr 1; rw [hv_eq]; norm_num [Rv]; ring
  rw [bumpV, hgauss, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact hpoly.trans (mul_le_mul_of_nonneg_left (exp_ge_taylor2 (by positivity)) (by norm_num))

theorem bumpV_le_aP_of_nonpos {v : ℝ} (hv : v ≤ 0) : bumpV v ≤ aP := by
  have hpoly : polyV v ≤ aP * (1 + (1000 * v) ^ 2 / 2) := by
    simp only [polyV, aP, αP, βP]; nlinarith
  have hgauss : gaussV v = (Real.exp ((1000 * v) ^ 2 / 2))⁻¹ := by
    simp only [gaussV, ← Real.exp_neg]; congr 1; norm_num [Rv]; ring
  rw [bumpV, hgauss, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact hpoly.trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp ((1000 * v) ^ 2 / 2)]) (by norm_num [aP]))

private lemma χ₀_le (x : EuclideanSpace ℝ (Fin 2)) : χ₀ x ≤ 42 / 100000 := by
  have h1 : Real.smoothTransition (cutoffArg x) * gaussS (sCoord x) ≤ 1 := by
    have := mul_le_mul (Real.smoothTransition.le_one (cutoffArg x)) (gaussS_le_one (sCoord x))
      (gaussS_pos _).le zero_le_one
    linarith
  simpa [χ₀] using mul_le_mul h1 (bumpV_le (vCoord x)) (bumpV_pos _).le zero_le_one

theorem χSym_le (x : EuclideanSpace ℝ (Fin 2)) : χSym x ≤ 42 / 100000 := by
  by_cases h0 : 0 ≤ x 0 <;> by_cases h1 : 0 ≤ x 1
  · rw [χSym_eq_χ₀_of_pos_coords h0 h1]; exact χ₀_le x
  · push Not at h1
    rw [← χSym_refl1 x, χSym_eq_χ₀_of_pos_coords (by simpa using h0) (by simp; linarith)]
    exact χ₀_le _
  · push Not at h0
    rw [← χSym_refl0 x, χSym_eq_χ₀_of_pos_coords (by simp; linarith) (by simpa using h1)]
    exact χ₀_le _
  · push Not at h0 h1
    rw [← χSym_refl0 x, ← χSym_refl1 (refl0CLM x),
      χSym_eq_χ₀_of_pos_coords (by simp; linarith) (by simp; linarith)]
    exact χ₀_le _

/-! ### Derivatives and Gradient Bounds -/

private lemma hasDerivAt_expNegInvGlue (t : ℝ) :
    HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := by
  simpa [Polynomial.eval_X] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t

theorem hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt Real.smoothTransition
      (((t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) * expNegInvGlue t * expNegInvGlue (1 - t)) /
        (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 2) t := by
  have ha := hasDerivAt_expNegInvGlue t
  have hb : HasDerivAt (fun s : ℝ ↦ expNegInvGlue (1 - s))
      (-((1 - t)⁻¹ ^ 2 * expNegInvGlue (1 - t))) t :=
    ((hasDerivAt_expNegInvGlue (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv
      (by ring)
  refine (ha.div (ha.add hb) (Real.smoothTransition.pos_denom t).ne').congr_deriv ?_
  simp only [Pi.add_apply]; ring

private lemma deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t := by
  rw [(hasDerivAt_smoothTransition t).deriv]
  positivity [expNegInvGlue.nonneg t, expNegInvGlue.nonneg (1 - t)]

private lemma sq_mul_exp_neg_le_four {y : ℝ} (hy : 0 ≤ y) : y ^ 2 * Real.exp (-y) ≤ 4 := by
  have hexp : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have hsq := pow_le_pow_left₀ (by linarith) hexp 2
  have h2 : (Real.exp (y / 2)) ^ 2 = Real.exp y := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos y)]
  linarith [show (y / 2) ^ 2 = y ^ 2 / 4 by ring]

private lemma deriv_smoothTransition_le (t : ℝ) : deriv Real.smoothTransition t ≤ 65 := by
  rw [(hasDerivAt_smoothTransition t).deriv]
  set a := expNegInvGlue t; set b := expNegInvGlue (1 - t)
  rcases le_or_gt t 0 with ht0 | ht0
  · simp [a, expNegInvGlue.zero_of_nonpos ht0]
  rcases le_or_gt 1 t with ht1 | ht1
  · simp [b, expNegInvGlue.zero_of_nonpos (by linarith : 1 - t ≤ 0)]
  have ha_pos := expNegInvGlue.pos_of_pos ht0
  have hb_pos := expNegInvGlue.pos_of_pos (sub_pos.mpr ht1)
  have ha_eq : a = Real.exp (-t⁻¹) := by simp [a, expNegInvGlue, not_le.mpr ht0]
  have hb_eq : b = Real.exp (-(1 - t)⁻¹) := by
    simp [b, expNegInvGlue, not_le.mpr (sub_pos.mpr ht1)]
  have hexp2_inv : (1 : ℝ) / 16 ≤ Real.exp (-2) := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 4
    have h3 : (Real.exp (-(1 / 2 : ℝ))) ^ 4 = Real.exp (-2) := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [show ((1 : ℝ) / 2) ^ 4 = 1 / 16 by norm_num]
  have h4ab : a * b / (a + b) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (a - b)]
  have ha_bd : t⁻¹ ^ 2 * a ≤ 4 := ha_eq ▸ sq_mul_exp_neg_le_four (inv_nonneg.mpr ht0.le)
  have hb_bd : (1 - t)⁻¹ ^ 2 * b ≤ 4 :=
    hb_eq ▸ sq_mul_exp_neg_le_four (inv_nonneg.mpr (sub_nonneg.mpr ht1.le))
  have hdiv_le16 : ∀ x y : ℝ, 0 < x → 0 < y → 1 / 16 ≤ x → x / (x + y) ^ 2 ≤ 16 :=
    fun x y hx hy hx16 ↦ by
      have h3 : x / (x + y) ^ 2 ≤ x / x ^ 2 := by gcongr; exact le_add_of_nonneg_right hy.le
      rw [show x / x ^ 2 = 1 / x by rw [sq, div_mul_cancel_left₀ hx.ne', one_div]] at h3
      exact h3.trans (by rw [div_le_iff₀ hx]; linarith)
  rcases le_or_gt t (1 / 2) with hhalf | hhalf
  · have hinv1 : (1 - t)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr ht1)]; linarith
    have hinv1_sq : (1 - t)⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_nonneg.mpr (sub_nonneg.mpr ht1.le)]
    have hb_div : b / (a + b) ^ 2 ≤ 16 := by
      rw [add_comm a b]
      exact hdiv_le16 b a hb_pos ha_pos
        (hexp2_inv.trans (by rw [hb_eq, Real.exp_le_exp]; linarith))
    calc ((t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) * a * b) / (a + b) ^ 2
        = (t⁻¹ ^ 2 * a) * (b / (a + b) ^ 2) + (1 - t)⁻¹ ^ 2 * (a * b / (a + b) ^ 2) := by ring
      _ ≤ 4 * 16 + 4 * (1 / 4) := by gcongr
      _ = 65 := by norm_num
  · have hinv0 : t⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ ht0]; linarith
    have hinv0_sq : t⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_nonneg.mpr ht0.le]
    have ha_div : a / (a + b) ^ 2 ≤ 16 :=
      hdiv_le16 a b ha_pos hb_pos (hexp2_inv.trans (by rw [ha_eq, Real.exp_le_exp]; linarith))
    calc ((t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) * a * b) / (a + b) ^ 2
        = t⁻¹ ^ 2 * (a * b / (a + b) ^ 2) + ((1 - t)⁻¹ ^ 2 * b) * (a / (a + b) ^ 2) := by ring
      _ ≤ 4 * (1 / 4) + 4 * 16 := by gcongr
      _ = 65 := by norm_num

/-- Analytic derivative of `bumpV`. -/
def bumpVDeriv (v : ℝ) : ℝ :=
  (αP + (2 * βP - aP / Rv ^ 2) * v - (αP / Rv ^ 2) * v ^ 2 - (βP / Rv ^ 2) * v ^ 3) * gaussV v

theorem hasDerivAt_bumpV (v : ℝ) : HasDerivAt bumpV (bumpVDeriv v) v := by
  have hp : HasDerivAt polyV (αP + 2 * βP * v) v :=
    (((hasDerivAt_const v aP).add ((hasDerivAt_id v).const_mul αP)).add
      ((hasDerivAt_pow 2 v).const_mul βP)).congr_deriv (by ring)
  have hg : HasDerivAt gaussV (-(v / Rv ^ 2) * gaussV v) v :=
    ((((hasDerivAt_pow 2 v).div_const (2 * Rv ^ 2)).neg).exp).congr_deriv (by simp [gaussV]; ring)
  refine (hp.mul hg).congr_deriv ?_
  simp only [bumpVDeriv, polyV, gaussV]; ring

theorem bumpVDeriv_ge_neg (v : ℝ) : -(285 / 1000) ≤ bumpVDeriv v := by
  set u := 1000 * v with hu_def
  have hv_eq : v = u / 1000 := by rw [hu_def]; ring
  have hexp := exp_ge_taylor4 (by positivity : (0 : ℝ) ≤ u ^ 2 / 2)
  set Q := αP + (2 * βP - aP / Rv ^ 2) * v - (αP / Rv ^ 2) * v ^ 2 - (βP / Rv ^ 2) * v ^ 3
  have hpoly : -(285 / 1000) * (1 + (u ^ 2 / 2) + (u ^ 2 / 2) ^ 2 / 2 + (u ^ 2 / 2) ^ 3 / 6 +
      (u ^ 2 / 2) ^ 4 / 24) ≤ Q := by
    simp only [Q]; rw [hv_eq]; simp only [aP, αP, βP, Rv]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 117 / 200)
        (sq_nonneg (7 * u ^ 4 / 2925 - 167 * u ^ 3 / 2925 - 131 * u ^ 2 / 585 - u / 1170 + 1)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 244529 / 2340000)
        (sq_nonneg (14054 * u ^ 4 / 1222645 - 221464 * u ^ 3 / 1222645 -
          67771 * u ^ 2 / 244529 + u)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 325352423 / 9781160000)
        (sq_nonneg (-134666284 * u ^ 4 / 1626762115 - 681030216 * u ^ 3 / 1626762115 + u ^ 2)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1023041862917 / 650704846000000)
        (sq_nonneg (-556518308432 * u ^ 4 / 1023041862917 + u ^ 3)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 20845939036231 / 654746792266880000) (sq_nonneg (u ^ 4))]
  have hgauss : gaussV v = (Real.exp (u ^ 2 / 2))⁻¹ := by
    simp only [gaussV, ← Real.exp_neg]; congr 1; rw [hv_eq]; norm_num [Rv]; ring
  rw [bumpVDeriv, hgauss, neg_le_iff_add_nonneg]
  have hle : -(285 / 1000) * Real.exp (u ^ 2 / 2) ≤ Q := by
    have := mul_le_mul_of_nonpos_left hexp (by norm_num : -(285 / 1000 : ℝ) ≤ 0); linarith
  have hpos := mul_nonneg (by linarith : 0 ≤ Q + (285 / 1000) * Real.exp (u ^ 2 / 2))
    (inv_nonneg.mpr (Real.exp_pos (u ^ 2 / 2)).le)
  have hrw : (285 / 1000 : ℝ) + Q * (Real.exp (u ^ 2 / 2))⁻¹ =
      (Q + (285 / 1000) * Real.exp (u ^ 2 / 2)) * (Real.exp (u ^ 2 / 2))⁻¹ := by
    field_simp [(Real.exp_pos (u ^ 2 / 2)).ne']; ring
  linarith

private lemma bumpVDeriv_le_of_poly {v C : ℝ} (hC : 0 ≤ C)
    (hpoly : αP + (2 * βP - aP / Rv ^ 2) * v - (αP / Rv ^ 2) * v ^ 2 - (βP / Rv ^ 2) * v ^ 3 ≤
      C * (1 + ((1000 * v) ^ 2 / 2) + ((1000 * v) ^ 2 / 2) ^ 2 / 2 +
        ((1000 * v) ^ 2 / 2) ^ 3 / 6 + ((1000 * v) ^ 2 / 2) ^ 4 / 24)) :
    bumpVDeriv v ≤ C := by
  have hexp := exp_ge_taylor4 (by positivity : (0 : ℝ) ≤ (1000 * v) ^ 2 / 2)
  have hgauss : gaussV v = (Real.exp ((1000 * v) ^ 2 / 2))⁻¹ := by
    simp only [gaussV, ← Real.exp_neg]; congr 1; norm_num [Rv]; ring
  rw [bumpVDeriv, hgauss, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact hpoly.trans (mul_le_mul_of_nonneg_left hexp hC)

theorem abs_bumpVDeriv_le (v : ℝ) : |bumpVDeriv v| ≤ 301 / 1000 := by
  set u := 1000 * v with hu_def
  have hv_eq : v = u / 1000 := by rw [hu_def]; ring
  refine abs_le.mpr ⟨by linarith [bumpVDeriv_ge_neg v], bumpVDeriv_le_of_poly (by norm_num) ?_⟩
  rw [← hu_def, hv_eq]; simp only [aP, αP, βP, Rv]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) (sq_nonneg (u / 2 + 1)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1801 / 4000) (sq_nonneg (249 * u ^ 2 / 1801 + u)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 418099 / 14408000) (sq_nonneg (u ^ 2)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 301 / 48000) (sq_nonneg (u ^ 3)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 301 / 384000) (sq_nonneg (u ^ 4))]

theorem abs_bumpVDeriv_le_of_half {v : ℝ} (hv : 1 / 2 ≤ |1000 * v|) :
    |bumpVDeriv v| ≤ 29 / 100 := by
  set u := 1000 * v with hu_def
  have hv_eq : v = u / 1000 := by rw [hu_def]; ring
  have hu_sq : (1 / 4 : ℝ) ≤ u ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hv 2
    rw [sq_abs] at this; linarith [show ((1 / 2 : ℝ) ^ 2 = 1 / 4) by norm_num]
  refine abs_le.mpr ⟨by linarith [bumpVDeriv_ge_neg v], bumpVDeriv_le_of_poly (by norm_num) ?_⟩
  rw [← hu_def, hv_eq]; simp only [aP, αP, βP, Rv]
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) (sub_nonneg.mpr hu_sq),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 400) (sq_nonneg (u / 5 + 1)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 3949 / 10000) (sq_nonneg (1245 * u ^ 2 / 7898 + u)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 167041 / 6318400) (sq_nonneg (u ^ 2)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 4800) (sq_nonneg (u ^ 3)),
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 38400) (sq_nonneg (u ^ 4))]

theorem hasDerivAt_gaussS (s : ℝ) : HasDerivAt gaussS (-(s / Rs ^ 2) * gaussS s) s := by
  have he : HasDerivAt (fun t ↦ -(t ^ 2 / (2 * Rs ^ 2))) (-(s / Rs ^ 2)) s :=
    (((hasDerivAt_pow 2 s).div_const (2 * Rs ^ 2)).neg).congr_deriv (by ring)
  exact (he.exp).congr_deriv (by simp [gaussS]; ring)

private lemma abs_gaussS_deriv_le (s : ℝ) : |-(s / Rs ^ 2) * gaussS s| ≤ (61 / 100) / Rs := by
  set st := s / Rs with hst_def
  have hs_eq : s = Rs * st := by rw [hst_def, mul_div_cancel₀ _ (by norm_num [Rs])]
  have hle : ∀ t : ℝ, t ≤ (61 / 100) * (1 + t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 +
      (t ^ 2 / 2) ^ 3 / 6) := fun t ↦ by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 61 / 100)
        (sq_nonneg (5 * t ^ 3 / 61 - 15 * t ^ 2 / 61 - 50 * t / 61 + 1)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2381 / 12200)
        (sq_nonneg (-232 * t ^ 3 / 2381 - 2110 * t ^ 2 / 2381 + t)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 11617 / 1904800)
        (sq_nonneg (-8680 * t ^ 3 / 11617 + t ^ 2)),
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 7477 / 2230464) (sq_nonneg (t ^ 3))]
  have h1 : |st| ≤ (61 / 100) * (1 + st ^ 2 / 2 + (st ^ 2 / 2) ^ 2 / 2 +
      (st ^ 2 / 2) ^ 3 / 6) := by
    have hp := hle st; have hn :=
      hle (-st); simp only [neg_sq] at hn; exact abs_le.mpr ⟨by linarith, hp⟩
  have hg : gaussS s = (Real.exp (st ^ 2 / 2))⁻¹ := by
    simp only [gaussS, ← Real.exp_neg]; congr 1; rw [hs_eq]; field_simp [show Rs ≠
      0 by norm_num [Rs]]
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num [Rs] : (0 : ℝ) < Rs ^ 2),
    abs_of_pos (gaussS_pos s), hg, show |s| / Rs ^ 2 = |st| / Rs by
      rw [hst_def, abs_div, abs_of_pos (by norm_num [Rs] : (0 : ℝ) < Rs)]; ring,
    div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by norm_num [Rs] : (0 : ℝ) < Rs),
    mul_inv_le_iff₀ (Real.exp_pos _)]
  exact h1.trans (mul_le_mul_of_nonneg_left (exp_ge_taylor3 (by positivity)) (by norm_num))

theorem abs_gaussS_sub_le (s1 s2 : ℝ) :
    |gaussS s1 - gaussS s2| ≤ (|s1| + |s1 - s2|) / Rs ^ 2 * |s1 - s2| := by
  have hstep : ∀ a b : ℝ, a < b →
      |gaussS b - gaussS a| ≤ max |a| |b| / Rs ^ 2 * |b - a| := fun a b hab ↦ by
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope gaussS _ hab
      (fun r _ ↦ (hasDerivAt_gaussS r).continuousAt.continuousWithinAt)
      (fun r _ ↦ hasDerivAt_gaussS r)
    have hslope : gaussS b - gaussS a = (-(ξ / Rs ^ 2) * gaussS ξ) * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; rw [hξ]; field_simp [hne]
    have hξ_bd : |ξ| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [hξ_mem.1, neg_le_abs a]),
        le_trans (by linarith [hξ_mem.2, le_abs_self b]) (le_max_right _ _)⟩
    rw [hslope, abs_mul, abs_mul, abs_neg, abs_div,
      abs_of_pos (by norm_num [Rs] : (0 : ℝ) < Rs ^ 2), abs_of_pos (gaussS_pos ξ)]
    have h1 : |ξ| / Rs ^ 2 * gaussS ξ ≤ max |a| |b| / Rs ^ 2 :=
      (mul_le_of_le_one_right (by positivity) (gaussS_le_one ξ)).trans
        (div_le_div_of_nonneg_right hξ_bd (by positivity))
    exact mul_le_mul h1 le_rfl (abs_nonneg _) (by positivity)
  have hs2_le : |s2| ≤ |s1| + |s1 - s2| := by
    have h := abs_sub_abs_le_abs_sub s2 s1
    rw [abs_sub_comm] at h
    linarith
  have hmax_le : max |s1| |s2| ≤ |s1| + |s1 - s2| :=
    max_le (le_add_of_nonneg_right (abs_nonneg _)) hs2_le
  rcases lt_trichotomy s2 s1 with hlt | heq | hgt
  · have h := hstep s2 s1 hlt
    rw [max_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hmax_le (by positivity)) (abs_nonneg _))
  · simp [heq]
  · rw [abs_sub_comm]
    have h := hstep s1 s2 hgt
    rw [abs_sub_comm s2 s1] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hmax_le (by positivity)) (abs_nonneg _))

theorem abs_gaussS_sub_le_const (s1 s2 : ℝ) :
    |gaussS s1 - gaussS s2| ≤ (61 / 100) / Rs * |s1 - s2| := by
  have hstep : ∀ a b : ℝ, a < b → |gaussS b - gaussS a| ≤ (61 / 100) / Rs * (b - a) :=
    fun a b hab ↦ by
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope gaussS _ hab
        (fun r _ ↦ (hasDerivAt_gaussS r).continuousAt.continuousWithinAt)
        (fun r _ ↦ hasDerivAt_gaussS r)
      have hslope : gaussS b - gaussS a = (-(ξ / Rs ^ 2) * gaussS ξ) * (b - a) := by
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'; rw [hξ]; field_simp [hne]
      rw [hslope, abs_mul, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right (abs_gaussS_deriv_le ξ) (sub_pos.mpr hab).le
  rcases lt_trichotomy s2 s1 with hlt | heq | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]; exact hstep s2 s1 hlt
  · simp [heq]
  · rw [abs_sub_comm, abs_sub_comm s1 s2, abs_of_pos (sub_pos.mpr hgt)]; exact hstep s1 s2 hgt

private lemma hasFDerivAt_cutoffArg (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt cutoffArg
      ((-(4 / Rcut ^ 2)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (x - z₀)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - z₀‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (x - z₀)).comp (ContinuousLinearMap.id ℝ _)) x :=
    ((hasFDerivAt_id x).sub_const z₀).norm_sq
  have h2 := (h1.const_mul (2 / Rcut ^ 2)).const_sub 2
  have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 - 2 / Rcut ^ 2 * ‖y - z₀‖ ^ 2) = cutoffArg := by
    ext y; simp only [cutoffArg]; ring
  rw [hfn] at h2
  refine h2.congr_fderiv ?_
  ext w; simp only [neg_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.id_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]; ring

theorem hasFDerivAt_χ₀ (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt χ₀
      (((deriv Real.smoothTransition (cutoffArg x) * gaussS (sCoord x) * bumpV (vCoord x)) •
          ((-(4 / Rcut ^ 2)) •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (x - z₀))) +
        ((Real.smoothTransition (cutoffArg x) * (-(sCoord x / Rs ^ 2) * gaussS (sCoord x)) *
          bumpV (vCoord x)) • sLin) +
        ((Real.smoothTransition (cutoffArg x) * gaussS (sCoord x) *
          bumpVDeriv (vCoord x)) • vLin)) x := by
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (cutoffArg x))
      (cutoffArg x) :=
    ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero).hasDerivAt
  have hcut := hst.comp_hasFDerivAt x (hasFDerivAt_cutoffArg x)
  have hs := (hasDerivAt_gaussS (sCoord x)).comp_hasFDerivAt x
    (sLin.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z₀))
  have hv := (hasDerivAt_bumpV (vCoord x)).comp_hasFDerivAt x
    (vLin.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z₀))
  have hcut_s : HasFDerivAt (fun y ↦ Real.smoothTransition (cutoffArg y) * gaussS (sCoord y))
      _ x := hcut.mul hs
  refine (hcut_s.mul hv).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.comp_id]; ring

private lemma mul4_abs_le {a b c d A B C D : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) :
    |a * b * c * d| ≤ A * B * C * D := by
  have hA := (abs_nonneg a).trans ha; have hB := (abs_nonneg b).trans hb
  have hC := (abs_nonneg c).trans hc
  have h1 := mul_le_mul ha hb (abs_nonneg b) hA
  have h2 := mul_le_mul h1 hc (abs_nonneg c) (mul_nonneg hA hB)
  rw [abs_mul, abs_mul, abs_mul]
  exact mul_le_mul h2 hd (abs_nonneg d) (mul_nonneg (mul_nonneg hA hB) hC)

theorem fderiv_χ₀_annulus_abs_le {ξ w : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ‖w‖ ≤ δ) (h_ann : Rcut ^ 2 / 2 < ‖ξ - z₀‖ ^ 2) (h_in : ‖ξ - z₀‖ < Rcut) :
    |fderiv ℝ χ₀ ξ w| ≤ (3 / 100) * δ := by
  rw [(hasFDerivAt_χ₀ ξ).fderiv]
  set st := sCoord ξ / Rs; set u := 1000 * vCoord ξ
  have hexp_arg : 22 ≤ st ^ 2 / 2 + u ^ 2 / 2 := by
    have hsum_sq : Rcut ^ 2 ≤ sCoord ξ ^ 2 + vCoord ξ ^ 2 := by
      rw [norm_sub_z₀_sq] at h_ann; linarith
    have hdiv : (sCoord ξ ^ 2 + vCoord ξ ^ 2) / (2 * Rs ^ 2) ≤ st ^ 2 / 2 + u ^ 2 / 2 := by
      rw [show st ^ 2 / 2 + u ^ 2 / 2 = sCoord ξ ^ 2 / (2 * Rs ^ 2) + vCoord ξ ^ 2 / (2 * Rv ^ 2) by
        simp [st, u, Rs, Rv]; ring, add_div]
      exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _)
        (by norm_num [Rv]) (by norm_num [Rs, Rv])) _
    exact (by norm_num [Rcut, Rs] : (22 : ℝ) ≤ Rcut ^ 2 / (2 * Rs ^ 2)).trans
      ((div_le_div_of_nonneg_right hsum_sq (by norm_num [Rs])).trans hdiv)
  have hsplit : gaussS (sCoord ξ) * gaussV (vCoord ξ) =
      (Real.exp (3 / 4 * (st ^ 2 / 2 + u ^ 2 / 2)))⁻¹ *
        Real.exp (-(st ^ 2 / 8)) * Real.exp (-(u ^ 2 / 8)) := by
    simp only [gaussS, gaussV, st, u, ← Real.exp_neg, ← Real.exp_add]; congr 1
    norm_num [Rs, Rv]; ring
  have hexp16 : (Real.exp (3 / 4 * (st ^ 2 / 2 + u ^ 2 / 2)))⁻¹ ≤ (2 / 5 : ℝ) ^ 16 := by
    rw [show (2 / 5 : ℝ) ^ 16 =
      ((5 / 2 : ℝ) ^ 16)⁻¹ by norm_num, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    have h52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by have := exp_ge_taylor2 zero_le_one; linarith
    have h1 : (5 / 2 : ℝ) ^ 16 ≤ Real.exp 16 := by
      have := pow_le_pow_left₀ (by norm_num) h52 16; rwa [← Real.exp_nat_mul, mul_one] at this
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hpoly_le : polyV (vCoord ξ) ≤ 1 / 5 := by
    have hsq := pow_lt_pow_left₀ h_in (norm_nonneg _) two_ne_zero; rw [norm_sub_z₀_sq] at hsq
    have hv1 : vCoord ξ ^ 2 < 1 / 900 := by
      nlinarith [sq_nonneg (sCoord ξ), show (2 : ℝ) * Rcut ^ 2 < 1 / 900 by norm_num [Rcut]]
    have hv_abs : |vCoord ξ| ≤ 1 / 30 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    simp only [polyV, aP, αP, βP]; nlinarith [abs_le.mp hv_abs]
  have hs_w : |sLin w| ≤ 2 * δ := by
    have : sLin w ^ 2 ≤ 4 * δ ^ 2 := by
      have hs1 := (EuclideanSpace.norm_sq_eq w).symm
      rw [sLin_apply]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hs1
      have hnw := pow_le_pow_left₀ (norm_nonneg _) hw 2; nlinarith [sq_nonneg (w 0 - w 1)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hv_w : |vLin w| ≤ 2 * δ := by
    have : vLin w ^ 2 ≤ 4 * δ ^ 2 := by
      have hs1 := (EuclideanSpace.norm_sq_eq w).symm
      rw [vLin_apply]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hs1
      have hnw := pow_le_pow_left₀ (norm_nonneg _) hw 2; nlinarith [sq_nonneg (w 0 + w 1)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hid_w : |InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (ξ - z₀) w| ≤ Rcut * δ := by
    rw [InnerProductSpace.toDual_apply_apply]
    exact (abs_real_inner_le_norm (ξ -
      z₀) w).trans (mul_le_mul h_in.le hw (norm_nonneg w) (by norm_num [Rcut]))
  have hst1 : |Real.smoothTransition (cutoffArg ξ)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hst_bd : |deriv Real.smoothTransition (cutoffArg ξ)| ≤ 65 := by
    rw [abs_of_nonneg (deriv_smoothTransition_nonneg _)]; exact deriv_smoothTransition_le _
  have hcut_bd : |-(4 / Rcut ^ 2) * InnerProductSpace.toDual ℝ _ (ξ - z₀) w| ≤ 200 * δ := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num [Rcut] : (0 : ℝ) < 4 / Rcut ^ 2)]
    exact (mul_le_mul_of_nonneg_left hid_w (by norm_num [Rcut])).trans
      (by norm_num [Rcut]; linarith)
  simp only [add_apply, smul_apply, smul_eq_mul]
  let t1 := deriv Real.smoothTransition (cutoffArg ξ) * gaussS (sCoord ξ) * bumpV (vCoord ξ) *
    (-(4 / Rcut ^ 2) * InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (ξ - z₀) w)
  let t2 := Real.smoothTransition (cutoffArg ξ) * (-(sCoord ξ / Rs ^ 2) * gaussS (sCoord ξ)) *
    bumpV (vCoord ξ) * sLin w
  let t3 := Real.smoothTransition (cutoffArg ξ) * gaussS (sCoord ξ) * bumpVDeriv (vCoord ξ) * vLin w
  have ht1 : |t1| ≤ (1 / 100) * δ := by
    have hrew : t1 =
      deriv Real.smoothTransition (cutoffArg ξ) * (gaussS (sCoord ξ) * gaussV (vCoord ξ)) *
        polyV (vCoord ξ) * (-(4 / Rcut ^ 2) * InnerProductSpace.toDual ℝ _ (ξ - z₀) w) := by
      simp only [t1, bumpV]; ring
    have hg_le : |gaussS (sCoord ξ) * gaussV (vCoord ξ)| ≤ (2 / 5 : ℝ) ^ 16 := by
      rw [abs_of_pos (mul_pos (gaussS_pos _) (gaussV_pos _)), hsplit]
      have hst_e : Real.exp (-(st ^ 2 / 8)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hu_e : Real.exp (-(u ^ 2 / 8)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h1 : (Real.exp (3 / 4 * (st ^ 2 / 2 + u ^ 2 / 2)))⁻¹ * Real.exp (-(st ^ 2 / 8)) ≤
          (2 / 5 : ℝ) ^ 16 :=
        (mul_le_mul hexp16 hst_e (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
      exact (mul_le_mul h1 hu_e (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    have hp_le : |polyV (vCoord ξ)| ≤ 1 / 5 := by rw [abs_of_pos (polyV_pos _)]; exact hpoly_le
    rw [hrew]
    refine (mul4_abs_le hst_bd hg_le hp_le hcut_bd).trans ?_
    calc 65 * (2 / 5) ^ 16 * (1 / 5) * (200 * δ)
        = (65 * (2 / 5) ^ 16 * (1 / 5) * 200) * δ := by ring
      _ ≤ (1 / 100) * δ := mul_le_mul_of_nonneg_right (by norm_num) hδ
  have ht2 : |t2| ≤ (1 / 100) * δ := by
    have hst_exp : |st| * Real.exp (-(st ^ 2 / 8)) ≤ 4 := by
      have hlin : |st| ≤ 4 * (1 + st ^ 2 / 8) := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (st + 1), sq_nonneg (st - 1)]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hlin.trans (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (st ^ 2 / 8)]) (by norm_num))
    have he3 : |(Real.exp (3 / 4 * (st ^ 2 / 2 + u ^ 2 / 2)))⁻¹ * Real.exp (-(u ^ 2 / 8))| ≤
        (2 / 5 : ℝ) ^ 16 := by
      rw [abs_of_pos (mul_pos (inv_pos.mpr (Real.exp_pos _)) (Real.exp_pos _))]
      have hu_e : Real.exp (-(u ^ 2 / 8)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact (mul_le_mul hexp16 hu_e (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    have hfac : |-(sCoord ξ / Rs ^ 2) * (gaussS (sCoord ξ) * gaussV (vCoord ξ)) *
        polyV (vCoord ξ)| ≤ (1 / Rs) * 4 * (2 / 5 : ℝ) ^ 16 * (1 / 5) := by
      have hrew : -(sCoord ξ / Rs ^ 2) * (gaussS (sCoord ξ) * gaussV (vCoord ξ)) *
          polyV (vCoord ξ) =
          -(1 / Rs) * (st * Real.exp (-(st ^ 2 / 8))) *
            ((Real.exp (3 / 4 * (st ^ 2 / 2 + u ^ 2 / 2)))⁻¹ * Real.exp (-(u ^ 2 / 8))) *
            polyV (vCoord ξ) := by rw [hsplit]; simp only [st, Rs]; ring
      rw [hrew]
      exact mul4_abs_le (by rw [abs_neg, abs_of_pos (by norm_num [Rs] : (0 : ℝ) < 1 / Rs)])
        (by rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact hst_exp) he3
        (by rw [abs_of_pos (polyV_pos _)]; exact hpoly_le)
    rw [show t2 = Real.smoothTransition (cutoffArg ξ) *
      (-(sCoord ξ / Rs ^ 2) * (gaussS (sCoord ξ) * gaussV (vCoord ξ)) * polyV (vCoord ξ)) *
      sLin w * 1 by simp only [t2, bumpV]; ring]
    refine (mul4_abs_le hst1 hfac hs_w (by norm_num : |(1 : ℝ)| ≤ 1)).trans ?_
    have hc : 1 * (1 / Rs * 4 * (2 / 5 : ℝ) ^ 16 * (1 / 5)) * 2 * 1 ≤ 1 / 100 := by norm_num [Rs]
    nlinarith
  have ht3 : |t3| ≤ (1 / 100) * δ := by
    set q := 3 / 10 - u / 1000 - (3 / 10) * u ^ 2 - (249 / 2000) * u ^ 3
    have hq_exp : |q| * Real.exp (-(u ^ 2 / 8)) ≤ 4 := by
      have hbd : |q| ≤ 4 * (1 + u ^ 2 / 8 + (u ^ 2 / 8) ^ 2 / 2) := by
        have h1 : q ≤ 4 * (1 + u ^ 2 / 8 + (u ^ 2 / 8) ^ 2 / 2) := by
          have hs : 0 ≤ (1 / 32 : ℝ) * (u ^ 2 + (249 / 125 : ℝ) * u) ^ 2 +
              (1 / 2 : ℝ) * (u + 1 / 1000) ^ 2 + (175998 / 1000000 : ℝ) * u ^ 2 := by positivity
          have hid : 4 * (1 + u ^ 2 / 8 + (u ^ 2 / 8) ^ 2 / 2) - q =
              (1 / 32 : ℝ) * (u ^ 2 + (249 / 125 : ℝ) * u) ^ 2 +
                (1 / 2 : ℝ) * (u + 1 / 1000) ^ 2 + (175998 / 1000000 : ℝ) * u ^ 2 +
                (7399999 / 2000000 : ℝ) := by simp only [q]; ring
          linarith
        have h2 : -(4 * (1 + u ^ 2 / 8 + (u ^ 2 / 8) ^ 2 / 2)) ≤ q := by
          have hs : 0 ≤ (1 / 32 : ℝ) * (u ^ 2 - (249 / 125 : ℝ) * u) ^ 2 +
              (1 / 20 : ℝ) * (u - 1 / 100) ^ 2 + (12999 / 500000 : ℝ) * u ^ 2 := by positivity
          have hid : q + 4 * (1 + u ^ 2 / 8 + (u ^ 2 / 8) ^ 2 / 2) =
              (1 / 32 : ℝ) * (u ^ 2 - (249 / 125 : ℝ) * u) ^ 2 +
                (1 / 20 : ℝ) * (u - 1 / 100) ^ 2 + (12999 / 500000 : ℝ) * u ^ 2 +
                (859999 / 200000 : ℝ) := by simp only [q]; ring
          linarith
        exact abs_le.mpr ⟨h2, h1⟩
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hbd.trans (mul_le_mul_of_nonneg_left (exp_ge_taylor2 (by positivity)) (by norm_num))
    have he3 : |(Real.exp (3 / 4 * (st ^ 2 / 2 + u ^ 2 / 2)))⁻¹ * Real.exp (-(st ^ 2 / 8))| ≤
        (2 / 5 : ℝ) ^ 16 := by
      rw [abs_of_pos (mul_pos (inv_pos.mpr (Real.exp_pos _)) (Real.exp_pos _))]
      have hst_e : Real.exp (-(st ^ 2 / 8)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact (mul_le_mul hexp16 hst_e (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
    have hfac : |gaussS (sCoord ξ) * bumpVDeriv (vCoord ξ)| ≤ 4 * (2 / 5 : ℝ) ^ 16 := by
      have hrew : gaussS (sCoord ξ) * bumpVDeriv (vCoord ξ) =
          1 * (q * Real.exp (-(u ^ 2 / 8))) *
            ((Real.exp (3 / 4 * (st ^ 2 / 2 + u ^ 2 / 2)))⁻¹ * Real.exp (-(st ^ 2 / 8))) * 1 := by
        rw [show bumpVDeriv (vCoord ξ) = q * gaussV (vCoord ξ) by
          simp only [bumpVDeriv, q, u, aP, αP, βP, Rv]; ring, mul_left_comm, hsplit]; ring
      have hqb : |q * Real.exp (-(u ^ 2 / 8))| ≤ 4 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact hq_exp
      rw [hrew]
      exact (mul4_abs_le (by norm_num : |(1 : ℝ)| ≤ 1) hqb he3
        (by norm_num : |(1 : ℝ)| ≤ 1)).trans_eq (by ring)
    rw [show t3 = Real.smoothTransition (cutoffArg ξ) *
      (gaussS (sCoord ξ) * bumpVDeriv (vCoord ξ)) * vLin w * 1 by simp only [t3]; ring]
    refine (mul4_abs_le hst1 hfac hv_w (by norm_num : |(1 : ℝ)| ≤ 1)).trans ?_
    have hc : 1 * (4 * (2 / 5 : ℝ) ^ 16) * 2 * 1 ≤ 1 / 100 := by norm_num
    nlinarith
  change |t1 + t2 + t3| ≤ (3 / 100) * δ
  calc |t1 + t2 + t3| ≤ |t1 + t2| + |t3| := abs_add_le _ _
    _ ≤ |t1| + |t2| + |t3| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (3 / 100) * δ := by linarith

private lemma fderiv_χ₀_single_abs_lt_one (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |fderiv ℝ χ₀ x (EuclideanSpace.single i 1)| < 1 := by
  set e := EuclideanSpace.single i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  rcases le_or_gt Rcut ‖x - z₀‖ with h_out | h_in
  · have hcut_le : cutoffArg x ≤ 0 := by
      simp only [cutoffArg]; have := pow_le_pow_left₀ (by norm_num [Rcut]) h_out 2
      rw [sub_nonpos, le_div_iff₀ (by norm_num [Rcut] : (0 : ℝ) < Rcut ^ 2)]; linarith
    have hdst0 : deriv Real.smoothTransition (cutoffArg x) = 0 := by
      rw [(hasDerivAt_smoothTransition (cutoffArg x)).deriv,
        expNegInvGlue.zero_of_nonpos hcut_le]; ring
    rw [(hasFDerivAt_χ₀ x).fderiv]
    simp [Real.smoothTransition.zero_of_nonpos hcut_le, hdst0]
  · rcases le_or_gt (‖x - z₀‖ ^ 2) (Rcut ^ 2 / 2) with h_inner | h_ann
    · rw [(hasFDerivAt_χ₀ x).fderiv]
      have hdst0 : deriv Real.smoothTransition (cutoffArg x) = 0 := by
        rw [(hasDerivAt_smoothTransition (cutoffArg x)).deriv]
        have h1mc : 1 - cutoffArg x ≤ 0 := by
          simp only [cutoffArg]
          have hdiv : 2 * ‖x - z₀‖ ^ 2 / Rcut ^ 2 ≤ 1 :=
            (div_le_one (by norm_num [Rcut] : (0 : ℝ) < Rcut ^ 2)).mpr (by linarith)
          linarith
        simp [expNegInvGlue.zero_of_nonpos h1mc]
      simp only [hdst0, zero_mul, zero_smul, zero_add, add_apply, smul_apply, smul_eq_mul]
      have hse : |sLin e| ≤ 1 := by fin_cases i <;> simp [e]
      have hve : |vLin e| ≤ 1 := by fin_cases i <;> simp [e]
      have hst1 : |Real.smoothTransition (cutoffArg x)| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
      have hb : |bumpV (vCoord x)| ≤ 42 / 100000 := by
        rw [abs_of_pos (bumpV_pos _)]; exact bumpV_le _
      have hgs1 : |gaussS (sCoord x)| ≤ 1 := by
        rw [abs_of_pos (gaussS_pos _)]; exact gaussS_le_one _
      have ht2 := (mul4_abs_le hst1 (abs_gaussS_deriv_le (sCoord x)) hb hse).trans
        (by norm_num [Rs] : (1 : ℝ) * ((61 / 100) / Rs) * (42 / 100000) * 1 ≤ 14 / 100)
      have ht3 := (mul4_abs_le hst1 hgs1 (abs_bumpVDeriv_le (vCoord x)) hve).trans (by ring_nf; rfl)
      set a2 := Real.smoothTransition (cutoffArg x) *
        (-(sCoord x / Rs ^ 2) * gaussS (sCoord x)) * bumpV (vCoord x) * sLin e
      set a3 := Real.smoothTransition (cutoffArg x) * gaussS (sCoord x) *
        bumpVDeriv (vCoord x) * vLin e
      linarith [abs_add_le a2 a3]
    · exact (fderiv_χ₀_annulus_abs_le zero_le_one he_norm.le h_ann h_in).trans_lt (by norm_num)

private lemma fderiv_χSym_eq_fderiv_χ₀_of_pos_coords {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) : fderiv ℝ χSym x = fderiv ℝ χ₀ x := by
  have hmem : ∀ᶠ y in 𝓝 x, 0 < y 0 ∧ 0 < y 1 := Filter.inter_mem
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hx0))
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousAt.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hx1))
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [hmem] with y ⟨hy0, hy1⟩; exact χSym_eq_χ₀_of_pos_coords hy0.le hy1.le

private lemma fderiv_χSym_single_abs_lt_one (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |fderiv ℝ χSym x (EuclideanSpace.single i 1)| < 1 := by
  have hdiff_χ : Differentiable ℝ χSym := contDiff_χSym.differentiable (by simp)
  have hrefl0_fd : ∀ j y, fderiv ℝ χSym y (EuclideanSpace.single j 1) =
      fderiv ℝ χSym (refl0CLM y) (refl0CLM (EuclideanSpace.single j 1)) := fun j y ↦ by
    have hev : (χSym ∘ ⇑refl0CLM) = χSym := funext χSym_refl0
    have hch := (hdiff_χ (refl0CLM y)).hasFDerivAt.comp y refl0CLM.hasFDerivAt
    rw [hev] at hch; exact congrArg (fun L ↦ L (EuclideanSpace.single j 1)) hch.fderiv
  have hrefl1_fd : ∀ j y, fderiv ℝ χSym y (EuclideanSpace.single j 1) =
      fderiv ℝ χSym (refl1CLM y) (refl1CLM (EuclideanSpace.single j 1)) := fun j y ↦ by
    have hev : (χSym ∘ ⇑refl1CLM) = χSym := funext χSym_refl1
    have hch := (hdiff_χ (refl1CLM y)).hasFDerivAt.comp y refl1CLM.hasFDerivAt
    rw [hev] at hch; exact congrArg (fun L ↦ L (EuclideanSpace.single j 1)) hch.fderiv
  have hL0_0 : refl0CLM (EuclideanSpace.single 0 1) = -(EuclideanSpace.single 0 1) := by
    ext j; fin_cases j <;> simp
  have hL0_1 : refl0CLM (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    ext j; fin_cases j <;> simp
  have hL1_0 : refl1CLM (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    ext j; fin_cases j <;> simp
  have hL1_1 : refl1CLM (EuclideanSpace.single 1 1) = -(EuclideanSpace.single 1 1) := by
    ext j; fin_cases j <;> simp
  have hpos_case : ∀ j : Fin 2, ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 → 0 ≤ y 1 →
      |fderiv ℝ χSym y (EuclideanSpace.single j 1)| < 1 := fun j y hy0 hy1 ↦ by
    rcases eq_or_lt_of_le hy0 with hy0_eq | hy0_pos
    · simp [(χSym_eq_zero_eventually_of_coord_zero (Or.inl hy0_eq.symm)).fderiv_eq]
    · rcases eq_or_lt_of_le hy1 with hy1_eq | hy1_pos
      · simp [(χSym_eq_zero_eventually_of_coord_zero (Or.inr hy1_eq.symm)).fderiv_eq]
      · rw [fderiv_χSym_eq_fderiv_χ₀_of_pos_coords hy0_pos hy1_pos]
        exact fderiv_χ₀_single_abs_lt_one y j
  by_cases h0 : 0 ≤ x 0 <;> by_cases h1 : 0 ≤ x 1
  · exact hpos_case i x h0 h1
  · push Not at h1; fin_cases i
    · change |fderiv ℝ χSym x (EuclideanSpace.single 0 1)| < 1
      rw [hrefl1_fd 0 x, hL1_0]; exact hpos_case 0 (refl1CLM x) (by simpa) (by simp; linarith)
    · change |fderiv ℝ χSym x (EuclideanSpace.single 1 1)| < 1
      rw [hrefl1_fd 1 x, hL1_1, map_neg, abs_neg]
      exact hpos_case 1 (refl1CLM x) (by simpa) (by simp; linarith)
  · push Not at h0; fin_cases i
    · change |fderiv ℝ χSym x (EuclideanSpace.single 0 1)| < 1
      rw [hrefl0_fd 0 x, hL0_0, map_neg, abs_neg]
      exact hpos_case 0 (refl0CLM x) (by simp; linarith) (by simpa)
    · change |fderiv ℝ χSym x (EuclideanSpace.single 1 1)| < 1
      rw [hrefl0_fd 1 x, hL0_1]; exact hpos_case 1 (refl0CLM x) (by simp; linarith) (by simpa)
  · push Not at h0 h1; fin_cases i
    · change |fderiv ℝ χSym x (EuclideanSpace.single 0 1)| < 1
      rw [hrefl0_fd 0 x, hL0_0, map_neg, abs_neg, hrefl1_fd 0 (refl0CLM x), hL1_0]
      exact hpos_case 0 (refl1CLM (refl0CLM x)) (by simp; linarith) (by simp; linarith)
    · change |fderiv ℝ χSym x (EuclideanSpace.single 1 1)| < 1
      rw [hrefl0_fd 1 x, hL0_1, hrefl1_fd 1 (refl0CLM x), hL1_1, map_neg, abs_neg]
      exact hpos_case 1 (refl1CLM (refl0CLM x)) (by simp; linarith) (by simp; linarith)

/-! ### Steiner Symmetry and Hypothesis (H1) for `uCounter` -/

theorem fderiv_uCounter_eq (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ uCounter x =
      (-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x - fderiv ℝ χSym x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -‖y‖ ^ 2)
      ((-2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x := by
    refine ((hasFDerivAt_id x).norm_sq).neg.congr_fderiv ?_
    ext w; simp [InnerProductSpace.toDual_apply_apply]
  exact (hnorm.sub (contDiff_χSym.differentiable (by simp) x).hasFDerivAt).fderiv

private lemma fderiv_uCounter_single_neg {x : EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    (hx : 0 < x i) : fderiv ℝ uCounter x (EuclideanSpace.single i 1) < 0 := by
  rw [fderiv_uCounter_eq x]
  simp only [sub_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial]
  have hchi_bd := fderiv_χSym_single_abs_lt_one x i
  rcases le_or_gt (1 / 2) (x i) with hhalf | hsmall
  · linarith [(abs_lt.mp hchi_bd).1]
  · have hzero : χSym =ᶠ[𝓝 x] Function.const _ (0 : ℝ) := by
      have hnot_ball : ∀ y : EuclideanSpace ℝ (Fin 2), y 0 < 4 / 5 ∨ y 1 < 4 / 5 → χ₀ y = 0 :=
        fun y hy ↦ χ₀_eq_zero_of_le_norm <| by
          by_contra hlt; push Not at hlt
          have hpos := pos_coords_of_mem_ball_z₀ hlt
          rcases hy with hy0 | hy1 <;> linarith
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | |y i| < 4 / 5} :=
        isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)) continuous_const
      filter_upwards [hopen.mem_nhds (by rw [mem_ofPred_eq, abs_of_pos hx]; linarith)] with y hy
      have hy_abs : |y i| < 4 / 5 := hy
      have hcond : ∀ p : EuclideanSpace ℝ (Fin 2), (p 0 = y 0 ∨ p 0 = -(y 0)) →
          (p 1 = y 1 ∨ p 1 = -(y 1)) → χ₀ p = 0 := fun p hp0 hp1 ↦ hnot_ball p <| by
        fin_cases i
        · left; have hy0 : |y 0| < 4 / 5 := hy_abs; have := abs_lt.mp hy0
          rcases hp0 with h | h <;> linarith
        · right; have hy1 : |y 1| < 4 / 5 := hy_abs; have := abs_lt.mp hy1
          rcases hp1 with h | h <;> linarith
      simp [χSym, hcond y (Or.inl rfl) (Or.inl rfl),
        hcond (refl0CLM y) (Or.inr (by simp)) (Or.inl (by simp)),
        hcond (refl1CLM y) (Or.inl (by simp)) (Or.inr (by simp)),
        hcond (refl0CLM (refl1CLM y)) (Or.inr (by simp)) (Or.inr (by simp))]
    rw [hzero.fderiv_eq, fderiv_const]
    change -2 * (1 * x i) - (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (EuclideanSpace.single i 1) < 0
    simp only [zero_apply, sub_zero]; linarith

private lemma fderiv_uCounter_single_pos {x : EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    (hx : x i < 0) : 0 < fderiv ℝ uCounter x (EuclideanSpace.single i 1) := by
  have hdiff : Differentiable ℝ uCounter := contDiff_uCounter.differentiable (by simp)
  fin_cases i
  · change x 0 < 0 at hx
    have hcomp : (uCounter ∘ ⇑refl0CLM) = uCounter := funext uCounter_refl0
    have hch := (hdiff (refl0CLM x)).hasFDerivAt.comp x refl0CLM.hasFDerivAt; rw [hcomp] at hch
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single 0 1)) hch.fderiv
    have hL0e : refl0CLM (EuclideanSpace.single 0 1) = -(EuclideanSpace.single 0 1) := by
      ext j; fin_cases j <;> simp
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hL0e, map_neg] at hval
    have hneg := fderiv_uCounter_single_neg (x := refl0CLM x) (i := 0) (by simp; linarith)
    change 0 < fderiv ℝ uCounter x (EuclideanSpace.single 0 1); linarith
  · change x 1 < 0 at hx
    have hcomp : (uCounter ∘ ⇑refl1CLM) = uCounter := funext uCounter_refl1
    have hch := (hdiff (refl1CLM x)).hasFDerivAt.comp x refl1CLM.hasFDerivAt; rw [hcomp] at hch
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single 1 1)) hch.fderiv
    have hL1e : refl1CLM (EuclideanSpace.single 1 1) = -(EuclideanSpace.single 1 1) := by
      ext j; fin_cases j <;> simp
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hL1e, map_neg] at hval
    have hneg := fderiv_uCounter_single_neg (x := refl1CLM x) (i := 1) (by simp; linarith)
    change 0 < fderiv ℝ uCounter x (EuclideanSpace.single 1 1); linarith

private lemma fderiv_uCounter_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ uCounter x v =
      v 0 * fderiv ℝ uCounter x (EuclideanSpace.single 0 1) +
        v 1 * fderiv ℝ uCounter x (EuclideanSpace.single 1 1) := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem isSteinerSymmetricAtOrigin_uCounter :
    IsSteinerSymmetricAtOrigin (4 : ℝ) uCounter := by
  have hdiff : Differentiable ℝ uCounter := contDiff_uCounter.differentiable (by simp)
  have h6 : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), x ∈ fundamentalCube 2 4 →
      0 < x i → fderiv ℝ uCounter x (EuclideanSpace.single i 1) < 0 := fun i x _ hxi ↦
    fderiv_uCounter_single_neg hxi
  have h4 : ∀ (e : EuclideanSpace ℝ (Fin 2)), ‖e‖ = 1 → ∀ (s t : ℝ),
      0 ≤ s → s < t → t • e ∈ fundamentalCube 2 4 → uCounter (t • e) < uCounter (s • e) := by
    intro e he s t hs hst _
    let γ : ℝ → ℝ := fun r ↦ uCounter (r • e)
    have hderiv : ∀ r : ℝ, HasDerivAt γ (fderiv ℝ uCounter (r • e) e) r := fun r ↦ by
      change HasDerivAt (uCounter ∘ fun r ↦ r • e) (fderiv ℝ uCounter (r • e) e) r
      exact (hdiff (r • e)).hasFDerivAt.comp_hasDerivAt r
        (by simpa using (hasDerivAt_id r).smul_const e)
    have hneg : ∀ r : ℝ, 0 < r → fderiv ℝ uCounter (r • e) e < 0 := fun r hr ↦ by
      rw [fderiv_uCounter_apply]
      have hterm : ∀ i : Fin 2, e i * fderiv ℝ uCounter (r • e) (EuclideanSpace.single i 1) ≤ 0 :=
        fun i ↦ by
          rcases lt_trichotomy (e i) 0 with hneg_e | h0_e | hpos_e
          · exact mul_nonpos_of_nonpos_of_nonneg hneg_e.le
              (fderiv_uCounter_single_pos (by simp [mul_neg_of_pos_of_neg hr hneg_e])).le
          · simp [h0_e]
          · exact mul_nonpos_of_nonneg_of_nonpos hpos_e.le
              (fderiv_uCounter_single_neg (by simp [mul_pos hr hpos_e])).le
      have hne0 : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he; norm_num at he
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 2, e i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne0 (PiLp.ext hall)
      have hlt_i : e i₀ * fderiv ℝ uCounter (r • e) (EuclideanSpace.single i₀ 1) < 0 := by
        rcases lt_or_gt_of_ne hi₀ with hneg_e | hpos_e
        · exact mul_neg_of_neg_of_pos hneg_e
            (fderiv_uCounter_single_pos (by simp [mul_neg_of_pos_of_neg hr hneg_e]))
        · exact mul_neg_of_pos_of_neg hpos_e
            (fderiv_uCounter_single_neg (by simp [mul_pos hr hpos_e]))
      fin_cases i₀
      · change e 0 * fderiv ℝ uCounter (r • e) (EuclideanSpace.single 0 1) < 0 at hlt_i
        linarith [hterm 1]
      · change e 1 * fderiv ℝ uCounter (r • e) (EuclideanSpace.single 1 1) < 0 at hlt_i
        linarith [hterm 0]
    have hanti : StrictAntiOn γ (Icc s t) :=
      strictAntiOn_of_deriv_neg (convex_Icc s t)
        (fun r _ ↦ (hderiv r).continuousAt.continuousWithinAt) fun r hr ↦ by
          rw [interior_Icc] at hr; rw [(hderiv r).deriv]; exact hneg r (by linarith [hr.1])
    exact hanti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
  refine ⟨contDiff_uCounter.contDiffOn, ?_, ?_, h4, ?_, h6, ?_⟩
  · intro i x _; fin_cases i
    · have hu : WithLp.toLp 2 (Function.update (WithLp.ofLp x) 0 (-(WithLp.ofLp x 0))) =
          refl0CLM x := by ext j; fin_cases j <;> simp
      change uCounter (WithLp.toLp 2 (Function.update (WithLp.ofLp x) 0 (-(WithLp.ofLp x 0)))) =
        uCounter x
      rw [hu]; exact uCounter_refl0 x
    · have hu : WithLp.toLp 2 (Function.update (WithLp.ofLp x) 1 (-(WithLp.ofLp x 1))) =
          refl1CLM x := by ext j; fin_cases j <;> simp
      change uCounter (WithLp.toLp 2 (Function.update (WithLp.ofLp x) 1 (-(WithLp.ofLp x 1)))) =
        uCounter x
      rw [hu]; exact uCounter_refl1 x
  · intro x hx hx0
    have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let e : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos), inv_mul_cancel₀ hnpos.ne']
    have hxe : ‖x‖ • e = x := by simp [e, smul_smul, mul_inv_cancel₀ hnpos.ne']
    simpa [hxe] using h4 e he 0 ‖x‖ le_rfl hnpos (hxe.symm ▸ hx)
  · intro e _ hepos x hx hxpos; rw [fderiv_uCounter_apply]
    linarith [mul_neg_of_pos_of_neg (hepos 0) (h6 0 x hx (hxpos 0)),
      mul_neg_of_pos_of_neg (hepos 1) (h6 1 x hx (hxpos 1))]
  · intro x hx; constructor
    · intro hfd; left; by_contra hx0
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx0 (PiLp.ext hall)
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · have := fderiv_uCounter_single_pos hneg; rw [hfd, zero_apply] at this; linarith
      · have := h6 i x hx hpos; rw [hfd, zero_apply] at this; linarith
    · rintro (rfl | hmin)
      · rw [fderiv_uCounter_eq 0, (χSym_eq_zero_eventually_of_coord_zero (Or.inl rfl)).fderiv_eq]
        ext w; simp
      · exfalso; by_cases hx0 : x = 0
        · have hy : WithLp.toLp 2 ![1, 0] ∈ fundamentalCube 2 4 := by
            intro j; fin_cases j <;> norm_num
          have hn1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
            rw [EuclideanSpace.norm_eq]; norm_num [Fin.sum_univ_two]
          have hlt := h4 (WithLp.toLp 2 ![1, 0]) hn1 0 1 le_rfl zero_lt_one (by simpa using hy)
          have hle := hmin _ hy; rw [hx0] at hle; simp at hlt; linarith
        · obtain ⟨i, hi⟩ : ∃ i : Fin 2, x i ≠ 0 := by
            by_contra hall; push Not at hall; exact hx0 (PiLp.ext hall)
          let x' := if 0 < x i then x else if i = 0 then refl0CLM x else refl1CLM x
          have hx'_cube : x' ∈ fundamentalCube 2 4 := by
            dsimp only [x']; split_ifs with h0 h1
            · exact hx
            · intro j; fin_cases j <;> simpa using hx _
            · intro j; fin_cases j <;> simpa using hx _
          have hx'_u : uCounter x' = uCounter x := by
            dsimp only [x']; split_ifs with h0 h1
            · rfl
            · exact uCounter_refl0 x
            · exact uCounter_refl1 x
          have hx'i : 0 < x' i := by
            dsimp only [x']; split_ifs with h0 h1
            · exact h0
            · subst h1; rw [refl0CLM_0]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h0) hi)
            · have hi1 : i = 1 := by fin_cases i <;> tauto
              subst hi1; rw [refl1CLM_1]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h0) hi)
          have hxi_lt : x' i < 2 := by have := (abs_lt.mp (hx'_cube i)).2; linarith
          have hδ : 0 < (2 - x' i) / 2 := by linarith
          let y : EuclideanSpace ℝ (Fin 2) := x' + ((2 - x' i) / 2) • EuclideanSpace.single i 1
          have hy_cube : y ∈ fundamentalCube 2 4 := fun j ↦ by
            by_cases hij : j = i
            · subst hij; have hyi : y j = (x' j + 2) / 2 := by simp [y]; ring
              rw [hyi, abs_lt]; constructor <;> linarith
            · have hyj : y j = x' j := by simp [y, hij]
              rw [hyj]; exact hx'_cube j
          let γ : ℝ → ℝ := fun r ↦ uCounter (x' + r • EuclideanSpace.single i 1)
          have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (fderiv ℝ uCounter
              (x' + r • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) r := fun r ↦ by
            change HasDerivAt (uCounter ∘ fun r ↦ x' + r • EuclideanSpace.single i 1) _ r
            exact (hdiff _).hasFDerivAt.comp_hasDerivAt r <| by
              simpa using ((hasDerivAt_id r).smul_const (EuclideanSpace.single i 1)).const_add x'
          have hanti : StrictAntiOn γ (Icc 0 ((2 - x' i) / 2)) :=
            strictAntiOn_of_deriv_neg (convex_Icc 0 ((2 - x' i) / 2))
              (fun r _ ↦ (hγ_deriv r).continuousAt.continuousWithinAt) fun r hr ↦ by
                rw [interior_Icc] at hr; rw [(hγ_deriv r).deriv]
                exact fderiv_uCounter_single_neg (by simp; linarith [hr.1])
          have hlt := hanti ⟨le_rfl, hδ.le⟩ ⟨hδ.le, le_rfl⟩ hδ
          simp only [γ, zero_smul, add_zero] at hlt
          have hle := hmin y hy_cube; linarith

private lemma χSym_eq_zero_of_norm_sq_ge {x : EuclideanSpace ℝ (Fin 2)} (hx : 5 / 2 ≤ ‖x‖ ^ 2) :
    χSym x = 0 := by
  have hz₀_norm : ‖z₀‖ ^ 2 = 409 / 200 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [z₀_0, z₀_1]; norm_num
  have hnot : ∀ y : EuclideanSpace ℝ (Fin 2), 5 / 2 ≤ ‖y‖ ^ 2 → χ₀ y = 0 := fun y hy ↦
    χ₀_eq_zero_of_le_norm <| by
      by_contra hlt; push Not at hlt
      have hny : ‖y‖ < 3 / 2 + Rcut := by
        have := norm_le_norm_add_norm_sub' y z₀
        have hnz : ‖z₀‖ < 3 / 2 := by nlinarith [norm_nonneg z₀]
        linarith
      have hysq := pow_lt_pow_left₀ hny (norm_nonneg y) two_ne_zero
      norm_num [Rcut] at hysq; linarith
  simp only [χSym, hnot x hx, hnot (refl0CLM x) (by simpa [norm_sq_refl0] using hx),
    hnot (refl1CLM x) (by simpa [norm_sq_refl1] using hx),
    hnot (refl0CLM (refl1CLM x)) (by simpa [norm_sq_refl0, norm_sq_refl1] using hx)]
  ring

theorem superlevelSet_uCounter_eq_ball :
    superlevelSet (4 : ℝ) uCounter (-3) = Metric.ball 0 (Real.sqrt 3) := by
  ext x
  simp only [mem_superlevelSet_iff, mem_fundamentalCube_iff, mem_ball, dist_zero_right]
  constructor
  · rintro ⟨_, hlt⟩; by_contra hge; push Not at hge
    have hsq : 3 ≤ ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg 3) hge 2; rwa [Real.sq_sqrt (by norm_num)] at this
    have hχ : χSym x = 0 := χSym_eq_zero_of_norm_sq_ge (by linarith)
    simp only [uCounter, hχ, sub_zero] at hlt; linarith
  · intro hlt
    have hsq : ‖x‖ ^ 2 < 3 := by
      have := pow_lt_pow_left₀ hlt (norm_nonneg x) two_ne_zero
      rwa [Real.sq_sqrt (by norm_num)] at this
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hsqrt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    · by_cases h52 : 5 / 2 ≤ ‖x‖ ^ 2
      · have hχ := χSym_eq_zero_of_norm_sq_ge h52; simp only [uCounter, hχ, sub_zero]; linarith
      · push Not at h52; simp only [uCounter]; linarith [χSym_le x]

theorem hypothesisH1_uCounter : HypothesisH1 (4 : ℝ) uCounter (-3) := by
  have hu0 : uCounter 0 = 0 := by
    have h0 := χ₀_eq_zero_of_nonpos_coord (x := (0 : EuclideanSpace ℝ (Fin 2))) (Or.inl le_rfl)
    simp [uCounter, χSym, h0]
  have hclos : closure (superlevelSet (4 : ℝ) uCounter (-3)) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 3) := by
    rw [superlevelSet_uCounter_eq_ball, closure_ball 0 (Real.sqrt_ne_zero'.mpr (by norm_num))]
  refine ⟨by rw [hu0]; norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![7 / 4, 0], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    have hnorm : ‖(WithLp.toLp 2 ![7 / 4, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 49 / 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    have hχ : χSym (WithLp.toLp 2 ![7 / 4, 0]) = 0 := χSym_eq_zero_of_norm_sq_ge (by linarith)
    simp only [uCounter, hnorm, hχ, sub_zero]; norm_num
  · rw [superlevelSet_uCounter_eq_ball]; exact convex_ball 0 (Real.sqrt 3)
  · rw [hclos]; intro x hx i; rw [mem_closedBall, dist_zero_right] at hx
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hsqrt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · intro z hz; rw [frontier_eq_closure_inter_closure, hclos, superlevelSet_uCounter_eq_ball] at hz
    refine ⟨0, Real.sqrt 3, Real.sqrt_pos.mpr (by norm_num),
      by rw [superlevelSet_uCounter_eq_ball], ?_⟩
    rw [mem_sphere_zero_iff_norm]
    have hle : ‖z‖ ≤ Real.sqrt 3 := by simpa [mem_closedBall, dist_zero_right] using hz.1
    have hge : Real.sqrt 3 ≤ ‖z‖ := by
      by_contra hlt; push Not at hlt
      have hnot : z ∉ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 3))ᶜ := by
        intro hc
        obtain ⟨w, hw_c, hwc⟩ := Metric.mem_closure_iff.mp hc (Real.sqrt 3 - ‖z‖) (by linarith)
        rw [mem_compl_iff, mem_ball, dist_zero_right] at hw_c
        have hsub := norm_sub_norm_le w z; rw [← dist_eq_norm, dist_comm] at hsub; linarith
      exact hnot hz.2
    linarith


/-! ### Unfolding Lemmas for Cross-Module API -/

theorem Rv_def : Rv = 1 / 1000 := by rfl
theorem Rs_def : Rs = 3 / 1000 := by rfl
theorem Rcut_def : Rcut = 1 / 50 := by rfl
theorem aP_def : aP = 1 / 4000 := by rfl
theorem αP_def : αP = 3 / 10 := by rfl
theorem βP_def : βP = 249 / 2 := by rfl
theorem gap0_def : gap0 = 181 / 4000 := by rfl
theorem sCoord_def (x : EuclideanSpace ℝ (Fin 2)) : sCoord x = sLin (x - z₀) := by rfl
theorem vCoord_def (x : EuclideanSpace ℝ (Fin 2)) : vCoord x = vLin (x - z₀) := by rfl
theorem polyV_def (v : ℝ) : polyV v = aP + αP * v + βP * v ^ 2 := by rfl
theorem gaussS_def (s : ℝ) : gaussS s = Real.exp (-(s ^ 2 / (2 * Rs ^ 2))) := by rfl
theorem gaussV_def (v : ℝ) : gaussV v = Real.exp (-(v ^ 2 / (2 * Rv ^ 2))) := by rfl
theorem bumpV_def (v : ℝ) : bumpV v = polyV v * gaussV v := by rfl
theorem bumpVDeriv_def (v : ℝ) :
    bumpVDeriv v =
      (αP + (2 * βP - aP / Rv ^ 2) * v - (αP / Rv ^ 2) * v ^ 2 - (βP / Rv ^ 2) * v ^ 3) *
        gaussV v := by rfl
theorem cutoffArg_def (x : EuclideanSpace ℝ (Fin 2)) :
    cutoffArg x = 2 - 2 * ‖x - z₀‖ ^ 2 / Rcut ^ 2 := by rfl
theorem χ₀_def (x : EuclideanSpace ℝ (Fin 2)) :
    χ₀ x = Real.smoothTransition (cutoffArg x) * gaussS (sCoord x) * bumpV (vCoord x) := by rfl
theorem χSym_def (x : EuclideanSpace ℝ (Fin 2)) :
    χSym x = χ₀ x + χ₀ (refl0CLM x) + χ₀ (refl1CLM x) + χ₀ (refl0CLM (refl1CLM x)) := by rfl
theorem uCounter_def (x : EuclideanSpace ℝ (Fin 2)) :
    uCounter x = -‖x‖ ^ 2 - χSym x := by rfl

end Papers.arxiv_2104_03689.EndpointCounterexample
