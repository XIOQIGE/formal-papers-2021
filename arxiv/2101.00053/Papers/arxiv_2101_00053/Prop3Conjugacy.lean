module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rezki Chemlal, "A note on combining chaotic
   dynamical systems using the fuzzy logic XOR operator", arXiv:2101.00053,
   https://arxiv.org/abs/2101.00053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.DevaneyChaos
public import Papers.arxiv_2101_00053.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2101_00053.Prop3LiteralRefutation

/-!
# Odd-Symmetric $C^2$ Conjugacy and Strengthened 2-Branch Chaotic Witness

This module constructs the odd-symmetric degree-$5$ diffeomorphism $\psi$ on $\mathbb{R}$ and its
$C^2$ inverse $\varphi = \psi^{-1}$, together with the smoothly conjugated tent map $f_2$ and its
mirror partner $g_2 = 1 - f_2$, used in the strengthened refutation of Proposition 9 of
Chemlal (Section 3.3) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Odd-symmetric conjugacy**: `prop3Psi`, `prop3PsiEquiv`, `prop3Phi`, `prop3PsiIccEquiv`,
  `contDiff_prop3Psi`, `contDiff_prop3Phi`, `hasDerivAt_prop3Psi`, `hasDerivAt_prop3Phi`,
  `prop3Phi_mem_Ioo`, `prop3Psi_mem_Ioo`.
- **Strengthened 2-branch chaotic pair**: `prop3MapF`, `prop3MapG`, `halfSplitPartition`,
  `halfSplitPartition_finite`, `halfSplitPartition_ncard`,
  `isPiecewiseC2FullBranchWith_prop3MapF`, `isPiecewiseC2FullBranchWith_prop3MapG`,
  `hasFullBranchCount_prop3MapF`, `hasFullBranchCount_prop3MapG`,
  `isMetricDevaneyChaoticOn_prop3MapF`, `isMetricDevaneyChaoticOn_prop3MapG`,
  `hasBoundedIterateDistortion_of_weightedSlope`, `hasBoundedIterateDistortion_prop3MapF`,
  `hasBoundedIterateDistortion_prop3MapG`.
-/

public section

namespace Papers.arxiv_2101_00053

open Set

/-! ### 1. Odd-symmetric degree-5 conjugacy $\psi$ and its smooth inverse $\varphi$ -/

section OddConjugacy

/-- Degree-5 odd-symmetric conjugacy polynomial
$\psi(x) = 30x^5 - 75x^4 + 64x^3 - 21x^2 + 3x$. -/
def prop3Psi (x : ℝ) : ℝ :=
  30 * x ^ 5 - 75 * x ^ 4 + 64 * x ^ 3 - 21 * x ^ 2 + 3 * x

/-- Definitional unfolding of `prop3Psi`. -/
theorem prop3Psi_def :
    prop3Psi = fun x : ℝ ↦ 30 * x ^ 5 - 75 * x ^ 4 + 64 * x ^ 3 - 21 * x ^ 2 + 3 * x := by rfl

/-- Pointwise evaluation formula for `prop3Psi`. -/
@[simp, grind =]
theorem prop3Psi_apply (x : ℝ) :
    prop3Psi x = 30 * x ^ 5 - 75 * x ^ 4 + 64 * x ^ 3 - 21 * x ^ 2 + 3 * x := by rfl

/-- Value of `prop3Psi` at $0$. -/
theorem prop3Psi_zero : prop3Psi 0 = 0 := by norm_num

/-- Value of `prop3Psi` at $1 / 2$. -/
theorem prop3Psi_half : prop3Psi (1 / 2) = 1 / 2 := by norm_num

/-- Value of `prop3Psi` at $1$. -/
theorem prop3Psi_one : prop3Psi 1 = 1 := by norm_num

/-- Odd symmetry of `prop3Psi` around $(1 / 2, 1 / 2)$: $\psi(1 - x) = 1 - \psi(x)$. -/
theorem prop3Psi_one_sub (x : ℝ) : prop3Psi (1 - x) = 1 - prop3Psi x := by
  rw [prop3Psi_apply, prop3Psi_apply]; ring

/-- `prop3Psi` is smooth of arbitrary order `n` on $\mathbb{R}$. -/
theorem contDiff_prop3Psi (n : WithTop ℕ∞) : ContDiff ℝ n prop3Psi := by
  rw [prop3Psi_def]
  exact ((((contDiff_const.mul (contDiff_id.pow 5)).sub
    (contDiff_const.mul (contDiff_id.pow 4))).add
    (contDiff_const.mul (contDiff_id.pow 3))).sub
    (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id)

/-- `HasDerivAt` formula for `prop3Psi`. -/
theorem hasDerivAt_prop3Psi (x : ℝ) :
    HasDerivAt prop3Psi (150 * x ^ 4 - 300 * x ^ 3 + 192 * x ^ 2 - 42 * x + 3) x := by
  rw [prop3Psi_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
  convert (((((hasDerivAt_pow 5 x).const_mul 30).sub ((hasDerivAt_pow 4 x).const_mul 75)).add
    ((hasDerivAt_pow 3 x).const_mul 64)).sub ((hasDerivAt_pow 2 x).const_mul 21)).add h1 using 1
  norm_num; ring

/-- Derivative formula for `prop3Psi`. -/
theorem deriv_prop3Psi (x : ℝ) :
    deriv prop3Psi x = 150 * x ^ 4 - 300 * x ^ 3 + 192 * x ^ 2 - 42 * x + 3 :=
  (hasDerivAt_prop3Psi x).deriv

private lemma deriv_prop3Psi_one_sub (x : ℝ) : deriv prop3Psi (1 - x) = deriv prop3Psi x := by
  rw [deriv_prop3Psi, deriv_prop3Psi]; ring

/-- Global lower bound $\psi'(x) \ge 3 / 50$ for all $x \in \mathbb{R}$. -/
theorem three_fiftieths_le_deriv_prop3Psi (x : ℝ) : 3 / 50 ≤ deriv prop3Psi x := by
  rw [deriv_prop3Psi]
  have hsq : 150 * x ^ 4 - 300 * x ^ 3 + 192 * x ^ 2 - 42 * x + 3 =
      3 / 50 * (1 + (50 * x ^ 2 - 50 * x + 7) ^ 2) := by ring
  rw [hsq]; nlinarith [sq_nonneg (50 * x ^ 2 - 50 * x + 7)]

/-- Upper bound $\psi'(x) \le 3$ on $[0, 1]$. -/
theorem deriv_prop3Psi_le_three {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : deriv prop3Psi x ≤ 3 := by
  rw [deriv_prop3Psi]
  have hfac : 3 - (150 * x ^ 4 - 300 * x ^ 3 + 192 * x ^ 2 - 42 * x + 3) =
      3 * x * (1 - x) * (50 * (x - 1 / 2) ^ 2 + 3 / 2) := by ring
  have hpos : 0 ≤ 3 * x * (1 - x) * (50 * (x - 1 / 2) ^ 2 + 3 / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx.1) (sub_nonneg.mpr hx.2)) (by positivity)
  linarith

/-- `prop3Psi` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_prop3Psi : StrictMono prop3Psi :=
  strictMono_of_hasDerivAt_pos hasDerivAt_prop3Psi fun x ↦ by
    rw [← (hasDerivAt_prop3Psi x).deriv]; linarith [three_fiftieths_le_deriv_prop3Psi x]

private lemma surjective_prop3Psi : Function.Surjective prop3Psi := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → ∃ x : ℝ, prop3Psi x = y := fun y hy ↦ by
    let b : ℝ := 50 / 3 * y + 1
    have hb0 : 0 < b := by positivity
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope prop3Psi
      (fun z ↦ 150 * z ^ 4 - 300 * z ^ 3 + 192 * z ^ 2 - 42 * z + 3) hb0
      (contDiff_prop3Psi 2).continuous.continuousOn fun z _ ↦ hasDerivAt_prop3Psi z
    have hlow : 3 / 50 ≤ (prop3Psi b - prop3Psi 0) / (b - 0) := by
      rw [← hc, ← deriv_prop3Psi]; exact three_fiftieths_le_deriv_prop3Psi c
    rw [prop3Psi_zero, sub_zero, sub_zero, le_div_iff₀ hb0] at hlow
    dsimp [b] at hlow
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hb0.le (contDiff_prop3Psi 0).continuous.continuousOn
      (show y ∈ Icc (prop3Psi 0) (prop3Psi b) from ⟨by rw [prop3Psi_zero]; exact hy, by linarith⟩)
    exact ⟨x, hx⟩
  intro y; rcases le_or_gt 0 y with hy | hy
  · exact hnonneg y hy
  · obtain ⟨x, hx⟩ := hnonneg (1 - y) (by linarith)
    exact ⟨1 - x, by rw [prop3Psi_one_sub, hx]; ring⟩

/-- Global homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$ induced by `prop3Psi`. -/
noncomputable def prop3PsiEquiv : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfRightInverse prop3Psi strictMono_prop3Psi
    (Function.surjInv surjective_prop3Psi)
    (Function.rightInverse_surjInv surjective_prop3Psi)).toHomeomorph

/-- Definitional unfolding of `prop3PsiEquiv`. -/
theorem prop3PsiEquiv_def : (prop3PsiEquiv : ℝ → ℝ) = prop3Psi := by ext x; rfl

/-- Pointwise evaluation formula for `prop3PsiEquiv`. -/
@[simp, grind =]
theorem prop3PsiEquiv_apply (x : ℝ) : prop3PsiEquiv x = prop3Psi x := by rfl

/-- Smooth global inverse $\varphi = \psi^{-1} : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def prop3Phi (y : ℝ) : ℝ := prop3PsiEquiv.symm y

/-- Definitional unfolding of `prop3Phi`. -/
theorem prop3Phi_def : prop3Phi = fun y : ℝ ↦ prop3PsiEquiv.symm y := by rfl

/-- Pointwise evaluation formula for `prop3Phi`. -/
@[simp, grind =]
theorem prop3Phi_apply (y : ℝ) : prop3Phi y = prop3PsiEquiv.symm y := by rfl

/-- Left inverse identity `prop3Phi (prop3Psi x) = x`. -/
theorem prop3Phi_prop3Psi (x : ℝ) : prop3Phi (prop3Psi x) = x := prop3PsiEquiv.symm_apply_apply x

/-- Right inverse identity `prop3Psi (prop3Phi y) = y`. -/
theorem prop3Psi_prop3Phi (y : ℝ) : prop3Psi (prop3Phi y) = y := prop3PsiEquiv.apply_symm_apply y

/-- `prop3Phi` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_prop3Phi : StrictMono prop3Phi := fun _ _ hy ↦ by
  by_contra! hle
  exact not_lt_of_ge (strictMono_prop3Psi.monotone hle) (by simpa only [prop3Psi_prop3Phi] using hy)

/-- `prop3Phi` is continuous on $\mathbb{R}$. -/
theorem continuous_prop3Phi : Continuous prop3Phi := prop3PsiEquiv.symm.continuous

/-- Value of `prop3Phi` at $0$. -/
theorem prop3Phi_zero : prop3Phi 0 = 0 := by
  conv_lhs => rw [← prop3Psi_zero]; exact prop3Phi_prop3Psi 0

/-- Value of `prop3Phi` at $1 / 2$. -/
theorem prop3Phi_half : prop3Phi (1 / 2) = 1 / 2 := by
  conv_lhs => rw [← prop3Psi_half]; exact prop3Phi_prop3Psi (1 / 2)

/-- Value of `prop3Phi` at $1$. -/
theorem prop3Phi_one : prop3Phi 1 = 1 := by
  conv_lhs => rw [← prop3Psi_one]; exact prop3Phi_prop3Psi 1

/-- Odd symmetry of `prop3Phi`: $\varphi(1 - y) = 1 - \varphi(y)$. -/
theorem prop3Phi_one_sub (y : ℝ) : prop3Phi (1 - y) = 1 - prop3Phi y := by
  apply strictMono_prop3Psi.injective; rw [prop3Psi_prop3Phi, prop3Psi_one_sub, prop3Psi_prop3Phi]

/-- Preimage membership criterion for `prop3Phi` on open intervals. -/
theorem prop3Phi_mem_Ioo {a b y : ℝ} (ha : prop3Psi a < y) (hb : y < prop3Psi b) :
    prop3Phi y ∈ Ioo a b :=
  ⟨by rw [← prop3Phi_prop3Psi a]; exact strictMono_prop3Phi ha,
   by rw [← prop3Phi_prop3Psi b]; exact strictMono_prop3Phi hb⟩

/-- Image membership criterion for `prop3Psi` on open intervals. -/
theorem prop3Psi_mem_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) :
    prop3Psi x ∈ Ioo (prop3Psi a) (prop3Psi b) :=
  ⟨strictMono_prop3Psi hx.1, strictMono_prop3Psi hx.2⟩

private lemma mapsTo_prop3Psi_unitIcc : MapsTo prop3Psi (Icc 0 1) (Icc 0 1) := fun _ ⟨h0, h1⟩ ↦
  ⟨prop3Psi_zero ▸ strictMono_prop3Psi.monotone h0,
   prop3Psi_one ▸ strictMono_prop3Psi.monotone h1⟩

private lemma mapsTo_prop3Phi_unitIcc : MapsTo prop3Phi (Icc 0 1) (Icc 0 1) := fun _ ⟨h0, h1⟩ ↦
  ⟨prop3Phi_zero ▸ strictMono_prop3Phi.monotone h0,
   prop3Phi_one ▸ strictMono_prop3Phi.monotone h1⟩

/-- Restricted homeomorphism $[0, 1] \simeq_t [0, 1]$ induced by `prop3Psi`. -/
noncomputable def prop3PsiIccEquiv : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 where
  toFun x := ⟨prop3Psi x, mapsTo_prop3Psi_unitIcc x.2⟩
  invFun y := ⟨prop3Phi y, mapsTo_prop3Phi_unitIcc y.2⟩
  left_inv x := Subtype.ext (prop3Phi_prop3Psi x)
  right_inv y := Subtype.ext (prop3Psi_prop3Phi y)
  continuous_toFun := ((contDiff_prop3Psi 0).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_prop3Phi.comp continuous_subtype_val).subtype_mk _

/-- Coercion of `prop3PsiIccEquiv x` to $\mathbb{R}$ equals `prop3Psi x`. -/
@[simp, grind =]
theorem coe_prop3PsiIccEquiv_apply (x : Icc (0 : ℝ) 1) :
    (prop3PsiIccEquiv x : ℝ) = prop3Psi x := by rfl

/-- Coercion of `prop3PsiIccEquiv.symm y` to $\mathbb{R}$ equals `prop3Phi y`. -/
@[simp, grind =]
theorem coe_prop3PsiIccEquiv_symm_apply (y : Icc (0 : ℝ) 1) :
    (prop3PsiIccEquiv.symm y : ℝ) = prop3Phi y := by rfl

/-- `prop3Phi` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_prop3Phi : ContDiff ℝ 2 prop3Phi := by
  rw [contDiff_iff_contDiffAt]; intro y
  let x : ℝ := prop3Phi y; have hxy : prop3Psi x = y := prop3Psi_prop3Phi y
  have hcd : ContDiffAt ℝ 2 prop3Psi x := (contDiff_prop3Psi 2).contDiffAt
  have hd_ne : deriv prop3Psi x ≠ 0 := by linarith [three_fiftieths_le_deriv_prop3Psi x]
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv prop3Psi x) hd_ne)
  have hf' : HasFDerivAt prop3Psi (f' : ℝ →L[ℝ] ℝ) x := by
    convert (hasDerivAt_prop3Psi x).hasFDerivAt using 1
    exact ContinuousLinearMap.ext_ring (by simp [f', (hasDerivAt_prop3Psi x).deriv])
  have hleft : ∀ᶠ u in nhds x, hcd.localInverse hf' (by norm_num) (prop3Psi u) = u :=
    (hcd.hasStrictFDerivAt hf' (by norm_num)).eventually_left_inverse
  have hev : prop3Phi =ᶠ[nhds (prop3Psi x)] hcd.localInverse hf' (by norm_num) := by
    rw [hxy]
    filter_upwards [continuous_prop3Phi.continuousAt.eventually hleft] with v hv
    simpa only [prop3Psi_prop3Phi] using hv.symm
  rw [← hxy]; exact (hcd.to_localInverse hf' (by norm_num)).congr_of_eventuallyEq hev

/-- `HasDerivAt` formula for `prop3Phi` at any $y \in \mathbb{R}$. -/
theorem hasDerivAt_prop3Phi (y : ℝ) :
    HasDerivAt prop3Phi (deriv prop3Psi (prop3Phi y))⁻¹ y := by
  have hd_ne : deriv prop3Psi (prop3Phi y) ≠ 0 := by
    linarith [three_fiftieths_le_deriv_prop3Psi (prop3Phi y)]
  have hderiv : HasDerivAt prop3Psi (deriv prop3Psi (prop3Phi y)) (prop3Phi y) := by
    rw [(hasDerivAt_prop3Psi (prop3Phi y)).deriv]; exact hasDerivAt_prop3Psi (prop3Phi y)
  exact hderiv.of_local_left_inverse continuous_prop3Phi.continuousAt hd_ne
    (Filter.Eventually.of_forall prop3Psi_prop3Phi)

end OddConjugacy

/-! ### 2. Strengthened $k = 2$ Devaney-chaotic maps `prop3MapF` and `prop3MapG` -/

section StrengthenedTwoBranch

/-- Smoothly conjugated tent map $f_2 = \varphi \circ T \circ \psi$ on $\mathbb{R}$. -/
noncomputable def prop3MapF (x : ℝ) : ℝ :=
  prop3Phi (Dynamics.tentMap (prop3Psi x))

/-- Definitional unfolding of `prop3MapF`. -/
theorem prop3MapF_def :
    prop3MapF = fun x : ℝ ↦ prop3Phi (Dynamics.tentMap (prop3Psi x)) := by rfl

/-- Pointwise evaluation formula for `prop3MapF`. -/
@[simp, grind =]
theorem prop3MapF_apply (x : ℝ) :
    prop3MapF x = prop3Phi (Dynamics.tentMap (prop3Psi x)) := by rfl

/-- Mirror partner $g_2 = 1 - f_2$ of `prop3MapF`. -/
noncomputable def prop3MapG (x : ℝ) : ℝ :=
  mirrorMap prop3MapF x

/-- Definitional unfolding of `prop3MapG`. -/
theorem prop3MapG_def : prop3MapG = mirrorMap prop3MapF := by rfl

/-- Pointwise evaluation formula for `prop3MapG`. -/
@[simp, grind =]
theorem prop3MapG_apply (x : ℝ) : prop3MapG x = mirrorMap prop3MapF x := by rfl

/-- `prop3MapF` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_prop3MapF_unitIcc : MapsTo prop3MapF (Icc 0 1) (Icc 0 1) := fun x hx ↦ by
  rw [prop3MapF_apply]
  exact mapsTo_prop3Phi_unitIcc (Dynamics.mapsTo_tentMap_Icc (mapsTo_prop3Psi_unitIcc hx))

/-- `prop3MapG` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_prop3MapG_unitIcc : MapsTo prop3MapG (Icc 0 1) (Icc 0 1) :=
  mapsTo_mirrorMap_unitIcc mapsTo_prop3MapF_unitIcc

/-- `prop3MapF` is continuous on $\mathbb{R}$. -/
theorem continuous_prop3MapF : Continuous prop3MapF := by
  rw [prop3MapF_def]
  exact continuous_prop3Phi.comp (Dynamics.continuous_tentMap.comp (contDiff_prop3Psi 0).continuous)

/-- `prop3MapG` is continuous on $\mathbb{R}$. -/
theorem continuous_prop3MapG : Continuous prop3MapG :=
  continuous_mirrorMap continuous_prop3MapF

/-- `prop3MapF` and `prop3MapG` are mirror symmetric on $[0, 1]$. -/
theorem isMirrorSymmetric_prop3MapF_prop3MapG :
    IsMirrorSymmetric prop3MapF prop3MapG (Icc 0 1) := by
  rw [isMirrorSymmetric_iff]; intro x _; rw [prop3MapG_apply, mirrorMap_apply]

/-- Conjugation identity $g_2(x) = \varphi(\mathrm{invertedTentMap}(\psi(x)))$. -/
theorem prop3MapG_eq_prop3Phi_invertedTentMap (x : ℝ) :
    prop3MapG x = prop3Phi (invertedTentMap (prop3Psi x)) := by
  rw [prop3MapG_apply, mirrorMap_apply, prop3MapF_apply, ← prop3Phi_one_sub,
    invertedTentMap_eq_one_sub_tentMap]

/-- Two-piece interval partition $\{[0, 1 / 2), [1 / 2, 1]\}$ of $[0, 1]$. -/
noncomputable def halfSplitPartition : IntervalPartition (Icc (0 : ℝ) 1) where
  pieces := {Ico (0 : ℝ) (1 / 2), Icc (1 / 2) 1}
  countable := (countable_singleton _).insert _
  nonempty _ hw := by
    rcases hw with rfl | rfl <;>
      [exact ⟨0, left_mem_Ico.mpr (by norm_num)⟩; exact ⟨1 / 2, left_mem_Icc.mpr (by norm_num)⟩]
  ordConnected _ hw := by
    rcases hw with rfl | rfl <;> [exact ordConnected_Ico; exact ordConnected_Icc]
  subset _ hw := by
    rcases hw with rfl | rfl
    · exact Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))
    · exact Icc_subset_Icc_left (by norm_num)
  pairwiseDisjoint := (pairwiseDisjoint_singleton _ _).insert fun w hw _ ↦ by
    rw [mem_singleton_iff] at hw; subst hw
    exact disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
  sUnion_eq := by
    rw [sUnion_insert, sUnion_singleton, Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- Definitional unfolding of `halfSplitPartition`. -/
theorem halfSplitPartition_def :
    halfSplitPartition.pieces = {Ico (0 : ℝ) (1 / 2), Icc (1 / 2) 1} := by rfl

/-- Piece membership characterization for `halfSplitPartition`. -/
@[simp, grind =]
theorem halfSplitPartition_pieces :
    halfSplitPartition.pieces = {Ico (0 : ℝ) (1 / 2), Icc (1 / 2) 1} := by rfl

/-- `halfSplitPartition.pieces` is finite. -/
theorem halfSplitPartition_finite : halfSplitPartition.pieces.Finite :=
  (finite_singleton _).insert _

/-- `halfSplitPartition` has exactly $2$ pieces. -/
theorem halfSplitPartition_ncard : halfSplitPartition.pieces.ncard = 2 := by
  rw [halfSplitPartition_pieces]
  exact ncard_pair fun h ↦ by
    have hm : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1 := left_mem_Icc.mpr (by norm_num)
    rw [← h] at hm; exact lt_irrefl _ hm.2

private lemma isDiffeomorphOn_conjAffine {f : ℝ → ℝ} (U : Set ℝ) {a c : ℝ} (hc : c ≠ 0)
    (hf_eq : ∀ x ∈ U, f x = prop3Phi (a + c * prop3Psi x))
    (hf_img : ∀ x ∈ U, a + c * prop3Psi x ∈ Ioo 0 1)
    (hg_img : ∀ y ∈ Ioo 0 1, prop3Phi ((prop3Psi y - a) / c) ∈ U) :
    IsDiffeomorphOn 2 f U (Ioo 0 1) := by
  rw [isDiffeomorphOn_iff]
  refine ⟨fun y ↦ prop3Phi ((prop3Psi y - a) / c), fun x hx ↦ ⟨?_, ?_⟩,
    fun y hy ↦ ⟨hg_img y hy, ?_⟩, ?_, ?_⟩
  · rw [hf_eq x hx]
    exact prop3Phi_mem_Ioo (by rw [prop3Psi_zero]; exact (hf_img x hx).1)
      (by rw [prop3Psi_one]; exact (hf_img x hx).2)
  · dsimp only
    rw [hf_eq x hx, prop3Psi_prop3Phi, add_sub_cancel_left, mul_div_cancel_left₀ _ hc,
      prop3Phi_prop3Psi]
  · rw [hf_eq _ (hg_img y hy), prop3Psi_prop3Phi, mul_div_cancel₀ _ hc, add_sub_cancel,
      prop3Phi_prop3Psi]
  · exact (contDiff_prop3Phi.comp (contDiff_const.add
      (contDiff_const.mul (contDiff_prop3Psi 2)))).contDiffOn.congr hf_eq
  · exact (contDiff_prop3Phi.comp (((contDiff_prop3Psi 2).sub contDiff_const).div_const
      c)).contDiffOn

/-- `prop3MapF` is piecewise $C^2$ full-branch on $[0, 1]$ for `halfSplitPartition`. -/
theorem isPiecewiseC2FullBranchWith_prop3MapF :
    IsPiecewiseC2FullBranchWith prop3MapF (Icc 0 1) halfSplitPartition := by
  rw [isPiecewiseC2FullBranchWith_iff]; intro w hw
  rw [halfSplitPartition_pieces, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl <;> simp_rw [interior_Icc]
  · rw [interior_Ico]
    refine isDiffeomorphOn_conjAffine (Ioo 0 (1 / 2)) (a := 0) (c := 2) (by norm_num)
      (fun x hx ↦ by
        have hp := prop3Psi_mem_Ioo hx; rw [prop3Psi_zero, prop3Psi_half] at hp
        rw [prop3MapF_apply, Dynamics.tentMap_of_le_half hp.2.le, zero_add])
      (fun x hx ↦ by
        have hp := prop3Psi_mem_Ioo hx; rw [prop3Psi_zero, prop3Psi_half] at hp
        exact ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      (fun y hy ↦ by
        have hp := prop3Psi_mem_Ioo hy; rw [prop3Psi_zero, prop3Psi_one] at hp
        exact prop3Phi_mem_Ioo (by rw [prop3Psi_zero]; linarith [hp.1])
          (by rw [prop3Psi_half]; linarith [hp.2]))
  · refine isDiffeomorphOn_conjAffine (Ioo (1 / 2) 1) (a := 2) (c := -2) (by norm_num)
      (fun x hx ↦ by
        have hp := prop3Psi_mem_Ioo hx; rw [prop3Psi_half, prop3Psi_one] at hp
        rw [prop3MapF_apply, Dynamics.tentMap_of_half_le hp.1.le]; ring_nf)
      (fun x hx ↦ by
        have hp := prop3Psi_mem_Ioo hx; rw [prop3Psi_half, prop3Psi_one] at hp
        exact ⟨by linarith [hp.2], by linarith [hp.1]⟩)
      (fun y hy ↦ by
        have hp := prop3Psi_mem_Ioo hy; rw [prop3Psi_zero, prop3Psi_one] at hp
        exact prop3Phi_mem_Ioo (by rw [prop3Psi_half]; linarith [hp.2])
          (by rw [prop3Psi_one]; linarith [hp.1]))

/-- `prop3MapG` is piecewise $C^2$ full-branch on $[0, 1]$ for `halfSplitPartition`. -/
theorem isPiecewiseC2FullBranchWith_prop3MapG :
    IsPiecewiseC2FullBranchWith prop3MapG (Icc 0 1) halfSplitPartition := by
  rw [prop3MapG_def]
  exact isPiecewiseC2FullBranchWith_mirrorMap isPiecewiseC2FullBranchWith_prop3MapF

/-- `prop3MapF` has 2 full branches on $[0, 1]$. -/
theorem hasFullBranchCount_prop3MapF : HasFullBranchCount prop3MapF (Icc 0 1) 2 :=
  hasFullBranchCount_iff.mpr ⟨halfSplitPartition, halfSplitPartition_finite,
    halfSplitPartition_ncard, isPiecewiseC2FullBranchWith_prop3MapF.toIsFullBranchWith⟩

/-- `prop3MapG` has 2 full branches on $[0, 1]$. -/
theorem hasFullBranchCount_prop3MapG : HasFullBranchCount prop3MapG (Icc 0 1) 2 :=
  hasFullBranchCount_iff.mpr ⟨halfSplitPartition, halfSplitPartition_finite,
    halfSplitPartition_ncard, isPiecewiseC2FullBranchWith_prop3MapG.toIsFullBranchWith⟩

/-- `prop3MapF` is metric Devaney chaotic on $[0, 1]$. -/
theorem isMetricDevaneyChaoticOn_prop3MapF :
    Dynamics.IsMetricDevaneyChaoticOn prop3MapF (Icc 0 1) := by
  have he : prop3PsiIccEquiv.IsTopologicalConjugacy
      (mapsTo_prop3MapF_unitIcc.restrict prop3MapF (Icc 0 1) (Icc 0 1))
      (Dynamics.mapsTo_tentMap_Icc.restrict Dynamics.tentMap (Icc 0 1) (Icc 0 1)) := by
    rw [Homeomorph.isTopologicalConjugacy_iff]; intro x; ext
    simp only [Set.MapsTo.val_restrict_apply, coe_prop3PsiIccEquiv_apply]
    rw [prop3MapF_apply, prop3Psi_prop3Phi]
  exact (Dynamics.isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy _ _ he).mpr
    Dynamics.isMetricDevaneyChaoticOn_tentMap_Icc

/-- `prop3MapG` is metric Devaney chaotic on $[0, 1]$. -/
theorem isMetricDevaneyChaoticOn_prop3MapG :
    Dynamics.IsMetricDevaneyChaoticOn prop3MapG (Icc 0 1) := by
  have he : (prop3PsiIccEquiv.trans unitReflectEquiv).IsTopologicalConjugacy
      (mapsTo_prop3MapG_unitIcc.restrict prop3MapG (Icc 0 1) (Icc 0 1))
      (Dynamics.mapsTo_tentMap_Icc.restrict Dynamics.tentMap (Icc 0 1) (Icc 0 1)) := by
    rw [Homeomorph.isTopologicalConjugacy_iff]; intro x; ext
    simp only [Homeomorph.trans_apply, Set.MapsTo.val_restrict_apply,
      coe_unitReflectEquiv_apply, coe_prop3PsiIccEquiv_apply]
    rw [prop3MapG_apply, mirrorMap_apply, prop3MapF_apply, prop3Psi_one_sub, prop3Psi_prop3Phi,
      sub_sub_cancel, Dynamics.tentMap_one_sub]
  exact (Dynamics.isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy _ _ he).mpr
    Dynamics.isMetricDevaneyChaoticOn_tentMap_Icc

private lemma strictMonoOrAnti_comp {f g : ℝ → ℝ} {s t : Set ℝ}
    (hf : StrictMonoOn f s ∨ StrictAntiOn f s) (hg : StrictMonoOn g t ∨ StrictAntiOn g t)
    (hst : MapsTo f s t) : StrictMonoOn (g ∘ f) s ∨ StrictAntiOn (g ∘ f) s := by
  rcases hf with hm | ha <;> rcases hg with hgm | hga
  · exact Or.inl (hgm.comp hm hst)
  · exact Or.inr (hga.comp_strictMonoOn hm hst)
  · exact Or.inr (hgm.comp_strictAntiOn ha hst)
  · exact Or.inl fun _ h1 _ h2 hlt ↦ hga (hst h2) (hst h1) (ha h1 h2 hlt)

private lemma strictMonoOrAnti_iterate_on_interior {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_left : StrictMonoOn f (Icc 0 (1 / 2)) ∨ StrictAntiOn f (Icc 0 (1 / 2)))
    (hf_right : StrictMonoOn f (Icc (1 / 2) 1) ∨ StrictAntiOn f (Icc (1 / 2) 1))
    {n : ℕ} {w : Fin n → Set ℝ} (hw : ∀ i, w i ∈ halfSplitPartition.pieces)
    {x : ℝ} (hx : x ∈ interior (iteratedPartitionPiece f n w)) :
    ∀ i : Fin n, f^[i.val] x ∈ Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1 := by
  have hclaim : ∀ k : ℕ, k ≤ n → ∃ a b : ℝ, a < x ∧ x < b ∧
      Ioo a b ⊆ interior (iteratedPartitionPiece f n w) ∧
      (StrictMonoOn (f^[k]) (Ioo a b) ∨ StrictAntiOn (f^[k]) (Ioo a b)) ∧
      ∀ j : Fin n, j.val < k → f^[j.val] x ∈ Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1 := fun k hk ↦ by
    induction k with
    | zero =>
      obtain ⟨r, _, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      rw [Real.ball_eq_Ioo] at hball
      exact ⟨x - r, x + r, by linarith, by linarith, hball, Or.inl fun _ _ _ _ h ↦ h,
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨a, b, ha, hb, hsub, hmono, hprev⟩ := ih (Nat.le_of_lt hk)
      have hx₁ : (a + x) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have hx₂ : (x + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have hbtw : (f^[k] ((a + x) / 2) < f^[k] x ∧ f^[k] x < f^[k] ((x + b) / 2)) ∨
          (f^[k] ((x + b) / 2) < f^[k] x ∧ f^[k] x < f^[k] ((a + x) / 2)) := by
        rcases hmono with hm | hm
        · exact Or.inl ⟨hm hx₁ ⟨ha, hb⟩ (by linarith), hm ⟨ha, hb⟩ hx₂ (by linarith)⟩
        · exact Or.inr ⟨hm ⟨ha, hb⟩ hx₂ (by linarith), hm hx₁ ⟨ha, hb⟩ (by linarith)⟩
      have hmem : ∀ z ∈ Ioo a b, f^[k] z ∈ w ⟨k, hk⟩ := fun z hz ↦
        (mem_iteratedPartitionPiece_iff.mp (interior_subset (hsub hz))) ⟨k, hk⟩
      have hwk := hw ⟨k, hk⟩
      rw [halfSplitPartition_pieces, mem_insert_iff, mem_singleton_iff] at hwk
      have hfk : f^[k] x ∈ Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1 := by
        have h1 := hmem _ hx₁; have h2 := hmem _ hx₂; have hx0 := hmem x ⟨ha, hb⟩
        rcases hwk with hwk | hwk <;> rw [hwk] at h1 h2 hx0
        · refine Or.inl ⟨?_, hx0.2⟩; rcases hbtw with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [h1.1, h2.1]
        · refine Or.inr ⟨?_, ?_⟩
          · rcases hbtw with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [h1.1, h2.1]
          · rcases hbtw with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [h1.2, h2.2]
      obtain ⟨J, hJo, hJ_sub, hfJ⟩ : ∃ J : Set ℝ, IsOpen J ∧ f^[k] x ∈ J ∧
          (StrictMonoOn f J ∨ StrictAntiOn f J) := by
        rcases hfk with h | h
        · exact ⟨Ioo 0 (1 / 2), isOpen_Ioo, h,
            hf_left.elim (fun m ↦ Or.inl (m.mono Ioo_subset_Icc_self))
              (fun m ↦ Or.inr (m.mono Ioo_subset_Icc_self))⟩
        · exact ⟨Ioo (1 / 2) 1, isOpen_Ioo, h,
            hf_right.elim (fun m ↦ Or.inl (m.mono Ioo_subset_Icc_self))
              (fun m ↦ Or.inr (m.mono Ioo_subset_Icc_self))⟩
      obtain ⟨r, _, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_Ioo.inter (hJo.preimage (hf_cont.iterate k))) x ⟨⟨ha, hb⟩, hJ_sub⟩
      rw [Real.ball_eq_Ioo] at hball
      have hI_sub : Ioo (x - r) (x + r) ⊆ Ioo a b := hball.trans inter_subset_left
      have hsucc : StrictMonoOn (f^[k + 1]) (Ioo (x - r) (x + r)) ∨
          StrictAntiOn (f^[k + 1]) (Ioo (x - r) (x + r)) := by
        have hcomp : f^[k + 1] = f ∘ f^[k] := funext (Function.iterate_succ_apply' f k)
        rw [hcomp]
        exact strictMonoOrAnti_comp
          (hmono.elim (fun h ↦ Or.inl (h.mono hI_sub)) (fun h ↦ Or.inr (h.mono hI_sub)))
          hfJ fun z hz ↦ (hball hz).2
      refine ⟨x - r, x + r, by linarith, by linarith, hI_sub.trans hsub, hsucc, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
      · exact hprev j hjk
      · exact hfk
  obtain ⟨_, _, _, _, _, _, hres⟩ := hclaim n le_rfl; exact fun i ↦ hres i i.isLt

/-- A continuous self-map of $[0, 1]$ that is strictly monotone on each half and whose derivative
equals $\pm 2 w(u) / w(f(u))$ for a bounded positive weight $w$ satisfies
`HasBoundedIterateDistortion` on `halfSplitPartition`. -/
theorem hasBoundedIterateDistortion_of_weightedSlope {f w : ℝ → ℝ} {m M : ℝ} (hm_pos : 0 < m)
    (hw_bnd : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ w t ∧ w t ≤ M)
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hf_cont : Continuous f)
    (hf_left : StrictMonoOn f (Icc 0 (1 / 2)) ∨ StrictAntiOn f (Icc 0 (1 / 2)))
    (hf_right : StrictMonoOn f (Icc (1 / 2) 1) ∨ StrictAntiOn f (Icc (1 / 2) 1))
    (hf_deriv : ∀ u ∈ Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1,
      ∃ c : ℝ, |c| = 2 ∧ HasDerivAt f (c * w u / w (f u)) u) :
    HasBoundedIterateDistortion f (Icc 0 1) halfSplitPartition := by
  rw [hasBoundedIterateDistortion_iff]
  refine ⟨Real.log ((M / m) ^ 2), fun n hn wp hwp x hx y hy ↦ ?_⟩
  have hn_deriv : ∀ z ∈ interior (iteratedPartitionPiece f n wp),
      ∃ s : ℝ, |s| = (2 : ℝ) ^ n ∧ HasDerivAt (f^[n]) (s * w z / w (f^[n] z)) z ∧
        z ∈ Icc (0 : ℝ) 1 := fun z hz ↦ by
    have horb := strictMonoOrAnti_iterate_on_interior hf_cont hf_left hf_right hwp hz
    have hzI : z ∈ Icc (0 : ℝ) 1 := by
      rcases show z ∈ Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1 by simpa using horb ⟨0, hn⟩ with h | h <;>
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hstep : ∀ k ≤ n, ∃ s : ℝ, |s| = (2 : ℝ) ^ k ∧
        HasDerivAt (f^[k]) (s * w z / w (f^[k] z)) z := fun k hk ↦ by
      induction k with
      | zero =>
        refine ⟨1, by simp, ?_⟩
        have hwz : w z ≠ 0 := by linarith [(hw_bnd z hzI).1]
        change HasDerivAt (f^[0]) (1 * w z / w z) z
        exact (hasDerivAt_id z).congr_deriv (by field_simp [hwz])
      | succ k ih =>
        obtain ⟨s, hs, hdk⟩ := ih (Nat.le_of_lt hk)
        obtain ⟨c, hc, hdf⟩ := hf_deriv (f^[k] z) (horb ⟨k, hk⟩)
        have hw_fk : w (f^[k] z) ≠ 0 := by linarith [(hw_bnd _ (hf_maps.iterate k hzI)).1]
        refine ⟨c * s, by rw [abs_mul, hc, hs, pow_succ'], ?_⟩
        exact ((hdf.comp z hdk).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ Function.iterate_succ_apply' f k t)).congr_deriv
          (by rw [Function.iterate_succ_apply']; field_simp [hw_fk])
    obtain ⟨s, hs, hd⟩ := hstep n le_rfl; exact ⟨s, hs, hd, hzI⟩
  obtain ⟨sx, hsx, hdx, hxI⟩ := hn_deriv x hx; obtain ⟨sy, hsy, hdy, hyI⟩ := hn_deriv y hy
  have hwx := hw_bnd x hxI; have hwy := hw_bnd y hyI
  have hwfx := hw_bnd (f^[n] x) (hf_maps.iterate n hxI)
  have hwfy := hw_bnd (f^[n] y) (hf_maps.iterate n hyI)
  have hsx0 : sx ≠ 0 := abs_pos.mp (by rw [hsx]; positivity)
  have hsy0 : sy ≠ 0 := abs_pos.mp (by rw [hsy]; positivity)
  have hwx0 : 0 < w x := by linarith [hwx.1]
  have hwy0 : 0 < w y := by linarith [hwy.1]
  have hwfx0 : 0 < w (f^[n] x) := by linarith [hwfx.1]
  have hwfy0 : 0 < w (f^[n] y) := by linarith [hwfy.1]
  have hM0 : 0 ≤ M := by linarith [(hw_bnd 0 (by norm_num)).1, (hw_bnd 0 (by norm_num)).2]
  refine ⟨hdx.differentiableAt, by rw [hdx.deriv]; positivity,
    hdy.differentiableAt, by rw [hdy.deriv]; positivity, ?_⟩
  rw [hdx.deriv, hdy.deriv]
  have heq : |(sx * w x / w (f^[n] x)) / (sy * w y / w (f^[n] y))| =
      (w x * w (f^[n] y)) / (w y * w (f^[n] x)) := by
    rw [abs_div, abs_div, abs_div, abs_mul, abs_mul, hsx, hsy, abs_of_pos hwx0, abs_of_pos hwy0,
      abs_of_pos hwfx0, abs_of_pos hwfy0]
    field_simp
  rw [heq]
  have hratio_le : (w x * w (f^[n] y)) / (w y * w (f^[n] x)) ≤ (M / m) ^ 2 := by
    rw [div_pow, sq M, sq m, div_le_div_iff₀ (mul_pos hwy0 hwfx0) (mul_pos hm_pos hm_pos)]
    exact mul_le_mul (mul_le_mul hwx.2 hwfy.2 hwfy0.le hM0)
      (mul_le_mul hwy.1 hwfx.1 hm_pos.le hwy0.le) (mul_pos hm_pos hm_pos).le (mul_nonneg hM0 hM0)
  exact Real.log_le_log (div_pos (mul_pos hwx0 hwfy0) (mul_pos hwy0 hwfx0)) hratio_le

private lemma prop3MapF_strictMono_left : StrictMonoOn prop3MapF (Icc 0 (1 / 2)) :=
  fun _ ha _ hb hab ↦ strictMono_prop3Phi (Dynamics.strictMonoOn_tentMap_left
    ⟨prop3Psi_zero ▸ strictMono_prop3Psi.monotone ha.1,
     prop3Psi_half ▸ strictMono_prop3Psi.monotone ha.2⟩
    ⟨prop3Psi_zero ▸ strictMono_prop3Psi.monotone hb.1,
     prop3Psi_half ▸ strictMono_prop3Psi.monotone hb.2⟩ (strictMono_prop3Psi hab))

private lemma prop3MapF_strictAnti_right : StrictAntiOn prop3MapF (Icc (1 / 2) 1) :=
  fun _ ha _ hb hab ↦ strictMono_prop3Phi (Dynamics.strictAntiOn_tentMap_right
    ⟨prop3Psi_half ▸ strictMono_prop3Psi.monotone ha.1,
     prop3Psi_one ▸ strictMono_prop3Psi.monotone ha.2⟩
    ⟨prop3Psi_half ▸ strictMono_prop3Psi.monotone hb.1,
     prop3Psi_one ▸ strictMono_prop3Psi.monotone hb.2⟩ (strictMono_prop3Psi hab))

private lemma hasDerivAt_prop3MapF_on_pieces (u : ℝ) (hu : u ∈ Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) :
    ∃ c : ℝ, |c| = 2 ∧
      HasDerivAt prop3MapF (c * deriv prop3Psi u / deriv prop3Psi (prop3MapF u)) u := by
  have hd_psi : HasDerivAt prop3Psi (deriv prop3Psi u) u := by
    rw [(hasDerivAt_prop3Psi u).deriv]; exact hasDerivAt_prop3Psi u
  rcases hu with hu0 | hu1
  · have hp := prop3Psi_mem_Ioo hu0; rw [prop3Psi_zero, prop3Psi_half] at hp
    have hev : prop3MapF =ᶠ[nhds u] fun t ↦ prop3Phi (2 * prop3Psi t) := by
      filter_upwards [((contDiff_prop3Psi 0).continuous.isOpen_preimage _ isOpen_Ioo).mem_nhds hp]
        with t ht
      rw [prop3MapF_apply, Dynamics.tentMap_of_le_half ht.2.le]
    have ht_eq : prop3Phi (2 * prop3Psi u) = prop3MapF u := by
      rw [prop3MapF_apply, Dynamics.tentMap_of_le_half hp.2.le]
    have hd := (hasDerivAt_prop3Phi (2 * prop3Psi u)).comp u (hd_psi.const_mul 2)
    rw [ht_eq] at hd
    exact ⟨2, by norm_num, (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)⟩
  · have hp := prop3Psi_mem_Ioo hu1; rw [prop3Psi_half, prop3Psi_one] at hp
    have hev : prop3MapF =ᶠ[nhds u] fun t ↦ prop3Phi (2 * (1 - prop3Psi t)) := by
      filter_upwards [((contDiff_prop3Psi 0).continuous.isOpen_preimage _ isOpen_Ioo).mem_nhds hp]
        with t ht
      rw [prop3MapF_apply, Dynamics.tentMap_of_half_le ht.1.le]
    have ht_eq : prop3Phi (2 * (1 - prop3Psi u)) = prop3MapF u := by
      rw [prop3MapF_apply, Dynamics.tentMap_of_half_le hp.1.le]
    have hd := (hasDerivAt_prop3Phi (2 * (1 - prop3Psi u))).comp u
      ((hd_psi.const_sub 1).const_mul 2)
    rw [ht_eq] at hd
    exact ⟨-2, by norm_num, (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)⟩

/-- `prop3MapF` satisfies `HasBoundedIterateDistortion` for all $n \ge 1$ on
`halfSplitPartition`. -/
theorem hasBoundedIterateDistortion_prop3MapF :
    HasBoundedIterateDistortion prop3MapF (Icc 0 1) halfSplitPartition :=
  hasBoundedIterateDistortion_of_weightedSlope (by norm_num)
    (fun t ht ↦ ⟨three_fiftieths_le_deriv_prop3Psi t, deriv_prop3Psi_le_three ht⟩)
    mapsTo_prop3MapF_unitIcc continuous_prop3MapF
    (Or.inl prop3MapF_strictMono_left) (Or.inr prop3MapF_strictAnti_right)
    hasDerivAt_prop3MapF_on_pieces

/-- `prop3MapG` satisfies `HasBoundedIterateDistortion` for all $n \ge 1$ on
`halfSplitPartition`. -/
theorem hasBoundedIterateDistortion_prop3MapG :
    HasBoundedIterateDistortion prop3MapG (Icc 0 1) halfSplitPartition := by
  refine hasBoundedIterateDistortion_of_weightedSlope (by norm_num)
    (fun t ht ↦ ⟨three_fiftieths_le_deriv_prop3Psi t, deriv_prop3Psi_le_three ht⟩)
    mapsTo_prop3MapG_unitIcc continuous_prop3MapG
    (Or.inr fun _ ha _ hb hab ↦ by
      simp only [prop3MapG_apply, mirrorMap_apply]; linarith [prop3MapF_strictMono_left ha hb hab])
    (Or.inl fun _ ha _ hb hab ↦ by
      simp only [prop3MapG_apply, mirrorMap_apply]; linarith [prop3MapF_strictAnti_right ha hb hab])
    fun u hu ↦ ?_
  obtain ⟨c, hc, hdF⟩ := hasDerivAt_prop3MapF_on_pieces u hu
  refine ⟨-c, by simpa using hc, ?_⟩
  have h1 : prop3MapG u = 1 - prop3MapF u := by rw [prop3MapG_apply, mirrorMap_apply]
  rw [h1, deriv_prop3Psi_one_sub, prop3MapG_def, mirrorMap_def]
  convert hdF.const_sub 1 using 1; ring

end StrengthenedTwoBranch

end Papers.arxiv_2101_00053
