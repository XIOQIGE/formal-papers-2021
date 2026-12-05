module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Chen, Jean-Bernard Lasserre, Victor
   Magron, and Edouard Pauwels, "Semialgebraic Representation of Monotone Deep Equilibrium Models
   and Applications to Certification", arXiv:2106.01453 (v1), https://arxiv.org/abs/2106.01453.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Monotone Deep Equilibrium Models: Norms, Semialgebraicity, and Lipschitz Bounds

Formalization of Section 2 (network description, robustness, ReLU semialgebraicity), Section 3
Notations ($L_q$ norms, dual norms, operator norms, and semialgebraic $L_q$ balls), and
Section 4.2 (Pabbaraju–Winston–Kolter Lipschitz bounds) of Chen–Lasserre–Magron–Pauwels
(`arXiv:2106.01453v1`).

## Main declarations

- Norms & balls: `MonDEQ.lpExponent`, `MonDEQ.lpNorm`, `MonDEQ.lpDualNorm`,
  `MonDEQ.matrixLpOpNorm`, `MonDEQ.matrixLpDualOpNorm`, `MonDEQ.lpBall`, `MonDEQ.lpNorm_def`,
  `MonDEQ.lpNorm_top`, `MonDEQ.lpNorm_two`, `MonDEQ.lpNorm_one`, `MonDEQ.lpNorm_eq_zero_iff`,
  `MonDEQ.lpNorm_top_le_lpNorm`, `MonDEQ.lpNorm_two_le_sqrt_mul_lpNorm_top`,
  `MonDEQ.lpNorm_two_eq_euclidean`, `MonDEQ.dotProduct_le_lpNorm_mul_lpDualNorm`,
  `MonDEQ.lpDualNorm_two`, `MonDEQ.lpDualNorm_top`, `MonDEQ.matrixLpOpNorm_eq_sInf`,
  `MonDEQ.matrixLpOpNorm_two_eq_opNorm`, `MonDEQ.matrixLpOpNorm_transpose_dual`,
  `MonDEQ.convex_lpBall`, `MonDEQ.isCompact_lpBall`, `MonDEQ.lpBall_two_iff`,
  `MonDEQ.lpBall_top_iff`, `MonDEQ.lpBall_even_iff`, `MonDEQ.isSemialgebraic_lpBall`.
- Network, ReLU, fixed point, semialgebraicity: `ReLUDEQ`, `ReLUDEQ.IsStronglyMonotone`,
  `MonDEQ`, `MonDEQ.stronglyMonotone_euclidean_iff`, `MonDEQ.stronglyMonotone_loewner_iff`,
  `MonDEQ.relu`, `MonDEQ.relu_eq_iff_poly`, `MonDEQ.relu_firmly_nonexpansive`,
  `MonDEQ.reluVec`, `MonDEQ.reluVec_eq_iff_poly`, `MonDEQ.reluVec_firmly_nonexpansive`,
  `MonDEQ.lpNorm_reluVec_sub_le`, `MonDEQ.existsUnique_fixedPoint`, `MonDEQ.hidden`,
  `MonDEQ.hidden_fixedPoint_iff_poly`, `MonDEQ.eval`, `MonDEQ.isSemialgebraicMap_reluVec`,
  `MonDEQ.isSemialgebraicMap_hidden`, `MonDEQ.isSemialgebraicMap_eval`,
  `MonDEQ.isSemialgebraic_eval_image_lpBall`.
- Robustness, Lipschitz bounds & witness: `MonDEQ.IsStrictLabel`, `MonDEQ.IsEpsRobust`,
  `MonDEQ.isEpsRobust_iff_score_gap`, `MonDEQ.not_isEpsRobust_of_adversarial`,
  `MonDEQ.isStrictLabel_of_isEpsRobust`, `MonDEQ.ubZTwo`, `MonDEQ.ubZInfty`, `MonDEQ.ubZ`,
  `MonDEQ.ubF`, `MonDEQ.hidden_lipschitz_l2`, `MonDEQ.hidden_lipschitz_linfty`,
  `MonDEQ.eval_lipschitz_l2`, `MonDEQ.eval_lipschitz_linfty`, `MonDEQ.eval_lipschitz_lp`,
  `MonDEQ.isEpsRobust_of_lipschitz`, `MonDEQ.witnessMonDEQ`.

## Source correspondence

- Section 2: `ReLUDEQ`,
  `MonDEQ`, `MonDEQ.existsUnique_fixedPoint`, `MonDEQ.hidden`, `MonDEQ.eval`,
  `MonDEQ.IsStrictLabel`, `MonDEQ.IsEpsRobust`, `MonDEQ.hidden_fixedPoint_iff_poly`,
  `MonDEQ.isSemialgebraicMap_reluVec`, `MonDEQ.isSemialgebraicMap_hidden`,
  `MonDEQ.isSemialgebraicMap_eval`.
- Section 3 Notations & Appendix A: `MonDEQ.lpNorm`,
  `MonDEQ.lpDualNorm`, `MonDEQ.matrixLpOpNorm`, `MonDEQ.matrixLpDualOpNorm`,
  `MonDEQ.matrixLpOpNorm_eq_sInf`, `MonDEQ.matrixLpOpNorm_transpose_dual`, `MonDEQ.lpBall`,
  `MonDEQ.isSemialgebraic_lpBall`, `MonDEQ.isSemialgebraic_eval_image_lpBall`.
- Section 4.2: `MonDEQ.ubZTwo`, `MonDEQ.ubZInfty`,
  `MonDEQ.ubF`, `MonDEQ.hidden_lipschitz_l2`, `MonDEQ.hidden_lipschitz_linfty`,
  `MonDEQ.eval_lipschitz_l2`, `MonDEQ.eval_lipschitz_linfty`, `MonDEQ.eval_lipschitz_lp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix MvPolynomial Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2106_01453

namespace MonDEQ

/-! ### Finite $L_q$ Norms, Dual Norms, Operator Norms, and Balls -/

section LpNorm

/-- Extended nonnegative real exponent corresponding to `q : WithTop ℕ`. -/
def lpExponent (q : WithTop ℕ) : ℝ≥0∞ := match q with | ⊤ => ⊤ | (k : ℕ) => (k : ℝ≥0∞)
/-- Definitional expansion of `MonDEQ.lpExponent`. -/
lemma lpExponent_def (q : WithTop ℕ) :
    lpExponent q = match q with | ⊤ => ⊤ | (k : ℕ) => (k : ℝ≥0∞) := rfl
@[simp, grind =] lemma lpExponent_top : lpExponent ⊤ = ⊤ := rfl
@[simp, grind =] lemma lpExponent_coe (k : ℕ) : lpExponent (k : ℕ) = (k : ℝ≥0∞) := rfl
@[simp] lemma lpExponent_one : lpExponent 1 = 1 := by simpa using lpExponent_coe 1
@[simp] lemma lpExponent_two : lpExponent 2 = 2 := by simpa using lpExponent_coe 2

private lemma one_le_of_ne_zero {q : WithTop ℕ} (hq : q ≠ 0) : 1 ≤ q := by
  cases q using WithTop.recTopCoe with
  | top => exact le_top
  | coe k => exact WithTop.coe_le_coe.mpr (Nat.pos_of_ne_zero fun h0 ↦ hq (by subst h0; rfl))

private lemma one_le_lpExponent {q : WithTop ℕ} (hq : 1 ≤ q) : 1 ≤ lpExponent q := by
  cases q using WithTop.recTopCoe with
  | top => simp
  | coe k => simpa using WithTop.coe_le_coe.mp hq

private lemma lpExponent_ne_zero {q : WithTop ℕ} (hq : 1 ≤ q) : q ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by decide : (0 : WithTop ℕ) < 1) hq)

/-- Transfers `[Fact (1 ≤ q)]` on `WithTop ℕ` to `[Fact (1 ≤ lpExponent q)]` on `ℝ≥0∞`. -/
instance instFactOneLeLpExponent (q : WithTop ℕ) [hq : Fact (1 ≤ q)] :
    Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent hq.out⟩

/-- The finite $L_q$ norm on `Fin n → ℝ` for `q : WithTop ℕ` (returning `0` when `q = 0`). -/
def lpNorm (q : WithTop ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if q = 0 then 0 else ‖WithLp.toLp (lpExponent q) x‖
/-- Definitional expansion of `MonDEQ.lpNorm`. -/
lemma lpNorm_def (q : WithTop ℕ) {n : ℕ} (x : Fin n → ℝ) :
    lpNorm q x = if q = 0 then 0 else ‖WithLp.toLp (lpExponent q) x‖ := rfl

@[simp, grind =]
theorem lpNorm_zero_exp {n : ℕ} (x : Fin n → ℝ) : lpNorm 0 x = 0 := by simp [lpNorm_def]
@[simp, grind =]
theorem lpNorm_top {n : ℕ} (x : Fin n → ℝ) : lpNorm ⊤ x = ‖x‖ := by
  rw [lpNorm_def, ite_eq_right WithTop.top_ne_zero, lpExponent_top, PiLp.norm_toLp]
/-- The $L_\infty$ norm equals the supremum of coordinate absolute values. -/
theorem lpNorm_top_eq_ciSup {n : ℕ} (x : Fin n → ℝ) : lpNorm ⊤ x = ⨆ i, |x i| := by
  rw [lpNorm_def, ite_eq_right WithTop.top_ne_zero, lpExponent_top, PiLp.norm_eq_ciSup]
  simp [Real.norm_eq_abs]
/-- Explicit finite-sum formula for `lpNorm` at positive natural exponents `k ≠ 0`. -/
theorem lpNorm_nat_eq_sum {k n : ℕ} (hk : k ≠ 0) (x : Fin n → ℝ) :
    lpNorm k x = (∑ i : Fin n, |x i| ^ k) ^ (1 / (k : ℝ)) := by
  have hkpos : 0 < (k : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_natCast]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  rw [lpNorm_def, ite_eq_right (by exact_mod_cast hk : (k : WithTop ℕ) ≠ 0), lpExponent_coe,
    PiLp.norm_eq_sum hkpos]
  simp [Real.norm_eq_abs]
@[simp, grind =]
theorem lpNorm_one {n : ℕ} (x : Fin n → ℝ) : lpNorm 1 x = ∑ i : Fin n, |x i| := by
  rw [lpNorm_def, ite_eq_right (by decide : (1 : WithTop ℕ) ≠ 0), lpExponent_one,
    PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]
@[simp, grind =]
theorem lpNorm_two {n : ℕ} (x : Fin n → ℝ) : lpNorm 2 x = Real.sqrt (∑ i : Fin n, x i ^ 2) := by
  rw [lpNorm_def, ite_eq_right (by decide : (2 : WithTop ℕ) ≠ 0), lpExponent_two,
    PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]
/-- `lpNorm 2` on `x.ofLp` coincides with the Euclidean norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem lpNorm_two_eq_euclidean {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : lpNorm 2 x.ofLp = ‖x‖ := by
  rw [lpNorm_def, ite_eq_right (by decide : (2 : WithTop ℕ) ≠ 0), lpExponent_two, WithLp.toLp_ofLp]
@[simp]
theorem lpNorm_zero (q : WithTop ℕ) {n : ℕ} : lpNorm q (0 : Fin n → ℝ) = 0 := by
  by_cases hq : q = 0
  · simp [hq]
  · have : Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent (one_le_of_ne_zero hq)⟩
    rw [lpNorm_def, ite_eq_right hq, WithLp.toLp_zero, norm_zero]
/-- Nonnegativity of `lpNorm` for all exponents `q : WithTop ℕ`. -/
theorem lpNorm_nonneg (q : WithTop ℕ) {n : ℕ} (x : Fin n → ℝ) : 0 ≤ lpNorm q x := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [lpNorm_def, ite_eq_right hq]; exact PiLp.norm_nonneg' _
/-- Definiteness of `lpNorm q` for `1 ≤ q`. -/
theorem lpNorm_eq_zero_iff {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} {x : Fin n → ℝ} :
    lpNorm q x = 0 ↔ x = 0 := by
  have : Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent hq⟩
  rw [lpNorm_def, ite_eq_right (lpExponent_ne_zero hq), norm_eq_zero, WithLp.toLp_eq_zero]
/-- Absolute homogeneity of `lpNorm`. -/
theorem lpNorm_smul (q : WithTop ℕ) {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    lpNorm q (c • x) = |c| * lpNorm q x := by
  by_cases hq : q = 0
  · simp [hq]
  · have : Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent (one_le_of_ne_zero hq)⟩
    rw [lpNorm_def, ite_eq_right hq, lpNorm_def, ite_eq_right hq, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs]
/-- Symmetry of `lpNorm` under negation. -/
theorem lpNorm_neg (q : WithTop ℕ) {n : ℕ} (x : Fin n → ℝ) : lpNorm q (-x) = lpNorm q x := by
  simpa [neg_one_smul] using lpNorm_smul q (-1) x
/-- Triangle inequality for `lpNorm q` when `1 ≤ q`. -/
theorem lpNorm_add_le {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (x y : Fin n → ℝ) :
    lpNorm q (x + y) ≤ lpNorm q x + lpNorm q y := by
  have : Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent hq⟩
  simp only [lpNorm_def, ite_eq_right (lpExponent_ne_zero hq), WithLp.toLp_add]
  exact norm_add_le _ _
/-- Coordinatewise domination of absolute values implies domination of `lpNorm`. -/
theorem lpNorm_mono (q : WithTop ℕ) {n : ℕ} {x y : Fin n → ℝ} (h : ∀ i, |x i| ≤ |y i|) :
    lpNorm q x ≤ lpNorm q y := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [lpNorm_def, ite_eq_right hq, lpNorm_def, ite_eq_right hq]
    exact PiLp.norm_mono fun i ↦ by simpa [Real.norm_eq_abs] using h i
/-- For `1 ≤ q`, the $L_\infty$ norm is bounded above by the $L_q$ norm. -/
theorem lpNorm_top_le_lpNorm {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (x : Fin n → ℝ) :
    lpNorm ⊤ x ≤ lpNorm q x := by
  have : Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent hq⟩
  rw [lpNorm_top, lpNorm_def, ite_eq_right (lpExponent_ne_zero hq)]
  simpa [dist_zero_right] using PiLp.dist_ofLp_le (WithLp.toLp (lpExponent q) x) 0
/-- Dimension-dependent comparison `‖x‖₂ ≤ √n · ‖x‖_∞`. -/
theorem lpNorm_two_le_sqrt_mul_lpNorm_top {n : ℕ} (x : Fin n → ℝ) :
    lpNorm 2 x ≤ Real.sqrt n * lpNorm ⊤ x := by
  rw [lpNorm_two, lpNorm_top]
  have hsum : ∑ i : Fin n, x i ^ 2 ≤ n * ‖x‖ ^ 2 := by
    calc ∑ i : Fin n, x i ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
          nlinarith [sq_abs (x i), abs_nonneg (x i), norm_nonneg x]
      _ = n * ‖x‖ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, x i ^ 2) ≤ Real.sqrt (n * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * ‖x‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg x)]
private lemma toLp_eq_sum_single (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) :
    WithLp.toLp p x = ∑ i : Fin n, x i • PiLp.single p (β := fun _ ↦ ℝ) i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]
/-- For `1 ≤ q`, every `lpNorm q` is bounded above by the $L_1$ norm. -/
theorem lpNorm_le_lpNorm_one {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (x : Fin n → ℝ) :
    lpNorm q x ≤ lpNorm 1 x := by
  have : Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent hq⟩
  have hsmul (i : Fin n) :
      ‖x i • PiLp.single (lpExponent q) (β := fun _ ↦ ℝ) i (1 : ℝ)‖ = |x i| := by
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  rw [lpNorm_def, ite_eq_right (lpExponent_ne_zero hq), lpNorm_one, toLp_eq_sum_single]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ hsmul i)
/-- Cauchy–Schwarz comparison `‖x‖₁ ≤ √n · ‖x‖₂`. -/
theorem lpNorm_one_le_sqrt_mul_lpNorm_two {n : ℕ} (x : Fin n → ℝ) :
    lpNorm 1 x ≤ Real.sqrt n * lpNorm 2 x := by
  have h := PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 x)
  rw [← lpNorm_two_eq_euclidean (WithLp.toLp 2 x), WithLp.ofLp_toLp] at h
  simpa [lpNorm_one, Real.norm_eq_abs] using h
/-- Continuity of `lpNorm q` on `Fin n → ℝ`. -/
theorem continuous_lpNorm (q : WithTop ℕ) {n : ℕ} : Continuous (lpNorm q (n := n)) := by
  by_cases hq : q = 0
  · exact (continuous_const : Continuous fun _ : Fin n → ℝ ↦ (0 : ℝ)).congr fun x ↦ by simp [hq]
  · have : Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent (one_le_of_ne_zero hq)⟩
    have hc : Continuous (fun x : Fin n → ℝ ↦ ‖WithLp.toLp (lpExponent q) x‖) :=
      continuous_norm.comp (PiLp.continuous_toLp (lpExponent q) (fun _ : Fin n ↦ ℝ))
    exact hc.congr fun x ↦ by simp [lpNorm_def, ite_eq_right hq]

end LpNorm

/-! ### Dual $L_q$ Norms -/

section LpDualNorm

/-- The dual norm of `lpNorm q` on `Fin n → ℝ`: `sup {w ⬝ᵥ v | lpNorm q w ≤ 1}`. -/
def lpDualNorm (q : WithTop ℕ) {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  sSup ((fun w ↦ w ⬝ᵥ v) '' {w : Fin n → ℝ | lpNorm q w ≤ 1})
/-- Definitional expansion of `MonDEQ.lpDualNorm`. -/
lemma lpDualNorm_def (q : WithTop ℕ) {n : ℕ} (v : Fin n → ℝ) :
    lpDualNorm q v = sSup ((fun w ↦ w ⬝ᵥ v) '' {w : Fin n → ℝ | lpNorm q w ≤ 1}) := rfl
private lemma unitBall_nonempty (q : WithTop ℕ) (n : ℕ) :
    {w : Fin n → ℝ | lpNorm q w ≤ 1}.Nonempty := ⟨0, by simp⟩
private lemma bddAbove_lpDualNorm_set {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (v : Fin n → ℝ) :
    BddAbove ((fun w ↦ w ⬝ᵥ v) '' {w : Fin n → ℝ | lpNorm q w ≤ 1}) := by
  refine ⟨∑ i : Fin n, |v i|, ?_⟩; rintro _ ⟨w, hw, rfl⟩
  have htop : ‖w‖ ≤ 1 := by simpa [lpNorm_top] using (lpNorm_top_le_lpNorm hq w).trans hw
  calc w ⬝ᵥ v ≤ ∑ i : Fin n, |w i * v i| := (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, |v i| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm w i).trans htop)
/-- Nonnegativity of `lpDualNorm q` for `1 ≤ q`. -/
theorem lpDualNorm_nonneg {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (v : Fin n → ℝ) :
    0 ≤ lpDualNorm q v := le_csSup (bddAbove_lpDualNorm_set hq v) ⟨0, by simp, by simp⟩
@[simp]
theorem lpDualNorm_zero (q : WithTop ℕ) (hq : 1 ≤ q) {n : ℕ} :
    lpDualNorm q (0 : Fin n → ℝ) = 0 :=
  le_antisymm (csSup_le ((unitBall_nonempty q n).image _) (by rintro _ ⟨w, _, rfl⟩; simp))
    (lpDualNorm_nonneg hq 0)
/-- Generalized Hölder/dual-pairing inequality `w ⬝ᵥ v ≤ ‖w‖_q · ‖v‖_q^*` for `1 ≤ q`. -/
theorem dotProduct_le_lpNorm_mul_lpDualNorm {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ}
    (w v : Fin n → ℝ) : w ⬝ᵥ v ≤ lpNorm q w * lpDualNorm q v := by
  by_cases hw : w = 0
  · simp [hw]
  · have hpos : 0 < lpNorm q w :=
      lt_of_le_of_ne (lpNorm_nonneg q w) (Ne.symm fun h0 ↦ hw ((lpNorm_eq_zero_iff hq).mp h0))
    have hw' : lpNorm q ((lpNorm q w)⁻¹ • w) ≤ 1 := by
      rw [lpNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hsup := le_csSup (bddAbove_lpDualNorm_set hq v) ⟨_, hw', rfl⟩
    dsimp only at hsup; rw [smul_dotProduct, smul_eq_mul] at hsup
    exact (inv_mul_le_iff₀ hpos).mp hsup
private lemma lpDualNorm_le_iff {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} {v : Fin n → ℝ} {c : ℝ} :
    0 ≤ c → (lpDualNorm q v ≤ c ↔ ∀ w : Fin n → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ c) := fun _ ↦ by
  rw [lpDualNorm_def, csSup_le_iff (bddAbove_lpDualNorm_set hq v) ((unitBall_nonempty q n).image _)]
  simp
/-- Unit-ball characterization of `lpDualNorm q v ≤ 1`. -/
theorem lpDualNorm_le_one_iff {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} {v : Fin n → ℝ} :
    lpDualNorm q v ≤ 1 ↔ ∀ w : Fin n → ℝ, lpNorm q w ≤ 1 → w ⬝ᵥ v ≤ 1 :=
  lpDualNorm_le_iff hq zero_le_one
/-- Absolute homogeneity of `lpDualNorm q` for `1 ≤ q`. -/
theorem lpDualNorm_smul {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    lpDualNorm q (c • v) = |c| * lpDualNorm q v := by
  have hle (a : ℝ) (u : Fin n → ℝ) : lpDualNorm q (a • u) ≤ |a| * lpDualNorm q u := by
    rw [lpDualNorm_le_iff hq (mul_nonneg (abs_nonneg a) (lpDualNorm_nonneg hq u))]
    intro w hw
    calc w ⬝ᵥ (a • u) = (a • w) ⬝ᵥ u := by simp [dotProduct_smul, smul_dotProduct]
      _ ≤ lpNorm q (a • w) * lpDualNorm q u := dotProduct_le_lpNorm_mul_lpDualNorm hq _ _
      _ = |a| * lpNorm q w * lpDualNorm q u := by rw [lpNorm_smul]
      _ ≤ |a| * 1 * lpDualNorm q u := by gcongr; exact lpDualNorm_nonneg hq u
      _ = |a| * lpDualNorm q u := by ring
  by_cases hc : c = 0
  · subst hc; simp [lpDualNorm_zero q hq]
  · refine le_antisymm (hle c v) ?_
    have hback := hle c⁻¹ (c • v); rw [inv_smul_smul₀ hc, abs_inv] at hback
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hback
/-- Triangle inequality for `lpDualNorm q` when `1 ≤ q`. -/
theorem lpDualNorm_add_le {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (v₁ v₂ : Fin n → ℝ) :
    lpDualNorm q (v₁ + v₂) ≤ lpDualNorm q v₁ + lpDualNorm q v₂ := by
  rw [lpDualNorm_le_iff hq (add_nonneg (lpDualNorm_nonneg hq v₁) (lpDualNorm_nonneg hq v₂))]
  intro w hw; rw [dotProduct_add]
  exact add_le_add ((dotProduct_le_lpNorm_mul_lpDualNorm hq w v₁).trans
      (mul_le_of_le_one_left (lpDualNorm_nonneg hq v₁) hw))
    ((dotProduct_le_lpNorm_mul_lpDualNorm hq w v₂).trans
      (mul_le_of_le_one_left (lpDualNorm_nonneg hq v₂) hw))
/-- Self-duality of the $L_2$ norm: `lpDualNorm 2 v = lpNorm 2 v`. -/
theorem lpDualNorm_two {n : ℕ} (v : Fin n → ℝ) : lpDualNorm 2 v = lpNorm 2 v := by
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  refine le_antisymm ?_ ?_
  · rw [lpDualNorm_le_iff h2 (lpNorm_nonneg 2 v)]; intro w hw
    have hinner : w ⬝ᵥ v = ⟪WithLp.toLp 2 w, WithLp.toLp 2 v⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner]
    calc ⟪WithLp.toLp 2 w, WithLp.toLp 2 v⟫_ℝ ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 v‖ :=
          real_inner_le_norm _ _
      _ = lpNorm 2 w * lpNorm 2 v := by
        rw [← lpNorm_two_eq_euclidean (WithLp.toLp 2 w),
          ← lpNorm_two_eq_euclidean (WithLp.toLp 2 v)]
      _ ≤ 1 * lpNorm 2 v := mul_le_mul_of_nonneg_right hw (lpNorm_nonneg 2 v)
      _ = lpNorm 2 v := one_mul _
  · by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < lpNorm 2 v :=
        lt_of_le_of_ne (lpNorm_nonneg 2 v) (Ne.symm fun h0 ↦ hv ((lpNorm_eq_zero_iff h2).mp h0))
      have hw : lpNorm 2 ((lpNorm 2 v)⁻¹ • v) ≤ 1 := by
        rw [lpNorm_smul, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
      have hvv : v ⬝ᵥ v = lpNorm 2 v ^ 2 := by
        rw [lpNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [dotProduct, sq]
      have hsup := le_csSup (bddAbove_lpDualNorm_set h2 v) ⟨_, hw, rfl⟩; dsimp only at hsup
      rw [smul_dotProduct, smul_eq_mul, hvv, sq, ← mul_assoc, inv_mul_cancel₀ hvpos.ne',
        one_mul] at hsup; exact hsup
/-- Duality between $L_\infty$ and $L_1$: `lpDualNorm ⊤ v = lpNorm 1 v`. -/
theorem lpDualNorm_top {n : ℕ} (v : Fin n → ℝ) : lpDualNorm ⊤ v = lpNorm 1 v := by
  have htop : (1 : WithTop ℕ) ≤ ⊤ := le_top
  refine le_antisymm ?_ ?_
  · rw [lpDualNorm_le_iff htop (lpNorm_nonneg 1 v)]
    intro w hw; rw [lpNorm_top] at hw; rw [lpNorm_one]
    calc w ⬝ᵥ v ≤ ∑ i : Fin n, |w i * v i| := (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, |v i| := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm w i).trans hw)
  · let w : Fin n → ℝ := fun i ↦ if 0 ≤ v i then 1 else -1
    have hw : lpNorm ⊤ w ≤ 1 := by
      rw [lpNorm_top, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; dsimp [w]; split_ifs <;> norm_num
    have hdot : w ⬝ᵥ v = lpNorm 1 v := by
      rw [lpNorm_one]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [w]; split_ifs with hi
      · rw [one_mul, abs_of_nonneg hi]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hi)]
    exact hdot ▸ le_csSup (bddAbove_lpDualNorm_set htop v) ⟨w, hw, rfl⟩
/-- Bound `‖v‖₂ ≤ ‖v‖_∞^*` used to relate Euclidean and dual $L_\infty$ bounds. -/
theorem lpNorm_two_le_lpDualNorm_top {n : ℕ} (v : Fin n → ℝ) : lpNorm 2 v ≤ lpDualNorm ⊤ v := by
  rw [lpDualNorm_top]; exact lpNorm_le_lpNorm_one (by decide : (1 : WithTop ℕ) ≤ 2) v

end LpDualNorm

/-! ### Matrix Operator Norms and Dual Operator Norms -/

section MatrixOpNorm

/-- The operator norm of `A : Matrix (Fin m) (Fin n) ℝ` induced by `lpNorm q`. -/
def matrixLpOpNorm (q : WithTop ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup ((fun x ↦ lpNorm q (A *ᵥ x)) '' {x : Fin n → ℝ | lpNorm q x ≤ 1})
/-- Definitional expansion of `MonDEQ.matrixLpOpNorm`. -/
lemma matrixLpOpNorm_def (q : WithTop ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixLpOpNorm q A =
      sSup ((fun x ↦ lpNorm q (A *ᵥ x)) '' {x : Fin n → ℝ | lpNorm q x ≤ 1}) := rfl
/-- The dual operator norm of `A : Matrix (Fin m) (Fin n) ℝ` induced by `lpDualNorm q`. -/
def matrixLpDualOpNorm (q : WithTop ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup ((fun x ↦ lpDualNorm q (A *ᵥ x)) '' {x : Fin n → ℝ | lpDualNorm q x ≤ 1})
/-- Definitional expansion of `MonDEQ.matrixLpDualOpNorm`. -/
lemma matrixLpDualOpNorm_def (q : WithTop ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixLpDualOpNorm q A =
      sSup ((fun x ↦ lpDualNorm q (A *ᵥ x)) '' {x : Fin n → ℝ | lpDualNorm q x ≤ 1}) := rfl

private lemma abs_apply_le_lpDualNorm {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (x : Fin n → ℝ)
    (j : Fin n) : |x j| ≤ lpDualNorm q x := by
  have : Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent hq⟩
  have hsing : lpNorm q (Pi.single j (1 : ℝ)) ≤ 1 := by
    rw [lpNorm_def, ite_eq_right (lpExponent_ne_zero hq), PiLp.toLp_single, PiLp.norm_single,
      norm_one]
  calc |x j| = (if 0 ≤ x j then Pi.single j (1 : ℝ) else -Pi.single j (1 : ℝ)) ⬝ᵥ x := by
        split_ifs with hj
        · simp [dotProduct, Pi.single_apply, abs_of_nonneg hj]
        · simp [dotProduct, Pi.single_apply, abs_of_neg (lt_of_not_ge hj)]
    _ ≤ lpDualNorm q x := by
      refine le_csSup (bddAbove_lpDualNorm_set hq x) ⟨_, ?_, rfl⟩
      change lpNorm q (if 0 ≤ x j then Pi.single j (1 : ℝ) else -Pi.single j (1 : ℝ)) ≤ 1
      split_ifs <;> [exact hsing; rwa [lpNorm_neg]]

private lemma lpNorm_one_mulVec_le_of_abs_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : ∀ j, |x j| ≤ 1) :
    lpNorm 1 (A *ᵥ x) ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| := by
  rw [lpNorm_one]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Matrix.mulVec, dotProduct]
  calc |∑ j, A i j * x j| ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, |A i j| := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hx j)

private lemma bddAbove_matrixLpOpNorm_set {q : WithTop ℕ} (hq : 1 ≤ q) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove ((fun x ↦ lpNorm q (A *ᵥ x)) '' {x : Fin n → ℝ | lpNorm q x ≤ 1}) := by
  refine ⟨∑ i : Fin m, ∑ j : Fin n, |A i j|, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  have htop : ‖x‖ ≤ 1 := by simpa [lpNorm_top] using (lpNorm_top_le_lpNorm hq x).trans hx
  refine (lpNorm_le_lpNorm_one hq _).trans (lpNorm_one_mulVec_le_of_abs_le_one A fun j ↦ ?_)
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm x j).trans htop

private lemma bddAbove_matrixLpDualOpNorm_set {q : WithTop ℕ} (hq : 1 ≤ q) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove ((fun x ↦ lpDualNorm q (A *ᵥ x)) '' {x : Fin n → ℝ | lpDualNorm q x ≤ 1}) := by
  refine ⟨∑ i : Fin m, ∑ j : Fin n, |A i j|, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  have hdual : lpDualNorm q (A *ᵥ x) ≤ lpNorm 1 (A *ᵥ x) := by
    rw [lpDualNorm_le_iff hq (lpNorm_nonneg 1 _)]; intro w hw
    have htop : ‖w‖ ≤ 1 := by simpa [lpNorm_top] using (lpNorm_top_le_lpNorm hq w).trans hw
    rw [lpNorm_one]
    calc w ⬝ᵥ (A *ᵥ x) ≤ ∑ i : Fin m, |w i * (A *ᵥ x) i| :=
          (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin m, |(A *ᵥ x) i| := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm w i).trans htop)
  exact hdual.trans (lpNorm_one_mulVec_le_of_abs_le_one A
    fun j ↦ (abs_apply_le_lpDualNorm hq x j).trans hx)

/-- Nonnegativity of `matrixLpOpNorm q A` for `1 ≤ q`. -/
theorem matrixLpOpNorm_nonneg {q : WithTop ℕ} (hq : 1 ≤ q) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matrixLpOpNorm q A :=
  le_csSup (bddAbove_matrixLpOpNorm_set hq A) ⟨0, by simp, by simp⟩
/-- Matrix-vector operator norm bound `‖A *ᵥ x‖_q ≤ ‖A‖_q · ‖x‖_q` for `1 ≤ q`. -/
theorem lpNorm_mulVec_le {q : WithTop ℕ} (hq : 1 ≤ q) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    lpNorm q (A *ᵥ x) ≤ matrixLpOpNorm q A * lpNorm q x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < lpNorm q x :=
      lt_of_le_of_ne (lpNorm_nonneg q x) (Ne.symm fun h0 ↦ hx ((lpNorm_eq_zero_iff hq).mp h0))
    have hx' : lpNorm q ((lpNorm q x)⁻¹ • x) ≤ 1 := by
      rw [lpNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hsup := le_csSup (bddAbove_matrixLpOpNorm_set hq A) ⟨_, hx', rfl⟩; dsimp only at hsup
    rw [mulVec_smul, lpNorm_smul, abs_of_pos (inv_pos.mpr hpos)] at hsup
    rw [mul_comm]; exact (inv_mul_le_iff₀ hpos).mp hsup
/-- Infimum characterization of `matrixLpOpNorm q A` as the smallest nonnegative Lipschitz factor.
-/
theorem matrixLpOpNorm_eq_sInf {q : WithTop ℕ} (hq : 1 ≤ q) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixLpOpNorm q A =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ x : Fin n → ℝ, lpNorm q (A *ᵥ x) ≤ c * lpNorm q x} := by
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ x : Fin n → ℝ, lpNorm q (A *ᵥ x) ≤ c * lpNorm q x}
  have hmem : matrixLpOpNorm q A ∈ S := ⟨matrixLpOpNorm_nonneg hq A, lpNorm_mulVec_le hq A⟩
  refine le_antisymm (le_csInf ⟨_, hmem⟩ fun c hc ↦ ?_) (csInf_le ⟨0, fun _ hc ↦ hc.1⟩ hmem)
  refine csSup_le ((unitBall_nonempty q n).image _) ?_
  rintro _ ⟨x, hx, rfl⟩; exact (hc.2 x).trans (mul_le_of_le_one_right hc.1 hx)
/-- `matrixLpOpNorm 2 A` equals the continuous linear map operator norm of `A.toEuclideanLin`. -/
theorem matrixLpOpNorm_two_eq_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixLpOpNorm 2 A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hT (x : EuclideanSpace ℝ (Fin n)) : ‖T x‖ = lpNorm 2 (A *ᵥ x.ofLp) := by
    rw [← lpNorm_two_eq_euclidean]; rfl
  refine le_antisymm (csSup_le ((unitBall_nonempty 2 n).image _) ?_)
    (T.opNorm_le_bound (matrixLpOpNorm_nonneg h2 A) fun x ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [← hT (WithLp.toLp 2 x)]
    refine (T.le_opNorm _).trans ?_; rw [← lpNorm_two_eq_euclidean (WithLp.toLp 2 x)]
    exact mul_le_of_le_one_right (norm_nonneg T) hx
  · rw [hT x, ← lpNorm_two_eq_euclidean x]; exact lpNorm_mulVec_le h2 A x.ofLp
/-- Duality between the $L_q$ operator norm of `A` and the dual-$L_q$ operator norm of `Aᵀ`. -/
theorem matrixLpOpNorm_transpose_dual {q : WithTop ℕ} (hq : 1 ≤ q) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : matrixLpOpNorm q A = matrixLpDualOpNorm q Aᵀ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ((unitBall_nonempty q n).image _) ?_; rintro _ ⟨x, hx, rfl⟩
    have : Fact (1 ≤ lpExponent q) := ⟨one_le_lpExponent hq⟩
    have hq0 : q ≠ 0 := lpExponent_ne_zero hq
    obtain ⟨g, hgNorm, hgVal⟩ := exists_dual_vector'' ℝ (WithLp.toLp (lpExponent q) (A *ᵥ x))
    have hgVal' : g (WithLp.toLp (lpExponent q) (A *ᵥ x)) =
        ‖WithLp.toLp (lpExponent q) (A *ᵥ x)‖ := by simpa using hgVal
    let y : Fin m → ℝ := fun i ↦ g (PiLp.single (lpExponent q) i (1 : ℝ))
    have hy_eval (z : Fin m → ℝ) : z ⬝ᵥ y = g (WithLp.toLp (lpExponent q) z) := by
      rw [toLp_eq_sum_single (lpExponent q) z, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    have hy_dual : lpDualNorm q y ≤ 1 := by
      rw [lpDualNorm_le_one_iff hq]; intro w hw; rw [hy_eval w]
      calc g (WithLp.toLp (lpExponent q) w) ≤ ‖g (WithLp.toLp (lpExponent q) w)‖ := le_abs_self _
        _ ≤ ‖g‖ * ‖WithLp.toLp (lpExponent q) w‖ := g.le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hgNorm (by simpa [lpNorm_def, ite_eq_right hq0] using hw)
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hAx : lpNorm q (A *ᵥ x) = x ⬝ᵥ (Aᵀ *ᵥ y) := by
      rw [lpNorm_def, ite_eq_right hq0, ← hgVal', ← hy_eval, dotProduct_comm, dotProduct_mulVec,
        ← mulVec_transpose, dotProduct_comm]
    calc lpNorm q (A *ᵥ x) = x ⬝ᵥ (Aᵀ *ᵥ y) := hAx
      _ ≤ lpNorm q x * lpDualNorm q (Aᵀ *ᵥ y) := dotProduct_le_lpNorm_mul_lpDualNorm hq _ _
      _ ≤ 1 * lpDualNorm q (Aᵀ *ᵥ y) := mul_le_mul_of_nonneg_right hx (lpDualNorm_nonneg hq _)
      _ = lpDualNorm q (Aᵀ *ᵥ y) := one_mul _
      _ ≤ matrixLpDualOpNorm q Aᵀ :=
        le_csSup (bddAbove_matrixLpDualOpNorm_set hq Aᵀ) ⟨y, hy_dual, rfl⟩
  · refine csSup_le ⟨0, 0,
      by change lpDualNorm q 0 ≤ 1; rw [lpDualNorm_zero q hq]; exact zero_le_one,
      by dsimp only; rw [Matrix.mulVec_zero, lpDualNorm_zero q hq]⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; rw [lpDualNorm_le_iff hq (matrixLpOpNorm_nonneg hq A)]; intro x hx
    have htrans : x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
      rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
    calc x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := htrans
      _ ≤ lpNorm q (A *ᵥ x) * lpDualNorm q y := dotProduct_le_lpNorm_mul_lpDualNorm hq _ _
      _ ≤ lpNorm q (A *ᵥ x) * 1 := mul_le_mul_of_nonneg_left hy (lpNorm_nonneg q _)
      _ = lpNorm q (A *ᵥ x) := mul_one _
      _ ≤ matrixLpOpNorm q A := le_csSup (bddAbove_matrixLpOpNorm_set hq A) ⟨x, hx, rfl⟩

end MatrixOpNorm

/-! ### $L_q$ Perturbation Balls and Semialgebraicity -/

section LpBall

/-- The closed $L_q$ ball centered at `x₀` with radius `ε`. -/
def lpBall (q : WithTop ℕ) {n : ℕ} (x₀ : Fin n → ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | lpNorm q (x - x₀) ≤ ε}
/-- Definitional expansion of `MonDEQ.lpBall`. -/
lemma lpBall_def (q : WithTop ℕ) {n : ℕ} (x₀ : Fin n → ℝ) (ε : ℝ) :
    lpBall q x₀ ε = {x | lpNorm q (x - x₀) ≤ ε} := rfl
@[simp, grind =]
theorem mem_lpBall_iff (q : WithTop ℕ) {n : ℕ} {x x₀ : Fin n → ℝ} {ε : ℝ} :
    x ∈ lpBall q x₀ ε ↔ lpNorm q (x - x₀) ≤ ε := Iff.rfl
/-- Center membership `x₀ ∈ lpBall q x₀ ε` when `0 ≤ ε`. -/
theorem mem_lpBall_self (q : WithTop ℕ) {n : ℕ} (x₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    x₀ ∈ lpBall q x₀ ε := by simpa [mem_lpBall_iff] using hε
/-- Convexity of the closed $L_q$ ball for `1 ≤ q`. -/
theorem convex_lpBall {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (x₀ : Fin n → ℝ) (ε : ℝ) :
    Convex ℝ (lpBall q x₀ ε) := by
  intro x hx y hy a b ha hb hab; rw [mem_lpBall_iff] at hx hy ⊢
  have hsplit : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    ext i
    calc a * x i + b * y i - x₀ i = a * x i + b * y i - (a + b) * x₀ i := by rw [hab, one_mul]
      _ = a * (x i - x₀ i) + b * (y i - x₀ i) := by ring
  rw [hsplit]
  calc lpNorm q (a • (x - x₀) + b • (y - x₀))
      ≤ lpNorm q (a • (x - x₀)) + lpNorm q (b • (y - x₀)) := lpNorm_add_le hq _ _
    _ = a * lpNorm q (x - x₀) + b * lpNorm q (y - x₀) := by
      rw [lpNorm_smul, lpNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ε + b * ε := by gcongr
    _ = ε := by rw [← add_mul, hab, one_mul]
/-- Compactness of the closed $L_q$ ball in `Fin n → ℝ` for `1 ≤ q`. -/
theorem isCompact_lpBall {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (x₀ : Fin n → ℝ) (ε : ℝ) :
    IsCompact (lpBall q x₀ ε) := by
  have hclosed : IsClosed (lpBall q x₀ ε) :=
    isClosed_le ((continuous_lpNorm q).comp (continuous_id.sub continuous_const)) continuous_const
  have hsub : lpBall q x₀ ε ⊆ Metric.closedBall x₀ ε := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, ← lpNorm_top]
    exact (lpNorm_top_le_lpNorm hq (x - x₀)).trans ((mem_lpBall_iff q).mp hx)
  exact (isCompact_closedBall x₀ ε).of_isClosed_subset hclosed hsub
/-- Polynomial characterization of the $L_2$ perturbation ball when `0 ≤ ε`. -/
theorem lpBall_two_iff {n : ℕ} {x x₀ : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    x ∈ lpBall 2 x₀ ε ↔ ∑ i : Fin n, (x i - x₀ i) ^ 2 ≤ ε ^ 2 := by
  rw [mem_lpBall_iff, lpNorm_two, Real.sqrt_le_iff]; simp [hε]
/-- Polynomial characterization of the $L_\infty$ perturbation ball when `0 ≤ ε`. -/
theorem lpBall_top_iff {n : ℕ} {x x₀ : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    x ∈ lpBall ⊤ x₀ ε ↔ ∀ i : Fin n, (x i - x₀ i) ^ 2 ≤ ε ^ 2 := by
  rw [mem_lpBall_iff, lpNorm_top, pi_norm_le_iff_of_nonneg hε]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, ← abs_of_nonneg hε, sq_le_sq]; simp [abs_of_nonneg hε]
/-- Polynomial characterization of even-$L_k$ perturbation balls (`1 ≤ k`, `0 ≤ ε`). -/
theorem lpBall_even_iff {k n : ℕ} (hk : Even k) (hk1 : 1 ≤ k) {x x₀ : Fin n → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) : x ∈ lpBall k x₀ ε ↔ ∑ i : Fin n, (x i - x₀ i) ^ k ≤ ε ^ k := by
  rw [mem_lpBall_iff, lpNorm_nat_eq_sum (Nat.ne_of_gt hk1)]
  have heq : ∑ i : Fin n, |(x - x₀) i| ^ k = ∑ i : Fin n, (x i - x₀ i) ^ k :=
    Finset.sum_congr rfl fun i _ ↦ hk.pow_abs _
  rw [heq, one_div, Real.rpow_inv_le_iff_of_pos
    (heq ▸ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _) hε
    (Nat.cast_pos.mpr hk1), Real.rpow_natCast]
/-- Every closed $L_q$ perturbation ball (`1 ≤ q`) is semialgebraic. -/
theorem isSemialgebraic_lpBall {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (x₀ : Fin n → ℝ) (ε : ℝ) :
    TauCeti.IsSemialgebraic (lpBall q x₀ ε) := by
  by_cases hε : ε < 0
  · have hempty : lpBall q x₀ ε = ∅ := by
      ext x; simp only [mem_lpBall_iff, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hε (lpNorm_nonneg q _)
    exact hempty ▸ TauCeti.isSemialgebraic_empty
  · have hε0 : 0 ≤ ε := le_of_not_gt hε
    rcases eq_or_ne q ⊤ with rfl | hqtop
    · have heq : lpBall ⊤ x₀ ε = ⋂ i : Fin n,
          {x : Fin n → ℝ | MvPolynomial.eval x ((X i - C (x₀ i)) ^ 2 - C (ε ^ 2)) ≤ 0} := by
        ext x; simp [lpBall_top_iff hε0]
      exact heq ▸ TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_nonpos _
    · obtain ⟨k, hkq⟩ := WithTop.ne_top_iff_exists.mp hqtop; subst hkq
      have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp hq
      let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
      have heq : lpBall (WithTop.some k) x₀ ε = ⋃ (s : Fin n → Bool),
          (⋂ i : Fin n, {x : Fin n → ℝ |
            0 ≤ MvPolynomial.eval x (C (sgn (s i)) * (X i - C (x₀ i)))}) ∩
          {x : Fin n → ℝ | MvPolynomial.eval x
            ((∑ i : Fin n, (C (sgn (s i)) * (X i - C (x₀ i))) ^ k) - C (ε ^ k)) ≤ 0} := by
        ext x
        rw [mem_lpBall_iff, show (WithTop.some k : WithTop ℕ) = (k : WithTop ℕ) from rfl,
          lpNorm_nat_eq_sum (Nat.ne_of_gt hk1), one_div,
          Real.rpow_inv_le_iff_of_pos (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
            hε0 (Nat.cast_pos.mpr hk1), Real.rpow_natCast]
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          map_sub, map_sum, map_pow, map_mul, eval_C, eval_X, sub_nonpos]
        refine ⟨fun hx ↦ ⟨fun i ↦ decide (0 ≤ x i - x₀ i), fun i ↦ ?_, ?_⟩, ?_⟩
        · by_cases hi : 0 ≤ x i - x₀ i <;> simp [sgn, hi]; linarith
        · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hx
          by_cases hi : 0 ≤ x i - x₀ i
          · simp [sgn, hi, abs_of_nonneg hi]
          · simp [sgn, hi, abs_of_neg (lt_of_not_ge hi)]
        · rintro ⟨s, hs, hsum⟩; refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hsum
          have hi := hs i
          cases hsi : s i <;> simp only [sgn, hsi, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
            one_mul] at hi ⊢
          · rw [Pi.sub_apply, abs_of_nonpos (by linarith)]
          · rw [Pi.sub_apply, abs_of_nonneg hi]
      rw [heq]
      exact TauCeti.IsSemialgebraic.iUnion fun _ ↦ (TauCeti.IsSemialgebraic.iInter fun _ ↦
        TauCeti.isSemialgebraic_eval_nonneg _).inter (TauCeti.isSemialgebraic_eval_nonpos _)

end LpBall

/-! ### ReLU Semialgebraicity and MonDEQ Structure -/

section ReLU

/-- The scalar rectified linear unit activation $\mathrm{ReLU}(x) = \max(0, x)$. -/
def relu (x : ℝ) : ℝ := max 0 x
/-- Definitional expansion of `MonDEQ.relu`. -/
lemma relu_def (x : ℝ) : relu x = max 0 x := rfl
@[simp] theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x
/-- Every real number is bounded above by its ReLU activation. -/
theorem le_relu (x : ℝ) : x ≤ relu x := le_max_right 0 x
/-- Polynomial complementarity characterization of scalar ReLU. -/
theorem relu_eq_iff_poly (x y : ℝ) : y = relu x ↔ y * (y - x) = 0 ∧ x ≤ y ∧ 0 ≤ y := by
  constructor
  · rintro rfl; refine ⟨?_, le_relu x, relu_nonneg x⟩
    rcases le_total x 0 with hx | hx
    · simp [relu_def, hx]
    · simp [relu_def, hx]
  · rintro ⟨hmul, hxy, hy⟩
    rcases mul_eq_zero.mp hmul with rfl | hsub
    · exact (max_eq_left hxy).symm
    · have hx : x = y := (sub_eq_zero.mp hsub).symm; subst hx; exact (max_eq_right hy).symm
/-- Firm nonexpansiveness of scalar ReLU. -/
theorem relu_firmly_nonexpansive (a b : ℝ) :
    (relu a - relu b) ^ 2 ≤ (relu a - relu b) * (a - b) := by
  have ha := (relu_eq_iff_poly a (relu a)).mp rfl
  have hb := (relu_eq_iff_poly b (relu b)).mp rfl
  have h1 : 0 ≤ relu a * (relu b - b) := mul_nonneg ha.2.2 (sub_nonneg.mpr hb.2.1)
  have h2 : 0 ≤ relu b * (relu a - a) := mul_nonneg hb.2.2 (sub_nonneg.mpr ha.2.1)
  nlinarith [ha.1, hb.1]
/-- Coordinatewise $\mathrm{ReLU}$ activation on `Fin n → ℝ`. -/
def reluVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ relu (x i)
/-- Definitional expansion of `MonDEQ.reluVec`. -/
lemma reluVec_def {n : ℕ} (x : Fin n → ℝ) : reluVec x = fun i ↦ relu (x i) := rfl
@[simp, grind =]
lemma reluVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : reluVec x i = relu (x i) := rfl
/-- Vector complementarity characterization of coordinatewise ReLU. -/
theorem reluVec_eq_iff_poly {n : ℕ} (x y : Fin n → ℝ) :
    y = reluVec x ↔ y * (y - x) = 0 ∧ x ≤ y ∧ 0 ≤ y := by
  simp only [funext_iff, Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, Pi.le_def, reluVec_apply,
    relu_eq_iff_poly]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩,
    fun ⟨h1, h2, h3⟩ i ↦ ⟨h1 i, h2 i, h3 i⟩⟩
/-- Firm nonexpansiveness of `reluVec` with respect to the standard Euclidean inner product. -/
theorem reluVec_firmly_nonexpansive {n : ℕ} (a b : Fin n → ℝ) :
    (reluVec a - reluVec b) ⬝ᵥ (reluVec a - reluVec b) ≤ (reluVec a - reluVec b) ⬝ᵥ (a - b) :=
  Finset.sum_le_sum fun i _ ↦ by simpa [sq] using relu_firmly_nonexpansive (a i) (b i)
/-- Nonexpansiveness of `reluVec` in `lpNorm q` for every `1 ≤ q`. -/
theorem lpNorm_reluVec_sub_le {q : WithTop ℕ} (hq : 1 ≤ q) {n : ℕ} (a b : Fin n → ℝ) :
    lpNorm q (reluVec a - reluVec b) ≤ lpNorm q (a - b) := by
  rw [lpNorm_def, ite_eq_right (lpExponent_ne_zero hq), lpNorm_def,
    ite_eq_right (lpExponent_ne_zero hq)]
  refine PiLp.norm_mono fun i ↦ ?_
  simp only [Pi.sub_apply, reluVec_apply, relu_def, Real.norm_eq_abs]
  rw [max_comm 0 (a i), max_comm 0 (b i)]
  exact abs_max_sub_max_le_abs (a i) (b i) 0

end ReLU

end MonDEQ

/-- Parameter data of a fully-connected ReLU deep equilibrium network with `p₀` input neurons,
`p` implicit hidden neurons, `K` output labels, and candidate monotonicity parameter `m`. -/
@[ext]
structure ReLUDEQ (p₀ p K : ℕ) where
  /-- Implicit-layer feedback weight matrix `W ∈ ℝ^{p × p}`. -/
  W : Matrix (Fin p) (Fin p) ℝ
  /-- Input-to-hidden weight matrix `U ∈ ℝ^{p × p₀}`. -/
  U : Matrix (Fin p) (Fin p₀) ℝ
  /-- Implicit-layer bias vector `u ∈ ℝ^p`. -/
  u : Fin p → ℝ
  /-- Output readout matrix `C ∈ ℝ^{K × p}`. -/
  C : Matrix (Fin K) (Fin p) ℝ
  /-- Output bias vector `c ∈ ℝ^K`. -/
  c : Fin K → ℝ
  /-- Candidate strong monotonicity constant `m`. -/
  m : ℝ

namespace ReLUDEQ

/-- Strong monotonicity predicate `0 < N.m` and `N.m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (1 - N.W) *ᵥ z` for all
`z : Fin p → ℝ`. -/
def IsStronglyMonotone {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) : Prop :=
  0 < N.m ∧ ∀ z : Fin p → ℝ, N.m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (1 - N.W) *ᵥ z
/-- Definitional expansion of `ReLUDEQ.IsStronglyMonotone`. -/
lemma isStronglyMonotone_def {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) :
    N.IsStronglyMonotone ↔ 0 < N.m ∧ ∀ z : Fin p → ℝ, N.m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (1 - N.W) *ᵥ z :=
  Iff.rfl
@[simp, grind =]
theorem isStronglyMonotone_iff {p₀ p K : ℕ} {N : ReLUDEQ p₀ p K} :
    N.IsStronglyMonotone ↔ 0 < N.m ∧ ∀ z : Fin p → ℝ, N.m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (1 - N.W) *ᵥ z :=
  Iff.rfl

end ReLUDEQ

/-- A fully-connected ReLU monotone operator deep equilibrium network (`monDEQ`), packaged as a
`Subtype` of strongly monotone `ReLUDEQ` parameter tuples. -/
def MonDEQ (p₀ p K : ℕ) : Type := { N : ReLUDEQ p₀ p K // N.IsStronglyMonotone }

namespace MonDEQ

/-- Definitional subtype expansion of `MonDEQ`. -/
lemma monDEQ_def (p₀ p K : ℕ) :
    MonDEQ p₀ p K = { N : ReLUDEQ p₀ p K // N.IsStronglyMonotone } := rfl

section StructAPI

/-- Construct a `MonDEQ p₀ p K` from a `ReLUDEQ` tuple and a strong monotonicity proof. -/
def ofReLUDEQ {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) (h : N.IsStronglyMonotone) : MonDEQ p₀ p K :=
  ⟨N, h⟩
/-- Definitional expansion of `MonDEQ.ofReLUDEQ`. -/
lemma ofReLUDEQ_def {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) (h : N.IsStronglyMonotone) :
    ofReLUDEQ N h = ⟨N, h⟩ := rfl
/-- Construct a `MonDEQ p₀ p K` from weight matrices, biases, and a strong monotonicity proof. -/
def mk {p₀ p K : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (U : Matrix (Fin p) (Fin p₀) ℝ)
    (u : Fin p → ℝ) (C : Matrix (Fin K) (Fin p) ℝ) (c : Fin K → ℝ) (m : ℝ) (m_pos : 0 < m)
    (stronglyMonotone : ∀ z : Fin p → ℝ, m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (1 - W) *ᵥ z) : MonDEQ p₀ p K :=
  ⟨⟨W, U, u, C, c, m⟩, ⟨m_pos, stronglyMonotone⟩⟩
/-- Underlying `ReLUDEQ` parameter tuple of a `MonDEQ`. -/
def toReLUDEQ {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : ReLUDEQ p₀ p K := N.1
/-- Definitional expansion of `MonDEQ.toReLUDEQ`. -/
lemma toReLUDEQ_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : N.toReLUDEQ = N.1 := rfl
/-- Implicit-layer feedback weight matrix `W ∈ ℝ^{p × p}`. -/
def W {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : Matrix (Fin p) (Fin p) ℝ := N.1.W
/-- Definitional expansion of `MonDEQ.W`. -/
lemma W_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : N.W = N.1.W := rfl
/-- Input-to-hidden weight matrix `U ∈ ℝ^{p × p₀}`. -/
def U {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : Matrix (Fin p) (Fin p₀) ℝ := N.1.U
/-- Definitional expansion of `MonDEQ.U`. -/
lemma U_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : N.U = N.1.U := rfl
/-- Implicit-layer bias vector `u ∈ ℝ^p`. -/
def u {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : Fin p → ℝ := N.1.u
/-- Definitional expansion of `MonDEQ.u`. -/
lemma u_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : N.u = N.1.u := rfl
/-- Output readout matrix `C ∈ ℝ^{K × p}`. -/
def C {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : Matrix (Fin K) (Fin p) ℝ := N.1.C
/-- Definitional expansion of `MonDEQ.C`. -/
lemma C_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : N.C = N.1.C := rfl
/-- Output bias vector `c ∈ ℝ^K`. -/
def c {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : Fin K → ℝ := N.1.c
/-- Definitional expansion of `MonDEQ.c`. -/
lemma c_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : N.c = N.1.c := rfl
/-- Strong monotonicity constant `m > 0`. -/
def m {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : ℝ := N.1.m
/-- Definitional expansion of `MonDEQ.m`. -/
lemma m_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : N.m = N.1.m := rfl
/-- Positivity of the monotonicity constant `N.m`. -/
theorem m_pos {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : 0 < N.m := N.2.1
/-- Strong monotonicity of `1 - N.W`: `N.m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (1 - N.W) *ᵥ z` for all `z`. -/
theorem stronglyMonotone {p₀ p K : ℕ} (N : MonDEQ p₀ p K) :
    ∀ z : Fin p → ℝ, N.m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (1 - N.W) *ᵥ z := N.2.2

@[simp, grind =] lemma toReLUDEQ_ofReLUDEQ {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K)
    (h : N.IsStronglyMonotone) : (ofReLUDEQ N h).toReLUDEQ = N := rfl
@[simp, grind =] lemma ofReLUDEQ_W {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) (h : N.IsStronglyMonotone) :
    (ofReLUDEQ N h).W = N.W := rfl
@[simp, grind =] lemma ofReLUDEQ_U {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) (h : N.IsStronglyMonotone) :
    (ofReLUDEQ N h).U = N.U := rfl
@[simp, grind =] lemma ofReLUDEQ_u {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) (h : N.IsStronglyMonotone) :
    (ofReLUDEQ N h).u = N.u := rfl
@[simp, grind =] lemma ofReLUDEQ_C {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) (h : N.IsStronglyMonotone) :
    (ofReLUDEQ N h).C = N.C := rfl
@[simp, grind =] lemma ofReLUDEQ_c {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) (h : N.IsStronglyMonotone) :
    (ofReLUDEQ N h).c = N.c := rfl
@[simp, grind =] lemma ofReLUDEQ_m {p₀ p K : ℕ} (N : ReLUDEQ p₀ p K) (h : N.IsStronglyMonotone) :
    (ofReLUDEQ N h).m = N.m := rfl
@[simp, grind =] lemma mk_W {p₀ p K : ℕ} (W U u C c m hm hs) :
    (MonDEQ.mk (p₀ := p₀) (p := p) (K := K) W U u C c m hm hs).W = W := rfl
@[simp, grind =] lemma mk_U {p₀ p K : ℕ} (W U u C c m hm hs) :
    (MonDEQ.mk (p₀ := p₀) (p := p) (K := K) W U u C c m hm hs).U = U := rfl
@[simp, grind =] lemma mk_u {p₀ p K : ℕ} (W U u C c m hm hs) :
    (MonDEQ.mk (p₀ := p₀) (p := p) (K := K) W U u C c m hm hs).u = u := rfl
@[simp, grind =] lemma mk_C {p₀ p K : ℕ} (W U u C c m hm hs) :
    (MonDEQ.mk (p₀ := p₀) (p := p) (K := K) W U u C c m hm hs).C = C := rfl
@[simp, grind =] lemma mk_c {p₀ p K : ℕ} (W U u C c m hm hs) :
    (MonDEQ.mk (p₀ := p₀) (p := p) (K := K) W U u C c m hm hs).c = c := rfl
@[simp, grind =] lemma mk_m {p₀ p K : ℕ} (W U u C c m hm hs) :
    (MonDEQ.mk (p₀ := p₀) (p := p) (K := K) W U u C c m hm hs).m = m := rfl

/-- Extensionality for `MonDEQ`: equality holds iff all parameter fields coincide. -/
@[ext]
theorem ext {p₀ p K : ℕ} {N₁ N₂ : MonDEQ p₀ p K} (hW : N₁.W = N₂.W) (hU : N₁.U = N₂.U)
    (hu : N₁.u = N₂.u) (hC : N₁.C = N₂.C) (hc : N₁.c = N₂.c) (hm : N₁.m = N₂.m) : N₁ = N₂ :=
  Subtype.ext (ReLUDEQ.ext hW hU hu hC hc hm)

end StructAPI

section MonotoneEquiv

/-- Equivalence between coordinatewise strong monotonicity and its Euclidean-space inner-product
formulation. -/
theorem stronglyMonotone_euclidean_iff {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (m : ℝ) :
    (∀ z : Fin p → ℝ, m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (1 - W) *ᵥ z) ↔
      ∀ z : EuclideanSpace ℝ (Fin p), m * ‖z‖ ^ 2 ≤ ⟪z, (1 - W).toEuclideanLin z⟫_ℝ := by
  constructor
  · intro h z; rw [Matrix.inner_toEuclideanLin_eq_dotProduct, EuclideanSpace.norm_sq_eq]
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using h z.ofLp
  · intro h z; have hz := h (WithLp.toLp 2 z)
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct, EuclideanSpace.norm_sq_eq] at hz
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hz
/-- Equivalence between strong monotonicity of `1 - W` and the symmetrized Loewner inequality
`m • 1 ≤ (1 / 2) • ((1 - W) + (1 - W)ᵀ)`. -/
theorem stronglyMonotone_loewner_iff {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ) (m : ℝ) :
    (∀ z : Fin p → ℝ, m * (z ⬝ᵥ z) ≤ z ⬝ᵥ (1 - W) *ᵥ z) ↔
      m • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ (1 / 2 : ℝ) • ((1 - W) + (1 - W)ᵀ) := by
  let M : Matrix (Fin p) (Fin p) ℝ := (1 / 2 : ℝ) • ((1 - W) + (1 - W)ᵀ) - m • 1
  have hsymm : M.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij, eq_comm]; ring
  have hquad (z : Fin p → ℝ) : star z ⬝ᵥ M *ᵥ z = z ⬝ᵥ (1 - W) *ᵥ z - m * (z ⬝ᵥ z) := by
    have htrans : z ⬝ᵥ (1 - W)ᵀ *ᵥ z = z ⬝ᵥ (1 - W) *ᵥ z := by
      rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
    simp only [M, star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      add_mulVec, dotProduct_add, one_mulVec, smul_eq_mul, htrans]; ring
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨hsymm, fun z ↦ ?_⟩, fun ⟨_, h⟩ z ↦ ?_⟩
  · change 0 ≤ star z ⬝ᵥ M *ᵥ z; rw [hquad z, sub_nonneg]; exact h z
  · have hz := h z; change 0 ≤ star z ⬝ᵥ M *ᵥ z at hz; rw [hquad z, sub_nonneg] at hz; exact hz

end MonotoneEquiv

/-! ### Fixed-Point Existence, Hidden Map, and Output Evaluation -/

section FixedPoint

/-- Existence and uniqueness of the implicit-layer fixed point for any `MonDEQ` and input `x`. -/
theorem existsUnique_fixedPoint {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x : Fin p₀ → ℝ) :
    ∃! z : Fin p → ℝ, z = reluVec (N.W *ᵥ z + N.U *ᵥ x + N.u) := by
  let A := (1 - N.W).toEuclideanLin.toContinuousLinearMap
  let D : ℝ := ‖A‖ ^ 2 + N.m ^ 2 + 1
  have hDpos : 0 < D := by positivity
  let α : ℝ := N.m / D
  have hαpos : 0 < α := div_pos N.m_pos hDpos
  let T : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ WithLp.toLp 2 (reluVec ((1 - α) • z.ofLp + α • (N.W *ᵥ z.ofLp + N.U *ᵥ x + N.u)))
  let csq : ℝ := 1 - N.m ^ 2 / D
  have hcsq_pos : 0 < csq := by
    have hlt : N.m ^ 2 / D < 1 := (div_lt_one hDpos).mpr (by nlinarith [sq_nonneg ‖A‖])
    linarith
  let κ : ℝ≥0 := ⟨Real.sqrt csq, Real.sqrt_nonneg _⟩
  have hκ_lt : κ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]; change Real.sqrt csq < 1
    rw [Real.sqrt_lt' one_pos, one_pow]; linarith [div_pos (sq_pos_of_pos N.m_pos) hDpos]
  have hcontract : ContractingWith κ T := by
    refine ⟨hκ_lt, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    let y₁ : Fin p → ℝ := (1 - α) • z₁.ofLp + α • (N.W *ᵥ z₁.ofLp + N.U *ᵥ x + N.u)
    let y₂ : Fin p → ℝ := (1 - α) • z₂.ofLp + α • (N.W *ᵥ z₂.ofLp + N.U *ᵥ x + N.u)
    have hdiff_y : WithLp.toLp 2 (y₁ - y₂) = (z₁ - z₂) - α • A (z₁ - z₂) := by
      ext i; have hAi : A (z₁ - z₂) i = ((1 - N.W) *ᵥ (z₁.ofLp - z₂.ofLp)) i := rfl
      simp only [y₁, y₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply,
        PiLp.smul_apply, hAi, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]; ring
    have hmon : N.m * ‖z₁ - z₂‖ ^ 2 ≤ ⟪z₁ - z₂, A (z₁ - z₂)⟫_ℝ :=
      (stronglyMonotone_euclidean_iff N.W N.m).mp N.stronglyMonotone (z₁ - z₂)
    have hAnorm_sq : ‖A (z₁ - z₂)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
      have h := A.le_opNorm (z₁ - z₂)
      nlinarith [norm_nonneg (A (z₁ - z₂)), norm_nonneg A, norm_nonneg (z₁ - z₂)]
    have hquad_bound : 1 - 2 * α * N.m + α ^ 2 * ‖A‖ ^ 2 ≤ csq := by
      have hid : csq - (1 - 2 * α * N.m + α ^ 2 * ‖A‖ ^ 2) =
          N.m ^ 2 * (N.m ^ 2 + 1) / D ^ 2 := by dsimp [csq, α, D]; field_simp [hDpos.ne']; ring
      linarith [show 0 ≤ N.m ^ 2 * (N.m ^ 2 + 1) / D ^ 2 by positivity]
    have hnorm_sq : lpNorm 2 (y₁ - y₂) ^ 2 ≤ (κ * dist z₁ z₂) ^ 2 := by
      rw [lpNorm_two_eq_euclidean (WithLp.toLp 2 (y₁ - y₂)), hdiff_y, norm_sub_sq_real, norm_smul,
        real_inner_smul_right, Real.norm_eq_abs, abs_of_pos hαpos, mul_pow, dist_eq_norm]
      calc ‖z₁ - z₂‖ ^ 2 - 2 * (α * ⟪z₁ - z₂, A (z₁ - z₂)⟫_ℝ) + α ^ 2 * ‖A (z₁ - z₂)‖ ^ 2
          ≤ ‖z₁ - z₂‖ ^ 2 - 2 * (α * (N.m * ‖z₁ - z₂‖ ^ 2)) +
              α ^ 2 * (‖A‖ ^ 2 * ‖z₁ - z₂‖ ^ 2) := by gcongr
        _ = (1 - 2 * α * N.m + α ^ 2 * ‖A‖ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by ring
        _ ≤ csq * ‖z₁ - z₂‖ ^ 2 := mul_le_mul_of_nonneg_right hquad_bound (sq_nonneg _)
        _ = (κ * ‖z₁ - z₂‖) ^ 2 := by
          rw [mul_pow, show (κ : ℝ) ^ 2 = csq from Real.sq_sqrt hcsq_pos.le]
    have hrelu : dist (T z₁) (T z₂) ≤ lpNorm 2 (y₁ - y₂) := by
      rw [dist_eq_norm, ← lpNorm_two_eq_euclidean (T z₁ - T z₂)]
      exact lpNorm_reluVec_sub_le (by decide : (1 : WithTop ℕ) ≤ 2) y₁ y₂
    exact hrelu.trans ((sq_le_sq₀ (lpNorm_nonneg 2 _) (mul_nonneg κ.coe_nonneg dist_nonneg)).mp
      hnorm_sq)
  have hT_iff (z : Fin p → ℝ) :
      z = reluVec (N.W *ᵥ z + N.U *ᵥ x + N.u) ↔ T (WithLp.toLp 2 z) = WithLp.toLp 2 z := by
    have hv_sub (i : Fin p) :
        z i - ((1 - α) • z + α • (N.W *ᵥ z + N.U *ᵥ x + N.u)) i =
          α * (z i - (N.W *ᵥ z + N.U *ᵥ x + N.u) i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hv_mul (i : Fin p) :
        z i * (z i - ((1 - α) • z + α • (N.W *ᵥ z + N.U *ᵥ x + N.u)) i) =
          α * (z i * (z i - (N.W *ᵥ z + N.U *ᵥ x + N.u) i)) := by rw [hv_sub i]; ring
    have hv_le (i : Fin p) :
        ((1 - α) • z + α • (N.W *ᵥ z + N.U *ᵥ x + N.u)) i ≤ z i ↔
          (N.W *ᵥ z + N.U *ᵥ x + N.u) i ≤ z i := by
      rw [← sub_nonneg, hv_sub i, mul_nonneg_iff_of_pos_left hαpos, sub_nonneg]
    conv_lhs => rw [reluVec_eq_iff_poly]
    conv_rhs => rw [WithLp.ext_iff, eq_comm]; simp only [T]; rw [reluVec_eq_iff_poly]
    simp only [funext_iff, Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, Pi.le_def, hv_mul, hv_le,
      mul_eq_zero, hαpos.ne', false_or]
  refine ⟨(hcontract.fixedPoint T).ofLp, (hT_iff _).mpr ?_, fun z hz ↦ ?_⟩
  · simp only [WithLp.toLp_ofLp]; exact hcontract.fixedPoint_isFixedPt
  · exact congrArg WithLp.ofLp (hcontract.fixedPoint_unique ((hT_iff z).mp hz))

/-- The implicit-layer hidden representation `z(x) : Fin p → ℝ` of a `MonDEQ` at input `x`. -/
def hidden {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x : Fin p₀ → ℝ) : Fin p → ℝ :=
  (existsUnique_fixedPoint N x).exists.choose
/-- Definitional expansion of `MonDEQ.hidden`. -/
lemma hidden_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x : Fin p₀ → ℝ) :
    N.hidden x = (existsUnique_fixedPoint N x).exists.choose := rfl
/-- Fixed-point equation satisfied by `N.hidden x`. -/
theorem hidden_eq {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x : Fin p₀ → ℝ) :
    N.hidden x = reluVec (N.W *ᵥ N.hidden x + N.U *ᵥ x + N.u) :=
  (existsUnique_fixedPoint N x).exists.choose_spec
/-- Uniqueness characterization: any fixed point equals `N.hidden x`. -/
theorem eq_hidden_of_fixedPoint {p₀ p K : ℕ} (N : MonDEQ p₀ p K) {x : Fin p₀ → ℝ}
    {z : Fin p → ℝ} (hz : z = reluVec (N.W *ᵥ z + N.U *ᵥ x + N.u)) : z = N.hidden x :=
  (existsUnique_fixedPoint N x).unique hz (N.hidden_eq x)
/-- Semialgebraic fixed-point equivalence for `z = N.hidden x`. -/
theorem hidden_fixedPoint_iff_poly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x : Fin p₀ → ℝ)
    (z : Fin p → ℝ) :
    z = N.hidden x ↔
      z * (z - N.W *ᵥ z - N.U *ᵥ x - N.u) = 0 ∧ N.W *ᵥ z + N.U *ᵥ x + N.u ≤ z ∧ 0 ≤ z := by
  have hsub : z - N.W *ᵥ z - N.U *ᵥ x - N.u = z - (N.W *ᵥ z + N.U *ᵥ x + N.u) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [hsub, ← reluVec_eq_iff_poly]
  exact ⟨fun h ↦ h ▸ N.hidden_eq x, N.eq_hidden_of_fixedPoint⟩
/-- The evaluation map `F(x) = C *ᵥ z(x) + c` of a `MonDEQ` network. -/
def eval {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x : Fin p₀ → ℝ) : Fin K → ℝ :=
  N.C *ᵥ N.hidden x + N.c
/-- Definitional expansion of `MonDEQ.eval`. -/
lemma eval_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x : Fin p₀ → ℝ) :
    N.eval x = N.C *ᵥ N.hidden x + N.c := rfl
@[simp, grind =]
theorem eval_apply {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x : Fin p₀ → ℝ) (i : Fin K) :
    N.eval x i = (N.C *ᵥ N.hidden x) i + N.c i := rfl
/-- Output difference formula `N.eval x₁ - N.eval x₂ = N.C *ᵥ (N.hidden x₁ - N.hidden x₂)`. -/
theorem eval_sub_eq {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₁ x₂ : Fin p₀ → ℝ) :
    N.eval x₁ - N.eval x₂ = N.C *ᵥ (N.hidden x₁ - N.hidden x₂) := by
  ext i; simp [eval_apply, Matrix.mulVec_sub]

end FixedPoint

/-! ### Semialgebraicity of ReLU and MonDEQ Input–Output Maps -/

section Semialgebraic

/-- Coordinatewise ReLU is a semialgebraic map `(Fin n → ℝ) → (Fin n → ℝ)`. -/
theorem isSemialgebraicMap_reluVec {n : ℕ} : TauCeti.IsSemialgebraicMap (reluVec (n := n)) := by
  rw [TauCeti.isSemialgebraicMap_def]
  have heq : Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) ℝ ⁻¹' Set.univ.graphOn reluVec =
      (⋂ i : Fin n, {w : Fin n ⊕ Fin n → ℝ |
        MvPolynomial.eval w (X (.inr i) * (X (.inr i) - X (.inl i))) = 0}) ∩
      (⋂ i : Fin n, {w : Fin n ⊕ Fin n → ℝ |
        MvPolynomial.eval w (X (.inl i)) ≤ MvPolynomial.eval w (X (.inr i))}) ∩
      (⋂ i : Fin n, {w : Fin n ⊕ Fin n → ℝ | 0 ≤ MvPolynomial.eval w (X (.inr i))}) := by
    ext w
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn, Set.mem_inter_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iInter, Set.mem_iInter]
    have hrel := reluVec_eq_iff_poly (w ∘ Sum.inl) (w ∘ Sum.inr)
    simp only [Set.mem_univ, true_and, eq_comm (a := reluVec _), hrel, funext_iff, Pi.mul_apply,
      Pi.sub_apply, Pi.zero_apply, Pi.le_def, Function.comp_apply, Set.mem_ofPred_eq, map_mul,
      map_sub, eval_X, and_assoc]
  rw [heq]
  exact ((TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _).inter
    (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_le _ _)).inter
    (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_nonneg _)

private def affineLayerPoly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (i : Fin p) :
    MvPolynomial (Fin p₀ ⊕ Fin p) ℝ :=
  (∑ j : Fin p, MvPolynomial.C (N.W i j) * X (.inr j)) +
    (∑ j : Fin p₀, MvPolynomial.C (N.U i j) * X (.inl j)) + MvPolynomial.C (N.u i)

private lemma eval_affineLayerPoly {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (i : Fin p)
    (w : Fin p₀ ⊕ Fin p → ℝ) :
    MvPolynomial.eval w (affineLayerPoly N i) =
      (N.W *ᵥ (w ∘ Sum.inr) + N.U *ᵥ (w ∘ Sum.inl) + N.u) i := by
  simp [affineLayerPoly, Matrix.mulVec, dotProduct]

/-- The implicit hidden-state map `N.hidden` is semialgebraic. -/
theorem isSemialgebraicMap_hidden {p₀ p K : ℕ} (N : MonDEQ p₀ p K) :
    TauCeti.IsSemialgebraicMap N.hidden := by
  rw [TauCeti.isSemialgebraicMap_def]
  have heq : Equiv.sumArrowEquivProdArrow (Fin p₀) (Fin p) ℝ ⁻¹' Set.univ.graphOn N.hidden =
      (⋂ i : Fin p, {w : Fin p₀ ⊕ Fin p → ℝ |
        MvPolynomial.eval w (X (.inr i) * (X (.inr i) - affineLayerPoly N i)) = 0}) ∩
      (⋂ i : Fin p, {w : Fin p₀ ⊕ Fin p → ℝ |
        MvPolynomial.eval w (affineLayerPoly N i) ≤ MvPolynomial.eval w (X (.inr i))}) ∩
      (⋂ i : Fin p, {w : Fin p₀ ⊕ Fin p → ℝ | 0 ≤ MvPolynomial.eval w (X (.inr i))}) := by
    ext w; rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    have hfix := N.hidden_fixedPoint_iff_poly (w ∘ Sum.inl) (w ∘ Sum.inr)
    have hsub (i : Fin p) :
        w (.inr i) - (N.W *ᵥ (w ∘ Sum.inr)) i - (N.U *ᵥ (w ∘ Sum.inl)) i - N.u i =
          w (.inr i) - ((N.W *ᵥ (w ∘ Sum.inr)) i + (N.U *ᵥ (w ∘ Sum.inl)) i + N.u i) := by ring
    simp only [Set.mem_univ, true_and, eq_comm (a := N.hidden _), hfix, funext_iff, Pi.mul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Pi.le_def, Function.comp_apply, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, map_mul, map_sub, eval_X, eval_affineLayerPoly]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨fun i ↦ ?_, h2⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun i ↦ ?_, h2, h3⟩⟩
    · simpa [hsub i] using h1 i
    · simpa [← hsub i] using h1 i
  rw [heq]
  exact ((TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _).inter
    (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_le _ _)).inter
    (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_nonneg _)

/-- The input–output map `N.eval` of a `MonDEQ` is semialgebraic (via projection of `z`). -/
theorem isSemialgebraicMap_eval {p₀ p K : ℕ} (N : MonDEQ p₀ p K) :
    TauCeti.IsSemialgebraicMap N.eval := by
  rw [TauCeti.isSemialgebraicMap_def]
  let hiddenGraph : Set (Fin p₀ ⊕ Fin p → ℝ) :=
    Equiv.sumArrowEquivProdArrow (Fin p₀) (Fin p) ℝ ⁻¹' Set.univ.graphOn N.hidden
  have hHidden : TauCeti.IsSemialgebraic hiddenGraph :=
    TauCeti.isSemialgebraicMap_def.mp (isSemialgebraicMap_hidden N)
  let readoutSet : Set ((Fin p₀ ⊕ Fin K) ⊕ Fin p → ℝ) :=
    (hiddenGraph.preimage (fun q ↦ q ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) ∩
      ⋂ i : Fin K, {q : (Fin p₀ ⊕ Fin K) ⊕ Fin p → ℝ |
        MvPolynomial.eval q (X (.inl (.inr i)) -
          ((∑ j : Fin p, MvPolynomial.C (N.C i j) * X (.inr j)) + MvPolynomial.C (N.c i))) = 0}
  have hReadout : TauCeti.IsSemialgebraic readoutSet :=
    (hHidden.preimage_comp _).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _)
  convert hReadout.setOf_exists_sumElim using 1
  ext w; rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
  have hmem (z : Fin p → ℝ) :
      Sum.elim w z ∈ readoutSet ↔
        z = N.hidden (w ∘ Sum.inl) ∧ ∀ i : Fin K, w (.inr i) = (N.C *ᵥ z) i + N.c i := by
    have hcomp :
        Sum.elim w z ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr = Sum.elim (w ∘ Sum.inl) z := by
      ext (i | i) <;> rfl
    rw [Set.mem_inter_iff, Set.mem_preimage, hcomp,
      TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    simp only [Set.mem_univ, true_and, Sum.elim_comp_inl, Sum.elim_comp_inr, Set.mem_iInter,
      Set.mem_ofPred_eq, map_sub, map_add, map_sum, map_mul, eval_C, eval_X, Sum.elim_inl,
      Sum.elim_inr, sub_eq_zero, Matrix.mulVec, dotProduct]
    exact and_congr (by rw [eq_comm]) Iff.rfl
  simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, hmem]
  refine ⟨fun hw ↦ ⟨N.hidden (w ∘ Sum.inl), rfl, fun i ↦ ?_⟩, fun ⟨z, hz, hC⟩ ↦ ?_⟩
  · change (w ∘ Sum.inr) i = _; rw [← hw]; exact N.eval_apply _ i
  · ext i; rw [N.eval_apply, ← hz]; exact (hC i).symm

/-- The image `N.eval '' lpBall q x₀ ε` of any $L_q$ perturbation ball (`1 ≤ q`) is semialgebraic.
-/
theorem isSemialgebraic_eval_image_lpBall {p₀ p K : ℕ} (N : MonDEQ p₀ p K)
    {q : WithTop ℕ} (hq : 1 ≤ q) (x₀ : Fin p₀ → ℝ) (ε : ℝ) :
    TauCeti.IsSemialgebraic (N.eval '' lpBall q x₀ ε) :=
  (isSemialgebraicMap_eval N).isSemialgebraic_image (isSemialgebraic_lpBall hq x₀ ε)

end Semialgebraic

/-! ### Prediction Label, $\varepsilon$-Robustness, and Pabbaraju–Winston–Kolter Bounds -/

section Robustness

/-- Label `y₀` is the strict unique argmax prediction for score vector `scores`. -/
def IsStrictLabel {K : ℕ} (scores : Fin K → ℝ) (y₀ : Fin K) : Prop :=
  ∀ i : Fin K, i ≠ y₀ → scores i < scores y₀
/-- Definitional expansion of `MonDEQ.IsStrictLabel`. -/
lemma isStrictLabel_def {K : ℕ} (scores : Fin K → ℝ) (y₀ : Fin K) :
    IsStrictLabel scores y₀ ↔ ∀ i : Fin K, i ≠ y₀ → scores i < scores y₀ := Iff.rfl
@[simp, grind =]
theorem isStrictLabel_iff {K : ℕ} {scores : Fin K → ℝ} {y₀ : Fin K} :
    IsStrictLabel scores y₀ ↔ ∀ i : Fin K, i ≠ y₀ → scores i < scores y₀ := Iff.rfl
/-- `N` is $\varepsilon$-robust at `x₀` for `lpNorm q` with label `y₀`. -/
def IsEpsRobust {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ)
    (ε : ℝ) (y₀ : Fin K) : Prop :=
  ∀ x ∈ lpBall q x₀ ε, IsStrictLabel (N.eval x) y₀
/-- Definitional expansion of `MonDEQ.IsEpsRobust`. -/
lemma isEpsRobust_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ) (x₀ : Fin p₀ → ℝ)
    (ε : ℝ) (y₀ : Fin K) :
    IsEpsRobust N q x₀ ε y₀ ↔ ∀ x ∈ lpBall q x₀ ε, IsStrictLabel (N.eval x) y₀ := Iff.rfl
@[simp, grind =]
theorem isEpsRobust_iff {p₀ p K : ℕ} {N : MonDEQ p₀ p K} {q : WithTop ℕ} {x₀ : Fin p₀ → ℝ}
    {ε : ℝ} {y₀ : Fin K} :
    IsEpsRobust N q x₀ ε y₀ ↔ ∀ x ∈ lpBall q x₀ ε, IsStrictLabel (N.eval x) y₀ := Iff.rfl
/-- Score-gap characterization of $\varepsilon$-robustness: `N.eval x i - N.eval x y₀ < 0`. -/
theorem isEpsRobust_iff_score_gap {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    (x₀ : Fin p₀ → ℝ) (ε : ℝ) (y₀ : Fin K) :
    IsEpsRobust N q x₀ ε y₀ ↔
      ∀ x ∈ lpBall q x₀ ε, ∀ i : Fin K, i ≠ y₀ → N.eval x i - N.eval x y₀ < 0 := by
  simp only [isEpsRobust_iff, isStrictLabel_iff, sub_neg]
/-- An adversarial example in `lpBall q x₀ ε` with `N.eval x y₀ ≤ N.eval x i` refutes robustness.
-/
theorem not_isEpsRobust_of_adversarial {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    {x₀ x : Fin p₀ → ℝ} {ε : ℝ} {y₀ i : Fin K} (hx : x ∈ lpBall q x₀ ε) (hi : i ≠ y₀)
    (hadv : N.eval x y₀ ≤ N.eval x i) : ¬ IsEpsRobust N q x₀ ε y₀ :=
  fun hrob ↦ not_le_of_gt (hrob x hx i hi) hadv
/-- $\varepsilon$-robustness with `0 ≤ ε` implies strict classification at the center `x₀`. -/
theorem isStrictLabel_of_isEpsRobust {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ)
    {x₀ : Fin p₀ → ℝ} {ε : ℝ} {y₀ : Fin K} (hε : 0 ≤ ε) (hrob : IsEpsRobust N q x₀ ε y₀) :
    IsStrictLabel (N.eval x₀) y₀ :=
  hrob x₀ (mem_lpBall_self q x₀ hε)

end Robustness

section Lipschitz

/-- Pabbaraju–Winston–Kolter $L_2$ Lipschitz upper bound $\mathbf{UB}_{\mathbf{z}}^2$. -/
def ubZTwo {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : ℝ := matrixLpOpNorm 2 N.U / N.m
/-- Definitional expansion of `MonDEQ.ubZTwo`. -/
lemma ubZTwo_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) :
    N.ubZTwo = matrixLpOpNorm 2 N.U / N.m := rfl
/-- Pabbaraju–Winston–Kolter $L_\infty$ Lipschitz upper bound $\mathbf{UB}_{\mathbf{z}}^\infty$. -/
def ubZInfty {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : ℝ := Real.sqrt p₀ * N.ubZTwo
/-- Definitional expansion of `MonDEQ.ubZInfty`. -/
lemma ubZInfty_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) :
    N.ubZInfty = Real.sqrt p₀ * N.ubZTwo := rfl
/-- Global $L_q$ Lipschitz upper bound for `N.hidden`. -/
def ubZ {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ) : ℝ :=
  if q = 2 then N.ubZTwo else if q = ⊤ then N.ubZInfty else Real.sqrt p * N.ubZInfty
/-- Definitional expansion of `MonDEQ.ubZ`. -/
lemma ubZ_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ) :
    N.ubZ q =
      if q = 2 then N.ubZTwo else if q = ⊤ then N.ubZInfty else Real.sqrt p * N.ubZInfty := rfl
@[simp, grind =] lemma ubZ_two {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : N.ubZ 2 = N.ubZTwo := by
  simp [ubZ_def]
@[simp, grind =] lemma ubZ_top {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : N.ubZ ⊤ = N.ubZInfty := by
  simp [ubZ_def, (by decide : (⊤ : WithTop ℕ) ≠ 2)]
/-- Pabbaraju–Winston–Kolter output Lipschitz upper bound $\mathbf{UB}_F^q$. -/
def ubF {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ) : ℝ := matrixLpOpNorm q N.C * N.ubZ q
/-- Definitional expansion of `MonDEQ.ubF`. -/
lemma ubF_def {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ) :
    N.ubF q = matrixLpOpNorm q N.C * N.ubZ q := rfl
/-- Nonnegativity of `N.ubZTwo`. -/
theorem ubZTwo_nonneg {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : 0 ≤ N.ubZTwo :=
  div_nonneg (matrixLpOpNorm_nonneg (by decide : (1 : WithTop ℕ) ≤ 2) N.U) N.m_pos.le
/-- Nonnegativity of `N.ubZInfty`. -/
theorem ubZInfty_nonneg {p₀ p K : ℕ} (N : MonDEQ p₀ p K) : 0 ≤ N.ubZInfty :=
  mul_nonneg (Real.sqrt_nonneg _) N.ubZTwo_nonneg
/-- Nonnegativity of `N.ubZ q`. -/
theorem ubZ_nonneg {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (q : WithTop ℕ) : 0 ≤ N.ubZ q := by
  rw [ubZ_def]; split_ifs
  · exact N.ubZTwo_nonneg
  · exact N.ubZInfty_nonneg
  · exact mul_nonneg (Real.sqrt_nonneg _) N.ubZInfty_nonneg
/-- Nonnegativity of `N.ubF q` for `1 ≤ q`. -/
theorem ubF_nonneg {p₀ p K : ℕ} (N : MonDEQ p₀ p K) {q : WithTop ℕ} (hq : 1 ≤ q) : 0 ≤ N.ubF q :=
  mul_nonneg (matrixLpOpNorm_nonneg hq N.C) (N.ubZ_nonneg q)
/-- Pabbaraju–Winston–Kolter $L_2$ Lipschitz bound for the hidden state `N.hidden`. -/
theorem hidden_lipschitz_l2 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₁ x₂ : Fin p₀ → ℝ) :
    lpNorm 2 (N.hidden x₁ - N.hidden x₂) ≤ (matrixLpOpNorm 2 N.U / N.m) * lpNorm 2 (x₁ - x₂) := by
  let z₁ := N.hidden x₁; let z₂ := N.hidden x₂
  let a₁ := N.W *ᵥ z₁ + N.U *ᵥ x₁ + N.u; let a₂ := N.W *ᵥ z₂ + N.U *ᵥ x₂ + N.u
  have hfirm : (z₁ - z₂) ⬝ᵥ (z₁ - z₂) ≤ (z₁ - z₂) ⬝ᵥ (a₁ - a₂) := by
    have h := reluVec_firmly_nonexpansive a₁ a₂; rwa [← N.hidden_eq x₁, ← N.hidden_eq x₂] at h
  have ha_diff : a₁ - a₂ = N.W *ᵥ (z₁ - z₂) + N.U *ᵥ (x₁ - x₂) := by
    ext i; simp [a₁, a₂, Matrix.mulVec_sub]; ring
  have hdot_le : (z₁ - z₂) ⬝ᵥ (1 - N.W) *ᵥ (z₁ - z₂) ≤ (z₁ - z₂) ⬝ᵥ (N.U *ᵥ (x₁ - x₂)) := by
    rw [ha_diff, dotProduct_add] at hfirm
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; linarith
  have hnorm_sq : (z₁ - z₂) ⬝ᵥ (z₁ - z₂) = lpNorm 2 (z₁ - z₂) ^ 2 := by
    rw [lpNorm_two, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp [dotProduct, sq]
  have hmon : N.m * lpNorm 2 (z₁ - z₂) ^ 2 ≤ (z₁ - z₂) ⬝ᵥ (N.U *ᵥ (x₁ - x₂)) := by
    rw [← hnorm_sq]; exact (N.stronglyMonotone (z₁ - z₂)).trans hdot_le
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  have hcs : (z₁ - z₂) ⬝ᵥ (N.U *ᵥ (x₁ - x₂)) ≤
      lpNorm 2 (z₁ - z₂) * (matrixLpOpNorm 2 N.U * lpNorm 2 (x₁ - x₂)) :=
    calc (z₁ - z₂) ⬝ᵥ (N.U *ᵥ (x₁ - x₂))
        ≤ lpNorm 2 (z₁ - z₂) * lpDualNorm 2 (N.U *ᵥ (x₁ - x₂)) :=
          dotProduct_le_lpNorm_mul_lpDualNorm h2 _ _
      _ = lpNorm 2 (z₁ - z₂) * lpNorm 2 (N.U *ᵥ (x₁ - x₂)) := by rw [lpDualNorm_two]
      _ ≤ lpNorm 2 (z₁ - z₂) * (matrixLpOpNorm 2 N.U * lpNorm 2 (x₁ - x₂)) :=
        mul_le_mul_of_nonneg_left (lpNorm_mulVec_le h2 N.U (x₁ - x₂)) (lpNorm_nonneg 2 _)
  by_cases hz : lpNorm 2 (z₁ - z₂) = 0
  · rw [hz]; exact mul_nonneg N.ubZTwo_nonneg (lpNorm_nonneg 2 _)
  · have hzpos : 0 < lpNorm 2 (z₁ - z₂) := lt_of_le_of_ne (lpNorm_nonneg 2 _) (Ne.symm hz)
    have hcancel : N.m * lpNorm 2 (z₁ - z₂) ≤ matrixLpOpNorm 2 N.U * lpNorm 2 (x₁ - x₂) :=
      le_of_mul_le_mul_left (by nlinarith [hmon, hcs]) hzpos
    rw [div_mul_eq_mul_div, le_div_iff₀ N.m_pos]; linarith
/-- Pabbaraju–Winston–Kolter $L_\infty$ Lipschitz bound for the hidden state `N.hidden`. -/
theorem hidden_lipschitz_linfty {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₁ x₂ : Fin p₀ → ℝ) :
    lpNorm ⊤ (N.hidden x₁ - N.hidden x₂) ≤
      (Real.sqrt p₀ * (matrixLpOpNorm 2 N.U / N.m)) * lpNorm ⊤ (x₁ - x₂) := by
  calc lpNorm ⊤ (N.hidden x₁ - N.hidden x₂) ≤ lpNorm 2 (N.hidden x₁ - N.hidden x₂) :=
        lpNorm_top_le_lpNorm (by decide : (1 : WithTop ℕ) ≤ 2) _
    _ ≤ (matrixLpOpNorm 2 N.U / N.m) * lpNorm 2 (x₁ - x₂) := N.hidden_lipschitz_l2 x₁ x₂
    _ ≤ (matrixLpOpNorm 2 N.U / N.m) * (Real.sqrt p₀ * lpNorm ⊤ (x₁ - x₂)) :=
      mul_le_mul_of_nonneg_left (lpNorm_two_le_sqrt_mul_lpNorm_top _) N.ubZTwo_nonneg
    _ = (Real.sqrt p₀ * (matrixLpOpNorm 2 N.U / N.m)) * lpNorm ⊤ (x₁ - x₂) := by ring
/-- Global $L_q$ Lipschitz bound for `N.hidden` (`1 ≤ q`). -/
theorem hidden_lipschitz_lp {p₀ p K : ℕ} (N : MonDEQ p₀ p K) {q : WithTop ℕ}
    (hq : 1 ≤ q) (x₁ x₂ : Fin p₀ → ℝ) :
    lpNorm q (N.hidden x₁ - N.hidden x₂) ≤ N.ubZ q * lpNorm q (x₁ - x₂) := by
  rw [ubZ_def]; split_ifs with h2 htop
  · subst h2; exact N.hidden_lipschitz_l2 x₁ x₂
  · subst htop; exact N.hidden_lipschitz_linfty x₁ x₂
  · calc lpNorm q (N.hidden x₁ - N.hidden x₂) ≤ lpNorm 1 (N.hidden x₁ - N.hidden x₂) :=
          lpNorm_le_lpNorm_one hq _
      _ ≤ Real.sqrt p * lpNorm 2 (N.hidden x₁ - N.hidden x₂) := lpNorm_one_le_sqrt_mul_lpNorm_two _
      _ ≤ Real.sqrt p * (N.ubZTwo * lpNorm 2 (x₁ - x₂)) :=
        mul_le_mul_of_nonneg_left (N.hidden_lipschitz_l2 x₁ x₂) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt p * (N.ubZTwo * (Real.sqrt p₀ * lpNorm q (x₁ - x₂))) := by
        gcongr
        · exact N.ubZTwo_nonneg
        · exact (lpNorm_two_le_sqrt_mul_lpNorm_top _).trans
            (mul_le_mul_of_nonneg_left (lpNorm_top_le_lpNorm hq _) (Real.sqrt_nonneg _))
      _ = Real.sqrt p * N.ubZInfty * lpNorm q (x₁ - x₂) := by rw [ubZInfty_def]; ring
/-- Pabbaraju–Winston–Kolter $L_2$ Lipschitz bound for the network output `N.eval`. -/
theorem eval_lipschitz_l2 {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₁ x₂ : Fin p₀ → ℝ) :
    lpNorm 2 (N.eval x₁ - N.eval x₂) ≤
      (matrixLpOpNorm 2 N.C * (matrixLpOpNorm 2 N.U / N.m)) * lpNorm 2 (x₁ - x₂) := by
  have h2 : (1 : WithTop ℕ) ≤ 2 := by decide
  rw [N.eval_sub_eq]
  calc lpNorm 2 (N.C *ᵥ (N.hidden x₁ - N.hidden x₂))
      ≤ matrixLpOpNorm 2 N.C * lpNorm 2 (N.hidden x₁ - N.hidden x₂) := lpNorm_mulVec_le h2 N.C _
    _ ≤ matrixLpOpNorm 2 N.C * ((matrixLpOpNorm 2 N.U / N.m) * lpNorm 2 (x₁ - x₂)) :=
      mul_le_mul_of_nonneg_left (N.hidden_lipschitz_l2 x₁ x₂) (matrixLpOpNorm_nonneg h2 N.C)
    _ = (matrixLpOpNorm 2 N.C * (matrixLpOpNorm 2 N.U / N.m)) * lpNorm 2 (x₁ - x₂) := by ring
/-- Pabbaraju–Winston–Kolter $L_\infty$ Lipschitz bound for the network output `N.eval`. -/
theorem eval_lipschitz_linfty {p₀ p K : ℕ} (N : MonDEQ p₀ p K) (x₁ x₂ : Fin p₀ → ℝ) :
    lpNorm ⊤ (N.eval x₁ - N.eval x₂) ≤
      (matrixLpOpNorm ⊤ N.C * (Real.sqrt p₀ * (matrixLpOpNorm 2 N.U / N.m))) *
        lpNorm ⊤ (x₁ - x₂) := by
  have htop : (1 : WithTop ℕ) ≤ ⊤ := le_top; rw [N.eval_sub_eq]
  calc lpNorm ⊤ (N.C *ᵥ (N.hidden x₁ - N.hidden x₂))
      ≤ matrixLpOpNorm ⊤ N.C * lpNorm ⊤ (N.hidden x₁ - N.hidden x₂) := lpNorm_mulVec_le htop N.C _
    _ ≤ matrixLpOpNorm ⊤ N.C *
        ((Real.sqrt p₀ * (matrixLpOpNorm 2 N.U / N.m)) * lpNorm ⊤ (x₁ - x₂)) :=
      mul_le_mul_of_nonneg_left (N.hidden_lipschitz_linfty x₁ x₂) (matrixLpOpNorm_nonneg htop N.C)
    _ = (matrixLpOpNorm ⊤ N.C * (Real.sqrt p₀ * (matrixLpOpNorm 2 N.U / N.m))) *
        lpNorm ⊤ (x₁ - x₂) := by ring
/-- General $L_q$ norm Lipschitz inequality for `N.eval` (`1 ≤ q`). -/
theorem eval_lpNorm_sub_le {p₀ p K : ℕ} (N : MonDEQ p₀ p K) {q : WithTop ℕ} (hq : 1 ≤ q)
    (x₁ x₂ : Fin p₀ → ℝ) : lpNorm q (N.eval x₁ - N.eval x₂) ≤ N.ubF q * lpNorm q (x₁ - x₂) := by
  rw [ubF_def, N.eval_sub_eq]
  calc lpNorm q (N.C *ᵥ (N.hidden x₁ - N.hidden x₂))
      ≤ matrixLpOpNorm q N.C * lpNorm q (N.hidden x₁ - N.hidden x₂) := lpNorm_mulVec_le hq N.C _
    _ ≤ matrixLpOpNorm q N.C * (N.ubZ q * lpNorm q (x₁ - x₂)) :=
      mul_le_mul_of_nonneg_left (N.hidden_lipschitz_lp hq x₁ x₂) (matrixLpOpNorm_nonneg hq N.C)
    _ = matrixLpOpNorm q N.C * N.ubZ q * lpNorm q (x₁ - x₂) := by ring
/-- Global `LipschitzWith` bound for `N.eval` on `PiLp (lpExponent q)` (`1 ≤ q`). -/
theorem eval_lipschitz_lp {p₀ p K : ℕ} (N : MonDEQ p₀ p K) {q : WithTop ℕ} [hq : Fact (1 ≤ q)] :
    LipschitzWith ⟨N.ubF q, N.ubF_nonneg hq.out⟩
      (fun x : PiLp (lpExponent q) (fun _ : Fin p₀ ↦ ℝ) ↦
        WithLp.toLp (lpExponent q) (N.eval x.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hq0 : q ≠ 0 := lpExponent_ne_zero hq.out
  have hdx : lpNorm q (x₁.ofLp - x₂.ofLp) = dist x₁ x₂ := by
    rw [lpNorm_def, ite_eq_right hq0, WithLp.toLp_sub, WithLp.toLp_ofLp, WithLp.toLp_ofLp,
      dist_eq_norm]
  have hdy : lpNorm q (N.eval x₁.ofLp - N.eval x₂.ofLp) =
      dist (WithLp.toLp (lpExponent q) (N.eval x₁.ofLp))
        (WithLp.toLp (lpExponent q) (N.eval x₂.ofLp)) := by
    rw [lpNorm_def, ite_eq_right hq0, WithLp.toLp_sub, dist_eq_norm]
  rw [← hdx, ← hdy]; exact N.eval_lpNorm_sub_le hq.out x₁.ofLp x₂.ofLp
/-- Sufficient robustness certification criterion via the output Lipschitz bound `N.ubF q`. -/
theorem isEpsRobust_of_lipschitz {p₀ p K : ℕ} (N : MonDEQ p₀ p K) {q : WithTop ℕ}
    (hq : 1 ≤ q) {x₀ : Fin p₀ → ℝ} {ε : ℝ} {y₀ : Fin K}
    (hgap : ∀ i : Fin K, i ≠ y₀ → 2 * (ε * N.ubF q) < N.eval x₀ y₀ - N.eval x₀ i) :
    IsEpsRobust N q x₀ ε y₀ := by
  intro x hx i hi
  have htop : lpNorm ⊤ (N.eval x - N.eval x₀) ≤ ε * N.ubF q :=
    (lpNorm_top_le_lpNorm hq _).trans <| (N.eval_lpNorm_sub_le hq x x₀).trans <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right ((mem_lpBall_iff q).mp hx) (N.ubF_nonneg hq)
  have hcoord (j : Fin K) : |N.eval x j - N.eval x₀ j| ≤ ε * N.ubF q := by
    have hj : ‖(N.eval x - N.eval x₀) j‖ ≤ ‖N.eval x - N.eval x₀‖ :=
      norm_le_pi_norm (N.eval x - N.eval x₀) j
    rw [← lpNorm_top] at hj; simpa [Real.norm_eq_abs] using hj.trans htop
  linarith [(le_abs_self _).trans (hcoord i), (neg_le_abs _).trans (hcoord y₀), hgap i hi]

end Lipschitz

/-! ### Non-Degenerate `MonDEQ 2 2 2` Witness -/

section Witness

/-- Concrete non-degenerate `MonDEQ 2 2 2` witness with non-symmetric `W ≠ 0`, `m = 1`,
`U = 1`, `u = ![1, 4]`, `C = 1`, and `c = ![3, -1] ≠ 0`. -/
def witnessMonDEQ : MonDEQ 2 2 2 :=
  MonDEQ.mk (Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1)
    1 ![1, 4] 1 ![3, -1] 1 one_pos fun z ↦ by
      have heq : z ⬝ᵥ (1 - Matrix.of fun i j : Fin 2 ↦
          if i = j then (0 : ℝ) else if i = 0 then 1 else -1) *ᵥ z = 1 * (z ⬝ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
          Matrix.of_apply]; norm_num; ring
      exact heq.ge

@[simp] theorem witnessMonDEQ_W :
    witnessMonDEQ.W = Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then 1 else -1 := rfl

@[simp] theorem witnessMonDEQ_U : witnessMonDEQ.U = 1 := rfl

@[simp] theorem witnessMonDEQ_u : witnessMonDEQ.u = ![1, 4] := rfl

@[simp] theorem witnessMonDEQ_C : witnessMonDEQ.C = 1 := rfl

@[simp] theorem witnessMonDEQ_c : witnessMonDEQ.c = ![3, -1] := rfl

@[simp] theorem witnessMonDEQ_m : witnessMonDEQ.m = 1 := rfl

/-- Non-symmetry and non-vanishing of `witnessMonDEQ.W` and `witnessMonDEQ.c`. -/
theorem witnessMonDEQ_nonSymm_and_nondegenerate :
    witnessMonDEQ.W ≠ witnessMonDEQ.Wᵀ ∧ witnessMonDEQ.W ≠ 0 ∧ witnessMonDEQ.c ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h01 := congrFun (congrFun h 0) 1; simp [witnessMonDEQ] at h01; norm_num at h01
  · have h01 := congrFun (congrFun h 0) 1; simp [witnessMonDEQ] at h01
  · have h0 := congrFun h 0; simp [witnessMonDEQ] at h0

/-- Exact hidden representation `witnessMonDEQ.hidden ![1, 0] = ![3, 1]`. -/
theorem witnessMonDEQ_hidden_at_x0 : witnessMonDEQ.hidden ![1, 0] = ![3, 1] := by
  symm; refine witnessMonDEQ.eq_hidden_of_fixedPoint ?_
  ext i; fin_cases i <;>
    (simp only [witnessMonDEQ, mk_W, mk_U, mk_u, reluVec_apply, relu_def, Pi.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; norm_num)

/-- Exact network evaluation `witnessMonDEQ.eval ![1, 0] = ![6, 0]`. -/
theorem witnessMonDEQ_eval_at_x0 : witnessMonDEQ.eval ![1, 0] = ![6, 0] := by
  rw [eval_def, witnessMonDEQ_hidden_at_x0]
  ext i; fin_cases i <;>
    (simp only [witnessMonDEQ, mk_C, mk_c, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
     norm_num)

/-- Certified $L_\infty$-robustness of `witnessMonDEQ` at `![1, 0]` with radius `1 / 4`. -/
theorem witnessMonDEQ_isEpsRobust : IsEpsRobust witnessMonDEQ ⊤ ![1, 0] (1 / 4) 0 := by
  have hU_op : matrixLpOpNorm 2 witnessMonDEQ.U ≤ 1 :=
    csSup_le ((unitBall_nonempty 2 2).image _) fun _ ⟨x, hx, heq⟩ ↦ by
      rw [← heq]; dsimp only
      rw [show witnessMonDEQ.U *ᵥ x = x from Matrix.one_mulVec x]; exact hx
  have hC_op : matrixLpOpNorm ⊤ witnessMonDEQ.C ≤ 1 :=
    csSup_le ((unitBall_nonempty ⊤ 2).image _) fun _ ⟨x, hx, heq⟩ ↦ by
      rw [← heq]; dsimp only
      rw [show witnessMonDEQ.C *ᵥ x = x from Matrix.one_mulVec x]; exact hx
  have hubF : witnessMonDEQ.ubF ⊤ ≤ Real.sqrt 2 := by
    rw [ubF_def, ubZ_top, ubZInfty_def, ubZTwo_def, show witnessMonDEQ.m = 1 from rfl, div_one]
    calc matrixLpOpNorm ⊤ witnessMonDEQ.C * (Real.sqrt 2 * matrixLpOpNorm 2 witnessMonDEQ.U)
        ≤ 1 * (Real.sqrt 2 * 1) := by
          gcongr; exact mul_nonneg (Real.sqrt_nonneg _)
            (matrixLpOpNorm_nonneg (by decide : (1 : WithTop ℕ) ≤ 2) _)
      _ = Real.sqrt 2 := by ring
  refine isEpsRobust_of_lipschitz witnessMonDEQ le_top fun i hi ↦ ?_
  fin_cases i
  · exact (hi rfl).elim
  · have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h0 : witnessMonDEQ.eval ![1, 0] 0 = 6 := by rw [witnessMonDEQ_eval_at_x0]; rfl
    have h1 : witnessMonDEQ.eval ![1, 0] 1 = 0 := by rw [witnessMonDEQ_eval_at_x0]; rfl
    change 2 * ((1 / 4 : ℝ) * witnessMonDEQ.ubF ⊤) <
      witnessMonDEQ.eval ![1, 0] 0 - witnessMonDEQ.eval ![1, 0] 1
    rw [h0, h1]
    calc 2 * ((1 / 4 : ℝ) * witnessMonDEQ.ubF ⊤)
        ≤ 2 * ((1 / 4 : ℝ) * Real.sqrt 2) := by gcongr
      _ < 2 * ((1 / 4 : ℝ) * 2) := by gcongr
      _ < 6 - 0 := by norm_num

end Witness

end MonDEQ

end Papers.arxiv_2106_01453
