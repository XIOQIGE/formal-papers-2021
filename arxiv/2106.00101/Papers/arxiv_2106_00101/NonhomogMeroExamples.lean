module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachid Bellaama, Benharrat Belaïdi, "Lower
   Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear
   Differential-Difference Equations", arXiv:2106.00101, https://arxiv.org/abs/2106.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Defs
public import Papers.arxiv_2106_00101.Defs

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.Counting
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Tactic.FinCases
import Papers.arxiv_2106_00101.MeromorphicDiffDiff
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Non-Homogeneous Meromorphic-Coefficient Examples for Linear Differential-Difference Equations

Formalization of Example `4.3` (Cases `1`–`4`, plus disproof and repair of printed Case `2`)
from Section 4 of Bellaama and Belaïdi (`main.tex`,
`arXiv:2106.00101v1`) under standard Lean axioms, invoking `theorem_1_2_nonhomogeneous` directly
in each valid or repaired regime.

## Main declarations

All declarations live in `namespace Papers.arxiv_2106_00101`:
* `example43Shifts`, `injective_example43Shifts`, `example43Sol`, `example43Case2Sol`,
  `example43RHS12`, `example43RHS34`: shifts `![0, -1, 1]`, solutions, and right-hand sides.
* `example43Case1Coeff`, `example_4_3_case_1`: Case `1` (`max = 2 < μ(A_{10}) = 3`).
* `example43Case2UnrepairedCoeff`, `not_example_4_3_case_2_unrepaired`: Case `2` disproof.
* `example43Case2RepairedCoeff`, `example_4_3_case_2_repaired`: Case `2` repair.
* `example43Case3Coeff`, `example_4_3_case_3`: Case `3` (`μ(A_{10}) = ρ(F) = 3 > μ(A_{11})`).
* `example43Case4Coeff`, `example_4_3_case_4`: Case `4` (`67π^2 / 64 < 2π^2`).

## Source correspondence

* `main.tex`: Example `4.3` (lines 1460–1594).

## Formalization Notes

* In Example `4.3`, Case `2` (`main.tex`, lines 1495–1529), printed
  `A_{10}` and `A_{20}` fail Eq. `(4.3)` for `f(z) = exp(π^3 z^3)` and `F(z) = tan(π z)`: at
  `z = 1 / 4`, the LHS equals `1 + 2π exp(125 π^3 / 64) ≠ 1 = F(1 / 4)` and differs on a
  neighborhood by continuity. `not_example_4_3_case_2_unrepaired` disproves the printed claim
  and `example_4_3_case_2_repaired` repairs `A_{10}`, `A_{20}`, `A_{01}` while preserving `f`,
  `F`, `A_{11}`, and all Case-(ii) conditions.
-/

public section

namespace Papers.arxiv_2106_00101

open Asymptotics Complex Filter MeromorphicOn Metric Set Topology ValueDistribution
open scoped ENNReal Finset NNReal

/-! ### Section 1: Helpers for `tan (π z)` and Exponential-Polynomial Growth -/

private lemma mero_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma mero_mat32 {A : Fin 3 → Fin 2 → ℂ → ℂ} (h00 : Meromorphic (A 0 0))
    (h01 : Meromorphic (A 0 1)) (h10 : Meromorphic (A 1 0)) (h11 : Meromorphic (A 1 1))
    (h20 : Meromorphic (A 2 0)) (h21 : Meromorphic (A 2 1)) (i : Fin 3) (j : Fin 2) :
    Meromorphic (A i j) := by fin_cases i <;> fin_cases j <;> assumption

private lemma not_cod_zero {f : ℂ → ℂ} {z₀ : ℂ} (hf : ContinuousAt f z₀)
    (hz₀ : f z₀ ≠ 0) : ¬ (f =ᶠ[codiscrete ℂ] 0) := fun hcod ↦ by
  have h1 : ∀ᶠ z in 𝓝[≠] z₀, f z = 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod z₀
  have h2 : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 := (hf.eventually_ne hz₀).filter_mono nhdsWithin_le_nhds
  obtain ⟨_, ha, hb⟩ := (h1.and h2).exists; exact hb ha

private lemma tan_pi_quarter : tan ((Real.pi : ℂ) * (1 / 4 : ℂ)) = 1 := by
  rw [show (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_tan, Real.tan_pi_div_four, ofReal_one]

private lemma contAt_tan_pi_quarter :
    ContinuousAt (fun z : ℂ ↦ tan ((Real.pi : ℂ) * z)) (1 / 4 : ℂ) := by
  have hcos : cos ((Real.pi : ℂ) * (1 / 4 : ℂ)) ≠ 0 := by
    rw [show (Real.pi : ℂ) * (1 / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cos, Real.cos_pi_div_four]; exact ofReal_ne_zero.mpr (by positivity)
  exact (continuousAt_tan.mpr hcos).comp (continuousAt_const.mul continuousAt_id)

private lemma mero_tan_pi : Meromorphic (fun z : ℂ ↦ tan ((Real.pi : ℂ) * z)) :=
  (funext fun z ↦ tan_eq_sin_div_cos _ : (fun z : ℂ ↦ tan ((Real.pi : ℂ) * z)) =
    (fun z ↦ sin ((Real.pi : ℂ) * z)) / fun z ↦ cos ((Real.pi : ℂ) * z)) ▸
    (mero_diff (by fun_prop)).div (mero_diff (by fun_prop))

private noncomputable def piCosZeroSeq (k : ℕ) : ℂ := (k : ℂ) + 1 / 2

private lemma sin_pi_seq_ne (k : ℕ) : sin ((Real.pi : ℂ) * piCosZeroSeq k) ≠ 0 := by
  rw [show (Real.pi : ℂ) * piCosZeroSeq k = (k : ℂ) * Real.pi + Real.pi / 2 by
      dsimp [piCosZeroSeq]; ring, sin_add_pi_div_two,
    show (k : ℂ) * Real.pi = ((k * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cos, Real.cos_nat_mul_pi]
  exact ofReal_ne_zero.mpr (pow_ne_zero k (by norm_num))

private lemma one_le_poleMult_div_cos {N : ℂ → ℂ} (hN : Differentiable ℂ N) (k : ℕ)
    (hNk : N (piCosZeroSeq k) ≠ 0) :
    1 ≤ poleMultiplicity (fun z ↦ N z / cos ((Real.pi : ℂ) * z)) (piCosZeroSeq k) := by
  let D : ℂ → ℂ := fun z ↦ cos ((Real.pi : ℂ) * z)
  have hD_d : Differentiable ℂ D := by dsimp [D]; fun_prop
  have hD_cos : D (piCosZeroSeq k) = 0 := by
    dsimp [D, piCosZeroSeq]
    rw [show (Real.pi : ℂ) * ((k : ℂ) + 1 / 2) = (k : ℂ) * Real.pi + Real.pi / 2 by ring,
      cos_add_pi_div_two, show (k : ℂ) * Real.pi = ((k * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_sin, Real.sin_nat_mul_pi, ofReal_zero, neg_zero]
  have hd : HasDerivAt D (-sin ((Real.pi : ℂ) * piCosZeroSeq k) * Real.pi) (piCosZeroSeq k) := by
    simpa [D, Function.comp_def] using
      (hasDerivAt_cos _).comp _ ((hasDerivAt_id' _).const_mul (Real.pi : ℂ))
  have hq : meromorphicOrderAt (N / D) (piCosZeroSeq k) = -1 :=
    TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one (hN.analyticAt _) hNk (hD_d.analyticAt _)
      hD_cos (hd.deriv ▸ mul_ne_zero (neg_ne_zero.mpr (sin_pi_seq_ne k))
        (ofReal_ne_zero.mpr Real.pi_ne_zero))
  change 1 ≤ poleMultiplicity (N / D) (piCosZeroSeq k)
  rw [poleMultiplicity_def, divisor_apply ((mero_diff hN).div (mero_diff hD_d)).meromorphicOn
    (mem_univ _), hq]; decide

private lemma one_le_poleExp_piCos {g : ℂ → ℂ}
    (hpole : ∀ k : ℕ, 1 ≤ poleMultiplicity g (piCosZeroSeq k)) :
    1 ≤ poleConvergenceExponent g := by
  classical
  have hinj : Function.Injective piCosZeroSeq := fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)
  have hcnt : ∀ {r : ℝ}, 8 ≤ r → r / 8 ≤ unintegratedCounting g (r / 2) := fun {r} hr8 ↦ by
    set M := ⌊r / 4⌋₊; let S : Finset ℂ := (Finset.range M).image piCosZeroSeq
    have hS : ∀ z ∈ S, z ∈ closedBall (0 : ℂ) (r / 2) ∧ 1 ≤ (poleMultiplicity g z : ℝ) := by
      rintro z hz; rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      have hk_le : (k : ℝ) + 1 ≤ r / 4 := (Nat.floor_le (by linarith)).trans'
        (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      have hn : ‖piCosZeroSeq k‖ ≤ (k : ℝ) + 1 := by
        rw [show piCosZeroSeq k = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) by
            dsimp [piCosZeroSeq]; push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      exact ⟨mem_closedBall_zero_iff.mpr (hn.trans (by linarith)), by exact_mod_cast hpole k⟩
    have hfin : {z : ℂ | z ∈ closedBall (0 : ℂ) (r / 2) ∧ 0 < poleMultiplicity g z}.Finite :=
      (Function.locallyFinsuppWithin.finiteSupport ((divisor g univ).toClosedBall (r / 2))
        (isCompact_closedBall (0 : ℂ) |r / 2|)).subset fun z hz ↦ by
          rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _
            (closedBall_subset_closedBall (le_abs_self _) hz.1)]
          intro h0; have : poleMultiplicity g z = 0 := by simp [poleMultiplicity_def, h0]
          linarith [hz.2]
    have hM : (M : ℝ) ≤ unintegratedCounting g (r / 2) := by
      rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset _ (t := S ∪ hfin.toFinset)
        (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin.mem_toFinset.mpr ⟨hz.1,
          Nat.pos_of_ne_zero (by exact_mod_cast (Function.mem_support.mp hz.2))⟩)))
        (fun z hz ↦ (Finset.mem_union.mp (Finset.mem_coe.mp hz)).elim
          (fun h ↦ (hS z h).1) (fun h ↦ (hfin.mem_toFinset.mp h).1)),
        show (M : ℝ) = ∑ _ ∈ S, (1 : ℝ) by rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_image_of_injective _ hinj, Finset.card_range]]
      exact (Finset.sum_le_sum fun z hz ↦ (hS z hz).2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦
          Nat.cast_nonneg _)
    exact (by linarith [Nat.sub_one_lt_floor (r / 4)] : r / 8 ≤ (M : ℝ)).trans hM
  have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((Real.log (1 / 8 : ℝ) + Real.log r) /
      Real.log r)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ ↦ Real.log (1 / 8 : ℝ) / Real.log r + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    have h2 : (fun r : ℝ ↦ (Real.log (1 / 8 : ℝ) + Real.log r) / Real.log r) =ᶠ[atTop]
        fun r : ℝ ↦ Real.log (1 / 8 : ℝ) / Real.log r + 1 :=
      (eventually_gt_atTop (1 : ℝ)).mono fun r hr ↦ by
        dsimp only; rw [add_div, div_self (Real.log_pos hr).ne']
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp (h1.congr' h2.symm)
  rw [poleConvergenceExponent_eq_limsup_unintegrated, ← htend.liminf_eq]
  refine (liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)).trans
    Filter.liminf_le_limsup
  filter_upwards [eventually_ge_atTop (9 : ℝ)] with r hr9
  have hle : (1 / 8 : ℝ) * r ≤ unintegratedCounting g r := by
    linarith [(hcnt (by linarith)).trans (unintegratedCounting_mono g (by linarith : r / 2 ≤ r))]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.log_pos (by linarith)).le)
  rw [Real.posLog_apply, max_eq_right (Real.log_nonneg (by linarith)),
    ← Real.log_mul (by norm_num) (by linarith)]
  exact Real.log_le_log (by positivity) hle

private lemma cexp_lin_ord_le (d : ℂ) : nevanlinnaOrder (fun z : ℂ ↦ exp (d * z ^ 1)) ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [nevanlinnaOrder_const]
  · exact (nevanlinnaOrder_cexp_mul_pow hd le_rfl).trans_le (by norm_num)

private lemma tan_pi_growth :
    nevanlinnaOrder (fun z : ℂ ↦ tan ((Real.pi : ℂ) * z)) = 1 ∧
      poleConvergenceExponent (fun z : ℂ ↦ tan ((Real.pi : ℂ) * z)) = 1 := by
  let a : ℂ := (Real.pi : ℂ) * I
  let e₁ : ℂ → ℂ := fun z ↦ exp (a * z ^ 1); let e₂ : ℂ → ℂ := fun z ↦ exp ((-a) * z ^ 1)
  have hm₁ : Meromorphic e₁ := mero_diff (by dsimp [e₁]; fun_prop)
  have hm₂ : Meromorphic e₂ := mero_diff (by dsimp [e₂]; fun_prop)
  have hcos_o : nevanlinnaOrder (fun z : ℂ ↦ cos ((Real.pi : ℂ) * z)) ≤ 1 :=
    (show (fun z : ℂ ↦ cos ((Real.pi : ℂ) * z)) = (e₁ + e₂) / fun _ ↦ (2 : ℂ) from
      funext fun z ↦ by dsimp [e₁, e₂, a]; rw [cos, pow_one]; ring_nf) ▸
    (nevanlinnaOrder_div_le (hm₁.add hm₂) (Meromorphic.const 2)).trans (max_le
      ((nevanlinnaOrder_add_le hm₁ hm₂).trans (max_le (cexp_lin_ord_le a)
        (cexp_lin_ord_le (-a)))) (by simp [nevanlinnaOrder_const]))
  have hsin_o : nevanlinnaOrder (fun z : ℂ ↦ sin ((Real.pi : ℂ) * z)) ≤ 1 :=
    (show (fun z : ℂ ↦ sin ((Real.pi : ℂ) * z)) = ((e₂ - e₁) * fun _ ↦ I) / fun _ ↦ (2 : ℂ)
      from funext fun z ↦ by dsimp [e₁, e₂, a]; rw [sin, pow_one]; ring_nf) ▸
    (nevanlinnaOrder_div_le ((hm₂.sub hm₁).mul (Meromorphic.const I))
      (Meromorphic.const 2)).trans (max_le ((nevanlinnaOrder_mul_le (hm₂.sub hm₁)
        (Meromorphic.const _)).trans (max_le ((nevanlinnaOrder_sub_le hm₂ hm₁).trans (max_le
          (cexp_lin_ord_le (-a)) (cexp_lin_ord_le a))) (by simp [nevanlinnaOrder_const])))
      (by simp [nevanlinnaOrder_const]))
  let g : ℂ → ℂ := fun z ↦ tan ((Real.pi : ℂ) * z)
  have heq : g = (fun z ↦ sin ((Real.pi : ℂ) * z)) / fun z ↦ cos ((Real.pi : ℂ) * z) :=
    funext fun z ↦ tan_eq_sin_div_cos _
  have hhi : nevanlinnaOrder g ≤ 1 := heq ▸ (nevanlinnaOrder_div_le (mero_diff (by fun_prop))
    (mero_diff (by fun_prop))).trans (max_le hsin_o hcos_o)
  have hlo : 1 ≤ poleConvergenceExponent g := heq ▸ one_le_poleExp_piCos fun k ↦
    one_le_poleMult_div_cos (by fun_prop) k (sin_pi_seq_ne k)
  exact ⟨le_antisymm hhi (hlo.trans (poleConvergenceExponent_le_nevanlinnaOrder g)),
    le_antisymm ((poleConvergenceExponent_le_nevanlinnaOrder g).trans hhi) hlo⟩

private lemma cexp_mul_pow_mul_growth {a : ℝ} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {g : ℂ → ℂ} (hg : Meromorphic g) (hg0 : ¬ (g =ᶠ[codiscrete ℂ] 0))
    (hg_ord : nevanlinnaOrder g < (k : ℝ≥0∞)) :
    let F : ℂ → ℂ := fun z ↦ exp ((a : ℂ) * z ^ k) * g z
    Meromorphic F ∧ ¬ (F =ᶠ[codiscrete ℂ] 0) ∧ nevanlinnaOrder F = k ∧ lowerOrder F = k ∧
      nevanlinnaType F = ENNReal.ofReal (|a| / Real.pi) ∧
      lowerType F = ENNReal.ofReal (|a| / Real.pi) := by
  intro F; let f₀ : ℂ → ℂ := fun z ↦ exp ((a : ℂ) * z ^ k)
  have ha_c : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  have ha_norm : ‖(a : ℂ)‖ = |a| := by rw [norm_real, Real.norm_eq_abs]
  have hf₀_m : Meromorphic f₀ := mero_diff (by dsimp [f₀]; fun_prop)
  have hf₀_no : nevanlinnaOrder f₀ = k := nevanlinnaOrder_cexp_mul_pow ha_c hk
  have hf₀_lo : lowerOrder f₀ = k := lowerOrder_cexp_mul_pow ha_c hk
  have hF_ne : ¬ (F =ᶠ[codiscrete ℂ] 0) := fun hF0 ↦ hg0 <| hF0.mono fun z hz ↦
    (mul_eq_zero.mp hz).resolve_left (exp_ne_zero _)
  have hpos_k : (0 : ℝ≥0∞) < k := by exact_mod_cast hk
  change Meromorphic (f₀ * g) ∧ ¬ (f₀ * g =ᶠ[codiscrete ℂ] 0) ∧ nevanlinnaOrder (f₀ * g) = k ∧
    lowerOrder (f₀ * g) = k ∧ nevanlinnaType (f₀ * g) = ENNReal.ofReal (|a| / Real.pi) ∧
      lowerType (f₀ * g) = ENNReal.ofReal (|a| / Real.pi)
  exact ⟨hf₀_m.mul hg, hF_ne,
    (nevanlinnaOrder_mul_eq_left_of_lt hf₀_m hg (hf₀_no ▸ hg_ord) hg0).trans hf₀_no,
    (lowerOrder_mul_eq_left_of_nevanlinnaOrder_lt hf₀_m hg (hf₀_lo ▸ hg_ord) hg0).trans hf₀_lo,
    (nevanlinnaType_mul_of_nevanlinnaOrder_lt hf₀_m hg (hf₀_no ▸ hpos_k)
      (hf₀_no ▸ ENNReal.natCast_lt_top k) (hf₀_no ▸ hg_ord) hg0).trans
      (by rw [nevanlinnaType_cexp_mul_pow ha_c hk, ha_norm]),
    (lowerType_mul_of_nevanlinnaOrder_lt hf₀_m hg (hf₀_lo ▸ hpos_k)
      (hf₀_lo ▸ ENNReal.natCast_lt_top k) (hf₀_lo ▸ hg_ord) hg0).trans
      (by rw [lowerType_cexp_mul_pow ha_c hk, ha_norm])⟩

private lemma nevanlinnaOrder_cexp_quad_le (b d e : ℂ) :
    nevanlinnaOrder (fun z : ℂ ↦ exp (b * z ^ 2 + d * z + e)) ≤ 2 := by
  have heq : (fun z : ℂ ↦ exp (b * z ^ 2 + d * z + e)) =
      (fun z ↦ exp (b * z ^ 2)) * ((fun z ↦ exp (d * z ^ 1)) * fun _ ↦ exp e) := by
    ext z; change _ = exp (b * z ^ 2) * (exp (d * z ^ 1) * exp e)
    rw [← exp_add, ← exp_add]; congr 1; simp [pow_one]; ring
  have h1 : nevanlinnaOrder (fun z ↦ exp (b * z ^ 2)) ≤ 2 := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp [nevanlinnaOrder_const]
    · exact (nevanlinnaOrder_cexp_mul_pow hb (by omega : 1 ≤ 2)).le
  exact heq ▸ (nevanlinnaOrder_mul_le (mero_diff (by fun_prop))
    (mero_diff (by fun_prop))).trans (max_le h1 ((nevanlinnaOrder_mul_le
      (mero_diff (by fun_prop)) (Meromorphic.const _)).trans (max_le
      ((cexp_lin_ord_le d).trans (by norm_num)) (by simp [nevanlinnaOrder_const]))))

private lemma cexp_poly2_growth {f : ℂ → ℂ} {k : ℕ} (hk : k = 2 ∨ k = 3) {a τ : ℝ} (ha : a ≠ 0)
    (b d e c₀ c₁ c₂ : ℂ) (hb : k = 2 → b = 0) {z₀ : ℂ} (hz₀ : c₀ + c₁ * z₀ + c₂ * z₀ ^ 2 ≠ 0)
    (hτ : |a| / Real.pi = τ)
    (hf : f = fun z : ℂ ↦
      (c₀ + c₁ * z + c₂ * z ^ 2) * exp ((a : ℂ) * z ^ k + b * z ^ 2 + d * z + e)) :
    Meromorphic f ∧ nevanlinnaOrder f = k ∧ lowerOrder f = k ∧
      nevanlinnaType f = ENNReal.ofReal τ ∧ lowerType f = ENNReal.ofReal τ ∧
      poleConvergenceExponent f = 0 := by
  subst hf
  let P : Polynomial ℂ :=
    Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2
  have hP_ev (z : ℂ) : P.eval z = c₀ + c₁ * z + c₂ * z ^ 2 := by simp [P]
  let g : ℂ → ℂ := fun z ↦ P.eval z * exp (b * z ^ 2 + d * z + e)
  have hg_eq : g = fun z ↦ (c₀ + c₁ * z + c₂ * z ^ 2) * exp (b * z ^ 2 + d * z + e) :=
    funext fun z ↦ by dsimp [g]; rw [hP_ev z]
  have hg_d : Differentiable ℂ g := by rw [hg_eq]; fun_prop
  have hg_ne : ¬ (g =ᶠ[codiscrete ℂ] 0) := not_cod_zero hg_d.continuous.continuousAt (z₀ := z₀)
    (mul_ne_zero (by simpa [P] using hz₀) (exp_ne_zero _))
  have hg_ord : nevanlinnaOrder g < (k : ℝ≥0∞) := by
    refine (nevanlinnaOrder_mul_le (mero_diff (by simp_rw [hP_ev]; fun_prop))
      (mero_diff (by fun_prop))).trans_lt ?_
    rw [nevanlinnaOrder_polynomial_eval P, max_eq_right zero_le]
    rcases hk with rfl | rfl
    · rw [show (fun z : ℂ ↦ exp (b * z ^ 2 + d * z + e)) =
        (fun z ↦ exp (d * z ^ 1)) * fun _ ↦ exp e from funext fun z ↦ by
          change _ = exp (d * z ^ 1) * exp e; rw [hb rfl, ← exp_add]; simp [pow_one]]
      exact ((nevanlinnaOrder_mul_le (mero_diff (by fun_prop)) (Meromorphic.const _)).trans
        (max_le (cexp_lin_ord_le d) (by simp [nevanlinnaOrder_const]))).trans_lt (by norm_num)
    · exact (nevanlinnaOrder_cexp_quad_le _ _ _).trans_lt (by norm_num)
  have hf_eq : (fun z : ℂ ↦ (c₀ + c₁ * z + c₂ * z ^ 2) * exp ((a : ℂ) * z ^ k +
      b * z ^ 2 + d * z + e)) = fun z ↦ exp ((a : ℂ) * z ^ k) * g z := by
    ext z; rw [hg_eq, ← mul_assoc, mul_comm (exp ((a : ℂ) * z ^ k)), mul_assoc, ← exp_add]
    congr 2; ring
  have hf_diff : Differentiable ℂ (fun z : ℂ ↦ (c₀ + c₁ * z + c₂ * z ^ 2) *
      exp ((a : ℂ) * z ^ k + b * z ^ 2 + d * z + e)) := by fun_prop
  have hpole : poleConvergenceExponent (fun z : ℂ ↦ (c₀ + c₁ * z + c₂ * z ^ 2) *
      exp ((a : ℂ) * z ^ k + b * z ^ 2 + d * z + e)) = 0 := by
    rw [poleConvergenceExponent_def, show (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (logCounting
        (fun z : ℂ ↦ (c₀ + c₁ * z + c₂ * z ^ 2) * exp ((a : ℂ) * z ^ k + b * z ^ 2 + d * z + e))
        ⊤ r) / Real.log r)) = fun _ ↦ 0 from
      funext fun r ↦ by simp [logCounting_top_of_differentiable hf_diff r], limsup_const]
  rw [hf_eq]
  have hres := cexp_mul_pow_mul_growth ha (by omega : 1 ≤ k) (mero_diff hg_d) hg_ne hg_ord
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.1, hτ ▸ hres.2.2.2.2.1, hτ ▸ hres.2.2.2.2.2,
    by simpa [hf_eq] using hpole⟩

/-! ### Section 2: Shifts, Solutions, Right-Hand Sides, and Shared Helpers -/

/-- Shift tuple `![0, -1, 1]` for the non-homogeneous meromorphic-coefficient family. -/
def example43Shifts : Fin 3 → ℂ := ![0, -1, 1]
/-- Function-level unfolding of `example43Shifts`. -/
theorem example43Shifts_def : example43Shifts = ![0, -1, 1] := by rfl
/-- Pointwise evaluation of `example43Shifts`. -/
@[simp, grind =] theorem example43Shifts_apply (i : Fin 3) :
    example43Shifts i = (![0, -1, 1] : Fin 3 → ℂ) i := by rfl

/-- Injectivity of the shift tuple `example43Shifts = ![0, -1, 1]`. -/
theorem injective_example43Shifts : Function.Injective example43Shifts := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

/-- Explicit meromorphic solution `f(z) = exp(π^3 z^3) tan(π z)`. -/
noncomputable def example43Sol (z : ℂ) : ℂ :=
  exp ((Real.pi : ℂ) ^ 3 * z ^ 3) * tan ((Real.pi : ℂ) * z)
/-- Function-level unfolding of `example43Sol`. -/
theorem example43Sol_def : example43Sol = fun z ↦
    exp ((Real.pi : ℂ) ^ 3 * z ^ 3) * tan ((Real.pi : ℂ) * z) := by rfl
/-- Pointwise evaluation of `example43Sol`. -/
@[simp, grind =] theorem example43Sol_apply (z : ℂ) : example43Sol z =
    exp ((Real.pi : ℂ) ^ 3 * z ^ 3) * tan ((Real.pi : ℂ) * z) := by rfl

/-- Explicit entire solution `f(z) = exp(π^3 z^3)`. -/
noncomputable def example43Case2Sol (z : ℂ) : ℂ := exp ((Real.pi : ℂ) ^ 3 * z ^ 3)
/-- Function-level unfolding of `example43Case2Sol`. -/
theorem example43Case2Sol_def :
    example43Case2Sol = fun z ↦ exp ((Real.pi : ℂ) ^ 3 * z ^ 3) := by rfl
/-- Pointwise evaluation of `example43Case2Sol`. -/
@[simp, grind =] theorem example43Case2Sol_apply (z : ℂ) :
    example43Case2Sol z = exp ((Real.pi : ℂ) ^ 3 * z ^ 3) := by rfl

/-- Right-hand side `F(z) = tan(π z)`. -/
noncomputable def example43RHS12 (z : ℂ) : ℂ := tan ((Real.pi : ℂ) * z)
/-- Function-level unfolding of `example43RHS12`. -/
theorem example43RHS12_def : example43RHS12 = fun z ↦ tan ((Real.pi : ℂ) * z) := by rfl
/-- Pointwise evaluation of `example43RHS12`. -/
@[simp, grind =] theorem example43RHS12_apply (z : ℂ) :
    example43RHS12 z = tan ((Real.pi : ℂ) * z) := by rfl

/-- Right-hand side `F(z) = tan(π z) / exp(π^3 z^3)`. -/
noncomputable def example43RHS34 (z : ℂ) : ℂ :=
  tan ((Real.pi : ℂ) * z) / exp ((Real.pi : ℂ) ^ 3 * z ^ 3)
/-- Function-level unfolding of `example43RHS34`. -/
theorem example43RHS34_def : example43RHS34 = fun z ↦
    tan ((Real.pi : ℂ) * z) / exp ((Real.pi : ℂ) ^ 3 * z ^ 3) := by rfl
/-- Pointwise evaluation of `example43RHS34`. -/
@[simp, grind =] theorem example43RHS34_apply (z : ℂ) : example43RHS34 z =
    tan ((Real.pi : ℂ) * z) / exp ((Real.pi : ℂ) ^ 3 * z ^ 3) := by rfl

private noncomputable def exprA11 (z : ℂ) : ℂ :=
  exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3)
private noncomputable def exprA20 (z : ℂ) : ℂ := 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) *
  exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3)
private noncomputable def exprA10_34 (z : ℂ) : ℂ := exp (-2 * (Real.pi : ℂ) ^ 3 * z ^ 3 +
  3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3)

private lemma deriv_example43Sol {w : ℂ} (hw : cos ((Real.pi : ℂ) * w) ≠ 0) :
    deriv example43Sol w = (3 * (Real.pi : ℂ) ^ 3 * w ^ 2 * tan ((Real.pi : ℂ) * w) +
      (Real.pi : ℂ) / cos ((Real.pi : ℂ) * w) ^ 2) * exp ((Real.pi : ℂ) ^ 3 * w ^ 3) := by
  have h1 : HasDerivAt (fun z : ℂ ↦ exp ((Real.pi : ℂ) ^ 3 * z ^ 3))
      (exp ((Real.pi : ℂ) ^ 3 * w ^ 3) * ((Real.pi : ℂ) ^ 3 * (3 * w ^ 2))) w := by
    simpa using ((hasDerivAt_pow 3 w).const_mul ((Real.pi : ℂ) ^ 3)).cexp
  have h2 : HasDerivAt (fun z : ℂ ↦ tan ((Real.pi : ℂ) * z))
      (1 / cos ((Real.pi : ℂ) * w) ^ 2 * (Real.pi : ℂ)) w := by
    simpa [Function.comp_def] using
      (hasDerivAt_tan hw).comp w ((hasDerivAt_id' w).const_mul (Real.pi : ℂ))
  rw [example43Sol_def]; convert (h1.mul h2).deriv using 1; ring

private lemma codiscrete_cos_pi_ne_zero :
    ∀ᶠ z : ℂ in codiscrete ℂ, cos ((Real.pi : ℂ) * z) ≠ 0 := by
  have hcos_d : Differentiable ℂ (fun z : ℂ ↦ cos ((Real.pi : ℂ) * z)) := by fun_prop
  exact eventually_codiscrete_ne_zero_of_not_eventuallyEq_zero (mero_diff hcos_d)
    (not_cod_zero hcos_d.continuous.continuousAt (z₀ := 0) (by simp))

private lemma isMeroDiffDiffSolution_example43_tan (A : Fin 3 → Fin 2 → ℂ → ℂ) {E F : ℂ → ℂ}
    (h00 : A 0 0 = 0) (h21 : A 2 1 = 0) (h01 : ∀ z, A 0 1 z = -E z)
    (h11 : ∀ z, A 1 1 z = E z * exprA11 z) (h20 : ∀ z, A 2 0 z = E z * exprA20 z)
    (h10F : ∀ z, A 1 0 z * exp ((Real.pi : ℂ) ^ 3 * (z - 1) ^ 3) *
      tan ((Real.pi : ℂ) * z) = F z) :
    IsMeroDiffDiffSolution 2 1 A example43Shifts F example43Sol := by
  rw [isMeroDiffDiffSolution_iff]; refine ⟨(mero_diff (by fun_prop)).mul mero_tan_pi, ?_⟩
  filter_upwards [codiscrete_cos_pi_ne_zero] with z hcos_ne
  have hcos_sub : cos ((Real.pi : ℂ) * (z - 1)) = -cos ((Real.pi : ℂ) * z) := by
    rw [mul_sub, mul_one, cos_sub_pi]
  have htan_add : tan ((Real.pi : ℂ) * (z + 1)) = tan ((Real.pi : ℂ) * z) := by
    rw [mul_add, mul_one, tan_add_pi]
  have htan_sub : tan ((Real.pi : ℂ) * (z - 1)) = tan ((Real.pi : ℂ) * z) := by
    rw [mul_sub, mul_one, tan_sub_pi]
  rw [linDiffDiffEval_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [example43Shifts_apply, Matrix.cons_val, add_zero, Fin.val_zero, Fin.val_one,
    iteratedDeriv_zero, iteratedDeriv_one, h00, h21, Pi.zero_apply, zero_mul, zero_add]
  rw [show z + (-1 : ℂ) = z - 1 by ring, deriv_example43Sol hcos_ne,
    deriv_example43Sol (hcos_sub ▸ neg_ne_zero.mpr hcos_ne), example43Sol_apply,
    example43Sol_apply, h01 z, h11 z, h20 z, htan_sub, htan_add, hcos_sub, neg_sq, ← h10F z]
  have he1 : exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z +
      (Real.pi : ℂ) ^ 3) * exp ((Real.pi : ℂ) ^ 3 * (z - 1) ^ 3) =
      exp ((Real.pi : ℂ) ^ 3 * z ^ 3) := by rw [← exp_add]; congr 1; ring
  have he2 : exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z -
      (Real.pi : ℂ) ^ 3) * exp ((Real.pi : ℂ) ^ 3 * (z + 1) ^ 3) =
      exp ((Real.pi : ℂ) ^ 3 * z ^ 3) := by rw [← exp_add]; congr 1; ring
  dsimp [exprA11, exprA20]
  linear_combination (E z * (3 * (Real.pi : ℂ) ^ 3 * (z - 1) ^ 2 * tan ((Real.pi : ℂ) * z) +
    (Real.pi : ℂ) / cos ((Real.pi : ℂ) * z) ^ 2)) * he1 +
    (E z * (3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1)) * tan ((Real.pi : ℂ) * z)) * he2

private lemma isMeroDiffDiffSolution_example43_case34 (A : Fin 3 → Fin 2 → ℂ → ℂ) {E : ℂ → ℂ}
    (h00 : A 0 0 = 0) (h21 : A 2 1 = 0) (h01 : ∀ z, A 0 1 z = -E z)
    (h11 : ∀ z, A 1 1 z = E z * exprA11 z) (h20 : ∀ z, A 2 0 z = E z * exprA20 z)
    (h10 : ∀ z, A 1 0 z = exprA10_34 z) :
    IsMeroDiffDiffSolution 2 1 A example43Shifts example43RHS34 example43Sol :=
  isMeroDiffDiffSolution_example43_tan A h00 h21 h01 h11 h20 fun z ↦ by
    rw [h10 z, example43RHS34_apply,
      show exprA10_34 z * exp ((Real.pi : ℂ) ^ 3 * (z - 1) ^ 3) =
          (exp ((Real.pi : ℂ) ^ 3 * z ^ 3))⁻¹ by
        dsimp [exprA10_34]; rw [← exp_add, ← exp_neg]; congr 1; ring,
      div_eq_mul_inv, mul_comm (tan _)]

private lemma shared_growth_props :
    nevanlinnaOrder example43Sol = 3 ∧
      (Meromorphic example43RHS12 ∧ ¬ (example43RHS12 =ᶠ[codiscrete ℂ] 0) ∧
        nevanlinnaOrder example43RHS12 = 1) ∧
      (Meromorphic example43RHS34 ∧ ¬ (example43RHS34 =ᶠ[codiscrete ℂ] 0) ∧
        nevanlinnaOrder example43RHS34 = 3 ∧
        nevanlinnaType example43RHS34 = ENNReal.ofReal (Real.pi ^ 2)) ∧
      (Meromorphic exprA11 ∧ lowerOrder exprA11 = 2) ∧
      (Meromorphic exprA20 ∧ nevanlinnaOrder exprA20 = 2) ∧
      (Meromorphic exprA10_34 ∧ lowerOrder exprA10_34 = 3 ∧
        lowerType exprA10_34 = ENNReal.ofReal (2 * Real.pi ^ 2) ∧
        poleConvergenceExponent exprA10_34 = 0) := by
  have htan_ne : ¬ ((fun z : ℂ ↦ tan ((Real.pi : ℂ) * z)) =ᶠ[codiscrete ℂ] 0) :=
    not_cod_zero contAt_tan_pi_quarter (by rw [tan_pi_quarter]; exact one_ne_zero)
  have hsol : nevanlinnaOrder example43Sol = 3 := by
    rw [example43Sol_def]
    simpa using (cexp_mul_pow_mul_growth (pow_ne_zero 3 Real.pi_ne_zero) (by omega : 1 ≤ 3)
      mero_tan_pi htan_ne (by rw [tan_pi_growth.1]; norm_num)).2.2.1
  have hr34 : Meromorphic example43RHS34 ∧ ¬ (example43RHS34 =ᶠ[codiscrete ℂ] 0) ∧
      nevanlinnaOrder example43RHS34 = 3 ∧
      nevanlinnaType example43RHS34 = ENNReal.ofReal (Real.pi ^ 2) := by
    have heq : example43RHS34 = fun z ↦
        exp (((-(Real.pi ^ 3) : ℝ) : ℂ) * z ^ 3) * tan ((Real.pi : ℂ) * z) := by
      ext z; rw [example43RHS34_apply, div_eq_mul_inv, ← exp_neg]; push_cast; ring_nf
    have hg := cexp_mul_pow_mul_growth (neg_ne_zero.mpr (pow_ne_zero 3 Real.pi_ne_zero))
      (by omega : 1 ≤ 3) mero_tan_pi htan_ne (by rw [tan_pi_growth.1]; norm_num)
    have hpi : |-(Real.pi ^ 3)| / Real.pi = Real.pi ^ 2 := by
      rw [abs_neg, abs_of_pos (pow_pos Real.pi_pos 3)]; field_simp [Real.pi_ne_zero]
    rw [heq]; exact ⟨hg.1, hg.2.1, by simpa using hg.2.2.1, by rw [hg.2.2.2.2.1, hpi]⟩
  have h11 := cexp_poly2_growth (f := exprA11) (Or.inl rfl)
    (by positivity : (3 * Real.pi ^ 3 : ℝ) ≠ 0) 0 (-3 * (Real.pi : ℂ) ^ 3) ((Real.pi : ℂ) ^ 3)
    1 0 0 (fun _ ↦ rfl) (z₀ := 0) (by norm_num) (τ := 3 * Real.pi ^ 2)
    (by rw [abs_of_pos (by positivity)]; field_simp [Real.pi_ne_zero])
    (by ext z; simp only [exprA11, zero_mul, add_zero, one_mul]; push_cast; ring)
  have h20 := cexp_poly2_growth (f := exprA20) (Or.inl rfl)
    (neg_ne_zero.mpr (by positivity : (3 * Real.pi ^ 3 : ℝ) ≠ 0)) 0 (-3 * (Real.pi : ℂ) ^ 3)
    (-(Real.pi : ℂ) ^ 3) (-3 * (Real.pi : ℂ) ^ 3) (6 * (Real.pi : ℂ) ^ 3) 0 (fun _ ↦ rfl)
    (z₀ := 0) (by simp [Real.pi_ne_zero]) (τ := 3 * Real.pi ^ 2)
    (by rw [abs_neg, abs_of_pos (by positivity)]; field_simp [Real.pi_ne_zero])
    (by ext z; simp only [exprA20, zero_mul, add_zero]; push_cast; ring)
  have h34 := cexp_poly2_growth (f := exprA10_34) (Or.inr rfl)
    (neg_ne_zero.mpr (by positivity : (2 * Real.pi ^ 3 : ℝ) ≠ 0)) (3 * (Real.pi : ℂ) ^ 3)
    (-3 * (Real.pi : ℂ) ^ 3) ((Real.pi : ℂ) ^ 3) 1 0 0 (fun h ↦ by omega) (z₀ := 0)
    (by norm_num) (τ := 2 * Real.pi ^ 2)
    (by rw [abs_neg, abs_of_pos (by positivity)]; field_simp [Real.pi_ne_zero])
    (by ext z; simp only [exprA10_34, zero_mul, add_zero, one_mul]; push_cast; ring)
  exact ⟨hsol, example43RHS12_def ▸ ⟨mero_tan_pi, htan_ne, tan_pi_growth.1⟩, hr34,
    ⟨h11.1, by simpa using h11.2.2.1⟩, ⟨h20.1, by simpa using h20.2.1⟩,
    ⟨h34.1, by simpa using h34.2.2.1, h34.2.2.2.2.1, h34.2.2.2.2.2⟩⟩

private lemma example43_bound_no_other_max {A : Fin 3 → Fin 2 → ℂ → ℂ} {F : ℂ → ℂ}
    (hA : ∀ i j, Meromorphic (A i j)) (hF : Meromorphic F) (h10 : lowerOrder (A 1 0) = 3)
    (h11_le : lowerOrder (A 1 1) ≤ 3)
    (h11_lt : lowerOrder (A 1 1) = 3 → lowerType (A 1 1) < lowerType (A 1 0))
    (hF_le : nevanlinnaOrder F ≤ 3)
    (hF_lt : nevanlinnaOrder F = 3 →
      nevanlinnaType F < lowerType (A 1 0) ∧ lowerType (A 1 0) < ⊤)
    (h11_F : lowerOrder (A 1 1) = 3 → nevanlinnaOrder F = 3 → False)
    (hother : ∀ i j, (i, j) ≠ (1, 0) → (i, j) ≠ (1, 1) → nevanlinnaOrder (A i j) ≤ 2)
    (hpole : poleConvergenceExponent (A 1 0) < 3) (hF0 : ¬ (F =ᶠ[codiscrete ℂ] 0)) :
    ∀ f : ℂ → ℂ, IsMeroDiffDiffSolution 2 1 A example43Shifts F f →
      lowerOrder (A 1 0) ≤ nevanlinnaOrder f := fun f hf ↦ by
  classical
  have hfilt : (Finset.univ.filter fun q : Fin 3 × Fin 2 ↦
      q ≠ (1, 0) ∧ q ≠ (1, 1) ∧ nevanlinnaOrder (A q.1 q.2) = lowerOrder (A 1 0)) = ∅ := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and, h10]
    intro h1 h2 h3; exact absurd (h3 ▸ hother i j h1 h2) (by norm_num)
  have hex_false : ¬ ∃ i j, (i, j) ≠ (1, 0) ∧ (i, j) ≠ (1, 1) ∧
      nevanlinnaOrder (A i j) = lowerOrder (A 1 0) :=
    fun ⟨i, j, h1, h2, h3⟩ ↦ absurd (h10 ▸ h3 ▸ hother i j h1 h2) (by norm_num)
  exact theorem_1_2_nonhomogeneous (k := 1) (l := 1) (p := 1) hA hF
    (by rw [h10]; exact ENNReal.ofNat_lt_top) (by rwa [h10]) (by rwa [h10])
    (fun i j h1 h2 ↦ (hother i j h1 h2).trans (by rw [h10]; norm_num))
    (fun h ↦ h11_lt (h10 ▸ h.symm))
    (fun h ↦ by
      rw [hfilt, Finset.sum_empty, zero_add]; exact hF_lt (h10 ▸ h.resolve_left hex_false))
    (fun h1 h2 ↦ absurd (h10 ▸ h2.resolve_left hex_false) (h11_F (h10 ▸ h1.symm)))
    (by rwa [h10]) hf hF0

private lemma case13_shared_invariants (A : Fin 3 → Fin 2 → ℂ → ℂ) {F : ℂ → ℂ}
    (h00 : A 0 0 = fun _ ↦ 0) (h01 : A 0 1 = fun _ ↦ -1) (h21 : A 2 1 = fun _ ↦ 0)
    (h11 : A 1 1 = exprA11) (h20 : A 2 0 = exprA20)
    (h10_m : Meromorphic (A 1 0)) (h10_lo : lowerOrder (A 1 0) = 3)
    (h10_pole : poleConvergenceExponent (A 1 0) = 0)
    (hF_m : Meromorphic F) (hF_ne : ¬ (F =ᶠ[codiscrete ℂ] 0)) (hF_le : nevanlinnaOrder F ≤ 3)
    (hF_lt : nevanlinnaOrder F = 3 →
      nevanlinnaType F < lowerType (A 1 0) ∧ lowerType (A 1 0) < ⊤) :
    lowerOrder (A 1 1) = 2 ∧ nevanlinnaOrder (A 2 0) = 2 ∧ nevanlinnaOrder (A 0 0) = 0 ∧
      nevanlinnaOrder (A 0 1) = 0 ∧ nevanlinnaOrder (A 2 1) = 0 ∧
      (∀ f : ℂ → ℂ, IsMeroDiffDiffSolution 2 1 A example43Shifts F f →
        lowerOrder (A 1 0) ≤ nevanlinnaOrder f) := by
  obtain ⟨_, _, _, sh11, sh20, _⟩ := shared_growth_props
  have h11_lo : lowerOrder (A 1 1) = 2 := h11 ▸ sh11.2
  have hA_m := mero_mat32 (h00 ▸ Meromorphic.const 0) (h01 ▸ Meromorphic.const (-1)) h10_m
    (h11 ▸ sh11.1) (h20 ▸ sh20.1) (h21 ▸ Meromorphic.const 0)
  have h00_no : nevanlinnaOrder (A 0 0) = 0 := h00 ▸ nevanlinnaOrder_const 0
  have h01_no : nevanlinnaOrder (A 0 1) = 0 := h01 ▸ nevanlinnaOrder_const (-1)
  have h21_no : nevanlinnaOrder (A 2 1) = 0 := h21 ▸ nevanlinnaOrder_const 0
  have h20_no : nevanlinnaOrder (A 2 0) = 2 := h20 ▸ sh20.2
  exact ⟨h11_lo, h20_no, h00_no, h01_no, h21_no,
    example43_bound_no_other_max hA_m hF_m h10_lo (by rw [h11_lo]; norm_num)
      (fun h ↦ by rw [h11_lo] at h; norm_num at h) hF_le hF_lt
      (fun h _ ↦ by rw [h11_lo] at h; norm_num at h)
      (fun i j h1 h2 ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (by rw [h10_pole]; norm_num) hF_ne⟩

/-! ### Section 3: First Non-Homogeneous Meromorphic-Coefficient Case -/

/-- Coefficient matrix for the first non-homogeneous meromorphic-coefficient configuration. -/
noncomputable def example43Case1Coeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![0, fun _ ↦ -1], ![fun z ↦ exp (-(Real.pi : ℂ) ^ 3 * z ^ 3 +
      3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3),
    fun z ↦ exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z +
      (Real.pi : ℂ) ^ 3)], ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) *
    exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3), 0]]
/-- Function-level unfolding of `example43Case1Coeff`. -/
theorem example43Case1Coeff_def : example43Case1Coeff =
    ![![0, fun _ ↦ -1], ![fun z ↦ exp (-(Real.pi : ℂ) ^ 3 * z ^ 3 +
        3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3),
      fun z ↦ exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z +
        (Real.pi : ℂ) ^ 3)], ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) *
      exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z -
        (Real.pi : ℂ) ^ 3), 0]] := by rfl
/-- Pointwise evaluation of `example43Case1Coeff`. -/
@[simp, grind =] theorem example43Case1Coeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) :
    example43Case1Coeff i j z =
      (![![0, fun _ ↦ -1], ![fun z ↦ exp (-(Real.pi : ℂ) ^ 3 * z ^ 3 +
          3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3),
        fun z ↦ exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z +
          (Real.pi : ℂ) ^ 3)], ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) *
        exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z -
          (Real.pi : ℂ) ^ 3), 0]] : Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

/-- First non-homogeneous meromorphic-coefficient configuration (`(l, 0) = (1, 0)`,
`(k, p) = (1, 1)`), where `lowerOrder (A 1 0) = 3` strictly dominates all other orders and
`example43Sol` achieves the sharp lower bound `3`. -/
theorem example_4_3_case_1 :
    IsMeroDiffDiffSolution 2 1 example43Case1Coeff example43Shifts example43RHS12
        example43Sol ∧
      ¬ (example43RHS12 =ᶠ[codiscrete ℂ] 0) ∧
      lowerOrder (example43Case1Coeff 1 0) = 3 ∧
      poleConvergenceExponent (example43Case1Coeff 1 0) = 0 ∧
      lowerOrder (example43Case1Coeff 1 1) = 2 ∧
      nevanlinnaOrder (example43Case1Coeff 2 0) = 2 ∧
      nevanlinnaOrder (example43Case1Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example43Case1Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example43Case1Coeff 2 1) = 0 ∧
      nevanlinnaOrder example43RHS12 = 1 ∧
      nevanlinnaOrder example43Sol = 3 ∧
      (∀ f : ℂ → ℂ,
        IsMeroDiffDiffSolution 2 1 example43Case1Coeff example43Shifts example43RHS12 f →
          lowerOrder (example43Case1Coeff 1 0) ≤ nevanlinnaOrder f) ∧
      lowerOrder (example43Case1Coeff 1 0) ≤ nevanlinnaOrder example43Sol := by
  have hsol : IsMeroDiffDiffSolution 2 1 example43Case1Coeff example43Shifts example43RHS12
      example43Sol := by
    refine isMeroDiffDiffSolution_example43_tan example43Case1Coeff (E := fun _ ↦ (1 : ℂ))
      (by ext w; simp) (by ext w; simp) (fun _ ↦ by simp) (fun _ ↦ by simp [exprA11])
      (fun _ ↦ by simp [exprA20]) fun z ↦ ?_
    simp only [example43Case1Coeff_apply, Matrix.cons_val, example43RHS12_apply]
    rw [show exp (-(Real.pi : ℂ) ^ 3 * z ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
        3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3) *
        exp ((Real.pi : ℂ) ^ 3 * (z - 1) ^ 3) = 1 by
      rw [← exp_add, show -(Real.pi : ℂ) ^ 3 * z ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
        3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3 + (Real.pi : ℂ) ^ 3 * (z - 1) ^ 3 = 0 by
          ring, exp_zero], one_mul]
  have hA10_g := cexp_poly2_growth (f := example43Case1Coeff 1 0) (Or.inr rfl)
    (neg_ne_zero.mpr (pow_ne_zero 3 Real.pi_ne_zero)) (3 * (Real.pi : ℂ) ^ 3)
    (-3 * (Real.pi : ℂ) ^ 3) ((Real.pi : ℂ) ^ 3) 1 0 0 (fun h ↦ by omega) (z₀ := 0)
    (by norm_num) (τ := Real.pi ^ 2)
    (by rw [abs_neg, abs_of_pos (pow_pos Real.pi_pos 3)]; field_simp [Real.pi_ne_zero])
    (by ext z; simp only [example43Case1Coeff_apply, Matrix.cons_val, zero_mul, add_zero,
        one_mul]; push_cast; ring)
  have hA10_lo : lowerOrder (example43Case1Coeff 1 0) = 3 := by simpa using hA10_g.2.2.1
  obtain ⟨hsol_o, ⟨hF_m, hF_ne, hF_ord⟩, _, _, _, _⟩ := shared_growth_props
  obtain ⟨hA11_lo, hA20_no, hA00, hA01, hA21, hall⟩ := case13_shared_invariants
    example43Case1Coeff (by ext z; simp) (by ext z; simp) (by ext z; simp)
    (by ext z; simp [exprA11]) (by ext z; simp [exprA20]) hA10_g.1 hA10_lo hA10_g.2.2.2.2.2
    hF_m hF_ne (by rw [hF_ord]; norm_num) (fun h ↦ by rw [hF_ord] at h; norm_num at h)
  exact ⟨hsol, hF_ne, hA10_lo, hA10_g.2.2.2.2.2, hA11_lo, hA20_no, hA00, hA01, hA21, hF_ord,
    hsol_o, hall, hall example43Sol hsol⟩

/-! ### Section 4: Second Non-Homogeneous Configuration (Disproof and Repair) -/

/-- Unrepaired coefficient matrix from the printed second non-homogeneous configuration. -/
noncomputable def example43Case2UnrepairedCoeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![0, fun z ↦ -exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 + 3 * (Real.pi : ℂ) ^ 3 * z +
        (Real.pi : ℂ) ^ 3)], ![fun z ↦ exp (-(Real.pi : ℂ) ^ 3 * z ^ 3 +
      3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3) +
      (3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) - 3 * z ^ 2 * (Real.pi : ℂ) ^ 3 -
      (Real.pi : ℂ) * tan ((Real.pi : ℂ) * z) + (Real.pi : ℂ) / tan ((Real.pi : ℂ) * z)) *
      exp (-z ^ 3), fun z ↦ exp (-z ^ 3)],
    ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 + (Real.pi : ℂ) * tan ((Real.pi : ℂ) * z) +
      (Real.pi : ℂ) / tan ((Real.pi : ℂ) * z), 0]]
/-- Function-level unfolding of `example43Case2UnrepairedCoeff`. -/
theorem example43Case2UnrepairedCoeff_def : example43Case2UnrepairedCoeff =
    ![![0, fun z ↦ -exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 + 3 * (Real.pi : ℂ) ^ 3 * z +
          (Real.pi : ℂ) ^ 3)], ![fun z ↦ exp (-(Real.pi : ℂ) ^ 3 * z ^ 3 +
        3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3) +
        (3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) - 3 * z ^ 2 * (Real.pi : ℂ) ^ 3 -
        (Real.pi : ℂ) * tan ((Real.pi : ℂ) * z) + (Real.pi : ℂ) / tan ((Real.pi : ℂ) * z)) *
        exp (-z ^ 3), fun z ↦ exp (-z ^ 3)],
      ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 + (Real.pi : ℂ) * tan ((Real.pi : ℂ) * z) +
        (Real.pi : ℂ) / tan ((Real.pi : ℂ) * z), 0]] := by rfl
/-- Pointwise evaluation of `example43Case2UnrepairedCoeff`. -/
@[simp, grind =] theorem example43Case2UnrepairedCoeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) :
    example43Case2UnrepairedCoeff i j z =
      (![![0, fun z ↦ -exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 + 3 * (Real.pi : ℂ) ^ 3 * z +
            (Real.pi : ℂ) ^ 3)], ![fun z ↦ exp (-(Real.pi : ℂ) ^ 3 * z ^ 3 +
          3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3) +
          (3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) - 3 * z ^ 2 * (Real.pi : ℂ) ^ 3 -
          (Real.pi : ℂ) * tan ((Real.pi : ℂ) * z) + (Real.pi : ℂ) / tan ((Real.pi : ℂ) * z)) *
          exp (-z ^ 3), fun z ↦ exp (-z ^ 3)],
        ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 + (Real.pi : ℂ) * tan ((Real.pi : ℂ) * z) +
          (Real.pi : ℂ) / tan ((Real.pi : ℂ) * z), 0]] : Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

private lemma deriv_example43Case2Sol (w : ℂ) :
    deriv example43Case2Sol w = 3 * (Real.pi : ℂ) ^ 3 * w ^ 2 * example43Case2Sol w := by
  have h1 : HasDerivAt example43Case2Sol
      (exp ((Real.pi : ℂ) ^ 3 * w ^ 3) * ((Real.pi : ℂ) ^ 3 * (3 * w ^ 2))) w := by
    rw [example43Case2Sol_def]
    simpa using ((hasDerivAt_pow 3 w).const_mul ((Real.pi : ℂ) ^ 3)).cexp
  rw [h1.deriv, example43Case2Sol_apply]; ring

/-- Disproof of the unrepaired second non-homogeneous configuration: `f(z) = exp(π^3 z^3)` is
not a codiscrete solution for `example43Case2UnrepairedCoeff` and `F(z) = tan(π z)`. -/
theorem not_example_4_3_case_2_unrepaired :
    ¬ IsMeroDiffDiffSolution 2 1 example43Case2UnrepairedCoeff example43Shifts example43RHS12
      example43Case2Sol := fun hsol ↦ by
  let z₀ : ℂ := (1 / 4 : ℂ)
  let E₀ : ℂ → ℂ := fun z ↦ -exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 + 3 * (Real.pi : ℂ) ^ 3 * z +
        (Real.pi : ℂ) ^ 3) * (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 * example43Case2Sol z) +
      (exp (-(Real.pi : ℂ) ^ 3 * z ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
        3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3) + (3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) -
        3 * z ^ 2 * (Real.pi : ℂ) ^ 3) * exp (-z ^ 3)) * example43Case2Sol (z - 1) +
      exp (-z ^ 3) * (3 * (Real.pi : ℂ) ^ 3 * (z - 1) ^ 2 * example43Case2Sol (z - 1)) +
      3 * (Real.pi : ℂ) ^ 3 * z ^ 2 * example43Case2Sol (z + 1)
  let E₁ : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) * example43Case2Sol (z + 1) -
    (Real.pi : ℂ) * exp (-z ^ 3) * example43Case2Sol (z - 1)
  let E₂ : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) * example43Case2Sol (z + 1) +
    (Real.pi : ℂ) * exp (-z ^ 3) * example43Case2Sol (z - 1)
  have heval_eq : linDiffDiffEval 2 1 example43Case2UnrepairedCoeff example43Shifts
      example43Case2Sol = fun z ↦ E₀ z + E₁ z * tan ((Real.pi : ℂ) * z) +
        E₂ z / tan ((Real.pi : ℂ) * z) := by
    ext z; rw [linDiffDiffEval_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [example43Shifts_apply, Matrix.cons_val, add_zero, Fin.val_zero, Fin.val_one,
      iteratedDeriv_zero, iteratedDeriv_one, example43Case2UnrepairedCoeff_apply,
      deriv_example43Case2Sol, Pi.zero_apply]
    dsimp [E₀, E₁, E₂]; rw [show z + (-1 : ℂ) = z - 1 by ring]; ring
  have hc0 : ContinuousAt E₀ z₀ := by dsimp [E₀]; simp_rw [example43Case2Sol_apply]; fun_prop
  have hc1 : ContinuousAt E₁ z₀ := by dsimp [E₁]; simp_rw [example43Case2Sol_apply]; fun_prop
  have hc2 : ContinuousAt E₂ z₀ := by dsimp [E₂]; simp_rw [example43Case2Sol_apply]; fun_prop
  have hlhs_cont : ContinuousAt (linDiffDiffEval 2 1 example43Case2UnrepairedCoeff
      example43Shifts example43Case2Sol) z₀ :=
    heval_eq ▸ (hc0.add (hc1.mul contAt_tan_pi_quarter)).add
      (hc2.div contAt_tan_pi_quarter (tan_pi_quarter ▸ one_ne_zero))
  have hdiff_ne :
      linDiffDiffEval 2 1 example43Case2UnrepairedCoeff example43Shifts example43Case2Sol z₀ ≠
        example43RHS12 z₀ := by
    have he1 : exp (-(Real.pi : ℂ) ^ 3 * z₀ ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z₀ ^ 2 -
        3 * (Real.pi : ℂ) ^ 3 * z₀ + (Real.pi : ℂ) ^ 3) *
        exp ((Real.pi : ℂ) ^ 3 * (z₀ - 1) ^ 3) = 1 := by
      rw [← exp_add, show -(Real.pi : ℂ) ^ 3 * z₀ ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z₀ ^ 2 -
        3 * (Real.pi : ℂ) ^ 3 * z₀ + (Real.pi : ℂ) ^ 3 +
          (Real.pi : ℂ) ^ 3 * (z₀ - 1) ^ 3 = 0 by ring, exp_zero]
    have he2 : exp (3 * (Real.pi : ℂ) ^ 3 * z₀ ^ 2 + 3 * (Real.pi : ℂ) ^ 3 * z₀ +
        (Real.pi : ℂ) ^ 3) * exp ((Real.pi : ℂ) ^ 3 * z₀ ^ 3) =
        exp ((Real.pi : ℂ) ^ 3 * (z₀ + 1) ^ 3) := by rw [← exp_add]; congr 1; ring
    have heval : linDiffDiffEval 2 1 example43Case2UnrepairedCoeff example43Shifts
        example43Case2Sol z₀ = 1 + 2 * (Real.pi : ℂ) *
          exp ((Real.pi : ℂ) ^ 3 * (z₀ + 1) ^ 3) := by
      rw [heval_eq]; dsimp only
      rw [show tan ((Real.pi : ℂ) * z₀) = 1 from tan_pi_quarter, mul_one, div_one]
      dsimp [E₀, E₁, E₂]; simp only [example43Case2Sol_apply]
      linear_combination he1 - (3 * (Real.pi : ℂ) ^ 3 * z₀ ^ 2) * he2
    rw [heval, example43RHS12_apply, show tan ((Real.pi : ℂ) * z₀) = 1 from tan_pi_quarter]
    exact fun h1 ↦ mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      (exp_ne_zero _) (add_left_cancel (h1.trans (add_zero 1).symm))
  exact not_cod_zero (hlhs_cont.sub contAt_tan_pi_quarter) (sub_ne_zero.mpr hdiff_ne)
    (hsol.eventuallyEq.mono fun z hz ↦ sub_eq_zero.mpr hz)

/-- Repaired coefficient matrix for the second non-homogeneous meromorphic-coefficient
configuration. -/
noncomputable def example43Case2RepairedCoeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![0, fun _ ↦ -1], ![fun z ↦ tan ((Real.pi : ℂ) * z) *
      exp (-(Real.pi : ℂ) ^ 3 * (z - 1) ^ 3) - 3 * (Real.pi : ℂ) ^ 3 * (z - 1) ^ 2 *
      exp (-z ^ 3), fun z ↦ exp (-z ^ 3)], ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 *
    exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3), 0]]
/-- Function-level unfolding of `example43Case2RepairedCoeff`. -/
theorem example43Case2RepairedCoeff_def : example43Case2RepairedCoeff =
    ![![0, fun _ ↦ -1], ![fun z ↦ tan ((Real.pi : ℂ) * z) *
        exp (-(Real.pi : ℂ) ^ 3 * (z - 1) ^ 3) -
        3 * (Real.pi : ℂ) ^ 3 * (z - 1) ^ 2 * exp (-z ^ 3), fun z ↦ exp (-z ^ 3)],
      ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 * exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
        3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3), 0]] := by rfl
/-- Pointwise evaluation of `example43Case2RepairedCoeff`. -/
@[simp, grind =] theorem example43Case2RepairedCoeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) :
    example43Case2RepairedCoeff i j z =
      (![![0, fun _ ↦ -1], ![fun z ↦ tan ((Real.pi : ℂ) * z) *
          exp (-(Real.pi : ℂ) ^ 3 * (z - 1) ^ 3) -
          3 * (Real.pi : ℂ) ^ 3 * (z - 1) ^ 2 * exp (-z ^ 3), fun z ↦ exp (-z ^ 3)],
        ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 * exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
          3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3), 0]] :
        Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

private lemma example43Case2Repaired_A10_props :
    Meromorphic (example43Case2RepairedCoeff 1 0) ∧
      lowerOrder (example43Case2RepairedCoeff 1 0) = 3 ∧
      ENNReal.ofReal (Real.pi ^ 2 - 1 / Real.pi) ≤
        lowerType (example43Case2RepairedCoeff 1 0) ∧
      poleConvergenceExponent (example43Case2RepairedCoeff 1 0) = 1 := by
  let E₁ : ℂ → ℂ := fun z ↦ exp (-(Real.pi : ℂ) ^ 3 * (z - 1) ^ 3)
  let T₁ : ℂ → ℂ := fun z ↦ tan ((Real.pi : ℂ) * z) * E₁ z
  let T₂ : ℂ → ℂ := fun z ↦ -(3 * (Real.pi : ℂ) ^ 3 * (z - 1) ^ 2 * exp (-z ^ 3))
  have hE₁_d : Differentiable ℂ E₁ := by dsimp [E₁]; fun_prop
  have hT₁_m : Meromorphic T₁ := mero_tan_pi.mul (mero_diff hE₁_d)
  have hT₂_d : Differentiable ℂ T₂ := by dsimp [T₂]; fun_prop
  have hT₂_m : Meromorphic T₂ := mero_diff hT₂_d
  have hA10_eq : example43Case2RepairedCoeff 1 0 = T₁ + T₂ := by
    ext z; simp [T₁, T₂, E₁, sub_eq_add_neg]
  have hT₁_g : nevanlinnaOrder T₁ = 3 ∧ lowerOrder T₁ = 3 ∧
      lowerType T₁ = ENNReal.ofReal (Real.pi ^ 2) := by
    let q : ℂ → ℂ := fun z ↦ tan ((Real.pi : ℂ) * z) * exp
      (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 + (-3 * (Real.pi : ℂ) ^ 3) * z + (Real.pi : ℂ) ^ 3)
    have hq_m : Meromorphic q := mero_tan_pi.mul (mero_diff (by fun_prop))
    have hq_ne : ¬ (q =ᶠ[codiscrete ℂ] 0) :=
      not_cod_zero (contAt_tan_pi_quarter.mul (by fun_prop : Continuous _).continuousAt)
        (z₀ := 1 / 4) (by dsimp [q]; rw [tan_pi_quarter, one_mul]; exact exp_ne_zero _)
    have hq_o : nevanlinnaOrder q < (3 : ℝ≥0∞) :=
      ((nevanlinnaOrder_mul_le mero_tan_pi (mero_diff (by fun_prop))).trans
        (max_le (tan_pi_growth.1 ▸ by norm_num) (nevanlinnaOrder_cexp_quad_le _ _ _))).trans_lt
        (by norm_num)
    have hT₁_eq : T₁ = fun z ↦ exp (((-(Real.pi ^ 3) : ℝ) : ℂ) * z ^ 3) * q z := by
      ext z; dsimp [T₁, E₁, q]
      rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]; congr 2; push_cast; ring
    have hg := cexp_mul_pow_mul_growth (neg_ne_zero.mpr (pow_ne_zero 3 Real.pi_ne_zero))
      (by omega : 1 ≤ 3) hq_m hq_ne hq_o
    have hpi : |-(Real.pi ^ 3)| / Real.pi = Real.pi ^ 2 := by
      rw [abs_neg, abs_of_pos (pow_pos Real.pi_pos 3)]; field_simp [Real.pi_ne_zero]
    rw [hT₁_eq]; exact ⟨by simpa using hg.2.2.1, by simpa using hg.2.2.2.1,
      by rw [hg.2.2.2.2.2, hpi]⟩
  have hT₂_g := cexp_poly2_growth (f := T₂) (Or.inr rfl) (by norm_num : (-1 : ℝ) ≠ 0) 0 0 0
    (-3 * (Real.pi : ℂ) ^ 3) (6 * (Real.pi : ℂ) ^ 3) (-3 * (Real.pi : ℂ) ^ 3)
    (fun h ↦ by omega) (z₀ := 0) (by simp [Real.pi_ne_zero]) (τ := 1 / Real.pi) (by simp)
    (by ext z; dsimp [T₂]; push_cast; simp only [zero_mul, add_zero]; ring)
  have hchar_lb : ∀ {c : ℝ}, c < Real.pi ^ 2 - 1 / Real.pi →
      ∀ᶠ r : ℝ in atTop, c * r ^ 3 ≤ characteristic (example43Case2RepairedCoeff 1 0) ⊤ r := by
    intro c hc; set δ : ℝ := (Real.pi ^ 2 - 1 / Real.pi - c) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hT₁_lb := eventually_mul_le_characteristic_of_lt_lowerType (f := T₁)
      (c := max (Real.pi ^ 2 - δ) 0) (le_max_right _ _) (by
        rw [hT₁_g.2.2]; exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos Real.pi_pos 2)).mpr
          (max_lt (by linarith) (pow_pos Real.pi_pos 2)))
    have hT₂_ub := eventually_characteristic_le_type_mul (f := T₂)
      (by rw [hT₂_g.2.1]; norm_num) (by rw [hT₂_g.2.1]; exact ENNReal.ofNat_lt_top)
      (by rw [hT₂_g.2.2.2.1]; exact ENNReal.ofReal_lt_top) hδ
    have hlog_bd : ∀ᶠ r : ℝ in atTop, Real.log 2 ≤ δ * r ^ 3 :=
      ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop hδ).eventually_ge_atTop
        (Real.log 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hT₁_lb, hT₂_ub, hlog_bd] with r hr1 h1 h2 h3
    have htri := characteristic_add_top_le (hT₁_m.add hT₂_m) hT₂_m.neg hr1
    rw [show (T₁ + T₂) + -T₂ = T₁ by ext z; simp, characteristic_neg] at htri
    have h1' : (Real.pi ^ 2 - δ) * r ^ 3 ≤ characteristic T₁ ⊤ r :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (zero_le_one.trans hr1) 3)).trans
        (by simpa [hT₁_g.2.1, Real.rpow_natCast] using h1)
    have h2' : characteristic T₂ ⊤ r ≤ (1 / Real.pi + δ) * r ^ 3 := by
      have hto : (nevanlinnaType T₂).toReal = 1 / Real.pi := by
        rw [hT₂_g.2.2.2.1, ENNReal.toReal_ofReal (by positivity)]
      simpa [hT₂_g.2.1, hto, Real.rpow_natCast] using h2
    rw [hA10_eq]; dsimp [δ] at *; linarith
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi1 : 1 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
  have hlo_eq : lowerOrder (example43Case2RepairedCoeff 1 0) = 3 := by
    refine le_antisymm (hA10_eq ▸ (lowerOrder_le_nevanlinnaOrder _).trans
      ((nevanlinnaOrder_add_le hT₁_m hT₂_m).trans
        (max_le hT₁_g.1.le (by simpa using hT₂_g.2.1.le)))) ?_
    have hconst : (fun r : ℝ ↦ ENNReal.ofReal ((3 : ℝ) * Real.log r / Real.log r)) =ᶠ[atTop]
        fun _ ↦ (3 : ℝ≥0∞) := (eventually_gt_atTop (1 : ℝ)).mono fun r hr1 ↦ by
      dsimp only; rw [mul_div_cancel_right₀ _ (Real.log_pos hr1).ne']; norm_num
    rw [lowerOrder_def, ← (tendsto_const_nhds.congr' hconst.symm).liminf_eq]
    refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hchar_lb (c := 1) (by nlinarith)] with r hr1
      hrT
    rw [one_mul] at hrT
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.log_pos hr1).le)
    rw [Real.posLog_apply, max_eq_right (Real.log_nonneg ((one_le_pow₀ hr1.le).trans hrT)),
      show (3 : ℝ) * Real.log r = Real.log (r ^ 3) by rw [Real.log_pow]; ring]
    exact Real.log_le_log (pow_pos (zero_lt_one.trans hr1) 3) hrT
  have hlt_ge : ENNReal.ofReal (Real.pi ^ 2 - 1 / Real.pi) ≤
      lowerType (example43Case2RepairedCoeff 1 0) := by
    rw [lowerType_eq_of_pos_of_lt_top (by rw [hlo_eq]; norm_num)
        (by rw [hlo_eq]; exact ENNReal.ofNat_lt_top), hlo_eq, ENNReal.toReal_ofNat]
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    lift b to ℝ≥0 using (hb.trans_le le_top).ne
    have hb_lt : (b : ℝ) < Real.pi ^ 2 - 1 / Real.pi := by
      rw [← ENNReal.ofReal_coe_nnreal] at hb
      exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mp hb
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hchar_lb hb_lt] with r hr hrT
    rw [← ENNReal.ofReal_coe_nnreal (p := b)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (Real.rpow_pos_of_pos hr 3)).mpr
      (by simpa [Real.rpow_natCast] using hrT))
  have hpole : poleConvergenceExponent (example43Case2RepairedCoeff 1 0) = 1 := by
    refine le_antisymm ?_ (one_le_poleExp_piCos fun k ↦ ?_)
    · rw [poleConvergenceExponent_eq_limsup_unintegrated, ← tan_pi_growth.2,
        poleConvergenceExponent_eq_limsup_unintegrated]
      refine limsup_le_limsup ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Real.posLog_le_posLog
          (neg_one_lt_zero.le.trans (unintegratedCounting_nonneg _ r))
          (unintegratedCounting_mono_of_pointwise fun z _ ↦ ?_)) (Real.log_nonneg hr1)))
        (by isBoundedDefault) (by isBoundedDefault)
      have h1 := poleMultiplicity_add_le hT₁_m hT₂_m z
      have h2 := poleMultiplicity_mul_le mero_tan_pi (mero_diff hE₁_d) z
      have hE1 : poleMultiplicity E₁ z = 0 :=
        poleMultiplicity_eq_zero_of_analyticAt (hE₁_d.analyticAt z)
      have hT2 : poleMultiplicity T₂ z = 0 :=
        poleMultiplicity_eq_zero_of_analyticAt (hT₂_d.analyticAt z)
      rw [hA10_eq]; exact (h1.trans (Nat.add_le_add h2 (le_of_eq hT2))).trans (by rw [hE1]; omega)
    · have h1 : 1 ≤ poleMultiplicity T₁ (piCosZeroSeq k) := by
        rw [show T₁ = (fun z ↦ sin ((Real.pi : ℂ) * z) * E₁ z) /
            fun z ↦ cos ((Real.pi : ℂ) * z) from
          funext fun z ↦ by dsimp [T₁]; rw [tan_eq_sin_div_cos, div_mul_eq_mul_div]]
        exact one_le_poleMult_div_cos ((by fun_prop : Differentiable ℂ _).mul hE₁_d) k
          (mul_ne_zero (sin_pi_seq_ne k) (exp_ne_zero _))
      have h2 := poleMultiplicity_add_le (hT₁_m.add hT₂_m) hT₂_m.neg (piCosZeroSeq k)
      have h3 : poleMultiplicity (-T₂) (piCosZeroSeq k) = 0 :=
        poleMultiplicity_eq_zero_of_analyticAt (hT₂_d.neg.analyticAt _)
      rw [show (T₁ + T₂) + -T₂ = T₁ by ext z; simp, ← hA10_eq] at h2; omega
  exact ⟨hA10_eq ▸ hT₁_m.add hT₂_m, hlo_eq, hlt_ge, hpole⟩

/-- Repaired second non-homogeneous meromorphic-coefficient configuration (`(l, 0) = (1, 0)`,
`(k, p) = (1, 1)`), preserving `example43Case2Sol`, `example43RHS12`, and `A 1 1` together with
all lower-order, lower-type, and pole-convergence hypotheses. -/
theorem example_4_3_case_2_repaired :
    IsMeroDiffDiffSolution 2 1 example43Case2RepairedCoeff example43Shifts example43RHS12
        example43Case2Sol ∧
      ¬ (example43RHS12 =ᶠ[codiscrete ℂ] 0) ∧
      lowerOrder (example43Case2RepairedCoeff 1 0) = 3 ∧
      lowerOrder (example43Case2RepairedCoeff 1 1) = 3 ∧
      poleConvergenceExponent (example43Case2RepairedCoeff 1 0) = 1 ∧
      lowerOrder (example43Case2RepairedCoeff 2 0) = 2 ∧
      nevanlinnaOrder (example43Case2RepairedCoeff 2 0) = 2 ∧
      nevanlinnaOrder (example43Case2RepairedCoeff 0 0) = 0 ∧
      nevanlinnaOrder (example43Case2RepairedCoeff 0 1) = 0 ∧
      nevanlinnaOrder (example43Case2RepairedCoeff 2 1) = 0 ∧
      nevanlinnaOrder example43RHS12 = 1 ∧
      lowerType (example43Case2RepairedCoeff 1 1) = ENNReal.ofReal (1 / Real.pi) ∧
      ENNReal.ofReal (Real.pi ^ 2 - 1 / Real.pi) ≤
        lowerType (example43Case2RepairedCoeff 1 0) ∧
      lowerType (example43Case2RepairedCoeff 1 1) <
        lowerType (example43Case2RepairedCoeff 1 0) ∧
      nevanlinnaOrder example43Case2Sol = 3 ∧
      (∀ f : ℂ → ℂ, IsMeroDiffDiffSolution 2 1 example43Case2RepairedCoeff example43Shifts
          example43RHS12 f → lowerOrder (example43Case2RepairedCoeff 1 0) ≤ nevanlinnaOrder f) ∧
      lowerOrder (example43Case2RepairedCoeff 1 0) ≤ nevanlinnaOrder example43Case2Sol := by
  have hsol : IsMeroDiffDiffSolution 2 1 example43Case2RepairedCoeff example43Shifts
      example43RHS12 example43Case2Sol := by
    refine IsMeroDiffDiffSolution.of_differentiable_forall
      (by rw [example43Case2Sol_def]; fun_prop) fun z ↦ ?_
    rw [linDiffDiffEval_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [example43Shifts_apply, Matrix.cons_val, add_zero, Fin.val_zero, Fin.val_one,
      iteratedDeriv_zero, iteratedDeriv_one, example43Case2RepairedCoeff_apply,
      deriv_example43Case2Sol, example43Case2Sol_apply, example43RHS12_apply, Pi.zero_apply]
    have he1 : exp (-(Real.pi : ℂ) ^ 3 * (z - 1) ^ 3) *
        exp ((Real.pi : ℂ) ^ 3 * (z + (-1 : ℂ)) ^ 3) = 1 := by
      rw [← exp_add, show -(Real.pi : ℂ) ^ 3 * (z - 1) ^ 3 +
        (Real.pi : ℂ) ^ 3 * (z + (-1 : ℂ)) ^ 3 = 0 by ring, exp_zero]
    have he2 : exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z -
        (Real.pi : ℂ) ^ 3) * exp ((Real.pi : ℂ) ^ 3 * (z + 1) ^ 3) =
        exp ((Real.pi : ℂ) ^ 3 * z ^ 3) := by rw [← exp_add]; congr 1; ring
    linear_combination tan ((Real.pi : ℂ) * z) * he1 + (3 * (Real.pi : ℂ) ^ 3 * z ^ 2) * he2
  obtain ⟨hA10_m, hA10_lo, hA10_lt_ge, hA10_pole⟩ := example43Case2Repaired_A10_props
  have hA11_eq : example43Case2RepairedCoeff 1 1 = fun z ↦ exp (((-1 : ℝ) : ℂ) * z ^ 3) := by
    ext z; simp
  have hA11_lo : lowerOrder (example43Case2RepairedCoeff 1 1) = 3 :=
    hA11_eq ▸ lowerOrder_cexp_mul_pow (by norm_num) (by omega : 1 ≤ 3)
  have hA11_lt : lowerType (example43Case2RepairedCoeff 1 1) =
      ENNReal.ofReal (1 / Real.pi) := by
    rw [hA11_eq, lowerType_cexp_mul_pow (by norm_num) (by omega : 1 ≤ 3)]; simp
  have ht_lt : lowerType (example43Case2RepairedCoeff 1 1) <
      lowerType (example43Case2RepairedCoeff 1 0) := by
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have h1 : 1 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
    have hlt' : ENNReal.ofReal (1 / Real.pi) < ENNReal.ofReal (Real.pi ^ 2 - 1 / Real.pi) :=
      (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith)
    rw [hA11_lt]; exact hlt'.trans_le hA10_lt_ge
  have hA20_g := cexp_poly2_growth (f := example43Case2RepairedCoeff 2 0) (Or.inl rfl)
    (neg_ne_zero.mpr (by positivity : (3 * Real.pi ^ 3 : ℝ) ≠ 0)) 0 (-3 * (Real.pi : ℂ) ^ 3)
    (-(Real.pi : ℂ) ^ 3) 0 0 (3 * (Real.pi : ℂ) ^ 3) (fun _ ↦ rfl) (z₀ := 1)
    (by simp [Real.pi_ne_zero]) (τ := 3 * Real.pi ^ 2)
    (by rw [abs_neg, abs_of_pos (by positivity)]; field_simp [Real.pi_ne_zero])
    (by ext z; simp only [example43Case2RepairedCoeff_apply, Matrix.cons_val, zero_mul,
        zero_add]; push_cast; ring)
  have h00_eq : example43Case2RepairedCoeff 0 0 = fun _ ↦ (0 : ℂ) := by ext z; simp
  have h01_eq : example43Case2RepairedCoeff 0 1 = fun _ ↦ (-1 : ℂ) := by ext z; simp
  have h21_eq : example43Case2RepairedCoeff 2 1 = fun _ ↦ (0 : ℂ) := by ext z; simp
  have hA00 : nevanlinnaOrder (example43Case2RepairedCoeff 0 0) = 0 :=
    h00_eq ▸ nevanlinnaOrder_const 0
  have hA01 : nevanlinnaOrder (example43Case2RepairedCoeff 0 1) = 0 :=
    h01_eq ▸ nevanlinnaOrder_const (-1)
  have hA21 : nevanlinnaOrder (example43Case2RepairedCoeff 2 1) = 0 :=
    h21_eq ▸ nevanlinnaOrder_const 0
  obtain ⟨_, ⟨hF_m, hF_ne, hF_ord⟩, _, _, _, _⟩ := shared_growth_props
  have hsol_ord : nevanlinnaOrder example43Case2Sol = 3 := by
    rw [example43Case2Sol_def]; exact nevanlinnaOrder_cexp_mul_pow
      (pow_ne_zero 3 (ofReal_ne_zero.mpr Real.pi_ne_zero)) (by omega : 1 ≤ 3)
  have hA_m := mero_mat32 (h00_eq ▸ Meromorphic.const 0) (h01_eq ▸ Meromorphic.const (-1))
    hA10_m (hA11_eq ▸ mero_diff (by fun_prop)) hA20_g.1 (h21_eq ▸ Meromorphic.const 0)
  have hall := example43_bound_no_other_max hA_m hF_m hA10_lo (by rw [hA11_lo]) (fun _ ↦ ht_lt)
    (by rw [hF_ord]; norm_num) (fun h ↦ by rw [hF_ord] at h; norm_num at h)
    (fun _ h ↦ by rw [hF_ord] at h; norm_num at h)
    (fun i j h1 h2 ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (by rw [hA10_pole]; norm_num) hF_ne
  exact ⟨hsol, hF_ne, hA10_lo, hA11_lo, hA10_pole, by simpa using hA20_g.2.2.1,
    by simpa using hA20_g.2.1, hA00, hA01, hA21, hF_ord, hA11_lt, hA10_lt_ge, ht_lt, hsol_ord,
    hall, hall example43Case2Sol hsol⟩

/-! ### Section 5: Third and Fourth Non-Homogeneous Meromorphic-Coefficient Cases -/

/-- Coefficient matrix for the third non-homogeneous meromorphic-coefficient configuration. -/
noncomputable def example43Case3Coeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![0, fun _ ↦ -1], ![fun z ↦ exp (-2 * (Real.pi : ℂ) ^ 3 * z ^ 3 +
      3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3),
    fun z ↦ exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z +
      (Real.pi : ℂ) ^ 3)], ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) *
    exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3), 0]]
/-- Function-level unfolding of `example43Case3Coeff`. -/
theorem example43Case3Coeff_def : example43Case3Coeff =
    ![![0, fun _ ↦ -1], ![fun z ↦ exp (-2 * (Real.pi : ℂ) ^ 3 * z ^ 3 +
        3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3),
      fun z ↦ exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z +
        (Real.pi : ℂ) ^ 3)], ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) *
      exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z -
        (Real.pi : ℂ) ^ 3), 0]] := by rfl
/-- Pointwise evaluation of `example43Case3Coeff`. -/
@[simp, grind =] theorem example43Case3Coeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) :
    example43Case3Coeff i j z =
      (![![0, fun _ ↦ -1], ![fun z ↦ exp (-2 * (Real.pi : ℂ) ^ 3 * z ^ 3 +
          3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3),
        fun z ↦ exp (3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z +
          (Real.pi : ℂ) ^ 3)], ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) *
        exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z -
          (Real.pi : ℂ) ^ 3), 0]] : Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

/-- Third non-homogeneous meromorphic-coefficient configuration (`(l, 0) = (1, 0)`,
`(k, p) = (1, 1)`), where `lowerOrder (A 1 0) = nevanlinnaOrder F = 3 > 2 = lowerOrder (A 1 1)`
and `nevanlinnaType F = π^2 < 2π^2 = lowerType (A 1 0)`. -/
theorem example_4_3_case_3 :
    IsMeroDiffDiffSolution 2 1 example43Case3Coeff example43Shifts example43RHS34
        example43Sol ∧
      ¬ (example43RHS34 =ᶠ[codiscrete ℂ] 0) ∧
      lowerOrder (example43Case3Coeff 1 0) = 3 ∧
      lowerOrder (example43Case3Coeff 1 1) = 2 ∧
      nevanlinnaOrder (example43Case3Coeff 2 0) = 2 ∧
      nevanlinnaOrder (example43Case3Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example43Case3Coeff 0 1) = 0 ∧
      nevanlinnaOrder (example43Case3Coeff 2 1) = 0 ∧
      nevanlinnaOrder example43RHS34 = 3 ∧
      lowerType (example43Case3Coeff 1 0) = ENNReal.ofReal (2 * Real.pi ^ 2) ∧
      nevanlinnaType example43RHS34 = ENNReal.ofReal (Real.pi ^ 2) ∧
      nevanlinnaType example43RHS34 < lowerType (example43Case3Coeff 1 0) ∧
      poleConvergenceExponent (example43Case3Coeff 1 0) = 0 ∧
      nevanlinnaOrder example43Sol = 3 ∧
      (∀ f : ℂ → ℂ,
        IsMeroDiffDiffSolution 2 1 example43Case3Coeff example43Shifts example43RHS34 f →
          lowerOrder (example43Case3Coeff 1 0) ≤ nevanlinnaOrder f) ∧
      lowerOrder (example43Case3Coeff 1 0) ≤ nevanlinnaOrder example43Sol := by
  have hsol := isMeroDiffDiffSolution_example43_case34 example43Case3Coeff
    (E := fun _ ↦ (1 : ℂ)) (by ext w; simp) (by ext w; simp) (fun _ ↦ by simp)
    (fun _ ↦ by simp [exprA11]) (fun _ ↦ by simp [exprA20]) fun _ ↦ by simp [exprA10_34]
  obtain ⟨hsol_o, _, ⟨hF_m, hF_ne, hF_ord, hF_nt⟩, _, _, hA10_p⟩ := shared_growth_props
  have hA10_eq : example43Case3Coeff 1 0 = exprA10_34 := by ext z; simp [exprA10_34]
  have hA10_lo : lowerOrder (example43Case3Coeff 1 0) = 3 := hA10_eq ▸ hA10_p.2.1
  have hA10_lt : lowerType (example43Case3Coeff 1 0) = ENNReal.ofReal (2 * Real.pi ^ 2) :=
    hA10_eq ▸ hA10_p.2.2.1
  have hA10_pole : poleConvergenceExponent (example43Case3Coeff 1 0) = 0 :=
    hA10_eq ▸ hA10_p.2.2.2
  have ht_lt : nevanlinnaType example43RHS34 < lowerType (example43Case3Coeff 1 0) :=
    hF_nt ▸ hA10_lt ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith [pow_pos Real.pi_pos 2])
  obtain ⟨hA11_lo, hA20_no, hA00, hA01, hA21, hall⟩ := case13_shared_invariants
    example43Case3Coeff (by ext z; simp) (by ext z; simp) (by ext z; simp)
    (by ext z; simp [exprA11]) (by ext z; simp [exprA20]) (hA10_eq ▸ hA10_p.1) hA10_lo
    hA10_pole hF_m hF_ne (by rw [hF_ord])
    fun _ ↦ ⟨ht_lt, by rw [hA10_lt]; exact ENNReal.ofReal_lt_top⟩
  exact ⟨hsol, hF_ne, hA10_lo, hA11_lo, hA20_no, hA00, hA01, hA21, hF_ord, hA10_lt, hF_nt,
    ht_lt, hA10_pole, hsol_o, hall, hall example43Sol hsol⟩

/-- Coefficient matrix for the fourth non-homogeneous meromorphic-coefficient configuration. -/
noncomputable def example43Case4Coeff : Fin 3 → Fin 2 → ℂ → ℂ :=
  ![![0, fun z ↦ -exp (((Real.pi : ℂ) / 4 * z) ^ 3)], ![fun z ↦ exp (-2 * (Real.pi : ℂ) ^ 3 *
      z ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3),
    fun z ↦ exp (((Real.pi : ℂ) / 4 * z) ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
      3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3)],
    ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) * exp (((Real.pi : ℂ) / 4 * z) ^ 3 -
      3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3), 0]]
/-- Function-level unfolding of `example43Case4Coeff`. -/
theorem example43Case4Coeff_def : example43Case4Coeff =
    ![![0, fun z ↦ -exp (((Real.pi : ℂ) / 4 * z) ^ 3)], ![fun z ↦ exp (-2 * (Real.pi : ℂ) ^ 3 *
        z ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3),
      fun z ↦ exp (((Real.pi : ℂ) / 4 * z) ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
        3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3)],
      ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) * exp (((Real.pi : ℂ) / 4 * z) ^ 3 -
        3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3), 0]] :=
  by rfl
/-- Pointwise evaluation of `example43Case4Coeff`. -/
@[simp, grind =] theorem example43Case4Coeff_apply (i : Fin 3) (j : Fin 2) (z : ℂ) :
    example43Case4Coeff i j z = (![![0, fun z ↦ -exp (((Real.pi : ℂ) / 4 * z) ^ 3)],
      ![fun z ↦ exp (-2 * (Real.pi : ℂ) ^ 3 * z ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
          3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3),
        fun z ↦ exp (((Real.pi : ℂ) / 4 * z) ^ 3 + 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
          3 * (Real.pi : ℂ) ^ 3 * z + (Real.pi : ℂ) ^ 3)],
      ![fun z ↦ 3 * (Real.pi : ℂ) ^ 3 * (2 * z - 1) * exp (((Real.pi : ℂ) / 4 * z) ^ 3 -
        3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3), 0]] :
        Fin 3 → Fin 2 → ℂ → ℂ) i j z := by rfl

/-- Fourth non-homogeneous meromorphic-coefficient configuration (`(l, 0) = (1, 0)`,
`(k, p) = (1, 1)`), where `lowerOrder (A 1 0) = lowerOrder (A 1 1) = nevanlinnaOrder (A 0 1) =
nevanlinnaOrder (A 2 0) = nevanlinnaOrder F = 3` and `τ_1 + lowerType (A 1 1) = 67 π^2 / 64 <
2π^2 = lowerType (A 1 0)`. -/
theorem example_4_3_case_4 :
    IsMeroDiffDiffSolution 2 1 example43Case4Coeff example43Shifts example43RHS34
        example43Sol ∧
      ¬ (example43RHS34 =ᶠ[codiscrete ℂ] 0) ∧
      lowerOrder (example43Case4Coeff 1 0) = 3 ∧
      lowerOrder (example43Case4Coeff 1 1) = 3 ∧
      nevanlinnaOrder (example43Case4Coeff 0 1) = 3 ∧
      nevanlinnaOrder (example43Case4Coeff 2 0) = 3 ∧
      nevanlinnaOrder (example43Case4Coeff 0 0) = 0 ∧
      nevanlinnaOrder (example43Case4Coeff 2 1) = 0 ∧
      nevanlinnaOrder example43RHS34 = 3 ∧
      lowerType (example43Case4Coeff 1 0) = ENNReal.ofReal (2 * Real.pi ^ 2) ∧
      nevanlinnaType (example43Case4Coeff 0 1) = ENNReal.ofReal (Real.pi ^ 2 / 64) ∧
      nevanlinnaType (example43Case4Coeff 2 0) = ENNReal.ofReal (Real.pi ^ 2 / 64) ∧
      lowerType (example43Case4Coeff 1 1) = ENNReal.ofReal (Real.pi ^ 2 / 64) ∧
      nevanlinnaType example43RHS34 = ENNReal.ofReal (Real.pi ^ 2) ∧
      nevanlinnaType (example43Case4Coeff 0 1) + nevanlinnaType (example43Case4Coeff 2 0) +
        nevanlinnaType example43RHS34 + lowerType (example43Case4Coeff 1 1) =
        ENNReal.ofReal (67 * Real.pi ^ 2 / 64) ∧
      nevanlinnaType (example43Case4Coeff 0 1) + nevanlinnaType (example43Case4Coeff 2 0) +
        nevanlinnaType example43RHS34 + lowerType (example43Case4Coeff 1 1) <
        lowerType (example43Case4Coeff 1 0) ∧
      poleConvergenceExponent (example43Case4Coeff 1 0) = 0 ∧
      nevanlinnaOrder example43Sol = 3 ∧
      (∀ f : ℂ → ℂ,
        IsMeroDiffDiffSolution 2 1 example43Case4Coeff example43Shifts example43RHS34 f →
          lowerOrder (example43Case4Coeff 1 0) ≤ nevanlinnaOrder f) ∧
      lowerOrder (example43Case4Coeff 1 0) ≤ nevanlinnaOrder example43Sol := by
  classical
  let E : ℂ → ℂ := fun z ↦ exp (((Real.pi : ℂ) / 4 * z) ^ 3)
  have hsol := isMeroDiffDiffSolution_example43_case34 example43Case4Coeff (E := E)
    (by ext w; simp) (by ext w; simp) (fun _ ↦ by simp [E])
    (fun z ↦ by simp only [example43Case4Coeff_apply, Matrix.cons_val, E, exprA11, ← exp_add]
                congr 1; ring)
    (fun z ↦ by
      simp only [example43Case4Coeff_apply, Matrix.cons_val, E, exprA20]
      rw [show exp (((Real.pi : ℂ) / 4 * z) ^ 3 - 3 * (Real.pi : ℂ) ^ 3 * z ^ 2 -
          3 * (Real.pi : ℂ) ^ 3 * z - (Real.pi : ℂ) ^ 3) = E z *
          exp (-3 * (Real.pi : ℂ) ^ 3 * z ^ 2 - 3 * (Real.pi : ℂ) ^ 3 * z -
            (Real.pi : ℂ) ^ 3) by dsimp [E]; rw [← exp_add]; congr 1; ring]; ring)
    fun _ ↦ by simp [exprA10_34]
  obtain ⟨hsol_o, _, ⟨hF_m, hF_ne, hF_ord, hF_nt⟩, _, _, hA10_p⟩ := shared_growth_props
  have hA10_eq : example43Case4Coeff 1 0 = exprA10_34 := by ext z; simp [exprA10_34]
  have hA10_lo : lowerOrder (example43Case4Coeff 1 0) = 3 := hA10_eq ▸ hA10_p.2.1
  have hA10_lt : lowerType (example43Case4Coeff 1 0) = ENNReal.ofReal (2 * Real.pi ^ 2) :=
    hA10_eq ▸ hA10_p.2.2.1
  have hA10_pole : poleConvergenceExponent (example43Case4Coeff 1 0) = 0 :=
    hA10_eq ▸ hA10_p.2.2.2
  have h64_ne : (Real.pi ^ 3 / 64 : ℝ) ≠ 0 := by positivity
  have hpi64 : |Real.pi ^ 3 / 64| / Real.pi = Real.pi ^ 2 / 64 := by
    rw [abs_of_pos (by positivity)]; field_simp [Real.pi_ne_zero]
  have hA01_g := cexp_poly2_growth (f := example43Case4Coeff 0 1) (Or.inr rfl) h64_ne 0 0 0
    (-1) 0 0 (fun h ↦ by omega) (z₀ := 0) (by norm_num) hpi64 (by
      ext z; simp only [example43Case4Coeff_apply, Matrix.cons_val, zero_mul, add_zero]
      push_cast; ring)
  have hA11_g := cexp_poly2_growth (f := example43Case4Coeff 1 1) (Or.inr rfl) h64_ne
    (3 * (Real.pi : ℂ) ^ 3) (-3 * (Real.pi : ℂ) ^ 3) ((Real.pi : ℂ) ^ 3) 1 0 0
    (fun h ↦ by omega) (z₀ := 0) (by norm_num) hpi64 (by
      ext z; simp only [example43Case4Coeff_apply, Matrix.cons_val, zero_mul, add_zero,
        one_mul]; push_cast; ring)
  have hA20_g := cexp_poly2_growth (f := example43Case4Coeff 2 0) (Or.inr rfl) h64_ne
    (-3 * (Real.pi : ℂ) ^ 3) (-3 * (Real.pi : ℂ) ^ 3) (-(Real.pi : ℂ) ^ 3)
    (-3 * (Real.pi : ℂ) ^ 3) (6 * (Real.pi : ℂ) ^ 3) 0 (fun h ↦ by omega) (z₀ := 0)
    (by simp [Real.pi_ne_zero]) hpi64 (by
      ext z; simp only [example43Case4Coeff_apply, Matrix.cons_val, zero_mul, add_zero]
      push_cast; ring)
  have hA01_no : nevanlinnaOrder (example43Case4Coeff 0 1) = 3 := by simpa using hA01_g.2.1
  have hA11_lo : lowerOrder (example43Case4Coeff 1 1) = 3 := by simpa using hA11_g.2.2.1
  have hA20_no : nevanlinnaOrder (example43Case4Coeff 2 0) = 3 := by simpa using hA20_g.2.1
  have h00_eq : example43Case4Coeff 0 0 = fun _ ↦ (0 : ℂ) := by ext z; simp
  have h21_eq : example43Case4Coeff 2 1 = fun _ ↦ (0 : ℂ) := by ext z; simp
  have hA00 : nevanlinnaOrder (example43Case4Coeff 0 0) = 0 := h00_eq ▸ nevanlinnaOrder_const 0
  have hA21 : nevanlinnaOrder (example43Case4Coeff 2 1) = 0 := h21_eq ▸ nevanlinnaOrder_const 0
  have hsum_eq : nevanlinnaType (example43Case4Coeff 0 1) +
      nevanlinnaType (example43Case4Coeff 2 0) + nevanlinnaType example43RHS34 +
      lowerType (example43Case4Coeff 1 1) = ENNReal.ofReal (67 * Real.pi ^ 2 / 64) := by
    rw [hA01_g.2.2.2.1, hA20_g.2.2.2.1, hF_nt, hA11_g.2.2.2.2.1,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hsum_lt : nevanlinnaType (example43Case4Coeff 0 1) +
      nevanlinnaType (example43Case4Coeff 2 0) + nevanlinnaType example43RHS34 +
      lowerType (example43Case4Coeff 1 1) < lowerType (example43Case4Coeff 1 0) :=
    hsum_eq ▸ hA10_lt ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith [pow_pos Real.pi_pos 2])
  have hA_m := mero_mat32 (h00_eq ▸ Meromorphic.const 0) hA01_g.1 (hA10_eq ▸ hA10_p.1)
    hA11_g.1 hA20_g.1 (h21_eq ▸ Meromorphic.const 0)
  have hall : ∀ f : ℂ → ℂ,
      IsMeroDiffDiffSolution 2 1 example43Case4Coeff example43Shifts example43RHS34 f →
        lowerOrder (example43Case4Coeff 1 0) ≤ nevanlinnaOrder f := fun _ hf ↦ by
    have hsum_part : (∑ q ∈ Finset.univ with q ≠ (1, 0) ∧ q ≠ (1, 1) ∧
          nevanlinnaOrder (example43Case4Coeff q.1 q.2) =
            lowerOrder (example43Case4Coeff 1 0),
        nevanlinnaType (example43Case4Coeff q.1 q.2)) =
        nevanlinnaType (example43Case4Coeff 0 1) + nevanlinnaType (example43Case4Coeff 2 0) := by
      have hfilt : (Finset.univ.filter fun q : Fin 3 × Fin 2 ↦ q ≠ (1, 0) ∧ q ≠ (1, 1) ∧
          nevanlinnaOrder (example43Case4Coeff q.1 q.2) =
            lowerOrder (example43Case4Coeff 1 0)) = {(0, 1), (2, 0)} := by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [hA10_lo, hA00, hA01_no, hA20_no, hA21]
      rw [hfilt, Finset.sum_pair (by decide)]
    exact theorem_1_2_nonhomogeneous (k := 1) (l := 1) (p := 1) hA_m hF_m
      (by rw [hA10_lo]; exact ENNReal.ofNat_lt_top) (by rw [hA11_lo, hA10_lo])
      (by rw [hF_ord, hA10_lo]) (fun i j h1 h2 ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun _ ↦ le_add_self.trans_lt hsum_lt)
      (fun _ ↦ by rw [hsum_part]; exact ⟨le_self_add.trans_lt hsum_lt,
        by rw [hA10_lt]; exact ENNReal.ofReal_lt_top⟩)
      (fun _ _ ↦ ⟨by rwa [hsum_part], by rw [hA10_lt]; exact ENNReal.ofReal_lt_top⟩)
      (by rw [hA10_pole, hA10_lo]; norm_num) hf hF_ne
  exact ⟨hsol, hF_ne, hA10_lo, hA11_lo, hA01_no, hA20_no, hA00, hA21, hF_ord, hA10_lt,
    hA01_g.2.2.2.1, hA20_g.2.2.2.1, hA11_g.2.2.2.2.1, hF_nt, hsum_eq, hsum_lt, hA10_pole, hsol_o,
    hall, hall example43Sol hsol⟩

end Papers.arxiv_2106_00101
