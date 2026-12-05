module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12094.Defs
public import Papers.arxiv_2107_12094.ClientSymmetric
public import Papers.arxiv_2107_12094.ClientHeterogeneous
public import Papers.arxiv_2107_12094.ConditionalPayoff

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2107_12094.Calculus

/-!
# Necessary Condition for Symmetric Oligopoly Nash Equilibria (`arXiv:2107.12094`, Lemma 2.14)

Formalizes Lemma 2.14 (`\label{lem:dealer:oli:unique}`, `July26.tex:378-389, 861-915`):
every symmetric Nash equilibrium `P_*` for `K ≥ 2` dealers has square-integrable equilibrium
client demand `n^{P_*} ∈ L²(f)`, finite expected dealer payoff under any compatible deviation,
a Fubini change-of-variables representation, and marginal prices `deriv P_*` satisfying the
oligopoly equilibrium ODE `\label{eq:lem:dealer:oli:unique:ODE}` with nonvanishing denominators
on `(-∞, 0)` and `(0, ∞)`.

## Main declarations

- `optTradeHet_abs_le_linear_of_mem_Ioo`, `exists_linear_bound_optTradeHet`: universal linear
  growth bound on `optTradeHet K γc P y k` for any compatible profile `P`.
- `integrable_sq_optTradeHet_of_areCompatible`, `integrable_sq_optTradeSym_of_isAdmissible`,
  `integrable_dealerPayoffOli_of_areCompatible`, `dealerPayoffOli_eq_integral_of_areCompatible`,
  `exists_finite_dealerPayoffOli_of_isAdmissible`: square-integrability and finite payoffs.
- `oliEffY`, `oliEtaMinus`, `oliEtaPlus`, `dealerPayoffOli_eq_fubini`: layer-cake Fubini
  representation of `dealerPayoffOli` when `P₁` matches the limiting slopes of `P_*`.
- `lem_oli_unique_of_assMon`, `lem_oli_unique_of_assType`: Lemma `\label{lem:dealer:oli:unique}`
  under `AssG g ∧ AssMon f g` and under `AssType`.
-/

public section

open Filter intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_12094

section HelpersAndLinearBounds

private lemma assMon_parts {f g : ℝ → ℝ} (hMon : AssMon f g) :
    (∀ y, 0 < f y) ∧ Continuous f ∧ Integrable f volume ∧
      Integrable (fun y ↦ y ^ 2 * f y) volume := by
  rw [assMon_def, assMonLiteral_def] at hMon
  rcases hMon with ⟨⟨h1, h2, h3, _, h5, _⟩, _⟩; exact ⟨h1, h2, h3, h5⟩

private lemma integrable_gf {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    Integrable (fun y ↦ g y * f y) volume ∧ Integrable (fun y ↦ g y ^ 2 * f y) volume := by
  rcases assG_iff.mp hG with ⟨hg_cd, C, _, hCg⟩
  have h1 : Integrable (fun y ↦ |y| * f y) volume := (hf_int.add hf2_int).mono'
    (continuous_abs.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, (hf_pos y).le])
  refine ⟨((hf_int.add h1).const_mul C).mono' (hg_cd.continuous.mul hf_cont).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
        exact (mul_le_mul_of_nonneg_right (hCg y) (hf_pos y).le).trans_eq (by ring)),
    ((hf_int.add hf2_int).const_mul (2 * C ^ 2)).mono'
      ((hg_cd.continuous.pow 2).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
        have hb : g y ^ 2 ≤ (C * (1 + |y|)) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCg y) 2
        exact (mul_le_mul_of_nonneg_right (show g y ^ 2 ≤ 2 * C ^ 2 * (1 + y ^ 2) by
          nlinarith [hb, sq_nonneg (|y| - 1), sq_abs y, sq_nonneg C])
          (hf_pos y).le).trans_eq (by ring))⟩

private lemma eff_pos_and_deriv {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      (∀ y, HasDerivAt (effCDF f) (f y) y) ∧ (∀ y, HasDerivAt (effSurvival f) (-f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Iic x, g t * f t) (g y * f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, g t * f t) (-(g y * f y)) y) := by
  obtain ⟨hgf_int, _⟩ := integrable_gf hG hf_pos hf_cont hf_int hf2_int
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Set.Ioc a b ⊆ s) :
      0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hIic {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Iic x, h t) (h y) y :=
    (show (fun x ↦ ∫ t in Set.Iic x, h t) = fun x ↦ (∫ t in Set.Iic (0 : ℝ), h t) +
        ∫ t in (0 : ℝ)..x, h t from funext fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [← Iic_union_Ioc_eq_Iic hx, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn, intervalIntegral.integral_of_le hx]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := x) (b := x) (c := 0) le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn
        rw [Iic_union_Ioc_eq_Iic hx] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]; linarith) ▸
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).const_add _
  have hIoi {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, h t) (-h y) y :=
    (show (fun x ↦ ∫ t in Set.Ioi x, h t) = fun x ↦ (∫ t, h t) - ∫ t in Set.Iic x, h t from
      funext fun x ↦ by
        have hs := integral_add_compl (measurableSet_Iic (a := x)) hi
        rw [Set.compl_Iic] at hs; linarith) ▸ ((hIic hc hi y).const_sub _).congr_deriv (by ring)
  have hgf_c := (assG_iff.mp hG).1.continuous.mul hf_cont
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    fun y ↦ (hIic hf_cont hf_int y).congr_of_eventuallyEq (Eventually.of_forall (effCDF_def f)),
    fun y ↦ (hIoi hf_cont hf_int y).congr_of_eventuallyEq
      (Eventually.of_forall (effSurvival_def f)),
    fun y ↦ hIic hgf_c hgf_int y, fun y ↦ hIoi hgf_c hgf_int y⟩

private lemma areCompatible_const_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) :
    AreCompatible K γc (fun _ : Fin K ↦ P) := by
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  refine (areCompatible_iff_slopeLims hK hγc (fun _ ↦ hP)).mpr ?_
  rw [compatLeftLim_def, compatRightLim_def, iSup_const, iInf_const]
  exact (leftSlopeLim_lt_leftZeroDeriv hK hγc hP).trans_le
    ((EReal.coe_le_coe_iff.mpr (leftZeroDeriv_le_rightZeroDeriv hK hγc hP)).trans
      (rightZeroDeriv_lt_rightSlopeLim hK hγc hP).le)

private lemma optTradeHet_const_eq_optTradeSym {K : ℕ} {γc : ℝ} {P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) (y : ℝ) (k : Fin K) :
    optTradeHet K γc (fun _ : Fin K ↦ P) y k = optTradeSym K γc P y := by
  have hcomp := areCompatible_const_of_isAdmissible hK hγc hP
  have hmax : IsMaxOn (clientPayoff K γc (fun _ : Fin K ↦ P) y) univ
      (fun _ ↦ optTradeSym K γc P y) := fun v hv ↦ by
    simpa only [clientPayoffSym_apply, clientPayoff_apply] using
      hP.isMaxOn_optTradeSym (by omega : 1 ≤ K) y hv
  exact (congrFun (eq_optTradeHet_of_isMaxOn hK hγc hcomp hmax) k).symm

/-- Universal linear bound on heterogeneous optimal trades anchored at any `m₀` inside
`(compatLeftLim P, compatRightLim P)` (`July26.tex:868`). -/
theorem optTradeHet_abs_le_linear_of_mem_Ioo {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hcomp : AreCompatible K γc P) {m₀ : ℝ}
    (hm₀L : compatLeftLim P < (m₀ : EReal)) (hm₀R : (m₀ : EReal) < compatRightLim P)
    (y : ℝ) (k : Fin K) :
    |optTradeHet K γc P y k| ≤
      (|y| + |m₀|) / γc + ∑ j : Fin K, |(marginalInv (P j) (m₀ : EReal)).toReal| := by
  let n := optTradeHet K γc P y
  let n₀ : Fin K → ℝ := fun j ↦ (marginalInv (P j) (m₀ : EReal)).toReal
  have hS_nn : 0 ≤ ∑ j : Fin K, |n₀ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases eq_or_ne (n k) 0 with hk0 | hk
  · rw [show optTradeHet K γc P y k = 0 from hk0, abs_zero]; positivity
  have hP := (areCompatible_iff.mp hcomp).1
  let m := deriv (P k) (n k)
  have him : n k ∈ (fun z : ℝ ↦ optTradeHet K γc P z k) ''
      {z : ℝ | optTradeHet K γc P z k ≠ 0} := ⟨y, hk, rfl⟩
  rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k] at him
  rcases him with ⟨_, hmL, hmR⟩
  have hle_left (j : Fin K) : leftSlopeLim (P j) ≤ compatLeftLim P := by
    rw [compatLeftLim_def]; exact le_iSup (leftSlopeLim ∘ P) j
  have hle_right (j : Fin K) : compatRightLim P ≤ rightSlopeLim (P j) := by
    rw [compatRightLim_def]; exact iInf_le (rightSlopeLim ∘ P) j
  have hm_eq (j : Fin K) : n j = (marginalInv (P j) (m : EReal)).toReal :=
    optTradeHet_eq_marginalInv_of_ne_zero hK hγc hcomp hk j
  have hmono_le (j : Fin K) (hmm : m ≤ m₀) : n j ≤ n₀ j := by
    rw [hm_eq j]
    exact EReal.toReal_le_toReal (monotone_marginalInv (P j) (EReal.coe_le_coe_iff.mpr hmm))
      (marginalInv_ne_bot_of_mem_Ioo hK hγc (hP j) ((hle_left j).trans_lt hmL))
      (marginalInv_ne_top_of_mem_Ioo hK hγc (hP j) (hm₀R.trans_le (hle_right j)))
  have hmono_ge (j : Fin K) (hmm : m₀ ≤ m) : n₀ j ≤ n j := by
    rw [hm_eq j]
    exact EReal.toReal_le_toReal (monotone_marginalInv (P j) (EReal.coe_le_coe_iff.mpr hmm))
      (marginalInv_ne_bot_of_mem_Ioo hK hγc (hP j) ((hle_left j).trans_lt hm₀L))
      (marginalInv_ne_top_of_mem_Ioo hK hγc (hP j) (hmR.trans_le (hle_right j)))
  have hfoc : m + γc * n k + γc * ∑ j ∈ Finset.univ.erase k, n j = y := by
    have h1 := optTradeHet_foc hK hγc hcomp hk
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h1
    dsimp [m, n]; linarith
  have hsum_abs : |∑ j ∈ Finset.univ.erase k, n₀ j| ≤ ∑ j : Fin K, |n₀ j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _)
  have hk_le : |n₀ k| ≤ ∑ j : Fin K, |n₀ j| :=
    Finset.single_le_sum (f := fun j ↦ |n₀ j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
  rcases lt_or_gt_of_ne hk with hn_neg | hn_pos
  · rw [abs_of_neg hn_neg]
    rcases le_or_gt m₀ m with hmm | hmm
    · have h1 := hmono_ge k hmm; have h5 : (0 : ℝ) ≤ (|y| + |m₀|) / γc := by positivity
      linarith [neg_le_abs (n₀ k)]
    · have hsum_le : ∑ j ∈ Finset.univ.erase k, n j ≤ ∑ j ∈ Finset.univ.erase k, n₀ j :=
        Finset.sum_le_sum fun j _ ↦ hmono_le j hmm.le
      have hmul : -γc * n k ≤ m₀ - y + γc * ∑ j ∈ Finset.univ.erase k, n₀ j := by
        have := mul_le_mul_of_nonneg_left hsum_le hγc.le; linarith
      have hdiv : -n k ≤ (m₀ - y) / γc + ∑ j ∈ Finset.univ.erase k, n₀ j := by
        refine le_of_mul_le_mul_left ?_ hγc
        rw [mul_add, mul_div_cancel₀ _ hγc.ne']; linarith
      have hy2 : (m₀ - y) / γc ≤ (|y| + |m₀|) / γc :=
        div_le_div_of_nonneg_right (by linarith [neg_le_abs y, le_abs_self m₀]) hγc.le
      linarith [(le_abs_self _).trans hsum_abs]
  · rw [abs_of_pos hn_pos]
    rcases le_or_gt m m₀ with hmm | hmm
    · have h1 := hmono_le k hmm; have h4 : (0 : ℝ) ≤ (|y| + |m₀|) / γc := by positivity
      linarith [le_abs_self (n₀ k)]
    · have hsum_le : ∑ j ∈ Finset.univ.erase k, n₀ j ≤ ∑ j ∈ Finset.univ.erase k, n j :=
        Finset.sum_le_sum fun j _ ↦ hmono_ge j hmm.le
      have hmul : γc * n k ≤ y - m₀ - γc * ∑ j ∈ Finset.univ.erase k, n₀ j := by
        have := mul_le_mul_of_nonneg_left hsum_le hγc.le; linarith
      have hdiv : n k ≤ (y - m₀) / γc - ∑ j ∈ Finset.univ.erase k, n₀ j := by
        refine le_of_mul_le_mul_left ?_ hγc
        rw [mul_sub, mul_div_cancel₀ _ hγc.ne']; linarith
      have hy2 : (y - m₀) / γc ≤ (|y| + |m₀|) / γc :=
        div_le_div_of_nonneg_right (by linarith [le_abs_self y, neg_le_abs m₀]) hγc.le
      linarith [(neg_le_abs _).trans hsum_abs]

/-- For any compatible profile `P`, `optTradeHet K γc P y k` grows at most linearly in `y`. -/
theorem exists_linear_bound_optTradeHet {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hcomp : AreCompatible K γc P) :
    ∃ C > (0 : ℝ), ∀ y : ℝ, ∀ k : Fin K, |optTradeHet K γc P y k| ≤ C * (1 + |y|) := by
  have hlim := (areCompatible_iff_slopeLims hK hγc (areCompatible_iff.mp hcomp).1).mp hcomp
  obtain ⟨m₀, hm₀L, hm₀R⟩ := EReal.exists_between_coe_real hlim
  let A := |m₀| / γc + ∑ j : Fin K, |(marginalInv (P j) (m₀ : EReal)).toReal|
  let C := max (1 / γc) (A + 1)
  have hA : 0 ≤ A := add_nonneg (div_nonneg (abs_nonneg _) hγc.le)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun y k ↦ ?_⟩
  have hb := optTradeHet_abs_le_linear_of_mem_Ioo hK hγc hcomp hm₀L hm₀R y k
  have h1 : (|y| + |m₀|) / γc + ∑ j : Fin K, |(marginalInv (P j) (m₀ : EReal)).toReal| =
      (1 / γc) * |y| + A := by dsimp [A]; ring
  have h2 : (1 / γc) * |y| ≤ C * |y| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h3 : A ≤ C := by linarith [le_max_right (1 / γc) (A + 1)]
  rw [h1] at hb; nlinarith [abs_nonneg y]

private lemma integrable_sq_optTradeHet_aux {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ}
    {f : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hcomp : AreCompatible K γc P)
    (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (k : Fin K) :
    Integrable (fun y ↦ optTradeHet K γc P y k ^ 2 * f y) volume := by
  obtain ⟨C, _, hC⟩ := exists_linear_bound_optTradeHet hK hγc hcomp
  have hn_cont := continuous_optTradeHet hK hγc hcomp k
  refine ((hf_int.add hf2_int).const_mul (2 * C ^ 2)).mono'
    ((hn_cont.pow 2).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hf_pos y).le]
  have hb1 : optTradeHet K γc P y k ^ 2 ≤ (C * (1 + |y|)) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC y k) 2
  have hb2 : optTradeHet K γc P y k ^ 2 ≤ 2 * C ^ 2 * (1 + y ^ 2) := by
    nlinarith [hb1, sq_nonneg (|y| - 1), sq_abs y, sq_nonneg C]
  exact (mul_le_mul_of_nonneg_right hb2 (hf_pos y).le).trans_eq (by
    dsimp only [Pi.add_apply]; ring)

/-- Under `AssMon f g`, every heterogeneous optimal trade `optTradeHet K γc P · k` for a
compatible profile `P` is square-integrable against `f` (`July26.tex:868`). -/
theorem integrable_sq_optTradeHet_of_areCompatible {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ}
    {f g : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hcomp : AreCompatible K γc P)
    (hMon : AssMon f g) (k : Fin K) :
    Integrable (fun y ↦ optTradeHet K γc P y k ^ 2 * f y) volume :=
  let ⟨h1, h2, h3, h4⟩ := assMon_parts hMon
  integrable_sq_optTradeHet_aux hK hγc hcomp h1 h2 h3 h4 k

/-- Every `K ≥ 2` admissible symmetric schedule `P` has `n^P ∈ L²(f)` under `AssMon f g`
(`July26.tex:868`). -/
theorem integrable_sq_optTradeSym_of_isAdmissible {K : ℕ} {γc : ℝ} {f g P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) (hMon : AssMon f g) :
    Integrable (fun y ↦ optTradeSym K γc P y ^ 2 * f y) volume := by
  rw [show (fun y ↦ optTradeSym K γc P y ^ 2 * f y) =
      fun y ↦ optTradeHet K γc (fun _ : Fin K ↦ P) y ⟨0, by omega⟩ ^ 2 * f y from
    funext fun y ↦ by rw [optTradeHet_const_eq_optTradeSym hK hγc hP y ⟨0, by omega⟩]]
  exact integrable_sq_optTradeHet_of_areCompatible hK hγc
    (areCompatible_const_of_isAdmissible hK hγc hP) hMon ⟨0, by omega⟩

private lemma integrable_dealerPayoffOli_aux {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    Integrable (fun y ↦
      let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩
      (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y) volume := by
  let Pf : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
  let k0 : Fin K := ⟨0, by omega⟩
  have hP0_eq : Pf k0 = P1 := by simp [Pf, k0]
  obtain ⟨_, hg2_int⟩ := integrable_gf hG hf_pos hf_cont hf_int hf2_int
  have hn_cont := continuous_optTradeHet hK hγc hcomp k0
  have hn_sq := integrable_sq_optTradeHet_aux hK hγc hcomp hf_pos hf_cont hf_int hf2_int k0
  have hP1_cont : IsAdmissible K γc P1 := hP0_eq ▸ (areCompatible_iff.mp hcomp).1 k0
  have hcont_int : Continuous (fun y ↦
      (P1 (optTradeHet K γc Pf y k0) - g y * optTradeHet K γc Pf y k0 -
        (γd / 2) * optTradeHet K γc Pf y k0 ^ 2) * f y) :=
    (((hP1_cont.isPriceSchedule.continuous.comp hn_cont).sub
      ((assG_iff.mp hG).1.continuous.mul hn_cont)).sub
      (continuous_const.mul (hn_cont.pow 2))).mul hf_cont
  obtain ⟨hlow, C_up, hup⟩ := lem_oli_estimate_general hK hγc hcomp k0
  let c0 := max |limUnder (𝓝[<] 0) (deriv P1)| |limUnder (𝓝[>] 0) (deriv P1)|
  have hc0 : 0 ≤ c0 := le_trans (abs_nonneg _) (le_max_left _ _)
  let B : ℝ → ℝ := fun y ↦
    (1 / (2 * γc)) * (y ^ 2 * f y) + (|C_up| + c0 ^ 2 / 2) * f y +
      (1 / 2) * (g y ^ 2 * f y) + (1 + |γd| / 2) * (optTradeHet K γc Pf y k0 ^ 2 * f y)
  have hB_int : Integrable B volume :=
    (((hf2_int.const_mul _).add (hf_int.const_mul _)).add (hg2_int.const_mul _)).add
      (hn_sq.const_mul _)
  refine hB_int.mono' hcont_int.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hP0_if : (if (k0 : ℕ) = 0 then P1 else Pstar) = P1 := by simp [k0]
  set n := optTradeHet K γc Pf y k0
  have hlow_y : -c0 * |n| ≤ P1 n := by have h := (hlow y).2.2; rw [hP0_if] at h; exact h
  have hup_y : P1 n ≤ y ^ 2 / (2 * γc) + C_up := by have h := hup y; rw [hP0_if] at h; exact h
  have hP1_abs : |P1 n| ≤ y ^ 2 / (2 * γc) + |C_up| + c0 * |n| := abs_le.mpr ⟨by
    have h1 : (0 : ℝ) ≤ y ^ 2 / (2 * γc) := by positivity
    have h2 : (0 : ℝ) ≤ |C_up| := abs_nonneg _
    linarith, by
    have h1 : (0 : ℝ) ≤ c0 * |n| := mul_nonneg hc0 (abs_nonneg _)
    linarith [le_abs_self C_up]⟩
  have hgn : |g y * n| ≤ g y ^ 2 / 2 + n ^ 2 / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|g y| - |n|), sq_abs (g y), sq_abs n]
  have hcn : c0 * |n| ≤ c0 ^ 2 / 2 + n ^ 2 / 2 := by
    nlinarith [sq_nonneg (c0 - |n|), sq_abs n]
  have hgd : |(γd / 2) * n ^ 2| = (|γd| / 2) * n ^ 2 := by
    rw [abs_mul, abs_div, abs_sq, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
  have htot : |P1 n - g y * n - (γd / 2) * n ^ 2| ≤
      (1 / (2 * γc)) * y ^ 2 + (|C_up| + c0 ^ 2 / 2) + (1 / 2) * g y ^ 2 +
        (1 + |γd| / 2) * n ^ 2 := by
    have ht := (abs_sub (P1 n - g y * n) ((γd / 2) * n ^ 2)).trans
      (add_le_add (abs_sub (P1 n) (g y * n)) hgd.le)
    have h_eq : (1 / (2 * γc)) * y ^ 2 + (|C_up| + c0 ^ 2 / 2) + (1 / 2) * g y ^ 2 +
        (1 + |γd| / 2) * n ^ 2 = y ^ 2 / (2 * γc) + |C_up| + (c0 ^ 2 / 2 + n ^ 2 / 2) +
          (g y ^ 2 / 2 + n ^ 2 / 2) + (|γd| / 2) * n ^ 2 := by ring
    linarith [hP1_abs, hgn, hcn]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le]
  exact (mul_le_mul_of_nonneg_right htot (hf_pos y).le).trans_eq (by dsimp only [B]; ring)

/-- Under `AssG g ∧ AssMon f g`, the dealer-1 payoff integrand for any compatible unilateral
profile `(P₁, P_*, ..., P_*)` is integrable on `ℝ` (`July26.tex:868`). -/
theorem integrable_dealerPayoffOli_of_areCompatible {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    Integrable (fun y ↦
      let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩
      (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y) volume :=
  let ⟨h1, h2, h3, h4⟩ := assMon_parts hMon
  integrable_dealerPayoffOli_aux (γd := γd) hK hγc hG h1 h2 h3 h4 hcomp

private lemma dealerPayoffOli_eq_integral_aux {K : ℕ} {γc γd : ℝ}
    {f g Pstar P1 : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    dealerPayoffOli K γc γd f g Pstar P1 =
      ((∫ y, (let n1 :=
          optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩;
        (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y) : ℝ) : EReal) := by
  have hi := integrable_dealerPayoffOli_aux (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int hcomp
  have hK0 : 0 < K := by omega
  rw [dealerPayoffOli_def, payoffEReal_of_integrable (by simpa [hK0] using hi)]
  congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [hK0])

/-- Exact finite `EReal` integral value of `dealerPayoffOli` for any compatible deviation. -/
theorem dealerPayoffOli_eq_integral_of_areCompatible {K : ℕ} {γc γd : ℝ}
    {f g Pstar P1 : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    dealerPayoffOli K γc γd f g Pstar P1 =
      ((∫ y, (let n1 :=
          optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩;
        (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y) : ℝ) : EReal) :=
  let ⟨h1, h2, h3, h4⟩ := assMon_parts hMon
  dealerPayoffOli_eq_integral_aux hK hγc hG h1 h2 h3 h4 hcomp

/-- Every `K ≥ 2` admissible schedule `Pstar` has a compatible response (`P₁ = Pstar` itself)
yielding a finite oligopoly dealer payoff (`⊥ < ... < ⊤`, filling the TODO at `July26.tex:868`). -/
theorem exists_finite_dealerPayoffOli_of_isAdmissible {K : ℕ} {γc γd : ℝ} {f g Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hP : IsAdmissible K γc Pstar) :
    ∃ P1 : ℝ → ℝ, AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) ∧
      ⊥ < dealerPayoffOli K γc γd f g Pstar P1 ∧ dealerPayoffOli K γc γd f g Pstar P1 < ⊤ := by
  have hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then Pstar else Pstar) := by
    rw [show (fun k : Fin K ↦ if k.1 = 0 then Pstar else Pstar) = fun _ ↦ Pstar from
      funext fun k ↦ by split_ifs <;> rfl]
    exact areCompatible_const_of_isAdmissible hK hγc hP
  refine ⟨Pstar, hcomp, ?_⟩
  rw [dealerPayoffOli_eq_integral_of_areCompatible hK hγc hG hMon hcomp]
  exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩

end HelpersAndLinearBounds

section LayerCakeFubiniOligopoly

/-- Inverse client-type map `y_1^{\bf P}(n) = m + γc n + γc (K - 1) (P'_*)⁻¹(m)` when
dealer 1 quotes marginal price `m` at quantity `n` (`July26.tex:874`). -/
noncomputable def oliEffY (K : ℕ) (γc : ℝ) (Pstar : ℝ → ℝ) (n m : ℝ) : ℝ :=
  m + γc * n + γc * ((K : ℝ) - 1) * (marginalInv Pstar (m : EReal)).toReal

theorem oliEffY_def (K : ℕ) (γc : ℝ) (Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEffY K γc Pstar n m =
      m + γc * n + γc * ((K : ℝ) - 1) * (marginalInv Pstar (m : EReal)).toReal := by rfl

@[simp, grind =]
theorem oliEffY_apply (K : ℕ) (γc : ℝ) (Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEffY K γc Pstar n m =
      m + γc * n + γc * ((K : ℝ) - 1) * (marginalInv Pstar (m : EReal)).toReal := by rfl

/-- Left Fubini integrand `(γd n - m) F(y(n, m)) + H(y(n, m))` on `(-∞, 0)`
(`July26.tex:882-883`). -/
noncomputable def oliEtaMinus (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) : ℝ :=
  let y := oliEffY K γc Pstar n m
  (γd * n - m) * effCDF f y + ∫ t in Set.Iic y, g t * f t

theorem oliEtaMinus_def (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEtaMinus K γc γd f g Pstar n m =
      let y := oliEffY K γc Pstar n m
      (γd * n - m) * effCDF f y + ∫ t in Set.Iic y, g t * f t := by rfl

@[simp, grind =]
theorem oliEtaMinus_apply (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEtaMinus K γc γd f g Pstar n m =
      (γd * n - m) * effCDF f (oliEffY K γc Pstar n m) +
        ∫ t in Set.Iic (oliEffY K γc Pstar n m), g t * f t := by rfl

/-- Right Fubini integrand `(m - γd n) \ol F(y(n, m)) - \ol H(y(n, m))` on `(0, ∞)`
(`July26.tex:884-885`). -/
noncomputable def oliEtaPlus (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) : ℝ :=
  let y := oliEffY K γc Pstar n m
  (m - γd * n) * effSurvival f y - ∫ t in Set.Ioi y, g t * f t

theorem oliEtaPlus_def (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEtaPlus K γc γd f g Pstar n m =
      let y := oliEffY K γc Pstar n m
      (m - γd * n) * effSurvival f y - ∫ t in Set.Ioi y, g t * f t := by rfl

@[simp, grind =]
theorem oliEtaPlus_apply (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEtaPlus K γc γd f g Pstar n m =
      (m - γd * n) * effSurvival f (oliEffY K γc Pstar n m) -
        ∫ t in Set.Ioi (oliEffY K γc Pstar n m), g t * f t := by rfl

private lemma deriv_P_bounds_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) :
    (∀ x b : ℝ, 0 < x → x ≤ b → limUnder (𝓝[>] 0) (deriv P) ≤ deriv P x ∧ deriv P x ≤ deriv P b) ∧
      (∀ a x : ℝ, a ≤ x → x < 0 →
        deriv P a ≤ deriv P x ∧ deriv P x ≤ limUnder (𝓝[<] 0) (deriv P)) := by
  have h1 := isAdmissible_one_of_isAdmissible hK hγc hP
  have hd := deriv_strictMonoOn_of_isAdmissible hK hγc hP
  have hdr := tendsto_deriv_right_zero_of_isAdmissible_one h1
  have hdl := tendsto_deriv_left_zero_of_isAdmissible_one h1
  refine ⟨fun x b hx hxb ↦ ⟨?_, hd.monotoneOn hx.ne' (hx.trans_le hxb).ne' hxb⟩,
    fun a x hax hx ↦ ⟨hd.monotoneOn (hax.trans_lt hx).ne hx.ne hax, ?_⟩⟩
  · exact le_of_tendsto hdr (eventually_of_mem (Ioo_mem_nhdsGT hx) fun t ht ↦
      (hd ht.1.ne' hx.ne' ht.2).le)
  · exact ge_of_tendsto hdl (eventually_of_mem (Ioo_mem_nhdsLT hx) fun t ht ↦
      (hd hx.ne ht.2.ne ht.1).le)

private lemma intervalIntegral_deriv_sub_linear {K : ℕ} {γc γd : ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
    {P : ℝ → ℝ} (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) :
    IntervalIntegrable (fun x ↦ deriv P x - γd * x) volume 0 n ∧
      ∫ x in (0 : ℝ)..n, (deriv P x - γd * x) = P n - (γd / 2) * n ^ 2 := by
  have hPs := hP.isPriceSchedule
  have hFc : Continuous (fun x ↦ P x - (γd / 2) * x ^ 2) :=
    hPs.continuous.sub (continuous_const.mul (continuous_pow 2))
  have hFd : ∀ x ≠ 0, HasDerivAt (fun t ↦ P t - (γd / 2) * t ^ 2) (deriv P x - γd * x) x :=
    fun x hx ↦ (hPs.differentiableAt hx).hasDerivAt.sub
      (by convert (hasDerivAt_pow 2 x).const_mul (γd / 2) using 1; simp; ring)
  have hwm : Measurable (fun x ↦ deriv P x - γd * x) :=
    (measurable_deriv P).sub (measurable_const.mul measurable_id)
  have hbnds := deriv_P_bounds_of_isAdmissible hK hγc hP
  rcases lt_or_gt_of_ne hn with h | h
  · have hIoc : IntegrableOn (fun x ↦ deriv P x - γd * x) (Ioc n 0) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := |deriv P n| +
        |limUnder (𝓝[<] 0) (deriv P)| + |γd| * |n|)).mono' hwm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨h1, h2⟩ := hbnds.2 n x hx.1.le hx.2
      have ha1 : |deriv P x| ≤ |deriv P n| + |limUnder (𝓝[<] 0) (deriv P)| := abs_le.mpr
        ⟨by linarith [neg_le_abs (deriv P n), abs_nonneg (limUnder (𝓝[<] 0) (deriv P))],
         by linarith [le_abs_self (limUnder (𝓝[<] 0) (deriv P)), abs_nonneg (deriv P n)]⟩
      have ha2 : |γd * x| ≤ |γd| * |n| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by
          rw [abs_of_neg hx.2, abs_of_neg h]; linarith [hx.1]) (abs_nonneg _)
      exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (add_le_add ha1 ha2))
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hIoc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn
      (fun _ hx ↦ hFd _ hx.2.ne) hint
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero, zero_sub] at hftc
    exact ⟨hint.symm, by rw [intervalIntegral.integral_symm, hftc]; ring⟩
  · have hIoc : IntegrableOn (fun x ↦ deriv P x - γd * x) (Ioc 0 n) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := |limUnder (𝓝[>] 0) (deriv P)| +
        |deriv P n| + |γd| * |n|)).mono' hwm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      obtain ⟨h1, h2⟩ := hbnds.1 x n hx.1 hx.2
      have ha1 : |deriv P x| ≤ |limUnder (𝓝[>] 0) (deriv P)| + |deriv P n| := abs_le.mpr
        ⟨by linarith [neg_le_abs (limUnder (𝓝[>] 0) (deriv P)), abs_nonneg (deriv P n)],
         by linarith [le_abs_self (deriv P n), abs_nonneg (limUnder (𝓝[>] 0) (deriv P))]⟩
      have ha2 : |γd * x| ≤ |γd| * |n| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by
          rw [abs_of_pos hx.1, abs_of_pos h]; exact hx.2) (abs_nonneg _)
      exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (add_le_add ha1 ha2))
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hIoc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn
      (fun _ hx ↦ hFd _ hx.1.ne') hint
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hftc; exact ⟨hint, hftc⟩

private lemma integrable_fubini_oli_half {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar))
    (s c₀ : ℝ) (hs : |s| = 1) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hlen : ∀ y, a y < b y → b y - a y =
      |optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩|)
    (hbnd : ∀ y, a y < b y → ∀ x ∈ Ioo (a y) (b y),
      |deriv P1 x - γd * x| ≤
        c₀ + (1 + γc * (K : ℝ) * (exists_linear_bound_optTradeHet hK hγc hcomp).choose +
          |γd| * (exists_linear_bound_optTradeHet hK hγc hcomp).choose) * (1 + |y|)) :
    Integrable (fun p : ℝ × ℝ ↦ if a p.1 < p.2 ∧ p.2 < b p.1
      then s * ((deriv P1 p.2 - γd * p.2) - g p.1) * f p.1 else 0) (volume.prod volume) := by
  rcases assG_iff.mp hG with ⟨hg_cd, Cg, _, hCg⟩
  let Cn := (exists_linear_bound_optTradeHet hK hγc hcomp).choose
  have hCn_spec := (exists_linear_bound_optTradeHet hK hγc hcomp).choose_spec
  have hCn_pos : 0 < Cn := hCn_spec.1
  let A1 : ℝ := |c₀| + 1 + γc * (K : ℝ) * Cn + |γd| * Cn + Cg
  have hA1 : 0 ≤ A1 := by positivity
  let F : ℝ × ℝ → ℝ := fun p ↦ if a p.1 < p.2 ∧ p.2 < b p.1
    then s * ((deriv P1 p.2 - γd * p.2) - g p.1) * f p.1 else 0
  have hF_meas : Measurable F := Measurable.ite
    ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst)))
    ((measurable_const.mul ((((measurable_deriv P1).sub (measurable_const.mul measurable_id)).comp
      measurable_snd).sub (hg_cd.continuous.measurable.comp measurable_fst))).mul
      (hf_cont.measurable.comp measurable_fst)) measurable_const
  have hmaj : Integrable (fun y ↦ Cn * A1 * (1 + |y|) ^ 2 * f y) volume := by
    refine ((hf_int.add hf2_int).const_mul (2 * (Cn * A1))).mono'
      (((continuous_const.mul ((continuous_const.add continuous_abs).pow 2)).mul
        hf_cont)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCn_pos.le hA1)
      (sq_nonneg _)) (hf_pos y).le)]
    have hsq1 : (1 + |y|) ^ 2 ≤ 2 * (1 + y ^ 2) := by
      nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hCn_pos.le hA1))
      (hf_pos y).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF_meas.aestronglyMeasurable.eNorm]
  refine (lintegral_mono fun y ↦ ?_).trans_lt hmaj.hasFiniteIntegral
  let Cy := A1 * (1 + |y|) * f y
  have hCy : 0 ≤ Cy := mul_nonneg (mul_nonneg hA1 (by positivity)) (hf_pos y).le
  by_cases hab : a y < b y
  · have hlen_le : b y - a y ≤ Cn * (1 + |y|) := (hlen y hab).trans_le (hCn_spec.2 y ⟨0, by omega⟩)
    calc ∫⁻ x, ‖F (y, x)‖ₑ
        ≤ ∫⁻ x, (Ioo (a y) (b y)).indicator (fun _ ↦ ENNReal.ofReal Cy) x :=
          lintegral_mono fun x ↦ by
            by_cases hx : a y < x ∧ x < b y
            · rw [Set.indicator_of_mem (mem_Ioo.mpr hx)]
              simp only [F, hx.1, hx.2, and_self, ↓reduceIte, Real.eNorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (hf_pos y).le]
              refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (hf_pos y).le
              have h1 := hbnd y hab x hx
              have h2 := hCg y
              have h3 : c₀ ≤ |c₀| * (1 + |y|) := (le_abs_self c₀).trans (le_mul_of_one_le_right
                (abs_nonneg _) (by linarith [abs_nonneg y]))
              have h4 : c₀ + (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|) +
                  Cg * (1 + |y|) ≤ A1 * (1 + |y|) := by dsimp [A1]; linarith
              linarith
            · rw [Set.indicator_of_notMem (mem_Ioo.not.mpr hx)]; simp [F, hx]
      _ ≤ ‖Cn * A1 * (1 + |y|) ^ 2 * f y‖ₑ := by
          rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
            ← ENNReal.ofReal_mul hCy, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (by positivity) (hf_pos y).le)]
          exact ENNReal.ofReal_le_ofReal (by
            calc Cy * (b y - a y) ≤ Cy * (Cn * (1 + |y|)) :=
                  mul_le_mul_of_nonneg_left hlen_le hCy
              _ = Cn * A1 * (1 + |y|) ^ 2 * f y := by dsimp [Cy]; ring)
  · rw [show (fun x ↦ ‖F (y, x)‖ₑ) = fun _ ↦ 0 from funext fun x ↦ by
      simp only [F, show ¬(a y < x ∧ x < b y) from fun h ↦ hab (h.1.trans h.2), ↓reduceIte,
        eNorm_zero], lintegral_zero]; exact bot_le

private lemma dealerPayoffOli_eq_fubini_aux {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hAdm_star : IsAdmissible K γc Pstar) (hAdm_1 : IsAdmissible K γc P1)
    (hL : leftSlopeLim P1 = leftSlopeLim Pstar) (hR : rightSlopeLim P1 = rightSlopeLim Pstar) :
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    AreCompatible K γc P ∧
      IntegrableOn (fun n ↦ oliEtaMinus K γc γd f g Pstar n (deriv P1 n)) (Set.Iio 0) volume ∧
      IntegrableOn (fun n ↦ oliEtaPlus K γc γd f g Pstar n (deriv P1 n)) (Set.Ioi 0) volume ∧
      dealerPayoffOli K γc γd f g Pstar P1 =
        (((∫ n in Set.Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv P1 n)) +
          (∫ n in Set.Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv P1 n)) : ℝ) : EReal) := by
  let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
  let k0 : Fin K := ⟨0, by omega⟩
  have hP_adm : ∀ k : Fin K, IsAdmissible K γc (P k) := fun k ↦ by
    dsimp [P]; split_ifs <;> [exact hAdm_1; exact hAdm_star]
  have hL_eq : compatLeftLim P = leftSlopeLim Pstar := by
    have : Nonempty (Fin K) := ⟨k0⟩
    rw [compatLeftLim_def]
    refine le_antisymm (iSup_le fun k ↦ by dsimp [P]; split_ifs <;> [rw [hL]; rfl]) ?_
    calc leftSlopeLim Pstar = leftSlopeLim (P k0) := by simp [P, k0, hL]
      _ ≤ ⨆ k : Fin K, leftSlopeLim (P k) := le_iSup (leftSlopeLim ∘ P) k0
  have hR_eq : compatRightLim P = rightSlopeLim Pstar := by
    rw [compatRightLim_def]
    refine le_antisymm ?_ (le_iInf fun k ↦ by dsimp [P]; split_ifs <;> [rw [hR]; rfl])
    calc ⨅ k : Fin K, rightSlopeLim (P k) ≤ rightSlopeLim (P k0) :=
          iInf_le (rightSlopeLim ∘ P) k0
      _ = rightSlopeLim Pstar := by simp [P, k0, hR]
  have hcomp : AreCompatible K γc P := by
    refine (areCompatible_iff_slopeLims hK hγc hP_adm).mpr ?_
    rw [hL_eq, hR_eq]
    exact (leftSlopeLim_lt_leftZeroDeriv hK hγc hAdm_star).trans_le
      ((EReal.coe_le_coe_iff.mpr (leftZeroDeriv_le_rightZeroDeriv hK hγc hAdm_star)).trans
        (rightZeroDeriv_lt_rightSlopeLim hK hγc hAdm_star).le)
  let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y k0
  let yOfN : ℝ → ℝ := fun n ↦ oliEffY K γc Pstar n (deriv P1 n)
  let w : ℝ → ℝ := fun x ↦ deriv P1 x - γd * x
  have hn_meas : Measurable nOfY := (continuous_optTradeHet hK hγc hcomp k0).measurable
  obtain ⟨hgf_int, _⟩ := integrable_gf hG hf_pos hf_cont hf_int hf2_int
  have hCn_spec := (exists_linear_bound_optTradeHet hK hγc hcomp).choose_spec
  let Cn := (exists_linear_bound_optTradeHet hK hγc hcomp).choose
  have hbnds := deriv_P_bounds_of_isAdmissible hK hγc hAdm_1
  have hd_bnd (y : ℝ) (hy : nOfY y ≠ 0) :
      |deriv P1 (nOfY y)| ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := by
    have h0 := optTradeHet_foc hK hγc hcomp (y := y) (k := k0) hy
    have hP0 : P k0 = P1 := by simp [P, k0]
    have hfoc : deriv P1 (nOfY y) = y - γc * ∑ j : Fin K, optTradeHet K γc P y j := by
      rw [hP0] at h0; linarith
    rw [hfoc]
    have hs : |∑ j : Fin K, optTradeHet K γc P y j| ≤ (K : ℝ) * (Cn * (1 + |y|)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
        show |optTradeHet K γc P y j| ≤ Cn * (1 + |y|) from hCn_spec.2 y j).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    calc |y - γc * ∑ j, optTradeHet K γc P y j|
        ≤ |y| + γc * |∑ j, optTradeHet K γc P y j| := by
          simpa [abs_mul, abs_of_pos hγc] using abs_sub y (γc * ∑ j, optTradeHet K γc P y j)
      _ ≤ |y| + γc * ((K : ℝ) * (Cn * (1 + |y|))) := by
          linarith [mul_le_mul_of_nonneg_left hs hγc.le]
      _ ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := by nlinarith [abs_nonneg y]
  have hF_pos : Integrable (fun p : ℝ × ℝ ↦ if 0 < p.2 ∧ p.2 < nOfY p.1
      then (w p.2 - g p.1) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_oli_half (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int
      hcomp 1 |limUnder (𝓝[>] 0) (deriv P1)| abs_one measurable_const hn_meas
      (fun y hy ↦ by rw [sub_zero, abs_of_pos hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨y, x⟩ ↦ by dsimp only [w]; simp only [one_mul])
    change |deriv P1 x - γd * x| ≤ |limUnder (𝓝[>] 0) (deriv P1)| +
      (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|)
    obtain ⟨h1, h2⟩ := hbnds.1 x (nOfY y) hx.1 hx.2.le
    have hd := hd_bnd y hy.ne'
    have hM_nn : 0 ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) :=
      mul_nonneg (by have := hCn_spec.1; positivity) (by positivity)
    have hdx_bnd : |deriv P1 x| ≤ |limUnder (𝓝[>] 0) (deriv P1)| +
        (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := abs_le.mpr
      ⟨by linarith [neg_le_abs (limUnder (𝓝[>] 0) (deriv P1)), (abs_le.mp hd).1, hM_nn],
       by linarith [(abs_le.mp hd).2, abs_nonneg (limUnder (𝓝[>] 0) (deriv P1)), hM_nn]⟩
    have hxg : |γd * x| ≤ |γd| * Cn * (1 + |y|) := by
      rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_pos hx.1]
      exact hx.2.le.trans ((le_abs_self _).trans
        (show |nOfY y| ≤ Cn * (1 + |y|) from hCn_spec.2 y k0))
    exact (abs_sub _ _).trans (by linarith)
  have hF_neg : Integrable (fun p : ℝ × ℝ ↦ if nOfY p.1 < p.2 ∧ p.2 < 0
      then (g p.1 - w p.2) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_oli_half (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int
      hcomp (-1) |limUnder (𝓝[<] 0) (deriv P1)| (by simp) hn_meas measurable_const
      (fun y hy ↦ by rw [zero_sub, abs_of_neg hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨y, x⟩ ↦ by dsimp only [w]; split_ifs <;> ring)
    change |deriv P1 x - γd * x| ≤ |limUnder (𝓝[<] 0) (deriv P1)| +
      (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|)
    obtain ⟨h1, h2⟩ := hbnds.2 (nOfY y) x hx.1.le hx.2
    have hd := hd_bnd y hy.ne
    have hM_nn : 0 ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) :=
      mul_nonneg (by have := hCn_spec.1; positivity) (by positivity)
    have hdx_bnd : |deriv P1 x| ≤ |limUnder (𝓝[<] 0) (deriv P1)| +
        (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := abs_le.mpr
      ⟨by linarith [(abs_le.mp hd).1, abs_nonneg (limUnder (𝓝[<] 0) (deriv P1)), hM_nn],
       by linarith [le_abs_self (limUnder (𝓝[<] 0) (deriv P1)), (abs_le.mp hd).2, hM_nn]⟩
    have hxg : |γd * x| ≤ |γd| * Cn * (1 + |y|) := by
      rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_neg hx.2]
      have : -nOfY y ≤ Cn * (1 + |y|) := (neg_le_abs _).trans (hCn_spec.2 y k0)
      linarith [hx.1]
    exact (abs_sub _ _).trans (by linarith)
  have hcan (n : ℝ) (hn : n ≠ 0) : nOfY (yOfN n) = n := by
    have hP0 : P k0 = P1 := by simp [P, k0]
    have him : n ∈ {x : ℝ | x ≠ 0 ∧ compatLeftLim P < ((deriv (P k0) x : ℝ) : EReal) ∧
        ((deriv (P k0) x : ℝ) : EReal) < compatRightLim P} := by
      rw [hP0]; refine ⟨hn, ?_, ?_⟩
      · rw [hL_eq, ← hL]; exact leftSlopeLim_lt_deriv hK hγc hAdm_1 hn
      · rw [hR_eq, ← hR]; exact deriv_lt_rightSlopeLim hK hγc hAdm_1 hn
    rw [← image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
    rcases him with ⟨y, hy_ne, hy_eq⟩
    have hfoc := optTradeHet_foc_erase hK hγc hcomp (y := y) (k := k0) hy_ne
    have hsum : ∑ j ∈ Finset.univ.erase k0,
        (marginalInv (P j) ((deriv P1 n : ℝ) : EReal)).toReal =
        ((K : ℝ) - 1) * (marginalInv Pstar ((deriv P1 n : ℝ) : EReal)).toReal := by
      have hcon : ∀ j ∈ Finset.univ.erase k0, P j = Pstar := fun j hj ↦ by
        have hne : j ≠ k0 := Finset.ne_of_mem_erase hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [P, hj0]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcon j hj]]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
        Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    dsimp only at hy_eq; rw [hP0, hy_eq, hsum] at hfoc
    have hy_val : y = yOfN n := by dsimp [yOfN, oliEffY]; rw [hfoc]; ring
    exact hy_val ▸ hy_eq
  have h_eq_pos (y x : ℝ) (hx : 0 < x) : x < nOfY y ↔ x ∈ Set.Ioi 0 ∧ yOfN x < y := by
    refine ⟨fun h ↦ ⟨hx, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · by_contra! hle
      linarith [(monotone_optTradeHet hK hγc hcomp k0 hle).trans_eq (hcan x hx.ne')]
    · have hy_pos : 0 < nOfY y := hx.trans_le ((hcan x hx.ne').symm.trans_le
        (monotone_optTradeHet hK hγc hcomp k0 h.le))
      have hlt : nOfY (yOfN x) < nOfY y := strictMonoOn_optTradeHet_tradeSet hK hγc hcomp k0
        (by change nOfY (yOfN x) ≠ 0; rw [hcan x hx.ne']; exact hx.ne') hy_pos.ne' h
      rwa [hcan x hx.ne'] at hlt
  have h_eq_neg (y x : ℝ) (hx : x < 0) : nOfY y < x ↔ x ∈ Set.Iio 0 ∧ y < yOfN x := by
    refine ⟨fun h ↦ ⟨hx, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · by_contra! hle
      linarith [(hcan x hx.ne).symm.trans_le (monotone_optTradeHet hK hγc hcomp k0 hle)]
    · have hy_neg : nOfY y < 0 := ((monotone_optTradeHet hK hγc hcomp k0 h.le).trans_eq
        (hcan x hx.ne)).trans_lt hx
      have hlt : nOfY y < nOfY (yOfN x) := strictMonoOn_optTradeHet_tradeSet hK hγc hcomp k0
        hy_neg.ne (by change nOfY (yOfN x) ≠ 0; rw [hcan x hx.ne]; exact hx.ne) h
      rwa [hcan x hx.ne] at hlt
  have hrhs_pos (x : ℝ) : ((w x * ∫ y in Ioi (yOfN x), f y) - ∫ y in Ioi (yOfN x), g y * f y) =
      oliEtaPlus K γc γd f g Pstar x (deriv P1 x) := by rw [oliEtaPlus_apply, ← effSurvival_def]
  have hrhs_neg (x : ℝ) : (-(w x * ∫ y in Iic (yOfN x), f y) + ∫ y in Iic (yOfN x), g y * f y) =
      oliEtaMinus K γc γd f g Pstar x (deriv P1 x) := by
    rw [oliEtaMinus_apply, ← effCDF_def]; dsimp only [w, yOfN]; ring
  have hint_pos : IntegrableOn (fun n ↦ oliEtaPlus K γc γd f g Pstar n (deriv P1 n))
      (Ioi 0) volume := by
    refine hF_pos.integral_prod_right.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (fun y ↦ if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
        (Ioi (yOfN x)).indicator (fun y ↦ w x * f y - g y * f y) from funext fun y ↦ by
      by_cases hy : yOfN x < y
      · simp only [Set.indicator_of_mem (mem_Ioi.mpr hy), mem_Ioi.mp hx,
          (h_eq_pos y x hx).mpr ⟨hx, hy⟩, and_self, ↓reduceIte]; ring
      · simp only [Set.indicator_of_notMem (mem_Ioi.not.mpr hy),
          show ¬(0 < x ∧ x < nOfY y) from fun h ↦ hy ((h_eq_pos y x hx).mp h.2).2, ↓reduceIte]]
    rw [MeasureTheory.integral_indicator measurableSet_Ioi, integral_sub
      (hf_int.integrableOn.const_mul (w x)) hgf_int.integrableOn,
      MeasureTheory.integral_const_mul, hrhs_pos]
  have hint_neg : IntegrableOn (fun n ↦ oliEtaMinus K γc γd f g Pstar n (deriv P1 n))
      (Iio 0) volume := by
    refine hF_neg.integral_prod_right.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Iio
    dsimp only
    rw [show (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
        (Iio (yOfN x)).indicator (fun y ↦ g y * f y - w x * f y) from funext fun y ↦ by
      by_cases hy : y < yOfN x
      · simp only [Set.indicator_of_mem (mem_Iio.mpr hy), mem_Iio.mp hx,
          (h_eq_neg y x hx).mpr ⟨hx, hy⟩, and_self, ↓reduceIte]; ring
      · simp only [Set.indicator_of_notMem (mem_Iio.not.mpr hy),
          show ¬(nOfY y < x ∧ x < 0) from fun h ↦ hy ((h_eq_neg y x hx).mp h.1).2, ↓reduceIte]]
    rw [MeasureTheory.integral_indicator measurableSet_Iio,
      setIntegral_congr_set Iio_ae_eq_Iic, integral_sub hgf_int.integrableOn
        (hf_int.integrableOn.const_mul (w x)), MeasureTheory.integral_const_mul, sub_eq_neg_add,
      hrhs_neg]
  refine ⟨hcomp, hint_neg, hint_pos, ?_⟩
  rw [dealerPayoffOli_eq_integral_aux hK hγc hG hf_pos hf_cont hf_int hf2_int hcomp]; congr 1
  let φ : ℝ → ℝ := fun y ↦ (P1 (nOfY y) - g y * nOfY y - (γd / 2) * nOfY y ^ 2) * f y
  have hφ_int : Integrable φ volume := integrable_dealerPayoffOli_aux (γd := γd) hK hγc hG hf_pos
    hf_cont hf_int hf2_int hcomp
  have hm1 : MeasurableSet {y : ℝ | nOfY y < 0} := measurableSet_lt hn_meas measurable_const
  have hm2 : MeasurableSet {y : ℝ | 0 < nOfY y} := measurableSet_lt measurable_const hn_meas
  have hm0 : MeasurableSet {y : ℝ | nOfY y ≠ 0} :=
    (measurableSet_eq_fun hn_meas (measurable_const (a := (0 : ℝ)))).compl
  have hzero : ∫ y in {y : ℝ | nOfY y ≠ 0}ᶜ, φ y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      have h0 : nOfY y = 0 := by simpa using hy
      simp [φ, h0, hAdm_1.isPriceSchedule.map_zero]
  have hsplit : ∫ y, φ y =
      (∫ y in {y : ℝ | nOfY y < 0}, φ y) + (∫ y in {y : ℝ | 0 < nOfY y}, φ y) := by
    rw [← integral_add_compl hm0 hφ_int, hzero, add_zero,
      show {y : ℝ | nOfY y ≠ 0} = {y : ℝ | nOfY y < 0} ∪ {y : ℝ | 0 < nOfY y} from
        Set.ext fun _ ↦ ne_iff_lt_or_gt, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦
        (show nOfY _ < 0 from h1).not_gt h2) hm2 hφ_int.integrableOn hφ_int.integrableOn]
  have hfub_pos := setIntegral_fubini_pos_eq hF_pos hn_meas measurableSet_Ioi (fun _ h ↦ h)
    h_eq_pos (fun y hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
      (intervalIntegral_deriv_sub_linear hK hγc hAdm_1 hy.ne').1) hf_int hgf_int
  have hfub_neg := setIntegral_fubini_neg_eq hF_neg hn_meas measurableSet_Iio (fun _ h ↦ h)
    h_eq_neg (fun y hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
      (intervalIntegral_deriv_sub_linear hK hγc hAdm_1 hy.ne).1.symm) hf_int hgf_int
  rw [hsplit, (setIntegral_congr_fun hm1 fun y hy ↦ by
      rw [intervalIntegral.integral_symm, (intervalIntegral_deriv_sub_linear hK hγc hAdm_1 hy.ne).2]
      dsimp only [φ]; ring).trans (hfub_neg.trans (setIntegral_congr_fun measurableSet_Iio
        fun n _ ↦ hrhs_neg n)), (setIntegral_congr_fun hm2 fun y hy ↦ by
      rw [(intervalIntegral_deriv_sub_linear hK hγc hAdm_1 hy.ne').2]; dsimp only [φ]; ring).trans
      (hfub_pos.trans (setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ hrhs_pos n))]

/-- **Layer-cake Fubini representation for `dealerPayoffOli`**: when `P₁` is admissible for
`K ≥ 2` and matches the limiting slopes of `P_*`, `dealerPayoffOli K γc γd f g P_* P₁` equals
`∫_{-∞}^0 oliEtaMinus + ∫_0^∞ oliEtaPlus` (`July26.tex:880-885`). -/
theorem dealerPayoffOli_eq_fubini {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hAdm_star : IsAdmissible K γc Pstar) (hAdm_1 : IsAdmissible K γc P1)
    (hL : leftSlopeLim P1 = leftSlopeLim Pstar) (hR : rightSlopeLim P1 = rightSlopeLim Pstar) :
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    AreCompatible K γc P ∧
      IntegrableOn (fun n ↦ oliEtaMinus K γc γd f g Pstar n (deriv P1 n)) (Set.Iio 0) volume ∧
      IntegrableOn (fun n ↦ oliEtaPlus K γc γd f g Pstar n (deriv P1 n)) (Set.Ioi 0) volume ∧
      dealerPayoffOli K γc γd f g Pstar P1 =
        (((∫ n in Set.Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv P1 n)) +
          (∫ n in Set.Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv P1 n)) : ℝ) : EReal) :=
  let ⟨h1, h2, h3, h4⟩ := assMon_parts hMon
  dealerPayoffOli_eq_fubini_aux (γd := γd) hK hγc hG h1 h2 h3 h4 hAdm_star hAdm_1 hL hR

end LayerCakeFubiniOligopoly

section VariationalPerturbation

private lemma strictConvexOn_of_isPriceSchedule_strictMonoOn_deriv {Q : ℝ → ℝ}
    (hQ : IsPriceSchedule Q) (hm : StrictMonoOn (deriv Q) ({0}ᶜ)) :
    StrictConvexOn ℝ Set.univ Q := by
  have hQ_neg : StrictConvexOn ℝ (Iic 0) Q :=
    (hm.mono fun _ (hx : _ ∈ interior (Iic 0)) ↦ by
      rw [interior_Iic] at hx; exact hx.ne).strictConvexOn_of_deriv
      (convex_Iic 0) hQ.continuous.continuousOn
  have hQ_pos : StrictConvexOn ℝ (Ici 0) Q :=
    (hm.mono fun _ (hx : _ ∈ interior (Ici 0)) ↦ by
      rw [interior_Ici] at hx; exact hx.ne').strictConvexOn_of_deriv
      (convex_Ici 0) hQ.continuous.continuousOn
  have hslope {t s : ℝ} (ht : t < 0) (hs : 0 < s) :
      (Q 0 - Q t) / (0 - t) < (Q s - Q 0) / (s - 0) := by
    obtain ⟨c₁, hc₁, h₁⟩ := exists_deriv_eq_slope Q ht hQ.continuous.continuousOn fun x hx ↦
      (hQ.differentiableAt hx.2.ne).differentiableWithinAt
    obtain ⟨c₂, hc₂, h₂⟩ := exists_deriv_eq_slope Q hs hQ.continuous.continuousOn fun x hx ↦
      (hQ.differentiableAt hx.1.ne').differentiableWithinAt
    exact h₁ ▸ h₂ ▸ hm hc₁.2.ne hc₂.1.ne' (hc₁.2.trans hc₂.1)
  refine strictConvexOn_of_slope_strict_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
  by_cases hz0 : z ≤ 0
  · exact hQ_neg.slope_strict_mono_adjacent (mem_Iic.mpr (by linarith)) hz0 hxy hyz
  by_cases hx0 : 0 ≤ x
  · exact hQ_pos.slope_strict_mono_adjacent hx0 (mem_Ici.mpr (by linarith)) hxy hyz
  push Not at hz0 hx0; rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h2 := hslope hy hz0; rw [sub_zero, div_lt_div_iff₀ (by linarith) hz0] at h2
    exact (hQ_neg.slope_strict_mono_adjacent (mem_Iic.mpr hx0.le) le_rfl hxy hy).trans
      (by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  · exact hslope hx0 hz0
  · have h1 := hslope hx0 hy; rw [sub_zero, div_lt_div_iff₀ (by linarith) hy] at h1
    exact (show (Q y - Q x) / (y - x) < (Q y - Q 0) / (y - 0) by
      rw [sub_zero, div_lt_div_iff₀ (by linarith) hy]; nlinarith).trans
      (hQ_pos.slope_strict_mono_adjacent le_rfl (mem_Ici.mpr hz0.le) hy hyz)

private lemma eq_zero_on_open_of_nonneg_integral_zero {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ U) (hnn : ∀ x ∈ U, 0 ≤ φ x) (hint : IntegrableOn φ U)
    (hzero : ∫ x in U, φ x = 0) : ∀ x ∈ U, φ x = 0 := by
  intro x hx; by_contra hne; have hpx : 0 < φ x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont x hx) (φ x / 2) (half_pos hpx)
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hU x hx; let δ := min r s; have hδ := lt_min hr hs
  have hIoo : Ioo (x - δ / 2) (x + δ / 2) ⊆ Metric.ball x δ := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub := hIoo.trans ((Metric.ball_subset_ball (min_le_right _ _)).trans hsU)
  have h1 := setIntegral_mono_on (integrableOn_const (C := φ x / 2) (hs := measure_Ioo_lt_top.ne))
    (hint.mono_set hsub) measurableSet_Ioo fun y hy ↦ by
      have hd := hball (hsub hy) ((Metric.ball_subset_ball (min_le_left _ _)) (hIoo hy))
      rw [Real.dist_eq, abs_lt] at hd; linarith
  have h2 := setIntegral_mono_set hint (ae_restrict_of_forall_mem hU.measurableSet hnn)
    (Eventually.of_forall hsub)
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul] at h1
  nlinarith [mul_pos hδ (half_pos hpx)]

private lemma perturbation_admissible_and_limits {K : ℕ} {γc : ℝ} {Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hAdm : IsAdmissible K γc Pstar)
    {a b : ℝ} (hab : a < b) (hside : b < 0 ∨ 0 < a)
    (hpos_d : ∀ x ∈ Icc a b, 0 < deriv (deriv Pstar) x) :
    let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
    let P1 : ℝ → ℝ → ℝ := fun ε n ↦ Pstar n + ε * ∫ t in (0 : ℝ)..n, κ t
    (∀ x : ℝ, x ∉ Ioo a b → κ x = 0) ∧
      (∀ ε : ℝ, ∀ n ≠ 0, deriv (P1 ε) n = deriv Pstar n + ε * κ n) ∧
      ∃ ε' > (0 : ℝ), ∀ ε ∈ Icc (-ε') ε',
        IsAdmissible K γc (P1 ε) ∧
          leftSlopeLim (P1 ε) = leftSlopeLim Pstar ∧
          rightSlopeLim (P1 ε) = rightSlopeLim Pstar := by
  let pStar := deriv Pstar; have hPs := hAdm.isPriceSchedule
  have hp_mono := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm; have hp_cd := hPs.contDiffOn_deriv
  let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  let K_int : ℝ → ℝ := fun n ↦ ∫ t in (0 : ℝ)..n, κ t
  let P1 : ℝ → ℝ → ℝ := fun ε n ↦ Pstar n + ε * K_int n
  have hκ_zero : ∀ x : ℝ, x ∉ Ioo a b → κ x = 0 := fun x hx ↦ κ.zero_of_le_dist <| by
    change (b - a) / 2 ≤ dist x ((a + b) / 2)
    rw [Real.dist_eq]; by_contra! hlt; rw [abs_lt] at hlt; exact hx ⟨by linarith, by linarith⟩
  have hK_deriv (n : ℝ) : HasDerivAt K_int (κ n) n :=
    (κ.continuous.integral_hasStrictDerivAt 0 n).hasDerivAt
  have hK_cd : ContDiff ℝ 2 K_int := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hK_deriv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [show deriv K_int = κ from funext fun x ↦ (hK_deriv x).deriv]
    exact (κ.contDiff (n := (1 : ℕ∞))).of_le le_rfl
  have hderiv_eq (ε n : ℝ) (hn : n ≠ 0) : deriv (P1 ε) n = pStar n + ε * κ n :=
    ((hPs.differentiableAt hn).hasDerivAt.add ((hK_deriv n).const_mul ε)).deriv
  have hP1_Ps (ε : ℝ) : IsPriceSchedule (P1 ε) := isPriceSchedule_iff.mpr
    ⟨hPs.continuous.add (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun x ↦ (hK_deriv x).continuousAt)),
     by simp [P1, K_int, hPs.map_zero], hPs.contDiffOn.add (contDiff_const.mul hK_cd).contDiffOn⟩
  have h_pert_side : ∃ ε' > (0 : ℝ), ∀ ε ∈ Icc (-ε') ε', StrictMonoOn (deriv (P1 ε)) ({0}ᶜ) := by
    rcases hside with hb0 | ha0
    · obtain ⟨ε', hε', hε_sm⟩ := strictMonoOn_add_smul_of_compact_subset isOpen_Iio
        ordConnected_Iio (hp_cd.mono fun _ h ↦ h.ne) (hp_mono.mono fun _ h ↦ h.ne)
        ((κ.contDiff (n := (1 : ℕ∞))).contDiffOn) isCompact_Icc
        (fun x hx ↦ ⟨hx.2.trans_lt hb0, hpos_d x hx⟩)
        fun x hx ↦ hκ_zero x fun hmem ↦ hx.2 (Ioo_subset_Icc_self hmem)
      refine ⟨ε', hε', fun ε hε x hx y hy hxy ↦ ?_⟩
      rw [hderiv_eq ε x hx, hderiv_eq ε y hy]
      rcases lt_or_gt_of_ne hx with hx0 | hx0 <;> rcases lt_or_gt_of_ne hy with hy0 | hy0
      · exact hε_sm ε hε hx0 hy0 hxy
      · let u := b / 2; have hu0 : u < 0 := by dsimp [u]; linarith
        have hu_out : u ∉ Ioo a b := fun h ↦ by dsimp [u] at h; linarith [h.2]
        rw [hκ_zero y fun h ↦ by linarith [h.2, hb0], mul_zero, add_zero]
        rcases lt_or_ge x u with hxu | hux
        · have h1 := hε_sm ε hε hx0 hu0 hxu
          dsimp only at h1; rw [hκ_zero u hu_out, mul_zero, add_zero] at h1
          exact h1.trans (hp_mono hu0.ne hy0.ne' (hu0.trans hy0))
        · simp only [hκ_zero x fun h ↦ by dsimp [u] at hux; linarith [h.2], mul_zero, add_zero]
          exact hp_mono hx hy hxy
      · linarith
      · simp only [hκ_zero x fun h ↦ by linarith [h.2, hb0],
          hκ_zero y fun h ↦ by linarith [h.2, hb0], mul_zero, add_zero]
        exact hp_mono hx hy hxy
    · obtain ⟨ε', hε', hε_sm⟩ := strictMonoOn_add_smul_of_compact_subset isOpen_Ioi
        ordConnected_Ioi (hp_cd.mono fun _ h ↦ h.ne') (hp_mono.mono fun _ h ↦ h.ne')
        ((κ.contDiff (n := (1 : ℕ∞))).contDiffOn) isCompact_Icc
        (fun x hx ↦ ⟨ha0.trans_le hx.1, hpos_d x hx⟩)
        fun x hx ↦ hκ_zero x fun hmem ↦ hx.2 (Ioo_subset_Icc_self hmem)
      refine ⟨ε', hε', fun ε hε x hx y hy hxy ↦ ?_⟩
      rw [hderiv_eq ε x hx, hderiv_eq ε y hy]
      rcases lt_or_gt_of_ne hx with hx0 | hx0 <;> rcases lt_or_gt_of_ne hy with hy0 | hy0
      · simp only [hκ_zero x fun h ↦ by linarith [h.1, ha0],
          hκ_zero y fun h ↦ by linarith [h.1, ha0], mul_zero, add_zero]
        exact hp_mono hx hy hxy
      · let u := a / 2; have hu0 : 0 < u := by dsimp [u]; linarith
        have hu_out : u ∉ Ioo a b := fun h ↦ by dsimp [u] at h; linarith [h.1]
        rw [hκ_zero x fun h ↦ by linarith [h.1, ha0], mul_zero, add_zero]
        rcases lt_or_ge u y with huy | hyu
        · have h1 := hε_sm ε hε hu0 hy0 huy
          dsimp only at h1; rw [hκ_zero u hu_out, mul_zero, add_zero] at h1
          exact (hp_mono hx0.ne hu0.ne' (hx0.trans hu0)).trans h1
        · simp only [hκ_zero y fun h ↦ by dsimp [u] at hyu; linarith [h.1], mul_zero, add_zero]
          exact hp_mono hx hy hxy
      · linarith
      · exact hε_sm ε hε hx0 hy0 hxy
  obtain ⟨ε', hε', hsm_deriv⟩ := h_pert_side
  refine ⟨hκ_zero, hderiv_eq, ε', hε', fun ε hε ↦ ?_⟩
  have hAdm_ε : IsAdmissible K γc (P1 ε) := (isAdmissible_two_le_iff hK hγc).mpr
    ⟨hP1_Ps ε, strictConvexOn_of_isPriceSchedule_strictMonoOn_deriv (hP1_Ps ε) (hsm_deriv ε hε)⟩
  have hL_eq : leftSlopeLim (P1 ε) = leftSlopeLim Pstar :=
    tendsto_nhds_unique (tendsto_deriv_atBot_leftSlopeLim hK hγc hAdm_ε)
      ((tendsto_deriv_atBot_leftSlopeLim hK hγc hAdm).congr' <| by
        filter_upwards [eventually_lt_atBot (min a 0)] with x hx
        rw [hderiv_eq ε x (hx.trans_le (min_le_right _ _)).ne,
          hκ_zero x fun h ↦ by linarith [h.1, hx.trans_le (min_le_left _ _)], mul_zero, add_zero])
  have hR_eq : rightSlopeLim (P1 ε) = rightSlopeLim Pstar :=
    tendsto_nhds_unique (tendsto_deriv_atTop_rightSlopeLim hK hγc hAdm_ε)
      ((tendsto_deriv_atTop_rightSlopeLim hK hγc hAdm).congr' <| by
        filter_upwards [eventually_gt_atTop (max b 0)] with x hx
        rw [hderiv_eq ε x ((le_max_right b 0).trans_lt hx).ne',
          hκ_zero x fun h ↦ by linarith [h.2, (le_max_left b 0).trans_lt hx], mul_zero, add_zero])
  exact ⟨hAdm_ε, hL_eq, hR_eq⟩

private lemma marginalInv_hasDerivAt_of_Icc {K : ℕ} {γc : ℝ} {Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hAdm : IsAdmissible K γc Pstar)
    {a₁ a b b₁ : ℝ} (ha₁ : a₁ < a) (hab : a < b) (hb₁ : b < b₁)
    (hside : b₁ < 0 ∨ 0 < a₁) (hpos_d : ∀ x ∈ Icc a₁ b₁, 0 < deriv (deriv Pstar) x) :
    let pStar := deriv Pstar
    let ψ : ℝ → ℝ := fun m ↦ (marginalInv Pstar (m : EReal)).toReal
    0 < min (pStar a - pStar a₁) (pStar b₁ - pStar b) ∧
      (∀ m ∈ Ioo (pStar a₁) (pStar b₁),
        ψ m ∈ Ioo a₁ b₁ ∧ pStar (ψ m) = m ∧ HasDerivAt ψ (deriv pStar (ψ m))⁻¹ m) ∧
      ContinuousOn ψ (Ioo (pStar a₁) (pStar b₁)) ∧
      ∃ c_min > (0 : ℝ), ∀ x ∈ Icc a₁ b₁, c_min ≤ deriv pStar x := by
  let pStar := deriv Pstar; let ψ : ℝ → ℝ := fun m ↦ (marginalInv Pstar (m : EReal)).toReal
  have hPs := hAdm.isPriceSchedule; have hp_mono := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm
  have hp_cd := hPs.contDiffOn_deriv
  have hnz_Icc : ∀ x ∈ Icc a₁ b₁, x ≠ 0 := fun x hx ↦ by
    rcases hside with h | h <;> [exact (hx.2.trans_lt h).ne; exact (h.trans_le hx.1).ne']
  have hη : 0 < min (pStar a - pStar a₁) (pStar b₁ - pStar b) := lt_min
    (sub_pos.mpr (hp_mono (hnz_Icc _ ⟨le_rfl, (ha₁.trans hab).le.trans hb₁.le⟩)
      (hnz_Icc _ ⟨ha₁.le, (hab.trans hb₁).le⟩) ha₁))
    (sub_pos.mpr (hp_mono (hnz_Icc _ ⟨(ha₁.trans hab).le, hb₁.le⟩)
      (hnz_Icc _ ⟨(ha₁.trans hab).le.trans hb₁.le, le_rfl⟩) hb₁))
  have hp_cont : ContinuousOn pStar (Icc a₁ b₁) := hPs.continuousOn_deriv.mono hnz_Icc
  have hψ_cont : ContinuousOn ψ (Ioo (pStar a₁) (pStar b₁)) :=
    (continuousOn_toReal_marginalInv hK hγc hAdm).mono fun m hm ↦
      ⟨(leftSlopeLim_lt_deriv hK hγc hAdm
        (hnz_Icc a₁ ⟨le_rfl, (ha₁.trans hab).le.trans hb₁.le⟩)).trans
          (EReal.coe_lt_coe_iff.mpr hm.1),
      (EReal.coe_lt_coe_iff.mpr hm.2).trans (deriv_lt_rightSlopeLim hK hγc hAdm
        (hnz_Icc b₁ ⟨(ha₁.trans hab).le.trans hb₁.le, le_rfl⟩))⟩
  have hψ_mem : ∀ m ∈ Ioo (pStar a₁) (pStar b₁), ψ m ∈ Ioo a₁ b₁ ∧ pStar (ψ m) = m := fun m hm ↦ by
    obtain ⟨x, hx_Icc, hpx⟩ := intermediate_value_Icc (ha₁.trans (hab.trans hb₁)).le hp_cont
      ⟨hm.1.le, hm.2.le⟩
    have hψ_eq : ψ m = x := by
      dsimp [ψ]; rw [← hpx, marginalInv_deriv hK hγc hAdm (hnz_Icc x hx_Icc), EReal.toReal_coe]
    exact ⟨hψ_eq ▸ ⟨lt_of_le_of_ne hx_Icc.1 fun he ↦ hm.1.ne (by rw [← hpx, he]),
      lt_of_le_of_ne hx_Icc.2 fun he ↦ hm.2.ne' (by rw [← hpx, he])⟩, hψ_eq ▸ hpx⟩
  have hψ_deriv : ∀ m ∈ Ioo (pStar a₁) (pStar b₁),
      ψ m ∈ Ioo a₁ b₁ ∧ pStar (ψ m) = m ∧ HasDerivAt ψ (deriv pStar (ψ m))⁻¹ m := fun m hm ↦ by
    obtain ⟨hmem, hpeq⟩ := hψ_mem m hm
    refine ⟨hmem, hpeq, HasDerivAt.of_local_left_inverse
      (hψ_cont.continuousAt (isOpen_Ioo.mem_nhds hm))
      ((hp_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds (hnz_Icc _ (Ioo_subset_Icc_self hmem)))).hasDerivAt
      (hpos_d _ (Ioo_subset_Icc_self hmem)).ne'
      (eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun y hy ↦ (hψ_mem y hy).2)⟩
  have hcd_deriv : ContinuousOn (deriv pStar) (Icc a₁ b₁) :=
    ((hp_cd.continuousOn_derivWithin isOpen_compl_singleton.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (derivWithin_of_isOpen isOpen_compl_singleton hx).symm).mono hnz_Icc
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (ha₁.trans (hab.trans hb₁)).le) hcd_deriv
  exact ⟨hη, hψ_deriv, hψ_cont, deriv pStar x_min, hpos_d x_min hx_min_mem, fun _ hx ↦ hx_min hx⟩

private lemma variational_euler_lagrange_eq_zero {K : ℕ} {γc γd : ℝ}
    {f g Pstar A B : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hAdm : IsAdmissible K γc Pstar)
    (hA : ∀ z : ℝ, HasDerivAt A (f z) z) (hB : ∀ z : ℝ, HasDerivAt B (g z * f z) z)
    {n₀ : ℝ} (hn₀_ne : n₀ ≠ 0) (hn₀_dpos : 0 < deriv (deriv Pstar) n₀)
    (hloc : ∀ a b : ℝ, ∀ hab : a < b, (b < 0 ∨ 0 < a) → n₀ ∈ Ioo a b →
      (∀ x ∈ Icc a b, 0 < deriv (deriv Pstar) x) →
      ∃ δ₀ > (0 : ℝ), ∀ ε ∈ Icc (-δ₀) δ₀,
        let κ : ContDiffBump ((a + b) / 2) :=
          ⟨(b - a) / 4, (b - a) / 2, by linarith [hab], by linarith [hab]⟩
        (∫ n in Icc a b, (γd * n - (deriv Pstar n + ε * κ n)) *
            A (oliEffY K γc Pstar n (deriv Pstar n + ε * κ n)) +
          B (oliEffY K γc Pstar n (deriv Pstar n + ε * κ n))) ≤
        (∫ n in Icc a b, (γd * n - deriv Pstar n) *
            A (oliEffY K γc Pstar n (deriv Pstar n)) +
          B (oliEffY K γc Pstar n (deriv Pstar n)))) :
    let pStar := deriv Pstar; let z := pStar n₀ + (K : ℝ) * γc * n₀;
    -A z + (γd * n₀ - pStar n₀ + g z) * f z * (1 + ((K : ℝ) - 1) * γc / deriv pStar n₀) = 0 := by
  let pStar := deriv Pstar
  let E : ℝ → ℝ := fun n ↦ -A (pStar n + (K : ℝ) * γc * n) +
    (γd * n - pStar n + g (pStar n + (K : ℝ) * γc * n)) * f (pStar n + (K : ℝ) * γc * n) *
      (1 + ((K : ℝ) - 1) * γc / deriv pStar n)
  change E n₀ = 0; by_contra hE_ne
  have hPs := hAdm.isPriceSchedule; have hp_cd := hPs.contDiffOn_deriv
  have hg_cont : Continuous g := (assG_iff.mp hG).1.continuous
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun z ↦ (hA z).continuousAt
  have hB_cont : Continuous B := continuous_iff_continuousAt.mpr fun z ↦ (hB z).continuousAt
  have hcd_dp : ContinuousOn (deriv pStar) ({0}ᶜ) :=
    (hp_cd.continuousOn_derivWithin isOpen_compl_singleton.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (derivWithin_of_isOpen isOpen_compl_singleton hx).symm
  have hca_p : ContinuousAt pStar n₀ :=
    hPs.continuousOn_deriv.continuousAt (isOpen_compl_singleton.mem_nhds hn₀_ne)
  have hca_dp : ContinuousAt (deriv pStar) n₀ :=
    hcd_dp.continuousAt (isOpen_compl_singleton.mem_nhds hn₀_ne)
  have hca_E : ContinuousAt E n₀ := by
    have hca_z : ContinuousAt (fun n ↦ pStar n + (K : ℝ) * γc * n) n₀ :=
      hca_p.add (continuousAt_const.mul continuousAt_id)
    exact (hA_cont.continuousAt.comp hca_z).neg.add
      (((((continuousAt_const.mul continuousAt_id).sub hca_p).add
        (hg_cont.continuousAt.comp hca_z)).mul (hf_cont.continuousAt.comp hca_z)).mul
        (continuousAt_const.add (continuousAt_const.div hca_dp hn₀_dpos.ne')))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    ((hca_dp.eventually (Ioi_mem_nhds hn₀_dpos)).and (isOpen_compl_singleton.mem_nhds hn₀_ne))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hca_E (|E n₀| / 2)
    (half_pos (abs_pos.mpr hE_ne))
  let r : ℝ := min δ₁ δ₂ / 4; have hr : 0 < r := by positivity
  let a₁ := n₀ - 2 * r; let a := n₀ - r; let b := n₀ + r; let b₁ := n₀ + 2 * r
  have ha₁ : a₁ < a := by dsimp [a₁, a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb₁ : b < b₁ := by dsimp [b, b₁]; linarith
  have hIcc_ball₁ : Icc a₁ b₁ ⊆ Metric.ball n₀ δ₁ := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : r ≤ δ₁ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp [a₁, b₁] at hx; exact ⟨by linarith [hx.1, hδ₁], by linarith [hx.2, hδ₁]⟩
  have hIcc_nz : ∀ x ∈ Icc a₁ b₁, x ≠ 0 := fun x hx ↦ (hball₁ (hIcc_ball₁ hx)).2
  have hside₁ : b₁ < 0 ∨ 0 < a₁ := by
    by_contra hnot; push Not at hnot; exact hIcc_nz 0 ⟨hnot.2, hnot.1⟩ rfl
  have hside : b < 0 ∨ 0 < a := hside₁.imp (fun h ↦ hb₁.trans h) (fun h ↦ h.trans ha₁)
  have hIcc_dp : ∀ x ∈ Icc a₁ b₁, 0 < deriv pStar x := fun x hx ↦ (hball₁ (hIcc_ball₁ hx)).1
  have hIcc_ab_dp : ∀ x ∈ Icc a b, 0 < deriv pStar x :=
    fun x hx ↦ hIcc_dp x ⟨ha₁.le.trans hx.1, hx.2.trans hb₁.le⟩
  have hn₀_Ioo : n₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  obtain ⟨δ₀, hδ₀, hloc_le⟩ := hloc a b hab hside hn₀_Ioo hIcc_ab_dp
  let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  obtain ⟨hη, hψ_deriv, hψ_cont, c_min, hc_min, hc_min_le⟩ :=
    marginalInv_hasDerivAt_of_Icc hK hγc hAdm ha₁ hab hb₁ hside₁ hIcc_dp
  let η₀ := min (pStar a - pStar a₁) (pStar b₁ - pStar b)
  let ψ : ℝ → ℝ := fun m ↦ (marginalInv Pstar (m : EReal)).toReal
  let y_fn : ℝ → ℝ → ℝ := fun ε n ↦ oliEffY K γc Pstar n (pStar n + ε * κ n)
  let F : ℝ → ℝ → ℝ := fun ε n ↦
    (γd * n - (pStar n + ε * κ n)) * A (y_fn ε n) + B (y_fn ε n)
  let F' : ℝ → ℝ → ℝ := fun ε n ↦ (-A (y_fn ε n) +
    (γd * n - (pStar n + ε * κ n) + g (y_fn ε n)) * f (y_fn ε n) *
      (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)))) * κ n
  have hnz_ab : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx ↦ hIcc_nz x ⟨ha₁.le.trans hx.1, hx.2.trans hb₁.le⟩
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ K))
  have hm_mem : ∀ ε ∈ Ioo (-η₀) η₀, ∀ n ∈ Icc a b,
      pStar n + ε * κ n ∈ Ioo (pStar a₁) (pStar b₁) := fun ε hε n hn ↦ by
    have hp_ab := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm
    have hna := hp_ab.monotoneOn (hnz_ab a ⟨le_rfl, hab.le⟩) (hnz_ab n hn) hn.1
    have hnb := hp_ab.monotoneOn (hnz_ab n hn) (hnz_ab b ⟨hab.le, le_rfl⟩) hn.2
    have hεk : |ε * κ n| < η₀ := by
      rw [abs_mul, abs_of_nonneg κ.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) κ.le_one).trans_lt (abs_lt.mpr hε)
    exact ⟨by linarith [(abs_lt.mp hεk).1, min_le_left (pStar a - pStar a₁) (pStar b₁ - pStar b)],
      by linarith [(abs_lt.mp hεk).2, min_le_right (pStar a - pStar a₁) (pStar b₁ - pStar b)]⟩
  have hF_diff : ∀ n ∈ Icc a b, ∀ ε ∈ Ioo (-η₀) η₀, HasDerivAt (F · n) (F' ε n) ε :=
    fun n hn ε hε ↦ by
      obtain ⟨_, _, hψ_d⟩ := hψ_deriv _ (hm_mem ε hε n hn)
      have hm_d : HasDerivAt (fun t ↦ pStar n + t * κ n) (κ n) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (κ n)).const_add (pStar n)
      have hy_d : HasDerivAt (fun t ↦ y_fn t n)
          (κ n * (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)))) ε := by
        refine (((hm_d.add_const (γc * n)).add
          ((hψ_d.comp ε hm_d).const_mul (γc * ((K : ℝ) - 1)))).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by dsimp [y_fn, oliEffY, ψ])).congr_deriv
          (by simp only [div_eq_mul_inv]; ring)
      exact ((((hasDerivAt_const ε (γd * n)).sub hm_d).mul
        ((hA (y_fn ε n)).comp ε hy_d)).add ((hB (y_fn ε n)).comp ε hy_d)).congr_deriv
        (by dsimp [F']; ring)
  have h_abs_Icc {u v x : ℝ} (hx : x ∈ Icc u v) : |x| ≤ max |u| |v| := abs_le.mpr
    ⟨by linarith [neg_le_abs u, le_max_left |u| |v|, hx.1],
     by linarith [le_abs_self v, le_max_right |u| |v|, hx.2]⟩
  let Mp₁ := max |pStar a₁| |pStar b₁|
  let Ry := Mp₁ + γc * max |a| |b| + γc * ((K : ℝ) - 1) * max |a₁| |b₁|
  have hy_bnd : ∀ ε ∈ Ioo (-η₀) η₀, ∀ n ∈ Icc a b, y_fn ε n ∈ Icc (-Ry) Ry :=
    fun ε hε n hn ↦ by
      have hm_oo := hm_mem ε hε n hn
      have hm_abs := h_abs_Icc (Ioo_subset_Icc_self hm_oo); have hn_abs := h_abs_Icc hn
      have hψ_abs := h_abs_Icc (Ioo_subset_Icc_self (hψ_deriv _ hm_oo).1)
      have hy_abs : |y_fn ε n| ≤ Ry := by
        dsimp only [y_fn, oliEffY, ψ]
        have h1 : |pStar n + ε * κ n + γc * n + γc * ((K : ℝ) - 1) *
            (marginalInv Pstar ↑(pStar n + ε * κ n)).toReal| ≤ |pStar n + ε * κ n| + |γc * n| +
            |γc * ((K : ℝ) - 1) * (marginalInv Pstar ↑(pStar n + ε * κ n)).toReal| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hγc, abs_of_nonneg hK_nn] at h1
        have h2 := mul_le_mul_of_nonneg_left hψ_abs (mul_nonneg hγc.le hK_nn)
        have h3 := mul_le_mul_of_nonneg_left hn_abs hγc.le; dsimp only [Ry, Mp₁]; linarith
      exact abs_le.mp hy_abs
  have hRy_nn : 0 ≤ Ry := by
    have := hy_bnd 0 ⟨neg_lt_zero.mpr hη, hη⟩ a ⟨le_rfl, hab.le⟩; linarith [this.1, this.2]
  obtain ⟨yA, _, hyA_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith))
    ((continuous_abs.comp hA_cont).continuousOn : ContinuousOn (fun t ↦ |A t|) (Icc (-Ry) Ry))
  obtain ⟨yf, _, hyf_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith))
    (hf_cont.continuousOn : ContinuousOn f (Icc (-Ry) Ry))
  obtain ⟨yg, _, hyg_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith))
    ((continuous_abs.comp hg_cont).continuousOn : ContinuousOn (fun t ↦ |g t|) (Icc (-Ry) Ry))
  let Bnd : ℝ := |A yA| +
    (|γd| * max |a| |b| + Mp₁ + |g yg|) * f yf * (1 + γc * ((K : ℝ) - 1) / c_min)
  have hF'_bound : ∀ᵐ n ∂(volume.restrict (Icc a b)), ∀ ε ∈ Ioo (-η₀) η₀, ‖F' ε n‖ ≤ Bnd := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with n hn ε hε
    have hm_oo := hm_mem ε hε n hn; have hy_mem := hy_bnd ε hε n hn
    have hm_abs := h_abs_Icc (Ioo_subset_Icc_self hm_oo); have hn_abs := h_abs_Icc hn
    have hdp_ge := hc_min_le _ (Ioo_subset_Icc_self (hψ_deriv _ hm_oo).1)
    have hpos_t : 0 < 1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)) := by
      have := hc_min.trans_le hdp_ge; positivity
    have hdiv_le : 1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)) ≤
        1 + γc * ((K : ℝ) - 1) / c_min :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg hγc.le hK_nn) hc_min hdp_ge)
    have hlin : |γd * n - (pStar n + ε * κ n) + g (y_fn ε n)| ≤
        |γd| * max |a| |b| + Mp₁ + |g yg| := by
      have hg_le : |g (y_fn ε n)| ≤ |g yg| := hyg_max hy_mem
      have h_sub := (abs_add_le (γd * n - (pStar n + ε * κ n)) _).trans
        (add_le_add (abs_sub (γd * n) _) hg_le)
      rw [abs_mul] at h_sub; have := mul_le_mul_of_nonneg_left hn_abs (abs_nonneg γd)
      dsimp only [Mp₁]; linarith
    have h_prod := mul_le_mul (mul_le_mul hlin (hyf_max hy_mem) (hf_pos _).le (by positivity))
      hdiv_le hpos_t.le (mul_nonneg (by positivity) (hf_pos _).le)
    have h2 : |A (y_fn ε n)| + |γd * n - (pStar n + ε * κ n) + g (y_fn ε n)| * f (y_fn ε n) *
        (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n))) ≤ Bnd := by
      have hA_le : |A (y_fn ε n)| ≤ |A yA| := hyA_max hy_mem
      dsimp [Bnd]; linarith
    have h_term : |(γd * n - (pStar n + ε * κ n) + g (y_fn ε n)) * f (y_fn ε n) *
        (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)))| =
        |γd * n - (pStar n + ε * κ n) + g (y_fn ε n)| * f (y_fn ε n) *
        (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n))) := by
      rw [abs_mul, abs_mul, abs_of_pos (hf_pos _), abs_of_pos hpos_t]
    have h_abs1 : |-A (y_fn ε n) + (γd * n - (pStar n + ε * κ n) + g (y_fn ε n)) * f (y_fn ε n) *
        (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)))| ≤
        |A (y_fn ε n)| + |γd * n - (pStar n + ε * κ n) + g (y_fn ε n)| * f (y_fn ε n) *
          (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n))) :=
      (abs_add_le (-A (y_fn ε n)) _).trans (by rw [abs_neg, h_term])
    rw [Real.norm_eq_abs]; dsimp only [F']; rw [abs_mul, abs_of_nonneg κ.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) κ.le_one).trans (h_abs1.trans h2)
  have hm_on (ε : ℝ) : ContinuousOn (fun n ↦ pStar n + ε * κ n) (Icc a b) :=
    (hPs.continuousOn_deriv.mono hnz_ab).add (continuousOn_const.mul κ.continuous.continuousOn)
  have hψ_on {ε : ℝ} (hε : ε ∈ Ioo (-η₀) η₀) :
      ContinuousOn (fun n ↦ ψ (pStar n + ε * κ n)) (Icc a b) :=
    hψ_cont.comp (hm_on ε) fun n hn ↦ hm_mem ε hε n hn
  have hy_on {ε : ℝ} (hε : ε ∈ Ioo (-η₀) η₀) : ContinuousOn (y_fn ε) (Icc a b) :=
    ((hm_on ε).add (continuousOn_const.mul continuousOn_id)).add (continuousOn_const.mul (hψ_on hε))
  have hη_mem : (0 : ℝ) ∈ Ioo (-η₀) η₀ := ⟨neg_lt_zero.mpr hη, hη⟩
  have hcont_F_on {ε : ℝ} (hε : ε ∈ Ioo (-η₀) η₀) : ContinuousOn (F ε) (Icc a b) :=
    ((((continuousOn_const (c := γd)).mul continuousOn_id).sub (hm_on ε)).mul
      (hA_cont.continuousOn.comp (hy_on hε) fun _ _ ↦ mem_univ _)).add
      (hB_cont.continuousOn.comp (hy_on hε) fun _ _ ↦ mem_univ _)
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (Icc a b)) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hη_mem) fun _ hε ↦
      (hcont_F_on hε).aestronglyMeasurable measurableSet_Icc
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Icc a b)) := by
    have hcont_dp : ContinuousOn (fun n ↦ deriv pStar (ψ (pStar n + 0 * κ n))) (Icc a b) :=
      hcd_dp.comp (hψ_on hη_mem) fun n hn ↦
        hIcc_nz _ (Ioo_subset_Icc_self (hψ_deriv _ (hm_mem 0 hη_mem n hn)).1)
    have hcont_F'0 : ContinuousOn (F' 0) (Icc a b) := by
      dsimp only [F']
      refine ((hA_cont.continuousOn.comp (hy_on hη_mem) fun _ _ ↦ mem_univ _).neg.add
        ((((((continuousOn_const (c := γd)).mul continuousOn_id).sub (hm_on 0)).add
          (hg_cont.continuousOn.comp (hy_on hη_mem) fun _ _ ↦ mem_univ _)).mul
          (hf_cont.continuousOn.comp (hy_on hη_mem) fun _ _ ↦ mem_univ _)).mul
          (continuousOn_const.add (continuousOn_const.div hcont_dp fun n hn ↦
            (hIcc_dp _ (Ioo_subset_Icc_self
              (hψ_deriv _ (hm_mem 0 hη_mem n hn)).1)).ne')))).mul
        κ.continuous.continuousOn
    exact hcont_F'0.aestronglyMeasurable measurableSet_Icc
  have hderiv_I := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (isOpen_Ioo.mem_nhds hη_mem) hF_meas (hcont_F_on hη_mem).integrableOn_Icc hF'0_meas hF'_bound
    (integrableOn_const (C := Bnd) (hs := measure_Icc_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Icc fun n hn ε hε ↦ hF_diff n hn ε hε)
  have hF'0_eq : ∀ n ∈ Icc a b, F' 0 n = E n * κ n := fun n hn ↦ by
    have hψ_n : ψ (pStar n) = n := by
      dsimp [ψ]; rw [marginalInv_deriv hK hγc hAdm (hnz_ab n hn), EReal.toReal_coe]
    have hψ_n' : (marginalInv Pstar (pStar n : EReal)).toReal = n := hψ_n
    have hy_n : y_fn 0 n = pStar n + (K : ℝ) * γc * n := by
      dsimp only [y_fn, oliEffY]; rw [zero_mul, add_zero, hψ_n']; ring
    dsimp [F', E]; rw [zero_mul, add_zero, hψ_n, hy_n]; ring
  have hint_Ioo : ∫ n in Ioo a b, E n * κ n = 0 := by
    have hlocal_max : IsLocalMax (fun ε ↦ ∫ n in Icc a b, F ε n) 0 :=
      eventually_of_mem (Icc_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀) fun ε hε ↦ by
        simpa [F, y_fn, pStar] using hloc_le ε hε
    have hz := hlocal_max.hasDerivAt_eq_zero hderiv_I.2
    rw [setIntegral_congr_fun measurableSet_Icc hF'0_eq] at hz
    rwa [← integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioc]
  have hE_ball : ∀ x ∈ Icc a b, |E x - E n₀| < |E n₀| / 2 := fun x hx ↦ hball₂ <| by
    rw [Real.dist_eq, abs_lt]
    have : r ≤ δ₂ / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp [a, b] at hx; exact ⟨by linarith [hx.1, hδ₂], by linarith [hx.2, hδ₂]⟩
  have hca_z_on : ContinuousOn (fun n ↦ pStar n + (K : ℝ) * γc * n) (Icc a b) :=
    (hPs.continuousOn_deriv.mono hnz_ab).add (continuousOn_const.mul continuousOn_id)
  have hcont_E_on : ContinuousOn E (Icc a b) := by
    dsimp only [E]
    exact (hA_cont.continuousOn.comp hca_z_on fun _ _ ↦ mem_univ _).neg.add
      ((((((continuousOn_const (c := γd)).mul continuousOn_id).sub
        (hPs.continuousOn_deriv.mono hnz_ab)).add
        (hg_cont.continuousOn.comp hca_z_on fun _ _ ↦ mem_univ _)).mul
        (hf_cont.continuousOn.comp hca_z_on fun _ _ ↦ mem_univ _)).mul
        (continuousOn_const.add (continuousOn_const.div (hcd_dp.mono hnz_ab)
          fun x hx ↦ (hIcc_ab_dp x hx).ne')))
  have hint_ab_E : IntegrableOn (fun x ↦ E x * κ x) (Ioo a b) :=
    (hcont_E_on.mul κ.continuous.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hκ1 : κ n₀ = 1 := κ.one_of_mem_closedBall <| by
    have hmid : n₀ = (a + b) / 2 := by dsimp [a, b]; ring
    rw [Metric.mem_closedBall, hmid, dist_self]; exact κ.rIn_pos.le
  have hcontra {c : ℝ} (hpos : ∀ x ∈ Ioo a b, 0 < c * E x) : False := by
    have hz := eq_zero_on_open_of_nonneg_integral_zero (φ := fun x ↦ c * (E x * κ x)) isOpen_Ioo
      ((continuousOn_const.mul (hcont_E_on.mul κ.continuous.continuousOn)).mono
        Ioo_subset_Icc_self)
      (fun x hx ↦ by rw [← mul_assoc]; exact mul_nonneg (hpos x hx).le κ.nonneg)
      (hint_ab_E.const_mul c)
      (by rw [MeasureTheory.integral_const_mul, hint_Ioo, mul_zero]) n₀ hn₀_Ioo
    rw [hκ1, mul_one] at hz; exact (hpos n₀ hn₀_Ioo).ne' hz
  rcases lt_or_gt_of_ne hE_ne with hE_neg | hE_pos
  · refine hcontra (c := -1) fun x hx ↦ ?_
    have := abs_lt.mp (hE_ball x (Ioo_subset_Icc_self hx)); rw [abs_of_neg hE_neg] at this; linarith
  · refine hcontra (c := 1) fun x hx ↦ ?_
    have := abs_lt.mp (hE_ball x (Ioo_subset_Icc_self hx)); rw [abs_of_pos hE_pos] at this; linarith

end VariationalPerturbation

section OligopolyODEProof

private lemma perturbation_Icc_le {K : ℕ} {γc γd : ℝ} {f g Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hNE : IsSymmetricNashEquilibrium K γc γd f g Pstar)
    {a b : ℝ} (hab : a < b) (hside : b < 0 ∨ 0 < a)
    (hpos_d : ∀ x ∈ Icc a b, 0 < deriv (deriv Pstar) x) :
    ∃ δ₀ > (0 : ℝ), ∀ ε ∈ Icc (-δ₀) δ₀,
      let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
      (b < 0 → ∫ n in Icc a b, oliEtaMinus K γc γd f g Pstar n (deriv Pstar n + ε * κ n) ≤
        ∫ n in Icc a b, oliEtaMinus K γc γd f g Pstar n (deriv Pstar n)) ∧
      (0 < a → ∫ n in Icc a b, oliEtaPlus K γc γd f g Pstar n (deriv Pstar n + ε * κ n) ≤
        ∫ n in Icc a b, oliEtaPlus K γc γd f g Pstar n (deriv Pstar n)) := by
  let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  let P1 : ℝ → ℝ → ℝ := fun ε n ↦ Pstar n + ε * ∫ t in (0 : ℝ)..n, κ t
  obtain ⟨hAdm, hMax⟩ := isSymmetricNashEquilibrium_iff.mp hNE
  obtain ⟨hκ_zero, hderiv_eq, ε', hε', hpert⟩ :=
    perturbation_admissible_and_limits hK hγc hAdm hab hside hpos_d
  obtain ⟨_, hint_neg_0, hint_pos_0, hpayoff_0⟩ := dealerPayoffOli_eq_fubini_aux (γd := γd)
    hK hγc hG hf_pos hf_cont hf_int hf2_int hAdm hAdm rfl rfl
  refine ⟨ε', hε', fun ε hε ↦ ?_⟩
  obtain ⟨hAdm_ε, hL_ε, hR_ε⟩ := hpert ε hε
  obtain ⟨hcomp_ε, hint_neg_ε, hint_pos_ε, hpayoff_ε⟩ := dealerPayoffOli_eq_fubini_aux (γd := γd)
    hK hγc hG hf_pos hf_cont hf_int hf2_int hAdm hAdm_ε hL_ε hR_ε
  have hle := hMax (P1 ε) hcomp_ε
  rw [hpayoff_ε, hpayoff_0, EReal.coe_le_coe_iff] at hle
  refine ⟨fun hb0 ↦ ?_, fun ha0 ↦ ?_⟩
  · have hIoi : ∫ n in Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv (P1 ε) n) =
        ∫ n in Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv Pstar n) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [hderiv_eq ε x hx.ne', hκ_zero x fun h ↦ (h.2.trans hb0).not_gt hx, mul_zero, add_zero]
    have hIio : ∫ n in Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv (P1 ε) n) ≤
        ∫ n in Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv Pstar n) := by linarith
    have hsub : Icc a b ⊆ Iio 0 := fun x hx ↦ hx.2.trans_lt hb0
    have hm_diff := (measurableSet_Iio (a := (0 : ℝ))).diff (measurableSet_Icc (a := a) (b := b))
    rw [← Set.union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_self_right hm_diff
        (hint_neg_ε.mono_set hsub) (hint_neg_ε.mono_set sdiff_subset),
      setIntegral_union disjoint_sdiff_self_right hm_diff
        (hint_neg_0.mono_set hsub) (hint_neg_0.mono_set sdiff_subset),
      setIntegral_congr_fun hm_diff fun x hx ↦ by
        rw [hderiv_eq ε x (mem_Iio.mp hx.1).ne, hκ_zero x fun h ↦ hx.2 (Ioo_subset_Icc_self h),
          mul_zero, add_zero],
      setIntegral_congr_fun measurableSet_Icc
        fun x hx ↦ by rw [hderiv_eq ε x (hx.2.trans_lt hb0).ne]] at hIio
    linarith
  · have hIio : ∫ n in Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv (P1 ε) n) =
        ∫ n in Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv Pstar n) :=
      setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
        rw [hderiv_eq ε x (mem_Iio.mp hx).ne,
          hκ_zero x fun h ↦ (mem_Iio.mp hx).not_gt (ha0.trans h.1), mul_zero, add_zero]
    have hIoi : ∫ n in Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv (P1 ε) n) ≤
        ∫ n in Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv Pstar n) := by linarith
    have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ ha0.trans_le hx.1
    have hm_diff := (measurableSet_Ioi (a := (0 : ℝ))).diff (measurableSet_Icc (a := a) (b := b))
    rw [← Set.union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_self_right hm_diff
        (hint_pos_ε.mono_set hsub) (hint_pos_ε.mono_set sdiff_subset),
      setIntegral_union disjoint_sdiff_self_right hm_diff
        (hint_pos_0.mono_set hsub) (hint_pos_0.mono_set sdiff_subset),
      setIntegral_congr_fun hm_diff fun x hx ↦ by
        rw [hderiv_eq ε x (mem_Ioi.mp hx.1).ne', hκ_zero x fun h ↦ hx.2 (Ioo_subset_Icc_self h),
          mul_zero, add_zero],
      setIntegral_congr_fun measurableSet_Icc
        fun x hx ↦ by rw [hderiv_eq ε x (ha0.trans_le hx.1).ne']] at hIoi
    linarith

private lemma eqOn_of_nowhereDense_zero {s : Set ℝ} (hs_open : IsOpen s) (hs_ord : s.OrdConnected)
    {p φ₁ φ₂ : ℝ → ℝ} (hp : ContDiffOn ℝ 1 p s) (hsm : StrictMonoOn p s)
    (hφ₁ : ContinuousOn φ₁ s) (hφ₂ : ContinuousOn φ₂ s)
    (heq : ∀ x ∈ s, 0 < deriv p x → φ₁ x = φ₂ x) : ∀ x ∈ s, φ₁ x = φ₂ x := by
  obtain ⟨hnn, hnd⟩ := (strictMonoOn_iff_nonneg_isNowhereDense_deriv_zero hs_open hs_ord hp).mp hsm
  let U : Set ℝ := {y ∈ s | 0 < deriv p y}; have hU_sub : U ⊆ s := fun _ h ↦ h.1
  intro x hx
  have hx_cl : x ∈ closure U := by
    rw [Metric.mem_closure_iff]; intro ε hε; by_contra! hnot
    have hsub : s ∩ Metric.ball x ε ⊆ closure {y ∈ s | deriv p y = 0} := fun y hy ↦
      subset_closure ⟨hy.1, le_antisymm (not_lt.mp fun hpos ↦
        (hnot y ⟨hy.1, hpos⟩).not_gt (dist_comm y x ▸ hy.2)) (hnn y hy.1)⟩
    have h1 : x ∈ interior (s ∩ Metric.ball x ε) := by
      rw [(hs_open.inter Metric.isOpen_ball).interior_eq]; exact ⟨hx, Metric.mem_ball_self hε⟩
    have hmem : x ∈ interior (closure {y ∈ s | deriv p y = 0}) := interior_mono hsub h1
    rw [hnd] at hmem; exact hmem
  have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  exact tendsto_nhds_unique ((hφ₁ x hx).mono_left (nhdsWithin_mono x hU_sub))
    (((hφ₂ x hx).mono_left (nhdsWithin_mono x hU_sub)).congr'
      ((eventually_mem_nhdsWithin (s := U)).mono fun y hy ↦ (heq y hy.1 hy.2).symm))

private lemma lem_oli_unique_of_density {K : ℕ} {γc γd : ℝ} {f g Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hNE : IsSymmetricNashEquilibrium K γc γd f g Pstar) :
    IsOligopolyODESol K γc γd f g (deriv Pstar) := by
  obtain ⟨hAdm, _⟩ := isSymmetricNashEquilibrium_iff.mp hNE
  have hPs := hAdm.isPriceSchedule; have hp_cd := hPs.contDiffOn_deriv
  have hp_sm := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm
  obtain ⟨hposF, hposFb, hderivF, hderivFb, hderivH, hderivHb⟩ :=
    eff_pos_and_deriv hG hf_pos hf_cont hf_int hf2_int
  have hF_cont : Continuous (effCDF f) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hderivF z).continuousAt
  have hFb_cont : Continuous (effSurvival f) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hderivFb z).continuousAt
  have hg_cont : Continuous g := (assG_iff.mp hG).1.continuous
  have hdp_cont : ContinuousOn (deriv (deriv Pstar)) ({0}ᶜ) :=
    (hp_cd.continuousOn_derivWithin isOpen_compl_singleton.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (derivWithin_of_isOpen isOpen_compl_singleton hx).symm
  have hz_cont {s : Set ℝ} (hs : s ⊆ ({0}ᶜ : Set ℝ)) :
      ContinuousOn (fun n ↦ deriv Pstar n + (K : ℝ) * γc * n) s :=
    (hPs.continuousOn_deriv.mono hs).add (continuousOn_const.mul continuousOn_id)
  have hA_cont {s : Set ℝ} (hs : s ⊆ ({0}ᶜ : Set ℝ)) :
      ContinuousOn (fun n ↦ odeNumA K γc γd g n (deriv Pstar n)) s := by
    simp only [odeNumA_def]
    exact ((continuousOn_const.mul continuousOn_id).sub (hPs.continuousOn_deriv.mono hs)).add
      (hg_cont.continuousOn.comp (hz_cont hs) fun _ _ ↦ mem_univ _)
  have hK_ne : ((K : ℝ) - 1) * γc ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (by omega : K ≠ 1))) hγc.ne'
  have hsub_neg : Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ h ↦ h.ne
  have hsub_pos : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ h ↦ h.ne'
  have hDm_cont : ContinuousOn (fun n ↦ odeDenMinus K γc γd f g n (deriv Pstar n)) (Iio 0) := by
    simp only [odeDenMinus_def]
    exact ((hF_cont.continuousOn.comp (hz_cont hsub_neg) fun _ _ ↦ mem_univ _).div
      (hf_cont.continuousOn.comp (hz_cont hsub_neg) fun _ _ ↦ mem_univ _)
      fun n _ ↦ (hf_pos _).ne').sub (hA_cont hsub_neg)
  have hDp_cont : ContinuousOn (fun n ↦ odeDenPlus K γc γd f g n (deriv Pstar n)) (Ioi 0) := by
    simp only [odeDenPlus_def]
    exact (((hFb_cont.continuousOn.comp (hz_cont hsub_pos) fun _ _ ↦ mem_univ _).div
      (hf_cont.continuousOn.comp (hz_cont hsub_pos) fun _ _ ↦ mem_univ _)
      fun n _ ↦ (hf_pos _).ne').neg).sub (hA_cont hsub_pos)
  have hmul_neg : ∀ n ∈ Iio (0 : ℝ),
      deriv (deriv Pstar) n * odeDenMinus K γc γd f g n (deriv Pstar n) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (deriv Pstar n) := by
    refine eqOn_of_nowhereDense_zero isOpen_Iio ordConnected_Iio (hp_cd.mono hsub_neg)
      (hp_sm.mono hsub_neg) ((hdp_cont.mono hsub_neg).mul hDm_cont)
      (continuousOn_const.mul (hA_cont hsub_neg)) fun n hn hdp ↦ ?_
    have h_el := variational_euler_lagrange_eq_zero (γd := γd) hK hγc hG hf_pos hf_cont hAdm
      hderivF hderivH hn.ne hdp fun a b hab hside hn_ab hpos_d ↦
        let ⟨δ₀, hδ₀, hle⟩ := perturbation_Icc_le (γd := γd) hK hγc hG hf_pos hf_cont
          hf_int hf2_int hNE hab hside hpos_d
        ⟨δ₀, hδ₀, fun ε hε ↦ by
          simpa only [oliEtaMinus_apply, effCDF_def] using
            (hle ε hε).1 (hside.resolve_right fun ha0 ↦ (ha0.trans hn_ab.1).not_gt hn)⟩
    dsimp only at h_el; set z := deriv Pstar n + (K : ℝ) * γc * n
    have h_id : (deriv (deriv Pstar) n * odeDenMinus K γc γd f g n (deriv Pstar n) -
          ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (deriv Pstar n)) *
          f z * deriv (deriv Pstar) n =
        -(deriv (deriv Pstar) n * deriv (deriv Pstar) n) *
          (-effCDF f z + (γd * n - deriv Pstar n + g z) * f z *
            (1 + ((K : ℝ) - 1) * γc / deriv (deriv Pstar) n)) := by
      rw [odeDenMinus_def, odeNumA_def]; dsimp only [z]
      field_simp [(hf_pos _).ne', hdp.ne']; ring
    rw [h_el, mul_zero] at h_id
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp h_id).resolve_right hdp.ne')).resolve_right
      (hf_pos z).ne']
  have hmul_pos : ∀ n ∈ Ioi (0 : ℝ),
      deriv (deriv Pstar) n * odeDenPlus K γc γd f g n (deriv Pstar n) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (deriv Pstar n) := by
    refine eqOn_of_nowhereDense_zero isOpen_Ioi ordConnected_Ioi (hp_cd.mono hsub_pos)
      (hp_sm.mono hsub_pos) ((hdp_cont.mono hsub_pos).mul hDp_cont)
      (continuousOn_const.mul (hA_cont hsub_pos)) fun n hn hdp ↦ ?_
    have h_el := variational_euler_lagrange_eq_zero (γd := γd) hK hγc hG hf_pos hf_cont hAdm
      (fun z ↦ by simpa using (hderivFb z).neg) (fun z ↦ by simpa using (hderivHb z).neg)
      hn.ne' hdp fun a b hab hside hn_ab hpos_d ↦
        let ⟨δ₀, hδ₀, hle⟩ := perturbation_Icc_le (γd := γd) hK hγc hG hf_pos hf_cont
          hf_int hf2_int hNE hab hside hpos_d
        ⟨δ₀, hδ₀, fun ε hε ↦ by
          have hr (x m : ℝ) : (γd * x - m) * (-effSurvival f (oliEffY K γc Pstar x m)) +
              (-∫ t in Ioi (oliEffY K γc Pstar x m), g t * f t) =
              oliEtaPlus K γc γd f g Pstar x m := by rw [oliEtaPlus_apply]; ring
          simp only [Pi.neg_apply, hr]
          exact (hle ε hε).2 (hside.resolve_left fun hb0 ↦ (hn_ab.2.trans hb0).not_gt hn)⟩
    simp only [Pi.neg_apply, neg_neg] at h_el; set z := deriv Pstar n + (K : ℝ) * γc * n
    have h_id : (deriv (deriv Pstar) n * odeDenPlus K γc γd f g n (deriv Pstar n) -
          ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (deriv Pstar n)) *
          f z * deriv (deriv Pstar) n =
        -(deriv (deriv Pstar) n * deriv (deriv Pstar) n) *
          (effSurvival f z + (γd * n - deriv Pstar n + g z) * f z *
            (1 + ((K : ℝ) - 1) * γc / deriv (deriv Pstar) n)) := by
      rw [odeDenPlus_def, odeNumA_def]; dsimp only [z]
      field_simp [(hf_pos _).ne', hdp.ne']; ring
    rw [h_el, mul_zero] at h_id
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp h_id).resolve_right hdp.ne')).resolve_right
      (hf_pos z).ne']
  refine isOligopolyODESol_iff.mpr ⟨hp_sm, hp_cd, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have heq := hmul_neg n hn
    have hden_ne : odeDenMinus K γc γd f g n (deriv Pstar n) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at heq; rw [odeDenMinus_def, (mul_eq_zero.mp heq.symm).resolve_left hK_ne,
        sub_zero] at h0; exact (div_pos (hposF _) (hf_pos _)).ne' h0
    exact ⟨hden_ne, eq_div_of_mul_eq hden_ne heq⟩
  · have heq := hmul_pos n hn
    have hden_ne : odeDenPlus K γc γd f g n (deriv Pstar n) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at heq; rw [odeDenPlus_def, (mul_eq_zero.mp heq.symm).resolve_left hK_ne,
        sub_zero, neg_eq_zero] at h0; exact (div_pos (hposFb _) (hf_pos _)).ne' h0
    exact ⟨hden_ne, eq_div_of_mul_eq hden_ne heq⟩

/-- **Lemma 2.14 (`\label{lem:dealer:oli:unique}`, general `AssG`/`AssMon` form)**: if `P_*` is a
symmetric Nash equilibrium for `K ≥ 2` dealers under `AssG g ∧ AssMon f g`, then `deriv P_*`
satisfies the oligopoly equilibrium ODE `\label{eq:lem:dealer:oli:unique:ODE}` with nonvanishing
denominators on `(-∞, 0)` and `(0, ∞)` (`July26.tex:378-389, 861-915`). -/
theorem lem_oli_unique_of_assMon {K : ℕ} {γc γd : ℝ} {f g Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hNE : IsSymmetricNashEquilibrium K γc γd f g Pstar) :
    IsOligopolyODESol K γc γd f g (deriv Pstar) :=
  let ⟨h1, h2, h3, h4⟩ := assMon_parts hMon
  lem_oli_unique_of_density hK hγc hG h1 h2 h3 h4 hNE

/-- **Lemma 2.14 (`\label{lem:dealer:oli:unique}`, `AssType` form)**: if `P_*` is a symmetric Nash
equilibrium for `K ≥ 2` dealers under Assumption `\ref{ass:type}`, then `deriv P_*` satisfies the
oligopoly equilibrium ODE `\label{eq:lem:dealer:oli:unique:ODE}` with nonvanishing denominators on
`(-∞, 0)` and `(0, ∞)` (`July26.tex:378-389`). -/
theorem lem_oli_unique_of_assType {Ω : Type*} [MeasurableSpace Ω] {fM fS : ℝ → ℝ}
    {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ} {Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hAss : AssType fM fS ε S M μ)
    (hNE : IsSymmetricNashEquilibrium K γc γd (effDensity fM fS γc) (condMean fM fS γc) Pstar) :
    IsOligopolyODESol K γc γd (effDensity fM fS γc) (condMean fM fS γc) (deriv Pstar) :=
  lem_oli_unique_of_density hK hγc (assG_of_assType hAss hγc) (effDensity_pos hAss hγc)
    (contDiff_effDensity hAss hγc).continuous (isLogConcavePDF_effDensity hAss hγc).integrable
    (integrable_pow_mul_effDensity hAss hγc 2) hNE

end OligopolyODEProof
end Papers.arxiv_2107_12094
