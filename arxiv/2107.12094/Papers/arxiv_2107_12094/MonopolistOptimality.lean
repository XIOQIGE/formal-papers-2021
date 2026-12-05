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
public import Papers.arxiv_2107_12094.ConditionalPayoff
public import Papers.arxiv_2107_12094.Monopolist

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2107_12094.Calculus

/-!
# Monopolistic Dealer Optimality and Comparative Statics (`arXiv:2107.12094`, Sec. 2.1, App. B)

Formalizes Lemma 2.12 (`\label{lem:dealer:mon}`) and the general comparative-statics and
convexity properties of Remark 2.13 (`\label{rem:normal2}`) from
`July26.tex`.
-/

public section

open Filter intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_12094

private lemma assMon_parts {f g : ℝ → ℝ} (hMon : AssMon f g) :
    (∀ y, 0 < f y) ∧ Continuous f ∧ Integrable f volume ∧ (∫ y, f y = 1) ∧
      Integrable (fun y ↦ y ^ 2 * f y) volume ∧
      (∀ y < sInf {y : ℝ | effCDF f y / f y + y - g y = 0}, 0 < deriv (monLeftFun f g) y) ∧
      (∀ y ≥ sInf {y : ℝ | effCDF f y / f y + y - g y = 0}, 0 ≤ monLeftFun f g y) ∧
      (∀ y > sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0},
        0 < deriv (monRightFun f g) y) ∧
      (∀ y ≤ sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}, monRightFun f g y ≤ 0) := by
  rw [assMon_def, assMonLiteral_def] at hMon
  rcases hMon with ⟨⟨h1, h2, h3, h4, h5, ⟨_, h7, h8⟩, ⟨_, h10, h11⟩⟩, _⟩
  rw [← (funext (monLeftFun_apply f g) : monLeftFun f g = _)] at h7
  rw [← (funext (monRightFun_apply f g) : monRightFun f g = _)] at h10
  exact ⟨h1, h2, h3, h4, h5, h7, fun y hy ↦ (monLeftFun_apply f g y).symm ▸ h8 y hy,
    h10, fun y hy ↦ (monRightFun_apply f g y).symm ▸ h11 y hy⟩

private lemma integrable_gf_of_assG_assMon {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    Integrable (fun y ↦ g y * f y) volume ∧ Integrable (fun y ↦ g y ^ 2 * f y) volume := by
  rcases assG_iff.mp hG with ⟨hg_cd, C, hC0, hCg⟩
  obtain ⟨hf_pos, hf_cont, hf_int, _, hf2_int, _⟩ := assMon_parts hMon
  refine ⟨(((hf_int.const_mul 2).add hf2_int).const_mul C).mono'
      (hg_cd.continuous.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_),
    ((hf_int.add hf2_int).const_mul (2 * C ^ 2)).mono'
      ((hg_cd.continuous.pow 2).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)⟩
  · simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
    have h1 : 1 + |y| ≤ 2 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    exact (mul_le_mul_of_nonneg_right ((hCg y).trans <| mul_le_mul_of_nonneg_left h1 hC0.le)
      (hf_pos y).le).trans_eq (by ring)
  · simp only [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
    have hb := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCg y) 2
    exact (mul_le_mul_of_nonneg_right (show g y ^ 2 ≤ 2 * C ^ 2 * (1 + y ^ 2) by
      nlinarith [hb, sq_nonneg (|y| - 1), sq_abs y, sq_nonneg C]) (hf_pos y).le).trans_eq (by ring)

private lemma eff_hasDerivAt {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    (∀ y, HasDerivAt (effCDF f) (f y) y) ∧ (∀ y, HasDerivAt (effSurvival f) (-f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Iic x, g t * f t) (g y * f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, g t * f t) (-(g y * f y)) y) := by
  obtain ⟨_, hf_cont, hf_int, _⟩ := assMon_parts hMon
  obtain ⟨hgf_int, _⟩ := integrable_gf_of_assG_assMon hG hMon
  have hIic {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Iic x, h t) (h y) y :=
    ((integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).const_add
      (∫ t in Set.Iic (0 : ℝ), h t)).congr_of_eventuallyEq <| Eventually.of_forall fun x ↦ by
      dsimp only; rcases le_total 0 x with hx | hx
      · rw [← Iic_union_Ioc_eq_Iic hx, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn, integral_of_le hx]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := x) (b := x) (c := 0) le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn
        rw [Iic_union_Ioc_eq_Iic hx] at h0; rw [integral_symm, integral_of_le hx]; linarith
  have hIoi {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, h t) (-h y) y :=
    ((hIic hc hi y).const_sub (∫ t, h t)).congr_deriv (by ring) |>.congr_of_eventuallyEq <|
      Eventually.of_forall fun x ↦ by
        dsimp only; have hs := integral_add_compl (measurableSet_Iic (a := x)) hi
        rw [Set.compl_Iic] at hs; linarith
  have hgf_c := (assG_iff.mp hG).1.continuous.mul hf_cont
  exact ⟨fun y ↦ (hIic hf_cont hf_int y).congr_of_eventuallyEq (Eventually.of_forall <|
      effCDF_def f), fun y ↦ (hIoi hf_cont hf_int y).congr_of_eventuallyEq
    (Eventually.of_forall <| effSurvival_def f), hIic hgf_c hgf_int, hIoi hgf_c hgf_int⟩

private lemma eq_zero_on_open_of_nonneg_integral_zero {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ U) (hnn : ∀ x ∈ U, 0 ≤ φ x) (hint : IntegrableOn φ U)
    (hzero : ∫ x in U, φ x = 0) : ∀ x ∈ U, φ x = 0 :=
  Measure.eqOn_open_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem hU.measurableSet hnn) hint).mp hzero) hU hcont continuousOn_const

private lemma scalar_max_zero {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible 1 γc P) (y : ℝ) :
    P (optTradeSym 1 γc P y) + (γc / 2) * optTradeSym 1 γc P y ^ 2 ≤ y * optTradeSym 1 γc P y := by
  have h0 := hP.optTradeSym_isMaxOn_scalar (K := 1) le_rfl y (mem_univ (0 : ℝ))
  simp only [clientScalarPayoff_apply, Nat.cast_one, one_mul, mul_zero,
    hP.isPriceSchedule.map_zero, sub_zero, zero_pow two_ne_zero, Set.mem_ofPred_eq] at h0; linarith

private lemma mon_integrand_upper_bound {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {g P : ℝ → ℝ} (hP : IsAdmissible 1 γc P) (y : ℝ) : let n := optTradeSym 1 γc P y
    P n - g y * n - (γd / 2) * n ^ 2 ≤ (y - g y) ^ 2 / (2 * (γc + γd)) := by
  dsimp only; set n := optTradeSym 1 γc P y; have h0 := scalar_max_zero hP y
  have hsq : (y - g y) * n - ((γc + γd) / 2) * n ^ 2 ≤ (y - g y) ^ 2 / (2 * (γc + γd)) :=
    (le_div_iff₀ (by positivity)).mpr <| by nlinarith [sq_nonneg ((γc + γd) * n - (y - g y))]
  linarith

private lemma mon_upper_integrable {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    Integrable (fun y ↦ ((y - g y) ^ 2 / (2 * (γc + γd))) * f y) volume := by
  obtain ⟨hf_pos, hf_cont, _, _, hf2_int, _⟩ := assMon_parts hMon
  obtain ⟨_, hg2_int⟩ := integrable_gf_of_assG_assMon hG hMon
  refine ((hf2_int.add hg2_int).const_mul (2 / (2 * (γc + γd)))).mono'
    ((((continuous_id.sub (assG_iff.mp hG).1.continuous).pow 2).div_const _).mul
      hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (show (y - g y) ^ 2 ≤
    2 * (y ^ 2 + g y ^ 2) by nlinarith [sq_nonneg (y + g y)]) (by linarith))
    (hf_pos y).le).trans_eq (by dsimp only [Pi.add_apply]; ring)

private lemma continuous_dealerPayoffMon_integrand {γc γd : ℝ} {f g P : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) (hP : IsAdmissible 1 γc P) :
    Continuous (fun y ↦ let n := optTradeSym 1 γc P y; (P n - g y * n - (γd / 2) * n ^ 2) * f y) :=
  let hn := continuous_optTradeSym (K := 1) le_rfl hP
  (((hP.isPriceSchedule.continuous.comp hn).sub ((assG_iff.mp hG).1.continuous.mul hn)).sub
    (continuous_const.mul (hn.pow 2))).mul (assMon_parts hMon).2.1

private lemma integrable_posPart_dealerPayoffMon {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g P : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (hP : IsAdmissible 1 γc P) :
    Integrable (fun y ↦ max (let n := optTradeSym 1 γc P y
      (P n - g y * n - (γd / 2) * n ^ 2) * f y) 0) volume :=
  (mon_upper_integrable hγc hγd hG hMon).mono' ((continuous_dealerPayoffMon_integrand hG hMon
    hP).max continuous_const).aestronglyMeasurable <| ae_of_all _ fun y ↦ by
    have hp := ((assMon_parts hMon).1 y).le
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (mul_le_mul_of_nonneg_right (mon_integrand_upper_bound hγc hγd (g := g) hP y)
      hp) (mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) hp)

/-- **Lemma 2.12 (`\label{lem:dealer:mon}`, finiteness above)**: `J_d(P) < ⊤` (`July26.tex:745`). -/
theorem dealerPayoffMon_lt_top {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g P : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) (hP : IsAdmissible 1 γc P) :
    dealerPayoffMon γc γd f g P < ⊤ := by
  rw [dealerPayoffMon_def]; by_cases hi : Integrable (fun y ↦
      let n := optTradeSym 1 γc P y; (P n - g y * n - (γd / 2) * n ^ 2) * f y) volume
  · rw [payoffEReal_of_integrable hi]; exact EReal.coe_lt_top _
  · rw [payoffEReal_of_not_integrable_of_posPart hi
      (integrable_posPart_dealerPayoffMon hγc hγd hG hMon hP)]; exact bot_lt_top

/-- Under `IsAdmissible 1 γc P` and `n^P ∈ L²(f)`, the integrand is `L¹` (`July26.tex:745`). -/
theorem integrable_dealerPayoffMon_of_integrable_sq {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g P : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (hP : IsAdmissible 1 γc P)
    (hsq : Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume) :
    Integrable (fun y ↦ let n := optTradeSym 1 γc P y
      (P n - g y * n - (γd / 2) * n ^ 2) * f y) volume := by
  obtain ⟨hf_pos, _, hf_int, _⟩ := assMon_parts hMon
  obtain ⟨_, hg2_int⟩ := integrable_gf_of_assG_assMon hG hMon
  let c₀ := |(limUnder (𝓝[<] 0) (deriv P) + limUnder (𝓝[>] 0) (deriv P)) / 2|
  refine ((mon_upper_integrable hγc hγd hG hMon).add (((hf_int.const_mul (c₀ ^ 2 / 2)).add
    (hg2_int.div_const 2)).add (hsq.const_mul (1 + (γc + γd) / 2)))).mono'
    (continuous_dealerPayoffMon_integrand hG hMon hP).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  set n := optTradeSym 1 γc P y; have hup := mon_integrand_upper_bound hγc hγd (g := g) hP y
  have hlow : -c₀ * |n| - (γc / 2) * n ^ 2 ≤ P n := (lem_schedule_1_estimate hγc hP y).2.2.1
  have hgn : |g y * n| ≤ g y ^ 2 / 2 + n ^ 2 / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|g y| - |n|), sq_abs (g y), sq_abs n]
  have hbd : |P n - g y * n - (γd / 2) * n ^ 2| ≤ (y - g y) ^ 2 / (2 * (γc + γd)) +
      (c₀ ^ 2 / 2 + g y ^ 2 / 2 + (1 + (γc + γd) / 2) * n ^ 2) := abs_le.mpr ⟨by
    nlinarith [sq_nonneg (c₀ - |n|), sq_abs n, (abs_le.mp hgn).2,
      show (0 : ℝ) ≤ (y - g y) ^ 2 / (2 * (γc + γd)) by positivity],
    by linarith [show 0 ≤ c₀ ^ 2 / 2 + g y ^ 2 / 2 + (1 + (γc + γd) / 2) * n ^ 2 by positivity]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le]
  exact (mul_le_mul_of_nonneg_right hbd (hf_pos y).le).trans_eq (by dsimp [Pi.add_apply]; ring)

/-- **Lemma 2.12 (`\label{lem:dealer:mon}`, finiteness below)**: `⊥ < J_d(P)` iff `n^P ∈ L²(f)`
(`July26.tex:745`). -/
theorem dealerPayoffMon_gt_bot_iff_integrable_sq {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g P : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (hP : IsAdmissible 1 γc P) :
    ⊥ < dealerPayoffMon γc γd f g P ↔
      Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume := by
  let φ : ℝ → ℝ := fun y ↦
    let n := optTradeSym 1 γc P y; (P n - g y * n - (γd / 2) * n ^ 2) * f y
  refine ⟨fun hgt ↦ ?_, fun hsq ↦ ?_⟩
  · have hi : Integrable φ volume := by
      by_contra hni; rw [dealerPayoffMon_def, payoffEReal_of_not_integrable_of_posPart hni
        (integrable_posPart_dealerPayoffMon hγc hγd hG hMon hP)] at hgt; exact lt_irrefl ⊥ hgt
    obtain ⟨hf_pos, hf_cont, _⟩ := assMon_parts hMon
    let c := γc + γd; have hc : 0 < c := by linarith
    have hub : Integrable (fun y ↦ 4 / c * (((y - g y) ^ 2 / c) * f y - φ y)) volume :=
      (((mon_upper_integrable hγc hγd hG hMon).const_mul 2).congr
        (ae_of_all _ fun y ↦ by dsimp only; field_simp [hc.ne']; ring)).sub hi |>.const_mul _
    refine hub.mono' (((continuous_optTradeSym (K := 1) le_rfl hP).pow 2).mul
      hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    set n := optTradeSym 1 γc P y; have h0 := scalar_max_zero hP y
    have hdiv : (c / 4) * n ^ 2 + (P n - g y * n - (γd / 2) * n ^ 2) ≤ (y - g y) ^ 2 / c :=
      (le_div_iff₀ hc).mpr <| by
        have h1 : P n - g y * n - (γd / 2) * n ^ 2 ≤ (y - g y) * n - (c / 2) * n ^ 2 := by
          dsimp [c]; linarith
        nlinarith [sq_nonneg ((y - g y) - (c / 2) * n), mul_le_mul_of_nonneg_left h1 hc.le]
    have hsub := mul_le_mul_of_nonneg_right hdiv (hf_pos y).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf_pos y).le)]
    exact (show n ^ 2 * f y = 4 / c * ((c / 4 * n ^ 2) * f y) by field_simp [hc.ne']).trans_le <|
      mul_le_mul_of_nonneg_left (by dsimp only [φ, n] at *; linarith) (by positivity)
  · rw [dealerPayoffMon_def, payoffEReal_of_integrable (integrable_dealerPayoffMon_of_integrable_sq
      hγc hγd hG hMon hP hsq)]; exact EReal.bot_lt_coe _

/-- Explicit `EReal` Lebesgue integral representation of `dealerPayoffMon` when `n^P ∈ L²(f)`. -/
theorem dealerPayoffMon_eq_integral_of_integrable_sq {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g P : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (hP : IsAdmissible 1 γc P)
    (hsq : Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume) :
    dealerPayoffMon γc γd f g P =
      ((∫ y, (P (optTradeSym 1 γc P y) - g y * optTradeSym 1 γc P y -
        (γd / 2) * optTradeSym 1 γc P y ^ 2) * f y : ℝ) : EReal) :=
  (dealerPayoffMon_def _ _ _ _ _).symm ▸ payoffEReal_of_integrable
    (integrable_dealerPayoffMon_of_integrable_sq hγc hγd hG hMon hP hsq)

private lemma symMarginal_bounds_pos {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible 1 γc P)
    {x b : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    limUnder (𝓝[>] 0) (deriv P) ≤ γc * x + deriv P x ∧ γc * x + deriv P x ≤ γc * b + deriv P b :=
  let hsm := strictMonoOn_symMarginal (K := 1) le_rfl hP
  have ht : Tendsto (fun t ↦ γc * t + deriv P t) (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) (deriv P))) := by
    simpa only [Nat.cast_one, one_mul, mul_zero, zero_add, id] using
      ((tendsto_const_nhds (x := γc)).mul continuousWithinAt_id).add
        (tendsto_deriv_right_zero_of_isAdmissible_one hP)
  ⟨le_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsGT hx) fun _ h ↦ by
      simpa only [Nat.cast_one, one_mul] using (hsm h.1.ne' hx.ne' h.2).le),
    by simpa only [Nat.cast_one, one_mul] using hsm.monotoneOn hx.ne' (hx.trans_le hxb).ne' hxb⟩

private lemma symMarginal_bounds_neg {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible 1 γc P)
    {a x : ℝ} (hax : a ≤ x) (hx : x < 0) :
    γc * a + deriv P a ≤ γc * x + deriv P x ∧ γc * x + deriv P x ≤ limUnder (𝓝[<] 0) (deriv P) :=
  let hsm := strictMonoOn_symMarginal (K := 1) le_rfl hP
  have ht : Tendsto (fun t ↦ γc * t + deriv P t) (𝓝[<] 0) (𝓝 (limUnder (𝓝[<] 0) (deriv P))) := by
    simpa only [Nat.cast_one, one_mul, mul_zero, zero_add, id] using
      ((tendsto_const_nhds (x := γc)).mul continuousWithinAt_id).add
        (tendsto_deriv_left_zero_of_isAdmissible_one hP)
  ⟨by simpa only [Nat.cast_one, one_mul] using hsm.monotoneOn (hax.trans_lt hx).ne hx.ne hax,
    ge_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsLT hx) fun _ h ↦ by
      simpa only [Nat.cast_one, one_mul] using (hsm hx.ne h.2.ne h.1).le)⟩

private lemma abs_deriv_sub_le {γc γd l r x : ℝ} (n : ℝ) {P : ℝ → ℝ} (hγc : 0 < γc)
    (hl : l ≤ γc * x + deriv P x) (hr : γc * x + deriv P x ≤ r) (hx : |x| ≤ |n|) :
    |deriv P x - γd * x| ≤ |l| + |r| + (γc + |γd|) * |n| := by
  have h1 : |γc * x + deriv P x| ≤ |l| + |r| :=
    abs_le.mpr ⟨by linarith [neg_le_abs l, abs_nonneg r], by linarith [le_abs_self r, abs_nonneg l]⟩
  have h2 : |(γc + γd) * x| ≤ (γc + |γd|) * |n| := (abs_mul _ _).trans_le (mul_le_mul
    ((abs_add_le γc γd).trans_eq (by rw [abs_of_pos hγc])) hx (abs_nonneg _) (by positivity))
  simpa [show deriv P x - γd * x = (γc * x + deriv P x) - (γc + γd) * x by ring] using
    (abs_sub _ _).trans (add_le_add h1 h2)

private lemma intervalIntegral_deriv_sub_linear {γc γd : ℝ} (hγc : 0 < γc) {P : ℝ → ℝ}
    (hP : IsAdmissible 1 γc P) {n : ℝ} (hn : n ≠ 0) :
    IntervalIntegrable (fun x ↦ deriv P x - γd * x) volume 0 n ∧
      ∫ x in (0 : ℝ)..n, (deriv P x - γd * x) = P n - (γd / 2) * n ^ 2 := by
  have hPs := hP.isPriceSchedule
  have hFc : Continuous (fun x ↦ P x - (γd / 2) * x ^ 2) :=
    hPs.continuous.sub (continuous_const.mul (continuous_pow 2))
  have hFd (x : ℝ) (hx : x ≠ 0) :
      HasDerivAt (fun t ↦ P t - (γd / 2) * t ^ 2) (deriv P x - γd * x) x :=
    (hPs.differentiableAt hx).hasDerivAt.sub
      (by convert (hasDerivAt_pow 2 x).const_mul (γd / 2) using 1; simp; ring)
  have hwm : Measurable (fun x ↦ deriv P x - γd * x) :=
    (measurable_deriv P).sub (measurable_const.mul measurable_id)
  have hi_of {a b C : ℝ} (hab : a ≤ b) (hB : ∀ x ∈ Ioo a b, |deriv P x - γd * x| ≤ C) :
      IntervalIntegrable (fun x ↦ deriv P x - γd * x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <| by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C)).mono'
        hwm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
          (Real.norm_eq_abs _).trans_le (hB x hx))
  rcases lt_or_gt_of_ne hn with h | h
  · have hi := hi_of h.le fun x hx ↦ let b := symMarginal_bounds_neg hP hx.1.le hx.2
      abs_deriv_sub_le n hγc b.1 b.2 (by rw [abs_of_neg hx.2, abs_of_neg h]; linarith [hx.1])
    have hf := integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn (hFd · ·.2.ne) hi
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero, zero_sub] at hf
    exact ⟨hi.symm, by rw [integral_symm, hf]; ring⟩
  · have hi := hi_of h.le fun x hx ↦ let b := symMarginal_bounds_pos hP hx.1 hx.2.le
      abs_deriv_sub_le n hγc b.1 b.2 (by rw [abs_of_pos hx.1, abs_of_pos h]; exact hx.2.le)
    have hf := integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn (hFd · ·.1.ne') hi
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hf; exact ⟨hi, hf⟩

private lemma integrable_fubini_half {γc γd : ℝ} (hγc : 0 < γc) {f g P : ℝ → ℝ} (hG : AssG g)
    (hMon : AssMon f g) (hsq : Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume)
    (s c₀ : ℝ) (hs : |s| = 1) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hlen : ∀ y, a y < b y → b y - a y = |optTradeSym 1 γc P y|)
    (hbnd : ∀ y, a y < b y → ∀ x ∈ Ioo (a y) (b y),
      |deriv P x - γd * x| ≤ |c₀| + |y| + (γc + |γd|) * |optTradeSym 1 γc P y|) :
    Integrable (fun p : ℝ × ℝ ↦ if a p.1 < p.2 ∧ p.2 < b p.1
      then s * ((deriv P p.2 - γd * p.2) - g p.1) * f p.1 else 0) (volume.prod volume) := by
  obtain ⟨hf_pos, hf_cont, hf_int, _, hf2_int, _⟩ := assMon_parts hMon
  obtain ⟨_, hg2_int⟩ := integrable_gf_of_assG_assMon hG hMon
  let F : ℝ × ℝ → ℝ := fun p ↦ if a p.1 < p.2 ∧ p.2 < b p.1
    then s * ((deriv P p.2 - γd * p.2) - g p.1) * f p.1 else 0
  have hF_meas : Measurable F := Measurable.ite ((measurableSet_lt (ha.comp measurable_fst)
    measurable_snd).inter (measurableSet_lt measurable_snd (hb.comp measurable_fst)))
    ((measurable_const.mul ((((measurable_deriv P).sub (measurable_const.mul measurable_id)).comp
      measurable_snd).sub ((assG_iff.mp hG).1.continuous.measurable.comp measurable_fst))).mul
      (hf_cont.measurable.comp measurable_fst)) measurable_const
  let B : ℝ → ℝ := fun y ↦ (c₀ ^ 2 / 2) * f y + (1 / 2) * (y ^ 2 * f y) +
    (1 / 2) * (g y ^ 2 * f y) + (3 / 2 + γc + |γd|) * (optTradeSym 1 γc P y ^ 2 * f y)
  have hB_int : Integrable B volume := (((hf_int.const_mul (c₀ ^ 2 / 2)).add
    (hf2_int.const_mul (1 / 2))).add (hg2_int.const_mul (1 / 2))).add (hsq.const_mul _)
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF_meas.aestronglyMeasurable.eNorm]
  refine (lintegral_mono fun y ↦ ?_).trans_lt hB_int.hasFiniteIntegral
  let C := (|c₀| + |y| + |g y| + (γc + |γd|) * |optTradeSym 1 γc P y|) * f y
  have hC : 0 ≤ C := mul_nonneg (by positivity) (hf_pos y).le
  by_cases hab : a y < b y
  · have hB_nn : 0 ≤ B y := by
      have := hf_pos y; have := sq_nonneg (optTradeSym 1 γc P y); dsimp [B]; positivity
    have hmul : |optTradeSym 1 γc P y| * C ≤ B y := by
      let n := optTradeSym 1 γc P y
      have h1 : |n| * (|c₀| + |y| + |g y| + (γc + |γd|) * |n|) ≤
          c₀ ^ 2 / 2 + y ^ 2 / 2 + g y ^ 2 / 2 + (3 / 2 + γc + |γd|) * n ^ 2 := by
        rw [show |n| * (|c₀| + |y| + |g y| + (γc + |γd|) * |n|) = |n| * |c₀| + |n| * |y| +
          |n| * |g y| + (γc + |γd|) * n ^ 2 by rw [← sq_abs n]; ring]
        nlinarith [sq_nonneg (|n| - |c₀|), sq_nonneg (|n| - |y|), sq_nonneg (|n| - |g y|),
          sq_abs n, sq_abs c₀, sq_abs y, sq_abs (g y)]
      exact (show |n| * C = (|n| * (|c₀| + |y| + |g y| + (γc + |γd|) * |n|)) * f y by
        dsimp [C, n]; ring).trans_le ((mul_le_mul_of_nonneg_right h1 (hf_pos y).le).trans_eq
        (by dsimp [B, n]; ring))
    calc ∫⁻ x, ‖F (y, x)‖ₑ
      _ ≤ ∫⁻ x, (Ioo (a y) (b y)).indicator (fun _ ↦ ENNReal.ofReal C) x :=
        lintegral_mono fun x ↦ by
          by_cases hx : a y < x ∧ x < b y
          · simp only [F, hx.1, hx.2, and_self, ↓reduceIte, indicator_of_mem (mem_Ioo.mpr hx),
              Real.eNorm_eq_ofReal_abs, abs_mul, hs, one_mul, abs_of_nonneg (hf_pos y).le]
            exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
              ((abs_sub _ _).trans (by linarith [hbnd y hab x hx])) (hf_pos y).le
          · simp [F, hx]
      _ = ENNReal.ofReal (|optTradeSym 1 γc P y| * C) := by
        rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
          ← ENNReal.ofReal_mul hC, hlen y hab, mul_comm C]
      _ ≤ ‖B y‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hB_nn]; exact ENNReal.ofReal_le_ofReal hmul
  · simp [F, show ∀ x, ¬(a y < x ∧ x < b y) from fun _ h ↦ hab (h.1.trans h.2)]

/-- **Lemma 2.12 (`\label{lem:dealer:mon}`, Fubini reformulation)**: under `0 < γc`, `0 ≤ γd`,
`AssG g`, `AssMon f g`, `IsAdmissible 1 γc P`, `n^P ∈ L²(f)`, `dealerPayoffMon` splits into the
`monPhiMinus` (`Iio 0`) and `monPhiPlus` (`Ioi 0`) integrals (`July26.tex:758-763`). -/
theorem dealerPayoffMon_eq_fubini {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g P : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) (hP : IsAdmissible 1 γc P)
    (hsq : Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume) :
    IntegrableOn (fun n ↦ monPhiMinus γc γd f g n (deriv P n + γc * n)) (Set.Iio 0) volume ∧
      IntegrableOn (fun n ↦ monPhiPlus γc γd f g n (deriv P n + γc * n)) (Set.Ioi 0) volume ∧
      dealerPayoffMon γc γd f g P =
        (((∫ n in Set.Iio 0, monPhiMinus γc γd f g n (deriv P n + γc * n)) +
          (∫ n in Set.Ioi 0, monPhiPlus γc γd f g n (deriv P n + γc * n)) : ℝ) : EReal) := by
  let nOfY := optTradeSym 1 γc P; let w : ℝ → ℝ := fun x ↦ deriv P x - γd * x
  let yP : ℝ → ℝ := fun n ↦ deriv P n + γc * n
  have hn_meas : Measurable nOfY := (continuous_optTradeSym (K := 1) le_rfl hP).measurable
  obtain ⟨_, _, hf_int, _⟩ := assMon_parts hMon
  obtain ⟨hgf_int, _⟩ := integrable_gf_of_assG_assMon hG hMon
  have hfoc {y : ℝ} (hy : nOfY y ≠ 0) : yP (nOfY y) = y := by
    simpa only [Nat.cast_one, one_mul, yP, add_comm] using optTradeSym_foc (K := 1) le_rfl hP hy
  have hF_pos : Integrable (fun p : ℝ × ℝ ↦ if 0 < p.2 ∧ p.2 < nOfY p.1
      then (w p.2 - g p.1) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_half (γd := γd) hγc hG hMon hsq 1 (limUnder (𝓝[>] 0) (deriv P))
      abs_one measurable_const hn_meas (fun y hy ↦ by rw [sub_zero, abs_of_pos hy])
      fun y hy x hx ↦ ?_).congr (ae_of_all _ fun ⟨_, _⟩ ↦ by dsimp only [w]; simp only [one_mul])
    obtain ⟨h1, h2⟩ := symMarginal_bounds_pos hP hx.1 hx.2.le
    rw [show γc * nOfY y + deriv P (nOfY y) = y by linear_combination hfoc hy.ne'] at h2
    exact abs_deriv_sub_le (nOfY y) hγc h1 h2
      (by rw [abs_of_pos hx.1, abs_of_pos hy]; exact hx.2.le)
  have hF_neg : Integrable (fun p : ℝ × ℝ ↦ if nOfY p.1 < p.2 ∧ p.2 < 0
      then (g p.1 - w p.2) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_half (γd := γd) hγc hG hMon hsq (-1) (limUnder (𝓝[<] 0) (deriv P))
      (by simp) hn_meas measurable_const (fun y hy ↦ by rw [zero_sub, abs_of_neg hy])
      fun y hy x hx ↦ ?_).congr (ae_of_all _ fun ⟨_, _⟩ ↦ by dsimp only [w]; split_ifs <;> ring)
    obtain ⟨h1, h2⟩ := symMarginal_bounds_neg hP hx.1.le hx.2
    rw [show γc * nOfY y + deriv P (nOfY y) = y by linear_combination hfoc hy.ne] at h1
    exact (abs_deriv_sub_le (nOfY y) hγc h1 h2
      (by rw [abs_of_neg hx.2, abs_of_neg hy]; linarith [hx.1])).trans_eq (by ring)
  have hsm := strictMonoOn_symMarginal (K := 1) le_rfl hP
  have hcan (n : ℝ) (hn : n ≠ 0) : nOfY (yP n) = n := by
    simpa only [Nat.cast_one, one_mul, yP, add_comm] using
      optTradeSym_symMarginal_cancel (K := 1) le_rfl hP hn
  have h_eq_pos (y x : ℝ) (hx : 0 < x) : x < nOfY y ↔ x ∈ Set.Ioi 0 ∧ yP x < y :=
    ⟨fun h ↦ ⟨hx, by
        have := hsm hx.ne' (hx.trans h).ne' h; have := hfoc (hx.trans h).ne'
        simp only [Nat.cast_one, one_mul, yP] at *; linarith⟩,
      fun ⟨_, h⟩ ↦ lt_of_le_of_ne ((hcan x hx.ne').symm ▸ monotone_optTradeSym (K := 1) le_rfl
        hP h.le) fun he ↦ h.ne (by rw [he, hfoc (he ▸ hx).ne'])⟩
  have h_eq_neg (y x : ℝ) (hx : x < 0) : nOfY y < x ↔ x ∈ Set.Iio 0 ∧ y < yP x :=
    ⟨fun h ↦ ⟨hx, by
        have := hsm (h.trans hx).ne hx.ne h; have := hfoc (h.trans hx).ne
        simp only [Nat.cast_one, one_mul, yP] at *; linarith⟩,
      fun ⟨_, h⟩ ↦ lt_of_le_of_ne ((hcan x hx.ne).symm ▸ monotone_optTradeSym (K := 1) le_rfl
        hP h.le) fun he ↦ h.ne (by rw [← he, hfoc (he ▸ hx).ne])⟩
  have hrhs_pos (x : ℝ) : ((w x * ∫ y in Ioi (yP x), f y) - ∫ y in Ioi (yP x), g y * f y) =
      monPhiPlus γc γd f g x (yP x) := by
    rw [monPhiPlus_apply, ← effSurvival_def, show w x = yP x - (γd + γc) * x by dsimp [w, yP]; ring]
  have hrhs_neg (x : ℝ) : (-(w x * ∫ y in Iic (yP x), f y) + ∫ y in Iic (yP x), g y * f y) =
      monPhiMinus γc γd f g x (yP x) := by
    rw [monPhiMinus_apply, ← effCDF_def]; dsimp [w, yP]; ring
  have hint_pos : IntegrableOn (fun n ↦ monPhiPlus γc γd f g n (yP n)) (Ioi 0) volume :=
    hF_pos.integral_prod_right.integrableOn.congr_fun (fun x hx ↦ by
      have hset : (fun y ↦ if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
          (Ioi (yP x)).indicator (fun y ↦ w x * f y - g y * f y) := funext fun y ↦ by
        by_cases hy : yP x < y <;> simp [hy, mem_Ioi.mp hx, h_eq_pos y x hx]; ring
      dsimp only; rw [hset, MeasureTheory.integral_indicator measurableSet_Ioi, integral_sub
        (hf_int.integrableOn.const_mul (w x)) hgf_int.integrableOn,
        MeasureTheory.integral_const_mul, hrhs_pos]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun n ↦ monPhiMinus γc γd f g n (yP n)) (Iio 0) volume :=
    hF_neg.integral_prod_right.integrableOn.congr_fun (fun x hx ↦ by
      have hset : (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
          (Iio (yP x)).indicator (fun y ↦ g y * f y - w x * f y) := funext fun y ↦ by
        by_cases hy : y < yP x <;> simp [hy, mem_Iio.mp hx, h_eq_neg y x hx]; ring
      dsimp only; rw [hset, MeasureTheory.integral_indicator measurableSet_Iio,
        setIntegral_congr_set Iio_ae_eq_Iic, integral_sub hgf_int.integrableOn
        (hf_int.integrableOn.const_mul (w x)), MeasureTheory.integral_const_mul,
        sub_eq_neg_add, hrhs_neg]) measurableSet_Iio
  refine ⟨hint_neg, hint_pos, ?_⟩
  rw [dealerPayoffMon_eq_integral_of_integrable_sq hγc hγd hG hMon hP hsq]; congr 1
  let φ : ℝ → ℝ := fun y ↦ (P (nOfY y) - g y * nOfY y - (γd / 2) * nOfY y ^ 2) * f y
  have hφ_int := integrable_dealerPayoffMon_of_integrable_sq hγc hγd hG hMon hP hsq
  have hm1 : MeasurableSet {y : ℝ | nOfY y < 0} := measurableSet_lt hn_meas measurable_const
  have hm2 : MeasurableSet {y : ℝ | 0 < nOfY y} := measurableSet_lt measurable_const hn_meas
  have hm0 : MeasurableSet {y : ℝ | nOfY y ≠ 0} :=
    (measurableSet_eq_fun hn_meas (measurable_const (a := (0 : ℝ)))).compl
  have hz : ∫ y in {y : ℝ | nOfY y ≠ 0}ᶜ, φ y = 0 := setIntegral_eq_zero_of_forall_eq_zero
    fun y hy ↦ by simp [φ, show nOfY y = 0 by simpa using hy, hP.isPriceSchedule.map_zero]
  have hsplit : ∫ y, φ y =
      (∫ y in {y : ℝ | nOfY y < 0}, φ y) + ∫ y in {y : ℝ | 0 < nOfY y}, φ y := by
    rw [← integral_add_compl hm0 hφ_int, hz, add_zero, show
      {y : ℝ | nOfY y ≠ 0} = {y : ℝ | nOfY y < 0} ∪ {y : ℝ | 0 < nOfY y} from Set.ext fun _ ↦
        ne_iff_lt_or_gt, setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦
          (show nOfY _ < 0 from h1).not_gt h2) hm2 hφ_int.integrableOn hφ_int.integrableOn]
  have hfub_pos := setIntegral_fubini_pos_eq hF_pos hn_meas measurableSet_Ioi (fun _ h ↦ h)
    h_eq_pos (fun y hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
      (intervalIntegral_deriv_sub_linear hγc hP hy.ne').1) hf_int hgf_int
  have hfub_neg := setIntegral_fubini_neg_eq hF_neg hn_meas measurableSet_Iio (fun _ h ↦ h)
    h_eq_neg (fun y hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
      (intervalIntegral_deriv_sub_linear hγc hP hy.ne).1.symm) hf_int hgf_int
  rw [hsplit, (setIntegral_congr_fun hm1 fun y hy ↦ by
      rw [integral_symm, (intervalIntegral_deriv_sub_linear hγc hP hy.ne).2]; dsimp only [φ]; ring
    ).trans (hfub_neg.trans (setIntegral_congr_fun measurableSet_Iio fun n _ ↦ hrhs_neg n)),
    (setIntegral_congr_fun hm2 fun y hy ↦ by
      rw [(intervalIntegral_deriv_sub_linear hγc hP hy.ne').2]; dsimp only [φ]; ring
    ).trans (hfub_pos.trans (setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ hrhs_pos n))]

private lemma unique_max_of_deriv_sign {φ d : ℝ → ℝ} {yOpt : ℝ}
    (hd : ∀ t : ℝ, HasDerivAt φ (d t) t) (hpos : ∀ t < yOpt, 0 < d t)
    (hneg : ∀ t > yOpt, d t < 0) (y : ℝ) : φ y ≤ φ yOpt ∧ (y ≠ yOpt → φ y < φ yOpt) := by
  have hc := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hsm := strictMonoOn_of_deriv_pos (convex_Iic yOpt) hc.continuousOn fun x hx ↦ by
    rw [(hd x).deriv]; exact hpos x (by rwa [interior_Iic] at hx)
  have hsa := strictAntiOn_of_deriv_neg (convex_Ici yOpt) hc.continuousOn fun x hx ↦ by
    rw [(hd x).deriv]; exact hneg x (by rwa [interior_Ici] at hx)
  exact (lt_trichotomy y yOpt).elim (fun h ↦ ⟨(hsm h.le le_rfl h).le, fun _ ↦ hsm h.le le_rfl h⟩)
    fun h ↦ h.elim (· ▸ ⟨le_rfl, (absurd rfl ·)⟩)
      fun h ↦ ⟨(hsa le_rfl h.le h).le, fun _ ↦ hsa le_rfl h.le h⟩

/-- **Lemma 2.12 (`\label{lem:dealer:mon}`, left)**: for `n < 0`, `monPhiMinus γc γd f g n` attains
its unique global maximum at `monLeftInv f g ((γd + γc) * n)` (`July26.tex:787-795`). -/
theorem monPhiMinus_le_opt {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) {n : ℝ} (hn : n < 0) (y : ℝ) :
    let yOpt := monLeftInv f g ((γd + γc) * n)
    monPhiMinus γc γd f g n y ≤ monPhiMinus γc γd f g n yOpt ∧
      (y ≠ yOpt → monPhiMinus γc γd f g n y < monPhiMinus γc γd f g n yOpt) := by
  dsimp only; set yOpt := monLeftInv f g ((γd + γc) * n); let c := γd + γc
  have hu : c * n < 0 := mul_neg_of_pos_of_neg (by linarith) hn
  have hL := monLeftInv_props hG hMon; have hAp := assMon_parts hMon
  have hyOpt_lt := hL.2.1 _ hu; have hyOpt_eq : monLeftFun f g yOpt = c * n := (hL.1 _ hu.le).2
  have hsm : StrictMonoOn (monLeftFun f g) (Iic _) :=
    (funext (monLeftFun_apply f g)).symm ▸ assMon_strictMonoOn_left hMon
  have heff := eff_hasDerivAt hG hMon
  refine unique_max_of_deriv_sign (d := fun t ↦ f t * (c * n - monLeftFun f g t)) (fun t ↦ ?_)
    (fun t ht ↦ mul_pos (hAp.1 t)
      (sub_pos.mpr <| hyOpt_eq ▸ hsm (ht.trans hyOpt_lt).le hyOpt_lt.le ht))
    (fun t ht ↦ mul_neg_of_pos_of_neg (hAp.1 t) (sub_neg.mpr <| (le_or_gt t _).elim
      (hyOpt_eq ▸ hsm hyOpt_lt.le · ht) (hu.trans_le <| hAp.2.2.2.2.2.2.1 t ·.le))) y
  exact ((((hasDerivAt_const t (c * n)).sub (hasDerivAt_id t)).mul (heff.1 t)).add
    (heff.2.2.1 t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [c, monPhiMinus_apply]) |>.congr_deriv (by
      dsimp only [c, Pi.sub_apply, id_eq]; rw [monLeftFun_apply]; field_simp [(hAp.1 t).ne']; ring)

/-- **Lemma 2.12 (`\label{lem:dealer:mon}`, right)**: for `n > 0`, `monPhiPlus γc γd f g n` attains
its unique global maximum at `monRightInv f g ((γd + γc) * n)` (`July26.tex:796-804`). -/
theorem monPhiPlus_le_opt {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) {n : ℝ} (hn : 0 < n) (y : ℝ) :
    let yOpt := monRightInv f g ((γd + γc) * n)
    monPhiPlus γc γd f g n y ≤ monPhiPlus γc γd f g n yOpt ∧
      (y ≠ yOpt → monPhiPlus γc γd f g n y < monPhiPlus γc γd f g n yOpt) := by
  dsimp only; set yOpt := monRightInv f g ((γd + γc) * n); let c := γd + γc
  have hu : 0 < c * n := mul_pos (by linarith) hn
  have hR := monRightInv_props hG hMon; have hAp := assMon_parts hMon
  have hyOpt_gt := hR.2.1 _ hu; have hyOpt_eq : monRightFun f g yOpt = c * n := (hR.1 _ hu.le).2
  have hsm : StrictMonoOn (monRightFun f g) (Ici _) :=
    (funext (monRightFun_apply f g)).symm ▸ assMon_strictMonoOn_right hMon
  have heff := eff_hasDerivAt hG hMon
  refine unique_max_of_deriv_sign (d := fun t ↦ f t * (c * n - monRightFun f g t)) (fun t ↦ ?_)
    (fun t ht ↦ mul_pos (hAp.1 t) (sub_pos.mpr <| (le_or_gt _ t).elim
      (fun hge ↦ hyOpt_eq ▸ hsm hge hyOpt_gt.le ht)
      (fun hlt ↦ (hAp.2.2.2.2.2.2.2.2 t hlt.le).trans_lt hu)))
    (fun t ht ↦ mul_neg_of_pos_of_neg (hAp.1 t)
      (sub_neg.mpr <| hyOpt_eq ▸ hsm hyOpt_gt.le (hyOpt_gt.trans ht).le ht)) y
  exact ((((hasDerivAt_id t).sub (hasDerivAt_const t (c * n))).mul (heff.2.1 t)).sub
    (heff.2.2.2 t)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [c, monPhiPlus_apply]) |>.congr_deriv (by
      dsimp only [c, Pi.sub_apply, id_eq]; rw [monRightFun_apply]; field_simp [(hAp.1 t).ne']; ring)

private lemma eq_of_deriv_eq_on_compl_zero {P Q : ℝ → ℝ} (hP : IsPriceSchedule P)
    (hQ : IsPriceSchedule Q) (hderiv : ∀ n ≠ 0, deriv P n = deriv Q n) : ∀ n, P n = Q n := by
  let D : ℝ → ℝ := fun n ↦ P n - Q n; have hDc := hP.continuous.sub hQ.continuous
  have hDd : ∀ x ≠ 0, HasDerivAt D 0 x := fun x hx ↦ by
    have h1 := (hP.differentiableAt hx).hasDerivAt.sub (hQ.differentiableAt hx).hasDerivAt
    rwa [hderiv x hx, sub_self] at h1
  have hslope {a b : ℝ} (hab : a < b) (h0 : 0 ∉ Ioo a b) : D a = D b := by
    obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope D hab hDc.continuousOn
      fun x hx ↦ (hDd x (h0 <| · ▸ hx)).differentiableAt.differentiableWithinAt
    rw [(hDd ξ (h0 <| · ▸ hξ)).deriv, eq_comm, div_eq_zero_iff] at hsl
    linarith [hsl.resolve_right (sub_ne_zero.mpr hab.ne')]
  intro n; rcases lt_trichotomy n 0 with h | rfl | h
  · have := hslope h fun h0 ↦ h0.2.false; dsimp [D] at *; linarith [hP.map_zero, hQ.map_zero]
  · rw [hP.map_zero, hQ.map_zero]
  · have := hslope h fun h0 ↦ h0.1.false; dsimp [D] at *; linarith [hP.map_zero, hQ.map_zero]

/-- **Lemma 2.12 (`\label{lem:dealer:mon}`, `July26.tex:321-331, 744-812`)**: `monSchedule`
is admissible for `K = 1` and the unique global maximizer of `dealerPayoffMon γc γd f g`. -/
theorem lem_dealer_mon {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) :
    IsAdmissible 1 γc (monSchedule γc γd f g) ∧
      (∀ P : ℝ → ℝ, IsAdmissible 1 γc P →
        dealerPayoffMon γc γd f g P ≤ dealerPayoffMon γc γd f g (monSchedule γc γd f g)) ∧
      (∀ P : ℝ → ℝ, IsAdmissible 1 γc P →
        dealerPayoffMon γc γd f g (monSchedule γc γd f g) ≤ dealerPayoffMon γc γd f g P →
        ∀ n : ℝ, P n = monSchedule γc γd f g n) := by
  let S := monSchedule γc γd f g
  let φM (Q : ℝ → ℝ) (n : ℝ) := monPhiMinus γc γd f g n (deriv Q n + γc * n)
  let φP (Q : ℝ → ℝ) (n : ℝ) := monPhiPlus γc γd f g n (deriv Q n + γc * n)
  have hPstar := isAdmissible_monSchedule hγc hγd hG hMon
  have hsq_star := integrable_sq_optTradeSym_monSchedule hγc hγd hG hMon
  obtain ⟨hiN_star, hiP_star, heq_star⟩ := dealerPayoffMon_eq_fubini hγc hγd hG hMon hPstar hsq_star
  have hstar_neg : ∀ n < 0, deriv S n + γc * n = monLeftInv f g ((γd + γc) * n) := fun n hn ↦ by
    rw [deriv_monSchedule hγc hγd hG hMon hn.ne, monMarginal_of_neg hn]; ring
  have hstar_pos : ∀ n > 0, deriv S n + γc * n = monRightInv f g ((γd + γc) * n) := fun n hn ↦ by
    rw [deriv_monSchedule hγc hγd hG hMon hn.ne', monMarginal_of_pos hn]; ring
  have hle_ints {P : ℝ → ℝ} (hiN : IntegrableOn (φM P) (Iio 0))
      (hiP : IntegrableOn (φP P) (Ioi 0)) : (∫ n in Iio 0, φM P n) ≤ (∫ n in Iio 0, φM S n) ∧
        (∫ n in Ioi 0, φP P n) ≤ (∫ n in Ioi 0, φP S n) :=
    ⟨setIntegral_mono_on hiN hiN_star measurableSet_Iio fun n hn ↦ by
        dsimp only [φM]; rw [hstar_neg n hn]; exact (monPhiMinus_le_opt hγc hγd hG hMon hn _).1,
      setIntegral_mono_on hiP hiP_star measurableSet_Ioi fun n hn ↦ by
        dsimp only [φP]; rw [hstar_pos n hn]; exact (monPhiPlus_le_opt hγc hγd hG hMon hn _).1⟩
  have hmax : ∀ P : ℝ → ℝ, IsAdmissible 1 γc P →
      dealerPayoffMon γc γd f g P ≤ dealerPayoffMon γc γd f g S := fun P hP ↦ by
    by_cases hsq : Integrable (fun y ↦ optTradeSym 1 γc P y ^ 2 * f y) volume
    · obtain ⟨hiN, hiP, heq_P⟩ := dealerPayoffMon_eq_fubini hγc hγd hG hMon hP hsq
      obtain ⟨h1, h2⟩ := hle_ints hiN hiP; rw [heq_P, heq_star, EReal.coe_le_coe_iff]; linarith
    · exact (not_lt.mp fun h ↦ hsq
        ((dealerPayoffMon_gt_bot_iff_integrable_sq hγc hγd hG hMon hP).mp h)).trans bot_le
  refine ⟨hPstar, hmax, fun P hP hge ↦ ?_⟩
  have hsq := (dealerPayoffMon_gt_bot_iff_integrable_sq hγc hγd hG hMon hP).mp
    (((dealerPayoffMon_gt_bot_iff_integrable_sq hγc hγd hG hMon hPstar).mpr hsq_star).trans_le hge)
  obtain ⟨hiN, hiP, heq_P⟩ := dealerPayoffMon_eq_fubini hγc hγd hG hMon hP hsq
  obtain ⟨hle_neg, hle_pos⟩ := hle_ints hiN hiP; have heq_vals := le_antisymm (hmax P hP) hge
  rw [heq_P, heq_star, EReal.coe_eq_coe_iff] at heq_vals; have heff := eff_hasDerivAt hG hMon
  have hcd {ψ d : ℝ → ℝ} (hd : ∀ t, HasDerivAt ψ (d t) t) : Continuous ψ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hyc {T : Set ℝ} (hT : ∀ x ∈ T, x ≠ 0) {Q : ℝ → ℝ} (hQ : IsPriceSchedule Q) :=
    (hQ.continuousOn_deriv.mono hT).add ((continuousOn_const (c := γc)).mul continuousOn_id)
  have hcm {Q : ℝ → ℝ} (hQ : IsPriceSchedule Q) : ContinuousOn (φM Q) (Iio 0) :=
    let yQ := hyc (fun _ h ↦ (mem_Iio.mp h).ne) hQ
    (((continuousOn_id.const_mul (γd + γc)).sub yQ).mul ((hcd heff.1).comp_continuousOn
      yQ)).add ((hcd heff.2.2.1).comp_continuousOn yQ) |>.congr fun _ _ ↦ by simp [φM]
  have hcp {Q : ℝ → ℝ} (hQ : IsPriceSchedule Q) : ContinuousOn (φP Q) (Ioi 0) :=
    let yQ := hyc (fun _ h ↦ (mem_Ioi.mp h).ne') hQ
    ((yQ.sub (continuousOn_id.const_mul (γd + γc))).mul ((hcd heff.2.1).comp_continuousOn
      yQ)).sub ((hcd heff.2.2.2).comp_continuousOn yQ) |>.congr fun _ _ ↦ by simp [φP]
  have hzN := eq_zero_on_open_of_nonneg_integral_zero isOpen_Iio
    ((hcm hPstar.isPriceSchedule).sub (hcm hP.isPriceSchedule)) (fun n hn ↦ by
      dsimp only [Pi.sub_apply, φM]; rw [hstar_neg n hn]
      exact sub_nonneg.mpr (monPhiMinus_le_opt hγc hγd hG hMon hn _).1) (hiN_star.sub hiN)
    (by simp only [Pi.sub_apply]; rw [integral_sub hiN_star hiN]; linarith)
  have hzP := eq_zero_on_open_of_nonneg_integral_zero isOpen_Ioi
    ((hcp hPstar.isPriceSchedule).sub (hcp hP.isPriceSchedule)) (fun n hn ↦ by
      dsimp only [Pi.sub_apply, φP]; rw [hstar_pos n hn]
      exact sub_nonneg.mpr (monPhiPlus_le_opt hγc hγd hG hMon hn _).1) (hiP_star.sub hiP)
    (by simp only [Pi.sub_apply]; rw [integral_sub hiP_star hiP]; linarith)
  refine eq_of_deriv_eq_on_compl_zero hP.isPriceSchedule hPstar.isPriceSchedule fun n hn ↦ ?_
  rcases lt_or_gt_of_ne hn with hlt | hgt <;> by_contra hne
  · have := (monPhiMinus_le_opt hγc hγd hG hMon hlt (deriv P n + γc * n)).2
      fun heq ↦ hne (by rw [← hstar_neg n hlt] at heq; linarith)
    have hz := hzN n hlt; dsimp [φM] at hz; rw [hstar_neg n hlt] at hz; linarith
  · have := (monPhiPlus_le_opt hγc hγd hG hMon hgt (deriv P n + γc * n)).2
      fun heq ↦ hne (by rw [← hstar_pos n hgt] at heq; linarith)
    have hz := hzP n hgt; dsimp [φP] at hz; rw [hstar_pos n hgt] at hz; linarith

/-- **Lemma 2.12 (`\label{lem:dealer:mon}`) under `AssType ∧ AssGOli`**. -/
theorem lem_dealer_mon_of_assType {Ω : Type*} [MeasurableSpace Ω] {fM fS : ℝ → ℝ}
    {ε S M : Ω → ℝ} {μ : Measure Ω} {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    (hAss : AssType fM fS ε S M μ) (hGOli : AssGOli (condMean fM fS γc)) :
    let f := effDensity fM fS γc; let g := condMean fM fS γc
    IsAdmissible 1 γc (monSchedule γc γd f g) ∧
      (∀ P : ℝ → ℝ, IsAdmissible 1 γc P →
        dealerPayoffMon γc γd f g P ≤ dealerPayoffMon γc γd f g (monSchedule γc γd f g)) ∧
      (∀ P : ℝ → ℝ, IsAdmissible 1 γc P →
        dealerPayoffMon γc γd f g (monSchedule γc γd f g) ≤ dealerPayoffMon γc γd f g P →
        ∀ n : ℝ, P n = monSchedule γc γd f g n) :=
  lem_dealer_mon hγc hγd (assG_of_assType hAss hγc) (assMon_of_assType_assGOli hAss hγc hGOli)

private lemma deriv_monLeftFun_eq {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g)
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (monLeftFun f g) ∧ ∀ y : ℝ,
      deriv (monLeftFun f g) y = 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y := by
  have he := (eff_hasDerivAt hG hMon).1; have hg := (assG_iff.mp hG).1
  have hr : ContDiff ℝ 1 (fun u ↦ effCDF f u / f u) := (contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (he x).differentiableAt, (funext fun x ↦ (he x).deriv).symm ▸ hf.continuous⟩).div hf
    fun u ↦ ((assMon_parts hMon).1 u).ne'
  refine ⟨(funext (monLeftFun_apply f g)) ▸ (hr.add contDiff_id).sub hg, fun y ↦ ?_⟩
  rw [((((hr.differentiable one_ne_zero y).hasDerivAt.fun_add (hasDerivAt_id' y)).fun_sub
    (hg.differentiable one_ne_zero y).hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall (monLeftFun_apply f g))).deriv]; ring

private lemma deriv_monRightFun_eq {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g)
    (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (monRightFun f g) ∧ ∀ y : ℝ,
      deriv (monRightFun f g) y = 1 + deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y := by
  have he := (eff_hasDerivAt hG hMon).2.1; have hg := (assG_iff.mp hG).1
  have hr : ContDiff ℝ 1 (fun u ↦ -(effSurvival f u / f u)) := ((contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (he x).differentiableAt, (funext fun x ↦ (he x).deriv).symm ▸ hf.continuous.neg⟩).div
    hf fun u ↦ ((assMon_parts hMon).1 u).ne').neg
  refine ⟨(funext (monRightFun_apply f g)) ▸ (hr.add contDiff_id).sub hg, fun y ↦ ?_⟩
  rw [((((hr.differentiable one_ne_zero y).hasDerivAt.fun_add (hasDerivAt_id' y)).fun_sub
    (hg.differentiable one_ne_zero y).hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall (monRightFun_apply f g))).deriv]; ring

private lemma hasDerivAt_monMarginal_neg {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) {n : ℝ} (hn : n < 0) :
    HasDerivAt (monMarginal γc γd f g)
      ((γd + γc) / deriv (monLeftFun f g) (monLeftInv f g ((γd + γc) * n)) - γc) n :=
  ((((monLeftInv_props hG hMon).2.2.2.2.2.2.1 _ (mul_neg_of_pos_of_neg (by linarith) hn)).comp n
      (by simpa using (hasDerivAt_id n).const_mul (γd + γc))).sub
    (by simpa using (hasDerivAt_id n).const_mul γc)).congr_of_eventuallyEq
    (eventually_of_mem (Iio_mem_nhds hn) fun _ ht ↦ monMarginal_of_neg ht)
    |>.congr_deriv (by rw [div_eq_mul_inv]; ring)

private lemma hasDerivAt_monMarginal_pos {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (monMarginal γc γd f g)
      ((γd + γc) / deriv (monRightFun f g) (monRightInv f g ((γd + γc) * n)) - γc) n :=
  ((((monRightInv_props hG hMon).2.2.2.2.2.2.1 _ (mul_pos (by linarith) hn)).comp n
      (by simpa using (hasDerivAt_id n).const_mul (γd + γc))).sub
    (by simpa using (hasDerivAt_id n).const_mul γc)).congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hn) fun _ ht ↦ monMarginal_of_pos ht)
    |>.congr_deriv (by rw [div_eq_mul_inv]; ring)

private lemma tendsto_cmul_nhdsWithin {c : ℝ} {s : Set ℝ} (hs : ∀ x ∈ s, c * x ∈ s) :
    Tendsto (fun n : ℝ ↦ c * n) (𝓝[s] 0) (𝓝[s] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((tendsto_const_nhds (x := c)).mul
    (continuous_id.continuousAt (x := (0 : ℝ)))).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall hs⟩

/-- **Remark 2.13 (`\label{rem:normal2}`, `July26.tex:364`)**: left/right limiting marginal prices
at `0` are `y_-` and `y_+`, so the bid-ask spread `y_+ - y_-` is independent of `γd`. -/
theorem monMarginal_spread_eq {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) :
    Tendsto (monMarginal γc γd f g) (𝓝[<] 0)
        (𝓝 (sInf {y : ℝ | effCDF f y / f y + y - g y = 0})) ∧
      Tendsto (monMarginal γc γd f g) (𝓝[>] 0)
        (𝓝 (sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0})) := by
  have hc : 0 < γd + γc := by linarith
  have hlin0 : Tendsto (fun n : ℝ ↦ γc * n) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds (x := γc)).mul (continuous_id.continuousAt (x := (0 : ℝ)))
  constructor
  · have ht := ((monLeftInv_props hG hMon).2.2.2.2.2.2.2.2.1.comp (tendsto_cmul_nhdsWithin
      fun _ hn ↦ mul_neg_of_pos_of_neg hc hn)).sub (hlin0.mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at ht
    exact ht.congr' (eventually_nhdsWithin_of_forall fun _ hn ↦ (monMarginal_of_neg hn).symm)
  · have ht := ((monRightInv_props hG hMon).2.2.2.2.2.2.2.2.1.comp (tendsto_cmul_nhdsWithin
      fun _ hn ↦ mul_pos hc hn)).sub (hlin0.mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at ht
    exact ht.congr' (eventually_nhdsWithin_of_forall fun _ hn ↦ (monMarginal_of_pos hn).symm)

private lemma monSchedule_convex_of_deriv_halfLines {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) :
    ((∀ n < 0, 0 ≤ deriv (monMarginal γc γd f g) n) →
      (∀ n > 0, 0 ≤ deriv (monMarginal γc γd f g) n) →
      ConvexOn ℝ Set.univ (monSchedule γc γd f g)) ∧
    ((∀ n < 0, 0 < deriv (monMarginal γc γd f g) n) →
      (∀ n > 0, 0 < deriv (monMarginal γc γd f g) n) →
      StrictConvexOn ℝ Set.univ (monSchedule γc γd f g)) := by
  let S := monSchedule γc γd f g; let M := monMarginal γc γd f g
  have hcont := (isPriceSchedule_monSchedule hγc hγd hG hMon).continuous
  have hd {x : ℝ} (hx : x ≠ 0) := (hasDerivAt_monSchedule hγc hγd hG hMon hx).differentiableAt
  obtain ⟨hLs, hRs⟩ := monMarginal_spread_eq hγc hγd hG hMon
  have hslope {a b : ℝ} (hab : a < b) (h0 : 0 ∉ Ioo a b) :
      ∃ c ∈ Ioo a b, M c = (S b - S a) / (b - a) := by
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope S hab hcont.continuousOn
      fun _ hx ↦ (hd fun h ↦ h0 (h ▸ hx)).differentiableWithinAt
    exact ⟨c, hc, (deriv_monSchedule hγc hγd hG hMon fun h ↦ h0 (h ▸ hc)).symm.trans hsl⟩
  have hglue {R : ℝ → ℝ → Prop} (hTr : ∀ {a b c}, R a b → R b c → R a c)
      (hLe : ∀ {a b}, R a b → a ≤ b) (hlt : ∀ {a b}, a < b → R a b)
      (hL : ∀ {a b}, a ∈ Iio 0 → b ∈ Iio 0 → a < b → R (M a) (M b))
      (hR : ∀ {a b}, a ∈ Ioi 0 → b ∈ Ioi 0 → a < b → R (M a) (M b))
      {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
      R ((S y - S x) / (y - x)) ((S z - S y) / (z - y)) := by
    have hcross {t s : ℝ} (ht : t < 0) (hs : 0 < s) :
        (S 0 - S t) / (0 - t) < (S s - S 0) / (s - 0) := by
      obtain ⟨c₁, hc₁, e₁⟩ := hslope ht fun h ↦ h.2.false
      obtain ⟨c₂, hc₂, e₂⟩ := hslope hs fun h ↦ h.1.false; rw [← e₁, ← e₂]
      exact ((ge_of_tendsto hLs (eventually_of_mem (Ioo_mem_nhdsLT hc₁.2) fun _ hx ↦
          hLe (hL hc₁.2 hx.2 hx.1))).trans_lt (assMon_yMinus_lt_yPlus hMon)).trans_le
        (le_of_tendsto hRs (eventually_of_mem (Ioo_mem_nhdsGT hc₂.1) fun _ hx ↦
          hLe (hR hx.1 hc₂.1 hx.2)))
    have hNeg {u v w : ℝ} (huv : u < v) (hvw : v < w) (hw : w ≤ 0) :
        R ((S v - S u) / (v - u)) ((S w - S v) / (w - v)) := by
      obtain ⟨c₁, hc₁, e₁⟩ := hslope huv fun h ↦ (h.2.trans_le (hvw.le.trans hw)).false
      obtain ⟨c₂, hc₂, e₂⟩ := hslope hvw fun h ↦ (h.2.trans_le hw).false
      exact e₁ ▸ e₂ ▸ hL (hc₁.2.trans_le (hvw.le.trans hw)) (hc₂.2.trans_le hw)
        (hc₁.2.trans hc₂.1)
    have hPos {u v w : ℝ} (hu : 0 ≤ u) (huv : u < v) (hvw : v < w) :
        R ((S v - S u) / (v - u)) ((S w - S v) / (w - v)) := by
      obtain ⟨c₁, hc₁, e₁⟩ := hslope huv fun h ↦ (hu.trans_lt h.1).false
      obtain ⟨c₂, hc₂, e₂⟩ := hslope hvw fun h ↦ (hu.trans_lt (huv.trans h.1)).false
      exact e₁ ▸ e₂ ▸ hR (hu.trans_lt hc₁.1) (hu.trans_lt (huv.trans hc₂.1)) (hc₁.2.trans hc₂.1)
    refine (le_or_gt z 0).elim (hNeg hxy hyz) fun hz0 ↦ (le_or_gt 0 x).elim
      (fun hx0 ↦ hPos hx0 hxy hyz) fun hx0 ↦ ?_
    have hmid {a b : ℝ} (ha : a < 0) (hb : 0 < b) : (S 0 - S a) / (0 - a) < (S b - S a) / (b - a) ∧
        (S b - S a) / (b - a) < (S b - S 0) / (b - 0) := by
      have h := hcross ha hb; rw [sub_zero, div_lt_div_iff₀ (by linarith) hb] at h
      exact ⟨(div_lt_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith),
        by rw [sub_zero, div_lt_div_iff₀ (by linarith) hb]; nlinarith⟩
    exact (lt_trichotomy y 0).elim (fun hy ↦ hTr (hNeg hxy hy le_rfl) (hlt (hmid hy hz0).1))
      fun h ↦ h.elim (fun hy ↦ hy ▸ hlt (hcross hx0 hz0))
        fun hy ↦ hTr (hlt (hmid hx0 hy).2) (hPos le_rfl hy hyz)
  have hdM {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ M x := (lt_or_gt_of_ne hx).elim
    (fun h ↦ (hasDerivAt_monMarginal_neg hγc hγd hG hMon h).differentiableAt)
    (fun h ↦ (hasDerivAt_monMarginal_pos hγc hγd hG hMon h).differentiableAt)
  have hm_of {s : Set ℝ} (hc : Convex ℝ s) (hs0 : ∀ x ∈ s, x ≠ 0)
      (h : ∀ x ∈ s, 0 ≤ deriv M x) : MonotoneOn M s := monotoneOn_of_deriv_nonneg hc
    (fun x hx ↦ (hdM (hs0 x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdM (hs0 x (interior_subset hx))).differentiableWithinAt)
    fun x hx ↦ h x (interior_subset hx)
  have hsm_of {s : Set ℝ} (hc : Convex ℝ s) (hs0 : ∀ x ∈ s, x ≠ 0)
      (h : ∀ x ∈ s, 0 < deriv M x) : StrictMonoOn M s := strictMonoOn_of_deriv_pos hc
    (fun x hx ↦ (hdM (hs0 x hx)).continuousAt.continuousWithinAt)
    fun x hx ↦ h x (interior_subset hx)
  exact ⟨fun hN hP ↦ convexOn_of_slope_mono_adjacent convex_univ fun {_ _ _} _ _ ↦
      hglue (R := (· ≤ ·)) le_trans id (fun h ↦ h.le)
        (fun ha hb h ↦ hm_of (convex_Iio 0) (fun _ h ↦ h.ne) hN ha hb h.le)
        (fun ha hb h ↦ hm_of (convex_Ioi 0) (fun _ h ↦ h.ne') hP ha hb h.le),
    fun hN hP ↦ strictConvexOn_of_slope_strict_mono_adjacent convex_univ fun {_ _ _} _ _ ↦
      hglue (R := (· < ·)) lt_trans le_of_lt (fun h ↦ h)
        (fun ha hb h ↦ hsm_of (convex_Iio 0) (fun _ h ↦ h.ne) hN ha hb h)
        (fun ha hb h ↦ hsm_of (convex_Ioi 0) (fun _ h ↦ h.ne') hP ha hb h)⟩

private lemma monMarginal_deriv_sign_iff {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (hf : ContDiff ℝ 1 f) :
    (∀ n < 0, let y := monLeftInv f g ((γd + γc) * n)
      (0 ≤ deriv (monMarginal γc γd f g) n ↔
        deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ γd / γc) ∧
      (0 < deriv (monMarginal γc γd f g) n ↔
        deriv (fun u ↦ effCDF f u / f u) y - deriv g y < γd / γc)) ∧
    (∀ n > 0, let y := monRightInv f g ((γd + γc) * n)
      (0 ≤ deriv (monMarginal γc γd f g) n ↔
        deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ γd / γc) ∧
      (0 < deriv (monMarginal γc γd f g) n ↔
        deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y < γd / γc)) := by
  have hdiv {a b : ℝ} (h1d : 0 < 1 + a - b) :
      (0 ≤ (γd + γc) / (1 + a - b) - γc ↔ a - b ≤ γd / γc) ∧
        (0 < (γd + γc) / (1 + a - b) - γc ↔ a - b < γd / γc) := by
    rw [sub_nonneg, sub_pos, le_div_iff₀ h1d, lt_div_iff₀ h1d, le_div_iff₀ hγc, lt_div_iff₀ hγc]
    constructor <;> constructor <;> intro <;> nlinarith
  have hc : 0 < γd + γc := by linarith
  have hdL := (deriv_monLeftFun_eq hG hMon hf).2; have hdR := (deriv_monRightFun_eq hG hMon hf).2
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [(hasDerivAt_monMarginal_neg hγc hγd hG hMon hn).deriv, hdL _]
    exact hdiv (by linarith [hdL (monLeftInv f g ((γd + γc) * n)),
      (assMon_parts hMon).2.2.2.2.2.1 _ ((monLeftInv_props hG hMon).2.1 _
        (mul_neg_of_pos_of_neg hc hn))])
  · rw [(hasDerivAt_monMarginal_pos hγc hγd hG hMon hn).deriv, hdR _]
    exact hdiv (by linarith [hdR (monRightInv f g ((γd + γc) * n)),
      (assMon_parts hMon).2.2.2.2.2.2.2.1 _ ((monRightInv_props hG hMon).2.1 _ (mul_pos hc hn))])

/-- **Remark 2.13 (`\label{rem:normal2}`, `eq:rem:mon:est-`, `eq:rem:mon:est+`)**:
`monSchedule γc γd f g` is convex on `ℝ` iff `(F/f)' - g' ≤ γd / γc` on `(-∞, y_-)` and
`(-F̄/f)' - g' ≤ γd / γc` on `(y_+, ∞)`. -/
theorem monSchedule_convex_iff {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) (hf : ContDiff ℝ 1 f) :
    ConvexOn ℝ Set.univ (monSchedule γc γd f g) ↔
      (∀ y < sInf {u : ℝ | effCDF f u / f u + u - g u = 0},
        deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ γd / γc) ∧
      (∀ y > sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0},
        deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ γd / γc) := by
  let c := γd + γc; have hc : 0 < c := by linarith
  have hL := monLeftInv_props hG hMon; have hR := monRightInv_props hG hMon
  obtain ⟨hsN, hsP⟩ := monMarginal_deriv_sign_iff hγc hγd hG hMon hf; constructor
  · intro hconv
    have hds {x : ℝ} (hx : x ≠ 0) := (hasDerivAt_monSchedule hγc hγd hG hMon hx).differentiableAt
    have hm_of {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0) : MonotoneOn (monMarginal γc γd f g) s :=
      fun a ha b hb hab ↦ (eq_or_lt_of_le hab).elim (· ▸ le_rfl) fun hlt ↦ by
        rw [← deriv_monSchedule hγc hγd hG hMon (hs a ha),
          ← deriv_monSchedule hγc hγd hG hMon (hs b hb)]
        exact (hconv.deriv_le_slope (mem_univ a) (mem_univ b) hlt (hds (hs a ha))).trans
          (hconv.slope_le_deriv (mem_univ a) (mem_univ b) hlt (hds (hs b hb)))
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hn : monLeftFun f g y / c < 0 := div_neg_of_neg_of_pos
        ((monLeftFun_apply f g y).symm ▸ assMon_lt_zero_of_lt_yMinus hMon hy) hc
      rw [← hL.2.2.2.1 y hy.le, ← mul_div_cancel₀ (monLeftFun f g y) hc.ne', ← (hsN _ hn).1,
        ← derivWithin_of_isOpen isOpen_Iio hn]
      exact (hm_of fun _ h ↦ (mem_Iio.mp h).ne).derivWithin_nonneg
    · have hn : 0 < monRightFun f g y / c := div_pos
        ((monRightFun_apply f g y).symm ▸ assMon_pos_of_yPlus_lt hMon hy) hc
      rw [← hR.2.2.2.1 y hy.le, ← mul_div_cancel₀ (monRightFun f g y) hc.ne', ← (hsP _ hn).1,
        ← derivWithin_of_isOpen isOpen_Ioi hn]
      exact (hm_of fun _ h ↦ (mem_Ioi.mp h).ne').derivWithin_nonneg
  · rintro ⟨hL', hR'⟩
    exact (monSchedule_convex_of_deriv_halfLines hγc hγd hG hMon).1
      (fun _ hn ↦ (hsN _ hn).1.mpr (hL' _ (hL.2.1 _ (mul_neg_of_pos_of_neg hc hn))))
      (fun _ hn ↦ (hsP _ hn).1.mpr (hR' _ (hR.2.1 _ (mul_pos hc hn))))

/-- **Remark 2.13 (`\label{rem:normal2}`, strict convexity)**: strict inequalities in
`\label{eq:rem:mon:est-}` and `\label{eq:rem:mon:est+}` imply strict convexity of `monSchedule`. -/
theorem monSchedule_strictConvex_of_lt {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd) {f g : ℝ → ℝ}
    (hG : AssG g) (hMon : AssMon f g) (hf : ContDiff ℝ 1 f)
    (hL_lt : ∀ y < sInf {u : ℝ | effCDF f u / f u + u - g u = 0},
      deriv (fun u ↦ effCDF f u / f u) y - deriv g y < γd / γc)
    (hR_lt : ∀ y > sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0},
      deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y < γd / γc) :
    StrictConvexOn ℝ Set.univ (monSchedule γc γd f g) := by
  have hc : 0 < γd + γc := by linarith
  obtain ⟨hsN, hsP⟩ := monMarginal_deriv_sign_iff hγc hγd hG hMon hf
  exact (monSchedule_convex_of_deriv_halfLines hγc hγd hG hMon).2
    (fun _ hn ↦ (hsN _ hn).2.mpr <| hL_lt _ <|
      (monLeftInv_props hG hMon).2.1 _ (mul_neg_of_pos_of_neg hc hn))
    (fun _ hn ↦ (hsP _ hn).2.mpr <| hR_lt _ <|
      (monRightInv_props hG hMon).2.1 _ (mul_pos hc hn))

/-- **Remark 2.13 (`\label{rem:normal2}`, left `0-` slope limit)**: `deriv (monMarginal)` limit
as `n → 0-` under `deriv (monLeftFun f g) y_- > 0`. -/
theorem tendsto_deriv_monMarginal_left_zero {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (hf : ContDiff ℝ 1 f)
    (hdM : 0 < deriv (monLeftFun f g) (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})) :
    let yM := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    Tendsto (deriv (monMarginal γc γd f g)) (𝓝[<] 0)
      (𝓝 ((γd + γc) / deriv (monLeftFun f g) yM - γc)) :=
  (((tendsto_const_nhds (x := γd + γc)).div ((contDiff_one_iff_deriv.mp
      (deriv_monLeftFun_eq hG hMon hf).1).2.continuousAt.tendsto.comp
      ((monLeftInv_props hG hMon).2.2.2.2.2.2.2.2.1.comp (tendsto_cmul_nhdsWithin fun _ hn ↦
        mul_neg_of_pos_of_neg (by linarith) hn))) hdM.ne').sub
      (tendsto_const_nhds (x := γc))).congr' (eventually_nhdsWithin_of_forall fun _ hn ↦
        (hasDerivAt_monMarginal_neg hγc hγd hG hMon hn).deriv.symm)

/-- **Remark 2.13 (`\label{rem:normal2}`, right `0+` slope limit)**: `deriv (monMarginal)` limit
as `n → 0+` under `deriv (monRightFun f g) y_+ > 0`. -/
theorem tendsto_deriv_monMarginal_right_zero {γc γd : ℝ} (hγc : 0 < γc) (hγd : 0 ≤ γd)
    {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (hf : ContDiff ℝ 1 f)
    (hdP : 0 < deriv (monRightFun f g) (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0})) :
    let yP := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    Tendsto (deriv (monMarginal γc γd f g)) (𝓝[>] 0)
      (𝓝 ((γd + γc) / deriv (monRightFun f g) yP - γc)) :=
  (((tendsto_const_nhds (x := γd + γc)).div ((contDiff_one_iff_deriv.mp
      (deriv_monRightFun_eq hG hMon hf).1).2.continuousAt.tendsto.comp
      ((monRightInv_props hG hMon).2.2.2.2.2.2.2.2.1.comp (tendsto_cmul_nhdsWithin fun _ hn ↦
        mul_pos (by linarith) hn))) hdP.ne').sub
      (tendsto_const_nhds (x := γc))).congr' (eventually_nhdsWithin_of_forall fun _ hn ↦
        (hasDerivAt_monMarginal_pos hγc hγd hG hMon hn).deriv.symm)

/-- **Remark 2.13 (`\label{rem:normal2}`, global slope steepening)**: under half-line monotonicity
of `(F/f)' - g'` and `(-F̄/f)' - g'`, `γd1 < γd2` strictly steepens `deriv (monMarginal)`. -/
theorem deriv_monMarginal_lt_of_lt {γc γd1 γd2 : ℝ} (hγc : 0 < γc) (hγd1 : 0 ≤ γd1)
    (hγd : γd1 < γd2) {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (hf : ContDiff ℝ 1 f)
    (hmL : MonotoneOn (fun y ↦ deriv (fun u ↦ effCDF f u / f u) y - deriv g y)
      (Set.Iio (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})))
    (hmR : AntitoneOn (fun y ↦ deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y)
      (Set.Ioi (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}))) :
    ∀ n ≠ 0, deriv (monMarginal γc γd1 f g) n < deriv (monMarginal γc γd2 f g) n := by
  have hγd2 : 0 ≤ γd2 := hγd1.trans hγd.le; let c1 := γd1 + γc; let c2 := γd2 + γc
  have ⟨hc1, hc2, hc12⟩ : 0 < c1 ∧ 0 < c2 ∧ c1 < c2 := ⟨by linarith, by linarith, by linarith⟩
  have hdiv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : c1 / b - γc < c2 / a - γc := by
    linarith [div_lt_div_of_pos_right hc12 (ha.trans_le hab),
      div_le_div_of_nonneg_left hc2.le ha hab]
  have hL := monLeftInv_props hG hMon; have hR := monRightInv_props hG hMon
  have hdL := (deriv_monLeftFun_eq hG hMon hf).2; have hdR := (deriv_monRightFun_eq hG hMon hf).2
  intro n hn; rcases lt_or_gt_of_ne hn with hlt | hgt
  · let y1 := monLeftInv f g (c1 * n); let y2 := monLeftInv f g (c2 * n)
    have hy2 := hL.2.1 _ (mul_neg_of_pos_of_neg hc2 hlt)
    rw [(hasDerivAt_monMarginal_neg hγc hγd1 hG hMon hlt).deriv,
      (hasDerivAt_monMarginal_neg hγc hγd2 hG hMon hlt).deriv]
    refine hdiv ((assMon_parts hMon).2.2.2.2.2.1 y2 hy2) ?_
    rw [hdL y2, hdL y1]; linarith [hmL hy2 (hL.2.1 _ (mul_neg_of_pos_of_neg hc1 hlt))
      (hL.2.2.2.2.1 (mul_neg_of_pos_of_neg hc2 hlt).le (mul_neg_of_pos_of_neg hc1 hlt).le
        (mul_lt_mul_of_neg_right hc12 hlt)).le]
  · let y1 := monRightInv f g (c1 * n); let y2 := monRightInv f g (c2 * n)
    have hy2 := hR.2.1 _ (mul_pos hc2 hgt)
    rw [(hasDerivAt_monMarginal_pos hγc hγd1 hG hMon hgt).deriv,
      (hasDerivAt_monMarginal_pos hγc hγd2 hG hMon hgt).deriv]
    refine hdiv ((assMon_parts hMon).2.2.2.2.2.2.2.1 y2 hy2) ?_
    rw [hdR y2, hdR y1]; linarith [hmR (hR.2.1 _ (mul_pos hc1 hgt)) hy2
      (hR.2.2.2.2.1 (mul_pos hc1 hgt).le (mul_pos hc2 hgt).le
        (mul_lt_mul_of_pos_right hc12 hgt)).le]

/-- **Remark 2.13 (`\label{rem:normal2}`, `July26.tex:364`)**: for `0 ≤ γd1 < γd2`, `monMarginal`
steepens (lower for `n < 0`, higher for `n > 0`, higher `0±` slopes and global derivatives under
half-line monotonicity), and convexity at `γd1` implies strict convexity at `γd2`. -/
theorem monMarginal_steepening_gammaD {γc γd1 γd2 : ℝ} (hγc : 0 < γc) (hγd1 : 0 ≤ γd1)
    (hγd : γd1 < γd2) {f g : ℝ → ℝ} (hG : AssG g) (hMon : AssMon f g) (hf : ContDiff ℝ 1 f) :
    let yM := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    let yP := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    (∀ n < 0, monMarginal γc γd2 f g n < monMarginal γc γd1 f g n) ∧
      (∀ n > 0, monMarginal γc γd1 f g n < monMarginal γc γd2 f g n) ∧
      (0 < deriv (monLeftFun f g) yM →
        Tendsto (deriv (monMarginal γc γd1 f g)) (𝓝[<] 0)
          (𝓝 ((γd1 + γc) / deriv (monLeftFun f g) yM - γc)) ∧
        Tendsto (deriv (monMarginal γc γd2 f g)) (𝓝[<] 0)
          (𝓝 ((γd2 + γc) / deriv (monLeftFun f g) yM - γc)) ∧
        limUnder (𝓝[<] 0) (deriv (monMarginal γc γd1 f g)) <
          limUnder (𝓝[<] 0) (deriv (monMarginal γc γd2 f g)) ∧
        ∀ᶠ n in 𝓝[<] 0, deriv (monMarginal γc γd1 f g) n < deriv (monMarginal γc γd2 f g) n) ∧
      (0 < deriv (monRightFun f g) yP →
        Tendsto (deriv (monMarginal γc γd1 f g)) (𝓝[>] 0)
          (𝓝 ((γd1 + γc) / deriv (monRightFun f g) yP - γc)) ∧
        Tendsto (deriv (monMarginal γc γd2 f g)) (𝓝[>] 0)
          (𝓝 ((γd2 + γc) / deriv (monRightFun f g) yP - γc)) ∧
        limUnder (𝓝[>] 0) (deriv (monMarginal γc γd1 f g)) <
          limUnder (𝓝[>] 0) (deriv (monMarginal γc γd2 f g)) ∧
        ∀ᶠ n in 𝓝[>] 0, deriv (monMarginal γc γd1 f g) n < deriv (monMarginal γc γd2 f g) n) ∧
      (MonotoneOn (fun y ↦ deriv (fun u ↦ effCDF f u / f u) y - deriv g y) (Set.Iio yM) →
        AntitoneOn (fun y ↦ deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y)
          (Set.Ioi yP) →
        ∀ n ≠ 0, deriv (monMarginal γc γd1 f g) n < deriv (monMarginal γc γd2 f g) n) ∧
      (ConvexOn ℝ Set.univ (monSchedule γc γd1 f g) →
        StrictConvexOn ℝ Set.univ (monSchedule γc γd2 f g)) := by
  have hγd2 : 0 ≤ γd2 := hγd1.trans hγd.le; let c1 := γd1 + γc; let c2 := γd2 + γc
  have ⟨hc1, hc2, hc12⟩ : 0 < c1 ∧ 0 < c2 ∧ c1 < c2 := ⟨by linarith, by linarith, by linarith⟩
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun hdM ↦ ?_, fun hdP ↦ ?_,
    deriv_monMarginal_lt_of_lt hγc hγd1 hγd hG hMon hf, fun hconv ↦ ?_⟩
  · rw [monMarginal_of_neg hn, monMarginal_of_neg hn]
    linarith [(monLeftInv_props hG hMon).2.2.2.2.1 (mul_neg_of_pos_of_neg hc2 hn).le
      (mul_neg_of_pos_of_neg hc1 hn).le (mul_lt_mul_of_neg_right hc12 hn)]
  · rw [monMarginal_of_pos hn, monMarginal_of_pos hn]
    linarith [(monRightInv_props hG hMon).2.2.2.2.1 (mul_pos hc1 hn).le
      (mul_pos hc2 hn).le (mul_lt_mul_of_pos_right hc12 hn)]
  · have ht1 := tendsto_deriv_monMarginal_left_zero hγc hγd1 hG hMon hf hdM
    have ht2 := tendsto_deriv_monMarginal_left_zero hγc hγd2 hG hMon hf hdM
    exact ⟨ht1, ht2, by rwa [ht1.limUnder_eq, ht2.limUnder_eq, sub_lt_sub_iff_right,
      div_lt_div_iff_of_pos_right hdM],
      ht1.eventually_lt ht2 (sub_lt_sub_right (div_lt_div_of_pos_right hc12 hdM) γc)⟩
  · have ht1 := tendsto_deriv_monMarginal_right_zero hγc hγd1 hG hMon hf hdP
    have ht2 := tendsto_deriv_monMarginal_right_zero hγc hγd2 hG hMon hf hdP
    exact ⟨ht1, ht2, by rwa [ht1.limUnder_eq, ht2.limUnder_eq, sub_lt_sub_iff_right,
      div_lt_div_iff_of_pos_right hdP],
      ht1.eventually_lt ht2 (sub_lt_sub_right (div_lt_div_of_pos_right hc12 hdP) γc)⟩
  · obtain ⟨hL1, hR1⟩ := (monSchedule_convex_iff hγc hγd1 hG hMon hf).mp hconv
    exact monSchedule_strictConvex_of_lt hγc hγd2 hG hMon hf
      (fun y hy ↦ (hL1 y hy).trans_lt (div_lt_div_of_pos_right hγd hγc))
      (fun y hy ↦ (hR1 y hy).trans_lt (div_lt_div_of_pos_right hγd hγc))

/-- **Remark 2.13 (`\label{rem:normal2}`) under `AssType ∧ AssGOli`**: `0±` derivative limits
exist and strictly increase with `γd`. -/
theorem monMarginal_steepening_gammaD_of_assType {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {γc γd1 γd2 : ℝ} (hγc : 0 < γc)
    (hγd1 : 0 ≤ γd1) (hγd : γd1 < γd2) (hAss : AssType fM fS ε S M μ)
    (hGOli : AssGOli (condMean fM fS γc)) :
    let f := effDensity fM fS γc; let g := condMean fM fS γc
    (∀ n < 0, monMarginal γc γd2 f g n < monMarginal γc γd1 f g n) ∧
      (∀ n > 0, monMarginal γc γd1 f g n < monMarginal γc γd2 f g n) ∧
      limUnder (𝓝[<] 0) (deriv (monMarginal γc γd1 f g)) <
        limUnder (𝓝[<] 0) (deriv (monMarginal γc γd2 f g)) ∧
      limUnder (𝓝[>] 0) (deriv (monMarginal γc γd1 f g)) <
        limUnder (𝓝[>] 0) (deriv (monMarginal γc γd2 f g)) ∧
      (∀ᶠ n in 𝓝[<] 0, deriv (monMarginal γc γd1 f g) n < deriv (monMarginal γc γd2 f g) n) ∧
      (∀ᶠ n in 𝓝[>] 0, deriv (monMarginal γc γd1 f g) n < deriv (monMarginal γc γd2 f g) n) ∧
      (ConvexOn ℝ Set.univ (monSchedule γc γd1 f g) →
        StrictConvexOn ℝ Set.univ (monSchedule γc γd2 f g)) := by
  let f := effDensity fM fS γc; let g := condMean fM fS γc
  have hG := assG_of_assType hAss hγc; have hMon := assMon_of_assType_assGOli hAss hγc hGOli
  have hf_cd := contDiff_effDensity hAss hγc; have hf_lc := isLogConcavePDF_effDensity hAss hγc
  have hf_pos := effDensity_pos hAss hγc
  let yM := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
  let yP := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
  have hdM : 0 < deriv (monLeftFun f g) yM := by
    have h := hf_lc.deriv_cdf_div_nonneg hf_pos hf_cd yM; simp only [← effCDF_def] at h
    linarith [(deriv_monLeftFun_eq hG hMon hf_cd).2 yM, deriv_lt_one_condMean hAss hγc yM]
  have hdP : 0 < deriv (monRightFun f g) yP := by
    have h := hf_lc.deriv_neg_survival_div_nonneg hf_pos hf_cd yP
    simp only [← effSurvival_def] at h
    linarith [(deriv_monRightFun_eq hG hMon hf_cd).2 yP, deriv_lt_one_condMean hAss hγc yP]
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := monMarginal_steepening_gammaD hγc hγd1 hγd hG hMon hf_cd
  exact ⟨h1, h2, (h3 hdM).2.2.1, (h4 hdP).2.2.1, (h3 hdM).2.2.2, (h4 hdP).2.2.2, h6⟩

end Papers.arxiv_2107_12094
