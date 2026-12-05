module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Value distribution and
   uniqueness for q-difference of meromorphic functions Sharing Two Sets", arXiv:2103.03630,
   https://arxiv.org/abs/2103.03630. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03630.Defs

import PaperLib.Analysis.Nevanlinna.Mohonko
import PaperLib.Analysis.Nevanlinna.RamifiedSecondMain
import PaperLib.Analysis.Nevanlinna.RationalFunction
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Counterexamples for Source Discrepancies in `arXiv:2103.03630`

Formalizes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), explicit
counterexamples on genuine transcendental entire and meromorphic functions (zero-order witnesses
derived from `ValueDistribution.jacobiZeroOrder`, together with an order-1 exponential witness)
for Case-1 discrepancies in `main.tex` (`arXiv:2103.03630v1`):

1. `erratum_lemma2_15_entire_counterexample` (`lem2.15`, `main.tex:206`): for `k ≥ 1`, the exact
   entire-function identity `T(r, P(f) * L_k(f, E_q)) = (n + 1) * T(r, f) + S(r, f)` fails even
   when `f` is transcendental entire of zero order, every coefficient `a j`, `q j`, `c j` is
   nonzero, `1 ≤ P.natDegree`, and `L_k(f, E_q) ≢ 0`.
2. `erratum_theorem2_3_counterexample` (`t3`, `main.tex:120-122`): without the hypothesis
   `n > 2 * m + 1` (used in the proof at `main.tex:226`), `P(f(z))` and `P(f(q * z))` can share a
   nonzero constant `a` and `⊤` CM while `P(f(z)) ≢ P(f(q * z))`, witnessed at `n = 2, m = 1`.
3. `erratum_theorems2_4_and_2_5_counterexample` (`t1` and `t2`, `main.tex:125-129`): the conclusion
   `t ≠ -1` fails for every positive even `n` (in particular `n = 6` for Theorem 2.5 and `n = 8` for
   Theorem 2.4) because a linear `q`-difference operator `L_k(f, Δ)` can satisfy `L_k(f, Δ) = -f`.
4. `erratum_lemma2_10_general_counterexample` and `not_lemma2_10_general` (`lem2.10`,
   `main.tex:190-191`): without a zero-order hypothesis, the literal general claim of Lemma 2.10
   fails even for order-1 transcendental entire functions, witnessed by
   `F(z) = -1 - 2 * exp(-z)` and `G(z) = 2 + exp(z)`, which share `1` and `⊤` CM and satisfy
   `yiAuxV F G = 0` everywhere while `F ≢ G`.
-/

public section

open Complex Filter Function MeromorphicOn Polynomial ValueDistribution
open scoped Topology

namespace Papers.arxiv_2103_03630

/-! ### Private Helpers for Zero-Order Witnesses and Multiplicities -/

private lemma codiscrete_ne_zero : ∀ᶠ z : ℂ in codiscrete ℂ, z ≠ 0 := by
  rw [eventually_iff, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx)

private lemma isTranscendental_id_mul_jacobiZeroOrder {d : ℕ} (hd : 1 ≤ d) :
    IsTranscendental (fun z : ℂ ↦ z * jacobiZeroOrder d z) := by
  let f : ℂ → ℂ := fun z ↦ z * jacobiZeroOrder d z
  have hf_diff : Differentiable ℂ f := differentiable_id.mul (differentiable_jacobiZeroOrder d)
  have hf_mero : Meromorphic f :=
    fun z ↦ ((hf_diff.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have heq : jacobiZeroOrder d =ᶠ[codiscrete ℂ] fun z ↦ f z * z⁻¹ :=
    codiscrete_ne_zero.mono fun z hz ↦ by
      dsimp only [f]
      rw [mul_comm z, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  have hinv_eq : (fun z : ℂ ↦ z⁻¹) =ᶠ[codiscrete ℂ] evalRatFunc (RatFunc.X⁻¹ : RatFunc ℂ) := by
    filter_upwards [evalRatFunc_inv_eventuallyEq (RatFunc.X : RatFunc ℂ)] with z hz
    simp only [hz, evalRatFunc_X]
  have hinv_O : characteristic (fun z : ℂ ↦ z⁻¹) ⊤ =O[atTop] Real.log := by
    refine (isBigO_characteristic_evalRatFunc_log (RatFunc.X⁻¹ : RatFunc ℂ)).congr' ?_
      EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact characteristic_congr_codiscrete hinv_eq.symm (by linarith)
  have hinv_mero : Meromorphic (fun z : ℂ ↦ z⁻¹) := by
    have h0 := meromorphic_polynomial_div_comp (1 : ℂ[X]) Polynomial.X (Meromorphic.id (𝕜 := ℂ))
    have h1 : (fun z : ℂ ↦ (1 : ℂ[X]).eval (id z) / Polynomial.X.eval (id z)) =
        fun z ↦ z⁻¹ := by ext z; simp [one_div]
    rwa [h1] at h0
  have hf_inv_eq : f * (fun z : ℂ ↦ z⁻¹) = fun z ↦ f z * z⁻¹ := by ext z; simp
  obtain ⟨C, hC_pos, hC⟩ := hinv_O.exists_pos
  have hj := isTranscendental_jacobiZeroOrder hd
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.tendsto_atTop.mp ((isTranscendental_def _).mp hj).2.2) (1 / (2 * C)) (by positivity)
  have hlow : ∀ᶠ r : ℝ in atTop,
      characteristic (jacobiZeroOrder d) ⊤ r / 2 ≤ characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (max R₀ 1),
      ((isTranscendental_def _).mp hj).2.1, hC.bound] with r hr hTj_pos hrC
    have hr1 : 1 ≤ r := (le_max_right R₀ 1).trans hr
    have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
    have hdist : Real.log r / characteristic (jacobiZeroOrder d) ⊤ r < 1 / (2 * C) := by
      have hd0 := hR₀ r ((le_max_left R₀ 1).trans hr)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hTj_pos.le)] at hd0
    rw [Real.norm_of_nonneg (characteristic_nonneg hr1), Real.norm_of_nonneg hlog_nn] at hrC
    have hinv_le : characteristic (fun z : ℂ ↦ z⁻¹) ⊤ r ≤
        characteristic (jacobiZeroOrder d) ⊤ r / 2 :=
      hrC.trans ((mul_le_mul_of_nonneg_left ((div_lt_iff₀ hTj_pos).mp hdist).le hC_pos.le).trans_eq
        (by field_simp [hC_pos.ne']))
    have hmul := characteristic_mul_top_le_add hf_mero hinv_mero hr1
    rw [hf_inv_eq] at hmul
    have hcongr := characteristic_congr_codiscrete heq (by linarith : r ≠ 0) (a := ⊤)
    linarith
  rw [isTranscendental_def]
  refine ⟨hf_mero, ?_, ?_⟩
  · filter_upwards [((isTranscendental_def _).mp hj).2.1, hlow] with r hTj hle
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((isTranscendental_def _).mp hj).2.2.const_mul 2)
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ),
          ((isTranscendental_def _).mp hj).2.1, hlow] with r hr1 hTj hle
        exact div_nonneg (Real.log_nonneg hr1) (by linarith)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      ((isTranscendental_def _).mp hj).2.1, hlow] with r hr1 hTj hle
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hle).trans_eq
      (by field_simp [hTj.ne'])

private lemma nevanlinnaOrder_id_mul_jacobiZeroOrder (d : ℕ) :
    nevanlinnaOrder (fun z : ℂ ↦ z * jacobiZeroOrder d z) = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hid : (id : ℂ → ℂ) = Polynomial.X.eval := by ext z; simp
  have hord_id : nevanlinnaOrder (id : ℂ → ℂ) = 0 := by
    rw [hid]; exact nevanlinnaOrder_polynomial_eval Polynomial.X
  exact (nevanlinnaOrder_mul_le Meromorphic.id (meromorphic_jacobiZeroOrder d)).trans
    (by simp [hord_id, nevanlinnaOrder_jacobiZeroOrder d])

private lemma isTranscendental_neg {f : ℂ → ℂ} (hf : IsTranscendental f) :
    IsTranscendental (fun z ↦ -f z) := by
  have hneg_mero : Meromorphic (fun z ↦ -f z) := by
    have h1 : (fun z ↦ -f z) = -f := by ext z; simp
    rw [h1]; exact hf.meromorphic.neg
  obtain ⟨C, _, hC⟩ := exists_abs_characteristic_polynomial_comp_sub_le
    (show (-Polynomial.X : ℂ[X]) ≠ 0 by simp) hf.meromorphic
  have hsub : ∀ r : ℝ, |characteristic (fun z ↦ -f z) ⊤ r - characteristic f ⊤ r| ≤ C := by
    intro r
    simpa using hC r
  have hlow : ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ r / 2 ≤ characteristic (fun z ↦ -f z) ⊤ r := by
    filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * C)] with r hr
    have h1 := (abs_le.mp (hsub r)).1
    linarith
  rw [isTranscendental_def]
  refine ⟨hneg_mero, ?_, ?_⟩
  · filter_upwards [((isTranscendental_def f).mp hf).2.1, hlow] with r hTf hle
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((isTranscendental_def f).mp hf).2.2.const_mul 2)
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ),
          ((isTranscendental_def f).mp hf).2.1, hlow] with r hr1 hTf hle
        exact div_nonneg (Real.log_nonneg hr1) (by linarith)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      ((isTranscendental_def f).mp hf).2.1, hlow] with r hr1 hTf hle
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hle).trans_eq
      (by field_simp [hTf.ne'])

private lemma valueMultiplicity_const_sub_top {f : ℂ → ℂ} (hf : Meromorphic f) (c z : ℂ) :
    valueMultiplicity (fun w ↦ c - f w) ⊤ z = valueMultiplicity f ⊤ z := by
  let g : ℂ → ℂ := fun w ↦ -f w
  let h : ℂ → ℂ := fun w ↦ c - f w
  have hg_mero : Meromorphic g := by
    have h1 : g = -f := by ext w; simp [g]
    rw [h1]; exact hf.neg
  have hh_mero : Meromorphic h := by
    have h1 : h = (fun _ ↦ c) - f := by ext w; simp [h]
    rw [h1]; exact (Meromorphic.const c).sub hf
  have hdiv_g : divisor g Set.univ = divisor f Set.univ := by
    have hg_eq : g = (-1 : ℂ) • f := by ext w; simp [g]
    rw [hg_eq]
    exact divisor_const_smul (by norm_num : (-1 : ℂ) ≠ 0)
  have hmult_g : valueMultiplicity g ⊤ z = valueMultiplicity f ⊤ z := by
    rw [valueMultiplicity_top, valueMultiplicity_top, hdiv_g]
  rw [← hmult_g, valueMultiplicity_top, valueMultiplicity_top]
  change (-(divisor h Set.univ z)).toNat = (-(divisor g Set.univ z)).toNat
  have hh_eq : h = g + fun _ ↦ c := by ext w; simp [h, g, sub_eq_add_neg, add_comm]
  rcases lt_or_ge (meromorphicOrderAt g z) 0 with hlt | hge
  · have hord_eq : meromorphicOrderAt h z = meromorphicOrderAt g z := by
      rw [hh_eq]
      exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const c z)
        (hlt.trans_le analyticAt_const.meromorphicOrderAt_nonneg)
    rw [hh_mero.meromorphicOn.divisor_apply (Set.mem_univ z),
      hg_mero.meromorphicOn.divisor_apply (Set.mem_univ z), hord_eq]
  · have hh_ge : (0 : WithTop ℤ) ≤ meromorphicOrderAt h z := by
      rw [hh_eq]
      exact (le_min hge analyticAt_const.meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add (hg_mero z) (MeromorphicAt.const c z))
    have hdg : 0 ≤ divisor g Set.univ z := by
      rw [hg_mero.meromorphicOn.divisor_apply (Set.mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr hge
    have hdh : 0 ≤ divisor h Set.univ z := by
      rw [hh_mero.meromorphicOn.divisor_apply (Set.mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr hh_ge
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr hdh),
      Int.toNat_of_nonpos (neg_nonpos.mpr hdg)]

private lemma sharesSet_neg_self_S1 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    {n : ℕ} (hn_even : Even n) (hn_pos : 1 ≤ n) (w : ℕ∞) :
    SharesSetWithWeight f (fun z ↦ -f z) (rootSetTop a₀ n) w := by
  have hneg_mero : Meromorphic (fun z ↦ -f z) := by
    have h1 : (fun z ↦ -f z) = -f := by ext z; simp
    rw [h1]; exact hf.neg
  have hneg_nc : ¬ ∃ c : ℂ, (fun z ↦ -f z) =ᶠ[codiscrete ℂ] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    exact hfnc ⟨-c, hc.mono fun z hz ↦ by dsimp only at hz; linear_combination -hz⟩
  rw [sharesSet_S1_iff hf hneg_mero hfnc hneg_nc ha₀ hn_pos w]
  have hpow : (fun z ↦ (f z / a₀) ^ n) = fun z ↦ (-f z / a₀) ^ n := by
    ext z
    rw [neg_div, hn_even.neg_pow]
  rw [← hpow]
  exact SharesValueWithWeight.refl _ _ _

private lemma sharesSet_neg_self_S2 {f : ℂ → ℂ} (w : ℕ∞) :
    SharesSetWithWeight f (fun z ↦ -f z) inftySet w := by
  rw [sharesSet_S2_iff, sharesValueWithWeight_def]
  intro z
  have hdiv : divisor (fun w ↦ -f w) Set.univ = divisor f Set.univ := by
    have h1 : (fun w ↦ -f w) = (-1 : ℂ) • f := by ext w; simp
    rw [h1]
    exact divisor_const_smul (by norm_num : (-1 : ℂ) ≠ 0)
  rw [valueMultiplicity_top, valueMultiplicity_top, hdiv]

/-! ### Erratum 1: Lemma 2.15 (Entire Case, `k ≥ 1`, `main.tex:206`) -/

private lemma erratum_lemma2_15_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : ℂ → ℂ) (P : ℂ[X]) (k : ℕ) (a q c : ℕ → ℂ),
      Differentiable ℂ f ∧ IsTranscendental f ∧
      (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧ nevanlinnaOrder f = 0 ∧
      P ≠ 0 ∧ P.natDegree = n ∧ distinctZeroCount P = 1 ∧ 1 ≤ k ∧
      (∀ j : ℕ, a j ≠ 0 ∧ q j ≠ 0 ∧ c j ≠ 0) ∧
      ¬ (linearQShift k a q c f =ᶠ[codiscrete ℂ] 0) ∧
      ¬ IsLogSmallError f (fun r ↦
        characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r -
          ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r) := by
  let f : ℂ → ℂ := fun z ↦ jacobiZeroOrder 2 z + z
  let P : ℂ[X] := Polynomial.X ^ n
  let k : ℕ := 1
  let a : ℕ → ℂ := fun j ↦ if j = 0 then -1 else 1
  let q : ℕ → ℂ := fun j ↦ if j = 0 then 1 else -1
  let c : ℕ → ℂ := fun j ↦ if j = 0 then 1 else -1
  have hf_diff : Differentiable ℂ f := (differentiable_jacobiZeroOrder 2).add differentiable_id
  have hf_mero : Meromorphic f :=
    fun z ↦ ((hf_diff.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have hf_tr : IsTranscendental f := by
    have heq : f = fun z ↦ jacobiZeroOrder 2 z -
        evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) (-Polynomial.X)) z := by
      ext z
      rw [evalRatFunc_algebraMap]
      simp [f, sub_eq_add_neg]
    rw [heq]
    exact isTranscendental_sub_evalRatFunc (isTranscendental_jacobiZeroOrder (by decide : 1 ≤ 2)) _
  have hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := hf_tr.not_eventuallyEq_codiscrete_const
  have hf_ord : nevanlinnaOrder f = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hid_eq : (id : ℂ → ℂ) = Polynomial.X.eval := by ext z; simp
    have hid_ord : nevanlinnaOrder (id : ℂ → ℂ) = 0 := by
      rw [hid_eq]; exact nevanlinnaOrder_polynomial_eval Polynomial.X
    exact (nevanlinnaOrder_add_le (meromorphic_jacobiZeroOrder 2) Meromorphic.id).trans
      (by simp [nevanlinnaOrder_jacobiZeroOrder 2, hid_ord])
  have hP_ne : P ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
  have hP_deg : P.natDegree = n := Polynomial.natDegree_X_pow n
  have hP_zeros : distinctZeroCount P = 1 := by
    rw [distinctZeroCount_def, Polynomial.roots_X_pow]
    have hto : (n • ({0} : Multiset ℂ)).toFinset = {0} := by
      ext x
      simp [show n ≠ 0 by omega]
    rw [hto, Finset.card_singleton]
  have hcoeff : ∀ j : ℕ, a j ≠ 0 ∧ q j ≠ 0 ∧ c j ≠ 0 := fun j ↦ by
    by_cases hj : j = 0 <;> simp [a, q, c, hj]
  have hL : linearQShift k a q c f = fun z ↦ -2 * (z + 1) := by
    ext z
    rw [linearQShift_apply]
    simp only [k, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, qShift_apply, a, q, c, ↓reduceIte, one_ne_zero]
    have hmul : jacobiZeroOrder 2 ((-1 : ℂ) * z + (-1 : ℂ)) = jacobiZeroOrder 2 (z + 1) := by
      rw [show (-1 : ℂ) * z + (-1 : ℂ) = (-1 : ℂ) * (z + 1) by ring]
      exact jacobiZeroOrder_mul_root (by norm_num : (-1 : ℂ) ^ 2 = 1) (z + 1)
    dsimp only [f] at hmul ⊢
    rw [show (1 : ℂ) * z + 1 = z + 1 by ring, hmul]
    ring
  have hL_nz : ¬ (linearQShift k a q c f =ᶠ[codiscrete ℂ] 0) := by
    intro h0
    rw [hL] at h0
    have hnhds : (fun z : ℂ ↦ -2 * (z + 1)) =ᶠ[𝓝[≠] 0] 0 :=
      Filter.eventually_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 0)
    have ht1 : Tendsto (fun z : ℂ ↦ -2 * (z + 1)) (𝓝[≠] 0) (𝓝 (-2 : ℂ)) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ -2 * (z + 1)) 0 := by fun_prop
      have h1 : (-2 : ℂ) * (0 + 1) = -2 := by norm_num
      have ht0 : Tendsto (fun z : ℂ ↦ -2 * (z + 1)) (𝓝[≠] 0) (𝓝 ((-2 : ℂ) * (0 + 1))) :=
        hcont.continuousWithinAt.tendsto
      rwa [h1] at ht0
    have ht2 : Tendsto (fun z : ℂ ↦ -2 * (z + 1)) (𝓝[≠] 0) (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr' hnhds.symm
    have heq0 : (-2 : ℂ) = 0 := tendsto_nhds_unique ht1 ht2
    norm_num at heq0
  have hnot : ¬ IsLogSmallError f (fun r ↦
      characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r -
        ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r) := by
    intro hsm
    obtain ⟨E, hE, hS⟩ := (isLogSmallError_def _ _).mp hsm
    obtain ⟨C, _, hC⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP_ne hf_mero
    let ratL : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) (-2 * (Polynomial.X + 1))
    have hL_rat : linearQShift k a q c f = evalRatFunc ratL := by
      ext z
      rw [hL, evalRatFunc_algebraMap]
      simp
    have hL_mero : Meromorphic (linearQShift k a q c f) := by
      rw [hL_rat]; exact meromorphic_evalRatFunc ratL
    have hL_O : characteristic (linearQShift k a q c f) ⊤ =O[atTop] Real.log := by
      rw [hL_rat]; exact isBigO_characteristic_evalRatFunc_log ratL
    have hprod_eq : (fun z ↦ P.eval (f z)) * linearQShift k a q c f =
        fun z ↦ P.eval (f z) * linearQShift k a q c f z := by ext z; simp
    obtain ⟨K, hK_pos, hK⟩ := hL_O.exists_pos
    obtain ⟨R₀, hR₀⟩ :=
      (Metric.tendsto_atTop.mp ((isTranscendental_def f).mp hf_tr).2.2) (1 / (8 * K))
        (by positivity)
    have hC_ev : ∀ᶠ r : ℝ in atTop, C ≤ (1 / 8) * characteristic f ⊤ r :=
      ((tendsto_characteristic_top_atTop hf_mero hf_nc).eventually_ge_atTop (8 * C)).mono
        fun r hr ↦ by linarith
    have hcomb : ∀ᶠ r : ℝ in atTop, r ∉ E →
        ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r -
            characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r ≤
          (1 / 4) * characteristic f ⊤ r ∧
        characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r ≤
          ((P.natDegree : ℝ) + 1 / 4) * characteristic f ⊤ r := by
      filter_upwards [eventually_ge_atTop (max R₀ 1),
        ((isTranscendental_def f).mp hf_tr).2.1, hK.bound, hC_ev,
        hS (1 / 4) (by norm_num)] with r hr hTf_pos hrK hrC hrS hrE
      have hr1 : 1 ≤ r := (le_max_right R₀ 1).trans hr
      have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
      have hdist : Real.log r / characteristic f ⊤ r < 1 / (8 * K) := by
        have hd0 := hR₀ r ((le_max_left R₀ 1).trans hr)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hTf_pos.le)] at hd0
      rw [Real.norm_of_nonneg (characteristic_nonneg hr1), Real.norm_of_nonneg hlog_nn] at hrK
      have hTL_le : characteristic (linearQShift k a q c f) ⊤ r ≤ (1 / 8) * characteristic f ⊤ r :=
        hrK.trans ((mul_le_mul_of_nonneg_left ((div_lt_iff₀ hTf_pos).mp hdist).le
          hK_pos.le).trans_eq (by field_simp [hK_pos.ne']))
      have hTP_le : characteristic (fun z ↦ P.eval (f z)) ⊤ r ≤
          (P.natDegree : ℝ) * characteristic f ⊤ r + C := by
        linarith [(abs_le.mp (hC r)).2]
      have hmul := characteristic_mul_top_le_add (meromorphic_polynomial_comp P hf_mero) hL_mero hr1
      rw [hprod_eq] at hmul
      have hS1 := (abs_le.mp (hrS hrE)).1
      refine ⟨by linarith, ?_⟩
      linarith
    obtain ⟨r, hrE, hTf_pos, hpair⟩ := (hE.frequently_notMem.and_eventually
      ((((isTranscendental_def f).mp hf_tr).2.1).and hcomb)).exists
    obtain ⟨h1, h2⟩ := hpair hrE
    push_cast at h1
    linarith
  exact ⟨f, P, k, a, q, c, hf_diff, hf_tr, hf_nc, hf_ord, hP_ne, hP_deg, hP_zeros, le_rfl,
    hcoeff, hL_nz, hnot⟩

/-- Counterexample to the entire-function identity of Lemma 2.15 (`lem2.15`, `main.tex:206`) for
`k ≥ 1`: even with transcendental zero-order entire `f`, `P ≠ 0` of degree `1`, all coefficients
nonzero, and `L_k(f, E_q) ≢ 0`, `T(r, P(f) * L_k(f, E_q)) - (n + 1) * T(r, f)` fails to be
either `S_log(r, f)` or `S(r, f)`. -/
theorem erratum_lemma2_15_entire_counterexample :
    ∃ (f : ℂ → ℂ) (P : ℂ[X]) (k : ℕ) (a q c : ℕ → ℂ),
      Differentiable ℂ f ∧ IsTranscendental f ∧
      (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧ nevanlinnaOrder f = 0 ∧
      P ≠ 0 ∧ 1 ≤ P.natDegree ∧ distinctZeroCount P = 1 ∧ 1 ≤ k ∧
      (∀ j ≤ k, a j ≠ 0 ∧ q j ≠ 0 ∧ c j ≠ 0) ∧
      ¬ (linearQShift k a q c f =ᶠ[codiscrete ℂ] 0) ∧
      ¬ IsLogSmallError f (fun r ↦
        characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r -
          ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r) ∧
      ¬ IsSmallError f (fun r ↦
        characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r -
          ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r) := by
  obtain ⟨f, P, k, a, q, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    erratum_lemma2_15_witness (n := 1) le_rfl
  exact ⟨f, P, k, a, q, c, h1, h2, h3, h4, h5, by omega, h7, h8, fun j _ ↦ h9 j, h10, h11,
    fun hsm ↦ h11 hsm.isLogSmallError⟩

/-- Direct negation of the universal entire-function claim of Lemma 2.15 (`lem2.15`,
`main.tex:206`). -/
theorem not_lemma2_15_entire :
    ¬ ∀ (f : ℂ → ℂ) (P : ℂ[X]) (k : ℕ) (a q c : ℕ → ℂ),
      Differentiable ℂ f → IsTranscendental f → nevanlinnaOrder f = 0 →
      P ≠ 0 → 1 ≤ P.natDegree → 1 ≤ k →
      (∀ j ≤ k, a j ≠ 0 ∧ q j ≠ 0 ∧ c j ≠ 0) →
      ¬ (linearQShift k a q c f =ᶠ[codiscrete ℂ] 0) →
      IsLogSmallError f (fun r ↦
        characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r -
          ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r) := by
  intro hall
  obtain ⟨f, P, k, a, q, c, hf_diff, hf_tr, _, hf_ord, hP_ne, hP_deg, _, hk, hcoeff, hL_nz,
    hnot, _⟩ := erratum_lemma2_15_entire_counterexample
  exact hnot (hall f P k a q c hf_diff hf_tr hf_ord hP_ne hP_deg hk hcoeff hL_nz)

/-! ### Erratum 2: Theorem 2.3 Without `n > 2m + 1` (`main.tex:120-122`) -/

/-- Counterexample to the literal statement of Theorem 2.3 (`t3`, `main.tex:120-122`) when
`n ≤ 2 * m + 1`: taking `n = 2, m = 1`, `P = X ^ 2`, `q = -1`, `a = 1`, and a genuine
transcendental zero-order meromorphic `f`, `P(f(z))` and `P(f(q * z))` satisfy
`P(f(z)) + P(f(q * z)) = 2` off a discrete set, hence share `a = 1` and `⊤` CM, yet
`P(f(z)) ≢ P(f(q * z))`. -/
theorem erratum_theorem2_3_counterexample :
    ∃ (f : ℂ → ℂ) (P : ℂ[X]) (q a : ℂ),
      Meromorphic f ∧ IsTranscendental f ∧
      (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧ nevanlinnaOrder f = 0 ∧
      P ≠ 0 ∧ 1 ≤ P.natDegree ∧ P.natDegree = 2 ∧ distinctZeroCount P = 1 ∧
      q ≠ 0 ∧ a ≠ 0 ∧
      (¬ ∃ w : ℂ, (fun z ↦ P.eval (f z)) =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
      SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) a ∧
      SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) ⊤ ∧
      ¬ ((fun z ↦ P.eval (f z)) =ᶠ[codiscrete ℂ] fun z ↦ P.eval (f (q * z))) ∧
      ¬ (∀ z : ℂ, P.eval (f z) = P.eval (f (q * z))) := by
  let g : ℂ → ℂ := fun z ↦ z * jacobiZeroOrder 2 z
  let f : ℂ → ℂ := fun z ↦ (1 + 2 * g z - g z ^ 2) / (1 + g z ^ 2)
  let P : ℂ[X] := Polynomial.X ^ 2
  let q : ℂ := -1
  let a : ℂ := 1
  have hg_diff : Differentiable ℂ g := differentiable_id.mul (differentiable_jacobiZeroOrder 2)
  have hg_mero : Meromorphic g :=
    fun z ↦ ((hg_diff.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have hg_tr : IsTranscendental g := isTranscendental_id_mul_jacobiZeroOrder (by decide : 1 ≤ 2)
  have hg_nc : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w := hg_tr.not_eventuallyEq_codiscrete_const
  have hg_ord : nevanlinnaOrder g = 0 := nevanlinnaOrder_id_mul_jacobiZeroOrder 2
  have hg_odd : ∀ z : ℂ, g (-z) = -g z := fun z ↦ by
    dsimp only [g]
    rw [show -z = (-1 : ℂ) * z by ring, jacobiZeroOrder_mul_root (by norm_num : (-1 : ℂ) ^ 2 = 1)]
    ring
  let P₀ : ℂ[X] := 1 + 2 * Polynomial.X - Polynomial.X ^ 2
  let Q₀ : ℂ[X] := 1 + Polynomial.X ^ 2
  have hP₀_ne : P₀ ≠ 0 := fun h ↦ by
    have he := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [P₀] at he
  have hQ₀_ne : Q₀ ≠ 0 := fun h ↦ by
    have he := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [Q₀] at he
  have hcop : IsCoprime P₀ Q₀ :=
    ⟨Polynomial.C (1 / 4 : ℂ) * (1 - Polynomial.X),
      Polynomial.C (1 / 4 : ℂ) * (3 - Polynomial.X), by
      have h4 : (1 - Polynomial.X) * P₀ + (3 - Polynomial.X) * Q₀ = 4 := by
        simp only [P₀, Q₀]
        ring
      have hC4 : (4 : ℂ[X]) = Polynomial.C (4 : ℂ) := (map_ofNat Polynomial.C 4).symm
      calc Polynomial.C (1 / 4 : ℂ) * (1 - Polynomial.X) * P₀ +
              Polynomial.C (1 / 4 : ℂ) * (3 - Polynomial.X) * Q₀
          = Polynomial.C (1 / 4 : ℂ) * ((1 - Polynomial.X) * P₀ + (3 - Polynomial.X) * Q₀) := by
              ring
        _ = Polynomial.C (1 / 4 : ℂ) * Polynomial.C (4 : ℂ) := by rw [h4, hC4]
        _ = 1 := by rw [← Polynomial.C_mul]; norm_num⟩
  have hQ₀_deg : 2 ≤ Q₀.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero (p := Q₀) (n := 2) ?_
    simp [Q₀, Polynomial.coeff_one]
  have hf_eq_div : f = fun z ↦ P₀.eval (g z) / Q₀.eval (g z) := by
    ext z
    simp [f, P₀, Q₀]
  have hf_mero : Meromorphic f := by
    rw [hf_eq_div]
    exact meromorphic_polynomial_div_comp P₀ Q₀ hg_mero
  have hf_tr : IsTranscendental f := by
    have hO := isBigO_characteristic_polynomial_div_comp_sub_of_coprime hP₀_ne hQ₀_ne hcop
      hg_mero hg_nc
    obtain ⟨C, _, hC⟩ := hO.exists_pos
    have hd_ge : (2 : ℝ) ≤ max (P₀.natDegree : ℝ) (Q₀.natDegree : ℝ) :=
      le_max_of_le_right (by exact_mod_cast hQ₀_deg)
    have hlow : ∀ᶠ r : ℝ in atTop, characteristic g ⊤ r ≤ characteristic f ⊤ r := by
      have hTg_big := (tendsto_characteristic_top_atTop hg_mero hg_nc).eventually_ge_atTop C
      filter_upwards [eventually_ge_atTop (1 : ℝ), hTg_big, hC.bound] with r hr1 hTg hCr
      have h1 := (abs_le.mp (by
        simpa only [← hf_eq_div, Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] using hCr)).1
      have hTg_nn : 0 ≤ characteristic g ⊤ r := characteristic_nonneg hr1
      have hmul_le := mul_le_mul_of_nonneg_right hd_ge hTg_nn
      linarith
    rw [isTranscendental_def]
    refine ⟨hf_mero, ?_, ?_⟩
    · filter_upwards [((isTranscendental_def g).mp hg_tr).2.1, hlow] with r hTg hle
      linarith
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((isTranscendental_def g).mp hg_tr).2.2
        (by
          filter_upwards [eventually_ge_atTop (1 : ℝ),
            ((isTranscendental_def g).mp hg_tr).2.1, hlow] with r hr1 hTg hle
          exact div_nonneg (Real.log_nonneg hr1) (by linarith)) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        ((isTranscendental_def g).mp hg_tr).2.1, hlow] with r hr1 hTg hle
      exact div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hle
  have hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := hf_tr.not_eventuallyEq_codiscrete_const
  have hf_ord : nevanlinnaOrder f = 0 := by
    rw [hf_eq_div, nevanlinnaOrder_polynomial_div_comp hP₀_ne hQ₀_ne hcop
      (le_max_of_le_right (by omega : 1 ≤ Q₀.natDegree)) hg_mero
      (meromorphicOrderAt_polynomial_comp_ne_top hQ₀_ne hg_mero hg_nc), hg_ord]
  have hP_ne : P ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hP_zeros : distinctZeroCount P = 1 := by
    rw [distinctZeroCount_def, Polynomial.roots_X_pow]
    have hto : (2 • ({0} : Multiset ℂ)).toFinset = {0} := by
      ext x
      simp
    rw [hto, Finset.card_singleton]
  let M : ℂ → ℂ := fun z ↦ P.eval (f z)
  let Mq : ℂ → ℂ := fun z ↦ P.eval (f (q * z))
  have hM_mero : Meromorphic M := meromorphic_polynomial_comp P hf_mero
  have hMq_mero : Meromorphic Mq := by
    have hfq : Meromorphic (fun z ↦ f (q * z)) := by
      simpa only [add_zero] using
        ValueDistribution.meromorphic_qShift hf_mero (by norm_num : q ≠ 0) 0
    exact meromorphic_polynomial_comp P hfq
  have hM_nc : ¬ ∃ w : ℂ, M =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rintro ⟨w, hw⟩
    obtain ⟨C, _, hC⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP_ne hf_mero
    obtain ⟨r, hr1, hTf_big⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      ((tendsto_characteristic_top_atTop hf_mero hf_nc).eventually_gt_atTop
        ((Real.posLog ‖w‖ + C + 1) / 2))).exists
    have hM_const : characteristic M ⊤ r = Real.posLog ‖w‖ := by
      rw [characteristic_congr_codiscrete hw (by linarith), characteristic_const]
    have h1 := (abs_le.mp (hC r)).1
    rw [hP_deg] at h1
    push_cast at h1
    linarith
  have hcod_den : ∀ᶠ z : ℂ in codiscrete ℂ, 1 + g z ^ 2 ≠ 0 :=
    (Filter.eventually_iff.mpr
      (codiscrete_polynomial_comp_ne_zero hQ₀_ne hg_mero hg_nc)).mono fun z hz ↦ by
        simpa [Q₀] using hz
  have hsum_eq : ∀ z : ℂ, 1 + g z ^ 2 ≠ 0 → M z + Mq z = 2 := fun z hden ↦ by
    have hden' : 1 + g (q * z) ^ 2 ≠ 0 := by
      simpa only [q, neg_one_mul, hg_odd, neg_sq] using hden
    simp only [M, Mq, P, Polynomial.eval_pow, Polynomial.eval_X, f, q, neg_one_mul, hg_odd]
    field_simp [hden, hden']
    ring
  have hM_eq_sub : M =ᶠ[codiscrete ℂ] fun z ↦ 2 - Mq z :=
    hcod_den.mono fun z hz ↦ by linear_combination hsum_eq z hz
  have hshare_a : SharesValueCM M Mq a := by
    rw [sharesValueCM_iff]
    intro z
    rw [valueMultiplicity_congr_codiscrete hM_eq_sub a z, valueMultiplicity_coe,
      valueMultiplicity_coe]
    have hneg : (fun w ↦ (2 - Mq w) - a) = (-1 : ℂ) • fun w ↦ Mq w - a := by
      ext w
      simp only [a, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hneg, divisor_const_smul (by norm_num : (-1 : ℂ) ≠ 0)]
  have hshare_top : SharesValueCM M Mq ⊤ := by
    rw [sharesValueCM_iff]
    intro z
    rw [valueMultiplicity_congr_codiscrete hM_eq_sub ⊤ z]
    exact valueMultiplicity_const_sub_top hMq_mero 2 z
  have hne_cod : ¬ (M =ᶠ[codiscrete ℂ] Mq) := by
    intro hMMq
    have hzero : (fun z ↦ g z * (1 - g z) * (1 + g z)) =ᶠ[codiscrete ℂ] 0 := by
      filter_upwards [hcod_den, hMMq] with z hden hMz
      have hsum := hsum_eq z hden
      have hf2 : f z ^ 2 = 1 := by
        have hM1 : 2 * M z = 2 := by linear_combination hsum + hMz
        have hM_eq : M z = f z ^ 2 := by simp [M, P]
        rw [hM_eq] at hM1
        linear_combination hM1 / 2
      dsimp only [f] at hf2
      have hnum : (1 + 2 * g z - g z ^ 2) ^ 2 - (1 + g z ^ 2) ^ 2 = 0 := by
        field_simp [hden] at hf2
        linear_combination hf2
      have hfac : (1 + 2 * g z - g z ^ 2) ^ 2 - (1 + g z ^ 2) ^ 2 =
          4 * (g z * (1 - g z) * (1 + g z)) := by ring
      rw [hfac] at hnum
      exact (mul_eq_zero.mp hnum).resolve_left (by norm_num)
    have hall_zero : ∀ z : ℂ, g z * (1 - g z) * (1 + g z) = 0 := fun z ↦ by
      have hcont : Continuous fun w : ℂ ↦ g w * (1 - g w) * (1 + g w) := by
        have := hg_diff.continuous
        fun_prop
      have ht1 : Tendsto (fun w : ℂ ↦ g w * (1 - g w) * (1 + g w)) (𝓝[≠] z)
          (𝓝 (g z * (1 - g z) * (1 + g z))) :=
        hcont.continuousAt.continuousWithinAt.tendsto
      have hnhds : (fun w : ℂ ↦ g w * (1 - g w) * (1 + g w)) =ᶠ[𝓝[≠] z] 0 :=
        Filter.eventually_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hzero z)
      have ht2 : Tendsto (fun w : ℂ ↦ g w * (1 - g w) * (1 + g w)) (𝓝[≠] z) (𝓝 0) :=
        tendsto_const_nhds.congr' hnhds.symm
      exact tendsto_nhds_unique ht1 ht2
    have hg0_val : g 0 = 0 := by simp [g]
    have hg_nhds : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), g z = 0 := by
      have hball : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), g z ∈ Metric.ball (0 : ℂ) (1 / 2) :=
        (hg_diff.continuous.tendsto 0).eventually
          (by rw [hg0_val]; exact Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
      refine hball.mono fun z hz ↦ ?_
      have hz_norm : ‖g z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have h1 : 1 - g z ≠ 0 := fun h ↦ by
        have hgz : g z = 1 := (sub_eq_zero.mp h).symm
        rw [hgz, norm_one] at hz_norm
        norm_num at hz_norm
      have h2 : 1 + g z ≠ 0 := fun h ↦ by
        have hgz : g z = -1 := eq_neg_of_add_eq_zero_right h
        rw [hgz, norm_neg, norm_one] at hz_norm
        norm_num at hz_norm
      rcases mul_eq_zero.mp (hall_zero z) with h12 | h2'
      · exact (mul_eq_zero.mp h12).resolve_right h1
      · exact absurd h2' h2
    have hord_top : meromorphicOrderAt g 0 = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (nhdsWithin_le_nhds hg_nhds)
    have hg_cod0 : g =ᶠ[codiscrete ℂ] 0 :=
      (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hg_mero).mp ⟨0, hord_top⟩
    exact hg_nc ⟨0, hg_cod0⟩
  have hne_all : ¬ (∀ z : ℂ, P.eval (f z) = P.eval (f (q * z))) :=
    fun hall ↦ hne_cod (Eventually.of_forall hall)
  exact ⟨f, P, q, a, hf_mero, hf_tr, hf_nc, hf_ord, hP_ne, by omega, hP_deg, hP_zeros,
    by norm_num, by norm_num, hM_nc, hshare_a, hshare_top, hne_cod, hne_all⟩

/-- Direct negation of the literal universal statement of Theorem 2.3 (`t3`,
`main.tex:120-122`) without `n > 2 * m + 1`. -/
theorem not_theorem2_3 :
    ¬ ∀ (f : ℂ → ℂ) (P : ℂ[X]) (q a : ℂ),
      Meromorphic f → IsTranscendental f → nevanlinnaOrder f = 0 →
      P ≠ 0 → 1 ≤ P.natDegree → q ≠ 0 → a ≠ 0 →
      SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) a →
      SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) ⊤ →
      ∀ z : ℂ, P.eval (f z) = P.eval (f (q * z)) := by
  intro hall
  obtain ⟨f, P, q, a, hf_mero, hf_tr, _, hf_ord, hP_ne, hP_deg, _, _, hq, ha, _, hsh_a,
    hsh_top, _, hne_all⟩ := erratum_theorem2_3_counterexample
  exact hne_all (hall f P q a hf_mero hf_tr hf_ord hP_ne hP_deg hq ha hsh_a hsh_top)

/-! ### Erratum 3: Theorems 2.4 and 2.5 (`t ≠ -1` Clause, `main.tex:125-129`) -/

/-- Counterexample to the `t ≠ -1` clause of Theorem 2.4 (`t1`, `n ≥ 7`, weight `1`) and
Theorem 2.5 (`t2`, `n ≥ 6`, weight `2`) at `main.tex:125-129`: for every positive even `n`
(in particular `n = 6` and `n = 8`), `f(z) = z * jacobiZeroOrder 4 z` and `L_1(f, Δ)` with
`a = 1/2, 1/2`, `q = I, -I`, `c = 0, 0` satisfy `L_1(f, Δ) = -f`, so `f` and `L_1(f, Δ)` share
both `S₁ = rootSetTop a₀ n` and `S₂ = {⊤}` with every weight `w : ℕ∞`, yet no `t ≠ -1`
satisfies `t ^ n = 1` and `L_1(f, Δ) =ᶠ[codiscrete ℂ] t * f`. -/
theorem erratum_theorems2_4_and_2_5_counterexample {n : ℕ} (hn_even : Even n) (hn_pos : 1 ≤ n) :
    ∃ (f : ℂ → ℂ) (k : ℕ) (a q c : ℕ → ℂ) (a₀ : ℂ),
      Differentiable ℂ f ∧ IsTranscendental f ∧
      (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧ nevanlinnaOrder f = 0 ∧
      1 ≤ k ∧ (∀ j : ℕ, a j ≠ 0 ∧ q j ≠ 0) ∧
      (∑ j ∈ Finset.range (k + 1), a j) ≠ 0 ∧ a₀ ≠ 0 ∧
      IsTranscendental (linearQDiff k a q c f) ∧
      (¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
      (∀ w : ℕ∞, SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) w) ∧
      (∀ w : ℕ∞, SharesSetWithWeight f (linearQDiff k a q c f) inftySet w) ∧
      ¬ (∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧
          linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z) ∧
      ¬ (∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧
          ∀ z : ℂ, linearQDiff k a q c f z = t * f z) := by
  let f : ℂ → ℂ := fun z ↦ z * jacobiZeroOrder 4 z
  let k : ℕ := 1
  let a : ℕ → ℂ := fun _ ↦ (1 / 2 : ℂ)
  let q : ℕ → ℂ := fun j ↦ if j = 0 then Complex.I else -Complex.I
  let c : ℕ → ℂ := fun _ ↦ (0 : ℂ)
  let a₀ : ℂ := 1
  have hf_diff : Differentiable ℂ f := differentiable_id.mul (differentiable_jacobiZeroOrder 4)
  have hf_tr : IsTranscendental f := isTranscendental_id_mul_jacobiZeroOrder (by decide : 1 ≤ 4)
  have hf_mero : Meromorphic f := hf_tr.meromorphic
  have hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := hf_tr.not_eventuallyEq_codiscrete_const
  have hf_ord : nevanlinnaOrder f = 0 := nevanlinnaOrder_id_mul_jacobiZeroOrder 4
  have hcoeff : ∀ j : ℕ, a j ≠ 0 ∧ q j ≠ 0 := fun j ↦ by
    by_cases hj : j = 0 <;> simp [a, q, hj, Complex.I_ne_zero]
  have hasum : (∑ j ∈ Finset.range (k + 1), a j) ≠ 0 := by
    simp [k, a]
  have hL : linearQDiff k a q c f = fun z ↦ -f z := by
    ext z
    rw [linearQDiff_apply]
    simp only [k, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, qDiff_apply, a, q, c, ↓reduceIte, one_ne_zero, add_zero]
    have hI : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    have hnI : (-Complex.I) ^ 4 = 1 := by
      calc (-Complex.I) ^ 4 = Complex.I ^ 4 := by ring
        _ = 1 := hI
    have h1 : f (Complex.I * z) = Complex.I * f z := by
      dsimp only [f]
      rw [jacobiZeroOrder_mul_root hI]
      ring
    have h2 : f (-Complex.I * z) = -Complex.I * f z := by
      dsimp only [f]
      rw [jacobiZeroOrder_mul_root hnI]
      ring
    rw [h1, h2]
    ring
  have hL_tr : IsTranscendental (linearQDiff k a q c f) := by
    rw [hL]; exact isTranscendental_neg hf_tr
  have hL_nc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w :=
    hL_tr.not_eventuallyEq_codiscrete_const
  have hS1 : ∀ w : ℕ∞, SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) w := by
    intro w
    rw [hL]
    exact sharesSet_neg_self_S1 hf_mero hf_nc (by norm_num : a₀ ≠ 0) hn_even hn_pos w
  have hS2 : ∀ w : ℕ∞, SharesSetWithWeight f (linearQDiff k a q c f) inftySet w := by
    intro w
    rw [hL]
    exact sharesSet_neg_self_S2 w
  have hnot_cod :
      ¬ (∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧
          linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z) := by
    rintro ⟨t, _, ht_ne, ht_eq⟩
    rw [hL] at ht_eq
    have ht1 : t + 1 ≠ 0 := fun h ↦ ht_ne (eq_neg_of_add_eq_zero_left h)
    have hf0 : f =ᶠ[codiscrete ℂ] fun _ ↦ 0 := ht_eq.mono fun z hz ↦ by
      dsimp only at hz
      have hmul : (t + 1) * f z = 0 := by linear_combination -hz
      exact (mul_eq_zero.mp hmul).resolve_left ht1
    exact hf_nc ⟨0, hf0⟩
  have hnot_all :
      ¬ (∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧ ∀ z : ℂ, linearQDiff k a q c f z = t * f z) :=
    fun ⟨t, h1, h2, hall⟩ ↦ hnot_cod ⟨t, h1, h2, Eventually.of_forall hall⟩
  exact ⟨f, k, a, q, c, a₀, hf_diff, hf_tr, hf_nc, hf_ord, le_rfl, hcoeff, hasum,
    by norm_num, hL_tr, hL_nc, hS1, hS2, hnot_cod, hnot_all⟩

/-- Single-term (`k = 0`) counterexample to the `t ≠ -1` clause of Theorems 2.4 and 2.5
(`main.tex:125-129`) for every positive even `n`: `f(z) = z * jacobiZeroOrder 2 z` with
`a 0 = 1 / 2`, `q 0 = -1`, `c 0 = 0` yields `L_0(f, Δ) = -f`. -/
theorem erratum_theorems2_4_and_2_5_k0_counterexample {n : ℕ} (hn_even : Even n)
    (hn_pos : 1 ≤ n) :
    ∃ (f : ℂ → ℂ) (a q c : ℕ → ℂ) (a₀ : ℂ),
      Differentiable ℂ f ∧ IsTranscendental f ∧
      (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧ nevanlinnaOrder f = 0 ∧
      a 0 ≠ 0 ∧ q 0 ≠ 0 ∧ a₀ ≠ 0 ∧
      IsTranscendental (linearQDiff 0 a q c f) ∧
      (∀ w : ℕ∞, SharesSetWithWeight f (linearQDiff 0 a q c f) (rootSetTop a₀ n) w) ∧
      (∀ w : ℕ∞, SharesSetWithWeight f (linearQDiff 0 a q c f) inftySet w) ∧
      ¬ (∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧
          linearQDiff 0 a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z) := by
  let f : ℂ → ℂ := fun z ↦ z * jacobiZeroOrder 2 z
  let a : ℕ → ℂ := fun _ ↦ (1 / 2 : ℂ)
  let q : ℕ → ℂ := fun _ ↦ (-1 : ℂ)
  let c : ℕ → ℂ := fun _ ↦ (0 : ℂ)
  let a₀ : ℂ := 1
  have hf_diff : Differentiable ℂ f := differentiable_id.mul (differentiable_jacobiZeroOrder 2)
  have hf_tr : IsTranscendental f := isTranscendental_id_mul_jacobiZeroOrder (by decide : 1 ≤ 2)
  have hf_mero : Meromorphic f := hf_tr.meromorphic
  have hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := hf_tr.not_eventuallyEq_codiscrete_const
  have hf_ord : nevanlinnaOrder f = 0 := nevanlinnaOrder_id_mul_jacobiZeroOrder 2
  have hL : linearQDiff 0 a q c f = fun z ↦ -f z := by
    ext z
    rw [linearQDiff_apply]
    simp only [Nat.reduceAdd, Finset.sum_range_one, qDiff_apply, a, q, c, add_zero]
    have hodd : f (-1 * z) = -f z := by
      dsimp only [f]
      rw [jacobiZeroOrder_mul_root (by norm_num : (-1 : ℂ) ^ 2 = 1)]
      ring
    rw [hodd]
    ring
  refine ⟨f, a, q, c, a₀, hf_diff, hf_tr, hf_nc, hf_ord, by norm_num, by norm_num, by norm_num,
    by rw [hL]; exact isTranscendental_neg hf_tr,
    fun w ↦ by rw [hL]; exact sharesSet_neg_self_S1 hf_mero hf_nc (by norm_num) hn_even hn_pos w,
    fun w ↦ by rw [hL]; exact sharesSet_neg_self_S2 w, ?_⟩
  rintro ⟨t, _, ht_ne, ht_eq⟩
  rw [hL] at ht_eq
  have ht1 : t + 1 ≠ 0 := fun h ↦ ht_ne (eq_neg_of_add_eq_zero_left h)
  exact hf_nc ⟨0, ht_eq.mono fun z hz ↦ by
    dsimp only at hz
    exact (mul_eq_zero.mp (by linear_combination -hz : (t + 1) * f z = 0)).resolve_left ht1⟩

/-- Direct negation of the `t ≠ -1` conclusion of Theorem 2.4 (`t1`, `n ≥ 7`, weight `1`,
`main.tex:125-127`), witnessed at `n = 8`. -/
theorem not_theorem2_4 :
    ¬ ∀ (f : ℂ → ℂ) (k n : ℕ) (a q c : ℕ → ℂ) (a₀ : ℂ),
      7 ≤ n → Differentiable ℂ f → IsTranscendental f → nevanlinnaOrder f = 0 →
      1 ≤ k → (∀ j : ℕ, a j ≠ 0 ∧ q j ≠ 0) → a₀ ≠ 0 →
      SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 1 →
      SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0 →
      ∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧
        linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z := by
  intro hall
  obtain ⟨f, k, a, q, c, a₀, hf_diff, hf_tr, _, hf_ord, hk, hcoeff, _, ha₀, _, _,
    hS1, hS2, hnot_cod, _⟩ :=
    erratum_theorems2_4_and_2_5_counterexample (n := 8) (by decide) (by decide)
  exact hnot_cod
    (hall f k 8 a q c a₀ (by decide) hf_diff hf_tr hf_ord hk hcoeff ha₀ (hS1 1) (hS2 0))

/-- Direct negation of the `t ≠ -1` conclusion of Theorem 2.5 (`t2`, `n ≥ 6`, weight `2`,
`main.tex:128-129`), witnessed at its exact threshold `n = 6`. -/
theorem not_theorem2_5 :
    ¬ ∀ (f : ℂ → ℂ) (k n : ℕ) (a q c : ℕ → ℂ) (a₀ : ℂ),
      6 ≤ n → Differentiable ℂ f → IsTranscendental f → nevanlinnaOrder f = 0 →
      1 ≤ k → (∀ j : ℕ, a j ≠ 0 ∧ q j ≠ 0) → a₀ ≠ 0 →
      SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 2 →
      SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0 →
      ∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧
        linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z := by
  intro hall
  obtain ⟨f, k, a, q, c, a₀, hf_diff, hf_tr, _, hf_ord, hk, hcoeff, _, ha₀, _, _,
    hS1, hS2, hnot_cod, _⟩ :=
    erratum_theorems2_4_and_2_5_counterexample (n := 6) (by decide) (by decide)
  exact hnot_cod
    (hall f k 6 a q c a₀ (by decide) hf_diff hf_tr hf_ord hk hcoeff ha₀ (hS1 2) (hS2 0))

/-! ### Erratum 4: Constant-Shift Specialization (`main.tex:90`) -/

/-- Counterexample to `main.tex:90`: choosing `q j = q ^ j`, `c j = c`, and
`a j = (-1) ^ (k - j) * k.choose j` in `L_k(f, Δ)` does not reduce to `Δ_{q,c}^k f` unless
`c = 0` (`k ≥ 1`), witnessed here at `k = 1`, `q = 2`, `c = 1`, `f = id`. -/
theorem erratum_line90_specialization_counterexample :
    ∃ (f : ℂ → ℂ) (q c : ℂ),
      Differentiable ℂ f ∧ nevanlinnaOrder f = 0 ∧ q ≠ 0 ∧ c ≠ 0 ∧
      linearQDiff 1 (fun j ↦ (-1 : ℂ) ^ (1 - j) * (Nat.choose 1 j : ℂ)) (fun j ↦ q ^ j)
        (fun _ ↦ c) f ≠ iterQDiff q c 1 f := by
  refine ⟨id, 2, 1, differentiable_id, ?_, by norm_num, by norm_num, fun heq ↦ ?_⟩
  · have hid : (id : ℂ → ℂ) = Polynomial.X.eval := by ext z; simp
    rw [hid]
    exact nevanlinnaOrder_polynomial_eval Polynomial.X
  · have h0 := congrFun heq 0
    simp only [linearQDiff_apply, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, qDiff_apply, iterQDiff_one, id_eq] at h0
    norm_num at h0

/-! ### Erratum 5: General Lemma 2.10 Without Zero-Order Hypothesis (`main.tex:190-191`) -/

private lemma isTranscendental_of_characteristic_sub_le {f g : ℂ → ℂ}
    (hf : IsTranscendental f) (hg : Meromorphic g) (C : ℝ)
    (hbound : ∀ r : ℝ, characteristic f ⊤ r - C ≤ characteristic g ⊤ r) :
    IsTranscendental g := by
  have hlow : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ r / 2 ≤ characteristic g ⊤ r := by
    filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * C)] with r hr
    linarith [hbound r]
  rw [isTranscendental_def]
  refine ⟨hg, ?_, ?_⟩
  · filter_upwards [((isTranscendental_def f).mp hf).2.1, hlow] with r hTf hle
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((isTranscendental_def f).mp hf).2.2.const_mul 2)
      (by
        filter_upwards [eventually_ge_atTop (1 : ℝ),
          ((isTranscendental_def f).mp hf).2.1, hlow] with r hr1 hTf hle
        exact div_nonneg (Real.log_nonneg hr1) (by linarith)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      ((isTranscendental_def f).mp hf).2.1, hlow] with r hr1 hTf hle
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) hle).trans_eq
      (by field_simp [hTf.ne'])

/-- Order-1 entire counterexample to the literal general statement of Lemma 2.10 (`lem2.10`,
`main.tex:190-191`) without a zero-order hypothesis: `F(z) = -1 - 2 * exp(-z)` and
`G(z) = 2 + exp(z)` are transcendental entire functions of order `1` sharing `1` and `⊤` CM with
`yiAuxV F G = 0` everywhere, yet `F ≢ G`. -/
theorem erratum_lemma2_10_general_counterexample :
    ∃ F G : ℂ → ℂ,
      Differentiable ℂ F ∧ Differentiable ℂ G ∧
      IsTranscendental F ∧ IsTranscendental G ∧
      (¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
      (¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧
      nevanlinnaOrder F = 1 ∧ nevanlinnaOrder G = 1 ∧
      SharesValueIM F G ⊤ ∧ SharesValueCM F G ⊤ ∧ SharesValueCM F G 1 ∧
      (∀ z : ℂ, yiAuxV F G z = 0) ∧
      yiAuxV F G =ᶠ[codiscrete ℂ] 0 ∧
      ¬ (F =ᶠ[codiscrete ℂ] G) ∧ ¬ (∀ z : ℂ, F z = G z) := by
  let F : ℂ → ℂ := fun z ↦ -1 - 2 * Complex.exp (-z)
  let G : ℂ → ℂ := fun z ↦ 2 + Complex.exp z
  have hF_diff : Differentiable ℂ F :=
    (differentiable_const (-1 : ℂ)).sub
      ((differentiable_const (2 : ℂ)).mul (Complex.differentiable_exp.comp differentiable_neg))
  have hG_diff : Differentiable ℂ G :=
    (differentiable_const (2 : ℂ)).add Complex.differentiable_exp
  have hF_an : ∀ z : ℂ, AnalyticAt ℂ F z :=
    fun z ↦ (hF_diff.differentiableOn.analyticOnNhd isOpen_univ) z trivial
  have hG_an : ∀ z : ℂ, AnalyticAt ℂ G z :=
    fun z ↦ (hG_diff.differentiableOn.analyticOnNhd isOpen_univ) z trivial
  have hF_mero : Meromorphic F := fun z ↦ (hF_an z).meromorphicAt
  have hG_mero : Meromorphic G := fun z ↦ (hG_an z).meromorphicAt
  have hexp_tr : IsTranscendental Complex.exp := isTranscendental_exp
  have hexp_mero : Meromorphic Complex.exp := hexp_tr.meromorphic
  have hEneg_eq : (fun z : ℂ ↦ Complex.exp (-z)) = Complex.exp⁻¹ := by
    ext z
    exact Complex.exp_neg z
  have hEneg_mero : Meromorphic Complex.exp⁻¹ := hexp_mero.inv
  let PG : ℂ[X] := Polynomial.X + Polynomial.C 2
  have hPG_ne : PG ≠ 0 := Polynomial.X_add_C_ne_zero 2
  have hPG_deg : PG.natDegree = 1 := Polynomial.natDegree_X_add_C 2
  have hG_poly : G = fun z ↦ PG.eval (Complex.exp z) := by
    ext z
    simp [G, PG, add_comm]
  obtain ⟨CG, _, hCG⟩ := exists_abs_characteristic_polynomial_comp_sub_le hPG_ne hexp_mero
  have hG_tr : IsTranscendental G := by
    refine isTranscendental_of_characteristic_sub_le hexp_tr hG_mero CG fun r ↦ ?_
    have h1 := (abs_le.mp (hCG r)).1
    rw [← hG_poly, hPG_deg, Nat.cast_one, one_mul] at h1
    linarith
  let PF : ℂ[X] := Polynomial.C (-2 : ℂ) * Polynomial.X + Polynomial.C (-1 : ℂ)
  have hPF_deg : PF.natDegree = 1 := by
    dsimp only [PF]
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (by norm_num)]
  have hPF_ne : PF ≠ 0 := fun h ↦ by
    rw [h, Polynomial.natDegree_zero] at hPF_deg
    omega
  have hF_poly : F = fun z ↦ PF.eval (Complex.exp⁻¹ z) := by
    ext z
    have he : Complex.exp⁻¹ z = Complex.exp (-z) := (Complex.exp_neg z).symm
    simp only [F, PF, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, he]
    ring
  obtain ⟨CF, _, hCF⟩ := exists_abs_characteristic_polynomial_comp_sub_le hPF_ne hEneg_mero
  let Cinv : ℝ :=
    max |Real.log ‖Complex.exp 0‖| |Real.log ‖meromorphicTrailingCoeffAt Complex.exp 0‖|
  have hF_tr : IsTranscendental F := by
    refine isTranscendental_of_characteristic_sub_le hexp_tr hF_mero (CF + Cinv) fun r ↦ ?_
    have h1 := (abs_le.mp (hCF r)).1
    rw [← hF_poly, hPF_deg, Nat.cast_one, one_mul] at h1
    have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le hexp_mero (R := r))).2
    change characteristic Complex.exp ⊤ r - characteristic Complex.exp⁻¹ ⊤ r ≤ Cinv at h2
    linarith
  have hF_nc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w := hF_tr.not_eventuallyEq_codiscrete_const
  have hG_nc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w := hG_tr.not_eventuallyEq_codiscrete_const
  have hconst_ord : ∀ c : ℂ, nevanlinnaOrder (fun _ : ℂ ↦ c) = 0 := fun c ↦ by
    have hc : (fun _ : ℂ ↦ c) = (Polynomial.C c).eval := by ext z; simp
    rw [hc]
    exact nevanlinnaOrder_polynomial_eval (Polynomial.C c)
  have hG_ord : nevanlinnaOrder G = 1 := by
    have h1 : G = (fun _ : ℂ ↦ (2 : ℂ)) + Complex.exp := rfl
    have h2 : Complex.exp = G - fun _ : ℂ ↦ (2 : ℂ) := by ext z; simp [G]
    have hle : nevanlinnaOrder G ≤ 1 := by
      rw [h1]
      exact (nevanlinnaOrder_add_le (Meromorphic.const 2) hexp_mero).trans
        (by simp [hconst_ord 2, nevanlinnaOrder_cexp])
    have hge : 1 ≤ nevanlinnaOrder G := by
      calc (1 : ENNReal) = nevanlinnaOrder Complex.exp := nevanlinnaOrder_cexp.symm
        _ = nevanlinnaOrder (G - fun _ : ℂ ↦ (2 : ℂ)) := by rw [← h2]
        _ ≤ max (nevanlinnaOrder G) (nevanlinnaOrder (fun _ : ℂ ↦ (2 : ℂ))) :=
            nevanlinnaOrder_sub_le hG_mero (Meromorphic.const 2)
        _ = nevanlinnaOrder G := by simp [hconst_ord 2]
    exact le_antisymm hle hge
  have hF_ord : nevanlinnaOrder F = 1 := by
    have hEneg_ord : nevanlinnaOrder Complex.exp⁻¹ = 1 := by
      rw [nevanlinnaOrder_inv hexp_mero, nevanlinnaOrder_cexp]
    have h1 : F = (fun _ : ℂ ↦ (-1 : ℂ)) - fun z ↦ (2 : ℂ) * Complex.exp⁻¹ z := by
      ext z
      simp only [F, Pi.sub_apply, Pi.inv_apply, Complex.exp_neg]
    have h2 : Complex.exp⁻¹ = fun z ↦ (-1 / 2 : ℂ) * (F z - (-1 : ℂ)) := by
      ext z
      have he : Complex.exp⁻¹ z = Complex.exp (-z) := (Complex.exp_neg z).symm
      dsimp only [F]
      rw [he]
      ring
    have hmul_mero : Meromorphic (fun z ↦ (2 : ℂ) * Complex.exp⁻¹ z) :=
      (Meromorphic.const 2).mul hEneg_mero
    have hle : nevanlinnaOrder F ≤ 1 := by
      rw [h1]
      refine (nevanlinnaOrder_sub_le (Meromorphic.const (-1)) hmul_mero).trans ?_
      have hmul_le : nevanlinnaOrder (fun z ↦ (2 : ℂ) * Complex.exp⁻¹ z) ≤ 1 :=
        (nevanlinnaOrder_const_mul_le 2 hEneg_mero).trans hEneg_ord.le
      rw [hconst_ord (-1), max_le_iff]
      exact ⟨zero_le_one, hmul_le⟩
    have hge : 1 ≤ nevanlinnaOrder F := by
      have hFadd_mero : Meromorphic (fun z ↦ F z - (-1 : ℂ)) :=
        hF_mero.sub (Meromorphic.const (-1))
      calc (1 : ENNReal) = nevanlinnaOrder Complex.exp⁻¹ := hEneg_ord.symm
        _ = nevanlinnaOrder (fun z ↦ (-1 / 2 : ℂ) * (F z - (-1 : ℂ))) := by rw [← h2]
        _ ≤ nevanlinnaOrder (fun z ↦ F z - (-1 : ℂ)) :=
            nevanlinnaOrder_const_mul_le (-1 / 2) hFadd_mero
        _ ≤ max (nevanlinnaOrder F) (nevanlinnaOrder (fun _ : ℂ ↦ (-1 : ℂ))) :=
            nevanlinnaOrder_sub_le hF_mero (Meromorphic.const (-1))
        _ = nevanlinnaOrder F := by simp [hconst_ord (-1)]
    exact le_antisymm hle hge
  have htop_zero : ∀ {H : ℂ → ℂ}, Meromorphic H → (∀ z, AnalyticAt ℂ H z) →
      ∀ z : ℂ, valueMultiplicity H ⊤ z = 0 := by
    intro H hHm hH z
    rw [valueMultiplicity_top, hHm.meromorphicOn.divisor_apply (Set.mem_univ z)]
    have hnn : 0 ≤ (meromorphicOrderAt H z).untop₀ :=
      WithTop.untop₀_nonneg.mpr (hH z).meromorphicOrderAt_nonneg
    exact Int.toNat_of_nonpos (neg_nonpos.mpr hnn)
  have hF_top : ∀ z : ℂ, valueMultiplicity F ⊤ z = 0 := htop_zero hF_mero hF_an
  have hG_top : ∀ z : ℂ, valueMultiplicity G ⊤ z = 0 := htop_zero hG_mero hG_an
  have hshare_top_IM : SharesValueIM F G ⊤ :=
    (sharesValueIM_iff F G ⊤).mpr fun z ↦ by rw [hF_top z, hG_top z]
  have hshare_top_CM : SharesValueCM F G ⊤ :=
    (sharesValueCM_iff F G ⊤).mpr fun z ↦ by rw [hF_top z, hG_top z]
  have hexp_mul : ∀ z : ℂ, Complex.exp (-z) * Complex.exp z = 1 := fun z ↦ by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hFz : ∀ z : ℂ, F z = -Complex.exp (-z) * G z := fun z ↦ by
    dsimp only [F, G]
    calc -1 - 2 * Complex.exp (-z)
        = -(Complex.exp (-z) * Complex.exp z) - 2 * Complex.exp (-z) := by rw [hexp_mul z]
      _ = -Complex.exp (-z) * (2 + Complex.exp z) := by ring
  have hFz1 : ∀ z : ℂ, F z - 1 = -2 * Complex.exp (-z) * (G z - 1) := fun z ↦ by
    dsimp only [F, G]
    calc -1 - 2 * Complex.exp (-z) - 1
        = -2 * (Complex.exp (-z) * Complex.exp z) - 2 * Complex.exp (-z) := by
            rw [hexp_mul z]
            ring
      _ = -2 * Complex.exp (-z) * (2 + Complex.exp z - 1) := by ring
  have hshare_1_CM : SharesValueCM F G 1 := by
    let u : ℂ → ℂ := fun z ↦ -2 * Complex.exp (-z)
    have hu_diff : Differentiable ℂ u :=
      (differentiable_const (-2 : ℂ)).mul (Complex.differentiable_exp.comp differentiable_neg)
    have hu_an : ∀ z : ℂ, AnalyticAt ℂ u z :=
      fun z ↦ (hu_diff.differentiableOn.analyticOnNhd isOpen_univ) z trivial
    have hu_ne : ∀ z : ℂ, u z ≠ 0 :=
      fun z ↦ mul_ne_zero (by norm_num) (Complex.exp_ne_zero (-z))
    have hFG1 : (fun z ↦ F z - 1) = u * fun z ↦ G z - 1 := by
      ext z
      exact hFz1 z
    have hF1_mero : Meromorphic (fun z ↦ F z - 1) := hF_mero.sub (Meromorphic.const 1)
    have hG1_mero : Meromorphic (fun z ↦ G z - 1) := hG_mero.sub (Meromorphic.const 1)
    rw [sharesValueCM_iff]
    intro z
    change valueMultiplicity F ((1 : ℂ) : WithTop ℂ) z =
      valueMultiplicity G ((1 : ℂ) : WithTop ℂ) z
    rw [valueMultiplicity_coe, valueMultiplicity_coe,
      hF1_mero.meromorphicOn.divisor_apply (Set.mem_univ z),
      hG1_mero.meromorphicOn.divisor_apply (Set.mem_univ z),
      hFG1, meromorphicOrderAt_mul_of_ne_zero (hu_an z) (hu_ne z)]
  have hF_deriv : ∀ z : ℂ, deriv F z = 2 * Complex.exp (-z) := fun z ↦ by
    have h1 : deriv (fun w : ℂ ↦ Complex.exp (-w)) z = -Complex.exp (-z) := by
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (Complex.exp (-z) * -1) z :=
        (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
      rw [hd.deriv]
      ring
    calc deriv F z = -deriv (fun w : ℂ ↦ 2 * Complex.exp (-w)) z := deriv_const_sub (-1 : ℂ)
      _ = -(2 * deriv (fun w : ℂ ↦ Complex.exp (-w)) z) := by rw [deriv_const_mul_field]
      _ = 2 * Complex.exp (-z) := by rw [h1]; ring
  have hG_deriv : ∀ z : ℂ, deriv G z = Complex.exp z := fun z ↦ by
    calc deriv G z = deriv Complex.exp z := deriv_const_add (2 : ℂ)
      _ = Complex.exp z := congrFun Complex.deriv_exp z
  have hFG_prod : ∀ z : ℂ, F z * (F z - 1) = 2 * Complex.exp (-z) ^ 2 * (G z * (G z - 1)) :=
    fun z ↦ by
      rw [hFz1 z, hFz z]
      ring
  have hV_all : ∀ z : ℂ, yiAuxV F G z = 0 := fun z ↦ by
    rw [yiAuxV_def, hF_deriv z, hG_deriv z, hFG_prod z]
    set d : ℂ := G z * (G z - 1)
    by_cases h0 : d = 0
    · simp [h0]
    · have hexp_nz : Complex.exp (-z) ≠ 0 := Complex.exp_ne_zero (-z)
      have hd : 2 * Complex.exp (-z) ^ 2 * d ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hexp_nz)) h0
      rw [div_sub_div _ _ hd h0, div_eq_zero_iff]
      left
      have he := hexp_mul z
      calc 2 * Complex.exp (-z) * d - 2 * Complex.exp (-z) ^ 2 * d * Complex.exp z
          = 2 * Complex.exp (-z) * d * (1 - Complex.exp (-z) * Complex.exp z) := by ring
        _ = 0 := by rw [he, sub_self, mul_zero]
  have hV_cod : yiAuxV F G =ᶠ[codiscrete ℂ] 0 := Eventually.of_forall hV_all
  have hF0 : F 0 = -3 := by
    simp [F]
    norm_num
  have hG0 : G 0 = 3 := by
    simp [G]
    norm_num
  have hne_all : ¬ (∀ z : ℂ, F z = G z) := fun hall ↦ by
    have h0 := hall 0
    rw [hF0, hG0] at h0
    norm_num at h0
  have hne_cod : ¬ (F =ᶠ[codiscrete ℂ] G) := by
    intro hcod
    have hnhds : F =ᶠ[𝓝[≠] (0 : ℂ)] G := mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod 0
    have ht1 : Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 (F 0)) :=
      hF_diff.continuous.continuousAt.continuousWithinAt.tendsto
    have ht2 : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 (G 0)) :=
      hG_diff.continuous.continuousAt.continuousWithinAt.tendsto
    have h0 : F 0 = G 0 := tendsto_nhds_unique ht1 (ht2.congr' hnhds.symm)
    rw [hF0, hG0] at h0
    norm_num at h0
  exact ⟨F, G, hF_diff, hG_diff, hF_tr, hG_tr, hF_nc, hG_nc, hF_ord, hG_ord,
    hshare_top_IM, hshare_top_CM, hshare_1_CM, hV_all, hV_cod, hne_cod, hne_all⟩

/-- Direct negation of the literal general statement of Lemma 2.10 (`lem2.10`,
`main.tex:190-191`) without a zero-order hypothesis. -/
theorem not_lemma2_10_general :
    ¬ ∀ (F G : ℂ → ℂ),
      Differentiable ℂ F → Differentiable ℂ G →
      IsTranscendental F → IsTranscendental G →
      SharesValueCM F G 1 → SharesValueCM F G ⊤ →
      yiAuxV F G =ᶠ[codiscrete ℂ] 0 →
      F =ᶠ[codiscrete ℂ] G := by
  intro hall
  obtain ⟨F, G, hF_diff, hG_diff, hF_tr, hG_tr, _, _, _, _, _, htop_CM, h1_CM, _, hV_cod,
    hne_cod, _⟩ := erratum_lemma2_10_general_counterexample
  exact hne_cod (hall F G hF_diff hG_diff hF_tr hG_tr h1_CM htop_CM hV_cod)

end Papers.arxiv_2103_03630
