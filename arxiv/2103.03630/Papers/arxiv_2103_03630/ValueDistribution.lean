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

public import Papers.arxiv_2103_03630.ShiftLemmas

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.Counting
import PaperLib.Analysis.Nevanlinna.QShiftDivisor
import PaperLib.Analysis.Nevanlinna.RamifiedSecondMain
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.Order

/-!
# Value Distribution and Uniqueness Theorems for `arXiv:2103.03630`

Formalizes the value distribution and CM value-sharing uniqueness results of Haldar
(`arXiv:2103.03630v1`, `main.tex`).

## Main declarations

* `Papers.arxiv_2103_03630.theorem2_1_meromorphic` and
  `Papers.arxiv_2103_03630.theorem2_1_entire` (`\ref{t4}`, `main.tex:115-116, 217-220`):
  infinitely many zeros of `P(f) * L_k(f, E_q) - α` for zero-order transcendental meromorphic
  (`n > m + 3k + 4`) and entire (`n > m + k`) functions `f`.
* `Papers.arxiv_2103_03630.theorem2_2_meromorphic` and
  `Papers.arxiv_2103_03630.theorem2_2_entire` (`\ref{t5}`, `main.tex:117-118, 221-222`):
  infinitely many zeros of `P(f) * L_k(f, Δ) - α` for zero-order transcendental meromorphic
  (`n > m + 5k + 6`) and entire (`n > m + 2k + 2`) functions `f`.
* `Papers.arxiv_2103_03630.theorem2_3` and
  `Papers.arxiv_2103_03630.theorem2_3_of_differentiable` (`\ref{t3}`, `main.tex:120-122,
  224-227`): CM uniqueness `P(f(z)) = P(f(q * z))` under the sharp degree bound `2 * m + 1 < n`.
* `Papers.arxiv_2103_03630.remark2_2`, `Papers.arxiv_2103_03630.remark2_2_zeroSet_empty`,
  and `Papers.arxiv_2103_03630.remark2_2_finiteOrder_witness` (`\ref{r1.1a}`,
  `main.tex:133-135`): finite-order non-vanishing example `(exp z)^n * (exp (-n*z) - exp z) - 1 ≠ 0`
  and `theorem2_2_entire` sharpness check at `n = 4` (`nevanlinnaOrder Complex.exp = 1`).
* `Papers.arxiv_2103_03630.theorem2_1_nonvacuity`,
  `Papers.arxiv_2103_03630.theorem2_2_nonvacuity`, and
  `Papers.arxiv_2103_03630.theorem2_3_nonvacuity`: joint hypothesis satisfiability on
  `jacobiZeroOrder 2`.

## Source notes

* Theorem 2.3 (`\ref{t3}`, `main.tex:120-122`) omits the condition `n > 2m + 1` in its statement,
  though its proof (`main.tex:226`) explicitly appeals to `n > 2m + 1`; `theorem2_3` includes the
  sharp hypothesis `2 * distinctZeroCount P + 1 < P.natDegree` (see `Errata.lean` for the
  counterexample at `n = 2, m = 1`).
* In `main.tex:226`, the intermediate algebraic rearrangement of `(G_*(z) - 1)/(G_*(qz) - 1) = h`
  is misprinted; the faithful identity `G_*(z) - (1 - h) = h * G_*(qz)` with target `1 - h ≠ 0`
  yields the intended Second Main Theorem contradiction.
-/

public section

open Complex Filter Function Function.locallyFinsuppWithin MeromorphicOn Polynomial Set
  ValueDistribution
open scoped NNReal Topology

namespace Papers.arxiv_2103_03630

/-! ### Private Counting and Value-Distribution Helpers -/

section Helpers

private lemma differentiable_meromorphic {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f :=
  fun z ↦ ((hf.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt

private lemma differentiable_polynomial_comp (P : ℂ[X]) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (fun z ↦ P.eval (f z)) := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact Differentiable.fun_sum fun i _ ↦ (differentiable_const _).mul (hf.pow i)

private lemma meromorphicOrderAt_ne_top_of_not_eventually_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hne ((hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)

private lemma codiscrete_ne_zero_of_not_eventually_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦
    meromorphicOrderAt_ne_top_of_not_eventually_zero hf hne u

private lemma eventually_codiscrete_qShift {P : ℂ → Prop} {q : ℂ} (hq : q ≠ 0) (c : ℂ)
    (h : ∀ᶠ w in codiscrete ℂ, P w) : ∀ᶠ z in codiscrete ℂ, P (q * z + c) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ w in nhdsWithin (q * z + c) {q * z + c}ᶜ, P w := h (q * z + c)
  change ∀ᶠ w in nhdsWithin z {z}ᶜ, P (q * w + c)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  filter_upwards [(show ContinuousAt (fun w : ℂ ↦ q * w + c) z by fun_prop).preimage_mem_nhds
    hmem] with w hw hne
  exact hw fun heq ↦ hne (mul_left_cancel₀ hq (add_right_cancel heq))

private lemma not_const_qShift {f : ℂ → ℂ}
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    ¬ ∃ w : ℂ, qShift q c f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  refine hne ⟨w, (eventually_codiscrete_qShift (inv_ne_zero hq) (-q⁻¹ * c) hw).mono
    fun z hz ↦ ?_⟩
  rw [qShift_apply] at hz
  have hid : q * (q⁻¹ * z + -q⁻¹ * c) + c = z := by
    field_simp [hq]
    ring
  rwa [hid] at hz

private lemma not_const_polynomial_comp {P : ℂ[X]} (hP : 1 ≤ P.natDegree) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ¬ ∃ w : ℂ, (fun z ↦ P.eval (f z)) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  rintro ⟨w, hw⟩
  obtain ⟨CP, _, hCP⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP0 hf
  have hbd : ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ r ≤ (P.natDegree : ℝ)⁻¹ * (Real.posLog ‖w‖ + CP) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have h1 := (abs_le.mp (hCP r)).1
    rw [characteristic_congr_codiscrete hw (by linarith), characteristic_const] at h1
    have hdeg : (0 : ℝ) < (P.natDegree : ℝ) := by exact_mod_cast hP
    have h2 : (P.natDegree : ℝ) * characteristic f ⊤ r ≤ Real.posLog ‖w‖ + CP := by linarith
    exact (le_div_iff₀' hdeg).mpr h2 |>.trans (le_of_eq (div_eq_inv_mul _ _))
  obtain ⟨r, hr1, hr2⟩ :=
    (hbd.and ((tendsto_characteristic_top_atTop hf hne).eventually_gt_atTop
      ((P.natDegree : ℝ)⁻¹ * (Real.posLog ‖w‖ + CP)))).exists
  linarith

private lemma truncatedLogCounting_le_add_of_valueMultiplicity_le {f g h : ℂ → ℂ}
    {a b c : WithTop ℂ}
    (hle : ∀ z : ℂ, valueMultiplicity f a z ≤ valueMultiplicity g b z + valueMultiplicity h c z)
    {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting f a r ≤ truncatedLogCounting g b r + truncatedLogCounting h c r := by
  rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁,
    ← logCounting_valueDivisor_truncate₁, ← Pi.add_apply, ← map_add]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.truncate_apply]
  have h1 := natCast_valueMultiplicity f a z
  have h2 := natCast_valueMultiplicity g b z
  have h3 := natCast_valueMultiplicity h c z
  have hz := hle z
  omega

private lemma truncatedLogCounting_mul_top_le {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (f * g) ⊤ r ≤ truncatedLogCounting f ⊤ r + truncatedLogCounting g ⊤ r :=
  truncatedLogCounting_le_add_of_valueMultiplicity_le (fun z ↦ by
    simpa only [valueMultiplicity_top, ← poleMultiplicity_def] using
      poleMultiplicity_mul_le hf hg z) hr

private lemma truncatedLogCounting_mul_zero_le {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (f * g) 0 r ≤ truncatedLogCounting f 0 r + truncatedLogCounting g 0 r :=
  truncatedLogCounting_le_add_of_valueMultiplicity_le (fun z ↦ by
    have hinv : (f * g)⁻¹ = f⁻¹ * g⁻¹ := by ext w; simp [mul_inv_rev, mul_comm]
    have hm := poleMultiplicity_mul_le hf.inv hg.inv z
    rw [← hinv, poleMultiplicity_inv_eq_zeroMultiplicity, poleMultiplicity_inv_eq_zeroMultiplicity,
      poleMultiplicity_inv_eq_zeroMultiplicity] at hm
    simpa only [valueMultiplicity_zero, ← zeroMultiplicity_def] using hm) hr

private lemma truncatedLogCounting_div_top_le {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (fun z ↦ f z / g z) ⊤ r ≤
      truncatedLogCounting f ⊤ r + truncatedLogCounting g 0 r := by
  have hdiv : (fun z ↦ f z / g z) = f * g⁻¹ := by ext z; exact div_eq_mul_inv _ _
  rw [hdiv]
  refine (truncatedLogCounting_mul_top_le hf hg.inv hr).trans_eq ?_
  rw [truncatedLogCounting_inv]

private lemma truncatedLogCounting_div_zero_le {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (fun z ↦ f z / g z) 0 r ≤
      truncatedLogCounting f 0 r + truncatedLogCounting g ⊤ r :=
  truncatedLogCounting_le_add_of_valueMultiplicity_le (fun z ↦ by
    have hinv : (fun w ↦ f w / g w)⁻¹ = g * f⁻¹ := by
      ext w
      simp [div_eq_mul_inv]
    rw [← valueMultiplicity_inv_top, hinv]
    have hm := poleMultiplicity_mul_le hg hf.inv z
    rw [poleMultiplicity_inv_eq_zeroMultiplicity, add_comm] at hm
    simpa only [valueMultiplicity_top, valueMultiplicity_zero, ← poleMultiplicity_def,
      ← zeroMultiplicity_def] using hm) hr

private lemma poleMultiplicity_polynomial_comp_le_zero {P : ℂ[X]} {f : ℂ → ℂ}
    (hf : Meromorphic f) {z : ℂ} (hz : poleMultiplicity f z = 0) :
    poleMultiplicity (fun w ↦ P.eval (f w)) z = 0 := by
  have hpow : ∀ i : ℕ, poleMultiplicity (fun w ↦ f w ^ i) z = 0 := by
    intro i
    induction i with
    | zero => simp [poleMultiplicity_const]
    | succ i ih =>
      have hmul : (fun w ↦ f w ^ (i + 1)) = (fun w ↦ f w ^ i) * f := by
        ext w; simp [pow_succ]
      rw [hmul]
      have hle := poleMultiplicity_mul_le (fun w ↦ (hf w).pow i) hf z
      change poleMultiplicity ((fun w ↦ f w ^ i) * f) z ≤
        poleMultiplicity (fun w ↦ f w ^ i) z + poleMultiplicity f z at hle
      rw [ih, hz] at hle
      exact Nat.eq_zero_of_le_zero hle
  have heq : (fun w ↦ P.eval (f w)) = fun w ↦ ∑ i ∈ P.support, P.coeff i * f w ^ i := by
    ext w
    exact Polynomial.eval_eq_sum
  rw [heq]
  classical
  have hsum : ∀ s : Finset ℕ,
      poleMultiplicity (fun w ↦ ∑ i ∈ s, P.coeff i * f w ^ i) z = 0 := by
    intro s
    induction s using Finset.induction with
    | empty => simp [poleMultiplicity_const]
    | insert a s ha ih =>
      have hadd : (fun w ↦ ∑ i ∈ insert a s, P.coeff i * f w ^ i) =
          (fun w ↦ P.coeff a * f w ^ a) + fun w ↦ ∑ i ∈ s, P.coeff i * f w ^ i := by
        ext w; simp [Finset.sum_insert ha]
      rw [hadd]
      have hma : Meromorphic (fun w ↦ P.coeff a * f w ^ a) :=
        (Meromorphic.const _).mul fun w ↦ (hf w).pow a
      have hms : Meromorphic (fun w ↦ ∑ i ∈ s, P.coeff i * f w ^ i) :=
        Meromorphic.fun_sum fun i _ ↦ (Meromorphic.const _).mul fun w ↦ (hf w).pow i
      have hterm : poleMultiplicity (fun w ↦ P.coeff a * f w ^ a) z = 0 := by
        have hmul : (fun w ↦ P.coeff a * f w ^ a) =
            (fun _ ↦ P.coeff a) * f ^ a := rfl
        rw [hmul]
        have hle := poleMultiplicity_mul_le (Meromorphic.const (P.coeff a))
          (fun w ↦ (hf w).pow a) z
        have hp : poleMultiplicity (f ^ a) z = 0 := hpow a
        rw [poleMultiplicity_const, hp] at hle
        omega
      have hle := poleMultiplicity_add_le hma hms z
      omega
  exact hsum P.support

private lemma truncatedLogCounting_polynomial_comp_top_le (P : ℂ[X]) {f : ℂ → ℂ}
    (hf : Meromorphic f) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (fun z ↦ P.eval (f z)) ⊤ r ≤ truncatedLogCounting f ⊤ r := by
  rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [Function.locallyFinsuppWithin.truncate_apply]
  rw [← natCast_valueMultiplicity, ← natCast_valueMultiplicity]
  simp only [valueMultiplicity_top, ← poleMultiplicity_def]
  by_cases hfz : poleMultiplicity f z = 0
  · rw [poleMultiplicity_polynomial_comp_le_zero hf hfz, hfz]
  · have hpos : (1 : ℤ) ≤ (poleMultiplicity f z : ℤ) := by omega
    exact le_trans (min_le_right _ _) (le_min (by omega) le_rfl)

private lemma truncatedLogCounting_linearQShift_top_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting (linearQShift k a q c f) ⊤ r ≤
      ∑ j ∈ Finset.range (k + 1), truncatedLogCounting (qShift (q j) (c j) f) ⊤ r := by
  have hle_pt : ∀ n : ℕ, n ≤ k + 1 → ∀ z : ℂ,
      poleMultiplicity (fun w ↦ ∑ j ∈ Finset.range n, a j * qShift (q j) (c j) f w) z ≤
        ∑ j ∈ Finset.range n, poleMultiplicity (qShift (q j) (c j) f) z := by
    intro n hn z
    induction n with
    | zero => simp [poleMultiplicity_const]
    | succ n ih =>
      have hqn : q n ≠ 0 := hq n (by omega)
      have hadd : (fun w ↦ ∑ j ∈ Finset.range (n + 1), a j * qShift (q j) (c j) f w) =
          (fun w ↦ ∑ j ∈ Finset.range n, a j * qShift (q j) (c j) f w) +
            fun w ↦ a n * qShift (q n) (c n) f w := by
        ext w; simp [Finset.sum_range_succ]
      have hm1 : Meromorphic (fun w ↦ ∑ j ∈ Finset.range n, a j * qShift (q j) (c j) f w) :=
        Meromorphic.fun_sum fun j hj ↦ (Meromorphic.const _).mul
          (meromorphic_qShift hf (hq j (by have := Finset.mem_range.mp hj; omega)) (c j))
      have hm2 : Meromorphic (fun w ↦ a n * qShift (q n) (c n) f w) :=
        (Meromorphic.const _).mul (meromorphic_qShift hf hqn (c n))
      rw [hadd]
      have h1 := poleMultiplicity_add_le hm1 hm2 z
      have h2 := poleMultiplicity_mul_le (Meromorphic.const (a n))
        (meromorphic_qShift hf hqn (c n)) z
      rw [poleMultiplicity_const, zero_add] at h2
      rw [Finset.sum_range_succ]
      exact h1.trans (Nat.add_le_add (ih (by omega)) h2)
  rw [← logCounting_valueDivisor_truncate₁]
  simp_rw [← logCounting_valueDivisor_truncate₁]
  rw [show (∑ j ∈ Finset.range (k + 1),
      (valueDivisor (qShift (q j) (c j) f) ⊤).truncate₁.logCounting r) =
      (∑ j ∈ Finset.range (k + 1),
        (valueDivisor (qShift (q j) (c j) f) ⊤).truncate₁).logCounting r by
    rw [map_sum, Finset.sum_apply]]
  refine Function.locallyFinsuppWithin.logCounting_le (fun z ↦ ?_) hr
  simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
    Function.locallyFinsuppWithin.truncate_apply]
  have hpt : valueMultiplicity (linearQShift k a q c f) ⊤ z ≤
      ∑ j ∈ Finset.range (k + 1), valueMultiplicity (qShift (q j) (c j) f) ⊤ z := by
    simpa only [valueMultiplicity_top, ← poleMultiplicity_def, linearQShift_def] using
      hle_pt (k + 1) le_rfl z
  have hcast : (valueMultiplicity (linearQShift k a q c f) ⊤ z : ℤ) =
      valueDivisor (linearQShift k a q c f) ⊤ z := natCast_valueMultiplicity _ _ _
  have hcast_j : ∀ j ∈ Finset.range (k + 1),
      (valueMultiplicity (qShift (q j) (c j) f) ⊤ z : ℤ) =
        valueDivisor (qShift (q j) (c j) f) ⊤ z :=
    fun j _ ↦ natCast_valueMultiplicity _ _ _
  by_cases h0 : valueMultiplicity (linearQShift k a q c f) ⊤ z = 0
  · rw [← hcast, h0]
    simp only [Nat.cast_zero, min_eq_left zero_le_one]
    exact Finset.sum_nonneg fun j _ ↦ le_min (valueDivisor_nonneg _ _ z) zero_le_one
  · obtain ⟨j₀, hj₀, hpos⟩ : ∃ j ∈ Finset.range (k + 1),
        0 < valueMultiplicity (qShift (q j) (c j) f) ⊤ z := by
      by_contra hnone; push Not at hnone
      have hsum0 : ∑ j ∈ Finset.range (k + 1), valueMultiplicity (qShift (q j) (c j) f) ⊤ z = 0 :=
        Finset.sum_eq_zero fun j hj ↦ Nat.eq_zero_of_le_zero (hnone j hj)
      omega
    have hterm : (1 : ℤ) ≤
        min (valueDivisor (qShift (q j₀) (c j₀) f) ⊤ z) 1 := by
      rw [← hcast_j j₀ hj₀]
      exact le_min (by omega) le_rfl
    have hle_sum : min (valueDivisor (qShift (q j₀) (c j₀) f) ⊤ z) 1 ≤
        ∑ j ∈ Finset.range (k + 1), min (valueDivisor (qShift (q j) (c j) f) ⊤ z) 1 :=
      Finset.single_le_sum (fun j _ ↦ le_min (valueDivisor_nonneg _ _ z) zero_le_one) hj₀
    exact (min_le_right _ _).trans (hterm.trans hle_sum)

private lemma truncatedLogCounting_top_le_characteristic {f : ℂ → ℂ} {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting f ⊤ r ≤ characteristic f ⊤ r := by
  have h1 := truncatedLogCounting_le (f := f) (a := ⊤) hr
  have hp : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
  have hchar : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
  linarith

private lemma exists_const_truncatedLogCounting_zero_le_characteristic {f : ℂ → ℂ}
    (hf : Meromorphic f) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → truncatedLogCounting f 0 r ≤ characteristic f ⊤ r + C := by
  set C : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  refine ⟨C, (abs_nonneg _).trans (le_max_left _ _), fun r hr1 ↦ ?_⟩
  have h1 := truncatedLogCounting_le (f := f) (a := (0 : WithTop ℂ)) hr1
  have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1
  have hp : 0 ≤ proximity f⁻¹ ⊤ r := proximity_nonneg (f := f⁻¹) (a := ⊤) r
  have hchar : characteristic f⁻¹ ⊤ r = proximity f⁻¹ ⊤ r + logCounting f 0 r := by
    rw [← logCounting_inv]; rfl
  dsimp only [C]
  linarith

private lemma isLogSmallError_truncatedLogCounting_zero_of_finite {f g : ℂ → ℂ}
    (hf : IsTranscendental f) (hfin : {z : ℂ | 0 < valueMultiplicity g 0 z}.Finite) :
    IsLogSmallError f (fun r ↦ truncatedLogCounting g 0 r) := by
  have hfin_pole : {z : ℂ | 0 < poleMultiplicity g⁻¹ z}.Finite := by
    convert hfin using 2 with z
    simp only [poleMultiplicity_inv_eq_zeroMultiplicity, zeroMultiplicity_def,
      valueMultiplicity_zero]
  obtain ⟨C, hC0, hC⟩ := unintegratedCounting_bdd_of_finite hfin_pole
  set C₀ : ℝ := logCounting g 0 1
  have hS_log : IsLogSmallError f (fun r ↦ C * Real.log r + C₀) :=
    ((IsLogSmallError.of_isBigO_log hf (Asymptotics.isBigO_refl _ _)).const_mul C).add
      (IsLogSmallError.of_const_of_not_const hf.meromorphic
        hf.not_eventuallyEq_codiscrete_const C₀)
  refine IsLogSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_) hS_log
  have hnn : 0 ≤ truncatedLogCounting g 0 r := truncatedLogCounting_nonneg hr1
  have hle1 : truncatedLogCounting g 0 r ≤ logCounting g 0 r := truncatedLogCounting_le hr1
  have hle2 := logCounting_sub_le_unintegratedCounting_mul_log_div g⁻¹ zero_lt_one hr1
  rw [logCounting_inv, div_one] at hle2
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hmul : unintegratedCounting g⁻¹ r * Real.log r ≤ C * Real.log r :=
    mul_le_mul_of_nonneg_right (hC r) hlog_nn
  have hC₀_nn : 0 ≤ C₀ := logCounting_nonneg le_rfl
  have hbd : truncatedLogCounting g 0 r ≤ C * Real.log r + C₀ := by
    dsimp only [C₀]; linarith
  rw [abs_of_nonneg hnn, abs_of_nonneg (add_nonneg (mul_nonneg hC0 hlog_nn) hC₀_nn)]
  exact hbd

private lemma exists_characteristic_linearQShift_entire_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      characteristic (linearQShift k a q c f) ⊤ r ≤ characteristic f ⊤ r + S r := by
  have hf_m := differentiable_meromorphic hf
  have hLd := differentiable_linearQShift hf k a q c
  have hprox := proximity_linearQShift_div_isLogSmallError hf_m hne hord k a q c hq
  refine ⟨fun r ↦ proximity (fun z ↦ linearQShift k a q c f z / f z) ⊤ r, hprox, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hf_ne := codiscrete_ne_zero_of_not_eventually_zero hf_m (fun h0 ↦ hne ⟨0, h0⟩)
  have hfac : linearQShift k a q c f =ᶠ[codiscrete ℂ]
      (fun z ↦ linearQShift k a q c f z / f z) * f :=
    hf_ne.mono fun z hz ↦ by simp only [Pi.mul_apply]; field_simp [hz]
  rw [characteristic_top_eq_proximity_of_differentiable hLd r,
    characteristic_top_eq_proximity_of_differentiable hf r,
    proximity_congr_codiscrete hfac (by linarith)]
  have hm := proximity_mul_top_le ((meromorphic_linearQShift hf_m k a q c hq).div hf_m) hf_m r
  change proximity ((fun z ↦ linearQShift k a q c f z / f z) * f) ⊤ r ≤
    proximity (fun z ↦ linearQShift k a q c f z / f z) ⊤ r + proximity f ⊤ r at hm
  linarith

private lemma exists_characteristic_linearQDiff_entire_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      characteristic (linearQDiff k a q c f) ⊤ r ≤ characteristic f ⊤ r + S r := by
  have hf_m := differentiable_meromorphic hf
  have hLd := differentiable_linearQDiff hf k a q c
  have hprox := proximity_linearQDiff_div_isLogSmallError hf_m hord k a q c hq
  refine ⟨fun r ↦ proximity (fun z ↦ linearQDiff k a q c f z / f z) ⊤ r, hprox, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hf_ne := codiscrete_ne_zero_of_not_eventually_zero hf_m (fun h0 ↦ hne ⟨0, h0⟩)
  have hfac : linearQDiff k a q c f =ᶠ[codiscrete ℂ]
      (fun z ↦ linearQDiff k a q c f z / f z) * f :=
    hf_ne.mono fun z hz ↦ by simp only [Pi.mul_apply]; field_simp [hz]
  rw [characteristic_top_eq_proximity_of_differentiable hLd r,
    characteristic_top_eq_proximity_of_differentiable hf r,
    proximity_congr_codiscrete hfac (by linarith)]
  have hm := proximity_mul_top_le ((meromorphic_linearQDiff hf_m k a q c hq).div hf_m) hf_m r
  change proximity ((fun z ↦ linearQDiff k a q c f z / f z) * f) ⊤ r ≤
    proximity (fun z ↦ linearQDiff k a q c f z / f z) ⊤ r + proximity f ⊤ r at hm
  linarith

private lemma infinite_zeros_of_moving_target {f F α : ℂ → ℂ} (hf : IsTranscendental f)
    (hFm : Meromorphic F) (hα_ne : ¬ (α =ᶠ[codiscrete ℂ] 0))
    (hα_sm : ValueDistribution.IsSmallFunction f α) {c_lo c_hi c_N : ℝ} (hc_lo : 1 ≤ c_lo)
    (hc_N : c_N < c_lo)
    (hT_lo : ∃ S₁ : ℝ → ℝ, IsLogSmallError f S₁ ∧ ∀ᶠ r in atTop,
      c_lo * characteristic f ⊤ r + S₁ r ≤ characteristic F ⊤ r)
    (hT_hi : ∃ S₂ : ℝ → ℝ, IsLogSmallError f S₂ ∧ ∀ᶠ r in atTop,
      characteristic F ⊤ r ≤ c_hi * characteristic f ⊤ r + S₂ r)
    (hN_hi : ∃ S₃ : ℝ → ℝ, IsLogSmallError f S₃ ∧ ∀ᶠ r in atTop,
      truncatedLogCounting F ⊤ r + truncatedLogCounting F 0 r ≤
        c_N * characteristic f ⊤ r + S₃ r) :
    {z : ℂ | 0 < valueMultiplicity (fun w ↦ F w - α w) 0 z}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hfm : Meromorphic f := hf.meromorphic
  have hαm : Meromorphic α := hα_sm.meromorphic
  have hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := hf.not_eventuallyEq_codiscrete_const
  have hα_err : IsLogSmallError f (characteristic α ⊤) :=
    (isLogSmallFunction_def f α).mp (isLogSmallFunction_of_isSmallFunction hα_sm)
  obtain ⟨S₁, hS₁, hlo⟩ := hT_lo
  obtain ⟨S₂, hS₂, hhi⟩ := hT_hi
  obtain ⟨S₃, hS₃, hN⟩ := hN_hi
  let H : ℂ → ℂ := fun z ↦ F z / α z
  have hHm : Meromorphic H := hFm.div hαm
  have hα_ne0 := codiscrete_ne_zero_of_not_eventually_zero hαm hα_ne
  have hH_nc : ¬ ∃ w : ℂ, H =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rintro ⟨w, hw⟩
    have hFw : F =ᶠ[codiscrete ℂ] fun z ↦ w * α z :=
      (hw.and hα_ne0).mono fun z ⟨hHz, hαz⟩ ↦ by
        dsimp only [H] at hHz
        exact (div_eq_iff hαz).mp hHz
    have hS_bd : IsLogSmallError f (fun r ↦ Real.posLog ‖w‖ + characteristic α ⊤ r - S₁ r) :=
      ((IsLogSmallError.of_const_of_not_const hfm hne (Real.posLog ‖w‖)).add hα_err).sub hS₁
    have hchar_le : ∀ᶠ r in atTop,
        characteristic f ⊤ r ≤ Real.posLog ‖w‖ + characteristic α ⊤ r - S₁ r := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hlo] with r hr1 hr_lo
      have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
      have hF_le : characteristic F ⊤ r ≤ Real.posLog ‖w‖ + characteristic α ⊤ r := by
        rw [characteristic_congr_codiscrete hFw (by linarith)]
        have hmul := characteristic_mul_top_le_add (Meromorphic.const w) hαm hr1
        have hc : characteristic (fun _ ↦ w) ⊤ r = Real.posLog ‖w‖ :=
          congrFun characteristic_const r
        change characteristic (fun z ↦ w * α z) ⊤ r ≤
          characteristic (fun _ ↦ w) ⊤ r + characteristic α ⊤ r at hmul
        rw [hc] at hmul
        exact hmul
      have hc1 : characteristic f ⊤ r ≤ c_lo * characteristic f ⊤ r :=
        le_mul_of_one_le_left hTf_nn hc_lo
      linarith
    have hcontra : IsLogSmallError f (characteristic f ⊤) :=
      IsLogSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).and hchar_le |>.mono
        fun r ⟨hr1, hr_le⟩ ↦ by
          have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
          rw [abs_of_nonneg hTf_nn]
          exact hr_le.trans (le_abs_self _)) hS_bd
    exact not_isLogSmallError_characteristic_of_not_const hfm hne hcontra
  have hα_inv_sm : IsLogSmallError f (characteristic α⁻¹ ⊤) :=
    (isLogSmallFunction_of_isSmallFunction hα_sm).isLogSmallError_characteristic_inv hfm hne hαm
  have hH_le : ∀ᶠ r in atTop,
      characteristic H ⊤ r ≤ c_hi * characteristic f ⊤ r + (S₂ r + characteristic α⁻¹ ⊤ r) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hhi] with r hr1 hr_hi
    have hH_eq : H = F * α⁻¹ := by ext z; exact div_eq_mul_inv _ _
    have hmul : characteristic H ⊤ r ≤ characteristic F ⊤ r + characteristic α⁻¹ ⊤ r := by
      rw [hH_eq]
      exact characteristic_mul_top_le_add hFm hαm.inv hr1
    linarith
  obtain ⟨S_H, hS_H, hSMT⟩ :=
    ramified_second_main_theorem hHm hH_nc ({0, 1} : Finset ℂ) (by simp)
  have hS_H_f : IsLogSmallError f S_H :=
    isLogSmallError_of_characteristic_le hasZeroLogarithmicDensity_empty (hS₂.add hα_inv_sm)
      (hH_le.mono fun _ h _ ↦ h) hS_H.isLogSmallError
  obtain ⟨Cα, hCα0, hCα⟩ := exists_const_truncatedLogCounting_zero_le_characteristic hαm
  have hfin_sm : IsLogSmallError f (fun r ↦ truncatedLogCounting (fun z ↦ F z - α z) 0 r) :=
    isLogSmallError_truncatedLogCounting_zero_of_finite hf hfin
  let S_tot : ℝ → ℝ := fun r ↦
    4 * characteristic α ⊤ r + Cα +
      truncatedLogCounting (fun z ↦ F z - α z) 0 r + S_H r + S₃ r - S₁ r
  have hS_tot : IsLogSmallError f S_tot :=
    (((((hα_err.const_mul 4).add
      (IsLogSmallError.of_const_of_not_const hfm hne Cα)).add hfin_sm).add hS_H_f).add
      hS₃).sub hS₁
  have hdiff_pos : 0 < c_lo - c_N := sub_pos.mpr hc_N
  have hbound : ∀ᶠ r in atTop, (c_lo - c_N) * characteristic f ⊤ r ≤ S_tot r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlo, hN, hSMT] with r hr1 hr_lo hr_N hr_SMT
    have hcard : (({0, 1} : Finset ℂ).card : ℝ) = 2 := by
      rw [Finset.card_pair zero_ne_one]; norm_num
    rw [hcard, Finset.sum_pair zero_ne_one] at hr_SMT
    simp only [WithTop.coe_zero, WithTop.coe_one] at hr_SMT
    have hram : 0 ≤ ramificationTruncatedLogCounting H {0, 1} r :=
      ramificationTruncatedLogCounting_nonneg H {0, 1} hr1
    have hF_fac : F =ᶠ[codiscrete ℂ] H * α :=
      hα_ne0.mono fun z hz ↦ by simp only [H, Pi.mul_apply]; field_simp [hz]
    have hF_le_H : characteristic F ⊤ r ≤ characteristic H ⊤ r + characteristic α ⊤ r := by
      rw [characteristic_congr_codiscrete hF_fac (by linarith)]
      exact characteristic_mul_top_le_add hHm hαm hr1
    have hH_top : truncatedLogCounting H ⊤ r ≤
        truncatedLogCounting F ⊤ r + characteristic α ⊤ r + Cα := by
      have h1 := truncatedLogCounting_div_top_le hFm hαm hr1
      have h2 := hCα r hr1
      linarith
    have hH_zero : truncatedLogCounting H 0 r ≤
        truncatedLogCounting F 0 r + characteristic α ⊤ r := by
      have h1 := truncatedLogCounting_div_zero_le hFm hαm hr1
      have h2 := truncatedLogCounting_top_le_characteristic (f := α) hr1
      linarith
    have hH_one : truncatedLogCounting H 1 r ≤
        truncatedLogCounting (fun z ↦ F z - α z) 0 r + characteristic α ⊤ r := by
      have h1_eq : truncatedLogCounting H (1 : WithTop ℂ) r =
          truncatedLogCounting (fun z ↦ H z - 1) 0 r := by
        rw [← WithTop.coe_one, ← logCounting_valueDivisor_truncate₁,
          ← logCounting_valueDivisor_truncate₁, valueDivisor_coe, valueDivisor_zero]
      have hsub_eq : (fun z ↦ H z - 1) =ᶠ[codiscrete ℂ] fun z ↦ (F z - α z) / α z :=
        hα_ne0.mono fun z hz ↦ by dsimp only [H]; field_simp [hz]
      rw [h1_eq, truncatedLogCounting_congr_codiscrete hsub_eq]
      have h1 := truncatedLogCounting_div_zero_le (hFm.fun_sub hαm) hαm hr1
      have h2 := truncatedLogCounting_top_le_characteristic (f := α) hr1
      linarith
    dsimp only [S_tot]
    linarith
  have hcontra : IsLogSmallError f (characteristic f ⊤) := by
    refine IsLogSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).and hbound |>.mono
      fun r ⟨hr1, hr_bd⟩ ↦ ?_) (hS_tot.const_mul (c_lo - c_N)⁻¹)
    have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
    rw [abs_of_nonneg hTf_nn]
    have hmul := mul_le_mul_of_nonneg_left hr_bd (inv_nonneg.mpr hdiff_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hdiff_pos.ne', one_mul] at hmul
    exact hmul.trans (le_abs_self _)
  exact not_isLogSmallError_characteristic_of_not_const hfm hne hcontra

end Helpers

/-! ### Value Distribution Theorems (Theorems 2.1–2.2) -/

section ValueDistributionTheorems

/-- Value distribution for `P(f) * L_k(f, E_q) - α` when `f` is zero-order transcendental
meromorphic and `P.natDegree > distinctZeroCount P + 3 * k + 4`. -/
theorem theorem2_1_meromorphic {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hord : nevanlinnaOrder f = 0) {k : ℕ} {a q c : ℕ → ℂ} (hq : ∀ j ≤ k, q j ≠ 0)
    (hL : ¬ (linearQShift k a q c f =ᶠ[codiscrete ℂ] 0)) {P : ℂ[X]} (hP : P ≠ 0)
    (hn : distinctZeroCount P + 3 * k + 4 < P.natDegree) {α : ℂ → ℂ}
    (hα_ne : ¬ (α =ᶠ[codiscrete ℂ] 0)) (hα_small : ValueDistribution.IsSmallFunction f α) :
    {z : ℂ |
      0 < valueMultiplicity (fun w ↦ P.eval (f w) * linearQShift k a q c f w - α w) 0 z}.Infinite
    := by
  have hfm := hf.meromorphic
  have hne := hf.not_eventuallyEq_codiscrete_const
  have hLm := meromorphic_linearQShift hfm k a q c hq
  have hFm : Meromorphic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) :=
    (meromorphic_polynomial_comp P hfm).mul hLm
  obtain ⟨S₁, S₂, hS₁, hS₂, hbd⟩ := lemma2_15_meromorphic hP hfm hne hord hq hL
  obtain ⟨CP, hCP0, hCP⟩ := exists_truncatedLogCounting_polynomial_comp_zero_le hP hfm hne
  obtain ⟨CL, hCL0, hCL⟩ := exists_const_truncatedLogCounting_zero_le_characteristic hLm
  obtain ⟨S_L, hS_L, hTL⟩ := characteristic_linearQShift_le hfm hne hord k a q c hq
  have hN_sum_q : IsLogSmallError f (fun r ↦ ∑ j ∈ Finset.range (k + 1),
      (truncatedLogCounting (qShift (q j) (c j) f) ⊤ r - truncatedLogCounting f ⊤ r)) :=
    IsLogSmallError.sum (Finset.range (k + 1)) fun j hj ↦
      lemma2_2_truncatedLogCounting_top hfm hord
        (hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (c j)
  let S₃ : ℝ → ℝ := fun r ↦
    (∑ j ∈ Finset.range (k + 1),
      (truncatedLogCounting (qShift (q j) (c j) f) ⊤ r - truncatedLogCounting f ⊤ r)) +
      CP + CL + S_L r
  have hS₃ : IsLogSmallError f S₃ :=
    ((hN_sum_q.add (IsLogSmallError.of_const_of_not_const hfm hne (CP + CL))).add
      hS_L).congr_eventually (Eventually.of_forall fun r ↦ by dsimp only [S₃]; ring)
  have hN_hi : ∀ᶠ r in atTop,
      truncatedLogCounting (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r +
        truncatedLogCounting (fun z ↦ P.eval (f z) * linearQShift k a q c f z) 0 r ≤
      ((distinctZeroCount P : ℝ) + 2 * (k : ℝ) + 3) * characteristic f ⊤ r + S₃ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hTL] with r hr1 hr_TL
    have hF_top : truncatedLogCounting (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r ≤
        truncatedLogCounting (fun z ↦ P.eval (f z)) ⊤ r +
          truncatedLogCounting (linearQShift k a q c f) ⊤ r :=
      truncatedLogCounting_mul_top_le (meromorphic_polynomial_comp P hfm) hLm hr1
    have hP_top := truncatedLogCounting_polynomial_comp_top_le P hfm hr1
    have hL_top := truncatedLogCounting_linearQShift_top_le hfm k a q c hq hr1
    have hL_top_f :
        ∑ j ∈ Finset.range (k + 1), truncatedLogCounting (qShift (q j) (c j) f) ⊤ r ≤
          ((k + 1 : ℕ) : ℝ) * characteristic f ⊤ r +
            ∑ j ∈ Finset.range (k + 1),
              (truncatedLogCounting (qShift (q j) (c j) f) ⊤ r - truncatedLogCounting f ⊤ r) := by
      have hrew : ∑ j ∈ Finset.range (k + 1), truncatedLogCounting (qShift (q j) (c j) f) ⊤ r =
          ((k + 1 : ℕ) : ℝ) * truncatedLogCounting f ⊤ r +
            ∑ j ∈ Finset.range (k + 1),
              (truncatedLogCounting (qShift (q j) (c j) f) ⊤ r - truncatedLogCounting f ⊤ r) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [hrew]
      have hf_top := truncatedLogCounting_top_le_characteristic (f := f) hr1
      have hmul : ((k + 1 : ℕ) : ℝ) * truncatedLogCounting f ⊤ r ≤
          ((k + 1 : ℕ) : ℝ) * characteristic f ⊤ r :=
        mul_le_mul_of_nonneg_left hf_top (Nat.cast_nonneg _)
      linarith
    have hF_zero : truncatedLogCounting (fun z ↦ P.eval (f z) * linearQShift k a q c f z) 0 r ≤
        truncatedLogCounting (fun z ↦ P.eval (f z)) 0 r +
          truncatedLogCounting (linearQShift k a q c f) 0 r :=
      truncatedLogCounting_mul_zero_le (meromorphic_polynomial_comp P hfm) hLm hr1
    have hP_zero := hCP r hr1
    have hL_zero := hCL r hr1
    have hf_top := truncatedLogCounting_top_le_characteristic (f := f) hr1
    have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast1] at hL_top_f hr_TL
    dsimp only [S₃]
    linarith
  have hc_lo : (1 : ℝ) ≤ (P.natDegree : ℝ) - (k : ℝ) - 1 := by
    have : distinctZeroCount P + 3 * k + 5 ≤ P.natDegree := hn
    have hle : 3 * k + 5 ≤ P.natDegree := le_trans (by omega) this
    have : (3 * k + 5 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hle
    linarith
  have hc_N : (distinctZeroCount P : ℝ) + 2 * (k : ℝ) + 3 < (P.natDegree : ℝ) - (k : ℝ) - 1 := by
    have : (distinctZeroCount P : ℝ) + 3 * (k : ℝ) + 4 < (P.natDegree : ℝ) := by
      exact_mod_cast hn
    linarith
  exact infinite_zeros_of_moving_target hf hFm hα_ne hα_small hc_lo hc_N
    ⟨S₁, hS₁, hbd.mono fun _ h ↦ h.1⟩ ⟨S₂, hS₂, hbd.mono fun _ h ↦ h.2⟩ ⟨S₃, hS₃, hN_hi⟩

/-- Value distribution for `P(f) * L_k(f, E_q) - α` when `f` is zero-order transcendental
entire and `P.natDegree > distinctZeroCount P + k`. -/
theorem theorem2_1_entire {f : ℂ → ℂ} (hf : IsTranscendental f) (hf_diff : Differentiable ℂ f)
    (hord : nevanlinnaOrder f = 0) {k : ℕ} {a q c : ℕ → ℂ} (hq : ∀ j ≤ k, q j ≠ 0)
    (hL : ¬ (linearQShift k a q c f =ᶠ[codiscrete ℂ] 0)) {P : ℂ[X]} (hP : P ≠ 0)
    (hn : distinctZeroCount P + k < P.natDegree) {α : ℂ → ℂ}
    (hα_ne : ¬ (α =ᶠ[codiscrete ℂ] 0)) (hα_small : ValueDistribution.IsSmallFunction f α) :
    {z : ℂ |
      0 < valueMultiplicity (fun w ↦ P.eval (f w) * linearQShift k a q c f w - α w) 0 z}.Infinite
    := by
  have hfm := hf.meromorphic
  have hne := hf.not_eventuallyEq_codiscrete_const
  have hLd := differentiable_linearQShift hf_diff k a q c
  have hLm := differentiable_meromorphic hLd
  have hFd : Differentiable ℂ (fun z ↦ P.eval (f z) * linearQShift k a q c f z) :=
    (differentiable_polynomial_comp P hf_diff).mul hLd
  have hFm := differentiable_meromorphic hFd
  obtain ⟨CP, _, hCP⟩ := exists_truncatedLogCounting_polynomial_comp_zero_le hP hfm hne
  obtain ⟨CL, _, hCL⟩ := exists_const_truncatedLogCounting_zero_le_characteristic hLm
  obtain ⟨S_L, hS_L, hTL⟩ :=
    exists_characteristic_linearQShift_entire_le hf_diff hne hord k a q c hq
  let S₃ : ℝ → ℝ := fun r ↦ CP + CL + S_L r
  have hS₃ : IsLogSmallError f S₃ :=
    (IsLogSmallError.of_const_of_not_const hfm hne (CP + CL)).add hS_L
  have hN_hi : ∀ᶠ r in atTop,
      truncatedLogCounting (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r +
        truncatedLogCounting (fun z ↦ P.eval (f z) * linearQShift k a q c f z) 0 r ≤
      ((distinctZeroCount P : ℝ) + 1) * characteristic f ⊤ r + S₃ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hTL] with r hr1 hr_TL
    have hF_top : truncatedLogCounting (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r = 0 :=
      le_antisymm
        ((truncatedLogCounting_le hr1).trans_eq (logCounting_top_of_differentiable hFd r))
        (truncatedLogCounting_nonneg hr1)
    have hF_zero : truncatedLogCounting (fun z ↦ P.eval (f z) * linearQShift k a q c f z) 0 r ≤
        truncatedLogCounting (fun z ↦ P.eval (f z)) 0 r +
          truncatedLogCounting (linearQShift k a q c f) 0 r :=
      truncatedLogCounting_mul_zero_le (meromorphic_polynomial_comp P hfm) hLm hr1
    have hP_zero := hCP r hr1
    have hL_zero := hCL r hr1
    dsimp only [S₃]
    linarith
  cases k with
  | zero =>
    have ha0 : a 0 ≠ 0 := by
      intro ha0
      apply hL
      exact Eventually.of_forall fun z ↦ by simp [linearQShift_apply, ha0]
    have h215 := lemma2_15_entire_zero (c := c) hP hf_diff hne hord ha0 (hq 0 le_rfl)
    have hT_lo : ∀ᶠ r in atTop,
        ((P.natDegree : ℝ) + 1) * characteristic f ⊤ r -
          |characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r -
            ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r| ≤
          characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r :=
      Eventually.of_forall fun r ↦ by
        have hcast : ((P.natDegree + 1 : ℕ) : ℝ) = (P.natDegree : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith [neg_abs_le (characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r -
          ((P.natDegree : ℝ) + 1) * characteristic f ⊤ r)]
    have hT_hi : ∀ᶠ r in atTop,
        characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r ≤
          ((P.natDegree : ℝ) + 1) * characteristic f ⊤ r +
            |characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r -
              ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r| :=
      Eventually.of_forall fun r ↦ by
        have hcast : ((P.natDegree + 1 : ℕ) : ℝ) = (P.natDegree : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hle := le_abs_self
          (characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r -
            ((P.natDegree : ℝ) + 1) * characteristic f ⊤ r)
        linarith
    have hS_abs : IsLogSmallError f (fun r ↦
        |characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r -
          ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r|) :=
      IsLogSmallError.of_abs_le (Eventually.of_forall fun r ↦ by rw [abs_abs]) h215
    have hc_lo : (1 : ℝ) ≤ (P.natDegree : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (P.natDegree : ℝ) := Nat.cast_nonneg _
      linarith
    have hc_N : (distinctZeroCount P : ℝ) + 1 < (P.natDegree : ℝ) + 1 := by
      have : distinctZeroCount P < P.natDegree := by simpa using hn
      exact_mod_cast Nat.succ_lt_succ this
    exact infinite_zeros_of_moving_target hf hFm hα_ne hα_small hc_lo hc_N
      ⟨_, hS_abs.neg, hT_lo.mono fun r hr ↦ by linarith⟩
      ⟨_, hS_abs, hT_hi⟩ ⟨S₃, hS₃, hN_hi⟩
  | succ k' =>
    obtain ⟨S₁, S₂, hS₁, hS₂, hbd⟩ := lemma2_15_entire_repaired hP hf_diff hne hord hq hL
    have hc_lo : (1 : ℝ) ≤ (P.natDegree : ℝ) := by
      have h1 : 1 ≤ P.natDegree := by omega
      exact_mod_cast h1
    have hc_N : (distinctZeroCount P : ℝ) + 1 < (P.natDegree : ℝ) := by
      have h1 : distinctZeroCount P + 1 < P.natDegree := by omega
      exact_mod_cast h1
    exact infinite_zeros_of_moving_target hf hFm hα_ne hα_small hc_lo hc_N
      ⟨S₁, hS₁, hbd.mono fun _ h ↦ h.1⟩ ⟨S₂, hS₂, hbd.mono fun _ h ↦ h.2⟩ ⟨S₃, hS₃, hN_hi⟩

/-- Value distribution for `P(f) * L_k(f, Δ) - α` when `f` is zero-order transcendental
meromorphic and `P.natDegree > distinctZeroCount P + 5 * k + 6`. -/
theorem theorem2_2_meromorphic {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hord : nevanlinnaOrder f = 0) {k : ℕ} {a q c : ℕ → ℂ} (hq : ∀ j ≤ k, q j ≠ 0)
    (hL : ¬ (linearQDiff k a q c f =ᶠ[codiscrete ℂ] 0)) {P : ℂ[X]} (hP : P ≠ 0)
    (hn : distinctZeroCount P + 5 * k + 6 < P.natDegree) {α : ℂ → ℂ}
    (hα_ne : ¬ (α =ᶠ[codiscrete ℂ] 0)) (hα_small : ValueDistribution.IsSmallFunction f α) :
    {z : ℂ |
      0 < valueMultiplicity (fun w ↦ P.eval (f w) * linearQDiff k a q c f w - α w) 0 z}.Infinite
    := by
  have hfm := hf.meromorphic
  have hne := hf.not_eventuallyEq_codiscrete_const
  have hLm := meromorphic_linearQDiff hfm k a q c hq
  have hFm : Meromorphic (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) :=
    (meromorphic_polynomial_comp P hfm).mul hLm
  obtain ⟨S₁, S₂, hS₁, hS₂, hbd⟩ := lemma2_16_meromorphic hP hfm hne hord hq hL
  obtain ⟨CP, _, hCP⟩ := exists_truncatedLogCounting_polynomial_comp_zero_le hP hfm hne
  obtain ⟨CL, _, hCL⟩ := exists_const_truncatedLogCounting_zero_le_characteristic hLm
  obtain ⟨S_L, hS_L, hTL⟩ := characteristic_linearQDiff_le hfm hne hord k a q c hq
  let S₃ : ℝ → ℝ := fun r ↦ CP + CL + 2 * S_L r
  have hS₃ : IsLogSmallError f S₃ :=
    (IsLogSmallError.of_const_of_not_const hfm hne (CP + CL)).add (hS_L.const_mul 2)
  have hN_hi : ∀ᶠ r in atTop,
      truncatedLogCounting (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) ⊤ r +
        truncatedLogCounting (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) 0 r ≤
      ((distinctZeroCount P : ℝ) + 2 * (k : ℝ) + 5) * characteristic f ⊤ r + S₃ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hTL] with r hr1 hr_TL
    have hF_top : truncatedLogCounting (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) ⊤ r ≤
        truncatedLogCounting (fun z ↦ P.eval (f z)) ⊤ r +
          truncatedLogCounting (linearQDiff k a q c f) ⊤ r :=
      truncatedLogCounting_mul_top_le (meromorphic_polynomial_comp P hfm) hLm hr1
    have hP_top := truncatedLogCounting_polynomial_comp_top_le P hfm hr1
    have hf_top := truncatedLogCounting_top_le_characteristic (f := f) hr1
    have hL_top := truncatedLogCounting_top_le_characteristic (f := linearQDiff k a q c f) hr1
    have hF_zero : truncatedLogCounting (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) 0 r ≤
        truncatedLogCounting (fun z ↦ P.eval (f z)) 0 r +
          truncatedLogCounting (linearQDiff k a q c f) 0 r :=
      truncatedLogCounting_mul_zero_le (meromorphic_polynomial_comp P hfm) hLm hr1
    have hP_zero := hCP r hr1
    have hL_zero := hCL r hr1
    have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hr_TL
    dsimp only [S₃]
    linarith
  have hc_lo : (1 : ℝ) ≤ (P.natDegree : ℝ) - (k : ℝ) - 1 := by
    have h1 : 5 * k + 7 ≤ P.natDegree := le_trans (by omega) hn
    have : (5 * k + 7 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast h1
    linarith
  have hc_N : (distinctZeroCount P : ℝ) + 2 * (k : ℝ) + 5 < (P.natDegree : ℝ) - (k : ℝ) - 1 := by
    have h1 : distinctZeroCount P + 3 * k + 6 < P.natDegree := by omega
    have : (distinctZeroCount P : ℝ) + 3 * (k : ℝ) + 6 < (P.natDegree : ℝ) := by
      exact_mod_cast h1
    linarith
  exact infinite_zeros_of_moving_target hf hFm hα_ne hα_small hc_lo hc_N
    ⟨S₁, hS₁, hbd.mono fun _ h ↦ h.1⟩ ⟨S₂, hS₂, hbd.mono fun _ h ↦ h.2⟩ ⟨S₃, hS₃, hN_hi⟩

/-- Value distribution for `P(f) * L_k(f, Δ) - α` when `f` is zero-order transcendental
entire and `P.natDegree > distinctZeroCount P + 2 * k + 2`. -/
theorem theorem2_2_entire {f : ℂ → ℂ} (hf : IsTranscendental f) (hf_diff : Differentiable ℂ f)
    (hord : nevanlinnaOrder f = 0) {k : ℕ} {a q c : ℕ → ℂ} (hq : ∀ j ≤ k, q j ≠ 0)
    (hL : ¬ (linearQDiff k a q c f =ᶠ[codiscrete ℂ] 0)) {P : ℂ[X]} (hP : P ≠ 0)
    (hn : distinctZeroCount P + 2 * k + 2 < P.natDegree) {α : ℂ → ℂ}
    (hα_ne : ¬ (α =ᶠ[codiscrete ℂ] 0)) (hα_small : ValueDistribution.IsSmallFunction f α) :
    {z : ℂ |
      0 < valueMultiplicity (fun w ↦ P.eval (f w) * linearQDiff k a q c f w - α w) 0 z}.Infinite
    := by
  have hfm := hf.meromorphic
  have hne := hf.not_eventuallyEq_codiscrete_const
  have hLd := differentiable_linearQDiff hf_diff k a q c
  have hLm := differentiable_meromorphic hLd
  have hFd : Differentiable ℂ (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) :=
    (differentiable_polynomial_comp P hf_diff).mul hLd
  have hFm := differentiable_meromorphic hFd
  obtain ⟨S₁, hS₁, hlo⟩ := lemma2_16_entire hP hf_diff hne hord hq hL
  obtain ⟨S₂, hS₂, hhi⟩ := lemma2_16_entire_le hP hf_diff hne hord hq
  obtain ⟨CP, _, hCP⟩ := exists_truncatedLogCounting_polynomial_comp_zero_le hP hfm hne
  obtain ⟨CL, _, hCL⟩ := exists_const_truncatedLogCounting_zero_le_characteristic hLm
  obtain ⟨S_L, hS_L, hTL⟩ := exists_characteristic_linearQDiff_entire_le hf_diff hne hord k a q c hq
  let S₃ : ℝ → ℝ := fun r ↦ CP + CL + S_L r
  have hS₃ : IsLogSmallError f S₃ :=
    (IsLogSmallError.of_const_of_not_const hfm hne (CP + CL)).add hS_L
  have hN_hi : ∀ᶠ r in atTop,
      truncatedLogCounting (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) ⊤ r +
        truncatedLogCounting (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) 0 r ≤
      ((distinctZeroCount P : ℝ) + 1) * characteristic f ⊤ r + S₃ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hTL] with r hr1 hr_TL
    have hF_top : truncatedLogCounting (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) ⊤ r = 0 :=
      le_antisymm
        ((truncatedLogCounting_le hr1).trans_eq (logCounting_top_of_differentiable hFd r))
        (truncatedLogCounting_nonneg hr1)
    have hF_zero : truncatedLogCounting (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) 0 r ≤
        truncatedLogCounting (fun z ↦ P.eval (f z)) 0 r +
          truncatedLogCounting (linearQDiff k a q c f) 0 r :=
      truncatedLogCounting_mul_zero_le (meromorphic_polynomial_comp P hfm) hLm hr1
    have hP_zero := hCP r hr1
    have hL_zero := hCL r hr1
    dsimp only [S₃]
    linarith
  have hc_lo : (1 : ℝ) ≤ (P.natDegree : ℝ) := by
    have h1 : 1 ≤ P.natDegree := by omega
    exact_mod_cast h1
  have hc_N : (distinctZeroCount P : ℝ) + 1 < (P.natDegree : ℝ) := by
    have h1 : distinctZeroCount P + 1 < P.natDegree := by omega
    exact_mod_cast h1
  exact infinite_zeros_of_moving_target hf hFm hα_ne hα_small hc_lo hc_N
    ⟨S₁, hS₁, hlo⟩ ⟨S₂, hS₂, hhi⟩ ⟨S₃, hS₃, hN_hi⟩

end ValueDistributionTheorems

/-! ### CM Value-Sharing Uniqueness (Theorem 2.3) and Finite-Order Remark (Remark 2.2) -/

section UniquenessAndRemark

private lemma nevanlinnaOrder_polynomial_comp_le {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : Meromorphic f) : nevanlinnaOrder (fun z ↦ P.eval (f z)) ≤ nevanlinnaOrder f := by
  by_cases htop : nevanlinnaOrder f = ⊤
  · simp [htop]
  · obtain ⟨CP, _, hCP⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP hf
    lift nevanlinnaOrder f to ℝ≥0 using htop with σ hσ
    have hOrd : HasOrderLE f (σ : ℝ) := nevanlinnaOrder_le_coe_iff.mp hσ.ge
    refine nevanlinnaOrder_le_coe_iff.mpr fun σ' hσ' ↦ ?_
    have hpos : 0 < σ' := σ.coe_nonneg.trans_lt hσ'
    have hO_cp : (fun _ : ℝ ↦ CP) =O[atTop] fun r : ℝ ↦ r ^ σ' :=
      (Asymptotics.isLittleO_const_left.mpr <| Or.inr <|
        tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hpos)).isBigO
    have hle : ∀ᶠ r in atTop,
        0 ≤ characteristic (fun z ↦ P.eval (f z)) ⊤ r ∧
          characteristic (fun z ↦ P.eval (f z)) ⊤ r ≤
            (P.natDegree : ℝ) * characteristic f ⊤ r + CP :=
      (eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦
        ⟨characteristic_nonneg hr1, by linarith [(abs_le.mp (hCP r)).2]⟩
    refine Asymptotics.IsBigO.of_norm_eventuallyLE ?_ |>.trans
      (((hOrd σ' hσ').const_mul_left (P.natDegree : ℝ)).add hO_cp)
    exact hle.mono fun r ⟨h0, hbd⟩ ↦ by
      dsimp only
      rw [Real.norm_of_nonneg h0]
      exact hbd

private lemma meromorphicOrderAt_const_ne_zero {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun _ : ℂ ↦ c) z = 0 := by
  have h0 : analyticOrderAt (fun _ : ℂ ↦ c) z = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr hc)
  rw [(analyticAt_const (v := c)).meromorphicOrderAt_eq, h0]
  rfl

private lemma meromorphicOrderAt_sub_const_eq_of_sharesCM {M Mq : ℂ → ℂ} (hM : Meromorphic M)
    (hMq : Meromorphic Mq) (hM_nc : ¬ ∃ w : ℂ, M =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hMq_nc : ¬ ∃ w : ℂ, Mq =ᶠ[codiscrete ℂ] fun _ ↦ w) {a : ℂ}
    (ha_sh : SharesValueCM M Mq a) (hinf_sh : SharesValueCM M Mq ⊤) (z : ℂ) :
    meromorphicOrderAt (fun w ↦ M w - a) z = meromorphicOrderAt (fun w ↦ Mq w - a) z := by
  have hMa : Meromorphic (fun w ↦ M w - a) := hM.fun_sub (Meromorphic.const a)
  have hMqa : Meromorphic (fun w ↦ Mq w - a) := hMq.fun_sub (Meromorphic.const a)
  have hne1 : ¬ ((fun w ↦ M w - a) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
    hM_nc ⟨a, h0.mono fun _ hz ↦ sub_eq_zero.mp hz⟩
  have hne2 : ¬ ((fun w ↦ Mq w - a) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
    hMq_nc ⟨a, h0.mono fun _ hz ↦ sub_eq_zero.mp hz⟩
  have hnt1 : meromorphicOrderAt (fun w ↦ M w - a) z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventually_zero hMa hne1 z
  have hnt2 : meromorphicOrderAt (fun w ↦ Mq w - a) z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_eventually_zero hMqa hne2 z
  lift meromorphicOrderAt (fun w ↦ M w - a) z to ℤ using hnt1 with m₁ hm₁
  lift meromorphicOrderAt (fun w ↦ Mq w - a) z to ℤ using hnt2 with m₂ hm₂
  have hdiv1 : valueMultiplicity M a z = m₁.toNat := by
    rw [valueMultiplicity_coe, divisor_apply hMa.meromorphicOn (mem_univ z), ← hm₁,
      WithTop.untop₀_coe]
  have hdiv2 : valueMultiplicity Mq a z = m₂.toNat := by
    rw [valueMultiplicity_coe, divisor_apply hMqa.meromorphicOn (mem_univ z), ← hm₂,
      WithTop.untop₀_coe]
  have hpos_eq : m₁.toNat = m₂.toNat := by
    rw [← hdiv1, ← hdiv2]
    exact (sharesValueCM_iff M Mq a).mp ha_sh z
  have hneg_eq : ∀ {F : ℂ → ℂ} {m : ℤ}, Meromorphic F →
      meromorphicOrderAt (fun w ↦ F w - a) z = (m : WithTop ℤ) → m < 0 →
        meromorphicOrderAt F z = (m : WithTop ℤ) ∧ valueMultiplicity F ⊤ z = (-m).toNat := by
    intro F m hF hmF hm_neg
    have hF_neg : meromorphicOrderAt F z < 0 := by
      by_contra hge; push Not at hge
      have hsub_eq : (fun w ↦ F w - a) = F + fun _ ↦ -a := by ext w; simp [sub_eq_add_neg]
      have hnn : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun w ↦ F w - a) z := by
        rw [hsub_eq]
        exact le_trans (le_min hge analyticAt_const.meromorphicOrderAt_nonneg)
          (meromorphicOrderAt_add (hF z) (MeromorphicAt.const (-a) z))
      rw [hmF] at hnn
      exact not_le_of_gt hm_neg (WithTop.coe_le_coe.mp hnn)
    have hsub_eq : (fun w ↦ F w - a) = F + fun _ ↦ -a := by ext w; simp [sub_eq_add_neg]
    have heq_ord : meromorphicOrderAt (fun w ↦ F w - a) z = meromorphicOrderAt F z := by
      rw [hsub_eq]
      exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-a) z)
        (hF_neg.trans_le analyticAt_const.meromorphicOrderAt_nonneg)
    have hord_F : meromorphicOrderAt F z = (m : WithTop ℤ) := heq_ord.symm.trans hmF
    refine ⟨hord_F, ?_⟩
    rw [valueMultiplicity_top, divisor_apply hF.meromorphicOn (mem_univ z), hord_F,
      WithTop.untop₀_coe]
  have hnot_neg : ∀ {F : ℂ → ℂ} {m : ℤ}, Meromorphic F →
      meromorphicOrderAt (fun w ↦ F w - a) z = (m : WithTop ℤ) → 0 ≤ m →
        valueMultiplicity F ⊤ z = 0 := by
    intro F m hF hmF hm_nn
    have hF_nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt F z := by
      by_contra hlt; push Not at hlt
      have hsub_eq : (fun w ↦ F w - a) = F + fun _ ↦ -a := by ext w; simp [sub_eq_add_neg]
      have heq_ord : meromorphicOrderAt (fun w ↦ F w - a) z = meromorphicOrderAt F z := by
        rw [hsub_eq]
        exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-a) z)
          (hlt.trans_le analyticAt_const.meromorphicOrderAt_nonneg)
      have hlt' : (m : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) := by
        rw [← hmF, heq_ord, WithTop.coe_zero]
        exact hlt
      exact not_lt_of_ge hm_nn (WithTop.coe_lt_coe.mp hlt')
    rw [valueMultiplicity_top, divisor_apply hF.meromorphicOn (mem_univ z)]
    cases hord : meromorphicOrderAt F z with
    | top => simp
    | coe k =>
      have hk : 0 ≤ k := WithTop.coe_le_coe.mp (hord ▸ hF_nn)
      simp only [WithTop.untop₀_coe]; omega
  have hm12 : m₁ = m₂ := by
    by_cases h1 : 0 < m₁
    · omega
    · by_cases h2 : 0 < m₂
      · omega
      · by_cases h1n : m₁ < 0
        · have hv1 := (hneg_eq hM hm₁.symm h1n).2
          have hv2 : 0 < valueMultiplicity Mq ⊤ z := by
            rw [← (sharesValueCM_iff M Mq ⊤).mp hinf_sh z, hv1]
            omega
          have h2n : m₂ < 0 := by
            by_contra h2nn; push Not at h2nn
            have := hnot_neg hMq hm₂.symm h2nn
            omega
          have hv2' := (hneg_eq hMq hm₂.symm h2n).2
          rw [(sharesValueCM_iff M Mq ⊤).mp hinf_sh z, hv2'] at hv1
          omega
        · by_cases h2n : m₂ < 0
          · have hv2 := (hneg_eq hMq hm₂.symm h2n).2
            have hv1 : 0 < valueMultiplicity M ⊤ z := by
              rw [(sharesValueCM_iff M Mq ⊤).mp hinf_sh z, hv2]
              omega
            have h1nn := hnot_neg hM hm₁.symm (by omega)
            omega
          · omega
  subst hm12
  rfl

/-- Repaired uniqueness theorem for `P(f(z))` and `P(f(q * z))` sharing a nonzero value `a`
and `∞` CM under the sharp degree hypothesis `2 * distinctZeroCount P + 1 < P.natDegree`. -/
theorem theorem2_3 {f : ℂ → ℂ} (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {q : ℂ} (hq : q ≠ 0) {P : ℂ[X]} (hP : P ≠ 0)
    (hn : 2 * distinctZeroCount P + 1 < P.natDegree) {a : ℂ} (ha : a ≠ 0)
    (h1 : SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) a)
    (hinf : SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) ⊤) :
    (fun z ↦ P.eval (f z)) =ᶠ[codiscrete ℂ] fun z ↦ P.eval (f (q * z)) := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hq_const : (fun z ↦ f (q * z)) =ᶠ[codiscrete ℂ] fun _ ↦ w :=
      (eventually_codiscrete_qShift hq 0 hw).mono fun _ hz ↦ by simpa [add_zero] using hz
    exact (hw.and hq_const).mono fun z ⟨h1z, h2z⟩ ↦ by simp [h1z, h2z]
  · have hP1 : 1 ≤ P.natDegree := by omega
    let M : ℂ → ℂ := fun z ↦ P.eval (f z)
    let Mq : ℂ → ℂ := fun z ↦ P.eval (f (q * z))
    have hfq : qShift q 0 f = fun z ↦ f (q * z) := by ext z; simp [qShift_apply]
    have hfq_m : Meromorphic (fun z ↦ f (q * z)) := by
      rw [← hfq]; exact meromorphic_qShift hf hq 0
    have hfq_nc : ¬ ∃ w : ℂ, (fun z ↦ f (q * z)) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
      rw [← hfq]; exact not_const_qShift hconst hq 0
    have hMm : Meromorphic M := meromorphic_polynomial_comp P hf
    have hMqm : Meromorphic Mq := meromorphic_polynomial_comp P hfq_m
    have hM_nc : ¬ ∃ w : ℂ, M =ᶠ[codiscrete ℂ] fun _ ↦ w := not_const_polynomial_comp hP1 hf hconst
    have hMq_nc : ¬ ∃ w : ℂ, Mq =ᶠ[codiscrete ℂ] fun _ ↦ w :=
      not_const_polynomial_comp hP1 hfq_m hfq_nc
    let Gstar : ℂ → ℂ := fun z ↦ M z / a
    let Gstarq : ℂ → ℂ := fun z ↦ Mq z / a
    let H : ℂ → ℂ := fun z ↦ (Gstar z - 1) / (Gstarq z - 1)
    have hGm : Meromorphic Gstar := hMm.div (Meromorphic.const a)
    have hGqm : Meromorphic Gstarq := hMqm.div (Meromorphic.const a)
    have hGm1 : Meromorphic (fun z ↦ Gstar z - 1) := hGm.fun_sub (Meromorphic.const 1)
    have hGqm1 : Meromorphic (fun z ↦ Gstarq z - 1) := hGqm.fun_sub (Meromorphic.const 1)
    have hHm : Meromorphic H := hGm1.div hGqm1
    have hG_nc : ¬ ∃ w : ℂ, Gstar =ᶠ[codiscrete ℂ] fun _ ↦ w := by
      rintro ⟨w, hw⟩
      exact hM_nc ⟨w * a, hw.mono fun z hz ↦
        by dsimp only [Gstar] at hz; exact (div_eq_iff ha).mp hz⟩
    have hGq_nc : ¬ ∃ w : ℂ, Gstarq =ᶠ[codiscrete ℂ] fun _ ↦ w := by
      rintro ⟨w, hw⟩
      exact hMq_nc ⟨w * a, hw.mono fun z hz ↦
        by dsimp only [Gstarq] at hz; exact (div_eq_iff ha).mp hz⟩
    have hGm1_ne : ¬ ((fun z ↦ Gstar z - 1) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
      hG_nc ⟨1, h0.mono fun _ hz ↦ sub_eq_zero.mp hz⟩
    have hGqm1_ne : ¬ ((fun z ↦ Gstarq z - 1) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
      hGq_nc ⟨1, h0.mono fun _ hz ↦ sub_eq_zero.mp hz⟩
    have hord_M : nevanlinnaOrder M = 0 := by
      rw [← nonpos_iff_eq_zero]
      exact (nevanlinnaOrder_polynomial_comp_le hP hf).trans hord.le
    have hord_Mq : nevanlinnaOrder Mq = 0 := by
      rw [← nonpos_iff_eq_zero]
      have hord_fq : nevanlinnaOrder (fun z ↦ f (q * z)) = 0 := by
        rw [← hfq]; exact nevanlinnaOrder_qShift_eq_zero hf hord hq 0
      exact (nevanlinnaOrder_polynomial_comp_le hP hfq_m).trans hord_fq.le
    have hord_const_mul : ∀ {F : ℂ → ℂ} (c : ℂ), Meromorphic F → nevanlinnaOrder F = 0 →
        nevanlinnaOrder (fun z ↦ F z / c) = 0 := by
      intro F c hF hFo
      by_cases hc : c = 0
      · subst hc
        have h0 : (fun z ↦ F z / (0 : ℂ)) = (Polynomial.C (0 : ℂ)).eval := by ext z; simp
        rw [h0, nevanlinnaOrder_polynomial_eval]
      · rw [← nonpos_iff_eq_zero]
        have heq : (fun z ↦ F z / c) = (fun _ ↦ c⁻¹) * F := by
          ext z; simp [div_eq_mul_inv, mul_comm]
        rw [heq]
        have hc0 : nevanlinnaOrder (fun _ : ℂ ↦ c⁻¹) = 0 := by
          simpa using nevanlinnaOrder_polynomial_eval (Polynomial.C c⁻¹)
        exact (nevanlinnaOrder_mul_le (Meromorphic.const _) hF).trans (by simp [hc0, hFo])
    have hord_G : nevanlinnaOrder Gstar = 0 := hord_const_mul a hMm hord_M
    have hord_Gq : nevanlinnaOrder Gstarq = 0 := hord_const_mul a hMqm hord_Mq
    have hord_const1 : nevanlinnaOrder (fun _ : ℂ ↦ (1 : ℂ)) = 0 := by
      simpa using nevanlinnaOrder_polynomial_eval (Polynomial.C (1 : ℂ))
    have hord_Gm1 : nevanlinnaOrder (fun z ↦ Gstar z - 1) = 0 := by
      rw [← nonpos_iff_eq_zero]
      exact (nevanlinnaOrder_sub_le hGm (Meromorphic.const 1)).trans (by simp [hord_G, hord_const1])
    have hord_Gqm1 : nevanlinnaOrder (fun z ↦ Gstarq z - 1) = 0 := by
      rw [← nonpos_iff_eq_zero]
      exact (nevanlinnaOrder_sub_le hGqm (Meromorphic.const 1)).trans
        (by simp [hord_Gq, hord_const1])
    have hord_H : nevanlinnaOrder H = 0 := by
      rw [← nonpos_iff_eq_zero]
      have hdiv : H = (fun z ↦ Gstar z - 1) * (fun z ↦ Gstarq z - 1)⁻¹ := by
        ext z; exact div_eq_mul_inv _ _
      rw [hdiv]
      exact (nevanlinnaOrder_mul_le hGm1 hGqm1.inv).trans
        (by simp [nevanlinnaOrder_inv hGqm1, hord_Gm1, hord_Gqm1])
    have hdiv_H : divisor H Set.univ = 0 := by
      ext z
      have hord_eq := meromorphicOrderAt_sub_const_eq_of_sharesCM hMm hMqm hM_nc hMq_nc h1 hinf z
      have hainv_ord := meromorphicOrderAt_const_ne_zero (inv_ne_zero ha) z
      have hG_ord : meromorphicOrderAt (fun w ↦ Gstar w - 1) z =
          meromorphicOrderAt (fun w ↦ M w - a) z := by
        have heq : (fun w ↦ Gstar w - 1) = (fun _ ↦ a⁻¹) * (fun w ↦ M w - a) := by
          ext w; simp only [Gstar, Pi.mul_apply]; field_simp [ha]
        rw [heq, meromorphicOrderAt_mul analyticAt_const.meromorphicAt
          ((hMm.fun_sub (Meromorphic.const a)) z), hainv_ord, zero_add]
      have hGq_ord : meromorphicOrderAt (fun w ↦ Gstarq w - 1) z =
          meromorphicOrderAt (fun w ↦ Mq w - a) z := by
        have heq : (fun w ↦ Gstarq w - 1) = (fun _ ↦ a⁻¹) * (fun w ↦ Mq w - a) := by
          ext w; simp only [Gstarq, Pi.mul_apply]; field_simp [ha]
        rw [heq, meromorphicOrderAt_mul analyticAt_const.meromorphicAt
          ((hMqm.fun_sub (Meromorphic.const a)) z), hainv_ord, zero_add]
      have hnt_G : meromorphicOrderAt (fun w ↦ Gstar w - 1) z ≠ ⊤ :=
        meromorphicOrderAt_ne_top_of_not_eventually_zero hGm1 hGm1_ne z
      have hnt_Gq : meromorphicOrderAt (fun w ↦ Gstarq w - 1) z ≠ ⊤ :=
        meromorphicOrderAt_ne_top_of_not_eventually_zero hGqm1 hGqm1_ne z
      lift meromorphicOrderAt (fun w ↦ Gstar w - 1) z to ℤ using hnt_G with m hm
      have hGq_m : meromorphicOrderAt (fun w ↦ Gstarq w - 1) z = (m : WithTop ℤ) := by
        rw [hGq_ord, ← hord_eq, ← hG_ord]
      have hH_mul : H = (fun w ↦ Gstar w - 1) * (fun w ↦ Gstarq w - 1)⁻¹ := by
        ext w; exact div_eq_mul_inv _ _
      have hH_ord : meromorphicOrderAt H z = 0 := by
        rw [hH_mul, meromorphicOrderAt_mul (hGm1 z) (hGqm1.inv z), meromorphicOrderAt_inv,
          ← hm, hGq_m]
        exact WithTop.coe_add m (-m) |>.symm.trans (by simp)
      rw [divisor_apply hHm.meromorphicOn (mem_univ z), hH_ord]
      rfl
    obtain ⟨h, hh⟩ := exists_eventuallyEq_const_of_order_zero_divisor_eq_zero hHm hord_H hdiv_H
    have hh0 : h ≠ 0 := by
      rintro rfl
      have hGm1_c := codiscrete_ne_zero_of_not_eventually_zero hGm1 hGm1_ne
      have hGqm1_c := codiscrete_ne_zero_of_not_eventually_zero hGqm1 hGqm1_ne
      have hne0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Gstar z - 1 ≠ 0 ∧ Gstarq z - 1 ≠ 0 ∧ H z = 0 :=
        mem_codiscrete_iff_forall_mem_nhdsNE.mp (hGm1_c.and (hGqm1_c.and hh)) 0
      obtain ⟨z, hz1, hz2, hzH⟩ := hne0.exists
      dsimp only [H] at hzH
      exact div_ne_zero hz1 hz2 hzH
    by_cases hh1 : h = 1
    · subst hh1
      have hGqm1_c := codiscrete_ne_zero_of_not_eventually_zero hGqm1 hGqm1_ne
      exact (hh.and hGqm1_c).mono fun z ⟨hzH, hzG⟩ ↦ by
        dsimp only [H, Gstar, Gstarq] at hzH
        have h1z := (div_eq_one_iff_eq hzG).mp hzH
        have h2z : M z / a = Mq z / a := sub_left_inj.mp h1z
        exact div_left_inj₀ ha |>.mp h2z
    · exfalso
      have h0ne : (0 : ℂ) ≠ 1 - h := fun heq ↦ hh1 (sub_eq_zero.mp heq.symm).symm
      obtain ⟨S_G, hS_G, hSMT⟩ :=
        ramified_second_main_theorem hGm hG_nc ({0, 1 - h} : Finset ℂ) (by simp)
      have hO_G_f : (fun r ↦ characteristic Gstar ⊤ r - (P.natDegree : ℝ) * characteristic f ⊤ r)
          =O[atTop] (1 : ℝ → ℝ) := by
        have hM_f := isBigO_characteristic_polynomial_comp_sub hP hf
        have hG_M := isBigO_characteristic_sub_characteristic_const_mul hMm (inv_ne_zero ha)
        have hdiv_sm : Gstar = a⁻¹ • M := by ext z; simp [Gstar, div_eq_inv_mul]
        have hG_M' : (fun r ↦ characteristic Gstar ⊤ r - characteristic M ⊤ r) =O[atTop]
            (1 : ℝ → ℝ) := by
          rw [hdiv_sm]
          exact hG_M.neg_left.congr_left fun r ↦ by simp only [Pi.sub_apply]; ring
        exact (hG_M'.add hM_f).congr_left fun r ↦ by ring
      have hS_G_sub : IsLogSmallError f (fun r ↦
          characteristic Gstar ⊤ r - (P.natDegree : ℝ) * characteristic f ⊤ r) :=
        IsLogSmallError.of_isBigO_one_of_not_const hf hconst hO_G_f
      have hG_le : ∀ᶠ r in atTop, characteristic Gstar ⊤ r ≤
          (P.natDegree : ℝ) * characteristic f ⊤ r +
            (characteristic Gstar ⊤ r - (P.natDegree : ℝ) * characteristic f ⊤ r) :=
        Eventually.of_forall fun r ↦ by linarith
      have hS_G_f : IsLogSmallError f S_G :=
        isLogSmallError_of_characteristic_le hasZeroLogarithmicDensity_empty hS_G_sub
          (hG_le.mono fun _ h _ ↦ h) hS_G.isLogSmallError
      obtain ⟨CP1, _, hCP1⟩ := exists_truncatedLogCounting_polynomial_comp_zero_le hP hf hconst
      obtain ⟨CP2, _, hCP2⟩ :=
        exists_truncatedLogCounting_polynomial_comp_zero_le hP hfq_m hfq_nc
      have hq_char := lemma2_2_characteristic hf hord hq 0
      let S_tot : ℝ → ℝ := fun r ↦
        S_G r + CP1 + CP2 +
          (distinctZeroCount P : ℝ) * (characteristic (qShift q 0 f) ⊤ r - characteristic f ⊤ r) -
            (characteristic Gstar ⊤ r - (P.natDegree : ℝ) * characteristic f ⊤ r)
      have hS_tot : IsLogSmallError f S_tot :=
        ((((hS_G_f.add (IsLogSmallError.of_const_of_not_const hf hconst CP1)).add
          (IsLogSmallError.of_const_of_not_const hf hconst CP2)).add
          (hq_char.const_mul (distinctZeroCount P : ℝ))).sub hS_G_sub).congr_eventually
          (Eventually.of_forall fun r ↦ by dsimp only [S_tot])
      have hG_top_le : ∀ {r : ℝ}, 1 ≤ r →
          truncatedLogCounting Gstar ⊤ r ≤ characteristic f ⊤ r := by
        intro r hr1
        have hdiv : valueDivisor Gstar ⊤ = valueDivisor M ⊤ := by
          ext w
          have hord_w : meromorphicOrderAt Gstar w = meromorphicOrderAt M w := by
            have heq : Gstar = (fun _ ↦ a⁻¹) * M := by ext z; simp [Gstar, div_eq_inv_mul]
            have ha0 := meromorphicOrderAt_const_ne_zero (inv_ne_zero ha) w
            rw [heq, meromorphicOrderAt_mul analyticAt_const.meromorphicAt (hMm w), ha0, zero_add]
          simp only [valueDivisor_top, Function.locallyFinsuppWithin.negPart_apply,
            divisor_apply hGm.meromorphicOn (mem_univ w),
            divisor_apply hMm.meromorphicOn (mem_univ w), hord_w]
        have hG_eq : truncatedLogCounting Gstar ⊤ r = truncatedLogCounting M ⊤ r := by
          rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁, hdiv]
        rw [hG_eq]
        exact (truncatedLogCounting_polynomial_comp_top_le P hf hr1).trans
          (truncatedLogCounting_top_le_characteristic hr1)
      have hG_zero_le : ∀ {r : ℝ}, 1 ≤ r →
          truncatedLogCounting Gstar 0 r ≤
            (distinctZeroCount P : ℝ) * characteristic f ⊤ r + CP1 := by
        intro r hr1
        have hdiv : valueDivisor Gstar 0 = valueDivisor M 0 := by
          ext w
          have hord_w : meromorphicOrderAt Gstar w = meromorphicOrderAt M w := by
            have heq : Gstar = (fun _ ↦ a⁻¹) * M := by ext z; simp [Gstar, div_eq_inv_mul]
            have ha0 := meromorphicOrderAt_const_ne_zero (inv_ne_zero ha) w
            rw [heq, meromorphicOrderAt_mul analyticAt_const.meromorphicAt (hMm w), ha0, zero_add]
          simp only [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
            divisor_apply hGm.meromorphicOn (mem_univ w),
            divisor_apply hMm.meromorphicOn (mem_univ w), hord_w]
        have hG_eq : truncatedLogCounting Gstar 0 r = truncatedLogCounting M 0 r := by
          rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁, hdiv]
        rw [hG_eq]
        exact hCP1 r hr1
      have hG_b_le : ∀ {r : ℝ}, 1 ≤ r →
          truncatedLogCounting Gstar ((1 - h : ℂ) : WithTop ℂ) r ≤
            (distinctZeroCount P : ℝ) * characteristic (qShift q 0 f) ⊤ r + CP2 := by
        intro r hr1
        have hGqm1_c := codiscrete_ne_zero_of_not_eventually_zero hGqm1 hGqm1_ne
        have hrel : (fun z ↦ Gstar z - (1 - h)) =ᶠ[codiscrete ℂ] fun z ↦ (h * a⁻¹) * Mq z :=
          (hh.and hGqm1_c).mono fun z ⟨hzH, hzG⟩ ↦ by
            dsimp only [H] at hzH
            have h1z := (div_eq_iff hzG).mp hzH
            dsimp only [Gstar, Gstarq] at h1z ⊢
            linear_combination h1z
        have hG_eq : truncatedLogCounting Gstar ((1 - h : ℂ) : WithTop ℂ) r =
            truncatedLogCounting Mq 0 r := by
          have h1_eq : truncatedLogCounting Gstar ((1 - h : ℂ) : WithTop ℂ) r =
              truncatedLogCounting (fun z ↦ Gstar z - (1 - h)) 0 r := by
            rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁,
              valueDivisor_coe, valueDivisor_zero]
          rw [h1_eq, truncatedLogCounting_congr_codiscrete hrel]
          have hdiv : valueDivisor (fun z ↦ (h * a⁻¹) * Mq z) 0 = valueDivisor Mq 0 := by
            ext w
            have hm_prod : Meromorphic (fun z ↦ (h * a⁻¹) * Mq z) :=
              (Meromorphic.const (h * a⁻¹)).mul hMqm
            have hord_w : meromorphicOrderAt (fun z ↦ (h * a⁻¹) * Mq z) w =
                meromorphicOrderAt Mq w := by
              have heq : (fun z ↦ (h * a⁻¹) * Mq z) = (fun _ ↦ h * a⁻¹) * Mq := rfl
              have hc0 :=
                meromorphicOrderAt_const_ne_zero (mul_ne_zero hh0 (inv_ne_zero ha)) w
              rw [heq, meromorphicOrderAt_mul analyticAt_const.meromorphicAt (hMqm w), hc0,
                zero_add]
            simp only [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
              divisor_apply hm_prod.meromorphicOn (mem_univ w),
              divisor_apply hMqm.meromorphicOn (mem_univ w), hord_w]
          rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁, hdiv]
        rw [hG_eq]
        simpa [Mq, hfq] using hCP2 r hr1
      have hbound : ∀ᶠ r in atTop,
          ((P.natDegree : ℝ) - (2 * (distinctZeroCount P : ℝ) + 1)) * characteristic f ⊤ r ≤
            S_tot r := by
        filter_upwards [eventually_ge_atTop (1 : ℝ), hSMT] with r hr1 hr_SMT
        have hcard : (({0, 1 - h} : Finset ℂ).card : ℝ) = 2 := by
          rw [Finset.card_pair h0ne]; norm_num
        rw [hcard, Finset.sum_pair h0ne, WithTop.coe_zero] at hr_SMT
        have hram : 0 ≤ ramificationTruncatedLogCounting Gstar {0, 1 - h} r :=
          ramificationTruncatedLogCounting_nonneg Gstar {0, 1 - h} hr1
        have ht1 := hG_top_le hr1
        have ht2 := hG_zero_le hr1
        have ht3 := hG_b_le hr1
        dsimp only [S_tot]
        linarith
      have hc_pos : 0 < (P.natDegree : ℝ) - (2 * (distinctZeroCount P : ℝ) + 1) := by
        have : 2 * (distinctZeroCount P : ℝ) + 1 < (P.natDegree : ℝ) := by exact_mod_cast hn
        linarith
      have hcontra : IsLogSmallError f (characteristic f ⊤) := by
        refine IsLogSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).and hbound |>.mono
          fun r ⟨hr1, hr_bd⟩ ↦ ?_) (hS_tot.const_mul
            ((P.natDegree : ℝ) - (2 * (distinctZeroCount P : ℝ) + 1))⁻¹)
        have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
        rw [abs_of_nonneg hTf_nn]
        have hmul := mul_le_mul_of_nonneg_left hr_bd (inv_nonneg.mpr hc_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
        exact hmul.trans (le_abs_self _)
      exact not_isLogSmallError_characteristic_of_not_const hf hconst hcontra

/-- Entire specialization of `theorem2_3`: pointwise identity `P(f(z)) = P(f(q * z))` on `ℂ`. -/
theorem theorem2_3_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) {P : ℂ[X]} (hP : P ≠ 0)
    (hn : 2 * distinctZeroCount P + 1 < P.natDegree) {a : ℂ} (ha : a ≠ 0)
    (h1 : SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) a)
    (hinf : SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) ⊤)
    (z : ℂ) : P.eval (f z) = P.eval (f (q * z)) := by
  have heq := theorem2_3 (differentiable_meromorphic hf) hord hq hP hn ha h1 hinf
  have hL_cont : Continuous (fun w ↦ P.eval (f w)) :=
    (differentiable_polynomial_comp P hf).continuous
  have hR_cont : Continuous (fun w ↦ P.eval (f (q * w))) :=
    (differentiable_polynomial_comp P
      (hf.comp ((differentiable_const q).mul differentiable_id))).continuous
  have ht1 : Tendsto (fun w ↦ P.eval (f w)) (𝓝[≠] z) (𝓝 (P.eval (f z))) :=
    hL_cont.continuousAt.continuousWithinAt.tendsto
  have hheq0 : ∀ᶠ w in 𝓝[≠] z, P.eval (f w) = P.eval (f (q * w)) :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp heq z
  have ht2 : Tendsto (fun w ↦ P.eval (f w)) (𝓝[≠] z) (𝓝 (P.eval (f (q * z)))) :=
    hR_cont.continuousAt.continuousWithinAt.tendsto.congr' (hheq0.mono fun _ hw ↦ hw.symm)
  exact tendsto_nhds_unique ht1 ht2

/-- Non-vanishing example showing the zero-order growth hypothesis cannot be dropped in
value distribution of `q`-difference polynomials:
`(exp z)^n * (exp (-n * z) - exp z) - 1 = - exp ((n + 1) * z) ≠ 0` for every `n : ℕ` and `z : ℂ`.
-/
theorem remark2_2 {n : ℕ} (z : ℂ) :
    (Polynomial.X ^ n).eval (Complex.exp z) * qDiff (-(n : ℂ)) 0 Complex.exp z - 1 ≠ 0 := by
  have heq : (Polynomial.X ^ n).eval (Complex.exp z) * qDiff (-(n : ℂ)) 0 Complex.exp z - 1 =
      -Complex.exp (((n : ℂ) + 1) * z) := by
    simp only [Polynomial.eval_pow, Polynomial.eval_X, qDiff_apply, add_zero]
    rw [← Complex.exp_nat_mul, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : (n : ℂ) * z + -(n : ℂ) * z = 0 := by ring
    have h1 : (n : ℂ) * z + z = ((n : ℂ) + 1) * z := by ring
    rw [h0, h1, Complex.exp_zero]
    ring
  rw [heq]
  exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

/-- Empty zero set for the finite-order counterexample in `remark2_2`. -/
theorem remark2_2_zeroSet_empty (n : ℕ) :
    {z : ℂ | 0 < valueMultiplicity (fun w ↦ (Polynomial.X ^ n).eval (Complex.exp w) *
      qDiff (-(n : ℂ)) 0 Complex.exp w - 1) 0 z} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Nat.le_zero]
  let g : ℂ → ℂ := fun w ↦
    (Polynomial.X ^ n).eval (Complex.exp w) * qDiff (-(n : ℂ)) 0 Complex.exp w - 1
  have hg_eq : g = fun w ↦
      (Complex.exp w) ^ n * (Complex.exp (-(n : ℂ) * w + 0) - Complex.exp w) - 1 := by
    ext w
    simp [g]
  have hg_an : AnalyticAt ℂ g z := by
    rw [hg_eq]
    fun_prop
  have hg_mero : Meromorphic g := fun w ↦ by
    rw [hg_eq]
    fun_prop
  rw [valueMultiplicity_zero, divisor_apply hg_mero.meromorphicOn (mem_univ z),
    hg_an.meromorphicOrderAt_eq, hg_an.analyticOrderAt_eq_zero.mpr (remark2_2 z)]
  rfl

private lemma distinctZeroCount_X_pow {n : ℕ} (hn : 1 ≤ n) :
    distinctZeroCount (Polynomial.X ^ n) = 1 := by
  rw [distinctZeroCount_def, Polynomial.roots_X_pow,
    Multiset.toFinset_nsmul ({0} : Multiset ℂ) n (by omega),
    Multiset.toFinset_singleton, Finset.card_singleton]

private lemma eq_zero_of_codiscrete_of_continuous {g : ℂ → ℂ} (hg : Continuous g)
    (h0 : g =ᶠ[codiscrete ℂ] 0) (z : ℂ) : g z = 0 := by
  have hz : ∀ᶠ w in 𝓝[≠] z, g w = 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 z
  exact tendsto_nhds_unique hg.continuousAt.continuousWithinAt.tendsto
    (tendsto_const_nhds.congr' (hz.mono fun _ hw ↦ hw.symm))

private lemma one_codiscrete_ne_zero : ¬ ((fun _ : ℂ ↦ (1 : ℂ)) =ᶠ[codiscrete ℂ] 0) :=
  fun h ↦ one_ne_zero (eq_zero_of_codiscrete_of_continuous continuous_const h 0)

/-- Non-vacuity check: all hypotheses of `theorem2_3` and `theorem2_3_of_differentiable` hold
jointly on a genuine transcendental zero-order entire carrier (`jacobiZeroOrder 2`) with
nontrivial `q ≠ 1`, `P = X^4`, and `a = 1`. -/
theorem theorem2_3_nonvacuity :
    ∃ (f : ℂ → ℂ) (q : ℂ) (P : ℂ[X]) (a : ℂ),
      IsTranscendental f ∧ Differentiable ℂ f ∧ nevanlinnaOrder f = 0 ∧
        q ≠ 0 ∧ q ≠ 1 ∧ P ≠ 0 ∧ 2 * distinctZeroCount P + 1 < P.natDegree ∧ a ≠ 0 ∧
        SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) a ∧
        SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (q * z))) ⊤ ∧
        ∀ z : ℂ, P.eval (f z) = P.eval (f (q * z)) := by
  let f : ℂ → ℂ := jacobiZeroOrder 2
  let P : ℂ[X] := Polynomial.X ^ 4
  have hf_tr : IsTranscendental f := isTranscendental_jacobiZeroOrder (by omega)
  have hf_diff : Differentiable ℂ f := differentiable_jacobiZeroOrder 2
  have hord : nevanlinnaOrder f = 0 := nevanlinnaOrder_jacobiZeroOrder 2
  have hn : 2 * distinctZeroCount P + 1 < P.natDegree := by
    rw [show P = Polynomial.X ^ 4 from rfl, distinctZeroCount_X_pow (by decide),
      Polynomial.natDegree_X_pow]
    omega
  have hsymm : (fun z ↦ P.eval (f (-1 * z))) = fun z ↦ P.eval (f z) := by
    ext z; simp only [f, jacobiZeroOrder_mul_root (by norm_num : (-1 : ℂ) ^ 2 = 1) z]
  have h1 : SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (-1 * z))) 1 := by
    rw [hsymm]; exact (sharesValueCM_iff _ _ _).mpr fun _ ↦ rfl
  have hinf : SharesValueCM (fun z ↦ P.eval (f z)) (fun z ↦ P.eval (f (-1 * z))) ⊤ := by
    rw [hsymm]; exact (sharesValueCM_iff _ _ _).mpr fun _ ↦ rfl
  exact ⟨f, -1, P, 1, hf_tr, hf_diff, hord, by norm_num, by norm_num,
    pow_ne_zero 4 Polynomial.X_ne_zero, hn, one_ne_zero, h1, hinf,
    theorem2_3_of_differentiable hf_diff hord (by norm_num) (pow_ne_zero 4 Polynomial.X_ne_zero)
      hn one_ne_zero h1 hinf⟩

/-- Joint non-vacuity of `theorem2_1_meromorphic` and `theorem2_1_entire` on
`f = jacobiZeroOrder 2`, `k = 1`, `a = 1`, `q = (1, -1)`, `c = 0`, `P = X^9`, and `α = 1`. -/
theorem theorem2_1_nonvacuity :
    ∃ (f : ℂ → ℂ) (k : ℕ) (a q c : ℕ → ℂ) (P : ℂ[X]) (α : ℂ → ℂ),
      1 ≤ k ∧ IsTranscendental f ∧ Differentiable ℂ f ∧ nevanlinnaOrder f = 0 ∧
        (∀ j ≤ k, q j ≠ 0) ∧ q 1 ≠ 1 ∧ ¬ (linearQShift k a q c f =ᶠ[codiscrete ℂ] 0) ∧
        P ≠ 0 ∧ distinctZeroCount P + 3 * k + 4 < P.natDegree ∧
        distinctZeroCount P + k < P.natDegree ∧
        ¬ (α =ᶠ[codiscrete ℂ] 0) ∧ ValueDistribution.IsSmallFunction f α ∧
        {z : ℂ |
          0 < valueMultiplicity (fun w ↦ P.eval (f w) * linearQShift k a q c f w - α w) 0 z
        }.Infinite := by
  let q : ℕ → ℂ := fun j ↦ if j = 0 then 1 else -1
  have hf_tr := isTranscendental_jacobiZeroOrder (d := 2) (by decide)
  have hf_diff := differentiable_jacobiZeroOrder 2
  have hord := nevanlinnaOrder_jacobiZeroOrder 2
  have hq0 : ∀ j ≤ 1, q j ≠ 0 := fun j _ ↦ by dsimp [q]; split_ifs <;> norm_num
  have hL_eq : linearQShift 1 (fun _ ↦ 1) q (fun _ ↦ 0) (jacobiZeroOrder 2) =
      fun z ↦ 2 * jacobiZeroOrder 2 z := by
    ext z
    simp only [linearQShift_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, qShift_apply, q, ↓reduceIte, one_ne_zero, one_mul, add_zero]
    rw [jacobiZeroOrder_mul_root (by norm_num : (-1 : ℂ) ^ 2 = 1) z]; ring
  have hL : ¬ (linearQShift 1 (fun _ ↦ 1) q (fun _ ↦ 0) (jacobiZeroOrder 2) =ᶠ[codiscrete ℂ] 0) :=
    fun h0 ↦ hf_tr.not_eventuallyEq_codiscrete_const ⟨0, h0.mono fun z hz ↦ by
      rw [hL_eq] at hz; exact (mul_eq_zero.mp hz).resolve_left (by norm_num)⟩
  have hP : (Polynomial.X ^ 9 : ℂ[X]) ≠ 0 := pow_ne_zero 9 Polynomial.X_ne_zero
  have hm : distinctZeroCount (Polynomial.X ^ 9) = 1 := distinctZeroCount_X_pow (by decide)
  have hdeg : (Polynomial.X ^ 9 : ℂ[X]).natDegree = 9 := Polynomial.natDegree_X_pow 9
  have hα := ValueDistribution.IsSmallFunction.const hf_tr 1
  exact ⟨_, 1, _, q, _, Polynomial.X ^ 9, _, le_rfl, hf_tr, hf_diff, hord, hq0,
    by simp [q]; norm_num, hL, hP, by omega, by omega, one_codiscrete_ne_zero, hα,
    theorem2_1_meromorphic hf_tr hord hq0 hL hP (by omega) one_codiscrete_ne_zero hα⟩

/-- Joint non-vacuity of `theorem2_2_meromorphic` and `theorem2_2_entire` on
`f = jacobiZeroOrder 2`, `k = 1`, `a = 1`, `q = Complex.I`, `c = 0`, `P = X^13`, and `α = 1`. -/
theorem theorem2_2_nonvacuity :
    ∃ (f : ℂ → ℂ) (k : ℕ) (a q c : ℕ → ℂ) (P : ℂ[X]) (α : ℂ → ℂ),
      1 ≤ k ∧ IsTranscendental f ∧ Differentiable ℂ f ∧ nevanlinnaOrder f = 0 ∧
        (∀ j ≤ k, q j ≠ 0) ∧ q 0 ≠ 1 ∧ ¬ (linearQDiff k a q c f =ᶠ[codiscrete ℂ] 0) ∧
        P ≠ 0 ∧ distinctZeroCount P + 5 * k + 6 < P.natDegree ∧
        distinctZeroCount P + 2 * k + 2 < P.natDegree ∧
        ¬ (α =ᶠ[codiscrete ℂ] 0) ∧ ValueDistribution.IsSmallFunction f α ∧
        {z : ℂ |
          0 < valueMultiplicity (fun w ↦ P.eval (f w) * linearQDiff k a q c f w - α w) 0 z
        }.Infinite := by
  have hf_tr := isTranscendental_jacobiZeroOrder (d := 2) (by decide)
  have hf_diff := differentiable_jacobiZeroOrder 2
  have hord := nevanlinnaOrder_jacobiZeroOrder 2
  have hq0 : ∀ j ≤ 1, (fun _ : ℕ ↦ Complex.I) j ≠ 0 := fun _ _ ↦ Complex.I_ne_zero
  have hL : ¬ (linearQDiff 1 (fun _ ↦ 1) (fun _ ↦ Complex.I) (fun _ ↦ 0)
      (jacobiZeroOrder 2) =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ by
    have hz1 := eq_zero_of_codiscrete_of_continuous
      (differentiable_linearQDiff hf_diff 1 _ _ _).continuous h0 1
    simp only [linearQDiff_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, qDiff_apply, mul_one, add_zero, one_mul] at hz1
    have hfi : jacobiZeroOrder 2 Complex.I = jacobiZeroOrder 2 1 := by linear_combination hz1 / 2
    let u : ℕ → ℝ := fun n ↦ ((2 : ℝ) ^ (n ^ 2))⁻¹
    let v : ℕ → ℝ := fun n ↦ ((2 : ℝ) ^ (n ^ 2))⁻¹ * (-1 : ℝ) ^ n
    have hu : Summable u := Summable.of_nonneg_of_le (f := fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n)
      (fun _ ↦ by positivity) (fun n ↦ by
        rw [inv_pow]
        exact inv_anti₀ (by positivity)
          (pow_le_pow_right₀ one_le_two (Nat.le_self_pow two_ne_zero n)))
      (by simpa [one_div] using summable_geometric_two)
    have hv : Summable v := hu.of_norm_bounded fun n ↦ by simp [u, v]
    have hj1 : jacobiZeroOrder 2 1 = ((∑' n : ℕ, u n : ℝ) : ℂ) := by
      rw [jacobiZeroOrder_def, Complex.ofReal_tsum]; congr 1; ext n; simp [u]
    have hjI : jacobiZeroOrder 2 Complex.I = ((∑' n : ℕ, v n : ℝ) : ℂ) := by
      rw [jacobiZeroOrder_def, Complex.ofReal_tsum]
      congr 1; ext n; rw [pow_mul, Complex.I_sq]; simp [v]
    have htsum : ∑' n : ℕ, (u n - v n) = 0 := by
      rw [Summable.tsum_sub hu hv, sub_eq_zero]
      exact Complex.ofReal_injective (hj1.symm.trans (hfi.symm.trans hjI))
    have hnn : ∀ n : ℕ, 0 ≤ u n - v n := fun n ↦ by
      rcases neg_one_pow_eq_or ℝ n with h | h <;> simp [u, v, h]
    linarith [(hu.sub hv).le_tsum 1 fun n _ ↦ hnn n, show (1 : ℝ) ≤ u 1 - v 1 by norm_num [u, v]]
  have hP : (Polynomial.X ^ 13 : ℂ[X]) ≠ 0 := pow_ne_zero 13 Polynomial.X_ne_zero
  have hm : distinctZeroCount (Polynomial.X ^ 13) = 1 := distinctZeroCount_X_pow (by decide)
  have hdeg : (Polynomial.X ^ 13 : ℂ[X]).natDegree = 13 := Polynomial.natDegree_X_pow 13
  have hα := ValueDistribution.IsSmallFunction.const hf_tr 1
  exact ⟨_, 1, _, _, _, Polynomial.X ^ 13, _, le_rfl, hf_tr, hf_diff, hord, hq0,
    fun h ↦ by simpa using congr_arg Complex.im h, hL, hP, by omega, by omega,
    one_codiscrete_ne_zero, hα,
    theorem2_2_meromorphic hf_tr hord hq0 hL hP (by omega) one_codiscrete_ne_zero hα⟩

/-- Finite-order sharpness check (`Remark 2.2`, `\ref{r1.1a}`, `main.tex:133-135`) at `n = 4`:
`f = Complex.exp`, `q = -(4 : ℂ) ≠ 0`, `P = X^4` (`distinctZeroCount P + 2 * 0 + 2 < 4`), and
`α = 1` satisfy every hypothesis of `theorem2_2_entire` (for `k = 0`) except zero order
(`nevanlinnaOrder Complex.exp = 1`), yet the zero set is empty. -/
theorem remark2_2_finiteOrder_witness :
    let f : ℂ → ℂ := Complex.exp
    let q : ℂ := -(4 : ℂ)
    let P : ℂ[X] := Polynomial.X ^ 4
    let α : ℂ → ℂ := fun _ ↦ 1
    IsTranscendental f ∧ Differentiable ℂ f ∧ nevanlinnaOrder f = 1 ∧
      q ≠ 0 ∧ ¬ (qDiff q 0 f =ᶠ[codiscrete ℂ] 0) ∧
      P ≠ 0 ∧ distinctZeroCount P + 2 * 0 + 2 < P.natDegree ∧
      ¬ (α =ᶠ[codiscrete ℂ] 0) ∧ ValueDistribution.IsSmallFunction f α ∧
      {z : ℂ | 0 < valueMultiplicity (fun w ↦ P.eval (f w) * qDiff q 0 f w - α w) 0 z} = ∅ := by
  have hm : distinctZeroCount (Polynomial.X ^ 4) = 1 := distinctZeroCount_X_pow (by decide)
  have hdeg : (Polynomial.X ^ 4 : ℂ[X]).natDegree = 4 := Polynomial.natDegree_X_pow 4
  have hq_ne : ¬ (qDiff (-(4 : ℂ)) 0 Complex.exp =ᶠ[codiscrete ℂ] 0) := fun h0 ↦ by
    have h1 := eq_zero_of_codiscrete_of_continuous
      (differentiable_qDiff Complex.differentiable_exp (-(4 : ℂ)) 0).continuous h0 1
    simp only [qDiff_apply, mul_one, add_zero, sub_eq_zero] at h1
    have hre := congr_arg Complex.re h1
    rw [show (-(4 : ℂ)) = ((-4 : ℝ) : ℂ) by norm_num, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      Complex.exp_ofReal_re, Complex.exp_ofReal_re] at hre
    exact (Real.exp_lt_exp.mpr (by norm_num : (-4 : ℝ) < 1)).ne hre
  exact ⟨isTranscendental_exp, Complex.differentiable_exp, nevanlinnaOrder_cexp, by norm_num,
    hq_ne, pow_ne_zero 4 Polynomial.X_ne_zero, by omega, one_codiscrete_ne_zero,
    ValueDistribution.IsSmallFunction.const isTranscendental_exp 1, remark2_2_zeroSet_empty 4⟩

end UniquenessAndRemark

end Papers.arxiv_2103_03630
