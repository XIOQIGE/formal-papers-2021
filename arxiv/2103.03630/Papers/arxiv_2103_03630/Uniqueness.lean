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

public import Papers.arxiv_2103_03630.UniquenessCore
public import Papers.arxiv_2103_03630.ValueDistribution

import PaperLib.Analysis.Nevanlinna.RamifiedSecondMain
import PaperLib.Analysis.Nevanlinna.RationalFunction
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Weighted Set-Sharing Uniqueness, Remarks, and Examples for `arXiv:2103.03630`

Formalizes the weighted two-set uniqueness results (Theorems 2.4 and 2.5), remarks (Remarks 2.1,
2.3, and 2.4), sharp algebraic examples (Examples 2.1 and 2.2), and non-vacuity witnesses on
transcendental zero-order entire functions for Haldar (`arXiv:2103.03630v1`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2103_03630.theorem2_4`,
  `Papers.arxiv_2103_03630.theorem2_4_of_differentiable`,
  `Papers.arxiv_2103_03630.theorem2_4_of_odd`,
  `Papers.arxiv_2103_03630.theorem2_4_single`:
  uniqueness `L_k(f, Δ) = t * f` (`t^n = 1`) for non-constant zero-order meromorphic `f` sharing
  `(S₁, 1)` and `(S₂, 0)` when `n ≥ 7` (`\ref{t1}`, `main.tex:125-127`).
* `Papers.arxiv_2103_03630.theorem2_5`,
  `Papers.arxiv_2103_03630.theorem2_5_of_differentiable`,
  `Papers.arxiv_2103_03630.theorem2_5_of_odd`,
  `Papers.arxiv_2103_03630.theorem2_5_single`:
  uniqueness `L_k(f, Δ) = t * f` (`t^n = 1`) when sharing `(S₁, 2)` and `(S₂, 0)` with `n ≥ 6`
  (`\ref{t2}`, `main.tex:128-129`).
* `Papers.arxiv_2103_03630.remark2_1_theoremC_meromorphic`,
  `Papers.arxiv_2103_03630.remark2_1_theoremC_entire`,
  `Papers.arxiv_2103_03630.remark2_1_theoremD_meromorphic`,
  `Papers.arxiv_2103_03630.remark2_1_theoremD_entire`:
  specialization of Theorems 2.1–2.2 (`k = 0`) recovering Theorems C–D (`\ref{r1.1}`).
* `Papers.arxiv_2103_03630.remark2_3_theoremE_pow`,
  `Papers.arxiv_2103_03630.remark2_3_theoremE`, `Papers.arxiv_2103_03630.remark2_4`:
  recovery of Theorem E (`P = X^n`, `n ≥ 4`) and its two-set CM form (`\ref{r1.2}`, `\ref{r1.3}`).
* `Papers.arxiv_2103_03630.example2_1`, `Papers.arxiv_2103_03630.example2_1_exists`,
  `Papers.arxiv_2103_03630.example2_2`, `Papers.arxiv_2103_03630.example2_2_exists`:
  sharp entire (`z^m`) and meromorphic (`z^(-m)`) equality witnesses (`main.tex:142-146`).
* `Papers.arxiv_2103_03630.theorem2_4_nonvacuity`,
  `Papers.arxiv_2103_03630.theorem2_5_nonvacuity`:
  joint satisfiability on `z * jacobiZeroOrder 6 z` with nontrivial `t ≠ 1, t ≠ -1`.

## Source correspondence

Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
Sharing Two Sets*, `arXiv:2103.03630v1`, `main.tex`,
Section 2 (Theorems 2.4–2.5, Remarks 2.1, 2.3–2.4, Examples 2.1–2.2) and Section 4 (proofs).

## Source notes

* Remark 2.1 / Theorem D (`main.tex:101-102, 130-132`): recovering Theorem D from Theorem 2.2
  (`k = 0, a₀ = 1`) requires `f(qz + η) - f(z) ≢ 0` (e.g., `jacobiZeroOrder 2` is even so
  `f(-z) - f(z) = 0`), made explicit as `hdiff` in `remark2_1_theoremD_meromorphic` and
  `remark2_1_theoremD_entire`.
* Theorems 2.4 and 2.5 (`\ref{t1}`, `\ref{t2}`, `main.tex:125-129`) state `t ≠ -1` for arbitrary
  linear `q`-difference operators `L_k(f, Δ)`; when `n` is positive and even, `L_1(f, Δ) = -f`
  and `L_0(f, Δ) = -f` (`a₀ = 1/2`) give `t = -1` (formalized in `Errata.lean`). The repaired
  statements `theorem2_4` and `theorem2_5` establish `t^n = 1`, while
  `theorem2_4_of_odd`/`theorem2_5_of_odd` (`Odd n`) and `theorem2_4_single`/`theorem2_5_single`
  (`qDiff q₀ c₀ f`, `a₀ = 1`) recover `t ≠ -1`.
* Both `Example 2.1` (`main.tex:142-143`, `q = (1 + ω)^(1/m)`) and `Example 2.2`
  (`main.tex:145-146`, `q = (1 + ω)^(-1/m)`) place `ω ≠ -1` in the conclusion while requiring
  `1 + ω ≠ 0` (`ω ≠ -1`) in the setup when `n = 6` (`(-1)^6 = 1`); `example2_1` and
  `example2_2` take `hω1 : ω ≠ -1` as an explicit hypothesis, and `example2_1_exists` /
  `example2_2_exists` construct witnesses for all `1 ≤ m` and `3 ≤ n`.
* In `main.tex:255`, the proof of Theorem 2.4 finishes at `C = 1` (Subcase 2.2.2.2.1) without
  treating `C ≠ 1` (Subcase 2.2.2.2.2); the `C ≠ 1` subcase is proved in `UniquenessCore.lean`.
-/

public section

open Complex Filter Function MeromorphicOn Polynomial Set Topology ValueDistribution

namespace Papers.arxiv_2103_03630

/-! ### Private Continuity, Shift, and Sharing Helpers -/

section Helpers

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

private lemma eq_forall_of_codiscrete_of_continuous {g h : ℂ → ℂ} (hg : Continuous g)
    (hh : Continuous h) (heq : g =ᶠ[codiscrete ℂ] h) (z : ℂ) : g z = h z := by
  have ht1 : Tendsto g (𝓝[≠] z) (𝓝 (g z)) := hg.continuousAt.continuousWithinAt.tendsto
  have hnhds : ∀ᶠ w in 𝓝[≠] z, g w = h w :=
    Filter.eventually_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp heq z)
  have ht2 : Tendsto g (𝓝[≠] z) (𝓝 (h z)) :=
    hh.continuousAt.continuousWithinAt.tendsto.congr' (hnhds.mono fun _ hw ↦ hw.symm)
  exact tendsto_nhds_unique ht1 ht2

private lemma ne_neg_one_of_single_qDiff {f : ℂ → ℂ}
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {q₀ : ℂ} (hq₀ : q₀ ≠ 0) (c₀ : ℂ) {t : ℂ}
    (ht : linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q₀) (fun _ ↦ c₀) f =ᶠ[codiscrete ℂ]
      fun z ↦ t * f z) : t ≠ -1 := by
  intro ht1
  subst ht1
  have hshift0 : (fun z ↦ f (q₀ * z + c₀)) =ᶠ[codiscrete ℂ] 0 :=
    ht.mono fun z hz ↦ by
      have hL : f (q₀ * z + c₀) - f z = (-1 : ℂ) * f z := by
        simpa [linearQDiff_apply, Nat.zero_add, Finset.sum_range_one, qDiff_apply] using hz
      change f (q₀ * z + c₀) = 0
      linear_combination hL
  have hf0 : f =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) :=
    (eventually_codiscrete_qShift (inv_ne_zero hq₀) (-(q₀⁻¹ * c₀)) hshift0).mono fun z hz ↦ by
      have hid : q₀ * (q₀⁻¹ * z + -(q₀⁻¹ * c₀)) + c₀ = z := by field_simp [hq₀]; ring
      simpa [hid] using hz
  exact hfnc ⟨0, hf0⟩

private lemma sharesSet_const_mul_S1 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {a₀ : ℂ} (ha₀ : a₀ ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) {t : ℂ} (ht : t ^ n = 1) (w : ℕ∞) :
    SharesSetWithWeight f (fun z ↦ t * f z) (rootSetTop a₀ n) w := by
  have ht_ne : t ≠ 0 := fun h0 ↦ by
    subst h0
    rw [zero_pow (by omega)] at ht
    exact zero_ne_one ht
  have htm : Meromorphic (fun z ↦ t * f z) := (Meromorphic.const t).mul hf
  have htnc : ¬ ∃ c : ℂ, (fun z ↦ t * f z) =ᶠ[codiscrete ℂ] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    exact hfnc ⟨t⁻¹ * c, hc.mono fun z hz ↦ by
      have htz : t * f z = c := hz
      field_simp [ht_ne]
      linear_combination htz⟩
  rw [sharesSet_S1_iff hf htm hfnc htnc ha₀ hn w]
  have hpow : (fun z ↦ (f z / a₀) ^ n) = fun z ↦ (t * f z / a₀) ^ n := by
    ext z
    rw [mul_div_assoc, mul_pow, ht, one_mul]
  rw [← hpow]
  exact SharesValueWithWeight.refl _ _ _

private lemma sharesSet_const_mul_S2 {f : ℂ → ℂ} {t : ℂ} (ht : t ≠ 0) (w : ℕ∞) :
    SharesSetWithWeight f (fun z ↦ t * f z) inftySet w := by
  rw [sharesSet_S2_iff, sharesValueWithWeight_def]
  intro z
  have hdiv : divisor (fun z ↦ t * f z) Set.univ = divisor f Set.univ := by
    have hsm : (fun z ↦ t * f z) = t • f := by ext w; simp
    rw [hsm]
    exact divisor_const_smul ht
  rw [valueMultiplicity_top, valueMultiplicity_top, hdiv]

private lemma not_const_id_pow {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ w : ℂ, (fun z : ℂ ↦ z ^ m) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  have hc : Continuous (fun z : ℂ ↦ z ^ m) := by fun_prop
  have h0 := eq_forall_of_codiscrete_of_continuous hc continuous_const hw 0
  have h1 := eq_forall_of_codiscrete_of_continuous hc continuous_const hw 1
  simp only [zero_pow (by omega : m ≠ 0), one_pow] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

private lemma not_const_id_pow_inv {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ w : ℂ, (fun z : ℂ ↦ (z ^ m)⁻¹) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  have h1 : (fun z : ℂ ↦ (z ^ m)⁻¹) = (fun z : ℂ ↦ z ^ m)⁻¹ := rfl
  have hord : meromorphicOrderAt (fun z : ℂ ↦ (z ^ m)⁻¹) 0 = (-(m : ℤ) : ℤ) := by
    have han0 : AnalyticAt ℂ (fun z : ℂ ↦ z ^ m) 0 := by fun_prop
    have han : analyticOrderAt (fun z : ℂ ↦ z ^ m) 0 = m := by
      have hp : (fun z : ℂ ↦ z ^ m) = (id : ℂ → ℂ) ^ m := rfl
      rw [hp, analyticOrderAt_pow analyticAt_id, analyticOrderAt_id, nsmul_one]
    rw [h1, meromorphicOrderAt_inv, han0.meromorphicOrderAt_eq, han]
    rfl
  rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hw 0)] at hord
  by_cases hw0 : w = 0
  · subst hw0
    have htop : meromorphicOrderAt (fun _ : ℂ ↦ (0 : ℂ)) 0 = ⊤ := by
      rw [meromorphicOrderAt_eq_top_iff]; exact Eventually.of_forall fun _ ↦ rfl
    rw [htop] at hord
    exact WithTop.top_ne_coe hord
  · have hzero : meromorphicOrderAt (fun _ : ℂ ↦ w) 0 = 0 := by
      rw [(analyticAt_const (v := w) (x := (0 : ℂ))).meromorphicOrderAt_eq,
        (analyticAt_const (v := w) (x := (0 : ℂ))).analyticOrderAt_eq_zero.mpr hw0]
      rfl
    rw [hzero] at hord
    have hZ : (0 : ℤ) = -(m : ℤ) := WithTop.coe_injective hord
    omega

private lemma exists_nontrivial_root_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ ω : ℂ, ω ^ n = 1 ∧ ω ≠ 1 ∧ ω ≠ -1 := by
  let θ : ℝ := 2 * Real.pi / n
  let ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    exact div_pos (by positivity) (Nat.cast_pos.mpr (by omega))
  have hθ_lt : θ < Real.pi := by
    dsimp only [θ]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have him : 0 < ω.im := by
    dsimp only [ω]
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  refine ⟨ω, ?_, ?_, ?_⟩
  · dsimp only [ω, θ]
    rw [← Complex.exp_nat_mul]
    have hmul : (n : ℂ) * (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      push_cast
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    rw [hmul, Complex.exp_two_pi_mul_I]
  · intro h1
    rw [h1, Complex.one_im] at him
    exact lt_irrefl 0 him
  · intro h1
    rw [h1, Complex.neg_im, Complex.one_im, neg_zero] at him
    exact lt_irrefl 0 him

private lemma exists_pow_eq_of_ne_zero {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : w ≠ 0) :
    ∃ q : ℂ, q ≠ 0 ∧ q ^ m = w := by
  let q : ℂ := Complex.exp (Complex.log w / (m : ℂ))
  refine ⟨q, Complex.exp_ne_zero _, ?_⟩
  dsimp only [q]
  rw [← Complex.exp_nat_mul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hm0, Complex.exp_log hw]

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

end Helpers

/-! ### Weighted Two-Set Uniqueness (Theorems 2.4 and 2.5) -/

section WeightedUniqueness

/-- Repaired Theorem 2.4 (`\ref{t1}`, `main.tex:125-127`): if non-constant zero-order meromorphic
`f` and `L_k(f, Δ)` share `(S₁, 1)` and `(S₂, 0)` with `7 ≤ n`, then `L_k(f, Δ) = t * f`
codiscretely for some `t : ℂ` with `t ^ n = 1`. -/
theorem theorem2_4 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k n : ℕ) (hn : 7 ≤ n) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 1)
    (hS2 : SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0) :
    ∃ t : ℂ, t ^ n = 1 ∧ linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z :=
  uniqueness_of_sharesSet_weight hf hfnc hord k 1 n (Or.inl ⟨rfl, hn⟩) a q c hq ha₀ hS1 hS2

/-- Entire specialization of Theorem 2.4: pointwise identity `L_k(f, Δ)(z) = t * f z` on `ℂ`. -/
theorem theorem2_4_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k n : ℕ) (hn : 7 ≤ n) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 1)
    (hS2 : SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0) :
    ∃ t : ℂ, t ^ n = 1 ∧ ∀ z : ℂ, linearQDiff k a q c f z = t * f z := by
  have hfm : Meromorphic f :=
    fun z ↦ ((hf.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  obtain ⟨t, htn, heq⟩ := theorem2_4 hfm hfnc hord k n hn a q c hq ha₀ hS1 hS2
  refine ⟨t, htn, fun z ↦ eq_forall_of_codiscrete_of_continuous
    (differentiable_linearQDiff hf k a q c).continuous
    ((differentiable_const t).mul hf).continuous heq z⟩

/-- Odd-`n` recovery of the `t ≠ -1` clause in Theorem 2.4 (`\ref{t1}`, `main.tex:125-127`). -/
theorem theorem2_4_of_odd {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k n : ℕ) (hn : 7 ≤ n) (hn_odd : Odd n) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 1)
    (hS2 : SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0) :
    ∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧
      linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z := by
  obtain ⟨t, htn, heq⟩ := theorem2_4 hf hfnc hord k n hn a q c hq ha₀ hS1 hS2
  refine ⟨t, htn, ?_, heq⟩
  intro hneg
  subst hneg
  rw [hn_odd.neg_one_pow] at htn
  norm_num at htn

/-- Single-difference (`k = 0, a 0 = 1`) form of Theorem 2.4 (`qDiff q₀ c₀ f`), where `t ≠ -1`
holds for every `n ≥ 7`. -/
theorem theorem2_4_single {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    {n : ℕ} (hn : 7 ≤ n) {q₀ : ℂ} (hq₀ : q₀ ≠ 0) (c₀ : ℂ) {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (qDiff q₀ c₀ f) (rootSetTop a₀ n) 1)
    (hS2 : SharesSetWithWeight f (qDiff q₀ c₀ f) inftySet 0) :
    ∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧ qDiff q₀ c₀ f =ᶠ[codiscrete ℂ] fun z ↦ t * f z := by
  have hL_eq : linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q₀) (fun _ ↦ c₀) f = qDiff q₀ c₀ f := by
    ext z; simp [linearQDiff_apply]
  have hS1' : SharesSetWithWeight f
      (linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q₀) (fun _ ↦ c₀) f) (rootSetTop a₀ n) 1 := by
    rwa [hL_eq]
  have hS2' : SharesSetWithWeight f
      (linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q₀) (fun _ ↦ c₀) f) inftySet 0 := by
    rwa [hL_eq]
  obtain ⟨t, htn, heq⟩ := theorem2_4 hf hfnc hord 0 n hn (fun _ ↦ 1) (fun _ ↦ q₀) (fun _ ↦ c₀)
    (fun _ _ ↦ hq₀) ha₀ hS1' hS2'
  refine ⟨t, htn, ne_neg_one_of_single_qDiff hfnc hq₀ c₀ heq, ?_⟩
  rwa [← hL_eq]

/-- Repaired Theorem 2.5 (`\ref{t2}`, `main.tex:128-129`): if non-constant zero-order meromorphic
`f` and `L_k(f, Δ)` share `(S₁, 2)` and `(S₂, 0)` with `6 ≤ n`, then `L_k(f, Δ) = t * f`
codiscretely for some `t : ℂ` with `t ^ n = 1`. -/
theorem theorem2_5 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k n : ℕ) (hn : 6 ≤ n) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 2)
    (hS2 : SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0) :
    ∃ t : ℂ, t ^ n = 1 ∧ linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z :=
  uniqueness_of_sharesSet_weight hf hfnc hord k 2 n (Or.inr ⟨le_rfl, hn⟩) a q c hq ha₀ hS1 hS2

/-- Entire specialization of Theorem 2.5: pointwise identity `L_k(f, Δ)(z) = t * f z` on `ℂ`. -/
theorem theorem2_5_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k n : ℕ) (hn : 6 ≤ n) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 2)
    (hS2 : SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0) :
    ∃ t : ℂ, t ^ n = 1 ∧ ∀ z : ℂ, linearQDiff k a q c f z = t * f z := by
  have hfm : Meromorphic f :=
    fun z ↦ ((hf.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  obtain ⟨t, htn, heq⟩ := theorem2_5 hfm hfnc hord k n hn a q c hq ha₀ hS1 hS2
  refine ⟨t, htn, fun z ↦ eq_forall_of_codiscrete_of_continuous
    (differentiable_linearQDiff hf k a q c).continuous
    ((differentiable_const t).mul hf).continuous heq z⟩

/-- Odd-`n` recovery of the `t ≠ -1` clause in Theorem 2.5 (`\ref{t2}`, `main.tex:128-129`). -/
theorem theorem2_5_of_odd {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k n : ℕ) (hn : 6 ≤ n) (hn_odd : Odd n) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 2)
    (hS2 : SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0) :
    ∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧
      linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun z ↦ t * f z := by
  obtain ⟨t, htn, heq⟩ := theorem2_5 hf hfnc hord k n hn a q c hq ha₀ hS1 hS2
  refine ⟨t, htn, ?_, heq⟩
  intro hneg
  subst hneg
  rw [hn_odd.neg_one_pow] at htn
  norm_num at htn

/-- Single-difference (`k = 0, a 0 = 1`) form of Theorem 2.5 (`qDiff q₀ c₀ f`), where `t ≠ -1`
holds for every `n ≥ 6`. -/
theorem theorem2_5_single {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    {n : ℕ} (hn : 6 ≤ n) {q₀ : ℂ} (hq₀ : q₀ ≠ 0) (c₀ : ℂ) {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (qDiff q₀ c₀ f) (rootSetTop a₀ n) 2)
    (hS2 : SharesSetWithWeight f (qDiff q₀ c₀ f) inftySet 0) :
    ∃ t : ℂ, t ^ n = 1 ∧ t ≠ -1 ∧ qDiff q₀ c₀ f =ᶠ[codiscrete ℂ] fun z ↦ t * f z := by
  have hL_eq : linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q₀) (fun _ ↦ c₀) f = qDiff q₀ c₀ f := by
    ext z; simp [linearQDiff_apply]
  have hS1' : SharesSetWithWeight f
      (linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q₀) (fun _ ↦ c₀) f) (rootSetTop a₀ n) 2 := by
    rwa [hL_eq]
  have hS2' : SharesSetWithWeight f
      (linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q₀) (fun _ ↦ c₀) f) inftySet 0 := by
    rwa [hL_eq]
  obtain ⟨t, htn, heq⟩ := theorem2_5 hf hfnc hord 0 n hn (fun _ ↦ 1) (fun _ ↦ q₀) (fun _ ↦ c₀)
    (fun _ _ ↦ hq₀) ha₀ hS1' hS2'
  refine ⟨t, htn, ne_neg_one_of_single_qDiff hfnc hq₀ c₀ heq, ?_⟩
  rwa [← hL_eq]

end WeightedUniqueness

/-! ### Remarks 2.1, 2.3, and 2.4 (`main.tex:130-139`) -/

section Remarks

/-- Remark 2.1 (`\ref{r1.1}`, `main.tex:130-132`): specializing `theorem2_1_meromorphic` to
`k = 0, a₀ = 1` recovers Theorem C (meromorphic case, `n > m + 4`). -/
theorem remark2_1_theoremC_meromorphic {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (η : ℂ) {P : ℂ[X]} (hP : P ≠ 0)
    (hn : distinctZeroCount P + 4 < P.natDegree) {α : ℂ → ℂ}
    (hα_ne : ¬ (α =ᶠ[codiscrete ℂ] 0)) (hα_small : ValueDistribution.IsSmallFunction f α) :
    {z : ℂ | 0 < valueMultiplicity (fun w ↦ P.eval (f w) * f (q * w + η) - α w) 0 z}.Infinite
    := by
  have hL : ¬ (linearQShift 0 (fun _ ↦ 1) (fun _ ↦ q) (fun _ ↦ η) f =ᶠ[codiscrete ℂ] 0) := by
    intro h0
    have h0' : (fun z ↦ f (q * z + η)) =ᶠ[codiscrete ℂ] 0 :=
      h0.mono fun z hz ↦ by
        simpa [linearQShift_apply, Nat.zero_add, Finset.sum_range_one, qShift_apply] using hz
    refine hf.not_eventuallyEq_codiscrete_const ⟨0, ?_⟩
    refine (eventually_codiscrete_qShift (inv_ne_zero hq) (-(q⁻¹ * η)) h0').mono fun z hz ↦ ?_
    have hid : q * (q⁻¹ * z + -(q⁻¹ * η)) + η = z := by field_simp [hq]; ring
    simpa [hid] using hz
  have hres := theorem2_1_meromorphic hf hord (k := 0) (a := fun _ ↦ 1) (q := fun _ ↦ q)
    (c := fun _ ↦ η) (fun _ _ ↦ hq) hL hP (by simpa using hn) hα_ne hα_small
  simpa [linearQShift_apply, Nat.zero_add, Finset.sum_range_one, qShift_apply] using hres

/-- Remark 2.1 (`\ref{r1.1}`, `main.tex:130-132`): specializing `theorem2_1_entire` to `k = 0`
recovers Theorem C (entire case, `n > m`). -/
theorem remark2_1_theoremC_entire {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hf_diff : Differentiable ℂ f) (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0)
    (η : ℂ) {P : ℂ[X]} (hP : P ≠ 0) (hn : distinctZeroCount P < P.natDegree) {α : ℂ → ℂ}
    (hα_ne : ¬ (α =ᶠ[codiscrete ℂ] 0)) (hα_small : ValueDistribution.IsSmallFunction f α) :
    {z : ℂ | 0 < valueMultiplicity (fun w ↦ P.eval (f w) * f (q * w + η) - α w) 0 z}.Infinite
    := by
  have hL : ¬ (linearQShift 0 (fun _ ↦ 1) (fun _ ↦ q) (fun _ ↦ η) f =ᶠ[codiscrete ℂ] 0) := by
    intro h0
    have h0' : (fun z ↦ f (q * z + η)) =ᶠ[codiscrete ℂ] 0 :=
      h0.mono fun z hz ↦ by
        simpa [linearQShift_apply, Nat.zero_add, Finset.sum_range_one, qShift_apply] using hz
    refine hf.not_eventuallyEq_codiscrete_const ⟨0, ?_⟩
    refine (eventually_codiscrete_qShift (inv_ne_zero hq) (-(q⁻¹ * η)) h0').mono fun z hz ↦ ?_
    have hid : q * (q⁻¹ * z + -(q⁻¹ * η)) + η = z := by field_simp [hq]; ring
    simpa [hid] using hz
  have hres := theorem2_1_entire hf hf_diff hord (k := 0) (a := fun _ ↦ 1) (q := fun _ ↦ q)
    (c := fun _ ↦ η) (fun _ _ ↦ hq) hL hP (by simpa using hn) hα_ne hα_small
  simpa [linearQShift_apply, Nat.zero_add, Finset.sum_range_one, qShift_apply] using hres

/-- Remark 2.1 (`\ref{r1.1}`, `main.tex:130-132`): specializing `theorem2_2_meromorphic` to
`k = 0` recovers Theorem D (meromorphic case, `n > m + 6`). -/
theorem remark2_1_theoremD_meromorphic {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (η : ℂ)
    (hdiff : ¬ ((fun z ↦ f (q * z + η) - f z) =ᶠ[codiscrete ℂ] 0)) {P : ℂ[X]} (hP : P ≠ 0)
    (hn : distinctZeroCount P + 6 < P.natDegree) {α : ℂ → ℂ}
    (hα_ne : ¬ (α =ᶠ[codiscrete ℂ] 0)) (hα_small : ValueDistribution.IsSmallFunction f α) :
    {z : ℂ | 0 < valueMultiplicity
      (fun w ↦ P.eval (f w) * (f (q * w + η) - f w) - α w) 0 z}.Infinite := by
  have hL_eq : linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q) (fun _ ↦ η) f =
      fun z ↦ f (q * z + η) - f z := by
    ext z
    simp [linearQDiff_apply, qDiff_apply]
  have hL : ¬ (linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q) (fun _ ↦ η) f =ᶠ[codiscrete ℂ] 0) := by
    rwa [hL_eq]
  have hres := theorem2_2_meromorphic hf hord (k := 0) (a := fun _ ↦ 1) (q := fun _ ↦ q)
    (c := fun _ ↦ η) (fun _ _ ↦ hq) hL hP (by simpa using hn) hα_ne hα_small
  rwa [hL_eq] at hres

/-- Remark 2.1 (`\ref{r1.1}`, `main.tex:130-132`): specializing `theorem2_2_entire` to `k = 0`
recovers Theorem D (entire case, `n > m + 2`). -/
theorem remark2_1_theoremD_entire {f : ℂ → ℂ} (hf : IsTranscendental f)
    (hf_diff : Differentiable ℂ f) (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0)
    (η : ℂ) (hdiff : ¬ ((fun z ↦ f (q * z + η) - f z) =ᶠ[codiscrete ℂ] 0)) {P : ℂ[X]}
    (hP : P ≠ 0) (hn : distinctZeroCount P + 2 < P.natDegree) {α : ℂ → ℂ}
    (hα_ne : ¬ (α =ᶠ[codiscrete ℂ] 0)) (hα_small : ValueDistribution.IsSmallFunction f α) :
    {z : ℂ | 0 < valueMultiplicity
      (fun w ↦ P.eval (f w) * (f (q * w + η) - f w) - α w) 0 z}.Infinite := by
  have hL_eq : linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q) (fun _ ↦ η) f =
      fun z ↦ f (q * z + η) - f z := by
    ext z
    simp [linearQDiff_apply, qDiff_apply]
  have hL : ¬ (linearQDiff 0 (fun _ ↦ 1) (fun _ ↦ q) (fun _ ↦ η) f =ᶠ[codiscrete ℂ] 0) := by
    rwa [hL_eq]
  have hres := theorem2_2_entire hf hf_diff hord (k := 0) (a := fun _ ↦ 1) (q := fun _ ↦ q)
    (c := fun _ ↦ η) (fun _ _ ↦ hq) hL hP (by simpa using hn) hα_ne hα_small
  rwa [hL_eq] at hres

/-- Remark 2.3 (`\ref{r1.2}`, `main.tex:136-137`): specializing `theorem2_3` to `P = X ^ n`
(`4 ≤ n`) yields `(f z)^n = (f (q * z))^n` codiscretely. -/
theorem remark2_3_theoremE_pow {f : ℂ → ℂ} (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {q : ℂ} (hq : q ≠ 0) {n : ℕ} (hn : 4 ≤ n) {a : ℂ} (ha : a ≠ 0)
    (h1 : SharesValueCM (fun z ↦ f z ^ n) (fun z ↦ f (q * z) ^ n) a)
    (hinf : SharesValueCM (fun z ↦ f z ^ n) (fun z ↦ f (q * z) ^ n) ⊤) :
    (fun z ↦ f z ^ n) =ᶠ[codiscrete ℂ] fun z ↦ f (q * z) ^ n := by
  let P : ℂ[X] := Polynomial.X ^ n
  have hP : P ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
  have hm : distinctZeroCount P = 1 := by
    rw [distinctZeroCount_def, show P = Polynomial.X ^ n from rfl, Polynomial.roots_X_pow,
      Multiset.toFinset_nsmul ({0} : Multiset ℂ) n (by omega), Multiset.toFinset_singleton,
      Finset.card_singleton]
  have hdeg : P.natDegree = n := Polynomial.natDegree_X_pow n
  have hbound : 2 * distinctZeroCount P + 1 < P.natDegree := by omega
  simpa [P] using theorem2_3 hf hord hq hP hbound ha (by simpa [P] using h1)
    (by simpa [P] using hinf)

/-- Remark 2.3 (`\ref{r1.2}`, `main.tex:136-137`): full recovery of Theorem E (`main.tex:105-107`)
from `theorem2_3` and `codiscrete_pow_eq_imp_const_mul`. -/
theorem remark2_3_theoremE {f : ℂ → ℂ} (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {q : ℂ} (hq : q ≠ 0) {n : ℕ} (hn : 4 ≤ n) {a : ℂ} (ha : a ≠ 0)
    (h1 : SharesValueCM (fun z ↦ f z ^ n) (fun z ↦ f (q * z) ^ n) a)
    (hinf : SharesValueCM (fun z ↦ f z ^ n) (fun z ↦ f (q * z) ^ n) ⊤) :
    ∃ t : ℂ, t ^ n = 1 ∧ f =ᶠ[codiscrete ℂ] fun z ↦ t * f (q * z) := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hq_const : (fun z ↦ f (q * z)) =ᶠ[codiscrete ℂ] fun _ ↦ w :=
      (eventually_codiscrete_qShift hq 0 hw).mono fun _ hz ↦ by simpa [add_zero] using hz
    exact ⟨1, one_pow n, (hw.and hq_const).mono fun z ⟨hz1, hz2⟩ ↦ by simp [hz1, hz2]⟩
  · have hfq : Meromorphic (fun z ↦ f (q * z)) := by
      simpa only [add_zero] using ValueDistribution.meromorphic_qShift hf hq 0
    exact codiscrete_pow_eq_imp_const_mul hf hfq hconst (by omega)
      (remark2_3_theoremE_pow hf hord hq hn ha h1 hinf)

/-- Remark 2.4 (`\ref{r1.3}`, `main.tex:138-139`): two-set CM sharing of `S₁` (`a₀ ≠ 0`, `4 ≤ n`)
and `S₂ = {⊤}` between zero-order meromorphic `f` and `f(qz)` gives `f(z) = t * f(qz)` with
`t ^ n = 1`. -/
theorem remark2_4 {f : ℂ → ℂ} (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {q : ℂ} (hq : q ≠ 0) {n : ℕ} (hn : 4 ≤ n) {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hS1 : SharesSetWithWeight f (fun z ↦ f (q * z)) (rootSetTop a₀ n) ⊤)
    (hS2 : SharesSetWithWeight f (fun z ↦ f (q * z)) inftySet ⊤) :
    ∃ t : ℂ, t ^ n = 1 ∧ f =ᶠ[codiscrete ℂ] fun z ↦ t * f (q * z) := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hq_const : (fun z ↦ f (q * z)) =ᶠ[codiscrete ℂ] fun _ ↦ w :=
      (eventually_codiscrete_qShift hq 0 hw).mono fun _ hz ↦ by simpa [add_zero] using hz
    exact ⟨1, one_pow n, (hw.and hq_const).mono fun z ⟨hz1, hz2⟩ ↦ by simp [hz1, hz2]⟩
  · let g : ℂ → ℂ := fun z ↦ f (q * z)
    have hg : Meromorphic g := by
      simpa only [g, add_zero] using ValueDistribution.meromorphic_qShift hf hq 0
    have hgnc : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w := by
      rintro ⟨w, hw⟩
      refine hconst ⟨w, (eventually_codiscrete_qShift (inv_ne_zero hq) 0 hw).mono
        fun z hz ↦ ?_⟩
      dsimp only [g] at hz
      have hid : q * (q⁻¹ * z + 0) = z := by field_simp [hq]; ring
      rwa [hid] at hz
    have han : a₀ ^ n ≠ 0 := pow_ne_zero n ha₀
    have h1_scaled :
        SharesValueCM (fun z ↦ (f z / a₀) ^ n) (fun z ↦ (g z / a₀) ^ n) 1 := by
      have hvw := (sharesSet_S1_iff hf hg hconst hgnc ha₀ (by omega) ⊤).mp hS1
      rw [sharesValueWithWeight_def] at hvw
      rw [sharesValueCM_iff]
      intro z
      simpa using hvw z
    have hmult_scale : ∀ (h : ℂ → ℂ) (z : ℂ),
        valueMultiplicity (fun w ↦ h w ^ n) ((a₀ ^ n : ℂ) : WithTop ℂ) z =
          valueMultiplicity (fun w ↦ (h w / a₀) ^ n) 1 z := fun h z ↦ by
      rw [valueMultiplicity_coe, ← WithTop.coe_one, valueMultiplicity_coe]
      have hsm : (fun w ↦ h w ^ n - a₀ ^ n) = (a₀ ^ n) • fun w ↦ (h w / a₀) ^ n - 1 := by
        ext w
        simp only [Pi.smul_apply, smul_eq_mul, div_pow]
        field_simp [han]
      rw [hsm, divisor_const_smul han]
    have h1_pow : SharesValueCM (fun z ↦ f z ^ n) (fun z ↦ g z ^ n) (a₀ ^ n : ℂ) := by
      rw [sharesValueCM_iff] at h1_scaled ⊢
      intro z
      rw [hmult_scale f z, hmult_scale g z]
      exact h1_scaled z
    have hinf_fg : SharesValueCM f g ⊤ := by
      have hvw := (sharesSet_S2_iff f g ⊤).mp hS2
      rw [sharesValueWithWeight_def] at hvw
      rw [sharesValueCM_iff]
      intro z
      simpa using hvw z
    have hinf_pow : SharesValueCM (fun z ↦ f z ^ n) (fun z ↦ g z ^ n) ⊤ := by
      rw [sharesValueCM_iff] at hinf_fg ⊢
      intro z
      have hf_eq : (fun w ↦ f w ^ n) = fun w ↦ (f w / 1) ^ n := by simp
      have hg_eq : (fun w ↦ g w ^ n) = fun w ↦ (g w / 1) ^ n := by simp
      rw [hf_eq, hg_eq, valueMultiplicity_pow_div_top hf one_ne_zero n z,
        valueMultiplicity_pow_div_top hg one_ne_zero n z, hinf_fg z]
    exact remark2_3_theoremE hf hord hq hn han h1_pow hinf_pow

end Remarks

/-! ### Examples 2.1–2.2 (`main.tex:142-146`) and Non-Vacuity Witnesses -/

section ExamplesAndNonvacuity

/-- Example 2.1 (`main.tex:142-143`): for `1 ≤ m`, `ω ^ n = 1` (`ω ≠ -1`), and `q ^ m = 1 + ω`,
`f z = z ^ m` is non-constant zero-order entire with `qDiff q 0 f z = ω * f z` everywhere and
shares `S₁` and `S₂` with `qDiff q 0 f` for every weight `w : ℕ∞`. -/
theorem example2_1 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {ω q a₀ : ℂ} (hω : ω ^ n = 1)
    (hω1 : ω ≠ -1) (hq : q ^ m = 1 + ω) (ha₀ : a₀ ≠ 0) :
    let f : ℂ → ℂ := fun z ↦ z ^ m
    q ≠ 0 ∧ Differentiable ℂ f ∧ Meromorphic f ∧
      (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧ nevanlinnaOrder f = 0 ∧
      (∀ z : ℂ, qDiff q 0 f z = ω * f z) ∧
      (∀ w : ℕ∞, SharesSetWithWeight f (qDiff q 0 f) (rootSetTop a₀ n) w) ∧
      (∀ w : ℕ∞, SharesSetWithWeight f (qDiff q 0 f) inftySet w) := by
  intro f
  have h1ω : 1 + ω ≠ 0 := fun h ↦ hω1 (eq_neg_of_add_eq_zero_right h)
  have hq0 : q ≠ 0 := fun h ↦ by
    subst h
    rw [zero_pow (by omega)] at hq
    exact h1ω hq.symm
  have hf_diff : Differentiable ℂ f := differentiable_id.pow m
  have hf_mero : Meromorphic f :=
    fun z ↦ ((hf_diff.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := not_const_id_pow hm
  have hf_ord : nevanlinnaOrder f = 0 := by
    have hpoly : f = (Polynomial.X ^ m).eval := by ext z; simp [f]
    rw [hpoly, nevanlinnaOrder_polynomial_eval]
  have hdiff_eq : ∀ z : ℂ, qDiff q 0 f z = ω * f z := fun z ↦ by
    dsimp only [f]
    rw [qDiff_apply, add_zero, mul_pow, hq]
    ring
  have hL_fn : qDiff q 0 f = fun z ↦ ω * f z := funext hdiff_eq
  have hω0 : ω ≠ 0 := fun h ↦ by
    subst h
    rw [zero_pow (by omega)] at hω
    exact zero_ne_one hω
  exact ⟨hq0, hf_diff, hf_mero, hf_nc, hf_ord, hdiff_eq,
    fun w ↦ by rw [hL_fn]; exact sharesSet_const_mul_S1 hf_mero hf_nc ha₀ hn hω w,
    fun w ↦ by rw [hL_fn]; exact sharesSet_const_mul_S2 hω0 w⟩

/-- Concrete existence of `ω ≠ ±1`, `q ≠ 0` satisfying `example2_1` for any `1 ≤ m` and `3 ≤ n`
(covering both `n = 7` for Theorem 2.4 and `n = 6` for Theorem 2.5). -/
theorem example2_1_exists {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) {a₀ : ℂ} (ha₀ : a₀ ≠ 0) :
    ∃ ω q : ℂ, ω ^ n = 1 ∧ ω ≠ 1 ∧ ω ≠ -1 ∧ q ≠ 0 ∧ q ^ m = 1 + ω ∧
      (let f : ℂ → ℂ := fun z ↦ z ^ m
      Differentiable ℂ f ∧ nevanlinnaOrder f = 0 ∧
        (∀ z : ℂ, qDiff q 0 f z = ω * f z) ∧
        (∀ w : ℕ∞, SharesSetWithWeight f (qDiff q 0 f) (rootSetTop a₀ n) w) ∧
        (∀ w : ℕ∞, SharesSetWithWeight f (qDiff q 0 f) inftySet w)) := by
  obtain ⟨ω, hω, hω_one, hω_neg⟩ := exists_nontrivial_root_of_three_le hn
  have h1ω : 1 + ω ≠ 0 := fun h ↦ hω_neg (eq_neg_of_add_eq_zero_right h)
  obtain ⟨q, hq0, hqm⟩ := exists_pow_eq_of_ne_zero hm h1ω
  obtain ⟨_, hf_diff, _, _, hf_ord, hdiff_eq, hS1, hS2⟩ :=
    example2_1 hm (by omega) hω hω_neg hqm ha₀
  exact ⟨ω, q, hω, hω_one, hω_neg, hq0, hqm, hf_diff, hf_ord, hdiff_eq, hS1, hS2⟩

/-- Example 2.2 (`main.tex:144-146`): for `1 ≤ m`, `ω ^ n = 1` with `ω ≠ -1`, and
`q ^ m = (1 + ω)⁻¹`, `f z = (z ^ m)⁻¹` is non-constant zero-order meromorphic with
`qDiff q 0 f z = ω * f z` everywhere and shares `S₁` and `S₂` with `qDiff q 0 f` for every
weight `w : ℕ∞`. -/
theorem example2_2 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {ω q a₀ : ℂ} (hω : ω ^ n = 1)
    (hω1 : ω ≠ -1) (hq : q ^ m = (1 + ω)⁻¹) (ha₀ : a₀ ≠ 0) :
    let f : ℂ → ℂ := fun z ↦ (z ^ m)⁻¹
    q ≠ 0 ∧ Meromorphic f ∧
      (¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) ∧ nevanlinnaOrder f = 0 ∧
      (∀ z : ℂ, qDiff q 0 f z = ω * f z) ∧
      (∀ w : ℕ∞, SharesSetWithWeight f (qDiff q 0 f) (rootSetTop a₀ n) w) ∧
      (∀ w : ℕ∞, SharesSetWithWeight f (qDiff q 0 f) inftySet w) := by
  intro f
  have h1ω : 1 + ω ≠ 0 := fun h ↦ hω1 (eq_neg_of_add_eq_zero_right h)
  have hq0 : q ≠ 0 := fun h ↦ by
    subst h
    rw [zero_pow (by omega)] at hq
    exact inv_ne_zero h1ω hq.symm
  have hf_poly : (fun z : ℂ ↦ z ^ m) = (Polynomial.X ^ m).eval := by ext z; simp
  have hpoly_mero : Meromorphic (fun z : ℂ ↦ z ^ m) := fun z ↦ by
    have : AnalyticAt ℂ (fun x : ℂ ↦ x ^ m) z := by fun_prop
    exact this.meromorphicAt
  have hf_mero : Meromorphic f := hpoly_mero.inv
  have hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := not_const_id_pow_inv hm
  have hf_ord : nevanlinnaOrder f = 0 := by
    have hinv_eq : f = (fun z : ℂ ↦ z ^ m)⁻¹ := rfl
    rw [hinv_eq, nevanlinnaOrder_inv hpoly_mero, hf_poly, nevanlinnaOrder_polynomial_eval]
  have hdiff_eq : ∀ z : ℂ, qDiff q 0 f z = ω * f z := fun z ↦ by
    dsimp only [f]
    rw [qDiff_apply, add_zero, mul_pow, hq, mul_inv, inv_inv]
    ring
  have hL_fn : qDiff q 0 f = fun z ↦ ω * f z := funext hdiff_eq
  have hω0 : ω ≠ 0 := fun h ↦ by
    subst h
    rw [zero_pow (by omega)] at hω
    exact zero_ne_one hω
  exact ⟨hq0, hf_mero, hf_nc, hf_ord, hdiff_eq,
    fun w ↦ by rw [hL_fn]; exact sharesSet_const_mul_S1 hf_mero hf_nc ha₀ hn hω w,
    fun w ↦ by rw [hL_fn]; exact sharesSet_const_mul_S2 hω0 w⟩

/-- Concrete existence of `ω ≠ ±1`, `q ≠ 0` satisfying `example2_2` for any `1 ≤ m` and `3 ≤ n`
(covering both `n = 7` for Theorem 2.4 and `n = 6` for Theorem 2.5). -/
theorem example2_2_exists {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) {a₀ : ℂ} (ha₀ : a₀ ≠ 0) :
    ∃ ω q : ℂ, ω ^ n = 1 ∧ ω ≠ 1 ∧ ω ≠ -1 ∧ q ≠ 0 ∧ q ^ m = (1 + ω)⁻¹ ∧
      (let f : ℂ → ℂ := fun z ↦ (z ^ m)⁻¹
      Meromorphic f ∧ nevanlinnaOrder f = 0 ∧
        (∀ z : ℂ, qDiff q 0 f z = ω * f z) ∧
        (∀ w : ℕ∞, SharesSetWithWeight f (qDiff q 0 f) (rootSetTop a₀ n) w) ∧
        (∀ w : ℕ∞, SharesSetWithWeight f (qDiff q 0 f) inftySet w)) := by
  obtain ⟨ω, hω, hω_one, hω_neg⟩ := exists_nontrivial_root_of_three_le hn
  have h1ω : 1 + ω ≠ 0 := fun h ↦ hω_neg (eq_neg_of_add_eq_zero_right h)
  obtain ⟨q, hq0, hqm⟩ := exists_pow_eq_of_ne_zero hm (inv_ne_zero h1ω)
  obtain ⟨_, hf_mero, _, hf_ord, hdiff_eq, hS1, hS2⟩ :=
    example2_2 hm (by omega) hω hω_neg hqm ha₀
  exact ⟨ω, q, hω, hω_one, hω_neg, hq0, hqm, hf_mero, hf_ord, hdiff_eq, hS1, hS2⟩

private lemma jacobi6_nonvacuity_witness {n : ℕ} (hn1 : 1 ≤ n) (hn3 : 3 ∣ n) (w : ℕ∞) :
    ∃ (f : ℂ → ℂ) (k : ℕ) (a q c : ℕ → ℂ) (a₀ : ℂ),
      IsTranscendental f ∧ Differentiable ℂ f ∧ nevanlinnaOrder f = 0 ∧
      (∀ j ≤ k, q j ≠ 0) ∧ q 0 ≠ 1 ∧ a 0 ≠ 0 ∧ a₀ ≠ 0 ∧
      SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) w ∧
      SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0 ∧
      ∃ t : ℂ, t ^ n = 1 ∧ t ≠ 1 ∧ t ≠ -1 ∧
        ∀ z : ℂ, linearQDiff k a q c f z = t * f z := by
  let f : ℂ → ℂ := fun z ↦ z * jacobiZeroOrder 6 z
  let ζ : ℂ := (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I
  let t : ℂ := ζ - 1
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hζ_quad : ζ ^ 2 - ζ + 1 = 0 := by
    dsimp only [ζ]
    push_cast
    ring_nf
    rw [Complex.I_sq, hsq]
    norm_num
  have hζ6 : ζ ^ 6 = 1 := by
    have hcube : ζ ^ 3 + 1 = (ζ + 1) * (ζ ^ 2 - ζ + 1) := by ring
    rw [hζ_quad, mul_zero] at hcube
    have h6 : ζ ^ 6 - 1 = (ζ ^ 3 - 1) * (ζ ^ 3 + 1) := by ring
    rw [hcube, mul_zero] at h6
    exact sub_eq_zero.mp h6
  have ht3 : t ^ 3 = 1 := by
    have ht_quad : t ^ 2 + t + 1 = ζ ^ 2 - ζ + 1 := by dsimp only [t]; ring
    have h3 : t ^ 3 - 1 = (t - 1) * (t ^ 2 + t + 1) := by ring
    rw [ht_quad, hζ_quad, mul_zero] at h3
    exact sub_eq_zero.mp h3
  obtain ⟨m, rfl⟩ := hn3
  have htn : t ^ (3 * m) = 1 := by rw [pow_mul, ht3, one_pow]
  have ht_ne0 : t ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide)] at ht3; exact zero_ne_one ht3
  have hζ_ne0 : ζ ≠ 0 := fun h ↦ by rw [h, zero_pow (by decide)] at hζ6; exact zero_ne_one hζ6
  have hζ_ne1 : ζ ≠ 1 := fun h ↦ by rw [h] at hζ_quad; norm_num at hζ_quad
  have ht_ne1 : t ≠ 1 := fun h ↦ by
    have h2 : ζ = 2 := by dsimp only [t] at h; linear_combination h
    rw [h2] at hζ_quad
    norm_num at hζ_quad
  have ht_ne_neg1 : t ≠ -1 := fun h ↦ by rw [h] at ht3; norm_num at ht3
  have hf_diff : Differentiable ℂ f := differentiable_id.mul (differentiable_jacobiZeroOrder 6)
  have hf_tr : IsTranscendental f := isTranscendental_id_mul_jacobiZeroOrder (by decide : 1 ≤ 6)
  have hf_mero : Meromorphic f := hf_tr.meromorphic
  have hf_nc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w := hf_tr.not_eventuallyEq_codiscrete_const
  have hf_ord : nevanlinnaOrder f = 0 := nevanlinnaOrder_id_mul_jacobiZeroOrder 6
  let a : ℕ → ℂ := fun _ ↦ 1
  let q : ℕ → ℂ := fun _ ↦ ζ
  let c : ℕ → ℂ := fun _ ↦ 0
  have hL_eq : ∀ z : ℂ, linearQDiff 0 a q c f z = t * f z := fun z ↦ by
    simp only [linearQDiff_apply, Nat.zero_add, Finset.sum_range_one, qDiff_apply, a, q, c,
      add_zero, one_mul]
    have hmul : f (ζ * z) = ζ * f z := by
      dsimp only [f]
      rw [jacobiZeroOrder_mul_root hζ6 z]
      ring
    rw [hmul]
    dsimp only [t]
    ring
  have hL_fn : linearQDiff 0 a q c f = fun z ↦ t * f z := funext hL_eq
  have hS1 : SharesSetWithWeight f (linearQDiff 0 a q c f) (rootSetTop 1 (3 * m)) w := by
    rw [hL_fn]
    exact sharesSet_const_mul_S1 hf_mero hf_nc one_ne_zero hn1 htn w
  have hS2 : SharesSetWithWeight f (linearQDiff 0 a q c f) inftySet 0 := by
    rw [hL_fn]
    exact sharesSet_const_mul_S2 ht_ne0 0
  exact ⟨f, 0, a, q, c, 1, hf_tr, hf_diff, hf_ord, fun _ _ ↦ hζ_ne0, hζ_ne1, one_ne_zero,
    one_ne_zero, hS1, hS2, t, htn, ht_ne1, ht_ne_neg1, hL_eq⟩

/-- Joint non-vacuity of `theorem2_4` on the transcendental zero-order entire function
`f z = z * jacobiZeroOrder 6 z` with `n = 9 ≥ 7`, `q 0 = 1/2 + (√3/2) * I ≠ 1`, and nontrivial
cube root of unity `t = q 0 - 1` (`t ^ 9 = 1, t ≠ 1, t ≠ -1`). -/
theorem theorem2_4_nonvacuity :
    ∃ (f : ℂ → ℂ) (k n : ℕ) (a q c : ℕ → ℂ) (a₀ : ℂ),
      7 ≤ n ∧ IsTranscendental f ∧ Differentiable ℂ f ∧ nevanlinnaOrder f = 0 ∧
      (∀ j ≤ k, q j ≠ 0) ∧ q 0 ≠ 1 ∧ a 0 ≠ 0 ∧ a₀ ≠ 0 ∧
      SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 1 ∧
      SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0 ∧
      ∃ t : ℂ, t ^ n = 1 ∧ t ≠ 1 ∧ t ≠ -1 ∧
        ∀ z : ℂ, linearQDiff k a q c f z = t * f z := by
  obtain ⟨f, k, a, q, c, a₀, hf_tr, hf_diff, hf_ord, hq0, hq1, ha, ha0, hS1, hS2, t, ht,
    ht1, htn1, hL⟩ := jacobi6_nonvacuity_witness (n := 9) (by decide) (by decide) 1
  exact ⟨f, k, 9, a, q, c, a₀, by decide, hf_tr, hf_diff, hf_ord, hq0, hq1, ha, ha0, hS1, hS2,
    t, ht, ht1, htn1, hL⟩

/-- Joint non-vacuity of `theorem2_5` on the transcendental zero-order entire function
`f z = z * jacobiZeroOrder 6 z` at the sharp threshold `n = 6`, with `q 0 = 1/2 + (√3/2) * I ≠ 1`
and nontrivial cube root of unity `t = q 0 - 1` (`t ^ 6 = 1, t ≠ 1, t ≠ -1`). -/
theorem theorem2_5_nonvacuity :
    ∃ (f : ℂ → ℂ) (k n : ℕ) (a q c : ℕ → ℂ) (a₀ : ℂ),
      6 ≤ n ∧ IsTranscendental f ∧ Differentiable ℂ f ∧ nevanlinnaOrder f = 0 ∧
      (∀ j ≤ k, q j ≠ 0) ∧ q 0 ≠ 1 ∧ a 0 ≠ 0 ∧ a₀ ≠ 0 ∧
      SharesSetWithWeight f (linearQDiff k a q c f) (rootSetTop a₀ n) 2 ∧
      SharesSetWithWeight f (linearQDiff k a q c f) inftySet 0 ∧
      ∃ t : ℂ, t ^ n = 1 ∧ t ≠ 1 ∧ t ≠ -1 ∧
        ∀ z : ℂ, linearQDiff k a q c f z = t * f z := by
  obtain ⟨f, k, a, q, c, a₀, hf_tr, hf_diff, hf_ord, hq0, hq1, ha, ha0, hS1, hS2, t, ht,
    ht1, htn1, hL⟩ := jacobi6_nonvacuity_witness (n := 6) (by decide) (by decide) 2
  exact ⟨f, k, 6, a, q, c, a₀, by decide, hf_tr, hf_diff, hf_ord, hq0, hq1, ha, ha0, hS1, hS2,
    t, ht, ht1, htn1, hL⟩

end ExamplesAndNonvacuity

end Papers.arxiv_2103_03630
