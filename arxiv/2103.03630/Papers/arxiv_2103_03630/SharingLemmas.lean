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

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.RamifiedSecondMain
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order

/-!
# Sharing, Auxiliary-Function, and Counting Lemmas for `arXiv:2103.03630`

Formalizes Lemmas 2.5, 2.7, 2.9, 2.10, 2.11, 2.13, and 2.14 of Haldar (`arXiv:2103.03630v1`),
together with non-constancy, truncated counting, and small-error transfer lemmas for the
normalized `n`-th power functions `F = (f / a₀)^n` and `G = (L_k(f, Δ) / a₀)^n` and Yi's
auxiliary functions `H = yiAuxH F G` and `V = yiAuxV F G`.

## Main declarations

* `Papers.arxiv_2103_03630.not_eventuallyEq_const_pow_div`,
  `Papers.arxiv_2103_03630.characteristic_pow_div`,
  `Papers.arxiv_2103_03630.nevanlinnaOrder_pow_div_eq_zero`,
  `Papers.arxiv_2103_03630.truncatedLogCounting_pow_div_zero`,
  `Papers.arxiv_2103_03630.truncatedLogCounting_pow_div_top`,
  `Papers.arxiv_2103_03630.sharesValueIM_pow_div_top_iff`,
  `Papers.arxiv_2103_03630.isSmallError_of_characteristic_le`,
  `Papers.arxiv_2103_03630.isLogSmallError_of_isSmallError_pow_div_linearQDiff`:
  non-constancy, growth-order, reduced counting, IM-sharing, and small-error transfer lemmas for
  `(g / a₀)^n`.
* `Papers.arxiv_2103_03630.lemma2_5_general`, `Papers.arxiv_2103_03630.lemma2_5`,
  `Papers.arxiv_2103_03630.lemma2_5_isLogSmallError`: upper bound on `N_E^{1)}(r, 1; F, G)`
  by `N(r, ∞; H)` plus small error terms (`main.tex:165-170`).
* `Papers.arxiv_2103_03630.lemma2_7`: upper bound on `N̄_*(r, 1; F, G)` via Lahiri–Dewan and
  zero-order small-error transfer (`main.tex:174-177`).
* `Papers.arxiv_2103_03630.lemma2_9`: lower bound on `(nk + n - 1) N̄(r, ∞; f | ≥ k + 1)`
  from zeros of `V` at high-multiplicity poles (`main.tex:182-189`).
* `Papers.arxiv_2103_03630.lemma2_10_of_order_zero`, `Papers.arxiv_2103_03630.lemma2_10`:
  zero-order `V ≡ 0` identity theorem (`F = G` codiscretely, `main.tex:190-191`).
* `Papers.arxiv_2103_03630.lemma2_11_general`, `Papers.arxiv_2103_03630.lemma2_11`:
  `H ≡ 0` integration and CM value-sharing theorem (`main.tex:192-193`).
* `Papers.arxiv_2103_03630.lemma2_13`: Banerjee's weighted-sharing multiplicity inequality
  (`main.tex:201-202`).
* `Papers.arxiv_2103_03630.lemma2_14_general`, `Papers.arxiv_2103_03630.lemma2_14`:
  Lahiri–Banerjee pole counting bound for `H` (`main.tex:203-204`).

## Source correspondence

Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
Sharing Two Sets*, `arXiv:2103.03630v1`, `main.tex`,
Section 2 (Lemmas 2.5, 2.7, 2.9–2.14).

## Source notes

* Equation `(e2.2)` (`main.tex:149`): prints `F''' / F` in the first term of `H`; the intended
  Yi auxiliary function `yiAuxH F G` has `F'' / F' - 2 F' / (F - 1)`.
* Lemma 2.7 (`main.tex:175`): displays `\ol N(r, 1; F, G)` on the left-hand side instead of the
  intended `\ol N_*(r, 1; F, G)` used in the proof (`main.tex:177`); formalized as
  `sharedDiffLogCounting F G 1 r`.
* Lemma 2.9 (`main.tex:183`): overloads `k` for both the operator order (`kOp`) and the sharing
  weight at `∞` (`kWeight`); separated into distinct natural-number parameters `kOp` and
  `kWeight`.
* Lemma 2.10 (`main.tex:190-191`): for general meromorphic `F, G` sharing `(∞, 0)` with `V ≡ 0`,
  the conclusion `F ≡ G` requires a zero-order hypothesis such as `nevanlinnaOrder G = 0`
  (`lemma2_10_of_order_zero`; cf. the order-1 entire counterexample in `Errata.lean`), whereas the
  paper's zero-order specialization `lemma2_10` holds under the stated assumptions.
* Lemma 2.13 (`main.tex:202`): displays `(t - 1/2)` instead of `(m - 1/2)`; formalized with the
  intended `(m : ℝ) - 1 / 2`.
-/

public section

open Complex Filter Function MeromorphicOn Set Topology ValueDistribution

namespace Papers.arxiv_2103_03630

/-! ### Internal Helpers -/

section Helpers

private lemma codiscrete_ne_const_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℂ) :
    ∀ᶠ z in codiscrete ℂ, f z - c ≠ 0 := by
  have hsub : Meromorphic (fun w ↦ f w - c) := hf.sub (Meromorphic.const c)
  refine hsub.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ htop ↦ ?_
  exact hne ⟨c, ((hsub.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
    ⟨z, htop⟩).mono fun _ hz ↦ sub_eq_zero.mp hz⟩

private lemma codiscrete_ne_zero_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  (codiscrete_ne_const_of_not_const hf hne 0).mono fun _ hz ↦ by simpa using hz

private lemma isSmallError_of_const_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℝ) :
    IsSmallError f (fun _ ↦ c) :=
  ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦
    ((tendsto_characteristic_top_atTop hf hne).eventually_ge_atTop (|c| / ε)).mono
      fun _ hr _ ↦ (div_le_iff₀' hε).mp hr⟩

private lemma exists_const_of_deriv_eq_zero_codiscrete {f : ℂ → ℂ} (hf : Meromorphic f)
    (hd : deriv f =ᶠ[codiscrete ℂ] 0) : ∃ c : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  have hf_nn : ∀ u : ℂ, 0 ≤ meromorphicOrderAt f u := by
    intro u
    by_contra! hneg
    cases hord : meromorphicOrderAt f u with
    | top => simp [hord] at hneg
    | coe n =>
      have hn : n < 0 := WithTop.coe_lt_coe.mp (hord ▸ hneg)
      have hdu := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord
      have hdu_top : meromorphicOrderAt (deriv f) u = ⊤ := by
        rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hd u),
          show (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) from rfl, meromorphicOrderAt_const]
        simp
      rw [hdu_top] at hdu
      exact WithTop.top_ne_coe hdu
  set f₀ : ℂ → ℂ := toMeromorphicNFOn f univ
  have hf₀_nf : MeromorphicNFOn f₀ univ := meromorphicNFOn_toMeromorphicNFOn f univ
  have hff₀ : f =ᶠ[codiscrete ℂ] f₀ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
  have hf₀_an : ∀ u : ℂ, AnalyticAt ℂ f₀ u := fun u ↦ by
    rw [← (hf₀_nf (mem_univ u)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (mem_univ u)]
    exact hf_nn u
  have hf₀_diff : Differentiable ℂ f₀ := fun u ↦ (hf₀_an u).differentiableAt
  have hdf₀_cod : deriv f₀ =ᶠ[codiscrete ℂ] 0 :=
    (hf.meromorphicOn.deriv_eventuallyEq_codiscreteWithin
      (hf.congr_codiscrete hff₀).meromorphicOn hff₀).symm.trans hd
  have hdf₀_zero : ∀ u : ℂ, deriv f₀ u = 0 := fun u ↦ by
    have hcont : ContinuousAt (deriv f₀) u := (hf₀_an u).deriv.continuousAt
    have hlim1 : Tendsto (deriv f₀) (𝓝[≠] u) (𝓝 (deriv f₀ u)) :=
      hcont.continuousWithinAt.tendsto
    have hu : deriv f₀ =ᶠ[𝓝[≠] u] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hdf₀_cod u
    have hlim2 : Tendsto (deriv f₀) (𝓝[≠] u) (𝓝 0) := tendsto_const_nhds.congr' hu.symm
    exact tendsto_nhds_unique hlim1 hlim2
  exact ⟨f₀ 0, hff₀.mono fun u hu ↦ hu.trans (is_const_of_deriv_eq_zero hf₀_diff hdf₀_zero u 0)⟩

private lemma not_deriv_eventuallyEq_zero_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) : ¬ (deriv f =ᶠ[codiscrete ℂ] 0) :=
  fun hd ↦ hne (exists_const_of_deriv_eq_zero_codiscrete hf hd)

private lemma logCounting_zero_le_characteristic_add {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    logCounting f 0 r ≤ characteristic f ⊤ r +
      max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have h1 := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1
  have hp : 0 ≤ proximity f⁻¹ ⊤ r := proximity_nonneg (f := f⁻¹) (a := ⊤) r
  have hchar : characteristic f⁻¹ ⊤ r = proximity f⁻¹ ⊤ r + logCounting f 0 r := by
    rw [← logCounting_inv]
    rfl
  linarith

private lemma meromorphic_pow_div {g : ℂ → ℂ} (hg : Meromorphic g) (a₀ : ℂ) (n : ℕ) :
    Meromorphic (fun z ↦ (g z / a₀) ^ n) :=
  Meromorphic.pow (n := n) (hg.div (Meromorphic.const a₀))

end Helpers

/-! ### Non-constancy, Growth, Counting, and Transfer Helpers for `(g / a) ^ n` -/

section PowDivHelpers

/-- If `f` is non-constant meromorphic, `a ≠ 0`, and `n ≥ 1`, then `(f / a) ^ n` is also
non-constant meromorphic. -/
theorem not_eventuallyEq_const_pow_div {g : ℂ → ℂ} (hg : Meromorphic g)
    (hgnc : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w) {a : ℂ} (ha : a ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ w : ℂ, (fun z ↦ (g z / a) ^ n) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  obtain ⟨C, hC⟩ := (isBigO_characteristic_sub_characteristic_const_mul hg (inv_ne_zero ha)).bound
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlim :=
    (tendsto_characteristic_top_atTop hg hgnc).eventually_gt_atTop
      ((n : ℝ)⁻¹ * Real.posLog ‖w‖ + C)
  obtain ⟨r, hr1, hrC, hr_gt⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hC.and hlim)).exists
  have hF_const : characteristic (fun z ↦ (g z / a) ^ n) ⊤ r = Real.posLog ‖w‖ := by
    rw [characteristic_congr_codiscrete hw (by linarith), congrFun characteristic_const r]
  have hF_eq := characteristic_pow_div_eq g hg a n r
  have hdiv : (fun z ↦ g z / a) = a⁻¹ • g := by
    ext z
    simp [div_eq_inv_mul]
  rw [hF_const, hdiv] at hF_eq
  have hsmul : characteristic (a⁻¹ • g) ⊤ r = (n : ℝ)⁻¹ * Real.posLog ‖w‖ := by
    calc characteristic (a⁻¹ • g) ⊤ r
        = (n : ℝ)⁻¹ * ((n : ℝ) * characteristic (a⁻¹ • g) ⊤ r) := by
            rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      _ = (n : ℝ)⁻¹ * Real.posLog ‖w‖ := by rw [← hF_eq]
  rw [Pi.sub_apply, Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hrC
  have hsub := (abs_le.mp hrC).2
  linarith

/-- Characteristic growth relation `T(r, (g / a) ^ n) - n * T(r, g) = O(1)` for meromorphic `g`
and `a ≠ 0`. -/
theorem characteristic_pow_div {g : ℂ → ℂ} (hg : Meromorphic g) {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    (fun r ↦ characteristic (fun z ↦ (g z / a) ^ n) ⊤ r -
      (n : ℝ) * characteristic g ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
  have hO := isBigO_characteristic_sub_characteristic_const_mul hg (inv_ne_zero ha)
  have hdiv : (fun z ↦ g z / a) = a⁻¹ • g := by
    ext z
    simp [div_eq_inv_mul]
  refine ((hO.neg_left.const_mul_left (n : ℝ)).congr_left fun r ↦ ?_)
  rw [characteristic_pow_div_eq g hg a n r, hdiv, Pi.sub_apply]
  ring

/-- For meromorphic `g`, `a : ℂ`, and `n : ℕ`, `nevanlinnaOrder g = 0` implies
`nevanlinnaOrder (fun z ↦ (g z / a) ^ n) = 0`. -/
theorem nevanlinnaOrder_pow_div_eq_zero {g : ℂ → ℂ} (hg : Meromorphic g)
    (hord : nevanlinnaOrder g = 0) (a : ℂ) (n : ℕ) :
    nevanlinnaOrder (fun z ↦ (g z / a) ^ n) = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hdiv : Meromorphic (fun z ↦ g z / a) := hg.div (Meromorphic.const a)
  have hdiv_ord : nevanlinnaOrder (fun z ↦ g z / a) ≤ 0 := by
    simpa [div_eq_inv_mul] using (nevanlinnaOrder_const_mul_le a⁻¹ hg).trans hord.le
  have hpow : ∀ m : ℕ, nevanlinnaOrder (fun z ↦ (g z / a) ^ m) ≤ 0 := by
    intro m
    induction m with
    | zero =>
      have h1 : (fun _ : ℂ ↦ (1 : ℂ)) = (Polynomial.C (1 : ℂ)).eval := by ext z; simp
      simp [pow_zero, h1]
    | succ m ih =>
      have hmul : (fun z ↦ (g z / a) ^ (m + 1)) =
          (fun z ↦ (g z / a) ^ m) * (fun z ↦ g z / a) := by
        ext z
        simp [pow_succ]
      rw [hmul]
      exact (nevanlinnaOrder_mul_le (Meromorphic.pow (n := m) hdiv) hdiv).trans
        (max_le ih hdiv_ord)
  exact hpow n

/-- Reduced zero counting invariance `N̄(r, 0; (g / a) ^ n) = N̄(r, 0; g)` for meromorphic `g`,
`a ≠ 0`, and `1 ≤ n`. -/
theorem truncatedLogCounting_pow_div_zero {g : ℂ → ℂ} (hg : Meromorphic g) {a : ℂ} (ha : a ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    truncatedLogCounting (fun z ↦ (g z / a) ^ n) 0 = truncatedLogCounting g 0 := by
  rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁]
  congr 1
  ext z
  have hm := valueMultiplicity_pow_div_zero hg ha n z
  have hF := natCast_valueMultiplicity (fun w ↦ (g w / a) ^ n) 0 z
  have hg_div := natCast_valueMultiplicity g 0 z
  simp only [Function.locallyFinsuppWithin.truncate_apply]
  rcases Nat.eq_zero_or_pos (valueMultiplicity g 0 z) with h0 | hpos
  · rw [h0, mul_zero] at hm
    omega
  · have hmul_pos : 0 < n * valueMultiplicity g 0 z := Nat.mul_pos hn hpos
    omega

/-- Reduced pole counting invariance `N̄(r, ∞; (g / a) ^ n) = N̄(r, ∞; g)` for meromorphic `g`,
`a ≠ 0`, and `1 ≤ n`. -/
theorem truncatedLogCounting_pow_div_top {g : ℂ → ℂ} (hg : Meromorphic g) {a : ℂ} (ha : a ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    truncatedLogCounting (fun z ↦ (g z / a) ^ n) ⊤ = truncatedLogCounting g ⊤ := by
  rw [← logCounting_valueDivisor_truncate₁, ← logCounting_valueDivisor_truncate₁]
  congr 1
  ext z
  have hm := valueMultiplicity_pow_div_top hg ha n z
  have hF := natCast_valueMultiplicity (fun w ↦ (g w / a) ^ n) ⊤ z
  have hg_div := natCast_valueMultiplicity g ⊤ z
  simp only [Function.locallyFinsuppWithin.truncate_apply]
  rcases Nat.eq_zero_or_pos (valueMultiplicity g ⊤ z) with h0 | hpos
  · rw [h0, mul_zero] at hm
    omega
  · have hmul_pos : 0 < n * valueMultiplicity g ⊤ z := Nat.mul_pos hn hpos
    omega

/-- Ignoring-multiplicity pole sharing for `(f / a) ^ n` and `(g / a) ^ n` is equivalent to
ignoring-multiplicity pole sharing for `f` and `g` when `a ≠ 0` and `1 ≤ n`. -/
theorem sharesValueIM_pow_div_top_iff {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    {a : ℂ} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    SharesValueIM (fun z ↦ (f z / a) ^ n) (fun z ↦ (g z / a) ^ n) ⊤ ↔
      SharesValueIM f g ⊤ := by
  simp only [sharesValueIM_iff, valueMultiplicity_pow_div_top hf ha n,
    valueMultiplicity_pow_div_top hg ha n]
  exact forall_congr' fun z ↦ by
    have hn0 : 0 < n := hn
    simp [Nat.mul_pos_iff_of_pos_left hn0]

/-- Transfer `IsSmallError g S` to `IsSmallError f S` whenever
`T(r, g) ≤ C * T(r, f) + S₀(r)` eventually with `IsSmallError f S₀`. -/
theorem isSmallError_of_characteristic_le {f g : ℂ → ℂ} {S S₀ : ℝ → ℝ} {C : ℝ}
    (hS₀ : IsSmallError f S₀)
    (hle : ∀ᶠ r : ℝ in atTop, characteristic g ⊤ r ≤ C * characteristic f ⊤ r + S₀ r)
    (hS : IsSmallError g S) : IsSmallError f S := by
  obtain ⟨E₁, hE₁, hS₁⟩ := hS₀
  obtain ⟨E₂, hE₂, hS₂⟩ := hS
  set C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by dsimp [C']; linarith [le_max_right C 0]
  refine ⟨E₁ ∪ E₂, hasZeroUpperDensity_union hE₁ hE₂, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hle, hS₁ 1 zero_lt_one,
    hS₂ (ε / C') (div_pos hε hC'_pos)] with r hr1 hr_le hr_S₀ hr_S hrE
  have hTf_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
  have hS₀_le : S₀ r ≤ characteristic f ⊤ r := by
    have := hr_S₀ fun h ↦ hrE (Or.inl h)
    rw [one_mul] at this
    exact (le_abs_self _).trans this
  have hTg_le : characteristic g ⊤ r ≤ C' * characteristic f ⊤ r := by
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) hTf_nn
    dsimp [C']
    linarith
  calc |S r| ≤ (ε / C') * characteristic g ⊤ r := hr_S fun h ↦ hrE (Or.inr h)
    _ ≤ (ε / C') * (C' * characteristic f ⊤ r) :=
        mul_le_mul_of_nonneg_left hTg_le (div_nonneg hε.le hC'_pos.le)
    _ = ε * characteristic f ⊤ r := by field_simp [hC'_pos.ne']

/-- Transfer `IsSmallError ((L_k(f, Δ) / a₀) ^ n) S` to `IsLogSmallError f S` for non-constant
zero-order meromorphic `f`. -/
theorem isLogSmallError_of_isSmallError_pow_div_linearQDiff {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (n : ℕ) {S : ℝ → ℝ}
    (hS : IsSmallError (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) S) :
    IsLogSmallError f S :=
  isLogSmallError_of_isSmallError_linearQDiff hf hfnc hord k a q c hq
    (isSmallError_of_isSmallError_pow_div (meromorphic_linearQDiff hf k a q c hq) hLnc ha₀ hS)

end PowDivHelpers

/-! ### Lemma 2.5: Bounding `N_E^{1)}(r, 1; F, G)` by `N(r, ∞; H)` -/

section Lemma25

private lemma proximity_yiAuxH_part_isSmallError {F : ℂ → ℂ} (hF : Meromorphic F)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    IsSmallError F (fun r ↦
      proximity (fun z ↦ deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)) ⊤ r) := by
  let A : ℂ → ℂ := fun z ↦ deriv (deriv F) z / deriv F z
  let B : ℂ → ℂ := fun z ↦ 2 * deriv F z / (F z - 1)
  have hAm : Meromorphic A := hF.deriv.deriv.div hF.deriv
  have hBm : Meromorphic B :=
    ((Meromorphic.const (2 : ℂ)).mul hF.deriv).div (hF.sub (Meromorphic.const 1))
  have hSA : IsSmallError F (fun r ↦ proximity A ⊤ r) := by
    by_cases hconst : ∃ c : ℂ, deriv F =ᶠ[codiscrete ℂ] fun _ ↦ c
    · obtain ⟨c, hc⟩ := hconst
      have hdd0 : deriv (deriv F) =ᶠ[codiscrete ℂ] 0 :=
        (hF.deriv.meromorphicOn.deriv_eventuallyEq_codiscreteWithin
          (Meromorphic.const c).meromorphicOn hc).mono fun z hz ↦ by
          simpa [deriv_const] using hz
      have hA0 : A =ᶠ[codiscrete ℂ] 0 :=
        hdd0.mono fun z hz ↦ by
          dsimp only [A, Pi.zero_apply] at hz ⊢
          rw [hz, zero_div]
      refine (IsSmallError.zero F).congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono ?_)
      intro r hr
      dsimp only
      rw [proximity_congr_codiscrete hA0 (by linarith)]
      exact ((congrFun (proximity_const (c := (0 : ℂ))) r).trans (by simp)).symm
    · have hSA_d : IsSmallError (deriv F) (fun r ↦ proximity A ⊤ r) :=
        proximity_deriv_div_isSmallError_of_not_const hF.deriv hconst
      refine isSmallError_of_characteristic_le (C := 2)
        (proximity_deriv_div_isSmallError_of_not_const hF hFnc) ?_ hSA_d
      exact (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦
        PaperLib.ValueDistribution.characteristic_deriv_le_two_mul_add_proximity hF hr
  have hSB : IsSmallError F (fun r ↦ proximity B ⊤ r) := by
    let F₁ : ℂ → ℂ := fun w ↦ F w - 1
    have hF₁m : Meromorphic F₁ := hF.sub (Meromorphic.const 1)
    have hF₁nc : ¬ ∃ w : ℂ, F₁ =ᶠ[codiscrete ℂ] fun _ ↦ w := by
      rintro ⟨w, hw⟩
      exact hFnc ⟨w + 1, hw.mono fun z hz ↦ by dsimp only [F₁] at hz; linear_combination hz⟩
    have hS₁ : IsSmallError F₁ (fun r ↦ proximity (fun z ↦ deriv F₁ z / F₁ z) ⊤ r) :=
      proximity_deriv_div_isSmallError_of_not_const hF₁m hF₁nc
    have hS₁_F : IsSmallError F (fun r ↦ proximity (fun z ↦ deriv F₁ z / F₁ z) ⊤ r) := by
      let K : ℝ := Real.posLog ‖(1 : ℂ)‖ + Real.log 2
      refine isSmallError_of_characteristic_le (C := 1)
        (isSmallError_of_const_of_not_const hF hFnc K) ?_ hS₁
      refine Eventually.of_forall fun r ↦ ?_
      have h1 := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := (1 : ℂ))
        (r := r) hF)).1
      change -K ≤ characteristic F ⊤ r - characteristic F₁ ⊤ r at h1
      linarith
    have hBeq : B = (fun _ : ℂ ↦ (2 : ℂ)) * (deriv F₁ / F₁) := by
      ext z
      simp only [B, F₁, Pi.mul_apply, Pi.div_apply, deriv_sub_const]
      ring
    refine IsSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).mono fun r _ ↦ ?_)
      ((isSmallError_of_const_of_not_const hF hFnc (Real.posLog ‖(2 : ℂ)‖)).add hS₁_F)
    have hpB : 0 ≤ proximity B ⊤ r := proximity_nonneg (f := B) (a := ⊤) r
    have hmul := proximity_mul_top_le (Meromorphic.const (2 : ℂ)) (hF₁m.deriv.div hF₁m) r
    have hc2 : proximity (fun _ ↦ (2 : ℂ)) ⊤ r = Real.posLog ‖(2 : ℂ)‖ :=
      congrFun proximity_const r
    rw [← hBeq] at hmul
    change proximity B ⊤ r ≤
      proximity (fun _ ↦ (2 : ℂ)) ⊤ r + proximity (fun z ↦ deriv F₁ z / F₁ z) ⊤ r at hmul
    rw [hc2] at hmul
    have hp1 : 0 ≤ proximity (fun z ↦ deriv F₁ z / F₁ z) ⊤ r :=
      proximity_nonneg (f := fun z ↦ deriv F₁ z / F₁ z) (a := ⊤) r
    rw [abs_of_nonneg hpB, abs_of_nonneg (add_nonneg Real.posLog_nonneg hp1)]
    exact hmul
  refine IsSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).mono fun r _ ↦ ?_)
    ((hSA.add hSB).add (isSmallError_of_const_of_not_const hF hFnc (Real.log 2)))
  have hsub_nn : 0 ≤ proximity (A - B) ⊤ r := proximity_nonneg (f := A - B) (a := ⊤) r
  have hadd := proximity_add_top_le hAm hBm.neg r
  change proximity (A + (-B)) ⊤ r ≤ proximity A ⊤ r + proximity (-B) ⊤ r + Real.log 2 at hadd
  rw [← sub_eq_add_neg, proximity_neg] at hadd
  have hpA : 0 ≤ proximity A ⊤ r := proximity_nonneg (f := A) (a := ⊤) r
  have hpB : 0 ≤ proximity B ⊤ r := proximity_nonneg (f := B) (a := ⊤) r
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  change |proximity (A - B) ⊤ r| ≤ |proximity A ⊤ r + proximity B ⊤ r + Real.log 2|
  rw [abs_of_nonneg hsub_nn, abs_of_nonneg (add_nonneg (add_nonneg hpA hpB) hlog2)]
  exact hadd

/-- **Lemma 2.5 (general form)** (`main.tex:165-170`): for any non-constant meromorphic `F, G`
with `H = yiAuxH F G ≢ 0`, `N_E^{1)}(r, 1; F, G) ≤ N(r, ∞; H) + S(r, F) + S(r, G)`. -/
theorem lemma2_5_general {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hH : ¬ (yiAuxH F G =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
      sharedSimpleLogCounting F G 1 r ≤ logCounting (yiAuxH F G) ⊤ r + S₁ r + S₂ r := by
  let HF : ℂ → ℂ := fun z ↦ deriv (deriv F) z / deriv F z - 2 * deriv F z / (F z - 1)
  let HG : ℂ → ℂ := fun z ↦ deriv (deriv G) z / deriv G z - 2 * deriv G z / (G z - 1)
  have hHFm : Meromorphic HF :=
    (hF.deriv.deriv.div hF.deriv).sub
      (((Meromorphic.const 2).mul hF.deriv).div (hF.sub (Meromorphic.const 1)))
  have hHGm : Meromorphic HG :=
    (hG.deriv.deriv.div hG.deriv).sub
      (((Meromorphic.const 2).mul hG.deriv).div (hG.sub (Meromorphic.const 1)))
  have hHm : Meromorphic (yiAuxH F G) := meromorphic_yiAuxH hF hG
  set CH : ℝ := max |Real.log ‖yiAuxH F G 0‖|
    |Real.log ‖meromorphicTrailingCoeffAt (yiAuxH F G) 0‖|
  let S₁ : ℝ → ℝ := fun r ↦ proximity HF ⊤ r + Real.log 2 + CH
  let S₂ : ℝ → ℝ := fun r ↦ proximity HG ⊤ r
  have hS₁ : IsSmallError F S₁ :=
    ((proximity_yiAuxH_part_isSmallError hF hFnc).add
      (isSmallError_of_const_of_not_const hF hFnc (Real.log 2))).add
      (isSmallError_of_const_of_not_const hF hFnc CH)
  have hS₂ : IsSmallError G S₂ := proximity_yiAuxH_part_isSmallError hG hGnc
  refine ⟨S₁, S₂, hS₁, hS₂, (eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_⟩
  have h1 := sharedSimpleLogCounting_le_logCounting_yiAuxH_zero hF hG hH hr1
  have h2 := logCounting_zero_le_characteristic_add hHm r
  have hHeq : yiAuxH F G = HF - HG := by
    ext z
    exact yiAuxH_def F G z
  have hprox := proximity_add_top_le hHFm hHGm.neg r
  change proximity (HF + (-HG)) ⊤ r ≤ proximity HF ⊤ r + proximity (-HG) ⊤ r + Real.log 2
    at hprox
  rw [← sub_eq_add_neg, ← hHeq, proximity_neg] at hprox
  have hchar : characteristic (yiAuxH F G) ⊤ r =
      proximity (yiAuxH F G) ⊤ r + logCounting (yiAuxH F G) ⊤ r := rfl
  dsimp only [S₁, S₂]
  linarith

/-- **Lemma 2.5** (`main.tex:165-170`) specialized to `F = (f / a₀)^n` and
`G = (L_k(f, Δ) / a₀)^n`. Note that `sharedSimpleLogCounting F G 1 r` already records common
simple `1`-points of `F` and `G`, matching `N_E^{1)}(r, 1; F)` under weighted `1`-sharing. -/
theorem lemma2_5 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hH : ¬ (yiAuxH (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ,
      IsSmallError (fun z ↦ (f z / a₀) ^ n) S₁ ∧
      IsSmallError (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) S₂ ∧
      ∀ᶠ r in atTop,
        sharedSimpleLogCounting (fun z ↦ (f z / a₀) ^ n)
          (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 r ≤
          logCounting (yiAuxH (fun z ↦ (f z / a₀) ^ n)
            (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n)) ⊤ r + S₁ r + S₂ r := by
  have hLm := meromorphic_linearQDiff hf k a q c hq
  exact lemma2_5_general (meromorphic_pow_div hf a₀ n) (meromorphic_pow_div hLm a₀ n)
    (not_eventuallyEq_const_pow_div hf hfnc ha₀ hn)
    (not_eventuallyEq_const_pow_div hLm hLnc ha₀ hn) hH

/-- Zero-order `S_log(r, f)` form of **Lemma 2.5** (`main.tex:165-170`) for
`F = (f / a₀)^n` and `G = (L_k(f, Δ) / a₀)^n`. -/
theorem lemma2_5_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hH : ¬ (yiAuxH (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) =ᶠ[codiscrete ℂ] 0)) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      sharedSimpleLogCounting (fun z ↦ (f z / a₀) ^ n)
        (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 r ≤
        logCounting (yiAuxH (fun z ↦ (f z / a₀) ^ n)
          (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n)) ⊤ r + S r := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hle⟩ := lemma2_5 hf hfnc k a q c hq hLnc ha₀ hn hH
  have hS₁' : IsLogSmallError f S₁ :=
    (isSmallError_of_isSmallError_pow_div hf hfnc ha₀ hS₁).isLogSmallError
  have hS₂' : IsLogSmallError f S₂ :=
    isLogSmallError_of_isSmallError_pow_div_linearQDiff hf hfnc hord k a q c hq hLnc ha₀ n hS₂
  refine ⟨fun r ↦ S₁ r + S₂ r, hS₁'.add hS₂', hle.mono fun r hr ↦ ?_⟩
  linarith

end Lemma25

/-! ### Lemma 2.7: Upper Bound on `N̄_*(r, 1; F, G)` -/

section Lemma27

private lemma restrictedTruncatedLogCounting_ge_le_derivZeroOff {H : ℂ → ℂ} (hH : Meromorphic H)
    (hHnc : ¬ ∃ w : ℂ, H =ᶠ[codiscrete ℂ] fun _ ↦ w) (m : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ((m : ℝ) + 1) * restrictedTruncatedLogCounting H 1 (m + 2 ≤ ·) r ≤
      derivZeroOffLogCounting H 1 r := by
  rw [restrictedTruncatedLogCounting_def, derivZeroOffLogCounting_def]
  have hdiv_le : ((m : ℤ) + 1) •
      (filterDivisor (valueDivisor H 1) (fun _ y ↦ m + 2 ≤ y.toNat)).truncate₁ ≤
      filterDivisor (valueDivisor (iteratedDeriv 1 H) 0)
        (fun z _ ↦ valueDivisor H 0 z = 0 ∧ valueDivisor H ⊤ z = 0) := by
    intro z
    simp only [Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, zsmul_eq_mul,
      Function.locallyFinsuppWithin.truncate_apply]
    classical
    rw [filterDivisor_apply]
    split_ifs with hm2
    · have hmult1 : m + 2 ≤ valueMultiplicity H 1 z := by
        rwa [valueMultiplicity_def]
      have hpos1 : 0 < valueMultiplicity H 1 z := by omega
      have hdiv1 : 1 ≤ valueDivisor H 1 z := by
        have := natCast_valueMultiplicity H 1 z
        omega
      rw [min_eq_right hdiv1, mul_one]
      have h0 : valueDivisor H 0 z = 0 :=
        (valueMultiplicity_eq_zero_iff H 0 z).mp
          (valueMultiplicity_eq_zero_of_ne hH (by simp) hpos1)
      have htop : valueDivisor H ⊤ z = 0 :=
        (valueMultiplicity_eq_zero_iff H ⊤ z).mp
          (valueMultiplicity_eq_zero_of_ne hH (by simp) hpos1)
      rw [filterDivisor_apply_of_pos ⟨h0, htop⟩]
      have hH1m : Meromorphic (fun w ↦ H w - 1) := hH.sub (Meromorphic.const 1)
      have hH1_ntop : meromorphicOrderAt (fun w ↦ H w - 1) z ≠ ⊤ := by
        intro htop_ord
        have hzero :=
          (hH1m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop_ord⟩
        exact hHnc ⟨1, hzero.mono fun _ hw ↦ sub_eq_zero.mp hw⟩
      have hord1 : meromorphicOrderAt (fun w ↦ H w - 1) z =
          (valueMultiplicity H 1 z : ℤ) := by
        have hmult_coe := valueMultiplicity_coe H 1 z
        simp only [WithTop.coe_one] at hmult_coe
        rw [divisor_apply hH1m.meromorphicOn (mem_univ z)] at hmult_coe
        cases hord : meromorphicOrderAt (fun w ↦ H w - 1) z with
        | top => exact absurd hord hH1_ntop
        | coe k =>
          rw [hord, WithTop.untop₀_coe] at hmult_coe
          exact congrArg WithTop.some (by omega)
      have hord_d : meromorphicOrderAt (iteratedDeriv 1 H) z =
          ((valueMultiplicity H 1 z : ℤ) - 1 : ℤ) := by
        rw [show iteratedDeriv 1 H = deriv (fun w ↦ H w - 1) by ext w; simp [deriv_sub_const]]
        exact meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hord1
      have hmd : Meromorphic (iteratedDeriv 1 H) := by
        rw [iteratedDeriv_one]
        exact hH.deriv
      have hdiv_d : valueDivisor (iteratedDeriv 1 H) 0 z = (valueMultiplicity H 1 z : ℤ) - 1 := by
        rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply,
          divisor_apply hmd.meromorphicOn (mem_univ z), hord_d, WithTop.untop₀_coe]
        exact posPart_eq_self.mpr (by omega)
      rw [hdiv_d]
      simp only [Int.cast_id]
      omega
    · rw [min_eq_left zero_le_one, mul_zero]
      exact filterDivisor_nonneg (valueDivisor_nonneg (iteratedDeriv 1 H) 0) _ z
  have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr
  simpa only [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_one] using hlog

private lemma restrictedLogCounting_lt_one_eq_zero (H : ℂ → ℂ) (r : ℝ) :
    restrictedLogCounting H 0 (· < 1) r = 0 := by
  rw [restrictedLogCounting_def]
  have hzero : filterDivisor (valueDivisor H 0) (fun _ y ↦ y.toNat < 1) = 0 := by
    ext z
    have hnn : (0 : ℤ) ≤ valueDivisor H 0 z := by simpa using valueDivisor_nonneg H 0 z
    classical
    rw [filterDivisor_apply]
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
    split_ifs with hlt
    · omega
    · rfl
  rw [hzero, map_zero, Pi.zero_apply]

private lemma restrictedTruncatedLogCounting_one_le_eq (H : ℂ → ℂ) (r : ℝ) :
    restrictedTruncatedLogCounting H 0 (1 ≤ ·) r = truncatedLogCounting H 0 r := by
  rw [restrictedTruncatedLogCounting_def, ← logCounting_valueDivisor_truncate₁]
  refine congrFun (congrArg Function.locallyFinsuppWithin.logCounting ?_) r
  ext z
  have hnn : (0 : ℤ) ≤ valueDivisor H 0 z := by simpa using valueDivisor_nonneg H 0 z
  classical
  simp only [Function.locallyFinsuppWithin.truncate_apply, filterDivisor_apply]
  split_ifs with h1 <;> omega

private lemma derivZeroOffLogCounting_one_le {H : ℂ → ℂ} (hH : Meromorphic H)
    (hHnc : ¬ ∃ w : ℂ, H =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ∃ S : ℝ → ℝ, IsSmallError H S ∧ ∀ᶠ r in atTop,
      derivZeroOffLogCounting H 1 r ≤
        truncatedLogCounting H ⊤ r + truncatedLogCounting H 0 r + S r := by
  have hH1 : ¬ (iteratedDeriv 1 H =ᶠ[codiscrete ℂ] 0) := by
    rw [iteratedDeriv_one]
    exact not_deriv_eventuallyEq_zero_of_not_const hH hHnc
  obtain ⟨S, hS, hle⟩ := lemma2_3 hH hHnc 1 hH1
  refine ⟨S, hS, hle.mono fun r hr ↦ ?_⟩
  rw [restrictedLogCounting_lt_one_eq_zero, restrictedTruncatedLogCounting_one_le_eq] at hr
  simp only [Nat.cast_one, one_mul, add_zero] at hr
  exact hr

/-- **Lemma 2.7** (`main.tex:174-177`): for non-constant zero-order meromorphic `f` and
non-constant `L_k(f, Δ)`, if `F = (f / a₀)^n` and `G = (L_k(f, Δ) / a₀)^n` share `(1, m)` and
`(∞, 0)`, then
`N̄_*(r, 1; F, G) ≤ (1 / (m + 1)) * (N̄(r, 0; f) + N̄(r, 0; L_k(f, Δ))) +`
`(2 / (m + 1)) * N̄(r, ∞; f) + S_log(r, f)`. -/
theorem lemma2_7 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (h1 : SharesValueWithWeight (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 (m : ℕ∞))
    (hinf : SharesValueIM (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) ⊤) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      sharedDiffLogCounting (fun z ↦ (f z / a₀) ^ n)
        (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 r ≤
        (1 / ((m : ℝ) + 1)) * (truncatedLogCounting f 0 r +
          truncatedLogCounting (linearQDiff k a q c f) 0 r) +
        (2 / ((m : ℝ) + 1)) * truncatedLogCounting f ⊤ r + S r := by
  let L : ℂ → ℂ := linearQDiff k a q c f
  let F : ℂ → ℂ := fun z ↦ (f z / a₀) ^ n
  let G : ℂ → ℂ := fun z ↦ (L z / a₀) ^ n
  have hLm : Meromorphic L := meromorphic_linearQDiff hf k a q c hq
  have hFm : Meromorphic F := meromorphic_pow_div hf a₀ n
  have hGm : Meromorphic G := meromorphic_pow_div hLm a₀ n
  have hFnc := not_eventuallyEq_const_pow_div hf hfnc ha₀ hn
  have hGnc := not_eventuallyEq_const_pow_div hLm hLnc ha₀ hn
  obtain ⟨SF, hSF, hF_le⟩ := derivZeroOffLogCounting_one_le hFm hFnc
  obtain ⟨SG, hSG, hG_le⟩ := derivZeroOffLogCounting_one_le hGm hGnc
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let S : ℝ → ℝ := fun r ↦ (1 / ((m : ℝ) + 1)) * (SF r + SG r)
  have hSF' : IsLogSmallError f SF :=
    (isSmallError_of_isSmallError_pow_div hf hfnc ha₀ hSF).isLogSmallError
  have hSG' : IsLogSmallError f SG :=
    isLogSmallError_of_isSmallError_pow_div_linearQDiff hf hfnc hord k a q c hq hLnc ha₀ n hSG
  refine ⟨S, (hSF'.add hSG').const_mul (1 / ((m : ℝ) + 1)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hF_le, hG_le] with r hr1 hFd hGd
  have hpart := sharedDiffLogCounting_eq_add F G 1 r
  have hshF := sharedHigherLogCounting_le_restrictedTruncated h1 hr1
  have hshG := sharedHigherLogCounting_le_restrictedTruncated h1.symm hr1
  have hderivF := restrictedTruncatedLogCounting_ge_le_derivZeroOff hFm hFnc m hr1
  have hderivG := restrictedTruncatedLogCounting_ge_le_derivZeroOff hGm hGnc m hr1
  have htop_eq : truncatedLogCounting G ⊤ r = truncatedLogCounting F ⊤ r :=
    congrFun hinf.truncatedLogCounting_eq.symm r
  have hFtop : truncatedLogCounting F ⊤ r = truncatedLogCounting f ⊤ r :=
    congrFun (truncatedLogCounting_pow_div_top hf ha₀ hn) r
  have hFzero : truncatedLogCounting F 0 r = truncatedLogCounting f 0 r :=
    congrFun (truncatedLogCounting_pow_div_zero hf ha₀ hn) r
  have hGzero : truncatedLogCounting G 0 r = truncatedLogCounting L 0 r :=
    congrFun (truncatedLogCounting_pow_div_zero hLm ha₀ hn) r
  dsimp only [F, G, L, S] at *
  have hsum : ((m : ℝ) + 1) *
      sharedDiffLogCounting (fun z ↦ (f z / a₀) ^ n)
        (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 r ≤
      (truncatedLogCounting f 0 r + truncatedLogCounting (linearQDiff k a q c f) 0 r) +
        2 * truncatedLogCounting f ⊤ r + (SF r + SG r) := by
    have h1' : ((m : ℝ) + 1) *
        sharedHigherLogCounting (fun z ↦ (f z / a₀) ^ n)
          (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 r ≤
        ((m : ℝ) + 1) *
          restrictedTruncatedLogCounting (fun z ↦ (f z / a₀) ^ n) 1 (m + 2 ≤ ·) r :=
      mul_le_mul_of_nonneg_left hshF hm1_pos.le
    have h2' : ((m : ℝ) + 1) *
        sharedHigherLogCounting (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n)
          (fun z ↦ (f z / a₀) ^ n) 1 r ≤
        ((m : ℝ) + 1) *
          restrictedTruncatedLogCounting
            (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 (m + 2 ≤ ·) r :=
      mul_le_mul_of_nonneg_left hshG hm1_pos.le
    rw [hpart, mul_add]
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum hm1_pos.le
  rw [mul_div_cancel_left₀ _ hm1_pos.ne'] at hdiv
  calc sharedDiffLogCounting (fun z ↦ (f z / a₀) ^ n)
        (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 r
      ≤ (truncatedLogCounting f 0 r + truncatedLogCounting (linearQDiff k a q c f) 0 r +
          2 * truncatedLogCounting f ⊤ r + (SF r + SG r)) / ((m : ℝ) + 1) := hdiv
    _ = (1 / ((m : ℝ) + 1)) * (truncatedLogCounting f 0 r +
          truncatedLogCounting (linearQDiff k a q c f) 0 r) +
        (2 / ((m : ℝ) + 1)) * truncatedLogCounting f ⊤ r +
        (1 / ((m : ℝ) + 1)) * (SF r + SG r) := by ring

end Lemma27

/-! ### Lemma 2.9: High-Multiplicity Poles and `V = yiAuxV F G` -/

section Lemma29

private lemma proximity_yiAuxV_isSmallError {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ∃ S₁ S₂ : ℝ → ℝ, IsSmallError F S₁ ∧ IsSmallError G S₂ ∧ ∀ᶠ r in atTop,
      proximity (yiAuxV F G) ⊤ r ≤ S₁ r + S₂ r := by
  let VF : ℂ → ℂ := fun z ↦ deriv F z / (F z - 1) - deriv F z / F z
  let VG : ℂ → ℂ := fun z ↦ deriv G z / (G z - 1) - deriv G z / G z
  have hVFm : Meromorphic VF :=
    (hF.deriv.div (hF.sub (Meromorphic.const 1))).sub (hF.deriv.div hF)
  have hVGm : Meromorphic VG :=
    (hG.deriv.div (hG.sub (Meromorphic.const 1))).sub (hG.deriv.div hG)
  have hpart : ∀ {H : ℂ → ℂ}, Meromorphic H → (¬ ∃ w : ℂ, H =ᶠ[codiscrete ℂ] fun _ ↦ w) →
      IsSmallError H (fun r ↦ proximity (fun z ↦ deriv H z / (H z - 1) - deriv H z / H z) ⊤ r) :=
    fun {H} hH hHnc ↦ by
      let H₁ : ℂ → ℂ := fun w ↦ H w - 1
      have hH₁m : Meromorphic H₁ := hH.sub (Meromorphic.const 1)
      have hH₁nc : ¬ ∃ w : ℂ, H₁ =ᶠ[codiscrete ℂ] fun _ ↦ w := by
        rintro ⟨w, hw⟩
        exact hHnc ⟨w + 1, hw.mono fun z hz ↦ by dsimp only [H₁] at hz; linear_combination hz⟩
      have hS₁ : IsSmallError H₁ (fun r ↦ proximity (fun z ↦ deriv H₁ z / H₁ z) ⊤ r) :=
        proximity_deriv_div_isSmallError_of_not_const hH₁m hH₁nc
      have hS₁_H : IsSmallError H (fun r ↦ proximity (fun z ↦ deriv H z / (H z - 1)) ⊤ r) := by
        have heq : (fun z ↦ deriv H z / (H z - 1)) = (fun z ↦ deriv H₁ z / H₁ z) := by
          ext z
          simp only [H₁, deriv_sub_const]
        rw [heq]
        refine isSmallError_of_characteristic_le (C := 1)
          (isSmallError_of_const_of_not_const hH hHnc (Real.posLog ‖(1 : ℂ)‖ + Real.log 2)) ?_ hS₁
        refine Eventually.of_forall fun r ↦ ?_
        have h1 := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := (1 : ℂ))
          (r := r) hH)).1
        change -(Real.posLog ‖(1 : ℂ)‖ + Real.log 2) ≤
          characteristic H ⊤ r - characteristic H₁ ⊤ r at h1
        linarith
      have hS₀ : IsSmallError H (fun r ↦ proximity (fun z ↦ deriv H z / H z) ⊤ r) :=
        proximity_deriv_div_isSmallError_of_not_const hH hHnc
      refine IsSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).mono fun r _ ↦ ?_)
        ((hS₁_H.add hS₀).add (isSmallError_of_const_of_not_const hH hHnc (Real.log 2)))
      let P1 : ℂ → ℂ := fun z ↦ deriv H z / (H z - 1)
      let P0 : ℂ → ℂ := fun z ↦ deriv H z / H z
      have hP1m : Meromorphic P1 := hH.deriv.div (hH.sub (Meromorphic.const 1))
      have hP0m : Meromorphic P0 := hH.deriv.div hH
      have hadd := proximity_add_top_le hP1m hP0m.neg r
      change proximity (P1 + (-P0)) ⊤ r ≤ proximity P1 ⊤ r + proximity (-P0) ⊤ r + Real.log 2
        at hadd
      rw [← sub_eq_add_neg, proximity_neg] at hadd
      have hp_nn : 0 ≤ proximity (P1 - P0) ⊤ r := proximity_nonneg (f := P1 - P0) (a := ⊤) r
      have hp1 : 0 ≤ proximity P1 ⊤ r := proximity_nonneg (f := P1) (a := ⊤) r
      have hp0 : 0 ≤ proximity P0 ⊤ r := proximity_nonneg (f := P0) (a := ⊤) r
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      change |proximity (P1 - P0) ⊤ r| ≤ |proximity P1 ⊤ r + proximity P0 ⊤ r + Real.log 2|
      rw [abs_of_nonneg hp_nn, abs_of_nonneg (add_nonneg (add_nonneg hp1 hp0) hlog2)]
      exact hadd
  let S₁ : ℝ → ℝ := fun r ↦ proximity VF ⊤ r + Real.log 2
  let S₂ : ℝ → ℝ := fun r ↦ proximity VG ⊤ r
  refine ⟨S₁, S₂,
    (hpart hF hFnc).add (isSmallError_of_const_of_not_const hF hFnc (Real.log 2)),
    hpart hG hGnc, (eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_⟩
  have hveq : yiAuxV F G =ᶠ[codiscrete ℂ] VF - VG := yiAuxV_eq_logDeriv_sub hF hG hFnc hGnc
  rw [proximity_congr_codiscrete hveq (by linarith)]
  have hadd := proximity_add_top_le hVFm hVGm.neg r
  change proximity (VF + (-VG)) ⊤ r ≤ proximity VF ⊤ r + proximity (-VG) ⊤ r + Real.log 2 at hadd
  rw [← sub_eq_add_neg, proximity_neg] at hadd
  dsimp only [S₁, S₂]
  linarith

/-- **Lemma 2.9** (`main.tex:182-189`): if `f` is zero-order non-constant meromorphic,
`F = (f / a₀)^n`, `G = (L_{kOp}(f, Δ) / a₀)^n`, `V = yiAuxV F G ≢ 0`, `F, G` share `(1, m)`,
and `f, L_{kOp}(f, Δ)` share `(∞, kWeight)`, then
`(n * kWeight + n - 1) N̄(r, ∞; f | ≥ kWeight + 1) ≤`
`N̄(r, 0; f) + N̄(r, 0; L_{kOp}(f, Δ)) + N̄_*(r, 1; F, G) + S_log(r, f)`. -/
theorem lemma2_9 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (kOp kWeight m n : ℕ) (hn : 1 ≤ n) (a q c : ℕ → ℂ) (hq : ∀ j ≤ kOp, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff kOp a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0)
    (hV : ¬ (yiAuxV (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff kOp a q c f z / a₀) ^ n) =ᶠ[codiscrete ℂ] 0))
    (h1 : SharesValueWithWeight (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff kOp a q c f z / a₀) ^ n) 1 (m : ℕ∞))
    (hinf : SharesValueWithWeight f (linearQDiff kOp a q c f) ⊤ (kWeight : ℕ∞)) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      ((n * kWeight + n - 1 : ℕ) : ℝ) *
        restrictedTruncatedLogCounting f ⊤ (kWeight + 1 ≤ ·) r ≤
        truncatedLogCounting f 0 r +
        truncatedLogCounting (linearQDiff kOp a q c f) 0 r +
        sharedDiffLogCounting (fun z ↦ (f z / a₀) ^ n)
          (fun z ↦ (linearQDiff kOp a q c f z / a₀) ^ n) 1 r + S r := by
  let L : ℂ → ℂ := linearQDiff kOp a q c f
  let F : ℂ → ℂ := fun z ↦ (f z / a₀) ^ n
  let G : ℂ → ℂ := fun z ↦ (L z / a₀) ^ n
  let V : ℂ → ℂ := yiAuxV F G
  have hLm : Meromorphic L := meromorphic_linearQDiff hf kOp a q c hq
  have hFm : Meromorphic F := meromorphic_pow_div hf a₀ n
  have hGm : Meromorphic G := meromorphic_pow_div hLm a₀ n
  have hVm : Meromorphic V := meromorphic_yiAuxV hFm hGm
  have hFnc := not_eventuallyEq_const_pow_div hf hfnc ha₀ hn
  have hGnc := not_eventuallyEq_const_pow_div hLm hLnc ha₀ hn
  obtain ⟨S₁, S₂, hS₁, hS₂, hprox⟩ := proximity_yiAuxV_isSmallError hFm hGm hFnc hGnc
  set CV : ℝ := max |Real.log ‖V 0‖| |Real.log ‖meromorphicTrailingCoeffAt V 0‖|
  let S : ℝ → ℝ := fun r ↦ S₁ r + S₂ r + CV
  have hS₁' : IsLogSmallError f S₁ :=
    (isSmallError_of_isSmallError_pow_div hf hfnc ha₀ hS₁).isLogSmallError
  have hS₂' : IsLogSmallError f S₂ :=
    isLogSmallError_of_isSmallError_pow_div_linearQDiff hf hfnc hord kOp a q c hq hLnc ha₀ n hS₂
  have hS : IsLogSmallError f S :=
    (hS₁'.add hS₂').add (IsLogSmallError.of_const_of_not_const hf hfnc CV)
  refine ⟨S, hS, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hprox] with r hr1 hprox_r
  have hdiv_le : ((n * kWeight + n - 1 : ℕ) : ℤ) •
      (filterDivisor (valueDivisor f ⊤) (fun _ y ↦ kWeight + 1 ≤ y.toNat)).truncate₁ ≤
      valueDivisor V 0 := by
    intro z
    simp only [Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, zsmul_eq_mul,
      Function.locallyFinsuppWithin.truncate_apply]
    classical
    rw [filterDivisor_apply]
    split_ifs with hkw
    · have hmf : kWeight + 1 ≤ valueMultiplicity f ⊤ z := by rwa [valueMultiplicity_def]
      have hmf_pos : 0 < valueMultiplicity f ⊤ z := by omega
      have hdiv_f : 1 ≤ valueDivisor f ⊤ z := by
        have := natCast_valueMultiplicity f ⊤ z
        omega
      rw [min_eq_right hdiv_f, mul_one]
      have hmL : kWeight + 1 ≤ valueMultiplicity L ⊤ z := by
        rcases hinf.eq_or_ge_succ z with heq | ⟨_, hge⟩
        · dsimp only [L]
          omega
        · exact hge
      have hPF_ge : n * kWeight + n ≤ valueMultiplicity F ⊤ z := by
        rw [valueMultiplicity_pow_div_top hf ha₀ n z]
        nlinarith
      have hPG_ge : n * kWeight + n ≤ valueMultiplicity G ⊤ z := by
        rw [valueMultiplicity_pow_div_top hLm ha₀ n z]
        nlinarith
      have hPF_pos : 0 < valueMultiplicity F ⊤ z := by
        have : 1 ≤ n * kWeight + n := by nlinarith
        omega
      have hPG_pos : 0 < valueMultiplicity G ⊤ z := by
        have : 1 ≤ n * kWeight + n := by nlinarith
        omega
      have hVord := yiAuxV_zero_order_at_pole hFm hGm hV hPF_pos hPG_pos
      have hmin : (n * kWeight + n : ℤ) ≤
          min (valueMultiplicity F ⊤ z : ℤ) (valueMultiplicity G ⊤ z : ℤ) :=
        le_min (by exact_mod_cast hPF_ge) (by exact_mod_cast hPG_ge)
      have hdiv_V : ((n * kWeight + n - 1 : ℕ) : ℤ) ≤ divisor V univ z := by
        dsimp only [V]
        have h1n : 1 ≤ n * kWeight + n := by nlinarith
        omega
      rw [valueDivisor_zero, Function.locallyFinsuppWithin.posPart_apply]
      exact hdiv_V.trans (le_max_left _ _)
    · rw [min_eq_left zero_le_one, mul_zero]
      exact valueDivisor_nonneg V 0 z
  have hlog_div := Function.locallyFinsuppWithin.logCounting_le hdiv_le hr1
  simp only [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
    logCounting_valueDivisor] at hlog_div
  rw [← restrictedTruncatedLogCounting_def] at hlog_div
  have hNV0 := logCounting_zero_le_characteristic_add hVm r
  have hNVtop := logCounting_yiAuxV_top_le hFm hGm hFnc hGnc h1.to_IM hr1
  have hFzero : truncatedLogCounting F 0 r = truncatedLogCounting f 0 r :=
    congrFun (truncatedLogCounting_pow_div_zero hf ha₀ hn) r
  have hGzero : truncatedLogCounting G 0 r = truncatedLogCounting L 0 r :=
    congrFun (truncatedLogCounting_pow_div_zero hLm ha₀ hn) r
  have hcharV : characteristic V ⊤ r = proximity V ⊤ r + logCounting V ⊤ r := rfl
  dsimp only [S]
  linarith

end Lemma29

/-! ### Lemmas 2.10, 2.11, 2.13, and 2.14 -/

section RemainingLemmas

/-- **Lemma 2.10 (general zero-order form)** (`main.tex:190-191`): if non-constant meromorphic
`F, G` share `∞` ignoring multiplicities, `nevanlinnaOrder G = 0`, and
`yiAuxV F G =ᶠ[codiscrete ℂ] 0`, then `F =ᶠ[codiscrete ℂ] G`. -/
theorem lemma2_10_of_order_zero {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGord : nevanlinnaOrder G = 0) (hinf : SharesValueIM F G ⊤)
    (hV : yiAuxV F G =ᶠ[codiscrete ℂ] 0) :
    F =ᶠ[codiscrete ℂ] G := by
  obtain ⟨c, hc0, hrel⟩ := exists_const_mul_of_yiAuxV_eq_zero hF hG hFnc hGnc hV
  by_cases hc1 : c = 1
  · subst hc1
    filter_upwards [hrel, codiscrete_ne_zero_of_not_const hF hFnc,
      codiscrete_ne_zero_of_not_const hG hGnc] with z hz hFz hGz
    rw [one_mul] at hz
    have hdiff : (F z - 1) * G z = (G z - 1) * F z := by
      field_simp [hFz, hGz] at hz
      linear_combination hz
    linear_combination hdiff
  · exfalso
    by_cases hpole : ∃ z₀ : ℂ, 0 < valueMultiplicity G ⊤ z₀
    · obtain ⟨z₀, hz₀G⟩ := hpole
      have hz₀F : 0 < valueMultiplicity F ⊤ z₀ := ((sharesValueIM_iff F G ⊤).mp hinf z₀).mpr hz₀G
      have hord_pos : ∀ {H : ℂ → ℂ}, Meromorphic H → (¬ ∃ w : ℂ, H =ᶠ[codiscrete ℂ] fun _ ↦ w) →
          0 < valueMultiplicity H ⊤ z₀ → (0 : WithTop ℤ) < meromorphicOrderAt H⁻¹ z₀ := by
        intro H hH hHnc hHpos
        have hdiv := valueMultiplicity_top H z₀
        rw [divisor_apply hH.meromorphicOn (mem_univ z₀)] at hdiv
        cases hordH : meromorphicOrderAt H z₀ with
        | top => simp [hordH] at hdiv; omega
        | coe m =>
          rw [hordH, WithTop.untop₀_coe] at hdiv
          rw [meromorphicOrderAt_inv, hordH, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
          exact WithTop.coe_lt_coe.mpr (by omega)
      have hFinv_pos := hord_pos hF hFnc hz₀F
      have hGinv_pos := hord_pos hG hGnc hz₀G
      have heq_nhds : (fun _ : ℂ ↦ c - 1) =ᶠ[𝓝[≠] z₀] fun w ↦ c * (G w)⁻¹ - (F w)⁻¹ := by
        filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hrel z₀,
          mem_codiscrete_iff_forall_mem_nhdsNE.mp (codiscrete_ne_zero_of_not_const hF hFnc) z₀,
          mem_codiscrete_iff_forall_mem_nhdsNE.mp (codiscrete_ne_zero_of_not_const hG hGnc) z₀]
          with w hw hFw hGw
        field_simp [hFw, hGw] at hw ⊢
        linear_combination -hw
      have hord_c : meromorphicOrderAt (fun _ : ℂ ↦ c - 1) z₀ = 0 := by
        rw [(analyticAt_const (v := c - 1) (x := z₀)).meromorphicOrderAt_eq,
          (analyticAt_const (v := c - 1) (x := z₀)).analyticOrderAt_eq_zero.mpr
            (sub_ne_zero.mpr hc1)]
        rfl
      have hGinv_c : (0 : WithTop ℤ) < meromorphicOrderAt (fun w ↦ c * (G w)⁻¹) z₀ := by
        have hmul : (fun w ↦ c * (G w)⁻¹) = (fun _ ↦ c) * G⁻¹ := rfl
        rw [hmul, meromorphicOrderAt_mul (MeromorphicAt.const c z₀) (hG z₀).inv]
        exact lt_of_lt_of_le hGinv_pos
          (le_add_of_nonneg_left analyticAt_const.meromorphicOrderAt_nonneg)
      have hFinv_neg : (0 : WithTop ℤ) < meromorphicOrderAt (fun w ↦ -(F w)⁻¹) z₀ := by
        rw [← meromorphicOrderAt_fun_neg]
        exact hFinv_pos
      have hpos : (0 : WithTop ℤ) < meromorphicOrderAt (fun _ : ℂ ↦ c - 1) z₀ := by
        rw [meromorphicOrderAt_congr heq_nhds,
          show (fun w ↦ c * (G w)⁻¹ - (F w)⁻¹) =
            (fun w ↦ c * (G w)⁻¹) + (fun w ↦ -(F w)⁻¹) by ext w; simp [sub_eq_add_neg]]
        exact lt_of_lt_of_le (lt_min hGinv_c hFinv_neg)
          (meromorphicOrderAt_add ((MeromorphicAt.const c z₀).mul (hG z₀).inv) (hF z₀).inv.neg)
      rw [hord_c] at hpos
      exact lt_irrefl 0 hpos
    · push Not at hpole
      have hG_top0 : ∀ z : ℂ, valueMultiplicity G ⊤ z = 0 := fun z ↦
        Nat.eq_zero_of_le_zero (hpole z)
      have hF_top0 : ∀ z : ℂ, valueMultiplicity F ⊤ z = 0 := fun z ↦ by
        by_contra h
        have := ((sharesValueIM_iff F G ⊤).mp hinf z).mp (Nat.pos_of_ne_zero h)
        have := hG_top0 z
        omega
      have h_analytic_nf : ∀ {H : ℂ → ℂ}, Meromorphic H →
          (¬ ∃ w : ℂ, H =ᶠ[codiscrete ℂ] fun _ ↦ w) →
          (∀ z : ℂ, valueMultiplicity H ⊤ z = 0) →
          Differentiable ℂ (toMeromorphicNFOn H univ) := by
        intro H hH hHnc htop0 z
        have hnn : (0 : WithTop ℤ) ≤ meromorphicOrderAt H z := by
          by_contra hlt
          push Not at hlt
          have hdiv := valueMultiplicity_top H z
          rw [divisor_apply hH.meromorphicOn (mem_univ z), htop0 z] at hdiv
          cases hord : meromorphicOrderAt H z with
          | top => exact hHnc ⟨0, (hH.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
              ⟨z, hord⟩⟩
          | coe m =>
            have hm : m < 0 := WithTop.coe_lt_coe.mp (hord ▸ hlt)
            rw [hord, WithTop.untop₀_coe] at hdiv
            omega
        have hnf := meromorphicNFOn_toMeromorphicNFOn H univ
        have han : AnalyticAt ℂ (toMeromorphicNFOn H univ) z := by
          rw [← (hnf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
            meromorphicOrderAt_toMeromorphicNFOn hH.meromorphicOn (mem_univ z)]
          exact hnn
        exact han.differentiableAt
      let F₀ : ℂ → ℂ := toMeromorphicNFOn F univ
      let G₀ : ℂ → ℂ := toMeromorphicNFOn G univ
      have hF₀_diff : Differentiable ℂ F₀ := h_analytic_nf hF hFnc hF_top0
      have hG₀_diff : Differentiable ℂ G₀ := h_analytic_nf hG hGnc hG_top0
      have hFF₀ : F =ᶠ[codiscrete ℂ] F₀ := toMeromorphicNFOn_eqOn_codiscrete hF.meromorphicOn
      have hGG₀ : G =ᶠ[codiscrete ℂ] G₀ := toMeromorphicNFOn_eqOn_codiscrete hG.meromorphicOn
      have hG₀_ord : nevanlinnaOrder G₀ = 0 := by
        rw [← nonpos_iff_eq_zero]
        refine (nevanlinnaOrder_le_coe_iff (σ := 0)).mpr fun σ' hσ' ↦ ?_
        have hHasOrd_G : HasOrderLE G 0 := (nevanlinnaOrder_le_coe_iff (σ := 0)).mp hGord.le
        refine (hHasOrd_G σ' hσ').congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        exact characteristic_congr_codiscrete hGG₀ (by linarith)
      let b₀ : ℂ := c / (c - 1)
      have hc1_ne : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
      have hb₀_ne : b₀ ≠ 0 := div_ne_zero hc0 hc1_ne
      have homits : ∀ z : ℂ, G₀ z ≠ b₀ := by
        intro z₀ hz₀
        have heq_nhds : (fun w ↦ F₀ w * ((1 - c) * G₀ w + c)) =ᶠ[𝓝[≠] z₀] G₀ := by
          filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hrel z₀,
            mem_codiscrete_iff_forall_mem_nhdsNE.mp hFF₀ z₀,
            mem_codiscrete_iff_forall_mem_nhdsNE.mp hGG₀ z₀,
            mem_codiscrete_iff_forall_mem_nhdsNE.mp (codiscrete_ne_zero_of_not_const hF hFnc) z₀,
            mem_codiscrete_iff_forall_mem_nhdsNE.mp (codiscrete_ne_zero_of_not_const hG hGnc) z₀]
            with w hw hFw hGw hFne hGne
          rw [← hFw, ← hGw]
          field_simp [hFne, hGne] at hw
          linear_combination hw
        have hcont1 : ContinuousAt (fun w ↦ F₀ w * ((1 - c) * G₀ w + c)) z₀ :=
          (hF₀_diff.continuous.mul
            (((continuous_const.mul hG₀_diff.continuous).add continuous_const))).continuousAt
        have hcont2 : ContinuousAt G₀ z₀ := hG₀_diff.continuous.continuousAt
        have heq_z₀ : F₀ z₀ * ((1 - c) * G₀ z₀ + c) = G₀ z₀ :=
          tendsto_nhds_unique hcont1.continuousWithinAt.tendsto
            (hcont2.continuousWithinAt.tendsto.congr' heq_nhds.symm)
        rw [hz₀] at heq_z₀
        have hzero_fac : (1 - c) * b₀ + c = 0 := by
          dsimp only [b₀]
          field_simp [hc1_ne]
          ring
        rw [hzero_fac, mul_zero] at heq_z₀
        exact hb₀_ne heq_z₀.symm
      obtain ⟨w, hw⟩ := exists_eq_const_of_differentiable_order_zero_omits hG₀_diff hG₀_ord homits
      exact hGnc ⟨w, hGG₀.mono fun z hz ↦ hz.trans (hw z)⟩

/-- **Lemma 2.10** (`main.tex:190-191`) specialized to `F = (f / a₀)^n` and
`G = (L_k(f, Δ) / a₀)^n` for non-constant zero-order meromorphic `f`. -/
theorem lemma2_10 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hinf : SharesValueIM (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) ⊤)
    (hV : yiAuxV (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) =ᶠ[codiscrete ℂ] 0) :
    (fun z ↦ (f z / a₀) ^ n) =ᶠ[codiscrete ℂ]
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) := by
  have hLm := meromorphic_linearQDiff hf k a q c hq
  have hGord : nevanlinnaOrder (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) = 0 :=
    nevanlinnaOrder_pow_div_eq_zero hLm (nevanlinnaOrder_linearQDiff_eq_zero hf hord k a q c hq)
      a₀ n
  exact lemma2_10_of_order_zero (meromorphic_pow_div hf a₀ n) (meromorphic_pow_div hLm a₀ n)
    (not_eventuallyEq_const_pow_div hf hfnc ha₀ hn)
    (not_eventuallyEq_const_pow_div hLm hLnc ha₀ hn) hGord hinf hV

/-- **Lemma 2.11 (general form)** (`main.tex:192-193`): if non-constant meromorphic `F, G` share
`∞` ignoring multiplicities and `yiAuxH F G =ᶠ[codiscrete ℂ] 0`, then `F` and `G` share `1` and
`∞` counting multiplicities and are related by a non-degenerate Möbius transformation. -/
theorem lemma2_11_general {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hinf : SharesValueIM F G ⊤) (hH : yiAuxH F G =ᶠ[codiscrete ℂ] 0) :
    SharesValueCM F G 1 ∧ SharesValueCM F G ⊤ ∧
      ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
        F =ᶠ[codiscrete ℂ] (fun z ↦ (α * G z + β) / (γ * G z + δ)) := by
  obtain ⟨α, β, γ, δ, hdet, hmob, h1CM, himp⟩ :=
    exists_moebius_of_yiAuxH_eq_zero hF hG hFnc hGnc hH
  exact ⟨h1CM, himp hinf, α, β, γ, δ, hdet, hmob⟩

/-- **Lemma 2.11** (`main.tex:192-193`) specialized to `F = (f / a₀)^n` and
`G = (L_k(f, Δ) / a₀)^n`. -/
theorem lemma2_11 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hinf : SharesValueIM (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) ⊤)
    (hH : yiAuxH (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) =ᶠ[codiscrete ℂ] 0) :
    SharesValueCM (fun z ↦ (f z / a₀) ^ n) (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 ∧
      SharesValueCM (fun z ↦ (f z / a₀) ^ n) (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) ⊤ ∧
      ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
        (fun z ↦ (f z / a₀) ^ n) =ᶠ[codiscrete ℂ]
          (fun z ↦ (α * (linearQDiff k a q c f z / a₀) ^ n + β) /
            (γ * (linearQDiff k a q c f z / a₀) ^ n + δ)) := by
  have hLm := meromorphic_linearQDiff hf k a q c hq
  exact lemma2_11_general (meromorphic_pow_div hf a₀ n) (meromorphic_pow_div hLm a₀ n)
    (not_eventuallyEq_const_pow_div hf hfnc ha₀ hn)
    (not_eventuallyEq_const_pow_div hLm hLnc ha₀ hn) hinf hH

/-- **Lemma 2.13 (Banerjee)** (`main.tex:201-202`): if `F` and `G` share `(1, m)`, then
`N̄(r, 1; F) + N̄(r, 1; G) - N_E^{1)}(r, 1; F, G) + (m - 1/2) N̄_*(r, 1; F, G) ≤`
`(1/2)(N(r, 1; F) + N(r, 1; G))`. -/
theorem lemma2_13 {F G : ℂ → ℂ} {m : ℕ} (hsh : SharesValueWithWeight F G 1 (m : ℕ∞))
    {r : ℝ} (hr : 1 ≤ r) :
    truncatedLogCounting F 1 r + truncatedLogCounting G 1 r -
      sharedSimpleLogCounting F G 1 r +
      ((m : ℝ) - 1 / 2) * sharedDiffLogCounting F G 1 r ≤
    (1 / 2 : ℝ) * (logCounting F 1 r + logCounting G 1 r) :=
  banerjee_weighted_sharing_ineq hsh hr

/-- **Lemma 2.14 (general form, Lahiri–Banerjee)** (`main.tex:203-204`): if non-constant
meromorphic `F` and `G` share `(1, 0)` and `(∞, 0)`, then for all `r ≥ 1`,
`N(r, ∞; H) ≤ N̄(r, 0; F | ≥ 2) + N̄(r, 0; G | ≥ 2) + N̄_*(r, 1; F, G) +`
`N̄_*(r, ∞; F, G) + N̄₀(r, 0; F', {0, 1}) + N̄₀(r, 0; G', {0, 1})`. -/
theorem lemma2_14_general {F G : ℂ → ℂ} (hF : Meromorphic F) (hG : Meromorphic G)
    (hFnc : ¬ ∃ w : ℂ, F =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hGnc : ¬ ∃ w : ℂ, G =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (h1 : SharesValueIM F G 1) (hinf : SharesValueIM F G ⊤) {r : ℝ} (hr : 1 ≤ r) :
    logCounting (yiAuxH F G) ⊤ r ≤
      restrictedTruncatedLogCounting F 0 (2 ≤ ·) r +
      restrictedTruncatedLogCounting G 0 (2 ≤ ·) r +
      sharedDiffLogCounting F G 1 r +
      sharedDiffLogCounting F G ⊤ r +
      ramificationTruncatedLogCounting F {0, 1} r +
      ramificationTruncatedLogCounting G {0, 1} r :=
  logCounting_yiAuxH_top_le hF hG hFnc hGnc h1 hinf hr

/-- **Lemma 2.14** (`main.tex:203-204`) specialized to `F = (f / a₀)^n` and
`G = (L_k(f, Δ) / a₀)^n`. -/
theorem lemma2_14 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0)
    (hLnc : ¬ ∃ w : ℂ, linearQDiff k a q c f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (h1 : SharesValueIM (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1)
    (hinf : SharesValueIM (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) ⊤)
    {r : ℝ} (hr : 1 ≤ r) :
    logCounting (yiAuxH (fun z ↦ (f z / a₀) ^ n)
      (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n)) ⊤ r ≤
      restrictedTruncatedLogCounting (fun z ↦ (f z / a₀) ^ n) 0 (2 ≤ ·) r +
      restrictedTruncatedLogCounting (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 0 (2 ≤ ·) r +
      sharedDiffLogCounting (fun z ↦ (f z / a₀) ^ n)
        (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) 1 r +
      sharedDiffLogCounting (fun z ↦ (f z / a₀) ^ n)
        (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) ⊤ r +
      ramificationTruncatedLogCounting (fun z ↦ (f z / a₀) ^ n) {0, 1} r +
      ramificationTruncatedLogCounting (fun z ↦ (linearQDiff k a q c f z / a₀) ^ n) {0, 1} r := by
  have hLm := meromorphic_linearQDiff hf k a q c hq
  exact lemma2_14_general (meromorphic_pow_div hf a₀ n) (meromorphic_pow_div hLm a₀ n)
    (not_eventuallyEq_const_pow_div hf hfnc ha₀ hn)
    (not_eventuallyEq_const_pow_div hLm hLnc ha₀ hn) h1 hinf hr

end RemainingLemmas

end Papers.arxiv_2103_03630
