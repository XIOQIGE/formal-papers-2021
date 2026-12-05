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

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.RamifiedSecondMain
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.Order

/-!
# Shift, Counting, and Polynomial-Difference Lemmas for `arXiv:2103.03630`

Formalizes Lemmas 2.1–2.4, Lemma 2.6, and Lemmas 2.15–2.16 of Haldar (`arXiv:2103.03630v1`),
together with small-error transfer and characteristic estimates for `q`-shift and `q`-difference
polynomials on meromorphic and entire functions of zero Nevanlinna order.

## Main declarations

* `Papers.arxiv_2103_03630.lemma2_1`, `Papers.arxiv_2103_03630.lemma2_1_inv`:
  zero-order `q`-shift logarithmic difference estimates `m(r, f(qz + c) / f(z)) = S_log(r, f)`
  and `m(r, f(z) / f(qz + c)) = S_log(r, f)`.
* `Papers.arxiv_2103_03630.lemma2_2_characteristic`,
  `Papers.arxiv_2103_03630.lemma2_2_logCounting_top`,
  `Papers.arxiv_2103_03630.lemma2_2_logCounting_zero`,
  `Papers.arxiv_2103_03630.lemma2_2_truncatedLogCounting_top`,
  `Papers.arxiv_2103_03630.lemma2_2_truncatedLogCounting_zero`:
  zero-order `q`-shift invariance of `T`, `N(·, ∞)`, `N(·, 0)`, `N̄(·, ∞)`, and `N̄(·, 0)`.
* `Papers.arxiv_2103_03630.lemma2_3`: Lahiri–Dewan derivative zero-counting inequality.
* `Papers.arxiv_2103_03630.lemma2_4`, `Papers.arxiv_2103_03630.lemma2_4_poly`:
  Valiron–Mohon'ko characteristic formulas for rational and polynomial compositions.
* `Papers.arxiv_2103_03630.characteristic_linearQShift_le`,
  `Papers.arxiv_2103_03630.characteristic_linearQDiff_le`,
  `Papers.arxiv_2103_03630.lemma2_6`, `Papers.arxiv_2103_03630.lemma2_6_linearQShift`:
  characteristic upper bounds for `L_k(f, E_q)` and `L_k(f, Δ)` and small-error transfer.
* `Papers.arxiv_2103_03630.lemma2_15_meromorphic`,
  `Papers.arxiv_2103_03630.lemma2_15_entire_zero`,
  `Papers.arxiv_2103_03630.lemma2_15_entire_repaired`,
  `Papers.arxiv_2103_03630.lemma2_16_meromorphic`,
  `Papers.arxiv_2103_03630.lemma2_16_entire`:
  two-sided characteristic estimates for `P(f) L_k(f, E_q)` and `P(f) L_k(f, Δ)`.

## Source correspondence

Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
Sharing Two Sets*, `arXiv:2103.03630v1`, `main.tex`,
Section 2 (Lemmas 2.1–2.4, 2.6, 2.15, 2.16).

## Source notes

* Lemma 2.2 (`main.tex:156-159`): the reduced counting displays omit overbars on the RHS (`N`
  instead of `\ol N`), and the zero/pole counting displays omit `; 0` / `; \infty` on the RHS;
  formalized with the intended `N(r, 0; f)`, `N̄(r, ∞; f)`, and `N̄(r, 0; f)`.
* Lemma 2.15 (`main.tex:206`): for entire zero-order `f`, the paper claims
  `T(r, P(f) L_k(f, E_q)) = (n + 1) T(r, f) + S(r, f)` for arbitrary `k`, which fails for `k ≥ 1`
  when `L_k(f, E_q)` has small characteristic (e.g. `f(z) = jacobiZeroOrder 2 z + z`,
  `L_1(f, E_q)(z) = f(z) - f(-z) = 2 z`, where `T(r, P(f) L_1) = n T(r, f) + S(r, f)`). We
  formalize both the faithful `k = 0` (`a 0 ≠ 0`) equality (`lemma2_15_entire_zero`) and the sharp
  general-`k` bounds `n T(r, f) + S_1 ≤ T(r, P(f) L_k(f, E_q)) ≤ (n + 1) T(r, f) + S_2`
  (`lemma2_15_entire_repaired`).
* Lemma 2.16 (`main.tex:214`): the meromorphic display prints `L_k(f, E_q)` in place of
  `L_k(f, Δ)`; formalized for `linearQDiff k a q c f`.
-/

public section

open Complex Filter Function MeromorphicOn Polynomial Set ValueDistribution

namespace Papers.arxiv_2103_03630

/-! ### Internal Helpers -/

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

private lemma meromorphicOrderAt_ne_top_of_not_eventually_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hne ((hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩)

private lemma codiscrete_ne_zero_of_not_eventually_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
  hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦
    meromorphicOrderAt_ne_top_of_not_eventually_zero hf hne u

private lemma not_eventually_zero_of_not_const {f : ℂ → ℂ}
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) : ¬ (f =ᶠ[codiscrete ℂ] 0) :=
  fun h0 ↦ hne ⟨0, h0⟩

private lemma isSmallError_of_const_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℝ) :
    IsSmallError f (fun _ ↦ c) :=
  ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦
    ((tendsto_characteristic_top_atTop hf hne).eventually_ge_atTop (|c| / ε)).mono
      fun _ hr _ ↦ (div_le_iff₀' hε).mp hr⟩

private lemma isSmallError_of_isBigO_one_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {S : ℝ → ℝ}
    (hO : S =O[atTop] (1 : ℝ → ℝ)) : IsSmallError f S := by
  obtain ⟨C, hC⟩ := hO.bound
  refine IsSmallError.of_abs_le (hC.mono fun _ hr ↦ ?_)
    (isSmallError_of_const_of_not_const hf hne C)
  rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hr
  exact hr.trans (le_abs_self C)

private lemma isSmallError_of_characteristic_le {f g : ℂ → ℂ} {S S₀ : ℝ → ℝ} {C : ℝ}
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

private lemma logCounting_zero_le_characteristic_add {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    logCounting f 0 r ≤ characteristic f ⊤ r +
      max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have h1 := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1
  have hp : 0 ≤ proximity f⁻¹ ⊤ r := proximity_nonneg (f := f⁻¹) (a := ⊤) r
  have hchar : characteristic f⁻¹ ⊤ r = proximity f⁻¹ ⊤ r + logCounting f 0 r := by
    rw [← logCounting_inv]
    rfl
  linarith

private lemma differentiable_meromorphic {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f :=
  fun z ↦ ((hf.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt

private lemma differentiable_polynomial_comp (P : ℂ[X]) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (fun z ↦ P.eval (f z)) := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact Differentiable.fun_sum fun i _ ↦ (differentiable_const _).mul (hf.pow i)

private lemma not_eventually_zero_inv_of_not_const {f : ℂ → ℂ}
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) : ¬ (f⁻¹ =ᶠ[codiscrete ℂ] 0) :=
  fun h0 ↦ hne ⟨0, h0.mono fun _ hz ↦ inv_eq_zero.mp hz⟩

end Helpers

/-! ### Lemmas 2.1–2.4: `q`-Shift Estimates, Lahiri–Dewan, and Valiron–Mohon'ko -/

section BasicLemmas

/-- **Lemma 2.1** (`main.tex:152-153`): for a meromorphic function `f` of zero Nevanlinna order
and `q ≠ 0`, `m(r, E_{q,c} f / f) = S_log(r, f)`. -/
theorem lemma2_1 {f : ℂ → ℂ} (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ proximity (fun z ↦ qShift q c f z / f z) ⊤ r) := by
  simpa only [qShift_apply] using proximity_qShift_div_isLogSmallError hf hord hq c

/-- Reciprocal form of Lemma 2.1: `m(r, f / E_{q,c} f) = S_log(r, f)`. -/
theorem lemma2_1_inv {f : ℂ → ℂ} (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ proximity (fun z ↦ f z / qShift q c f z) ⊤ r) := by
  simpa only [qShift_apply] using proximity_div_qShift_isLogSmallError hf hord hq c

/-- **Lemma 2.2 (characteristic)** (`main.tex:154-156`): for zero-order meromorphic `f` and
`q ≠ 0`, `T(r, E_{q,c} f) = T(r, f) + S_log(r, f)`. -/
theorem lemma2_2_characteristic {f : ℂ → ℂ} (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ characteristic (qShift q c f) ⊤ r - characteristic f ⊤ r) := by
  simpa only [qShift_def] using characteristic_qShift_sub_isLogSmallError hf hord hq c

/-- **Lemma 2.2 (pole counting)** (`main.tex:156`): for zero-order meromorphic `f` and `q ≠ 0`,
`N(r, ∞; E_{q,c} f) = N(r, ∞; f) + S_log(r, f)`. -/
theorem lemma2_2_logCounting_top {f : ℂ → ℂ} (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ logCounting (qShift q c f) ⊤ r - logCounting f ⊤ r) := by
  simpa only [qShift_def] using logCounting_top_qShift_sub_isLogSmallError hf hord hq c

/-- **Lemma 2.2 (zero counting)** (`main.tex:157`): for zero-order meromorphic `f` and `q ≠ 0`,
`N(r, 0; E_{q,c} f) = N(r, 0; f) + S_log(r, f)`. -/
theorem lemma2_2_logCounting_zero {f : ℂ → ℂ} (hf : Meromorphic f) (hord : nevanlinnaOrder f = 0)
    {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ logCounting (qShift q c f) 0 r - logCounting f 0 r) := by
  simpa only [qShift_def] using logCounting_zero_qShift_sub_isLogSmallError hf hord hq c

/-- **Lemma 2.2 (reduced pole counting)** (`main.tex:158`): for zero-order meromorphic `f` and
`q ≠ 0`, `N̄(r, ∞; E_{q,c} f) = N̄(r, ∞; f) + S_log(r, f)`. -/
theorem lemma2_2_truncatedLogCounting_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f
      (fun r ↦ truncatedLogCounting (qShift q c f) ⊤ r - truncatedLogCounting f ⊤ r) := by
  simpa only [qShift_def] using truncatedLogCounting_top_qShift_sub_isLogSmallError hf hord hq c

/-- **Lemma 2.2 (reduced zero counting)** (`main.tex:159`): for zero-order meromorphic `f` and
`q ≠ 0`, `N̄(r, 0; E_{q,c} f) = N̄(r, 0; f) + S_log(r, f)`. -/
theorem lemma2_2_truncatedLogCounting_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f
      (fun r ↦ truncatedLogCounting (qShift q c f) 0 r - truncatedLogCounting f 0 r) := by
  simpa only [qShift_def] using truncatedLogCounting_zero_qShift_sub_isLogSmallError hf hord hq c

/-- **Lemma 2.3 (Lahiri–Dewan)** (`main.tex:163`): for non-constant meromorphic `f` with
`f⁽ᵏ⁾ ≢ 0`, `N(r, 0; f⁽ᵏ⁾ | f ≠ 0) ≤ k N̄(r, ∞; f) + N(r, 0; f | < k) + k N̄(r, 0; f | ≥ k) +
S(r, f)`. -/
theorem lemma2_3 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (k : ℕ)
    (hfk : ¬ (iteratedDeriv k f =ᶠ[codiscrete ℂ] 0)) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ᶠ r in atTop,
      derivZeroOffLogCounting f k r ≤
        (k : ℝ) * truncatedLogCounting f ⊤ r +
        restrictedLogCounting f 0 (· < k) r +
        (k : ℝ) * restrictedTruncatedLogCounting f 0 (k ≤ ·) r + S r :=
  lahiri_dewan_deriv_zeros hf hne k hfk

/-- **Lemma 2.4 (Valiron–Mohon'ko, rational)** (`main.tex:164`): for coprime nonzero polynomials
`P, Q : ℂ[X]` and non-constant meromorphic `f`,
`T(r, P(f) / Q(f)) = max(deg P, deg Q) T(r, f) + S(r, f)`. -/
theorem lemma2_4 {P Q : ℂ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) (hcop : IsCoprime P Q)
    {f : ℂ → ℂ} (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    IsSmallError f (fun r ↦
      characteristic (fun z ↦ P.eval (f z) / Q.eval (f z)) ⊤ r -
        (max P.natDegree Q.natDegree : ℝ) * characteristic f ⊤ r) :=
  isSmallError_of_isBigO_one_of_not_const hf hne
    (isBigO_characteristic_polynomial_div_comp_sub_of_coprime hP hQ hcop hf hne)

/-- **Lemma 2.4 (polynomial specialization)**: for nonzero `P : ℂ[X]` and non-constant
meromorphic `f`, `T(r, P(f)) = (deg P) T(r, f) + S(r, f)`. -/
theorem lemma2_4_poly {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    IsSmallError f (fun r ↦
      characteristic (fun z ↦ P.eval (f z)) ⊤ r - (P.natDegree : ℝ) * characteristic f ⊤ r) :=
  isSmallError_of_isBigO_one_of_not_const hf hne
    (isBigO_characteristic_polynomial_comp_sub hP hf)

/-- Exact characteristic formula for `(f / a)^n`: `T(r, (f / a)^n) = n * T(r, f / a)`. -/
theorem characteristic_pow_div_eq (f : ℂ → ℂ) (hf : Meromorphic f) (a : ℂ) (n : ℕ) (r : ℝ) :
    characteristic (fun z ↦ (f z / a) ^ n) ⊤ r =
      (n : ℝ) * characteristic (fun z ↦ f z / a) ⊤ r := by
  have hmero : Meromorphic (fun z ↦ f z / a) := hf.div (Meromorphic.const a)
  have hpow : (fun z ↦ (f z / a) ^ n) = (fun z ↦ f z / a) ^ n := rfl
  rw [hpow, characteristic_pow_top hmero]
  simp [nsmul_eq_mul]

/-- `T(r, (f / a)^n) - n * T(r, f) = S(r, f)` for `a ≠ 0` and non-constant meromorphic `f`. -/
theorem isSmallError_characteristic_pow_div_sub {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    IsSmallError f (fun r ↦
      characteristic (fun z ↦ (f z / a) ^ n) ⊤ r - (n : ℝ) * characteristic f ⊤ r) := by
  have hO := isBigO_characteristic_sub_characteristic_const_mul hf (inv_ne_zero ha)
  have hdiv : (fun z ↦ f z / a) = a⁻¹ • f := by
    ext z
    simp [div_eq_inv_mul]
  refine isSmallError_of_isBigO_one_of_not_const hf hne ?_
  have hOn : (fun r ↦ (n : ℝ) * (characteristic (a⁻¹ • f) ⊤ r - characteristic f ⊤ r)) =O[atTop]
      (1 : ℝ → ℝ) := (hO.neg_left.const_mul_left (n : ℝ)).congr_left fun r ↦ by
    simp only [Pi.sub_apply]
    ring
  refine hOn.congr_left fun r ↦ ?_
  rw [characteristic_pow_div_eq f hf a n r, hdiv]
  ring

/-- Small-error transfer from `(f / a)^n` (`a ≠ 0`) back to `f`. -/
theorem isSmallError_of_isSmallError_pow_div {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {a : ℂ} (ha : a ≠ 0) {n : ℕ}
    {S : ℝ → ℝ} (hS : IsSmallError (fun z ↦ (f z / a) ^ n) S) : IsSmallError f S := by
  refine isSmallError_of_characteristic_le (C := (n : ℝ))
    (isSmallError_characteristic_pow_div_sub hf hne ha n) ?_ hS
  exact Eventually.of_forall fun r ↦ le_of_eq (by ring)

/-- Logarithmic small-error transfer from `(f / a)^n` (`a ≠ 0`) back to `f`. -/
theorem isLogSmallError_of_isLogSmallError_pow_div {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {a : ℂ} (ha : a ≠ 0) {n : ℕ}
    {S : ℝ → ℝ} (hS : IsLogSmallError (fun z ↦ (f z / a) ^ n) S) : IsLogSmallError f S := by
  refine isLogSmallError_of_characteristic_le (C := (n : ℝ)) hasZeroLogarithmicDensity_empty
    (isSmallError_characteristic_pow_div_sub hf hne ha n).isLogSmallError ?_ hS
  exact Eventually.of_forall fun r _ ↦ le_of_eq (by ring)

end BasicLemmas

/-! ### Lemma 2.6: Characteristic Bounds for `L_k` and Small-Error Transfer -/

section LinearShiftTransfer

/-- Upper bound `T(r, L_k(f, E_q)) ≤ (k + 1) T(r, f) + S_log(r, f)` for zero-order non-constant
meromorphic `f`. -/
theorem characteristic_linearQShift_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      characteristic (linearQShift k a q c f) ⊤ r ≤
        ((k + 1 : ℕ) : ℝ) * characteristic f ⊤ r + S r := by
  let S : ℝ → ℝ := fun r ↦
    (∑ j ∈ Finset.range (k + 1),
      (Real.posLog ‖a j‖ + (characteristic (qShift (q j) (c j) f) ⊤ r - characteristic f ⊤ r))) +
      Real.log ((k + 1 : ℕ) : ℝ)
  have hS : IsLogSmallError f S := by
    have hsum : IsLogSmallError f (fun r ↦ ∑ j ∈ Finset.range (k + 1),
        (Real.posLog ‖a j‖ +
          (characteristic (qShift (q j) (c j) f) ⊤ r - characteristic f ⊤ r))) :=
      IsLogSmallError.sum (Finset.range (k + 1)) fun j hj ↦
        (IsLogSmallError.of_const_of_not_const hf hne (Real.posLog ‖a j‖)).add
          (lemma2_2_characteristic hf hord (hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (c j))
    exact hsum.add (IsLogSmallError.of_const_of_not_const hf hne (Real.log ((k + 1 : ℕ) : ℝ)))
  refine ⟨S, hS, (eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_⟩
  have hfun : linearQShift k a q c f =
      ∑ j ∈ Finset.range (k + 1), fun z ↦ a j * qShift (q j) (c j) f z := by
    ext z
    rw [Finset.sum_apply, linearQShift_apply]
  have hmero_term : ∀ j ∈ Finset.range (k + 1),
      Meromorphic (fun z ↦ a j * qShift (q j) (c j) f z) := fun j hj ↦
    (Meromorphic.const (a j)).mul
      (meromorphic_qShift hf (hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (c j))
  have hsum_le : characteristic (linearQShift k a q c f) ⊤ r ≤
      ∑ j ∈ Finset.range (k + 1), characteristic (fun z ↦ a j * qShift (q j) (c j) f z) ⊤ r +
        Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [hfun]
    have hle := characteristic_sum_top_le (Finset.range (k + 1))
      (fun j z ↦ a j * qShift (q j) (c j) f z) hmero_term hr1
    simpa only [Finset.sum_apply, Finset.card_range] using hle
  have hterm_le : ∀ j ∈ Finset.range (k + 1),
      characteristic (fun z ↦ a j * qShift (q j) (c j) f z) ⊤ r ≤
        characteristic f ⊤ r + Real.posLog ‖a j‖ +
          (characteristic (qShift (q j) (c j) f) ⊤ r - characteristic f ⊤ r) := by
    intro j hj
    have hq_mero : Meromorphic (qShift (q j) (c j) f) :=
      meromorphic_qShift hf (hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (c j)
    have hmul := characteristic_mul_top_le_add (Meromorphic.const (a j)) hq_mero hr1
    have hc : characteristic (fun _ ↦ a j) ⊤ r = Real.posLog ‖a j‖ :=
      congrFun characteristic_const r
    change characteristic (fun z ↦ a j * qShift (q j) (c j) f z) ⊤ r ≤
      characteristic (fun _ ↦ a j) ⊤ r + characteristic (qShift (q j) (c j) f) ⊤ r at hmul
    rw [hc] at hmul
    linarith
  have hsum_terms :
      ∑ j ∈ Finset.range (k + 1), characteristic (fun z ↦ a j * qShift (q j) (c j) f z) ⊤ r ≤
        ((k + 1 : ℕ) : ℝ) * characteristic f ⊤ r +
          ∑ j ∈ Finset.range (k + 1),
            (Real.posLog ‖a j‖ +
              (characteristic (qShift (q j) (c j) f) ⊤ r - characteristic f ⊤ r)) := by
    calc ∑ j ∈ Finset.range (k + 1), characteristic (fun z ↦ a j * qShift (q j) (c j) f z) ⊤ r
        ≤ ∑ j ∈ Finset.range (k + 1),
            (characteristic f ⊤ r + (Real.posLog ‖a j‖ +
              (characteristic (qShift (q j) (c j) f) ⊤ r - characteristic f ⊤ r))) :=
          Finset.sum_le_sum fun j hj ↦ by linarith [hterm_le j hj]
      _ = ((k + 1 : ℕ) : ℝ) * characteristic f ⊤ r +
            ∑ j ∈ Finset.range (k + 1),
              (Real.posLog ‖a j‖ +
                (characteristic (qShift (q j) (c j) f) ⊤ r - characteristic f ⊤ r)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp only [S]
  linarith

/-- Upper bound `T(r, L_k(f, Δ)) ≤ (k + 2) T(r, f) + S_log(r, f)` for zero-order non-constant
meromorphic `f`. -/
theorem characteristic_linearQDiff_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      characteristic (linearQDiff k a q c f) ⊤ r ≤
        ((k + 2 : ℕ) : ℝ) * characteristic f ⊤ r + S r := by
  obtain ⟨S₀, hS₀, hle⟩ := characteristic_linearQShift_le hf hne hord k a q c hq
  let csum : ℂ := ∑ j ∈ Finset.range (k + 1), a j
  let S : ℝ → ℝ := fun r ↦ S₀ r + Real.posLog ‖csum‖ + Real.log 2
  have hS : IsLogSmallError f S :=
    (hS₀.add (IsLogSmallError.of_const_of_not_const hf hne (Real.posLog ‖csum‖))).add
      (IsLogSmallError.of_const_of_not_const hf hne (Real.log 2))
  refine ⟨S, hS, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hle] with r hr1 hshift
  have hfun : linearQDiff k a q c f =
      linearQShift k a q c f + fun z ↦ (-csum) * f z := by
    ext z
    rw [Pi.add_apply, linearQDiff_eq_linearQShift_sub]
    ring
  have hadd := characteristic_add_top_le (meromorphic_linearQShift hf k a q c hq)
    ((Meromorphic.const (-csum)).mul hf) hr1
  have hmul := characteristic_mul_top_le_add (Meromorphic.const (-csum)) hf hr1
  have hc : characteristic (fun _ ↦ -csum) ⊤ r = Real.posLog ‖csum‖ := by
    rw [congrFun characteristic_const r, norm_neg]
  change characteristic (linearQShift k a q c f + fun z ↦ (-csum) * f z) ⊤ r ≤
    characteristic (linearQShift k a q c f) ⊤ r +
      characteristic (fun z ↦ (-csum) * f z) ⊤ r + Real.log 2 at hadd
  change characteristic (fun z ↦ (-csum) * f z) ⊤ r ≤
    characteristic (fun _ ↦ -csum) ⊤ r + characteristic f ⊤ r at hmul
  rw [hfun]
  rw [hc] at hmul
  have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  dsimp only [S]
  rw [hcast]
  linarith

/-- **Lemma 2.6** (`main.tex:171-173`): any `IsLogSmallError (L_k(f, Δ))` term is
`IsLogSmallError f` when `f` is non-constant meromorphic of zero order. -/
theorem lemma2_6 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) {S : ℝ → ℝ}
    (hS : IsLogSmallError (linearQDiff k a q c f) S) : IsLogSmallError f S := by
  obtain ⟨S₀, hS₀, hle⟩ := characteristic_linearQDiff_le hf hne hord k a q c hq
  exact isLogSmallError_of_characteristic_le hasZeroLogarithmicDensity_empty hS₀
    (hle.mono fun _ h _ ↦ h) hS

/-- Linear `q`-shift variant of Lemma 2.6: any `IsLogSmallError (L_k(f, E_q))` term is
`IsLogSmallError f`. -/
theorem lemma2_6_linearQShift {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) {S : ℝ → ℝ}
    (hS : IsLogSmallError (linearQShift k a q c f) S) : IsLogSmallError f S := by
  obtain ⟨S₀, hS₀, hle⟩ := characteristic_linearQShift_le hf hne hord k a q c hq
  exact isLogSmallError_of_characteristic_le hasZeroLogarithmicDensity_empty hS₀
    (hle.mono fun _ h _ ↦ h) hS

/-- Linear-density `IsSmallError (L_k(f, Δ))` terms transfer to `IsLogSmallError f`. -/
theorem isLogSmallError_of_isSmallError_linearQDiff {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) {S : ℝ → ℝ}
    (hS : IsSmallError (linearQDiff k a q c f) S) : IsLogSmallError f S :=
  lemma2_6 hf hne hord k a q c hq hS.isLogSmallError

/-- Linear-density `IsSmallError (L_k(f, E_q))` terms transfer to `IsLogSmallError f`. -/
theorem isLogSmallError_of_isSmallError_linearQShift {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) {S : ℝ → ℝ}
    (hS : IsSmallError (linearQShift k a q c f) S) : IsLogSmallError f S :=
  lemma2_6_linearQShift hf hne hord k a q c hq hS.isLogSmallError

end LinearShiftTransfer

/-! ### Lemmas 2.15 and 2.16: Characteristic Bounds for `P(f) L_k` -/

section ProductCharacteristics

/-- Proximity bound `m(r, L_k(f, E_q) / f) = S_log(r, f)` for zero-order non-constant
meromorphic `f`. -/
theorem proximity_linearQShift_div_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    IsLogSmallError f (fun r ↦ proximity (fun z ↦ linearQShift k a q c f z / f z) ⊤ r) := by
  let S : ℝ → ℝ := fun r ↦
    (∑ j ∈ Finset.range (k + 1),
      (Real.posLog ‖a j‖ + proximity (fun z ↦ qShift (q j) (c j) f z / f z) ⊤ r)) +
      Real.log ((k + 1 : ℕ) : ℝ)
  have hS : IsLogSmallError f S :=
    (IsLogSmallError.sum (Finset.range (k + 1)) fun j hj ↦
      (IsLogSmallError.of_const_of_not_const hf hne (Real.posLog ‖a j‖)).add
        (lemma2_1 hf hord (hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (c j))).add
      (IsLogSmallError.of_const_of_not_const hf hne (Real.log ((k + 1 : ℕ) : ℝ)))
  refine IsLogSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).mono fun r _ ↦ ?_) hS
  have hfun : (fun z ↦ linearQShift k a q c f z / f z) =
      ∑ j ∈ Finset.range (k + 1), fun z ↦ a j * (qShift (q j) (c j) f z / f z) := by
    ext z
    simp only [linearQShift_apply, Finset.sum_apply, Finset.sum_div, mul_div_assoc]
  have hmero_term : ∀ j ∈ Finset.range (k + 1),
      Meromorphic (fun z ↦ a j * (qShift (q j) (c j) f z / f z)) := fun j hj ↦
    (Meromorphic.const (a j)).mul
      ((meromorphic_qShift hf (hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (c j)).div hf)
  have hsum_le : proximity (fun z ↦ linearQShift k a q c f z / f z) ⊤ r ≤ S r := by
    rw [hfun]
    have h1 := proximity_sum_top_le (Finset.range (k + 1))
      (fun j z ↦ a j * (qShift (q j) (c j) f z / f z)) hmero_term r
    simp only [Pi.add_apply, Finset.sum_apply, Finset.card_range] at h1
    have h2 : ∑ j ∈ Finset.range (k + 1),
          proximity (fun z ↦ a j * (qShift (q j) (c j) f z / f z)) ⊤ r ≤
        ∑ j ∈ Finset.range (k + 1),
          (Real.posLog ‖a j‖ + proximity (fun z ↦ qShift (q j) (c j) f z / f z) ⊤ r) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hq_mero := meromorphic_qShift hf
        (hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (c j)
      have hm := proximity_mul_top_le (Meromorphic.const (a j)) (hq_mero.div hf) r
      have hc : proximity (fun _ ↦ a j) ⊤ r = Real.posLog ‖a j‖ :=
        congrFun proximity_const r
      change proximity (fun z ↦ a j * (qShift (q j) (c j) f z / f z)) ⊤ r ≤
        proximity (fun _ ↦ a j) ⊤ r + proximity (fun z ↦ qShift (q j) (c j) f z / f z) ⊤ r at hm
      rw [hc] at hm
      exact hm
    dsimp only [S]
    linarith
  have hp_nn : 0 ≤ proximity (fun z ↦ linearQShift k a q c f z / f z) ⊤ r :=
    proximity_nonneg (f := fun z ↦ linearQShift k a q c f z / f z) (a := ⊤) r
  rw [abs_of_nonneg hp_nn]
  exact hsum_le.trans (le_abs_self _)

/-- Pole counting bound `N(r, ∞; L_k(f, E_q)) ≤ (k + 1) T(r, f) + S_log(r, f)`. -/
theorem logCounting_linearQShift_top_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      logCounting (linearQShift k a q c f) ⊤ r ≤
        ((k + 1 : ℕ) : ℝ) * characteristic f ⊤ r + S r := by
  obtain ⟨S, hS, hle⟩ := characteristic_linearQShift_le hf hne hord k a q c hq
  refine ⟨S, hS, hle.mono fun r hr ↦ ?_⟩
  have hp_nn : 0 ≤ proximity (linearQShift k a q c f) ⊤ r :=
    proximity_nonneg (f := linearQShift k a q c f) (a := ⊤) r
  change proximity (linearQShift k a q c f) ⊤ r +
    logCounting (linearQShift k a q c f) ⊤ r ≤ _ at hr
  linarith

/-- Proximity bound `m(r, L_k(f, Δ) / f) = S_log(r, f)` for zero-order meromorphic `f`. -/
theorem proximity_linearQDiff_div_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    IsLogSmallError f (fun r ↦ proximity (fun z ↦ linearQDiff k a q c f z / f z) ⊤ r) := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hdiff0 : linearQDiff k a q c f =ᶠ[codiscrete ℂ] 0 := by
      have hterm : ∀ j ∈ Finset.range (k + 1),
          (fun z ↦ a j * qDiff (q j) (c j) f z) =ᶠ[codiscrete ℂ] 0 := fun j hj ↦ by
        have hqj := hq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        have hqs : qShift (q j) (c j) f =ᶠ[codiscrete ℂ] fun _ ↦ w :=
          (eventually_codiscrete_qShift hqj (c j) hw).mono fun z hz ↦ by
            rw [qShift_apply]; exact hz
        exact (hw.and hqs).mono fun z ⟨h1, h2⟩ ↦ by
          simp only [Pi.zero_apply, qDiff_eq_qShift_sub]
          rw [h1, h2, sub_self, mul_zero]
      have hfin : ∀ᶠ z in codiscrete ℂ, ∀ j ∈ Finset.range (k + 1),
          a j * qDiff (q j) (c j) f z = 0 :=
        (Filter.eventually_all_finset (Finset.range (k + 1))).mpr hterm
      exact hfin.mono fun z hz ↦ by
        simp only [linearQDiff_apply, Pi.zero_apply]
        exact Finset.sum_eq_zero hz
    have hdiv0 : (fun z ↦ linearQDiff k a q c f z / f z) =ᶠ[codiscrete ℂ] 0 :=
      hdiff0.mono fun z hz ↦ by
        dsimp only [Pi.zero_apply] at hz ⊢
        rw [hz, zero_div]
    refine (IsLogSmallError.zero f).congr_eventually ((eventually_gt_atTop (0 : ℝ)).mono ?_)
    intro r hr
    dsimp only
    rw [proximity_congr_codiscrete hdiv0 hr.ne']
    exact ((congrFun (proximity_const (c := (0 : ℂ))) r).trans (by simp)).symm
  · let csum : ℂ := ∑ j ∈ Finset.range (k + 1), a j
    have hS : IsLogSmallError f (fun r ↦
        proximity (fun z ↦ linearQShift k a q c f z / f z) ⊤ r +
          (Real.posLog ‖-csum‖ + Real.log 2)) :=
      (proximity_linearQShift_div_isLogSmallError hf hconst hord k a q c hq).add
        (IsLogSmallError.of_const_of_not_const hf hconst (Real.posLog ‖-csum‖ + Real.log 2))
    refine IsLogSmallError.of_abs_le ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_) hS
    have hf_ne :=
      codiscrete_ne_zero_of_not_eventually_zero hf (not_eventually_zero_of_not_const hconst)
    have heq : (fun z ↦ linearQDiff k a q c f z / f z) =ᶠ[codiscrete ℂ]
        (fun z ↦ linearQShift k a q c f z / f z) + (fun _ ↦ -csum) :=
      hf_ne.mono fun z hz ↦ by
        simp only [Pi.add_apply, linearQDiff_eq_linearQShift_sub]
        field_simp [hz]
        dsimp only [csum]
        ring
    have hadd := proximity_add_top_le
      ((meromorphic_linearQShift hf k a q c hq).div hf) (Meromorphic.const (-csum)) r
    have hc : proximity (fun _ ↦ -csum) ⊤ r = Real.posLog ‖-csum‖ :=
      congrFun proximity_const r
    rw [proximity_congr_codiscrete heq hr.ne']
    change proximity ((fun z ↦ linearQShift k a q c f z / f z) + fun _ ↦ -csum) ⊤ r ≤
      proximity (fun z ↦ linearQShift k a q c f z / f z) ⊤ r +
        proximity (fun _ ↦ -csum) ⊤ r + Real.log 2 at hadd
    rw [hc, add_assoc] at hadd
    have hp1 : 0 ≤ proximity ((fun z ↦ linearQShift k a q c f z / f z) + fun _ ↦ -csum) ⊤ r :=
      proximity_nonneg (a := ⊤) r
    have hp2 : 0 ≤ proximity (fun z ↦ linearQShift k a q c f z / f z) ⊤ r :=
      proximity_nonneg (f := fun z ↦ linearQShift k a q c f z / f z) (a := ⊤) r
    have hnn : 0 ≤ Real.posLog ‖-csum‖ + Real.log 2 :=
      add_nonneg Real.posLog_nonneg (Real.log_nonneg (by norm_num))
    rw [abs_of_nonneg hp1, abs_of_nonneg (add_nonneg hp2 hnn)]
    exact hadd

/-- Pole counting bound `N(r, ∞; L_k(f, Δ) / f) ≤ (k + 2) T(r, f) + S_log(r, f)` via
`logCounting_sub_const`. -/
theorem logCounting_linearQDiff_div_top_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    (k : ℕ) (a q c : ℕ → ℂ) (hq : ∀ j ≤ k, q j ≠ 0) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      logCounting (fun z ↦ linearQDiff k a q c f z / f z) ⊤ r ≤
        ((k + 2 : ℕ) : ℝ) * characteristic f ⊤ r + S r := by
  let csum : ℂ := ∑ j ∈ Finset.range (k + 1), a j
  have hf_ne :=
    codiscrete_ne_zero_of_not_eventually_zero hf (not_eventually_zero_of_not_const hne)
  have hLs_m : Meromorphic (linearQShift k a q c f) := meromorphic_linearQShift hf k a q c hq
  have hcongr : (fun z ↦ linearQDiff k a q c f z / f z) =ᶠ[codiscrete ℂ]
      ((fun z ↦ linearQShift k a q c f z / f z) - fun _ ↦ csum) :=
    hf_ne.mono fun z hz ↦ by
      simp only [Pi.sub_apply, linearQDiff_eq_linearQShift_sub]
      field_simp [hz]
      dsimp only [csum]
      ring
  have hlog_eq : logCounting (fun z ↦ linearQDiff k a q c f z / f z) ⊤ =
      logCounting (fun z ↦ linearQShift k a q c f z / f z) ⊤ := by
    rw [logCounting_congr_codiscrete hcongr,
      logCounting_sub_const (f := fun z ↦ linearQShift k a q c f z / f z) (a₀ := csum)
        (hLs_m.div hf)]
  by_cases hLs0 : linearQShift k a q c f =ᶠ[codiscrete ℂ] 0
  · refine ⟨fun _ ↦ 0, IsLogSmallError.zero f, (eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_⟩
    have hdiv0 : (fun z ↦ linearQShift k a q c f z / f z) =ᶠ[codiscrete ℂ] 0 :=
      hLs0.mono fun z hz ↦ by
        dsimp only [Pi.zero_apply] at hz ⊢
        rw [hz, zero_div]
    rw [hlog_eq, logCounting_congr_codiscrete hdiv0]
    have hcz : logCounting (0 : ℂ → ℂ) ⊤ r = 0 := congrFun logCounting_const_zero r
    rw [hcz, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (characteristic_nonneg hr1)
  · obtain ⟨S₀, hS₀, hle⟩ := logCounting_linearQShift_top_le hf hne hord k a q c hq
    set Cf : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    refine ⟨fun r ↦ S₀ r + Cf, hS₀.add (IsLogSmallError.of_const_of_not_const hf hne Cf), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hle] with r hr1 hNLs
    have hntop_Ls := meromorphicOrderAt_ne_top_of_not_eventually_zero hLs_m hLs0
    have hfinv_ne0 : ¬ (f⁻¹ =ᶠ[codiscrete ℂ] 0) :=
      not_eventually_zero_inv_of_not_const hne
    have hntop_finv := meromorphicOrderAt_ne_top_of_not_eventually_zero hf.inv hfinv_ne0
    have hmul_eq : (fun z ↦ linearQShift k a q c f z / f z) = linearQShift k a q c f * f⁻¹ := by
      ext z
      exact div_eq_mul_inv _ _
    have hmul := logCounting_mul_top_le hr1 hLs_m hntop_Ls hf.inv hntop_finv
    have h0 := logCounting_zero_le_characteristic_add hf r
    rw [hlog_eq, hmul_eq]
    simp only [Pi.add_apply, logCounting_inv] at hmul
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith

private lemma characteristic_poly_mul_ge_of_div_bound {P : ℂ[X]} (hP : P ≠ 0) {f L : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hLm : Meromorphic L) (hL : ¬ (L =ᶠ[codiscrete ℂ] 0)) {k : ℕ}
    (hprox : IsLogSmallError f (fun r ↦ proximity (fun z ↦ L z / f z) ⊤ r))
    {S₀ : ℝ → ℝ} (hS₀ : IsLogSmallError f S₀)
    (hlog : ∀ᶠ r in atTop,
      logCounting (fun z ↦ L z / f z) ⊤ r ≤ ((k + 2 : ℕ) : ℝ) * characteristic f ⊤ r + S₀ r) :
    ∃ S₁ : ℝ → ℝ, IsLogSmallError f S₁ ∧ ∀ᶠ r in atTop,
      ((P.natDegree : ℝ) - (k : ℝ) - 1) * characteristic f ⊤ r + S₁ r ≤
        characteristic (fun z ↦ P.eval (f z) * L z) ⊤ r := by
  have hPX_ne : P * Polynomial.X ≠ 0 := mul_ne_zero hP Polynomial.X_ne_zero
  obtain ⟨CPX, _, hCPX⟩ := exists_abs_characteristic_polynomial_comp_sub_le hPX_ne hf
  have hdeg : (P * Polynomial.X).natDegree = P.natDegree + 1 := by
    rw [Polynomial.natDegree_mul hP Polynomial.X_ne_zero, Polynomial.natDegree_X]
  set qdiv : ℂ → ℂ := fun z ↦ L z / f z
  have hqm : Meromorphic qdiv := hLm.div hf
  set Cq : ℝ := max |Real.log ‖qdiv 0‖| |Real.log ‖meromorphicTrailingCoeffAt qdiv 0‖|
  let S₁ : ℝ → ℝ := fun r ↦ -CPX - Cq - proximity qdiv ⊤ r - S₀ r
  have hS₁ : IsLogSmallError f S₁ :=
    (((IsLogSmallError.of_const_of_not_const hf hne (-CPX - Cq)).sub hprox).sub hS₀)
  refine ⟨S₁, hS₁, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog] with r hr1 hN
  have hL_ne := codiscrete_ne_zero_of_not_eventually_zero hLm hL
  have hfac : (fun z ↦ (P * Polynomial.X).eval (f z)) =ᶠ[codiscrete ℂ]
      (fun z ↦ P.eval (f z) * L z) * (fun z ↦ f z / L z) :=
    hL_ne.mono fun z hz ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Pi.mul_apply]
      field_simp [hz]
  have hchar_fac : characteristic (fun z ↦ (P * Polynomial.X).eval (f z)) ⊤ r ≤
      characteristic (fun z ↦ P.eval (f z) * L z) ⊤ r +
        characteristic (fun z ↦ f z / L z) ⊤ r := by
    rw [characteristic_congr_codiscrete hfac (by linarith)]
    exact characteristic_mul_top_le_add ((meromorphic_polynomial_comp P hf).mul hLm)
      (hf.div hLm) hr1
  have hinv_le : characteristic (fun z ↦ f z / L z) ⊤ r ≤
      characteristic qdiv ⊤ r + Cq := by
    have h_inv_eq : (fun z ↦ f z / L z) = qdiv⁻¹ := by
      ext z
      simp [qdiv, inv_div]
    rw [h_inv_eq]
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hqm (R := r))).1]
  have hPX_lo : ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r - CPX ≤
      characteristic (fun z ↦ (P * Polynomial.X).eval (f z)) ⊤ r := by
    have h1 := (abs_le.mp (hCPX r)).1
    rw [hdeg] at h1
    linarith
  have hchar_q : characteristic qdiv ⊤ r = proximity qdiv ⊤ r + logCounting qdiv ⊤ r := rfl
  have hcast1 : ((P.natDegree + 1 : ℕ) : ℝ) = (P.natDegree : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  rw [hcast1] at hPX_lo
  rw [hcast2] at hN
  dsimp only [S₁]
  linarith

private lemma characteristic_entire_mul_ge {P : ℂ[X]} (hP : P ≠ 0) {f L : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hLd : Differentiable ℂ L) (hL_ord : nevanlinnaOrder L = 0)
    (hL : ¬ (L =ᶠ[codiscrete ℂ] 0))
    (hL_small : ∀ {S : ℝ → ℝ}, IsLogSmallError L S → IsLogSmallError f S) :
    ∃ S₁ : ℝ → ℝ, IsLogSmallError f S₁ ∧ ∀ᶠ r in atTop,
      (P.natDegree : ℝ) * characteristic f ⊤ r + S₁ r ≤
        characteristic (fun z ↦ P.eval (f z) * L z) ⊤ r := by
  have hf_mero : Meromorphic f := differentiable_meromorphic hf
  have hLm : Meromorphic L := differentiable_meromorphic hLd
  obtain ⟨CP, _, hCP⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP hf_mero
  obtain ⟨CL, _, hL_inv⟩ :=
    exists_const_proximity_inv_sub_isLogSmallError_of_differentiable_order_zero hLd hL_ord
  have hL_inv_f : IsLogSmallError f (fun r ↦ proximity L⁻¹ ⊤ r - CL) := hL_small hL_inv
  have hprox_inv_f : IsLogSmallError f (fun r ↦ proximity L⁻¹ ⊤ r) :=
    (hL_inv_f.add (IsLogSmallError.of_const_of_not_const hf_mero hne CL)).congr_eventually
      (Eventually.of_forall fun r ↦ by ring)
  let S₁ : ℝ → ℝ := fun r ↦ -CP - proximity L⁻¹ ⊤ r
  refine ⟨S₁, (IsLogSmallError.of_const_of_not_const hf_mero hne (-CP)).sub hprox_inv_f, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hL_ne := codiscrete_ne_zero_of_not_eventually_zero hLm hL
  have hPf_diff : Differentiable ℂ (fun z ↦ P.eval (f z)) := differentiable_polynomial_comp P hf
  have hFL_diff : Differentiable ℂ (fun z ↦ P.eval (f z) * L z) := hPf_diff.mul hLd
  have hfac : (fun z ↦ P.eval (f z)) =ᶠ[codiscrete ℂ]
      (fun z ↦ P.eval (f z) * L z) * L⁻¹ :=
    hL_ne.mono fun z hz ↦ by simp only [Pi.mul_apply, Pi.inv_apply]; field_simp [hz]
  have hprox_le : proximity (fun z ↦ P.eval (f z)) ⊤ r ≤
      proximity (fun z ↦ P.eval (f z) * L z) ⊤ r + proximity L⁻¹ ⊤ r := by
    rw [proximity_congr_codiscrete hfac (by linarith)]
    exact proximity_mul_top_le (differentiable_meromorphic hFL_diff) hLm.inv r
  rw [← characteristic_top_eq_proximity_of_differentiable hPf_diff r,
    ← characteristic_top_eq_proximity_of_differentiable hFL_diff r] at hprox_le
  have hP_lo : (P.natDegree : ℝ) * characteristic f ⊤ r - CP ≤
      characteristic (fun z ↦ P.eval (f z)) ⊤ r := by
    linarith [(abs_le.mp (hCP r)).1]
  dsimp only [S₁]
  linarith

private lemma characteristic_entire_mul_le {P : ℂ[X]} (hP : P ≠ 0) {f L : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hLd : Differentiable ℂ L)
    (hprox : IsLogSmallError f (fun r ↦ proximity (fun z ↦ L z / f z) ⊤ r)) :
    ∃ S₂ : ℝ → ℝ, IsLogSmallError f S₂ ∧ ∀ᶠ r in atTop,
      characteristic (fun z ↦ P.eval (f z) * L z) ⊤ r ≤
        ((P.natDegree : ℝ) + 1) * characteristic f ⊤ r + S₂ r := by
  have hf_mero : Meromorphic f := differentiable_meromorphic hf
  have hLm : Meromorphic L := differentiable_meromorphic hLd
  have hPX_ne : P * Polynomial.X ≠ 0 := mul_ne_zero hP Polynomial.X_ne_zero
  obtain ⟨CPX, _, hCPX⟩ := exists_abs_characteristic_polynomial_comp_sub_le hPX_ne hf_mero
  have hdeg : (P * Polynomial.X).natDegree = P.natDegree + 1 := by
    rw [Polynomial.natDegree_mul hP Polynomial.X_ne_zero, Polynomial.natDegree_X]
  let S₂ : ℝ → ℝ := fun r ↦ CPX + proximity (fun z ↦ L z / f z) ⊤ r
  refine ⟨S₂, (IsLogSmallError.of_const_of_not_const hf_mero hne CPX).add hprox, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hPf_diff : Differentiable ℂ (fun z ↦ P.eval (f z)) := differentiable_polynomial_comp P hf
  have hPX_diff : Differentiable ℂ (fun z ↦ (P * Polynomial.X).eval (f z)) :=
    differentiable_polynomial_comp (P * Polynomial.X) hf
  have hFL_diff : Differentiable ℂ (fun z ↦ P.eval (f z) * L z) := hPf_diff.mul hLd
  have hf_ne :=
    codiscrete_ne_zero_of_not_eventually_zero hf_mero (not_eventually_zero_of_not_const hne)
  have hfac : (fun z ↦ P.eval (f z) * L z) =ᶠ[codiscrete ℂ]
      (fun z ↦ (P * Polynomial.X).eval (f z)) * (fun z ↦ L z / f z) :=
    hf_ne.mono fun z hz ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Pi.mul_apply]
      field_simp [hz]
  have hprox_le : proximity (fun z ↦ P.eval (f z) * L z) ⊤ r ≤
      proximity (fun z ↦ (P * Polynomial.X).eval (f z)) ⊤ r +
        proximity (fun z ↦ L z / f z) ⊤ r := by
    rw [proximity_congr_codiscrete hfac (by linarith)]
    exact proximity_mul_top_le (differentiable_meromorphic hPX_diff) (hLm.div hf_mero) r
  rw [← characteristic_top_eq_proximity_of_differentiable hFL_diff r,
    ← characteristic_top_eq_proximity_of_differentiable hPX_diff r] at hprox_le
  have hPX_hi : characteristic (fun z ↦ (P * Polynomial.X).eval (f z)) ⊤ r ≤
      ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r + CPX := by
    have h1 := (abs_le.mp (hCPX r)).2
    rw [hdeg] at h1
    linarith
  have hcast : ((P.natDegree + 1 : ℕ) : ℝ) = (P.natDegree : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hPX_hi
  dsimp only [S₂]
  linarith

/-- **Lemma 2.15 (meromorphic case)** (`main.tex:205`): for zero-order non-constant meromorphic
`f`, nonzero `P : ℂ[X]`, and `L_k(f, E_q) ≢ 0`,
`(deg P - k - 1) T(r, f) + S₁ ≤ T(r, P(f) L_k(f, E_q)) ≤ (deg P + k + 1) T(r, f) + S₂`. -/
theorem lemma2_15_meromorphic {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    {k : ℕ} {a q c : ℕ → ℂ} (hq : ∀ j ≤ k, q j ≠ 0)
    (hL : ¬ (linearQShift k a q c f =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ, IsLogSmallError f S₁ ∧ IsLogSmallError f S₂ ∧ ∀ᶠ r in atTop,
      ((P.natDegree : ℝ) - (k : ℝ) - 1) * characteristic f ⊤ r + S₁ r ≤
        characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r ∧
      characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r ≤
        ((P.natDegree : ℝ) + (k : ℝ) + 1) * characteristic f ⊤ r + S₂ r := by
  have hLs_m := meromorphic_linearQShift hf k a q c hq
  have hprox := proximity_linearQShift_div_isLogSmallError hf hne hord k a q c hq
  obtain ⟨S_N, hS_N, hN_le⟩ := logCounting_linearQShift_top_le hf hne hord k a q c hq
  set Cf : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hlog_div : ∀ᶠ r in atTop,
      logCounting (fun z ↦ linearQShift k a q c f z / f z) ⊤ r ≤
        ((k + 2 : ℕ) : ℝ) * characteristic f ⊤ r + (S_N r + Cf) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hN_le] with r hr1 hN
    have hntop_Ls := meromorphicOrderAt_ne_top_of_not_eventually_zero hLs_m hL
    have hfinv_ne0 : ¬ (f⁻¹ =ᶠ[codiscrete ℂ] 0) :=
      not_eventually_zero_inv_of_not_const hne
    have hntop_finv := meromorphicOrderAt_ne_top_of_not_eventually_zero hf.inv hfinv_ne0
    have hmul_eq : (fun z ↦ linearQShift k a q c f z / f z) = linearQShift k a q c f * f⁻¹ := by
      ext z
      exact div_eq_mul_inv _ _
    have hmul := logCounting_mul_top_le hr1 hLs_m hntop_Ls hf.inv hntop_finv
    have h0 := logCounting_zero_le_characteristic_add hf r
    rw [hmul_eq]
    simp only [Pi.add_apply, logCounting_inv] at hmul
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith
  obtain ⟨S₁, hS₁, hlo⟩ := characteristic_poly_mul_ge_of_div_bound hP hf hne hLs_m hL hprox
    (hS_N.add (IsLogSmallError.of_const_of_not_const hf hne Cf)) hlog_div
  obtain ⟨CP, _, hCP⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP hf
  obtain ⟨S_Ls, hS_Ls, hT_Ls⟩ := characteristic_linearQShift_le hf hne hord k a q c hq
  let S₂ : ℝ → ℝ := fun r ↦ CP + S_Ls r
  have hS₂ : IsLogSmallError f S₂ := (IsLogSmallError.of_const_of_not_const hf hne CP).add hS_Ls
  refine ⟨S₁, S₂, hS₁, hS₂, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlo, hT_Ls] with r hr1 hlow hup
  have hprod := characteristic_mul_top_le_add (meromorphic_polynomial_comp P hf) hLs_m hr1
  have hP_hi : characteristic (fun z ↦ P.eval (f z)) ⊤ r ≤
      (P.natDegree : ℝ) * characteristic f ⊤ r + CP := by
    linarith [(abs_le.mp (hCP r)).2]
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  change characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r ≤ _ at hprod
  rw [hcast] at hup
  refine ⟨hlow, ?_⟩
  dsimp only [S₂]
  linarith

/-- **Lemma 2.15 (entire `k = 0` case)** (`main.tex:206`): for zero-order non-constant entire `f`
and `a 0 ≠ 0`, `q 0 ≠ 0`, `T(r, P(f) L_0(f, E_q)) = (deg P + 1) T(r, f) + S_log(r, f)`. -/
theorem lemma2_15_entire_zero {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    {a q c : ℕ → ℂ} (ha0 : a 0 ≠ 0) (hq0 : q 0 ≠ 0) :
    IsLogSmallError f (fun r ↦
      characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r -
        ((P.natDegree + 1 : ℕ) : ℝ) * characteristic f ⊤ r) := by
  have hf_mero : Meromorphic f := differentiable_meromorphic hf
  have hPX_ne : P * Polynomial.X ≠ 0 := mul_ne_zero hP Polynomial.X_ne_zero
  obtain ⟨CPX, _, hCPX⟩ := exists_abs_characteristic_polynomial_comp_sub_le hPX_ne hf_mero
  have hdeg : (P * Polynomial.X).natDegree = P.natDegree + 1 := by
    rw [Polynomial.natDegree_mul hP Polynomial.X_ne_zero, Polynomial.natDegree_X]
  let S_bd : ℝ → ℝ := fun r ↦
    CPX + Real.posLog ‖a 0‖ + Real.posLog ‖(a 0)⁻¹‖ +
      proximity (fun z ↦ qShift (q 0) (c 0) f z / f z) ⊤ r +
      proximity (fun z ↦ f z / qShift (q 0) (c 0) f z) ⊤ r
  have hS_bd : IsLogSmallError f S_bd :=
    ((IsLogSmallError.of_const_of_not_const hf_mero hne
      (CPX + Real.posLog ‖a 0‖ + Real.posLog ‖(a 0)⁻¹‖)).add
      (lemma2_1 hf_mero hord hq0 (c 0))).add (lemma2_1_inv hf_mero hord hq0 (c 0))
  refine IsLogSmallError.of_abs_le ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_) hS_bd
  have hL0_diff : Differentiable ℂ (linearQShift 0 a q c f) :=
    differentiable_linearQShift hf 0 a q c
  have hPf_diff : Differentiable ℂ (fun z ↦ P.eval (f z)) := differentiable_polynomial_comp P hf
  have hPX_diff : Differentiable ℂ (fun z ↦ (P * Polynomial.X).eval (f z)) :=
    differentiable_polynomial_comp (P * Polynomial.X) hf
  have hFL_diff : Differentiable ℂ (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) :=
    hPf_diff.mul hL0_diff
  have hf_ne :=
    codiscrete_ne_zero_of_not_eventually_zero hf_mero (not_eventually_zero_of_not_const hne)
  have hq_ne : ∀ᶠ z in codiscrete ℂ, qShift (q 0) (c 0) f z ≠ 0 :=
    (eventually_codiscrete_qShift hq0 (c 0) hf_ne).mono fun z hz ↦ by
      rw [qShift_apply]; exact hz
  have hL0_eq : ∀ z, linearQShift 0 a q c f z = a 0 * qShift (q 0) (c 0) f z := fun z ↦ by
    simp [linearQShift_apply]
  have hfac_up : (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) =ᶠ[codiscrete ℂ]
      (fun z ↦ (P * Polynomial.X).eval (f z)) *
        (fun z ↦ a 0 * (qShift (q 0) (c 0) f z / f z)) :=
    hf_ne.mono fun z hz ↦ by
      simp only [hL0_eq, Polynomial.eval_mul, Polynomial.eval_X, Pi.mul_apply]
      field_simp [hz]
  have hfac_lo : (fun z ↦ (P * Polynomial.X).eval (f z)) =ᶠ[codiscrete ℂ]
      (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) *
        (fun z ↦ (a 0)⁻¹ * (f z / qShift (q 0) (c 0) f z)) :=
    hq_ne.mono fun z hz ↦ by
      simp only [hL0_eq, Polynomial.eval_mul, Polynomial.eval_X, Pi.mul_apply]
      field_simp [ha0, hz]
  have hq_mero : Meromorphic (qShift (q 0) (c 0) f) := meromorphic_qShift hf_mero hq0 (c 0)
  have hup : characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r ≤
      characteristic (fun z ↦ (P * Polynomial.X).eval (f z)) ⊤ r + Real.posLog ‖a 0‖ +
        proximity (fun z ↦ qShift (q 0) (c 0) f z / f z) ⊤ r := by
    rw [characteristic_top_eq_proximity_of_differentiable hFL_diff r,
      characteristic_top_eq_proximity_of_differentiable hPX_diff r,
      proximity_congr_codiscrete hfac_up (by linarith)]
    have h1 := proximity_mul_top_le (differentiable_meromorphic hPX_diff)
      ((Meromorphic.const (a 0)).mul (hq_mero.div hf_mero)) r
    have h2 := proximity_mul_top_le (Meromorphic.const (a 0)) (hq_mero.div hf_mero) r
    have hc : proximity (fun _ ↦ a 0) ⊤ r = Real.posLog ‖a 0‖ := congrFun proximity_const r
    change proximity ((fun z ↦ (P * Polynomial.X).eval (f z)) *
        fun z ↦ a 0 * (qShift (q 0) (c 0) f z / f z)) ⊤ r ≤
      proximity (fun z ↦ (P * Polynomial.X).eval (f z)) ⊤ r +
        proximity (fun z ↦ a 0 * (qShift (q 0) (c 0) f z / f z)) ⊤ r at h1
    change proximity (fun z ↦ a 0 * (qShift (q 0) (c 0) f z / f z)) ⊤ r ≤
      proximity (fun _ ↦ a 0) ⊤ r + proximity (fun z ↦ qShift (q 0) (c 0) f z / f z) ⊤ r at h2
    rw [hc] at h2
    linarith
  have hlo : characteristic (fun z ↦ (P * Polynomial.X).eval (f z)) ⊤ r ≤
      characteristic (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r +
        Real.posLog ‖(a 0)⁻¹‖ + proximity (fun z ↦ f z / qShift (q 0) (c 0) f z) ⊤ r := by
    rw [characteristic_top_eq_proximity_of_differentiable hFL_diff r,
      characteristic_top_eq_proximity_of_differentiable hPX_diff r,
      proximity_congr_codiscrete hfac_lo (by linarith)]
    have h1 := proximity_mul_top_le (differentiable_meromorphic hFL_diff)
      ((Meromorphic.const (a 0)⁻¹).mul (hf_mero.div hq_mero)) r
    have h2 := proximity_mul_top_le (Meromorphic.const (a 0)⁻¹) (hf_mero.div hq_mero) r
    have hc : proximity (fun _ ↦ (a 0)⁻¹) ⊤ r = Real.posLog ‖(a 0)⁻¹‖ :=
      congrFun proximity_const r
    change proximity ((fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) *
        fun z ↦ (a 0)⁻¹ * (f z / qShift (q 0) (c 0) f z)) ⊤ r ≤
      proximity (fun z ↦ P.eval (f z) * linearQShift 0 a q c f z) ⊤ r +
        proximity (fun z ↦ (a 0)⁻¹ * (f z / qShift (q 0) (c 0) f z)) ⊤ r at h1
    change proximity (fun z ↦ (a 0)⁻¹ * (f z / qShift (q 0) (c 0) f z)) ⊤ r ≤
      proximity (fun _ ↦ (a 0)⁻¹) ⊤ r +
        proximity (fun z ↦ f z / qShift (q 0) (c 0) f z) ⊤ r at h2
    rw [hc] at h2
    linarith
  have hPX_bd := abs_le.mp (hCPX r)
  rw [hdeg] at hPX_bd
  have hp1 : 0 ≤ proximity (fun z ↦ qShift (q 0) (c 0) f z / f z) ⊤ r :=
    proximity_nonneg (f := fun z ↦ qShift (q 0) (c 0) f z / f z) (a := ⊤) r
  have hp2 : 0 ≤ proximity (fun z ↦ f z / qShift (q 0) (c 0) f z) ⊤ r :=
    proximity_nonneg (f := fun z ↦ f z / qShift (q 0) (c 0) f z) (a := ⊤) r
  have ha0_nn : 0 ≤ Real.posLog ‖a 0‖ := Real.posLog_nonneg
  have ha0i_nn : 0 ≤ Real.posLog ‖(a 0)⁻¹‖ := Real.posLog_nonneg
  have hS_nn : 0 ≤ S_bd r := by
    dsimp only [S_bd]
    linarith
  rw [abs_of_nonneg hS_nn, abs_le]
  dsimp only [S_bd]
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 2.15 (sharp general-`k` entire case)**: for zero-order non-constant entire `f`,
nonzero `P : ℂ[X]`, and `L_k(f, E_q) ≢ 0`,
`(deg P) T(r, f) + S₁ ≤ T(r, P(f) L_k(f, E_q)) ≤ (deg P + 1) T(r, f) + S₂`. -/
theorem lemma2_15_entire_repaired {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    {k : ℕ} {a q c : ℕ → ℂ} (hq : ∀ j ≤ k, q j ≠ 0)
    (hL : ¬ (linearQShift k a q c f =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ, IsLogSmallError f S₁ ∧ IsLogSmallError f S₂ ∧ ∀ᶠ r in atTop,
      (P.natDegree : ℝ) * characteristic f ⊤ r + S₁ r ≤
        characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r ∧
      characteristic (fun z ↦ P.eval (f z) * linearQShift k a q c f z) ⊤ r ≤
        ((P.natDegree : ℝ) + 1) * characteristic f ⊤ r + S₂ r := by
  have hf_mero : Meromorphic f := differentiable_meromorphic hf
  have hLd := differentiable_linearQShift hf k a q c
  have hL_ord := nevanlinnaOrder_linearQShift_eq_zero hf_mero hord k a q c hq
  obtain ⟨S₁, hS₁, hlo⟩ := characteristic_entire_mul_ge hP hf hne hLd hL_ord hL
    fun hS ↦ lemma2_6_linearQShift hf_mero hne hord k a q c hq hS
  obtain ⟨S₂, hS₂, hhi⟩ := characteristic_entire_mul_le hP hf hne hLd
    (proximity_linearQShift_div_isLogSmallError hf_mero hne hord k a q c hq)
  exact ⟨S₁, S₂, hS₁, hS₂, hlo.and hhi⟩

/-- **Lemma 2.16 (meromorphic case)** (`main.tex:214`): for zero-order non-constant meromorphic
`f`, nonzero `P : ℂ[X]`, and `L_k(f, Δ) ≢ 0`,
`(deg P - k - 1) T(r, f) + S₁ ≤ T(r, P(f) L_k(f, Δ)) ≤ (deg P + k + 2) T(r, f) + S₂`. -/
theorem lemma2_16_meromorphic {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    {k : ℕ} {a q c : ℕ → ℂ} (hq : ∀ j ≤ k, q j ≠ 0)
    (hL : ¬ (linearQDiff k a q c f =ᶠ[codiscrete ℂ] 0)) :
    ∃ S₁ S₂ : ℝ → ℝ, IsLogSmallError f S₁ ∧ IsLogSmallError f S₂ ∧ ∀ᶠ r in atTop,
      ((P.natDegree : ℝ) - (k : ℝ) - 1) * characteristic f ⊤ r + S₁ r ≤
        characteristic (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) ⊤ r ∧
      characteristic (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) ⊤ r ≤
        ((P.natDegree : ℝ) + (k : ℝ) + 2) * characteristic f ⊤ r + S₂ r := by
  have hLd_m := meromorphic_linearQDiff hf k a q c hq
  have hprox := proximity_linearQDiff_div_isLogSmallError hf hord k a q c hq
  obtain ⟨S_N, hS_N, hN_le⟩ := logCounting_linearQDiff_div_top_le hf hne hord k a q c hq
  obtain ⟨S₁, hS₁, hlo⟩ := characteristic_poly_mul_ge_of_div_bound hP hf hne hLd_m hL hprox
    hS_N hN_le
  obtain ⟨CP, _, hCP⟩ := exists_abs_characteristic_polynomial_comp_sub_le hP hf
  obtain ⟨S_Ld, hS_Ld, hT_Ld⟩ := characteristic_linearQDiff_le hf hne hord k a q c hq
  let S₂ : ℝ → ℝ := fun r ↦ CP + S_Ld r
  have hS₂ : IsLogSmallError f S₂ := (IsLogSmallError.of_const_of_not_const hf hne CP).add hS_Ld
  refine ⟨S₁, S₂, hS₁, hS₂, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlo, hT_Ld] with r hr1 hlow hup
  have hprod := characteristic_mul_top_le_add (meromorphic_polynomial_comp P hf) hLd_m hr1
  have hP_hi : characteristic (fun z ↦ P.eval (f z)) ⊤ r ≤
      (P.natDegree : ℝ) * characteristic f ⊤ r + CP := by
    linarith [(abs_le.mp (hCP r)).2]
  have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  change characteristic (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) ⊤ r ≤ _ at hprod
  rw [hcast] at hup
  refine ⟨hlow, ?_⟩
  dsimp only [S₂]
  linarith

/-- **Lemma 2.16 (entire lower bound)** (`main.tex:214-215`): for zero-order non-constant entire
`f`, nonzero `P : ℂ[X]`, and `L_k(f, Δ) ≢ 0`,
`(deg P) T(r, f) + S ≤ T(r, P(f) L_k(f, Δ))`. -/
theorem lemma2_16_entire {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    {k : ℕ} {a q c : ℕ → ℂ} (hq : ∀ j ≤ k, q j ≠ 0)
    (hL : ¬ (linearQDiff k a q c f =ᶠ[codiscrete ℂ] 0)) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      (P.natDegree : ℝ) * characteristic f ⊤ r + S r ≤
        characteristic (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) ⊤ r :=
  characteristic_entire_mul_ge hP hf hne (differentiable_linearQDiff hf k a q c)
    (nevanlinnaOrder_linearQDiff_eq_zero (differentiable_meromorphic hf) hord k a q c hq) hL
    fun hS ↦ lemma2_6 (differentiable_meromorphic hf) hne hord k a q c hq hS

/-- **Lemma 2.16 (entire upper bound)**: for zero-order non-constant entire `f` and nonzero
`P : ℂ[X]`, `T(r, P(f) L_k(f, Δ)) ≤ (deg P + 1) T(r, f) + S`. -/
theorem lemma2_16_entire_le {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder f = 0)
    {k : ℕ} {a q c : ℕ → ℂ} (hq : ∀ j ≤ k, q j ≠ 0) :
    ∃ S : ℝ → ℝ, IsLogSmallError f S ∧ ∀ᶠ r in atTop,
      characteristic (fun z ↦ P.eval (f z) * linearQDiff k a q c f z) ⊤ r ≤
        ((P.natDegree : ℝ) + 1) * characteristic f ⊤ r + S r :=
  characteristic_entire_mul_le hP hf hne (differentiable_linearQDiff hf k a q c)
    (proximity_linearQDiff_div_isLogSmallError (differentiable_meromorphic hf) hord k a q c hq)

end ProductCharacteristics

end Papers.arxiv_2103_03630
