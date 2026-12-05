module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, "Spread of
   Infection over P.A. random graphs with edge insertion", arXiv:2103.16708v1,
   https://arxiv.org/abs/2103.16708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.Karamata
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.Martingale.Azuma

/-!
# Appendix: Martingale Concentration and Karamata Regular Variation

Formalizes the concentration inequalities and Karamata regular-variation results stated in
Appendix A (`appendix.tex`) and Appendix B of Alves and Ribeiro (`arXiv:2103.16708v1`), proved
unconditionally under standard Lean axioms from `PaperLib.Probability.Martingale.Azuma`,
`PaperLib.Analysis.Asymptotics.RegularVariation`, and
`PaperLib.Analysis.Asymptotics.Karamata`.

## Main declarations

- `Papers.arxiv_2103_16708.azuma_hoeffding_one_sided`,
  `Papers.arxiv_2103_16708.azuma_hoeffding`: Azuma–Hoeffding martingale concentration bounds.
- `Papers.arxiv_2103_16708.karamata_representation`: Karamata's representation theorem for
  measurable (in particular continuous) regularly varying functions.
- `Papers.arxiv_2103_16708.rvf_neg_tendsto_zero`,
  `Papers.arxiv_2103_16708.slowlyVarying_rpow_neg_tendsto_zero`,
  `Papers.arxiv_2103_16708.slowlyVarying_rpow_pos_tendsto_atTop`: asymptotic decay and polynomial
  dominance for regularly and slowly varying functions.
- `Papers.arxiv_2103_16708.karamata_integral_direct`,
  `Papers.arxiv_2103_16708.karamata_integral_tail`: Karamata's direct ($\alpha > -1$) and tail
  ($\alpha < -1$) asymptotic integration theorems.
- `Papers.arxiv_2103_16708.azuma_printed_bound_counterexample`,
  `Papers.arxiv_2103_16708.karamata_tail_sign_counterexample`: counterexamples for printed
  discrepancies in `appendix.tex`.

## Source correspondence

- Theorem 3 (`appendix.tex:6-14`): `azuma_hoeffding_one_sided`, `azuma_hoeffding`,
  `azuma_printed_bound_counterexample`.
- Corollary 4 (`appendix.tex:20-25`): `karamata_representation`.
- Corollary 5 (`appendix.tex:26-37`): `rvf_neg_tendsto_zero`,
  `slowlyVarying_rpow_neg_tendsto_zero`, `slowlyVarying_rpow_pos_tendsto_atTop`.
- Theorem 6 (`appendix.tex:38-50`): `karamata_integral_direct`,
  `karamata_integral_tail`, `karamata_tail_sign_counterexample`.

## Formalization notes

- In `appendix.tex:12`, the two-sided Azuma–Hoeffding bound is printed without the factor of $2$
  in front of the exponential and with denominator $\sum_{i=1}^n a_i^2$ instead of
  $2 \sum_{i=0}^{n-1} a_i^2$; `azuma_hoeffding` states and proves the exact universal bound
  `2 * Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range n, (a k : ℝ) ^ 2))`, and
  `azuma_printed_bound_counterexample` refutes the bound without the factor of $2$ in front of
  the exponential on a $1$-step symmetric Rademacher martingale.
- In `appendix.tex:47`, the tail Karamata formula omits a minus sign in
  $x^{1+\alpha}\ell(x)/(1+\alpha)$ (which is negative for $\alpha < -1$); `karamata_integral_tail`
  proves the exact asymptotic `-(x ^ (1 + α) * ℓ x / (1 + α))`, and
  `karamata_tail_sign_counterexample` refutes the unsigned right-hand side at `ℓ ≡ 1`, `α = -2`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2103_16708

/-! ### Appendix A: Martingale concentration inequalities -/

/-- One-sided lower-tail Azuma–Hoeffding inequality for a discrete-time martingale with bounded
increments `|M (k + 1) - M k| ≤ a k`. -/
theorem azuma_hoeffding_one_sided {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {a : ℕ → ℝ≥0} (n : ℕ)
    (hbound : ∀ k < n, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ (a k : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | M n ω - M 0 ω ≤ -lam} ≤
      Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range n, (a k : ℝ) ^ 2)) :=
  hM.submartingale.measureReal_sub_le_neg_le_exp n hbound hlam

/-- Two-sided Azuma–Hoeffding inequality for a discrete-time martingale `(M_n, ℱ_n)` on a
probability space satisfying `|M (k + 1) - M k| ≤ a k` a.s. for `k < n` and `lam ≥ 0`. -/
theorem azuma_hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {a : ℕ → ℝ≥0} (n : ℕ)
    (hbound : ∀ k < n, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ (a k : ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam < |M n ω - M 0 ω|} ≤
      2 * Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range n, (a k : ℝ) ^ 2)) := by
  have hsub : {ω | lam < |M n ω - M 0 ω|} ⊆
      {ω | lam ≤ M n ω - M 0 ω} ∪ {ω | M n ω - M 0 ω ≤ -lam} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr (by linarith)
  have h1 := hM.supermartingale.measureReal_sub_ge_le_exp n hbound hlam
  have h2 := hM.submartingale.measureReal_sub_le_neg_le_exp n hbound hlam
  calc μ.real {ω | lam < |M n ω - M 0 ω|}
      ≤ μ.real ({ω | lam ≤ M n ω - M 0 ω} ∪ {ω | M n ω - M 0 ω ≤ -lam}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | lam ≤ M n ω - M 0 ω} + μ.real {ω | M n ω - M 0 ω ≤ -lam} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-lam ^ 2 / (2 * ∑ k ∈ Finset.range n, (a k : ℝ) ^ 2)) := by linarith

/-! ### Appendix B: Karamata theory -/

/-- Karamata's representation theorem for measurable (in particular continuous) regularly varying
functions: if `f` is Borel measurable and regularly varying at `+∞` with index `γ`, then
`f(t) = t ^ γ * ℓ(t)` for all `t > 0`, where `ℓ(t) := t ^ (-γ) * f(t)` is measurable, slowly
varying at `+∞`, and admits a Karamata integral representation. -/
theorem karamata_representation {f : ℝ → ℝ} {γ : ℝ} (hf_meas : Measurable f)
    (hf : IsRegularlyVarying f γ) :
    ∃ ℓ : ℝ → ℝ, Measurable ℓ ∧ IsSlowlyVarying ℓ ∧ HasKaramataRepresentation ℓ ∧
      ∀ t : ℝ, 0 < t → f t = t ^ γ * ℓ t := by
  let ℓ : ℝ → ℝ := fun t ↦ t ^ (-γ) * f t
  have hℓ_sv : IsSlowlyVarying ℓ :=
    isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hf
  have hℓ_meas : Measurable ℓ :=
    (measurable_id.pow_const (-γ)).mul hf_meas
  refine ⟨ℓ, hℓ_meas, hℓ_sv, hℓ_sv.hasKaramataRepresentation hℓ_meas, fun t ht ↦ ?_⟩
  dsimp only [ℓ]
  rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Polynomial decay of measurable (in particular continuous) slowly varying functions: for every
`ε > 0`, `x ^ (-ε) * ℓ(x) → 0` as `x → +∞`. -/
theorem slowlyVarying_rpow_neg_tendsto_zero {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ : IsSlowlyVarying ℓ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ x ^ (-ε) * ℓ x) atTop (𝓝 0) :=
  hℓ.tendsto_rpow_neg_mul_nhds_zero hℓ_meas hε

/-- Polynomial growth of measurable (in particular continuous) slowly varying functions: for every
`ε > 0`, `x ^ ε * ℓ(x) → +∞` as `x → +∞`. -/
theorem slowlyVarying_rpow_pos_tendsto_atTop {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ : IsSlowlyVarying ℓ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ x ^ ε * ℓ x) atTop atTop :=
  hℓ.tendsto_rpow_mul_atTop hℓ_meas hε

/-- Any measurable (in particular continuous) regularly varying function with strictly negative
index `γ < 0` tends to `0` at `+∞`. -/
theorem rvf_neg_tendsto_zero {f : ℝ → ℝ} {γ : ℝ} (hf_meas : Measurable f)
    (hf : IsRegularlyVarying f γ) (hγ : γ < 0) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨ℓ, hℓ_meas, hℓ_sv, _, hrep⟩ := karamata_representation hf_meas hf
  have hε : 0 < -γ := neg_pos.mpr hγ
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (-(-γ)) * ℓ x) atTop (𝓝 0) :=
    slowlyVarying_rpow_neg_tendsto_zero hℓ_meas hℓ_sv hε
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [neg_neg, hrep x hx]

/-- Karamata's direct integration theorem (`α > -1`): for a measurable (in particular continuous)
slowly varying function `ℓ` locally integrable on `[x₀, ∞)` (`x₀ ≥ 0`),
`∫ t in x₀..x, t ^ α * ℓ t ~ x ^ (1 + α) * ℓ x / (1 + α)` as `x → +∞`. -/
theorem karamata_integral_direct {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ : IsSlowlyVarying ℓ) {α x₀ : ℝ} (hα : -1 < α) (hx₀ : 0 ≤ x₀)
    (hloc : LocallyIntegrableOn (fun t ↦ t ^ α * ℓ t) (Ici x₀) volume) :
    (fun x ↦ ∫ t in x₀..x, t ^ α * ℓ t) ~[atTop]
      (fun x ↦ x ^ (1 + α) * ℓ x / (1 + α)) := by
  let x₁ : ℝ := x₀ + 1
  have hx₁_pos : 0 < x₁ := by linarith
  have hx₀₁ : x₀ ≤ x₁ := by linarith
  have hloc₁ : LocallyIntegrableOn (fun t ↦ t ^ α * ℓ t) (Ici x₁) volume :=
    hloc.mono_set (Set.Ici_subset_Ici.mpr hx₀₁)
  have h1 : (fun x ↦ ∫ t in x₁..x, t ^ α * ℓ t) ~[atTop]
      (fun x ↦ x ^ (1 + α) * ℓ x / (1 + α)) :=
    (hℓ.isEquivalent_integral_rpow_mul hℓ_meas hα hx₁_pos hloc₁).congr_right
      (Eventually.of_forall fun x ↦ by ring_nf)
  have hpos : Tendsto (fun x : ℝ ↦ x ^ (1 + α) * ℓ x / (1 + α)) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by linarith)
      (slowlyVarying_rpow_pos_tendsto_atTop hℓ_meas hℓ (by linarith))
  have ho : (fun _ : ℝ ↦ ∫ t in x₀..x₁, t ^ α * ℓ t) =o[atTop]
      (fun x ↦ x ^ (1 + α) * ℓ x / (1 + α)) :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hpos))
  have hi₀₁ : IntervalIntegrable (fun t ↦ t ^ α * ℓ t) volume x₀ x₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx₀₁).mpr
      (hloc.integrableOn_compact_subset (fun _ ht ↦ ht.1) isCompact_Icc)
  refine (h1.add_isLittleO ho).congr_left ?_
  filter_upwards [eventually_ge_atTop x₁] with x hx
  have hi₁x : IntervalIntegrable (fun t ↦ t ^ α * ℓ t) volume x₁ x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (hloc.integrableOn_compact_subset (fun _ ht ↦ hx₀₁.trans ht.1) isCompact_Icc)
  dsimp only [Pi.add_apply]
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hi₀₁ hi₁x]

/-- Karamata's tail integration theorem (`α < -1`): for a measurable (in particular continuous)
slowly varying function `ℓ`,
`∫ t in Ioi x, t ^ α * ℓ t ~ - (x ^ (1 + α) * ℓ x / (1 + α))` as `x → +∞`. -/
theorem karamata_integral_tail {ℓ : ℝ → ℝ} (hℓ_meas : Measurable ℓ)
    (hℓ : IsSlowlyVarying ℓ) {α : ℝ} (hα : α < -1) :
    (fun x ↦ ∫ t in Ioi x, t ^ α * ℓ t) ~[atTop]
      (fun x ↦ -(x ^ (1 + α) * ℓ x / (1 + α))) := by
  have h := hℓ.isEquivalent_setIntegral_Ioi_rpow_mul hℓ_meas hα
  refine h.congr_right ?_
  filter_upwards with x
  have h1 : α + 1 = 1 + α := add_comm α 1
  have h2 : -α - 1 = -(1 + α) := by ring
  rw [h1, h2, div_neg]

/-! ### Explicit counterexamples for printed appendix discrepancies -/

/-- Counterexample showing the printed two-sided Azuma–Hoeffding bound in `appendix.tex:12`
(without the factor `2` in front of `exp` and factor `2` in the denominator) fails for a `1`-step
symmetric Rademacher martingale (`M 0 = 0`, `M 1 = ±1`, `a₀ = 1`, `λ = 1/2`): `1 > exp (-1 / 4)`. -/
theorem azuma_printed_bound_counterexample :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ) (a : ℕ → ℝ≥0),
      Martingale M ℱ μ ∧
      (∀ k < 1, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ (a k : ℝ)) ∧
      Real.exp (-(1 / 2 : ℝ) ^ 2 / ∑ k ∈ Finset.range 1, (a k : ℝ) ^ 2) <
        μ.real {ω | (1 / 2 : ℝ) < |M 1 ω - M 0 ω|} ∧
      Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * ∑ k ∈ Finset.range 1, (a k : ℝ) ^ 2)) <
        μ.real {ω | (1 / 2 : ℝ) < |M 1 ω - M 0 ω|} := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    norm_num [ENNReal.inv_mul_cancel]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun n ↦ if n = 0 then ⊥ else inferInstance,
      fun i j hij ↦ by
        by_cases hi : i = 0
        · subst hi; exact bot_le
        · have hj : j ≠ 0 := by omega
          simp [hi, hj],
      fun n ↦ by by_cases hn : n = 0 <;> simp [hn]⟩
  let M : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then 0 else if b then 1 else -1
  let a : ℕ → ℝ≥0 := fun _ ↦ 1
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    cases n with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      change StronglyMeasurable (M (k + 1))
      exact (measurable_of_finite _).stronglyMeasurable
  have hint : ∀ n, Integrable (M n) μ := fun _ ↦ Integrable.of_finite
  have hval_int : ∫ ω, (M 1 ω - M 0 ω) ∂μ = 0 := by
    simp only [M, ↓reduceIte, one_ne_zero, sub_zero, μ, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, integral_count, Fintype.sum_bool]
    norm_num
  have hsub : Submartingale M ℱ μ := by
    refine submartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change (0 : Bool → ℝ) ≤ᵐ[μ] μ[fun ω ↦ M 1 ω - M 0 ω | ⊥]
      have hconst : μ[fun ω ↦ M 1 ω - M 0 ω | ⊥] =
          fun _ ↦ ∫ ω, (M 1 ω - M 0 ω) ∂μ := by simp [condExp_bot]
      rw [hconst, hval_int]
      exact EventuallyLE.rfl
    | succ k =>
      have h0 : M (k + 1 + 1) - M (k + 1) = 0 := by ext b; simp [M]
      change (0 : Bool → ℝ) ≤ᵐ[μ] μ[M (k + 1 + 1) - M (k + 1) | ℱ (k + 1)]
      rw [h0, condExp_zero]
  have hsup : Supermartingale M ℱ μ := by
    refine supermartingale_of_condExp_sub_nonneg_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change (0 : Bool → ℝ) ≤ᵐ[μ] μ[fun ω ↦ M 0 ω - M 1 ω | ⊥]
      have hconst : μ[fun ω ↦ M 0 ω - M 1 ω | ⊥] =
          fun _ ↦ ∫ ω, (M 0 ω - M 1 ω) ∂μ := by simp [condExp_bot]
      rw [hconst]
      have hval2 : ∫ ω, (M 0 ω - M 1 ω) ∂μ = 0 := by
        have : (fun ω ↦ M 0 ω - M 1 ω) = fun ω ↦ -(M 1 ω - M 0 ω) := by ext ω; ring
        rw [this, integral_neg, hval_int, neg_zero]
      rw [hval2]
      exact EventuallyLE.rfl
    | succ k =>
      have h0 : M (k + 1) - M (k + 1 + 1) = 0 := by ext b; simp [M]
      change (0 : Bool → ℝ) ≤ᵐ[μ] μ[M (k + 1) - M (k + 1 + 1) | ℱ (k + 1)]
      rw [h0, condExp_zero]
  have hM : Martingale M ℱ μ := martingale_iff.mpr ⟨hsup, hsub⟩
  have hbound : ∀ k < 1, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ (a k : ℝ) := by
    intro k hk
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact ae_of_all _ fun b ↦ by cases b <;> norm_num [M, a]
  have hset : {ω : Bool | (1 / 2 : ℝ) < |M 1 ω - M 0 ω|} = Set.univ := by
    ext b; cases b <;> simp [M] <;> norm_num
  have hprob_eq : μ.real {ω : Bool | (1 / 2 : ℝ) < |M 1 ω - M 0 ω|} = 1 := by
    rw [hset, probReal_univ]
  refine ⟨μ, hprob, ℱ, M, a, hM, hbound, ?_, ?_⟩
  · rw [hprob_eq, Real.exp_lt_one_iff]
    simp [a]
  · rw [hprob_eq, Real.exp_lt_one_iff]
    simp [a]; norm_num

/-- Counterexample showing the omitted minus sign in `appendix.tex:47` (Karamata tail theorem):
for the constant slowly varying function `ℓ ≡ 1` and `α = -2 < -1`, the tail integral is
asymptotic to `-(x⁻¹) = x⁻¹ > 0` rather than `x ^ (1 + α) * ℓ x / (1 + α) = -x⁻¹ < 0`. -/
theorem karamata_tail_sign_counterexample :
    ∃ (ℓ : ℝ → ℝ) (α : ℝ),
      Continuous ℓ ∧ IsSlowlyVarying ℓ ∧ α < -1 ∧
      ¬ ((fun x ↦ ∫ t in Ioi x, t ^ α * ℓ t) ~[atTop]
          (fun x ↦ x ^ (1 + α) * ℓ x / (1 + α))) := by
  refine ⟨fun _ ↦ 1, -2, continuous_const, isSlowlyVarying_const zero_lt_one, by norm_num, ?_⟩
  intro heq
  have htail := karamata_integral_tail (ℓ := fun _ ↦ (1 : ℝ)) continuous_const.measurable
    (isSlowlyVarying_const zero_lt_one) (by norm_num : (-2 : ℝ) < -1)
  have hcontra := heq.symm.trans htail
  have hne : ∀ᶠ x : ℝ in atTop, -(x ^ (1 + (-2 : ℝ)) * (1 : ℝ) / (1 + (-2 : ℝ))) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxpow : (x ^ (1 + (-2 : ℝ)) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have h12 : (1 + (-2 : ℝ)) ≠ 0 := by norm_num
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hxpow one_ne_zero) h12)
  have hlim := (isEquivalent_iff_tendsto_one hne).mp hcontra
  have hconst : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) atTop (𝓝 1) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hne' : (x ^ (1 + (-2 : ℝ)) * (1 : ℝ) / (1 + (-2 : ℝ))) ≠ 0 := by
      have hxpow : (x ^ (1 + (-2 : ℝ)) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      have h12 : (1 + (-2 : ℝ)) ≠ 0 := by norm_num
      exact div_ne_zero (mul_ne_zero hxpow one_ne_zero) h12
    change (x ^ (1 + (-2 : ℝ)) * (1 : ℝ) / (1 + (-2 : ℝ))) /
      (-(x ^ (1 + (-2 : ℝ)) * (1 : ℝ) / (1 + (-2 : ℝ)))) = -1
    rw [div_neg, div_self hne']
  have : (-1 : ℝ) = 1 := tendsto_const_nhds_iff.mp hconst
  norm_num at this

end Papers.arxiv_2103_16708
