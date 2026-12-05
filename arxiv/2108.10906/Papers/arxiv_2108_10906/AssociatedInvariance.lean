module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akim Adekpedjou, Aladji Babacar Niang,
   Chérif Mamadou Moctar Traoré, Gane samb Lo, "Central limit theorems for associated possibly
   moving partial sums and application to the non-stationary invariance principle",
   arXiv:2108.10906 (v1), https://arxiv.org/abs/2108.10906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10906.Defs
public import Papers.arxiv_2108_10906.Witnesses

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Papers.arxiv_2108_10906.AssociatedCLT
import Papers.arxiv_2108_10906.AssociatedUnregroupedCLT

/-!
# Non-Stationary Invariance Principles for Positively Associated Sequences

Formalization of Section 3.4 of `arXiv:2108.10906v1` establishing structural and covariance
properties of two-interval variance profiles together with finite-dimensional invariance principles
for normalized partial-sum processes of positively associated non-stationary sequences on a
probability space `(Ω, P)`, proved under standard Lean axioms:

1. **Two-interval variance profile calculus**: measurability, endpoint evaluations (`a 0 = 0` and
   `a 1 = 1` when `partialVar X P n ≠ 0` eventually), monotonicity on `[0, 1]`, range bounds
   `0 ≤ a t ≤ 1`, standard-deviation ratio convergence, and asymptotic orthogonality of disjoint
   normalized increments (`cov[Z_{j₁, n}, Z_{j₂, n}; P] → 0`).
2. **Finite-dimensional invariance principles (regrouped Lindeberg and Lyapunov)**: convergence of
   `partialSumProcess X P` in finite-dimensional distributions on `[0, 1]` to a time-changed Wiener
   process `t ↦ W (Real.toNNReal (a t))` via marginal moving-window central limit theorems, Slutsky
   variance scaling, Newman–Wright multivariate characteristic-function decorrelation, and
   continuous prefix-sum telescoping. Both the minimal-hypothesis regrouped Lindeberg version and
   the full-hypothesis statement matching Section 3.4 are proved, along with the regrouped Lyapunov
   invariance principle.
3. **Uniform block-schedule and full-data corollaries**: Euclidean division block-schedule lemmas
   for a fixed window-length schedule `l₀ : ℕ → ℕ` (`m = Δ / (l₀ ∘ Δ)`, `r = Δ % (l₀ ∘ Δ)`) across
   all active subintervals `0 ≤ s < t ≤ 1` with `a s < a t`, yielding ergonomic regrouped Lindeberg,
   regrouped Lyapunov, and unregrouped full-data Lyapunov invariance principles.

## Main declarations

* `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.measurable`,
  `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.apply_zero`,
  `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.apply_one`,
  `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.apply_one_of_partialStdDev_pos`,
  `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.monotoneOn`,
  `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.nonneg`,
  `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.le_one`,
  `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.mem_Icc`,
  `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.tendsto_shiftedStdDev_div`,
  `Papers.arxiv_2108_10906.HasTwoIntervalVarProfile.tendsto_covariance_increments_zero`.
* `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_of_assoc_lindeberg'`,
  `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_of_assoc_lindeberg`,
  `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_of_assoc_lyapunov`.
* `Papers.arxiv_2108_10906.isBlockDecomp_of_pos_of_tendsto_div`,
  `Papers.arxiv_2108_10906.IsBlockDecomp.isWindowBlockDecomp_comp`,
  `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_of_assoc_uniformSchedule`,
  `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_of_assoc_lyapunov_uniformSchedule`,
  `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_of_simpleAssocLyapunov_uniformSchedule`,
  `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_dependentNonStatSeq`.

## Source correspondence

* `main.tex` (`arXiv:2108.10906v1`):
  * `` (`(H1-NSA)`, lines 721–726 and covariance decomposition on
    lines 798–816): `HasTwoIntervalVarProfile.apply_one`, `HasTwoIntervalVarProfile.monotoneOn`,
    `HasTwoIntervalVarProfile.mem_Icc`,
    `HasTwoIntervalVarProfile.tendsto_covariance_increments_zero`.
  * `` (Theorem 7 and Lyapunov remark on lines 727–817):
    `tendstoFDDTimeChangedWiener_of_assoc_lindeberg`,
    `tendstoFDDTimeChangedWiener_of_assoc_lindeberg'`,
    `tendstoFDDTimeChangedWiener_of_assoc_lyapunov`,
    `tendstoFDDTimeChangedWiener_of_assoc_uniformSchedule`,
    `tendstoFDDTimeChangedWiener_of_assoc_lyapunov_uniformSchedule`,
    `tendstoFDDTimeChangedWiener_of_simpleAssocLyapunov_uniformSchedule`,
    `tendstoFDDTimeChangedWiener_dependentNonStatSeq`.

## Formalization Notes

* In Section 3.4 (`(H1-NSA)` and `` of `arXiv:2108.10906v1`), restricting
  two-interval variance convergence to strict positivity `0 < s₁` without anchoring `a 0 = 0` leaves
  right-hand jumps of `a` at `0` invisible even when `a` is measurable and nondecreasing with
  `a 0 = 0`, whereas the proof evaluates `t₀ = 0` on the initial increment `(0, t₁]`. Here the
  anchored condition `HasTwoIntervalVarProfile` (`0 ≤ s₁` and `a 0 = 0`) is used; see
  `Papers/arxiv_2108_10906/Counterexamples.lean`
  (`exists_counterexample_literalTwoIntervalVarProfile_invariance`) for a Rademacher counterexample
  under `HasLiteralTwoIntervalVarProfile`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_10906

/-! ### 1. Structural and covariance properties of two-interval variance profiles -/

section VarianceProfileCalculus

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The limit profile `a` in `HasTwoIntervalVarProfile X P a` is measurable. -/
theorem HasTwoIntervalVarProfile.measurable
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a) : Measurable a :=
  (hasTwoIntervalVarProfile_iff.mp ha).1

/-- Any profile `a` satisfying `HasTwoIntervalVarProfile X P a` vanishes at `0`. -/
theorem HasTwoIntervalVarProfile.apply_zero
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a) : a 0 = 0 :=
  (hasTwoIntervalVarProfile_iff.mp ha).2.1

/-- When `partialVar X P n` is eventually nonzero, any profile `a` satisfying
`HasTwoIntervalVarProfile X P a` satisfies `a 1 = 1`. -/
theorem HasTwoIntervalVarProfile.apply_one
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a)
    (hpos : ∀ᶠ n in atTop, partialVar X P n ≠ 0) : a 1 = 1 :=
  ha.hasVarianceProfile.apply_one hpos

/-- Specialization of `HasTwoIntervalVarProfile.apply_one` when `0 < partialStdDev X P n`
eventually. -/
theorem HasTwoIntervalVarProfile.apply_one_of_partialStdDev_pos
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n) : a 1 = 1 :=
  ha.apply_one (hpos.mono fun n hn ↦ by
    rw [← sq_partialStdDev]
    exact (sq_pos_of_pos hn).ne')

/-- Any profile `a` satisfying `HasTwoIntervalVarProfile X P a` is nondecreasing on `[0, 1]`. -/
theorem HasTwoIntervalVarProfile.monotoneOn
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a) : MonotoneOn a (Set.Icc 0 1) := by
  intro s hs t ht hst
  have hlim := ha.tendsto_shiftedVar_div hs.1 hst ht.2
  have hnn : 0 ≤ a t - a s := ge_of_tendsto' hlim fun n ↦
    div_nonneg (shiftedVar_nonneg X P _ _) (partialVar_nonneg X P n)
  linarith

/-- Any profile `a` satisfying `HasTwoIntervalVarProfile X P a` is nonnegative on `[0, 1]`. -/
theorem HasTwoIntervalVarProfile.nonneg
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a) {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ a t := by
  rw [← ha.apply_zero]
  exact ha.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1

/-- When `partialVar X P n` is eventually nonzero, any profile `a` satisfying
`HasTwoIntervalVarProfile X P a` is bounded above by `1` on `[0, 1]`. -/
theorem HasTwoIntervalVarProfile.le_one
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a)
    (hpos : ∀ᶠ n in atTop, partialVar X P n ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    a t ≤ 1 := by
  rw [← ha.apply_one hpos]
  exact ha.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2

/-- When `partialVar X P n` is eventually nonzero, `HasTwoIntervalVarProfile X P a` maps `[0, 1]`
into `[0, 1]`. -/
theorem HasTwoIntervalVarProfile.mem_Icc
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a)
    (hpos : ∀ᶠ n in atTop, partialVar X P n ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ a t ∧ a t ≤ 1 :=
  ⟨ha.nonneg ht, ha.le_one hpos ht⟩

/-- Standard-deviation ratio convergence on `[0, 1]` induced by `HasTwoIntervalVarProfile`: for
`0 ≤ s ≤ t ≤ 1`, `shiftedStdDev X P ⌊n s⌋₊ (⌊n t⌋₊ - ⌊n s⌋₊) / partialStdDev X P n → √(a t - a s)`.
-/
theorem HasTwoIntervalVarProfile.tendsto_shiftedStdDev_div
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Tendsto (fun n : ℕ ↦
      shiftedStdDev X P ⌊(n : ℝ) * s⌋₊ (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊) / partialStdDev X P n)
      atTop (𝓝 √(a t - a s)) := by
  have hsqrt := (Real.continuous_sqrt.tendsto (a t - a s)).comp
    (ha.tendsto_shiftedVar_div hs hst ht)
  refine hsqrt.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [Real.sqrt_div (shiftedVar_nonneg X P _ _), ← shiftedStdDev_def, ← partialStdDev_def]

/-- **Asymptotic orthogonality of disjoint normalized increments**: under `IsL2Seq X P`, eventual
positivity of `partialStdDev X P n`, and `HasTwoIntervalVarProfile X P a`, the covariance between
normalized increments over `(⌊n s₁⌋₊, ⌊n s₂⌋₊]` and `(⌊n t₁⌋₊, ⌊n t₂⌋₊]` converges to `0` for all
`0 ≤ s₁ < s₂ ≤ t₁ < t₂ ≤ 1`. -/
theorem HasTwoIntervalVarProfile.tendsto_covariance_increments_zero
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    (ha : HasTwoIntervalVarProfile X P a) (hL2 : IsL2Seq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ < s₂) (hst : s₂ ≤ t₁) (ht : t₁ < t₂)
    (ht₂ : t₂ ≤ 1) :
    Tendsto (fun n : ℕ ↦
      cov[fun ω ↦ shiftedSum X ⌊(n : ℝ) * s₁⌋₊ (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) ω /
            partialStdDev X P n,
          fun ω ↦ shiftedSum X ⌊(n : ℝ) * t₁⌋₊ (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊) ω /
            partialStdDev X P n; P])
      atTop (𝓝 0) := by
  let U₁ : ℕ → Ω → ℝ :=
    fun n ↦ shiftedSum X ⌊(n : ℝ) * s₁⌋₊ (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊)
  let U₂ : ℕ → Ω → ℝ :=
    fun n ↦ shiftedSum X ⌊(n : ℝ) * t₁⌋₊ (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊)
  let R₁₁ : ℕ → ℝ := fun n ↦
    ProbabilityTheory.variance (fun ω ↦ U₁ n ω + U₂ n ω) P / partialVar X P n
  let R₁₂ : ℕ → ℝ := fun n ↦
    shiftedVar X P ⌊(n : ℝ) * s₁⌋₊ (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) / partialVar X P n +
      shiftedVar X P ⌊(n : ℝ) * t₁⌋₊ (⌊(n : ℝ) * t₂⌋₊ - ⌊(n : ℝ) * t₁⌋₊) / partialVar X P n
  have hR₁₁ : Tendsto R₁₁ atTop (𝓝 ((a s₂ - a s₁) + (a t₂ - a t₁))) :=
    (hasTwoIntervalVarProfile_iff.mp ha).2.2 hs₁ hs hst ht ht₂
  have hR₁₂ : Tendsto R₁₂ atTop (𝓝 ((a s₂ - a s₁) + (a t₂ - a t₁))) :=
    (ha.tendsto_shiftedVar_div hs₁ hs.le (hst.trans (ht.le.trans ht₂))).add
      (ha.tendsto_shiftedVar_div (hs₁.trans (hs.le.trans hst)) ht.le ht₂)
  have hdiff : Tendsto (fun n ↦ (1 / 2 : ℝ) * (R₁₁ n - R₁₂ n)) atTop (𝓝 0) := by
    simpa using (hR₁₁.sub hR₁₂).const_mul (1 / 2 : ℝ)
  refine hdiff.congr' ?_
  filter_upwards [hpos] with n hn
  have hvar_pos : 0 < partialVar X P n := by
    rw [← sq_partialStdDev]
    exact sq_pos_of_pos hn
  let Z₁ : Ω → ℝ := fun ω ↦ U₁ n ω / partialStdDev X P n
  let Z₂ : Ω → ℝ := fun ω ↦ U₂ n ω / partialStdDev X P n
  have hZ₁_mem : MemLp Z₁ 2 P := by
    simpa only [Z₁, div_eq_inv_mul] using
      (hL2.memLp_shiftedSum _ _).const_mul (partialStdDev X P n)⁻¹
  have hZ₂_mem : MemLp Z₂ 2 P := by
    simpa only [Z₂, div_eq_inv_mul] using
      (hL2.memLp_shiftedSum _ _).const_mul (partialStdDev X P n)⁻¹
  have hU₁_eq : U₁ n = fun ω ↦ partialStdDev X P n * Z₁ ω :=
    funext fun ω ↦ (mul_div_cancel₀ (U₁ n ω) hn.ne').symm
  have hU₂_eq : U₂ n = fun ω ↦ partialStdDev X P n * Z₂ ω :=
    funext fun ω ↦ (mul_div_cancel₀ (U₂ n ω) hn.ne').symm
  have hU₁₂_eq : (fun ω ↦ U₁ n ω + U₂ n ω) =
      fun ω ↦ partialStdDev X P n * (Z₁ + Z₂) ω := by
    ext ω; change U₁ n ω + U₂ n ω = partialStdDev X P n * (Z₁ ω + Z₂ ω)
    rw [mul_add, mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hn.ne']
  have hR₁₁_eq : R₁₁ n = ProbabilityTheory.variance (Z₁ + Z₂) P := by
    dsimp only [R₁₁]
    rw [hU₁₂_eq, ProbabilityTheory.variance_const_mul, sq_partialStdDev,
      mul_div_cancel_left₀ _ hvar_pos.ne']
  have hR₁₂_eq : R₁₂ n =
      ProbabilityTheory.variance Z₁ P + ProbabilityTheory.variance Z₂ P := by
    dsimp only [R₁₂]
    rw [shiftedVar_def, shiftedVar_def]
    change ProbabilityTheory.variance (U₁ n) P / partialVar X P n +
        ProbabilityTheory.variance (U₂ n) P / partialVar X P n = _
    rw [hU₁_eq, hU₂_eq, ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_const_mul, sq_partialStdDev,
      mul_div_cancel_left₀ _ hvar_pos.ne', mul_div_cancel_left₀ _ hvar_pos.ne']
  rw [hR₁₁_eq, hR₁₂_eq, ProbabilityTheory.variance_add hZ₁_mem hZ₂_mem]
  ring

end VarianceProfileCalculus

/-! ### 2. Private characteristic-function and finite-grid helpers -/

section PrivateInvarianceHelpers

private lemma memLp_div_const' {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {f : Ω₀ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (c : ℝ) : MemLp (fun ω ↦ f ω / c) p μ := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

private lemma memLp_two_of_memLp_two_add_pos' {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsFiniteMeasure μ] {Y : Ω₀ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hY : MemLp Y (ENNReal.ofReal (2 + δ)) μ) : MemLp Y 2 μ := by
  refine hY.mono_exponent ?_
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma integral_abs_le_sqrt_integral_sq' {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {W : Ω₀ → ℝ} (hW : MemLp W 2 μ) :
    ∫ ω, |W ω| ∂μ ≤ √(∫ ω, W ω ^ 2 ∂μ) := by
  have hvar : 0 ≤ ProbabilityTheory.variance (fun ω ↦ |W ω|) μ :=
    ProbabilityTheory.variance_nonneg _ _
  have hnorm : MemLp (fun ω ↦ |W ω|) 2 μ := hW.norm
  rw [ProbabilityTheory.variance_eq_sub hnorm] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  have hnn : 0 ≤ ∫ ω, |W ω| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma norm_exp_ofReal_mul_I_sub_le'' (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hfac : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring_nf
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private lemma norm_charFun_map_sub_le_abs_mul_sqrt_integral_sq' {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {U V : Ω₀ → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (t : ℝ) :
    ‖MeasureTheory.charFun (μ.map U) t - MeasureTheory.charFun (μ.map V) t‖ ≤
      |t| * √(∫ ω, (U ω - V ω) ^ 2 ∂μ) := by
  have hcharU : MeasureTheory.charFun (μ.map U) t =
      ∫ ω, Complex.exp (((t * U ω : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [MeasureTheory.charFun_apply_real, integral_map hU.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hcharV : MeasureTheory.charFun (μ.map V) t =
      ∫ ω, Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [MeasureTheory.charFun_apply_real, integral_map hV.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hintU : Integrable (fun ω ↦ Complex.exp (((t * U ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).comp_aestronglyMeasurable hU.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hintV : Integrable (fun ω ↦ Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).comp_aestronglyMeasurable hV.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hdiff_int : Integrable (fun ω ↦ |t| * |U ω - V ω|) μ :=
    ((hU.sub hV).norm.integrable one_le_two).const_mul |t|
  rw [hcharU, hcharV, ← integral_sub hintU hintV]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hintU.sub hintV).norm hdiff_int fun ω ↦ ?_).trans ?_
  · refine (norm_exp_ofReal_mul_I_sub_le'' (t * U ω) (t * V ω)).trans_eq ?_
    rw [← mul_sub, abs_mul]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq' (hU.sub hV)) (abs_nonneg t)

private lemma charFun_map_const_mul' {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {Y : Ω₀ → ℝ} (hY : AEMeasurable Y μ) (c t : ℝ) :
    MeasureTheory.charFun (μ.map fun ω ↦ c * Y ω) t =
      MeasureTheory.charFun (μ.map Y) (c * t) := by
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real,
    integral_map (hY.const_mul c) (by fun_prop), integral_map hY (by fun_prop)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only; push_cast; ring_nf

/-- Marginal characteristic-function convergence in the degenerate-variance case `v = 0`. -/
private lemma tendsto_charFun_increment_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n) {q Δ : ℕ → ℕ}
    (hvar : Tendsto (fun n ↦ shiftedVar X P (q n) (Δ n) / partialVar X P n) atTop (𝓝 0))
    (ξ : ℝ) :
    Tendsto (fun n ↦ MeasureTheory.charFun
      (P.map fun ω ↦ shiftedSum X (q n) (Δ n) ω / partialStdDev X P n) ξ)
      atTop (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 0) ξ)) := by
  have hmap0 : P.map (fun _ : Ω ↦ (0 : ℝ)) = ProbabilityTheory.gaussianReal 0 0 := by
    rw [Measure.map_const, measure_univ, one_smul, ProbabilityTheory.gaussianReal_zero_var]
  rw [← hmap0, tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun n ↦ |ξ| * √(shiftedVar X P (q n) (Δ n) / partialVar X P n))
      atTop (𝓝 0) := by
    have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp hvar
    rw [Function.comp_def, Real.sqrt_zero] at h1
    simpa using h1.const_mul |ξ|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hpos] with n hn
  have hbound := norm_charFun_map_sub_le_abs_mul_sqrt_integral_sq'
    (memLp_div_const' (hL2.memLp_shiftedSum (q n) (Δ n)) (partialStdDev X P n))
    (memLp_const (0 : ℝ)) ξ
  refine hbound.trans_eq ?_
  congr 2
  have hsq : (fun ω ↦ (shiftedSum X (q n) (Δ n) ω / partialStdDev X P n - 0) ^ 2) =
      fun ω ↦ (shiftedSum X (q n) (Δ n) ω) ^ 2 / partialVar X P n := by
    ext ω; rw [sub_zero, div_pow, sq_partialStdDev]
  rw [hsq, integral_div, ← shiftedVar_eq_integral_sq hcent hL2]

/-- Marginal characteristic-function convergence in the positive-variance case `0 < v` via
`L²` comparison against `√v * (shiftedSum / shiftedStdDev)`. -/
private lemma tendsto_charFun_increment_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) {q Δ : ℕ → ℕ} {v : ℝ≥0}
    (hv : 0 < (v : ℝ))
    (hvar : Tendsto (fun n ↦ shiftedVar X P (q n) (Δ n) / partialVar X P n) atTop (𝓝 (v : ℝ)))
    (hclt : MeasureTheory.TendstoInDistribution
      (fun n ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n))
      atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1))
    (ξ : ℝ) :
    Tendsto (fun n ↦ MeasureTheory.charFun
      (P.map fun ω ↦ shiftedSum X (q n) (Δ n) ω / partialStdDev X P n) ξ)
      atTop (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 v) ξ)) := by
  let U : ℕ → Ω → ℝ := fun n ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n)
  let c : ℕ → ℝ := fun n ↦ shiftedStdDev X P (q n) (Δ n) / partialStdDev X P n
  have hc_tendsto : Tendsto c atTop (𝓝 √(v : ℝ)) := by
    have hsq := (Real.continuous_sqrt.tendsto (v : ℝ)).comp hvar
    refine hsq.congr fun n ↦ ?_
    dsimp only [Function.comp_def, c]
    rw [Real.sqrt_div (shiftedVar_nonneg X P _ _), ← shiftedStdDev_def, ← partialStdDev_def]
  have hs_pos : ∀ᶠ n in atTop, 0 < shiftedStdDev X P (q n) (Δ n) := by
    refine ((tendsto_order.mp hvar).1 ((v : ℝ) / 2) (half_lt_self hv)).mono fun n hn ↦ ?_
    have hs_var : 0 < shiftedVar X P (q n) (Δ n) := by
      by_contra hle; push Not at hle
      rw [le_antisymm hle (shiftedVar_nonneg X P _ _), zero_div] at hn
      linarith
    rw [shiftedStdDev_def]
    exact Real.sqrt_pos.mpr hs_var
  have hdiff : Tendsto (fun n ↦
      MeasureTheory.charFun (P.map fun ω ↦ shiftedSum X (q n) (Δ n) ω / partialStdDev X P n) ξ -
        MeasureTheory.charFun (P.map fun ω ↦ √(v : ℝ) * U n ω) ξ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hub : Tendsto (fun n ↦ |ξ| * |c n - √(v : ℝ)|) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ c n - √(v : ℝ)) atTop (𝓝 (√(v : ℝ) - √(v : ℝ))) :=
        hc_tendsto.sub tendsto_const_nhds
      rw [sub_self] at hsub
      simpa using (continuous_abs.continuousAt.tendsto.comp hsub).const_mul |ξ|
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hs_pos] with n hsn
    have hU_mem : MemLp (U n) 2 P :=
      memLp_div_const' (hL2.memLp_shiftedSum (q n) (Δ n)) (shiftedStdDev X P (q n) (Δ n))
    have hZ_eq : (fun ω ↦ shiftedSum X (q n) (Δ n) ω / partialStdDev X P n) =
        fun ω ↦ c n * U n ω := by
      ext ω; dsimp only [c, U]; field_simp [hsn.ne']
    rw [hZ_eq]
    refine (norm_charFun_map_sub_le_abs_mul_sqrt_integral_sq'
      (hU_mem.const_mul (c n)) (hU_mem.const_mul √(v : ℝ)) ξ).trans_eq ?_
    have hU_sq : ∫ ω, (U n ω) ^ 2 ∂P = 1 := by
      have hfn : (fun ω ↦ (U n ω) ^ 2) =
          fun ω ↦ (shiftedSum X (q n) (Δ n) ω) ^ 2 / shiftedVar X P (q n) (Δ n) := by
        ext ω; dsimp only [U]; rw [div_pow, sq_shiftedStdDev]
      have hs_var_pos : 0 < shiftedVar X P (q n) (Δ n) := by
        rw [← sq_shiftedStdDev]; exact sq_pos_of_pos hsn
      rw [hfn, integral_div, ← shiftedVar_eq_integral_sq hcent hL2, div_self hs_var_pos.ne']
    have hint_eq : (∫ ω, (c n * U n ω - √(v : ℝ) * U n ω) ^ 2 ∂P) = (c n - √(v : ℝ)) ^ 2 := by
      have hpull : (fun ω ↦ (c n * U n ω - √(v : ℝ) * U n ω) ^ 2) =
          fun ω ↦ (c n - √(v : ℝ)) ^ 2 * (U n ω) ^ 2 := by ext ω; ring
      rw [hpull, integral_const_mul, hU_sq, mul_one]
    rw [hint_eq, Real.sqrt_sq_eq_abs]
  have hscale_char : Tendsto (fun n ↦ MeasureTheory.charFun (P.map fun ω ↦ √(v : ℝ) * U n ω) ξ)
      atTop (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 v) ξ)) := by
    have hU_char := hclt.tendsto_charFun (√(v : ℝ) * ξ)
    rw [Measure.map_id] at hU_char
    have hgauss_eq : MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) (√(v : ℝ) * ξ) =
        MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 v) ξ := by
      have hlaw := ProbabilityTheory.gaussianReal_const_mul
        (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal 0 1)) √(v : ℝ)
      have hv_eq : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1 = v := by
        ext; simp [Real.sq_sqrt v.coe_nonneg]
      rw [mul_zero, hv_eq] at hlaw
      rw [← hlaw.map_eq]
      have hid := (charFun_map_const_mul'
        (μ := ProbabilityTheory.gaussianReal 0 1) aemeasurable_id √(v : ℝ) ξ).symm
      rwa [Measure.map_id] at hid
    rw [hgauss_eq] at hU_char
    refine hU_char.congr fun n ↦ ?_
    exact (charFun_map_const_mul'
      (memLp_div_const' (hL2.memLp_shiftedSum (q n) (Δ n)) _).aemeasurable √(v : ℝ) ξ).symm
  simpa using hdiff.add hscale_char

private lemma strictMono_finCases_zero {k : ℕ} {s : Fin k → ℝ}
    (hs_mono : StrictMono s) (hs_mem : ∀ j, s j ∈ Set.Ioc (0 : ℝ) 1) :
    StrictMono (Fin.cases (0 : ℝ) s) := by
  intro j₁ j₂
  refine Fin.cases ?_ (fun i₁ ↦ ?_) j₁
  · refine Fin.cases (fun h ↦ (lt_irrefl (0 : Fin (k + 1)) h).elim)
      (fun i₂ _ ↦ by simpa using (hs_mem i₂).1) j₂
  · refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim)
      (fun i₂ h ↦ by simpa using hs_mono (Fin.succ_lt_succ_iff.mp h)) j₂

private lemma sum_filter_le_sub_eq {k : ℕ} {f : Fin (k + 1) → ℝ} (hf0 : f 0 = 0)
    (r : ℕ) (hr : r < k) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≤ ⟨r, hr⟩),
        (f i.succ - f i.castSucc) = f ⟨r + 1, Nat.succ_lt_succ hr⟩ := by
  induction r with
  | zero =>
    have hflt : Finset.univ.filter (fun i : Fin k ↦ i ≤ ⟨0, hr⟩) = {⟨0, hr⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]; omega
    rw [hflt, Finset.sum_singleton]
    have hc0 : (⟨0, hr⟩ : Fin k).castSucc = 0 := by ext; simp
    have hs0 : (⟨0, hr⟩ : Fin k).succ = ⟨1, Nat.succ_lt_succ hr⟩ := by ext; simp
    rw [hc0, hs0, hf0, sub_zero]
  | succ r ih =>
    have hr' : r < k := Nat.lt_of_succ_lt hr
    have hflt : Finset.univ.filter (fun i : Fin k ↦ i ≤ ⟨r + 1, hr⟩) =
        insert ⟨r + 1, hr⟩ (Finset.univ.filter (fun i : Fin k ↦ i ≤ ⟨r, hr'⟩)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]; omega
    have hnot : (⟨r + 1, hr⟩ : Fin k) ∉
        Finset.univ.filter (fun i : Fin k ↦ i ≤ ⟨r, hr'⟩) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    have hc_eq : (⟨r + 1, hr⟩ : Fin k).castSucc = ⟨r + 1, Nat.succ_lt_succ hr'⟩ := by ext; simp
    have hs_eq : (⟨r + 1, hr⟩ : Fin k).succ = ⟨r + 2, Nat.succ_lt_succ hr⟩ := by ext; simp
    rw [hflt, Finset.sum_insert hnot, ih hr', hc_eq, hs_eq]; ring

private lemma tendstoInDistribution_increments_toLp_of_charFun_and_cov
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {k : ℕ} {Z : ℕ → Fin k → Ω → ℝ} {ΔW : Fin k → Ω₀ → ℝ}
    (hZ_pos : ∀ n, ProbabilityTheory.IsPosAssociated (Z n) P)
    (hZ_mem : ∀ n j, MemLp (Z n j) 2 P)
    (hΔW_meas : ∀ j, AEMeasurable (ΔW j) P₀)
    (hΔW_indep : ProbabilityTheory.iIndepFun ΔW P₀)
    (hcoord_char : ∀ (j : Fin k) (ξ : ℝ),
      Tendsto (fun n ↦ MeasureTheory.charFun (P.map (Z n j)) ξ)
        atTop (𝓝 (MeasureTheory.charFun (P₀.map (ΔW j)) ξ)))
    (hcov_zero : ∀ j₁ : Fin k, ∀ j₂ ∈ Finset.univ.erase j₁,
      Tendsto (fun n ↦ cov[Z n j₁, Z n j₂; P]) atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ WithLp.toLp 2 fun j : Fin k ↦ Z n j ω) atTop
      (fun ω₀ ↦ WithLp.toLp 2 fun j : Fin k ↦ ΔW j ω₀) (fun _ ↦ P) P₀ := by
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ (hZ_mem n j).aemeasurable))
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr hΔW_meas))
    fun u ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let R₁ : ℕ → ℝ := fun n ↦
    ‖MeasureTheory.charFun (P.map fun ω ↦ WithLp.toLp 2 fun j : Fin k ↦ Z n j ω) u -
      ∏ j : Fin k, MeasureTheory.charFun (P.map (Z n j)) (u.ofLp j)‖
  let R₂ : ℕ → ℝ := fun n ↦
    ‖(∏ j : Fin k, MeasureTheory.charFun (P.map (Z n j)) (u.ofLp j)) -
      MeasureTheory.charFun (P₀.map fun ω₀ ↦ WithLp.toLp 2 fun j : Fin k ↦ ΔW j ω₀) u‖
  have hR₁ : Tendsto R₁ atTop (𝓝 0) := by
    let B : ℕ → ℝ := fun n ↦
      (1 / 2 : ℝ) * ∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.erase j₁,
        |u.ofLp j₁ * u.ofLp j₂| * cov[Z n j₁, Z n j₂; P]
    have hB : Tendsto B atTop (𝓝 0) := by
      have hinner : ∀ j₁ : Fin k, Tendsto (fun n ↦ ∑ j₂ ∈ Finset.univ.erase j₁,
          |u.ofLp j₁ * u.ofLp j₂| * cov[Z n j₁, Z n j₂; P]) atTop (𝓝 0) := fun j₁ ↦ by
        have h1 := tendsto_finsetSum (Finset.univ.erase j₁) fun j₂ hj₂ ↦
          (hcov_zero j₁ j₂ hj₂).const_mul |u.ofLp j₁ * u.ofLp j₂|
        simpa only [mul_zero, Finset.sum_const_zero] using h1
      have hsum0 : Tendsto (fun n ↦ ∑ j₁ : Fin k, ∑ j₂ ∈ Finset.univ.erase j₁,
          |u.ofLp j₁ * u.ofLp j₂| * cov[Z n j₁, Z n j₂; P]) atTop (𝓝 0) := by
        have h2 := tendsto_finsetSum Finset.univ fun j₁ _ ↦ hinner j₁
        rwa [Finset.sum_const_zero] at h2
      simpa [B] using hsum0.const_mul (1 / 2 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
      (fun _ ↦ norm_nonneg _) fun n ↦ norm_charFun_sub_prod_le_half_sum_cov (hZ_pos n) (hZ_mem n) u
  have hR₂ : Tendsto R₂ atTop (𝓝 0) := by
    have hcf_W : MeasureTheory.charFun
        (P₀.map fun ω₀ ↦ WithLp.toLp 2 fun j : Fin k ↦ ΔW j ω₀) u =
        ∏ j : Fin k, MeasureTheory.charFun (P₀.map (ΔW j)) (u.ofLp j) :=
      (ProbabilityTheory.iIndepFun_iff_charFun_pi hΔW_meas).mp hΔW_indep u
    dsimp only [R₂]
    rw [hcf_W, ← tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_finsetProd Finset.univ fun j _ ↦ hcoord_char j (u.ofLp j)
  have hsum : Tendsto (fun n ↦ R₁ n + R₂ n) atTop (𝓝 0) := by simpa using hR₁.add hR₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ norm_nonneg _) fun n ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Core finite-dimensional invariance principle engine: reduces `TendstoFDDTimeChangedWiener` for
a positively associated sequence under `HasTwoIntervalVarProfile` to standard-normal convergence of
normalized window increments on active subintervals `0 ≤ s < t ≤ 1` with `a s < a t`. -/
private lemma tendstoFDDTimeChangedWiener_of_window_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {a : ℝ → ℝ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    (ha : HasTwoIntervalVarProfile X P a)
    (hwin_clt : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 → a s < a t →
      MeasureTheory.TendstoInDistribution
        (fun (n : ℕ) ω ↦ shiftedSum X ⌊(n : ℝ) * s⌋₊ (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊) ω /
          shiftedStdDev X P ⌊(n : ℝ) * s⌋₊ (⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1)) :
    TendstoFDDTimeChangedWiener (partialSumProcess X P) P a := by
  have ha0 : a 0 = 0 := ha.apply_zero
  have ha_mono : MonotoneOn a (Set.Icc 0 1) := ha.monotoneOn
  refine @tendstoFDDTimeChangedWiener_of_strictMono_Ioc Ω _ _ P _ a ha0.le
    (fun n ↦ .of_forall (partialSumProcess_zero_right X P n))
    (ℕ → C(unitInterval, ℝ)) inferInstance
    ProbabilityTheory.stdWienerInfinitePi inferInstance
    ProbabilityTheory.gluedWienerProcess
    ProbabilityTheory.isPreBrownianReal_gluedWienerProcess
    fun k s hs_mono hs_mem ↦ ?_
  let s₀ : Fin (k + 1) → ℝ := Fin.cases 0 s
  have hs₀_mem : ∀ i : Fin (k + 1), s₀ i ∈ Set.Icc (0 : ℝ) 1 :=
    Fin.cases ⟨le_rfl, zero_le_one⟩ fun j ↦ ⟨(hs_mem j).1.le, (hs_mem j).2⟩
  have hs₀_strict : StrictMono s₀ := strictMono_finCases_zero hs_mono hs_mem
  let q : ℕ → Fin k → ℕ := fun n j ↦ ⌊(n : ℝ) * s₀ j.castSucc⌋₊
  let Δ : ℕ → Fin k → ℕ := fun n j ↦ ⌊(n : ℝ) * s₀ j.succ⌋₊ - ⌊(n : ℝ) * s₀ j.castSucc⌋₊
  let Z : ℕ → Fin k → Ω → ℝ := fun n j ω ↦
    shiftedSum X (q n j) (Δ n j) ω / partialStdDev X P n
  let τ : Fin (k + 1) → ℝ≥0 := fun i ↦ Real.toNNReal (a (s₀ i))
  have ha_nonneg : ∀ i : Fin (k + 1), 0 ≤ a (s₀ i) := fun i ↦ ha.nonneg (hs₀_mem i)
  have hτ_mono : Monotone τ := fun i₁ i₂ hi ↦
    Real.toNNReal_mono (ha_mono (hs₀_mem i₁) (hs₀_mem i₂) (hs₀_strict.monotone hi))
  let W₀ := ProbabilityTheory.gluedWienerProcess
  let P₀ := ProbabilityTheory.stdWienerInfinitePi
  let ΔW : Fin k → (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun j ω₀ ↦ W₀ (τ j.succ) ω₀ - W₀ (τ j.castSucc) ω₀
  have hZ_mem : ∀ n j, MemLp (Z n j) 2 P := fun n j ↦
    memLp_div_const' (hL2.memLp_shiftedSum (q n j) (Δ n j)) (partialStdDev X P n)
  have hΔW_meas : ∀ j, AEMeasurable (ΔW j) P₀ := fun j ↦
    (ProbabilityTheory.isPreBrownianReal_gluedWienerProcess.aemeasurable _).sub
      (ProbabilityTheory.isPreBrownianReal_gluedWienerProcess.aemeasurable _)
  have hΔW_indep : ProbabilityTheory.iIndepFun ΔW P₀ :=
    ProbabilityTheory.hasIndepIncrements_gluedWienerProcess k τ hτ_mono
  have hcoord_char : ∀ (j : Fin k) (ξ : ℝ),
      Tendsto (fun n ↦ MeasureTheory.charFun (P.map (Z n j)) ξ)
        atTop (𝓝 (MeasureTheory.charFun (P₀.map (ΔW j)) ξ)) := fun j ξ ↦ by
    let vj : ℝ≥0 := τ j.succ - τ j.castSucc
    have hΔW_law : ProbabilityTheory.HasLaw (ΔW j) (ProbabilityTheory.gaussianReal 0 vj) P₀ :=
      ProbabilityTheory.hasLaw_sub_gluedWienerProcess (hτ_mono j.castSucc_le_succ)
    rw [hΔW_law.map_eq]
    have hvj_coe : (vj : ℝ) = a (s₀ j.succ) - a (s₀ j.castSucc) := by
      dsimp only [vj, τ]
      rw [NNReal.coe_sub (hτ_mono j.castSucc_le_succ),
        Real.coe_toNNReal _ (ha_nonneg j.succ), Real.coe_toNNReal _ (ha_nonneg j.castSucc)]
    have hvar_j : Tendsto (fun n ↦ shiftedVar X P (q n j) (Δ n j) / partialVar X P n)
        atTop (𝓝 (a (s₀ j.succ) - a (s₀ j.castSucc))) :=
      ha.tendsto_shiftedVar_div (hs₀_mem j.castSucc).1 (hs₀_strict j.castSucc_lt_succ).le
        (hs₀_mem j.succ).2
    rcases eq_or_lt_of_le (ha_mono (hs₀_mem j.castSucc) (hs₀_mem j.succ)
        (hs₀_strict j.castSucc_lt_succ).le) with ha_eq | ha_lt
    · rw [show vj = 0 from NNReal.coe_eq_zero.mp (by rw [hvj_coe, ha_eq, sub_self])]
      rw [ha_eq, sub_self] at hvar_j
      exact tendsto_charFun_increment_zero hcent hL2 hpos hvar_j ξ
    · have hvj_pos : 0 < (vj : ℝ) := by rw [hvj_coe]; linarith
      rw [← hvj_coe] at hvar_j
      exact tendsto_charFun_increment_pos hcent hL2 hvj_pos hvar_j
        (hwin_clt (hs₀_mem j.castSucc).1 (hs₀_strict j.castSucc_lt_succ)
          (hs₀_mem j.succ).2 ha_lt) ξ
  have hcov_zero : ∀ j₁ : Fin k, ∀ j₂ ∈ Finset.univ.erase j₁,
      Tendsto (fun n ↦ cov[Z n j₁, Z n j₂; P]) atTop (𝓝 0) := fun j₁ j₂ hj₂ ↦ by
    have hne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact ha.tendsto_covariance_increments_zero hL2 hpos
        (hs₀_mem j₁.castSucc).1 (hs₀_strict j₁.castSucc_lt_succ)
        (hs₀_strict.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        (hs₀_strict j₂.castSucc_lt_succ) (hs₀_mem j₂.succ).2
    · exact (hne rfl).elim
    · refine (ha.tendsto_covariance_increments_zero hL2 hpos
        (hs₀_mem j₂.castSucc).1 (hs₀_strict j₂.castSucc_lt_succ)
        (hs₀_strict.monotone (Fin.succ_le_castSucc_iff.mpr hgt))
        (hs₀_strict j₁.castSucc_lt_succ) (hs₀_mem j₁.succ).2).congr fun _ ↦
        ProbabilityTheory.covariance_comm _ _
  have hZ_pos : ∀ n, ProbabilityTheory.IsPosAssociated (Z n) P := fun n ↦ by
    have heq : Z n = fun j ω ↦ shiftedSum X (q n j) (Δ n j) ω * (partialStdDev X P n)⁻¹ := by
      ext j ω; exact div_eq_mul_inv _ _
    rw [heq]
    exact (hassoc.isPosAssociated_shiftedSum (q n) (Δ n)).mul_const (partialStdDev X P n)⁻¹
  have hZ_lp_dist := tendstoInDistribution_increments_toLp_of_charFun_and_cov hZ_pos hZ_mem
    hΔW_meas hΔW_indep hcoord_char hcov_zero
  let A : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ) :=
    fun z j ↦ ∑ i ∈ Finset.univ.filter (· ≤ j), z.ofLp i
  have hA_cont : Continuous A := continuous_pi fun j ↦ by fun_prop
  have hcomp := hZ_lp_dist.continuous_comp hA_cont
  have hAZ_eq : ∀ n ω, (A ∘ fun ω' ↦ WithLp.toLp 2 fun j : Fin k ↦ Z n j ω') ω =
      fun j : Fin k ↦ partialSumProcess X P n (s j) ω := fun n ω ↦ by
    ext j
    change (∑ i ∈ Finset.univ.filter (· ≤ j),
        shiftedSum X (q n i) (Δ n i) ω / partialStdDev X P n) =
      partialSumProcess X P n (s j) ω
    rw [← Finset.sum_div, partialSumProcess_eq_div]
    congr 1
    let f : Fin (k + 1) → ℝ := fun r ↦ partialSum X ⌊(n : ℝ) * s₀ r⌋₊ ω
    have hf0 : f 0 = 0 := by
      dsimp only [f, s₀]; rw [Fin.cases_zero, mul_zero, Nat.floor_zero, partialSum_zero]
    have hterm : ∀ i : Fin k, shiftedSum X (q n i) (Δ n i) ω = f i.succ - f i.castSucc :=
      fun i ↦ (partialSum_sub_partialSum X (Nat.floor_le_floor (mul_le_mul_of_nonneg_left
        (hs₀_strict i.castSucc_lt_succ).le (Nat.cast_nonneg n))) ω).symm
    simp_rw [hterm]
    simpa [f, s₀] using sum_filter_le_sub_eq hf0 j.1 j.2
  have hAW_eq : (A ∘ fun ω₀ ↦ WithLp.toLp 2 fun j : Fin k ↦ ΔW j ω₀) =ᵐ[P₀]
      fun ω₀ (j : Fin k) ↦ W₀ (Real.toNNReal (a (s j))) ω₀ := by
    filter_upwards [ProbabilityTheory.isPreBrownianReal_gluedWienerProcess.eval_zero_ae_eq_zero]
      with ω₀ hW0
    ext j
    change (∑ i ∈ Finset.univ.filter (· ≤ j), (W₀ (τ i.succ) ω₀ - W₀ (τ i.castSucc) ω₀)) =
      W₀ (Real.toNNReal (a (s j))) ω₀
    let f : Fin (k + 1) → ℝ := fun r ↦ W₀ (τ r) ω₀
    have hf0 : f 0 = 0 := by
      dsimp only [f, τ, s₀]; rw [Fin.cases_zero, ha0, Real.toNNReal_zero]; exact hW0
    simpa [f, τ, s₀] using sum_filter_le_sub_eq hf0 j.1 j.2
  exact hcomp.congr (fun n ↦ .of_forall (hAZ_eq n)) hAW_eq

end PrivateInvarianceHelpers

/-! ### 3. Finite-dimensional invariance principles for positively associated sequences -/

section InvariancePrinciples

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Minimal-hypothesis regrouped-Lindeberg invariance principle for positively associated
sequences**: if `X` is centered, square-integrable, and positively associated with eventually
positive `partialStdDev X P n` and `HasTwoIntervalVarProfile X P a`, and if every active subinterval
`0 ≤ s < t ≤ 1` with `a s < a t` admits a window block decomposition satisfying `CondHa`, `CondHab`,
and `IsRegroupedLindeberg`, then `partialSumProcess X P` converges in finite-dimensional
distributions on `[0, 1]` to a time-changed Wiener process `t ↦ W (Real.toNNReal (a t))`. -/
theorem tendstoFDDTimeChangedWiener_of_assoc_lindeberg'
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    (ha : HasTwoIntervalVarProfile X P a)
    (hwin : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 → a s < a t →
      let q := fun n : ℕ ↦ ⌊(n : ℝ) * s⌋₊
      let Δ := fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
      ∃ l m r : ℕ → ℕ,
        IsWindowBlockDecomp Δ l m r ∧ CondHa X P q Δ l m ∧
        CondHab X P q Δ l m ∧ IsRegroupedLindeberg X P q Δ l m) :
    TendstoFDDTimeChangedWiener (partialSumProcess X P) P a :=
  tendstoFDDTimeChangedWiener_of_window_clt hcent hL2 hassoc hpos ha
    fun _ _ hs hst ht hast ↦ by
      obtain ⟨l, m, r, hdecomp, hHa, hHab, hLind⟩ := hwin hs hst ht hast
      exact ((tendstoInDistribution_shiftedSum_and_maxRegroupedStdRatio_iff
        hcent hL2 hassoc hdecomp hHa hHab).mpr hLind).1

/-- **Finite-dimensional non-stationary invariance principle for positively associated sequences**
(regrouped Lindeberg form): if `X` is centered, square-integrable, and positively associated with
eventually positive `partialStdDev X P n` and `HasTwoIntervalVarProfile X P a`, and if every active
subinterval `0 ≤ s < t ≤ 1` with `a s < a t` admits a window block decomposition satisfying
`CondH0`, `CondHa`, `CondHab`, `CondHb`, and `IsRegroupedLindeberg`, then `partialSumProcess X P`
converges in finite-dimensional distributions on `[0, 1]` to `t ↦ W (Real.toNNReal (a t))`. -/
theorem tendstoFDDTimeChangedWiener_of_assoc_lindeberg
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    (ha : HasTwoIntervalVarProfile X P a)
    (hwin : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 → a s < a t →
      let q := fun n : ℕ ↦ ⌊(n : ℝ) * s⌋₊
      let Δ := fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
      ∃ l m r : ℕ → ℕ,
        IsWindowBlockDecomp Δ l m r ∧ CondH0 X P q Δ l ∧ CondHa X P q Δ l m ∧
        CondHab X P q Δ l m ∧ CondHb X P q Δ l m ∧ IsRegroupedLindeberg X P q Δ l m) :
    TendstoFDDTimeChangedWiener (partialSumProcess X P) P a :=
  tendstoFDDTimeChangedWiener_of_assoc_lindeberg' hcent hL2 hassoc hpos ha
    fun _ _ hs hst ht hast ↦
      let ⟨l, m, r, hdecomp, _, hHa, hHab, _, hLind⟩ := hwin hs hst ht hast
      ⟨l, m, r, hdecomp, hHa, hHab, hLind⟩

/-- **Lyapunov finite-dimensional non-stationary invariance principle for positively associated
sequences**: if `0 < δ`, each active coordinate `X k` (`1 ≤ k`) lies in `L^{2 + δ}(P)`, `X` is
centered and positively associated with eventually positive `partialStdDev X P n` and
`HasTwoIntervalVarProfile X P a`, and every active subinterval `0 ≤ s < t ≤ 1` with `a s < a t`
admits a window block decomposition satisfying `CondHa`, `CondHab`, and `CondHc`, then
`partialSumProcess X P` converges in finite-dimensional distributions on `[0, 1]` to
`t ↦ W (Real.toNNReal (a t))`. -/
theorem tendstoFDDTimeChangedWiener_of_assoc_lyapunov
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hLp : ∀ k, 1 ≤ k → MemLp (X k) (ENNReal.ofReal (2 + δ)) P)
    (hcent : IsCenteredSeq X P) (hassoc : IsAssociatedSeq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    (ha : HasTwoIntervalVarProfile X P a)
    (hwin : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 → a s < a t →
      let q := fun n : ℕ ↦ ⌊(n : ℝ) * s⌋₊
      let Δ := fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
      ∃ l m r : ℕ → ℕ,
        IsWindowBlockDecomp Δ l m r ∧ CondHa X P q Δ l m ∧
        CondHab X P q Δ l m ∧ CondHc X P q Δ l m δ) :
    TendstoFDDTimeChangedWiener (partialSumProcess X P) P a :=
  let hL2 : IsL2Seq X P := isL2Seq_iff.mpr fun k hk ↦
    memLp_two_of_memLp_two_add_pos' hδ (hLp k hk)
  tendstoFDDTimeChangedWiener_of_window_clt hcent hL2 hassoc hpos ha
    fun _ _ hs hst ht hast ↦ by
      obtain ⟨l, m, r, hdecomp, hHa, hHab, hHc⟩ := hwin hs hst ht hast
      exact tendstoInDistribution_shiftedSum_of_assoc_lyapunov
        hδ hLp hcent hassoc hdecomp hHa hHab hHc

end InvariancePrinciples

/-! ### 4. Uniform block-schedule and full-data corollaries -/

section UniformScheduleCorollaries

private lemma tendsto_floor_sub_atTop' {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Tendsto (fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊) atTop atTop := by
  have hdiff_pos : 0 < t - s := sub_pos.mpr hst
  refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (((M : ℝ) + 1) / (t - s))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 : (M : ℝ) + 1 < (n : ℝ) * (t - s) :=
    (div_lt_iff₀ hdiff_pos).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hfl_t : (n : ℝ) * t - 1 < (⌊(n : ℝ) * t⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) * t)]
  have hfl_s : (⌊(n : ℝ) * s⌋₊ : ℝ) ≤ (n : ℝ) * s :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hs)
  have hle_fl : ⌊(n : ℝ) * s⌋₊ ≤ ⌊(n : ℝ) * t⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left hst.le (Nat.cast_nonneg n))
  have hsub_gt : (M : ℝ) < ((⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle_fl]
    linarith
  exact ((Nat.cast_lt (α := ℝ)).mp hsub_gt).le

/-- Any positive block-length schedule `l₀ : ℕ → ℕ` (`0 < l₀ d` for `d ≥ 1`) with `l₀ d / d → 0`
induces a valid Euclidean `IsBlockDecomp l₀ (fun d ↦ d / l₀ d) (fun d ↦ d % l₀ d)`. -/
theorem isBlockDecomp_of_pos_of_tendsto_div
    {l₀ : ℕ → ℕ} (hl₀_pos : ∀ d, 1 ≤ d → 0 < l₀ d)
    (hl₀_div : Tendsto (fun d : ℕ ↦ (l₀ d : ℝ) / (d : ℝ)) atTop (𝓝 0)) :
    IsBlockDecomp l₀ (fun d ↦ d / l₀ d) (fun d ↦ d % l₀ d) := by
  rw [isBlockDecomp_iff]
  refine ⟨fun d hd ↦ ?_, ?_, hl₀_div⟩
  · have hpos := hl₀_pos d hd
    exact ⟨(Nat.div_add_mod' d (l₀ d)).symm, Nat.mod_lt d hpos⟩
  · refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
    have hε : (0 : ℝ) < (((M : ℝ) + 1))⁻¹ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((tendsto_order.mp hl₀_div).2 _ hε).and (eventually_ge_atTop 1))
    refine ⟨N, fun d hd ↦ ?_⟩
    obtain ⟨hlt, hd1⟩ := hN d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hl_pos : 0 < l₀ d := hl₀_pos d hd1
    have hmul_lt : ((M : ℝ) + 1) * (l₀ d : ℝ) < (d : ℝ) := by
      have h1 := (div_lt_iff₀ hd_pos).mp hlt
      have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      calc ((M : ℝ) + 1) * (l₀ d : ℝ)
        _ < ((M : ℝ) + 1) * ((((M : ℝ) + 1))⁻¹ * (d : ℝ)) :=
          mul_lt_mul_of_pos_left h1 hM_pos
        _ = (d : ℝ) := by field_simp [hM_pos.ne']
    have hmul_le : M * l₀ d ≤ d := by
      have hcast : ((M * l₀ d : ℕ) : ℝ) ≤ (d : ℝ) := by
        push_cast; nlinarith [(Nat.cast_nonneg (l₀ d) : (0 : ℝ) ≤ l₀ d)]
      exact (Nat.cast_le (α := ℝ)).mp hcast
    exact (Nat.le_div_iff_mul_le hl_pos).mpr hmul_le

/-- Precomposing any `IsBlockDecomp l₀ m₀ r₀` with a window-length sequence `Δ → ∞` produces a
window block decomposition `IsWindowBlockDecomp Δ (l₀ ∘ Δ) (m₀ ∘ Δ) (r₀ ∘ Δ)`. -/
theorem IsBlockDecomp.isWindowBlockDecomp_comp
    {l₀ m₀ r₀ Δ : ℕ → ℕ} (h : IsBlockDecomp l₀ m₀ r₀) (hΔ : Tendsto Δ atTop atTop) :
    IsWindowBlockDecomp Δ (fun n ↦ l₀ (Δ n)) (fun n ↦ m₀ (Δ n)) (fun n ↦ r₀ (Δ n)) := by
  obtain ⟨hdiv, hm, hl⟩ := isBlockDecomp_iff.mp h
  rw [isWindowBlockDecomp_iff]
  exact ⟨(hΔ.eventually (eventually_ge_atTop 1)).mono fun n hn ↦ hdiv (Δ n) hn,
    hm.comp hΔ, hl.comp hΔ⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Uniform-block-schedule regrouped-Lindeberg invariance principle**: if `l₀ : ℕ → ℕ` satisfies
`0 < l₀ d` (`d ≥ 1`) and `l₀ d / d → 0`, and on every active subinterval `0 ≤ s < t ≤ 1` with
`a s < a t` the induced Euclidean schedule `l n = l₀ (Δ n)`, `m n = Δ n / l₀ (Δ n)` satisfies
`CondHa`, `CondHab`, and `IsRegroupedLindeberg`, then `partialSumProcess X P` converges in
finite-dimensional distributions on `[0, 1]` to `t ↦ W (Real.toNNReal (a t))`. -/
theorem tendstoFDDTimeChangedWiener_of_assoc_uniformSchedule
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    (ha : HasTwoIntervalVarProfile X P a)
    {l₀ : ℕ → ℕ} (hl₀_pos : ∀ d, 1 ≤ d → 0 < l₀ d)
    (hl₀_div : Tendsto (fun d : ℕ ↦ (l₀ d : ℝ) / (d : ℝ)) atTop (𝓝 0))
    (hsched : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 → a s < a t →
      let q := fun n : ℕ ↦ ⌊(n : ℝ) * s⌋₊
      let Δ := fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
      let l := fun n : ℕ ↦ l₀ (Δ n)
      let m := fun n : ℕ ↦ Δ n / l₀ (Δ n)
      CondHa X P q Δ l m ∧ CondHab X P q Δ l m ∧ IsRegroupedLindeberg X P q Δ l m) :
    TendstoFDDTimeChangedWiener (partialSumProcess X P) P a :=
  let hblock := isBlockDecomp_of_pos_of_tendsto_div hl₀_pos hl₀_div
  tendstoFDDTimeChangedWiener_of_assoc_lindeberg' hcent hL2 hassoc hpos ha
    fun s t hs hst ht hast ↦ by
      obtain ⟨hHa, hHab, hLind⟩ := hsched hs hst ht hast
      let Δ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
      exact ⟨fun n ↦ l₀ (Δ n), fun n ↦ Δ n / l₀ (Δ n), fun n ↦ Δ n % l₀ (Δ n),
        hblock.isWindowBlockDecomp_comp (tendsto_floor_sub_atTop' hs hst), hHa, hHab, hLind⟩

/-- **Uniform-block-schedule regrouped-Lyapunov invariance principle**: under a fixed Euclidean
schedule `l₀ : ℕ → ℕ` (`0 < l₀ d` for `d ≥ 1` and `l₀ d / d → 0`) satisfying `CondHa`, `CondHab`,
and `CondHc` on every active subinterval `0 ≤ s < t ≤ 1` with `a s < a t`, `partialSumProcess X P`
converges in finite-dimensional distributions on `[0, 1]` to `t ↦ W (Real.toNNReal (a t))`. -/
theorem tendstoFDDTimeChangedWiener_of_assoc_lyapunov_uniformSchedule
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hLp : ∀ k, 1 ≤ k → MemLp (X k) (ENNReal.ofReal (2 + δ)) P)
    (hcent : IsCenteredSeq X P) (hassoc : IsAssociatedSeq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    (ha : HasTwoIntervalVarProfile X P a)
    {l₀ : ℕ → ℕ} (hl₀_pos : ∀ d, 1 ≤ d → 0 < l₀ d)
    (hl₀_div : Tendsto (fun d : ℕ ↦ (l₀ d : ℝ) / (d : ℝ)) atTop (𝓝 0))
    (hsched : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 → a s < a t →
      let q := fun n : ℕ ↦ ⌊(n : ℝ) * s⌋₊
      let Δ := fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
      let l := fun n : ℕ ↦ l₀ (Δ n)
      let m := fun n : ℕ ↦ Δ n / l₀ (Δ n)
      CondHa X P q Δ l m ∧ CondHab X P q Δ l m ∧ CondHc X P q Δ l m δ) :
    TendstoFDDTimeChangedWiener (partialSumProcess X P) P a :=
  let hblock := isBlockDecomp_of_pos_of_tendsto_div hl₀_pos hl₀_div
  tendstoFDDTimeChangedWiener_of_assoc_lyapunov hδ hLp hcent hassoc hpos ha
    fun s t hs hst ht hast ↦ by
      obtain ⟨hHa, hHab, hHc⟩ := hsched hs hst ht hast
      let Δ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
      exact ⟨fun n ↦ l₀ (Δ n), fun n ↦ Δ n / l₀ (Δ n), fun n ↦ Δ n % l₀ (Δ n),
        hblock.isWindowBlockDecomp_comp (tendsto_floor_sub_atTop' hs hst), hHa, hHab, hHc⟩

/-- **Uniform-block-schedule unregrouped full-data Lyapunov invariance principle**: under a fixed
Euclidean schedule `l₀ : ℕ → ℕ` (`0 < l₀ d` for `d ≥ 1` and `l₀ d / d → 0`), if every active
subinterval `0 ≤ s < t ≤ 1` with `a s < a t` satisfies `CondHa`, `CondHab`, and the unregrouped
window Lyapunov condition `simpleAssocLyapunovRatio X P (fun _ ↦ q n) l₀ δ (Δ n) → 0`, then
`partialSumProcess X P` converges in finite-dimensional distributions on `[0, 1]` to
`t ↦ W (Real.toNNReal (a t))`. -/
theorem tendstoFDDTimeChangedWiener_of_simpleAssocLyapunov_uniformSchedule
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {a : ℝ → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hLp : ∀ k, 1 ≤ k → MemLp (X k) (ENNReal.ofReal (2 + δ)) P)
    (hcent : IsCenteredSeq X P) (hassoc : IsAssociatedSeq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    (ha : HasTwoIntervalVarProfile X P a)
    {l₀ : ℕ → ℕ} (hl₀_pos : ∀ d, 1 ≤ d → 0 < l₀ d)
    (hl₀_div : Tendsto (fun d : ℕ ↦ (l₀ d : ℝ) / (d : ℝ)) atTop (𝓝 0))
    (hsched : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s < t → t ≤ 1 → a s < a t →
      let q := fun n : ℕ ↦ ⌊(n : ℝ) * s⌋₊
      let Δ := fun n : ℕ ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
      let l := fun n : ℕ ↦ l₀ (Δ n)
      let m := fun n : ℕ ↦ Δ n / l₀ (Δ n)
      CondHa X P q Δ l m ∧ CondHab X P q Δ l m ∧
        Tendsto (fun n ↦ simpleAssocLyapunovRatio X P (fun _ ↦ q n) l₀ δ (Δ n)) atTop (𝓝 0)) :
    TendstoFDDTimeChangedWiener (partialSumProcess X P) P a :=
  let hblock := isBlockDecomp_of_pos_of_tendsto_div hl₀_pos hl₀_div
  tendstoFDDTimeChangedWiener_of_assoc_lyapunov_uniformSchedule hδ hLp hcent hassoc
    hpos ha hl₀_pos hl₀_div fun s t hs hst ht hast ↦ by
  obtain ⟨hHa, hHab, hLyap⟩ := hsched hs hst ht hast
  let q : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * s⌋₊
  let Δ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * t⌋₊ - ⌊(n : ℝ) * s⌋₊
  let l : ℕ → ℕ := fun n ↦ l₀ (Δ n)
  let m : ℕ → ℕ := fun n ↦ Δ n / l₀ (Δ n)
  have hΔ : Tendsto Δ atTop atTop := tendsto_floor_sub_atTop' hs hst
  have hdecomp := hblock.isWindowBlockDecomp_comp hΔ
  refine ⟨hHa, hHab, condHc_iff.mpr ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLyap
    (.of_forall fun n ↦ mul_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg (shiftedStdDev_nonneg X P (q n) (Δ n)) _))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) ?_
  filter_upwards [hΔ.eventually (eventually_ge_atTop 1), hHa.eventually_shiftedVar_pos,
    hHa.eventually_regroupedTotalVar_pos hdecomp.eventually_l_pos] with n hd1 hs_var hτ_var
  have hs_std : 0 < movingStdDev X P (fun _ ↦ q n) (Δ n) := by
    rw [movingStdDev_def, movingVar_eq_shiftedVar]
    exact Real.sqrt_pos.mpr hs_var
  have hτ_std : 0 < regroupedTotalStdDev X P (q n) (l n) (m n) := by
    rw [regroupedTotalStdDev_def]
    exact Real.sqrt_pos.mpr hτ_var
  have ha2 := regroupedLyapunovRatio_le_mul_simpleAssocLyapunovRatio
    (p := fun _ ↦ q n) hδ hLp hblock hd1 hs_std hτ_std
  rw [regroupedLyapunovRatio_def] at ha2
  have hs_rpow : 0 < movingStdDev X P (fun _ ↦ q n) (Δ n) ^ (2 + δ) :=
    Real.rpow_pos_of_pos hs_std _
  have hτ_rpow : 0 < regroupedTotalStdDev X P (q n) (l n) (m n) ^ (2 + δ) :=
    Real.rpow_pos_of_pos hτ_std _
  have hmul := mul_le_mul_of_nonneg_left ha2 (div_nonneg hτ_rpow.le hs_rpow.le)
  have hleft : (regroupedTotalStdDev X P (q n) (l n) (m n) ^ (2 + δ) /
        movingStdDev X P (fun _ ↦ q n) (Δ n) ^ (2 + δ)) *
      ((regroupedTotalStdDev X P (q n) (l n) (m n) ^ (2 + δ))⁻¹ *
        ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, |regroupedBlock X (q n) (l n) j ω| ^ (2 + δ) ∂P) =
      (shiftedStdDev X P (q n) (Δ n) ^ (2 + δ))⁻¹ *
        ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, |regroupedBlock X (q n) (l n) j ω| ^ (2 + δ) ∂P := by
    rw [movingStdDev_eq_shiftedStdDev] at hs_rpow ⊢
    field_simp [hs_rpow.ne', hτ_rpow.ne']
  have hright : (regroupedTotalStdDev X P (q n) (l n) (m n) ^ (2 + δ) /
        movingStdDev X P (fun _ ↦ q n) (Δ n) ^ (2 + δ)) *
      ((movingStdDev X P (fun _ ↦ q n) (Δ n) ^ (2 + δ) /
          regroupedTotalStdDev X P (q n) (l n) (m n) ^ (2 + δ)) *
        simpleAssocLyapunovRatio X P (fun _ ↦ q n) l₀ δ (Δ n)) =
      simpleAssocLyapunovRatio X P (fun _ ↦ q n) l₀ δ (Δ n) := by
    field_simp [hs_rpow.ne', hτ_rpow.ne']
  dsimp only [l, m] at hleft hright ⊢
  rwa [hleft, hright] at hmul

end UniformScheduleCorollaries

/-! ### 5. Concrete instantiation on the dependent non-stationary cubic-profile witness -/

/-- **Concrete instantiation of the associated non-stationary invariance principle**: the
1-dependent, genuinely non-stationary, positively associated sequence `dependentNonStatSeq`
(`X_k(ω) = k (ω_k + ω_{k+1})`, with `cov[X_1, X_2] = 2` and `¬ IsIndepSeq`) satisfies all
hypotheses of `tendstoFDDTimeChangedWiener_of_assoc_lindeberg`, and its normalized partial-sum
process converges in finite-dimensional distributions on `[0, 1]` to a cubically time-changed
Wiener process `t ↦ W (Real.toNNReal (t ^ 3))`. -/
theorem tendstoFDDTimeChangedWiener_dependentNonStatSeq :
    TendstoFDDTimeChangedWiener
      (partialSumProcess dependentNonStatSeq dependentWitnessMeasure)
      dependentWitnessMeasure (fun t ↦ t ^ 3) := by
  obtain ⟨_, hcent, hL2, _, hassoc, _, _, _, _, _, hpos, ha, _, _, hwin⟩ :=
    dependent_nonstationary_associated_joint_witness
  refine tendstoFDDTimeChangedWiener_of_assoc_lindeberg hcent hL2 hassoc hpos ha
    fun s t hs hst ht _ ↦ ?_
  obtain ⟨_, hdec, h0, hHa, hHab, hHb, _, hLind⟩ := hwin hs hst ht
  exact ⟨_, _, _, hdec, h0, hHa, hHab, hHb, hLind⟩

end Papers.arxiv_2108_10906
