module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Çankaya, "On the estimating
   equations and objective functions for parameters of exponential power distribution:
   Application for disorder", arXiv:2102.03262 (v1), https://arxiv.org/abs/2102.03262. Original
   paper copyright (c) 2021 Mehmet Niyazi Çankaya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.InformationTheory.Entropy.QDeformed

/-!
# Jackson $q$-Derivative, Deformed $q$-Logarithm, and Tsallis $q$-Entropy

This module formalizes the $q$-deformed calculus and Tsallis $q$-entropy framework of
Mehmet Niyazi Çankaya, *On the estimating equations and objective functions for parameters of
exponential power distribution: Application for disorder* (`arXiv:2102.03262v1`, Section 2,
`\label{Tsallissection}`).

Specifically, we formalize:
1. **Partition function and negated Jackson $q$-derivative**: `partitionFun`, `negJacksonQDeriv`,
   the exact bridge `negJacksonQDeriv_eq_neg_qDeriv` to `QCalculus.qDeriv` away from $z = 0$, the
   pointwise Tsallis $q$-entropy generator identity at $z = 1$, and its Shannon limit as $q \to 1$.
2. **Real-valued deformed $q$-logarithm**: `realQLog`, bridges `coe_realQLog_eq_qLog` and
   `realQLog_eq_toReal_qLog` to `InformationTheory.qLog`, continuity `tendsto_realQLog_one` at
   $q = 1$, derivative `hasDerivAt_realQLog` ($u^{-q}$ for all $q \in \mathbb{R}$ and $u > 0$),
   strict monotonicity on $(0, \infty)$, and strict concavity on $(0, \infty)$ for $q > 0$.
3. **Pointwise and finite-sample Tsallis $q$-entropy identities**: both unnormalized and
   probability-normalized forms, an exact `iff` characterization of the normalization step
   $\sum_i p_i = 1$, and bridges to `InformationTheory.tsallisEntropy`.

## Main declarations

* `Papers.«arxiv-2102.03262».partitionFun`, `Papers.«arxiv-2102.03262».negJacksonQDeriv`,
  `Papers.«arxiv-2102.03262».negJacksonQDeriv_eq_neg_qDeriv`,
  `Papers.«arxiv-2102.03262».negJacksonQDeriv_partitionFun_one`,
  `Papers.«arxiv-2102.03262».tendsto_negJacksonQDeriv_partitionFun_one`.
* `Papers.«arxiv-2102.03262».realQLog`, `Papers.«arxiv-2102.03262».coe_realQLog_eq_qLog`,
  `Papers.«arxiv-2102.03262».realQLog_eq_toReal_qLog`,
  `Papers.«arxiv-2102.03262».tendsto_realQLog_one`,
  `Papers.«arxiv-2102.03262».continuousAt_realQLog_one`,
  `Papers.«arxiv-2102.03262».hasDerivAt_realQLog`, `Papers.«arxiv-2102.03262».deriv_realQLog`,
  `Papers.«arxiv-2102.03262».strictMonoOn_realQLog`,
  `Papers.«arxiv-2102.03262».strictConcaveOn_realQLog`,
  `Papers.«arxiv-2102.03262».concaveOn_realQLog`.
* `Papers.«arxiv-2102.03262».neg_sub_rpow_div_one_sub_eq_neg_rpow_mul_realQLog`,
  `Papers.«arxiv-2102.03262».mul_realQLog_eq_rpow_two_sub_div`,
  `Papers.«arxiv-2102.03262».neg_sum_sub_rpow_div_one_sub_eq_neg_sum_rpow_mul_realQLog`,
  `Papers.«arxiv-2102.03262».neg_sum_sub_rpow_div_one_sub_eq_iff_sum_eq_one`,
  `Papers.«arxiv-2102.03262».neg_sum_sub_rpow_div_one_sub_eq_tsallisEntropy`,
  `Papers.«arxiv-2102.03262».neg_sum_rpow_mul_realQLog_eq_tsallisEntropy`.

## Source correspondence

All references are to `EEq.tex` (`arXiv:2102.03262v1`):
* Section 2 (`\label{Tsallissection}`):
  - `\label{partitonf}`: `partitionFun`, `partitionFun_def`, `partitionFun_apply`,
    `partitionFun_mul`.
  - `\label{Jacksonq}`: `negJacksonQDeriv`, `negJacksonQDeriv_def`, `negJacksonQDeriv_apply`,
    `negJacksonQDeriv_eq_neg_qDeriv`.
  - `\label{1qz}`: `negJacksonQDeriv_partitionFun_one`,
    `negJacksonQDeriv_partitionFun_one_eq_neg_rpow_mul_realQLog`,
    `tendsto_negJacksonQDeriv_partitionFun_one`.
  - `\label{Tsallisq}` (and Appendix B `\label{proofofFisher}` escort $q$-logarithm identity):
    `realQLog`, `coe_realQLog_eq_qLog`, `tendsto_realQLog_one`, `hasDerivAt_realQLog`,
    `strictConcaveOn_realQLog`, `neg_sub_rpow_div_one_sub_eq_neg_rpow_mul_realQLog`,
    `mul_realQLog_eq_rpow_two_sub_div`,
    `neg_sum_sub_rpow_div_one_sub_eq_neg_sum_rpow_mul_realQLog`,
    `neg_sum_sub_rpow_div_one_sub_eq_of_sum_eq_one`,
    `neg_sum_sub_rpow_div_one_sub_eq_iff_sum_eq_one`,
    `neg_sum_sub_rpow_div_one_sub_eq_tsallisEntropy`,
    `neg_sum_rpow_mul_realQLog_eq_tsallisEntropy`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal Topology
open Filter Finset ProbabilityTheory Set

namespace Papers.arxiv_2102_03262

/-! ### 1. Partition function and negated Jackson $q$-derivative -/

section PartitionAndQDeriv

/-- The real power partition function $g(u, z) = u^z$, evaluated in parametric models at a density
or probability value $u = f(x; \theta)$ and real exponent $z \in \mathbb{R}$. -/
noncomputable def partitionFun (u z : ℝ) : ℝ := u ^ z

/-- Definitional unfolding of `partitionFun`. -/
theorem partitionFun_def : partitionFun = fun u z : ℝ ↦ u ^ z := by rfl

@[simp, grind =]
theorem partitionFun_apply (u z : ℝ) : partitionFun u z = u ^ z := by rfl

/-- Nonnegativity of `partitionFun u z` for $u \ge 0$. -/
theorem partitionFun_nonneg {u : ℝ} (hu : 0 ≤ u) (z : ℝ) : 0 ≤ partitionFun u z :=
  Real.rpow_nonneg hu z

/-- Strict positivity of `partitionFun u z` for $u > 0$. -/
theorem partitionFun_pos {u : ℝ} (hu : 0 < u) (z : ℝ) : 0 < partitionFun u z :=
  Real.rpow_pos_of_pos hu z

/-- Multiplicative exponent law $g(u, z_1 z_2) = g(u, z_1)^{z_2}$ for $u \ge 0$. -/
theorem partitionFun_mul {u : ℝ} (hu : 0 ≤ u) (z₁ z₂ : ℝ) :
    partitionFun u (z₁ * z₂) = (partitionFun u z₁) ^ z₂ := by
  rw [partitionFun_apply, partitionFun_apply, Real.rpow_mul hu]

/-- The negated Jackson $q$-difference operator
$D_z^q g(z) = -\frac{g(z) - g(qz)}{(1 - q)z}$ used as the entropy generator in Tsallis
thermostatistics. -/
noncomputable def negJacksonQDeriv (q : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(g z - g (q * z)) / ((1 - q) * z)

/-- Definitional unfolding of `negJacksonQDeriv`. -/
theorem negJacksonQDeriv_def (q : ℝ) (g : ℝ → ℝ) :
    negJacksonQDeriv q g = fun z ↦ -(g z - g (q * z)) / ((1 - q) * z) := by rfl

theorem negJacksonQDeriv_apply (q : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    negJacksonQDeriv q g z = -(g z - g (q * z)) / ((1 - q) * z) := by rfl

@[simp, grind =]
theorem negJacksonQDeriv_zero (q : ℝ) (g : ℝ → ℝ) : negJacksonQDeriv q g 0 = 0 := by
  simp [negJacksonQDeriv_apply]

@[simp, grind =]
theorem negJacksonQDeriv_one (g : ℝ → ℝ) (z : ℝ) : negJacksonQDeriv 1 g z = 0 := by
  simp [negJacksonQDeriv_apply]

@[simp]
theorem negJacksonQDeriv_const (q c z : ℝ) : negJacksonQDeriv q (fun _ ↦ c) z = 0 := by
  simp [negJacksonQDeriv_apply]

/-- Away from $z = 0$, `negJacksonQDeriv q g z` is the exact negation of Jackson's standard
$q$-derivative `QCalculus.qDeriv q g z`. -/
theorem negJacksonQDeriv_eq_neg_qDeriv (q : ℝ) (g : ℝ → ℝ) {z : ℝ} (hz : z ≠ 0) :
    negJacksonQDeriv q g z = -QCalculus.qDeriv q g z := by
  rw [negJacksonQDeriv_apply, QCalculus.qDeriv_of_ne_zero hz, neg_div]

/-- At $z = 1$, `negJacksonQDeriv q g 1` equals `-QCalculus.qDeriv q g 1`. -/
theorem negJacksonQDeriv_eq_neg_qDeriv_one (q : ℝ) (g : ℝ → ℝ) :
    negJacksonQDeriv q g 1 = -QCalculus.qDeriv q g 1 :=
  negJacksonQDeriv_eq_neg_qDeriv q g one_ne_zero

/-- Pointwise Tsallis $q$-entropy generator identity: evaluating `negJacksonQDeriv q` on
`partitionFun u` at $z = 1$ yields $-(u - u^q) / (1 - q)$. -/
@[simp, grind =]
theorem negJacksonQDeriv_partitionFun_one (q u : ℝ) :
    negJacksonQDeriv q (partitionFun u) 1 = -(u - u ^ q) / (1 - q) := by
  simp [negJacksonQDeriv_apply]

/-- Scaling form of `negJacksonQDeriv` on `partitionFun u` at any $z \in \mathbb{R}$ when $u \ge 0$:
$D_z^q (u^z) = -(u^z - (u^z)^q) / ((1 - q) z)$. -/
theorem negJacksonQDeriv_partitionFun {q u : ℝ} (hu : 0 ≤ u) (z : ℝ) :
    negJacksonQDeriv q (partitionFun u) z = -(u ^ z - (u ^ z) ^ q) / ((1 - q) * z) := by
  rw [negJacksonQDeriv_apply, partitionFun_apply, partitionFun_apply, mul_comm q z,
    Real.rpow_mul hu]

/-- As $q \to 1$ ($q \ne 1$), the pointwise Tsallis entropy generator
`negJacksonQDeriv q (partitionFun u) 1` converges to the Shannon entropy integrand $-u \log u$ for
every $u \ge 0$. -/
theorem tendsto_negJacksonQDeriv_partitionFun_one {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun q : ℝ ↦ negJacksonQDeriv q (partitionFun u) 1)
      (𝓝[≠] 1) (𝓝 (-u * Real.log u)) := by
  have hderiv : HasDerivAt (fun q : ℝ ↦ u ^ q) (u * Real.log u) 1 := by
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp only [zero_mul]
      refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds zero_lt_one] with q hq
      exact Real.zero_rpow (ne_of_gt hq)
    · simpa [Real.rpow_one] using (Real.hasStrictDerivAt_const_rpow hpos 1).hasDerivAt
  have hlim : Tendsto (fun q : ℝ ↦ -slope (fun r : ℝ ↦ u ^ r) 1 q)
      (𝓝[≠] 1) (𝓝 (-(u * Real.log u))) := hderiv.tendsto_slope.neg
  rw [neg_mul]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  rw [negJacksonQDeriv_partitionFun_one, slope_def_field, Real.rpow_one]
  field_simp [h1q, hq1]
  ring

end PartitionAndQDeriv

/-! ### 2. Real-valued deformed $q$-logarithm and analytic properties -/

section RealQLog

/-- The real-valued deformed $q$-logarithm $\log_q(u)$, equal to $\log u$ at $q = 1$ and
$(u^{1 - q} - 1) / (1 - q)$ for $q \ne 1$. -/
noncomputable def realQLog (q u : ℝ) : ℝ :=
  if q = 1 then Real.log u else (u ^ (1 - q) - 1) / (1 - q)

/-- Definitional unfolding of `realQLog`. -/
theorem realQLog_def (q u : ℝ) :
    realQLog q u = if q = 1 then Real.log u else (u ^ (1 - q) - 1) / (1 - q) := by rfl

@[simp, grind =]
theorem realQLog_one (u : ℝ) : realQLog 1 u = Real.log u := by
  simp [realQLog_def]

@[simp, grind =]
theorem realQLog_of_ne_one {q : ℝ} (hq : q ≠ 1) (u : ℝ) :
    realQLog q u = (u ^ (1 - q) - 1) / (1 - q) := by
  simp [realQLog_def, hq]

@[simp, grind =]
theorem realQLog_one_right (q : ℝ) : realQLog q 1 = 0 := by
  by_cases hq : q = 1 <;> simp [realQLog_def, hq]

/-- At order $q = 0$, the deformed $q$-logarithm reduces to the affine function $u - 1$. -/
@[grind =]
theorem realQLog_zero (u : ℝ) : realQLog 0 u = u - 1 := by
  rw [realQLog_of_ne_one zero_ne_one]
  simp

/-- Bridge from `realQLog` to the extended-real `InformationTheory.qLog` for all $q \in \mathbb{R}$
and $u > 0$. -/
theorem coe_realQLog_eq_qLog (q : ℝ) {u : ℝ} (hu : 0 < u) :
    (realQLog q u : EReal) = InformationTheory.qLog q (ENNReal.ofReal u) := by
  by_cases hq : q = 1
  · subst hq
    rw [realQLog_one, InformationTheory.qLog_one, ENNReal.log_ofReal_of_pos hu]
  · rw [realQLog_of_ne_one hq, InformationTheory.qLog_ofReal_of_pos hq hu]

/-- Real-projection bridge `realQLog q u = (InformationTheory.qLog q (ENNReal.ofReal u)).toReal`
for all $q \in \mathbb{R}$ and $u > 0$. -/
theorem realQLog_eq_toReal_qLog (q : ℝ) {u : ℝ} (hu : 0 < u) :
    realQLog q u = (InformationTheory.qLog q (ENNReal.ofReal u)).toReal := by
  rw [← coe_realQLog_eq_qLog q hu, EReal.toReal_coe]

/-- Continuity limit $\lim_{q \to 1} \log_q(u) = \log u$ on the full neighborhood filter `𝓝 1` for
every $u > 0$. -/
theorem tendsto_realQLog_one {u : ℝ} (hu : 0 < u) :
    Tendsto (fun q : ℝ ↦ realQLog q u) (𝓝 1) (𝓝 (Real.log u)) := by
  have hinner : HasDerivAt (fun q : ℝ ↦ 1 - q) (0 - 1) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
  have houter : HasDerivAt (fun t : ℝ ↦ u ^ t) (u ^ (1 - (1 : ℝ)) * Real.log u) (1 - 1) :=
    (Real.hasStrictDerivAt_const_rpow hu (1 - 1)).hasDerivAt
  have hcomp : HasDerivAt (fun q : ℝ ↦ u ^ (1 - q)) (-Real.log u) 1 := by
    have hc := HasDerivAt.comp (1 : ℝ) houter hinner
    have heq : (u ^ (1 - (1 : ℝ)) * Real.log u) * (0 - 1) = -Real.log u := by
      rw [sub_self, Real.rpow_zero]
      ring
    exact heq ▸ hc
  have hwithin : ContinuousWithinAt (fun q : ℝ ↦ realQLog q u) {1}ᶜ 1 := by
    rw [ContinuousWithinAt, realQLog_one]
    have hlim := hcomp.tendsto_slope.neg
    rw [neg_neg] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    rw [realQLog_of_ne_one hq, slope_def_field, sub_self, Real.rpow_zero]
    field_simp [h1q, hq1]
    ring
  simpa [ContinuousAt, realQLog_one] using continuousWithinAt_compl_self.mp hwithin

/-- For every $u > 0$, $q \mapsto \mathrm{realQLog}\, q\, u$ is continuous at $q = 1$. -/
theorem continuousAt_realQLog_one {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun q : ℝ ↦ realQLog q u) 1 := by
  rw [ContinuousAt, realQLog_one]
  exact tendsto_realQLog_one hu

/-- For every $q \in \mathbb{R}$ and $u > 0$, `realQLog q` has derivative $u^{-q}$ at $u$. -/
theorem hasDerivAt_realQLog (q : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (realQLog q) (u ^ (-q)) u := by
  by_cases hq : q = 1
  · subst hq
    rw [show realQLog 1 = Real.log from funext realQLog_one, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hu.ne'
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    have hfn : realQLog q = fun v : ℝ ↦ (v ^ (1 - q) - 1) / (1 - q) :=
      funext (realQLog_of_ne_one hq)
    rw [hfn]
    have hd := ((Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl hu.ne')).sub_const 1).div_const
      (1 - q)
    convert hd using 1
    rw [show (1 : ℝ) - q - 1 = -q by ring, mul_div_cancel_left₀ _ h1q]

/-- Differentiability of `realQLog q` at every $u > 0$, for all $q \in \mathbb{R}$. -/
theorem differentiableAt_realQLog (q : ℝ) {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ (realQLog q) u :=
  (hasDerivAt_realQLog q hu).differentiableAt

/-- Explicit derivative formula $\frac{\mathrm{d}}{\mathrm{d}u} \log_q(u) = u^{-q}$ for all
$q \in \mathbb{R}$ and $u > 0$. -/
theorem deriv_realQLog (q : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (realQLog q) u = u ^ (-q) :=
  (hasDerivAt_realQLog q hu).deriv

/-- For every $q \in \mathbb{R}$, `realQLog q` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_realQLog (q : ℝ) : StrictMonoOn (realQLog q) (Set.Ioi (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ fun u hu ↦ ?_
  · exact fun u hu ↦ (differentiableAt_realQLog q hu).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hu
    rw [deriv_realQLog q hu]
    exact Real.rpow_pos_of_pos hu (-q)

/-- For every positive order $q > 0$, the deformed $q$-logarithm `realQLog q` is strictly concave
on $(0, \infty)$. -/
theorem strictConcaveOn_realQLog {q : ℝ} (hq : 0 < q) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (realQLog q) := by
  have hanti : StrictAntiOn (deriv (realQLog q)) (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    rw [deriv_realQLog q hx_pos, deriv_realQLog q hy_pos, Real.rpow_neg hx_pos.le,
      Real.rpow_neg hy_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx_pos q) (Real.rpow_lt_rpow hx_pos.le hxy hq)
  exact hanti.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ))
    fun u hu ↦ (differentiableAt_realQLog q hu).continuousAt.continuousWithinAt

/-- For every nonnegative order $q \ge 0$, `realQLog q` is concave on $(0, \infty)$. -/
theorem concaveOn_realQLog {q : ℝ} (hq : 0 ≤ q) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (realQLog q) := by
  rcases eq_or_lt_of_le hq with rfl | hpos
  · rw [show realQLog 0 = fun u : ℝ ↦ u - 1 from funext realQLog_zero]
    exact (concaveOn_id (convex_Ioi (0 : ℝ))).sub (convexOn_const 1 (convex_Ioi (0 : ℝ)))
  · exact (strictConcaveOn_realQLog hpos).concaveOn

end RealQLog

/-! ### 3. Pointwise and finite-sample Tsallis $q$-entropy identities -/

section TsallisIdentities

/-- Pointwise Tsallis $q$-entropy identity: for $q \ne 1$ and $u > 0$,
$-(u - u^q) / (1 - q) = -u^q \log_q(u)$. -/
theorem neg_sub_rpow_div_one_sub_eq_neg_rpow_mul_realQLog {q u : ℝ} (hq : q ≠ 1) (hu : 0 < u) :
    -(u - u ^ q) / (1 - q) = -u ^ q * realQLog q u := by
  rw [realQLog_of_ne_one hq, neg_mul, mul_div_assoc', mul_sub, mul_one, ← Real.rpow_add hu,
    show q + (1 - q) = 1 by ring, Real.rpow_one, neg_div]

/-- Pointwise identity linking `negJacksonQDeriv q (partitionFun u) 1` directly to
$-u^q \log_q(u)$ for $q \ne 1$ and $u > 0$. -/
theorem negJacksonQDeriv_partitionFun_one_eq_neg_rpow_mul_realQLog {q u : ℝ} (hq : q ≠ 1)
    (hu : 0 < u) :
    negJacksonQDeriv q (partitionFun u) 1 = -u ^ q * realQLog q u := by
  rw [negJacksonQDeriv_partitionFun_one, neg_sub_rpow_div_one_sub_eq_neg_rpow_mul_realQLog hq hu]

/-- Alternative escort $q$-logarithm identity $u \log_q(u) = (u^{2 - q} - u) / (1 - q)$ for
$q \ne 1$ and $u > 0$. -/
theorem mul_realQLog_eq_rpow_two_sub_div {q u : ℝ} (hq : q ≠ 1) (hu : 0 < u) :
    u * realQLog q u = (u ^ (2 - q) - u) / (1 - q) := by
  rw [realQLog_of_ne_one hq, mul_div_assoc', mul_sub, mul_one]
  congr 2
  conv_lhs => lhs; rw [← Real.rpow_one u]
  rw [← Real.rpow_add hu, show (1 : ℝ) + (1 - q) = 2 - q by ring]

/-- Dual-order pointwise identity $-(u - u^q) / (1 - q) = -u \log_{2 - q}(u)$ for $q \ne 1$ and
$u > 0$. -/
theorem neg_sub_rpow_div_one_sub_eq_neg_mul_realQLog_two_sub {q u : ℝ} (hq : q ≠ 1) (hu : 0 < u) :
    -(u - u ^ q) / (1 - q) = -u * realQLog (2 - q) u := by
  have h2q : 2 - q ≠ 1 := fun h ↦ hq (by linarith)
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  rw [neg_mul, mul_realQLog_eq_rpow_two_sub_div h2q hu, show 2 - (2 - q) = q by ring,
    show 1 - (2 - q) = q - 1 by ring]
  field_simp [h1q, hq1]
  ring

/-- Finite-sample Tsallis $q$-entropy identity without probability normalization: for any finite
index type $\iota$, $q \ne 1$, and strictly positive values $p_i > 0$,
$-\sum_i (p_i - p_i^q) / (1 - q) = -\sum_i p_i^q \log_q(p_i)$. -/
theorem neg_sum_sub_rpow_div_one_sub_eq_neg_sum_rpow_mul_realQLog {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : q ≠ 1) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    -∑ i : ι, (p i - (p i) ^ q) / (1 - q) = -∑ i : ι, (p i) ^ q * realQLog q (p i) := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_div, neg_sub_rpow_div_one_sub_eq_neg_rpow_mul_realQLog hq (hp i), neg_mul]

/-- Under probability normalization $\sum_i p_i = 1$, the finite-sample Tsallis sum simplifies to
$-(1 - \sum_i p_i^q) / (1 - q)$. -/
theorem neg_sum_sub_rpow_div_one_sub_eq_of_sum_eq_one {ι : Type*} [Fintype ι]
    (q : ℝ) {p : ι → ℝ} (hsum : ∑ i : ι, p i = 1) :
    -∑ i : ι, (p i - (p i) ^ q) / (1 - q) = -(1 - ∑ i : ι, (p i) ^ q) / (1 - q) := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, neg_div]

/-- Exact normalization characterization for $q \ne 1$: the identity
$-\sum_i (p_i - p_i^q) / (1 - q) = -(1 - \sum_i p_i^q) / (1 - q)$ holds if and only if
$\sum_i p_i = 1$. -/
theorem neg_sum_sub_rpow_div_one_sub_eq_iff_sum_eq_one {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : q ≠ 1) (p : ι → ℝ) :
    (-∑ i : ι, (p i - (p i) ^ q) / (1 - q) = -(1 - ∑ i : ι, (p i) ^ q) / (1 - q)) ↔
      ∑ i : ι, p i = 1 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← neg_div, div_left_inj₀ h1q, neg_inj]
  exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]⟩

/-- For $q \ne 1$, the normalized Tsallis expression $-(1 - \sum_i p_i^q) / (1 - q)$ coincides
with `InformationTheory.tsallisEntropy q p`. -/
theorem neg_one_sub_sum_rpow_div_one_sub_eq_tsallisEntropy {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : q ≠ 1) (p : ι → ℝ) :
    -(1 - ∑ i : ι, (p i) ^ q) / (1 - q) = InformationTheory.tsallisEntropy q p := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  rw [InformationTheory.tsallisEntropy_of_ne_one hq]
  field_simp [h1q, hq1]
  ring

/-- Bridge from the normalized Tsallis sum $-\sum_i (p_i - p_i^q) / (1 - q)$ to
`InformationTheory.tsallisEntropy q p` for $q \ne 1$ and $\sum_i p_i = 1$. -/
theorem neg_sum_sub_rpow_div_one_sub_eq_tsallisEntropy {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : q ≠ 1) {p : ι → ℝ} (hsum : ∑ i : ι, p i = 1) :
    -∑ i : ι, (p i - (p i) ^ q) / (1 - q) = InformationTheory.tsallisEntropy q p := by
  rw [neg_sum_sub_rpow_div_one_sub_eq_of_sum_eq_one q hsum,
    neg_one_sub_sum_rpow_div_one_sub_eq_tsallisEntropy hq p]

/-- Unified $q$-logarithmic bridge: for any finite probability distribution `p` (`IsProbDist p`)
and any real order $q \in \mathbb{R}$ (including $q = 1$) under $q > 0$ or full support
$\forall i, p_i > 0$, $-\sum_i p_i^q \log_q(p_i) = H_q(p)$. -/
theorem neg_sum_rpow_mul_realQLog_eq_tsallisEntropy {ι : Type*} [Fintype ι]
    {q : ℝ} {p : ι → ℝ} (hp : IsProbDist p) (hq : 0 < q ∨ ∀ i, 0 < p i) :
    -∑ i : ι, (p i) ^ q * realQLog q (p i) = InformationTheory.tsallisEntropy q p := by
  rw [InformationTheory.tsallisEntropy_eq_neg_sum_rpow_qLog hp hq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hp.nonneg i) with hi0 | hipos
  · have hq0 : q ≠ 0 := by
      rcases hq with hqp | hpos
      · exact hqp.ne'
      · exact absurd hi0.symm (hpos i).ne'
    simp [← hi0, Real.zero_rpow hq0]
  · rw [realQLog_eq_toReal_qLog q hipos]

end TsallisIdentities

end Papers.arxiv_2102_03262
