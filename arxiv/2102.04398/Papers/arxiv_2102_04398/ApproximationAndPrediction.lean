module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sathish Kumar, Prashant Kumar, P.
   Devaraj, "Approximation of discontinuous functions by Kantorovich exponential sampling
   series", arXiv:2102.04398 (v1), https://arxiv.org/abs/2102.04398. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04398.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degree of Approximation, Uniform Convergence, and Linear Prediction

This module formalizes the logarithmic modulus of continuity, quantitative degree-of-approximation
bounds, uniform convergence on bounded log-uniformly continuous signals, a counterexample showing
failure of uniform convergence on general bounded continuous signals on $\mathbb{R}^+$, and causal
linear prediction from past local averages for the Kantorovich exponential sampling series under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_04398.IsLogUniformContinuous`,
  `Papers.arxiv_2102_04398.IsBoundedLogUniformCont`,
  `Papers.arxiv_2102_04398.IsBoundedContOnPos`: log-uniformly continuous functions on
  $\mathbb{R}^+ = (0, \infty)$, the space $\mathcal{C}(\mathbb{R}^+)$ of bounded log-uniformly
  continuous functions, and the space $C(\mathbb{R}^+)$ of bounded continuous functions on
  $\mathbb{R}^+$, together with the inclusions
  $\mathcal{C}(\mathbb{R}^+) \subseteq C(\mathbb{R}^+) \subseteq L^\infty(\mathbb{R}^+)$.
* `Papers.arxiv_2102_04398.logModulusOfContinuity`: the logarithmic modulus of continuity
  $\omega(f, \delta) = \sup \{|f(s) - f(t)| : s, t > 0,\; |\log s - \log t| \le \delta\}$, along
  with `tendsto_logModulusOfContinuity_nhdsGT_zero_iff` and
  `abs_sub_le_logModulusOfContinuity_mul`.
* `Papers.arxiv_2102_04398.abs_kantorovichExpSeries_sub_le_of_two_le`,
  `Papers.arxiv_2102_04398.exists_pos_abs_kantorovichExpSeries_sub_le`: quantitative rate of
  approximation for $f \in \mathcal{C}(\mathbb{R}^+)$ when $M_\nu(\chi) < \infty$ with
  $0 < \nu < 1$.
* `Papers.arxiv_2102_04398.tendsto_supNormPos_sub_kantorovichExpSeries`: uniform convergence
  $\lim_{w \to \infty} \|f - I_w^\chi f\|_\infty = 0$ on $\mathcal{C}(\mathbb{R}^+)$.
* `Papers.arxiv_2102_04398.isBoundedContOnPos_sin`,
  `Papers.arxiv_2102_04398.logModulusOfContinuity_sin`,
  `Papers.arxiv_2102_04398.tendsto_kantorovichExpSeries_sin_atTop`,
  `Papers.arxiv_2102_04398.one_le_supNormPos_sin_sub_kantorovichExpSeries`,
  `Papers.arxiv_2102_04398.not_tendsto_supNormPos_sin_sub_kantorovichExpSeries`: proof that
  $x \mapsto \sin x$ belongs to $C(\mathbb{R}^+) \setminus \mathcal{C}(\mathbb{R}^+)$ with
  $\omega(\sin, \delta) = 2$ for every $\delta > 0$, satisfies $\lim_{x \to \infty}
  (I_w^\chi \sin)(x) = 0$ for every exponential sampling kernel $\chi$ and $w > 0$, and hence has
  $\|\sin - I_w^\chi \sin\|_\infty \ge 1$ for all $w > 0$.
* `Papers.arxiv_2102_04398.kantorovichExpSeries_eq_tsum_lt_of_tsupport_subset_Ioi_one`,
  `kantorovichExpSeries_eq_tsum_le_floor_sub_one_of_tsupport_subset_Ioi_exp_one`,
  `Papers.arxiv_2102_04398.kantorovichExpSeries_congr_Ioo_of_tsupport_subset_Ioi_one`,
  `Papers.arxiv_2102_04398.kantorovichExpSeries_congr_Ioo_of_tsupport_subset_Ioi_exp_one`,
  `Papers.arxiv_2102_04398.exists_finset_kantorovichExpSeries_of_hasCompactSupport`: causal
  linear prediction representations of $(I_w^\chi f)(t)$ from past local averages when
  $\mathrm{supp}\,\chi \subseteq (1, \infty)$ or $\mathrm{supp}\,\chi \subseteq (e, \infty)$.

## Source correspondence

* Section 2 (`Kantorovich_Sampling.tex`, lines 168–170): uniform
  convergence clause in ``.
* Section 3 (`Kantorovich_Sampling.tex`, lines 383–434):
  $\mathcal{C}(\mathbb{R}^+)$, $C(\mathbb{R}^+)$, $\omega(f, \delta)$, properties (a) and (b),
  and quantitative approximation theorem ``.
* Section 4 (`Kantorovich_Sampling.tex`, lines 437–464): linear
  prediction theorem for kernels supported in $(1, \infty)$ and $(e, \infty)$.

## Formalization Notes

* In Section 2 (``, lines 168–170, recalled from `[SKB]`), uniform convergence
  $\lim_{w \to \infty} \|f - I_w^\chi f\|_\infty = 0$ is stated for $f \in C(\mathbb{R}^+)$, where
  Section 3 (line 385) defines $C(\mathbb{R}^+)$ as the space of all bounded continuous functions
  on $\mathbb{R}^+$ and $\mathcal{C}(\mathbb{R}^+)$ as the subspace of bounded log-uniformly
  continuous functions. Likewise, Section 3 (lines 385–389) states property (a)
  ($\omega(f, \delta) \to 0$ as $\delta \to 0$) after introducing $f \in C(\mathbb{R}^+)$. In
  fact, $\omega(f, \delta) \to 0$ as $\delta \to 0^+$ holds for bounded $f$ if and only if $f$ is
  log-uniformly continuous (`tendsto_logModulusOfContinuity_nhdsGT_zero_iff`), and $f(x) = \sin x$
  belongs to $C(\mathbb{R}^+)$ (`isBoundedContOnPos_sin`) yet satisfies $\omega(\sin, \delta) = 2$
  for all $\delta > 0$ (`logModulusOfContinuity_sin`) and
  $\|\sin - I_w^\chi \sin\|_\infty \ge 1$ for every kernel $\chi$ and every $w > 0$
  (`one_le_supNormPos_sin_sub_kantorovichExpSeries`). The sharp uniform convergence statement holds
  on $\mathcal{C}(\mathbb{R}^+)$ (`tendsto_supNormPos_sub_kantorovichExpSeries`), matching `[SKB]`.
* In the proof of `` (line 415), the integrand inside $I_1'$ is written
  $|u - w \log t|^\nu$, which is a typographical slip for $|u - \log t|^\nu$ as written on lines
  414 and 420; line 418 also writes $m_0(\chi)$ for $M_0(\chi)$. The statement of ``
  itself is unaffected and holds for all $w \ge 2$ (`abs_kantorovichExpSeries_sub_le_of_two_le`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2102_04398

/-! ### Log-uniformly continuous functions and function-space inclusions -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is log-uniformly continuous on
$\mathbb{R}^+ = (0, \infty)$ if for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$|f(s) - f(t)| < \varepsilon$ whenever $s, t > 0$ satisfy $|\log s - \log t| < \delta$. -/
def IsLogUniformContinuous (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ s > 0, ∀ t > 0, |Real.log s - Real.log t| < δ → |f s - f t| < ε

/-- Unfolding lemma for `IsLogUniformContinuous`. -/
theorem isLogUniformContinuous_def (f : ℝ → ℝ) :
    IsLogUniformContinuous f =
      (∀ ε > 0, ∃ δ > 0, ∀ s > 0, ∀ t > 0, |Real.log s - Real.log t| < δ → |f s - f t| < ε) := by
  rfl

/-- Equivalence form of `IsLogUniformContinuous`. -/
theorem isLogUniformContinuous_iff {f : ℝ → ℝ} :
    IsLogUniformContinuous f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ s > 0, ∀ t > 0, |Real.log s - Real.log t| < δ → |f s - f t| < ε := by
  rfl

/-- Log-uniform continuity of $f$ on $(0, \infty)$ is equivalent to classical uniform continuity of
$u \mapsto f(e^u)$ on $\mathbb{R}$. -/
theorem isLogUniformContinuous_iff_uniformContinuous_comp_exp {f : ℝ → ℝ} :
    IsLogUniformContinuous f ↔ UniformContinuous (fun u : ℝ ↦ f (Real.exp u)) := by
  rw [isLogUniformContinuous_iff, Metric.uniformContinuous_iff]
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun a b hab ↦ ?_⟩
    rw [Real.dist_eq] at hab ⊢
    refine h (Real.exp a) (Real.exp_pos a) (Real.exp b) (Real.exp_pos b) ?_
    simpa [Real.log_exp] using hab
  · intro hf ε hε
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
    have hdist := h (a := Real.log s) (b := Real.log t) (by rwa [Real.dist_eq])
    rwa [Real.dist_eq, Real.exp_log hs, Real.exp_log ht] at hdist

/-- Every log-uniformly continuous function on $(0, \infty)$ is continuous on $(0, \infty)$. -/
theorem IsLogUniformContinuous.continuousOn {f : ℝ → ℝ} (hf : IsLogUniformContinuous f) :
    ContinuousOn f (Ioi 0) := by
  have huc : Continuous (fun u : ℝ ↦ f (Real.exp u)) :=
    (isLogUniformContinuous_iff_uniformContinuous_comp_exp.mp hf).continuous
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono fun x hx ↦ hx.ne'
  exact (huc.comp_continuousOn hlog).congr fun x hx ↦ by simp [Real.exp_log hx]

/-- Membership in the space $\mathcal{C}(\mathbb{R}^+)$ of bounded log-uniformly continuous
functions on $(0, \infty)$. -/
def IsBoundedLogUniformCont (f : ℝ → ℝ) : Prop :=
  IsBoundedOnPos f ∧ IsLogUniformContinuous f

/-- Unfolding lemma for `IsBoundedLogUniformCont`. -/
theorem isBoundedLogUniformCont_def (f : ℝ → ℝ) :
    IsBoundedLogUniformCont f = (IsBoundedOnPos f ∧ IsLogUniformContinuous f) := by rfl

/-- Equivalence form of `IsBoundedLogUniformCont`. -/
theorem isBoundedLogUniformCont_iff {f : ℝ → ℝ} :
    IsBoundedLogUniformCont f ↔ IsBoundedOnPos f ∧ IsLogUniformContinuous f := by rfl

/-- Membership in the space $C(\mathbb{R}^+)$ of bounded continuous functions on $(0, \infty)$. -/
def IsBoundedContOnPos (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ IsBoundedOnPos f

/-- Unfolding lemma for `IsBoundedContOnPos`. -/
theorem isBoundedContOnPos_def (f : ℝ → ℝ) :
    IsBoundedContOnPos f = (ContinuousOn f (Ioi 0) ∧ IsBoundedOnPos f) := by rfl

/-- Equivalence form of `IsBoundedContOnPos`. -/
theorem isBoundedContOnPos_iff {f : ℝ → ℝ} :
    IsBoundedContOnPos f ↔ ContinuousOn f (Ioi 0) ∧ IsBoundedOnPos f := by rfl

/-- Inclusion $\mathcal{C}(\mathbb{R}^+) \subseteq C(\mathbb{R}^+)$: every bounded log-uniformly
continuous function on $(0, \infty)$ is bounded and continuous on $(0, \infty)$. -/
theorem IsBoundedLogUniformCont.isBoundedContOnPos {f : ℝ → ℝ} (hf : IsBoundedLogUniformCont f) :
    IsBoundedContOnPos f :=
  ⟨hf.2.continuousOn, hf.1⟩

/-- Inclusion $C(\mathbb{R}^+) \subseteq L^\infty(\mathbb{R}^+)$: every bounded continuous function
on $(0, \infty)$ is a bounded Lebesgue-measurable signal on $(0, \infty)$. -/
theorem IsBoundedContOnPos.isBoundedMeasurableSignal {f : ℝ → ℝ} (hf : IsBoundedContOnPos f) :
    IsBoundedMeasurableSignal f :=
  isBoundedMeasurableSignal_iff.mpr ⟨hf.1.aestronglyMeasurable measurableSet_Ioi, hf.2⟩

/-- Inclusion $\mathcal{C}(\mathbb{R}^+) \subseteq L^\infty(\mathbb{R}^+)$: every bounded
log-uniformly continuous function on $(0, \infty)$ is a bounded Lebesgue-measurable signal. -/
theorem IsBoundedLogUniformCont.isBoundedMeasurableSignal {f : ℝ → ℝ}
    (hf : IsBoundedLogUniformCont f) :
    IsBoundedMeasurableSignal f :=
  hf.isBoundedContOnPos.isBoundedMeasurableSignal

/-- Every constant function belongs to $\mathcal{C}(\mathbb{R}^+)$. -/
theorem isBoundedLogUniformCont_const (c : ℝ) : IsBoundedLogUniformCont (fun _ ↦ c) :=
  ⟨isBoundedOnPos_const c,
    isLogUniformContinuous_iff_uniformContinuous_comp_exp.mpr uniformContinuous_const⟩

/-- The rational saturation signal $x \mapsto x / (x + 1)$ belongs to
$\mathcal{C}(\mathbb{R}^+)$. -/
theorem isBoundedLogUniformCont_div_add_one :
    IsBoundedLogUniformCont (fun x : ℝ ↦ x / (x + 1)) := by
  refine ⟨isBoundedOnPos_iff.mpr ⟨1, fun x hx ↦ ?_⟩,
    isLogUniformContinuous_iff_uniformContinuous_comp_exp.mpr ?_⟩
  · rw [abs_of_pos (div_pos hx (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)
  · have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp x / (Real.exp x + 1))
        (Real.exp u / (Real.exp u + 1) ^ 2) u := by
      intro u
      have hden : Real.exp u + 1 ≠ 0 := by positivity
      convert (Real.hasDerivAt_exp u).div
        ((Real.hasDerivAt_exp u).add_const (1 : ℝ)) hden using 1
      field_simp [hden]
      ring
    have hdiff : Differentiable ℝ (fun u : ℝ ↦ Real.exp u / (Real.exp u + 1)) :=
      fun u ↦ (hd u).differentiableAt
    refine (lipschitzWith_of_nnNorm_deriv_le hdiff (C := 1) fun u ↦ ?_).uniformContinuous
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hd u).deriv, Real.norm_eq_abs,
      abs_of_pos (by positivity), NNReal.coe_one]
    refine (div_le_one (by positivity)).mpr ?_
    nlinarith [Real.exp_pos u]

/-! ### Logarithmic modulus of continuity -/

/-- The logarithmic modulus of continuity
$\omega(f, \delta) = \sup \{|f(s) - f(t)| : s, t > 0,\; |\log s - \log t| \le \delta\}$. -/
noncomputable def logModulusOfContinuity (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ s > 0, ∃ t > 0, |Real.log s - Real.log t| ≤ δ ∧ y = |f s - f t|}

/-- Unfolding lemma for `logModulusOfContinuity`. -/
theorem logModulusOfContinuity_def (f : ℝ → ℝ) (δ : ℝ) :
    logModulusOfContinuity f δ =
      sSup {y : ℝ | ∃ s > 0, ∃ t > 0, |Real.log s - Real.log t| ≤ δ ∧ y = |f s - f t|} := by
  rfl

private theorem nonempty_logModulusSet (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    {y : ℝ | ∃ s > 0, ∃ t > 0, |Real.log s - Real.log t| ≤ δ ∧ y = |f s - f t|}.Nonempty :=
  ⟨0, 1, zero_lt_one, 1, zero_lt_one, by simpa using hδ, by simp⟩

private theorem bddAbove_logModulusSet {f : ℝ → ℝ} (hf : IsBoundedOnPos f) (δ : ℝ) :
    BddAbove {y : ℝ | ∃ s > 0, ∃ t > 0, |Real.log s - Real.log t| ≤ δ ∧ y = |f s - f t|} := by
  refine ⟨2 * supNormPos f, ?_⟩
  rintro _ ⟨s, hs, t, ht, -, rfl⟩
  calc
    |f s - f t| ≤ |f s| + |f t| := abs_sub _ _
    _ ≤ supNormPos f + supNormPos f :=
      add_le_add (abs_le_supNormPos hf hs) (abs_le_supNormPos hf ht)
    _ = 2 * supNormPos f := (two_mul _).symm

/-- Nonnegativity of $\omega(f, \delta)$ for $\delta \ge 0$ when $f$ is bounded on $(0, \infty)$. -/
theorem logModulusOfContinuity_nonneg {f : ℝ → ℝ} (hf : IsBoundedOnPos f)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ logModulusOfContinuity f δ := by
  rw [logModulusOfContinuity_def]
  exact le_csSup (bddAbove_logModulusSet hf δ)
    ⟨1, zero_lt_one, 1, zero_lt_one, by simpa using hδ, by simp⟩

/-- Tautological upper bound $|f(s) - f(t)| \le \omega(f, \delta)$ whenever $s, t > 0$ and
$|\log s - \log t| \le \delta$. -/
theorem abs_sub_le_logModulusOfContinuity {f : ℝ → ℝ} (hf : IsBoundedOnPos f)
    {δ s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : |Real.log s - Real.log t| ≤ δ) :
    |f s - f t| ≤ logModulusOfContinuity f δ := by
  rw [logModulusOfContinuity_def]
  exact le_csSup (bddAbove_logModulusSet hf δ) ⟨s, hs, t, ht, hst, rfl⟩

/-- Monotonicity of $\delta \mapsto \omega(f, \delta)$ for $0 \le \delta_1 \le \delta_2$. -/
theorem logModulusOfContinuity_mono {f : ℝ → ℝ} (hf : IsBoundedOnPos f)
    {δ₁ δ₂ : ℝ} (h₀ : 0 ≤ δ₁) (h₁₂ : δ₁ ≤ δ₂) :
    logModulusOfContinuity f δ₁ ≤ logModulusOfContinuity f δ₂ := by
  rw [logModulusOfContinuity_def, logModulusOfContinuity_def]
  refine csSup_le_csSup (bddAbove_logModulusSet hf δ₂) (nonempty_logModulusSet f h₀) ?_
  rintro _ ⟨s, hs, t, ht, hst, rfl⟩
  exact ⟨s, hs, t, ht, hst.trans h₁₂, rfl⟩

/-- Uniform bound $\omega(f, \delta) \le 2 \|f\|_\infty$ for $\delta \ge 0$ when $f$ is bounded on
$(0, \infty)$. -/
theorem logModulusOfContinuity_le_two_mul_supNormPos {f : ℝ → ℝ} (hf : IsBoundedOnPos f)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    logModulusOfContinuity f δ ≤ 2 * supNormPos f := by
  rw [logModulusOfContinuity_def]
  refine csSup_le (nonempty_logModulusSet f hδ) ?_
  rintro _ ⟨s, hs, t, ht, -, rfl⟩
  linarith [abs_sub (f s) (f t), abs_le_supNormPos hf hs, abs_le_supNormPos hf ht]

/-- Least-upper-bound characterization of $\omega(f, \delta)$ for $\delta \ge 0$. -/
theorem logModulusOfContinuity_le_iff {f : ℝ → ℝ} (hf : IsBoundedOnPos f)
    {δ B : ℝ} (hδ : 0 ≤ δ) :
    logModulusOfContinuity f δ ≤ B ↔
      ∀ s > 0, ∀ t > 0, |Real.log s - Real.log t| ≤ δ → |f s - f t| ≤ B := by
  constructor
  · intro hB s hs t ht hst
    exact (abs_sub_le_logModulusOfContinuity hf hs ht hst).trans hB
  · intro hB
    rw [logModulusOfContinuity_def]
    refine csSup_le (nonempty_logModulusSet f hδ) ?_
    rintro _ ⟨s, hs, t, ht, hst, rfl⟩
    exact hB s hs t ht hst

/-- For a signal $f$ bounded on $(0, \infty)$, $\lim_{\delta \to 0^+} \omega(f, \delta) = 0$ holds
if and only if $f$ is log-uniformly continuous on $(0, \infty)$. -/
theorem tendsto_logModulusOfContinuity_nhdsGT_zero_iff {f : ℝ → ℝ} (hf : IsBoundedOnPos f) :
    Tendsto (logModulusOfContinuity f) (𝓝[>] 0) (𝓝 0) ↔ IsLogUniformContinuous f := by
  rw [Metric.tendsto_nhdsWithin_nhds, isLogUniformContinuous_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ₁, hδ₁, hmod⟩ := h ε hε
    refine ⟨δ₁ / 2, half_pos hδ₁, fun s hs t ht hst ↦ ?_⟩
    have hmem : δ₁ / 2 ∈ Ioi (0 : ℝ) := half_pos hδ₁
    have hdist : dist (δ₁ / 2) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₁)]
      exact half_lt_self hδ₁
    have hlt := hmod hmem hdist
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (logModulusOfContinuity_nonneg hf (half_pos hδ₁).le)] at hlt
    exact (abs_sub_le_logModulusOfContinuity hf hs ht hst.le).trans_lt hlt
  · intro h ε hε
    obtain ⟨δ, hδ, huc⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    have hx_pos : 0 < x := hx
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
    have hle : logModulusOfContinuity f x ≤ ε / 2 :=
      (logModulusOfContinuity_le_iff hf hx_pos.le).mpr fun s hs t ht hst ↦
        (huc s hs t ht (hst.trans_lt hdist)).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (logModulusOfContinuity_nonneg hf hx_pos.le)]
    exact hle.trans_lt (half_lt_self hε)

/-- For every $f \in \mathcal{C}(\mathbb{R}^+)$, the logarithmic modulus of continuity satisfies
$\lim_{\delta \to 0^+} \omega(f, \delta) = 0$. -/
theorem IsBoundedLogUniformCont.tendsto_logModulusOfContinuity_zero
    {f : ℝ → ℝ} (hf : IsBoundedLogUniformCont f) :
    Tendsto (logModulusOfContinuity f) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_logModulusOfContinuity_nhdsGT_zero_iff hf.1).mpr hf.2

/-- Subadditive growth bound for the logarithmic modulus of continuity: for bounded $f$ on
$(0, \infty)$, $\delta > 0$, and $s, t > 0$,
$|f(s) - f(t)| \le \omega(f, \delta)\,\bigl(1 + |\log s - \log t| / \delta\bigr)$. -/
theorem abs_sub_le_logModulusOfContinuity_mul {f : ℝ → ℝ} (hf : IsBoundedOnPos f)
    {δ s t : ℝ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 < t) :
    |f s - f t| ≤ logModulusOfContinuity f δ * (1 + |Real.log s - Real.log t| / δ) := by
  let q : ℝ := |Real.log s - Real.log t| / δ
  let n : ℕ := ⌊q⌋₊
  have hq_nonneg : 0 ≤ q := div_nonneg (abs_nonneg _) hδ.le
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  let p : ℕ → ℝ := fun i ↦
    Real.exp (Real.log t + (i : ℝ) / ((n : ℝ) + 1) * (Real.log s - Real.log t))
  have hp0 : p 0 = t := by
    simp [p, Real.exp_log ht]
  have hpn : p (n + 1) = s := by
    dsimp [p]
    rw [Nat.cast_add, Nat.cast_one, div_self hn1_pos.ne', one_mul, add_sub_cancel, Real.exp_log hs]
  have hstep : ∀ i : ℕ, |f (p (i + 1)) - f (p i)| ≤ logModulusOfContinuity f δ := by
    intro i
    refine abs_sub_le_logModulusOfContinuity hf (Real.exp_pos _) (Real.exp_pos _) ?_
    have hlog_diff : Real.log (p (i + 1)) - Real.log (p i) =
        (Real.log s - Real.log t) / ((n : ℝ) + 1) := by
      dsimp [p]
      rw [Real.log_exp, Real.log_exp, Nat.cast_add, Nat.cast_one]
      ring
    rw [hlog_diff, abs_div, abs_of_pos hn1_pos, div_le_iff₀ hn1_pos]
    have hlt : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
    have hlt' : |Real.log s - Real.log t| < δ * ((n : ℝ) + 1) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hlt
    exact hlt'.le
  have htel : f s - f t = ∑ i ∈ Finset.range (n + 1), (f (p (i + 1)) - f (p i)) := by
    rw [Finset.sum_range_sub (fun i ↦ f (p i)) (n + 1), hpn, hp0]
  calc
    |f s - f t|
        = |∑ i ∈ Finset.range (n + 1), (f (p (i + 1)) - f (p i))| := by rw [htel]
    _ ≤ ∑ i ∈ Finset.range (n + 1), |f (p (i + 1)) - f (p i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), logModulusOfContinuity f δ :=
      Finset.sum_le_sum fun i _ ↦ hstep i
    _ = logModulusOfContinuity f δ * (1 + (n : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ logModulusOfContinuity f δ * (1 + |Real.log s - Real.log t| / δ) := by
      refine mul_le_mul_of_nonneg_left ?_ (logModulusOfContinuity_nonneg hf hδ.le)
      linarith [Nat.floor_le hq_nonneg]

/-! ### Quantitative degree of approximation on $\mathcal{C}(\mathbb{R}^+)$ -/

private theorem abs_mul_intervalIntegral_sub_le_of_near
    {f : ℝ → ℝ} {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hf : IsBoundedOnPos f) {w t : ℝ} (hw : 2 ≤ w) (ht : 0 < t)
    {k : ℤ} (hk : |(k : ℝ) - w * Real.log t| ≤ w / 2) :
    |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), (f (Real.exp u) - f t)| ≤
      logModulusOfContinuity f (w ^ (-ν)) * (|(k : ℝ) - Real.log (t ^ w)| ^ ν + 2) := by
  have hw_pos : 0 < w := by linarith
  have hw_neg_pos : 0 < w ^ (-ν) := Real.rpow_pos_of_pos hw_pos (-ν)
  let ω : ℝ := logModulusOfContinuity f (w ^ (-ν))
  have hω_nonneg : 0 ≤ ω := logModulusOfContinuity_nonneg hf hw_neg_pos.le
  have hlen : |((k : ℝ) + 1) / w - (k : ℝ) / w| = w⁻¹ := by
    have hsub : ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ := by
      rw [add_div, add_sub_cancel_left, one_div]
    rw [hsub, abs_of_pos (inv_pos.mpr hw_pos)]
  have hk_div : |(k : ℝ) / w - Real.log t| ≤ 1 / 2 := by
    have h1 : (k : ℝ) / w - Real.log t = ((k : ℝ) - w * Real.log t) / w := by
      field_simp [hw_pos.ne']
    rw [h1, abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
    linarith
  have hinv_le : w⁻¹ ≤ 1 / 2 := by
    simpa [one_div] using inv_anti₀ zero_lt_two hw
  rw [abs_mul, abs_of_pos hw_pos]
  calc
    w * |∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), (f (Real.exp u) - f t)|
        ≤ w * ((ω * (|(k : ℝ) - Real.log (t ^ w)| ^ ν + 2)) *
            |((k : ℝ) + 1) / w - (k : ℝ) / w|) := by
      refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      have hle : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w :=
        div_le_div_of_nonneg_right (by linarith) hw_pos.le
      rw [uIoc_of_le hle] at hu
      have hu_dist : |u - (k : ℝ) / w| ≤ w⁻¹ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        have hsub : ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ := by
          rw [add_div, add_sub_cancel_left, one_div]
        linarith [hu.2]
      have hu_le_one : |u - Real.log t| ≤ 1 := by
        calc
          |u - Real.log t| = |(u - (k : ℝ) / w) + ((k : ℝ) / w - Real.log t)| := by ring_nf
          _ ≤ |u - (k : ℝ) / w| + |(k : ℝ) / w - Real.log t| := abs_add_le _ _
          _ ≤ 1 / 2 + 1 / 2 := add_le_add (hu_dist.trans hinv_le) hk_div
          _ = 1 := by norm_num
      have hu_rpow : |u - Real.log t| ≤ |u - Real.log t| ^ ν := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hu_le_one hν0.le hν1.le
      have hmul_le : w * |u - Real.log t| ≤ |(k : ℝ) - Real.log (t ^ w)| + 1 := by
        have htri : |u - Real.log t| ≤ |(k : ℝ) / w - Real.log t| + w⁻¹ := by
          calc
            |u - Real.log t| = |((k : ℝ) / w - Real.log t) + (u - (k : ℝ) / w)| := by ring_nf
            _ ≤ |(k : ℝ) / w - Real.log t| + |u - (k : ℝ) / w| := abs_add_le _ _
            _ ≤ |(k : ℝ) / w - Real.log t| + w⁻¹ := by gcongr
        have hmul1 : w * |u - Real.log t| ≤ w * |(k : ℝ) / w - Real.log t| + w * w⁻¹ := by
          linarith [mul_le_mul_of_nonneg_left htri hw_pos.le]
        have hkw : w * |(k : ℝ) / w - Real.log t| = |(k : ℝ) - Real.log (t ^ w)| := by
          have hdiv : (k : ℝ) / w - Real.log t = ((k : ℝ) - Real.log (t ^ w)) / w := by
            rw [Real.log_rpow ht]
            field_simp [hw_pos.ne']
          rw [hdiv, abs_div, abs_of_pos hw_pos, mul_div_cancel₀ _ hw_pos.ne']
        rw [hkw, mul_inv_cancel₀ hw_pos.ne'] at hmul1
        exact hmul1
      have hrpow_subadd :
          w ^ ν * |u - Real.log t| ^ ν ≤ |(k : ℝ) - Real.log (t ^ w)| ^ ν + 1 := by
        calc
          w ^ ν * |u - Real.log t| ^ ν
              = (w * |u - Real.log t|) ^ ν := (Real.mul_rpow hw_pos.le (abs_nonneg _)).symm
          _ ≤ (|(k : ℝ) - Real.log (t ^ w)| + 1) ^ ν :=
            Real.rpow_le_rpow (by positivity) hmul_le hν0.le
          _ ≤ |(k : ℝ) - Real.log (t ^ w)| ^ ν + (1 : ℝ) ^ ν :=
            Real.rpow_add_le_add_rpow (abs_nonneg _) zero_le_one hν0.le hν1.le
          _ = |(k : ℝ) - Real.log (t ^ w)| ^ ν + 1 := by rw [Real.one_rpow]
      have hdiv_eq : |u - Real.log t| / w ^ (-ν) = w ^ ν * |u - Real.log t| := by
        rw [Real.rpow_neg hw_pos.le, div_inv_eq_mul, mul_comm]
      have hprop_b := abs_sub_le_logModulusOfContinuity_mul hf hw_neg_pos (Real.exp_pos u) ht
      rw [Real.log_exp] at hprop_b
      rw [Real.norm_eq_abs]
      calc
        |f (Real.exp u) - f t| ≤ ω * (1 + |u - Real.log t| / w ^ (-ν)) := hprop_b
        _ = ω * (1 + w ^ ν * |u - Real.log t|) := by rw [hdiv_eq]
        _ ≤ ω * (1 + w ^ ν * |u - Real.log t| ^ ν) := by gcongr
        _ ≤ ω * (|(k : ℝ) - Real.log (t ^ w)| ^ ν + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hω_nonneg
          linarith
    _ = ω * (|(k : ℝ) - Real.log (t ^ w)| ^ ν + 2) := by
      rw [hlen, mul_comm (ω * _), ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]

/-- Quantitative degree-of-approximation bound for the Kantorovich exponential sampling series:
for any exponential sampling kernel $\chi$, order $\nu \in (0, 1)$ with $M_\nu(\chi) < \infty$,
signal $f \in \mathcal{C}(\mathbb{R}^+)$, scale $w \ge 2$, and point $t > 0$,
$|(I_w^\chi f)(t) - f(t)| \le \omega(f, w^{-\nu})\,(M_\nu(\chi) + 2 M_0(\chi)) +
2^{\nu + 1} \|f\|_\infty M_\nu(\chi) w^{-\nu}$. -/
theorem abs_kantorovichExpSeries_sub_le_of_two_le
    {χ f : ℝ → ℝ} {ν : ℝ} (hχ : IsExpSamplingKernel χ)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hM : expAbsMoment ν χ < ⊤)
    (hf : IsBoundedLogUniformCont f) {w t : ℝ} (hw : 2 ≤ w) (ht : 0 < t) :
    |kantorovichExpSeries χ w f t - f t| ≤
      logModulusOfContinuity f (w ^ (-ν)) *
        ((expAbsMoment ν χ).toReal + 2 * (expAbsMoment 0 χ).toReal) +
      (2 : ℝ) ^ (ν + 1) * supNormPos f * (expAbsMoment ν χ).toReal * w ^ (-ν) := by
  have hw_pos : 0 < w := by linarith
  have htw_pos : 0 < t ^ w := Real.rpow_pos_of_pos ht w
  have hw_neg_pos : 0 < w ^ (-ν) := Real.rpow_pos_of_pos hw_pos (-ν)
  have hf_sig : IsBoundedMeasurableSignal f := hf.isBoundedMeasurableSignal
  let g : ℝ → ℝ := f - fun _ ↦ f t
  have hg_sig : IsBoundedMeasurableSignal g := hf_sig.sub (isBoundedMeasurableSignal_const (f t))
  have hdiff_eq : kantorovichExpSeries χ w f t - f t = kantorovichExpSeries χ w g t := by
    rw [kantorovichExpSeries_sub hχ hf_sig (isBoundedMeasurableSignal_const (f t)) hw_pos ht,
      kantorovichExpSeries_const hχ (f t) hw_pos ht]
  let ω : ℝ := logModulusOfContinuity f (w ^ (-ν))
  let Fsup : ℝ := supNormPos f
  let c_far : ℝ := (2 : ℝ) ^ (ν + 1) * Fsup * w ^ (-ν)
  have hω_nonneg : 0 ≤ ω := logModulusOfContinuity_nonneg hf.1 hw_neg_pos.le
  have hF_nonneg : 0 ≤ Fsup := supNormPos_nonneg hf.1
  have hc_far_nonneg : 0 ≤ c_far := by positivity
  have hg_sum := summable_kantorovichExpSeries_term hχ hg_sig hw_pos ht
  have hsum_0 := hχ.summable_abs htw_pos
  have hsum_ν := summable_abs_mul_rpow_of_expAbsMoment_lt_top hM htw_pos
  have hdom_near : Summable (fun k : ℤ ↦
      ω * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν +
        2 * |χ (Real.exp (-k) * t ^ w)|)) :=
    (hsum_ν.add (hsum_0.mul_left 2)).mul_left ω
  have hdom_far : Summable (fun k : ℤ ↦
      c_far * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν)) :=
    hsum_ν.mul_left c_far
  have hterm : ∀ k : ℤ,
      ‖χ (Real.exp (-k) * t ^ w) *
        (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u))‖ ≤
      ω * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν +
        2 * |χ (Real.exp (-k) * t ^ w)|) +
      c_far * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    have hnear_nonneg :
        0 ≤ ω * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν +
          2 * |χ (Real.exp (-k) * t ^ w)|) := by positivity
    have hfar_nonneg :
        0 ≤ c_far * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
      positivity
    by_cases hk : |(k : ℝ) - w * Real.log t| ≤ w / 2
    · have hint_le :
          |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤
            ω * (|(k : ℝ) - Real.log (t ^ w)| ^ ν + 2) :=
        abs_mul_intervalIntegral_sub_le_of_near hν0 hν1 hf.1 hw ht hk
      have hnear_bound :
          |χ (Real.exp (-k) * t ^ w)| *
            |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤
          ω * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν +
            2 * |χ (Real.exp (-k) * t ^ w)|) := by
        calc
          |χ (Real.exp (-k) * t ^ w)| *
              |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)|
              ≤ |χ (Real.exp (-k) * t ^ w)| * (ω * (|(k : ℝ) - Real.log (t ^ w)| ^ ν + 2)) :=
            mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
          _ = ω * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν +
                2 * |χ (Real.exp (-k) * t ^ w)|) := by ring
      exact hnear_bound.trans (le_add_of_nonneg_right hfar_nonneg)
    · push Not at hk
      have hg_sup : supNormPos g ≤ 2 * Fsup := by
        calc
          supNormPos g ≤ supNormPos f + supNormPos (fun _ ↦ f t) :=
            supNormPos_sub_le hf.1 (isBoundedOnPos_const (f t))
          _ = Fsup + |f t| := by simp [Fsup]
          _ ≤ 2 * Fsup := by linarith [abs_le_supNormPos hf.1 ht]
      have hint_le :
          |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤ 2 * Fsup :=
        (abs_mul_intervalIntegral_comp_exp_le hg_sig hw_pos k).trans hg_sup
      have hrpow_le : (w / 2) ^ ν ≤ |(k : ℝ) - Real.log (t ^ w)| ^ ν := by
        rw [Real.log_rpow ht]
        exact Real.rpow_le_rpow (by positivity) hk.le hν0.le
      have h1_le : 1 ≤ (2 : ℝ) ^ ν * w ^ (-ν) * |(k : ℝ) - Real.log (t ^ w)| ^ ν := by
        have hw2_pos : 0 < (w / 2) ^ ν := Real.rpow_pos_of_pos (half_pos hw_pos) ν
        have hinv_eq : ((w / 2) ^ ν)⁻¹ = (2 : ℝ) ^ ν * w ^ (-ν) := by
          rw [Real.div_rpow hw_pos.le zero_le_two, inv_div, div_eq_mul_inv,
            Real.rpow_neg hw_pos.le]
        calc
          (1 : ℝ) = ((w / 2) ^ ν)⁻¹ * (w / 2) ^ ν := (inv_mul_cancel₀ hw2_pos.ne').symm
          _ ≤ ((w / 2) ^ ν)⁻¹ * |(k : ℝ) - Real.log (t ^ w)| ^ ν :=
            mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hw2_pos.le)
          _ = (2 : ℝ) ^ ν * w ^ (-ν) * |(k : ℝ) - Real.log (t ^ w)| ^ ν := by rw [hinv_eq]
      have h2_pow : (2 : ℝ) * (2 : ℝ) ^ ν = (2 : ℝ) ^ (ν + 1) := by
        rw [Real.rpow_add zero_lt_two ν 1, Real.rpow_one, mul_comm]
      have hfar_bound :
          |χ (Real.exp (-k) * t ^ w)| *
            |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤
          c_far * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
        calc
          |χ (Real.exp (-k) * t ^ w)| *
              |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)|
              ≤ |χ (Real.exp (-k) * t ^ w)| * (2 * Fsup) :=
            mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
          _ = (2 * Fsup * |χ (Real.exp (-k) * t ^ w)|) * 1 := by ring
          _ ≤ (2 * Fsup * |χ (Real.exp (-k) * t ^ w)|) *
                ((2 : ℝ) ^ ν * w ^ (-ν) * |(k : ℝ) - Real.log (t ^ w)| ^ ν) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = ((2 * (2 : ℝ) ^ ν) * Fsup * w ^ (-ν)) *
                (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by ring
          _ = c_far * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
            dsimp [c_far]
            rw [h2_pow]
      exact hfar_bound.trans (le_add_of_nonneg_left hnear_nonneg)
  rw [hdiff_eq, kantorovichExpSeries_def]
  calc
    |∑' k : ℤ, χ (Real.exp (-k) * t ^ w) *
        (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u))|
        ≤ ∑' k : ℤ, ‖χ (Real.exp (-k) * t ^ w) *
            (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u))‖ :=
      norm_tsum_le_tsum_norm hg_sum.norm
    _ ≤ ∑' k : ℤ,
          (ω * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν +
            2 * |χ (Real.exp (-k) * t ^ w)|) +
          c_far * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν)) :=
      hg_sum.norm.tsum_le_tsum hterm (hdom_near.add hdom_far)
    _ = ω * ((∑' k : ℤ, |χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) +
          2 * (∑' k : ℤ, |χ (Real.exp (-k) * t ^ w)|)) +
        c_far * (∑' k : ℤ, |χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ ν) := by
      rw [hdom_near.tsum_add hdom_far, tsum_mul_left, tsum_mul_left,
        hsum_ν.tsum_add (hsum_0.mul_left 2), tsum_mul_left]
    _ ≤ ω * ((expAbsMoment ν χ).toReal + 2 * (expAbsMoment 0 χ).toReal) +
          c_far * (expAbsMoment ν χ).toReal := by
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add
        (tsum_abs_mul_rpow_le_toReal hM htw_pos)
        (mul_le_mul_of_nonneg_left (hχ.tsum_abs_le htw_pos) zero_le_two)) hω_nonneg)
        (mul_le_mul_of_nonneg_left (tsum_abs_mul_rpow_le_toReal hM htw_pos) hc_far_nonneg)
    _ = ω * ((expAbsMoment ν χ).toReal + 2 * (expAbsMoment 0 χ).toReal) +
          (2 : ℝ) ^ (ν + 1) * Fsup * (expAbsMoment ν χ).toReal * w ^ (-ν) := by
      dsimp [c_far]
      ring

/-- Eventual form of the quantitative degree-of-approximation theorem: for any exponential sampling
kernel $\chi$, order $\nu \in (0, 1)$ with $M_\nu(\chi) < \infty$, and signal
$f \in \mathcal{C}(\mathbb{R}^+)$, there exists $W > 0$ such that the quantitative error bound
holds for all $w \ge W$ and $t > 0$. -/
theorem exists_pos_abs_kantorovichExpSeries_sub_le
    {χ f : ℝ → ℝ} {ν : ℝ} (hχ : IsExpSamplingKernel χ)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hM : expAbsMoment ν χ < ⊤)
    (hf : IsBoundedLogUniformCont f) :
    ∃ W > 0, ∀ w ≥ W, ∀ t > 0,
      |kantorovichExpSeries χ w f t - f t| ≤
        logModulusOfContinuity f (w ^ (-ν)) *
          ((expAbsMoment ν χ).toReal + 2 * (expAbsMoment 0 χ).toReal) +
        (2 : ℝ) ^ (ν + 1) * supNormPos f * (expAbsMoment ν χ).toReal * w ^ (-ν) :=
  ⟨2, zero_lt_two, fun _ hw _ ht ↦
    abs_kantorovichExpSeries_sub_le_of_two_le hχ hν0 hν1 hM hf hw ht⟩

/-! ### Uniform convergence on $\mathcal{C}(\mathbb{R}^+)$ and $\sin$ counterexample -/

/-- Uniform convergence of the Kantorovich exponential sampling series on
$\mathcal{C}(\mathbb{R}^+)$: for any exponential sampling kernel $\chi$ and bounded log-uniformly
continuous function $f$, $\lim_{w \to \infty} \|f - I_w^\chi f\|_\infty = 0$. -/
theorem tendsto_supNormPos_sub_kantorovichExpSeries
    {χ f : ℝ → ℝ} (hχ : IsExpSamplingKernel χ) (hf : IsBoundedLogUniformCont f) :
    Tendsto (fun w : ℝ ↦ supNormPos (fun t ↦ f t - kantorovichExpSeries χ w f t))
      atTop (𝓝 0) := by
  obtain ⟨ν, ⟨hν0, hν1⟩, hM⟩ := hχ.exists_sublinear_moment_lt_top
  let C₁ : ℝ := (expAbsMoment ν χ).toReal + 2 * (expAbsMoment 0 χ).toReal
  let C₂ : ℝ := (2 : ℝ) ^ (ν + 1) * supNormPos f * (expAbsMoment ν χ).toReal
  let B : ℝ → ℝ := fun w ↦ logModulusOfContinuity f (w ^ (-ν)) * C₁ + C₂ * w ^ (-ν)
  have h_rpow_nhdsGT : Tendsto (fun w : ℝ ↦ w ^ (-ν)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_neg_atTop hν0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    exact Real.rpow_pos_of_pos hw (-ν)
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ ↦ logModulusOfContinuity f (w ^ (-ν)) * C₁) atTop (𝓝 0) := by
      simpa using (hf.tendsto_logModulusOfContinuity_zero.comp h_rpow_nhdsGT).mul_const C₁
    have h2 : Tendsto (fun w : ℝ ↦ C₂ * w ^ (-ν)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hν0).const_mul C₂
    simpa [B] using h1.add h2
  have h_bdd : ∀ w > 0, IsBoundedOnPos (fun t ↦ f t - kantorovichExpSeries χ w f t) := by
    intro w hw
    have hkant_bdd : IsBoundedOnPos (kantorovichExpSeries χ w f) :=
      isBoundedOnPos_iff.mpr ⟨(expAbsMoment 0 χ).toReal * supNormPos f, fun x hx ↦
        abs_kantorovichExpSeries_le hχ hf.isBoundedMeasurableSignal hw hx⟩
    exact hf.1.sub hkant_bdd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with w hw
    exact supNormPos_nonneg (h_bdd w (by linarith))
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with w hw
    have hw_pos : 0 < w := by linarith
    have hw_neg_nonneg : 0 ≤ w ^ (-ν) := Real.rpow_nonneg hw_pos.le (-ν)
    have hB_nonneg : 0 ≤ B w := by
      have hω : 0 ≤ logModulusOfContinuity f (w ^ (-ν)) :=
        logModulusOfContinuity_nonneg hf.1 hw_neg_nonneg
      have hC₁ : 0 ≤ C₁ := by positivity
      have hC₂ : 0 ≤ C₂ := mul_nonneg
        (mul_nonneg (by positivity) (supNormPos_nonneg hf.1)) ENNReal.toReal_nonneg
      exact add_nonneg (mul_nonneg hω hC₁) (mul_nonneg hC₂ hw_neg_nonneg)
    refine (supNormPos_le_iff (h_bdd w hw_pos) hB_nonneg).mpr fun t ht ↦ ?_
    rw [abs_sub_comm]
    exact abs_kantorovichExpSeries_sub_le_of_two_le hχ hν0 hν1 hM hf hw ht

/-- The sine function belongs to $C(\mathbb{R}^+)$, being continuous and bounded by $1$ on
$(0, \infty)$. -/
theorem isBoundedContOnPos_sin : IsBoundedContOnPos Real.sin :=
  ⟨Real.continuous_sin.continuousOn, isBoundedOnPos_iff.mpr ⟨1, fun x _ ↦ Real.abs_sin_le_one x⟩⟩

/-- For every $\delta > 0$, the logarithmic modulus of continuity of $\sin$ on $(0, \infty)$ equals
$2$. -/
theorem logModulusOfContinuity_sin {δ : ℝ} (hδ : 0 < δ) :
    logModulusOfContinuity Real.sin δ = 2 := by
  apply le_antisymm
  · refine (logModulusOfContinuity_le_iff isBoundedContOnPos_sin.2 hδ.le).mpr fun s _ t _ _ ↦ ?_
    calc
      |Real.sin s - Real.sin t| ≤ |Real.sin s| + |Real.sin t| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one s) (Real.abs_sin_le_one t)
      _ = 2 := by norm_num
  · let n : ℕ := ⌊1 / δ⌋₊ + 1
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hn_gt : 1 / δ < (n : ℝ) := by
      dsimp [n]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (1 / δ)
    let s : ℝ := 2 * (n : ℝ) * Real.pi + Real.pi / 2
    let t : ℝ := 2 * (n : ℝ) * Real.pi - Real.pi / 2
    have hpi : 0 < Real.pi := Real.pi_pos
    have ht_pos : 0 < t := by
      dsimp [t]
      nlinarith
    have hs_gt_t : t < s := by
      dsimp [s, t]
      linarith
    have hs_pos : 0 < s := ht_pos.trans hs_gt_t
    have hlog_le : |Real.log s - Real.log t| ≤ δ := by
      have hlog_nonneg : 0 ≤ Real.log s - Real.log t :=
        sub_nonneg.mpr (Real.log_le_log ht_pos hs_gt_t.le)
      rw [abs_of_nonneg hlog_nonneg, ← Real.log_div hs_pos.ne' ht_pos.ne']
      have hdiv_pos : 0 < s / t := div_pos hs_pos ht_pos
      have hsub_eq : s / t - 1 = Real.pi / t := by
        rw [div_sub_one ht_pos.ne']
        dsimp [s, t]
        ring
      have ht_ge : (n : ℝ) * Real.pi ≤ t := by
        dsimp [t]
        nlinarith
      calc
        Real.log (s / t) ≤ s / t - 1 := Real.log_le_sub_one_of_pos hdiv_pos
        _ = Real.pi / t := hsub_eq
        _ ≤ Real.pi / ((n : ℝ) * Real.pi) :=
          div_le_div_of_nonneg_left hpi.le (mul_pos (by positivity) hpi) ht_ge
        _ = 1 / (n : ℝ) := by field_simp [hpi.ne']
        _ ≤ δ := by
          have hn_pos : 0 < (n : ℝ) := by positivity
          rw [div_le_iff₀ hn_pos]
          have hmul := (div_lt_iff₀ hδ).mp hn_gt
          linarith
    have hsin_s : Real.sin s = 1 := by
      have heq : s = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) := by dsimp [s]; ring
      rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hsin_t : Real.sin t = -1 := by
      have heq : t = -(Real.pi / 2) + (n : ℝ) * (2 * Real.pi) := by dsimp [t]; ring
      rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have habs : |Real.sin s - Real.sin t| = 2 := by
      rw [hsin_s, hsin_t]
      norm_num
    rw [← habs]
    exact abs_sub_le_logModulusOfContinuity isBoundedContOnPos_sin.2 hs_pos ht_pos hlog_le

/-- The sine function is not log-uniformly continuous on $(0, \infty)$. -/
theorem not_isLogUniformContinuous_sin : ¬ IsLogUniformContinuous Real.sin := by
  intro h
  obtain ⟨δ, hδ, huc⟩ := isLogUniformContinuous_iff.mp h 1 zero_lt_one
  have hle : logModulusOfContinuity Real.sin (δ / 2) ≤ 1 :=
    (logModulusOfContinuity_le_iff isBoundedContOnPos_sin.2 (half_pos hδ).le).mpr
      fun s hs t ht hst ↦ (huc s hs t ht (hst.trans_lt (half_lt_self hδ))).le
  rw [logModulusOfContinuity_sin (half_pos hδ)] at hle
  norm_num at hle

private theorem abs_intervalIntegral_sin_exp_le {a b : ℝ} (hab : a ≤ b) :
    |∫ u in a..b, Real.sin (Real.exp u)| ≤ 2 * Real.exp (-a) := by
  let F : ℝ → ℝ := fun u ↦ -Real.exp (-u) * Real.cos (Real.exp u)
  have hd_neg_exp : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1 : ℝ) u := (hasDerivAt_id' u).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
      (Real.hasDerivAt_exp (-u)).comp u h1
    convert h2.neg using 1
    ring
  have hF_deriv : ∀ u : ℝ,
      HasDerivAt F (Real.exp (-u) * Real.cos (Real.exp u) + Real.sin (Real.exp u)) u := by
    intro u
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.exp x))
        (-Real.sin (Real.exp u) * Real.exp u) u :=
      (Real.hasDerivAt_exp u).cos
    convert (hd_neg_exp u).mul hd2 using 1
    have hexp : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -Real.sin (Real.exp u) * hexp
  have hint_sum :
      ∫ u in a..b, (Real.exp (-u) * Real.cos (Real.exp u) + Real.sin (Real.exp u)) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u)
      ((by fun_prop : Continuous _).intervalIntegrable a b)
  have hint_cos : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u) * Real.cos (Real.exp u))
      volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have hint_sin : IntervalIntegrable (fun u : ℝ ↦ Real.sin (Real.exp u)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  have h_eq : ∫ u in a..b, Real.sin (Real.exp u) =
      (F b - F a) - ∫ u in a..b, Real.exp (-u) * Real.cos (Real.exp u) := by
    rw [intervalIntegral.integral_add hint_cos hint_sin] at hint_sum
    linarith
  have hint_exp_eq : ∫ u in a..b, Real.exp (-u) = Real.exp (-a) - Real.exp (-b) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd_neg_exp u)
      ((by fun_prop : Continuous _).intervalIntegrable a b)
    linarith
  have hint_cos_le :
      |∫ u in a..b, Real.exp (-u) * Real.cos (Real.exp u)| ≤ Real.exp (-a) - Real.exp (-b) := by
    rw [intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
    calc
      ‖∫ u in Ioc a b, Real.exp (-u) * Real.cos (Real.exp u)‖
          ≤ ∫ u in Ioc a b, ‖Real.exp (-u) * Real.cos (Real.exp u)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioc a b, Real.exp (-u) := by
        refine setIntegral_mono_on hint_cos.1.norm
          ((by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (-u))).integrableOn_Ioc)
          measurableSet_Ioc fun u _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      _ = Real.exp (-a) - Real.exp (-b) := by
        rw [← intervalIntegral.integral_of_le hab, hint_exp_eq]
  have hFb : |F b| ≤ Real.exp (-b) := by
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hFa : |F a| ≤ Real.exp (-a) := by
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [h_eq]
  have htri1 := abs_sub (F b - F a) (∫ u in a..b, Real.exp (-u) * Real.cos (Real.exp u))
  have htri2 := abs_sub (F b) (F a)
  linarith

/-- For every exponential sampling kernel $\chi$ and scale $w > 0$, the Kantorovich exponential
sampling series of $\sin$ vanishes at infinity:
$\lim_{x \to \infty} (I_w^\chi \sin)(x) = 0$. -/
theorem tendsto_kantorovichExpSeries_sin_atTop {χ : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun x : ℝ ↦ kantorovichExpSeries χ w Real.sin x) atTop (𝓝 0) := by
  obtain ⟨ν, hν_pos, hM⟩ := hχ.exists_moment_lt_top
  have hsin_sig : IsBoundedMeasurableSignal Real.sin :=
    isBoundedContOnPos_sin.isBoundedMeasurableSignal
  let M₀ : ℝ := (expAbsMoment 0 χ).toReal
  let Mν : ℝ := (expAbsMoment ν χ).toReal
  let Fsup : ℝ := supNormPos Real.sin
  let B : ℝ → ℝ := fun x ↦
    2 * w * Real.exp (-(Real.log x / 2)) * M₀ +
      Fsup * (((w / 2) * Real.log x) ^ ν)⁻¹ * Mν
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have hhalf_log : Tendsto (fun x : ℝ ↦ Real.log x / 2) atTop atTop :=
      Real.tendsto_log_atTop.atTop_div_const zero_lt_two
    have hexp_zero : Tendsto (fun x : ℝ ↦ Real.exp (-(Real.log x / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hhalf_log)
    have hw_log : Tendsto (fun x : ℝ ↦ (w / 2) * Real.log x) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (half_pos hw) Real.tendsto_log_atTop
    have hrpow_zero : Tendsto (fun x : ℝ ↦ (((w / 2) * Real.log x) ^ ν)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hν_pos).comp hw_log)
    have h1 : Tendsto (fun x : ℝ ↦ 2 * w * Real.exp (-(Real.log x / 2)) * M₀) atTop (𝓝 0) := by
      simpa using (hexp_zero.const_mul (2 * w)).mul_const M₀
    have h2 : Tendsto (fun x : ℝ ↦ Fsup * (((w / 2) * Real.log x) ^ ν)⁻¹ * Mν) atTop (𝓝 0) := by
      simpa using (hrpow_zero.const_mul Fsup).mul_const Mν
    simpa [B] using h1.add h2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hxw_pos : 0 < x ^ w := Real.rpow_pos_of_pos hx_pos w
  have hsum := summable_kantorovichExpSeries_term hχ hsin_sig hw hx_pos
  let c₁ : ℝ := 2 * w * Real.exp (-(Real.log x / 2))
  let c₂ : ℝ := Fsup * (((w / 2) * Real.log x) ^ ν)⁻¹
  have hc₁_nonneg : 0 ≤ c₁ := by positivity
  have hc₂_nonneg : 0 ≤ c₂ := mul_nonneg (supNormPos_nonneg isBoundedContOnPos_sin.2)
    (inv_nonneg.mpr (Real.rpow_nonneg (by positivity) ν))
  have hdom₁ : Summable (fun k : ℤ ↦ c₁ * |χ (Real.exp (-k) * x ^ w)|) :=
    (hχ.summable_abs hxw_pos).mul_left c₁
  have hdom₂ : Summable (fun k : ℤ ↦
      c₂ * (|χ (Real.exp (-k) * x ^ w)| * |(k : ℝ) - Real.log (x ^ w)| ^ ν)) :=
    (summable_abs_mul_rpow_of_expAbsMoment_lt_top hM hxw_pos).mul_left c₂
  have hterm : ∀ k : ℤ,
      ‖χ (Real.exp (-k) * x ^ w) *
        (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), Real.sin (Real.exp u))‖ ≤
      c₁ * |χ (Real.exp (-k) * x ^ w)| +
        c₂ * (|χ (Real.exp (-k) * x ^ w)| * |(k : ℝ) - Real.log (x ^ w)| ^ ν) := by
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    have h1_nonneg : 0 ≤ c₁ * |χ (Real.exp (-k) * x ^ w)| := by positivity
    have h2_nonneg :
        0 ≤ c₂ * (|χ (Real.exp (-k) * x ^ w)| * |(k : ℝ) - Real.log (x ^ w)| ^ ν) :=
      mul_nonneg hc₂_nonneg (by positivity)
    by_cases hk : (w / 2) * Real.log x < (k : ℝ)
    · have hle_ab : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w :=
        div_le_div_of_nonneg_right (by linarith) hw.le
      have hdiv_gt : Real.log x / 2 < (k : ℝ) / w := by
        rw [lt_div_iff₀ hw]
        linarith
      have hexp_le : Real.exp (-((k : ℝ) / w)) ≤ Real.exp (-(Real.log x / 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg hdiv_gt.le)
      have hint_le :
          |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), Real.sin (Real.exp u)| ≤ c₁ := by
        rw [abs_mul, abs_of_pos hw]
        calc
          w * |∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), Real.sin (Real.exp u)|
              ≤ w * (2 * Real.exp (-((k : ℝ) / w))) :=
            mul_le_mul_of_nonneg_left (abs_intervalIntegral_sin_exp_le hle_ab) hw.le
          _ = 2 * w * Real.exp (-((k : ℝ) / w)) := by ring
          _ ≤ c₁ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      calc
        |χ (Real.exp (-k) * x ^ w)| *
            |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), Real.sin (Real.exp u)|
            ≤ c₁ * |χ (Real.exp (-k) * x ^ w)| := by
          rw [mul_comm c₁]
          exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
        _ ≤ _ := le_add_of_nonneg_right h2_nonneg
    · push Not at hk
      have hint_le :
          |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), Real.sin (Real.exp u)| ≤ Fsup :=
        abs_mul_intervalIntegral_comp_exp_le hsin_sig hw k
      have hdist_ge : (w / 2) * Real.log x ≤ |(k : ℝ) - Real.log (x ^ w)| := by
        rw [Real.log_rpow hx_pos]
        have hneg : (k : ℝ) - w * Real.log x ≤ -((w / 2) * Real.log x) := by linarith
        have hnonpos : (k : ℝ) - w * Real.log x ≤ 0 := by linarith [mul_pos (half_pos hw) hlog_pos]
        rw [abs_of_nonpos hnonpos]
        linarith
      have hwlog_pos : 0 < ((w / 2) * Real.log x) ^ ν :=
        Real.rpow_pos_of_pos (mul_pos (half_pos hw) hlog_pos) ν
      have h1_le : 1 ≤ (((w / 2) * Real.log x) ^ ν)⁻¹ * |(k : ℝ) - Real.log (x ^ w)| ^ ν := by
        have hrpow_le : ((w / 2) * Real.log x) ^ ν ≤ |(k : ℝ) - Real.log (x ^ w)| ^ ν :=
          Real.rpow_le_rpow (by positivity) hdist_ge hν_pos.le
        rwa [← inv_mul_cancel₀ hwlog_pos.ne', mul_le_mul_iff_right₀ (inv_pos.mpr hwlog_pos)]
      have hbound₂ :
          |χ (Real.exp (-k) * x ^ w)| *
            |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), Real.sin (Real.exp u)| ≤
          c₂ * (|χ (Real.exp (-k) * x ^ w)| * |(k : ℝ) - Real.log (x ^ w)| ^ ν) := by
        calc
          |χ (Real.exp (-k) * x ^ w)| *
              |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), Real.sin (Real.exp u)|
              ≤ |χ (Real.exp (-k) * x ^ w)| * Fsup :=
            mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
          _ = (Fsup * |χ (Real.exp (-k) * x ^ w)|) * 1 := by ring
          _ ≤ (Fsup * |χ (Real.exp (-k) * x ^ w)|) *
                ((((w / 2) * Real.log x) ^ ν)⁻¹ * |(k : ℝ) - Real.log (x ^ w)| ^ ν) :=
            mul_le_mul_of_nonneg_left h1_le
              (mul_nonneg (supNormPos_nonneg isBoundedContOnPos_sin.2) (abs_nonneg _))
          _ = c₂ * (|χ (Real.exp (-k) * x ^ w)| * |(k : ℝ) - Real.log (x ^ w)| ^ ν) := by
            dsimp [c₂]
            ring
      exact hbound₂.trans (le_add_of_nonneg_left h1_nonneg)
  rw [Real.norm_eq_abs, kantorovichExpSeries_def]
  calc
    |∑' k : ℤ, χ (Real.exp (-k) * x ^ w) *
        (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), Real.sin (Real.exp u))|
        ≤ ∑' k : ℤ, ‖χ (Real.exp (-k) * x ^ w) *
            (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), Real.sin (Real.exp u))‖ :=
      norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' k : ℤ, (c₁ * |χ (Real.exp (-k) * x ^ w)| +
          c₂ * (|χ (Real.exp (-k) * x ^ w)| * |(k : ℝ) - Real.log (x ^ w)| ^ ν)) :=
      hsum.norm.tsum_le_tsum hterm (hdom₁.add hdom₂)
    _ = c₁ * (∑' k : ℤ, |χ (Real.exp (-k) * x ^ w)|) +
          c₂ * (∑' k : ℤ, |χ (Real.exp (-k) * x ^ w)| * |(k : ℝ) - Real.log (x ^ w)| ^ ν) := by
      rw [hdom₁.tsum_add hdom₂, tsum_mul_left, tsum_mul_left]
    _ ≤ c₁ * M₀ + c₂ * Mν :=
      add_le_add (mul_le_mul_of_nonneg_left (hχ.tsum_abs_le hxw_pos) hc₁_nonneg)
        (mul_le_mul_of_nonneg_left (tsum_abs_mul_rpow_le_toReal hM hxw_pos) hc₂_nonneg)
    _ = B x := by rfl

/-- Uniform error lower bound for $\sin \in C(\mathbb{R}^+)$: for every exponential sampling kernel
$\chi$ and every scale $w > 0$, $\|\sin - I_w^\chi \sin\|_\infty \ge 1$. -/
theorem one_le_supNormPos_sin_sub_kantorovichExpSeries {χ : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ) {w : ℝ} (hw : 0 < w) :
    1 ≤ supNormPos (fun x ↦ Real.sin x - kantorovichExpSeries χ w Real.sin x) := by
  let S : ℝ := supNormPos (fun x ↦ Real.sin x - kantorovichExpSeries χ w Real.sin x)
  have hdiff_bdd : IsBoundedOnPos (fun x ↦ Real.sin x - kantorovichExpSeries χ w Real.sin x) := by
    have hkant_bdd : IsBoundedOnPos (kantorovichExpSeries χ w Real.sin) :=
      isBoundedOnPos_iff.mpr ⟨(expAbsMoment 0 χ).toReal * supNormPos Real.sin, fun x hx ↦
        abs_kantorovichExpSeries_le hχ isBoundedContOnPos_sin.isBoundedMeasurableSignal hw hx⟩
    exact isBoundedContOnPos_sin.2.sub hkant_bdd
  by_contra! hlt
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp (tendsto_kantorovichExpSeries_sin_atTop hχ hw)
    (1 - S) (sub_pos.mpr hlt)
  obtain ⟨n, hn⟩ := exists_nat_gt (max X 1 / (2 * Real.pi))
  let x : ℝ := Real.pi / 2 + (n : ℝ) * (2 * Real.pi)
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hx_gt_max : max X 1 < x := by
    have hmul : max X 1 < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ hpi2).mp hn
    dsimp [x]
    linarith [Real.pi_pos]
  have hx_pos : 0 < x := zero_lt_one.trans ((le_max_right X 1).trans_lt hx_gt_max)
  have hx_ge_X : X ≤ x := ((le_max_left X 1).trans_lt hx_gt_max).le
  have hsmall := hX x hx_ge_X
  rw [Real.dist_eq, sub_zero] at hsmall
  have hsin_x : Real.sin x = 1 := by
    dsimp [x]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hle_S : |1 - kantorovichExpSeries χ w Real.sin x| ≤ S := by
    simpa [S, hsin_x] using abs_le_supNormPos hdiff_bdd hx_pos
  have htri : 1 - |kantorovichExpSeries χ w Real.sin x| ≤
      |1 - kantorovichExpSeries χ w Real.sin x| := by
    simpa using abs_sub_abs_le_abs_sub (1 : ℝ) (kantorovichExpSeries χ w Real.sin x)
  linarith

/-- Failure of uniform convergence on $C(\mathbb{R}^+)$: for every exponential sampling kernel
$\chi$, $\| \sin - I_w^\chi \sin \|_\infty$ does not converge to $0$ as $w \to \infty$. -/
theorem not_tendsto_supNormPos_sin_sub_kantorovichExpSeries {χ : ℝ → ℝ}
    (hχ : IsExpSamplingKernel χ) :
    ¬ Tendsto (fun w : ℝ ↦ supNormPos (fun x ↦ Real.sin x - kantorovichExpSeries χ w Real.sin x))
      atTop (𝓝 0) := by
  intro htend
  obtain ⟨W, hW⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  let w : ℝ := max W 1
  have hw_pos : 0 < w := zero_lt_one.trans_le (le_max_right W 1)
  have h1 := one_le_supNormPos_sin_sub_kantorovichExpSeries hχ hw_pos
  have h2 := hW w (le_max_left W 1)
  rw [Real.dist_eq, sub_zero] at h2
  linarith [le_abs_self (supNormPos (fun x ↦ Real.sin x - kantorovichExpSeries χ w Real.sin x))]

/-! ### Linear prediction of signals from past local averages -/

/-- When $\mathrm{tsupport}\,\chi \subseteq (1, \infty)$ and $t > 0$, all terms of the Kantorovich
exponential sampling series with $k \ge w \log t$ vanish, leaving the truncated series over
$k < w \log t$. -/
theorem kantorovichExpSeries_eq_tsum_lt_of_tsupport_subset_Ioi_one
    {χ : ℝ → ℝ} (f : ℝ → ℝ) (hsupp : tsupport χ ⊆ Ioi 1)
    (w : ℝ) {t : ℝ} (ht : 0 < t) :
    kantorovichExpSeries χ w f t =
      ∑' k : {k : ℤ // (k : ℝ) < w * Real.log t},
        χ (Real.exp (-k.1) * t ^ w) *
          (w * ∫ u in ((k.1 : ℝ) / w)..(((k.1 : ℝ) + 1) / w), f (Real.exp u)) := by
  rw [kantorovichExpSeries_def]
  refine (Subtype.val_injective.tsum_eq ?_).symm
  intro k hk
  have hχk : χ (Real.exp (-k) * t ^ w) ≠ 0 := left_ne_zero_of_mul (Function.mem_support.mp hk)
  have hmem : Real.exp (-k) * t ^ w ∈ tsupport χ := subset_tsupport χ hχk
  have hgt1 : 1 < Real.exp (-k) * t ^ w := hsupp hmem
  rw [Real.rpow_def_of_pos ht, ← Real.exp_add, Real.one_lt_exp_iff] at hgt1
  exact ⟨⟨k, by linarith⟩, rfl⟩

/-- When $\mathrm{tsupport}\,\chi \subseteq (e, \infty)$ and $t > 0$, all terms of the Kantorovich
exponential sampling series with $k \ge \lfloor w \log t \rfloor$ vanish, leaving the truncated
series over $k \le \lfloor w \log t \rfloor - 1$. -/
theorem kantorovichExpSeries_eq_tsum_le_floor_sub_one_of_tsupport_subset_Ioi_exp_one
    {χ : ℝ → ℝ} (f : ℝ → ℝ) (hsupp : tsupport χ ⊆ Ioi (Real.exp 1))
    (w : ℝ) {t : ℝ} (ht : 0 < t) :
    kantorovichExpSeries χ w f t =
      ∑' k : {k : ℤ // k ≤ ⌊w * Real.log t⌋ - 1},
        χ (Real.exp (-k.1) * t ^ w) *
          (w * ∫ u in ((k.1 : ℝ) / w)..(((k.1 : ℝ) + 1) / w), f (Real.exp u)) := by
  rw [kantorovichExpSeries_def]
  refine (Subtype.val_injective.tsum_eq ?_).symm
  intro k hk
  have hχk : χ (Real.exp (-k) * t ^ w) ≠ 0 := left_ne_zero_of_mul (Function.mem_support.mp hk)
  have hmem : Real.exp (-k) * t ^ w ∈ tsupport χ := subset_tsupport χ hχk
  have hgte : Real.exp 1 < Real.exp (-k) * t ^ w := hsupp hmem
  rw [Real.rpow_def_of_pos ht, ← Real.exp_add, Real.exp_lt_exp] at hgte
  have hfloor : k + 1 ≤ ⌊w * Real.log t⌋ :=
    Int.le_floor.mpr (by push_cast; linarith)
  exact ⟨⟨k, by omega⟩, rfl⟩

/-- Causal past-only dependence for $w \log t \in \mathbb{Z}$: if
$\mathrm{tsupport}\,\chi \subseteq (1, \infty)$, $w > 0$, $t > 0$, and $w \log t \in \mathbb{Z}$,
then $(I_w^\chi f)(t)$ depends only on the values of $f$ strictly in the past $(0, t)$. -/
theorem kantorovichExpSeries_congr_Ioo_of_tsupport_subset_Ioi_one
    {χ f g : ℝ → ℝ} (hsupp : tsupport χ ⊆ Ioi 1)
    {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (hint : ∃ m : ℤ, w * Real.log t = m)
    (hfg : EqOn f g (Ioo 0 t)) :
    kantorovichExpSeries χ w f t = kantorovichExpSeries χ w g t := by
  rw [kantorovichExpSeries_eq_tsum_lt_of_tsupport_subset_Ioi_one f hsupp w ht,
    kantorovichExpSeries_eq_tsum_lt_of_tsupport_subset_Ioi_one g hsupp w ht]
  obtain ⟨m, hm⟩ := hint
  congr 1
  ext ⟨k, hk⟩
  congr 2
  have hkm : k < m := by
    exact_mod_cast (hk.trans_eq hm)
  have hk1_le : ((k : ℝ) + 1) / w ≤ Real.log t := by
    rw [div_le_iff₀ hw, mul_comm, hm]
    have hle : k + 1 ≤ m := by omega
    exact_mod_cast hle
  have hab : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w :=
    div_le_div_of_nonneg_right (by linarith) hw.le
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ ((k : ℝ) + 1) / w := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with u hu hmem
  rw [uIoc_of_le hab] at hmem
  have hu_lt : u < Real.log t := (lt_of_le_of_ne hmem.2 hu).trans_le hk1_le
  have hexp_lt : Real.exp u < t := by
    simpa [Real.exp_log ht] using Real.exp_lt_exp.mpr hu_lt
  exact hfg ⟨Real.exp_pos u, hexp_lt⟩

/-- Strictly causal past-horizon dependence for $w \log t \notin \mathbb{Z}$: if
$\mathrm{tsupport}\,\chi \subseteq (e, \infty)$, $w > 0$, $t > 0$, and
$w \log t \notin \mathbb{Z}$, then the cutoff horizon $t_0 = e^{\lfloor w \log t \rfloor / w}$
satisfies $t_0 < t$ and $(I_w^\chi f)(t)$ depends only on the values of $f$ on $(0, t_0)$. -/
theorem kantorovichExpSeries_congr_Ioo_of_tsupport_subset_Ioi_exp_one
    {χ f g : ℝ → ℝ} (hsupp : tsupport χ ⊆ Ioi (Real.exp 1))
    {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (hnint : ¬ ∃ m : ℤ, w * Real.log t = m)
    (hfg : EqOn f g (Ioo 0 (Real.exp ((⌊w * Real.log t⌋ : ℝ) / w)))) :
    Real.exp ((⌊w * Real.log t⌋ : ℝ) / w) < t ∧
      kantorovichExpSeries χ w f t = kantorovichExpSeries χ w g t := by
  have hfloor_lt : (⌊w * Real.log t⌋ : ℝ) < w * Real.log t := by
    refine lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hnint ⟨⌊w * Real.log t⌋, heq.symm⟩
  have hdiv_lt : (⌊w * Real.log t⌋ : ℝ) / w < Real.log t :=
    (div_lt_iff₀ hw).mpr (by linarith)
  have ht0_lt : Real.exp ((⌊w * Real.log t⌋ : ℝ) / w) < t := by
    simpa [Real.exp_log ht] using Real.exp_lt_exp.mpr hdiv_lt
  refine ⟨ht0_lt, ?_⟩
  rw [kantorovichExpSeries_eq_tsum_le_floor_sub_one_of_tsupport_subset_Ioi_exp_one f hsupp w ht,
    kantorovichExpSeries_eq_tsum_le_floor_sub_one_of_tsupport_subset_Ioi_exp_one g hsupp w ht]
  congr 1
  ext ⟨k, hk⟩
  congr 2
  have hk1_le : ((k : ℝ) + 1) / w ≤ (⌊w * Real.log t⌋ : ℝ) / w := by
    refine div_le_div_of_nonneg_right ?_ hw.le
    have hle : k + 1 ≤ ⌊w * Real.log t⌋ := by omega
    exact_mod_cast hle
  have hab : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w :=
    div_le_div_of_nonneg_right (by linarith) hw.le
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ ((k : ℝ) + 1) / w := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with u hu hmem
  rw [uIoc_of_le hab] at hmem
  have hu_lt : u < (⌊w * Real.log t⌋ : ℝ) / w := (lt_of_le_of_ne hmem.2 hu).trans_le hk1_le
  exact hfg ⟨Real.exp_pos u, Real.exp_lt_exp.mpr hu_lt⟩

/-- Finite-horizon linear prediction under compact kernel support: if $\chi$ has compact support
contained in $(1, \infty)$ and $t > 0$, then $(I_w^\chi f)(t)$ reduces to a finite sum over an
integer interval $[a, b]$ of past indices $k < w \log t$. -/
theorem exists_finset_kantorovichExpSeries_of_hasCompactSupport
    {χ : ℝ → ℝ} (hcomp : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Ioi 1)
    (f : ℝ → ℝ) (w : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ a b : ℤ, (∀ k ∈ Finset.Icc a b, (k : ℝ) < w * Real.log t) ∧
      kantorovichExpSeries χ w f t =
        ∑ k ∈ Finset.Icc a b,
          χ (Real.exp (-k) * t ^ w) *
            (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), f (Real.exp u)) := by
  obtain ⟨R, hR⟩ := hcomp.isCompact.bddAbove
  let R' : ℝ := max R 2
  have hR'_pos : 0 < R' := by positivity
  let a : ℤ := ⌊w * Real.log t - Real.log R'⌋
  let b : ℤ := ⌈w * Real.log t⌉ - 1
  refine ⟨a, b, fun k hk ↦ ?_, ?_⟩
  · have hkb : k ≤ ⌈w * Real.log t⌉ - 1 := (Finset.mem_Icc.mp hk).2
    have hlt_ceil : (k : ℝ) < (⌈w * Real.log t⌉ : ℝ) := by
      have hk_lt : k < ⌈w * Real.log t⌉ := by omega
      exact_mod_cast hk_lt
    by_contra! hge
    have hceil_le : ⌈w * Real.log t⌉ ≤ k := Int.ceil_le.mpr hge
    omega
  · rw [kantorovichExpSeries_def, tsum_eq_sum (s := Finset.Icc a b)]
    intro k hk
    by_contra hne
    have hχk : χ (Real.exp (-k) * t ^ w) ≠ 0 := left_ne_zero_of_mul hne
    have hmem : Real.exp (-k) * t ^ w ∈ tsupport χ := subset_tsupport χ hχk
    have hgt1 : 1 < Real.exp (-k) * t ^ w := hsupp hmem
    have hleR' : Real.exp (-k) * t ^ w ≤ R' := (hR hmem).trans (le_max_left R 2)
    have hexp_eq : Real.exp (-k) * t ^ w = Real.exp (-(k : ℝ) + Real.log t * w) := by
      rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
    rw [hexp_eq, Real.one_lt_exp_iff] at hgt1
    have hlog_le : -(k : ℝ) + Real.log t * w ≤ Real.log R' := by
      rw [← Real.exp_le_exp, Real.exp_log hR'_pos, ← hexp_eq]
      exact hleR'
    have hka : a ≤ k := by
      have h1 : (a : ℝ) ≤ w * Real.log t - Real.log R' := Int.floor_le _
      have h2 : (a : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast h2
    have hkb : k ≤ b := by
      dsimp [b]
      have hk_lt_ceil : k < ⌈w * Real.log t⌉ := by
        have h1 : (k : ℝ) < w * Real.log t := by linarith
        have h2 : w * Real.log t ≤ (⌈w * Real.log t⌉ : ℝ) := Int.le_ceil _
        exact_mod_cast h1.trans_le h2
      omega
    exact hk (Finset.mem_Icc.mpr ⟨hka, hkb⟩)

end Papers.arxiv_2102_04398
