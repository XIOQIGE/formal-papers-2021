module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samala Rathan, Deepit Shah, "Construction
   and comparative study of Euler method with adaptive IQ and IMQ-RBFs", arXiv:2105.05446,
   https://arxiv.org/abs/2105.05446, DOI: https://doi.org/10.1007/s40819-022-01423-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05446.ImqOptimalConsistency
public import Papers.arxiv_2105_05446.IqOptimalConsistency
public import Papers.arxiv_2105_05446.RbfConvergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Source-Errata Counterexamples for Adaptive RBF Euler Methods (`arXiv:2105.05446`)

Compiling counterexamples on genuine $C^\infty$ initial value problems (`IsIvpSolutionOn`) for
the formula and statement discrepancies in Samala Rathan and Deepit Shah, *Construction and
comparative study of Euler method with adaptive IQ and IMQ-RBFs*
(`Adaptive-Euler.tex`, `arXiv:2105.05446`). Every witness satisfies
all standing and local assumptions of Section 3 ($u \in C^\infty[a, b]$, $f \in C^\infty$, exact
IVP solution, nonzero/positive step size, valid Lipschitz bound, and $u(t) \ne 0$ where needed).

## Main declarations

* **Printed expressions**:
  `Papers.arxiv_2105_05446.imqPaperTruncTaylorMain`,
  `Papers.arxiv_2105_05446.imqPaperOptParam3`,
  `Papers.arxiv_2105_05446.imqPaperEpsSqPlus`,
  `Papers.arxiv_2105_05446.imqPaperProdBound`,
  `Papers.arxiv_2105_05446.iqPaperProdBound`.
* **Section 3.1**:
  `Papers.arxiv_2105_05446.erratum_imq_trunc_taylor_line242`,
  `Papers.arxiv_2105_05446.erratum_imq_optParam3_line256`,
  `Papers.arxiv_2105_05446.erratum_imq_epsSqPlus_line276`,
  `Papers.arxiv_2105_05446.erratum_imq_epsSqMinus_denom_line289`,
  `Papers.arxiv_2105_05446.erratum_modImq_trunc_line316`,
  `Papers.arxiv_2105_05446.erratum_modImq_fd_step_line329`.
* **Section 3.2**:
  `Papers.arxiv_2105_05446.erratum_iq_trunc_line365`,
  `Papers.arxiv_2105_05446.erratum_iq_optParam3_line376`,
  `Papers.arxiv_2105_05446.erratum_iq_optParam3_limit_line380`,
  `Papers.arxiv_2105_05446.erratum_iq_C1_ref_line431`.
* **Sections 4.1 & 4.2**:
  `Papers.arxiv_2105_05446.erratum_imq_prod_pow_exceeds_exp_line485`,
  `Papers.arxiv_2105_05446.erratum_iq_prod_pow_exceeds_exp_line534`,
  `Papers.arxiv_2105_05446.erratum_iq_index_line533`,
  `Papers.arxiv_2105_05446.erratum_fixed_step_neg_eps_bound_lines494_539`,
  `Papers.arxiv_2105_05446.erratum_neg_eps_exp_bound_all_steps_lines494_539`.

## Source correspondence

`Adaptive-Euler.tex`: `` (line 242), lines 256–257,
272, 276, 279, 284, 289, 316, 329 (3.1); lines 365, 376, 380, 431 (3.2);
lines 485, 494, 533–539 (4.1 & 4.2).

## Formalization Notes

None (counterexamples for errata documented in `ImqConsistency`, `TableOneAndModifiedConsistency`,
`ImqOptimalConsistency`, `IqConsistency`, `IqOptimalConsistency`,
`AdaptiveParametersAndRollouts`, and `RbfConvergence`).
-/

public section

namespace Papers.arxiv_2105_05446

open Filter Asymptotics
open scoped Topology

/-! ### 1. Printed Paper Expressions -/

/-- Literal IMQ Taylor main part printed in `` (line 242). -/
noncomputable def imqPaperTruncTaylorMain (u u' u'' u''' u4 u5 epsSq h : ℝ) : ℝ :=
  h * (u'' / 2 + u * epsSq / 2) + h ^ 2 * (u''' / 6 + u' * epsSq / 2) +
    h ^ 3 * (u4 / 24 - 3 * u * epsSq ^ 2 / 8) + h ^ 4 * (u5 / 120 - 3 * u' * epsSq ^ 2 / 8)

/-- Definitional unfolding of `imqPaperTruncTaylorMain`. -/
theorem imqPaperTruncTaylorMain_def (u u' u'' u''' u4 u5 epsSq h : ℝ) :
    imqPaperTruncTaylorMain u u' u'' u''' u4 u5 epsSq h =
      h * (u'' / 2 + u * epsSq / 2) + h ^ 2 * (u''' / 6 + u' * epsSq / 2) +
        h ^ 3 * (u4 / 24 - 3 * u * epsSq ^ 2 / 8) +
        h ^ 4 * (u5 / 120 - 3 * u' * epsSq ^ 2 / 8) := by rfl

/-- Evaluation formula for `imqPaperTruncTaylorMain`. -/
@[simp, grind =]
theorem imqPaperTruncTaylorMain_apply (u u' u'' u''' u4 u5 epsSq h : ℝ) :
    imqPaperTruncTaylorMain u u' u'' u''' u4 u5 epsSq h =
      h * (u'' / 2 + u * epsSq / 2) + h ^ 2 * (u''' / 6 + u' * epsSq / 2) +
        h ^ 3 * (u4 / 24 - 3 * u * epsSq ^ 2 / 8) +
        h ^ 4 * (u5 / 120 - 3 * u' * epsSq ^ 2 / 8) := by rfl

/-- Literal $O(h^3)$ IMQ shape parameter printed on lines 256–257 (and line 380). -/
noncomputable def imqPaperOptParam3 (u u' u'' u''' h : ℝ) : ℝ :=
  -(3 * u'' + h * u''') / (3 * (u + h * u'))

/-- Definitional unfolding of `imqPaperOptParam3`. -/
theorem imqPaperOptParam3_def (u u' u'' u''' h : ℝ) :
    imqPaperOptParam3 u u' u'' u''' h =
      -(3 * u'' + h * u''') / (3 * (u + h * u')) := by rfl

/-- Evaluation formula for `imqPaperOptParam3`. -/
@[simp, grind =]
theorem imqPaperOptParam3_apply (u u' u'' u''' h : ℝ) :
    imqPaperOptParam3 u u' u'' u''' h =
      -(3 * u'' + h * u''') / (3 * (u + h * u')) := by rfl

/-- Literal $O(h^4)$ branch $\varepsilon^{2+}$ for IMQ-RBF Euler printed on lines 272 and 276. -/
noncomputable def imqPaperEpsSqPlus (u u' u'' u''' u4 h : ℝ) : ℝ :=
  (6 * (u + h * u') - Real.sqrt (36 * (u + h * u') ^ 2 +
    9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u)

/-- Definitional unfolding of `imqPaperEpsSqPlus`. -/
theorem imqPaperEpsSqPlus_def (u u' u'' u''' u4 h : ℝ) :
    imqPaperEpsSqPlus u u' u'' u''' u4 h =
      (6 * (u + h * u') - Real.sqrt (36 * (u + h * u') ^ 2 +
        9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u) := by rfl

/-- Evaluation formula for `imqPaperEpsSqPlus`. -/
@[simp, grind =]
theorem imqPaperEpsSqPlus_apply (u u' u'' u''' u4 h : ℝ) :
    imqPaperEpsSqPlus u u' u'' u''' u4 h =
      (6 * (u + h * u') - Real.sqrt (36 * (u + h * u') ^ 2 +
        9 * h ^ 2 * u * (12 * u'' + 4 * h * u''' + h ^ 2 * u4))) / (9 * h ^ 2 * u) := by rfl

/-- Literal IMQ inductive global-error upper bound printed on line 485 (`^{n-j}` on the
numerator factor `(1 + h (1 + ε_m^2 h^2) L_f)^{n-j}` inside `\prod_{m=j}^{n-1}`). -/
noncomputable def imqPaperProdBound (epsSeq : ℕ → ℝ) (h Lf E0 : ℝ) (τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, imqAmpFactor (epsSeq j) h Lf) * E0 + h * ∑ j ∈ Finset.Ico 1 n,
    (∏ m ∈ Finset.Ico j n,
      (1 + h * (1 + epsSeq m * h ^ 2) * Lf) ^ (n - j) / Real.sqrt (1 + epsSeq m * h ^ 2)) *
      |τ (j - 1)| +
    h * |τ (n - 1)|

/-- Definitional unfolding of `imqPaperProdBound`. -/
theorem imqPaperProdBound_def (epsSeq : ℕ → ℝ) (h Lf E0 : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    imqPaperProdBound epsSeq h Lf E0 τ n =
      (∏ j ∈ Finset.range n, imqAmpFactor (epsSeq j) h Lf) * E0 + h * ∑ j ∈ Finset.Ico 1 n,
        (∏ m ∈ Finset.Ico j n,
          (1 + h * (1 + epsSeq m * h ^ 2) * Lf) ^ (n - j) / Real.sqrt (1 + epsSeq m * h ^ 2)) *
          |τ (j - 1)| +
        h * |τ (n - 1)| := by rfl

/-- Evaluation formula for `imqPaperProdBound`. -/
@[simp, grind =]
theorem imqPaperProdBound_apply (epsSeq : ℕ → ℝ) (h Lf E0 : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    imqPaperProdBound epsSeq h Lf E0 τ n =
      (∏ j ∈ Finset.range n, imqAmpFactor (epsSeq j) h Lf) * E0 + h * ∑ j ∈ Finset.Ico 1 n,
        (∏ m ∈ Finset.Ico j n,
          (1 + h * (1 + epsSeq m * h ^ 2) * Lf) ^ (n - j) / Real.sqrt (1 + epsSeq m * h ^ 2)) *
          |τ (j - 1)| +
        h * |τ (n - 1)| := by rfl

/-- Literal IQ inductive global-error upper bound printed on lines 533–534 (`ε_n^2` in the `E₀`
product and `^{n-j}` on the numerator factor `(2 + h (1 + ε_m^2 h^2)(2 + ε_m^2 h^2) L_f)^{n-j}`
inside `\prod_{m=j}^{n-1}`). -/
noncomputable def iqPaperProdBound (epsSeq : ℕ → ℝ) (h Lf E0 : ℝ) (τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ _j ∈ Finset.range n, iqAmpFactor (epsSeq n) h Lf) * E0 + h * ∑ j ∈ Finset.Ico 1 n,
    (∏ m ∈ Finset.Ico j n,
      (2 + h * (1 + epsSeq m * h ^ 2) * (2 + epsSeq m * h ^ 2) * Lf) ^ (n - j) /
        (2 * (1 + epsSeq m * h ^ 2))) * |τ (j - 1)| +
    h * |τ (n - 1)|

/-- Definitional unfolding of `iqPaperProdBound`. -/
theorem iqPaperProdBound_def (epsSeq : ℕ → ℝ) (h Lf E0 : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    iqPaperProdBound epsSeq h Lf E0 τ n =
      (∏ _j ∈ Finset.range n, iqAmpFactor (epsSeq n) h Lf) * E0 + h * ∑ j ∈ Finset.Ico 1 n,
        (∏ m ∈ Finset.Ico j n,
          (2 + h * (1 + epsSeq m * h ^ 2) * (2 + epsSeq m * h ^ 2) * Lf) ^ (n - j) /
            (2 * (1 + epsSeq m * h ^ 2))) * |τ (j - 1)| +
        h * |τ (n - 1)| := by rfl

/-- Evaluation formula for `iqPaperProdBound`. -/
@[simp, grind =]
theorem iqPaperProdBound_apply (epsSeq : ℕ → ℝ) (h Lf E0 : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    iqPaperProdBound epsSeq h Lf E0 τ n =
      (∏ _j ∈ Finset.range n, iqAmpFactor (epsSeq n) h Lf) * E0 + h * ∑ j ∈ Finset.Ico 1 n,
        (∏ m ∈ Finset.Ico j n,
          (2 + h * (1 + epsSeq m * h ^ 2) * (2 + epsSeq m * h ^ 2) * Lf) ^ (n - j) /
            (2 * (1 + epsSeq m * h ^ 2))) * |τ (j - 1)| +
        h * |τ (n - 1)| := by rfl

/-! ### 2. Standing IVP Witnesses and Asymptotic Helpers -/

private lemma exp_ivp_standing : ContDiff ℝ ⊤ Real.exp ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) ∧
    IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧ ∀ k : ℕ, iteratedDeriv k Real.exp 0 = 1 :=
  ⟨Real.contDiff_exp, contDiff_snd,
    isIvpSolutionOn_iff.mpr ⟨Real.exp_zero, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩,
    fun k ↦ by rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]⟩

private lemma affine_ivp_standing : ContDiff ℝ ⊤ (fun t : ℝ ↦ t + 1) ∧
    ContDiff ℝ ⊤ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ∧ IsIvpSolutionOn (fun _ _ ↦ 1) 0 1 1 (· + 1) :=
  ⟨contDiff_id.add contDiff_const, contDiff_const,
    isIvpSolutionOn_iff.mpr
      ⟨by norm_num, fun t _ ↦ ((hasDerivAt_id t).add_const 1).hasDerivWithinAt⟩⟩

private lemma const_ivp_standing (a b c : ℝ) : ContDiff ℝ ⊤ (fun _ : ℝ ↦ c) ∧
    ContDiff ℝ ⊤ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) ∧ IsIvpSolutionOn (fun _ _ ↦ 0) a b c (fun _ ↦ c) ∧
    ∀ t x y : ℝ, |(fun _ _ : ℝ ↦ (0 : ℝ)) t x - (fun _ _ : ℝ ↦ (0 : ℝ)) t y| ≤ 0 * |x - y| :=
  ⟨contDiff_const, contDiff_const,
    isIvpSolutionOn_iff.mpr ⟨rfl, fun t _ ↦ hasDerivWithinAt_const t (Set.Icc a b) c⟩,
    fun _ _ _ ↦ by simp⟩

private lemma tendsto_cont_zero {g : ℝ → ℝ} (L : ℝ) (hg : Continuous g) (hL : g 0 = L) :
    Tendsto g (𝓝[≠] 0) (𝓝 L) := hL ▸ (hg.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_div_pow_zero_of_isBigO {g : ℝ → ℝ} {k m : ℕ} (hkm : k < m)
    (hbig : g =O[𝓝[≠] 0] fun h ↦ h ^ m) : Tendsto (fun h ↦ g h / h ^ k) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  refine (Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩ : (fun h ↦ g h / h ^ k) =O[𝓝[≠] 0]
      fun h ↦ h ^ (m - k)).trans_tendsto
    (tendsto_cont_zero 0 (by fun_prop) (zero_pow (Nat.sub_ne_zero_of_lt hkm)))
  filter_upwards [self_mem_nhdsWithin, hC] with h (hne : h ≠ 0) hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow, abs_pow,
    div_le_iff₀ (pow_pos (abs_pos.mpr hne) k)]
  calc |g h| ≤ C * |h| ^ m := by simpa [Real.norm_eq_abs, abs_pow] using hh
    _ = C * |h| ^ (m - k) * |h| ^ k := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkm.le]

private lemma not_isBigO_pow_succ_of_div_tendsto {g : ℝ → ℝ} {k : ℕ} {L : ℝ}
    (hlim : Tendsto (fun h ↦ g h / h ^ k) (𝓝[≠] 0) (𝓝 L)) (hL : L ≠ 0) :
    ¬ (g =O[𝓝[≠] 0] fun h ↦ h ^ (k + 1)) := fun hbig ↦
  hL (tendsto_nhds_unique hlim (tendsto_div_pow_zero_of_isBigO (Nat.lt_succ_self k) hbig))

private lemma exp_rem_div_sq_tendsto_zero {err : (ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ}
    {main : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {epsSq : ℝ → ℝ} {L : ℝ}
    (hbound : ∃ C ≥ 0, ∀ t ∈ Set.Icc (-1 / 2) (1 / 2), ∀ e h : ℝ,
      t + h ∈ Set.Icc (-1 / 2) (1 / 2) → h ≠ 0 → |e| ≤ |L| + 1 → |e * h ^ 2| ≤ 1 / 2 →
      |err Real.exp (fun _ y ↦ y) e h t - main (Real.exp t) (Real.exp t)
        (iteratedDerivWithin 2 Real.exp (Set.Icc (-1 / 2) (1 / 2)) t)
        (iteratedDerivWithin 3 Real.exp (Set.Icc (-1 / 2) (1 / 2)) t)
        (iteratedDerivWithin 4 Real.exp (Set.Icc (-1 / 2) (1 / 2)) t)
        (iteratedDerivWithin 5 Real.exp (Set.Icc (-1 / 2) (1 / 2)) t) e h| ≤ C * |h| ^ 5)
    (htend : Tendsto epsSq (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun h ↦ (err Real.exp (fun _ y ↦ y) (epsSq h) h 0 -
      main 1 1 1 1 1 1 (epsSq h) h) / h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hbound
  have heps_bd : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |epsSq h| ≤ |L| + 1 :=
    (htend.eventually (Metric.closedBall_mem_nhds L zero_lt_one)).mono fun h hh ↦ by
      rw [Real.dist_eq, abs_le] at hh
      exact abs_le.mpr ⟨by linarith [neg_abs_le L], by linarith [le_abs_self L]⟩
  have hsq := tendsto_cont_zero (g := fun h : ℝ ↦ (|L| + 1) * h ^ 2) 0 (by fun_prop) (by simp)
  refine tendsto_div_pow_zero_of_isBigO (k := 2) (m := 5) (by omega)
    (Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds
    (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)), heps_bd,
    hsq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with h (hne : h ≠ 0) hhIoo he hh2
  have hrem := hC 0 ⟨by norm_num, by norm_num⟩ (epsSq h) h
    ⟨by linarith [hhIoo.1], by linarith [hhIoo.2]⟩ hne he
    (by rw [abs_mul, abs_sq]; exact (mul_le_mul_of_nonneg_right he (sq_nonneg h)).trans hh2.le)
  have hiter : ∀ k : ℕ, iteratedDerivWithin k Real.exp (Set.Icc (-1 / 2) (1 / 2)) 0 = 1 :=
    fun k ↦ by rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      Real.contDiff_exp.contDiffAt ⟨by norm_num, by norm_num⟩, exp_ivp_standing.2.2.2 k]
  simp only [Real.exp_zero, hiter] at hrem; simpa [Real.norm_eq_abs, abs_pow] using hrem

private lemma imq_exp_rem_div_sq_tendsto_zero {epsSq : ℝ → ℝ} {L : ℝ}
    (htend : Tendsto epsSq (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun h ↦ (imqLocalTruncError Real.exp (fun _ y ↦ y) (epsSq h) h 0 -
      imqTruncTaylorMain 1 1 1 1 1 1 (epsSq h) h) / h ^ 2) (𝓝[≠] 0) (𝓝 0) :=
  exp_rem_div_sq_tendsto_zero (by
    have hivp : IsIvpSolutionOn (fun _ y ↦ y) (-1 / 2) (1 / 2) (Real.exp (-1 / 2)) Real.exp :=
      isIvpSolutionOn_iff.mpr ⟨rfl, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
    obtain ⟨C, hC0, hC⟩ := abs_imqLocalTruncError_sub_taylorMain_le (by norm_num)
      (Real.contDiff_exp.of_le le_top).contDiffOn hivp (|L| + 1)
    exact ⟨C, hC0, fun t ht e h hth hne he hs ↦ by simpa using hC t ht e h hth hne he hs⟩) htend

/-! ### 3. Section 3.1 (``) Counterexamples -/

/-- Counterexample to `` (line 242): on $u' = u$ on $[0, 1]$, $u(0) = 1$,
$(\tau_{\mathrm{IMQ}} - \mathrm{imqPaperTruncTaylorMain}) / h^2 \to -1 \ne 0$. -/
theorem erratum_imq_trunc_taylor_line242 :
    ContDiff ℝ ⊤ Real.exp ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) ∧
      IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      Tendsto (fun h ↦ (imqLocalTruncError Real.exp (fun _ y ↦ y) 1 h 0 -
        imqPaperTruncTaylorMain 1 1 1 1 1 1 1 h) / h ^ 2) (𝓝[≠] 0) (𝓝 (-1)) ∧
      ¬ ((fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y) 1 h 0 -
        imqPaperTruncTaylorMain 1 1 1 1 1 1 1 h) =O[𝓝[≠] 0] fun h ↦ h ^ 3) := by
  have hsum : Tendsto (fun h ↦ (imqLocalTruncError Real.exp (fun _ y ↦ y) 1 h 0 -
      imqPaperTruncTaylorMain 1 1 1 1 1 1 1 h) / h ^ 2) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hdiff : Tendsto (fun h ↦ (imqTruncTaylorMain 1 1 1 1 1 1 1 h -
        imqPaperTruncTaylorMain 1 1 1 1 1 1 1 h) / h ^ 2) (𝓝[≠] 0) (𝓝 (-1)) := by
      refine (tendsto_cont_zero (-1) (by fun_prop : Continuous fun h : ℝ ↦ -1 + h ^ 2 / 2)
        (by norm_num)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hne : h ≠ 0)
      rw [imqTruncTaylorMain_apply, imqPaperTruncTaylorMain_apply]; field_simp [hne]; ring
    simpa only [← add_div, sub_add_sub_cancel, zero_add] using
      (imq_exp_rem_div_sq_tendsto_zero (epsSq := fun _ ↦ 1) tendsto_const_nhds).add hdiff
  exact ⟨exp_ivp_standing.1, exp_ivp_standing.2.1, exp_ivp_standing.2.2.1, hsum,
    not_isBigO_pow_succ_of_div_tendsto hsum (by norm_num)⟩

/-- Counterexample to lines 256–257: on $u' = u$ on $[0, 1]$, $u(0) = 1$, substituting
`imqPaperOptParam3 1 1 1 1 h` gives $\tau_{\mathrm{IMQ}} / h^2 \to 1 \ne 0$, failing $O(h^3)$. -/
theorem erratum_imq_optParam3_line256 :
    ContDiff ℝ ⊤ Real.exp ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) ∧
      IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      Tendsto (fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y)
        (imqPaperOptParam3 1 1 1 1 h) h 0 / h ^ 2) (𝓝[≠] 0) (𝓝 1) ∧
      ¬ ((fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y)
        (imqPaperOptParam3 1 1 1 1 h) h 0) =O[𝓝[≠] 0] fun h ↦ h ^ 3) := by
  let e : ℝ → ℝ := fun h ↦ imqPaperOptParam3 1 1 1 1 h
  have he_lim : Tendsto e (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa only [e, imqPaperOptParam3_apply, Pi.div_def, show (-3 : ℝ) / 3 = -1 by norm_num] using
      (tendsto_cont_zero (-3) (by fun_prop : Continuous fun h : ℝ ↦ -(3 * 1 + h * 1))
        (by norm_num)).div (tendsto_cont_zero 3
          (by fun_prop : Continuous fun h : ℝ ↦ 3 * (1 + h * 1)) (by norm_num)) (by norm_num)
  have htot : Tendsto (fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y) (e h) h 0 / h ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
    have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hmain : Tendsto (fun h ↦ imqTruncTaylorMain 1 1 1 1 1 1 (e h) h / h ^ 2)
        (𝓝[≠] 0) (𝓝 1) := by
      refine (by simpa using (he_lim.neg.add (h0.mul ((tendsto_const_nhds (x := (1 / 24 : ℝ))).sub
          (((he_lim.pow 2).const_mul 3).div_const 8)))).add ((h0.pow 2).mul
          ((tendsto_const_nhds (x := (1 / 120 : ℝ))).add ((he_lim.pow 2).div_const 8))) :
          Tendsto (fun h ↦ -e h + h * (1 / 24 - 3 * (e h) ^ 2 / 8) +
            h ^ 2 * (1 / 120 + (e h) ^ 2 / 8)) (𝓝[≠] 0) (𝓝 1)).congr' ?_
      filter_upwards [self_mem_nhdsWithin, (((by fun_prop : Continuous fun h : ℝ ↦
        1 + h).tendsto 0).eventually_ne (b₂ := 0) (by norm_num)).filter_mono
        nhdsWithin_le_nhds] with h (hne : h ≠ 0) h1
      dsimp only [e]; rw [imqTruncTaylorMain_apply, imqPaperOptParam3_apply]
      field_simp [hne, h1]; ring
    simpa only [← add_div, sub_add_cancel, zero_add] using
      (imq_exp_rem_div_sq_tendsto_zero he_lim).add hmain
  exact ⟨exp_ivp_standing.1, exp_ivp_standing.2.1, exp_ivp_standing.2.2.1, htot,
    not_isBigO_pow_succ_of_div_tendsto htot one_ne_zero⟩

/-- Counterexample to `imqPaperEpsSqPlus` on lines 272 and 276: on $u' = u$ on $[0, 1]$,
$u(0) = 1$, $\tau_{\mathrm{IMQ}} / h^2 \to 1 \ne 0$, failing both $O(h^4)$ and $O(h^3)$. -/
theorem erratum_imq_epsSqPlus_line276 :
    ContDiff ℝ ⊤ Real.exp ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) ∧
      IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      Tendsto (fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y)
        (imqPaperEpsSqPlus 1 1 1 1 1 h) h 0 / h ^ 2) (𝓝[≠] 0) (𝓝 1) ∧
      ¬ ((fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y)
        (imqPaperEpsSqPlus 1 1 1 1 1 h) h 0) =O[𝓝[≠] 0] fun h ↦ h ^ 3) := by
  let D : ℝ → ℝ := fun h ↦ 36 * (1 + h) ^ 2 + 9 * h ^ 2 * (12 + 4 * h + h ^ 2)
  let e : ℝ → ℝ := fun h ↦ imqPaperEpsSqPlus 1 1 1 1 1 h
  have hD_eq : ∀ h : ℝ, 36 * (1 + h * 1) ^ 2 +
      9 * h ^ 2 * 1 * (12 * 1 + 4 * h * 1 + h ^ 2 * 1) = D h := fun h ↦ by dsimp only [D]; ring
  have hD_lim : Tendsto D (𝓝[≠] 0) (𝓝 36) := tendsto_cont_zero 36 (by fun_prop) (by norm_num [D])
  have hden_lim : Tendsto (fun h ↦ 6 * (1 + h) + Real.sqrt (D h)) (𝓝[≠] 0) (𝓝 12) :=
    ((tendsto_cont_zero 6 (by fun_prop : Continuous fun h : ℝ ↦ 6 * (1 + h)) (by norm_num)).add
      (hD_lim.sqrt.trans_eq (by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]))).trans_eq (by norm_num)
  have he_lim : Tendsto e (𝓝[≠] 0) (𝓝 (-1)) := by
    refine (by simpa only [Pi.div_def, show (-12 : ℝ) / 12 = -1 by norm_num] using
      (tendsto_cont_zero (-12) (by fun_prop : Continuous fun h : ℝ ↦ -(12 + 4 * h + h ^ 2))
        (by norm_num)).div hden_lim (by norm_num) : Tendsto (fun h ↦ -(12 + 4 * h + h ^ 2) /
        (6 * (1 + h) + Real.sqrt (D h))) (𝓝[≠] 0) (𝓝 (-1))).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hD_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 36)),
      hden_lim.eventually_ne (b₂ := 0) (by norm_num)] with h (hne : h ≠ 0) hD hden
    dsimp only [e]; rw [imqPaperEpsSqPlus_apply, hD_eq, div_eq_div_iff hden (by positivity)]
    linear_combination Real.sq_sqrt hD.le
  have hmain : Tendsto (fun h ↦ imqTruncTaylorMain 1 1 1 1 1 1 (e h) h / h ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
    have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine (by simpa using he_lim.neg.add ((h0.pow 2).mul
        ((tendsto_const_nhds (x := (1 / 120 : ℝ))).add ((he_lim.pow 2).div_const 8))) :
        Tendsto (fun h ↦ -e h + h ^ 2 * (1 / 120 + (e h) ^ 2 / 8)) (𝓝[≠] 0) (𝓝 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hD_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 36))] with h (hne : h ≠ 0) hD
    have hquad : h * (1 / 2 + 1 * e h / 2) + h ^ 2 * (1 / 6 + 1 * e h / 2) +
        h ^ 3 * (1 / 24 - 3 * 1 * (e h) ^ 2 / 8) = 0 := by
      dsimp only [e]; rw [imqPaperEpsSqPlus_apply, hD_eq, show 1 + h * 1 = 1 + h by ring]
      field_simp [hne]; rw [show (6 * (1 + h) - Real.sqrt (D h)) ^ 2 = 36 * (1 + h) ^ 2 -
        12 * (1 + h) * Real.sqrt (D h) + Real.sqrt (D h) ^ 2 by ring, Real.sq_sqrt hD.le]
      dsimp only [D]; ring
    rw [show imqTruncTaylorMain 1 1 1 1 1 1 (e h) h =
        -h ^ 2 * e h + h ^ 4 * (1 / 120 + 1 * (e h) ^ 2 / 8) by
      rw [imqTruncTaylorMain_apply]; linear_combination hquad]; field_simp [hne]
  have htot : Tendsto (fun h ↦ imqLocalTruncError Real.exp (fun _ y ↦ y) (e h) h 0 / h ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa only [← add_div, sub_add_cancel, zero_add] using
      (imq_exp_rem_div_sq_tendsto_zero he_lim).add hmain
  exact ⟨exp_ivp_standing.1, exp_ivp_standing.2.1, exp_ivp_standing.2.2.1, htot,
    not_isBigO_pow_succ_of_div_tendsto htot one_ne_zero⟩

/-- Counterexample to the uncancelled $h^2$ denominator on line 289: on $u' = u$ on $[0, 1]$,
$u(0) = 1$, `(6(u + h u') + sqrt ...) / (9 h^2 u)` diverges to `+∞` (`atTop`) as $h \to 0^+$. -/
theorem erratum_imq_epsSqMinus_denom_line289 :
    ContDiff ℝ ⊤ Real.exp ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) ∧
      IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      Tendsto (fun h ↦ (6 * (1 + h * 1) + Real.sqrt (36 * (1 + h * 1) ^ 2 +
        9 * h ^ 2 * 1 * (12 * 1 + 4 * h * 1 + h ^ 2 * 1))) / (9 * h ^ 2 * 1))
        (𝓝[>] 0) atTop ∧
      ¬ Tendsto (fun h ↦ (6 * (1 + h * 1) + Real.sqrt (36 * (1 + h * 1) ^ 2 +
        9 * h ^ 2 * 1 * (12 * 1 + 4 * h * 1 + h ^ 2 * 1))) / (9 * h ^ 2 * 1))
        (𝓝[>] 0) (𝓝 (4 / 3)) := by
  have htop : Tendsto (fun h ↦ (6 * (1 + h * 1) + Real.sqrt (36 * (1 + h * 1) ^ 2 +
      9 * h ^ 2 * 1 * (12 * 1 + 4 * h * 1 + h ^ 2 * 1))) / (9 * h ^ 2 * 1)) (𝓝[>] 0) atTop := by
    have hsq : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨((by fun_prop : Continuous fun h : ℝ ↦ h ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
        |>.trans_eq (by norm_num), Eventually.mono self_mem_nhdsWithin fun _ hh ↦ sq_pos_of_pos hh⟩
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_
      ((tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3))
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hsqrt := Real.sqrt_nonneg (36 * (1 + h * 1) ^ 2 +
      9 * h ^ 2 * 1 * (12 * 1 + 4 * h * 1 + h ^ 2 * 1))
    calc (2 / 3 : ℝ) * (h ^ 2)⁻¹ = 6 / (9 * h ^ 2 * 1) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact ⟨exp_ivp_standing.1, exp_ivp_standing.2.1, exp_ivp_standing.2.2.1, htop,
    not_tendsto_nhds_of_tendsto_atTop htop (4 / 3)⟩

/-- Counterexample to line 316: on $u' = 1$ on $[0, 1]$, $u(0) = 1$ ($u(t) = t + 1$), the printed
$h^2$ coefficient $u'' \varepsilon^2 / 2 + u''' / 6 = 0$ at $\varepsilon^2 = 1$, whereas
$(\tau_{\mathrm{modIMQ}} - h / 2) / h^2 \to -1 / 2 \ne 0$
(and on $u(0) = 0$, $\tau_{\mathrm{modIMQ}} / h^2 \to -1 / 2 \ne 0$). -/
theorem erratum_modImq_trunc_line316 :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ t + 1) ∧ ContDiff ℝ ⊤ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ∧
      IsIvpSolutionOn (fun _ _ ↦ 1) 0 1 1 (fun t ↦ t + 1) ∧
      Tendsto (fun h ↦ (modImqLocalTruncError (fun t ↦ t + 1) (fun _ _ ↦ 1) 1 h 0 -
        (h * (1 * 1 / 2 + 0 / 2) + h ^ 2 * (0 * 1 / 2 + 0 / 6))) / h ^ 2)
        (𝓝[≠] 0) (𝓝 (-1 / 2)) ∧
      ¬ ((fun h ↦ modImqLocalTruncError (fun t ↦ t + 1) (fun _ _ ↦ 1) 1 h 0 -
        (h * (1 * 1 / 2 + 0 / 2) + h ^ 2 * (0 * 1 / 2 + 0 / 6))) =O[𝓝[≠] 0] fun h ↦ h ^ 3) ∧
      Tendsto (fun h ↦ modImqLocalTruncError (fun t ↦ t) (fun _ _ ↦ 1) 1 h 0 / h ^ 2)
        (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  have hlim := tendsto_cont_zero (-1 / 2)
    (by fun_prop : Continuous fun h : ℝ ↦ -1 / 2 + h ^ 2 / 2) (by norm_num)
  have h1 : Tendsto (fun h ↦ (modImqLocalTruncError (fun t ↦ t + 1) (fun _ _ ↦ 1) 1 h 0 -
      (h * (1 * 1 / 2 + 0 / 2) + h ^ 2 * (0 * 1 / 2 + 0 / 6))) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hne : h ≠ 0)
    rw [modImqLocalTruncError_apply, modImqEulerStep_apply]; field_simp [hne]; ring
  exact ⟨affine_ivp_standing.1, affine_ivp_standing.2.1, affine_ivp_standing.2.2, h1,
    not_isBigO_pow_succ_of_div_tendsto h1 (by norm_num), by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hne : h ≠ 0)
      rw [modImqLocalTruncError_apply, modImqEulerStep_apply]; field_simp [hne]; ring⟩

/-- Counterexample to line 329: on $u' = 1$ on $[0, 1]$, $u(0) = 1$, the printed step evaluates to
$2$ at $(f_{\mathrm{Prev}} = 1, f_{\mathrm{Curr}} = 1, u = 1)$ while `modImqFdStep 1 1 h 1 = 1 + h`.
-/
theorem erratum_modImq_fd_step_line329 :
    let stepPaper : ℝ → ℝ → ℝ → ℝ → ℝ := fun fPrev fCurr h u ↦
      (1 + h * (fCurr - fPrev) / (2 * u)) * ((1 - h ^ 2 * (fCurr - fPrev) / u) * fCurr + u)
    ContDiff ℝ ⊤ (fun t : ℝ ↦ t + 1) ∧ ContDiff ℝ ⊤ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ∧
      IsIvpSolutionOn (fun _ _ ↦ 1) 0 1 1 (fun t ↦ t + 1) ∧
      (∀ h : ℝ, stepPaper 1 1 h 1 = 2 ∧ modImqFdStep 1 1 h 1 = 1 + h) ∧
      Tendsto (fun h ↦ |(fun t ↦ t + 1) (0 + h) - stepPaper 1 1 h 1|) (𝓝[≠] 0) (𝓝 1) := by
  intro stepPaper
  have hval : ∀ h : ℝ, stepPaper 1 1 h 1 = 2 ∧ modImqFdStep 1 1 h 1 = 1 + h :=
    fun h ↦ ⟨by norm_num [stepPaper], by simp [modImqFdStep_apply]; ring⟩
  have h0 := tendsto_cont_zero 1 (by fun_prop : Continuous fun h : ℝ ↦ |h - 1|) (by norm_num)
  exact ⟨affine_ivp_standing.1, affine_ivp_standing.2.1, affine_ivp_standing.2.2, hval,
    h0.congr (fun h ↦ by rw [(hval h).1]; ring_nf)⟩

/-! ### 4. Section 3.2 (``) Counterexamples -/

/-- Counterexample to line 365: on $u' = 1$ on $[0, 1]$, $u(0) = 1$, the true $h^4$ coefficient is
$0$, whereas line 365 prints $-3 u' \varepsilon^4 / 2 = -3 / 2$ at $\varepsilon^2 = 1$, giving
quotient limit $3 / 2 \ne 0$. -/
theorem erratum_iq_trunc_line365 :
    let iqPaper : ℝ → ℝ := fun h ↦ h * (0 / 2 + 1 * 1) + h ^ 2 * (0 / 6 - 1 * 1 / 2) +
      h ^ 3 * (0 / 24 - 1 * 1 ^ 2) + h ^ 4 * (0 / 120 - 3 * 1 * 1 ^ 2 / 2)
    ContDiff ℝ ⊤ (fun t : ℝ ↦ t + 1) ∧ ContDiff ℝ ⊤ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ∧
      IsIvpSolutionOn (fun _ _ ↦ 1) 0 1 1 (fun t ↦ t + 1) ∧
      Tendsto (fun h ↦ (iqLocalTruncError (fun t ↦ t + 1) (fun _ _ ↦ 1) 1 h 0 -
        iqTruncTaylorMain 1 1 0 0 0 0 1 h) / h ^ 4) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun h ↦ (iqLocalTruncError (fun t ↦ t + 1) (fun _ _ ↦ 1) 1 h 0 -
        iqPaper h) / h ^ 4) (𝓝[≠] 0) (𝓝 (3 / 2)) ∧
      ¬ ((fun h ↦ iqLocalTruncError (fun t ↦ t + 1) (fun _ _ ↦ 1) 1 h 0 - iqPaper h)
        =O[𝓝[≠] 0] fun h ↦ h ^ 5) := by
  intro iqPaper
  have hrat := tendsto_cont_zero 0
    (by fun_prop (disch := intro h; positivity) : Continuous fun h : ℝ ↦ h / (1 + h ^ 2))
    (by norm_num)
  have hpaper : Tendsto (fun h ↦ (iqLocalTruncError (fun t ↦ t + 1) (fun _ _ ↦ 1) 1 h 0 -
      iqPaper h) / h ^ 4) (𝓝[≠] 0) (𝓝 (3 / 2)) := by
    refine (by simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).add hrat :
      Tendsto (fun h : ℝ ↦ 3 / 2 + h / (1 + h ^ 2)) (𝓝[≠] 0) (𝓝 (3 / 2))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hne : h ≠ 0)
    rw [iqLocalTruncError_apply, iqEulerStep_apply]; dsimp only [iqPaper]
    field_simp [hne, (by positivity : 1 + 1 * h ^ 2 ≠ 0)]; ring
  refine ⟨affine_ivp_standing.1, affine_ivp_standing.2.1, affine_ivp_standing.2.2, ?_, hpaper,
    not_isBigO_pow_succ_of_div_tendsto hpaper (by norm_num)⟩
  refine hrat.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hne : h ≠ 0)
  rw [iqLocalTruncError_apply, iqEulerStep_apply, iqTruncTaylorMain_apply]
  field_simp [hne, (by positivity : 1 + 1 * h ^ 2 ≠ 0)]; ring

/-- Counterexample to line 376: on $u' = u - t + 1$ on $[0, 1]$, $u(0) = 1$ ($u(t) = e^t + t$,
where $u(0) = 1, u'(0) = 2, u''(0) = 1, u'''(0) = 1$), substituting `-(1/2 + h/6) / (1 - h/2)`
yields $\tau_{\mathrm{IQ}} / h^2 \to 1 / 4 \ne 0$, failing $O(h^3)$. -/
theorem erratum_iq_optParam3_line376 :
    let e : ℝ → ℝ := fun h ↦ -(1 / 2 + h * 1 / 6) / (1 - h * 1 / 2)
    ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp t + t) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 - p.1 + 1) ∧
      IsIvpSolutionOn (fun t y ↦ y - t + 1) 0 1 1 (fun t ↦ Real.exp t + t) ∧
      Tendsto (fun h ↦ iqLocalTruncError (fun t ↦ Real.exp t + t) (fun t y ↦ y - t + 1)
        (e h) h 0 / h ^ 2) (𝓝[≠] 0) (𝓝 (1 / 4)) ∧
      ¬ ((fun h ↦ iqLocalTruncError (fun t ↦ Real.exp t + t) (fun t y ↦ y - t + 1)
        (e h) h 0) =O[𝓝[≠] 0] fun h ↦ h ^ 3) := by
  intro e
  let u : ℝ → ℝ := fun t ↦ Real.exp t + t
  let f : ℝ → ℝ → ℝ := fun t y ↦ y - t + 1
  have hden := tendsto_cont_zero 1 (by fun_prop : Continuous fun h : ℝ ↦ 1 - h / 2) (by norm_num)
  have he_lim : Tendsto e (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    simpa only [e, Pi.div_def, div_one, mul_one,
      show (fun h : ℝ ↦ 1 - h * 1 / 2) = fun h ↦ 1 - h / 2 by ext; ring] using
      (tendsto_cont_zero (-1 / 2) (by fun_prop : Continuous fun h : ℝ ↦ -(1 / 2 + h * 1 / 6))
        (by norm_num)).div hden one_ne_zero
  have hrem_lim : Tendsto (fun h ↦ (iqLocalTruncError u f (e h) h 0 -
      iqTruncTaylorMain 1 2 1 1 1 1 (e h) h) / h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine (exp_rem_div_sq_tendsto_zero (err := iqLocalTruncError) (main := iqTruncTaylorMain) (by
      have hivp : IsIvpSolutionOn (fun _ y ↦ y) (-1 / 2) (1 / 2) (Real.exp (-1 / 2)) Real.exp :=
        isIvpSolutionOn_iff.mpr ⟨rfl, fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
      obtain ⟨C, hC0, hC⟩ := abs_iqLocalTruncError_sub_taylorMain_le (by norm_num)
        (Real.contDiff_exp.of_le le_top).contDiffOn hivp (M := |-1 / 2| + 1) (by positivity)
      exact ⟨C, hC0, fun t ht e h hth hne he hs ↦ by
        simpa only [hivp.derivWithin_eq (by norm_num) ht] using hC t ht e he hne hth hs⟩)
      he_lim).congr' ?_
    have h1 : Tendsto (fun h ↦ 1 + e h * h ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (he_lim.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2))
    filter_upwards [self_mem_nhdsWithin, h1.eventually_ne one_ne_zero] with h (hne : h ≠ 0) h1
    rw [iqLocalTruncError_apply, iqLocalTruncError_apply, iqEulerStep_apply, iqEulerStep_apply,
      iqTruncTaylorMain_apply, iqTruncTaylorMain_apply]
    dsimp only [u, f]; norm_num
    field_simp [hne, h1, (by rwa [mul_comm] : 1 + h ^ 2 * e h ≠ 0)]; ring
  have htot : Tendsto (fun h ↦ iqLocalTruncError u f (e h) h 0 / h ^ 2) (𝓝[≠] 0) (𝓝 (1 / 4)) := by
    have hmain_lim : Tendsto (fun h ↦ iqTruncTaylorMain 1 2 1 1 1 1 (e h) h / h ^ 2)
        (𝓝[≠] 0) (𝓝 (1 / 4)) := by
      have h0 : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hfrac : Tendsto (fun h : ℝ ↦ (1 / 4 + h / 12) / (1 - h / 2)) (𝓝[≠] 0) (𝓝 (1 / 4)) := by
        simpa only [Pi.div_def, div_one] using (tendsto_cont_zero (1 / 4)
          (by fun_prop : Continuous fun h : ℝ ↦ 1 / 4 + h / 12) (by norm_num)).div hden one_ne_zero
      refine (by simpa using (hfrac.add (h0.mul ((tendsto_const_nhds (x := (1 / 24 : ℝ))).sub
          (he_lim.pow 2)))).add ((h0.pow 2).mul tendsto_const_nhds) : Tendsto (fun h ↦
          (1 / 4 + h / 12) / (1 - h / 2) + h * (1 / 24 - (e h) ^ 2) + h ^ 2 * (1 / 120))
          (𝓝[≠] 0) (𝓝 (1 / 4))).congr' ?_
      filter_upwards [self_mem_nhdsWithin, hden.eventually_ne one_ne_zero] with
        h (hne : h ≠ 0) h1
      have h2m : 2 - h ≠ 0 := fun h0 ↦ h1 (by linarith)
      dsimp only [e]; rw [iqTruncTaylorMain_apply, show 1 - h * 1 / 2 = (2 - h) / 2 by ring]
      field_simp [hne, h1, h2m]; ring
    simpa only [← add_div, sub_add_cancel, zero_add] using hrem_lim.add hmain_lim
  exact ⟨Real.contDiff_exp.add contDiff_id, (contDiff_snd.sub contDiff_fst).add contDiff_const,
    isIvpSolutionOn_iff.mpr ⟨by norm_num [u], fun t _ ↦ by
      simpa using ((Real.hasDerivAt_exp t).fun_add (hasDerivAt_id t)).hasDerivWithinAt⟩,
    htot, not_isBigO_pow_succ_of_div_tendsto htot (by norm_num)⟩

/-- Counterexample to line 380: on $u' = u$ on $[0, 1]$, $u(0) = 1$,
`imqPaperOptParam3 1 1 1 1 h` converges to $-1 \ne -1 / 2 = -u''(0) / (2 u(0))$. -/
theorem erratum_iq_optParam3_limit_line380 :
    ContDiff ℝ ⊤ Real.exp ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) ∧
      IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      Tendsto (fun h ↦ imqPaperOptParam3 1 1 1 1 h) (𝓝 0) (𝓝 (-1)) ∧ (-1 : ℝ) ≠ -1 / 2 := by
  have hcont : ContinuousAt (fun h ↦ imqPaperOptParam3 1 1 1 1 h) 0 := by
    simp_rw [imqPaperOptParam3_apply]; fun_prop (disch := norm_num)
  exact ⟨exp_ivp_standing.1, exp_ivp_standing.2.1, exp_ivp_standing.2.2.1,
    hcont.tendsto.trans_eq (by norm_num [imqPaperOptParam3_apply]), by norm_num⟩

/-- Counterexample to line 431: on $u' = u$ on $[0, 1]$, $u(0) = 1$, applying IMQ's `imqParamC1`
to `iqEulerStep` gives $\tau_{\mathrm{IQ}} / h \to -1 / 2 \ne 0$, only $O(h)$ consistency. -/
theorem erratum_iq_C1_ref_line431 :
    ContDiff ℝ ⊤ Real.exp ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) ∧
      IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      Tendsto (fun h ↦ iqLocalTruncError Real.exp (fun _ y ↦ y) (imqParamC1 1 1) h 0 / h)
        (𝓝[≠] 0) (𝓝 (-1 / 2)) ∧
      ¬ ((fun h ↦ iqLocalTruncError Real.exp (fun _ y ↦ y) (imqParamC1 1 1) h 0) =O[𝓝[≠] 0]
        fun h ↦ h ^ 2) := by
  have htot : Tendsto (fun h ↦ iqLocalTruncError Real.exp (fun _ y ↦ y) (imqParamC1 1 1) h 0 / h)
      (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    have hbig := iqLocalTruncError_sub_taylorMain_isBigO (f := fun _ y ↦ y)
      (Real.contDiff_exp.of_le le_top).contDiffAt (Real.hasDerivAt_exp 0) (-1)
    simp only [Real.exp_zero, Real.deriv_exp, exp_ivp_standing.2.2.2] at hbig
    have hrem : Tendsto (fun h ↦ (iqLocalTruncError Real.exp (fun _ y ↦ y) (-1) h 0 -
        iqTruncTaylorMain 1 1 1 1 1 1 (-1) h) / h) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [pow_one] using tendsto_div_pow_zero_of_isBigO (k := 1) (m := 5) (by omega)
        (by simpa only [pow_one] using hbig)
    have hmain : Tendsto (fun h ↦ iqTruncTaylorMain 1 1 1 1 1 1 (-1) h / h)
        (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
      refine (tendsto_cont_zero (-1 / 2) (by fun_prop : Continuous fun h : ℝ ↦
        -1 / 2 + 2 / 3 * h - 23 / 24 * h ^ 2 + 1 / 120 * h ^ 3) (by norm_num)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hne : h ≠ 0)
      rw [iqTruncTaylorMain_apply]; field_simp [hne]; ring
    rw [imqParamC1_of_ne_zero one_ne_zero, show (-1 / 1 : ℝ) = -1 by norm_num]
    simpa only [← add_div, sub_add_cancel, zero_add] using hrem.add hmain
  exact ⟨exp_ivp_standing.1, exp_ivp_standing.2.1, exp_ivp_standing.2.2.1, htot,
    not_isBigO_pow_succ_of_div_tendsto (k := 1)
      (by simpa only [pow_one] using htot) (by norm_num)⟩

/-! ### 5. Section 4.1 & 4.2 (``, ``) Counterexamples -/

private lemma one_add_mul_lt_pow_of_pos {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, 2 ≤ n → 1 + (n : ℝ) * x < (1 + x) ^ n
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => by
    push_cast
    nlinarith [sq_pos_of_pos hx]
  | k + 3, _ => by
    have ih := one_add_mul_lt_pow_of_pos hx (k + 2) (by omega)
    have hmul := mul_lt_mul_of_pos_right ih (by linarith : 0 < 1 + x)
    have hexp :
        (1 + ((k : ℝ) + 2) * x) * (1 + x) = 1 + ((k : ℝ) + 3) * x + ((k : ℝ) + 2) * x ^ 2 := by
      ring
    have hextra : 0 < ((k : ℝ) + 2) * x ^ 2 := by positivity
    rw [pow_succ]
    push_cast at hmul ⊢
    linarith

private lemma paramEulerSeq_zero_rhs_imq (h t0 u0 : ℝ) (k : ℕ) :
    paramEulerSeq (imqEulerStep (fun _ _ ↦ 0)) (fun _ ↦ -1) t0 h u0 k =
      u0 / Real.sqrt (1 - h ^ 2) ^ k := by
  induction k with
  | zero => simp [paramEulerSeq_zero]
  | succ k ih =>
    rw [paramEulerSeq_succ, ih, imqEulerStep_apply]
    simp only [mul_zero, zero_add, neg_one_mul, ← sub_eq_add_neg, div_div, ← pow_succ]

private lemma paramEulerSeq_zero_rhs_iq (h t0 u0 : ℝ) (k : ℕ) :
    paramEulerSeq (iqEulerStep (fun _ _ ↦ 0)) (fun _ ↦ -1) t0 h u0 k =
      u0 / (1 - h ^ 2) ^ k := by
  induction k with
  | zero => simp [paramEulerSeq_zero]
  | succ k ih =>
    rw [paramEulerSeq_succ, ih, iqEulerStep_apply]
    simp only [mul_zero, zero_add, neg_one_mul, ← sub_eq_add_neg]
    rw [mul_div_mul_left _ _ two_ne_zero, div_div, ← pow_succ]

/-- Witness showing the literal unparenthesized line 485 inductive sum (`^{n-j}` on the numerator
factor only) exceeds $e^{L_f T} T \Vert \tau \Vert_\infty$ on the $C^\infty$ IVP $u' = u$
($L_f = 1$, $T = 1$, $\varepsilon^2 = 0$, $h = 1/5$, $n = 5$) and diverges to $+\infty$ as
$N \to \infty$, blocking the Section 4.1 deduction to line 494 unless `^{n-j}` is dropped. -/
theorem erratum_imq_prod_pow_exceeds_exp_line485 :
    let epsSeq : ℕ → ℝ := fun _ ↦ 0
    let τ : ℕ → ℝ := fun _ ↦ 1
    ContDiff ℝ ⊤ Real.exp ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) ∧
      IsIvpSolutionOn (fun _ y ↦ y) 0 1 1 Real.exp ∧
      (∀ t x y : ℝ, |(fun _ y : ℝ ↦ y) t x - (fun _ y : ℝ ↦ y) t y| ≤ 1 * |x - y|) ∧
      Real.exp (1 * 1) * 1 * 1 < imqPaperProdBound epsSeq (1 / 5) 1 0 τ 5 ∧
      Tendsto (fun N : ℕ ↦ imqPaperProdBound epsSeq (1 / (N : ℝ)) 1 0 τ N) atTop atTop := by
  intro epsSeq τ
  refine ⟨exp_ivp_standing.1, exp_ivp_standing.2.1, exp_ivp_standing.2.2.1,
    fun _ x y ↦ by simp, ?_, ?_⟩
  · have hge : (6 / 5 : ℝ) ^ 16 / 5 ≤ imqPaperProdBound epsSeq (1 / 5) 1 0 τ 5 := by
      rw [imqPaperProdBound_apply]
      have hterm_le :
          (1 / 5 : ℝ) * ((∏ m ∈ Finset.Ico 1 5,
            (1 + (1 / 5 : ℝ) * (1 + epsSeq m * (1 / 5) ^ 2) * 1) ^ (5 - 1) /
              Real.sqrt (1 + epsSeq m * (1 / 5) ^ 2)) * |τ (1 - 1)|) ≤
            (1 / 5 : ℝ) * ∑ j ∈ Finset.Ico 1 5,
              (∏ m ∈ Finset.Ico j 5,
                (1 + (1 / 5 : ℝ) * (1 + epsSeq m * (1 / 5) ^ 2) * 1) ^ (5 - j) /
                  Real.sqrt (1 + epsSeq m * (1 / 5) ^ 2)) * |τ (j - 1)| := by
        refine mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦
          (∏ m ∈ Finset.Ico j 5,
            (1 + (1 / 5 : ℝ) * (1 + epsSeq m * (1 / 5) ^ 2) * 1) ^ (5 - j) /
              Real.sqrt (1 + epsSeq m * (1 / 5) ^ 2)) * |τ (j - 1)|)
          (fun j _ ↦ mul_nonneg (Finset.prod_nonneg fun m _ ↦
            div_nonneg (pow_nonneg (by simp [epsSeq]; norm_num) _) (Real.sqrt_nonneg _))
            (abs_nonneg _)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) (by norm_num)
      have hprod1 :
          (1 / 5 : ℝ) * ((∏ m ∈ Finset.Ico 1 5,
            (1 + (1 / 5 : ℝ) * (1 + epsSeq m * (1 / 5) ^ 2) * 1) ^ (5 - 1) /
              Real.sqrt (1 + epsSeq m * (1 / 5) ^ 2)) * |τ (1 - 1)|) =
            (6 / 5 : ℝ) ^ 16 / 5 := by
        simp only [epsSeq, τ, zero_mul, add_zero, mul_one, Real.sqrt_one, div_one, abs_one]
        rw [Finset.prod_const, Nat.card_Ico]
        norm_num
      have htail : 0 ≤ (1 / 5 : ℝ) * |τ (5 - 1)| := by positivity
      simp only [mul_zero, zero_add]
      linarith
    have hexp : Real.exp (1 * 1) * 1 * 1 < (6 / 5 : ℝ) ^ 16 / 5 := by
      have h1 := Real.exp_one_lt_three
      norm_num at h1 ⊢
      linarith
    exact lt_of_lt_of_le hexp hge
  · rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (64 / 9 * B)
    refine ⟨max N₀ 4, fun N hN ↦ ?_⟩
    have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
    have hN₀_le : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    set k : ℕ := (N - 1) ^ 2
    have hk_eq : k = (N - 1) ^ 2 := rfl
    have hk9 : 9 ≤ k := by
      have : 3 ≤ N - 1 := by omega
      rw [hk_eq]
      nlinarith
    have hge_j1 :
        (1 / (N : ℝ)) * (1 + 1 / (N : ℝ)) ^ k ≤
          imqPaperProdBound epsSeq (1 / (N : ℝ)) 1 0 τ N := by
      rw [imqPaperProdBound_apply, mul_zero, zero_add]
      have hsum_nonneg :
          (1 / (N : ℝ)) * ((∏ m ∈ Finset.Ico 1 N,
            (1 + (1 / (N : ℝ)) * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2) * 1) ^ (N - 1) /
              Real.sqrt (1 + epsSeq m * (1 / (N : ℝ)) ^ 2)) * |τ (1 - 1)|) ≤
            (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 N,
              (∏ m ∈ Finset.Ico j N,
                (1 + (1 / (N : ℝ)) * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2) * 1) ^ (N - j) /
                  Real.sqrt (1 + epsSeq m * (1 / (N : ℝ)) ^ 2)) * |τ (j - 1)| := by
        refine mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦
          (∏ m ∈ Finset.Ico j N,
            (1 + (1 / (N : ℝ)) * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2) * 1) ^ (N - j) /
              Real.sqrt (1 + epsSeq m * (1 / (N : ℝ)) ^ 2)) * |τ (j - 1)|)
          (fun j _ ↦ mul_nonneg (Finset.prod_nonneg fun m _ ↦
            div_nonneg (pow_nonneg (by
              simp only [epsSeq, zero_mul, add_zero, mul_one]; positivity) _) (Real.sqrt_nonneg _))
            (abs_nonneg _)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) (by positivity)
      have hprod1 :
          (∏ m ∈ Finset.Ico 1 N,
            (1 + (1 / (N : ℝ)) * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2) * 1) ^ (N - 1) /
              Real.sqrt (1 + epsSeq m * (1 / (N : ℝ)) ^ 2)) * |τ (1 - 1)| =
            (1 + 1 / (N : ℝ)) ^ k := by
        simp only [epsSeq, τ, zero_mul, add_zero, mul_one, Real.sqrt_one, div_one, abs_one]
        rw [Finset.prod_const, Nat.card_Ico, ← pow_mul, ← sq, hk_eq]
      rw [hprod1] at hsum_nonneg
      exact hsum_nonneg.trans (le_add_of_nonneg_right (by positivity))
    have hpow_ge : (1 / (N : ℝ)) ^ 2 * (k.choose 2 : ℝ) ≤ (1 + 1 / (N : ℝ)) ^ k := by
      rw [add_pow (1 : ℝ) (1 / (N : ℝ)) k]
      have heq := Finset.single_le_sum
        (f := fun m ↦ (1 : ℝ) ^ m * (1 / (N : ℝ)) ^ (k - m) * k.choose m)
        (fun m _ ↦ by positivity) (Finset.mem_range.mpr (by omega : k - 2 < k + 1))
      have hsub : k - (k - 2) = 2 := by omega
      have hchoose_symm : k.choose (k - 2) = k.choose 2 := Nat.choose_symm (by omega)
      simpa [hsub, hchoose_symm] using heq
    have hchoose : (9 / 64 : ℝ) * (N : ℝ) ^ 4 ≤ (k.choose 2 : ℝ) := by
      have h2ch : (k - 1) * k = 2 * k.choose 2 := by
        simpa [Nat.descFactorial_succ, Nat.descFactorial_one] using
          Nat.descFactorial_eq_factorial_mul_choose k 2
      have hreal : ((k - 1 : ℕ) : ℝ) * (k : ℝ) = 2 * (k.choose 2 : ℝ) := by exact_mod_cast h2ch
      have hk_ge : (9 / 16 : ℝ) * (N : ℝ) ^ 2 ≤ (k : ℝ) := by
        have hNsub : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
          linarith
        have hk_cast : (k : ℝ) = ((N - 1 : ℕ) : ℝ) ^ 2 := by push_cast [hk_eq]; ring
        rw [hk_cast]
        nlinarith
      have hk1_ge : (8 / 9 : ℝ) * (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have hk9R : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
        push_cast
        linarith
      have hk_mul : (9 / 32 : ℝ) * (N : ℝ) ^ 4 ≤ ((k - 1 : ℕ) : ℝ) * (k : ℝ) := by
        have hk1' : (8 / 9 : ℝ) * ((9 / 16 : ℝ) * (N : ℝ) ^ 2) ≤ ((k - 1 : ℕ) : ℝ) :=
          (mul_le_mul_of_nonneg_left hk_ge (by norm_num)).trans hk1_ge
        have hprod_le := mul_le_mul hk1' hk_ge (by positivity) (by positivity)
        linarith [show ((8 / 9 : ℝ) * ((9 / 16 : ℝ) * (N : ℝ) ^ 2)) *
          ((9 / 16 : ℝ) * (N : ℝ) ^ 2) = 9 / 32 * (N : ℝ) ^ 4 by ring]
      linarith
    have hlow : (9 / 64 : ℝ) * (N : ℝ) ≤ (1 / (N : ℝ)) * (1 + 1 / (N : ℝ)) ^ k := by
      have h1 :
          (9 / 64 : ℝ) * (N : ℝ) =
            (1 / (N : ℝ)) * ((1 / (N : ℝ)) ^ 2 * ((9 / 64 : ℝ) * (N : ℝ) ^ 4)) := by
        field_simp [hN_pos.ne']
      have hch_mul :
          (1 / (N : ℝ)) * ((1 / (N : ℝ)) ^ 2 * ((9 / 64 : ℝ) * (N : ℝ) ^ 4)) ≤
            (1 / (N : ℝ)) * ((1 / (N : ℝ)) ^ 2 * (k.choose 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hchoose (by positivity)) (by positivity)
      exact h1.le.trans (hch_mul.trans (mul_le_mul_of_nonneg_left hpow_ge (by positivity)))
    have hBN : B ≤ (9 / 64 : ℝ) * (N : ℝ) := by
      have hN₀R : (64 / 9 : ℝ) * B < (N₀ : ℝ) := hN₀
      have hNle : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₀_le
      linarith
    linarith

/-- Witness showing the literal unparenthesized line 534 inductive sum (`^{n-j}` on the numerator
factor only) exceeds $e^{L_f T} T \Vert \tau \Vert_\infty$ on $u' = 0$ ($L_f = 0$, $T = 1$,
$\varepsilon^2 = 0$, $h = 1/3$, $n = 3$) and diverges to $+\infty$ as $N \to \infty$, blocking the
Section 4.2 deduction to line 539 unless `^{n-j}` is dropped. -/
theorem erratum_iq_prod_pow_exceeds_exp_line534 :
    let epsSeq : ℕ → ℝ := fun _ ↦ 0
    let τ : ℕ → ℝ := fun _ ↦ 1
    ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℝ)) ∧ ContDiff ℝ ⊤ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) ∧
      IsIvpSolutionOn (fun _ _ ↦ 0) 0 1 0 (fun _ ↦ 0) ∧
      (∀ t x y : ℝ, |(fun _ _ : ℝ ↦ (0 : ℝ)) t x - (fun _ _ : ℝ ↦ (0 : ℝ)) t y| ≤ 0 * |x - y|) ∧
      Real.exp (0 * 1) * 1 * 1 < iqPaperProdBound epsSeq (1 / 3) 0 0 τ 3 ∧
      Tendsto (fun N : ℕ ↦ iqPaperProdBound epsSeq (1 / (N : ℝ)) 0 0 τ N) atTop atTop := by
  intro epsSeq τ
  let c0 := const_ivp_standing 0 1 0
  refine ⟨c0.1, c0.2.1, c0.2.2.1, c0.2.2.2, ?_, ?_⟩
  · have hval : iqPaperProdBound epsSeq (1 / 3) 0 0 τ 3 = 2 := by
      rw [iqPaperProdBound_apply, show Finset.Ico 1 3 = {1, 2} by decide,
        Finset.sum_pair (by decide), show Finset.Ico 2 3 = {2} by decide]
      simp [epsSeq, τ]
      norm_num
    rw [hval]
    norm_num
  · rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
    refine ⟨max N₀ 4, fun N hN ↦ ?_⟩
    have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
    have hN₀_le : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hge_j1 :
        (1 / (N : ℝ)) * (2 : ℝ) ^ ((N - 1) * (N - 2)) ≤
          iqPaperProdBound epsSeq (1 / (N : ℝ)) 0 0 τ N := by
      rw [iqPaperProdBound_apply, mul_zero, zero_add]
      have hsum_le :
          (1 / (N : ℝ)) * ((∏ m ∈ Finset.Ico 1 N,
            (2 + (1 / (N : ℝ)) * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2) *
              (2 + epsSeq m * (1 / (N : ℝ)) ^ 2) * 0) ^ (N - 1) /
              (2 * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2))) * |τ (1 - 1)|) ≤
            (1 / (N : ℝ)) * ∑ j ∈ Finset.Ico 1 N,
              (∏ m ∈ Finset.Ico j N,
                (2 + (1 / (N : ℝ)) * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2) *
                  (2 + epsSeq m * (1 / (N : ℝ)) ^ 2) * 0) ^ (N - j) /
                  (2 * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2))) * |τ (j - 1)| := by
        refine mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦
          (∏ m ∈ Finset.Ico j N,
            (2 + (1 / (N : ℝ)) * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2) *
              (2 + epsSeq m * (1 / (N : ℝ)) ^ 2) * 0) ^ (N - j) /
              (2 * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2))) * |τ (j - 1)|)
          (fun j _ ↦ mul_nonneg (Finset.prod_nonneg fun m _ ↦
            div_nonneg (pow_nonneg (by simp [epsSeq]) _) (by simp [epsSeq]))
            (abs_nonneg _)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)) (by positivity)
      have hprod1 :
          (∏ m ∈ Finset.Ico 1 N,
            (2 + (1 / (N : ℝ)) * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2) *
              (2 + epsSeq m * (1 / (N : ℝ)) ^ 2) * 0) ^ (N - 1) /
              (2 * (1 + epsSeq m * (1 / (N : ℝ)) ^ 2))) * |τ (1 - 1)| =
            (2 : ℝ) ^ ((N - 1) * (N - 2)) := by
        simp only [epsSeq, τ, zero_mul, add_zero, mul_zero, abs_one, mul_one]
        rw [Finset.prod_const, Nat.card_Ico]
        have hstep : ∀ m : ℕ, 1 ≤ m → (2 : ℝ) ^ m / 2 = (2 : ℝ) ^ (m - 1) := by
          intro m hm
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
          simp [pow_succ]
        rw [hstep (N - 1) (by omega), ← pow_mul, Nat.sub_sub, mul_comm]
      rw [hprod1] at hsum_le
      exact hsum_le.trans (le_add_of_nonneg_right (by positivity))
    have hpow_ge : (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((N - 1) * (N - 2)) := by
      have hexp_ge : 2 * (N - 1) ≤ (N - 1) * (N - 2) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left (N - 1) (by omega)
      have hpow_mono : (2 : ℕ) ^ (2 * (N - 1)) ≤ 2 ^ ((N - 1) * (N - 2)) :=
        Nat.pow_le_pow_right (by norm_num) hexp_ge
      have hN_le : N ≤ 2 ^ (N - 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨m, rfl⟩
        simpa using Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m))
      have hsq : N ^ 2 ≤ 2 ^ (2 * (N - 1)) := by
        calc N ^ 2 ≤ (2 ^ (N - 1)) ^ 2 := Nat.pow_le_pow_left hN_le 2
          _ = 2 ^ ((N - 1) * 2) := (pow_mul 2 (N - 1) 2).symm
          _ = 2 ^ (2 * (N - 1)) := by rw [mul_comm]
      exact_mod_cast hsq.trans hpow_mono
    have hlow : (N : ℝ) ≤ (1 / (N : ℝ)) * (2 : ℝ) ^ ((N - 1) * (N - 2)) := by
      calc (N : ℝ) = (1 / (N : ℝ)) * (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']
        _ ≤ (1 / (N : ℝ)) * (2 : ℝ) ^ ((N - 1) * (N - 2)) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    have hBN : B ≤ (N : ℝ) := le_trans (by exact_mod_cast hN₀.le) (by exact_mod_cast hN₀_le)
    linarith

/-- Counterexample to line 533: on $u' = 0$ ($L_f = 0$) with $u \equiv 0$, $h = 1$, $n = 2$,
$E_0 = 1$, and $\varepsilon_j^2 = j^2$, $\prod_{j < 2} B_j = 1 / 2$ and $E_2 = 1 / 2$ strictly
exceed $(B_2)^2 = 1 / 25 = \mathrm{iqPaperProdBound}$. -/
theorem erratum_iq_index_line533 :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let epsSeq : ℕ → ℝ := fun j ↦ (j : ℝ) ^ 2
    ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℝ)) ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ f p.1 p.2) ∧
      IsIvpSolutionOn f 0 2 0 (fun _ ↦ 0) ∧ (∀ t x y : ℝ, |f t x - f t y| ≤ 0 * |x - y|) ∧
      (∏ j ∈ Finset.range 2, iqAmpFactor (epsSeq j) 1 0) = 1 / 2 ∧
      (∏ _j ∈ Finset.range 2, iqAmpFactor (epsSeq 2) 1 0) = 1 / 25 ∧
      iqPaperProdBound epsSeq 1 0 1 (fun _ ↦ 0) 2 = 1 / 25 ∧
      iqPaperProdBound epsSeq 1 0 1 (fun _ ↦ 0) 2 <
        |(0 : ℝ) - paramEulerSeq (iqEulerStep f) epsSeq 0 1 1 2| := by
  intro f epsSeq
  let c0 := const_ivp_standing 0 2 0
  have hpaper : iqPaperProdBound epsSeq 1 0 1 (fun _ ↦ 0) 2 = 1 / 25 := by
    rw [iqPaperProdBound_apply]; simp [Finset.prod_const, epsSeq, iqAmpFactor_apply]; norm_num
  have herr : |(0 : ℝ) - paramEulerSeq (iqEulerStep f) epsSeq 0 1 1 2| = 1 / 2 := by
    simp [paramEulerSeq_succ, paramEulerSeq_zero, iqEulerStep_apply, epsSeq, f]; norm_num
  exact ⟨c0.1, c0.2.1, c0.2.2.1, c0.2.2.2,
    by simp [Finset.prod_range_succ, epsSeq, iqAmpFactor_apply]; norm_num,
    by simp [Finset.prod_const, epsSeq, iqAmpFactor_apply]; norm_num,
    hpaper, by rw [hpaper, herr]; norm_num⟩

/-- Counterexample to the unshifted fixed-step bound $E_n \le e^{L_f T} T \tau_{\max}$ on lines
494 and 539 when $\varepsilon^2 < 0$ at fixed $h > 0$: on $u' = 0$ ($L_f = 0$) over $[0, 1]$
($T = 1$) with $\varepsilon^2 = -1$, $h = 1 / 2$, $n = 2$, $E_0 = 0$, and $\tau = (1, 1, \dots)$,
$E_2 = 1 / \sqrt{3} + 1 / 2 > 1$ (IMQ) and $E_2 = 7 / 6 > 1$ (IQ). -/
theorem erratum_fixed_step_neg_eps_bound_lines494_539 :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let epsSeq : ℕ → ℝ := fun _ ↦ -1
    let t : ℕ → ℝ := uniformGrid 0 1 2
    let u : ℕ → ℝ := fun _ ↦ 0
    let τ : ℕ → ℝ := fun _ ↦ 1
    let vImq : ℕ → ℝ := fun | 0 => 0 | 1 => 1 / 2 | _ => 1 / Real.sqrt 3 + 1 / 2
    let vIq : ℕ → ℝ := fun | 0 => 0 | 1 => 1 / 2 | _ => 7 / 6
    ContDiff ℝ ⊤ (fun _ : ℝ ↦ (0 : ℝ)) ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ f p.1 p.2) ∧
      IsIvpSolutionOn f 0 1 0 (fun _ ↦ 0) ∧ IsIvpSolutionOn f 0 1 (3 / 2) (fun _ ↦ 3 / 2) ∧
      (∀ t x y : ℝ, |f t x - f t y| ≤ 0 * |x - y|) ∧
      (∀ j < 2, u (j + 1) = imqEulerStep f (epsSeq j) (1 / 2) (t j) (u j)) ∧
      (∀ j < 2, vImq (j + 1) =
        imqEulerStep f (epsSeq j) (1 / 2) (t j) (vImq j) + (1 / 2) * τ j) ∧
      Real.exp (0 * 1) * 1 * 1 < |vImq 2 - u 2| ∧
      (∀ j < 2, u (j + 1) = iqEulerStep f (epsSeq j) (1 / 2) (t j) (u j)) ∧
      (∀ j < 2, vIq (j + 1) = iqEulerStep f (epsSeq j) (1 / 2) (t j) (vIq j) + (1 / 2) * τ j) ∧
      Real.exp (0 * 1) * 1 * 1 < |vIq 2 - u 2| ∧
      (∀ j < 2, |iqLocalTruncError (fun _ ↦ 3 / 2) f (-1) (1 / 2) (t j)| ≤ 1) ∧
      Real.exp (0 * 1) * 1 * 1 <
        |(3 / 2 : ℝ) - paramEulerSeq (iqEulerStep f) epsSeq 0 (1 / 2) (3 / 2) 2| := by
  intro f epsSeq t u τ vImq vIq
  let c0 := const_ivp_standing 0 1 0
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt34 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv_imq : ∀ j < 2, vImq (j + 1) = imqEulerStep f (epsSeq j) (1 / 2) (t j) (vImq j) +
      (1 / 2) * τ j := by
    intro j hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · norm_num [vImq, τ, f, epsSeq, imqEulerStep_apply]
    · simp only [vImq, τ, f, epsSeq, imqEulerStep_apply, mul_zero, zero_add,
        show (1 + (-1) * (1 / 2 : ℝ) ^ 2 : ℝ) = 3 / 4 by norm_num, hsqrt34]
      field_simp [hs3.ne']
  exact ⟨c0.1, c0.2.1, c0.2.2.1, (const_ivp_standing 0 1 (3 / 2)).2.2.1, c0.2.2.2,
    fun j _ ↦ by simp [u, f, imqEulerStep_apply], hv_imq,
    by simp only [Real.exp_zero, mul_one, vImq, u, sub_zero, abs_of_pos (by positivity :
        (0 : ℝ) < 1 / Real.sqrt 3 + 1 / 2)]
       have hlt : 1 / 2 < 1 / Real.sqrt 3 := by
         rw [lt_div_iff₀ hs3]
         linarith [Real.sqrt_lt' (by positivity) |>.mpr (by norm_num : (3 : ℝ) < 2 ^ 2)]
       linarith,
    fun j _ ↦ by simp [u, f, iqEulerStep_apply],
    fun j hj ↦ by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      norm_num [vIq, τ, f, epsSeq, iqEulerStep_apply],
    by norm_num [vIq, u], fun j _ ↦ by norm_num [iqLocalTruncError_apply, iqEulerStep_apply, f],
    by simp [paramEulerSeq_succ, paramEulerSeq_zero, iqEulerStep_apply, epsSeq, f]; norm_num⟩

/-- Genuine-rollout counterexample to the unshifted exponential bound
$E_N \le e^{L_f T} T \Vert \tau \Vert_\infty$ on lines 494 and 539 for **every** $N \ge 2$
($h = 1 / N \to 0^+$) when $\varepsilon^2 = -1 < 0$: on $u' = 0$ ($L_f = 0$) over $[0, 1]$ ($T = 1$)
with exact solution $u \equiv 1$ and exact initial value $u_0 = 1$, both IMQ and IQ rollouts
`paramEulerSeq` strictly exceed $e^{0 \cdot 1} \cdot 1 \cdot \tau_{\max}$. -/
theorem erratum_neg_eps_exp_bound_all_steps_lines494_539 :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let epsSeq : ℕ → ℝ := fun _ ↦ -1
    ContDiff ℝ ⊤ (fun _ : ℝ ↦ (1 : ℝ)) ∧ ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ f p.1 p.2) ∧
      IsIvpSolutionOn f 0 1 1 (fun _ ↦ 1) ∧ (∀ t x y : ℝ, |f t x - f t y| ≤ 0 * |x - y|) ∧
      ∀ N : ℕ, 2 ≤ N →
        let h : ℝ := 1 / (N : ℝ)
        let τMaxImq : ℝ := |imqLocalTruncError (fun _ ↦ 1) f (-1) h 0|
        let τMaxIq : ℝ := |iqLocalTruncError (fun _ ↦ 1) f (-1) h 0|
        (∀ t : ℝ, |imqLocalTruncError (fun _ ↦ 1) f (-1) h t| = τMaxImq) ∧
        (∀ t : ℝ, |iqLocalTruncError (fun _ ↦ 1) f (-1) h t| = τMaxIq) ∧
        Real.exp (0 * 1) * 1 * τMaxImq <
          |(1 : ℝ) - paramEulerSeq (imqEulerStep f) epsSeq 0 h 1 N| ∧
        Real.exp (0 * 1) * 1 * τMaxIq <
          |(1 : ℝ) - paramEulerSeq (iqEulerStep f) epsSeq 0 h 1 N| := by
  intro f epsSeq
  let c1 := const_ivp_standing 0 1 1
  refine ⟨c1.1, c1.2.1, c1.2.2.1, c1.2.2.2, fun N hN ↦ ?_⟩
  intro h τMaxImq τMaxIq
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hh_pos : 0 < h := by positivity
  have h2le : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hh_le : h ≤ 1 / 2 := by
    rw [show h = 1 / (N : ℝ) by rfl, div_le_iff₀ hN_pos]
    linarith
  have hh_sq_lt : h ^ 2 < 1 := by nlinarith
  have h1mh_pos : 0 < 1 - h ^ 2 := sub_pos.mpr hh_sq_lt
  have hs_pos : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr h1mh_pos
  have hs_lt_one : Real.sqrt (1 - h ^ 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    nlinarith [sq_pos_of_pos hh_pos]
  have himq_eq : ∀ t : ℝ,
      imqLocalTruncError (fun _ ↦ 1) f (-1) h t = (1 - 1 / Real.sqrt (1 - h ^ 2)) / h := by
    intro t
    rw [imqLocalTruncError_apply, imqEulerStep_apply]
    simp only [f, mul_zero, zero_add, neg_one_mul, ← sub_eq_add_neg, one_div]
  have hiq_eq : ∀ t : ℝ,
      iqLocalTruncError (fun _ ↦ 1) f (-1) h t = (1 - 1 / (1 - h ^ 2)) / h := by
    intro t
    rw [iqLocalTruncError_apply, iqEulerStep_apply]
    simp only [f, mul_zero, zero_add, neg_one_mul, ← sub_eq_add_neg, mul_one]
    rw [show (2 : ℝ) / (2 * (1 - h ^ 2)) = 1 / (1 - h ^ 2) by
      simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (1 - h ^ 2) two_ne_zero]
  refine ⟨fun t ↦ by dsimp only [τMaxImq]; rw [himq_eq t, himq_eq 0],
    fun t ↦ by dsimp only [τMaxIq]; rw [hiq_eq t, hiq_eq 0], ?_, ?_⟩
  · set x : ℝ := 1 / Real.sqrt (1 - h ^ 2) - 1
    have hx_pos : 0 < x := sub_pos.mpr ((one_lt_div hs_pos).mpr hs_lt_one)
    have hr_eq : 1 / Real.sqrt (1 - h ^ 2) = 1 + x := by ring
    have hτ_eq : τMaxImq = (N : ℝ) * x := by
      rw [show τMaxImq = |imqLocalTruncError (fun _ ↦ 1) f (-1) h 0| by rfl, himq_eq 0, hr_eq,
        show (1 - (1 + x)) / h = -((N : ℝ) * x) by dsimp only [h]; field_simp [hN_pos.ne']; ring,
        abs_neg, abs_of_pos (mul_pos hN_pos hx_pos)]
    have herr_eq :
        |(1 : ℝ) - paramEulerSeq (imqEulerStep f) epsSeq 0 h 1 N| = (1 + x) ^ N - 1 := by
      rw [paramEulerSeq_zero_rhs_imq, one_div, ← inv_pow, ← one_div, hr_eq, abs_sub_comm,
        abs_of_pos (sub_pos.mpr (one_lt_pow₀ (by linarith) (by omega)))]
    rw [zero_mul, Real.exp_zero, mul_one, one_mul, hτ_eq, herr_eq]
    linarith [one_add_mul_lt_pow_of_pos hx_pos N hN]
  · set x : ℝ := 1 / (1 - h ^ 2) - 1
    have h1mh_lt : 1 - h ^ 2 < 1 := by nlinarith [sq_pos_of_pos hh_pos]
    have hx_pos : 0 < x := sub_pos.mpr ((one_lt_div h1mh_pos).mpr h1mh_lt)
    have hr_eq : 1 / (1 - h ^ 2) = 1 + x := by ring
    have hτ_eq : τMaxIq = (N : ℝ) * x := by
      rw [show τMaxIq = |iqLocalTruncError (fun _ ↦ 1) f (-1) h 0| by rfl, hiq_eq 0, hr_eq,
        show (1 - (1 + x)) / h = -((N : ℝ) * x) by dsimp only [h]; field_simp [hN_pos.ne']; ring,
        abs_neg, abs_of_pos (mul_pos hN_pos hx_pos)]
    have herr_eq :
        |(1 : ℝ) - paramEulerSeq (iqEulerStep f) epsSeq 0 h 1 N| = (1 + x) ^ N - 1 := by
      rw [paramEulerSeq_zero_rhs_iq, one_div, ← inv_pow, ← one_div, hr_eq, abs_sub_comm,
        abs_of_pos (sub_pos.mpr (one_lt_pow₀ (by linarith) (by omega)))]
    rw [zero_mul, Real.exp_zero, mul_one, one_mul, hτ_eq, herr_eq]
    linarith [one_add_mul_lt_pow_of_pos hx_pos N hN]

end Papers.arxiv_2105_05446
