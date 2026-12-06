module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the set with
   infinite measure", arXiv:2110.02761, https://arxiv.org/abs/2110.02761. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_02761.LowerEstimate
public import Papers.arxiv_2110_02761.OrliczCharacterization

/-!
# Formal Counterexamples to Compiled Source Discrepancies

This module formalizes compiling counterexamples on genuine carriers under all standing
assumptions of M. R. Formica, E. Ostrovsky, and L. Sirota, *Tail estimations for functions
belonging to Grand Lebesgue Spaces builded on the set with infinite measure*, `arXiv:2110.02761`
(2021), documenting three mathematical discrepancies in `main.tex`.

## Main declarations

* `Papers.arxiv_2110_02761.erratum_1_0_no_prefactor_counterexample`: shows that in Section 1,
  Example 1.0 (`\label{m tail estim}`, line 195), the moment growth bound
  $\|h\|_p \le C_1 p^{1/m}$ for all $p \ge 1$ on $h(x) = h_0(x)\,\mathbf{1}_{[0,1]}(x)$ does not
  imply $T[h](t) \le \exp(-c t^m)$ for all $t \ge 0$ without a multiplicative prefactor $C > 1$:
  for $h = \mathbf{1}_{[0,1]}$ and any $m > 0$, $\|h\|_p = 1 \le p^{1/m}$ for all $p \ge 1$, while
  $T[h](1/2) = 1 > \exp(-c\,(1/2)^m)$ for every $c > 0$.
* `Papers.arxiv_2110_02761.erratum_3_1_reciprocal_log_tail_false`: shows that in Section 3,
  Example 3.1 (line 441), the claimed small-$t$ asymptotic $T[f](t) \asymp 1 / |\ln t|$ on
  $t \in (0, 1)$ is false: for every $C > 0$ there exists $t \in (0, 1)$ with
  $C / |\ln t| < T[f](t)$ (indeed $T[f](t) = e^{-t} + |\ln t| \sim |\ln t|$ as $t \to 0^+$).
* `Papers.arxiv_2110_02761.erratum_4_1_negative_threshold_false`: shows that in Section 4,
  display equation `\label{G upp estim}` (line 486), the inequality $G(t) \le I / T[f](t)$ fails
  for $t < 0$ on an infinite-measure space because $T[f](t) = \mu(X) = \infty$ gives
  $I / T[f](t) = 0 < G(t)$ whenever $G(t) > 0$.

## Source correspondence

* `main.tex`:
  - Section 1, Example 1.0 (`\label{m condit}`, `\label{m tail estim}`, lines 179–200):
    `erratum_1_0_no_prefactor_counterexample`.
  - Section 3, Example 3.1 (lines 409–443, specifically line 441):
    `erratum_3_1_reciprocal_log_tail_false`.
  - Section 4, display equation `\label{G upp estim}` (line 486):
    `erratum_4_1_negative_threshold_false`.

## Formalization notes

All three counterexamples in this module correspond directly to the entries in
`README.md#formalization-notes`. For the repaired positive statements, see
`example_1_0_tail_of_moment` (`Papers/arxiv-2110.02761/Examples.lean`), `example_3_1_tail_exact`
and `example_3_1_tail_asymptotics` (`Papers/arxiv-2110.02761/LowerEstimate.lean`), and
`chebyshev_markov_tail_orlicz_upper` (`Papers/arxiv-2110.02761/OrliczCharacterization.lean`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_02761

section Erratum1_0

private lemma indicator_Icc_unit_eLpNorm {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ)) (ENNReal.ofReal p) volume = 1 := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  change eLpNorm (Set.indicator (Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ)))
    (ENNReal.ofReal p) volume = 1
  rw [eLpNorm_indicator_const (c := (1 : ℝ)) (s := Icc (0 : ℝ) 1) (μ := volume)
    (p := ENNReal.ofReal p) measurableSet_Icc.nullMeasurableSet hp_ne_zero ENNReal.ofReal_ne_top]
  simp [Real.volume_Icc]

private lemma indicator_Icc_unit_tail_half :
    tailMeasure volume (Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ)) ((1 : ℝ) / 2) = 1 := by
  have hset :
      {x : ℝ | (1 : ℝ) / 2 < |Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x|} = Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_ofPred_eq]
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp [hx]
      norm_num
    · simp [hx]
  rw [tailMeasure_def, hset, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Counterexample to Section 1, Example 1.0 (`\label{m tail estim}`, line 195):
for $h = \mathbf{1}_{[0,1]}$ on $(\mathbb{R}, dx)$ and any $m > 0$, the moment growth condition
$\|h\|_p \le 1 \cdot p^{1/m}$ holds for all $p \ge 1$, yet there is no $c > 0$ such that
$T[h](t) \le \exp(-c t^m)$ for all $t \ge 0$ (evaluated at $t = 1/2$, where $T[h](1/2) = 1 >
\exp(-c\,(1/2)^m)$). -/
theorem erratum_1_0_no_prefactor_counterexample {m : ℝ} (hm : 0 < m) :
    let h : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) 1) 1
    (∀ p : ℝ, 1 ≤ p → eLpNorm h (ENNReal.ofReal p) volume ≤ ENNReal.ofReal (1 * p ^ (1 / m))) ∧
      ¬ ∃ c : ℝ, 0 < c ∧
        ∀ t : ℝ, 0 ≤ t → tailMeasure volume h t ≤ ENNReal.ofReal (Real.exp (-c * t ^ m)) := by
  dsimp only
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [indicator_Icc_unit_eLpNorm hp, one_mul, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hp (by positivity))
  · rintro ⟨c, hc, htail⟩
    have hhalf := htail ((1 : ℝ) / 2) (by norm_num)
    rw [indicator_Icc_unit_tail_half, ← ENNReal.ofReal_one] at hhalf
    have hpow_pos : 0 < ((1 : ℝ) / 2) ^ m := Real.rpow_pos_of_pos (by norm_num) m
    have hexp_lt : Real.exp (-c * ((1 : ℝ) / 2) ^ m) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hpow_pos)
    exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hexp_lt) hhalf

end Erratum1_0

section Erratum3_1

/-- Counterexample to Section 3, Example 3.1 (line 441):
on the infinite-measure disjoint sum $Z = (-1, 0) \oplus (0, \infty)$ with
$f(x, y) = |\ln |x||\,\mathbf{1}_{(-1,0)}(x) + e^{-y}\,\mathbf{1}_{(0,\infty)}(y)$, the tail
$T[f](t) = e^{-t} + |\ln t|$ cannot be bounded above by $C / |\ln t|$ on $(0, 1)$ for any
constant $C > 0$, refuting $T[f](t) \asymp 1 / |\ln t|$. -/
theorem erratum_3_1_reciprocal_log_tail_false :
    ∀ C : ℝ, 0 < C →
      ∃ t ∈ Ioo (0 : ℝ) 1,
        C * (1 / |Real.log t|) < (tailMeasure example31Measure example31Func t).toReal := by
  intro C hC
  let L : ℝ := max C 1 + 1
  have hL_gt_one : 1 < L := by
    have : (1 : ℝ) ≤ max C 1 := le_max_right C 1
    linarith
  have hC_lt_L : C < L := by
    have : C ≤ max C 1 := le_max_left C 1
    linarith
  let t : ℝ := Real.exp (-L)
  have ht_pos : 0 < t := Real.exp_pos (-L)
  have ht_lt_one : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨t, ⟨ht_pos, ht_lt_one⟩, ?_⟩
  have hlog_t : |Real.log t| = L := by
    rw [Real.log_exp (-L), abs_neg, abs_of_pos (by linarith)]
  have htail_real :
      (tailMeasure example31Measure example31Func t).toReal = Real.exp (-t) + L := by
    rw [example_3_1_tail_exact ht_pos, ite_eq_left_iff.mpr fun h ↦ absurd ht_lt_one h, hlog_t,
      ENNReal.toReal_ofReal (by positivity)]
  rw [htail_real, hlog_t]
  have hdiv_lt_one : 1 / L < 1 := (div_lt_one (by linarith)).mpr hL_gt_one
  have hmul_lt : C * (1 / L) < L := by
    calc
      C * (1 / L) ≤ C * 1 := mul_le_mul_of_nonneg_left hdiv_lt_one.le hC.le
      _ = C := mul_one C
      _ < L := hC_lt_L
  linarith [Real.exp_pos (-t)]

end Erratum3_1

section Erratum4_1

private lemma exp_neg_sq_lintegral_lt_top :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((if 0 < x then Real.exp (-x) else 0) ^ 2) < ⊤ := by
  have hint : IntegrableOn (fun x : ℝ ↦ (Real.exp (-x)) ^ (2 : ℝ)) (Ioi (0 : ℝ)) := by
    by_contra hnot
    have heq := example_3_1_h_rpow_norm (by norm_num : (0 : ℝ) < 2)
    rw [integral_undef hnot] at heq
    norm_num at heq
  have hcongr :
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((if 0 < x then Real.exp (-x) else 0) ^ 2)) =
        ∫⁻ x in Ioi (0 : ℝ), ‖(Real.exp (-x)) ^ (2 : ℝ)‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [mem_Ioi] at hx
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _),
      ← Real.rpow_natCast (Real.exp (-x)) 2, Nat.cast_ofNat]
  rw [hcongr]
  exact hint.hasFiniteIntegral

/-- Counterexample to Section 4, display equation `\label{G upp estim}` (line 486):
on the infinite-measure space $\mu = \mathrm{Leb}|_{(0,\infty)}$ with $G(t) = t^2$ (monotone and
positive on $(0, \infty)$ with $G(-1) = 1 > 0$) and $f(x) = e^{-x}\mathbf{1}_{(0,\infty)}(x)$,
we have $I = \int_{(0,\infty)} G(|f|)\,d\mu < \infty$, yet at $t = -1 < 0$ the tail is
$T[f](-1) = \mu(\mathbb{R}) = \infty$, so $I / T[f](-1) = 0 < 1 = G(-1)$. -/
theorem erratum_4_1_negative_threshold_false :
    let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let G : ℝ → ℝ := fun t ↦ t ^ 2
    let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
    InfiniteMeasureSpace μ ∧
      0 < G (-1) ∧
      ∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ < ⊤ ∧
      (∫⁻ x, ENNReal.ofReal (G (|f x|)) ∂μ).toReal / (tailMeasure μ f (-1)).toReal < G (-1) := by
  dsimp only
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · exact infiniteMeasureSpace_iff.mpr ⟨inferInstance, by simp [Real.volume_Ioi]⟩
  · have habs_eq :
        (fun x : ℝ ↦ ENNReal.ofReal ((|if 0 < x then Real.exp (-x) else 0|) ^ 2)) =
          fun x : ℝ ↦ ENNReal.ofReal ((if 0 < x then Real.exp (-x) else 0) ^ 2) := by
      ext x
      rw [sq_abs]
    rw [habs_eq]
    exact exp_neg_sq_lintegral_lt_top
  · have huniv : {x : ℝ | (-1 : ℝ) < |if 0 < x then Real.exp (-x) else 0|} = univ := by
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      linarith [abs_nonneg (if 0 < x then Real.exp (-x) else 0)]
    have htail_top :
        tailMeasure (volume.restrict (Ioi (0 : ℝ)))
          (fun x : ℝ ↦ if 0 < x then Real.exp (-x) else 0) (-1) = ⊤ := by
      rw [tailMeasure_def, huniv]
      simp [Real.volume_Ioi]
    rw [htail_top, ENNReal.toReal_top, div_zero]
    norm_num

end Erratum4_1

end Papers.arxiv_2110_02761
