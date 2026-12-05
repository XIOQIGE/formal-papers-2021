module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.BellTables
public import Papers.arxiv_2112_08496.Examples

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Algebraic, Gain, and Time-Scale Errata Counterexamples (`README.md#formalization-notes`)

This module constructs explicit, compiling Lean 4 counterexamples on genuine mathematical carriers
satisfying all standing hypotheses of Shakouri and Assadian (`arXiv:2112.08496v1`), witnessing
Errata 1–3 and base Erratum 5 counterexamples in `README.md#formalization-notes`. (Erratum 4 is
formalized in `Papers/arxiv_2112_08496/StabilityCounterexamples.lean` and
`Papers/arxiv_2112_08496/Corollary3Counterexamples.lean`, and higher-order Erratum 5
counterexamples in `Papers/arxiv_2112_08496/Lemma1Counterexamples.lean` and
`Papers/arxiv_2112_08496/Lemma1LimitCounterexamples.lean`.)

## Main declarations

- `Papers.arxiv_2112_08496.erratum_note1_bellRecurrence_counterexample`: refutes the lower
  binomial index $\binom{n - 1}{m - 1}$ in `\eqref{eq:note-1}` at $(n, m) = (3, 2)$ ($8 \ne 6$).
- `Papers.arxiv_2112_08496.erratum_tables_counterexample`: refutes the omitted factor of $3$ in
  Table I (`\label{table:A1}`, entry $R_{2,2}$) and Table II (`\label{table:A2}`, entry $r_3[s]$)
  using $s(t) = t^2 / 2$ at $t = 1$ ($3 \ne 1$).
- `Papers.arxiv_2112_08496.erratum_corollary2_gain_counterexample`: refutes the omission of
  $1 / g(\xi_\mu, t_\mu)$ in Corollary 2 (`\label{corollary:3}`, `\eqref{eq:cor:3-1}`) on a
  constant-gain system with $g(x, t) = 2$.
- `Papers.arxiv_2112_08496.erratum_lemma1_concavity_counterexample` and
  `Papers.arxiv_2112_08496.erratum_lemma1_item4_counterexample`: refute sign-definiteness of
  $\ddot{\kappa}$ and $\ddot{\mu}$ without convexity/concavity (`\label{lemma:1}`, items 1–2)
  and horizon invariance $\tau' = \tau$ for $\int_0^t \dot{\mu}(s)^\alpha\,\mathrm{d}s$
  (`\label{lemma:1}`, item 4).

## Source correspondence

Corresponds to Errata 1, 2, 3, and 5 in `README.md#formalization-notes` for
`root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

Theorem-level counterexamples on genuine carriers for Errata 1–3 and Erratum 5.
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix MeasureTheory Set
open scoped ContDiff Topology

/-! ### Errata 1–2: Bell recurrence (`\eqref{eq:note-1}`) and Tables I–II -/

section AlgebraicErrata

/-- **Erratum 1 counterexample** (`\eqref{eq:note-1}`):
for $(n, m) = (3, 2)$ and $s(i) = i$, the true partial exponential Bell polynomial is
$B_{3, 2}(1, 2) = 6$, whereas replacing the lower binomial index $i - 1$ by $m - 1$ in the
printed recurrence `\eqref{eq:note-1}` produces $8 \ne 6$. -/
theorem erratum_note1_bellRecurrence_counterexample :
    let s : ℕ → ℚ := fun i ↦ (i : ℚ)
    let printedRhs : ℚ := ∑ i ∈ Finset.Icc 1 (3 - 2 + 1),
      (((3 - 1).choose (2 - 1) : ℕ) : ℚ) * s i * Combinatorics.incompleteBellPoly (3 - i) 1 s
    Combinatorics.incompleteBellPoly 3 2 s = 6 ∧ printedRhs ≠ 6 := by
  intro s printedRhs
  have h1 : Combinatorics.incompleteBellPoly 1 1 s = 1 := by
    rw [Combinatorics.incompleteBellPoly_one le_rfl]
    simp [s]
  have h2 : Combinatorics.incompleteBellPoly 2 1 s = 2 := by
    rw [Combinatorics.incompleteBellPoly_one (by decide)]
    simp [s]
  have htrue : Combinatorics.incompleteBellPoly 3 2 s = 6 := by
    rw [incompleteBellPoly_recurrence 2 1 s, show Finset.Icc 1 (2 - 1 + 1) = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub, Nat.reduceAdd]
    rw [h2, h1]
    norm_num [Nat.choose, s]
  have hprint : printedRhs = 8 := by
    dsimp [printedRhs]
    rw [show Finset.Icc 1 (3 - 2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp only [Nat.reduceSub]
    rw [h2, h1]
    norm_num [Nat.choose, s]
  exact ⟨htrue, by rw [hprint]; norm_num⟩

/-- **Erratum 2 counterexample**:
for $s(t) = t^2 / 2$ at $t = 1$ (so $\dot{s}(1) = 1$, $s^{(2)}(1) = 1$, $s^{(3)}(1) = 0$),
the true values are $R_{2,2} = 3 (s^{(2)})^2 = 3 \ne 1$ and
$r_3[s] = -s^{(3)} / \dot{s}^4 + 3 (s^{(2)})^2 / \dot{s}^5 = 3 \ne 1$, whereas Tables I and II
omit the factor of $3$. -/
theorem erratum_tables_counterexample :
    let s : ℝ → ℝ := fun t ↦ t ^ 2 / 2
    let d := derivWithinSeq s Set.univ 1
    invDerivBlockPoly 2 2 d = 3 ∧
    invDerivBlockPoly 2 2 d ≠ (d 2) ^ 2 ∧
    invDerivCoeff 3 d = 3 ∧
    invDerivCoeff 3 d ≠ -d 3 / d 1 ^ 4 + (d 2) ^ 2 / d 1 ^ 5 := by
  intro s d
  have hd_fn1 : deriv s = fun t : ℝ ↦ t := by
    ext t
    have hd : HasDerivAt s t t := by
      convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
      ring
    exact hd.deriv
  have hd_fn2 : deriv (deriv s) = fun _ : ℝ ↦ (1 : ℝ) := by
    rw [hd_fn1]
    ext t
    exact (hasDerivAt_id' t).deriv
  have hd1 : d 1 = 1 := by
    dsimp [d]
    rw [derivWithinSeq_def, iteratedDerivWithin_univ, iteratedDeriv_one, hd_fn1]
  have hd2 : d 2 = 1 := by
    dsimp [d]
    rw [derivWithinSeq_def, iteratedDerivWithin_univ, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one, hd_fn2]
  have hd3 : d 3 = 0 := by
    dsimp [d]
    rw [derivWithinSeq_def, iteratedDerivWithin_univ, show (3 : ℕ) = 2 + 1 from rfl,
      iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hd_fn2]
    simp
  have htab1 : invDerivBlockPoly 2 2 d = 3 := by
    have h := (invDerivBlockPoly_tableI d).2.2.2.2.2.1
    rw [hd2] at h
    norm_num at h
    exact h
  have htab2 : invDerivCoeff 3 d = 3 := by
    have h := (invDerivCoeff_tableII d (by rw [hd1]; norm_num)).2.2.1
    rw [hd1, hd2, hd3] at h
    norm_num at h
    exact h
  refine ⟨htab1, ?_, htab2, ?_⟩
  · rw [htab1, hd2]
    norm_num
  · rw [htab2, hd1, hd2, hd3]
    norm_num

end AlgebraicErrata

/-! ### Erratum 3: Input-gain factor in Corollary 2 (`\label{corollary:3}`, `\eqref{eq:cor:3-1}`) -/

section Corollary2GainErratum

/-- **Erratum 3 counterexample** (`\label{corollary:3}`, `\eqref{eq:cor:3-1}`):
for the constant-gain scalar system $\dot{x} = 2u$ ($g(x, t) = 2$, $F = \{0\}$) on $\tau = 1$ with
exponential time-scale pair $\mu(t) = 1 - e^{-t}$, $\kappa(s) = -\ln(1 - s)$, initial time
$t_0 = 0$, initial state $x_0 = 1$, input bound $\upsilon(s) = 1/2$, and feedback
$\pi_0(\xi, t) = e^{-t}$:
1. every closed-loop trajectory $x$ of `\eqref{eq:1}` satisfies $|u(s)| = 1/2 \le \upsilon(s)$ on
   $[0, 1)$, and the repaired associated control satisfies $|u_\mu(\xi(t), t)| = 1/2 \le
   \upsilon(\mu(t))$ on $[0, \infty)$;
2. an explicit transformed trajectory $\xi(t) = 2 - e^{-t}$ with $\xi(0) = x_0$ exists, yet the
   printed inequality `\eqref{eq:cor:3-1}` omitting $1 / g(\xi_\mu, t_\mu)$ evaluates at $t = 0$ to
   $1 > 1/2 = \upsilon(\mu(0))$. -/
theorem erratum_corollary2_gain_counterexample :
    let sys : NormalFormSystem 1 := {
      f := fun _ _ _ ↦ 0
      g := fun _ _ ↦ 2
      F := fun _ _ _ ↦ {0}
      gain_ne_zero := fun _ _ _ ↦ by norm_num
      f_mem_F := fun _ _ _ _ ↦ Set.mem_singleton 0
    }
    let pair := expTimeScalePair 1 1 1 zero_lt_one zero_lt_one
    let π₀ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ t ↦ Real.exp (-t)
    let υ : ℝ → ℝ := fun _ ↦ 1 / 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
    let ξ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦
      (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2 - Real.exp (-t)
    (∀ f' : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ,
      ∀ hf' : (∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
        x 0 = x₀ →
        IsNormalFormSolution Nat.one_pos (sys.withDynamics f' hf')
          (fun s ↦ timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0 (x s) s 1)
          x (Set.Ico 0 1) →
        ∀ s ∈ Set.Ico 0 1,
          |timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0 (x s) s 1| ≤ υ (s - 0)) ∧
    ξ 0 = transformedState 1 pair.κ 0 1 x₀ 0 ∧
    IsTransformedSolution Nat.one_pos pair.μ π₀ (fun _ _ ↦ 0) 0 ξ (Set.Ici 0) ∧
    ¬ (|π₀ (ξ 0) 0 / (derivWithinSeq pair.μ (Set.Ici 0) (0 - 0) 1) ^ 1 +
        @inner ℝ _ _ (bellTransformVec 1 (derivWithinSeq pair.μ (Set.Ici 0) (0 - 0))) (ξ 0)| ≤
        υ (pair.μ (0 - 0))) := by
  intro sys pair π₀ υ x₀ ξ
  have hderiv_μ : ∀ t : ℝ, HasDerivAt pair.μ (Real.exp (-t)) t := fun t ↦ by
    have hd := (((hasDerivAt_id' t).const_mul (-1 : ℝ)).exp.const_sub 1).const_mul (1 : ℝ)
    convert hd using 1
    · ext s; simp [pair]
    · simp
  have hderiv_κ : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt pair.κ (1 / (1 - s)) s := fun s hs ↦ by
    have hsub : 0 < 1 - s := sub_pos.mpr hs.2
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u / 1) (-1) s := by
      convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).div_const 1) using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u / 1)) ((1 - s / 1)⁻¹ * (-1)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_log (by simpa using hsub.ne')).comp s h1
    rw [show pair.κ = fun u ↦ -(1 / (1 : ℝ)) * Real.log (1 - u / 1) from
      funext (expTimeScalePair_κ 1 1 1 zero_lt_one zero_lt_one)]
    convert h2.const_mul (-(1 / (1 : ℝ))) using 1
    field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ x _ _ s hs
    have hsub : 0 < 1 - s := sub_pos.mpr hs.2
    have hseq1 : derivWithinSeq pair.κ (Set.Ico 0 1) s 1 = 1 / (1 - s) := by
      rw [derivWithinSeq_def, iteratedDerivWithin_one]
      exact (hderiv_κ s hs).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) s hs)
    have hb0 : @inner ℝ _ _
        (bellTransformVec 1 (derivWithinSeq pair.κ (Set.Ico 0 1) s)) (x s) = 0 := by
      rw [PiLp.inner_apply, Finset.univ_unique]
      simp [bellTransformVec_apply]
    have htk : Real.exp (-(pair.κ s + 0)) = 1 - s := by
      dsimp [pair]
      simp only [div_one, add_zero, neg_mul, neg_neg, one_mul]
      exact Real.exp_log hsub
    rw [timeScaleController_def]
    simp only [sub_zero, pow_one]
    rw [hseq1, hb0]
    dsimp only [sys, π₀]
    rw [htk]
    have hval : (1 / (1 - s) / 2) * ((1 - s) - 0) = 1 / 2 := by
      have hne : 1 - s ≠ 0 := hsub.ne'
      field_simp
      ring
    rw [hval]
    norm_num [υ]
  · ext i
    fin_cases i
    dsimp [ξ, x₀]
    rw [transformedState_def]
    simp only [WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, bellTransformMatrix_apply]
    norm_num [invDerivBlockPoly_def, Combinatorics.incompleteBellPoly_zero_zero]
  · rw [isTransformedSolution_def]
    refine ⟨fun _ _ i ↦ Fin.elim0 i, fun t _ ↦ ?_⟩
    simp only [mul_zero, zero_add]
    have hd : HasDerivAt (fun u : ℝ ↦ 2 - Real.exp (-u)) (Real.exp (-t)) t := by
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa [mul_neg, mul_one] using ((hasDerivAt_id' t).neg).exp
      convert (hasDerivAt_const t (2 : ℝ)).sub hd1 using 1
      ring
    exact hd.hasDerivWithinAt
  · have hseq1 : derivWithinSeq pair.μ (Set.Ici 0) (0 - 0) 1 = 1 := by
      rw [sub_self, derivWithinSeq_def, iteratedDerivWithin_one]
      have hd := hderiv_μ 0
      simpa using hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) 0 self_mem_Ici)
    have hb0 : @inner ℝ _ _
        (bellTransformVec 1 (derivWithinSeq pair.μ (Set.Ici 0) (0 - 0))) (ξ 0) = 0 := by
      rw [PiLp.inner_apply, Finset.univ_unique]
      simp [bellTransformVec_apply]
    rw [hseq1, hb0]
    norm_num [π₀, υ]

end Corollary2GainErratum

/-! ### Erratum 5: Lemma 1, items 1–2 and item 4 -/

section Lemma1Errata

/-- **Erratum 5a counterexample** (`\label{lemma:1}`, items 1–2):
1. For any $n \ge 2$, the non-concave smooth function
   $\mu(t) = 1 - e^{-t} - \frac{1}{5} e^{-t} \sin(3t)$ belongs to $\mathcal{M}(n, 1)$, yet
   $\ddot{\mu}(0) = \frac{1}{5} > 0$.
2. For any $n \ge 2$, the non-convex smooth function
   $\kappa(t) = \frac{2t}{1 - t} - \frac{1}{8} \sin(4 \pi t)$ belongs to $\mathcal{K}(n, 1)$, yet
   $\ddot{\kappa}(3/8) = \frac{2048}{125} - 2 \pi^2 < 0$. -/
theorem erratum_lemma1_concavity_counterexample (n : ℕ) (_hn : 2 ≤ n) :
    let μ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - (1 / 5 : ℝ) * Real.exp (-t) * Real.sin (3 * t)
    let κ : ℝ → ℝ := fun t ↦ 2 * t / (1 - t) - (1 / 8 : ℝ) * Real.sin (4 * Real.pi * t)
    IsClassM n 1 μ ∧ 0 < iteratedDerivWithin 2 μ (Set.Ici 0) 0 ∧
    IsClassK n 1 κ ∧ iteratedDerivWithin 2 κ (Set.Ico 0 1) (3 / 8) < 0 := by
  intro μ κ
  have hd1_μ : ∀ t : ℝ, HasDerivAt μ
      (Real.exp (-t) *
        (1 + (1 / 5 : ℝ) * Real.sin (3 * t) - (3 / 5 : ℝ) * Real.cos (3 * t))) t := by
    intro t
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [mul_neg, mul_one] using ((hasDerivAt_id' t).neg).exp
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (3 * s)) (3 * Real.cos (3 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (3 : ℝ)).sin
    have hprod : HasDerivAt (fun s : ℝ ↦ (1 / 5 : ℝ) * Real.exp (-s) * Real.sin (3 * s))
        ((1 / 5 : ℝ) * (-Real.exp (-t)) * Real.sin (3 * t) +
          (1 / 5 : ℝ) * Real.exp (-t) * (3 * Real.cos (3 * t))) t :=
      (he.const_mul (1 / 5 : ℝ)).mul hsin
    convert ((hasDerivAt_const t (1 : ℝ)).sub he).sub hprod using 1
    ring
  have hM : IsClassM n 1 μ := by
    rw [isClassM_def]
    refine ⟨zero_lt_one, ?_, fun t ht ↦ ?_, by simp [μ], fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
    · have hcd : ContDiff ℝ n μ := by fun_prop
      exact hcd.contDiffOn
    · rw [(hd1_μ t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)]
      have hsin : -1 ≤ Real.sin (3 * t) := Real.neg_one_le_sin _
      have hcos : Real.cos (3 * t) ≤ 1 := Real.cos_le_one _
      have hfac :
          (1 / 5 : ℝ) ≤ 1 + (1 / 5 : ℝ) * Real.sin (3 * t) - (3 / 5 : ℝ) * Real.cos (3 * t) := by
        linarith
      exact mul_pos (Real.exp_pos _) (by linarith)
    · have hcd1 : ContDiffOn ℝ 1 μ (Set.Ici 0) := (by fun_prop : ContDiff ℝ 1 μ).contDiffOn
      have hmono : StrictMonoOn μ (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcd1.continuousOn fun s _ ↦ ?_
        rw [(hd1_μ s).deriv]
        have hsin : -1 ≤ Real.sin (3 * s) := Real.neg_one_le_sin _
        have hcos : Real.cos (3 * s) ≤ 1 := Real.cos_le_one _
        exact mul_pos (Real.exp_pos _) (by linarith)
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp [μ]
      · simpa [μ] using (hmono self_mem_Ici ht ht_pos).le
    · have hsin : -1 ≤ Real.sin (3 * t) := Real.neg_one_le_sin _
      have hexp : 0 < Real.exp (-t) := Real.exp_pos _
      have hpos : 0 < Real.exp (-t) * (1 + (1 / 5 : ℝ) * Real.sin (3 * t)) :=
        mul_pos hexp (by linarith)
      dsimp [μ]
      linarith
    · have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (nhds 0) := by
        have hmul : Tendsto (fun t : ℝ ↦ (-1 : ℝ) * t) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)
        simpa [Function.comp_def, neg_one_mul] using Real.tendsto_exp_atBot.comp hmul
      have hprod_lim :
          Tendsto (fun t : ℝ ↦ Real.exp (-t) * (1 + (1 / 5 : ℝ) * Real.sin (3 * t)))
            atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
          (by simpa using hexp_lim.mul_const (6 / 5 : ℝ))
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hsin := Real.abs_sin_le_one (3 * t)
        rw [abs_le] at hsin
        have habs : |1 + (1 / 5 : ℝ) * Real.sin (3 * t)| ≤ 6 / 5 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        exact mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
      have hlim : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t) * (1 + (1 / 5 : ℝ) * Real.sin (3 * t)))
          atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hprod_lim
      refine hlim.congr fun t ↦ ?_
      dsimp [μ]
      ring
  have hd2_μ : 0 < iteratedDerivWithin 2 μ (Set.Ici 0) 0 := by
    rw [show (2 : ℕ) = Nat.succ 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hcongr :
        derivWithin (derivWithin μ (Set.Ici 0)) (Set.Ici 0) 0 =
          derivWithin (fun t : ℝ ↦ Real.exp (-t) *
            (1 + (1 / 5 : ℝ) * Real.sin (3 * t) - (3 / 5 : ℝ) * Real.cos (3 * t))) (Set.Ici 0) 0 :=
      derivWithin_congr
        (fun t ht ↦ (hd1_μ t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht))
        ((hd1_μ 0).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) 0 self_mem_Ici))
    rw [hcongr]
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).neg).exp
    have htrig :
        HasDerivAt (fun s : ℝ ↦ 1 + (1 / 5 : ℝ) * Real.sin (3 * s) - (3 / 5 : ℝ) * Real.cos (3 * s))
          (3 / 5 : ℝ) 0 := by
      have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (3 * s)) 3 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (3 : ℝ)).sin
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (3 * s)) 0 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (3 : ℝ)).cos
      convert ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hs.const_mul (1 / 5 : ℝ))).sub
        (hc.const_mul (3 / 5 : ℝ)) using 1
      norm_num
    have hd2 :
        HasDerivAt (fun s : ℝ ↦ Real.exp (-s) *
            (1 + (1 / 5 : ℝ) * Real.sin (3 * s) - (3 / 5 : ℝ) * Real.cos (3 * s)))
          (1 / 5 : ℝ) 0 := by
      convert he.mul htrig using 1
      norm_num
    rw [hd2.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) 0 self_mem_Ici)]
    norm_num
  have hd1_κ : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt κ (2 * (1 - t)⁻¹ ^ 2 - (Real.pi / 2) * Real.cos (4 * Real.pi * t)) t := by
    intro t ht
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have hdiv : HasDerivAt (fun s : ℝ ↦ 2 * s / (1 - s))
        ((2 * (1 - t) - 2 * t * (-1)) / (1 - t) ^ 2) t := by
      convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).div
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)) hne using 1
      dsimp
      field_simp
      ring
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.sin (4 * Real.pi * s))
        ((4 * Real.pi) * Real.cos (4 * Real.pi * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (4 * Real.pi)).sin
    convert hdiv.sub (hcos.const_mul (1 / 8 : ℝ)) using 1
    field_simp
    ring
  have hK : IsClassK n 1 κ := by
    rw [isClassK_def]
    refine ⟨zero_lt_one, ?_, fun t ht ↦ ?_, by simp [κ], ?_⟩
    · intro t ht
      have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
      have hcd1 : ContDiffAt ℝ n (fun s : ℝ ↦ 2 * s / (1 - s)) t :=
        (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) hne
      have hcd2 : ContDiffAt ℝ n (fun s : ℝ ↦ (1 / 8 : ℝ) * Real.sin (4 * Real.pi * s)) t := by
        fun_prop
      exact (hcd1.sub hcd2).contDiffWithinAt
    · rw [(hd1_κ t ht).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) t ht)]
      have hinv1 : 1 ≤ (1 - t)⁻¹ := one_le_inv₀ (sub_pos.mpr ht.2) |>.mpr (by linarith [ht.1])
      have hsq : 1 ≤ (1 - t)⁻¹ ^ 2 := one_le_pow₀ hinv1
      have hcos : Real.cos (4 * Real.pi * t) ≤ 1 := Real.cos_le_one _
      have hpi4 : Real.pi < 4 := Real.pi_lt_d2.trans (by norm_num)
      nlinarith [Real.pi_pos]
    · have hinv_top :
          Tendsto (fun t : ℝ ↦ 2 * (1 - t)⁻¹) (nhdsWithin 1 (Set.Iio 1)) atTop := by
        refine Tendsto.const_mul_atTop zero_lt_two (tendsto_inv_nhdsGT_zero.comp ?_)
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : ContinuousAt (fun t : ℝ ↦ 1 - t) 1 :=
            continuousAt_const.sub continuousAt_id
          have hlim : Tendsto (fun t : ℝ ↦ 1 - t) (nhdsWithin 1 (Set.Iio 1)) (nhds (1 - 1)) :=
            hcont.continuousWithinAt.tendsto
          simpa using hlim
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact sub_pos.mpr ht.out
      have hκ_lower : ∀ t : ℝ, 2 * (1 - t)⁻¹ + (-3 : ℝ) ≤ κ t := by
        intro t
        have hsin := Real.abs_sin_le_one (4 * Real.pi * t)
        rw [abs_le] at hsin
        by_cases ht1 : t = 1
        · subst ht1
          have hsin1 := Real.abs_sin_le_one (4 * Real.pi * 1)
          rw [abs_le] at hsin1
          dsimp [κ]
          rw [sub_self, div_zero, _root_.inv_zero, mul_zero, zero_sub, zero_add]
          linarith
        · have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
          have hrat : 2 * t / (1 - t) = 2 * (1 - t)⁻¹ - 2 := by
            field_simp
            ring
          dsimp [κ]
          rw [hrat]
          linarith
      exact tendsto_atTop_mono hκ_lower (hinv_top.atTop_add tendsto_const_nhds)
  have hd2_κ : iteratedDerivWithin 2 κ (Set.Ico 0 1) (3 / 8) < 0 := by
    have ht38 : (3 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h2eq : iteratedDerivWithin 2 κ (Set.Ico 0 1) (3 / 8) =
        derivWithin (derivWithin κ (Set.Ico 0 1)) (Set.Ico 0 1) (3 / 8) := by
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
    rw [h2eq]
    have hcongr :
        derivWithin (derivWithin κ (Set.Ico 0 1)) (Set.Ico 0 1) (3 / 8) =
          derivWithin (fun t : ℝ ↦ 2 * (1 - t)⁻¹ ^ 2 - (Real.pi / 2) * Real.cos (4 * Real.pi * t))
            (Set.Ico 0 1) (3 / 8) :=
      derivWithin_congr
        (fun t ht ↦ (hd1_κ t ht).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) t ht))
        ((hd1_κ (3 / 8) ht38).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) (3 / 8) ht38))
    rw [hcongr]
    have hsub_d : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) (64 / 25 : ℝ) (3 / 8) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (3 / 8) := by
        convert (hasDerivAt_const (3 / 8 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (3 / 8)) using 1
        ring
      convert h1.inv (by norm_num) using 1
      norm_num
    have hterm1 : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)⁻¹ ^ 2) (2048 / 125 : ℝ) (3 / 8) := by
      convert (hsub_d.pow 2).const_mul (2 : ℝ) using 1
      norm_num
    have hterm2 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * Real.cos (4 * Real.pi * t))
        (2 * Real.pi ^ 2) (3 / 8) := by
      have hc : HasDerivAt (fun t : ℝ ↦ Real.cos (4 * Real.pi * t))
          (-(4 * Real.pi) * Real.sin (4 * Real.pi * (3 / 8))) (3 / 8) := by
        simpa [mul_comm] using ((hasDerivAt_id' (3 / 8 : ℝ)).const_mul (4 * Real.pi)).cos
      have hsin32 : Real.sin (4 * Real.pi * (3 / 8)) = -1 := by
        rw [show 4 * Real.pi * (3 / 8 : ℝ) = Real.pi + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two, Real.cos_pi]
      rw [hsin32] at hc
      convert hc.const_mul (Real.pi / 2) using 1
      ring
    have hdiff :
        HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)⁻¹ ^ 2 - (Real.pi / 2) * Real.cos (4 * Real.pi * t))
          (2048 / 125 - 2 * Real.pi ^ 2) (3 / 8) :=
      hterm1.sub hterm2
    rw [hdiff.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 1) (3 / 8) ht38)]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  exact ⟨hM, hd2_μ, hK, hd2_κ⟩

/-- **Erratum 5b counterexample** (`\label{lemma:1}`, item 4):
for $n \ge 1$ and $\mu(t) = 1 - e^{-t} \in \mathcal{M}(n, 1)$, integrating $\dot{\mu}(s)^2$
($\alpha = 2 \ge 1$) produces $\nu(t) = \int_0^t \dot{\mu}(s)^2\,\mathrm{d}s =
\frac{1}{2}(1 - e^{-2t})$, which belongs to $\mathcal{M}(n, 1/2)$ rather than
$\mathcal{M}(n, 1)$. -/
theorem erratum_lemma1_item4_counterexample (n : ℕ) (_hn : 1 ≤ n) :
    let μ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
    let ν : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (derivWithin μ (Set.Ici 0) s) ^ (2 : ℝ)
    IsClassM n 1 μ ∧ IsClassM n (1 / 2) ν ∧ ¬ IsClassM n 1 ν := by
  intro μ ν
  have hM : IsClassM n 1 μ := by
    have hm := example1_classM le_rfl n zero_lt_one (fun _ : Fin 1 ↦ Real.exp 1)
      (fun _ : Fin 1 ↦ 1) (fun _ ↦ Real.one_lt_exp_iff.mpr zero_lt_one) (fun _ ↦ zero_lt_one)
    convert hm using 1
    ext t
    simp [μ, Real.rpow_def_of_pos (Real.exp_pos 1)]
  let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (1 - Real.exp (-2 * t))
  have hν_eq : ∀ t ∈ Set.Ici (0 : ℝ), ν t = g t := by
    intro t ht
    have hcongr : Set.EqOn (fun s ↦ (derivWithin μ (Set.Ici 0) s) ^ (2 : ℝ))
        (fun s ↦ Real.exp (-2 * s)) (Set.uIcc 0 t) := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have hs0 : s ∈ Set.Ici (0 : ℝ) := hs.1
      have hd : HasDerivAt μ (Real.exp (-s)) s := by
        simpa [μ] using ((hasDerivAt_id' s).neg).exp.const_sub 1
      change (derivWithin μ (Set.Ici 0) s) ^ (2 : ℝ) = Real.exp (-2 * s)
      rw [hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) s hs0),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← Real.exp_nsmul]
      congr 1
      ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * s))
      (f' := fun s : ℝ ↦ Real.exp (-2 * s))
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) s := by
          simpa using (hasDerivAt_id' s).const_mul (-2 : ℝ)
        convert h1.exp.const_mul (-(1 / 2 : ℝ)) using 1
        ring)
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    calc
      ν t = ∫ s in (0 : ℝ)..t, (derivWithin μ (Set.Ici 0) s) ^ (2 : ℝ) := rfl
      _ = ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) := intervalIntegral.integral_congr hcongr
      _ = -(1 / 2 : ℝ) * Real.exp (-2 * t) - -(1 / 2 : ℝ) * Real.exp (-2 * 0) := hint
      _ = g t := by
        dsimp [g]
        simp only [mul_zero, Real.exp_zero, mul_one]
        ring
  have hg_M : IsClassM n (1 / 2) g := by
    have hm := example1_classM le_rfl n (by norm_num : (0 : ℝ) < 1 / 2)
      (fun _ : Fin 1 ↦ Real.exp 1) (fun _ : Fin 1 ↦ 2)
      (fun _ ↦ Real.one_lt_exp_iff.mpr zero_lt_one) (fun _ ↦ by norm_num)
    convert hm using 1
    ext t
    simp [g, Real.rpow_def_of_pos (Real.exp_pos 1), mul_comm]
  have hg_M' := (isClassM_def n (1 / 2) g).mp hg_M
  have hν_M : IsClassM n (1 / 2) ν := by
    rw [isClassM_def]
    refine ⟨hg_M'.1, hg_M'.2.1.congr hν_eq, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, ?_⟩
    · rw [derivWithin_congr hν_eq (hν_eq t ht)]
      exact hg_M'.2.2.1 t ht
    · rw [hν_eq 0 self_mem_Ici, hg_M'.2.2.2.1]
    · rw [hν_eq t ht]
      exact hg_M'.2.2.2.2.1 t ht
    · refine hg_M'.2.2.2.2.2.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hν_eq t ht).symm
  have hnot : ¬ IsClassM n 1 ν := by
    intro h1
    have hlim1 := (isClassM_def n 1 ν).mp h1 |>.2.2.2.2.2
    have hlim2 := (isClassM_def n (1 / 2) ν).mp hν_M |>.2.2.2.2.2
    have heq : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique hlim1 hlim2
    norm_num at heq
  exact ⟨hM, hν_M, hnot⟩

end Lemma1Errata

end Papers.arxiv_2112_08496

end
