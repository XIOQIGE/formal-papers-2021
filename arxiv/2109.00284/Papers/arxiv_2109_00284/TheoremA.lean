module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00284.AdmissibleDomains

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Linearization via Koenigs' Sequence (`Theorem A`)

Formalization of **Theorem A (i)–(iv)** from Section 3.3 of *Linearization of complex hyperbolic
Dulac germs* (`arXiv:2109.00284`), together with counterexamples and a sharp repair for part (ii),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_00284.koenigsLimit`: Koenigs linearization defined by the telescoping
  series $\zeta + \sum_{n=0}^{\infty} \bigl((f^{\circ(n+1)}(\zeta) - (n+1)\beta) -
  (f^{\circ n}(\zeta) - n\beta)\bigr)$.
* `Papers.arxiv_2109_00284.theorem_A_i`: uniform convergence of $(f^{\circ n} - n\beta)_n$ on
  $D_R^f$, analyticity of `koenigsLimit` on `interior (domainTail (maximalInvariantSub f D) R)`
  (and on every open subset thereof), and Abel's equation $\varphi \circ f = \varphi + \beta$.
* `Papers.arxiv_2109_00284.theorem_A_ii_counterexample_rightHalfPlane`,
  `Papers.arxiv_2109_00284.theorem_A_ii_counterexample_exp`,
  `Papers.arxiv_2109_00284.not_theorem_A_ii_literal`: explicit refutations of the literal claim
  that $f$-invariance of $D_R^f \cap \{\Im(\zeta) = 0\}$ implies $\varphi$-invariance.
* `Papers.arxiv_2109_00284.theorem_A_real_invariance_repair`: sharp repair proving
  $\Im(\beta) = 0$, preservation of $\{\Im(\zeta) = 0\}$ and $\{\Re(\zeta) > 0, \Im(\zeta) = 0\}$,
  and mapping into $D \cap \{\Im(\zeta) = 0\}$ when $D$ contains a ray $[R', +\infty)$ with
  $R' + 1 \le R$.
* `Papers.arxiv_2109_00284.theorem_A_iii`: `IsTangentToIdOn` and the refined
  $o(\boldsymbol{L}_k^{-\nu})$ asymptotic bound on $O(x)$-bounded strip domains for $k \ge 0$.
* `Papers.arxiv_2109_00284.theorem_A_iv`: uniqueness on $(D_1)_R$.
* `Papers.arxiv_2109_00284.theorem_A`, `Papers.arxiv_2109_00284.theorem_A_nonvacuity_witness`:
  combined Theorem A and a joint non-vacuity witness with $\beta = 2 + 3i$.

## Source correspondence

* Section 3.3 (`main.tex`, lines 814–981, `Theorem A`).

## Formalization notes

* `main.tex:836–838` (Theorem A (ii)) claims that if $D_R^f \cap \{\zeta \in \mathbb{C}^+ :
  \Im(\zeta) = 0\}$ is $f$-invariant, then it is also $\varphi$-invariant. Even when
  $\varphi(\zeta) \in \mathbb{R}$, $\varphi$ can shift points to the left of $R$ so that
  $\varphi(R) < R$ exits $D_R^f$ at the left boundary; see `not_theorem_A_ii_literal`,
  `theorem_A_real_invariance_repair`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset Real Set
open scoped Topology

namespace Papers.arxiv_2109_00284

/-! ### 1. Koenigs Sequence and Telescoping Limit API -/

/-- The Koenigs linearization limit defined by the telescoping series
$\zeta + \sum_{n=0}^{\infty} \bigl((f^{\circ(n+1)}(\zeta) - (n+1)\beta) -
(f^{\circ n}(\zeta) - n\beta)\bigr)$. -/
def koenigsLimit (f : ℂ → ℂ) (β ζ : ℂ) : ℂ :=
  ζ + ∑' n : ℕ, (f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β))

/-- Definitional formula for `koenigsLimit`. -/
theorem koenigsLimit_def (f : ℂ → ℂ) (β ζ : ℂ) :
    koenigsLimit f β ζ =
      ζ + ∑' n : ℕ, (f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β)) := by
  unfold koenigsLimit; rfl

/-- Partial sums of the Koenigs telescoping series recover `f^[N] ζ - N * β`. -/
theorem koenigsSeq_partial_sum (f : ℂ → ℂ) (β ζ : ℂ) (N : ℕ) :
    ζ + ∑ n ∈ Finset.range N,
      (f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β)) =
      f^[N] ζ - (N : ℂ) * β := by
  have hsum := Finset.sum_range_sub (fun n : ℕ ↦ f^[n] ζ - (n : ℂ) * β) N
  simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, sub_zero] at hsum
  rw [hsum]; ring

/-- Pointwise convergence of `f^[n] ζ - n * β` to `koenigsLimit f β ζ` when the difference series
is summable. -/
theorem tendsto_koenigsSeq_of_summable {f : ℂ → ℂ} {β ζ : ℂ}
    (hs : Summable (fun n : ℕ ↦
      f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β))) :
    Tendsto (fun n : ℕ ↦ f^[n] ζ - (n : ℂ) * β) atTop (𝓝 (koenigsLimit f β ζ)) := by
  have hlim : Tendsto (fun N : ℕ ↦ ζ + ∑ n ∈ Finset.range N,
      (f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β)))
      atTop (𝓝 (koenigsLimit f β ζ)) := by
    rw [koenigsLimit_def]; exact tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat
  exact hlim.congr (koenigsSeq_partial_sum f β ζ)

/-- The maximal `f`-invariant subset of `D` is contained in `D`. -/
theorem maximalInvariantSub_subset (f : ℂ → ℂ) (D : Set ℂ) : maximalInvariantSub f D ⊆ D := by
  intro ζ hζ
  rcases mem_maximalInvariantSub_iff.mp hζ with ⟨E, hED, _, hζE⟩
  exact hED hζE

/-! ### 2. Theorem A (i): Existence, Analyticity, and Abel's Equation -/

private lemma iteratedExp_zero_nonneg (k : ℕ) : 0 ≤ Real.iteratedExp k 0 := by
  cases k with
  | zero => simp
  | succ m => exact (Real.iteratedExp_pos (Nat.succ_pos m) 0).le

private lemma exists_theorem_A_threshold {β : ℂ} (hβ : 0 < β.re) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {D : Set ℂ} (hD : IsAdmissibleDomain β ε k D) {C : ℝ} (hC : Real.iteratedExp k 0 < C)
    {f : ℂ → ℂ} (hf_ana : AnalyticOnNhd ℂ f (domainTail D C))
    (hf_asy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k) :
    ∃ R₀ > C, ∀ R ≥ R₀, Real.iteratedExp k 0 < R ∧ 0 < driftLower β ε k R ∧
      (domainTail (maximalInvariantSub f D) R).Nonempty ∧
      (∀ ζ ∈ domainTail D R,
        ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ) := by
  rcases prop_3_4_invariance hβ hε k hD hC hf_ana hf_asy with ⟨R₁, hR₁C, hprop⟩
  rcases Metric.tendsto_atTop.mp (tendsto_driftLower_atTop β hε k) (β.re / 2)
    (half_pos hβ) with ⟨R₂, hR₂⟩
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁C (le_max_left R₁ R₂), fun R hR ↦ ?_⟩
  rcases hprop R ((le_max_left R₁ R₂).trans hR) with ⟨_, _, hne, hbox⟩
  have hd := hR₂ R ((le_max_right R₁ R₂).trans hR)
  rw [Real.dist_eq, abs_lt] at hd
  exact ⟨hC.trans (hR₁C.trans_le ((le_max_left R₁ R₂).trans hR)),
    by linarith only [hβ, hd.1], hne, hbox⟩

/-- On an admissible threshold tail `R`, `domainTail (maximalInvariantSub f D) R` is
`f`-invariant. -/
theorem mapsTo_domainTail_maximalInvariantSub {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R)
    (hdrift : 0 < driftLower β ε k R)
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ) :
    MapsTo f (domainTail (maximalInvariantSub f D) R)
      (domainTail (maximalInvariantSub f D) R) := by
  intro ζ hζ
  rcases mem_domainTail_iff.mp hζ with ⟨hζ_inv, hζR⟩
  have hlo := (mem_shiftBox_iff.mp (hstep ζ (mem_domainTail_iff.mpr
    ⟨maximalInvariantSub_subset f D hζ_inv, hζR⟩)).2).1
  have hmono : driftLower β ε k R ≤ driftLower β ε k ζ.re :=
    (driftLower_strictMonoOn β hε k).monotoneOn hR_exp (hR_exp.trans_le hζR) hζR
  exact mem_domainTail_iff.mpr
    ⟨mapsTo_maximalInvariantSub f D hζ_inv, by linarith only [hζR, hlo, hdrift, hmono]⟩

/-- Forward iterate invariance and linear lower bounds on `(f^[n] ζ).re`. -/
theorem iterate_re_ge_add_mul {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R) (hdrift : 0 < driftLower β ε k R)
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ)
    {ζ : ℂ} (hζ : ζ ∈ domainTail (maximalInvariantSub f D) R) (n : ℕ) :
    f^[n] ζ ∈ domainTail (maximalInvariantSub f D) R ∧
      ζ.re + (n : ℝ) * driftLower β ε k ζ.re ≤ (f^[n] ζ).re ∧
      R + (n : ℝ) * driftLower β ε k R ≤ (f^[n] ζ).re := by
  have hmaps := mapsTo_domainTail_maximalInvariantSub hε hR_exp hdrift hstep
  have hζR : R ≤ ζ.re := (mem_domainTail_iff.mp hζ).2
  have hρζ := (driftLower_strictMonoOn β hε k).monotoneOn hR_exp (hR_exp.trans_le hζR) hζR
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨hζ, le_rfl, hζR⟩
  | succ n ih =>
    rcases ih with ⟨hn_mem, hn_ζ, hn_R⟩
    have hn_D : f^[n] ζ ∈ domainTail D R := mem_domainTail_iff.mpr
      ⟨maximalInvariantSub_subset f D (mem_domainTail_iff.mp hn_mem).1,
        (mem_domainTail_iff.mp hn_mem).2⟩
    have hlo := (mem_shiftBox_iff.mp (hstep (f^[n] ζ) hn_D).2).1
    have hnn_ζ : 0 ≤ (n : ℝ) * driftLower β ε k ζ.re :=
      mul_nonneg (Nat.cast_nonneg n) (hdrift.le.trans hρζ)
    have hζ_le_fn : ζ.re ≤ (f^[n] ζ).re := by linarith only [hn_ζ, hnn_ζ]
    have hρ_le := (driftLower_strictMonoOn β hε k).monotoneOn (hR_exp.trans_le hζR)
      (hR_exp.trans_le (hζR.trans hζ_le_fn)) hζ_le_fn
    rw [Function.iterate_succ_apply']
    refine ⟨hmaps hn_mem, ?_, ?_⟩ <;> · push_cast; linarith only [hn_ζ, hn_R, hlo, hρζ, hρ_le]

/-- Decay estimates on Koenigs telescoping increments in terms of both `ζ.re` and `R`. -/
theorem norm_koenigsDiff_le {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R) (hdrift : 0 < driftLower β ε k R)
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ)
    {ζ : ℂ} (hζ : ζ ∈ domainTail (maximalInvariantSub f D) R) (n : ℕ) :
    ‖f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β)‖ ≤
        decayBound ε k (ζ.re + (n : ℝ) * driftLower β ε k ζ.re) ∧
      ‖f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β)‖ ≤
        decayBound ε k (R + (n : ℝ) * driftLower β ε k R) := by
  rcases iterate_re_ge_add_mul hε hR_exp hdrift hstep hζ n with ⟨hn_mem, hn_ζ, hn_R⟩
  have hbd := (hstep (f^[n] ζ) (mem_domainTail_iff.mpr
    ⟨maximalInvariantSub_subset f D (mem_domainTail_iff.mp hn_mem).1,
      (mem_domainTail_iff.mp hn_mem).2⟩)).1
  rw [show f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β) =
      f (f^[n] ζ) - (f^[n] ζ + β) by rw [Function.iterate_succ_apply']; push_cast; ring]
  have hζR : R ≤ ζ.re := (mem_domainTail_iff.mp hζ).2
  have hρζ := (driftLower_strictMonoOn β hε k).monotoneOn hR_exp (hR_exp.trans_le hζR) hζR
  have hR_add : Real.iteratedExp k 0 < R + (n : ℝ) * driftLower β ε k R := by
    have hnn : 0 ≤ (n : ℝ) * driftLower β ε k R := mul_nonneg (Nat.cast_nonneg n) hdrift.le
    linarith only [hR_exp, hnn]
  have hζ_add : Real.iteratedExp k 0 < ζ.re + (n : ℝ) * driftLower β ε k ζ.re := by
    have hnn : 0 ≤ (n : ℝ) * driftLower β ε k ζ.re :=
      mul_nonneg (Nat.cast_nonneg n) (hdrift.le.trans hρζ)
    linarith only [hR_exp, hζR, hnn]
  exact ⟨hbd.trans ((decayBound_strictAntiOn hε k).antitoneOn hζ_add (hR_add.trans_le hn_R) hn_ζ),
    hbd.trans ((decayBound_strictAntiOn hε k).antitoneOn hR_add (hR_add.trans_le hn_R) hn_R)⟩

/-- Uniform convergence of `fun n ζ ↦ f^[n] ζ - (n : ℂ) * β` to `koenigsLimit f β` on
`domainTail (maximalInvariantSub f D) R`. -/
theorem tendstoUniformlyOn_koenigsLimit {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R)
    (hdrift : 0 < driftLower β ε k R)
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ) :
    TendstoUniformlyOn (fun n : ℕ ↦ fun ζ ↦ f^[n] ζ - (n : ℂ) * β) (koenigsLimit f β)
      atTop (domainTail (maximalInvariantSub f D) R) := by
  have hsum_u := summable_decayBound_add_mul hε k
    ((iteratedExp_zero_nonneg k).trans_lt hR_exp) hdrift
  have htsum := tendstoUniformlyOn_tsum_nat
    (f := fun n ζ ↦ f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β))
    hsum_u (fun n ζ hζ ↦ (norm_koenigsDiff_le hε hR_exp hdrift hstep hζ n).2)
  rw [Metric.tendstoUniformlyOn_iff] at htsum ⊢
  intro δ hδ
  filter_upwards [htsum δ hδ] with N hN ζ hζ
  rw [koenigsLimit_def, ← koenigsSeq_partial_sum f β ζ N, dist_eq_norm, add_sub_add_left_eq_sub]
  simpa [dist_eq_norm] using hN ζ hζ

/-- Analyticity of `koenigsLimit f β` on `interior (domainTail (maximalInvariantSub f D) R)`. -/
theorem analyticOnNhd_koenigsLimit {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {C R : ℝ}
    {f : ℂ → ℂ} (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R) (hRC : C ≤ R)
    (hdrift : 0 < driftLower β ε k R) (hf_ana : AnalyticOnNhd ℂ f (domainTail D C))
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ) :
    AnalyticOnNhd ℂ (koenigsLimit f β) (interior (domainTail (maximalInvariantSub f D) R)) := by
  have hmaps := mapsTo_domainTail_maximalInvariantSub hε hR_exp hdrift hstep
  have hana_iter : ∀ n : ℕ, ∀ ζ ∈ domainTail (maximalInvariantSub f D) R,
      AnalyticAt ℂ (f^[n]) ζ := fun n ↦ by
    induction n with
    | zero => intro ζ _; exact analyticAt_id
    | succ n ih =>
      intro ζ hζ
      have hn_mem := hmaps.iterate n hζ
      have hn_DC : f^[n] ζ ∈ domainTail D C := mem_domainTail_iff.mpr
        ⟨maximalInvariantSub_subset f D (mem_domainTail_iff.mp hn_mem).1,
          hRC.trans (mem_domainTail_iff.mp hn_mem).2⟩
      rw [Function.iterate_succ']
      exact (hf_ana (f^[n] ζ) hn_DC).comp (ih ζ hζ)
  have hdiff_seq : ∀ n : ℕ, DifferentiableOn ℂ (fun ζ ↦ f^[n] ζ - (n : ℂ) * β)
      (interior (domainTail (maximalInvariantSub f D) R)) := fun n ζ hζ ↦
    ((hana_iter n ζ (interior_subset hζ)).sub
      analyticAt_const).differentiableAt.differentiableWithinAt
  have hunif := ((tendstoUniformlyOn_koenigsLimit hε hR_exp hdrift hstep).mono
    interior_subset).tendstoLocallyUniformlyOn
  exact (Complex.analyticOnNhd_iff_differentiableOn isOpen_interior).mpr
    (hunif.differentiableOn (Filter.Eventually.of_forall hdiff_seq) isOpen_interior)

/-- Analyticity of `koenigsLimit f β` on any open subset of
`domainTail (maximalInvariantSub f D) R`. -/
theorem analyticOnNhd_koenigsLimit_of_isOpen {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {C R : ℝ}
    {f : ℂ → ℂ} (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R) (hRC : C ≤ R)
    (hdrift : 0 < driftLower β ε k R) (hf_ana : AnalyticOnNhd ℂ f (domainTail D C))
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ)
    {U : Set ℂ} (hU_sub : U ⊆ domainTail (maximalInvariantSub f D) R) (hU_open : IsOpen U) :
    AnalyticOnNhd ℂ (koenigsLimit f β) U :=
  (analyticOnNhd_koenigsLimit hε hR_exp hRC hdrift hf_ana hstep).mono
    (interior_maximal hU_sub hU_open)

/-- Abel's functional equation `koenigsLimit f β (f ζ) = koenigsLimit f β ζ + β` on
`domainTail (maximalInvariantSub f D) R`. -/
theorem koenigsLimit_abel {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R) (hdrift : 0 < driftLower β ε k R)
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ)
    {ζ : ℂ} (hζ : ζ ∈ domainTail (maximalInvariantSub f D) R) :
    koenigsLimit f β (f ζ) = koenigsLimit f β ζ + β := by
  have hsum_u := summable_decayBound_add_mul hε k
    ((iteratedExp_zero_nonneg k).trans_lt hR_exp) hdrift
  have hfζ := mapsTo_domainTail_maximalInvariantSub hε hR_exp hdrift hstep hζ
  have ht1 := tendsto_koenigsSeq_of_summable (hsum_u.of_norm_bounded
    (fun n ↦ (norm_koenigsDiff_le hε hR_exp hdrift hstep hζ n).2))
  have ht2 := tendsto_koenigsSeq_of_summable (hsum_u.of_norm_bounded
    (fun n ↦ (norm_koenigsDiff_le hε hR_exp hdrift hstep hfζ n).2))
  have ht1' : Tendsto (fun n : ℕ ↦ f^[n] (f ζ) - (n : ℂ) * β) atTop
      (𝓝 (koenigsLimit f β ζ + β)) := by
    refine ((ht1.comp (tendsto_add_atTop_nat 1)).add_const β).congr (fun n ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← Function.iterate_succ_apply f n ζ]; push_cast; ring
  exact tendsto_nhds_unique ht2 ht1'

/-- **Theorem A (i)** (existence, uniform convergence, analyticity, and Abel's equation). -/
theorem theorem_A_i {β : ℂ} (hβ : 0 < β.re) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {D : Set ℂ} (_hD_sub : D ⊆ rightHalfPlane) (hD : IsAdmissibleDomain β ε k D)
    {C : ℝ} (hC : Real.iteratedExp k 0 < C) {f : ℂ → ℂ}
    (hf_ana : AnalyticOnNhd ℂ f (domainTail D C))
    (hf_asy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k) :
    ∃ R₀ > C, ∀ R ≥ R₀,
      Real.iteratedExp k 0 < R ∧ 0 < driftLower β ε k R ∧
      (domainTail (maximalInvariantSub f D) R).Nonempty ∧
      MapsTo f (domainTail (maximalInvariantSub f D) R)
        (domainTail (maximalInvariantSub f D) R) ∧
      (∀ ζ ∈ domainTail (maximalInvariantSub f D) R, ∀ n : ℕ,
        R + (n : ℝ) * driftLower β ε k R ≤ (f^[n] ζ).re ∧
        ‖f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β)‖ ≤
          decayBound ε k (R + (n : ℝ) * driftLower β ε k R)) ∧
      TendstoUniformlyOn (fun n : ℕ ↦ fun ζ ↦ f^[n] ζ - (n : ℂ) * β) (koenigsLimit f β)
        atTop (domainTail (maximalInvariantSub f D) R) ∧
      AnalyticOnNhd ℂ (koenigsLimit f β) (interior (domainTail (maximalInvariantSub f D) R)) ∧
      (∀ U ⊆ domainTail (maximalInvariantSub f D) R, IsOpen U → MapsTo f U U →
        AnalyticOnNhd ℂ (koenigsLimit f β) U) ∧
      (∀ ζ ∈ domainTail (maximalInvariantSub f D) R,
        koenigsLimit f β (f ζ) = koenigsLimit f β ζ + β) := by
  rcases exists_theorem_A_threshold hβ hε k hD hC hf_ana hf_asy with ⟨R₀, hR₀C, hth⟩
  refine ⟨R₀, hR₀C, fun R hR ↦ ?_⟩
  rcases hth R hR with ⟨hR_exp, hdrift, hne, hbox⟩
  have hRC : C ≤ R := (hR₀C.trans_le hR).le
  exact ⟨hR_exp, hdrift, hne, mapsTo_domainTail_maximalInvariantSub hε hR_exp hdrift hbox,
    fun ζ hζ n ↦ ⟨(iterate_re_ge_add_mul hε hR_exp hdrift hbox hζ n).2.2,
      (norm_koenigsDiff_le hε hR_exp hdrift hbox hζ n).2⟩,
    tendstoUniformlyOn_koenigsLimit hε hR_exp hdrift hbox,
    analyticOnNhd_koenigsLimit hε hR_exp hRC hdrift hf_ana hbox,
    fun U hU_sub hU_open _ ↦
      analyticOnNhd_koenigsLimit_of_isOpen hε hR_exp hRC hdrift hf_ana hbox hU_sub hU_open,
    fun ζ hζ ↦ koenigsLimit_abel hε hR_exp hdrift hbox hζ⟩

/-! ### 3. Theorem A (iii): Asymptotics on `D_R^f` and `O(x)`-Bounded Strips -/

/-- Explicit logarithmic decay bound
`‖koenigsLimit f β ζ - ζ‖ ≤ C_ν / (log^{\circ k}(Re ζ))^{ε - ν}` for `0 < ν < ε` on
`domainTail (maximalInvariantSub f D) R`. -/
theorem norm_koenigsLimit_sub_le {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R) (hdrift : 0 < driftLower β ε k R)
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ)
    {ν : ℝ} (hν : 0 < ν) (hνε : ν < ε) :
    ∃ C_ν > 0, ∀ ζ ∈ domainTail (maximalInvariantSub f D) R,
      ‖koenigsLimit f β ζ - ζ‖ ≤ C_ν * ((Real.iteratedLog k ζ.re) ^ (ε - ν))⁻¹ := by
  have hR_pos := (iteratedExp_zero_nonneg k).trans_lt hR_exp
  have hsum_ν := summable_decayBound_add_mul hν k hR_pos hdrift
  set C_ν : ℝ := ∑' n : ℕ, decayBound ν k (R + (n : ℝ) * driftLower β ε k R)
  have hC_pos : 0 < C_ν := by
    have h0 : 0 < decayBound ν k (R + (0 : ℕ) * driftLower β ε k R) := by
      simpa using decayBound_pos ν hR_exp
    exact h0.trans_le (hsum_ν.le_tsum 0 fun i _ ↦ (decayBound_pos ν (by
      have hnn : 0 ≤ (i : ℝ) * driftLower β ε k R := mul_nonneg (Nat.cast_nonneg i) hdrift.le
      linarith only [hR_exp, hnn])).le)
  refine ⟨C_ν, hC_pos, fun ζ hζ ↦ ?_⟩
  have hζR : R ≤ ζ.re := (mem_domainTail_iff.mp hζ).2
  have hζ_exp : Real.iteratedExp k 0 < ζ.re := hR_exp.trans_le hζR
  have hρζ := (driftLower_strictMonoOn β hε k).monotoneOn hR_exp hζ_exp hζR
  let Δ : ℕ → ℂ := fun n ↦ f^[n + 1] ζ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ - (n : ℕ) * β)
  have hsum_Δ : Summable (fun n ↦ ‖Δ n‖) :=
    (summable_decayBound_add_mul hε k hR_pos hdrift).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_koenigsDiff_le hε hR_exp hdrift hstep hζ n).2)
  have hbound_n : ∀ n : ℕ, ‖Δ n‖ ≤ ((Real.iteratedLog k ζ.re) ^ (ε - ν))⁻¹ *
      decayBound ν k (R + (n : ℝ) * driftLower β ε k R) := fun n ↦ by
    set x_n : ℝ := ζ.re + (n : ℝ) * driftLower β ε k ζ.re
    have hnn_ζ : 0 ≤ (n : ℝ) * driftLower β ε k ζ.re :=
      mul_nonneg (Nat.cast_nonneg n) (hdrift.trans_le hρζ).le
    have hx_ge_ζ : ζ.re ≤ x_n := by dsimp [x_n]; linarith only [hnn_ζ]
    have hx_exp : Real.iteratedExp k 0 < x_n := hζ_exp.trans_le hx_ge_ζ
    have hlog_ζ_pos := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hζ_exp
    have hlog_x_pos := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hx_exp
    have hinv_le := inv_anti₀ (Real.rpow_pos_of_pos hlog_ζ_pos (ε - ν))
      (Real.rpow_le_rpow hlog_ζ_pos.le (Real.monotoneOn_iteratedLog k hζ_exp hx_exp hx_ge_ζ)
        (sub_pos.mpr hνε).le)
    have hpow : (Real.iteratedLog k x_n) ^ ε =
        (Real.iteratedLog k x_n) ^ ν * (Real.iteratedLog k x_n) ^ (ε - ν) := by
      rw [← Real.rpow_add hlog_x_pos]; congr 1; ring
    have hsplit : decayBound ε k x_n =
        ((Real.iteratedLog k x_n) ^ (ε - ν))⁻¹ * decayBound ν k x_n := by
      rw [decayBound_def, decayBound_def, hpow]; simp only [mul_inv]; ring
    have hRx_exp : Real.iteratedExp k 0 < R + (n : ℝ) * driftLower β ε k R := by
      have hnn : 0 ≤ (n : ℝ) * driftLower β ε k R := mul_nonneg (Nat.cast_nonneg n) hdrift.le
      linarith only [hR_exp, hnn]
    have hRx_le : R + (n : ℝ) * driftLower β ε k R ≤ x_n := by
      have hmul := mul_le_mul_of_nonneg_left hρζ (Nat.cast_nonneg n)
      dsimp [x_n]; linarith only [hζR, hmul]
    calc ‖Δ n‖ ≤ decayBound ε k x_n := (norm_koenigsDiff_le hε hR_exp hdrift hstep hζ n).1
      _ = ((Real.iteratedLog k x_n) ^ (ε - ν))⁻¹ * decayBound ν k x_n := hsplit
      _ ≤ ((Real.iteratedLog k ζ.re) ^ (ε - ν))⁻¹ *
            decayBound ν k (R + (n : ℝ) * driftLower β ε k R) :=
          mul_le_mul hinv_le ((decayBound_strictAntiOn hν k).antitoneOn hRx_exp hx_exp hRx_le)
            (decayBound_pos ν hx_exp).le (inv_nonneg.mpr (Real.rpow_nonneg hlog_ζ_pos.le _))
  calc ‖koenigsLimit f β ζ - ζ‖
      = ‖∑' n : ℕ, Δ n‖ := by rw [koenigsLimit_def]; simp [Δ]
    _ ≤ ∑' n : ℕ, ‖Δ n‖ := norm_tsum_le_tsum_norm hsum_Δ
    _ ≤ ∑' n : ℕ, ((Real.iteratedLog k ζ.re) ^ (ε - ν))⁻¹ *
          decayBound ν k (R + (n : ℝ) * driftLower β ε k R) :=
        hsum_Δ.tsum_le_tsum hbound_n (hsum_ν.mul_left _)
    _ = C_ν * ((Real.iteratedLog k ζ.re) ^ (ε - ν))⁻¹ := by rw [tsum_mul_left, mul_comm]

/-- `koenigsLimit f β` is tangent to the identity uniformly on
`domainTail (maximalInvariantSub f D) R`. -/
theorem isTangentToIdOn_koenigsLimit {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R) (hdrift : 0 < driftLower β ε k R)
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ) :
    IsTangentToIdOn (koenigsLimit f β) (domainTail (maximalInvariantSub f D) R) := by
  rw [isTangentToIdOn_iff, Asymptotics.isLittleO_iff]
  intro c hc
  rw [eventually_domainFilter_iff]
  rcases norm_koenigsLimit_sub_le hε hR_exp hdrift hstep (half_pos hε) (half_lt_self hε) with
    ⟨C₀, hC₀, hbd⟩
  have hinv : Tendsto (fun x : ℝ ↦ C₀ * ((Real.iteratedLog k x) ^ (ε - ε / 2))⁻¹)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by linarith only [hε])).comp (Real.tendsto_iteratedLog_atTop k)))
  rcases (Metric.tendsto_atTop.mp hinv) c hc with ⟨R₁, hR₁⟩
  refine ⟨max R R₁, fun ζ hζ hζR ↦ ?_⟩
  have h2 := hR₁ ζ.re ((le_max_right R R₁).trans hζR)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₀.le (inv_nonneg.mpr
    (Real.rpow_nonneg (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl
      (hR_exp.trans_le (mem_domainTail_iff.mp hζ).2)).le _)))] at h2
  simpa using (hbd ζ hζ).trans h2.le

private lemma norm_complexLog_le_log_norm_add_pi {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖Complex.log w‖ ≤ Real.log ‖w‖ + Real.pi := by
  have hlog : Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := rfl
  rw [hlog]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (Real.log_nonneg hw), Real.norm_eq_abs]
  exact add_le_add le_rfl (Complex.abs_arg_le_pi w)

private lemma exists_norm_complexIteratedLog_le {t : ℝ} {hl hu : ℝ → ℝ}
    (hhl : (fun x ↦ |hl x|) =O[atTop] id) (hhu : (fun x ↦ |hu x|) =O[atTop] id) :
    ∀ m : ℕ, ∃ N : ℝ, 1 ≤ N ∧ ∃ R_m : ℝ, Real.iteratedExp m 1 ≤ R_m ∧
      ∀ ζ ∈ stripDomain t hl hu, R_m ≤ ζ.re →
        ‖complexIteratedLog m ζ‖ ≤ N * Real.iteratedLog m ζ.re := by
  rcases Asymptotics.isBigO_iff.mp hhl with ⟨c₁, hc₁⟩
  rcases Asymptotics.isBigO_iff.mp hhu with ⟨c₂, hc₂⟩
  rcases eventually_atTop.mp hc₁ with ⟨R₁, hR₁⟩
  rcases eventually_atTop.mp hc₂ with ⟨R₂, hR₂⟩
  let d : ℝ := max (max c₁ c₂) 0
  intro m
  induction m with
  | zero =>
    refine ⟨1 + d, by linarith only [le_max_right (max c₁ c₂) 0],
      max (max R₁ R₂) 1, by simp, fun ζ hζ hζR ↦ ?_⟩
    rcases mem_stripDomain_iff.mp hζ with ⟨hpos, _, hlow, hup⟩
    have hl_bd : |hl ζ.re| ≤ d * ζ.re := by
      have h1 := hR₁ ζ.re (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans hζR)
      simp only [Real.norm_eq_abs, abs_abs, id_eq, abs_of_pos hpos] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left c₁ c₂).trans (le_max_left _ _))
        hpos.le)
    have hu_bd : |hu ζ.re| ≤ d * ζ.re := by
      have h2 := hR₂ ζ.re (((le_max_right R₁ R₂).trans (le_max_left _ _)).trans hζR)
      simp only [Real.norm_eq_abs, abs_abs, id_eq, abs_of_pos hpos] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_right c₁ c₂).trans (le_max_left _ _))
        hpos.le)
    have him_bd : |ζ.im| ≤ d * ζ.re := abs_le.mpr
      ⟨by linarith only [neg_abs_le (hl ζ.re), hl_bd, hlow],
       by linarith only [le_abs_self (hu ζ.re), hu_bd, hup]⟩
    have hnorm := Complex.norm_le_abs_re_add_abs_im ζ
    rw [abs_of_pos hpos] at hnorm
    rw [complexIteratedLog_zero, Real.iteratedLog_zero]
    linarith only [hnorm, him_bd]
  | succ m ih =>
    rcases ih with ⟨N, hN1, R_m, _, hbd⟩
    refine ⟨1 + Real.log N + Real.pi,
      by have hln := Real.log_nonneg hN1; linarith only [hln, Real.pi_pos],
      max R_m (Real.iteratedExp (m + 1) 1), le_max_right _ _, fun ζ hζ hζR ↦ ?_⟩
    have hζexp1 := (le_max_right R_m (Real.iteratedExp (m + 1) 1)).trans hζR
    have hζexp0 : Real.iteratedExp m 0 < ζ.re :=
      ((Real.iteratedExp_le_of_le (Nat.le_succ m) 0).trans_lt
        (Real.iteratedExp_zero_lt_one (m + 1))).trans_le hζexp1
    have h1_m := Real.one_le_iteratedLog (Nat.le_succ m) hζexp1
    have h1_s := Real.one_le_iteratedLog le_rfl hζexp1
    have h1_w : 1 ≤ ‖complexIteratedLog m ζ‖ :=
      h1_m.trans (norm_complexIteratedLog_ge le_rfl hζexp0).1
    have hlog_w :
        Real.log ‖complexIteratedLog m ζ‖ ≤ Real.log N + Real.iteratedLog (m + 1) ζ.re := by
      calc Real.log ‖complexIteratedLog m ζ‖
          ≤ Real.log (N * Real.iteratedLog m ζ.re) :=
            Real.log_le_log (zero_lt_one.trans_le h1_w) (hbd ζ hζ ((le_max_left _ _).trans hζR))
        _ = Real.log N + Real.iteratedLog (m + 1) ζ.re := by
            rw [Real.log_mul (zero_lt_one.trans_le hN1).ne' (zero_lt_one.trans_le h1_m).ne']; rfl
    rw [complexIteratedLog_succ]
    have hpi : ‖Complex.log (complexIteratedLog m ζ)‖ ≤
        Real.iteratedLog (m + 1) ζ.re + (Real.log N + Real.pi) :=
      (norm_complexLog_le_log_norm_add_pi h1_w).trans (by linarith only [hlog_w])
    have hlin : Real.log N + Real.pi ≤ (Real.log N + Real.pi) * Real.iteratedLog (m + 1) ζ.re :=
      le_mul_of_one_le_right (by positivity [Real.log_nonneg hN1, Real.pi_pos]) h1_s
    linarith only [hpi, hlin]

/-- Refined `o(complexIteratedLog k ζ ^ (-(ν : ℂ)))` asymptotic estimate on any
`O(x)`-bounded `stripDomain` inside `domainTail (maximalInvariantSub f D) R`, valid for
both `k = 0` and `k ≥ 1`. -/
theorem koenigsLimit_sub_isLittleO_complexIteratedLog {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ}
    {R : ℝ} {f : ℂ → ℂ} (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R)
    (hdrift : 0 < driftLower β ε k R)
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ)
    {t : ℝ} {hl hu : ℝ → ℝ} (hsub : stripDomain t hl hu ⊆ domainTail (maximalInvariantSub f D) R)
    (hhl : (fun x ↦ |hl x|) =O[atTop] id) (hhu : (fun x ↦ |hu x|) =O[atTop] id)
    {ν : ℝ} (hν : 0 < ν) (hνε : ν < ε) :
    (fun ζ ↦ koenigsLimit f β ζ - ζ) =o[domainFilter (stripDomain t hl hu)]
      fun ζ ↦ (complexIteratedLog k ζ) ^ (-(ν : ℂ)) := by
  let μ : ℝ := (ε - ν) / 2
  rcases norm_koenigsLimit_sub_le hε hR_exp hdrift hstep (ν := μ)
    (by dsimp [μ]; linarith only [hνε]) (by dsimp [μ]; linarith only [hν, hνε]) with
    ⟨C_μ, hC_μ, hbd⟩
  rcases exists_norm_complexIteratedLog_le hhl hhu k with ⟨N, hN1, R_k, _, hlog_bd⟩
  have hN_pos : 0 < N := zero_lt_one.trans_le hN1
  have hpre : Tendsto (fun x : ℝ ↦ C_μ * N ^ ν * ((Real.iteratedLog k x) ^ ((ε - μ) - ν))⁻¹)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by dsimp [μ]; linarith only [hνε])).comp
        (Real.tendsto_iteratedLog_atTop k)))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [eventually_domainFilter_iff]
  rcases (Metric.tendsto_atTop.mp hpre) c hc with ⟨R₁, hR₁⟩
  refine ⟨max (max R R_k) R₁, fun ζ hζ hζR ↦ ?_⟩
  have hζ_exp : Real.iteratedExp k 0 < ζ.re :=
    hR_exp.trans_le ((le_max_left R R_k).trans ((le_max_left _ R₁).trans hζR))
  have hlog_pos := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hζ_exp
  have hnorm_ge : 0 < ‖complexIteratedLog k ζ‖ :=
    hlog_pos.trans_le (norm_complexIteratedLog_ge le_rfl hζ_exp).1
  have hrpow_cmp : (N * Real.iteratedLog k ζ.re) ^ (-ν) ≤ ‖complexIteratedLog k ζ‖ ^ (-ν) :=
    Real.rpow_le_rpow_of_nonpos hnorm_ge
      (hlog_bd ζ hζ ((le_max_right R R_k).trans ((le_max_left _ R₁).trans hζR)))
      (by linarith only [hν])
  have hcpow_norm :
      ‖(complexIteratedLog k ζ) ^ (-(ν : ℂ))‖ = ‖complexIteratedLog k ζ‖ ^ (-ν) := by
    rw [show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  have hreal_rpow : ((Real.iteratedLog k ζ.re) ^ ν)⁻¹ ≤
      N ^ ν * ‖(complexIteratedLog k ζ) ^ (-(ν : ℂ))‖ := by
    rw [hcpow_norm, ← Real.rpow_neg hlog_pos.le]
    calc (Real.iteratedLog k ζ.re) ^ (-ν)
        = N ^ ν * (N ^ (-ν) * (Real.iteratedLog k ζ.re) ^ (-ν)) := by
          rw [← mul_assoc, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = N ^ ν * (N * Real.iteratedLog k ζ.re) ^ (-ν) := by
          rw [Real.mul_rpow hN_pos.le hlog_pos.le]
      _ ≤ N ^ ν * ‖complexIteratedLog k ζ‖ ^ (-ν) :=
          mul_le_mul_of_nonneg_left hrpow_cmp (Real.rpow_nonneg hN_pos.le ν)
  have hpow : (Real.iteratedLog k ζ.re) ^ (ε - μ) =
      (Real.iteratedLog k ζ.re) ^ ((ε - μ) - ν) * (Real.iteratedLog k ζ.re) ^ ν := by
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have hsplit : ((Real.iteratedLog k ζ.re) ^ (ε - μ))⁻¹ =
      ((Real.iteratedLog k ζ.re) ^ ((ε - μ) - ν))⁻¹ * ((Real.iteratedLog k ζ.re) ^ ν)⁻¹ := by
    rw [hpow, mul_inv]
  have hpre_le : C_μ * N ^ ν * ((Real.iteratedLog k ζ.re) ^ ((ε - μ) - ν))⁻¹ ≤ c := by
    have hd := hR₁ ζ.re ((le_max_right _ R₁).trans hζR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hC_μ.le
      (Real.rpow_nonneg hN_pos.le ν)) (inv_nonneg.mpr (Real.rpow_nonneg hlog_pos.le _)))] at hd
    exact hd.le
  calc ‖koenigsLimit f β ζ - ζ‖
      ≤ C_μ * ((Real.iteratedLog k ζ.re) ^ (ε - μ))⁻¹ := hbd ζ (hsub hζ)
    _ = C_μ * ((Real.iteratedLog k ζ.re) ^ ((ε - μ) - ν))⁻¹ *
          ((Real.iteratedLog k ζ.re) ^ ν)⁻¹ := by rw [hsplit, mul_assoc]
    _ ≤ C_μ * ((Real.iteratedLog k ζ.re) ^ ((ε - μ) - ν))⁻¹ *
          (N ^ ν * ‖(complexIteratedLog k ζ) ^ (-(ν : ℂ))‖) :=
        mul_le_mul_of_nonneg_left hreal_rpow (mul_nonneg hC_μ.le
          (inv_nonneg.mpr (Real.rpow_nonneg hlog_pos.le _)))
    _ = (C_μ * N ^ ν * ((Real.iteratedLog k ζ.re) ^ ((ε - μ) - ν))⁻¹) *
          ‖(complexIteratedLog k ζ) ^ (-(ν : ℂ))‖ := by ring
    _ ≤ c * ‖(complexIteratedLog k ζ) ^ (-(ν : ℂ))‖ :=
        mul_le_mul_of_nonneg_right hpre_le (norm_nonneg _)

/-- **Theorem A (iii)** (asymptotics on `D_R^f` and `O(x)`-bounded strips, `k ≥ 0`). -/
theorem theorem_A_iii {β : ℂ} (hβ : 0 < β.re) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {D : Set ℂ} (_hD_sub : D ⊆ rightHalfPlane) (hD : IsAdmissibleDomain β ε k D)
    {C : ℝ} (hC : Real.iteratedExp k 0 < C) {f : ℂ → ℂ}
    (hf_ana : AnalyticOnNhd ℂ f (domainTail D C))
    (hf_asy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k) :
    ∃ R₀ > C, ∀ R ≥ R₀,
      IsTangentToIdOn (koenigsLimit f β) (domainTail (maximalInvariantSub f D) R) ∧
      ∀ (t : ℝ) (hl hu : ℝ → ℝ),
        stripDomain t hl hu ⊆ domainTail (maximalInvariantSub f D) R →
        (fun x ↦ |hl x|) =O[atTop] id → (fun x ↦ |hu x|) =O[atTop] id →
        ∀ {ν : ℝ}, 0 < ν → ν < ε →
        (fun ζ ↦ koenigsLimit f β ζ - ζ) =o[domainFilter (stripDomain t hl hu)]
          fun ζ ↦ (complexIteratedLog k ζ) ^ (-(ν : ℂ)) := by
  rcases exists_theorem_A_threshold hβ hε k hD hC hf_ana hf_asy with ⟨R₀, hR₀C, hth⟩
  refine ⟨R₀, hR₀C, fun R hR ↦ ?_⟩
  rcases hth R hR with ⟨hR_exp, hdrift, _, hbox⟩
  exact ⟨isTangentToIdOn_koenigsLimit hε hR_exp hdrift hbox,
    fun t hl hu hsub hhl hhu ν hν hνε ↦
      koenigsLimit_sub_isLittleO_complexIteratedLog hε hR_exp hdrift hbox hsub hhl hhu hν hνε⟩

/-! ### 4. Theorem A (iv): Uniqueness -/

/-- Uniqueness of tangent-to-identity linearizations on `(D₁)_R` at any admissible threshold `R`.
-/
theorem eqOn_koenigsLimit_of_isTangentToIdOn {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ}
    {f : ℂ → ℂ} (hε : 0 < ε) (hR_exp : Real.iteratedExp k 0 < R)
    (hdrift : 0 < driftLower β ε k R)
    (hstep : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ)
    {D₁ : Set ℂ} {ψ : ℂ → ℂ} (hD₁D : D₁ ⊆ D) (hD₁f : MapsTo f D₁ D₁)
    (hψ_tan : IsTangentToIdOn ψ D₁) (hψ_abel : ∀ ζ ∈ D₁, ψ (f ζ) = ψ ζ + β) :
    EqOn ψ (koenigsLimit f β) (domainTail D₁ R) := by
  have hD₁_sub : domainTail D₁ R ⊆ domainTail (maximalInvariantSub f D) R := fun w hw ↦
    mem_domainTail_iff.mpr ⟨subset_maximalInvariantSub hD₁D hD₁f (mem_domainTail_iff.mp hw).1,
      (mem_domainTail_iff.mp hw).2⟩
  have htan_phi := isTangentToIdOn_koenigsLimit hε hR_exp hdrift hstep
  rw [isTangentToIdOn_iff, Asymptotics.isLittleO_iff] at hψ_tan htan_phi
  intro ζ hζ
  have hζ_inv := hD₁_sub hζ
  let E : ℂ → ℂ := fun w ↦ ψ w - koenigsLimit f β w
  have hE_inv : ∀ n : ℕ, E (f^[n] ζ) = E ζ := fun n ↦ by
    induction n with
    | zero => simp [E]
    | succ n ih =>
      have hn_inv := (iterate_re_ge_add_mul hε hR_exp hdrift hstep hζ_inv n).1
      have hn_D₁ := hD₁f.iterate n (mem_domainTail_iff.mp hζ).1
      rw [Function.iterate_succ_apply']
      change ψ (f (f^[n] ζ)) - koenigsLimit f β (f (f^[n] ζ)) = E ζ
      rw [hψ_abel (f^[n] ζ) hn_D₁, koenigsLimit_abel hε hR_exp hdrift hstep hn_inv, ← ih]
      dsimp only [E]; ring
  have hE_tend : Tendsto (fun n : ℕ ↦ E (f^[n] ζ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hδ4 : 0 < δ / 4 := by positivity
    have h1 := hψ_tan hδ4
    have h2 := htan_phi hδ4
    rw [eventually_domainFilter_iff] at h1 h2
    rcases h1 with ⟨R₁, hR₁⟩
    rcases h2 with ⟨R₂, hR₂⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((max R₁ R₂ - R) / driftLower β ε k R)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hiter := iterate_re_ge_add_mul hε hR_exp hdrift hstep hζ_inv n
    have hN_mul : max R₁ R₂ - R < (N : ℝ) * driftLower β ε k R := (div_lt_iff₀ hdrift).mp hN
    have hre_ge : max R₁ R₂ ≤ (f^[n] ζ).re := by
      have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdrift.le
      linarith only [hiter.2.2, hN_mul, hmul]
    have hbd1 : ‖ψ (f^[n] ζ) - f^[n] ζ‖ ≤ δ / 4 := by
      simpa only [norm_one, mul_one] using
        hR₁ (f^[n] ζ) (hD₁f.iterate n (mem_domainTail_iff.mp hζ).1)
          ((le_max_left R₁ R₂).trans hre_ge)
    have hbd2 : ‖koenigsLimit f β (f^[n] ζ) - f^[n] ζ‖ ≤ δ / 4 := by
      simpa only [norm_one, mul_one] using
        hR₂ (f^[n] ζ) hiter.1 ((le_max_right R₁ R₂).trans hre_ge)
    rw [dist_zero_right]
    dsimp only [E]
    calc ‖ψ (f^[n] ζ) - koenigsLimit f β (f^[n] ζ)‖
        = ‖(ψ (f^[n] ζ) - f^[n] ζ) - (koenigsLimit f β (f^[n] ζ) - f^[n] ζ)‖ := by ring_nf
      _ ≤ ‖ψ (f^[n] ζ) - f^[n] ζ‖ + ‖koenigsLimit f β (f^[n] ζ) - f^[n] ζ‖ := norm_sub_le _ _
      _ ≤ δ / 4 + δ / 4 := add_le_add hbd1 hbd2
      _ < δ := by linarith only [hδ]
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (hE_tend.congr hE_inv))

/-- **Theorem A (iv)** (uniqueness on `(D₁)_R`). -/
theorem theorem_A_iv {β : ℂ} (hβ : 0 < β.re) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {D : Set ℂ} (_hD_sub : D ⊆ rightHalfPlane) (hD : IsAdmissibleDomain β ε k D)
    {C : ℝ} (hC : Real.iteratedExp k 0 < C) {f : ℂ → ℂ}
    (hf_ana : AnalyticOnNhd ℂ f (domainTail D C))
    (hf_asy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k) :
    ∃ R₀ > C, ∀ R ≥ R₀, ∀ {D₁ : Set ℂ} {ψ : ℂ → ℂ},
      D₁ ⊆ D → MapsTo f D₁ D₁ → IsTangentToIdOn ψ D₁ →
      (∀ ζ ∈ D₁, ψ (f ζ) = ψ ζ + β) → EqOn ψ (koenigsLimit f β) (domainTail D₁ R) := by
  rcases exists_theorem_A_threshold hβ hε k hD hC hf_ana hf_asy with ⟨R₀, hR₀C, hth⟩
  refine ⟨R₀, hR₀C, fun R hR D₁ ψ hD₁D hD₁f hψ_tan hψ_abel ↦ ?_⟩
  rcases hth R hR with ⟨hR_exp, hdrift, _, hbox⟩
  exact eqOn_koenigsLimit_of_isTangentToIdOn hε hR_exp hdrift hbox hD₁D hD₁f hψ_tan hψ_abel

/-! ### 5. Theorem A (ii): Counterexamples and Sharp Repair -/

private lemma koenigsLimit_re_le_of_step_le {f : ℂ → ℂ} {x R : ℝ}
    (hsum : Summable (fun n : ℕ ↦
      f^[n + 1] (x : ℂ) - ((n + 1 : ℕ) : ℂ) * 1 - (f^[n] (x : ℂ) - (n : ℕ) * 1)))
    (him : ∀ n : ℕ, (f^[n] (x : ℂ)).im = 0)
    (hstep : ∀ n : ℕ, (f^[n + 1] (x : ℂ)).re ≤ (f^[n] (x : ℂ)).re + 1)
    (h1 : (f (x : ℂ)).re - 1 < R) :
    (koenigsLimit f 1 (x : ℂ)).re < R ∧ (koenigsLimit f 1 (x : ℂ)).im = 0 := by
  have ht := tendsto_koenigsSeq_of_summable hsum
  have hre_t := (Complex.continuous_re.continuousAt.tendsto).comp ht
  have him_t := (Complex.continuous_im.continuousAt.tendsto).comp ht
  have hmono : ∀ n : ℕ, 1 ≤ n → (f^[n] (x : ℂ) - (n : ℂ) * 1).re ≤ (f (x : ℂ) - 1).re := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hn) with rfl | hm
      · simp
      · have hm1 : (f^[m + 1] (x : ℂ) - ((m + 1 : ℕ) : ℂ) * 1).re ≤
            (f^[m] (x : ℂ) - (m : ℂ) * 1).re := by
          simp only [mul_one, sub_re, Nat.cast_add, Nat.cast_one, add_re, natCast_re, one_re]
          linarith only [hstep m]
        exact hm1.trans (ih hm)
  have hle_1 := le_of_tendsto hre_t ((eventually_ge_atTop 1).mono hmono)
  have him0 : (fun n : ℕ ↦ (f^[n] (x : ℂ) - (n : ℂ) * 1).im) = fun _ ↦ 0 := by
    ext n; simp [him n]
  change Tendsto (fun n : ℕ ↦ (f^[n] (x : ℂ) - (n : ℂ) * 1).im) atTop
    (𝓝 (koenigsLimit f 1 (x : ℂ)).im) at him_t
  rw [him0] at him_t
  exact ⟨hle_1.trans_lt (by simpa using h1), tendsto_nhds_unique him_t tendsto_const_nhds⟩

private lemma exp_neg_isLittleO_sector {K C : ℝ} (hK : 0 ≤ K) :
    (fun ζ ↦ Complex.exp (-ζ)) =o[domainFilter (domainTail
      {ζ : ℂ | 0 < ζ.re ∧ |ζ.im| < K * ζ.re} C)] complexLogScale 1 0 := by
  let M : ℝ := (1 + K) ^ 2
  have htend : Tendsto (fun x : ℝ ↦ M * x ^ 2 * Real.exp (-x)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 one_pos).const_mul M
    rw [mul_zero] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun x _ ↦ ?_)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [eventually_domainFilter_iff]
  rcases (Metric.tendsto_atTop.mp htend) c hc with ⟨R₁, hR₁⟩
  refine ⟨max 1 R₁, fun ζ hζ hζR ↦ ?_⟩
  rcases mem_domainTail_iff.mp hζ with ⟨⟨hpos, him⟩, _⟩
  have hnorm_le : ‖ζ‖ ≤ (1 + K) * ζ.re := by
    calc ‖ζ‖ ≤ |ζ.re| + |ζ.im| := Complex.norm_le_abs_re_add_abs_im ζ
      _ ≤ ζ.re + K * ζ.re := add_le_add (le_of_eq (abs_of_pos hpos)) him.le
      _ = (1 + K) * ζ.re := by ring
  have hnorm_pos : 0 < ‖ζ‖ := hpos.trans_le (Complex.re_le_norm ζ)
  have hscale_lb : (M * ζ.re ^ 2)⁻¹ ≤ ‖complexLogScale 1 0 ζ‖ := by
    rw [complexLogScale_zero,
      show -((1 + (1 : ℝ) : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real, Real.rpow_neg hnorm_pos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hnorm_pos 2) (by
      calc ‖ζ‖ ^ 2 ≤ ((1 + K) * ζ.re) ^ 2 := pow_le_pow_left₀ hnorm_pos.le hnorm_le 2
        _ = M * ζ.re ^ 2 := by dsimp [M]; ring)
  have hpre : M * ζ.re ^ 2 * Real.exp (-ζ.re) ≤ c := by
    have hd := hR₁ ζ.re ((le_max_right 1 R₁).trans hζR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  rw [Complex.norm_exp, neg_re]
  calc Real.exp (-ζ.re)
      = (M * ζ.re ^ 2 * Real.exp (-ζ.re)) * (M * ζ.re ^ 2)⁻¹ := by
        have hM : 0 < M := by dsimp [M]; positivity
        rw [mul_right_comm, mul_inv_cancel₀ (mul_pos hM (pow_pos hpos 2)).ne', one_mul]
    _ ≤ c * ‖complexLogScale 1 0 ζ‖ :=
        mul_le_mul hpre hscale_lb (inv_nonneg.mpr (by positivity)) hc.le

private lemma isAdmissibleDomain_rightHalfPlane_one :
    IsAdmissibleDomain (1 : ℂ) 1 0 rightHalfPlane := by
  have hval : IsValidThreshold (1 : ℂ) 1 0 2 := by
    rw [isValidThreshold_iff]
    refine ⟨by norm_num, fun x hx ↦ ?_, fun him ↦ by simp at him, fun him ↦ by simp at him⟩
    rw [driftLower_def, decayBound_zero, one_re, Real.rpow_one]
    linarith only [inv_lt_one_of_one_lt₀ (by nlinarith only [hx] : 1 < x * x)]
  exact isAdmissibleDomain_iff.mpr ⟨domainTail rightHalfPlane 2,
    fun _ hζ ↦ (mem_domainTail_iff.mp hζ).1, isTypeDomain_rightHalfPlane_tail one_pos hval⟩

/-- Counterexample to the literal Theorem A (ii) on `D = rightHalfPlane`:
`β = 1`, `ε = 1`, `k = 0`, `C = 2`, `f ζ = ζ + 1 - (ζ ^ 3)⁻¹`. Every Theorem A hypothesis holds
and `domainTail (maximalInvariantSub f D) R = domainTail rightHalfPlane R` has `f`-invariant
real intersection for every `R ≥ 2`, yet `(koenigsLimit f 1 (x : ℂ)).re < R` on
`[R, R + min 1 ((R + 1) ^ 3)⁻¹)`, exiting at the left boundary. -/
theorem theorem_A_ii_counterexample_rightHalfPlane :
    let β : ℂ := 1
    let ε : ℝ := 1
    let k : ℕ := 0
    let C : ℝ := 2
    let D : Set ℂ := rightHalfPlane
    let f : ℂ → ℂ := fun ζ ↦ ζ + 1 - (ζ ^ 3)⁻¹
    0 < β.re ∧ 0 < ε ∧ D ⊆ rightHalfPlane ∧ IsAdmissibleDomain β ε k D ∧
      Real.iteratedExp k 0 < C ∧ AnalyticOnNhd ℂ f (domainTail D C) ∧
      (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k ∧
      ∀ R ≥ 2,
        domainTail (maximalInvariantSub f D) R = domainTail rightHalfPlane R ∧
        MapsTo f (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) ∧
        ((koenigsLimit f β (R : ℂ)).re < R ∧ (koenigsLimit f β (R : ℂ)).im = 0) ∧
        (∀ x : ℝ, R ≤ x → x < R + min 1 ((R + 1) ^ 3)⁻¹ →
          (x : ℂ) ∈ domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0} ∧
            (koenigsLimit f β (x : ℂ)).re < R) ∧
        ¬ MapsTo (koenigsLimit f β)
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) := by
  intro β ε k C D f
  have hana : AnalyticOnNhd ℂ f (domainTail D C) := fun ζ hζ ↦ by
    have hre2 : 2 ≤ ζ.re := (mem_domainTail_iff.mp hζ).2
    have hne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre2; linarith
    exact (analyticAt_id.add analyticAt_const).sub ((analyticAt_id.pow 3).inv (pow_ne_zero 3 hne))
  have hasy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [eventually_domainFilter_iff]
    refine ⟨max 2 c⁻¹, fun ζ _ hζR ↦ ?_⟩
    have hre_pos : 0 < ζ.re := lt_of_lt_of_le (by norm_num) ((le_max_left 2 c⁻¹).trans hζR)
    have hnorm_ge : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
    have hinv_le : ‖ζ‖⁻¹ ≤ c := (inv_le_comm₀ (hre_pos.trans_le hnorm_ge) hc).mpr
      (((le_max_right 2 c⁻¹).trans hζR).trans hnorm_ge)
    have hdiff : ‖f ζ - (ζ + β)‖ = ‖ζ‖⁻¹ * ‖ζ‖ ^ (-2 : ℝ) := by
      dsimp only [f, β]
      rw [show ζ + 1 - (ζ ^ 3)⁻¹ - (ζ + 1) = -(ζ ^ 3)⁻¹ by ring, norm_neg, norm_inv, norm_pow,
        Real.rpow_neg (norm_nonneg ζ), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    have hscale : ‖complexLogScale ε k ζ‖ = ‖ζ‖ ^ (-2 : ℝ) := by
      rw [complexLogScale_zero,
        show -((1 + ε : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) by dsimp [ε]; push_cast; ring,
        Complex.norm_cpow_real]
    rw [hdiff, hscale]
    exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg (norm_nonneg ζ) _)
  refine ⟨by norm_num, by norm_num, Subset.rfl, isAdmissibleDomain_rightHalfPlane_one,
    by norm_num, hana, hasy, fun R hR ↦ ?_⟩
  have hE_maps : MapsTo f (domainTail rightHalfPlane 2) (domainTail rightHalfPlane 2) :=
    fun ζ hζ ↦ by
      have hζ2 : 2 ≤ ζ.re := (mem_domainTail_iff.mp hζ).2
      have hnorm2 : 2 ≤ ‖ζ‖ := hζ2.trans (Complex.re_le_norm ζ)
      have hsq : (4 : ℝ) ≤ ‖ζ‖ ^ 2 := by nlinarith only [hnorm2]
      have hinv_bd : ‖(ζ ^ 3)⁻¹‖ ≤ (1 : ℝ) / 8 := by
        rw [norm_inv, norm_pow]
        have h8 : (8 : ℝ) ≤ ‖ζ‖ ^ 3 := by nlinarith only [hnorm2, hsq]
        linarith only [inv_anti₀ (by norm_num : (0 : ℝ) < 8) h8]
      have hre_sub : ((ζ ^ 3)⁻¹).re ≤ (1 : ℝ) / 8 :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hinv_bd)
      have hre_f : ζ.re + 7 / 8 ≤ (f ζ).re := by
        dsimp only [f]; simp only [sub_re, add_re, one_re]; linarith only [hre_sub]
      exact mem_domainTail_iff.mpr ⟨mem_rightHalfPlane_iff.mpr (by linarith only [hζ2, hre_f]),
        by linarith only [hζ2, hre_f]⟩
  have hmax_eq : domainTail (maximalInvariantSub f D) R = domainTail rightHalfPlane R :=
    Set.Subset.antisymm (fun ζ hζ ↦ mem_domainTail_iff.mpr ⟨maximalInvariantSub_subset f D
      (mem_domainTail_iff.mp hζ).1, (mem_domainTail_iff.mp hζ).2⟩)
      (fun ζ hζ ↦ mem_domainTail_iff.mpr ⟨subset_maximalInvariantSub
        (fun w hw ↦ (mem_domainTail_iff.mp hw).1) hE_maps (mem_domainTail_iff.mpr
          ⟨(mem_domainTail_iff.mp hζ).1, hR.trans (mem_domainTail_iff.mp hζ).2⟩),
        (mem_domainTail_iff.mp hζ).2⟩)
  have hmaps_real : MapsTo f (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
      (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) := by
    rw [hmax_eq]
    rintro ζ ⟨hζ, hζim⟩
    have hζR : R ≤ ζ.re := (mem_domainTail_iff.mp hζ).2
    have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl hζim
    have him_f : (f ζ).im = 0 := by
      rw [hζ_eq]; dsimp only [f]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv]
      simp only [sub_im, add_im, one_im, ofReal_im]; ring
    have hnorm2 : 2 ≤ ‖ζ‖ := (hR.trans hζR).trans (Complex.re_le_norm ζ)
    have hsq : (4 : ℝ) ≤ ‖ζ‖ ^ 2 := by nlinarith only [hnorm2]
    have hinv_bd : ‖(ζ ^ 3)⁻¹‖ ≤ 1 / 8 := by
      rw [norm_inv, norm_pow]
      have h8 : (8 : ℝ) ≤ ‖ζ‖ ^ 3 := by nlinarith only [hnorm2, hsq]
      linarith only [inv_anti₀ (by norm_num : (0 : ℝ) < 8) h8]
    have hre_sub : ((ζ ^ 3)⁻¹).re ≤ 1 / 8 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hinv_bd)
    have hre_f : ζ.re + 7 / 8 ≤ (f ζ).re := by
      dsimp only [f]; simp only [sub_re, add_re, one_re]; linarith only [hre_sub]
    exact ⟨mem_domainTail_iff.mpr ⟨mem_rightHalfPlane_iff.mpr (by linarith only [hR, hζR, hre_f]),
      by linarith only [hζR, hre_f]⟩, him_f⟩
  have hkoenigs_lt : ∀ x : ℝ, R ≤ x → x < R + min 1 ((R + 1) ^ 3)⁻¹ →
      (x : ℂ) ∈ domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0} ∧
        (koenigsLimit f β (x : ℂ)).re < R ∧ (koenigsLimit f β (x : ℂ)).im = 0 := by
    intro x hxR hx_top
    have hx_mem : (x : ℂ) ∈ domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0} := by
      rw [hmax_eq]
      exact ⟨mem_domainTail_iff.mpr ⟨mem_rightHalfPlane_iff.mpr
        (by simp only [ofReal_re]; linarith only [hR, hxR]), by simpa using hxR⟩,
        Complex.ofReal_im x⟩
    have hiter : ∀ n : ℕ,
        (f^[n] (x : ℂ)).im = 0 ∧ x + (n : ℝ) * (7 / 8) ≤ (f^[n] (x : ℂ)).re := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hn2 : 2 ≤ (f^[n] (x : ℂ)).re := by
          have hnn : 0 ≤ (n : ℝ) * (7 / 8) := mul_nonneg (Nat.cast_nonneg n) (by norm_num)
          linarith only [hR, hxR, ih.2, hnn]
        have hn_eq : f^[n] (x : ℂ) = ((f^[n] (x : ℂ)).re : ℂ) := Complex.ext rfl ih.1
        rw [Function.iterate_succ_apply', hn_eq]
        have him_s : (f ((f^[n] (x : ℂ)).re : ℂ)).im = 0 := by
          dsimp only [f]; rw [← Complex.ofReal_pow, ← Complex.ofReal_inv]
          simp only [sub_im, add_im, one_im, ofReal_im]; ring
        have hre_s : (f ((f^[n] (x : ℂ)).re : ℂ)).re =
            (f^[n] (x : ℂ)).re + 1 - ((f^[n] (x : ℂ)).re ^ 3)⁻¹ := by
          dsimp only [f]
          rw [sub_re, add_re, one_re, ofReal_re, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
            Complex.ofReal_re]
        have hsq : (4 : ℝ) ≤ (f^[n] (x : ℂ)).re ^ 2 := by nlinarith only [hn2]
        have hinv8 : ((f^[n] (x : ℂ)).re ^ 3)⁻¹ ≤ 1 / 8 := by
          linarith only [inv_anti₀ (by norm_num : (0 : ℝ) < 8)
            (by nlinarith only [hn2, hsq] : 8 ≤ (f^[n] (x : ℂ)).re ^ 3)]
        exact ⟨him_s, by push_cast; linarith only [ih.2, hre_s, hinv8]⟩
    have hsum_x : Summable (fun n : ℕ ↦
        f^[n + 1] (x : ℂ) - ((n + 1 : ℕ) : ℂ) * 1 - (f^[n] (x : ℂ) - (n : ℕ) * 1)) := by
      have hgeom : Summable (fun n : ℕ ↦ (x + (n : ℝ) * (7 / 8)) ^ (-3 : ℝ)) := by
        refine (summable_decayBound_add_mul (by norm_num : (0 : ℝ) < 2) 0
          (by linarith only [hR, hxR] : 0 < x) (by norm_num : (0 : ℝ) < 7 / 8)).congr (fun n ↦ ?_)
        have hpos : 0 < x + (n : ℝ) * (7 / 8) := by
          have hnn : 0 ≤ (n : ℝ) * (7 / 8) := mul_nonneg (Nat.cast_nonneg n) (by norm_num)
          linarith only [hR, hxR, hnn]
        rw [decayBound_zero, Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; ring
      refine Summable.of_norm_bounded hgeom (fun n ↦ ?_)
      rw [show f^[n + 1] (x : ℂ) - ((n + 1 : ℕ) : ℂ) * 1 - (f^[n] (x : ℂ) - (n : ℕ) * 1) =
          -((f^[n] (x : ℂ)) ^ 3)⁻¹ by
            rw [Function.iterate_succ_apply']; dsimp only [f]; push_cast; ring,
        norm_neg, norm_inv, norm_pow]
      have hpos : 0 < x + (n : ℝ) * (7 / 8) := by
        have hnn : 0 ≤ (n : ℝ) * (7 / 8) := mul_nonneg (Nat.cast_nonneg n) (by norm_num)
        linarith only [hR, hxR, hnn]
      rw [Real.rpow_neg hpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hpos 3)
        (pow_le_pow_left₀ hpos.le ((hiter n).2.trans (Complex.re_le_norm _)) 3)
    have hstep_le : ∀ n : ℕ, (f^[n + 1] (x : ℂ)).re ≤ (f^[n] (x : ℂ)).re + 1 := fun n ↦ by
      have hn_eq : f^[n] (x : ℂ) = ((f^[n] (x : ℂ)).re : ℂ) := Complex.ext rfl (hiter n).1
      rw [Function.iterate_succ_apply', hn_eq]
      dsimp only [f]
      rw [sub_re, add_re, one_re, ofReal_re, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
        Complex.ofReal_re]
      have hn_pos : 0 ≤ ((f^[n] (x : ℂ)).re ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg
        (by linarith only [hR, hxR, (hiter n).2, show 0 ≤ (n : ℝ) * (7 / 8) by positivity]) 3)
      linarith only [hn_pos]
    have h1 : (f (x : ℂ)).re - 1 < R := by
      have hx_R1 : x < R + 1 := by linarith only [hx_top, min_le_left (1 : ℝ) ((R + 1) ^ 3)⁻¹]
      have hx_inv : x < R + ((R + 1) ^ 3)⁻¹ := by
        linarith only [hx_top, min_le_right (1 : ℝ) ((R + 1) ^ 3)⁻¹]
      have hinv_lt := inv_strictAnti₀ (pow_pos (by linarith only [hR, hxR]) 3)
        (pow_lt_pow_left₀ hx_R1 (by linarith only [hR, hxR]) (by norm_num))
      dsimp only [f]
      rw [sub_re, add_re, one_re, ofReal_re, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
        Complex.ofReal_re]
      linarith only [hx_inv, hinv_lt]
    have hlim := koenigsLimit_re_le_of_step_le hsum_x (fun n ↦ (hiter n).1) hstep_le h1
    exact ⟨hx_mem, hlim.1, hlim.2⟩
  have hR_res := hkoenigs_lt R le_rfl (by
    have hpos_m : 0 < min 1 ((R + 1) ^ 3)⁻¹ :=
      lt_min one_pos (inv_pos.mpr (pow_pos (by linarith) 3))
    linarith only [hpos_m])
  refine ⟨hmax_eq, hmaps_real, ⟨hR_res.2.1, hR_res.2.2⟩,
    fun x hxR hx_top ↦ ⟨(hkoenigs_lt x hxR hx_top).1, (hkoenigs_lt x hxR hx_top).2.1⟩,
    fun hmap ↦ ?_⟩
  have hmem := hmap hR_res.1
  rw [hmax_eq] at hmem
  exact lt_irrefl R ((mem_domainTail_iff.mp hmem.1).2.trans_lt hR_res.2.1)

/-- Literal negation of Theorem A (ii): $f$-invariance of $D_R^f \cap \{\Im(\zeta) = 0\}$ does
not imply `koenigsLimit f β`-invariance of $D_R^f \cap \{\Im(\zeta) = 0\}$. -/
theorem not_theorem_A_ii_literal :
    ¬ (∀ (β : ℂ) (ε : ℝ) (k : ℕ) (D : Set ℂ) (C : ℝ) (f : ℂ → ℂ),
      0 < β.re → 0 < ε → D ⊆ rightHalfPlane → IsAdmissibleDomain β ε k D →
      Real.iteratedExp k 0 < C → AnalyticOnNhd ℂ f (domainTail D C) →
      (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k →
      ∃ R₀ > C, ∀ R ≥ R₀,
        MapsTo f (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) →
        MapsTo (koenigsLimit f β)
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})) := by
  intro h
  rcases theorem_A_ii_counterexample_rightHalfPlane with
    ⟨hβ, hε, hD_sub, hD, hC, hf_ana, hf_asy, hce⟩
  rcases h 1 1 0 rightHalfPlane 2 (fun ζ ↦ ζ + 1 - (ζ ^ 3)⁻¹)
    hβ hε hD_sub hD hC hf_ana hf_asy with ⟨R₀, _, hR⟩
  exact (hce (max R₀ 2) (le_max_right R₀ 2)).2.2.2.2
    (hR (max R₀ 2) (le_max_left R₀ 2) (hce (max R₀ 2) (le_max_right R₀ 2)).2.1)

private lemma isAdmissibleDomain_sector_one :
    IsAdmissibleDomain (1 : ℂ) 1 0 {ζ : ℂ | 0 < ζ.re ∧ |ζ.im| < ζ.re} := by
  have hval : IsValidThreshold (1 : ℂ) 1 0 4 := by
    rw [isValidThreshold_iff]
    refine ⟨by norm_num, fun x hx ↦ ?_, fun him ↦ by simp at him, fun him ↦ by simp at him⟩
    rw [driftLower_def, decayBound_zero, one_re, Real.rpow_one]
    linarith only [inv_lt_one_of_one_lt₀ (by nlinarith only [hx] : 1 < x * x)]
  let hl : ℝ → ℝ := fun x ↦ -(1 / 2) * x
  let hu : ℝ → ℝ := fun x ↦ (1 / 2) * x
  have hpair : IsLowerUpperPair (1 : ℂ) 1 0 4 hl hu := by
    rw [isLowerUpperPair_iff, isLowerMap_iff, isUpperMap_iff]
    have h3 : ∀ x ≥ (4 : ℝ), 3 * decayBound 1 0 x ≤ 1 := fun x hx ↦ by
      rw [decayBound_zero, Real.rpow_one]
      linarith only [inv_anti₀ (by norm_num : (0 : ℝ) < 3) (by nlinarith only [hx] : 3 ≤ x * x)]
    refine ⟨⟨hval, ?_⟩, ⟨hval, ?_⟩, fun x hx ↦ by dsimp [hl, hu]; linarith only [hx]⟩
    · simp only [one_im, lt_self_iff_false, ↓reduceIte]
      exact ⟨fun x _ y _ hxy ↦ by dsimp [hl]; linarith only [hxy], fun x hx ↦ by
        dsimp only [hl]; rw [driftLower_def, one_re]; linarith only [h3 x hx]⟩
    · simp only [one_im, lt_self_iff_false, ↓reduceIte]
      exact ⟨fun x _ y _ hxy ↦ by dsimp [hu]; linarith only [hxy], fun x hx ↦ by
        dsimp only [hu]; rw [driftLower_def, one_re]; linarith only [h3 x hx]⟩
  refine isAdmissibleDomain_iff.mpr ⟨stripDomain 4 hl hu, fun ζ hζ ↦ ?_, isTypeDomain_iff.mpr
    ⟨{stripDomain 4 hl hu}, ⟨stripDomain 4 hl hu, rfl⟩,
      fun S hS ↦ by rcases hS with rfl; exact ⟨4, hl, hu, hpair, rfl⟩,
      (Set.sUnion_singleton _).symm⟩⟩
  rcases mem_stripDomain_iff.mp hζ with ⟨hpos, _, hlow, hup⟩
  exact ⟨hpos, abs_lt.mpr ⟨by dsimp [hl] at hlow; linarith only [hpos, hlow],
    by dsimp [hu] at hup; linarith only [hpos, hup]⟩⟩

/-- Dulac-exponential counterexample to literal Theorem A (ii) on the open sector
`{ζ | 0 < ζ.re ∧ |ζ.im| < ζ.re}` with `f ζ = ζ + 1 - Complex.exp (-ζ)`. -/
theorem theorem_A_ii_counterexample_exp :
    let β : ℂ := 1
    let ε : ℝ := 1
    let k : ℕ := 0
    let C : ℝ := 2
    let D : Set ℂ := {ζ : ℂ | 0 < ζ.re ∧ |ζ.im| < ζ.re}
    let f : ℂ → ℂ := fun ζ ↦ ζ + 1 - Complex.exp (-ζ)
    0 < β.re ∧ 0 < ε ∧ D ⊆ rightHalfPlane ∧ IsAdmissibleDomain β ε k D ∧
      Real.iteratedExp k 0 < C ∧ AnalyticOnNhd ℂ f (domainTail D C) ∧
      (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k ∧
      ∀ R ≥ 2,
        domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0} =
          {ζ : ℂ | R ≤ ζ.re ∧ ζ.im = 0} ∧
        MapsTo f (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) ∧
        ((koenigsLimit f β (R : ℂ)).re < R ∧ (koenigsLimit f β (R : ℂ)).im = 0) ∧
        ¬ MapsTo (koenigsLimit f β)
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) := by
  intro β ε k C D f
  have hana : AnalyticOnNhd ℂ f (domainTail D C) := fun ζ _ ↦
    (analyticAt_id.add analyticAt_const).sub ((analyticAt_id.neg).cexp)
  have hasy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k := by
    have hD_eq : {ζ : ℂ | 0 < ζ.re ∧ |ζ.im| < 1 * ζ.re} = D := by simp [D]
    have h0 := (exp_neg_isLittleO_sector (K := 1) (C := 2) zero_le_one).neg_left
    rw [hD_eq] at h0
    exact h0.congr' (Filter.Eventually.of_forall fun ζ ↦ by dsimp only [f, β]; ring)
      EventuallyEq.rfl
  refine ⟨by norm_num, by norm_num, fun _ hζ ↦ mem_rightHalfPlane_iff.mpr hζ.1,
    isAdmissibleDomain_sector_one, by norm_num, hana, hasy, fun R hR ↦ ?_⟩
  let E : Set ℂ := {ζ : ℂ | 2 ≤ ζ.re ∧ ζ.im = 0}
  have hE_sub : E ⊆ D := fun w ⟨h2, hw⟩ ↦
    ⟨by linarith only [h2], by rw [hw, abs_zero]; linarith only [h2]⟩
  have hE_maps : MapsTo f E E := fun ζ ⟨h2, him⟩ ↦ by
    have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl him
    have hexp : Real.exp (-ζ.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [h2])
    rw [hζ_eq]
    refine ⟨?_, by simp only [f, add_im, sub_im, ofReal_im, one_im, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp]; ring⟩
    simp only [f, add_re, sub_re, ofReal_re, one_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    linarith only [h2, hexp]
  have hset_eq : domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0} =
      {ζ : ℂ | R ≤ ζ.re ∧ ζ.im = 0} :=
    Set.Subset.antisymm (fun ζ ⟨hζ, him⟩ ↦ ⟨(mem_domainTail_iff.mp hζ).2, him⟩)
      (fun ζ ⟨hζR, him⟩ ↦ ⟨mem_domainTail_iff.mpr
        ⟨subset_maximalInvariantSub hE_sub hE_maps ⟨hR.trans hζR, him⟩, hζR⟩, him⟩)
  have hmaps_real : MapsTo f (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
      (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) := by
    rw [hset_eq]
    rintro ζ ⟨hζR, him⟩
    have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl him
    have hexp : Real.exp (-ζ.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hR, hζR])
    rw [hζ_eq]
    refine ⟨?_, by simp only [f, add_im, sub_im, ofReal_im, one_im, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp]; ring⟩
    simp only [f, add_re, sub_re, ofReal_re, one_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    linarith only [hζR, hexp]
  have hiter : ∀ n : ℕ, (f^[n] (R : ℂ)).im = 0 ∧ R ≤ (f^[n] (R : ℂ)).re := fun n ↦ by
    have hmem := hmaps_real.iterate n (by rw [hset_eq]; exact ⟨le_rfl, Complex.ofReal_im R⟩)
    rw [hset_eq] at hmem; exact ⟨hmem.2, hmem.1⟩
  have hsum_R : Summable (fun n : ℕ ↦
      f^[n + 1] (R : ℂ) - ((n + 1 : ℕ) : ℂ) * 1 - (f^[n] (R : ℂ) - (n : ℕ) * 1)) := by
    let d : ℝ := 1 - Real.exp (-2)
    have hd_pos : 0 < d := by
      have h1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      dsimp [d]; linarith only [h1]
    have hiter_lb : ∀ n : ℕ, R + (n : ℝ) * d ≤ (f^[n] (R : ℂ)).re := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hn_eq : f^[n] (R : ℂ) = ((f^[n] (R : ℂ)).re : ℂ) := Complex.ext rfl (hiter n).1
        rw [Function.iterate_succ_apply', hn_eq]
        simp only [f, add_re, sub_re, ofReal_re, one_re, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp]
        have hexp : Real.exp (-(f^[n] (R : ℂ)).re) ≤ Real.exp (-2) :=
          Real.exp_le_exp.mpr (by linarith only [hR, (hiter n).2])
        push_cast; linarith only [ih, hexp, show d = 1 - Real.exp (-2) by rfl]
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith only [hd_pos] : -d < 0))).mul_left (Real.exp (-R)))
      (fun n ↦ ?_)
    rw [show f^[n + 1] (R : ℂ) - ((n + 1 : ℕ) : ℂ) * 1 - (f^[n] (R : ℂ) - (n : ℕ) * 1) =
        -Complex.exp (-(f^[n] (R : ℂ))) by
          rw [Function.iterate_succ_apply']; dsimp only [f]; push_cast; ring,
      norm_neg, Complex.norm_exp, neg_re]
    calc Real.exp (-(f^[n] (R : ℂ)).re) ≤ Real.exp (-(R + (n : ℝ) * d)) :=
          Real.exp_le_exp.mpr (by linarith only [hiter_lb n])
      _ = Real.exp (-R) * (Real.exp (-d)) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hstep_le : ∀ n : ℕ, (f^[n + 1] (R : ℂ)).re ≤ (f^[n] (R : ℂ)).re + 1 := fun n ↦ by
    have hn_eq : f^[n] (R : ℂ) = ((f^[n] (R : ℂ)).re : ℂ) := Complex.ext rfl (hiter n).1
    rw [Function.iterate_succ_apply', hn_eq]
    simp only [f, add_re, sub_re, ofReal_re, one_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    linarith only [Real.exp_pos (-(f^[n] (R : ℂ)).re)]
  have h1 : (f (R : ℂ)).re - 1 < R := by
    simp only [f, add_re, sub_re, ofReal_re, one_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    linarith only [Real.exp_pos (-R)]
  have hlim := koenigsLimit_re_le_of_step_le hsum_R (fun n ↦ (hiter n).1) hstep_le h1
  refine ⟨hset_eq, hmaps_real, hlim, fun hmap ↦ ?_⟩
  have hmem := hmap (by rw [hset_eq]; exact ⟨le_rfl, Complex.ofReal_im R⟩)
  rw [hset_eq] at hmem
  exact lt_irrefl R (hmem.1.trans_lt hlim.1)

/-- **Sharp repair for Theorem A (ii)**: if `domainTail (maximalInvariantSub f D) R ∩ {ζ |
ζ.im = 0}` is nonempty and $f$-invariant, then $\Im(\beta) = 0$, `koenigsLimit f β` maps that
intersection into $\{\Im(\zeta) = 0\}$ and into $\mathbb{C}^+ \cap \{\Im(\zeta) = 0\}$, and for
every $R'$ with $R' + 1 \le R$ such that $D$ contains
`{ζ : ℂ | R' ≤ ζ.re ∧ ζ.im = 0}`, `koenigsLimit f β` maps that intersection into
`D ∩ {ζ : ℂ | ζ.im = 0}`. -/
theorem theorem_A_real_invariance_repair {β : ℂ} (hβ : 0 < β.re) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {D : Set ℂ} (_hD_sub : D ⊆ rightHalfPlane) (hD : IsAdmissibleDomain β ε k D)
    {C : ℝ} (hC : Real.iteratedExp k 0 < C) {f : ℂ → ℂ}
    (hf_ana : AnalyticOnNhd ℂ f (domainTail D C))
    (hf_asy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k) :
    ∃ R₀ > C, ∀ R ≥ R₀,
      (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}).Nonempty →
      MapsTo f (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
        (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) →
      β.im = 0 ∧
      MapsTo (koenigsLimit f β)
        (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) {ζ : ℂ | ζ.im = 0} ∧
      MapsTo (koenigsLimit f β)
        (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
        {ζ : ℂ | 0 < ζ.re ∧ ζ.im = 0} ∧
      (∀ R' : ℝ, R' + 1 ≤ R → {ζ : ℂ | R' ≤ ζ.re ∧ ζ.im = 0} ⊆ D →
        MapsTo (koenigsLimit f β)
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
          (D ∩ {ζ : ℂ | ζ.im = 0})) := by
  rcases exists_theorem_A_threshold hβ hε k hD hC hf_ana hf_asy with ⟨R₀, hR₀C, hth⟩
  rcases hth R₀ le_rfl with ⟨hR₀_exp, hdrift₀, _, hbox₀⟩
  have htan₀ := isTangentToIdOn_koenigsLimit hε hR₀_exp hdrift₀ hbox₀
  rw [isTangentToIdOn_iff, Asymptotics.isLittleO_iff] at htan₀
  have hhalf := htan₀ (by norm_num : (0 : ℝ) < 1 / 2)
  rw [eventually_domainFilter_iff] at hhalf
  rcases hhalf with ⟨R₁, hR₁⟩
  let R_star : ℝ := max (max R₀ R₁) 1
  refine ⟨R_star, hR₀C.trans_le ((le_max_left R₀ R₁).trans (le_max_left _ 1)),
    fun R hR ⟨ζ₀, hζ₀⟩ hmaps_real ↦ ?_⟩
  have hRR₀ : R₀ ≤ R := ((le_max_left R₀ R₁).trans (le_max_left _ 1)).trans hR
  have hRR₁ : R₁ ≤ R := ((le_max_right R₀ R₁).trans (le_max_left _ 1)).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ 1).trans hR
  rcases hth R hRR₀ with ⟨hR_exp, hdrift, _, hbox⟩
  have him_beta : β.im = 0 := by
    have hbd : ∀ n : ℕ, |β.im| ≤ decayBound ε k (R + (n : ℝ) * driftLower β ε k R) := fun n ↦ by
      have hn_mem := hmaps_real.iterate n hζ₀
      have hn1_mem := hmaps_real hn_mem
      rw [← Function.iterate_succ_apply' f n ζ₀] at hn1_mem
      have hn_im : (f^[n] ζ₀).im = 0 := hn_mem.2
      have hn1_im : (f^[n + 1] ζ₀).im = 0 := hn1_mem.2
      have him_eq : (f^[n + 1] ζ₀ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ₀ - (n : ℕ) * β)).im =
          -β.im := by
        simp only [sub_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero, hn_im, hn1_im]
        push_cast; ring
      calc |β.im| = |-β.im| := (abs_neg β.im).symm
        _ ≤ ‖f^[n + 1] ζ₀ - ((n + 1 : ℕ) : ℂ) * β - (f^[n] ζ₀ - (n : ℕ) * β)‖ :=
            him_eq ▸ Complex.abs_im_le_norm _
        _ ≤ decayBound ε k (R + (n : ℝ) * driftLower β ε k R) :=
            (norm_koenigsDiff_le hε hR_exp hdrift hbox hζ₀.1 n).2
    have htend_rhs := (tendsto_decayBound_atTop hε k).comp (tendsto_atTop_add_const_left _ R
      (tendsto_natCast_atTop_atTop.atTop_mul_const hdrift))
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hbd))
      (abs_nonneg _))
  have hmaps_im : MapsTo (koenigsLimit f β)
      (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) {ζ : ℂ | ζ.im = 0} := by
    intro ζ hζ
    have hsum_u := summable_decayBound_add_mul hε k
      ((iteratedExp_zero_nonneg k).trans_lt hR_exp) hdrift
    have ht := (Complex.continuous_im.continuousAt.tendsto).comp
      (tendsto_koenigsSeq_of_summable (hsum_u.of_norm_bounded
        (fun n ↦ (norm_koenigsDiff_le hε hR_exp hdrift hbox hζ.1 n).2)))
    have him0 : (fun n : ℕ ↦ (f^[n] ζ - (n : ℂ) * β).im) = fun _ ↦ 0 := by
      ext n
      have hn_im : (f^[n] ζ).im = 0 := (hmaps_real.iterate n hζ).2
      simp only [sub_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero, hn_im, him_beta,
        mul_zero, sub_self]
    change Tendsto (fun n : ℕ ↦ (f^[n] ζ - (n : ℂ) * β).im) atTop
      (𝓝 (koenigsLimit f β ζ).im) at ht
    rw [him0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hclose : ∀ ζ ∈ domainTail (maximalInvariantSub f D) R,
      ‖koenigsLimit f β ζ - ζ‖ ≤ 1 / 2 := fun ζ hζ ↦ by
    have hζ₀_tail : ζ ∈ domainTail (maximalInvariantSub f D) R₀ := mem_domainTail_iff.mpr
      ⟨(mem_domainTail_iff.mp hζ).1, hRR₀.trans (mem_domainTail_iff.mp hζ).2⟩
    simpa using hR₁ ζ hζ₀_tail (hRR₁.trans (mem_domainTail_iff.mp hζ).2)
  have hmaps_pos : MapsTo (koenigsLimit f β)
      (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
      {ζ : ℂ | 0 < ζ.re ∧ ζ.im = 0} := fun ζ hζ ↦ by
    have hre_bd := (Complex.abs_re_le_norm _).trans (hclose ζ hζ.1)
    rw [sub_re] at hre_bd
    exact ⟨by linarith only [(abs_le.mp hre_bd).1, (mem_domainTail_iff.mp hζ.1).2, hR1],
      hmaps_im hζ⟩
  refine ⟨him_beta, hmaps_im, hmaps_pos, fun R' hR' hray ζ hζ ↦ ?_⟩
  have hre_bd := (Complex.abs_re_le_norm _).trans (hclose ζ hζ.1)
  rw [sub_re] at hre_bd
  have hre_ge : R' ≤ (koenigsLimit f β ζ).re := by
    linarith only [(abs_le.mp hre_bd).1, (mem_domainTail_iff.mp hζ.1).2, hR']
  exact ⟨hray ⟨hre_ge, hmaps_im hζ⟩, hmaps_im hζ⟩

/-! ### 6. Combined Theorem A and Non-Vacuity Witness -/

/-- Combined **Theorem A (i)–(iv)** at a single threshold `R₀ > C`. -/
theorem theorem_A {β : ℂ} (hβ : 0 < β.re) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {D : Set ℂ} (hD_sub : D ⊆ rightHalfPlane) (hD : IsAdmissibleDomain β ε k D)
    {C : ℝ} (hC : Real.iteratedExp k 0 < C) {f : ℂ → ℂ}
    (hf_ana : AnalyticOnNhd ℂ f (domainTail D C))
    (hf_asy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k) :
    ∃ R₀ > C, ∀ R ≥ R₀,
      (domainTail (maximalInvariantSub f D) R).Nonempty ∧
      MapsTo f (domainTail (maximalInvariantSub f D) R)
        (domainTail (maximalInvariantSub f D) R) ∧
      TendstoUniformlyOn (fun n : ℕ ↦ fun ζ ↦ f^[n] ζ - (n : ℂ) * β) (koenigsLimit f β)
        atTop (domainTail (maximalInvariantSub f D) R) ∧
      AnalyticOnNhd ℂ (koenigsLimit f β) (interior (domainTail (maximalInvariantSub f D) R)) ∧
      (∀ ζ ∈ domainTail (maximalInvariantSub f D) R,
        koenigsLimit f β (f ζ) = koenigsLimit f β ζ + β) ∧
      ((domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}).Nonempty →
        MapsTo f (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0}) →
        β.im = 0 ∧ MapsTo (koenigsLimit f β)
          (domainTail (maximalInvariantSub f D) R ∩ {ζ : ℂ | ζ.im = 0})
          {ζ : ℂ | 0 < ζ.re ∧ ζ.im = 0}) ∧
      IsTangentToIdOn (koenigsLimit f β) (domainTail (maximalInvariantSub f D) R) ∧
      (∀ (t : ℝ) (hl hu : ℝ → ℝ),
        stripDomain t hl hu ⊆ domainTail (maximalInvariantSub f D) R →
        (fun x ↦ |hl x|) =O[atTop] id → (fun x ↦ |hu x|) =O[atTop] id →
        ∀ {ν : ℝ}, 0 < ν → ν < ε →
        (fun ζ ↦ koenigsLimit f β ζ - ζ) =o[domainFilter (stripDomain t hl hu)]
          fun ζ ↦ (complexIteratedLog k ζ) ^ (-(ν : ℂ))) ∧
      (∀ {D₁ : Set ℂ} {ψ : ℂ → ℂ}, D₁ ⊆ D → MapsTo f D₁ D₁ → IsTangentToIdOn ψ D₁ →
        (∀ ζ ∈ D₁, ψ (f ζ) = ψ ζ + β) → EqOn ψ (koenigsLimit f β) (domainTail D₁ R)) := by
  rcases theorem_A_i hβ hε k hD_sub hD hC hf_ana hf_asy with ⟨R₁, hR₁C, h1⟩
  rcases theorem_A_real_invariance_repair hβ hε k hD_sub hD hC hf_ana hf_asy with
    ⟨R₂, _, h2⟩
  rcases theorem_A_iii hβ hε k hD_sub hD hC hf_ana hf_asy with ⟨R₃, _, h3⟩
  rcases theorem_A_iv hβ hε k hD_sub hD hC hf_ana hf_asy with ⟨R₄, _, h4⟩
  refine ⟨max (max R₁ R₂) (max R₃ R₄),
    hR₁C.trans_le ((le_max_left R₁ R₂).trans (le_max_left _ _)), fun R hR ↦ ?_⟩
  rcases h1 R (((le_max_left R₁ R₂).trans (le_max_left _ _)).trans hR) with
    ⟨_, _, hne, hmaps, _, hunif, hana, _, habel⟩
  have h2R := h2 R (((le_max_right R₁ R₂).trans (le_max_left _ _)).trans hR)
  rcases h3 R (((le_max_left R₃ R₄).trans (le_max_right _ _)).trans hR) with ⟨htan, href⟩
  exact ⟨hne, hmaps, hunif, hana, habel,
    fun hne_r hmaps_r ↦ ⟨(h2R hne_r hmaps_r).1, (h2R hne_r hmaps_r).2.2.1⟩,
    htan, href, fun {D₁ ψ} hD₁D hD₁f hψ_tan hψ_abel ↦
      h4 R (((le_max_right R₃ R₄).trans (le_max_right _ _)).trans hR) hD₁D hD₁f hψ_tan hψ_abel⟩

/-- Joint non-vacuity witness inhabiting all standing hypotheses of Theorem A on a nontrivial
complex map (`β = 2 + 3 * I`, `ε = 1`, `k = 0`, `C = 2`, open sector
`{ζ | 0 < ζ.re ∧ |ζ.im| < 4 * ζ.re}`, `f ζ = ζ + β + Complex.exp (-ζ)`). -/
theorem theorem_A_nonvacuity_witness :
    let β : ℂ := 2 + 3 * Complex.I
    let ε : ℝ := 1
    let k : ℕ := 0
    let C : ℝ := 2
    let D : Set ℂ := {ζ : ℂ | 0 < ζ.re ∧ |ζ.im| < 4 * ζ.re}
    let f : ℂ → ℂ := fun ζ ↦ ζ + β + Complex.exp (-ζ)
    0 < β.re ∧ β.im ≠ 0 ∧ 0 < ε ∧ D ⊆ rightHalfPlane ∧ IsAdmissibleDomain β ε k D ∧
      Real.iteratedExp k 0 < C ∧ AnalyticOnNhd ℂ f (domainTail D C) ∧
      (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k := by
  intro β ε k C D f
  have hβ_re : β.re = 2 := by simp [β]
  have hβ_im : β.im = 3 := by simp [β]
  have hval : IsValidThreshold β ε k 4 := by
    rw [isValidThreshold_iff]
    refine ⟨by norm_num, fun x hx ↦ ?_, fun _ x hx ↦ ?_, fun him ↦ by linarith only [him, hβ_im]⟩
    · rw [driftLower_def, decayBound_zero, hβ_re, Real.rpow_one]
      linarith only [inv_lt_one_of_one_lt₀ (by nlinarith only [hx] : 1 < x * x)]
    · rw [decayBound_zero, hβ_im, Real.rpow_one]
      linarith only [inv_lt_one_of_one_lt₀ (by nlinarith only [hx] : 1 < x * x)]
  let hl : ℝ → ℝ := fun x ↦ -x
  let hu : ℝ → ℝ := fun x ↦ 3 * x
  have hpair : IsLowerUpperPair β ε k 4 hl hu := by
    rw [isLowerUpperPair_iff, isLowerMap_iff, isUpperMap_iff]
    refine ⟨⟨hval, ?_⟩, ⟨hval, ?_⟩, fun x hx ↦ by dsimp [hl, hu]; linarith only [hx]⟩
    · simp only [show 0 < β.im by linarith only [hβ_im], ↓reduceIte]
      exact .inl fun x _ y _ hxy ↦ by dsimp [hl]; linarith only [hxy]
    · simp only [show ¬ β.im < 0 by linarith only [hβ_im], ↓reduceIte]
      refine ⟨fun x _ y _ hxy ↦ by dsimp [hu]; linarith only [hxy], fun x hx ↦ ?_⟩
      dsimp only [hu]
      rw [driftLower_def, decayBound_zero, hβ_re, hβ_im, Real.rpow_one]
      linarith only [inv_anti₀ (by norm_num : (0 : ℝ) < 16) (by nlinarith only [hx] : 16 ≤ x * x)]
  have hD_adm : IsAdmissibleDomain β ε k D := by
    refine isAdmissibleDomain_iff.mpr ⟨stripDomain 4 hl hu, fun ζ hζ ↦ ?_, isTypeDomain_iff.mpr
      ⟨{stripDomain 4 hl hu}, ⟨stripDomain 4 hl hu, rfl⟩,
        fun S hS ↦ by rcases hS with rfl; exact ⟨4, hl, hu, hpair, rfl⟩,
        (Set.sUnion_singleton _).symm⟩⟩
    rcases mem_stripDomain_iff.mp hζ with ⟨hpos, _, hlow, hup⟩
    exact ⟨hpos, abs_lt.mpr ⟨by dsimp [hl] at hlow; linarith only [hpos, hlow],
      by dsimp [hu] at hup; linarith only [hpos, hup]⟩⟩
  have hana : AnalyticOnNhd ℂ f (domainTail D C) := fun ζ _ ↦
    (analyticAt_id.add analyticAt_const).add ((analyticAt_id.neg).cexp)
  have hasy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k := by
    refine (exp_neg_isLittleO_sector (K := 4) (C := 2) (by norm_num)).congr'
      (Filter.Eventually.of_forall fun ζ ↦ by dsimp only [f]; ring) ?_
    simp [k, ε]
  exact ⟨by norm_num [hβ_re], by norm_num [hβ_im], by norm_num [ε],
    fun _ hζ ↦ mem_rightHalfPlane_iff.mpr hζ.1, hD_adm, by norm_num [k, C], hana, hasy⟩

end Papers.arxiv_2109_00284
