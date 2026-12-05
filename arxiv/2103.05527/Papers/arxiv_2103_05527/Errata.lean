module

/- Source paper attribution (adapted work):
   Adapted from: Rasoul Abazari, "Statistical convergence in g-metric spaces",
   arXiv:2103.05527 (2021-02-26), https://arxiv.org/abs/2103.05527.
   Copyright (c) 2021 Rasoul Abazari, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Completeness
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.ModulusDensity
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Pushforward
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.TupleDensity
public import PaperLib.Topology.MetricSpace.GMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.GMetricSpace.Convergence
public import PaperLib.Topology.MetricSpace.GMetricSpace.SymmetricGMetric

import Mathlib.Tactic

/-!
# Source Discrepancy Witnesses

Formal counterexamples and witnesses on genuine order-$l$ $g$-metric spaces `(ℝ, GMetric.supDist l)`
documenting literal statement discrepancies in Rasoul Abazari, *"Statistical convergence in
$g$-metric spaces"* (`main.tex`, `arXiv:2103.05527v1`, 2021-02-26).

## Main declarations

* `Papers.arxiv_2103_05527.HasRawDensity`: local abbreviation for
  `ProbabilityTheory.HasRawDensity`.
* `Papers.arxiv_2103_05527.IsRawStatisticallyConvergentTo`: the literal factorial-normalized
  full-box convergence predicate using `ProbabilityTheory.HasRawDensity l ... 1` over
  $\{1, \dots, n\}^l$.
* `Papers.arxiv_2103_05527.raw_statisticallyConvergentTo_one_const`: at order $l = 1$, every
  constant sequence on `(ℝ, supDist 1)` satisfies `IsRawStatisticallyConvergentTo`.
* `Papers.arxiv_2103_05527.raw_delta_univ_ne_one`: for $l \ge 2$, `Set.univ` has raw density
  $l! \ne 1$.
* `Papers.arxiv_2103_05527.raw_thm2_1_counterexample`: for $l \ge 2$, the constant sequence $0$
  on `(ℝ, supDist l)` converges ordinarily yet fails `IsRawStatisticallyConvergentTo`.
* `Papers.arxiv_2103_05527.raw_ex2_1_counterexample`: on `(ℝ, supDist 2)`,
  `Filter.squareIndicatorSeq` is statistically convergent to $0$ yet fails
  `IsRawStatisticallyConvergentTo`.
* `Papers.arxiv_2103_05527.raw_fixed_eps_nonunique`: on `(ℝ, supDist 4)`, a Beatty-partitioned
  sequence attains raw density $1$ simultaneously around $0$ and $1$ at $\varepsilon = 1 / 2$.
* `Papers.arxiv_2103_05527.raw_thm1_1_part4_counterexample`: counterexample on `(ℝ, supDist 2)`
  to the literal summation upper index $n$ at $n = 1 < l = 2$.
* `Papers.arxiv_2103_05527.raw_thm1_1_part7_counterexample`: counterexample on `(ℝ, supDist 2)`
  to the reverse two-value comparison at $s = 3 = l + 1$.
* `Papers.arxiv_2103_05527.raw_thm1_1_part7_zero_counterexample`: counterexample on
  `(ℝ, supDist 2)` to the reverse two-value comparison at $s = 0$.
* `Papers.arxiv_2103_05527.mustafaSims_asymmetric_counterexample`: finite asymmetric Mustafa–Sims
  $G$-metric on `Bool` failing the order-$2$ $g$-metric axiom `(g3)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.05527v1`, strictly before
`\end{document}`):

* Lines 93 and 383–384 ($l = 2$ equivalence and specialization to Mustafa–Sims $G$-metrics):
  `Papers.arxiv_2103_05527.mustafaSims_asymmetric_counterexample`.
* Lines 156–182 (`\delta_l` and `gs-\lim` definitions):
  `Papers.arxiv_2103_05527.HasRawDensity`,
  `Papers.arxiv_2103_05527.IsRawStatisticallyConvergentTo`, and
  `Papers.arxiv_2103_05527.raw_statisticallyConvergentTo_one_const`.
* Line 230 (complement density step in Section 2):
  `Papers.arxiv_2103_05527.raw_delta_univ_ne_one` and
  `Papers.arxiv_2103_05527.raw_fixed_eps_nonunique`.
* Lines 184–202 and lines 261–330 (convergent sequences and equivalent characterizations):
  `Papers.arxiv_2103_05527.raw_thm2_1_counterexample`.
* Lines 204–220 (square-spike example on `(ℝ, max_{i,j} |x_i - x_j|)`):
  `Papers.arxiv_2103_05527.raw_ex2_1_counterexample`.
* Line 107 (sum-of-pairs inequality with upper index `n`):
  `Papers.arxiv_2103_05527.raw_thm1_1_part4_counterexample`.
* Line 114 (reverse two-value comparison without `1 \le s \le l`):
  `Papers.arxiv_2103_05527.raw_thm1_1_part7_counterexample` and
  `Papers.arxiv_2103_05527.raw_thm1_1_part7_zero_counterexample`.

## Formalization Notes

Each witness below records a statement discrepancy under the paper's literal definitions:

1. **Full-box vs. increasing-tuple normalization (lines 156–230, 261–330)**: summing over all
   $l$-tuples in $\{1, \dots, n\}^l$ while normalizing by $l! / n^l$ gives raw density $l! \ne 1$
   on `Set.univ` for $l \ge 2$ (`Papers.arxiv_2103_05527.raw_delta_univ_ne_one`), breaking
   complement density `1 - 0 = 1` (line 230), constant/convergent sequences
   (`Papers.arxiv_2103_05527.raw_thm2_1_counterexample`), the square-spike example
   (`Papers.arxiv_2103_05527.raw_ex2_1_counterexample`), and fixed-$\varepsilon$ uniqueness
   (`Papers.arxiv_2103_05527.raw_fixed_eps_nonunique`).
2. **Order-$2$ $g$-metric vs. asymmetric Mustafa–Sims $G$-metric (lines 93, 383–384)**:
   Definition 1.2 (line 93) and Section 3 (lines 383–384) describe $G$-metric spaces as equivalent
   to order-$2$ $g$-metrics; however, `GMetric.asymMustafaSims` on `Bool` satisfies
   `IsMustafaSimsGMetric` while failing `IsGMetric 2`
   (`Papers.arxiv_2103_05527.mustafaSims_asymmetric_counterexample`).
3. **Sum upper index typo (line 107)**: the sum-of-pairs upper bound uses $\sum_{i=0}^n$ instead
   of $\sum_{i=0}^l$, which fails at $n = 1 < l = 2$
   (`Papers.arxiv_2103_05527.raw_thm1_1_part4_counterexample`).
4. **Unbounded cut parameter (line 114)**: the reverse two-value comparison omits the hypothesis
   $1 \le s \le l$, failing at $s = 3 = l + 1$
   (`Papers.arxiv_2103_05527.raw_thm1_1_part7_counterexample`) and at $s = 0$
   (`Papers.arxiv_2103_05527.raw_thm1_1_part7_zero_counterexample`).
-/

public section

namespace Papers.arxiv_2103_05527

open PaperLib
open Filter Set GMetric ProbabilityTheory

/-- Local abbreviation for `ProbabilityTheory.HasRawDensity`. -/
public abbrev HasRawDensity := ProbabilityTheory.HasRawDensity

/-- Literal factorial-normalized full-box statistical convergence predicate in `(X, g)`:
for every `ε > 0`, `{v : Fin l → ℕ | g (consVec x (xseq ∘ v)) < ε}` has raw $l$-dimensional
density `1` (normalized by $l! / n^l$ over all $l$-tuples in $\{1, \dots, n\}^l$). -/
@[expose] def IsRawStatisticallyConvergentTo {X : Type*} {l : ℕ} (g : (Fin (l + 1) → X) → ℝ)
    (xseq : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ProbabilityTheory.HasRawDensity l {v : Fin l → ℕ | g (consVec x (xseq ∘ v)) < ε} 1

/-- Definitional unfolding of `Papers.arxiv_2103_05527.IsRawStatisticallyConvergentTo`. -/
lemma isRawStatisticallyConvergentTo_def {X : Type*} {l : ℕ} (g : (Fin (l + 1) → X) → ℝ)
    (xseq : ℕ → X) (x : X) :
    IsRawStatisticallyConvergentTo g xseq x =
      (∀ ε > 0,
        ProbabilityTheory.HasRawDensity l {v : Fin l → ℕ | g (consVec x (xseq ∘ v)) < ε} 1) :=
  rfl

/-- Unfolding characterization of `Papers.arxiv_2103_05527.IsRawStatisticallyConvergentTo`. -/
lemma isRawStatisticallyConvergentTo_iff {X : Type*} {l : ℕ} {g : (Fin (l + 1) → X) → ℝ}
    {xseq : ℕ → X} {x : X} :
    IsRawStatisticallyConvergentTo g xseq x ↔
      ∀ ε > 0,
        ProbabilityTheory.HasRawDensity l {v : Fin l → ℕ | g (consVec x (xseq ∘ v)) < ε} 1 :=
  Iff.rfl

/-- At order `1`, `IsRawStatisticallyConvergentTo` coincides with `IsStatisticallyConvergentTo`
and holds for every constant sequence on `(ℝ, supDist 1)`. -/
theorem raw_statisticallyConvergentTo_one_const (x : ℝ) :
    IsRawStatisticallyConvergentTo (supDist (X := ℝ) 1) (fun _ : ℕ ↦ x) x := by
  intro ε hε
  have h1 : ProbabilityTheory.HasTupleDensity 1
      {v : Fin 1 → ℕ | supDist (X := ℝ) 1 (consVec x ((fun _ : ℕ ↦ x) ∘ v)) < ε} 1 := by
    have huniv :
        {v : Fin 1 → ℕ | supDist (X := ℝ) 1 (consVec x ((fun _ : ℕ ↦ x) ∘ v)) < ε} =
          Set.univ := by
      ext v
      have hconst : consVec x ((fun _ : ℕ ↦ x) ∘ v) = constVec 1 x :=
        funext (Fin.cases rfl fun _ ↦ rfl)
      simp [hconst, (isGMetric_supDist_real le_rfl).eq_zero_const x, hε]
    rw [huniv]
    exact ProbabilityTheory.hasTupleDensity_univ 1
  simpa using (ProbabilityTheory.hasTupleDensity_iff_hasRawDensity (l := 1)).mp h1

private lemma hasRawDensity_unique {l : ℕ} {A : Set (Fin l → ℕ)} {d₁ d₂ : ℝ}
    (h₁ : ProbabilityTheory.HasRawDensity l A d₁)
    (h₂ : ProbabilityTheory.HasRawDensity l A d₂) : d₁ = d₂ :=
  tendsto_nhds_unique
    (ProbabilityTheory.hasRawDensity_iff.mp h₁)
    (ProbabilityTheory.hasRawDensity_iff.mp h₂)

/-- For every order `2 ≤ l`, `Set.univ : Set (Fin l → ℕ)` has raw factorial-weighted density
`l!` and does not have raw density `1`. -/
theorem raw_delta_univ_ne_one {l : ℕ} (hl : 2 ≤ l) :
    ProbabilityTheory.HasRawDensity l Set.univ (l.factorial : ℝ) ∧
      ¬ ProbabilityTheory.HasRawDensity l Set.univ 1 := by
  refine ⟨ProbabilityTheory.hasRawDensity_univ l, fun h1 ↦ ?_⟩
  have heq : (l.factorial : ℝ) = 1 :=
    hasRawDensity_unique (ProbabilityTheory.hasRawDensity_univ l) h1
  have h2 : 2 ≤ l.factorial := by
    simpa using Nat.factorial_le hl
  have h2r : (2 : ℝ) ≤ (l.factorial : ℝ) := by exact_mod_cast h2
  linarith

/-- For every order `2 ≤ l`, `supDist (X := ℝ) l` is a genuine $g$-metric and the constant
sequence `fun _ ↦ 0` converges to `0` in `(ℝ, supDist l)`, yet fails
`IsRawStatisticallyConvergentTo`. -/
theorem raw_thm2_1_counterexample {l : ℕ} (hl : 2 ≤ l) :
    IsGMetric l (supDist (X := ℝ) l) ∧
      ConvergesTo (supDist (X := ℝ) l) (fun _ : ℕ ↦ (0 : ℝ)) 0 ∧
      ¬ IsRawStatisticallyConvergentTo (supDist (X := ℝ) l) (fun _ : ℕ ↦ (0 : ℝ)) 0 := by
  have hl1 : 1 ≤ l := by omega
  have hg : IsGMetric l (supDist (X := ℝ) l) := isGMetric_supDist_real hl1
  refine ⟨hg, hg.convergesTo_const 0, fun hraw ↦ ?_⟩
  have h1 := (isRawStatisticallyConvergentTo_iff.mp hraw) 1 one_pos
  have huniv :
      {v : Fin l → ℕ | supDist (X := ℝ) l (consVec (0 : ℝ) ((fun _ : ℕ ↦ (0 : ℝ)) ∘ v)) < 1} =
        Set.univ := by
    ext v
    have hconst : consVec (0 : ℝ) ((fun _ : ℕ ↦ (0 : ℝ)) ∘ v) = constVec l (0 : ℝ) := by
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, hconst, hg.eq_zero_const 0, zero_lt_one]
  rw [huniv] at h1
  exact (raw_delta_univ_ne_one hl).2 h1

private lemma dist_squareIndicatorSeq_zero_lt_one_iff (k : ℕ) :
    dist (Filter.squareIndicatorSeq k) 0 < 1 ↔ Filter.squareIndicatorSeq k = 0 := by
  constructor
  · intro hlt
    by_cases hex : ∃ m : ℕ, k = m ^ 2
    · obtain ⟨m, rfl⟩ := hex
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using Filter.squareIndicatorSeq_sq 0
      · rw [Filter.squareIndicatorSeq_sq, Real.dist_eq, sub_zero,
          abs_of_nonneg (by positivity)] at hlt
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        linarith
    · exact Filter.squareIndicatorSeq_of_not_sq hex
  · intro heq
    simp [heq]

private lemma supDist_consVec_squareIndicatorSeq_lt_one_iff (v : Fin 2 → ℕ) :
    supDist (X := ℝ) 2 (consVec (0 : ℝ) (Filter.squareIndicatorSeq ∘ v)) < 1 ↔
      ∀ j : Fin 2, Filter.squareIndicatorSeq (v j) = 0 := by
  constructor
  · intro hlt j
    have hdist : dist (Filter.squareIndicatorSeq (v j)) 0 < 1 := by
      have hle := dist_le_supDist 2 (consVec (0 : ℝ) (Filter.squareIndicatorSeq ∘ v)) 0 j.succ
      rw [consVec_zero, consVec_succ, Function.comp_apply, dist_comm] at hle
      exact hle.trans_lt hlt
    exact (dist_squareIndicatorSeq_zero_lt_one_iff (v j)).mp hdist
  · intro hall
    have hconst : consVec (0 : ℝ) (Filter.squareIndicatorSeq ∘ v) = constVec 2 (0 : ℝ) := by
      ext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      simp [hall j]
    rw [hconst, (isGMetric_supDist_real (by decide : 1 ≤ 2)).eq_zero_const 0]
    exact one_pos

/-- On `(ℝ, supDist 2)`, `Filter.squareIndicatorSeq` is statistically convergent to `0` in the
classical sense, yet fails `IsRawStatisticallyConvergentTo` since its raw density at `ε = 1`
equals `2 ≠ 1`. -/
theorem raw_ex2_1_counterexample :
    IsGMetric 2 (supDist (X := ℝ) 2) ∧
      Filter.IsStatisticallyConvergentTo Filter.squareIndicatorSeq 0 ∧
      ¬ IsRawStatisticallyConvergentTo (supDist (X := ℝ) 2) Filter.squareIndicatorSeq 0 := by
  refine ⟨isGMetric_supDist_real (by decide : 1 ≤ 2),
    Filter.isStatisticallyConvergentTo_squareIndicatorSeq_zero, fun hraw ↦ ?_⟩
  have h1 := (isRawStatisticallyConvergentTo_iff.mp hraw) 1 one_pos
  let S : Set ℕ := {k : ℕ | Filter.squareIndicatorSeq k = 0}
  have hS_dens : ProbabilityTheory.HasAsymptoticDensity S 1 := by
    have hsc := Filter.isStatisticallyConvergentTo_squareIndicatorSeq_zero 1 one_pos
    have heq : {k : ℕ | dist (Filter.squareIndicatorSeq k) 0 < 1} = S := by
      ext k
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      exact dist_squareIndicatorSeq_zero_lt_one_iff k
    rwa [heq] at hsc
  have hset :
      {v : Fin 2 → ℕ | supDist (X := ℝ) 2 (consVec (0 : ℝ) (Filter.squareIndicatorSeq ∘ v)) < 1} =
        Set.pi Set.univ (fun _ : Fin 2 ↦ S) := by
    ext v
    simp [S, supDist_consVec_squareIndicatorSeq_lt_one_iff]
  rw [hset] at h1
  have h2 := ProbabilityTheory.hasRawDensity_pi_univ (l := 2) (by decide : 1 ≤ 2) hS_dens
  have heq : ((2 : ℕ).factorial : ℝ) * (1 : ℝ) ^ 2 = 1 := hasRawDensity_unique h2 h1
  norm_num at heq

/-- On `(ℝ, supDist 4)`, there exist a sequence `xseq : ℕ → ℝ` and distinct points `a ≠ b` in `ℝ`
whose fixed-radius `ε = 1 / 2` neighborhoods both attain raw factorial-weighted density `1`. -/
theorem raw_fixed_eps_nonunique :
    ∃ (xseq : ℕ → ℝ) (a b : ℝ), a ≠ b ∧ IsGMetric 4 (supDist (X := ℝ) 4) ∧
      ProbabilityTheory.HasRawDensity 4
        {v : Fin 4 → ℕ | supDist (X := ℝ) 4 (consVec a (xseq ∘ v)) < (1 / 2 : ℝ)} 1 ∧
      ProbabilityTheory.HasRawDensity 4
        {v : Fin 4 → ℕ | supDist (X := ℝ) 4 (consVec b (xseq ∘ v)) < (1 / 2 : ℝ)} 1 := by
  classical
  let p : ℝ := (1 / 24 : ℝ) ^ ((1 : ℝ) / 4)
  have hp0 : 0 ≤ p := by positivity
  have hp4 : p ^ 4 = 1 / 24 := by
    dsimp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 24)]
    norm_num
  have h2p1 : 2 * p ≤ 1 := by
    by_contra! hgt
    have hpow1 : (1 : ℝ) < (2 * p) ^ 4 := one_lt_pow₀ hgt (by norm_num)
    have hpow2 : (2 * p) ^ 4 = 2 / 3 := by linear_combination 16 * hp4
    linarith
  have hp1 : p ≤ 1 := by linarith
  let E₀ : Set ℕ := ProbabilityTheory.beattySet p
  let E₁ : Set ℕ := ProbabilityTheory.beattySet (2 * p) \ ProbabilityTheory.beattySet p
  let xseq : ℕ → ℝ := fun k ↦ if k ∈ E₀ then 0 else if k ∈ E₁ then 1 else 2
  have hdisj : Disjoint E₀ E₁ := ProbabilityTheory.disjoint_beattySet_beattyDiff p
  have hg4 : IsGMetric 4 (supDist (X := ℝ) 4) := isGMetric_supDist_real (by decide : 1 ≤ 4)
  have hval : ((4 : ℕ).factorial : ℝ) * p ^ 4 = 1 := by
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac, hp4]
    norm_num
  have hset0 :
      {v : Fin 4 → ℕ | supDist (X := ℝ) 4 (consVec (0 : ℝ) (xseq ∘ v)) < (1 / 2 : ℝ)} =
        Set.pi Set.univ (fun _ : Fin 4 ↦ E₀) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hlt j
      have hle := dist_le_supDist 4 (consVec (0 : ℝ) (xseq ∘ v)) 0 j.succ
      rw [consVec_zero, consVec_succ, Function.comp_apply, Real.dist_eq, zero_sub, abs_neg] at hle
      have habs : |xseq (v j)| < 1 / 2 := hle.trans_lt hlt
      dsimp only [xseq] at habs
      split_ifs at habs with h0 h1
      · exact h0
      · norm_num at habs
      · norm_num at habs
    · intro hv
      have hconst : consVec (0 : ℝ) (xseq ∘ v) = constVec 4 (0 : ℝ) := by
        ext i
        refine Fin.cases rfl (fun j ↦ ?_) i
        simp [xseq, hv j]
      rw [hconst, hg4.eq_zero_const 0]
      norm_num
  have hset1 :
      {v : Fin 4 → ℕ | supDist (X := ℝ) 4 (consVec (1 : ℝ) (xseq ∘ v)) < (1 / 2 : ℝ)} =
        Set.pi Set.univ (fun _ : Fin 4 ↦ E₁) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hlt j
      have hle := dist_le_supDist 4 (consVec (1 : ℝ) (xseq ∘ v)) 0 j.succ
      rw [consVec_zero, consVec_succ, Function.comp_apply, Real.dist_eq] at hle
      have habs : |1 - xseq (v j)| < 1 / 2 := hle.trans_lt hlt
      dsimp only [xseq] at habs
      split_ifs at habs with h0 h1
      · norm_num at habs
      · exact h1
      · norm_num at habs
    · intro hv
      have hconst : consVec (1 : ℝ) (xseq ∘ v) = constVec 4 (1 : ℝ) := by
        ext i
        refine Fin.cases rfl (fun j ↦ ?_) i
        have hj1 : v j ∈ E₁ := hv j
        have hj0 : v j ∉ E₀ := Set.disjoint_right.mp hdisj hj1
        simp [xseq, hj0, hj1]
      rw [hconst, hg4.eq_zero_const 1]
      norm_num
  refine ⟨xseq, 0, 1, zero_ne_one, hg4, ?_, ?_⟩
  · rw [hset0, ← hval]
    exact ProbabilityTheory.hasRawDensity_pi_univ (by decide : 1 ≤ 4)
      (ProbabilityTheory.hasAsymptoticDensity_beattySet hp0 hp1)
  · rw [hset1, ← hval]
    exact ProbabilityTheory.hasRawDensity_pi_univ (by decide : 1 ≤ 4)
      (ProbabilityTheory.hasAsymptoticDensity_beattyDiff hp0 h2p1)

/-- On `(ℝ, supDist 2)`, the truncated sum-of-pairs expression up to index `n = 1 < 2` is strictly
smaller than `supDist 2 v` for `v = ![0, 0, 1]` and `ω = 0`. -/
theorem raw_thm1_1_part4_counterexample :
    ∃ (v : Fin 3 → ℝ) (ω : ℝ), IsGMetric 2 (supDist (X := ℝ) 2) ∧
      ∑ i ∈ Finset.range (1 + 1), supDist (X := ℝ) 2 (pairVec 2 (v (Fin.ofNat 3 i)) ω) <
        supDist (X := ℝ) 2 v := by
  refine ⟨![0, 0, 1], 0, isGMetric_supDist_real (by decide : 1 ≤ 2), ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, supDist_pairVec (by decide : 1 ≤ 2),
    supDist_pairVec (by decide : 1 ≤ 2), supDist_two_eq]
  have h0 : Fin.ofNat 3 0 = 0 := rfl
  have h1 : Fin.ofNat 3 1 = 1 := rfl
  rw [h0, h1]
  norm_num

/-- On `(ℝ, supDist 2)`, the reverse two-value comparison formula at cut `s = 3 = l + 1` (`1 ≤ s`)
fails for `x = 1` and `ω = 0`. -/
theorem raw_thm1_1_part7_counterexample :
    ∃ (x ω : ℝ), IsGMetric 2 (supDist (X := ℝ) 2) ∧
      (1 + ((3 : ℝ) - 1) * ((2 + 1 : ℝ) - 3)) *
        supDist (X := ℝ) 2 (twoValVec 2 3 x ω) <
        supDist (X := ℝ) 2 (pairVec 2 x ω) := by
  refine ⟨1, 0, isGMetric_supDist_real (by decide : 1 ≤ 2), ?_⟩
  rw [twoValVec_add_one 2 1 0, (isGMetric_supDist_real (by decide : 1 ≤ 2)).eq_zero_const 1,
    supDist_pairVec (by decide : 1 ≤ 2)]
  norm_num

/-- On `(ℝ, supDist 2)`, the reverse two-value comparison formula at cut `s = 0` fails for
`x = 1` and `ω = 0`. -/
theorem raw_thm1_1_part7_zero_counterexample :
    ∃ (x ω : ℝ), IsGMetric 2 (supDist (X := ℝ) 2) ∧
      (1 + ((0 : ℝ) - 1) * ((2 + 1 : ℝ) - 0)) *
        supDist (X := ℝ) 2 (twoValVec 2 0 x ω) <
        supDist (X := ℝ) 2 (pairVec 2 x ω) := by
  refine ⟨1, 0, isGMetric_supDist_real (by decide : 1 ≤ 2), ?_⟩
  rw [twoValVec_zero, (isGMetric_supDist_real (by decide : 1 ≤ 2)).eq_zero_const 0,
    supDist_pairVec (by decide : 1 ≤ 2)]
  norm_num

/-- On `Bool`, `GMetric.asymMustafaSims` is a genuine Mustafa–Sims $G$-metric that fails to induce
an order-$2$ $g$-metric because `asymMustafaSims false false true = 1 ≠ 2 =
asymMustafaSims true true false`. -/
theorem mustafaSims_asymmetric_counterexample :
    ∃ (G : Bool → Bool → Bool → ℝ),
      IsMustafaSimsGMetric G ∧ ¬ IsGMetric 2 (fun v : Fin 3 → Bool ↦ G (v 0) (v 1) (v 2)) :=
  ⟨asymMustafaSims, isMustafaSimsGMetric_asymMustafaSims, not_isGMetric_asymMustafaSims⟩

end Papers.arxiv_2103_05527
