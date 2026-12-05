module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles and Mátyás Kocsis,
   "Hutchinson's Theorem in Semimetric Spaces", arXiv:2111.15553v1,
   https://arxiv.org/abs/2111.15553. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import Papers.arxiv_2111_15553.SemimetricSpace

import Mathlib.Tactic

/-!
# Fixed-Point Theorems, Error Estimates, and Pointwise Stability in Semimetric Spaces

Formalization of the single-valued fixed-point theorems in Section 4 of Zsolt Páles and Mátyás
Kocsis, *"Hutchinson's Theorem in Semimetric Spaces"* (`arXiv:2111.15553v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2111_15553.IsSemimetricPhiContraction`: $\varphi$-contractions
  $d(T x, T y) \le \varphi(d(x, y))$ on a semimetric space $(X, d)$ for a comparison function
  $\varphi$, together with $1$-Lipschitzness, continuity
  (`Papers.arxiv_2111_15553.IsSemimetricPhiContraction.continuous`), and iterate distance decay.
- `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.isSemimetricCauchy_iterate`,
  `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.existsUnique_fixedPt`,
  `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.fixedPoint`,
  `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.tendsto_iterate`: Bessenyei–Páles
  fixed-point theorem (Theorem 10) in complete regular semimetric spaces (proved under standard
  Lean axioms).
- `Papers.arxiv_2111_15553.semimetricErrorFun`,
  `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.dist_fixedPoint_le_errorFun`: the error
  bound function $\psi(t) = \sup\{s \ge 0 \mid s \le \Phi(t, \varphi(s))\} \in
  \overline{\mathbb{R}}_+$ and the a posteriori inequality $d(x, x_0) \le \psi(d(x, T x))$
  (Lemma 11).
- `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.iterate_dist_fixedPoint_le`,
  `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.iterate_succ_dist_fixedPoint_le`,
  `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.picardSeq_dist_fixedPoint_le`,
  `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.picardSeq_dist_fixedPoint_le_step`:
  repaired general a priori / a posteriori and convergence-speed error estimates (Theorem 12).
- `Papers.arxiv_2111_15553.tendsto_fixedPoint_of_tendsto_pointwise`,
  `Papers.arxiv_2111_15553.fixedPoint_tendsto_fixedPoint_of_tendsto_pointwise`: Bessenyei–Páles
  stability theorem (Theorem 13) for fixed points of pointwise convergent $\varphi$-contractions
  in regular and complete regular semimetric spaces (proved under standard Lean axioms).

## Source correspondence

- `main.tex` (Section 4):
  - $\varphi$-contraction and continuity: `Papers.arxiv_2111_15553.IsSemimetricPhiContraction`,
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.isSemimetricLipschitz`,
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.continuous`.
  - Theorem 10:
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.existsUnique_fixedPt`,
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.fixedPoint`,
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.tendsto_iterate`,
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.tendsto_picardSeq`.
  - Lemma 11 (Eqs. (12)–(13)):
    `Papers.arxiv_2111_15553.semimetricErrorFun`,
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.dist_fixedPoint_le_errorFun`.
  - Theorem 12 (first inequality repaired from $d(x_k, x_{k+1})$ to $d(x_\ell, x_{\ell+1})$, and
    $2 \le k$ for the second inequality; see `README.md#formalization-notes`):
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.iterate_dist_fixedPoint_le`,
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.iterate_succ_dist_fixedPoint_le`,
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.picardSeq_dist_fixedPoint_le`,
    `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.picardSeq_dist_fixedPoint_le_step`.
  - Theorem 13:
    `Papers.arxiv_2111_15553.tendsto_fixedPoint_of_tendsto_pointwise`,
    `Papers.arxiv_2111_15553.fixedPoint_tendsto_fixedPoint_of_tendsto_pointwise`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2111_15553

section PhiContraction

variable {X : Type*}

/-- A self-mapping $T : X \to X$ on a semimetric space $(X, d)$ is a *$\varphi$-contraction* if
$\varphi$ is a comparison function and $d(T x, T y) \le \varphi(d(x, y))$ for all $x, y \in X$. -/
def IsSemimetricPhiContraction (d : X → X → ℝ) (φ : ℝ → ℝ) (T : X → X) : Prop :=
  IsComparisonFunction φ ∧ ∀ x y : X, d (T x) (T y) ≤ φ (d x y)

/-- Equational unfolding of `Papers.arxiv_2111_15553.IsSemimetricPhiContraction`. -/
theorem isSemimetricPhiContraction_def (d : X → X → ℝ) (φ : ℝ → ℝ) (T : X → X) :
    IsSemimetricPhiContraction d φ T =
      (IsComparisonFunction φ ∧ ∀ x y : X, d (T x) (T y) ≤ φ (d x y)) := rfl

/-- Logical characterization of `Papers.arxiv_2111_15553.IsSemimetricPhiContraction`. -/
@[simp, grind =]
theorem isSemimetricPhiContraction_iff {d : X → X → ℝ} {φ : ℝ → ℝ} {T : X → X} :
    IsSemimetricPhiContraction d φ T ↔
      IsComparisonFunction φ ∧ ∀ x y : X, d (T x) (T y) ≤ φ (d x y) := Iff.rfl

lemma IsSemimetricPhiContraction.isComparisonFunction {d : X → X → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSemimetricPhiContraction d φ T) : IsComparisonFunction φ := hT.1

lemma IsSemimetricPhiContraction.dist_le {d : X → X → ℝ} {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSemimetricPhiContraction d φ T) (x y : X) : d (T x) (T y) ≤ φ (d x y) := hT.2 x y

/-- Every $\varphi$-contraction on a semimetric space is Lipschitzian with constant $1$. -/
theorem IsSemimetricPhiContraction.isSemimetricLipschitz {d : X → X → ℝ} (hd : IsSemimetric d)
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) :
    IsSemimetricLipschitz d d T :=
  ⟨1, zero_le_one, fun x y ↦ by
    simpa only [one_mul] using (hT.dist_le x y).trans (hT.isComparisonFunction.apply_le_self
      (hd.nonneg x y))⟩

/-- Every $\varphi$-contraction on a semimetric space is continuous with respect to
`Metric.semimetricTopology d`. -/
theorem IsSemimetricPhiContraction.continuous {d : X → X → ℝ} (hd : IsSemimetric d)
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) :
    @Continuous X X (semimetricTopology d) (semimetricTopology d) T :=
  (hT.isSemimetricLipschitz hd).continuous

/-- Iterated contraction inequality $d(T^{[n]} x, T^{[n]} y) \le \varphi^{[n]}(d(x, y))$. -/
theorem IsSemimetricPhiContraction.iterate_dist_le {d : X → X → ℝ} (hd : IsSemimetric d)
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) (n : ℕ) (x y : X) :
    d (T^[n] x) (T^[n] y) ≤ (φ^[n]) (d x y) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' T k x, Function.iterate_succ_apply' T k y,
      Function.iterate_succ_apply' φ k (d x y)]
    exact (hT.dist_le _ _).trans (hT.isComparisonFunction.monotoneOn
      (hd.nonneg _ _) (hT.isComparisonFunction.iterate_nonneg k (hd.nonneg x y)) ih)

/-- Distances between Picard iterates of any two points under a $\varphi$-contraction converge to
$0$. -/
theorem IsSemimetricPhiContraction.tendsto_dist_iterate {d : X → X → ℝ} (hd : IsSemimetric d)
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) (x y : X) :
    Tendsto (fun n ↦ d (T^[n] x) (T^[n] y)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hT.isComparisonFunction.tendsto_iterate_of_nonneg (hd.nonneg x y))
    (fun n ↦ hd.nonneg (T^[n] x) (T^[n] y))
    (fun n ↦ hT.iterate_dist_le hd n x y)

/-- In a regular semimetric space, every Picard orbit of a $\varphi$-contraction is Cauchy. -/
theorem IsSemimetricPhiContraction.isSemimetricCauchy_iterate {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSemimetricPhiContraction d φ T) (x : X) :
    IsSemimetricCauchy d (fun n ↦ T^[n] x) := by
  rw [isSemimetricCauchy_iff_le hd.isSemimetric.comm]
  intro ε hε
  obtain ⟨δ₀, hδ₀, htri₀⟩ := hd.exists_lt hε
  let δ : ℝ := min δ₀ ε
  have hδ : 0 < δ := lt_min hδ₀ hε
  have hδ_le_ε : δ ≤ ε := min_le_right δ₀ ε
  have htri : ∀ a b c : X, d a b < δ → d b c < δ → d a c < ε := fun a b c hab hbc ↦
    htri₀ a b c (hab.trans_le (min_le_left _ _)) (hbc.trans_le (min_le_left _ _))
  obtain ⟨m, hm_lt⟩ := ((hT.isComparisonFunction.tendsto_iterate_of_pos hε).eventually
    (Iio_mem_nhds hδ)).exists
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp only [Function.iterate_zero_apply] at hm_lt
    exact (hm_lt.trans_le hδ_le_ε).false
  have hstep_j : ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N, d (T^[n] x) (T^[n + j] x) < δ := fun j ↦ by
    have hshift : Tendsto (fun n ↦ d (T^[n] x) (T^[n + j] x)) atTop (𝓝 0) := by
      have heq : (fun n ↦ d (T^[n] x) (T^[n + j] x)) =
          fun n ↦ d (T^[n] x) (T^[n] (T^[j] x)) := funext fun n ↦ by
        rw [← Function.iterate_add_apply]
      rw [heq]
      exact hT.tendsto_dist_iterate hd.isSemimetric x (T^[j] x)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hshift δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h0 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.isSemimetric.nonneg _ _)] at h0
  choose Nj hNj using hstep_j
  let N := (Finset.Icc 0 m).sup Nj
  have hsmall : ∀ j ≤ m, ∀ n ≥ N, d (T^[n] x) (T^[n + j] x) < δ := fun j hj n hn ↦
    hNj j n ((Finset.le_sup (f := Nj) (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)).trans hn)
  have hbound : ∀ k : ℕ, ∀ n ≥ N, d (T^[n] x) (T^[n + k] x) < ε := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro n hn
      by_cases hkm : k ≤ m
      · exact (hsmall k hkm n hn).trans_le hδ_le_ε
      · have hm_lt_k : m < k := not_le.mp hkm
        obtain ⟨k', hk'_eq⟩ := Nat.exists_eq_add_of_lt hm_lt_k
        have hk'_add : k = m + (k' + 1) := by omega
        have hk'_lt : k' + 1 < k := by omega
        have h1 : d (T^[n] x) (T^[n + m] x) < δ := hsmall m le_rfl n hn
        have h2_pre : d (T^[n] x) (T^[n + (k' + 1)] x) < ε := ih (k' + 1) hk'_lt n hn
        have h2 : d (T^[n + m] x) (T^[n + k] x) < δ := by
          have heq1 : T^[n + m] x = T^[m] (T^[n] x) := by
            rw [Nat.add_comm n m, Function.iterate_add_apply]
          have heq2 : T^[n + k] x = T^[m] (T^[n + (k' + 1)] x) := by
            rw [hk'_add, show n + (m + (k' + 1)) = m + (n + (k' + 1)) by omega,
              Function.iterate_add_apply]
          rw [heq1, heq2]
          calc d (T^[m] (T^[n] x)) (T^[m] (T^[n + (k' + 1)] x))
              ≤ (φ^[m]) (d (T^[n] x) (T^[n + (k' + 1)] x)) :=
                hT.iterate_dist_le hd.isSemimetric m _ _
            _ ≤ (φ^[m]) ε :=
              hT.isComparisonFunction.monotoneOn_iterate m (hd.isSemimetric.nonneg _ _) hε.le
                h2_pre.le
            _ < δ := hm_lt
        exact htri _ _ _ h1 h2
  refine ⟨N, fun n p hn hnp ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnp
  exact hbound k n hn

/-- **Bessenyei–Páles Fixed-Point Theorem (Theorem 10)**: every $\varphi$-contraction
$T : X \to X$ on a nonempty complete regular semimetric space admits a unique fixed point
$x_0 \in X$, and every Picard orbit converges to $x_0$. -/
theorem IsSemimetricPhiContraction.existsUnique_fixedPt {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) :
    ∃! x₀ : X, Function.IsFixedPt T x₀ := by
  rw [isSemimetricComplete_iff] at hcomp
  obtain ⟨xinit⟩ := ‹Nonempty X›
  obtain ⟨x₀, hx₀⟩ := hcomp (fun n ↦ T^[n] xinit) (hT.isSemimetricCauchy_iterate hd xinit)
  have hx₀_top : Tendsto (fun n ↦ T^[n] xinit) atTop (@nhds X (semimetricTopology d) x₀) :=
    (tendsto_semimetricTopology_iff hd).mpr hx₀
  have hT_cont : @Continuous X X (semimetricTopology d) (semimetricTopology d) T :=
    hT.continuous hd.isSemimetric
  have hx₀_next : Tendsto (fun n ↦ T^[n + 1] xinit) atTop
      (@nhds X (semimetricTopology d) (T x₀)) := by
    let _ : TopologicalSpace X := semimetricTopology d
    have hcomp_T := (hT_cont.tendsto x₀).comp hx₀_top
    simpa only [Function.comp_def, ← Function.iterate_succ_apply'] using hcomp_T
  have hx₀_shift : Tendsto (fun n ↦ T^[n + 1] xinit) atTop
      (@nhds X (semimetricTopology d) x₀) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx₀_top
  have hfp : Function.IsFixedPt T x₀ := by
    let _ : TopologicalSpace X := semimetricTopology d
    have _ : T2Space X := t2Space_semimetricTopology hd
    exact tendsto_nhds_unique hx₀_next hx₀_shift
  refine ⟨x₀, hfp, fun y hy ↦ ?_⟩
  by_contra hne
  have hpos : 0 < d y x₀ := hd.isSemimetric.pos_of_ne hne
  have hlt := hT.isComparisonFunction.apply_lt_self hpos
  have hle : d y x₀ ≤ φ (d y x₀) := by
    calc d y x₀ = d (T y) (T x₀) := by rw [hy.eq, hfp.eq]
      _ ≤ φ (d y x₀) := hT.dist_le y x₀
  exact hlt.not_ge hle

/-- Canonical fixed point of a $\varphi$-contraction on a nonempty complete regular semimetric
space. -/
noncomputable def IsSemimetricPhiContraction.fixedPoint {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) : X :=
  (hT.existsUnique_fixedPt hd hcomp).choose

/-- Equational unfolding of `Papers.arxiv_2111_15553.IsSemimetricPhiContraction.fixedPoint`. -/
lemma IsSemimetricPhiContraction.fixedPoint_def {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) :
    hT.fixedPoint hd hcomp = (hT.existsUnique_fixedPt hd hcomp).choose := rfl

lemma IsSemimetricPhiContraction.isFixedPt_fixedPoint {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) :
    Function.IsFixedPt T (hT.fixedPoint hd hcomp) :=
  (hT.existsUnique_fixedPt hd hcomp).choose_spec.1

lemma IsSemimetricPhiContraction.eq_fixedPoint_of_isFixedPt {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) {y : X}
    (hy : Function.IsFixedPt T y) : y = hT.fixedPoint hd hcomp :=
  (hT.existsUnique_fixedPt hd hcomp).choose_spec.2 y hy

/-- Any Picard orbit under a $\varphi$-contraction converges in $d$-distance and in
`Metric.semimetricTopology d` to any fixed point of $T$. -/
theorem IsSemimetricPhiContraction.tendsto_dist_iterate_of_isFixedPt {d : X → X → ℝ}
    (hd : IsSemimetric d) {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T)
    {x₀ : X} (hx₀ : Function.IsFixedPt T x₀) (x : X) :
    Tendsto (fun k ↦ d (T^[k] x) x₀) atTop (𝓝 0) := by
  have heq : (fun k ↦ d (T^[k] x) x₀) = fun k ↦ d (T^[k] x) (T^[k] x₀) :=
    funext fun k ↦ by rw [hx₀.iterate k]
  rw [heq]
  exact hT.tendsto_dist_iterate hd x x₀

/-- Orbit convergence form of the Bessenyei–Páles fixed-point theorem (Theorem 10): for
every starting point $x \in X$, the Picard sequence $(T^{[k]} x)$ converges to
`hT.fixedPoint hd hcomp`. -/
theorem IsSemimetricPhiContraction.tendsto_iterate {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) (x : X) :
    Tendsto (fun k ↦ T^[k] x) atTop
      (@nhds X (semimetricTopology d) (hT.fixedPoint hd hcomp)) := by
  rw [tendsto_semimetricTopology_iff hd]
  have h :=
    hT.tendsto_dist_iterate_of_isFixedPt hd.isSemimetric (hT.isFixedPt_fixedPoint hd hcomp) x
  simpa only [hd.isSemimetric.comm (hT.fixedPoint hd hcomp)] using h

/-- One-indexed Picard sequence convergence (Theorem 10): for every sequence $(x_k)$ with
$x_1 = x$ and $x_{k+1} = T(x_k)$ for $k \ge 1$, $(x_k)$ converges to the unique fixed point $x_0$.
-/
theorem IsSemimetricPhiContraction.tendsto_picardSeq {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T)
    (x : X) (seq : ℕ → X) (h1 : seq 1 = x) (hsucc : ∀ k ≥ 1, seq (k + 1) = T (seq k)) :
    Tendsto seq atTop (@nhds X (semimetricTopology d) (hT.fixedPoint hd hcomp)) := by
  have hseq_eq : ∀ k ≥ 1, seq k = T^[k - 1] x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using h1
    | succ m hm ih =>
      rw [hsucc m hm, ih, show m + 1 - 1 = (m - 1) + 1 by omega, Function.iterate_succ_apply']
  rw [← tendsto_add_atTop_iff_nat 1]
  have heq : (fun k ↦ seq (k + 1)) = fun k ↦ T^[k] x :=
    funext fun k ↦ by simpa using hseq_eq (k + 1) (by omega)
  rw [heq]
  exact hT.tendsto_iterate hd hcomp x

end PhiContraction

/-! ### Error estimates (Lemma 11 and repaired Theorem 12) -/

section ErrorEstimates

variable {X : Type*}

/-- Error-bound function $\psi(t) = \sup\{s \ge 0 \mid s \le \Phi(t, \varphi(s))\} \in
\overline{\mathbb{R}}_+$ from Eq. (13). -/
noncomputable def semimetricErrorFun (Φ : ℝ → ℝ → ℝ≥0∞) (φ : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ENNReal.ofReal s ≤ Φ t (φ s)), ENNReal.ofReal s

/-- Equational unfolding of `Papers.arxiv_2111_15553.semimetricErrorFun`. -/
theorem semimetricErrorFun_def (Φ : ℝ → ℝ → ℝ≥0∞) (φ : ℝ → ℝ) (t : ℝ) :
    semimetricErrorFun Φ φ t =
      ⨆ (s : ℝ) (_ : 0 ≤ s) (_ : ENNReal.ofReal s ≤ Φ t (φ s)), ENNReal.ofReal s := rfl

/-- Monotonicity of `Papers.arxiv_2111_15553.semimetricErrorFun Φ φ` on $[0, \infty)$ when $\Phi$
is a triangle function and $\varphi$ preserves $[0, \infty)$. -/
theorem semimetricErrorFun_mono {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ≥0∞} (hΦ : IsTriangleFunction d Φ)
    {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    semimetricErrorFun Φ φ t₁ ≤ semimetricErrorFun Φ φ t₂ := by
  rw [semimetricErrorFun_def, semimetricErrorFun_def]
  refine iSup_le fun s ↦ iSup_le fun hs0 ↦ iSup_le fun hsΦ ↦ ?_
  have hsΦ' : ENNReal.ofReal s ≤ Φ t₂ (φ s) :=
    hsΦ.trans (hΦ.mono ht₁ (hφ.apply_nonneg hs0) ht le_rfl)
  exact le_iSup_of_le s <| le_iSup_of_le hs0 <| le_iSup_of_le hsΦ' le_rfl

/-- A posteriori fixed-point error lemma (Lemma 11, Eq. (12)): for a
$\varphi$-contraction $T$ with fixed point $x_0$ and triangle function $\Phi$ for $d$,
$d(x, x_0) \le \psi(d(x, T x))$ for all $x \in X$. -/
theorem IsSemimetricPhiContraction.dist_fixedPoint_le_errorFun {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ≥0∞} (hΦ : IsTriangleFunction d Φ) {φ : ℝ → ℝ}
    {T : X → X} (hT : IsSemimetricPhiContraction d φ T) {x₀ : X}
    (hx₀ : Function.IsFixedPt T x₀) (x : X) :
    ENNReal.ofReal (d x x₀) ≤ semimetricErrorFun Φ φ (d x (T x)) := by
  have hle : ENNReal.ofReal (d x x₀) ≤ Φ (d x (T x)) (φ (d x x₀)) := by
    calc ENNReal.ofReal (d x x₀) ≤ Φ (d x (T x)) (d (T x) x₀) := hΦ.triangle x x₀ (T x)
      _ = Φ (d x (T x)) (d (T x) (T x₀)) := by rw [hx₀.eq]
      _ ≤ Φ (d x (T x)) (φ (d x x₀)) :=
        hΦ.mono (hd.nonneg x (T x)) (hd.nonneg (T x) (T x₀)) le_rfl (hT.dist_le x x₀)
  rw [semimetricErrorFun_def]
  exact le_iSup_of_le (d x x₀) <| le_iSup_of_le (hd.nonneg x x₀) <| le_iSup_of_le hle le_rfl

/-- Repaired general error estimate on a $0$-indexed Picard orbit (Theorem 12): for every
$0 \le \ell \le k$,
$d(T^{[k]} x, x_0) \le \psi(\varphi^{[k-\ell]}(d(T^{[\ell]} x, T^{[\ell+1]} x)))$. -/
theorem IsSemimetricPhiContraction.iterate_dist_fixedPoint_le {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ≥0∞} (hΦ : IsTriangleFunction d Φ) {φ : ℝ → ℝ}
    {T : X → X} (hT : IsSemimetricPhiContraction d φ T) {x₀ : X}
    (hx₀ : Function.IsFixedPt T x₀) (x : X) {ℓ k : ℕ} (hℓk : ℓ ≤ k) :
    ENNReal.ofReal (d (T^[k] x) x₀) ≤
      semimetricErrorFun Φ φ ((φ^[k - ℓ]) (d (T^[ℓ] x) (T^[ℓ + 1] x))) := by
  have h1 := hT.dist_fixedPoint_le_errorFun hd hΦ hx₀ (T^[k] x)
  have hstep : d (T^[k] x) (T (T^[k] x)) ≤ (φ^[k - ℓ]) (d (T^[ℓ] x) (T^[ℓ + 1] x)) := by
    have hk_eq : T^[k] x = T^[k - ℓ] (T^[ℓ] x) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hℓk]
    have hk1_eq : T (T^[k] x) = T^[k - ℓ] (T^[ℓ + 1] x) := by
      calc T (T^[k] x) = T^[k + 1] x := (Function.iterate_succ_apply' T k x).symm
        _ = T^[k - ℓ + (ℓ + 1)] x := by rw [show k - ℓ + (ℓ + 1) = k + 1 by omega]
        _ = T^[k - ℓ] (T^[ℓ + 1] x) := Function.iterate_add_apply T (k - ℓ) (ℓ + 1) x
    rw [hk1_eq, hk_eq]
    exact hT.iterate_dist_le hd (k - ℓ) (T^[ℓ] x) (T^[ℓ + 1] x)
  exact h1.trans (semimetricErrorFun_mono hΦ hT.isComparisonFunction (hd.nonneg _ _) hstep)

/-- Convergence-speed estimate on a $0$-indexed Picard orbit (Theorem 12):
$d(T^{[k+1]} x, x_0) \le \varphi(d(T^{[k]} x, x_0))$. -/
theorem IsSemimetricPhiContraction.iterate_succ_dist_fixedPoint_le {d : X → X → ℝ}
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) {x₀ : X}
    (hx₀ : Function.IsFixedPt T x₀) (x : X) (k : ℕ) :
    d (T^[k + 1] x) x₀ ≤ φ (d (T^[k] x) x₀) := by
  rw [Function.iterate_succ_apply']
  conv_lhs => rw [← hx₀.eq]
  exact hT.dist_le (T^[k] x) x₀

/-- Repaired general error estimate on a $1$-indexed Picard sequence (Theorem 12): for
$x_1 = x$, $x_{k+1} = T(x_k)$ ($k \ge 1$), and $1 \le \ell \le k$,
$d(x_k, x_0) \le \psi \circ \varphi^{k-\ell}(d(x_\ell, x_{\ell+1}))$. -/
theorem IsSemimetricPhiContraction.picardSeq_dist_fixedPoint_le {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {Φ : ℝ → ℝ → ℝ≥0∞} (hΦ : IsTriangleFunction d Φ) {φ : ℝ → ℝ} {T : X → X}
    (hT : IsSemimetricPhiContraction d φ T) (x : X) (seq : ℕ → X) (h1 : seq 1 = x)
    (hsucc : ∀ k ≥ 1, seq (k + 1) = T (seq k)) {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    ENNReal.ofReal (d (seq k) (hT.fixedPoint hd hcomp)) ≤
      semimetricErrorFun Φ φ ((φ^[k - ℓ]) (d (seq ℓ) (seq (ℓ + 1)))) := by
  have hseq_eq : ∀ m ≥ 1, seq m = T^[m - 1] x := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using h1
    | succ r hr ih =>
      rw [hsucc r hr, ih, show r + 1 - 1 = (r - 1) + 1 by omega, Function.iterate_succ_apply']
  rw [hseq_eq k (hℓ.trans hℓk), hseq_eq ℓ hℓ, hseq_eq (ℓ + 1) (by omega)]
  have heq_sub : k - ℓ = (k - 1) - (ℓ - 1) := by omega
  have heq_ℓ1 : ℓ + 1 - 1 = (ℓ - 1) + 1 := by omega
  rw [heq_sub, heq_ℓ1]
  exact hT.iterate_dist_fixedPoint_le hd.isSemimetric hΦ (hT.isFixedPt_fixedPoint hd hcomp) x
    (by omega)

/-- Convergence-speed estimate on a $1$-indexed Picard sequence (Theorem 12): for every
sequence $(x_k)$ satisfying $x_{k+1} = T(x_k)$ ($k \ge 1$) and every $k \ge 2$,
$d(x_k, x_0) \le \varphi(d(x_{k-1}, x_0))$. -/
theorem IsSemimetricPhiContraction.picardSeq_dist_fixedPoint_le_step {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {φ : ℝ → ℝ} {T : X → X} (hT : IsSemimetricPhiContraction d φ T) (seq : ℕ → X)
    (hsucc : ∀ k ≥ 1, seq (k + 1) = T (seq k)) {k : ℕ} (hk : 2 ≤ k) :
    d (seq k) (hT.fixedPoint hd hcomp) ≤ φ (d (seq (k - 1)) (hT.fixedPoint hd hcomp)) := by
  have hkm : seq k = T (seq (k - 1)) := by
    have h := hsucc (k - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  rw [hkm]
  conv_lhs => rw [← (hT.isFixedPt_fixedPoint hd hcomp).eq]
  exact hT.dist_le (seq (k - 1)) (hT.fixedPoint hd hcomp)

end ErrorEstimates

/-! ### Stability of fixed points (Theorem 13) -/

section Stability

variable {X : Type*}

/-- **Bessenyei–Páles Stability Theorem (Theorem 13, given fixed points)**: if $(X, d)$
is a regular semimetric space and $(T_k)$ is a sequence of $\varphi$-contractions converging
pointwise to a $\varphi$-contraction $T_0$ with fixed points $x_k$ and $x_0$, then $x_k \to x_0$
in $d$-distance and in `Metric.semimetricTopology d`. -/
theorem tendsto_fixedPoint_of_tendsto_pointwise {d : X → X → ℝ} (hd : IsRegularSemimetric d)
    {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
    {T : ℕ → X → X} (hT : ∀ k : ℕ, IsSemimetricPhiContraction d φ (T k))
    (hpw : ∀ y : X, Tendsto (fun k ↦ d (T k y) (T 0 y)) atTop (𝓝 0))
    {x : ℕ → X} (hx : ∀ k : ℕ, Function.IsFixedPt (T k) (x k)) :
    Tendsto (fun k ↦ d (x k) (x 0)) atTop (𝓝 0) ∧
      Tendsto x atTop (@nhds X (semimetricTopology d) (x 0)) := by
  have hpw_iter : ∀ m : ℕ, ∀ y : X,
      Tendsto (fun k ↦ d ((T k)^[m] y) ((T 0)^[m] y)) atTop (𝓝 0) := by
    intro m
    induction m with
    | zero => intro y; simp [hd.isSemimetric.self y]
    | succ m ih =>
      intro y
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨θ, hθ, htri⟩ := hd.exists_lt hη
      have h1 : ∀ᶠ k in atTop, d ((T k)^[m] y) ((T 0)^[m] y) < θ := by
        filter_upwards [(Metric.tendsto_nhds.mp (ih y)) θ hθ] with k hk
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.isSemimetric.nonneg _ _)] at hk
      have h2 : ∀ᶠ k in atTop, d (T k ((T 0)^[m] y)) (T 0 ((T 0)^[m] y)) < θ := by
        filter_upwards [(Metric.tendsto_nhds.mp (hpw ((T 0)^[m] y))) θ hθ] with k hk
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.isSemimetric.nonneg _ _)] at hk
      filter_upwards [h1, h2] with k hk1 hk2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.isSemimetric.nonneg _ _)]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hk1' : d (T k ((T k)^[m] y)) (T k ((T 0)^[m] y)) < θ := by
        have hle := (hT k).dist_le ((T k)^[m] y) ((T 0)^[m] y)
        have hφ_le := hφ.apply_le_self (hd.isSemimetric.nonneg ((T k)^[m] y) ((T 0)^[m] y))
        exact (hle.trans hφ_le).trans_lt hk1
      exact htri _ _ _ hk1' hk2
  have htend_d : Tendsto (fun k ↦ d (x k) (x 0)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₀, hδ₀, htri₀⟩ := hd.exists_lt hε
    obtain ⟨δ₁_raw, hδ₁_raw, htri₁⟩ := hd.exists_lt hδ₀
    let δ₁ : ℝ := min δ₁_raw δ₀
    have hδ₁ : 0 < δ₁ := lt_min hδ₁_raw hδ₀
    have htri₁' : ∀ a b c : X, d a b < δ₁ → d b c < δ₁ → d a c < δ₀ := fun a b c hab hbc ↦
      htri₁ a b c (hab.trans_le (min_le_left _ _)) (hbc.trans_le (min_le_left _ _))
    obtain ⟨m, hm_lt⟩ := ((hφ.tendsto_iterate_of_pos hδ₀).eventually (Iio_mem_nhds hδ₁)).exists
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      simp only [Function.iterate_zero_apply] at hm_lt
      exact (hm_lt.trans_le (min_le_right _ _)).false
    have hx₀_pw : Tendsto (fun k ↦ d ((T k)^[m] (x 0)) (x 0)) atTop (𝓝 0) := by
      have heq : (fun k ↦ d ((T k)^[m] (x 0)) (x 0)) =
          fun k ↦ d ((T k)^[m] (x 0)) ((T 0)^[m] (x 0)) := funext fun k ↦ by
        rw [(hx 0).iterate m]
      rw [heq]
      exact hpw_iter m (x 0)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hx₀_pw δ₁ hδ₁
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.isSemimetric.nonneg _ _)]
    have hk_base : d ((T k)^[m] (x 0)) (x 0) < δ₁ := by
      have h0 := hK k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.isSemimetric.nonneg _ _)] at h0
    have hjm : ∀ j : ℕ, d ((T k)^[j * m] (x 0)) (x 0) < δ₀ := fun j ↦ by
      induction j with
      | zero => simpa [hd.isSemimetric.self] using hδ₀
      | succ j ih =>
        have heq : (T k)^[(j + 1) * m] (x 0) = (T k)^[m] ((T k)^[j * m] (x 0)) := by
          rw [add_mul, one_mul, add_comm, Function.iterate_add_apply]
        rw [heq]
        have hstep : d ((T k)^[m] ((T k)^[j * m] (x 0))) ((T k)^[m] (x 0)) < δ₁ := by
          calc d ((T k)^[m] ((T k)^[j * m] (x 0))) ((T k)^[m] (x 0))
              ≤ (φ^[m]) (d ((T k)^[j * m] (x 0)) (x 0)) :=
                (hT k).iterate_dist_le hd.isSemimetric m _ _
            _ ≤ (φ^[m]) δ₀ :=
              hφ.monotoneOn_iterate m (hd.isSemimetric.nonneg _ _) hδ₀.le ih.le
            _ < δ₁ := hm_lt
        exact htri₁' _ _ _ hstep hk_base
    have hlim_k : Tendsto (fun n ↦ d ((T k)^[n] (x 0)) (x k)) atTop (𝓝 0) :=
      (hT k).tendsto_dist_iterate_of_isFixedPt hd.isSemimetric (hx k) (x 0)
    have hmul_tend : Tendsto (fun j : ℕ ↦ j * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦
        hj.trans (Nat.le_mul_of_pos_right j hm_pos)⟩
    obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp (hlim_k.comp hmul_tend) δ₀ hδ₀
    have hj0 := hj j le_rfl
    rw [Function.comp_def, Real.dist_eq, sub_zero, abs_of_nonneg (hd.isSemimetric.nonneg _ _),
      hd.isSemimetric.comm] at hj0
    exact htri₀ _ _ _ hj0 (hjm j)
  refine ⟨htend_d, (tendsto_semimetricTopology_iff hd).mpr ?_⟩
  simpa only [hd.isSemimetric.comm (x 0)] using htend_d

/-- **Bessenyei–Páles Stability Theorem (Theorem 13, unique fixed points)**: in a nonempty
complete regular semimetric space $(X, d)$, the canonical unique fixed points of a pointwise
convergent sequence $(T_k)$ of $\varphi$-contractions converge to the unique fixed point of $T_0$.
-/
theorem fixedPoint_tendsto_fixedPoint_of_tendsto_pointwise {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) [Nonempty X]
    {φ : ℝ → ℝ} (hφ : IsComparisonFunction φ)
    {T : ℕ → X → X} (hT : ∀ k : ℕ, IsSemimetricPhiContraction d φ (T k))
    (hpw : ∀ y : X, Tendsto (fun k ↦ d (T k y) (T 0 y)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ d ((hT k).fixedPoint hd hcomp) ((hT 0).fixedPoint hd hcomp)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (hT k).fixedPoint hd hcomp) atTop
        (@nhds X (semimetricTopology d) ((hT 0).fixedPoint hd hcomp)) :=
  tendsto_fixedPoint_of_tendsto_pointwise hd hφ hT hpw
    (fun k ↦ (hT k).isFixedPt_fixedPoint hd hcomp)

end Stability

end Papers.arxiv_2111_15553
