module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov and S. S. Xudayarov,
   "Quadratic non-stochastic operators: Examples of splitted chaos", arXiv:2106.15958 (v1),
   https://arxiv.org/abs/2106.15958. Original paper copyright (c) 2021 U. A. Rozikov and
   S. S. Xudayarov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Topological.DevaneyChaos
public import Papers.arxiv_2106_15958.SimplexOperators

/-!
# Section 1 Chaos Bridge and Section 3 One-Dimensional Quadratic Non-Stochastic Operators

This module formalizes the Section 1 Devaney-chaos bridge for quadratic operators on the standard
simplex and the full Section 3 theory of one-dimensional quadratic non-stochastic operators (QnSOs)
on $S^1$ (`simplexSet 2`) from Rozikov and Xudayarov (*Quadratic non-stochastic operators:
Examples of splitted chaos*, `arXiv:2106.15958v1`), together with the logistic-map dynamical
profile (Remark 1 / Remark `\label{ma}` and Remark 3):

1. **Section 1 chaos bridge**: general obstructions to topological transitivity and Devaney chaos
   from open sets trapped in disjoint forward-invariant sets, Banks–Brooks–Cairns–Davis–Stacey
   characterization of `IsMetricDevaneyChaoticOn` for `quadOp` on infinite invariant
   subsets, and proof that every cubic matrix with unit slice sums fails global transitivity and
   Devaney chaos on the ambient space $\mathbb{R}^m$.
2. **Section 3 one-dimensional QnSOs**: the cubic matrix `oneDimCubic a b c` for Eq.
   `\label{V1}`, exact characterization of simplex preservation and `IsQuadNonStochasticOp`,
   the $a = c = 1$ slice `b ∈ [-1, 0)`, coordinate homeomorphisms
   `simplexTwoHomeomorphIccFst` and `simplexTwoHomeomorphIccSnd`, and topological
   conjugacy onto `oneDimReducedMap` and `logisticMap (2 * (1 - b))`.
3. **Logistic-map dynamical profile**: fixed points, explicit minimal-period-$2$ points for
   $\mu > 3$, elementary proof of global interior convergence to $1 - 1 / \mu$ for
   $\mu \in (2, 3]$ (with boundary orbits at $\{0, 1\}$ converging to $0$), Devaney and Li–Yorke
   chaos at $b = -1$ ($\mu = 4$), and the period-$3$ window at $\mu = 479/125$ ($b = -229/250$),
   establishing Li–Yorke chaos alongside failure of topological transitivity and Devaney chaos.

All declarations in this module live in `namespace Papers.arxiv_2106_15958`.

## Main declarations

- `not_isTopologicallyTransitive_of_open_disjoint_invariant`,
  `not_isDevaneyChaoticOn_of_open_disjoint`,
  `isDevaneyChaoticOn_quadOp_iff_of_infinite`,
  `quadOp_sum_eq_sum_sq`,
  `not_isTopologicallyTransitive_quadOp_of_sum_eq_one`,
  `not_isDevaneyChaotic_quadOp_of_sum_eq_one`: Section 1 Devaney chaos bridges and global
  non-transitivity on $\mathbb{R}^m$.
- `oneDimCubic`, `isSymmetricCubic_oneDimCubic`,
  `mapsTo_quadOp_oneDimCubic_iff`, `isQuadNonStochasticOp_oneDimCubic_iff`,
  `isQuadNonStochasticOp_oneDimCubic_one_one_iff`,
  `oneDimReducedMap`, `simplexTwoHomeomorphIccFst`,
  `simplexTwoHomeomorphIccSnd`, `isTopologicalConjugacy_oneDimCubic_reduced`,
  `isTopologicalConjugacy_oneDimCubic_one_one_logistic`,
  `quadOp_oneDimCubic_one_one_iterate_eq`,
  `oneDimCubic_remark3_coord_counterexample`: Section 3 QnSOs, conjugacies, and Remark 3
  coordinate repair.
- `isFixedPt_logisticMap_iff`, `logisticPeriodTwoPtPlus`,
  `logisticPeriodTwoPtMinus`, `minimalPeriod_logisticPeriodTwoPtPlus`,
  `minimalPeriod_logisticPeriodTwoPtMinus`,
  `isFixedPt_quadOp_oneDimCubic_one_one_iff`,
  `minimalPeriod_two_quadOp_oneDimCubic`,
  `tendsto_logisticMap_iterate_of_mem_Ioc`,
  `tendsto_quadOp_oneDimCubic_of_mem_Ico`,
  `isDevaneyChaoticOn_quadOp_oneDimCubic_neg_one`,
  `not_isDevaneyChaoticOn_logisticMap_479_125`,
  `not_isDevaneyChaoticOn_quadOp_oneDimCubic_neg_229_250`,
  `exists_mem_Icc_minimalPeriod_three_logisticMap_479_125`,
  `isLiYorkeChaoticOn_logisticMap_479_125`,
  `isLiYorkeChaoticOn_quadOp_oneDimCubic_neg_229_250`: logistic-map and $S^1$
  fixed/period-$2$ orbits, convergence for $\mu \in (2, 3]$, Devaney chaos at $b = -1$, and
  period-$3$ window at $\mu = 479/125$.

## Source correspondence

- `RX-nsQSO.tex` (Section 1, lines 201–225):
  `not_isTopologicallyTransitive_of_open_disjoint_invariant`,
  `not_isDevaneyChaoticOn_of_open_disjoint`,
  `isDevaneyChaoticOn_quadOp_iff_of_infinite`,
  `quadOp_sum_eq_sum_sq`,
  `not_isTopologicallyTransitive_quadOp_of_sum_eq_one`,
  `not_isDevaneyChaotic_quadOp_of_sum_eq_one`.
- `RX-nsQSO.tex` (Section 3, lines 429–498):
  `oneDimCubic`, `mapsTo_quadOp_oneDimCubic_iff`,
  `isQuadNonStochasticOp_oneDimCubic_iff`,
  `isQuadNonStochasticOp_oneDimCubic_one_one_iff`,
  `oneDimReducedMap`, `simplexTwoHomeomorphIccFst`,
  `simplexTwoHomeomorphIccSnd`, `isTopologicalConjugacy_oneDimCubic_reduced`,
  `isTopologicalConjugacy_oneDimCubic_one_one_logistic`,
  `isFixedPt_logisticMap_iff`, `logisticPeriodTwoPtPlus`,
  `logisticPeriodTwoPtMinus`, `minimalPeriod_logisticPeriodTwoPtPlus`,
  `minimalPeriod_logisticPeriodTwoPtMinus`,
  `tendsto_logisticMap_iterate_of_mem_Ioc`,
  `isDevaneyChaoticOn_quadOp_oneDimCubic_neg_one`,
  `not_isDevaneyChaoticOn_quadOp_oneDimCubic_neg_229_250`,
  `isLiYorkeChaoticOn_quadOp_oneDimCubic_neg_229_250`.

## Formalization Notes

- **Section 3, Remark 3 (lines 495–496 of `RX-nsQSO.tex`, `arXiv:2106.15958v1`)**: The compiled
  text states that for an arbitrary initial point $(x_0, 1 - x_0) \in S^1$, the trajectory of
  (\ref{Va}) has the form $(x_n, 1 - x_n)$ where $x_n$ satisfies the logistic recurrence
  $x_{n+1} = 2(1 - b) x_n (1 - x_n)$ (\ref{tr}). In fact, as the paper itself derives on lines
  453–454, it is the *second* coordinate $y_n = 1 - x_n$ that satisfies $y_{n+1} = 2(1 - b) y_n
  (1 - y_n)$, while the first coordinate satisfies $x_{n+1} = 1 - 2(1 - b) x_n (1 - x_n)$.
  At $(x_0, y_0) = (0, 1) \in S^1$, (\ref{Va}) sends $(0, 1) \mapsto (1, 0)$, whereas
  $(g(0), 1 - g(0)) = (0, 1)$ (`oneDimCubic_remark3_coord_counterexample`). The repaired
  trajectory formula is proved in `quadOp_oneDimCubic_one_one_iterate_eq` and
  `isTopologicalConjugacy_oneDimCubic_one_one_logistic`.
- **Section 3, Remark 3 (lines 496–498) & Section 4.1, Remark 4**: Notice also that on
  $[-1, -0.784975)$, parameters inside periodic windows such as $b = -229/250$
  ($\mu = 479/125 = 3.832$) exhibit a stable period-$3$ orbit and Li–Yorke chaos
  (`isLiYorkeChaoticOn_logisticMap_479_125`), while failing topological transitivity and
  Devaney chaos on all of $S^1$
  (`not_isDevaneyChaoticOn_quadOp_oneDimCubic_neg_229_250`).
-/

@[expose] public section

namespace Papers.arxiv_2106_15958

open Dynamics

open Filter Function Set

section SectionOneChaosBridge

/-- General obstruction to topological transitivity: if a nonempty open set $U$ is contained in a
forward-invariant set $I$ that is disjoint from a nonempty open set $V$, then $f$ is not
topologically transitive. -/
theorem not_isTopologicallyTransitive_of_open_disjoint_invariant {X : Type*} [TopologicalSpace X]
    {f : X → X} {U V I : Set X}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hUI : U ⊆ I) (hI_maps : Set.MapsTo f I I) (hdisj : Disjoint I V) :
    ¬ IsTopologicallyTransitive f := by
  intro ht
  obtain ⟨n, _, ⟨x, hxU, rfl⟩, hxV⟩ :=
    isTopologicallyTransitive_iff.mp ht U V hU_open hU_ne hV_open hV_ne
  exact Disjoint.notMem_of_mem_left hdisj ((hI_maps.iterate n) (hUI hxU)) hxV

/-- Obstruction to topological transitivity and Devaney chaos on a forward-invariant subset
$A \subseteq X$ of a metric space whenever a nonempty relatively open set $U \subseteq A$ stays
inside a forward-invariant set $I \subseteq A$ disjoint from a nonempty relatively open set
$V \subseteq A$. -/
theorem not_isDevaneyChaoticOn_of_open_disjoint {X : Type*} [MetricSpace X]
    {f : X → X} {A : Set X} (hA : Set.MapsTo f A A) {U V I : Set ↥A}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hUI : U ⊆ I) (hI_maps : Set.MapsTo (hA.restrict f A A) I I) (hdisj : Disjoint I V) :
    ¬ IsMetricDevaneyChaoticOn f A := by
  intro hdev
  have htrans := ((isMetricDevaneyChaoticOn_iff_of_mapsTo hA).mp hdev).isTopologicallyTransitive
  exact not_isTopologicallyTransitive_of_open_disjoint_invariant
    hU_open hU_ne hV_open hV_ne hUI hI_maps hdisj htrans

/-- **Banks–Brooks–Cairns–Davis–Stacey characterization on quadratic operators**: on any infinite
forward-invariant subset $A \subseteq \mathbb{R}^m$ (in particular $A \subseteq S^{m-1}$),
`quadOp P` is Devaney chaotic on $A$ if and only if the restriction of `quadOp P` to $A$ is
topologically transitive and has dense periodic points. -/
theorem isDevaneyChaoticOn_quadOp_iff_of_infinite {m : ℕ} (P : Fin m → Fin m → Fin m → ℝ)
    {A : Set (Fin m → ℝ)} (hA_inf : A.Infinite) (hA : Set.MapsTo (quadOp P) A A) :
    IsMetricDevaneyChaoticOn (quadOp P) A ↔
      IsTopologicallyTransitive (hA.restrict (quadOp P) A A) ∧
        Dense (Function.periodicPts (hA.restrict (quadOp P) A A)) := by
  have : Infinite ↥A := Set.infinite_coe_iff.mpr hA_inf
  rw [isMetricDevaneyChaoticOn_iff_of_mapsTo hA, isMetricDevaneyChaotic_iff_of_infinite]
  exact and_iff_right ((continuous_quadOp P).restrict hA)

/-- Coordinate-sum identity for `quadOp`: if every slice
$\sum_k P_{ij,k} = 1$, then for
all $x \in \mathbb{R}^m$, $\sum_k (V x)_k = (\sum_i x_i)^2$. -/
theorem quadOp_sum_eq_sum_sq {m : ℕ} {P : Fin m → Fin m → Fin m → ℝ}
    (hsum : ∀ i j : Fin m, ∑ k : Fin m, P i j k = 1) (x : Fin m → ℝ) :
    ∑ k : Fin m, quadOp P x k = (∑ i : Fin m, x i) ^ 2 := by
  calc
    ∑ k : Fin m, quadOp P x k
      = ∑ i : Fin m, ∑ j : Fin m, (∑ k : Fin m, P i j k) * x i * x j := by
        simp only [quadOp_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ i : Fin m, ∑ j : Fin m, x i * x j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsum i j, one_mul]
    _ = (∑ i : Fin m, x i) * ∑ j : Fin m, x j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i : Fin m, x i) ^ 2 := (sq _).symm

/-- Any cubic matrix $P$ with unit slice sums ($\sum_k P_{ij,k} = 1$, $m \ge 1$) fails to be
globally topologically transitive on $\mathbb{R}^m$, because $\{x \mid |\sum_i x_i| < 1/2\}$ is
nonempty, open, and forward-invariant under `quadOp P`, and disjoint from
$\{x \mid 1 < \sum_i x_i\}$. -/
theorem not_isTopologicallyTransitive_quadOp_of_sum_eq_one {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m → Fin m → ℝ} (hsum : ∀ i j : Fin m, ∑ k : Fin m, P i j k = 1) :
    ¬ IsTopologicallyTransitive (quadOp P) := by
  let S : (Fin m → ℝ) → ℝ := fun x ↦ ∑ i : Fin m, x i
  have hS_cont : Continuous S := by dsimp only [S]; fun_prop
  let U : Set (Fin m → ℝ) := {x | |S x| < 1 / 2}
  let V : Set (Fin m → ℝ) := {x | 1 < S x}
  have hU_open : IsOpen U := isOpen_lt hS_cont.abs continuous_const
  have hV_open : IsOpen V := isOpen_lt continuous_const hS_cont
  have hU_ne : U.Nonempty := ⟨0, by simp [U, S]⟩
  have hV_ne : V.Nonempty := by
    refine ⟨Pi.single ⟨0, hm⟩ 2, ?_⟩
    simp [V, S]
  have hU_maps : Set.MapsTo (quadOp P) U U := by
    intro x hx
    simp only [U, Set.mem_ofPred_eq, S] at hx ⊢
    rw [quadOp_sum_eq_sum_sq hsum x, abs_pow]
    nlinarith [abs_nonneg (∑ i : Fin m, x i)]
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    simp only [U, V, Set.mem_ofPred_eq] at hxU hxV
    linarith [le_abs_self (S x)]
  exact not_isTopologicallyTransitive_of_open_disjoint_invariant
    hU_open hU_ne hV_open hV_ne Subset.rfl hU_maps hdisj

/-- Any cubic matrix $P$ with unit slice sums ($m \ge 1$) fails global Devaney chaos on
$\mathbb{R}^m$; Devaney chaos for `quadOp P` must be restricted to invariant subsets such as
$S^{m-1}$ or invariant leaves thereof. -/
theorem not_isDevaneyChaotic_quadOp_of_sum_eq_one {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m → Fin m → ℝ} (hsum : ∀ i j : Fin m, ∑ k : Fin m, P i j k = 1) :
    ¬ IsMetricDevaneyChaotic (quadOp P) :=
  fun hd ↦ not_isTopologicallyTransitive_quadOp_of_sum_eq_one hm hsum hd.isTopologicallyTransitive

end SectionOneChaosBridge

section OneDimQnSO

/-- Cubic matrix $P(a, b, c)$ on `Fin 2` defining a general symmetric quadratic operator on $S^1$:
$P_{00,0} = a$, $P_{01,0} = P_{10,0} = b$, $P_{11,0} = c$, and $P_{ij,1} = 1 - P_{ij,0}$. -/
def oneDimCubic (a b c : ℝ) (i j k : Fin 2) : ℝ :=
  let val := if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then c else b
  if k = 0 then val else 1 - val

/-- Definitional unfolding of `oneDimCubic`. -/
theorem oneDimCubic_def (a b c : ℝ) :
    oneDimCubic a b c = fun i j k : Fin 2 ↦
      let val := if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then c else b
      if k = 0 then val else 1 - val := rfl

/-- Entrywise evaluation of `oneDimCubic`. -/
@[simp, grind =]
theorem oneDimCubic_apply (a b c : ℝ) (i j k : Fin 2) :
    oneDimCubic a b c i j k =
      if k = 0 then (if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then c else b)
      else 1 - (if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then c else b) := rfl

/-- `oneDimCubic a b c` is symmetric in its first two indices. -/
theorem isSymmetricCubic_oneDimCubic (a b c : ℝ) : IsSymmetricCubic (oneDimCubic a b c) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- Every slice of `oneDimCubic a b c` sums to $1$. -/
theorem sum_oneDimCubic (a b c : ℝ) (i j : Fin 2) :
    ∑ k : Fin 2, oneDimCubic a b c i j k = 1 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- First coordinate of `quadOp (oneDimCubic a b c) x`: $a x_0^2 + 2 b x_0 x_1 + c x_1^2$. -/
theorem quadOp_oneDimCubic_apply_zero (a b c : ℝ) (x : Fin 2 → ℝ) :
    quadOp (oneDimCubic a b c) x 0 =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := by
  rw [quadOp_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, oneDimCubic_apply, ↓reduceIte,
    Fin.reduceEq, and_true, and_false]
  ring

/-- Second coordinate of `quadOp (oneDimCubic a b c) x`:
$(1 - a) x_0^2 + 2(1 - b) x_0 x_1 + (1 - c) x_1^2$. -/
theorem quadOp_oneDimCubic_apply_one (a b c : ℝ) (x : Fin 2 → ℝ) :
    quadOp (oneDimCubic a b c) x 1 =
      (1 - a) * x 0 ^ 2 + 2 * (1 - b) * x 0 * x 1 + (1 - c) * x 1 ^ 2 := by
  rw [quadOp_apply]
  simp only [Fin.sum_univ_two, Fin.isValue, oneDimCubic_apply, Fin.reduceEq, ↓reduceIte,
    and_true, and_false]
  ring

/-- Exact simplex-preservation criterion for `oneDimCubic a b c`:
$a, c \in [0, 1]$ and $-\sqrt{a c} \le b \le 1 + \sqrt{(1 - a)(1 - c)}$. -/
theorem mapsTo_quadOp_oneDimCubic_iff {a b c : ℝ} :
    Set.MapsTo (quadOp (oneDimCubic a b c)) (simplexSet 2) (simplexSet 2) ↔
      a ∈ Set.Icc 0 1 ∧ c ∈ Set.Icc 0 1 ∧
        b ∈ Set.Icc (-Real.sqrt (a * c)) (1 + Real.sqrt ((1 - a) * (1 - c))) := by
  constructor
  · intro hmaps
    obtain ⟨_, hdiag, hbound⟩ :=
      necessary_of_mapsTo_quadOp_simplexSet (isSymmetricCubic_oneDimCubic a b c) hmaps
    have ha : a ∈ Set.Icc 0 1 := by simpa using hdiag 0 0
    have hc : c ∈ Set.Icc 0 1 := by simpa using hdiag 1 0
    have hb : b ∈ Set.Icc (-Real.sqrt (a * c)) (1 + Real.sqrt ((1 - a) * (1 - c))) := by
      simpa using hbound 0 1 0
    exact ⟨ha, hc, hb⟩
  · rintro ⟨ha, hc, hb⟩ x hx
    have hsum : x 0 + x 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplexSet hx
    have hx1 : x 1 = 1 - x 0 := by linarith
    have hx0_mem : x 0 ∈ Set.Icc 0 1 :=
      ⟨nonneg_of_mem_simplexSet hx 0, le_one_of_mem_simplexSet hx 0⟩
    have hq0 : quadOp (oneDimCubic a b c) x 0 ∈ Set.Icc 0 1 := by
      rw [quadOp_oneDimCubic_apply_zero, hx1]
      exact (quad_mem_Icc_zero_one_iff.mpr ⟨ha, hc, hb⟩) (x 0) hx0_mem
    have hq1 : quadOp (oneDimCubic a b c) x 1 = 1 - quadOp (oneDimCubic a b c) x 0 := by
      rw [quadOp_oneDimCubic_apply_zero, quadOp_oneDimCubic_apply_one, hx1]
      ring
    rw [mem_simplexSet_iff]
    refine ⟨fun k ↦ ?_, by rw [Fin.sum_univ_two, hq1]; ring⟩
    fin_cases k
    · exact hq0.1
    · change 0 ≤ quadOp (oneDimCubic a b c) x 1
      rw [hq1]; exact sub_nonneg.mpr hq0.2

/-- Exact characterization of when `oneDimCubic a b c` is a quadratic
non-stochastic
operator (QnSO) on `simplexSet 2`. -/
theorem isQuadNonStochasticOp_oneDimCubic_iff {a b c : ℝ} :
    IsQuadNonStochasticOp (oneDimCubic a b c) ↔
      a ∈ Set.Icc 0 1 ∧ c ∈ Set.Icc 0 1 ∧
        b ∈ Set.Icc (-Real.sqrt (a * c)) (1 + Real.sqrt ((1 - a) * (1 - c))) ∧
        (b < 0 ∨ 1 < b) := by
  rw [isQuadNonStochasticOp_iff, mapsTo_quadOp_oneDimCubic_iff]
  refine ⟨fun ⟨_, hmaps, i, j, k, hij, hneg⟩ ↦ ⟨hmaps.1, hmaps.2.1, hmaps.2.2, ?_⟩,
    fun ⟨ha, hc, hb, hneg⟩ ↦ ⟨isSymmetricCubic_oneDimCubic a b c, ⟨ha, hc, hb⟩, ?_⟩⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · fin_cases k
      · left; simpa using hneg
      · right; simp only [oneDimCubic_apply] at hneg; norm_num at hneg; linarith
    · fin_cases k
      · left; simpa using hneg
      · right; simp only [oneDimCubic_apply] at hneg; norm_num at hneg; linarith
    · exact absurd rfl hij
  · rcases hneg with hb0 | hb1
    · exact ⟨0, 1, 0, by decide, by simpa using hb0⟩
    · refine ⟨0, 1, 1, by decide, ?_⟩
      simp only [oneDimCubic_apply, Fin.isValue]
      norm_num
      linarith

/-- Simplex preservation for the $a = c = 1$ slice `oneDimCubic 1 b 1`:
equivalent to
$b \in [-1, 1]$. -/
theorem mapsTo_quadOp_oneDimCubic_one_one_iff {b : ℝ} :
    Set.MapsTo (quadOp (oneDimCubic 1 b 1)) (simplexSet 2) (simplexSet 2) ↔
      b ∈ Set.Icc (-1) 1 := by
  rw [mapsTo_quadOp_oneDimCubic_iff]
  simp only [Set.mem_Icc, zero_le_one, le_refl, and_self, true_and, mul_one, Real.sqrt_one,
    sub_self, mul_zero, Real.sqrt_zero, add_zero]

/-- QnSO characterization for the $a = c = 1$ slice `oneDimCubic 1 b 1`:
`IsQuadNonStochasticOp (oneDimCubic 1 b 1)` holds if and only if $b \in [-1, 0)$. -/
theorem isQuadNonStochasticOp_oneDimCubic_one_one_iff {b : ℝ} :
    IsQuadNonStochasticOp (oneDimCubic 1 b 1) ↔ b ∈ Set.Ico (-1) 0 := by
  rw [isQuadNonStochasticOp_oneDimCubic_iff]
  simp only [Set.mem_Icc, Set.mem_Ico, zero_le_one, le_refl, and_self, true_and, mul_one,
    Real.sqrt_one, sub_self, mul_zero, Real.sqrt_zero, add_zero]
  constructor
  · rintro ⟨⟨hb1, hb2⟩, hlt | hgt⟩
    · exact ⟨hb1, hlt⟩
    · linarith
  · rintro ⟨hb1, hb0⟩
    exact ⟨⟨hb1, by linarith⟩, Or.inl hb0⟩

/-- Reduced $1$-D quadratic map $x \mapsto (a - 2b + c) x^2 + 2(b - c) x + c$ induced on $[0, 1]$
by the first coordinate of `quadOp (oneDimCubic a b c)`. -/
def oneDimReducedMap (a b c x : ℝ) : ℝ :=
  (a - 2 * b + c) * x ^ 2 + 2 * (b - c) * x + c

/-- Definitional unfolding of `oneDimReducedMap`. -/
theorem oneDimReducedMap_def (a b c : ℝ) :
    oneDimReducedMap a b c = fun x : ℝ ↦ (a - 2 * b + c) * x ^ 2 + 2 * (b - c) * x + c := rfl

/-- Pointwise evaluation of `oneDimReducedMap`. -/
@[simp, grind =]
theorem oneDimReducedMap_apply (a b c x : ℝ) :
    oneDimReducedMap a b c x = (a - 2 * b + c) * x ^ 2 + 2 * (b - c) * x + c := rfl

/-- Continuity of `oneDimReducedMap a b c`. -/
@[continuity, fun_prop]
theorem continuous_oneDimReducedMap (a b c : ℝ) : Continuous (oneDimReducedMap a b c) := by
  rw [oneDimReducedMap_def]
  fun_prop

/-- First-coordinate homeomorphism $\uparrow S^1 \simeq_t [0, 1]$ sending $(x_0, x_1)$ to $x_0$
and $\alpha \in [0, 1]$ to $(\alpha, 1 - \alpha)$. -/
noncomputable def simplexTwoHomeomorphIccFst : ↥(simplexSet 2) ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun x := ⟨x.1 0, nonneg_of_mem_simplexSet x.2 0, le_one_of_mem_simplexSet x.2 0⟩
  invFun α :=
    ⟨![α.1, 1 - α.1], mem_simplexSet_iff.mpr ⟨fun i ↦ by
      fin_cases i
      · exact α.2.1
      · exact sub_nonneg.mpr α.2.2, by simp [Fin.sum_univ_two]⟩⟩
  left_inv x := Subtype.ext <| by
    ext i
    have hsum : x.1 0 + x.1 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplexSet x.2
    fin_cases i
    · rfl
    · dsimp
      linarith
  right_inv α := Subtype.ext rfl
  continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact continuous_subtype_val
    · exact continuous_const.sub continuous_subtype_val

/-- Definitional unfolding of `simplexTwoHomeomorphIccFst`. -/
theorem simplexTwoHomeomorphIccFst_def (x : ↥(simplexSet 2)) :
    (simplexTwoHomeomorphIccFst x : ℝ) = x.1 0 := rfl

/-- Coercion of `simplexTwoHomeomorphIccFst x` to $\mathbb{R}$. -/
@[simp, grind =]
theorem coe_simplexTwoHomeomorphIccFst_apply (x : ↥(simplexSet 2)) :
    (simplexTwoHomeomorphIccFst x : ℝ) = x.1 0 := rfl

/-- Inverse formula for `simplexTwoHomeomorphIccFst`. -/
@[simp, grind =]
theorem coe_simplexTwoHomeomorphIccFst_symm_apply (α : Set.Icc (0 : ℝ) 1) :
    (simplexTwoHomeomorphIccFst.symm α : Fin 2 → ℝ) = ![α.1, 1 - α.1] := rfl

/-- Second-coordinate homeomorphism $\uparrow S^1 \simeq_t [0, 1]$ sending $(x_0, x_1)$ to $x_1$
and $y \in [0, 1]$ to $(1 - y, y)$. -/
noncomputable def simplexTwoHomeomorphIccSnd : ↥(simplexSet 2) ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun x := ⟨x.1 1, nonneg_of_mem_simplexSet x.2 1, le_one_of_mem_simplexSet x.2 1⟩
  invFun y :=
    ⟨![1 - y.1, y.1], mem_simplexSet_iff.mpr ⟨fun i ↦ by
      fin_cases i
      · exact sub_nonneg.mpr y.2.2
      · exact y.2.1, by simp [Fin.sum_univ_two]⟩⟩
  left_inv x := Subtype.ext <| by
    ext i
    have hsum : x.1 0 + x.1 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplexSet x.2
    fin_cases i
    · dsimp
      linarith
    · rfl
  right_inv y := Subtype.ext rfl
  continuous_toFun := ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val

/-- Definitional unfolding of `simplexTwoHomeomorphIccSnd`. -/
theorem simplexTwoHomeomorphIccSnd_def (x : ↥(simplexSet 2)) :
    (simplexTwoHomeomorphIccSnd x : ℝ) = x.1 1 := rfl

/-- Coercion of `simplexTwoHomeomorphIccSnd x` to $\mathbb{R}$. -/
@[simp, grind =]
theorem coe_simplexTwoHomeomorphIccSnd_apply (x : ↥(simplexSet 2)) :
    (simplexTwoHomeomorphIccSnd x : ℝ) = x.1 1 := rfl

/-- Inverse formula for `simplexTwoHomeomorphIccSnd`. -/
@[simp, grind =]
theorem coe_simplexTwoHomeomorphIccSnd_symm_apply (y : Set.Icc (0 : ℝ) 1) :
    (simplexTwoHomeomorphIccSnd.symm y : Fin 2 → ℝ) = ![1 - y.1, y.1] := rfl

/-- Identity connecting `quadOp (oneDimCubic a b c) x 0` to `oneDimReducedMap a b c (x 0)` on
`simplexSet 2`. -/
theorem quadOp_oneDimCubic_apply_zero_of_mem {a b c : ℝ} {x : Fin 2 → ℝ}
    (hx : x ∈ simplexSet 2) :
    quadOp (oneDimCubic a b c) x 0 = oneDimReducedMap a b c (x 0) := by
  have hx1 : x 1 = 1 - x 0 := by
    have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplexSet hx
    linarith
  rw [quadOp_oneDimCubic_apply_zero, oneDimReducedMap_apply, hx1]
  ring

/-- Exact characterization of $[0, 1]$-invariance for
`oneDimReducedMap a b c`. -/
theorem mapsTo_oneDimReducedMap_Icc_iff {a b c : ℝ} :
    Set.MapsTo (oneDimReducedMap a b c) (Set.Icc 0 1) (Set.Icc 0 1) ↔
      a ∈ Set.Icc 0 1 ∧ c ∈ Set.Icc 0 1 ∧
        b ∈ Set.Icc (-Real.sqrt (a * c)) (1 + Real.sqrt ((1 - a) * (1 - c))) := by
  rw [← quad_mem_Icc_zero_one_iff]
  refine forall₂_congr fun α _ ↦ ?_
  rw [oneDimReducedMap_apply]
  have hid : a * α ^ 2 + 2 * b * α * (1 - α) + c * (1 - α) ^ 2 =
      (a - 2 * b + c) * α ^ 2 + 2 * (b - c) * α + c := by ring
  rw [hid]

/-- Topological conjugacy between `quadOp (oneDimCubic a b c)` on `simplexSet 2` and
`oneDimReducedMap a b c` on `[0, 1]` via the first coordinate `simplexTwoHomeomorphIccFst`. -/
theorem isTopologicalConjugacy_oneDimCubic_reduced {a b c : ℝ}
    (hmaps : Set.MapsTo (quadOp (oneDimCubic a b c)) (simplexSet 2) (simplexSet 2))
    (hred : Set.MapsTo (oneDimReducedMap a b c) (Set.Icc 0 1) (Set.Icc 0 1)) :
    simplexTwoHomeomorphIccFst.IsTopologicalConjugacy
      (hmaps.restrict (quadOp (oneDimCubic a b c)) (simplexSet 2) (simplexSet 2))
      (hred.restrict (oneDimReducedMap a b c) (Set.Icc 0 1) (Set.Icc 0 1)) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  ext1
  exact quadOp_oneDimCubic_apply_zero_of_mem x.2

/-- Second-coordinate formula for `quadOp (oneDimCubic 1 b 1)` on `simplexSet 2`:
$(V x)_1 = L_{2(1 - b)}(x_1)$. -/
theorem quadOp_oneDimCubic_one_one_apply_one_of_mem {b : ℝ} {x : Fin 2 → ℝ}
    (hx : x ∈ simplexSet 2) :
    quadOp (oneDimCubic 1 b 1) x 1 = logisticMap (2 * (1 - b)) (x 1) := by
  have hx0 : x 0 = 1 - x 1 := by
    have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplexSet hx
    linarith
  rw [quadOp_oneDimCubic_apply_one, logisticMap_apply, hx0]
  ring

/-- First-coordinate formula for `quadOp (oneDimCubic 1 b 1)` on `simplexSet 2`:
$(V x)_0 = 1 - L_{2(1 - b)}(x_0)$. -/
theorem quadOp_oneDimCubic_one_one_apply_zero_of_mem {b : ℝ} {x : Fin 2 → ℝ}
    (hx : x ∈ simplexSet 2) :
    quadOp (oneDimCubic 1 b 1) x 0 = 1 - logisticMap (2 * (1 - b)) (x 0) := by
  have hx1 : x 1 = 1 - x 0 := by
    have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplexSet hx
    linarith
  rw [quadOp_oneDimCubic_apply_zero, logisticMap_apply, hx1]
  ring

/-- Exact topological conjugacy between `quadOp (oneDimCubic 1 b 1)` on `simplexSet 2` and
`logisticMap (2 * (1 - b))` on `[0, 1]` via the second coordinate `simplexTwoHomeomorphIccSnd`. -/
theorem isTopologicalConjugacy_oneDimCubic_one_one_logistic {b : ℝ}
    (hmaps : Set.MapsTo (quadOp (oneDimCubic 1 b 1)) (simplexSet 2) (simplexSet 2))
    (hlog : Set.MapsTo (logisticMap (2 * (1 - b))) (Set.Icc 0 1) (Set.Icc 0 1)) :
    simplexTwoHomeomorphIccSnd.IsTopologicalConjugacy
      (hmaps.restrict (quadOp (oneDimCubic 1 b 1)) (simplexSet 2) (simplexSet 2))
      (hlog.restrict (logisticMap (2 * (1 - b))) (Set.Icc 0 1) (Set.Icc 0 1)) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  ext1
  exact quadOp_oneDimCubic_one_one_apply_one_of_mem x.2

/-- Exact trajectory formula for `quadOp (oneDimCubic 1 b 1)` starting at `![1 - y₀, y₀]`:
for every $n \in \mathbb{N}$, $V^n(1 - y_0, y_0) = (1 - g^n(y_0), g^n(y_0))$ where
$g = L_{2(1 - b)}$. -/
theorem quadOp_oneDimCubic_one_one_iterate_eq (b y₀ : ℝ) (n : ℕ) :
    (quadOp (oneDimCubic 1 b 1))^[n] ![1 - y₀, y₀] =
      ![1 - (logisticMap (2 * (1 - b)))^[n] y₀, (logisticMap (2 * (1 - b)))^[n] y₀] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    ext i
    fin_cases i
    · simp [logisticMap_apply]; ring
    · simp [logisticMap_apply]; ring

/-- Evaluating `quadOp (oneDimCubic 1 b 1)` at $(0, 1) \in S^1$ yields $(1, 0)$, whereas
$(L_{2(1-b)}(0), 1 - L_{2(1-b)}(0)) = (0, 1)$, showing that the second coordinate $y_n$ (rather
than the first coordinate $x_n$) evolves by the logistic recurrence `logisticMap (2 * (1 - b))`. -/
theorem oneDimCubic_remark3_coord_counterexample (b : ℝ) :
    ![(0 : ℝ), 1] ∈ simplexSet 2 ∧
      quadOp (oneDimCubic 1 b 1) ![0, 1] ≠
        ![logisticMap (2 * (1 - b)) 0, 1 - logisticMap (2 * (1 - b)) 0] := by
  refine ⟨mem_simplexSet_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_two]⟩, ?_⟩
  intro h
  have h0 := congrFun h 0
  simp at h0

end OneDimQnSO

section LogisticMapProfile

/-- $0$ is a fixed point of `logisticMap μ` for every $\mu \in \mathbb{R}$. -/
theorem isFixedPt_logisticMap_zero (μ : ℝ) : Function.IsFixedPt (logisticMap μ) 0 := by
  rw [Function.IsFixedPt, logisticMap_zero]

/-- $1 - 1/\mu$ is a fixed point of `logisticMap μ` for every $\mu \ne 0$. -/
theorem isFixedPt_logisticMap_one_sub_inv {μ : ℝ} (hμ : μ ≠ 0) :
    Function.IsFixedPt (logisticMap μ) (1 - 1 / μ) := by
  rw [Function.IsFixedPt, logisticMap_apply]
  field_simp
  ring

/-- Complete characterization of fixed points of `logisticMap μ` for $\mu \ne 0$:
$\mathrm{Fix}(L_\mu) = \{0, 1 - 1/\mu\}$. -/
theorem isFixedPt_logisticMap_iff {μ y : ℝ} (hμ : μ ≠ 0) :
    Function.IsFixedPt (logisticMap μ) y ↔ y = 0 ∨ y = 1 - 1 / μ := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · rw [Function.IsFixedPt, logisticMap_apply] at hy
    have hfac : y * (μ * y - (μ - 1)) = 0 := by linear_combination -hy
    rcases mul_eq_zero.mp hfac with rfl | hlin
    · exact Or.inl rfl
    · right
      field_simp
      linarith
  · rintro (rfl | rfl)
    · exact isFixedPt_logisticMap_zero μ
    · exact isFixedPt_logisticMap_one_sub_inv hμ

/-- Larger period-$2$ point $y_+(\mu) = \frac{\mu + 1 + \sqrt{(\mu + 1)(\mu - 3)}}{2\mu}$ of
`logisticMap μ` for $\mu > 3$. -/
noncomputable def logisticPeriodTwoPtPlus (μ : ℝ) : ℝ :=
  ((μ + 1) + Real.sqrt ((μ + 1) * (μ - 3))) / (2 * μ)

/-- Definitional unfolding of `logisticPeriodTwoPtPlus`. -/
theorem logisticPeriodTwoPtPlus_def (μ : ℝ) :
    logisticPeriodTwoPtPlus μ = ((μ + 1) + Real.sqrt ((μ + 1) * (μ - 3))) / (2 * μ) := rfl

/-- Evaluation of `logisticPeriodTwoPtPlus`. -/
@[simp, grind =]
theorem logisticPeriodTwoPtPlus_apply (μ : ℝ) :
    logisticPeriodTwoPtPlus μ = ((μ + 1) + Real.sqrt ((μ + 1) * (μ - 3))) / (2 * μ) := rfl

/-- Smaller period-$2$ point $y_-(\mu) = \frac{\mu + 1 - \sqrt{(\mu + 1)(\mu - 3)}}{2\mu}$ of
`logisticMap μ` for $\mu > 3$. -/
noncomputable def logisticPeriodTwoPtMinus (μ : ℝ) : ℝ :=
  ((μ + 1) - Real.sqrt ((μ + 1) * (μ - 3))) / (2 * μ)

/-- Definitional unfolding of `logisticPeriodTwoPtMinus`. -/
theorem logisticPeriodTwoPtMinus_def (μ : ℝ) :
    logisticPeriodTwoPtMinus μ = ((μ + 1) - Real.sqrt ((μ + 1) * (μ - 3))) / (2 * μ) := rfl

/-- Evaluation of `logisticPeriodTwoPtMinus`. -/
@[simp, grind =]
theorem logisticPeriodTwoPtMinus_apply (μ : ℝ) :
    logisticPeriodTwoPtMinus μ = ((μ + 1) - Real.sqrt ((μ + 1) * (μ - 3))) / (2 * μ) := rfl

/-- Exact polynomial factorization of $L_\mu^{[2]}(y) - y$:
$L_\mu(L_\mu(y)) - y = -y (\mu y - (\mu - 1))(\mu^2 y^2 - \mu(\mu + 1) y + (\mu + 1))$. -/
theorem logisticMap_iterate_two_sub_eq (μ y : ℝ) :
    (logisticMap μ)^[2] y - y =
      -y * (μ * y - (μ - 1)) * (μ ^ 2 * y ^ 2 - μ * (μ + 1) * y + (μ + 1)) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    logisticMap_apply]
  ring

private lemma logisticPeriodTwoPt_sqrt_lt {μ : ℝ} (hμ : 3 < μ) :
    Real.sqrt ((μ + 1) * (μ - 3)) < μ - 1 := by
  have h1 : 0 < μ - 1 := by linarith
  rw [Real.sqrt_lt' h1]
  nlinarith

/-- For every $\mu > 3$, `logisticPeriodTwoPtPlus μ` lies strictly in $(0, 1)$. -/
theorem logisticPeriodTwoPtPlus_mem_Ioo {μ : ℝ} (hμ : 3 < μ) :
    logisticPeriodTwoPtPlus μ ∈ Set.Ioo 0 1 := by
  have hsq_nn : 0 ≤ Real.sqrt ((μ + 1) * (μ - 3)) := Real.sqrt_nonneg _
  have hsq_lt : Real.sqrt ((μ + 1) * (μ - 3)) < μ - 1 := logisticPeriodTwoPt_sqrt_lt hμ
  rw [logisticPeriodTwoPtPlus_apply, Set.mem_Ioo]
  refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For every $\mu > 3$, `logisticPeriodTwoPtPlus μ` lies in $[0, 1]$. -/
theorem logisticPeriodTwoPtPlus_mem_Icc {μ : ℝ} (hμ : 3 < μ) :
    logisticPeriodTwoPtPlus μ ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (logisticPeriodTwoPtPlus_mem_Ioo hμ)

/-- For every $\mu > 3$, `logisticPeriodTwoPtMinus μ` lies strictly in $(0, 1)$. -/
theorem logisticPeriodTwoPtMinus_mem_Ioo {μ : ℝ} (hμ : 3 < μ) :
    logisticPeriodTwoPtMinus μ ∈ Set.Ioo 0 1 := by
  have hsq_nn : 0 ≤ Real.sqrt ((μ + 1) * (μ - 3)) := Real.sqrt_nonneg _
  have hsq_lt : Real.sqrt ((μ + 1) * (μ - 3)) < μ - 1 := logisticPeriodTwoPt_sqrt_lt hμ
  rw [logisticPeriodTwoPtMinus_apply, Set.mem_Ioo]
  refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For every $\mu > 3$, `logisticPeriodTwoPtMinus μ` lies in $[0, 1]$. -/
theorem logisticPeriodTwoPtMinus_mem_Icc {μ : ℝ} (hμ : 3 < μ) :
    logisticPeriodTwoPtMinus μ ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (logisticPeriodTwoPtMinus_mem_Ioo hμ)

/-- For $\mu > 3$, `logisticPeriodTwoPtMinus μ < logisticPeriodTwoPtPlus μ`. -/
theorem logisticPeriodTwoPtMinus_lt_plus {μ : ℝ} (hμ : 3 < μ) :
    logisticPeriodTwoPtMinus μ < logisticPeriodTwoPtPlus μ := by
  have hpos : 0 < Real.sqrt ((μ + 1) * (μ - 3)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  rw [logisticPeriodTwoPtMinus_apply, logisticPeriodTwoPtPlus_apply]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

private lemma quad_period_two_eq_zero_plus {μ : ℝ} (hμ : 3 < μ) :
    μ ^ 2 * (logisticPeriodTwoPtPlus μ) ^ 2 - μ * (μ + 1) * logisticPeriodTwoPtPlus μ +
      (μ + 1) = 0 := by
  have hsq : Real.sqrt ((μ + 1) * (μ - 3)) ^ 2 = (μ + 1) * (μ - 3) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  rw [logisticPeriodTwoPtPlus_apply]
  have hμ0 : μ ≠ 0 := by linarith
  field_simp
  linear_combination hsq

private lemma quad_period_two_eq_zero_minus {μ : ℝ} (hμ : 3 < μ) :
    μ ^ 2 * (logisticPeriodTwoPtMinus μ) ^ 2 - μ * (μ + 1) * logisticPeriodTwoPtMinus μ +
      (μ + 1) = 0 := by
  have hsq : Real.sqrt ((μ + 1) * (μ - 3)) ^ 2 = (μ + 1) * (μ - 3) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  rw [logisticPeriodTwoPtMinus_apply]
  have hμ0 : μ ≠ 0 := by linarith
  field_simp
  linear_combination hsq

/-- `logisticMap μ` swaps `logisticPeriodTwoPtPlus μ` and `logisticPeriodTwoPtMinus μ` when
$\mu > 3$. -/
theorem logisticMap_logisticPeriodTwoPtPlus {μ : ℝ} (hμ : 3 < μ) :
    logisticMap μ (logisticPeriodTwoPtPlus μ) = logisticPeriodTwoPtMinus μ := by
  have hq := quad_period_two_eq_zero_plus hμ
  rw [logisticMap_apply, logisticPeriodTwoPtPlus_apply, logisticPeriodTwoPtMinus_apply]
  have hsq : Real.sqrt ((μ + 1) * (μ - 3)) ^ 2 = (μ + 1) * (μ - 3) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hμ0 : μ ≠ 0 := by linarith
  field_simp
  linear_combination -hsq

/-- `logisticMap μ` swaps `logisticPeriodTwoPtMinus μ` and `logisticPeriodTwoPtPlus μ` when
$\mu > 3$. -/
theorem logisticMap_logisticPeriodTwoPtMinus {μ : ℝ} (hμ : 3 < μ) :
    logisticMap μ (logisticPeriodTwoPtMinus μ) = logisticPeriodTwoPtPlus μ := by
  rw [logisticMap_apply, logisticPeriodTwoPtMinus_apply, logisticPeriodTwoPtPlus_apply]
  have hsq : Real.sqrt ((μ + 1) * (μ - 3)) ^ 2 = (μ + 1) * (μ - 3) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hμ0 : μ ≠ 0 := by linarith
  field_simp
  linear_combination -hsq

/-- For every $\mu > 3$, `logisticPeriodTwoPtPlus μ` has minimal period $2$ under
`logisticMap μ`. -/
theorem minimalPeriod_logisticPeriodTwoPtPlus {μ : ℝ} (hμ : 3 < μ) :
    Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtPlus μ) = 2 := by
  have hper2 : Function.IsPeriodicPt (logisticMap μ) 2 (logisticPeriodTwoPtPlus μ) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, logisticMap_logisticPeriodTwoPtPlus hμ,
      logisticMap_logisticPeriodTwoPtMinus hμ]
  have hnotfix : ¬ Function.IsFixedPt (logisticMap μ) (logisticPeriodTwoPtPlus μ) := by
    rw [Function.IsFixedPt, logisticMap_logisticPeriodTwoPtPlus hμ]
    exact (logisticPeriodTwoPtMinus_lt_plus hμ).ne
  have hdvd : Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtPlus μ) ∣ 2 :=
    hper2.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtPlus μ) :=
    hper2.minimalPeriod_pos (by decide)
  have hle : Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtPlus μ) ≤ 2 :=
    Nat.le_of_dvd (by decide) hdvd
  have hne1 : Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtPlus μ) ≠ 1 := by
    rwa [Ne, Function.minimalPeriod_eq_one_iff_isFixedPt]
  omega

/-- For every $\mu > 3$, `logisticPeriodTwoPtMinus μ` has minimal period $2$ under
`logisticMap μ`. -/
theorem minimalPeriod_logisticPeriodTwoPtMinus {μ : ℝ} (hμ : 3 < μ) :
    Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtMinus μ) = 2 := by
  have hper2 : Function.IsPeriodicPt (logisticMap μ) 2 (logisticPeriodTwoPtMinus μ) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, logisticMap_logisticPeriodTwoPtMinus hμ,
      logisticMap_logisticPeriodTwoPtPlus hμ]
  have hnotfix : ¬ Function.IsFixedPt (logisticMap μ) (logisticPeriodTwoPtMinus μ) := by
    rw [Function.IsFixedPt, logisticMap_logisticPeriodTwoPtMinus hμ]
    exact (logisticPeriodTwoPtMinus_lt_plus hμ).ne'
  have hdvd : Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtMinus μ) ∣ 2 :=
    hper2.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtMinus μ) :=
    hper2.minimalPeriod_pos (by decide)
  have hle : Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtMinus μ) ≤ 2 :=
    Nat.le_of_dvd (by decide) hdvd
  have hne1 : Function.minimalPeriod (logisticMap μ) (logisticPeriodTwoPtMinus μ) ≠ 1 := by
    rwa [Ne, Function.minimalPeriod_eq_one_iff_isFixedPt]
  omega

/-- Fixed-point characterization on `simplexSet 2` for `oneDimCubic 1 b 1` ($b < 1$, in particular
$b \in [-1, 0)$): fixed points in $S^1$ are $(1, 0)$ and
$\left(\frac{1}{2(1 - b)}, 1 - \frac{1}{2(1 - b)}\right)$. -/
theorem isFixedPt_quadOp_oneDimCubic_one_one_iff {b : ℝ} (hb : b < 1) {x : Fin 2 → ℝ}
    (hx : x ∈ simplexSet 2) :
    Function.IsFixedPt (quadOp (oneDimCubic 1 b 1)) x ↔
      x = ![1, 0] ∨ x = ![1 / (2 * (1 - b)), 1 - 1 / (2 * (1 - b))] := by
  have hsum : x 0 + x 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplexSet hx
  have hμ : (2 : ℝ) * (1 - b) ≠ 0 := by linarith
  have hfix_snd :
      Function.IsFixedPt (quadOp (oneDimCubic 1 b 1)) x ↔
        Function.IsFixedPt (logisticMap (2 * (1 - b))) (x 1) := by
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
    · have h1 := congrFun hf.eq 1
      rwa [quadOp_oneDimCubic_one_one_apply_one_of_mem hx] at h1
    · rw [Function.IsFixedPt]
      ext i
      fin_cases i
      · change quadOp (oneDimCubic 1 b 1) x 0 = x 0
        rw [quadOp_oneDimCubic_one_one_apply_zero_of_mem hx]
        have hx0 : x 0 = 1 - x 1 := by linarith
        have h1 : logisticMap (2 * (1 - b)) (x 1) = x 1 := hf.eq
        have hl : logisticMap (2 * (1 - b)) (1 - x 1) = logisticMap (2 * (1 - b)) (x 1) := by
          simp only [logisticMap_apply]; ring
        rw [hx0, hl, h1]
      · change quadOp (oneDimCubic 1 b 1) x 1 = x 1
        rw [quadOp_oneDimCubic_one_one_apply_one_of_mem hx]
        exact hf.eq
  rw [hfix_snd, isFixedPt_logisticMap_iff hμ]
  constructor
  · rintro (hy0 | hy1)
    · left
      ext i; fin_cases i
      · dsimp; linarith
      · dsimp; exact hy0
    · right
      ext i; fin_cases i
      · dsimp; linarith
      · dsimp; exact hy1
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Explicit minimal-period-$2$ point on `simplexSet 2` for `quadOp (oneDimCubic 1 b 1)` whenever
$b < -1 / 2$ (so $\mu = 2(1 - b) > 3$). -/
theorem minimalPeriod_two_quadOp_oneDimCubic {b : ℝ} (hb : b < -1 / 2) :
    let y : ℝ := logisticPeriodTwoPtPlus (2 * (1 - b))
    ![1 - y, y] ∈ simplexSet 2 ∧
      Function.minimalPeriod (quadOp (oneDimCubic 1 b 1)) ![1 - y, y] = 2 := by
  have hμ : 3 < 2 * (1 - b) := by linarith
  let y : ℝ := logisticPeriodTwoPtPlus (2 * (1 - b))
  have hy_mem : y ∈ Set.Icc 0 1 := logisticPeriodTwoPtPlus_mem_Icc hμ
  refine ⟨mem_simplexSet_iff.mpr ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two]⟩, ?_⟩
  · fin_cases i
    · change 0 ≤ 1 - y; linarith [hy_mem.2]
    · change 0 ≤ y; exact hy_mem.1
  · change Function.minimalPeriod (quadOp (oneDimCubic 1 b 1)) ![1 - y, y] = 2
    have hper2 : Function.IsPeriodicPt (quadOp (oneDimCubic 1 b 1)) 2 ![1 - y, y] := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, quadOp_oneDimCubic_one_one_iterate_eq]
      have hy2 : (logisticMap (2 * (1 - b)))^[2] y = y := by
        rw [Function.iterate_succ_apply', Function.iterate_one,
          logisticMap_logisticPeriodTwoPtPlus hμ, logisticMap_logisticPeriodTwoPtMinus hμ]
      rw [hy2]
    have hnotfix : ¬ Function.IsFixedPt (quadOp (oneDimCubic 1 b 1)) ![1 - y, y] := by
      intro hfix
      have h1 := congrFun hfix.eq 1
      have hy1 : (quadOp (oneDimCubic 1 b 1))^[1] ![1 - y, y] 1 = y := by
        simpa [Function.iterate_one] using h1
      rw [quadOp_oneDimCubic_one_one_iterate_eq, Function.iterate_one] at hy1
      dsimp at hy1
      have hmin := minimalPeriod_logisticPeriodTwoPtPlus hμ
      have h1' : Function.minimalPeriod (logisticMap (2 * (1 - b)))
          (logisticPeriodTwoPtPlus (2 * (1 - b))) = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hy1
      omega
    have hdvd : Function.minimalPeriod (quadOp (oneDimCubic 1 b 1)) ![1 - y, y] ∣ 2 :=
      hper2.minimalPeriod_dvd
    have hpos : 0 < Function.minimalPeriod (quadOp (oneDimCubic 1 b 1)) ![1 - y, y] :=
      hper2.minimalPeriod_pos (by decide)
    have hle : Function.minimalPeriod (quadOp (oneDimCubic 1 b 1)) ![1 - y, y] ≤ 2 :=
      Nat.le_of_dvd (by decide) hdvd
    have hne1 : Function.minimalPeriod (quadOp (oneDimCubic 1 b 1)) ![1 - y, y] ≠ 1 := by
      rwa [Ne, Function.minimalPeriod_eq_one_iff_isFixedPt]
    omega

private lemma logisticMap_mem_Ioc_of_mem_Ioo {μ x : ℝ} (hμ0 : 0 < μ) (hx : x ∈ Set.Ioo 0 1) :
    logisticMap μ x ∈ Set.Ioc 0 (μ / 4) := by
  refine ⟨?_, ?_⟩
  · rw [logisticMap_apply]
    exact mul_pos (mul_pos hμ0 hx.1) (sub_pos.mpr hx.2)
  · rw [logisticMap_eq_vertex_form]
    nlinarith [sq_nonneg (x - 1 / 2)]

private lemma logisticMap_quarter_gt_half {μ : ℝ} (hμ2 : 2 < μ) (hμ3 : μ ≤ 3) :
    (1 / 2 : ℝ) < logisticMap μ (μ / 4) := by
  rw [logisticMap_apply]
  have h1 : 0 < μ - 2 := sub_pos.mpr hμ2
  have h2 : 0 < 5 - (μ - 1) ^ 2 := by nlinarith
  have hid : μ * (μ / 4) * (1 - μ / 4) - 1 / 2 =
      ((μ - 2) * (5 - (μ - 1) ^ 2)) / 16 := by ring
  linarith [div_pos (mul_pos h1 h2) (by norm_num : (0 : ℝ) < 16)]

private lemma logisticMap_iterate_eventually_mem_Icc {μ x₀ : ℝ} (hμ2 : 2 < μ)
    (hx₀ : x₀ ∈ Set.Ioo 0 1) :
    ∃ N : ℕ, (logisticMap μ)^[N] x₀ ∈ Set.Icc (1 / 2 : ℝ) (μ / 4) := by
  let y : ℝ := logisticMap μ x₀
  have hy_ioc : y ∈ Set.Ioc 0 (μ / 4) := logisticMap_mem_Ioc_of_mem_Ioo (by linarith) hx₀
  by_cases hy_half : 1 / 2 ≤ y
  · exact ⟨1, by rw [Function.iterate_one]; exact ⟨hy_half, hy_ioc.2⟩⟩
  · push Not at hy_half
    have hex_ge : ∃ k : ℕ, 1 / 2 ≤ (logisticMap μ)^[k] y := by
      by_contra hlt_all
      push Not at hlt_all
      have hgeom : ∀ k : ℕ, (μ / 2) ^ k * y ≤ (logisticMap μ)^[k] y := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
          have hprev : (logisticMap μ)^[k] y < 1 / 2 := hlt_all k
          have hpos_k : 0 < (logisticMap μ)^[k] y :=
            lt_of_lt_of_le (mul_pos (pow_pos (by linarith) k) hy_ioc.1) ih
          rw [logisticMap_apply]
          have h1m : 1 / 2 ≤ 1 - (logisticMap μ)^[k] y := by linarith
          have hμy : 0 ≤ μ * (logisticMap μ)^[k] y := (mul_pos (by linarith) hpos_k).le
          have hstep : (μ / 2) * (logisticMap μ)^[k] y ≤
              μ * (logisticMap μ)^[k] y * (1 - (logisticMap μ)^[k] y) := by
            calc
              (μ / 2) * (logisticMap μ)^[k] y = (μ * (logisticMap μ)^[k] y) * (1 / 2) := by ring
              _ ≤ (μ * (logisticMap μ)^[k] y) * (1 - (logisticMap μ)^[k] y) :=
                mul_le_mul_of_nonneg_left h1m hμy
          exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans hstep
      have hrate : 1 < μ / 2 := by linarith
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (2 * y)) hrate
      have hcontra := hgeom k
      have hy0 : 0 < y := hy_ioc.1
      have h1 : 1 / 2 < (μ / 2) ^ k * y := by
        calc
          (1 / 2 : ℝ) = (1 / (2 * y)) * y := by field_simp
          _ < (μ / 2) ^ k * y := mul_lt_mul_of_pos_right hk hy0
      linarith [hlt_all k]
    classical
    let k₀ : ℕ := Nat.find hex_ge
    have hk₀_spec : 1 / 2 ≤ (logisticMap μ)^[k₀] y := Nat.find_spec hex_ge
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, Function.iterate_zero_apply] at hk₀_spec
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
    have hm_lt : (logisticMap μ)^[m] y < 1 / 2 :=
      lt_of_not_ge (Nat.find_min hex_ge (by omega))
    have hsucc : (logisticMap μ)^[m + 1] y ≤ μ / 4 := by
      rw [Function.iterate_succ_apply', logisticMap_eq_vertex_form]
      nlinarith [sq_nonneg ((logisticMap μ)^[m] y - 1 / 2)]
    rw [hm_eq] at hk₀_spec
    refine ⟨m + 2, ?_⟩
    rw [show m + 2 = m + 1 + 1 from rfl, Function.iterate_succ_apply]
    exact ⟨hk₀_spec, hsucc⟩

private lemma logisticMap_iterate_two_sub_sign {μ x : ℝ} (hμ2 : 2 < μ) (hμ3 : μ ≤ 3)
    (hx_pos : 0 < x) :
    (x < 1 - 1 / μ → x < (logisticMap μ)^[2] x) ∧
      (1 - 1 / μ < x → (logisticMap μ)^[2] x < x) := by
  have hq : 0 < μ ^ 2 * x ^ 2 - μ * (μ + 1) * x + (μ + 1) ∨ x = 1 - 1 / μ := by
    have hcs : μ ^ 2 * x ^ 2 - μ * (μ + 1) * x + (μ + 1) =
        (μ * x - (μ + 1) / 2) ^ 2 + (μ + 1) * (3 - μ) / 4 := by ring
    rcases lt_or_eq_of_le hμ3 with hlt3 | rfl
    · left
      rw [hcs]
      have hpos : 0 < (μ + 1) * (3 - μ) / 4 := by positivity
      linarith [sq_nonneg (μ * x - (μ + 1) / 2)]
    · by_cases hx23 : x = 1 - 1 / 3
      · right; exact hx23
      · left
        have hfac : (3 : ℝ) ^ 2 * x ^ 2 - 3 * (3 + 1) * x + (3 + 1) = (3 * x - 2) ^ 2 := by ring
        rw [hfac]
        exact sq_pos_of_ne_zero (fun h ↦ hx23 (by linarith))
  have hid := logisticMap_iterate_two_sub_eq μ x
  have hfac_eq : μ * x - (μ - 1) = μ * (x - (1 - 1 / μ)) := by
    have hμ0 : μ ≠ 0 := by linarith
    field_simp
  rw [hfac_eq] at hid
  have hμx : 0 < μ * x := mul_pos (by linarith) hx_pos
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hq_pos : 0 < μ ^ 2 * x ^ 2 - μ * (μ + 1) * x + (μ + 1) :=
      hq.resolve_right hlt.ne
    have hneg : 0 < -x * (μ * (x - (1 - 1 / μ))) := by nlinarith
    linarith [mul_pos hneg hq_pos]
  · have hq_pos : 0 < μ ^ 2 * x ^ 2 - μ * (μ + 1) * x + (μ + 1) :=
      hq.resolve_right hgt.ne'
    have hneg : -x * (μ * (x - (1 - 1 / μ))) < 0 := by nlinarith
    linarith [mul_neg_of_neg_of_pos hneg hq_pos]

private lemma tendsto_logisticMap_iterate_of_mem_left_half {μ z : ℝ} (hμ2 : 2 < μ) (hμ3 : μ ≤ 3)
    (hz : z ∈ Set.Icc (1 / 2 : ℝ) (1 - 1 / μ)) :
    Filter.Tendsto (fun n : ℕ ↦ (logisticMap μ)^[n] z) Filter.atTop (nhds (1 - 1 / μ)) := by
  let p : ℝ := 1 - 1 / μ
  have hp_gt : (1 / 2 : ℝ) < p := by
    dsimp [p]
    rw [lt_sub_iff_add_lt, show (1 / 2 : ℝ) + 1 / μ = (μ + 2) / (2 * μ) by field_simp]
    rw [div_lt_one (by linarith)]
    linarith
  have hp_lt_q : p < μ / 4 := by
    dsimp [p]
    have hμ0 : μ ≠ 0 := by linarith
    have hid : μ / 4 - (1 - 1 / μ) = (μ - 2) ^ 2 / (4 * μ) := by field_simp; ring
    have hpos : 0 < (μ - 2) ^ 2 / (4 * μ) := div_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
    linarith
  have hq_ge : (1 / 2 : ℝ) ≤ μ / 4 := by linarith
  have hq_le1 : μ / 4 ≤ 1 := by linarith
  have hmaps_left : Set.MapsTo (logisticMap μ) (Set.Icc (1 / 2) p) (Set.Icc p (μ / 4)) := by
    intro w hw
    have hanti := antitoneOn_logisticMap_right (by linarith : (0 : ℝ) ≤ μ)
    have h1 : logisticMap μ p ≤ logisticMap μ w :=
      hanti ⟨by linarith [hw.1], hw.2.trans (hp_lt_q.le.trans hq_le1)⟩
        ⟨hp_gt.le, hp_lt_q.le.trans hq_le1⟩ hw.2
    have h2 : logisticMap μ w ≤ logisticMap μ (1 / 2) :=
      hanti ⟨le_rfl, by norm_num⟩ ⟨hw.1, hw.2.trans (hp_lt_q.le.trans hq_le1)⟩ hw.1
    rw [(isFixedPt_logisticMap_one_sub_inv (by linarith)).eq] at h1
    rw [logisticMap_half] at h2
    exact ⟨h1, h2⟩
  have hmaps_right : Set.MapsTo (logisticMap μ) (Set.Icc p (μ / 4)) (Set.Icc (1 / 2) p) := by
    intro w hw
    have hanti := antitoneOn_logisticMap_right (by linarith : (0 : ℝ) ≤ μ)
    have h1 : logisticMap μ (μ / 4) ≤ logisticMap μ w :=
      hanti ⟨hp_gt.le.trans hw.1, hw.2.trans hq_le1⟩ ⟨hq_ge, hq_le1⟩ hw.2
    have h2 : logisticMap μ w ≤ logisticMap μ p :=
      hanti ⟨hp_gt.le, hp_lt_q.le.trans hq_le1⟩ ⟨hp_gt.le.trans hw.1, hw.2.trans hq_le1⟩ hw.1
    rw [(isFixedPt_logisticMap_one_sub_inv (by linarith)).eq] at h2
    exact ⟨(logisticMap_quarter_gt_half hμ2 hμ3).le.trans h1, h2⟩
  have hmaps_sq : Set.MapsTo ((logisticMap μ)^[2]) (Set.Icc (1 / 2) p) (Set.Icc (1 / 2) p) :=
    fun w hw ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      exact hmaps_right (hmaps_left hw)
  let seq : ℕ → ℝ := fun k ↦ ((logisticMap μ)^[2])^[k] z
  have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Icc (1 / 2) p := fun k ↦ by
    simpa [seq] using (hmaps_sq.iterate k) hz
  have hseq_mono : Monotone seq := monotone_nat_of_le_succ fun k ↦ by
    change ((logisticMap μ)^[2])^[k] z ≤ ((logisticMap μ)^[2])^[k + 1] z
    rw [Function.iterate_succ_apply' ((logisticMap μ)^[2]) k z]
    have hk := hseq_mem k
    rcases eq_or_lt_of_le hk.2 with heq | hlt
    · have hfix : (logisticMap μ)^[2] (seq k) = seq k := by
        rw [heq, Function.iterate_succ_apply', Function.iterate_one,
          (isFixedPt_logisticMap_one_sub_inv (by linarith)).eq,
          (isFixedPt_logisticMap_one_sub_inv (by linarith)).eq]
      exact hfix.ge
    · exact (logisticMap_iterate_two_sub_sign hμ2 hμ3 (by linarith [hk.1])).1 hlt |>.le
  have hseq_bdd : BddAbove (Set.range seq) := ⟨p, by rintro _ ⟨k, rfl⟩; exact (hseq_mem k).2⟩
  have hseq_conv := tendsto_atTop_ciSup hseq_mono hseq_bdd
  set L : ℝ := ⨆ k, seq k
  have hL_ge : (1 / 2 : ℝ) ≤ L := (hseq_mem 0).1.trans (le_ciSup hseq_bdd 0)
  have hL_le : L ≤ p := ciSup_le fun k ↦ (hseq_mem k).2
  have hL_fix : (logisticMap μ)^[2] L = L := by
    have h1 : Filter.Tendsto (fun k ↦ (logisticMap μ)^[2] (seq k)) Filter.atTop
        (nhds ((logisticMap μ)^[2] L)) :=
      (((continuous_logisticMap μ).iterate 2).continuousAt).tendsto.comp hseq_conv
    have h2 : Filter.Tendsto (fun k ↦ seq (k + 1)) Filter.atTop (nhds L) :=
      hseq_conv.comp (tendsto_add_atTop_nat 1)
    have heq_fn : (fun k ↦ (logisticMap μ)^[2] (seq k)) = fun k ↦ seq (k + 1) := by
      ext k; simp [seq, Function.iterate_succ_apply']
    rw [heq_fn] at h1
    exact tendsto_nhds_unique h1 h2
  have hL_eq : L = p := by
    rcases eq_or_lt_of_le hL_le with heq | hlt
    · exact heq
    · exfalso
      have hgt := (logisticMap_iterate_two_sub_sign hμ2 hμ3 (by linarith)).1 hlt
      linarith
  have heven : Filter.Tendsto (fun k ↦ (logisticMap μ)^[2 * k] z) Filter.atTop (nhds p) := by
    have heq : (fun k ↦ (logisticMap μ)^[2 * k] z) = seq := by
      ext k
      dsimp [seq]
      rw [Function.iterate_mul]
      rfl
    rw [heq, ← hL_eq]
    exact hseq_conv
  have hodd : Filter.Tendsto (fun k ↦ (logisticMap μ)^[2 * k + 1] z) Filter.atTop (nhds p) := by
    have heq : (fun k ↦ (logisticMap μ)^[2 * k + 1] z) =
        fun k ↦ logisticMap μ ((logisticMap μ)^[2 * k] z) := by
      ext k
      rw [Function.iterate_succ_apply']
    rw [heq]
    have hfix : logisticMap μ p = p := (isFixedPt_logisticMap_one_sub_inv (by linarith)).eq
    rw [show p = logisticMap μ p from hfix.symm]
    exact ((continuous_logisticMap μ).continuousAt).tendsto.comp heven
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven ε hε
  obtain ⟨N₂, hN₂⟩ := hodd ε hε
  refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

/-- **Global interior convergence of `logisticMap μ` for $\mu \in (2, 3]$**:
for every $x_0 \in (0, 1)$, the forward orbit $(L_\mu^n(x_0))_{n \in \mathbb{N}}$ converges to
the nontrivial fixed point $1 - 1/\mu$. -/
theorem tendsto_logisticMap_iterate_of_mem_Ioc {μ x₀ : ℝ} (hμ2 : 2 < μ) (hμ3 : μ ≤ 3)
    (hx₀ : x₀ ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun n : ℕ ↦ (logisticMap μ)^[n] x₀) Filter.atTop (nhds (1 - 1 / μ)) := by
  obtain ⟨N, hN⟩ := logisticMap_iterate_eventually_mem_Icc hμ2 hx₀
  let z : ℝ := (logisticMap μ)^[N] x₀
  have hconv : Filter.Tendsto (fun n : ℕ ↦ (logisticMap μ)^[n] z) Filter.atTop
      (nhds (1 - 1 / μ)) := by
    rcases le_total z (1 - 1 / μ) with hz_le | hz_ge
    · exact tendsto_logisticMap_iterate_of_mem_left_half hμ2 hμ3 ⟨hN.1, hz_le⟩
    · have hp_gt : (1 / 2 : ℝ) < 1 - 1 / μ := by
        rw [lt_sub_iff_add_lt, show (1 / 2 : ℝ) + 1 / μ = (μ + 2) / (2 * μ) by field_simp]
        rw [div_lt_one (by linarith)]
        linarith
      have hp_lt_q : 1 - 1 / μ < μ / 4 := by
        have hμ0 : μ ≠ 0 := by linarith
        have hid : μ / 4 - (1 - 1 / μ) = (μ - 2) ^ 2 / (4 * μ) := by field_simp; ring
        have hpos : 0 < (μ - 2) ^ 2 / (4 * μ) :=
          div_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
        linarith
      have hq_ge : (1 / 2 : ℝ) ≤ μ / 4 := by linarith
      have hq_le1 : μ / 4 ≤ 1 := by linarith
      have hanti := antitoneOn_logisticMap_right (by linarith : (0 : ℝ) ≤ μ)
      have hz_next : logisticMap μ z ∈ Set.Icc (1 / 2) (1 - 1 / μ) := by
        refine ⟨(logisticMap_quarter_gt_half hμ2 hμ3).le.trans ?_, ?_⟩
        · exact hanti ⟨hp_gt.le.trans hz_ge, hN.2.trans hq_le1⟩ ⟨hq_ge, hq_le1⟩ hN.2
        · have h2 := hanti ⟨hp_gt.le, hp_lt_q.le.trans hq_le1⟩
            ⟨hp_gt.le.trans hz_ge, hN.2.trans hq_le1⟩ hz_ge
          rwa [(isFixedPt_logisticMap_one_sub_inv (by linarith)).eq] at h2
      have h1 := tendsto_logisticMap_iterate_of_mem_left_half hμ2 hμ3 hz_next
      have heq : (fun n : ℕ ↦ (logisticMap μ)^[n + 1] z) =
          fun n ↦ (logisticMap μ)^[n] (logisticMap μ z) := by
        ext n; exact Function.iterate_succ_apply (logisticMap μ) n z
      rw [← tendsto_add_atTop_iff_nat 1, heq]
      exact h1
  have heqN : (fun n : ℕ ↦ (logisticMap μ)^[n + N] x₀) =
      fun n ↦ (logisticMap μ)^[n] z := by
    ext n
    exact Function.iterate_add_apply (logisticMap μ) n N x₀
  rw [← tendsto_add_atTop_iff_nat N, heqN]
  exact hconv

/-- Boundary orbit at $x_0 = 0$: $(L_\mu^n(0))$ stays at $0$ for all $n$. -/
theorem tendsto_logisticMap_iterate_zero (μ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (logisticMap μ)^[n] 0) Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ ↦ (logisticMap μ)^[n] 0) = fun _ ↦ 0 := by
    ext n; exact (isFixedPt_logisticMap_zero μ).iterate n |>.eq
  rw [heq]
  exact tendsto_const_nhds

/-- Boundary orbit at $x_0 = 1$: $(L_\mu^n(1)) = 0$ for all $n \ge 1$, hence converges to $0$. -/
theorem tendsto_logisticMap_iterate_one (μ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (logisticMap μ)^[n] 1) Filter.atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have heq : (fun n : ℕ ↦ (logisticMap μ)^[n + 1] 1) = fun _ ↦ 0 := by
    ext n
    rw [Function.iterate_succ_apply, logisticMap_one]
    exact (isFixedPt_logisticMap_zero μ).iterate n |>.eq
  rw [heq]
  exact tendsto_const_nhds

/-- Asymptotic convergence on $S^1$ for `oneDimCubic 1 b 1` when $b \in [-1/2, 0)$ (so
$\mu = 2(1 - b) \in (2, 3]$): every interior point $x_0 \in S^1$ with $0 < (x_0)_0 < 1$ converges
to $(1 / (2(1 - b)), 1 - 1 / (2(1 - b)))$. -/
theorem tendsto_quadOp_oneDimCubic_of_mem_Ico {b : ℝ} (hb : b ∈ Set.Ico (-1 / 2 : ℝ) 0)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ simplexSet 2) (hx₀_int : x₀ 0 ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun n : ℕ ↦ (quadOp (oneDimCubic 1 b 1))^[n] x₀) Filter.atTop
      (nhds ![1 / (2 * (1 - b)), 1 - 1 / (2 * (1 - b))]) := by
  have hsum : x₀ 0 + x₀ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplexSet hx₀
  have hx0_eq : x₀ = ![1 - x₀ 1, x₀ 1] := by
    ext i; fin_cases i
    · dsimp; linarith
    · rfl
  have hx₁_int : x₀ 1 ∈ Set.Ioo 0 1 := ⟨by linarith [hx₀_int.2], by linarith [hx₀_int.1]⟩
  have hconv := tendsto_logisticMap_iterate_of_mem_Ioc (μ := 2 * (1 - b))
    (by linarith [hb.2]) (by linarith [hb.1]) hx₁_int
  have h0 : Filter.Tendsto (fun n : ℕ ↦ ((quadOp (oneDimCubic 1 b 1))^[n] x₀) 0) Filter.atTop
      (nhds (1 - (1 - 1 / (2 * (1 - b))))) := by
    have heq : (fun n : ℕ ↦ ((quadOp (oneDimCubic 1 b 1))^[n] x₀) 0) =
        fun n ↦ 1 - (logisticMap (2 * (1 - b)))^[n] (x₀ 1) := by
      ext n
      conv_lhs => rw [hx0_eq, quadOp_oneDimCubic_one_one_iterate_eq]
      rfl
    rw [heq]
    exact tendsto_const_nhds.sub hconv
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((quadOp (oneDimCubic 1 b 1))^[n] x₀) 1) Filter.atTop
      (nhds (1 - 1 / (2 * (1 - b)))) := by
    have heq : (fun n : ℕ ↦ ((quadOp (oneDimCubic 1 b 1))^[n] x₀) 1) =
        fun n ↦ (logisticMap (2 * (1 - b)))^[n] (x₀ 1) := by
      ext n
      conv_lhs => rw [hx0_eq, quadOp_oneDimCubic_one_one_iterate_eq]
      rfl
    rw [heq]
    exact hconv
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · dsimp; simpa only [sub_sub_cancel] using h0
  · dsimp; exact h1

/-- Equivalence of Devaney chaos on $S^1$ for `oneDimCubic 1 b 1` ($b \in [-1, 1]$) with Devaney
chaos of `logisticMap (2 * (1 - b))` on $[0, 1]$. -/
theorem isDevaneyChaoticOn_quadOp_oneDimCubic_one_iff {b : ℝ} (hb : b ∈ Set.Icc (-1) 1) :
    IsMetricDevaneyChaoticOn (quadOp (oneDimCubic 1 b 1)) (simplexSet 2) ↔
      IsMetricDevaneyChaoticOn (logisticMap (2 * (1 - b))) (Set.Icc 0 1) := by
  have hmaps := mapsTo_quadOp_oneDimCubic_one_one_iff.mpr hb
  have hlog : Set.MapsTo (logisticMap (2 * (1 - b))) (Set.Icc 0 1) (Set.Icc 0 1) :=
    mapsTo_logisticMap_unitInterval (by linarith [hb.2]) (by linarith [hb.1])
  exact isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy hmaps hlog
    (isTopologicalConjugacy_oneDimCubic_one_one_logistic hmaps hlog)

/-- At $b = -1$ ($\mu = 4$), `quadOp (oneDimCubic 1 (-1) 1)` is Devaney chaotic on $S^1$. -/
theorem isDevaneyChaoticOn_quadOp_oneDimCubic_neg_one :
    IsMetricDevaneyChaoticOn (quadOp (oneDimCubic 1 (-1) 1)) (simplexSet 2) := by
  rw [isDevaneyChaoticOn_quadOp_oneDimCubic_one_iff ⟨by norm_num, by norm_num⟩]
  simpa only [show (2 : ℝ) * (1 - (-1)) = 4 by norm_num] using
    isMetricDevaneyChaoticOn_logisticFour_Icc

/-- At $b = -1$ ($\mu = 4$), `quadOp (oneDimCubic 1 (-1) 1)` is Li–Yorke chaotic on $S^1$. -/
theorem isLiYorkeChaoticOn_quadOp_oneDimCubic_neg_one :
    IsLiYorkeChaoticOn (quadOp (oneDimCubic 1 (-1) 1)) (simplexSet 2) := by
  have hmaps := mapsTo_quadOp_oneDimCubic_one_one_iff.mpr
    (⟨by norm_num, by norm_num⟩ : (-1 : ℝ) ∈ Set.Icc (-1) 1)
  have hlog : Set.MapsTo (logisticMap 4) (Set.Icc 0 1) (Set.Icc 0 1) := mapsTo_logisticFour_Icc
  refine (isLiYorkeChaoticOn_iff_of_homeomorph_compact (isCompact_simplexSet 2) isCompact_Icc
    hmaps hlog simplexTwoHomeomorphIccSnd ?_).mpr isLiYorkeChaoticOn_logisticFour
  intro x
  change quadOp (oneDimCubic 1 (-1) 1) x.1 1 = logisticMap 4 (x.1 1)
  rw [quadOp_oneDimCubic_one_one_apply_one_of_mem x.2]
  norm_num

section PeriodThreeWindow479_125

/-- Forward invariance of $[0, 1]$ under `logisticMap (479 / 125)`. -/
theorem logisticMap_479_125_mapsTo_Icc :
    Set.MapsTo (logisticMap (479 / 125)) (Set.Icc 0 1) (Set.Icc 0 1) :=
  mapsTo_logisticMap_unitInterval (by norm_num) (by norm_num)

private lemma logisticMap_479_125_step0 {x : ℝ}
    (hx : x ∈ Set.Icc (49 / 100 : ℝ) (51 / 100)) :
    logisticMap (479 / 125) x ∈ Set.Icc (957 / 1000 : ℝ) (958 / 1000) := by
  have hsq : (x - 1 / 2) ^ 2 ≤ (1 / 100) ^ 2 := by
    have h1 : -(1 / 100 : ℝ) ≤ x - 1 / 2 := by linarith [hx.1]
    have h2 : x - 1 / 2 ≤ 1 / 100 := by linarith [hx.2]
    nlinarith
  rw [logisticMap_eq_vertex_form]
  refine ⟨by nlinarith, by nlinarith [sq_nonneg (x - 1 / 2)]⟩

private lemma logisticMap_479_125_step1 {x : ℝ}
    (hx : x ∈ Set.Icc (957 / 1000 : ℝ) (958 / 1000)) :
    logisticMap (479 / 125) x ∈ Set.Icc (154 / 1000 : ℝ) (158 / 1000) := by
  have hanti := antitoneOn_logisticMap_right (by norm_num : (0 : ℝ) ≤ 479 / 125)
  have h1 : logisticMap (479 / 125) (958 / 1000) ≤ logisticMap (479 / 125) x :=
    hanti ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by norm_num, by norm_num⟩ hx.2
  have h2 : logisticMap (479 / 125) x ≤ logisticMap (479 / 125) (957 / 1000) :=
    hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1
  have hv1 : (154 / 1000 : ℝ) ≤ logisticMap (479 / 125) (958 / 1000) := by
    rw [logisticMap_apply]; norm_num
  have hv2 : logisticMap (479 / 125) (957 / 1000) ≤ (158 / 1000 : ℝ) := by
    rw [logisticMap_apply]; norm_num
  exact ⟨hv1.trans h1, h2.trans hv2⟩

private lemma logisticMap_479_125_step2 {x : ℝ}
    (hx : x ∈ Set.Icc (154 / 1000 : ℝ) (158 / 1000)) :
    logisticMap (479 / 125) x ∈ Set.Ioo (49 / 100 : ℝ) (51 / 100) := by
  have hmono := monotoneOn_logisticMap_left (by norm_num : (0 : ℝ) ≤ 479 / 125)
  have h1 : logisticMap (479 / 125) (154 / 1000) ≤ logisticMap (479 / 125) x :=
    hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1
  have h2 : logisticMap (479 / 125) x ≤ logisticMap (479 / 125) (158 / 1000) :=
    hmono ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by norm_num, by norm_num⟩ hx.2
  have hv1 : (49 / 100 : ℝ) < logisticMap (479 / 125) (154 / 1000) := by
    rw [logisticMap_apply]; norm_num
  have hv2 : logisticMap (479 / 125) (158 / 1000) < (51 / 100 : ℝ) := by
    rw [logisticMap_apply]; norm_num
  exact ⟨hv1.trans_le h1, h2.trans_lt hv2⟩

/-- At $\mu = 479/125 = 3.832$ (inside the period-$3$ window, corresponding to $b = -229/250 \in
[-1, -0.784975)$), `logisticMap (479 / 125)` fails topological transitivity on $[0, 1]$ because
the open interval $(49/100, 51/100)$ stays inside $[49/100, 51/100] \cup [957/1000, 958/1000]
\cup [154/1000, 158/1000]$ and never visits $(3/5, 4/5)$. -/
theorem not_isTopologicallyTransitive_logisticMap_479_125 :
    ¬ IsTopologicallyTransitive
        (logisticMap_479_125_mapsTo_Icc.restrict (logisticMap (479 / 125))
          (Set.Icc 0 1) (Set.Icc 0 1)) := by
  let I : Set ↥(Set.Icc (0 : ℝ) 1) :=
    Subtype.val ⁻¹' (Set.Icc (49 / 100) (51 / 100) ∪ Set.Icc (957 / 1000) (958 / 1000) ∪
      Set.Icc (154 / 1000) (158 / 1000))
  let U : Set ↥(Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo (49 / 100) (51 / 100)
  let V : Set ↥(Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo (3 / 5) (4 / 5)
  have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hV_open : IsOpen V := isOpen_Ioo.preimage continuous_subtype_val
  have hU_ne : U.Nonempty := ⟨⟨1 / 2, by norm_num⟩, by norm_num [U]⟩
  have hV_ne : V.Nonempty := ⟨⟨7 / 10, by norm_num⟩, by norm_num [V]⟩
  have hUI : U ⊆ I := fun x hx ↦ Or.inl (Or.inl (Set.Ioo_subset_Icc_self hx))
  have hI_maps :
      Set.MapsTo
        (logisticMap_479_125_mapsTo_Icc.restrict (logisticMap (479 / 125))
          (Set.Icc 0 1) (Set.Icc 0 1)) I I := by
    rintro x ((hx0 | hx1) | hx2)
    · exact Or.inl (Or.inr (logisticMap_479_125_step0 hx0))
    · exact Or.inr (logisticMap_479_125_step1 hx1)
    · exact Or.inl (Or.inl (Set.Ioo_subset_Icc_self (logisticMap_479_125_step2 hx2)))
  have hdisj : Disjoint I V := by
    rw [Set.disjoint_left]
    rintro x ((hx0 | hx1) | hx2) hxV
    · linarith [hx0.2, hxV.1]
    · linarith [hx1.1, hxV.2]
    · linarith [hx2.2, hxV.1]
  exact not_isTopologicallyTransitive_of_open_disjoint_invariant
    hU_open hU_ne hV_open hV_ne hUI hI_maps hdisj

/-- At $\mu = 479/125 = 3.832$, `logisticMap (479 / 125)` is not Devaney chaotic on $[0, 1]$. -/
theorem not_isDevaneyChaoticOn_logisticMap_479_125 :
    ¬ IsMetricDevaneyChaoticOn (logisticMap (479 / 125)) (Set.Icc 0 1) := by
  intro hdev
  have htrans := ((isMetricDevaneyChaoticOn_iff_of_mapsTo logisticMap_479_125_mapsTo_Icc).mp
    hdev).isTopologicallyTransitive
  exact not_isTopologicallyTransitive_logisticMap_479_125 htrans

/-- At $b = -229/250 \in [-1, -0.784975)$ ($\mu = 479/125$), `quadOp (oneDimCubic 1 (-229/250) 1)`
is not Devaney chaotic on $S^1$. -/
theorem not_isDevaneyChaoticOn_quadOp_oneDimCubic_neg_229_250 :
    ¬ IsMetricDevaneyChaoticOn (quadOp (oneDimCubic 1 (-229 / 250) 1)) (simplexSet 2) := by
  rw [isDevaneyChaoticOn_quadOp_oneDimCubic_one_iff ⟨by norm_num, by norm_num⟩]
  simpa only [show (2 : ℝ) * (1 - (-229 / 250)) = 479 / 125 by norm_num] using
    not_isDevaneyChaoticOn_logisticMap_479_125

/-- Existence of a periodic point of minimal period $3$ in $[49/100, 1/2]$ for
`logisticMap (479 / 125)`. -/
theorem exists_mem_Icc_minimalPeriod_three_logisticMap_479_125 :
    ∃ x₀ ∈ Set.Icc (49 / 100 : ℝ) (1 / 2),
      Function.minimalPeriod (logisticMap (479 / 125)) x₀ = 3 := by
  let g : ℝ → ℝ := logisticMap (479 / 125)
  let h : ℝ → ℝ := fun x ↦ g^[3] x - x
  have hcont : ContinuousOn h (Set.Icc (49 / 100) (1 / 2)) :=
    (((continuous_logisticMap (479 / 125)).iterate 3).sub continuous_id).continuousOn
  have hg3_49 : 0 < h (49 / 100) := by
    have hs0 := logisticMap_479_125_step0 ⟨le_rfl, by norm_num⟩
    have hs1 := logisticMap_479_125_step1 hs0
    have hs2 := logisticMap_479_125_step2 hs1
    dsimp [h, g]
    linarith [hs2.1]
  have hg3_half : h (1 / 2) < 0 := by
    have h1 : g (1 / 2) = 958 / 1000 := by dsimp [g]; norm_num
    have h2 : g (958 / 1000) ≤ 1542 / 10000 := by dsimp [g]; norm_num
    have h2_mem : g (958 / 1000) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      have hs1 := logisticMap_479_125_step1 ⟨by norm_num, le_rfl⟩
      exact ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
    have h3 : g (g (958 / 1000)) ≤ g (1542 / 10000) :=
      monotoneOn_logisticMap_left (by norm_num) h2_mem ⟨by norm_num, by norm_num⟩ h2
    have h4 : g (1542 / 10000) < 1 / 2 := by dsimp [g]; norm_num
    dsimp [h]
    change g (g (g (1 / 2))) - 1 / 2 < 0
    rw [h1]
    linarith
  obtain ⟨x₀, hx₀, hx₀_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (49 / 100 : ℝ) ≤ 1 / 2) hcont ⟨hg3_half.le, hg3_49.le⟩
  have hper3 : Function.IsPeriodicPt g 3 x₀ := by
    change g^[3] x₀ = x₀
    linarith [hx₀_zero]
  have hnotfix : ¬ Function.IsFixedPt g x₀ := by
    intro hfix
    rcases (isFixedPt_logisticMap_iff (by norm_num)).mp hfix with h0 | h1
    · linarith [hx₀.1]
    · norm_num at h1; linarith [hx₀.2]
  have hdvd : Function.minimalPeriod g x₀ ∣ 3 := hper3.minimalPeriod_dvd
  have hpos : 0 < Function.minimalPeriod g x₀ := hper3.minimalPeriod_pos (by decide)
  have hle : Function.minimalPeriod g x₀ ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  have hne1 : Function.minimalPeriod g x₀ ≠ 1 := by
    rwa [Ne, Function.minimalPeriod_eq_one_iff_isFixedPt]
  have hne2 : Function.minimalPeriod g x₀ ≠ 2 := fun h2 ↦ by rw [h2] at hdvd; omega
  have hmin : Function.minimalPeriod g x₀ = 3 := by omega
  exact ⟨x₀, hx₀, hmin⟩

/-- At $\mu = 479/125$, `logisticMap (479 / 125)` is Li–Yorke chaotic on $[0, 1]$ (and has
positive topological entropy $\ge (\log 2)/3$). -/
theorem isLiYorkeChaoticOn_logisticMap_479_125 :
    IsLiYorkeChaoticOn (logisticMap (479 / 125)) (Set.Icc 0 1) := by
  obtain ⟨x₀, hx₀, hper⟩ := exists_mem_Icc_minimalPeriod_three_logisticMap_479_125
  exact (le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
    (continuous_logisticMap (479 / 125)).continuousOn logisticMap_479_125_mapsTo_Icc
    ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩ hper).2.2

/-- At $b = -229/250 \in [-1, -0.784975)$, `quadOp (oneDimCubic 1 (-229/250) 1)` is Li–Yorke
chaotic on $S^1$. -/
theorem isLiYorkeChaoticOn_quadOp_oneDimCubic_neg_229_250 :
    IsLiYorkeChaoticOn (quadOp (oneDimCubic 1 (-229 / 250) 1)) (simplexSet 2) := by
  have hmaps := mapsTo_quadOp_oneDimCubic_one_one_iff.mpr
    (⟨by norm_num, by norm_num⟩ : (-229 / 250 : ℝ) ∈ Set.Icc (-1) 1)
  have hconj := isTopologicalConjugacy_oneDimCubic_one_one_logistic hmaps
    (by simpa only [show (2 : ℝ) * (1 - (-229 / 250)) = 479 / 125 by norm_num] using
      logisticMap_479_125_mapsTo_Icc)
  refine (isLiYorkeChaoticOn_iff_of_homeomorph_compact (isCompact_simplexSet 2) isCompact_Icc
    hmaps logisticMap_479_125_mapsTo_Icc simplexTwoHomeomorphIccSnd ?_).mpr
    isLiYorkeChaoticOn_logisticMap_479_125
  intro x
  have hx := hconj.eq x
  simpa [show (2 : ℝ) * (1 - (-229 / 250)) = 479 / 125 by norm_num] using congrArg Subtype.val hx

end PeriodThreeWindow479_125

end LogisticMapProfile

end Papers.arxiv_2106_15958
