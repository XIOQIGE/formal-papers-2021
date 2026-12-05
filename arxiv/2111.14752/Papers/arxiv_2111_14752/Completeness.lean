module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-yao He, Li-Hong Xie, Peng-Fei Yan, "On
   $\star$-metric spaces", arXiv:2111.14752, https://arxiv.org/abs/2111.14752. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.StarMetric
public import Papers.arxiv_2111_14752.TotalBoundedness

import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.Real.Basic

/-!
# Completeness of $\star$-Metric Spaces

This module formalizes Section 4 of Shi-yao He, Li-Hong Xie, and Peng-Fei Yan,
*On $\star$-metric spaces*:
- sequence convergence under $d^\star$ and equivalence with $\mathscr{T}_{d^\star}$-convergence
  (`StarConvergesTo`, `tendsto_inducedTopology_iff_starConvergesTo`);
- Cauchy sequences, convergence from a cluster point, and completeness (`IsStarCauchy`,
  `IsStarCauchy.starConvergesTo_of_mapClusterPt`, `IsStarComplete`);
- compactness as completeness plus total boundedness
  (`compactSpace_iff_isStarComplete_and_isTotallyBounded`);
- point-to-set distance $D(x, A)$ and closure characterization (`infDist`,
  `closure_eq_setOf_infDist_eq_zero`);
- diameter $\delta(A)$, the Cantor intersection theorem, and the finite intersection property
  characterization (`starDiam`, `isStarComplete_iff_cantor_intersection`, `isStarComplete_iff_fip`);
- completeness of closed subspaces, finite products under $d_T^\star$ and $d_{\max}^\star$, and
  disjoint unions under $d_q^\star$ (`isStarComplete_subspace_iff_isClosed`,
  `isStarComplete_prodStarDist_iff`, `isStarComplete_prodMaxDist_iff`,
  `isStarComplete_sigmaStarDist_iff`);
- the Baire category theorem (`dense_iInter_of_isOpen_of_dense`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2111_14752

private lemma exists_nat_one_div_succ_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 / ((K : ℝ) + 1) < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨K, ?_⟩; rw [div_lt_iff₀ (by positivity)]
  have : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK; nlinarith

private lemma one_div_succ_le_of_le {m n : ℕ} (h : m ≤ n) :
    1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr h) 1)

section ConvergenceAndCauchy

variable {X : Type*}

/-- A sequence $\{u_n\}_{n \in \mathbb{N}}$ in a $\star$-metric space $(X, d^\star)$ *converges
to $x$ under $d^\star$* if for every $\varepsilon > 0$ there exists $k \in \mathbb{N}$ such that
$d^\star(x, u_n) < \varepsilon$ for all $n \ge k$. -/
def StarConvergesTo (d : X → X → ℝ≥0) (u : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, (d x (u n) : ℝ) < ε

/-- Unfolding lemma for `StarConvergesTo`. -/
lemma starConvergesTo_def (d : X → X → ℝ≥0) (u : ℕ → X) (x : X) :
    StarConvergesTo d u x = ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, (d x (u n) : ℝ) < ε := by
  unfold StarConvergesTo; rfl

/-- Characterization of `StarConvergesTo`. -/
@[simp, grind =]
lemma starConvergesTo_iff {d : X → X → ℝ≥0} {u : ℕ → X} {x : X} :
    StarConvergesTo d u x ↔ ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, (d x (u n) : ℝ) < ε := by
  unfold StarConvergesTo; rfl

/-- Convergence in the induced topology $\mathscr{T}_{d^\star}$ is equivalent to convergence under
$d^\star$. -/
theorem tendsto_inducedTopology_iff_starConvergesTo {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : StarMetric.IsStarMetric star d) {u : ℕ → X} {x : X} :
    Filter.Tendsto u Filter.atTop (@nhds X (StarMetric.inducedTopology d) x) ↔
      StarConvergesTo d u x := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  refine ⟨fun htend ε hε ↦ ?_, fun hconv ↦ ?_⟩
  · rcases Filter.eventually_atTop.mp (htend.eventually (hd.ball_mem_nhds hstar x hε)) with ⟨k, hk⟩
    exact ⟨k, fun n hn ↦ StarMetric.mem_ball_iff.mp (hk n hn)⟩
  · rw [tendsto_nhds]; intro U hU hxU
    rcases (StarMetric.isOpen_inducedTopology_iff.mp hU) x hxU with ⟨ε, hε, hsub⟩
    rcases hconv ε hε with ⟨k, hk⟩
    exact Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ hsub (StarMetric.mem_ball_iff.mpr (hk n hn))⟩

/-- A sequence $\{u_n\}_{n \in \mathbb{N}}$ in a $\star$-metric space $(X, d^\star)$ is a
*Cauchy sequence* if for every $\varepsilon > 0$ there exists $k \in \mathbb{N}$ such that
$d^\star(u_n, u_m) < \varepsilon$ whenever $m, n \ge k$. -/
def IsStarCauchy (d : X → X → ℝ≥0) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, (d (u n) (u m) : ℝ) < ε

/-- Unfolding lemma for `IsStarCauchy`. -/
lemma isStarCauchy_def (d : X → X → ℝ≥0) (u : ℕ → X) :
    IsStarCauchy d u = ∀ ε > 0, ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, (d (u n) (u m) : ℝ) < ε := by
  unfold IsStarCauchy; rfl

/-- Characterization of `IsStarCauchy`. -/
@[simp, grind =]
lemma isStarCauchy_iff {d : X → X → ℝ≥0} {u : ℕ → X} :
    IsStarCauchy d u ↔ ∀ ε > 0, ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, (d (u n) (u m) : ℝ) < ε := by
  unfold IsStarCauchy; rfl

/-- If a Cauchy sequence in a $\star$-metric space $(X, d^\star)$ has an accumulation point $x_0$
in $(X, \mathscr{T}_{d^\star})$, then it converges to $x_0$ under $d^\star$. -/
theorem IsStarCauchy.starConvergesTo_of_mapClusterPt {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : StarMetric.IsStarMetric star d) {u : ℕ → X} {x₀ : X}
    (hcauchy : IsStarCauchy d u)
    (hclust : @MapClusterPt X (StarMetric.inducedTopology d) ℕ x₀ Filter.atTop u) :
    StarConvergesTo d u x₀ := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  intro ε hε; rcases hstar.exists_mul_lt hε with ⟨ε₁, hε₁, hmul⟩
  rcases hcauchy ε₁ hε₁ with ⟨k₁, hk₁⟩
  have hfreq := mapClusterPt_iff_frequently.mp hclust (StarMetric.ball d x₀ ε₁)
    (hd.ball_mem_nhds hstar x₀ hε₁)
  rcases Filter.frequently_atTop.mp hfreq k₁ with ⟨n, hnk₁, hnx₀⟩
  exact ⟨k₁, fun m hmk₁ ↦ lt_of_le_of_lt (NNReal.coe_le_coe.mpr (hd.triangle x₀ (u m) (u n)))
    (hmul _ _ (StarMetric.mem_ball_iff.mp hnx₀) (hk₁ m hmk₁ n hnk₁))⟩

/-- A $\star$-metric space $(X, d^\star)$ is *complete* if every Cauchy sequence in
$(X, d^\star)$ converges under $d^\star$ to a point of $X$. -/
def IsStarComplete (d : X → X → ℝ≥0) : Prop :=
  ∀ u : ℕ → X, IsStarCauchy d u → ∃ x : X, StarConvergesTo d u x

/-- Unfolding lemma for `IsStarComplete`. -/
lemma isStarComplete_def (d : X → X → ℝ≥0) :
    IsStarComplete d = ∀ u : ℕ → X, IsStarCauchy d u → ∃ x : X, StarConvergesTo d u x := by
  unfold IsStarComplete; rfl

/-- Characterization of `IsStarComplete`. -/
@[simp, grind =]
lemma isStarComplete_iff {d : X → X → ℝ≥0} :
    IsStarComplete d ↔ ∀ u : ℕ → X, IsStarCauchy d u → ∃ x : X, StarConvergesTo d u x := by
  unfold IsStarComplete; rfl

end ConvergenceAndCauchy

section Compactness

private lemma exists_infinite_ball_indices {X : Type*} {d : X → X → ℝ≥0}
    (htb : IsTotallyBounded d) (u : ℕ → X) {S : Set ℕ} (hS : S.Infinite) {r : ℝ} (hr : 0 < r) :
    ∃ c : X, (S ∩ {n | u n ∈ StarMetric.ball d c r}).Infinite := by
  rw [isTotallyBounded_iff] at htb; rcases htb r hr with ⟨F, hF⟩; rw [isEpsDense_iff] at hF
  have hcov : S ⊆ ⋃ c ∈ (F : Set X), (S ∩ {n | u n ∈ StarMetric.ball d c r}) := by
    intro n hnS; rcases hF (u n) with ⟨c, hcF, hcball⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr hcF) ⟨hnS, hcball⟩
  by_contra hnot; push Not at hnot
  exact hS ((F.finite_toSet.biUnion fun c _ ↦ hnot c).subset hcov)

/-- A $\star$-metric space $(X, d^\star)$ is compact in its induced topology
$\mathscr{T}_{d^\star}$ if and only if $(X, d^\star)$ is complete and totally bounded. -/
theorem compactSpace_iff_isStarComplete_and_isTotallyBounded {X : Type*}
    {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : StarMetric.IsStarMetric star d) :
    @CompactSpace X (StarMetric.inducedTopology d) ↔ IsStarComplete d ∧ IsTotallyBounded d := by
  classical
  let : TopologicalSpace X := StarMetric.inducedTopology d
  constructor
  · intro hcomp
    refine ⟨fun u hcauchy ↦ ?_, isTotallyBounded_of_countablyCompactSpace hstar hd inferInstance⟩
    rcases isCompact_univ.exists_clusterPt (f := Filter.map u Filter.atTop) (by simp) with
      ⟨x₀, _, hclust⟩
    exact ⟨x₀, hcauchy.starConvergesTo_of_mapClusterPt hstar hd hclust⟩
  · rintro ⟨hcomp, htb⟩
    have : TopologicalSpace.MetrizableSpace X := hd.metrizableSpace hstar
    let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    rw [← isCompact_univ_iff, isCompact_iff_isSeqCompact]; intro u _
    have hstep : ∀ (k : ℕ) (S : Set ℕ), S.Infinite →
        ∃ c : X, (S ∩ {n | u n ∈ StarMetric.ball d c (1 / ((k : ℝ) + 1))}).Infinite :=
      fun k S hS ↦ exists_infinite_ball_indices htb u hS (by positivity)
    let state : ℕ → Σ' (S : Set ℕ), S.Infinite := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun k p ↦
      ⟨p.1 ∩ {n | u n ∈ StarMetric.ball d (Classical.choose (hstep k p.1 p.2))
        (1 / ((k : ℝ) + 1))}, Classical.choose_spec (hstep k p.1 p.2)⟩
    let N : ℕ → Set ℕ := fun k ↦ (state k).1
    have hN_inf : ∀ k, (N k).Infinite := fun k ↦ (state k).2
    have hN_anti : Antitone N := antitone_nat_of_succ_le fun _ ↦ Set.inter_subset_left
    let c : ℕ → X := fun k ↦ Classical.choose (hstep k (N k) (hN_inf k))
    let φ : ℕ → ℕ := Nat.rec (hN_inf 1).nonempty.some fun k prev ↦
      ((hN_inf (k + 2)).sdiff (Set.finite_le_nat prev)).nonempty.some
    have hφ_mem : ∀ k, φ k ∈ N (k + 1) := fun k ↦ by
      induction k with
      | zero => exact (hN_inf 1).nonempty.some_mem
      | succ k _ => exact ((hN_inf (k + 2)).sdiff (Set.finite_le_nat (φ k))).nonempty.some_mem.1
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      simpa using ((hN_inf (k + 2)).sdiff (Set.finite_le_nat (φ k))).nonempty.some_mem.2
    have hcauchy : IsStarCauchy d (u ∘ φ) := by
      intro ε hε; rcases hstar.exists_mul_lt hε with ⟨ε₁, hε₁, hmul⟩
      rcases exists_nat_one_div_succ_lt hε₁ with ⟨k, hk_lt⟩
      refine ⟨k, fun m hmk n hnk ↦ ?_⟩
      have hbm : (d (c k) (u (φ m)) : ℝ) < ε₁ := lt_trans (StarMetric.mem_ball_iff.mp
        (hN_anti (Nat.add_le_add_right hmk 1) (hφ_mem m)).2) hk_lt
      have hbn : (d (u (φ n)) (c k) : ℝ) < ε₁ := by
        rw [hd.symm]; exact lt_trans (StarMetric.mem_ball_iff.mp
          (hN_anti (Nat.add_le_add_right hnk 1) (hφ_mem n)).2) hk_lt
      exact lt_of_le_of_lt
        (NNReal.coe_le_coe.mpr (hd.triangle (u (φ n)) (u (φ m)) (c k))) (hmul _ _ hbn hbm)
    rcases hcomp (u ∘ φ) hcauchy with ⟨x, hconv⟩
    exact ⟨x, Set.mem_univ x, φ, hφ_strict,
      (tendsto_inducedTopology_iff_starConvergesTo hstar hd).mpr hconv⟩

end Compactness

section PointToSetDistance

variable {X : Type*}

/-- The distance $D(x, A)$ from a point $x \in X$ to a subset $A \subseteq X$, defined as
$\inf_{y \in A} d^\star(x, y)$ when $A \neq \emptyset$ and $1$ when $A = \emptyset$. -/
noncomputable def infDist (d : X → X → ℝ≥0) (A : Set X) (x : X) : ℝ≥0 := by
  classical exact if A.Nonempty then sInf ((fun y ↦ d x y) '' A) else 1

/-- Unfolding lemma for `infDist`. -/
lemma infDist_def (d : X → X → ℝ≥0) (A : Set X) (x : X) :
    infDist d A x = by classical exact if A.Nonempty then sInf ((fun y ↦ d x y) '' A) else 1 := by
  unfold infDist; rfl

/-- Evaluation of `infDist` on the empty set. -/
@[simp]
lemma infDist_empty (d : X → X → ℝ≥0) (x : X) : infDist d ∅ x = 1 := by unfold infDist; simp

private lemma infDist_of_nonempty {d : X → X → ℝ≥0} {A : Set X} (hA : A.Nonempty) (x : X) :
    infDist d A x = sInf ((fun y ↦ d x y) '' A) := by unfold infDist; simp [hA]
private lemma infDist_le_of_mem {d : X → X → ℝ≥0} {A : Set X} {x y : X} (hy : y ∈ A) :
    infDist d A x ≤ d x y := by
  rw [infDist_of_nonempty ⟨y, hy⟩]
  exact @csInf_le ℝ≥0 _ ((fun z ↦ d x z) '' A) (d x y) (OrderBot.bddBelow _) ⟨y, hy, rfl⟩
private lemma infDist_eq_zero_iff {d : X → X → ℝ≥0} {A : Set X} {x : X} :
    infDist d A x = 0 ↔ ∀ ε > 0, ∃ y ∈ A, (d x y : ℝ) < ε := by
  by_cases hA : A.Nonempty
  · rw [infDist_of_nonempty hA]; refine ⟨fun h0 ε hε ↦ ?_, fun hall ↦ ?_⟩
    · by_contra hnot; push Not at hnot
      have hr_le : (⟨ε, hε.le⟩ : ℝ≥0) ≤ sInf ((fun y ↦ d x y) '' A) :=
        @le_csInf ℝ≥0 _ ((fun y ↦ d x y) '' A) ⟨ε, hε.le⟩ (hA.image _)
          (by rintro _ ⟨y, hy, rfl⟩; exact NNReal.coe_le_coe.mp (hnot y hy))
      rw [h0] at hr_le; exact not_lt_of_ge hr_le hε
    · refine le_antisymm ?_ (zero_le : (0 : ℝ≥0) ≤ sInf ((fun y ↦ d x y) '' A : Set ℝ≥0))
      by_contra hpos; push Not at hpos; rcases hall _ (NNReal.coe_pos.mpr hpos) with ⟨y, hy, hy_lt⟩
      have hle : ((sInf ((fun y ↦ d x y) '' A) : ℝ≥0) : ℝ) ≤ (d x y : ℝ) := by
        rw [← infDist_of_nonempty hA]; exact NNReal.coe_le_coe.mpr (infDist_le_of_mem hy)
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hA; subst hA
    simp only [infDist_empty, one_ne_zero, Set.mem_empty_iff_false, false_and, exists_false,
      imp_false, false_iff, not_forall]; exact ⟨1, fun h ↦ by linarith⟩

/-- In a $\star$-metric space $(X, d^\star)$, the closure of any subset $A \subseteq X$ in
$\mathscr{T}_{d^\star}$ is $\{x \in X : D(x, A) = 0\}$. -/
theorem closure_eq_setOf_infDist_eq_zero {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d) (A : Set X) :
    @closure X (StarMetric.inducedTopology d) A = {x | infDist d A x = 0} := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  ext x; simp only [Set.mem_ofPred_eq, infDist_eq_zero_iff, mem_closure_iff_nhds]
  refine ⟨fun hcl ε hε ↦ ?_, fun hall N hN ↦ ?_⟩
  · rcases hcl (StarMetric.ball d x ε) (hd.ball_mem_nhds hstar x hε) with ⟨y, hyball, hyA⟩
    exact ⟨y, hyA, StarMetric.mem_ball_iff.mp hyball⟩
  · rcases ((hd.mem_nhds_iff hstar).mp hN) with ⟨ε, hε, hsub⟩
    rcases hall ε hε with ⟨y, hyA, hyd⟩
    exact ⟨y, hsub (StarMetric.mem_ball_iff.mpr hyd), hyA⟩

end PointToSetDistance

section DiameterAndCantor

variable {X : Type*}

/-- The diameter $\delta(A) = \sup_{x, y \in A} d^\star(x, y) \in [0, \infty]$ of a subset
$A \subseteq X$ in a $\star$-metric space $(X, d^\star)$, with $\delta(\emptyset) = 0$. -/
noncomputable def starDiam (d : X → X → ℝ≥0) (A : Set X) : ℝ≥0∞ :=
  ⨆ (x ∈ A) (y ∈ A), (d x y : ℝ≥0∞)

/-- Unfolding lemma for `starDiam`. -/
lemma starDiam_def (d : X → X → ℝ≥0) (A : Set X) :
    starDiam d A = ⨆ (x ∈ A) (y ∈ A), (d x y : ℝ≥0∞) := by unfold starDiam; rfl

/-- Diameter of the empty set is $0$. -/
@[simp]
lemma starDiam_empty (d : X → X → ℝ≥0) : starDiam d ∅ = 0 := by unfold starDiam; simp

private lemma starDiam_le_iff {d : X → X → ℝ≥0} {A : Set X} {c : ℝ≥0∞} :
    starDiam d A ≤ c ↔ ∀ x ∈ A, ∀ y ∈ A, (d x y : ℝ≥0∞) ≤ c := by
  unfold starDiam; simp only [iSup_le_iff]
private lemma starDiam_mono {d : X → X → ℝ≥0} {A B : Set X} (hAB : A ⊆ B) :
    starDiam d A ≤ starDiam d B :=
  starDiam_le_iff.mpr fun x hx y hy ↦
    (le_iSup₂ (f := fun z (_ : z ∈ B) ↦ (d x z : ℝ≥0∞)) y (hAB hy)).trans
      (le_iSup₂ (f := fun w (_ : w ∈ B) ↦ ⨆ z ∈ B, (d w z : ℝ≥0∞)) x (hAB hx))
private lemma starDiam_le_ofReal {d : X → X → ℝ≥0} {A : Set X} {ε : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ A, (d x y : ℝ) ≤ ε) : starDiam d A ≤ ENNReal.ofReal ε := by
  rw [starDiam_le_iff]; intro x hx y hy
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (h x hx y hy)
private lemma dist_lt_of_starDiam_lt_ofReal {d : X → X → ℝ≥0} {A : Set X} {ε : ℝ}
    (h : starDiam d A < ENNReal.ofReal ε) {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    (d x y : ℝ) < ε := by
  have hle : (d x y : ℝ≥0∞) ≤ starDiam d A :=
    (le_iSup₂ (f := fun z (_ : z ∈ A) ↦ (d x z : ℝ≥0∞)) y hy).trans
      (le_iSup₂ (f := fun w (_ : w ∈ A) ↦ ⨆ z ∈ A, (d w z : ℝ≥0∞)) x hx)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (d x y).coe_nonneg).mp
    (by rw [ENNReal.ofReal_coe_nnreal]; exact lt_of_le_of_lt hle h)
private lemma tendsto_starDiam_zero_of_eventually_le {X : Type*} {d : X → X → ℝ≥0}
    {F : ℕ → Set X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, starDiam d (F n) ≤ ENNReal.ofReal ε) :
    Filter.Tendsto (fun n ↦ starDiam d (F n)) Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro c hc; by_cases htop : c = ⊤
  · subst htop; rcases h 1 zero_lt_one with ⟨K, hK⟩
    exact Filter.eventually_atTop.mpr ⟨K, fun n hn ↦ (hK n hn).trans (by simp)⟩
  · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' htop
    rcases h (c.toReal / 2) (half_pos hc_pos) with ⟨K, hK⟩
    exact Filter.eventually_atTop.mpr ⟨K, fun n hn ↦ (hK n hn).trans
      (((ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (half_lt_self hc_pos)).le.trans
        ENNReal.ofReal_toReal_le)⟩
private lemma iInter_eq_singleton_of_tendsto_starDiam {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hd : StarMetric.IsStarMetric star d) {F : ℕ → Set X}
    (hdiam : Filter.Tendsto (fun n ↦ starDiam d (F n)) Filter.atTop (nhds 0))
    {x₀ : X} (hx₀ : x₀ ∈ ⋂ n, F n) : (⋂ n, F n) = {x₀} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun y hy ↦ ?_⟩
  rw [← hd.eq_zero_iff, ← NNReal.coe_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (d y x₀).coe_nonneg
  rcases Filter.eventually_atTop.mp
    (hdiam.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))) with ⟨k, hk⟩
  have hlt := dist_lt_of_starDiam_lt_ofReal (hk k le_rfl)
    (Set.mem_iInter.mp hy k) (Set.mem_iInter.mp hx₀ k)
  linarith

/-- Cantor's intersection theorem for $\star$-metric spaces: $(X, d^\star)$ is complete if and
only if every decreasing sequence $F_0 \supseteq F_1 \supseteq \cdots$ of nonempty closed subsets
with $\lim_{n \to \infty} \delta(F_n) = 0$ has a singleton intersection. -/
theorem isStarComplete_iff_cantor_intersection {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d) :
    IsStarComplete d ↔
      ∀ F : ℕ → Set X, (∀ n, (F n).Nonempty) →
        (∀ n, @IsClosed X (StarMetric.inducedTopology d) (F n)) → Antitone F →
        Filter.Tendsto (fun n ↦ starDiam d (F n)) Filter.atTop (nhds 0) →
        ∃ x : X, (⋂ n, F n) = {x} := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  constructor
  · intro hcomp F hne hclosed hanti hdiam
    let u : ℕ → X := fun n ↦ (hne n).some
    have hu_mem : ∀ n, u n ∈ F n := fun n ↦ (hne n).some_mem
    have hcauchy : IsStarCauchy d u := fun ε hε ↦ by
      rcases Filter.eventually_atTop.mp
        (hdiam.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))) with ⟨k, hk⟩
      exact ⟨k, fun m hmk n hnk ↦
        dist_lt_of_starDiam_lt_ofReal (hk k le_rfl) (hanti hnk (hu_mem n)) (hanti hmk (hu_mem m))⟩
    rcases hcomp u hcauchy with ⟨x₀, hconv⟩
    have hx₀_inter : x₀ ∈ ⋂ n, F n := by
      rw [Set.mem_iInter]; intro n
      rw [← (hclosed n).closure_eq, closure_eq_setOf_infDist_eq_zero hstar hd,
        Set.mem_ofPred_eq, infDist_eq_zero_iff]
      intro ε hε; rcases hconv ε hε with ⟨k, hk⟩
      exact ⟨u (max n k), hanti (le_max_left n k) (hu_mem _), hk _ (le_max_right n k)⟩
    exact ⟨x₀, iInter_eq_singleton_of_tendsto_starDiam hd hdiam hx₀_inter⟩
  · intro hcantor u hcauchy
    have hidx_ex : ∀ k : ℕ, ∃ l : ℕ,
        ∀ m ≥ l, ∀ n ≥ l, (d (u n) (u m) : ℝ) < 1 / ((k : ℝ) + 1) :=
      fun k ↦ hcauchy (1 / ((k : ℝ) + 1)) (by positivity)
    let l : ℕ → ℕ := Nat.rec (Classical.choose (hidx_ex 0)) fun k prev ↦
      max prev (Classical.choose (hidx_ex (k + 1)))
    have hl_mono : Monotone l := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
    have hl_cauchy : ∀ k : ℕ, ∀ m ≥ l k, ∀ n ≥ l k,
        (d (u n) (u m) : ℝ) < 1 / ((k : ℝ) + 1) := by
      intro k; cases k with
      | zero => exact Classical.choose_spec (hidx_ex 0)
      | succ k =>
          exact fun m hm n hn ↦ Classical.choose_spec (hidx_ex (k + 1)) m
            (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    let F : ℕ → Set X := fun k ↦ @closure X (StarMetric.inducedTopology d) {y | ∃ n ≥ l k, y = u n}
    rcases hcantor F (fun k ↦ ⟨u (l k), subset_closure ⟨l k, le_rfl, rfl⟩⟩)
      (fun _ ↦ isClosed_closure)
      (fun _ _ hk ↦ closure_mono fun _ ⟨n, hn, hy⟩ ↦ ⟨n, (hl_mono hk).trans hn, hy⟩)
      (tendsto_starDiam_zero_of_eventually_le fun ε hε ↦ by
        rcases hstar.exists_iter_lt 3 hε with ⟨ε₁, hε₁, htriple⟩
        rcases exists_nat_one_div_succ_lt hε₁ with ⟨K, hK_lt⟩
        refine ⟨K, fun k hk ↦ starDiam_le_ofReal fun a ha b hb ↦ ?_⟩
        rcases mem_closure_iff_nhds.mp ha (StarMetric.ball d a ε₁)
          (hd.ball_mem_nhds hstar a hε₁) with ⟨_, hxa, m, hm, rfl⟩
        rcases mem_closure_iff_nhds.mp hb (StarMetric.ball d b ε₁)
          (hd.ball_mem_nhds hstar b hε₁) with ⟨_, hyb, n, hn, rfl⟩
        rw [StarMetric.mem_ball_iff] at hxa hyb; rw [hd.symm] at hyb
        have hmn : ((d (u m) (u n) : ℝ≥0) : ℝ) < ε₁ :=
          lt_trans (hl_cauchy k n hn m hm) (lt_of_le_of_lt (one_div_succ_le_of_le hk) hK_lt)
        have hlt : ((d a b : ℝ≥0) : ℝ) < ε :=
          calc ((d a b : ℝ≥0) : ℝ)
              ≤ ((star (star (d a (u m)) (d (u m) (u n))) (d (u n) b) : ℝ≥0) : ℝ) :=
                NNReal.coe_le_coe.mpr (hd.triangle_four hstar a (u m) (u n) b)
            _ = (([d a (u m), d (u m) (u n), d (u n) b].foldr star 0 : ℝ≥0) : ℝ) := by
                simp [hstar.assoc, hstar.zero_right]
            _ < ε := htriple [d a (u m), d (u m) (u n), d (u n) b] (by simp) fun w hw ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl | rfl <;> assumption
        exact hlt.le) with ⟨x₀, hx₀⟩
    refine ⟨x₀, fun ε hε ↦ ?_⟩; rcases hstar.exists_mul_lt hε with ⟨ε₁, hε₁, hmul⟩
    rcases exists_nat_one_div_succ_lt hε₁ with ⟨k, hk_lt⟩
    rcases mem_closure_iff_nhds.mp (Set.mem_iInter.mp (hx₀ ▸ Set.mem_singleton x₀) k)
      (StarMetric.ball d x₀ ε₁) (hd.ball_mem_nhds hstar x₀ hε₁) with ⟨_, hy_ball, m, hm, rfl⟩
    exact ⟨l k, fun n hn ↦ lt_of_le_of_lt (NNReal.coe_le_coe.mpr (hd.triangle x₀ (u n) (u m)))
      (hmul _ _ (StarMetric.mem_ball_iff.mp hy_ball) (lt_trans (hl_cauchy k n hn m hm) hk_lt))⟩

/-- Finite intersection property characterization of completeness: a $\star$-metric space
$(X, d^\star)$ is complete if and only if every family $\mathscr{F}$ of closed subsets of $X$
having the finite intersection property and containing sets of arbitrarily small diameter has
nonempty intersection. -/
theorem isStarComplete_iff_fip {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : X → X → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : StarMetric.IsStarMetric star d) :
    IsStarComplete d ↔
      ∀ ℱ : Set (Set X), (∀ F ∈ ℱ, @IsClosed X (StarMetric.inducedTopology d) F) →
        (∀ 𝒢 : Finset (Set X), (𝒢 : Set (Set X)) ⊆ ℱ → (⋂ F ∈ 𝒢, F).Nonempty) →
        (∀ ε : ℝ, 0 < ε → ∃ F ∈ ℱ, starDiam d F < ENNReal.ofReal ε) →
        (⋂₀ ℱ).Nonempty := by
  classical
  let : TopologicalSpace X := StarMetric.inducedTopology d
  constructor
  · intro hcomp ℱ hclosed hfip hsmall
    have hcantor := (isStarComplete_iff_cantor_intersection hstar hd).mp hcomp
    choose G hG_mem hG_diam using fun j : ℕ ↦ hsmall (1 / ((j : ℝ) + 1)) (by positivity)
    let F : ℕ → Set X := fun n ↦ ⋂ j ∈ Finset.range (n + 1), G j
    have hF_closed : ∀ n, @IsClosed X (StarMetric.inducedTopology d) (F n) := fun n ↦
      @isClosed_biInter _ _ (StarMetric.inducedTopology d) _ _ fun j _ ↦ hclosed (G j) (hG_mem j)
    have hF_anti : Antitone F := fun _ _ hmn ↦
      Set.biInter_mono (Finset.range_mono (Nat.add_le_add_right hmn 1)) fun _ _ ↦ Set.Subset.rfl
    have hF_diam : Filter.Tendsto (fun n ↦ starDiam d (F n)) Filter.atTop (nhds 0) :=
      tendsto_starDiam_zero_of_eventually_le fun ε hε ↦ by
        rcases exists_nat_one_div_succ_lt hε with ⟨N, hN_lt⟩
        exact ⟨N, fun n hn ↦ (starDiam_mono (Set.biInter_subset_of_mem
          (Finset.mem_range.mpr (Nat.lt_succ_self n)))).trans ((hG_diam n).le.trans
          (ENNReal.ofReal_le_ofReal ((one_div_succ_le_of_le hn).trans hN_lt.le)))⟩
    have hex_pt : ∀ H ∈ ℱ, ∃ y : X, (⋂ n, H ∩ F n) = {y} := fun H hH ↦
      hcantor (fun n ↦ H ∩ F n) (fun n ↦ by
        rcases hfip (insert H ((Finset.range (n + 1)).image G)) (by
          rintro K hK; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hK) with rfl | hK'
          · exact hH
          · rcases Finset.mem_image.mp hK' with ⟨j, _, rfl⟩; exact hG_mem j) with ⟨z, hz⟩
        exact ⟨z, Set.mem_iInter₂.mp hz H (Finset.mem_insert_self _ _),
          Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hz (G j)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem G hj))⟩)
        (fun n ↦ (hclosed H hH).inter (hF_closed n))
        (fun _ _ hmn ↦ Set.inter_subset_inter_right H (hF_anti hmn))
        (tendsto_starDiam_zero_of_eventually_le fun ε hε ↦ by
          rcases Filter.eventually_atTop.mp
            (hF_diam.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))) with ⟨K, hK⟩
          exact ⟨K, fun n hn ↦ (starDiam_mono Set.inter_subset_right).trans (hK n hn).le⟩)
    rcases hex_pt (G 0) (hG_mem 0) with ⟨x, hx⟩
    refine ⟨x, Set.mem_sInter.mpr fun H hH ↦ ?_⟩
    rcases hex_pt H hH with ⟨y, hy⟩
    have hy_mem : y ∈ ⋂ n, H ∩ F n := hy ▸ Set.mem_singleton y
    have hyG0 : y ∈ ⋂ n, G 0 ∩ F n := Set.mem_iInter.mpr fun n ↦
      ⟨Set.mem_iInter₂.mp (Set.mem_iInter.mp hy_mem n).2 0 (Finset.mem_range.mpr (Nat.succ_pos n)),
       (Set.mem_iInter.mp hy_mem n).2⟩
    rw [hx, Set.mem_singleton_iff] at hyG0; exact hyG0 ▸ (Set.mem_iInter.mp hy_mem 0).1
  · intro hfip_all; rw [isStarComplete_iff_cantor_intersection hstar hd]
    intro F hne hclosed hanti hdiam
    rcases hfip_all (Set.range F) (by rintro _ ⟨n, rfl⟩; exact hclosed n)
      (fun 𝒢 h𝒢 ↦ by
        by_cases h𝒢_ne : 𝒢.Nonempty
        · have hex : ∀ H ∈ 𝒢, ∃ n : ℕ, F n = H := fun H hH ↦ h𝒢 hH
          let N : ℕ := 𝒢.sup fun H ↦ if hH : H ∈ 𝒢 then Classical.choose (hex H hH) else 0
          rcases hne N with ⟨z, hzN⟩
          refine ⟨z, Set.mem_iInter₂.mpr fun H hH ↦ ?_⟩
          have hleN : Classical.choose (hex H hH) ≤ N := by
            simpa [hH] using Finset.le_sup
              (f := fun K ↦ if hK : K ∈ 𝒢 then Classical.choose (hex K hK) else 0) hH
          rw [← Classical.choose_spec (hex H hH)]; exact hanti hleN hzN
        · rw [Finset.not_nonempty_iff_eq_empty] at h𝒢_ne; subst h𝒢_ne
          rcases hne 0 with ⟨z, _⟩; exact ⟨z, by simp⟩)
      (fun ε hε ↦ by
        rcases Filter.eventually_atTop.mp
          (hdiam.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))) with ⟨n, hn⟩
        exact ⟨F n, ⟨n, rfl⟩, hn n le_rfl⟩) with ⟨x₀, hx₀⟩
    exact ⟨x₀, iInter_eq_singleton_of_tendsto_starDiam hd hdiam
      (Set.mem_iInter.mpr fun n ↦ Set.mem_sInter.mp hx₀ (F n) ⟨n, rfl⟩)⟩

end DiameterAndCantor

section SubspacesProductsAndBaire

private def closedBall {X : Type*} (d : X → X → ℝ≥0) (x : X) (r : ℝ) : Set X :=
  {y | (d x y : ℝ) ≤ r}
private lemma isClosed_setOf_dist_le {X Y : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} {dY : Y → Y → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : StarMetric.IsStarMetric star d) (f : Y → X)
    (hiso : ∀ a b : Y, dY a b = d (f a) (f b)) (x : X) (r : ℝ) :
    @IsClosed Y (StarMetric.inducedTopology dY) {y : Y | (d x (f y) : ℝ) ≤ r} := by
  let : TopologicalSpace Y := StarMetric.inducedTopology dY
  rw [← isOpen_compl_iff, StarMetric.isOpen_inducedTopology_iff]
  intro z hz; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
  by_cases hr : r < 0
  · exact ⟨1, zero_lt_one, fun y _ hle ↦ by
      simp only [Set.mem_ofPred_eq] at hle; linarith [(d x (f y)).coe_nonneg]⟩
  · push Not at hr; let a₀ : ℝ≥0 := ⟨r, hr⟩
    have hcont : ContinuousAt (fun b : ℝ≥0 ↦ ((star a₀ b : ℝ≥0) : ℝ)) 0 :=
      (NNReal.continuous_coe.comp (hstar.continuous_right a₀)).continuousAt
    have h0 : ((star a₀ 0 : ℝ≥0) : ℝ) < (d x (f z) : ℝ) := by rw [hstar.zero_right]; exact hz
    rcases Metric.eventually_nhds_iff.mp
      (hcont.eventually (Iio_mem_nhds h0)) with ⟨δ, hδ, hδ_lt⟩
    refine ⟨δ, hδ, fun y hy hy_mem ↦ ?_⟩
    rw [StarMetric.mem_ball_iff, hiso, hd.symm] at hy
    have hy_nn : dist (d (f y) (f z)) 0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (d (f y) (f z)).coe_nonneg]
      exact hy
    have hlt_xz : ((d x (f z) : ℝ≥0) : ℝ) < (d x (f z) : ℝ) :=
      calc ((d x (f z) : ℝ≥0) : ℝ)
          ≤ ((star (d x (f y)) (d (f y) (f z)) : ℝ≥0) : ℝ) :=
            NNReal.coe_le_coe.mpr (hd.triangle x (f z) (f y))
        _ ≤ ((star a₀ (d (f y) (f z)) : ℝ≥0) : ℝ) :=
            NNReal.coe_le_coe.mpr (hstar.mono_left (NNReal.coe_le_coe.mp hy_mem) (d (f y) (f z)))
        _ < (d x (f z) : ℝ) := hδ_lt hy_nn
    exact lt_irrefl _ hlt_xz

/-- A subspace $(M, d^\star|_{M \times M})$ of a complete $\star$-metric space $(X, d^\star)$ is
complete if and only if $M$ is closed in $(X, \mathscr{T}_{d^\star})$. -/
theorem isStarComplete_subspace_iff_isClosed {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : StarMetric.IsStarMetric star d) (hcomp : IsStarComplete d) (M : Set X) :
    IsStarComplete (subspaceDist d M) ↔ @IsClosed X (StarMetric.inducedTopology d) M := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  constructor
  · intro hcompM; rw [← closure_subset_iff_isClosed]; intro x hx
    let F : ℕ → Set M := fun n ↦ {y : M | (d x y.1 : ℝ) ≤ 1 / ((n : ℝ) + 1)}
    rcases ((isStarComplete_iff_cantor_intersection hstar (isStarMetric_subspaceDist hd M)).mp
      hcompM F (fun n ↦ by
        rcases mem_closure_iff_nhds.mp hx (StarMetric.ball d x (1 / ((n : ℝ) + 1)))
          (hd.ball_mem_nhds hstar x (by positivity)) with ⟨y, hyball, hyM⟩
        exact ⟨⟨y, hyM⟩, (StarMetric.mem_ball_iff.mp hyball).le⟩)
      (fun n ↦ isClosed_setOf_dist_le hstar hd Subtype.val
        (fun a b ↦ subspaceDist_apply a b) x (1 / ((n : ℝ) + 1)))
      (fun _ _ hmn _ hy ↦ le_trans hy (one_div_succ_le_of_le hmn))
      (tendsto_starDiam_zero_of_eventually_le fun ε hε ↦ by
        rcases hstar.exists_mul_lt hε with ⟨ε₁, hε₁, hmul⟩
        rcases exists_nat_one_div_succ_lt hε₁ with ⟨K, hK_lt⟩
        refine ⟨K, fun n hn ↦ starDiam_le_ofReal fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
        have hn_lt : 1 / ((n : ℝ) + 1) < ε₁ := lt_of_le_of_lt (one_div_succ_le_of_le hn) hK_lt
        have h1 : (d y₁.1 x : ℝ) < ε₁ := by rw [hd.symm]; exact lt_of_le_of_lt hy₁ hn_lt
        rw [subspaceDist_apply]
        exact (lt_of_le_of_lt (NNReal.coe_le_coe.mpr (hd.triangle y₁.1 y₂.1 x))
          (hmul _ _ h1 (lt_of_le_of_lt hy₂ hn_lt))).le)) with ⟨y₀, hy₀⟩
    have hd_zero : d x y₀.1 = 0 := by
      rw [← NNReal.coe_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (d x y₀.1).coe_nonneg
      rcases exists_nat_one_div_succ_lt hε with ⟨n, hn_lt⟩
      have hle : (d x y₀.1 : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
        Set.mem_iInter.mp (hy₀ ▸ Set.mem_singleton y₀) n
      linarith
    rw [hd.eq_zero_iff.mp hd_zero]; exact y₀.2
  · intro hM u hcauchy
    simp only [isStarCauchy_iff, subspaceDist_apply] at hcauchy
    rcases hcomp (fun n ↦ (u n).1) hcauchy with ⟨x, hconv⟩
    exact ⟨⟨x, hM.mem_of_tendsto ((tendsto_inducedTopology_iff_starConvergesTo hstar hd).mpr hconv)
      (Filter.Eventually.of_forall fun n ↦ (u n).2)⟩,
      by simpa only [starConvergesTo_iff, subspaceDist_apply] using hconv⟩

private lemma isStarComplete_of_closed_embed {Y Z : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d₁ : Y → Y → ℝ≥0} {d₂ : Z → Z → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd₂ : StarMetric.IsStarMetric star d₂)
    (emb : Y → Z) (he : ∀ u v : Y, d₂ (emb u) (emb v) = d₁ u v)
    (hclosed : @IsClosed Z (StarMetric.inducedTopology d₂) (Set.range emb))
    (hcomp : IsStarComplete d₂) : IsStarComplete d₁ := by
  have hsub := (isStarComplete_subspace_iff_isClosed hstar hd₂ hcomp (Set.range emb)).mpr hclosed
  intro u hcauchy
  rcases hsub (fun n ↦ ⟨emb (u n), ⟨u n, rfl⟩⟩) (fun ε hε ↦ by
    rcases hcauchy ε hε with ⟨k, hk⟩
    exact ⟨k, fun m hmk n hnk ↦ by rw [subspaceDist_apply, he]; exact hk m hmk n hnk⟩) with
    ⟨⟨_, ⟨x, rfl⟩⟩, hconv⟩
  refine ⟨x, fun ε hε ↦ ?_⟩; rcases hconv ε hε with ⟨k, hk⟩
  exact ⟨k, fun n hn ↦ by have hlt := hk n hn; rw [subspaceDist_apply, he] at hlt; exact hlt⟩
private lemma isClosed_range_update_pi {n : ℕ} {X : Fin n → Type*}
    {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : ∀ i, X i → X i → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : ∀ i, StarMetric.IsStarMetric star (d i))
    (x₀ : ∀ i, X i) (i₀ : Fin n) :
    @IsClosed (∀ i, X i) (@Pi.topologicalSpace (Fin n) X (fun i ↦ StarMetric.inducedTopology (d i)))
      (Set.range (Function.update x₀ i₀)) := by
  classical
  let : ∀ i, TopologicalSpace (X i) := fun i ↦ StarMetric.inducedTopology (d i)
  have heq : Set.range (Function.update x₀ i₀) =
      ⋂ (i : Fin n) (_ : i ≠ i₀), (fun y : ∀ j, X j ↦ y i) ⁻¹' ({x₀ i} : Set (X i)) := by
    ext y; simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨by rintro ⟨a, rfl⟩ i hi; exact Function.update_of_ne hi a x₀, fun hall ↦ ⟨y i₀, ?_⟩⟩
    ext i; by_cases hi : i = i₀
    · subst hi; simp
    · rw [Function.update_of_ne hi, hall i hi]
  rw [heq]; refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
  have hsing : ({x₀ i} : Set (X i)) = closedBall (d i) (x₀ i) 0 := by
    ext z; simp only [Set.mem_singleton_iff, closedBall, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by subst h; simp [(hd i).self],
      fun h ↦ ((hd i).eq_zero_iff.mp (NNReal.eq (le_antisymm h (d i (x₀ i) z).coe_nonneg))).symm⟩
  rw [hsing]
  exact (isClosed_setOf_dist_le hstar (hd i) id (fun _ _ ↦ rfl) (x₀ i) 0).preimage
    (continuous_apply i)
private lemma le_prodStarDist {n : ℕ} {X : Fin n → Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : ∀ i, X i → X i → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (x y : ∀ i, X i) (i : Fin n) : d i (x i) (y i) ≤ prodStarDist star d x y := by
  rw [prodStarDist_apply]
  have hmem : d i (x i) (y i) ∈ (List.finRange n).map fun j ↦ d j (x j) (y j) :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  generalize ((List.finRange n).map fun j ↦ d j (x j) (y j)) = l at hmem ⊢
  induction l with
  | nil => simp at hmem
  | cons a tl ih =>
    simp only [List.foldr_cons]; rcases List.mem_cons.mp hmem with rfl | htl
    · exact hstar.left_le _ _
    · exact (ih htl).trans (hstar.right_le a _)
private lemma prodStarDist_update_eq {n : ℕ} {X : Fin n → Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : ∀ i, X i → X i → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : ∀ i, StarMetric.IsStarMetric star (d i))
    (x₀ : ∀ i, X i) (i₀ : Fin n) (u v : X i₀) :
    prodStarDist star d (Function.update x₀ i₀ u) (Function.update x₀ i₀ v) = d i₀ u v := by
  rw [prodStarDist_apply]
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : i₀ ∈ List.finRange n := List.mem_finRange i₀
  have hzero : ∀ i, i ≠ i₀ → d i (Function.update x₀ i₀ u i) (Function.update x₀ i₀ v i) = 0 :=
    fun i hi ↦ by simp [Function.update_of_ne hi, (hd i).self]
  generalize List.finRange n = l at hnodup hmem ⊢
  induction l with
  | nil => simp at hmem
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons]; rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · have htl_zero :
          (tl.map fun i ↦ d i (Function.update x₀ i₀ u i) (Function.update x₀ i₀ v i)).foldr
            star 0 = 0 := by
        have hnodup' := hnodup.2; have hnotmem := hnodup.1; clear ih hnodup hmem
        induction tl with
        | nil => rfl
        | cons b tl' ih' =>
          rw [List.nodup_cons] at hnodup'; simp only [List.mem_cons, not_or] at hnotmem
          simp only [List.map_cons, List.foldr_cons]
          rw [hzero b (Ne.symm hnotmem.1), hstar.zero_left]; exact ih' hnodup'.2 hnotmem.2
      rw [htl_zero, hstar.zero_right]; simp
    · rw [hzero a fun ha ↦ hnodup.1 (ha ▸ htl), hstar.zero_left]; exact ih hnodup.2 htl

/-- A finite Cartesian product $\prod_{i=1}^n X_i$ of nonempty $\star$-metric spaces equipped with
$d_T^\star$ is complete if and only if every factor $(X_i, d_i^\star)$ is complete. -/
theorem isStarComplete_prodStarDist_iff {n : ℕ} {X : Fin n → Type*} [∀ i, Nonempty (X i)]
    {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : ∀ i, X i → X i → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : ∀ i, StarMetric.IsStarMetric star (d i)) :
    IsStarComplete (prodStarDist star d) ↔ ∀ i, IsStarComplete (d i) := by
  classical
  constructor
  · intro hcomp i₀; let x₀ : ∀ i, X i := fun i ↦ Classical.arbitrary (X i)
    have hclosed : @IsClosed (∀ i, X i) (StarMetric.inducedTopology (prodStarDist star d))
        (Set.range (Function.update x₀ i₀)) := by
      rw [inducedTopology_prodStarDist_eq hstar hd]; exact isClosed_range_update_pi hstar hd x₀ i₀
    exact isStarComplete_of_closed_embed hstar (isStarMetric_prodStarDist hstar hd)
      (Function.update x₀ i₀) (prodStarDist_update_eq hstar hd x₀ i₀) hclosed hcomp
  · intro hcomp y hcauchy
    choose x₀ hx₀ using fun i : Fin n ↦ hcomp i (fun k ↦ y k i) fun ε hε ↦ by
      rcases hcauchy ε hε with ⟨K, hK⟩
      exact ⟨K, fun m hm k hk ↦ lt_of_le_of_lt
        (NNReal.coe_le_coe.mpr (le_prodStarDist hstar (y k) (y m) i)) (hK m hm k hk)⟩
    refine ⟨x₀, fun ε hε ↦ ?_⟩; rcases hstar.exists_iter_lt n hε with ⟨ε₁, hε₁, hiter⟩
    choose K hK using fun i ↦ hx₀ i ε₁ hε₁
    refine ⟨Finset.univ.sup K, fun k hk ↦ ?_⟩; rw [prodStarDist_apply]
    refine hiter _ (by simp) fun a ha ↦ ?_
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hK i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)

/-- A finite Cartesian product $\prod_{i=1}^n X_i$ of nonempty $\star$-metric spaces equipped with
$d_{\max}^\star$ is complete if and only if every factor $(X_i, d_i^\star)$ is complete. -/
theorem isStarComplete_prodMaxDist_iff {n : ℕ} {X : Fin n → Type*} [∀ i, Nonempty (X i)]
    {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : ∀ i, X i → X i → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : ∀ i, StarMetric.IsStarMetric star (d i)) :
    IsStarComplete (prodMaxDist d) ↔ ∀ i, IsStarComplete (d i) := by
  classical
  constructor
  · intro hcomp i₀; let x₀ : ∀ i, X i := fun i ↦ Classical.arbitrary (X i)
    have hclosed : @IsClosed (∀ i, X i) (StarMetric.inducedTopology (prodMaxDist d))
        (Set.range (Function.update x₀ i₀)) := by
      rw [inducedTopology_prodMaxDist_eq hstar hd]; exact isClosed_range_update_pi hstar hd x₀ i₀
    refine isStarComplete_of_closed_embed hstar (isStarMetric_prodMaxDist hstar hd)
      (Function.update x₀ i₀) (fun u v ↦ ?_) hclosed hcomp
    rw [prodMaxDist_apply]; apply le_antisymm
    · refine Finset.sup_le fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [Function.update_of_ne hi, (hd i).self]
    · simpa using Finset.le_sup
        (f := fun i ↦ d i (Function.update x₀ i₀ u i) (Function.update x₀ i₀ v i))
        (Finset.mem_univ i₀)
  · intro hcomp y hcauchy
    choose x₀ hx₀ using fun i : Fin n ↦ hcomp i (fun k ↦ y k i) fun ε hε ↦ by
      rcases hcauchy ε hε with ⟨K, hK⟩
      refine ⟨K, fun m hm k hk ↦ lt_of_le_of_lt (NNReal.coe_le_coe.mpr ?_) (hK m hm k hk)⟩
      rw [prodMaxDist_apply]
      exact Finset.le_sup (f := fun j ↦ d j (y k j) (y m j)) (Finset.mem_univ i)
    refine ⟨x₀, fun ε hε ↦ ?_⟩; choose K hK using fun i ↦ hx₀ i ε hε
    refine ⟨Finset.univ.sup K, fun k hk ↦ ?_⟩
    let ε₀ : ℝ≥0 := ⟨ε, hε.le⟩; change prodMaxDist d x₀ (y k) < ε₀
    rw [prodMaxDist_apply, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < ε₀ from hε)]
    exact fun i _ ↦ hK i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)

/-- A disjoint union $\bigoplus_{\alpha \in A} X_\alpha$ of $1$-bounded $\star$-metric spaces
equipped with $d_q^\star$ is complete if and only if every summand $(X_\alpha, d_\alpha^\star)$ is
complete. -/
theorem isStarComplete_sigmaStarDist_iff {A : Type*} {X : A → Type*}
    {star : ℝ≥0 → ℝ≥0 → ℝ≥0} {d : ∀ α, X α → X α → ℝ≥0}
    (hstar : StarMetric.IsTDefiner star) (hd : ∀ α, StarMetric.IsStarMetric star (d α))
    (hbnd : ∀ α x y, d α x y ≤ 1) :
    IsStarComplete (sigmaStarDist d) ↔ ∀ α, IsStarComplete (d α) := by
  classical
  constructor
  · intro hcomp α
    have hclosed : @IsClosed ((β : A) × X β) (StarMetric.inducedTopology (sigmaStarDist d))
        (Set.range (Sigma.mk α)) := by
      rw [inducedTopology_sigmaStarDist_eq d]
      let : ∀ β, TopologicalSpace (X β) := fun β ↦ StarMetric.inducedTopology (d β)
      rw [isClosed_sigma_iff]; intro β; by_cases hβα : β = α
      · subst hβα; rw [show (Sigma.mk β ⁻¹' Set.range (Sigma.mk β) : Set (X β)) = Set.univ by
          ext x; simp]; exact isClosed_univ
      · rw [show (Sigma.mk β ⁻¹' Set.range (Sigma.mk α) : Set (X β)) = ∅ by
          ext x; simp [hβα]]; exact isClosed_empty
    exact isStarComplete_of_closed_embed hstar (isStarMetric_sigmaStarDist hstar hd hbnd)
      (Sigma.mk α) (sigmaStarDist_mk_same α) hclosed hcomp
  · intro hcomp u hcauchy
    rcases hcauchy 1 zero_lt_one with ⟨k₀, hk₀⟩; let α₀ : A := (u k₀).1
    have hfst : ∀ n ≥ k₀, (u n).1 = α₀ := fun n hn ↦ by
      by_contra hne; have hlt := hk₀ k₀ le_rfl n hn
      have hdist : sigmaStarDist d (u n) (u k₀) = 1 := by
        cases h1 : u n with | mk α₁ x₁ => cases h2 : u k₀ with | mk α₂ x₂ =>
          exact sigmaStarDist_mk_of_ne (fun h ↦ hne (by simp [α₀, h1, h2, h])) x₁ x₂
      rw [hdist, NNReal.coe_one] at hlt; exact lt_irrefl _ hlt
    let v : ℕ → X α₀ := fun m ↦ (hfst (m + k₀) (Nat.le_add_left k₀ m)) ▸ (u (m + k₀)).2
    have huv : ∀ m, (⟨α₀, v m⟩ : (α : A) × X α) = u (m + k₀) := fun m ↦
      Sigma.ext (hfst (m + k₀) (Nat.le_add_left k₀ m)).symm (eqRec_heq _ _)
    rcases hcomp α₀ v (fun ε hε ↦ by
      rcases hcauchy ε hε with ⟨K, hK⟩; refine ⟨K, fun m hm n hn ↦ ?_⟩
      have hlt := hK (m + k₀) (Nat.le_add_right_of_le hm) (n + k₀) (Nat.le_add_right_of_le hn)
      rwa [← huv n, ← huv m, sigmaStarDist_mk_same] at hlt) with ⟨x₀, hconv⟩
    refine ⟨⟨α₀, x₀⟩, fun ε hε ↦ ?_⟩; rcases hconv ε hε with ⟨K, hK⟩
    refine ⟨K + k₀, fun n hn ↦ ?_⟩
    have hsub : n - k₀ + k₀ = n := Nat.sub_add_cancel ((Nat.le_add_left k₀ K).trans hn)
    have hlt := hK (n - k₀) (Nat.le_sub_of_add_le hn)
    rw [← sigmaStarDist_mk_same (d := d) α₀ x₀ (v (n - k₀)), huv (n - k₀), hsub] at hlt; exact hlt

private lemma exists_closedBall_subset_of_isOpen {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : StarMetric.IsStarMetric star d) {x : X} {W : Set X}
    (hW : @IsOpen X (StarMetric.inducedTopology d) W) (hxW : x ∈ W)
    {bound : ℝ} (hbound : 0 < bound) :
    ∃ r : ℝ, 0 < r ∧ r ≤ bound ∧ closedBall d x r ⊆ W ∧
      starDiam d (closedBall d x r) ≤ ENNReal.ofReal bound := by
  rcases (StarMetric.isOpen_inducedTopology_iff.mp hW) x hxW with ⟨ρ, hρ, hρ_sub⟩
  rcases hstar.exists_mul_lt hbound with ⟨r₁, hr₁, hmul⟩
  let r : ℝ := min (min (ρ / 2) (bound / 2)) (r₁ / 2)
  refine ⟨r, lt_min (lt_min (half_pos hρ) (half_pos hbound)) (half_pos hr₁),
    (min_le_left _ _).trans ((min_le_right _ _).trans (half_lt_self hbound).le),
    fun y hy ↦ hρ_sub (StarMetric.mem_ball_iff.mpr (lt_of_le_of_lt hy
      (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hρ)))),
    starDiam_le_ofReal fun y hy z hz ↦ ?_⟩
  have hr_lt_r₁ : r < r₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁)
  have hyx : (d y x : ℝ) < r₁ := by rw [hd.symm]; exact lt_of_le_of_lt hy hr_lt_r₁
  exact (lt_of_le_of_lt (NNReal.coe_le_coe.mpr (hd.triangle y z x))
    (hmul _ _ hyx (lt_of_le_of_lt hz hr_lt_r₁))).le

/-- Baire category theorem for complete $\star$-metric spaces: in a complete $\star$-metric space
$(X, d^\star)$, the intersection $\bigcap_{n=0}^\infty A_n$ of any sequence of dense open subsets
is dense in $(X, \mathscr{T}_{d^\star})$. -/
theorem dense_iInter_of_isOpen_of_dense {X : Type*} {star : ℝ≥0 → ℝ≥0 → ℝ≥0}
    {d : X → X → ℝ≥0} (hstar : StarMetric.IsTDefiner star)
    (hd : StarMetric.IsStarMetric star d) (hcomp : IsStarComplete d) (A : ℕ → Set X)
    (hopen : ∀ n, @IsOpen X (StarMetric.inducedTopology d) (A n))
    (hdense : ∀ n, @Dense X (StarMetric.inducedTopology d) (A n)) :
    @Dense X (StarMetric.inducedTopology d) (⋂ n, A n) := by
  let : TopologicalSpace X := StarMetric.inducedTopology d
  rw [dense_iff_inter_open]; intro U hU hUne
  let State : ℕ → Type _ := fun n ↦ Σ' (x : X) (r : ℝ),
    0 < r ∧ closedBall d x r ⊆ A n ∩ U ∧
      starDiam d (closedBall d x r) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have h0_ne : (A 0 ∩ U).Nonempty := by
    rw [Set.inter_comm]; exact (hdense 0).inter_open_nonempty U hU hUne
  have h0_ex := exists_closedBall_subset_of_isOpen hstar hd ((hopen 0).inter hU) h0_ne.some_mem
    (show (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) by positivity)
  let s₀ : State 0 := ⟨h0_ne.some, Classical.choose h0_ex, (Classical.choose_spec h0_ex).1,
    (Classical.choose_spec h0_ex).2.2.1, (Classical.choose_spec h0_ex).2.2.2⟩
  have hstep : ∀ (n : ℕ) (s : State n),
      ∃ s' : State (n + 1), closedBall d s'.1 s'.2.1 ⊆ closedBall d s.1 s.2.1 := fun n s ↦ by
    let V : Set X := @interior X (StarMetric.inducedTopology d) (StarMetric.ball d s.1 s.2.1)
    have hAV_ne : (A (n + 1) ∩ V).Nonempty := by
      rw [Set.inter_comm]; exact (hdense (n + 1)).inter_open_nonempty V isOpen_interior
        ⟨s.1, mem_interior_iff_mem_nhds.mpr (hd.ball_mem_nhds hstar s.1 s.2.2.1)⟩
    rcases exists_closedBall_subset_of_isOpen hstar hd ((hopen (n + 1)).inter isOpen_interior)
      hAV_ne.some_mem (show (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1) by positivity) with
      ⟨r', hr', _, hsub', hdiam'⟩
    have hV_sub : V ⊆ closedBall d s.1 s.2.1 := fun _ hy ↦
      (StarMetric.mem_ball_iff.mp (interior_subset hy)).le
    exact ⟨⟨hAV_ne.some, r', hr', fun _ hy ↦ ⟨(hsub' hy).1, (s.2.2.2.1 (hV_sub (hsub' hy).2)).2⟩,
      hdiam'⟩, fun _ hy ↦ hV_sub (hsub' hy).2⟩
  let st : ∀ n : ℕ, State n := Nat.rec s₀ fun n s ↦ Classical.choose (hstep n s)
  let F : ℕ → Set X := fun n ↦ closedBall d (st n).1 (st n).2.1
  rcases ((isStarComplete_iff_cantor_intersection hstar hd).mp hcomp
    F (fun n ↦ ⟨(st n).1, by simp [F, closedBall, hd.self, (st n).2.2.1.le]⟩)
    (fun n ↦ isClosed_setOf_dist_le hstar hd id (fun _ _ ↦ rfl) (st n).1 (st n).2.1)
    (antitone_nat_of_succ_le fun n ↦ Classical.choose_spec (hstep n (st n)))
    (tendsto_starDiam_zero_of_eventually_le fun ε hε ↦ by
      rcases exists_nat_one_div_succ_lt hε with ⟨K, hK_lt⟩
      exact ⟨K, fun n hn ↦ (st n).2.2.2.2.trans
        (ENNReal.ofReal_le_ofReal ((one_div_succ_le_of_le hn).trans hK_lt.le))⟩)) with ⟨z, hz⟩
  have hz_mem : ∀ n, z ∈ F n := fun n ↦ Set.mem_iInter.mp (hz ▸ Set.mem_singleton z) n
  exact ⟨z, ((st 0).2.2.2.1 (hz_mem 0)).2, Set.mem_iInter.mpr fun n ↦ ((st n).2.2.2.1 (hz_mem n)).1⟩

end SubspacesProductsAndBaire

end Papers.arxiv_2111_14752
