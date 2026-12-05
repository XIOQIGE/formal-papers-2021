module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Ajay K. Sharma, Vivek Kumar,
   "Weighted composition operators between weighted Hardy spaces on rooted trees",
   arXiv:2112.08323v1, https://arxiv.org/abs/2112.08323. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Discrete Weighted Hardy Spaces on Rooted Trees: Geometry and Carrier

This module formalizes the geometric setup on infinite locally finite rooted trees and the carrier
and vector-space structure of the discrete weighted Hardy spaces $\mathbb{T}_{\sigma,p}$
($0 < p \le \infty$) from Sections 1 and 2 of P. Muthukumar, Ajay K. Sharma, and Vivek Kumar,
*Weighted composition operators between weighted Hardy spaces on rooted trees*
(`arXiv:2112.08323v1`).

## Main declarations

* `Papers.arxiv_2112_08323.levelSphere`, `Papers.arxiv_2112_08323.levelCard`: finite sphere
  $D_n = \{x \in V \mid \mathrm{dist}(o, x) = n\}$ and its cardinality $c_n = |D_n|$ on a locally
  finite rooted tree, together with nonemptiness (`levelCard_pos`) and ball finiteness.
* `Papers.arxiv_2112_08323.IsWeight`: positive weight functions $\sigma : V \to \mathbb{R}$
  ($\sigma(x) > 0$ for all $x \in V$).
* `Papers.arxiv_2112_08323.levelMean`: level $p$-mean
  $M_{\sigma,p}(n, f) = \left(\frac{1}{c_n} \sum_{|x|=n} \sigma(x)^p \|f(x)\|^p\right)^{1/p}$.
* `Papers.arxiv_2112_08323.MemWeightedTreeHardy`, `Papers.arxiv_2112_08323.hardyNorm`:
  membership predicate and norm/quasi-norm $\|f\|_{\sigma,p}$ on functions $V \to \mathbb{C}$.
* `Papers.arxiv_2112_08323.WeightedTreeHardy`, `Papers.arxiv_2112_08323.TreeHardy`: the
  discrete weighted Hardy space $\mathbb{T}_{\sigma,p}$ and unweighted discrete Hardy space
  $\mathbb{T}_p = \mathbb{T}_{1,p}$, equipped with `AddCommGroup` and `Module ℂ`.

## Source correspondence

* `main.tex`,  (lines 293–322) and
   (lines 324–366).

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_08323

/-! ### Rooted tree spheres and level cardinalities -/

private theorem finite_edist_eq {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) :
    ∀ n : ℕ, {x : V | T.edist o x = n}.Finite
  | 0 => by
    refine (Set.finite_singleton o).subset fun x hx ↦ ?_
    change T.edist o x = 0 at hx
    rw [SimpleGraph.edist_eq_zero_iff] at hx
    exact Set.mem_singleton_iff.mpr hx.symm
  | n + 1 => by
    refine ((finite_edist_eq T o n).biUnion fun y _ ↦ Set.toFinite (T.neighborSet y)).subset ?_
    intro x hx
    change T.edist o x = ((n + 1 : ℕ) : ℕ∞) at hx
    obtain ⟨p, hp⟩ := T.exists_walk_of_edist_eq_coe hx
    have hrev : p.reverse.length = n + 1 := by simp [hp]
    cases hwalk : p.reverse with
    | nil => simp [hwalk] at hrev
    | @cons _ y _ hadj q =>
      have hq_eq : q.length = n := by
        simp [hwalk] at hrev
        omega
      have hqlen : q.reverse.length = n := by simp [hq_eq]
      have hed_le : T.edist o y ≤ n := by
        simpa [hqlen] using T.edist_le q.reverse
      have hed_eq : T.edist o y = n := by
        refine le_antisymm hed_le (not_lt.mp fun hlt ↦ ?_)
        have htri : T.edist o x ≤ T.edist o y + T.edist y x := T.edist_triangle
        have hadj_ed : T.edist y x ≤ 1 := by
          rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
          exact Or.inl hadj.symm
        have hle : T.edist o x ≤ T.edist o y + 1 := htri.trans (add_le_add_right hadj_ed _)
        rw [hx] at hle
        cases hed : T.edist o y with
        | top => simp [hed] at hlt
        | coe m =>
          rw [hed] at hlt hle
          norm_cast at hlt hle
          omega
      exact Set.mem_iUnion₂.mpr ⟨y, hed_eq, hadj.symm⟩

/-- The finite level sphere $D_n = \{x \in V \mid \mathrm{edist}_T(o, x) = n\}$ of a locally finite
graph $T$ rooted at $o$. When $T$ is connected (in particular a tree), this coincides with
$\{x \in V \mid \mathrm{dist}_T(o, x) = n\}$. -/
noncomputable def levelSphere {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) (n : ℕ) :
    Finset V :=
  (finite_edist_eq T o n).toFinset

@[simp, grind =]
theorem mem_levelSphere_edist {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) (n : ℕ)
    {x : V} : x ∈ levelSphere T o n ↔ T.edist o x = n := by
  simp [levelSphere]

/-- On a tree $T$, membership in `levelSphere T o n` is equivalent to `T.dist o x = n`. -/
theorem mem_levelSphere {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (o : V)
    (n : ℕ) {x : V} : x ∈ levelSphere T o n ↔ T.dist o x = n := by
  rw [mem_levelSphere_edist, ← (hT.connected o x).coe_dist_eq_edist]
  exact Nat.cast_inj

/-- The cardinality $c_n = |D_n|$ of the $n$-th level sphere of $T$ around $o$. -/
noncomputable def levelCard {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) (n : ℕ) : ℕ :=
  (levelSphere T o n).card

theorem levelCard_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) (n : ℕ) :
    levelCard T o n = (levelSphere T o n).card := by rfl

@[simp]
theorem levelSphere_zero {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) :
    levelSphere T o 0 = {o} := by
  ext x
  rw [mem_levelSphere_edist, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff,
    Finset.mem_singleton, eq_comm]

@[simp]
theorem levelCard_zero {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V) :
    levelCard T o 0 = 1 := by
  rw [levelCard_def, levelSphere_zero, Finset.card_singleton]

/-- Closed balls $\{x \in V \mid \mathrm{dist}_T(o, x) \le M\}$ in a locally finite tree are
finite. -/
theorem finite_dist_le {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (o : V)
    (M : ℕ) : {x : V | T.dist o x ≤ M}.Finite := by
  refine ((Finset.range (M + 1)).finite_toSet.biUnion fun n _ ↦
    (levelSphere T o n).finite_toSet).subset fun x hx ↦ ?_
  exact Set.mem_iUnion₂.mpr ⟨T.dist o x,
    Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hx)),
    Finset.mem_coe.mpr ((mem_levelSphere hT o (T.dist o x)).mpr rfl)⟩

/-- Open balls $\{x \in V \mid \mathrm{dist}_T(o, x) < M\}$ in a locally finite tree are finite. -/
theorem finite_dist_lt {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (o : V)
    (M : ℕ) : {x : V | T.dist o x < M}.Finite :=
  (finite_dist_le hT o M).subset fun _ hx ↦ Nat.le_of_lt hx

/-- Every locally finite tree has a countable vertex set. -/
theorem countable_vertices {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) :
    Countable V := by
  obtain ⟨o⟩ := hT.connected.nonempty
  have huniv : (Set.univ : Set V) = ⋃ n : ℕ, (levelSphere T o n : Set V) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_coe, mem_levelSphere hT o, true_iff]
    exact ⟨T.dist o x, rfl⟩
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun n ↦ (levelSphere T o n).countable_toSet

private theorem exists_dist_eq_of_add {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    (n : ℕ) : ∀ k : ℕ, (∃ x : V, T.dist o x = n + k) → ∃ z : V, T.dist o z = n
  | 0, ⟨x, hx⟩ => ⟨x, by simpa using hx⟩
  | k + 1, ⟨x, hx⟩ => by
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist o x
    have hrev : p.reverse.length = n + (k + 1) := by simp [hp, hx]
    cases hwalk : p.reverse with
    | nil => simp [hwalk] at hrev
    | @cons _ y _ hadj q =>
      have hq_eq : q.length = n + k := by
        simp [hwalk] at hrev
        omega
      have hqlen : q.reverse.length = n + k := by simp [hq_eq]
      have hdist_le : T.dist o y ≤ n + k := by
        simpa [hqlen] using T.dist_le q.reverse
      have hdist_eq : T.dist o y = n + k := by
        refine le_antisymm hdist_le (not_lt.mp fun hlt ↦ ?_)
        have htri : T.dist o x ≤ T.dist o y + T.dist y x := hT.connected.dist_triangle
        have hadj_d : T.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        omega
      exact exists_dist_eq_of_add hT o n k ⟨y, hdist_eq⟩

/-- Every level sphere $D_n$ of an infinite locally finite tree is nonempty. -/
theorem levelSphere_nonempty {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) (o : V) (n : ℕ) : (levelSphere T o n).Nonempty := by
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hlt : (Set.univ : Set V) ⊆ {x : V | T.dist o x < n} := by
    intro x _
    by_contra hge
    have hge' : n ≤ T.dist o x := Nat.le_of_not_lt hge
    obtain ⟨z, hz⟩ := exists_dist_eq_of_add hT o n (T.dist o x - n)
      ⟨x, (Nat.add_sub_of_le hge').symm⟩
    have hmem : z ∈ levelSphere T o n := (mem_levelSphere hT o n).mpr hz
    simp [h_empty] at hmem
  exact Set.infinite_univ ((finite_dist_lt hT o n).subset hlt)

/-- On an infinite locally finite tree, $c_n = |D_n| \ge 1$ for every $n \in \mathbb{N}$. -/
theorem levelCard_pos {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] [Infinite V]
    (hT : T.IsTree) (o : V) (n : ℕ) : 0 < levelCard T o n :=
  Finset.card_pos.mpr (levelSphere_nonempty hT o n)

/-! ### Positive weight functions -/

/-- A weight function on $V$ is a strictly positive real-valued function $\sigma : V \to \mathbb{R}$
($\sigma(x) > 0$ for all $x \in V$). -/
def IsWeight {V : Type*} (σ : V → ℝ) : Prop :=
  ∀ x : V, 0 < σ x

theorem isWeight_def {V : Type*} (σ : V → ℝ) : IsWeight σ = (∀ x : V, 0 < σ x) := by rfl

@[simp, grind =]
theorem isWeight_iff {V : Type*} {σ : V → ℝ} : IsWeight σ ↔ ∀ x : V, 0 < σ x := Iff.rfl

theorem IsWeight.pos {V : Type*} {σ : V → ℝ} (hσ : IsWeight σ) (x : V) : 0 < σ x := hσ x

theorem IsWeight.nonneg {V : Type*} {σ : V → ℝ} (hσ : IsWeight σ) (x : V) : 0 ≤ σ x :=
  (hσ x).le

theorem IsWeight.ne_zero {V : Type*} {σ : V → ℝ} (hσ : IsWeight σ) (x : V) : σ x ≠ 0 :=
  (hσ x).ne'

/-- The constant weight $\sigma \equiv 1$ on $V$. -/
theorem isWeight_one {V : Type*} : IsWeight (1 : V → ℝ) := fun _ ↦ zero_lt_one

/-- Pointwise reciprocal of a positive weight is a positive weight. -/
theorem IsWeight.inv {V : Type*} {σ : V → ℝ} (hσ : IsWeight σ) :
    IsWeight (fun x ↦ (σ x)⁻¹) := fun x ↦ inv_pos.mpr (hσ x)

/-- Pointwise ratio of two positive weights is a positive weight. -/
theorem IsWeight.div {V : Type*} {σ₁ σ₂ : V → ℝ} (hσ₁ : IsWeight σ₁) (hσ₂ : IsWeight σ₂) :
    IsWeight (fun x ↦ σ₁ x / σ₂ x) := fun x ↦ div_pos (hσ₁ x) (hσ₂ x)

/-! ### Level $p$-means and discrete weighted Hardy spaces -/

/-- The level $p$-mean $M_{\sigma,p}(n, f) =
\left(\frac{1}{c_n} \sum_{|x|=n} \sigma(x)^p \|f(x)\|^p\right)^{1/p}$ on level $n \in \mathbb{N}$
of a locally finite rooted graph $(T, o)$. -/
noncomputable def levelMean {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ) (n : ℕ) (f : V → ℂ) : ℝ :=
  ((1 / (levelCard T o n : ℝ)) * ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p) ^ (1 / p)

theorem levelMean_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ) (n : ℕ) (f : V → ℂ) :
    levelMean T o σ p n f =
      ((1 / (levelCard T o n : ℝ)) * ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p) ^ (1 / p) := by
  rfl

theorem levelMean_nonneg {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ) (n : ℕ) (f : V → ℂ) :
    0 ≤ levelMean T o σ p n f := by
  rw [levelMean_def]
  refine Real.rpow_nonneg (mul_nonneg (by positivity) ?_) _
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (hσ.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem levelMean_rpow {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (hp : 0 < p) (n : ℕ) (f : V → ℂ) :
    levelMean T o σ p n f ^ p =
      (1 / (levelCard T o n : ℝ)) * ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p := by
  rw [levelMean_def, ← Real.rpow_mul]
  · rw [one_div_mul_cancel hp.ne', Real.rpow_one]
  · refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg (Real.rpow_nonneg (hσ.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _)

@[simp]
theorem levelMean_zero {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    levelMean T o σ p n 0 = 0 := by
  rw [levelMean_def]
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

@[simp]
theorem levelMean_neg {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ) (n : ℕ) (f : V → ℂ) :
    levelMean T o σ p n (-f) = levelMean T o σ p n f := by
  rw [levelMean_def, levelMean_def]
  simp

theorem levelMean_smul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (hp : 0 < p) (n : ℕ) (c : ℂ) (f : V → ℂ) :
    levelMean T o σ p n (c • f) = ‖c‖ * levelMean T o σ p n f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [levelMean_zero T o σ hp n]
  · have hsum_nonneg :
        0 ≤ (1 / (levelCard T o n : ℝ)) * ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (hσ.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _))
    calc
      levelMean T o σ p n (c • f)
        = (‖c‖ ^ p * ((1 / (levelCard T o n : ℝ)) *
            ∑ x ∈ levelSphere T o n, σ x ^ p * ‖f x‖ ^ p)) ^ (1 / p) := by
          rw [levelMean_def]
          congr 1
          have hterm : ∀ x : V, σ x ^ p * ‖c * f x‖ ^ p = ‖c‖ ^ p * (σ x ^ p * ‖f x‖ ^ p) := by
            intro x
            rw [norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (f x))]
            ring
          simp_rw [Pi.smul_apply, smul_eq_mul, hterm, ← Finset.mul_sum]
          ring
      _ = (‖c‖ ^ p) ^ (1 / p) * levelMean T o σ p n f := by
          rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _) hsum_nonneg, levelMean_def]
      _ = ‖c‖ * levelMean T o σ p n f := by
          rw [← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Weight reduction on level means: $M_{\sigma,p}(n, f) = M_{1,p}(n, \sigma f)$. -/
theorem levelMean_eq_one_mul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (n : ℕ) (f : V → ℂ) :
    levelMean T o σ p n f = levelMean T o 1 p n (fun x ↦ (σ x : ℂ) * f x) := by
  rw [levelMean_def, levelMean_def]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.one_apply, Real.one_rpow, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hσ.nonneg x), Real.mul_rpow (hσ.nonneg x) (norm_nonneg (f x))]

/-- Membership predicate for the discrete weighted Hardy space $\mathbb{T}_{\sigma,p}$ on $(T, o)$.
For $p = 0$, this is finite support (matching `Memℓp`); for $p = \infty$, boundedness of
$x \mapsto \sigma(x) \|f(x)\|$; and for $0 < p < \infty$, boundedness of
$n \mapsto M_{\sigma,p}(n, f)$. -/
def MemWeightedTreeHardy {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) (f : V → ℂ) : Prop :=
  if p = 0 then {x : V | f x ≠ 0}.Finite
  else if p = ∞ then BddAbove (Set.range fun x : V ↦ σ x * ‖f x‖)
  else BddAbove (Set.range fun n : ℕ ↦ levelMean T o σ p.toReal n f)

theorem memWeightedTreeHardy_def {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) (f : V → ℂ) :
    MemWeightedTreeHardy T o σ p f =
      (if p = 0 then {x : V | f x ≠ 0}.Finite
       else if p = ∞ then BddAbove (Set.range fun x : V ↦ σ x * ‖f x‖)
       else BddAbove (Set.range fun n : ℕ ↦ levelMean T o σ p.toReal n f)) := by rfl

@[simp]
theorem memWeightedTreeHardy_zero_iff {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {f : V → ℂ} :
    MemWeightedTreeHardy T o σ 0 f ↔ {x : V | f x ≠ 0}.Finite := by
  simp [MemWeightedTreeHardy]

@[simp]
theorem memWeightedTreeHardy_top_iff {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {f : V → ℂ} :
    MemWeightedTreeHardy T o σ ∞ f ↔ BddAbove (Set.range fun x : V ↦ σ x * ‖f x‖) := by
  simp [MemWeightedTreeHardy]

theorem memWeightedTreeHardy_iff_bddAbove {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) (σ : V → ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {f : V → ℂ} :
    MemWeightedTreeHardy T o σ p f ↔
      BddAbove (Set.range fun n : ℕ ↦ levelMean T o σ p.toReal n f) := by
  simp [MemWeightedTreeHardy, hp0, hp_top]

/-- The Hardy norm/quasi-norm $\|f\|_{\sigma,p}$ of a complex-valued function $f : V \to \mathbb{C}$
on $(T, o)$. -/
noncomputable def hardyNorm {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) (f : V → ℂ) : ℝ :=
  by
    classical
    exact if p = 0 then
      if hf : {x : V | f x ≠ 0}.Finite then (hf.toFinset.card : ℝ) else 0
    else if p = ∞ then ⨆ x : V, σ x * ‖f x‖
    else ⨆ n : ℕ, levelMean T o σ p.toReal n f

theorem hardyNorm_zero_of_finite {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {f : V → ℂ} (hf : {x : V | f x ≠ 0}.Finite) :
    hardyNorm T o σ 0 f = (hf.toFinset.card : ℝ) := by
  classical
  simp [hardyNorm, hf]

theorem hardyNorm_top {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (f : V → ℂ) :
    hardyNorm T o σ ∞ f = ⨆ x : V, σ x * ‖f x‖ := by
  simp [hardyNorm]

theorem hardyNorm_of_ne_zero_of_ne_top {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : V → ℂ) :
    hardyNorm T o σ p f = ⨆ n : ℕ, levelMean T o σ p.toReal n f := by
  simp [hardyNorm, hp0, hp_top]

/-- Weight reduction on membership: $f \in \mathbb{T}_{\sigma,p}$ iff
$\sigma f \in \mathbb{T}_p$. -/
theorem memWeightedTreeHardy_iff_one_mul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ≥0∞) (f : V → ℂ) :
    MemWeightedTreeHardy T o σ p f ↔
      MemWeightedTreeHardy T o 1 p (fun x ↦ (σ x : ℂ) * f x) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [Complex.ofReal_eq_zero.not.mpr (hσ.ne_zero _)]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [memWeightedTreeHardy_top_iff, Pi.one_apply, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hσ.nonneg _)]
  · simp only [memWeightedTreeHardy_iff_bddAbove T o _ hp0 hp_top,
      levelMean_eq_one_mul T o hσ _ f]

/-- Weight reduction on norms: $\|f\|_{\sigma,p} = \|\sigma f\|_{1,p}$ for $0 < p \le \infty$. -/
theorem hardyNorm_eq_one_mul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ≥0∞} (hp : 0 < p) (f : V → ℂ) :
    hardyNorm T o σ p f = hardyNorm T o 1 p (fun x ↦ (σ x : ℂ) * f x) := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp only [hardyNorm_top, Pi.one_apply, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hσ.nonneg _)]
  · simp only [hardyNorm_of_ne_zero_of_ne_top T o _ hp.ne' hp_top,
      levelMean_eq_one_mul T o hσ _ f]

/-! ### Closure of `MemWeightedTreeHardy` under vector-space operations -/

theorem memWeightedTreeHardy_zero {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) :
    MemWeightedTreeHardy T o σ p 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memWeightedTreeHardy_top_iff]
    exact ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩
  · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top]
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    exact ⟨0, by rintro _ ⟨n, rfl⟩; simp [levelMean_zero T o σ hpr n]⟩

theorem memWeightedTreeHardy_neg {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    (σ : V → ℝ) (p : ℝ≥0∞) {f : V → ℂ} (hf : MemWeightedTreeHardy T o σ p f) :
    MemWeightedTreeHardy T o σ p (-f) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa using hf
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simpa [memWeightedTreeHardy_top_iff] using hf
  · simpa [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top] using hf

theorem memWeightedTreeHardy_smul {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ≥0∞) (c : ℂ) {f : V → ℂ}
    (hf : MemWeightedTreeHardy T o σ p f) :
    MemWeightedTreeHardy T o σ p (c • f) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [memWeightedTreeHardy_zero_iff] at hf ⊢
    exact hf.subset fun x hx ↦ fun hfx ↦ hx (by simp [hfx])
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memWeightedTreeHardy_top_iff] at hf ⊢
    obtain ⟨M, hM⟩ := hf
    refine ⟨‖c‖ * max M 0, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc
      σ x * ‖(c • f) x‖ = ‖c‖ * (σ x * ‖f x‖) := by simp; ring
      _ ≤ ‖c‖ * max M 0 := by
        gcongr
        exact (hM ⟨x, rfl⟩).trans (le_max_left M 0)
  · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top] at hf ⊢
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    obtain ⟨M, hM⟩ := hf
    refine ⟨‖c‖ * max M 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [levelMean_smul T o hσ hpr n c f]
    gcongr
    exact (hM ⟨n, rfl⟩).trans (le_max_left M 0)

theorem levelMean_add_le_of_one_le {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (f g : V → ℂ) :
    levelMean T o σ p n (f + g) ≤ levelMean T o σ p n f + levelMean T o σ p n g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc_nonneg : 0 ≤ (1 / (levelCard T o n : ℝ)) ^ (1 / p) := by positivity
  have hfactor : ∀ h : V → ℂ, levelMean T o σ p n h =
      (1 / (levelCard T o n : ℝ)) ^ (1 / p) *
        (∑ x ∈ levelSphere T o n, (σ x * ‖h x‖) ^ p) ^ (1 / p) := by
    intro h
    have hsum_nn : 0 ≤ ∑ x ∈ levelSphere T o n, σ x ^ p * ‖h x‖ ^ p :=
      Finset.sum_nonneg fun x _ ↦
        mul_nonneg (Real.rpow_nonneg (hσ.nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [levelMean_def, Real.mul_rpow (by positivity) hsum_nn]
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.mul_rpow (hσ.nonneg x) (norm_nonneg (h x))]
  rw [hfactor (f + g), hfactor f, hfactor g, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
  have hfg_nn : ∀ x ∈ levelSphere T o n, 0 ≤ (σ x * ‖(f + g) x‖) ^ p :=
    fun x _ ↦ Real.rpow_nonneg (mul_nonneg (hσ.nonneg x) (norm_nonneg _)) _
  calc
    (∑ x ∈ levelSphere T o n, (σ x * ‖(f + g) x‖) ^ p) ^ (1 / p)
      ≤ (∑ x ∈ levelSphere T o n, (σ x * ‖f x‖ + σ x * ‖g x‖) ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg hfg_nn) ?_ (by positivity)
        refine Finset.sum_le_sum fun x _ ↦
          Real.rpow_le_rpow (mul_nonneg (hσ.nonneg x) (norm_nonneg _)) ?_ hp0.le
        calc
          σ x * ‖(f + g) x‖ ≤ σ x * (‖f x‖ + ‖g x‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x)) (hσ.nonneg x)
          _ = σ x * ‖f x‖ + σ x * ‖g x‖ := mul_add _ _ _
    _ ≤ (∑ x ∈ levelSphere T o n, (σ x * ‖f x‖) ^ p) ^ (1 / p) +
          (∑ x ∈ levelSphere T o n, (σ x * ‖g x‖) ^ p) ^ (1 / p) :=
        Real.Lp_add_le_of_nonneg (levelSphere T o n) hp
          (fun x _ ↦ mul_nonneg (hσ.nonneg x) (norm_nonneg (f x)))
          (fun x _ ↦ mul_nonneg (hσ.nonneg x) (norm_nonneg (g x)))

theorem levelMean_rpow_add_le_of_le_one {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (o : V) {σ : V → ℝ} (hσ : IsWeight σ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ)
    (f g : V → ℂ) :
    levelMean T o σ p n (f + g) ^ p ≤
      levelMean T o σ p n f ^ p + levelMean T o σ p n g ^ p := by
  rw [levelMean_rpow T o hσ hp0 n (f + g), levelMean_rpow T o hσ hp0 n f,
    levelMean_rpow T o hσ hp0 n g, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  calc
    σ x ^ p * ‖(f + g) x‖ ^ p ≤ σ x ^ p * (‖f x‖ + ‖g x‖) ^ p :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (f x) (g x)) hp0.le)
        (Real.rpow_nonneg (hσ.nonneg x) _)
    _ ≤ σ x ^ p * (‖f x‖ ^ p + ‖g x‖ ^ p) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_add_le_add_rpow (norm_nonneg (f x)) (norm_nonneg (g x)) hp0.le hp1)
        (Real.rpow_nonneg (hσ.nonneg x) _)
    _ = σ x ^ p * ‖f x‖ ^ p + σ x ^ p * ‖g x‖ ^ p := mul_add _ _ _

theorem memWeightedTreeHardy_add {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (o : V)
    {σ : V → ℝ} (hσ : IsWeight σ) (p : ℝ≥0∞) {f g : V → ℂ}
    (hf : MemWeightedTreeHardy T o σ p f) (hg : MemWeightedTreeHardy T o σ p g) :
    MemWeightedTreeHardy T o σ p (f + g) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [memWeightedTreeHardy_zero_iff] at hf hg ⊢
    refine (hf.union hg).subset fun x hx ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hx (by simp [hnot.1, hnot.2])
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [memWeightedTreeHardy_top_iff] at hf hg ⊢
    obtain ⟨Mf, hMf⟩ := hf
    obtain ⟨Mg, hMg⟩ := hg
    refine ⟨Mf + Mg, ?_⟩
    rintro _ ⟨x, rfl⟩
    calc
      σ x * ‖(f + g) x‖ ≤ σ x * ‖f x‖ + σ x * ‖g x‖ := by
        simpa [mul_add] using mul_le_mul_of_nonneg_left (norm_add_le (f x) (g x)) (hσ.nonneg x)
      _ ≤ Mf + Mg := add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩)
  · rw [memWeightedTreeHardy_iff_bddAbove T o σ hp0 hp_top] at hf hg ⊢
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    obtain ⟨Mf, hMf⟩ := hf
    obtain ⟨Mg, hMg⟩ := hg
    rcases le_or_gt 1 p.toReal with hp1 | hp1
    · refine ⟨Mf + Mg, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (levelMean_add_le_of_one_le T o hσ hp1 n f g).trans
        (add_le_add (hMf ⟨n, rfl⟩) (hMg ⟨n, rfl⟩))
    · refine ⟨(max Mf 0 ^ p.toReal + max Mg 0 ^ p.toReal) ^ (1 / p.toReal), ?_⟩
      rintro _ ⟨n, rfl⟩
      have hfn : levelMean T o σ p.toReal n f ≤ max Mf 0 :=
        (hMf ⟨n, rfl⟩).trans (le_max_left _ _)
      have hgn : levelMean T o σ p.toReal n g ≤ max Mg 0 :=
        (hMg ⟨n, rfl⟩).trans (le_max_left _ _)
      have hrpow : levelMean T o σ p.toReal n (f + g) ^ p.toReal ≤
          max Mf 0 ^ p.toReal + max Mg 0 ^ p.toReal :=
        (levelMean_rpow_add_le_of_le_one T o hσ hpr hp1.le n f g).trans
          (add_le_add
            (Real.rpow_le_rpow (levelMean_nonneg T o hσ _ n f) hfn hpr.le)
            (Real.rpow_le_rpow (levelMean_nonneg T o hσ _ n g) hgn hpr.le))
      have hlhs_nn : 0 ≤ levelMean T o σ p.toReal n (f + g) ^ p.toReal :=
        Real.rpow_nonneg (levelMean_nonneg T o hσ _ n (f + g)) _
      calc
        levelMean T o σ p.toReal n (f + g)
          = (levelMean T o σ p.toReal n (f + g) ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (levelMean_nonneg T o hσ _ n (f + g)),
              mul_one_div_cancel hpr.ne', Real.rpow_one]
        _ ≤ (max Mf 0 ^ p.toReal + max Mg 0 ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow hlhs_nn hrpow (by positivity)

/-! ### The discrete weighted Hardy space $\mathbb{T}_{\sigma,p}$ -/

/-- The discrete weighted Hardy space $\mathbb{T}_{\sigma,p}$ on a locally finite rooted tree
$(T, o)$ with positive weight $\sigma$ and exponent $p \in [0, \infty]$. -/
@[ext]
structure WeightedTreeHardy {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (hT : T.IsTree)
    (o : V) (σ : V → ℝ) (hσ : IsWeight σ) (p : ℝ≥0∞) : Type _ where
  /-- Underlying complex-valued function on vertices. -/
  toFun : V → ℂ
  /-- Membership proof in $\mathbb{T}_{\sigma,p}$. -/
  mem_hardy' : MemWeightedTreeHardy T o σ p toFun

/-- Unweighted discrete Hardy space $\mathbb{T}_p = \mathbb{T}_{1,p}$ on $(T, o)$. -/
abbrev TreeHardy {V : Type*} (T : SimpleGraph V) [T.LocallyFinite] (hT : T.IsTree) (o : V)
    (p : ℝ≥0∞) :=
  WeightedTreeHardy T hT o 1 isWeight_one p

section AlgebraAPI

variable {V : Type*} {T : SimpleGraph V} [T.LocallyFinite] {hT : T.IsTree} {o : V}
  {σ : V → ℝ} {hσ : IsWeight σ} {p : ℝ≥0∞}

instance : FunLike (WeightedTreeHardy T hT o σ hσ p) V ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : V → ℂ) (hf : MemWeightedTreeHardy T o σ p f) :
    ⇑(WeightedTreeHardy.mk (hT := hT) (hσ := hσ) f hf) = f := by rfl

theorem mem_hardy (f : WeightedTreeHardy T hT o σ hσ p) :
    MemWeightedTreeHardy T o σ p f := f.mem_hardy'

instance : Zero (WeightedTreeHardy T hT o σ hσ p) where
  zero := ⟨0, memWeightedTreeHardy_zero T o σ p⟩

instance : Add (WeightedTreeHardy T hT o σ hσ p) where
  add f g := ⟨f + g, memWeightedTreeHardy_add T o hσ p f.mem_hardy' g.mem_hardy'⟩

instance : Neg (WeightedTreeHardy T hT o σ hσ p) where
  neg f := ⟨-f, memWeightedTreeHardy_neg T o σ p f.mem_hardy'⟩

instance : Sub (WeightedTreeHardy T hT o σ hσ p) where
  sub f g := ⟨f - g, by
    rw [sub_eq_add_neg]
    exact memWeightedTreeHardy_add T o hσ p f.mem_hardy'
      (memWeightedTreeHardy_neg T o σ p g.mem_hardy')⟩

instance : SMul ℂ (WeightedTreeHardy T hT o σ hσ p) where
  smul c f := ⟨c • f, memWeightedTreeHardy_smul T o hσ p c f.mem_hardy'⟩

instance : SMul ℕ (WeightedTreeHardy T hT o σ hσ p) where
  smul n f := ⟨n • ⇑f, by
    have h : (n • ⇑f : V → ℂ) = (n : ℂ) • ⇑f := by ext x; simp
    rw [h]
    exact memWeightedTreeHardy_smul T o hσ p (n : ℂ) f.mem_hardy'⟩

instance : SMul ℤ (WeightedTreeHardy T hT o σ hσ p) where
  smul n f := ⟨n • ⇑f, by
    have h : (n • ⇑f : V → ℂ) = (n : ℂ) • ⇑f := by ext x; simp
    rw [h]
    exact memWeightedTreeHardy_smul T o hσ p (n : ℂ) f.mem_hardy'⟩

@[simp] theorem coe_zero : ⇑(0 : WeightedTreeHardy T hT o σ hσ p) = 0 := by rfl
@[simp] theorem zero_apply (x : V) : (0 : WeightedTreeHardy T hT o σ hσ p) x = 0 := by rfl
@[simp] theorem coe_add (f g : WeightedTreeHardy T hT o σ hσ p) : ⇑(f + g) = ⇑f + ⇑g := by rfl
@[simp] theorem add_apply (f g : WeightedTreeHardy T hT o σ hσ p) (x : V) :
    (f + g) x = f x + g x := by rfl
@[simp] theorem coe_neg (f : WeightedTreeHardy T hT o σ hσ p) : ⇑(-f) = -⇑f := by rfl
@[simp] theorem neg_apply (f : WeightedTreeHardy T hT o σ hσ p) (x : V) : (-f) x = -f x := by rfl
@[simp] theorem coe_sub (f g : WeightedTreeHardy T hT o σ hσ p) : ⇑(f - g) = ⇑f - ⇑g := by rfl
@[simp] theorem sub_apply (f g : WeightedTreeHardy T hT o σ hσ p) (x : V) :
    (f - g) x = f x - g x := by rfl
@[simp] theorem coe_smul (c : ℂ) (f : WeightedTreeHardy T hT o σ hσ p) :
    ⇑(c • f) = c • ⇑f := by rfl
@[simp] theorem smul_apply (c : ℂ) (f : WeightedTreeHardy T hT o σ hσ p) (x : V) :
    (c • f) x = c * f x := by rfl

instance : AddCommGroup (WeightedTreeHardy T hT o σ hσ p) :=
  DFunLike.coe_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance : Module ℂ (WeightedTreeHardy T hT o σ hσ p) :=
  Function.Injective.module ℂ ⟨⟨DFunLike.coe, by rfl⟩, fun _ _ ↦ by rfl⟩ DFunLike.coe_injective
    fun _ _ ↦ by rfl

end AlgebraAPI

end Papers.arxiv_2112_08323
