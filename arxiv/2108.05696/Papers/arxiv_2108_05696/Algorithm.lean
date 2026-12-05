module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jafar Jafarov, Sanchit Kalhan, Konstantin
   Makarychev, Yury Makarychev, "Correlation Clustering with Asymmetric Classification Errors",
   arXiv:2108.05696, https://arxiv.org/abs/2108.05696. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2108_05696.Defs

import CslibFrontier.Probability.PMF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Pivot Rounding Algorithm and Triple-Based Analysis (Theorem `thm:L4`)

Formalization of Algorithm 1 (`alg:ApprAlg`, `main.tex:392-411`), Algorithm 2 (`alg:alg-one-step`,
`main.tex:481-494`), the triple-based cost and LP charging functions (`main.tex:497-523`), and
Theorem `thm:L4` (`main.tex:527-531`, Appendix A `main.tex:1255-1304`).

In each iteration on active vertex set `V_t ≠ ∅`, Algorithm 1 chooses a uniformly random pivot
`p_t ∈ V_t` (`Cslib.Probability.PMF.uniformOfFinset`) and a uniformly random radius `R ∈ [0, 1]`
(Lebesgue measure `MeasureTheory.volume` restricted to `Set.Icc 0 1`), forms the cluster
`S_t = {u ∈ V_t | f(x_{p_t u}) ≤ R}`, and recurses on `V_t \ S_t`. Because `f(0) = 0` and
`x_{p_t p_t} = 0`, we always have `p_t ∈ S_t`, so Algorithm 1 terminates in at most `|V|` rounds.

## Main definitions

- `Papers.arxiv_2108_05696.clusterOf`, `radiusPMF`, `oneStepPMF`: one iteration of Algorithm 1.
- `Papers.arxiv_2108_05696.algPMFOn`, `algPMF`, `algClustersPMFOn`: full randomized clustering
  distribution and explicit cluster-list iteration model.
- `Papers.arxiv_2108_05696.expectedAlgCost`: expected MinDisagree cost `𝔼[ALG]`.
- `Papers.arxiv_2108_05696.edgeCost`, `edgeLP`, `triangleALG`, `triangleLP`: triple-based
  functions `cost(u, v | w)`, `lp(u, v | w)`, `ALG^σ(x, y, z)`, and `LP^σ(x, y, z)`.

## Main results

- `Papers.arxiv_2108_05696.sum_radiusPMF_disagree_pos`, `sum_radiusPMF_disagree_neg`,
  `sum_radiusPMF_removed`: exact Lebesgue-measure probabilities for Algorithm 2.
- `Papers.arxiv_2108_05696.algClustersPMFOn_length_le`: termination in at most `|V_t|` rounds.
- `Papers.arxiv_2108_05696.theorem_L4`: Theorem `thm:L4` (`main.tex:527-531`, Appendix A).
- `Papers.arxiv_2108_05696.optCost_le_expectedAlgCost`: `OPT(G) ≤ 𝔼[ALG]`.
-/

public section

namespace Papers.arxiv_2108_05696

open Finset MeasureTheory
open scoped BigOperators ENNReal

section OneStep

variable {V : Type*}

/-- The cluster formed in one iteration of Algorithm 1 (`main.tex:401-406`) given active set `V_t`,
pivot `p`, threshold function `f`, LP solution `x`, and radius `R`: all `u ∈ V_t` with
`f (x p u) ≤ R`. -/
noncomputable def clusterOf (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V) (p : V) (R : ℝ) :
    Finset V := by
  classical
  exact V_t.filter fun u ↦ f (x p u) ≤ R

/-- Membership in `clusterOf`. -/
theorem mem_clusterOf {f : ℝ → ℝ} {x : V → V → ℝ} {V_t : Finset V} {p u : V} {R : ℝ} :
    u ∈ clusterOf f x V_t p R ↔ u ∈ V_t ∧ f (x p u) ≤ R := by
  classical
  simp [clusterOf]

/-- `clusterOf` is always a subset of the active vertex set `V_t`. -/
theorem clusterOf_subset (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V) (p : V) (R : ℝ) :
    clusterOf f x V_t p R ⊆ V_t := by
  intro u hu
  exact (mem_clusterOf.mp hu).1

/-- When `f 0 = 0`, `x p p = 0`, `p ∈ V_t`, and `0 ≤ R`, the pivot `p` belongs to its cluster. -/
theorem pivot_mem_clusterOf {f : ℝ → ℝ} {x : V → V → ℝ} {V_t : Finset V} {p : V} {R : ℝ}
    (hf0 : f 0 = 0) (hxdiag : x p p = 0) (hp : p ∈ V_t) (hR : 0 ≤ R) :
    p ∈ clusterOf f x V_t p R := by
  rw [mem_clusterOf]
  exact ⟨hp, by rw [hxdiag, hf0]; exact hR⟩

/-- Lebesgue probability mass of forming cluster `S` given pivot `p`, when `R ~ Unif([0, 1])`. -/
noncomputable def radiusClusterProb (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V) (p : V)
    (S : Finset V) : ℝ≥0∞ :=
  volume {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧ clusterOf f x V_t p R = S}

private theorem measurableSet_radiusEvent (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V) (p : V)
    (S : Finset V) :
    MeasurableSet {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧ clusterOf f x V_t p R = S} := by
  classical
  by_cases hsub : S ⊆ V_t
  · have heq : {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧ clusterOf f x V_t p R = S} =
        Set.Icc (0 : ℝ) 1 ∩ ⋂ u ∈ (V_t : Set V),
          if u ∈ S then Set.Ici (f (x p u)) else Set.Iio (f (x p u)) := by
      ext R
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe]
      constructor
      · rintro ⟨hR, hcl⟩
        refine ⟨hR, fun u hu ↦ ?_⟩
        by_cases huS : u ∈ S
        · simp only [huS, ↓reduceIte, Set.mem_Ici]
          rw [← hcl] at huS
          exact (mem_clusterOf.mp huS).2
        · simp only [huS, ↓reduceIte, Set.mem_Iio]
          rw [← hcl] at huS
          by_contra hle
          push Not at hle
          exact huS (mem_clusterOf.mpr ⟨hu, hle⟩)
      · rintro ⟨hR, hall⟩
        refine ⟨hR, ?_⟩
        ext u
        rw [mem_clusterOf]
        constructor
        · rintro ⟨hu, hle⟩
          by_contra huS
          have hlt := hall u hu
          simp only [huS, ↓reduceIte, Set.mem_Iio] at hlt
          linarith
        · intro huS
          have hu : u ∈ V_t := hsub huS
          have hge := hall u hu
          simp only [huS, ↓reduceIte, Set.mem_Ici] at hge
          exact ⟨hu, hge⟩
    rw [heq]
    refine measurableSet_Icc.inter (MeasurableSet.biInter V_t.countable_toSet fun u _ ↦ ?_)
    split_ifs
    · exact measurableSet_Ici
    · exact measurableSet_Iio
  · have hempty : {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧ clusterOf f x V_t p R = S} = ∅ := by
      ext R
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, rfl⟩
      exact hsub (clusterOf_subset f x V_t p R)
    rw [hempty]
    exact MeasurableSet.empty

/-- Sum of `radiusClusterProb` over all clusters satisfying a predicate `P` equals the Lebesgue
measure of the corresponding event on `[0, 1]`. -/
theorem sum_radiusClusterProb_filter [Fintype V] (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V)
    (p : V) (P : Finset V → Prop) [DecidablePred P] :
    ∑ S ∈ (Finset.univ : Finset (Finset V)).filter P, radiusClusterProb f x V_t p S =
      volume {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧ P (clusterOf f x V_t p R)} := by
  let E : Finset V → Set ℝ := fun S ↦ {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧ clusterOf f x V_t p R = S}
  have hdisj : Set.PairwiseDisjoint (↑((Finset.univ : Finset (Finset V)).filter P) :
      Set (Finset V)) E := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro R ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ S ∈ (Finset.univ : Finset (Finset V)).filter P, MeasurableSet (E S) :=
    fun S _ ↦ measurableSet_radiusEvent f x V_t p S
  have hunion : (⋃ S ∈ (Finset.univ : Finset (Finset V)).filter P, E S) =
      {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧ P (clusterOf f x V_t p R)} := by
    ext R
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, E]
    exact ⟨fun ⟨S, hP, hR, hcl⟩ ↦ ⟨hR, hcl ▸ hP⟩, fun ⟨hR, hP⟩ ↦ ⟨_, hP, hR, rfl⟩⟩
  rw [← hunion, MeasureTheory.measure_biUnion_finset hdisj hmeas]
  rfl

/-- Given pivot `p`, the distribution over clusters `S : Finset V` formed by choosing `R`
uniformly at random in `[0, 1]`. -/
noncomputable def radiusPMF [Fintype V] (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V) (p : V) :
    PMF (Finset V) :=
  ⟨radiusClusterProb f x V_t p, by
    have hsum : HasSum (radiusClusterProb f x V_t p)
        (∑ S : Finset V, radiusClusterProb f x V_t p S) :=
      hasSum_fintype _
    have h1 : ∑ S : Finset V, radiusClusterProb f x V_t p S = 1 := by
      have h := sum_radiusClusterProb_filter f x V_t p (fun _ ↦ True)
      simp only [Finset.filter_true, and_true] at h
      rw [h, Set.ofPred_mem_eq, Real.volume_Icc]
      simp
    rwa [h1] at hsum⟩

/-- Evaluation of `radiusPMF` at a cluster `S`. -/
theorem radiusPMF_apply [Fintype V] (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V) (p : V)
    (S : Finset V) :
    radiusPMF f x V_t p S = radiusClusterProb f x V_t p S := by
  rfl

/-- Every cluster in the support of `radiusPMF` is a subset of `V_t` containing the pivot `p`. -/
theorem mem_support_radiusPMF [Fintype V] {f : ℝ → ℝ} {x : V → V → ℝ} {V_t : Finset V}
    {p : V} {S : Finset V} (hf0 : f 0 = 0) (hxdiag : x p p = 0) (hp : p ∈ V_t)
    (hS : S ∈ (radiusPMF f x V_t p).support) : S ⊆ V_t ∧ p ∈ S := by
  have hne : radiusClusterProb f x V_t p S ≠ 0 := by
    rw [PMF.mem_support_iff, radiusPMF_apply] at hS
    exact hS
  have hnonempty : {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧ clusterOf f x V_t p R = S}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hne
    unfold radiusClusterProb
    rw [hempty, measure_empty]
  obtain ⟨R, hR, rfl⟩ := hnonempty
  exact ⟨clusterOf_subset f x V_t p R, pivot_mem_clusterOf hf0 hxdiag hp hR.1⟩

private theorem sum_radiusPMF_indicator_toReal [Fintype V] (f : ℝ → ℝ) (x : V → V → ℝ)
    (V_t : Finset V) (p : V) (P : Finset V → Prop) [DecidablePred P] :
    ∑ S : Finset V, (radiusPMF f x V_t p S).toReal * (if P S then (1 : ℝ) else 0) =
      (volume {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧ P (clusterOf f x V_t p R)}).toReal := by
  have h1 : (∑ S : Finset V, (radiusPMF f x V_t p S).toReal * (if P S then (1 : ℝ) else 0)) =
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter P, (radiusClusterProb f x V_t p S).toReal := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h : P S
    · simp only [h, ↓reduceIte, mul_one, radiusPMF_apply]
    · simp only [h, ↓reduceIte, mul_zero]
  rw [h1, ← ENNReal.toReal_sum]
  · rw [sum_radiusClusterProb_filter]
  · intro S _
    refine ne_top_of_le_ne_top (by simp [Real.volume_Icc] : volume (Set.Icc (0 : ℝ) 1) ≠ ∞) ?_
    exact measure_mono fun R hR ↦ hR.1

/-- Exact Algorithm 2 disagreement probability for a positive edge `(u, v)` given pivot `w`
(`main.tex:503`, `647-648`): `Pr(u ∈ S, v ∉ S or u ∉ S, v ∈ S | p = w) = |f(x_{wu}) - f(x_{wv})|`.
-/
theorem sum_radiusPMF_disagree_pos [Fintype V] [DecidableEq V] {f : ℝ → ℝ} {x : V → V → ℝ}
    {V_t : Finset V} {u v w : V} (hu : u ∈ V_t) (hv : v ∈ V_t)
    (hfu : f (x w u) ∈ Set.Icc (0 : ℝ) 1) (hfv : f (x w v) ∈ Set.Icc (0 : ℝ) 1) :
    ∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
        (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then (1 : ℝ) else 0) =
      |f (x w u) - f (x w v)| := by
  classical
  rw [sum_radiusPMF_indicator_toReal]
  set a := f (x w u)
  set b := f (x w v)
  rcases le_total a b with hab | hba
  · have hset : {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧
        ((u ∈ clusterOf f x V_t w R ∧ v ∉ clusterOf f x V_t w R) ∨
         (u ∉ clusterOf f x V_t w R ∧ v ∈ clusterOf f x V_t w R))} = Set.Ico a b := by
      ext R
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico, mem_clusterOf, hu, hv, true_and,
        not_le]
      constructor
      · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨h1, h2⟩
        · linarith
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hfu.1.trans h1, h2.le.trans hfv.2⟩, Or.inl ⟨h1, h2⟩⟩
    rw [hset, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · have hset : {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧
        ((u ∈ clusterOf f x V_t w R ∧ v ∉ clusterOf f x V_t w R) ∨
         (u ∉ clusterOf f x V_t w R ∧ v ∈ clusterOf f x V_t w R))} = Set.Ico b a := by
      ext R
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico, mem_clusterOf, hu, hv, true_and,
        not_le]
      constructor
      · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · linarith
        · exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hfv.1.trans h1, h2.le.trans hfu.2⟩, Or.inr ⟨h2, h1⟩⟩
    rw [hset, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr hba)]

/-- Exact Algorithm 2 disagreement probability for a negative edge `(u, v)` given pivot `w`
(`main.tex:504`, `657-658`): `Pr(u ∈ S, v ∈ S | p = w) = 1 - max (f(x_{wu})) (f(x_{wv}))`. -/
theorem sum_radiusPMF_disagree_neg [Fintype V] [DecidableEq V] {f : ℝ → ℝ} {x : V → V → ℝ}
    {V_t : Finset V} {u v w : V} (hu : u ∈ V_t) (hv : v ∈ V_t)
    (hfu : f (x w u) ∈ Set.Icc (0 : ℝ) 1) (hfv : f (x w v) ∈ Set.Icc (0 : ℝ) 1) :
    ∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
        (if u ∈ S ∧ v ∈ S then (1 : ℝ) else 0) =
      1 - max (f (x w u)) (f (x w v)) := by
  classical
  rw [sum_radiusPMF_indicator_toReal]
  have hset : {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧
      (u ∈ clusterOf f x V_t w R ∧ v ∈ clusterOf f x V_t w R)} =
      Set.Icc (max (f (x w u)) (f (x w v))) 1 := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, mem_clusterOf, hu, hv, true_and, max_le_iff]
    constructor
    · rintro ⟨⟨_, hR1⟩, h1, h2⟩
      exact ⟨⟨h1, h2⟩, hR1⟩
    · rintro ⟨⟨h1, h2⟩, hR1⟩
      exact ⟨⟨hfu.1.trans h1, hR1⟩, h1, h2⟩
  rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le hfu.2 hfv.2))]

/-- Exact Algorithm 2 removal probability for an edge `(u, v)` given pivot `w`
(`main.tex:511-512`, `647-648`): `Pr(u ∈ S or v ∈ S | p = w) = 1 - min (f(x_{wu})) (f(x_{wv}))`. -/
theorem sum_radiusPMF_removed [Fintype V] [DecidableEq V] {f : ℝ → ℝ} {x : V → V → ℝ}
    {V_t : Finset V} {u v w : V} (hu : u ∈ V_t) (hv : v ∈ V_t)
    (hfu : f (x w u) ∈ Set.Icc (0 : ℝ) 1) (hfv : f (x w v) ∈ Set.Icc (0 : ℝ) 1) :
    ∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
        (if u ∈ S ∨ v ∈ S then (1 : ℝ) else 0) =
      1 - min (f (x w u)) (f (x w v)) := by
  classical
  rw [sum_radiusPMF_indicator_toReal]
  have hset : {R : ℝ | R ∈ Set.Icc (0 : ℝ) 1 ∧
      (u ∈ clusterOf f x V_t w R ∨ v ∈ clusterOf f x V_t w R)} =
      Set.Icc (min (f (x w u)) (f (x w v))) 1 := by
    ext R
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, mem_clusterOf, hu, hv, true_and, min_le_iff]
    constructor
    · rintro ⟨⟨_, hR1⟩, h⟩
      exact ⟨h, hR1⟩
    · rintro ⟨h1 | h2, hR1⟩
      · exact ⟨⟨hfu.1.trans h1, hR1⟩, Or.inl h1⟩
      · exact ⟨⟨hfv.1.trans h2, hR1⟩, Or.inr h2⟩
  rw [hset, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_of_left_le hfu.2))]

/-- One step of Algorithm 1 on nonempty active set `V_t`: choose pivot `p` uniformly in `V_t`,
then form cluster `S` using uniform radius `R ∈ [0, 1]`. -/
noncomputable def oneStepPMF [Fintype V] (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V)
    (hV : V_t.Nonempty) : PMF (Finset V) :=
  (Cslib.Probability.PMF.uniformOfFinset V_t hV).bind (radiusPMF f x V_t)

/-- Explicit average-over-pivots formula for `oneStepPMF`. -/
theorem oneStepPMF_apply_toReal [Fintype V] (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V)
    (hV : V_t.Nonempty) (S : Finset V) :
    (oneStepPMF f x V_t hV S).toReal =
      (1 / (V_t.card : ℝ)) * ∑ w ∈ V_t, (radiusPMF f x V_t w S).toReal := by
  classical
  unfold oneStepPMF
  rw [Cslib.Probability.PMF.bind_apply_toReal]
  have h : ∀ w : V, (Cslib.Probability.PMF.uniformOfFinset V_t hV w).toReal *
      (radiusPMF f x V_t w S).toReal =
      if w ∈ V_t then (1 / (V_t.card : ℝ)) * (radiusPMF f x V_t w S).toReal else 0 := by
    intro w
    rw [Cslib.Probability.PMF.uniformOfFinset_apply]
    by_cases hw : w ∈ V_t
    · simp [hw, ENNReal.toReal_inv, one_div]
    · simp [hw]
  simp_rw [h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]

/-- Every cluster produced by one step of Algorithm 1 is a nonempty subset of `V_t`, so removing it
strictly decreases the active set size. -/
theorem mem_support_oneStepPMF [Fintype V] [DecidableEq V] {f : ℝ → ℝ} {x : V → V → ℝ}
    {V_t : Finset V} (hV : V_t.Nonempty) (hf0 : f 0 = 0) (hxdiag : ∀ w, x w w = 0) {S : Finset V}
    (hS : S ∈ (oneStepPMF f x V_t hV).support) :
    S ⊆ V_t ∧ S.Nonempty ∧ (V_t \ S).card < V_t.card := by
  rw [oneStepPMF, PMF.mem_support_bind_iff] at hS
  obtain ⟨w, hw_supp, hSw⟩ := hS
  have hw : w ∈ V_t := by
    rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFinset_apply] at hw_supp
    by_contra hnot
    simp [hnot] at hw_supp
  obtain ⟨hsub, hwS⟩ := mem_support_radiusPMF hf0 (hxdiag w) hw hSw
  refine ⟨hsub, ⟨w, hwS⟩, ?_⟩
  have hlt : V_t \ S ⊂ V_t := by
    rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
    exact ⟨w, hw, by simp [hwS]⟩
  exact Finset.card_lt_card hlt

end OneStep

/-! ### Full Algorithm 1 (`alg:ApprAlg`) and One-Step Decomposition -/

section FullAlgorithm

variable {V : Type*}

/-- Combine a newly formed cluster `S` with a clustering `C` on the remaining vertices:
`u` and `v` are equivalent iff both lie in `S`, or neither lies in `S` and `C.r u v`. -/
def insertCluster (S : Finset V) (C : Setoid V) : Setoid V where
  r u v := (u ∈ S ∧ v ∈ S) ∨ (u ∉ S ∧ v ∉ S ∧ C.r u v)
  iseqv :=
    { refl := fun u ↦ by
        by_cases hu : u ∈ S
        · exact Or.inl ⟨hu, hu⟩
        · exact Or.inr ⟨hu, hu, C.refl u⟩
      symm := fun h ↦ h.imp (fun ⟨hu, hv⟩ ↦ ⟨hv, hu⟩) (fun ⟨hu, hv, hr⟩ ↦ ⟨hv, hu, C.symm hr⟩)
      trans := by
        intro u v w h1 h2
        rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv, hr1⟩
        · rcases h2 with ⟨_, hw⟩ | ⟨hv', _, _⟩
          · exact Or.inl ⟨hu, hw⟩
          · exact absurd hv hv'
        · rcases h2 with ⟨hv', _⟩ | ⟨_, hw, hr2⟩
          · exact absurd hv' hv
          · exact Or.inr ⟨hu, hw, C.trans hr1 hr2⟩ }

/-- Characterization of equivalence in `insertCluster S C`. -/
theorem insertCluster_rel_iff (S : Finset V) (C : Setoid V) (u v : V) :
    (insertCluster S C).r u v ↔ (u ∈ S ∧ v ∈ S) ∨ (u ∉ S ∧ v ∉ S ∧ C.r u v) := by
  rfl

/-- Full randomized rounding Algorithm 1 (`alg:ApprAlg`, `main.tex:392-411`) executed on an active
vertex set `V_t : Finset V`, returning a probability distribution over clusterings (`Setoid V`). -/
noncomputable def algPMFOn [Fintype V] [DecidableEq V]
    (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V) : PMF (Setoid V) :=
  if hV : V_t.Nonempty then
    (oneStepPMF f x V_t hV).bind fun S ↦
      if _hlt : (V_t \ S).card < V_t.card then
        (algPMFOn f x (V_t \ S)).map (insertCluster S)
      else
        PMF.pure (insertCluster V_t ⊥)
  else
    PMF.pure ⊥
termination_by V_t.card

/-- Algorithm 1 (`alg:ApprAlg`, `main.tex:392-411`) executed on the full vertex set `V`. -/
noncomputable def algPMF [Fintype V] [DecidableEq V] (f : ℝ → ℝ) (x : V → V → ℝ) :
    PMF (Setoid V) :=
  algPMFOn f x Finset.univ

/-- Cluster-list version of Algorithm 1 outputting the sequence `(S_0, ..., S_{t-1})` of clusters
(`main.tex:409`), used to certify termination in at most `|V_t|` rounds. -/
noncomputable def algClustersPMFOn [Fintype V] [DecidableEq V]
    (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V) : PMF (List (Finset V)) :=
  if hV : V_t.Nonempty then
    (oneStepPMF f x V_t hV).bind fun S ↦
      if _hlt : (V_t \ S).card < V_t.card then
        (algClustersPMFOn f x (V_t \ S)).map (S :: ·)
      else
        PMF.pure [V_t]
  else
    PMF.pure []
termination_by V_t.card

/-- Algorithm 1 terminates in at most `|V_t|` iterations: every output list of clusters has length
at most `|V_t|`. -/
theorem algClustersPMFOn_length_le [Fintype V] [DecidableEq V]
    (f : ℝ → ℝ) (x : V → V → ℝ) (V_t : Finset V) :
    ∀ L ∈ (algClustersPMFOn f x V_t).support, L.length ≤ V_t.card := by
  induction hn : V_t.card using Nat.strong_induction_on generalizing V_t with
  | ind k ih =>
    intro L hL
    rw [algClustersPMFOn] at hL
    by_cases hV : V_t.Nonempty
    · simp only [hV, ↓reduceDIte, PMF.mem_support_bind_iff] at hL
      obtain ⟨S, _, hSL⟩ := hL
      by_cases hlt : (V_t \ S).card < V_t.card
      · simp only [hlt, ↓reduceDIte, PMF.mem_support_map_iff] at hSL
        obtain ⟨rest, hrest, rfl⟩ := hSL
        have hlen := ih (V_t \ S).card (hn ▸ hlt) (V_t \ S) rfl rest hrest
        simp only [List.length_cons]
        omega
      · simp only [hlt, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hSL
        subst hSL
        have hpos : 0 < V_t.card := Finset.card_pos.mpr hV
        simp only [List.length_singleton]
        omega
    · simp only [hV, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hL
      subst hL
      simp

/-- Expected value of a real-valued function on `Setoid V` under a `PMF (Setoid V)`. -/
noncomputable def expectedSetoid [Fintype V] (μ : PMF (Setoid V)) (g : Setoid V → ℝ) : ℝ :=
  have : Fintype (Setoid V) := Fintype.ofFinite (Setoid V)
  ∑ C : Setoid V, (μ C).toReal * g C

private theorem expectedSetoid_eq [Fintype V] (μ : PMF (Setoid V)) (g : Setoid V → ℝ)
    [inst : Fintype (Setoid V)] :
    expectedSetoid μ g = ∑ C : Setoid V, (μ C).toReal * g C := by
  unfold expectedSetoid
  have heq : Fintype.ofFinite (Setoid V) = inst := Subsingleton.elim _ _
  subst heq
  rfl

private theorem expectedSetoid_pure [Fintype V] (C₀ : Setoid V) (g : Setoid V → ℝ) :
    expectedSetoid (PMF.pure C₀) g = g C₀ := by
  have : Fintype (Setoid V) := Fintype.ofFinite (Setoid V)
  classical
  rw [expectedSetoid_eq]
  rw [Finset.sum_eq_single C₀]
  · simp
  · intro C _ hC
    simp [PMF.pure_apply, hC]
  · intro h
    exact absurd (Finset.mem_univ C₀) h

private theorem expectedSetoid_map [Fintype V] (μ : PMF (Setoid V)) (h : Setoid V → Setoid V)
    (g : Setoid V → ℝ) :
    expectedSetoid (μ.map h) g = expectedSetoid μ (fun C ↦ g (h C)) := by
  have : Fintype (Setoid V) := Fintype.ofFinite (Setoid V)
  classical
  rw [expectedSetoid_eq, expectedSetoid_eq]
  have hmap : ∀ C' : Setoid V, (μ.map h C').toReal =
      ∑ C ∈ Finset.univ.filter (fun C ↦ h C = C'), (μ C).toReal := by
    intro C'
    rw [PMF.map_apply, (hasSum_fintype _).tsum_eq,
      ENNReal.toReal_sum (fun C _ ↦ by
        by_cases hC : C' = h C
        · simp [hC, PMF.apply_ne_top]
        · simp [hC])]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hC : h C = C'
    · simp [hC]
    · have hC' : C' ≠ h C := fun e ↦ hC e.symm
      simp [hC, hC']
  simp_rw [hmap, Finset.sum_mul]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Setoid V)))
    (t := (Finset.univ : Finset (Setoid V))) (g := h) (fun _ _ ↦ Finset.mem_univ _)
    (fun C ↦ (μ C).toReal * g (h C))
  rw [← hfib]
  refine Finset.sum_congr rfl fun C' _ ↦ Finset.sum_congr rfl fun C hC ↦ ?_
  rw [Finset.mem_filter] at hC
  rw [hC.2]

private theorem expectedSetoid_bind [Fintype V] {α : Type*} [Fintype α]
    (p : PMF α) (k : α → PMF (Setoid V)) (g : Setoid V → ℝ) :
    expectedSetoid (p.bind k) g = ∑ a : α, (p a).toReal * expectedSetoid (k a) g := by
  have : Fintype (Setoid V) := Fintype.ofFinite (Setoid V)
  rw [expectedSetoid_eq]
  simp_rw [expectedSetoid_eq, Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem expectedSetoid_add [Fintype V] (μ : PMF (Setoid V)) (g₁ g₂ : Setoid V → ℝ) :
    expectedSetoid μ (fun C ↦ g₁ C + g₂ C) = expectedSetoid μ g₁ + expectedSetoid μ g₂ := by
  have : Fintype (Setoid V) := Fintype.ofFinite (Setoid V)
  rw [expectedSetoid_eq, expectedSetoid_eq, expectedSetoid_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ ↦ mul_add _ _ _

private theorem expectedSetoid_const [Fintype V] (μ : PMF (Setoid V)) (c : ℝ) :
    expectedSetoid μ (fun _ ↦ c) = c := by
  have : Fintype (Setoid V) := Fintype.ofFinite (Setoid V)
  rw [expectedSetoid_eq, ← Finset.sum_mul]
  have hsum : ∑ C : Setoid V, (μ C).toReal = 1 := by
    have h1 : ∑ C : Setoid V, μ C = 1 := (hasSum_fintype μ).unique μ.hasSum_coe_one
    rw [← ENNReal.toReal_sum (fun C _ ↦ PMF.apply_ne_top μ C), h1]
    simp
  rw [hsum, one_mul]

private theorem expectedSetoid_mono [Fintype V] (μ : PMF (Setoid V)) {g₁ g₂ : Setoid V → ℝ}
    (h : ∀ C, g₁ C ≤ g₂ C) : expectedSetoid μ g₁ ≤ expectedSetoid μ g₂ := by
  have : Fintype (Setoid V) := Fintype.ofFinite (Setoid V)
  rw [expectedSetoid_eq, expectedSetoid_eq]
  exact Finset.sum_le_sum fun C _ ↦ mul_le_mul_of_nonneg_left (h C) ENNReal.toReal_nonneg

/-- Expected MinDisagree cost `𝔼[ALG]` of Algorithm 1 on instance `G` with threshold function `f`
and LP solution `x`. -/
noncomputable def expectedAlgCost [Fintype V] [DecidableEq V]
    (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) : ℝ :=
  expectedSetoid (algPMF f x) G.clusteringCost

/-- Scaling edge weights by `c ≥ 0` scales the expected algorithm cost by `c`. -/
theorem expectedAlgCost_scale [Fintype V] [DecidableEq V]
    (G : CCInstance V) (c : ℝ) (hc : 0 ≤ c) (f : ℝ → ℝ) (x : V → V → ℝ) :
    expectedAlgCost (G.scale c hc) f x = c * expectedAlgCost G f x := by
  have : Fintype (Setoid V) := Fintype.ofFinite (Setoid V)
  unfold expectedAlgCost
  rw [expectedSetoid_eq, expectedSetoid_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [G.clusteringCost_scale c hc C]
  ring

/-- There exists a clustering achieving cost at most `expectedAlgCost`, so `OPT(G) ≤ 𝔼[ALG]`. -/
theorem optCost_le_expectedAlgCost [Fintype V] [DecidableEq V]
    (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) :
    G.optCost ≤ expectedAlgCost G f x := by
  calc G.optCost = expectedSetoid (algPMF f x) (fun _ ↦ G.optCost) :=
        (expectedSetoid_const _ _).symm
    _ ≤ expectedSetoid (algPMF f x) G.clusteringCost :=
        expectedSetoid_mono _ G.optCost_le_clusteringCost

/-- Violations `ALG_t` incurred at a single step when cluster `S ⊆ V_t` is formed
(`main.tex:1264-1265`). -/
noncomputable def stepALG [DecidableEq V] (G : CCInstance V) (V_t S : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t,
    if u ≠ v then
      if G.sign u v then
        if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then G.weight u v else 0
      else
        if u ∈ S ∧ v ∈ S then G.weight u v else 0
    else 0

/-- LP weight `LP_t` removed at a single step when cluster `S ⊆ V_t` is formed
(`main.tex:1271`). -/
noncomputable def stepLP [DecidableEq V] (G : CCInstance V) (V_t S : Finset V)
    (x : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t,
    if u ≠ v ∧ (u ∈ S ∨ v ∈ S) then
      if G.sign u v then G.weight u v * x u v
      else G.weight u v * (1 - x u v)
    else 0

/-- One-step decomposition of clustering cost (`main.tex:1274`):
`cost(V_t, insertCluster S C) = ALG_t(V_t, S) + cost(V_t \ S, C)`. -/
theorem clusteringCostOn_insertCluster [DecidableEq V] (G : CCInstance V) (V_t S : Finset V)
    (C : Setoid V) :
    G.clusteringCostOn V_t (insertCluster S C) =
      stepALG G V_t S + G.clusteringCostOn (V_t \ S) C := by
  classical
  let termC : V → V → ℝ := fun u v ↦
    if u ≠ v then
      if G.sign u v then (if ¬ C.r u v then G.weight u v else 0)
      else (if C.r u v then G.weight u v else 0)
    else 0
  let termStep : V → V → ℝ := fun u v ↦
    if u ≠ v then
      if G.sign u v then
        if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then G.weight u v else 0
      else
        if u ∈ S ∧ v ∈ S then G.weight u v else 0
    else 0
  have hterm : ∀ u ∈ V_t, ∀ v ∈ V_t,
      (if u ≠ v then
        if G.sign u v then (if ¬ (insertCluster S C).r u v then G.weight u v else 0)
        else (if (insertCluster S C).r u v then G.weight u v else 0)
      else 0) =
      termStep u v + (if u ∉ S ∧ v ∉ S then termC u v else 0) := by
    intro u _ v _
    by_cases huv : u ≠ v
    · by_cases hs : G.sign u v = true
      · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;>
          simp [termStep, termC, huv, hs, huS, hvS, insertCluster_rel_iff]
      · have hsf : G.sign u v = false := Bool.eq_false_iff.mpr hs
        by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;>
          simp [termStep, termC, huv, hsf, huS, hvS, insertCluster_rel_iff]
    · push Not at huv
      subst huv
      simp [termStep, termC]
  have hsplit :
      (∑ u ∈ V_t, ∑ v ∈ V_t, if u ∉ S ∧ v ∉ S then termC u v else 0) =
      ∑ u ∈ V_t \ S, ∑ v ∈ V_t \ S, termC u v := by
    have h1 : ∀ u : V, (∑ v ∈ V_t, if u ∉ S ∧ v ∉ S then termC u v else 0) =
        if u ∉ S then ∑ v ∈ V_t \ S, termC u v else 0 := by
      intro u
      by_cases hu : u ∈ S
      · simp [hu]
      · simp only [hu, not_false_eq_true, true_and, ↓reduceIte, Finset.sdiff_eq_filter,
          Finset.sum_filter]
    simp_rw [h1, Finset.sdiff_eq_filter, Finset.sum_filter]
  rw [G.clusteringCostOn_eq, G.clusteringCostOn_eq, stepALG]
  have hsum :
      (∑ u ∈ V_t, ∑ v ∈ V_t,
        if u ≠ v then
          if G.sign u v then (if ¬ (insertCluster S C).r u v then G.weight u v else 0)
          else (if (insertCluster S C).r u v then G.weight u v else 0)
        else 0) =
      (∑ u ∈ V_t, ∑ v ∈ V_t, termStep u v) +
      ∑ u ∈ V_t \ S, ∑ v ∈ V_t \ S, termC u v := by
    rw [← hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv ↦ hterm u hu v hv
  rw [hsum, mul_add]

/-- One-step decomposition of LP weight (`main.tex:1274`):
`LP(V_t) = LP_t(V_t, S) + LP(V_t \ S)`. -/
theorem lpCostOn_eq_stepLP_add [DecidableEq V] (G : CCInstance V) (V_t S : Finset V)
    (x : V → V → ℝ) :
    G.lpCostOn V_t x = stepLP G V_t S x + G.lpCostOn (V_t \ S) x := by
  let term : V → V → ℝ := fun u v ↦
    if G.sign u v then G.weight u v * x u v else G.weight u v * (1 - x u v)
  have hsplit :
      (∑ u ∈ V_t, ∑ v ∈ V_t, if u ∉ S ∧ v ∉ S then (if u ≠ v then term u v else 0) else 0) =
      ∑ u ∈ V_t \ S, ∑ v ∈ V_t \ S, if u ≠ v then term u v else 0 := by
    have h1 : ∀ u : V, (∑ v ∈ V_t,
        if u ∉ S ∧ v ∉ S then (if u ≠ v then term u v else 0) else 0) =
        if u ∉ S then ∑ v ∈ V_t \ S, if u ≠ v then term u v else 0 else 0 := by
      intro u
      by_cases hu : u ∈ S
      · simp [hu]
      · simp only [hu, not_false_eq_true, true_and, ↓reduceIte, Finset.sdiff_eq_filter,
          Finset.sum_filter]
    simp_rw [h1, Finset.sdiff_eq_filter, Finset.sum_filter]
  have hsum :
      (∑ u ∈ V_t, ∑ v ∈ V_t, if u ≠ v then term u v else 0) =
      (∑ u ∈ V_t, ∑ v ∈ V_t, if u ≠ v ∧ (u ∈ S ∨ v ∈ S) then term u v else 0) +
      (∑ u ∈ V_t \ S, ∑ v ∈ V_t \ S, if u ≠ v then term u v else 0) := by
    rw [← hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u ≠ v <;> by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [huv, hu, hv]
  rw [G.lpCostOn_eq, G.lpCostOn_eq, stepLP]
  change (1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t, (if u ≠ v then term u v else 0) =
    (1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t, (if u ≠ v ∧ (u ∈ S ∨ v ∈ S) then term u v else 0) +
    (1 / 2 : ℝ) * ∑ u ∈ V_t \ S, ∑ v ∈ V_t \ S, (if u ≠ v then term u v else 0)
  rw [hsum, mul_add]

end FullAlgorithm

/-! ### Triple-Based Analysis (Section 3.1) and Theorem `thm:L4` (Appendix A) -/

section TripleAnalysis

variable {V : Type*}

/-- Disagreement probability `cost(u, v | w)` of edge `(u, v)` given pivot `w`
(`main.tex:501-505`, with self-loop convention `cost(u, u | w) = 0`, `main.tex:1281-1283`). -/
noncomputable def edgeCost (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) : ℝ := by
  classical
  exact if u = v then 0
    else if G.sign u v then |f (x w u) - f (x w v)|
    else 1 - max (f (x w u)) (f (x w v))

/-- Weighted LP removal contribution `lp(u, v | w)` of edge `(u, v)` given pivot `w`
(`main.tex:509-513`, with self-loop convention `lp(u, u | w) = 0`, `main.tex:1281-1283`). -/
noncomputable def edgeLP (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) : ℝ := by
  classical
  exact if u = v then 0
    else if G.sign u v then x u v * (1 - min (f (x w u)) (f (x w v)))
    else (1 - x u v) * (1 - min (f (x w u)) (f (x w v)))

/-- Self-loop convention `cost(u, u | w) = 0` (`main.tex:1282`). -/
theorem edgeCost_self (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) (u w : V) :
    edgeCost G f x u u w = 0 := by
  classical
  simp [edgeCost]

/-- Self-loop convention `lp(u, u | w) = 0` (`main.tex:1283`). -/
theorem edgeLP_self (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) (u w : V) :
    edgeLP G f x u u w = 0 := by
  classical
  simp [edgeLP]

/-- Explicit formula for `edgeCost` on a positive distinct edge. -/
theorem edgeCost_of_pos (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) {u v w : V}
    (huv : u ≠ v) (hs : G.sign u v = true) :
    edgeCost G f x u v w = |f (x w u) - f (x w v)| := by
  classical
  simp [edgeCost, huv, hs]

/-- Explicit formula for `edgeCost` on a negative distinct edge. -/
theorem edgeCost_of_neg (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) {u v w : V}
    (huv : u ≠ v) (hs : G.sign u v = false) :
    edgeCost G f x u v w = 1 - max (f (x w u)) (f (x w v)) := by
  classical
  simp [edgeCost, huv, hs]

/-- Explicit formula for `edgeLP` on a positive distinct edge. -/
theorem edgeLP_of_pos (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) {u v w : V}
    (huv : u ≠ v) (hs : G.sign u v = true) :
    edgeLP G f x u v w = x u v * (1 - min (f (x w u)) (f (x w v))) := by
  classical
  simp [edgeLP, huv, hs]

/-- Explicit formula for `edgeLP` on a negative distinct edge. -/
theorem edgeLP_of_neg (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) {u v w : V}
    (huv : u ≠ v) (hs : G.sign u v = false) :
    edgeLP G f x u v w = (1 - x u v) * (1 - min (f (x w u)) (f (x w v))) := by
  classical
  simp [edgeLP, huv, hs]

/-- Symmetry of `edgeCost` in its edge endpoints. -/
theorem edgeCost_symm (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) :
    edgeCost G f x u v w = edgeCost G f x v u w := by
  classical
  unfold edgeCost
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte, G.sign_symm u v, abs_sub_comm, max_comm]

/-- Symmetry of `edgeLP` in its edge endpoints. -/
theorem edgeLP_symm (G : CCInstance V) (f : ℝ → ℝ) {x : V → V → ℝ} (hx : IsFeasibleLP x)
    (u v w : V) :
    edgeLP G f x u v w = edgeLP G f x v u w := by
  classical
  unfold edgeLP
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte, G.sign_symm u v, hx.symm u v, min_comm]

/-- Triple algorithm cost `ALG^σ(x, y, z)` for triangle `(u, v, w)` (`main.tex:521`). -/
noncomputable def triangleALG (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) : ℝ :=
  G.weight u v * edgeCost G f x u v w +
    G.weight u w * edgeCost G f x u w v +
    G.weight v w * edgeCost G f x v w u

/-- Triple LP contribution `LP^σ(x, y, z)` for triangle `(u, v, w)` (`main.tex:522`). -/
noncomputable def triangleLP (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) : ℝ :=
  G.weight u v * edgeLP G f x u v w +
    G.weight u w * edgeLP G f x u w v +
    G.weight v w * edgeLP G f x v w u

/-- Scaling edge weights leaves `edgeCost` unchanged. -/
theorem edgeCost_scale (G : CCInstance V) (c : ℝ) (hc : 0 ≤ c)
    (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) :
    edgeCost (G.scale c hc) f x u v w = edgeCost G f x u v w := by
  classical
  simp [edgeCost]

/-- Scaling edge weights leaves `edgeLP` unchanged. -/
theorem edgeLP_scale (G : CCInstance V) (c : ℝ) (hc : 0 ≤ c)
    (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) :
    edgeLP (G.scale c hc) f x u v w = edgeLP G f x u v w := by
  classical
  simp [edgeLP]

/-- Explicit expansion of `triangleALG`. -/
theorem triangleALG_eq (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) :
    triangleALG G f x u v w =
      G.weight u v * edgeCost G f x u v w +
        G.weight u w * edgeCost G f x u w v +
        G.weight v w * edgeCost G f x v w u := by
  rfl

/-- Explicit expansion of `triangleLP`. -/
theorem triangleLP_eq (G : CCInstance V) (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) :
    triangleLP G f x u v w =
      G.weight u v * edgeLP G f x u v w +
        G.weight u w * edgeLP G f x u w v +
        G.weight v w * edgeLP G f x v w u := by
  rfl

/-- Scaling edge weights by `c ≥ 0` scales `triangleALG` by `c`. -/
theorem triangleALG_scale (G : CCInstance V) (c : ℝ) (hc : 0 ≤ c)
    (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) :
    triangleALG (G.scale c hc) f x u v w = c * triangleALG G f x u v w := by
  simp only [triangleALG_eq, CCInstance.scale_weight, edgeCost_scale]
  ring

/-- Scaling edge weights by `c ≥ 0` scales `triangleLP` by `c`. -/
theorem triangleLP_scale (G : CCInstance V) (c : ℝ) (hc : 0 ≤ c)
    (f : ℝ → ℝ) (x : V → V → ℝ) (u v w : V) :
    triangleLP (G.scale c hc) f x u v w = c * triangleLP G f x u v w := by
  simp only [triangleLP_eq, CCInstance.scale_weight, edgeLP_scale]
  ring

/-- Equation (`ALGcost`, `main.tex:1285-1295`): expected step violations `𝔼[ALG_t | V_t]` equal
`(1 / (6 |V_t|)) * ∑_{u, v, w ∈ V_t} ALG^σ(u, v, w)`. -/
theorem expected_stepALG_eq_sum_triangleALG [Fintype V] [DecidableEq V]
    (G : CCInstance V) {f : ℝ → ℝ} (hf_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (0 : ℝ) 1)
    {x : V → V → ℝ} (hx : IsFeasibleLP x) (V_t : Finset V) (hV : V_t.Nonempty) :
    ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal * stepALG G V_t S =
      (1 / (6 * (V_t.card : ℝ))) * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, triangleALG G f x u v w := by
  classical
  have hf : ∀ a b : V, f (x a b) ∈ Set.Icc (0 : ℝ) 1 :=
    fun a b ↦ hf_range (x a b) ⟨hx.nonneg a b, hx.le_one a b⟩
  let A : V → V → V → ℝ := fun u v w ↦ G.weight u v * edgeCost G f x u v w
  have hstep :
      (∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal * stepALG G V_t S) =
      (1 / (2 * (V_t.card : ℝ))) * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, A u v w := by
    have h1 : ∀ S : Finset V,
        (oneStepPMF f x V_t hV S).toReal * stepALG G V_t S =
        (1 / (2 * (V_t.card : ℝ))) * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t,
          (radiusPMF f x V_t w S).toReal *
            (if u ≠ v then
              if G.sign u v then
                if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then G.weight u v else 0
              else
                if u ∈ S ∧ v ∈ S then G.weight u v else 0
            else 0) := by
      intro S
      rw [oneStepPMF_apply_toReal, stepALG]
      have hmul : ((1 / (V_t.card : ℝ)) * ∑ w ∈ V_t, (radiusPMF f x V_t w S).toReal) *
          ((1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t,
            if u ≠ v then
              if G.sign u v then
                if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then G.weight u v else 0
              else
                if u ∈ S ∧ v ∈ S then G.weight u v else 0
            else 0) =
          (1 / (2 * (V_t.card : ℝ))) *
          ((∑ u ∈ V_t, ∑ v ∈ V_t,
            if u ≠ v then
              if G.sign u v then
                if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then G.weight u v else 0
              else
                if u ∈ S ∧ v ∈ S then G.weight u v else 0
            else 0) * ∑ w ∈ V_t, (radiusPMF f x V_t w S).toReal) := by
        ring
      rw [hmul]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases huv : u = v
    · subst huv
      simp [A, edgeCost_self]
    · by_cases hs : G.sign u v = true
      · have heq : (∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
            (if u ≠ v then
              if G.sign u v then
                if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then G.weight u v else 0
              else
                if u ∈ S ∧ v ∈ S then G.weight u v else 0
            else 0)) =
            G.weight u v * ∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
              (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hc : (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)
          · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, hs, hc, mul_one]; ring
          · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, hs, hc, mul_zero]
        rw [heq, sum_radiusPMF_disagree_pos hu hv (hf w u) (hf w v)]
        simp [A, edgeCost_of_pos, huv, hs]
      · have hsf : G.sign u v = false := Bool.eq_false_iff.mpr hs
        have heq : (∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
            (if u ≠ v then
              if G.sign u v then
                if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then G.weight u v else 0
              else
                if u ∈ S ∧ v ∈ S then G.weight u v else 0
            else 0)) =
            G.weight u v * ∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
              (if u ∈ S ∧ v ∈ S then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hc : u ∈ S ∧ v ∈ S
          · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, hsf, Bool.false_eq_true,
              hc.1, hc.2, and_self, mul_one]; ring
          · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, hsf, Bool.false_eq_true, hc,
              mul_zero]
        rw [heq, sum_radiusPMF_disagree_neg hu hv (hf w u) (hf w v)]
        simp [A, edgeCost_of_neg, huv, hsf]
  have htriple :
      ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, triangleALG G f x u v w =
      3 * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, A u v w := by
    have htri : ∀ u v w, triangleALG G f x u v w = A u v w + A u w v + A v w u :=
      fun _ _ _ ↦ rfl
    simp_rw [htri, Finset.sum_add_distrib]
    have h2 : ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, A u w v =
        ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, A u v w :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    have h3 : ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, A v w u =
        ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, A u v w := by
      calc ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, A v w u
          = ∑ v ∈ V_t, ∑ u ∈ V_t, ∑ w ∈ V_t, A v w u := Finset.sum_comm
        _ = ∑ v ∈ V_t, ∑ w ∈ V_t, ∑ u ∈ V_t, A v w u :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h2, h3]
    ring
  rw [hstep, htriple]
  ring

/-- Equation (`LPcost`, `main.tex:1289-1300`): expected removed LP weight `𝔼[LP_t | V_t]` equals
`(1 / (6 |V_t|)) * ∑_{u, v, w ∈ V_t} LP^σ(u, v, w)`. -/
theorem expected_stepLP_eq_sum_triangleLP [Fintype V] [DecidableEq V]
    (G : CCInstance V) {f : ℝ → ℝ} (hf_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (0 : ℝ) 1)
    {x : V → V → ℝ} (hx : IsFeasibleLP x) (V_t : Finset V) (hV : V_t.Nonempty) :
    ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal * stepLP G V_t S x =
      (1 / (6 * (V_t.card : ℝ))) * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, triangleLP G f x u v w := by
  classical
  have hf : ∀ a b : V, f (x a b) ∈ Set.Icc (0 : ℝ) 1 :=
    fun a b ↦ hf_range (x a b) ⟨hx.nonneg a b, hx.le_one a b⟩
  let B : V → V → V → ℝ := fun u v w ↦ G.weight u v * edgeLP G f x u v w
  have hstep :
      (∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal * stepLP G V_t S x) =
      (1 / (2 * (V_t.card : ℝ))) * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, B u v w := by
    have h1 : ∀ S : Finset V,
        (oneStepPMF f x V_t hV S).toReal * stepLP G V_t S x =
        (1 / (2 * (V_t.card : ℝ))) * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t,
          (radiusPMF f x V_t w S).toReal *
            (if u ≠ v ∧ (u ∈ S ∨ v ∈ S) then
              if G.sign u v then G.weight u v * x u v
              else G.weight u v * (1 - x u v)
            else 0) := by
      intro S
      rw [oneStepPMF_apply_toReal, stepLP]
      have hmul : ((1 / (V_t.card : ℝ)) * ∑ w ∈ V_t, (radiusPMF f x V_t w S).toReal) *
          ((1 / 2 : ℝ) * ∑ u ∈ V_t, ∑ v ∈ V_t,
            if u ≠ v ∧ (u ∈ S ∨ v ∈ S) then
              if G.sign u v then G.weight u v * x u v
              else G.weight u v * (1 - x u v)
            else 0) =
          (1 / (2 * (V_t.card : ℝ))) *
          ((∑ u ∈ V_t, ∑ v ∈ V_t,
            if u ≠ v ∧ (u ∈ S ∨ v ∈ S) then
              if G.sign u v then G.weight u v * x u v
              else G.weight u v * (1 - x u v)
            else 0) * ∑ w ∈ V_t, (radiusPMF f x V_t w S).toReal) := by
        ring
      rw [hmul]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases huv : u = v
    · subst huv
      simp [B, edgeLP_self]
    · by_cases hs : G.sign u v = true
      · have heq : (∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
            (if u ≠ v ∧ (u ∈ S ∨ v ∈ S) then
              if G.sign u v then G.weight u v * x u v
              else G.weight u v * (1 - x u v)
            else 0)) =
            (G.weight u v * x u v) * ∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
              (if u ∈ S ∨ v ∈ S then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hc : u ∈ S ∨ v ∈ S
          · simp only [huv, ne_eq, not_false_eq_true, hc, and_self, ↓reduceIte, hs, mul_one]; ring
          · simp only [huv, ne_eq, not_false_eq_true, hc, and_false, ↓reduceIte, mul_zero]
        rw [heq, sum_radiusPMF_removed hu hv (hf w u) (hf w v)]
        simp [B, edgeLP_of_pos, huv, hs, mul_assoc]
      · have hsf : G.sign u v = false := Bool.eq_false_iff.mpr hs
        have heq : (∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
            (if u ≠ v ∧ (u ∈ S ∨ v ∈ S) then
              if G.sign u v then G.weight u v * x u v
              else G.weight u v * (1 - x u v)
            else 0)) =
            (G.weight u v * (1 - x u v)) * ∑ S : Finset V, (radiusPMF f x V_t w S).toReal *
              (if u ∈ S ∨ v ∈ S then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hc : u ∈ S ∨ v ∈ S
          · simp only [huv, ne_eq, not_false_eq_true, hc, and_self, ↓reduceIte, hsf,
              Bool.false_eq_true, mul_one]; ring
          · simp only [huv, ne_eq, not_false_eq_true, hc, and_false, ↓reduceIte, mul_zero]
        rw [heq, sum_radiusPMF_removed hu hv (hf w u) (hf w v)]
        simp [B, edgeLP_of_neg, huv, hsf, mul_assoc]
  have htriple :
      ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, triangleLP G f x u v w =
      3 * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, B u v w := by
    have htri : ∀ u v w, triangleLP G f x u v w = B u v w + B u w v + B v w u :=
      fun _ _ _ ↦ rfl
    simp_rw [htri, Finset.sum_add_distrib]
    have h2 : ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, B u w v =
        ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, B u v w :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    have h3 : ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, B v w u =
        ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, B u v w := by
      calc ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, B v w u
          = ∑ v ∈ V_t, ∑ u ∈ V_t, ∑ w ∈ V_t, B v w u := Finset.sum_comm
        _ = ∑ v ∈ V_t, ∑ w ∈ V_t, ∑ u ∈ V_t, B v w u :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h2, h3]
    ring
  rw [hstep, htriple]
  ring

/-- Inductive form of Theorem `thm:L4` on any active vertex subset `V_t ⊆ V`. -/
theorem theorem_L4_on [Fintype V] [DecidableEq V]
    (G : CCInstance V) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (0 : ℝ) 1)
    {x : V → V → ℝ} (hx : IsFeasibleLP x) {ρ : ℝ}
    (htri : ∀ u v w : V, triangleALG G f x u v w ≤ ρ * triangleLP G f x u v w)
    (V_t : Finset V) :
    expectedSetoid (algPMFOn f x V_t) (G.clusteringCostOn V_t) ≤ ρ * G.lpCostOn V_t x := by
  induction hn : V_t.card using Nat.strong_induction_on generalizing V_t with
  | ind k ih =>
    rw [algPMFOn]
    by_cases hV : V_t.Nonempty
    · simp only [hV, ↓reduceDIte]
      rw [expectedSetoid_bind]
      have hterm : ∀ S : Finset V,
          (oneStepPMF f x V_t hV S).toReal *
            expectedSetoid
              (if _hlt : (V_t \ S).card < V_t.card then
                (algPMFOn f x (V_t \ S)).map (insertCluster S)
              else
                PMF.pure (insertCluster V_t ⊥))
              (G.clusteringCostOn V_t) ≤
          (oneStepPMF f x V_t hV S).toReal *
            (stepALG G V_t S + ρ * G.lpCostOn (V_t \ S) x) := by
        intro S
        by_cases hsupp : S ∈ (oneStepPMF f x V_t hV).support
        · have hlt : (V_t \ S).card < V_t.card :=
            (mem_support_oneStepPMF hV hf0 hx.diag hsupp).2.2
          simp only [hlt, ↓reduceDIte]
          rw [expectedSetoid_map]
          have hdecomp : (fun C ↦ G.clusteringCostOn V_t (insertCluster S C)) =
              fun C ↦ stepALG G V_t S + G.clusteringCostOn (V_t \ S) C := by
            ext C; exact clusteringCostOn_insertCluster G V_t S C
          rw [hdecomp, expectedSetoid_add, expectedSetoid_const]
          have hih := ih (V_t \ S).card (hn ▸ hlt) (V_t \ S) rfl
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hih) ENNReal.toReal_nonneg
        · have hzero : (oneStepPMF f x V_t hV S).toReal = 0 := by
            rw [PMF.mem_support_iff, not_not] at hsupp
            simp [hsupp]
          simp [hzero]
      have hstep_le :
          ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal * stepALG G V_t S ≤
          ρ * ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal * stepLP G V_t S x := by
        rw [expected_stepALG_eq_sum_triangleALG G hf_range hx V_t hV,
          expected_stepLP_eq_sum_triangleLP G hf_range hx V_t hV]
        have hpos : 0 ≤ (1 / (6 * (V_t.card : ℝ))) := by positivity
        have hsum_tri :
            ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, triangleALG G f x u v w ≤
            ρ * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, triangleLP G f x u v w := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun w _ ↦ htri u v w
        calc (1 / (6 * (V_t.card : ℝ))) *
              ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, triangleALG G f x u v w
            ≤ (1 / (6 * (V_t.card : ℝ))) *
              (ρ * ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, triangleLP G f x u v w) :=
              mul_le_mul_of_nonneg_left hsum_tri hpos
          _ = ρ * ((1 / (6 * (V_t.card : ℝ))) *
              ∑ u ∈ V_t, ∑ v ∈ V_t, ∑ w ∈ V_t, triangleLP G f x u v w) := by ring
      have hprob_sum : ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal = 1 := by
        have h1 : ∑ S : Finset V, oneStepPMF f x V_t hV S = 1 :=
          (hasSum_fintype _).unique (oneStepPMF f x V_t hV).hasSum_coe_one
        rw [← ENNReal.toReal_sum (fun S _ ↦ PMF.apply_ne_top _ S), h1]
        simp
      have hlp_total :
          ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal *
            (stepLP G V_t S x + G.lpCostOn (V_t \ S) x) = G.lpCostOn V_t x := by
        have hcongr : ∀ S : Finset V,
            (oneStepPMF f x V_t hV S).toReal * (stepLP G V_t S x + G.lpCostOn (V_t \ S) x) =
            (oneStepPMF f x V_t hV S).toReal * G.lpCostOn V_t x := by
          intro S
          rw [← lpCostOn_eq_stepLP_add G V_t S x]
        simp_rw [hcongr, ← Finset.sum_mul, hprob_sum, one_mul]
      calc ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal *
              expectedSetoid
                (if _hlt : (V_t \ S).card < V_t.card then
                  (algPMFOn f x (V_t \ S)).map (insertCluster S)
                else
                  PMF.pure (insertCluster V_t ⊥))
                (G.clusteringCostOn V_t)
          ≤ ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal *
              (stepALG G V_t S + ρ * G.lpCostOn (V_t \ S) x) :=
            Finset.sum_le_sum fun S _ ↦ hterm S
        _ = (∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal * stepALG G V_t S) +
              ρ * ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal *
                G.lpCostOn (V_t \ S) x := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun S _ ↦ by ring
        _ ≤ ρ * (∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal * stepLP G V_t S x) +
              ρ * ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal *
                G.lpCostOn (V_t \ S) x :=
            add_le_add hstep_le le_rfl
        _ = ρ * ∑ S : Finset V, (oneStepPMF f x V_t hV S).toReal *
              (stepLP G V_t S x + G.lpCostOn (V_t \ S) x) := by
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun S _ ↦ (mul_add _ _ _).symm
        _ = ρ * G.lpCostOn V_t x := by rw [hlp_total]
    · simp only [hV, ↓reduceDIte, expectedSetoid_pure]
      have hempty : V_t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
      subst hempty
      classical
      rw [G.clusteringCostOn_eq, G.lpCostOn_eq]
      simp

/-- **Theorem `thm:L4`** (`main.tex:527-531`, Appendix A `main.tex:1255-1304`; following
[ACN08, CMSY15]): if `f : [0, 1] → [0, 1]` satisfies `f(0) = 0` and for every triple of vertices
`(u, v, w)` we have `ALG^σ(x, y, z) ≤ ρ * LP^σ(x, y, z)`, then Algorithm 1 achieves expected cost
at most `ρ * LP(G, x)` (and works unchanged when edges have zero weight). -/
theorem theorem_L4 [Fintype V] [DecidableEq V]
    (G : CCInstance V) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_range : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (0 : ℝ) 1)
    {x : V → V → ℝ} (hx : IsFeasibleLP x) {ρ : ℝ}
    (htri : ∀ u v w : V, triangleALG G f x u v w ≤ ρ * triangleLP G f x u v w) :
    expectedAlgCost G f x ≤ ρ * G.lpCost x := by
  have hfun : G.clusteringCostOn Finset.univ = G.clusteringCost :=
    funext G.clusteringCostOn_univ
  have h := theorem_L4_on G hf0 hf_range hx htri Finset.univ
  rwa [hfun, G.lpCostOn_univ] at h

end TripleAnalysis

end Papers.arxiv_2108_05696
