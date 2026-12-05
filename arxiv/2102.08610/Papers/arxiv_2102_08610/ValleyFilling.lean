module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niangjun Chen, Christian Kurniawan, Yorie
   Nakahira, Lijun Chen, Steven H. Low, "Smoothed Least-Laxity-First Algorithm for EV Charging",
   arXiv:2102.08610 (v1), https://arxiv.org/abs/2102.08610, DOI:
   https://doi.org/10.1109/TSG.2021.3138615. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import «Papers».arxiv_2102_08610.Threshold
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Valley-Filling KKT Optimality for Online Laxity Maximization

This module formalizes the one-step online laxity maximization problem, its Karush-Kuhn-Tucker
(KKT) optimality conditions, and Proposition 2 establishing that the boundary-sum threshold rate
vector uniquely maximizes the strictly concave online laxity objective under standard Lean axioms,
following Section II-C of Niangjun Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen, and
Steven H. Low, *Smoothed Least-Laxity-First Algorithm for EV Charging* (`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».Instance.nextLaxityOfStep`,
  `Papers.«arxiv-2102.08610».Instance.IsOnlineStepFeasible`,
  `Papers.«arxiv-2102.08610».Instance.onlineLaxityObj`: one-step-ahead laxity, step feasibility,
  and online objective.
* `Papers.«arxiv-2102.08610».Instance.OnlineStepKKT`: KKT optimality system.
* `Papers.«arxiv-2102.08610».Instance.proposition_valley_filling`: KKT optimality, uniqueness, and
  valley-filling threshold characterization.

## Source correspondence

* `\label{eq:online_laxity}`: `Instance.IsOnlineStepFeasible`, `Instance.onlineLaxityObj`.
* `\label{eq:kkt1}`–`\label{eq:kkt6}`, `\label{eq:kkt_c1}`–`\label{eq:kkt_c3}`:
  `Instance.OnlineStepKKT`.
* `\label{proposition:valley_filling}`, `\label{eq:threshold}`, `\label{eq:threshold2}`:
  `Instance.proposition_valley_filling`.

## Formalization notes

* In `\label{eq:kkt4}` (`OnlineStepKKT`), the printed stationarity equation swaps the signs of the
  dual multipliers $\bar{\lambda}_i, \underline{\lambda}_i \ge 0$ and leaves $v \in \mathbb{R}$
  unconstrained; concavity stationarity is $f'(\ell_i(t+1)) - \bar{\lambda}_i +
  \underline{\lambda}_i - \mu = 0$ with $\mu = -v \ge 0$ (`erratum_kkt_dual_sign` in
  `Errata.lean` and `README.md#formalization-notes`). In addition,
  `\label{eq:kkt_c1}`–`\label{eq:kkt_c3}` pull
  $-\underline{\lambda}_i$ and $+\hat{\lambda}_i$ (typo for $\bar{\lambda}_i$) linearly outside
  $f'^{-1}(-v)$ with reversed inequality signs and write `{0, min}` instead of `(0, min)` in
  `\label{eq:kkt_c2}`.
-/

public section

namespace Papers.arxiv_2102_08610

namespace Instance

section OnlineOptimization

/-- One-step-ahead laxity $\ell_i(t+1)$ induced by applying single-step rate vector `rStep` to
remaining-energy state `remE` at time $t$. -/
noncomputable def nextLaxityOfStep {V : Type*} (I : Instance V) (remE : V → ℝ) (t : ℕ)
    (rStep : V → ℝ) (i : V) : ℝ :=
  I.laxityOfRem (fun j ↦ remE j - rStep j) (t + 1) i

theorem nextLaxityOfStep_def {V : Type*} (I : Instance V) (remE : V → ℝ) (t : ℕ)
    (rStep : V → ℝ) (i : V) :
    I.nextLaxityOfStep remE t rStep i =
      I.laxityOfRem (fun j ↦ remE j - rStep j) (t + 1) i := by
  rfl

/-- Along any charging trajectory `r`, `nextLaxityOfStep` at time $t$ equals
`I.laxity r i (t+1)`. -/
theorem nextLaxityOfStep_eq_laxity_succ {V : Type*} (I : Instance V) (r : V → ℕ → ℝ) (t : ℕ)
    (i : V) :
    I.nextLaxityOfStep (fun j ↦ I.remEnergy r j t) t (fun j ↦ r j t) i =
      I.laxity r i (t + 1) := by
  simp only [nextLaxityOfStep_def, laxity_def, remEnergy_succ]

/-- Before departure ($t < d_i$), $\ell_i(t+1) = \ell_i(t) - 1 + r_i(t) / \bar{r}_i$. -/
theorem nextLaxityOfStep_of_lt_d {V : Type*} (I : Instance V) (remE : V → ℝ) {t : ℕ}
    (rStep : V → ℝ) {i : V} (ht : t < I.d i) :
    I.nextLaxityOfStep remE t rStep i =
      I.laxityOfRem remE t i - 1 + rStep i / I.rBar i := by
  have hle : t + 1 ≤ I.d i := ht
  rw [nextLaxityOfStep_def, laxityOfRem_apply, laxityOfRem_apply,
    max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hle)),
    max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr ht.le)), Nat.cast_add, Nat.cast_one]
  ring

variable {V : Type*} [Fintype V]

/-- Feasibility of a single-step rate vector `rStep` at time $t$ for the online laxity maximization
problem given remaining-energy vector `remE`. -/
def IsOnlineStepFeasible (I : Instance V) (remE : V → ℝ) (t : ℕ) (rStep : V → ℝ) : Prop :=
  (∀ i, I.a i ≤ t → t < I.d i → 0 ≤ rStep i ∧ rStep i ≤ I.rBar i ∧ rStep i ≤ remE i) ∧
  (∀ i, ¬(I.a i ≤ t ∧ t < I.d i) → rStep i = 0) ∧
  ∑ i : V, rStep i ≤ I.P t

theorem isOnlineStepFeasible_def (I : Instance V) (remE : V → ℝ) (t : ℕ) (rStep : V → ℝ) :
    I.IsOnlineStepFeasible remE t rStep =
      ((∀ i, I.a i ≤ t → t < I.d i → 0 ≤ rStep i ∧ rStep i ≤ I.rBar i ∧ rStep i ≤ remE i) ∧
       (∀ i, ¬(I.a i ≤ t ∧ t < I.d i) → rStep i = 0) ∧
       ∑ i : V, rStep i ≤ I.P t) := by
  rfl

@[simp]
theorem isOnlineStepFeasible_iff {I : Instance V} {remE : V → ℝ} {t : ℕ} {rStep : V → ℝ} :
    I.IsOnlineStepFeasible remE t rStep ↔
      (∀ i, I.a i ≤ t → t < I.d i → 0 ≤ rStep i ∧ rStep i ≤ I.rBar i ∧ rStep i ≤ remE i) ∧
      (∀ i, ¬(I.a i ≤ t ∧ t < I.d i) → rStep i = 0) ∧
      ∑ i : V, rStep i ≤ I.P t := by
  rfl

/-- Objective $\sum_{i \in \mathscr{V}} \bar{r}_i f(\ell_i(t+1))$ of the one-step online laxity
maximization problem. -/
noncomputable def onlineLaxityObj (I : Instance V) (remE : V → ℝ) (t : ℕ) (f : ℝ → ℝ)
    (rStep : V → ℝ) : ℝ :=
  ∑ i : V, I.rBar i * f (I.nextLaxityOfStep remE t rStep i)

theorem onlineLaxityObj_def (I : Instance V) (remE : V → ℝ) (t : ℕ) (f : ℝ → ℝ)
    (rStep : V → ℝ) :
    I.onlineLaxityObj remE t f rStep =
      ∑ i : V, I.rBar i * f (I.nextLaxityOfStep remE t rStep i) := by
  rfl

/-- Karush-Kuhn-Tucker (KKT) optimality conditions for the one-step online laxity maximization
problem with dual multipliers `lamLo`, `lamHi`, and `mu` ($v = -\mu$). -/
def OnlineStepKKT (I : Instance V) (remE : V → ℝ) (t : ℕ) (f : ℝ → ℝ)
    (rStep lamLo lamHi : V → ℝ) (mu : ℝ) : Prop :=
  (∀ i ∈ I.activeEVs t, 0 ≤ rStep i) ∧
  (∀ i ∈ I.activeEVs t, rStep i ≤ min (remE i) (I.rBar i)) ∧
  (∀ i, i ∉ I.activeEVs t → rStep i = 0) ∧
  (∑ i ∈ I.activeEVs t, rStep i ≤ I.P t) ∧
  (∀ i ∈ I.activeEVs t,
    deriv f (I.nextLaxityOfStep remE t rStep i) - lamHi i + lamLo i - mu = 0) ∧
  (∀ i ∈ I.activeEVs t, 0 ≤ lamLo i ∧ 0 ≤ lamHi i) ∧
  0 ≤ mu ∧
  (∀ i ∈ I.activeEVs t,
    lamLo i * rStep i = 0 ∧ lamHi i * (rStep i - min (remE i) (I.rBar i)) = 0) ∧
  mu * (∑ i ∈ I.activeEVs t, rStep i - I.P t) = 0

/-- First-order strict concavity bound on $\mathbb{R}$: for a strictly concave differentiable
function $f$ and distinct points $x \ne y$, $f(y) - f(x) < f'(x)(y - x)$. -/
private theorem strictConcave_sub_lt_deriv_mul {f : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ Set.univ f) (hdiff : Differentiable ℝ f) {x y : ℝ}
    (hxy : x ≠ y) :
    f y - f x < deriv f x * (y - x) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hslope : slope f x y < deriv f x :=
      hconc.slope_lt_deriv (Set.mem_univ x) (Set.mem_univ y) hlt (hdiff x)
    rw [slope_def_field] at hslope
    exact (div_lt_iff₀ (sub_pos.mpr hlt)).mp hslope
  · have hslope : deriv f x < slope f y x :=
      hconc.deriv_lt_slope (Set.mem_univ y) (Set.mem_univ x) hgt (hdiff x)
    rw [slope_def_field] at hslope
    have hmul : deriv f x * (x - y) < f x - f y :=
      (lt_div_iff₀ (sub_pos.mpr hgt)).mp hslope
    linarith

/-- First-order concavity bound on $\mathbb{R}$: $f(y) - f(x) \le f'(x)(y - x)$. -/
private theorem strictConcave_sub_le_deriv_mul {f : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ Set.univ f) (hdiff : Differentiable ℝ f) (x y : ℝ) :
    f y - f x ≤ deriv f x * (y - x) := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · exact (strictConcave_sub_lt_deriv_mul hconc hdiff hxy).le

/-- Every strictly increasing, strictly concave differentiable function on $\mathbb{R}$ has
strictly positive derivative everywhere. -/
private theorem deriv_pos_of_strictConcave_strictMono {f : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ Set.univ f) (hmono : StrictMono f) (hdiff : Differentiable ℝ f)
    (x : ℝ) : 0 < deriv f x := by
  have hlt : x < x + 1 := by linarith
  have hslope : slope f x (x + 1) < deriv f x :=
    hconc.slope_lt_deriv (Set.mem_univ x) (Set.mem_univ (x + 1)) hlt (hdiff x)
  rw [slope_def_field] at hslope
  have hsub : x + 1 - x = 1 := by ring
  rw [hsub, div_one] at hslope
  linarith [hmono hlt]

/-- Valley-filling solution, KKT optimality, and uniqueness for the one-step online laxity
maximization problem. -/
theorem proposition_valley_filling (I : Instance V) (remE : V → ℝ) (t : ℕ) (f : ℝ → ℝ)
    (hrem : ∀ i ∈ I.activeEVs t, 0 ≤ remE i)
    (hconc : StrictConcaveOn ℝ Set.univ f) (hmono : StrictMono f) (hC2 : ContDiff ℝ 2 f) :
    let L := I.sLLFThreshold remE t
    let rStar := I.thresholdRate remE t L
    (∀ i ∈ I.activeEVs t,
      rStar i = clampRate (min (I.rBar i) (remE i))
        (I.rBar i * (L - I.laxityOfRem remE t i + 1))) ∧
    (∑ i ∈ I.activeEVs t, rStar i =
      min (I.P t) (∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i))) ∧
    I.IsOnlineStepFeasible remE t rStar ∧
    (∃ lamLo lamHi : V → ℝ, ∃ mu : ℝ, I.OnlineStepKKT remE t f rStar lamLo lamHi mu) ∧
    (∀ rStep : V → ℝ, I.IsOnlineStepFeasible remE t rStep →
      I.onlineLaxityObj remE t f rStep ≤ I.onlineLaxityObj remE t f rStar ∧
      (I.onlineLaxityObj remE t f rStep = I.onlineLaxityObj remE t f rStar ↔ rStep = rStar)) := by
  intro L rStar
  have hdiff : Differentiable ℝ f := hC2.differentiable (by norm_num)
  have hanti : Antitone (deriv f) := fun x y hxy ↦
    (hconc.strictAntiOn_deriv (fun z _ ↦ hdiff z)).antitoneOn
      (Set.mem_univ x) (Set.mem_univ y) hxy
  have hcap_eq : ∀ i ∈ I.activeEVs t, I.stepCap remE i = min (I.rBar i) (remE i) :=
    fun i hi ↦ I.stepCap_of_nonneg (hrem i hi)
  have h1 : ∀ i ∈ I.activeEVs t,
      rStar i = clampRate (min (I.rBar i) (remE i))
        (I.rBar i * (L - I.laxityOfRem remE t i + 1)) := by
    intro i hi
    change I.thresholdRate remE t L i = _
    rw [I.thresholdRate_of_active remE L (mem_activeEVs_iff.mp hi), hcap_eq i hi]
  have h2 : ∑ i ∈ I.activeEVs t, rStar i =
      min (I.P t) (∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i)) := by
    have hspec : ∑ i ∈ I.activeEVs t, rStar i =
        min (I.P t) (∑ i ∈ I.activeEVs t, I.stepCap remE i) := by
      rw [← I.thresholdSum_def remE t L, I.sLLFThreshold_spec remE t, I.targetPower_def]
    rw [hspec]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ hcap_eq i hi
  have h3 : I.IsOnlineStepFeasible remE t rStar := by
    rw [isOnlineStepFeasible_iff]
    refine ⟨?_, fun i hi ↦ I.thresholdRate_of_inactive remE L hi, ?_⟩
    · intro i hai hdi
      have hi : i ∈ I.activeEVs t := mem_activeEVs_iff.mpr ⟨hai, hdi⟩
      refine ⟨I.thresholdRate_nonneg remE t L i, I.thresholdRate_le_rBar remE t L i, ?_⟩
      exact le_trans (I.thresholdRate_le_stepCap remE t L i)
        (I.stepCap_le_remE_of_nonneg (hrem i hi))
    · rw [← I.thresholdSum_eq_sum_univ remE t L, I.sLLFThreshold_spec remE t, targetPower_def]
      exact min_le_left _ _
  -- Helper relating rStar i to L and nextLaxityOfStep for active i
  have hlax_le_L_of_pos : ∀ i ∈ I.activeEVs t, 0 < rStar i →
      I.nextLaxityOfStep remE t rStar i ≤ L := by
    intro i hi hpos
    have hact := mem_activeEVs_iff.mp hi
    have hle_raw : rStar i ≤ I.rBar i * (L - I.laxityOfRem remE t i + 1) := by
      rw [h1 i hi] at hpos ⊢
      exact clampRate_le_self_of_pos hpos
    have hdiv : rStar i / I.rBar i ≤ L - I.laxityOfRem remE t i + 1 :=
      (div_le_iff₀ (I.rBar_pos i)).mpr (by linarith)
    rw [I.nextLaxityOfStep_of_lt_d remE rStar hact.2]
    linarith
  have hL_le_lax_of_lt : ∀ i ∈ I.activeEVs t, rStar i < min (I.rBar i) (remE i) →
      L ≤ I.nextLaxityOfStep remE t rStar i := by
    intro i hi hlt
    have hact := mem_activeEVs_iff.mp hi
    have hge_raw : I.rBar i * (L - I.laxityOfRem remE t i + 1) ≤ rStar i := by
      rw [h1 i hi] at hlt ⊢
      exact le_clampRate_of_lt_cap hlt
    have hdiv : L - I.laxityOfRem remE t i + 1 ≤ rStar i / I.rBar i :=
      (le_div_iff₀ (I.rBar_pos i)).mpr (by linarith)
    rw [I.nextLaxityOfStep_of_lt_d remE rStar hact.2]
    linarith
  have h4 : ∃ lamLo lamHi : V → ℝ, ∃ mu : ℝ, I.OnlineStepKKT remE t f rStar lamLo lamHi mu := by
    by_cases hover : I.P t < ∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i)
    · let mu : ℝ := deriv f L
      let dVal : V → ℝ := fun i ↦ deriv f (I.nextLaxityOfStep remE t rStar i)
      let lamLo : V → ℝ := fun i ↦ max (mu - dVal i) 0
      let lamHi : V → ℝ := fun i ↦ max (dVal i - mu) 0
      refine ⟨lamLo, lamHi, mu, ?_⟩
      refine ⟨fun i _ ↦ I.thresholdRate_nonneg remE t L i, ?_, ?_, ?_, ?_, ?_,
        (deriv_pos_of_strictConcave_strictMono hconc hmono hdiff L).le, ?_, ?_⟩
      · intro i hi
        rw [min_comm, ← hcap_eq i hi]
        exact I.thresholdRate_le_stepCap remE t L i
      · intro i hi
        rw [mem_activeEVs_iff] at hi
        exact I.thresholdRate_of_inactive remE L hi
      · rw [h2]
        exact min_le_left _ _
      · intro i _
        simp only [lamLo, lamHi, dVal]
        rcases le_total mu (deriv f (I.nextLaxityOfStep remE t rStar i)) with hle | hge
        · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
          ring
        · rw [max_eq_right (sub_nonpos.mpr hge), max_eq_left (sub_nonneg.mpr hge)]
          ring
      · intro i _
        exact ⟨le_max_right _ _, le_max_right _ _⟩
      · intro i hi
        refine ⟨?_, ?_⟩
        · by_cases hpos : 0 < rStar i
          · have hdge : mu ≤ dVal i := hanti (hlax_le_L_of_pos i hi hpos)
            have hlo0 : lamLo i = 0 := max_eq_right (sub_nonpos.mpr hdge)
            rw [hlo0, zero_mul]
          · have hr0 : rStar i = 0 :=
              le_antisymm (not_lt.mp hpos) (I.thresholdRate_nonneg remE t L i)
            rw [hr0, mul_zero]
        · rw [min_comm]
          by_cases hlt : rStar i < min (I.rBar i) (remE i)
          · have hdle : dVal i ≤ mu := hanti (hL_le_lax_of_lt i hi hlt)
            have hhi0 : lamHi i = 0 := max_eq_right (sub_nonpos.mpr hdle)
            rw [hhi0, zero_mul]
          · have hle_cap : rStar i ≤ min (I.rBar i) (remE i) := by
              rw [← hcap_eq i hi]
              exact I.thresholdRate_le_stepCap remE t L i
            have heq_cap : rStar i = min (I.rBar i) (remE i) :=
              le_antisymm hle_cap (not_lt.mp hlt)
            rw [heq_cap, sub_self, mul_zero]
      · rw [h2, min_eq_left hover.le, sub_self, mul_zero]
    · have hleP : ∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i) ≤ I.P t := not_lt.mp hover
      have hrStar_cap : ∀ i ∈ I.activeEVs t, rStar i = min (I.rBar i) (remE i) := by
        have hsum_eq : ∑ i ∈ I.activeEVs t, rStar i =
            ∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i) := by
          rw [h2, min_eq_right hleP]
        have hpoint : ∀ j ∈ I.activeEVs t, rStar j ≤ min (I.rBar j) (remE j) := by
          intro j hj
          rw [← hcap_eq j hj]
          exact I.thresholdRate_le_stepCap remE t L j
        exact fun i hi ↦ (Finset.sum_eq_sum_iff_of_le hpoint).mp hsum_eq i hi
      refine ⟨fun _ ↦ 0, fun i ↦ deriv f (I.nextLaxityOfStep remE t rStar i), 0, ?_⟩
      refine ⟨fun i _ ↦ I.thresholdRate_nonneg remE t L i, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_,
        zero_mul _⟩
      · intro i hi
        rw [min_comm, hrStar_cap i hi]
      · intro i hi
        rw [mem_activeEVs_iff] at hi
        exact I.thresholdRate_of_inactive remE L hi
      · rw [h2]
        exact min_le_left _ _
      · intro i _
        ring
      · intro i _
        exact ⟨le_rfl, (deriv_pos_of_strictConcave_strictMono hconc hmono hdiff _).le⟩
      · intro i hi
        rw [zero_mul, min_comm, hrStar_cap i hi, sub_self, mul_zero]
        exact ⟨rfl, rfl⟩
  have h5 : ∀ rStep : V → ℝ, I.IsOnlineStepFeasible remE t rStep →
      I.onlineLaxityObj remE t f rStep ≤ I.onlineLaxityObj remE t f rStar ∧
      (I.onlineLaxityObj remE t f rStep = I.onlineLaxityObj remE t f rStar ↔ rStep = rStar) := by
    intro rStep hfeas
    rw [isOnlineStepFeasible_iff] at hfeas
    rcases hfeas with ⟨hact_bds, hinact_zero, hsum_le_P⟩
    have hrStar_inact : ∀ i, ¬(I.a i ≤ t ∧ t < I.d i) → rStar i = 0 :=
      fun i hi ↦ I.thresholdRate_of_inactive remE L hi
    have hinact_eq : ∀ i, i ∉ I.activeEVs t →
        I.rBar i * f (I.nextLaxityOfStep remE t rStep i) =
          I.rBar i * f (I.nextLaxityOfStep remE t rStar i) := by
      intro i hi
      have hna : ¬(I.a i ≤ t ∧ t < I.d i) := fun h ↦ hi (mem_activeEVs_iff.mpr h)
      have heq_lax : I.nextLaxityOfStep remE t rStep i = I.nextLaxityOfStep remE t rStar i := by
        simp only [nextLaxityOfStep_def, laxityOfRem_apply]
        rw [hinact_zero i hna, hrStar_inact i hna]
      rw [heq_lax]
    have hobj_diff : I.onlineLaxityObj remE t f rStep - I.onlineLaxityObj remE t f rStar =
        ∑ i ∈ I.activeEVs t,
          I.rBar i * (f (I.nextLaxityOfStep remE t rStep i) -
            f (I.nextLaxityOfStep remE t rStar i)) := by
      rw [onlineLaxityObj_def, onlineLaxityObj_def, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [mul_sub, hinact_eq i hi, sub_self]
    let mu : ℝ := deriv f L
    have hmu_pos : 0 < mu := deriv_pos_of_strictConcave_strictMono hconc hmono hdiff L
    by_cases hover : I.P t < ∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i)
    · have hsum_rStar : ∑ i ∈ I.activeEVs t, rStar i = I.P t := by
        rw [h2, min_eq_left hover.le]
      have hsum_rStep_active : ∑ i ∈ I.activeEVs t, rStep i = ∑ i : V, rStep i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [mem_activeEVs_iff] at hi
        exact hinact_zero i hi
      have hsum_diff_nonpos : ∑ i ∈ I.activeEVs t, (rStep i - rStar i) ≤ 0 := by
        rw [Finset.sum_sub_distrib, hsum_rStar, hsum_rStep_active]
        linarith
      have hderiv_mu_all : ∀ i ∈ I.activeEVs t,
          deriv f (I.nextLaxityOfStep remE t rStar i) * (rStep i - rStar i) ≤
            mu * (rStep i - rStar i) := by
        intro i hi
        rcases mem_activeEVs_iff.mp hi with ⟨hai, hdi⟩
        rcases hact_bds i hai hdi with ⟨hr0, hrrBar, hrrem⟩
        by_cases hpos : 0 < rStar i
        · by_cases hlt : rStar i < min (I.rBar i) (remE i)
          · have heqL : I.nextLaxityOfStep remE t rStar i = L :=
              le_antisymm (hlax_le_L_of_pos i hi hpos) (hL_le_lax_of_lt i hi hlt)
            rw [heqL]
          · have hle_cap : rStar i ≤ min (I.rBar i) (remE i) := by
              rw [← hcap_eq i hi]
              exact I.thresholdRate_le_stepCap remE t L i
            have heq_cap : rStar i = min (I.rBar i) (remE i) :=
              le_antisymm hle_cap (not_lt.mp hlt)
            have hr_le : rStep i - rStar i ≤ 0 := by
              rw [heq_cap]
              linarith [le_min hrrBar hrrem]
            have hdge : mu ≤ deriv f (I.nextLaxityOfStep remE t rStar i) :=
              hanti (hlax_le_L_of_pos i hi hpos)
            nlinarith
        · have hrStar0 : rStar i = 0 :=
            le_antisymm (not_lt.mp hpos) (I.thresholdRate_nonneg remE t L i)
          by_cases hcap0 : min (I.rBar i) (remE i) = 0
          · have hrStep0 : rStep i = 0 :=
              le_antisymm (by linarith [le_min hrrBar hrrem]) hr0
            rw [hrStar0, hrStep0, sub_self, mul_zero, mul_zero]
          · have hcap_pos : 0 < min (I.rBar i) (remE i) :=
              lt_of_le_of_ne (le_min (I.rBar_nonneg i) (hrem i hi)) (Ne.symm hcap0)
            have hlt : rStar i < min (I.rBar i) (remE i) := by linarith
            have hdle : deriv f (I.nextLaxityOfStep remE t rStar i) ≤ mu :=
              hanti (hL_le_lax_of_lt i hi hlt)
            exact mul_le_mul_of_nonneg_right hdle (by linarith)
      have hterm_le : ∀ i ∈ I.activeEVs t,
          I.rBar i * (f (I.nextLaxityOfStep remE t rStep i) -
            f (I.nextLaxityOfStep remE t rStar i)) ≤ mu * (rStep i - rStar i) := by
        intro i hi
        rcases mem_activeEVs_iff.mp hi with ⟨_, hdi⟩
        have hlax_diff : I.nextLaxityOfStep remE t rStep i -
            I.nextLaxityOfStep remE t rStar i = (rStep i - rStar i) / I.rBar i := by
          rw [I.nextLaxityOfStep_of_lt_d remE rStep hdi,
            I.nextLaxityOfStep_of_lt_d remE rStar hdi]
          ring
        have hconc_i := strictConcave_sub_le_deriv_mul hconc hdiff
          (I.nextLaxityOfStep remE t rStar i) (I.nextLaxityOfStep remE t rStep i)
        rw [hlax_diff] at hconc_i
        have hmul_i : I.rBar i * (f (I.nextLaxityOfStep remE t rStep i) -
            f (I.nextLaxityOfStep remE t rStar i)) ≤
              deriv f (I.nextLaxityOfStep remE t rStar i) * (rStep i - rStar i) := by
          have := mul_le_mul_of_nonneg_left hconc_i (I.rBar_nonneg i)
          have hcancel : I.rBar i * (deriv f (I.nextLaxityOfStep remE t rStar i) *
              ((rStep i - rStar i) / I.rBar i)) =
                deriv f (I.nextLaxityOfStep remE t rStar i) * (rStep i - rStar i) := by
            field_simp [I.rBar_ne_zero i]
          linarith
        exact le_trans hmul_i (hderiv_mu_all i hi)
      have hle_total : I.onlineLaxityObj remE t f rStep ≤ I.onlineLaxityObj remE t f rStar := by
        have hsum_le : ∑ i ∈ I.activeEVs t,
            I.rBar i * (f (I.nextLaxityOfStep remE t rStep i) -
              f (I.nextLaxityOfStep remE t rStar i)) ≤
                ∑ i ∈ I.activeEVs t, mu * (rStep i - rStar i) :=
          Finset.sum_le_sum hterm_le
        rw [← Finset.mul_sum] at hsum_le
        have hmu_sum : mu * ∑ i ∈ I.activeEVs t, (rStep i - rStar i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hmu_pos.le hsum_diff_nonpos
        linarith
      refine ⟨hle_total, ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ rfl⟩⟩
      ext i
      by_cases hi : i ∈ I.activeEVs t
      · by_contra hne
        rcases mem_activeEVs_iff.mp hi with ⟨_, hdi⟩
        have hlax_ne : I.nextLaxityOfStep remE t rStar i ≠ I.nextLaxityOfStep remE t rStep i := by
          intro hlax_eq
          rw [I.nextLaxityOfStep_of_lt_d remE rStar hdi,
            I.nextLaxityOfStep_of_lt_d remE rStep hdi] at hlax_eq
          have hdiv_eq : rStar i / I.rBar i = rStep i / I.rBar i := by linarith
          have := (div_left_inj₀ (I.rBar_ne_zero i)).mp hdiv_eq
          exact hne this.symm
        have hstrict_conc := strictConcave_sub_lt_deriv_mul hconc hdiff hlax_ne
        have hlax_diff : I.nextLaxityOfStep remE t rStep i -
            I.nextLaxityOfStep remE t rStar i = (rStep i - rStar i) / I.rBar i := by
          rw [I.nextLaxityOfStep_of_lt_d remE rStep hdi,
            I.nextLaxityOfStep_of_lt_d remE rStar hdi]
          ring
        rw [hlax_diff] at hstrict_conc
        have hmul_lt : I.rBar i * (f (I.nextLaxityOfStep remE t rStep i) -
            f (I.nextLaxityOfStep remE t rStar i)) <
              deriv f (I.nextLaxityOfStep remE t rStar i) * (rStep i - rStar i) := by
          have := mul_lt_mul_of_pos_left hstrict_conc (I.rBar_pos i)
          have hcancel : I.rBar i * (deriv f (I.nextLaxityOfStep remE t rStar i) *
              ((rStep i - rStar i) / I.rBar i)) =
                deriv f (I.nextLaxityOfStep remE t rStar i) * (rStep i - rStar i) := by
            field_simp [I.rBar_ne_zero i]
          linarith
        have hlt_sum : ∑ j ∈ I.activeEVs t,
            I.rBar j * (f (I.nextLaxityOfStep remE t rStep j) -
              f (I.nextLaxityOfStep remE t rStar j)) <
                ∑ j ∈ I.activeEVs t, mu * (rStep j - rStar j) :=
          Finset.sum_lt_sum hterm_le ⟨i, hi, lt_of_lt_of_le hmul_lt (hderiv_mu_all i hi)⟩
        rw [← Finset.mul_sum] at hlt_sum
        have hmu_sum : mu * ∑ j ∈ I.activeEVs t, (rStep j - rStar j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hmu_pos.le hsum_diff_nonpos
        linarith
      · rw [mem_activeEVs_iff] at hi
        rw [hinact_zero i hi, hrStar_inact i hi]
    · have hleP : ∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i) ≤ I.P t := not_lt.mp hover
      have hrStar_cap : ∀ i ∈ I.activeEVs t, rStar i = min (I.rBar i) (remE i) := by
        have hsum_eq : ∑ i ∈ I.activeEVs t, rStar i =
            ∑ i ∈ I.activeEVs t, min (I.rBar i) (remE i) := by
          rw [h2, min_eq_right hleP]
        have hpoint : ∀ j ∈ I.activeEVs t, rStar j ≤ min (I.rBar j) (remE j) := by
          intro j hj
          rw [← hcap_eq j hj]
          exact I.thresholdRate_le_stepCap remE t L j
        exact fun i hi ↦ (Finset.sum_eq_sum_iff_of_le hpoint).mp hsum_eq i hi
      have hterm_nonpos : ∀ i ∈ I.activeEVs t,
          I.rBar i * (f (I.nextLaxityOfStep remE t rStep i) -
            f (I.nextLaxityOfStep remE t rStar i)) ≤ 0 := by
        intro i hi
        rcases mem_activeEVs_iff.mp hi with ⟨hai, hdi⟩
        rcases hact_bds i hai hdi with ⟨_, hrrBar, hrrem⟩
        have hr_le : rStep i ≤ rStar i := by
          rw [hrStar_cap i hi]
          exact le_min hrrBar hrrem
        have hlax_le : I.nextLaxityOfStep remE t rStep i ≤
            I.nextLaxityOfStep remE t rStar i := by
          rw [I.nextLaxityOfStep_of_lt_d remE rStep hdi,
            I.nextLaxityOfStep_of_lt_d remE rStar hdi]
          have hdiv : rStep i / I.rBar i ≤ rStar i / I.rBar i :=
            div_le_div_of_nonneg_right hr_le (I.rBar_nonneg i)
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (I.rBar_nonneg i)
          (sub_nonpos.mpr (hmono.monotone hlax_le))
      have hle_total : I.onlineLaxityObj remE t f rStep ≤ I.onlineLaxityObj remE t f rStar := by
        have := Finset.sum_nonpos hterm_nonpos
        linarith
      refine ⟨hle_total, ⟨fun heq ↦ ?_, fun heq ↦ heq ▸ rfl⟩⟩
      ext i
      by_cases hi : i ∈ I.activeEVs t
      · rcases mem_activeEVs_iff.mp hi with ⟨hai, hdi⟩
        rcases hact_bds i hai hdi with ⟨_, hrrBar, hrrem⟩
        have hr_le : rStep i ≤ rStar i := by
          rw [hrStar_cap i hi]
          exact le_min hrrBar hrrem
        by_contra hne
        have hr_lt : rStep i < rStar i := lt_of_le_of_ne hr_le hne
        have hlax_lt : I.nextLaxityOfStep remE t rStep i <
            I.nextLaxityOfStep remE t rStar i := by
          rw [I.nextLaxityOfStep_of_lt_d remE rStep hdi,
            I.nextLaxityOfStep_of_lt_d remE rStar hdi]
          have hdiv : rStep i / I.rBar i < rStar i / I.rBar i :=
            div_lt_div_of_pos_right hr_lt (I.rBar_pos i)
          linarith
        have hterm_neg : I.rBar i * (f (I.nextLaxityOfStep remE t rStep i) -
            f (I.nextLaxityOfStep remE t rStar i)) < 0 :=
          mul_neg_of_pos_of_neg (I.rBar_pos i) (sub_neg.mpr (hmono hlax_lt))
        have hsum_neg : ∑ j ∈ I.activeEVs t,
            I.rBar j * (f (I.nextLaxityOfStep remE t rStep j) -
              f (I.nextLaxityOfStep remE t rStar j)) <
                ∑ j ∈ I.activeEVs t, (0 : ℝ) :=
          Finset.sum_lt_sum hterm_nonpos ⟨i, hi, hterm_neg⟩
        simp only [Finset.sum_const_zero] at hsum_neg
        linarith
      · rw [mem_activeEVs_iff] at hi
        rw [hinact_zero i hi, hrStar_inact i hi]
  exact ⟨h1, h2, h3, h4, h5⟩

end OnlineOptimization

end Instance

end Papers.arxiv_2102_08610
