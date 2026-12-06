module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wangjin Yao, Liping Dong, and Jing Zeng,
   "Variational approach to the existence of solutions for non-instantaneous impulsive
   differential equations with perturbation", arXiv:2103.16114 (v1),
   https://arxiv.org/abs/2103.16114. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor

/-!
# Impulsive Partition Geometry, Carathéodory Calculus, and Ambrosetti–Rabinowitz Growth Bounds

Formalization of the impulsive time-partition geometry, standing Carathéodory-$C^1$ regularity,
growth assumptions `(H1)` and `(H2)`, Nemytskii $C^1$ interval-integral calculus on
`C(Set.Icc a b, ℝ)`, and the Ambrosetti–Rabinowitz sub- and super-quadratic growth bounds
for `main.tex` (`arXiv:2103.16114v1`), proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2103_16114.IsImpulsivePartition`, `isImpulsivePartition_def`,
  `isImpulsivePartition_iff`, `IsImpulsivePartition.horizon_pos`, `s_nonneg`, `t_succ_pos`,
  `t_succ_le_horizon`, `s_lt_horizon`, `s_mem_Icc`, `t_succ_mem_Icc`, `Ioo_subset`,
  `Ioc_subset_Icc`, `disjoint_Ioc`, `Papers.arxiv_2103_16114.sum_range_impulse_eq_Icc`:
  non-instantaneous impulsive partition geometry and impulse-jump index reindexing.
* `Papers.arxiv_2103_16114.unitSphereMax`, `unitSphereMin`, `unitSphereMax_eq_max`,
  `unitSphereMin_eq_min`, `unitSphereMin_le_unitSphereMax`: unit-sphere extrema
  $M_i(\tau) = \sup_{|x|=1} F_i(\tau, x)$ and $m_i(\tau) = \inf_{|x|=1} F_i(\tau, x)$.
* `Papers.arxiv_2103_16114.IsCaratheodoryC1`, `AssumptionH1`, `AssumptionH2With`,
  `AssumptionH2`: standing Carathéodory-$C^1$ hypothesis and growth hypotheses `(H1)` and `(H2)`.
* `Papers.arxiv_2103_16114.aestronglyMeasurable_deriv_caratheodory`,
  `integrableOn_caratheodory_comp`, `integrableOn_deriv_caratheodory_comp`,
  `tendsto_integral_abs_deriv_sub_zero`, `hasFDerivAt_integral_caratheodory`,
  `fderiv_integral_caratheodory`, `contDiff_integral_caratheodory`: Carathéodory Nemytskii
  measurability, $L^1$ composition, dominated $L^1$ derivative continuity, and $C^1$ Fréchet
  differentiability of $\Phi(y) = \int_{a}^{b} g(\tau, y(\tau))\,d\tau$ on `C(Set.Icc a b, ℝ)`.
* `Papers.arxiv_2103_16114.ambrosetti_rabinowitz_pointwise_bounds`,
  `lemma_2_3_growth_bounds`, `erratum_le2_not_integrableOn_without_assumptionH1`:
  pointwise and $L^1$ Ambrosetti–Rabinowitz bounds for Lemma 2.3 together with the
  hypothesis-sharpness counterexample when `(H1)` is omitted.

## Source correspondence

* Section 1 (`main.tex`, lines 145–230): impulsive partition
  `IsImpulsivePartition`, standing Carathéodory-$C^1$ condition `IsCaratheodoryC1`, unit-sphere
  extrema `unitSphereMax` / `unitSphereMin`, and assumptions `(H1)` (`AssumptionH1`) and `(H2)`
  (`AssumptionH2With`, `AssumptionH2`).
* Section 2 (`main.tex`, lines 319–365, 423–428): $C^1$ calculus of
  the Carathéodory integral functional (`hasFDerivAt_integral_caratheodory`,
  `fderiv_integral_caratheodory`, `contDiff_integral_caratheodory`,
  `tendsto_integral_abs_deriv_sub_zero`) and Lemma 2.3
  (`ambrosetti_rabinowitz_pointwise_bounds`, `lemma_2_3_growth_bounds`).

## Formalization Notes

* Statement note on Lemma 2.3 (`main.tex`, lines 358–365 of `arXiv:2103.16114v1`): the lemma
  states that $M_i, m_i, b_i \in L^1(s_i, t_{i+1})$ under assumption `(H2)` alone. While all
  pointwise positivity and sub- and super-quadratic inequalities hold almost everywhere under the
  standing Carathéodory-$C^1$ hypothesis and `(H2)` alone
  (`ambrosetti_rabinowitz_pointwise_bounds`), Lebesgue integrability of $M_i$ and $m_i$ on
  $(s_i, t_{i+1}]$ additionally uses the $L^1$ domination in `(H1)` (`lemma_2_3_growth_bounds`),
  which is in force in Lemma 2.5 and Theorem 1.2. Without `(H1)`,
  $F_i(\tau, x) = (\tau - s_i)^{-1} x^4$ on $(s_i, t_{i+1}]$ satisfies all standing hypotheses
  and `(H2)` with $\mu_i = 3$, whereas $m_0(\tau) = M_0(\tau) = \tau^{-1} \notin L^1(0, t_1]$
  (`erratum_le2_not_integrableOn_without_assumptionH1`).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_16114

/-! ### 1. Non-instantaneous impulsive partition geometry -/

/-- Non-instantaneous impulsive partition
$0 = s_0 < t_1 < s_1 < t_2 < \dots < t_N < s_N < t_{N+1} = T$ of $[0, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsImpulsivePartition (N : ℕ) (T : ℝ) (s t : ℕ → ℝ) : Prop :=
  s 0 = 0 ∧ t (N + 1) = T ∧
    (∀ i ≤ N, s i < t (i + 1)) ∧ (∀ i ∈ Finset.Icc 1 N, t i < s i)

/-- Definitional unfolding of `IsImpulsivePartition`. -/
theorem isImpulsivePartition_def (N : ℕ) (T : ℝ) (s t : ℕ → ℝ) :
    IsImpulsivePartition N T s t =
      (s 0 = 0 ∧ t (N + 1) = T ∧
        (∀ i ≤ N, s i < t (i + 1)) ∧ (∀ i ∈ Finset.Icc 1 N, t i < s i)) := rfl

@[simp, grind =]
theorem isImpulsivePartition_iff (N : ℕ) (T : ℝ) (s t : ℕ → ℝ) :
    IsImpulsivePartition N T s t ↔
      s 0 = 0 ∧ t (N + 1) = T ∧
        (∀ i ≤ N, s i < t (i + 1)) ∧ (∀ i ∈ Finset.Icc 1 N, t i < s i) := Iff.rfl

section PartitionGeometry

variable {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}

/-- Initial node identity $s_0 = 0$ of an impulsive partition. -/
theorem IsImpulsivePartition.s_zero (h : IsImpulsivePartition N T s t) : s 0 = 0 := h.1

/-- Terminal node identity $t_{N+1} = T$ of an impulsive partition. -/
theorem IsImpulsivePartition.t_succ_eq_horizon (h : IsImpulsivePartition N T s t) :
    t (N + 1) = T := h.2.1

/-- Active-interval strict ordering $s_i < t_{i+1}$ for $i \le N$. -/
theorem IsImpulsivePartition.s_lt_t_succ (h : IsImpulsivePartition N T s t) {i : ℕ} (hi : i ≤ N) :
    s i < t (i + 1) := h.2.2.1 i hi

/-- Impulse-interval strict ordering $t_i < s_i$ for $1 \le i \le N$. -/
theorem IsImpulsivePartition.t_lt_s (h : IsImpulsivePartition N T s t) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 N) : t i < s i := h.2.2.2 i hi

private lemma IsImpulsivePartition.s_le_s (h : IsImpulsivePartition N T s t) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N) : s i ≤ s j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hij with hik | rfl
    · have hkN : k ≤ N := Nat.le_of_succ_le hj
      have hmem : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, hj⟩
      exact (ih hik hkN).trans ((h.s_lt_t_succ hkN).trans (h.t_lt_s hmem)).le
    · exact le_rfl

private lemma IsImpulsivePartition.t_succ_le_t_succ (h : IsImpulsivePartition N T s t) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N) : t (i + 1) ≤ t (j + 1) := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hi1 : i + 1 ≤ j := hlt
    have hmem : i + 1 ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i, hi1.trans hj⟩
    exact (((h.t_lt_s hmem).trans_le (h.s_le_s hi1 hj)).trans (h.s_lt_t_succ hj)).le

private lemma IsImpulsivePartition.t_succ_lt_s (h : IsImpulsivePartition N T s t) {i j : ℕ}
    (hij : i < j) (hj : j ≤ N) : t (i + 1) < s j := by
  have hmem : i + 1 ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i, hij.trans_le hj⟩
  exact (h.t_lt_s hmem).trans_le (h.s_le_s hij hj)

/-- Every partition point $s_i$ ($i \le N$) is nonnegative. -/
theorem IsImpulsivePartition.s_nonneg (h : IsImpulsivePartition N T s t) {i : ℕ} (hi : i ≤ N) :
    0 ≤ s i :=
  h.s_zero ▸ h.s_le_s (Nat.zero_le i) hi

/-- Every active right endpoint $t_{i+1}$ ($i \le N$) is strictly positive. -/
theorem IsImpulsivePartition.t_succ_pos (h : IsImpulsivePartition N T s t) {i : ℕ} (hi : i ≤ N) :
    0 < t (i + 1) :=
  (h.s_nonneg hi).trans_lt (h.s_lt_t_succ hi)

/-- Every active right endpoint $t_{i+1}$ ($i \le N$) lies at or below the horizon $T$. -/
theorem IsImpulsivePartition.t_succ_le_horizon (h : IsImpulsivePartition N T s t) {i : ℕ}
    (hi : i ≤ N) : t (i + 1) ≤ T :=
  h.t_succ_eq_horizon ▸ h.t_succ_le_t_succ hi le_rfl

/-- The terminal horizon $T$ of an impulsive partition is strictly positive. -/
theorem IsImpulsivePartition.horizon_pos (h : IsImpulsivePartition N T s t) : 0 < T :=
  (h.t_succ_pos (Nat.zero_le N)).trans_le (h.t_succ_le_horizon (Nat.zero_le N))

/-- Every partition point $s_i$ ($i \le N$) is strictly less than the horizon $T$. -/
theorem IsImpulsivePartition.s_lt_horizon (h : IsImpulsivePartition N T s t) {i : ℕ} (hi : i ≤ N) :
    s i < T :=
  (h.s_lt_t_succ hi).trans_le (h.t_succ_le_horizon hi)

/-- Membership $s_i \in [0, T]$ for every $i \le N$. -/
theorem IsImpulsivePartition.s_mem_Icc (h : IsImpulsivePartition N T s t) {i : ℕ} (hi : i ≤ N) :
    s i ∈ Icc 0 T := ⟨h.s_nonneg hi, (h.s_lt_horizon hi).le⟩

/-- Membership $t_{i+1} \in [0, T]$ for every $i \le N$. -/
theorem IsImpulsivePartition.t_succ_mem_Icc (h : IsImpulsivePartition N T s t) {i : ℕ}
    (hi : i ≤ N) : t (i + 1) ∈ Icc 0 T := ⟨(h.t_succ_pos hi).le, h.t_succ_le_horizon hi⟩

/-- Inclusion $(s_i, t_{i+1}) \subseteq (0, T)$ for every $i \le N$. -/
theorem IsImpulsivePartition.Ioo_subset (h : IsImpulsivePartition N T s t) {i : ℕ} (hi : i ≤ N) :
    Ioo (s i) (t (i + 1)) ⊆ Ioo 0 T :=
  fun _ hτ ↦ ⟨(h.s_nonneg hi).trans_lt hτ.1, hτ.2.trans_le (h.t_succ_le_horizon hi)⟩

/-- Inclusion $(s_i, t_{i+1}] \subseteq [0, T]$ for every $i \le N$. -/
theorem IsImpulsivePartition.Ioc_subset_Icc (h : IsImpulsivePartition N T s t) {i : ℕ}
    (hi : i ≤ N) : Ioc (s i) (t (i + 1)) ⊆ Icc 0 T :=
  fun _ hτ ↦ ⟨(h.s_nonneg hi).trans hτ.1.le, hτ.2.trans (h.t_succ_le_horizon hi)⟩

/-- Distinct active intervals $(s_i, t_{i+1}]$ and $(s_j, t_{j+1}]$ ($i \ne j$) are disjoint. -/
theorem IsImpulsivePartition.disjoint_Ioc (h : IsImpulsivePartition N T s t) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) (hij : i ≠ j) :
    Disjoint (Ioc (s i) (t (i + 1))) (Ioc (s j) (t (j + 1))) := by
  rw [Set.disjoint_left]
  intro τ hτi hτj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hτi.2, hτj.1, h.t_succ_lt_s hlt hj]
  · linarith [hτj.2, hτi.1, h.t_succ_lt_s hgt hi]

end PartitionGeometry

/-- Reindexing of impulse-jump sums from `Finset.range N` (zero-based, subtraction-free) to
`Finset.Icc 1 N` (one-based). -/
theorem sum_range_impulse_eq_Icc (N : ℕ) (f α_imp : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, (α_imp j - α_imp (j + 1)) * f (j + 1)) =
      ∑ i ∈ Finset.Icc 1 N, (α_imp (i - 1) - α_imp i) * f i := by
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j, Finset.mem_range.mp hj⟩
  · exact fun _ _ _ _ h ↦ Nat.succ.inj h
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [Nat.add_sub_cancel]

/-! ### 2. Unit-sphere extrema $M_i(\tau)$ and $m_i(\tau)$ -/

/-- Pointwise maximum of $x \mapsto g(\tau, x)$ over the one-dimensional unit sphere
$\{x \in \mathbb{R} : |x| = 1\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitSphereMax (g : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  sSup (g τ '' {x : ℝ | |x| = 1})

/-- Definitional unfolding of `unitSphereMax`. -/
theorem unitSphereMax_def (g : ℝ → ℝ → ℝ) (τ : ℝ) :
    unitSphereMax g τ = sSup (g τ '' {x : ℝ | |x| = 1}) := rfl

/-- Pointwise minimum of $x \mapsto g(\tau, x)$ over the one-dimensional unit sphere
$\{x \in \mathbb{R} : |x| = 1\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitSphereMin (g : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  sInf (g τ '' {x : ℝ | |x| = 1})

/-- Definitional unfolding of `unitSphereMin`. -/
theorem unitSphereMin_def (g : ℝ → ℝ → ℝ) (τ : ℝ) :
    unitSphereMin g τ = sInf (g τ '' {x : ℝ | |x| = 1}) := rfl

private lemma unitSphere_eq_pair : ({x : ℝ | |x| = 1} : Set ℝ) = {-1, 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, abs_eq (zero_le_one' ℝ)]
  tauto

@[simp, grind =]
theorem unitSphereMax_eq_max (g : ℝ → ℝ → ℝ) (τ : ℝ) :
    unitSphereMax g τ = max (g τ (-1)) (g τ 1) := by
  rw [unitSphereMax_def, unitSphere_eq_pair, image_pair]
  exact @csSup_pair ℝ _ (g τ (-1)) (g τ 1)

@[simp, grind =]
theorem unitSphereMin_eq_min (g : ℝ → ℝ → ℝ) (τ : ℝ) :
    unitSphereMin g τ = min (g τ (-1)) (g τ 1) := by
  rw [unitSphereMin_def, unitSphere_eq_pair, image_pair]
  exact @csInf_pair ℝ _ (g τ (-1)) (g τ 1)

/-- The unit-sphere minimum never exceeds the unit-sphere maximum. -/
theorem unitSphereMin_le_unitSphereMax (g : ℝ → ℝ → ℝ) (τ : ℝ) :
    unitSphereMin g τ ≤ unitSphereMax g τ := by
  rw [unitSphereMin_eq_min, unitSphereMax_eq_max]
  exact (min_le_left _ _).trans (le_max_left _ _)

/-! ### 3. Standing Carathéodory-$C^1$ regularity and growth assumptions `(H1)`, `(H2)` -/

/-- Standing Carathéodory-$C^1$ regularity on the active ODE intervals $(s_i, t_{i+1}]$:
for each $i \le N$, $\tau \mapsto F_i(\tau, x)$ is strongly measurable on $(s_i, t_{i+1}]$ for
every $x \in \mathbb{R}$, and $x \mapsto F_i(\tau, x)$ belongs to $C^1(\mathbb{R})$ for almost
every $\tau \in (s_i, t_{i+1}]$. -/
@[expose, nolint defsWithUnderscore]
def IsCaratheodoryC1 (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ i ≤ N,
    (∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ F i τ x)
      (volume.restrict (Ioc (s i) (t (i + 1))))) ∧
    ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))), ContDiff ℝ 1 (F i τ)

/-- Definitional unfolding of `IsCaratheodoryC1`. -/
theorem isCaratheodoryC1_def (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) :
    IsCaratheodoryC1 N s t F =
      (∀ i ≤ N,
        (∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ F i τ x)
          (volume.restrict (Ioc (s i) (t (i + 1))))) ∧
        ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))), ContDiff ℝ 1 (F i τ)) := rfl

@[simp, grind =]
theorem isCaratheodoryC1_iff (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) :
    IsCaratheodoryC1 N s t F ↔
      ∀ i ≤ N,
        (∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ F i τ x)
          (volume.restrict (Ioc (s i) (t (i + 1))))) ∧
        ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))), ContDiff ℝ 1 (F i τ) := Iff.rfl

/-- Growth assumption `(H1)`: there exist a continuous nonnegative function
$\alpha : [0, \infty) \to [0, \infty)$ and a function $b : \mathbb{R} \to \mathbb{R}$ integrable
and almost everywhere nonnegative on each $(s_i, t_{i+1}]$ such that $F_i(\tau, 0) = 0$,
$|F_i(\tau, x)| \le \alpha(|x|) b(\tau)$, and $|D_x F_i(\tau, x)| \le \alpha(|x|) b(\tau)$ for
almost every $\tau \in (s_i, t_{i+1}]$ and all $x \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def AssumptionH1 (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (α : ℝ → ℝ) (b : ℝ → ℝ),
    ContinuousOn α (Ici 0) ∧
    (∀ r ≥ 0, 0 ≤ α r) ∧
    ∀ i ≤ N,
      IntegrableOn b (Ioc (s i) (t (i + 1))) volume ∧
      ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
        0 ≤ b τ ∧ F i τ 0 = 0 ∧
        ∀ x : ℝ, |F i τ x| ≤ α |x| * b τ ∧ |deriv (F i τ) x| ≤ α |x| * b τ

/-- Definitional unfolding of `AssumptionH1`. -/
theorem assumptionH1_def (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) :
    AssumptionH1 N s t F =
      (∃ (α : ℝ → ℝ) (b : ℝ → ℝ),
        ContinuousOn α (Ici 0) ∧
        (∀ r ≥ 0, 0 ≤ α r) ∧
        ∀ i ≤ N,
          IntegrableOn b (Ioc (s i) (t (i + 1))) volume ∧
          ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
            0 ≤ b τ ∧ F i τ 0 = 0 ∧
            ∀ x : ℝ, |F i τ x| ≤ α |x| * b τ ∧ |deriv (F i τ) x| ≤ α |x| * b τ) := rfl

@[simp, grind =]
theorem assumptionH1_iff (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) :
    AssumptionH1 N s t F ↔
      ∃ (α : ℝ → ℝ) (b : ℝ → ℝ),
        ContinuousOn α (Ici 0) ∧
        (∀ r ≥ 0, 0 ≤ α r) ∧
        ∀ i ≤ N,
          IntegrableOn b (Ioc (s i) (t (i + 1))) volume ∧
          ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
            0 ≤ b τ ∧ F i τ 0 = 0 ∧
            ∀ x : ℝ, |F i τ x| ≤ α |x| * b τ ∧ |deriv (F i τ) x| ≤ α |x| * b τ := Iff.rfl

/-- Ambrosetti–Rabinowitz condition `(H2)` with explicit exponents $\mu_i > 2$: for each
$i \le N$ and almost every $\tau \in (s_i, t_{i+1}]$,
$0 < \mu_i F_i(\tau, x) \le x D_x F_i(\tau, x)$ for all $x \in \mathbb{R} \setminus \{0\}$. -/
@[expose, nolint defsWithUnderscore]
def AssumptionH2With (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) (μ : ℕ → ℝ) : Prop :=
  ∀ i ≤ N,
    2 < μ i ∧
    ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
      ∀ x : ℝ, x ≠ 0 → 0 < μ i * F i τ x ∧ μ i * F i τ x ≤ x * deriv (F i τ) x

/-- Definitional unfolding of `AssumptionH2With`. -/
theorem assumptionH2With_def (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) (μ : ℕ → ℝ) :
    AssumptionH2With N s t F μ =
      (∀ i ≤ N,
        2 < μ i ∧
        ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
          ∀ x : ℝ, x ≠ 0 → 0 < μ i * F i τ x ∧ μ i * F i τ x ≤ x * deriv (F i τ) x) := rfl

@[simp, grind =]
theorem assumptionH2With_iff (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) (μ : ℕ → ℝ) :
    AssumptionH2With N s t F μ ↔
      ∀ i ≤ N,
        2 < μ i ∧
        ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
          ∀ x : ℝ, x ≠ 0 → 0 < μ i * F i τ x ∧ μ i * F i τ x ≤ x * deriv (F i τ) x := Iff.rfl

/-- Existential form of the Ambrosetti–Rabinowitz condition `(H2)`. -/
@[expose, nolint defsWithUnderscore]
def AssumptionH2 (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ μ : ℕ → ℝ, AssumptionH2With N s t F μ

/-- Definitional unfolding of `AssumptionH2`. -/
theorem assumptionH2_def (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) :
    AssumptionH2 N s t F = (∃ μ : ℕ → ℝ, AssumptionH2With N s t F μ) := rfl

@[simp, grind =]
theorem assumptionH2_iff (N : ℕ) (s t : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) :
    AssumptionH2 N s t F ↔ ∃ μ : ℕ → ℝ, AssumptionH2With N s t F μ := Iff.rfl

/-! ### 4. Carathéodory Nemytskii composition and $C^1$ interval functional on `C(Icc a b, ℝ)` -/

section CaratheodoryCalculus

variable {a b : ℝ} {g : ℝ → ℝ → ℝ} {α w : ℝ → ℝ}

private lemma exists_nonneg_bound_on_Icc (hα_cont : ContinuousOn α (Ici 0)) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |x| ≤ R → |α (|x|)| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hα_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) R ⊆ Ici 0))
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun x hx ↦ ?_⟩
  exact (Real.norm_eq_abs _ ▸ hM₀ (|x|) ⟨abs_nonneg x, hx⟩).trans (le_max_left M₀ 0)

private lemma exists_seq_norm_bound {E : Type*} [NormedAddCommGroup E] {z_k : ℕ → E} {y : E}
    (hz : Tendsto z_k atTop (𝓝 y)) :
    ∃ R : ℝ, 0 ≤ R ∧ ‖y‖ ≤ R ∧ ∀ k : ℕ, ‖z_k k‖ ≤ R := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (Metric.isBounded_range_of_tendsto z_k hz)
  refine ⟨max (C + ‖z_k 0‖) ‖y‖, (norm_nonneg y).trans (le_max_right _ _), le_max_right _ _,
    fun k ↦ ?_⟩
  have hdist : dist (z_k k) (z_k 0) ≤ C := hC k 0
  have htri := norm_le_norm_add_norm_sub' (z_k k) (z_k 0)
  rw [← dist_eq_norm] at htri
  exact (by linarith : ‖z_k k‖ ≤ C + ‖z_k 0‖).trans (le_max_left _ _)

private lemma abs_le_bound_mul_abs {v αx wτ M : ℝ} (hv : |v| ≤ αx * wτ) (hα : |αx| ≤ M) :
    |v| ≤ M * |wτ| :=
  calc |v| ≤ αx * wτ := hv
    _ ≤ |αx * wτ| := le_abs_self _
    _ = |αx| * |wτ| := abs_mul _ _
    _ ≤ M * |wτ| := mul_le_mul_of_nonneg_right hα (abs_nonneg _)

/-- If $\tau \mapsto g(\tau, x)$ is strongly measurable on $(a, b]$ for every $x \in \mathbb{R}$
and $g(\tau, \cdot) \in C^1(\mathbb{R})$ almost everywhere on $(a, b]$, then
$\tau \mapsto D_x g(\tau, x)$ is strongly measurable on $(a, b]$ for every $x \in \mathbb{R}$. -/
theorem aestronglyMeasurable_deriv_caratheodory
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ)) (x : ℝ) :
    AEStronglyMeasurable (fun τ ↦ deriv (g τ) x) (volume.restrict (Ioc a b)) := by
  let dq : ℕ → ℝ → ℝ :=
    fun n τ ↦ ((n : ℝ) + 1) * (g τ (x + 1 / ((n : ℝ) + 1)) - g τ x)
  have hmeas_dq (n : ℕ) : AEStronglyMeasurable (dq n) (volume.restrict (Ioc a b)) :=
    ((hg_meas (x + 1 / ((n : ℝ) + 1))).sub (hg_meas x)).const_mul ((n : ℝ) + 1)
  have hinv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun _ ↦ one_div_ne_zero (by positivity))
  have htend_ae : ∀ᵐ τ ∂volume.restrict (Ioc a b),
      Tendsto (fun n ↦ dq n τ) atTop (𝓝 (deriv (g τ) x)) := by
    filter_upwards [hg_c1] with τ hτ
    have hd := (hτ.differentiable one_ne_zero).differentiableAt.hasDerivAt (x := x)
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hinv_tend).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, dq, smul_eq_mul]
    rw [one_div, inv_inv]
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_dq htend_ae

private lemma integrableOn_comp_of_ae_continuous (hab : a < b) {h : ℝ → ℝ → ℝ}
    (hh_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ h τ x) (volume.restrict (Ioc a b)))
    (hh_cont : ∀ᵐ τ ∂volume.restrict (Ioc a b), Continuous (h τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hh_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |h τ x| ≤ α |x| * w τ)
    (y : C(Icc a b, ℝ)) :
    IntegrableOn (fun τ ↦ h τ (y (projIcc a b hab.le τ))) (Ioc a b) volume := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let grid (n i : ℕ) : ℝ := a + (i : ℝ) / ((n : ℝ) + 1) * (b - a)
  let idx (n : ℕ) (τ : ℝ) : ℕ := min n ⌊((n : ℝ) + 1) * (τ - a) / (b - a)⌋₊
  let p (n : ℕ) (τ : ℝ) : ℝ := grid n (idx n τ)
  have hp_dist (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc a b) : |p n τ - τ| ≤ (b - a) / ((n : ℝ) + 1) := by
    set u : ℝ := ((n : ℝ) + 1) * (τ - a) / (b - a)
    have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hτ.1)) hba.le
    have hbnd : (idx n τ : ℝ) ≤ u ∧ u - (idx n τ : ℝ) ≤ 1 := by
      by_cases hfl : ⌊u⌋₊ ≤ n
      · rw [show idx n τ = ⌊u⌋₊ from min_eq_right hfl]
        exact ⟨Nat.floor_le hu0, by linarith [Nat.lt_floor_add_one u]⟩
      · have hfl' : n + 1 ≤ ⌊u⌋₊ := Nat.succ_le_of_lt (not_le.mp hfl)
        rw [show idx n τ = n from min_eq_left (Nat.le_of_succ_le hfl')]
        have h1 : (n : ℝ) + 1 ≤ u := by
          have hcast : ((n + 1 : ℕ) : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hfl'
          push_cast at hcast
          exact hcast.trans (Nat.floor_le hu0)
        have hu1 : u ≤ (n : ℝ) + 1 := (div_le_iff₀ hba).mpr (by nlinarith [hτ.2])
        exact ⟨by linarith, by linarith⟩
    have hdiff : τ - p n τ = (u - (idx n τ : ℝ)) * ((b - a) / ((n : ℝ) + 1)) := by
      have hpos1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      dsimp only [p, grid, u]; field_simp [hba.ne', hpos1]; ring
    rw [abs_sub_comm, abs_of_nonneg (hdiff ▸ mul_nonneg (sub_nonneg.mpr hbnd.1) (by positivity)),
      hdiff]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbnd.2 (by positivity)
  have hmeas_step (n : ℕ) :
      AEStronglyMeasurable (fun τ ↦ h τ (y (projIcc a b hab.le (p n τ))))
        (volume.restrict (Ioc a b)) := by
    have hidx_m : Measurable (idx n) := measurable_const.min (Nat.measurable_floor.comp
      (((measurable_id.sub measurable_const).const_mul ((n : ℝ) + 1)).div_const (b - a)))
    have hsum : (fun τ ↦ h τ (y (projIcc a b hab.le (p n τ)))) = fun τ ↦
        ∑ i ∈ Finset.range (n + 1),
          {s | idx n s = i}.indicator (fun s ↦ h s (y (projIcc a b hab.le (grid n i)))) τ := by
      ext τ
      refine Eq.symm ((Finset.sum_eq_single (idx n τ)
        (fun i _ hi ↦ by simp [Set.indicator_of_notMem, Ne.symm hi])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))
          hnot)).trans (by simp [p]))
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hh_meas (y (projIcc a b hab.le (grid n i)))).indicator (hidx_m (measurableSet_singleton i))
  have htend_ae : ∀ᵐ τ ∂volume.restrict (Ioc a b),
      Tendsto (fun n ↦ h τ (y (projIcc a b hab.le (p n τ)))) atTop
        (𝓝 (h τ (y (projIcc a b hab.le τ)))) := by
    filter_upwards [hh_cont, ae_restrict_mem measurableSet_Ioc] with τ hcont hτ
    have hp_tend : Tendsto (fun n ↦ p n τ) atTop (𝓝 τ) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hp_dist n (Ioc_subset_Icc_self hτ))
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    exact (hcont.tendsto _).comp
      ((y.continuous.tendsto _).comp ((continuous_projIcc.tendsto τ).comp hp_tend))
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_Icc hα_cont ‖y‖
  refine (hw_int.norm.const_mul M).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas_step htend_ae) ?_
  filter_upwards [hh_bound] with τ hτ
  have hy_le : |y (projIcc a b hab.le τ)| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm y (projIcc a b hab.le τ)
  simpa only [Real.norm_eq_abs] using abs_le_bound_mul_abs (hτ _) (hM _ hy_le)

/-- Nemytskii $L^1$ integrability of $\tau \mapsto g(\tau, y(\tau))$ on $(a, b]$ for any
$y \in C([a, b], \mathbb{R})$ under $L^1$-dominated Carathéodory-$C^1$ growth. -/
theorem integrableOn_caratheodory_comp (hab : a < b)
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hg_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |g τ x| ≤ α |x| * w τ)
    (y : C(Icc a b, ℝ)) :
    IntegrableOn (fun τ ↦ g τ (y (projIcc a b hab.le τ))) (Ioc a b) volume :=
  integrableOn_comp_of_ae_continuous hab hg_meas (hg_c1.mono fun _ hτ ↦ hτ.continuous)
    hα_cont hw_int hg_bound y

/-- Nemytskii $L^1$ integrability of $\tau \mapsto D_x g(\tau, y(\tau))$ on $(a, b]$ for any
$y \in C([a, b], \mathbb{R})$ under $L^1$-dominated Carathéodory-$C^1$ derivative growth. -/
theorem integrableOn_deriv_caratheodory_comp (hab : a < b)
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hderiv_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |deriv (g τ) x| ≤ α |x| * w τ)
    (y : C(Icc a b, ℝ)) :
    IntegrableOn (fun τ ↦ deriv (g τ) (y (projIcc a b hab.le τ))) (Ioc a b) volume :=
  integrableOn_comp_of_ae_continuous hab
    (aestronglyMeasurable_deriv_caratheodory hg_meas hg_c1)
    (hg_c1.mono fun _ hτ ↦ hτ.continuous_deriv le_rfl)
    hα_cont hw_int hderiv_bound y

/-- Dominated $L^1$ convergence of the Nemytskii derivative operator: if $y_k \to y$ uniformly in
`C(Set.Icc a b, ℝ)`, then
$\int_a^b |D_x g(\tau, y_k(\tau)) - D_x g(\tau, y(\tau))|\,d\tau \to 0$. -/
theorem tendsto_integral_abs_deriv_sub_zero (hab : a < b)
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hderiv_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |deriv (g τ) x| ≤ α |x| * w τ)
    {y_k : ℕ → C(Icc a b, ℝ)} {y : C(Icc a b, ℝ)} (hy : Tendsto y_k atTop (𝓝 y)) :
    Tendsto
      (fun k ↦ ∫ τ in Ioc a b,
        |deriv (g τ) (y_k k (projIcc a b hab.le τ)) -
          deriv (g τ) (y (projIcc a b hab.le τ))|)
      atTop (𝓝 0) := by
  obtain ⟨R, _, hy_R, hyk_R⟩ := exists_seq_norm_bound hy
  obtain ⟨M, _, hM⟩ := exists_nonneg_bound_on_Icc hα_cont R
  rw [show (0 : ℝ) = ∫ _ in Ioc a b, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun τ ↦ 2 * M * |w τ|) ?_ ?_ ?_ ?_
  · intro k
    have hk := integrableOn_deriv_caratheodory_comp hab hg_meas hg_c1 hα_cont hw_int hderiv_bound
      (y_k k)
    have hy0 := integrableOn_deriv_caratheodory_comp hab hg_meas hg_c1 hα_cont hw_int hderiv_bound y
    exact (hk.aestronglyMeasurable.sub hy0.aestronglyMeasurable).norm
  · exact hw_int.norm.const_mul (2 * M)
  · intro k
    filter_upwards [hderiv_bound] with τ hτ
    have hpt {z : C(Icc a b, ℝ)} (hz : ‖z‖ ≤ R) :
        |deriv (g τ) (z (projIcc a b hab.le τ))| ≤ M * |w τ| := by
      have hz_abs : |z (projIcc a b hab.le τ)| ≤ R :=
        (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm z (projIcc a b hab.le τ)).trans hz
      exact abs_le_bound_mul_abs (hτ _) (hM _ hz_abs)
    rw [Real.norm_eq_abs, abs_abs]
    linarith [abs_sub (deriv (g τ) (y_k k (projIcc a b hab.le τ)))
      (deriv (g τ) (y (projIcc a b hab.le τ))), hpt (hyk_R k), hpt hy_R]
  · filter_upwards [hg_c1] with τ hτ
    have heval : Tendsto (fun k ↦ y_k k (projIcc a b hab.le τ)) atTop
        (𝓝 (y (projIcc a b hab.le τ))) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ContinuousMap.norm_coe_le_norm (y_k k - y) (projIcc a b hab.le τ))
        (tendsto_iff_norm_sub_tendsto_zero.mp hy))
    have hd_tend : Tendsto (fun k ↦ deriv (g τ) (y_k k (projIcc a b hab.le τ))) atTop
        (𝓝 (deriv (g τ) (y (projIcc a b hab.le τ)))) :=
      ((hτ.continuous_deriv le_rfl).tendsto (y (projIcc a b hab.le τ))).comp heval
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hd_tend

private lemma integrableOn_deriv_mul_continuousMap (hab : a < b)
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hderiv_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |deriv (g τ) x| ≤ α |x| * w τ)
    (y v : C(Icc a b, ℝ)) :
    IntegrableOn
      (fun τ ↦ deriv (g τ) (y (projIcc a b hab.le τ)) * v (projIcc a b hab.le τ))
      (Ioc a b) volume := by
  have hd := integrableOn_deriv_caratheodory_comp hab hg_meas hg_c1 hα_cont hw_int hderiv_bound y
  have hv_meas : AEStronglyMeasurable (fun τ ↦ v (projIcc a b hab.le τ))
      (volume.restrict (Ioc a b)) :=
    (v.continuous.comp continuous_projIcc).aestronglyMeasurable
  refine (hd.norm.mul_const ‖v‖).mono' (hd.aestronglyMeasurable.mul hv_meas) ?_
  refine Eventually.of_forall fun τ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm v (projIcc a b hab.le τ)) (abs_nonneg _)

private lemma norm_integral_mul_continuousMap_le (hab : a < b) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioc a b) volume) (v : C(Icc a b, ℝ)) :
    ‖∫ τ in Ioc a b, φ τ * v (projIcc a b hab.le τ)‖ ≤ (∫ τ in Ioc a b, |φ τ|) * ‖v‖ := by
  calc ‖∫ τ in Ioc a b, φ τ * v (projIcc a b hab.le τ)‖
      ≤ ∫ τ in Ioc a b, ‖φ τ * v (projIcc a b hab.le τ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Ioc a b, |φ τ| * ‖v‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hφ.norm.mul_const ‖v‖) (Eventually.of_forall fun τ ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm v (projIcc a b hab.le τ))
          (abs_nonneg _)
    _ = (∫ τ in Ioc a b, |φ τ|) * ‖v‖ := integral_mul_const _ _

private noncomputable def caratheodoryDerivCLM (hab : a < b)
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hderiv_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |deriv (g τ) x| ≤ α |x| * w τ)
    (y : C(Icc a b, ℝ)) : C(Icc a b, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ τ in Ioc a b, deriv (g τ) (y (projIcc a b hab.le τ)) * v (projIcc a b hab.le τ)
      map_add' := fun v₁ v₂ ↦ by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add
          (integrableOn_deriv_mul_continuousMap hab hg_meas hg_c1 hα_cont hw_int hderiv_bound y v₁)
          (integrableOn_deriv_mul_continuousMap hab hg_meas hg_c1 hα_cont hw_int hderiv_bound y v₂)
      map_smul' := fun c v ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have heq : (fun τ ↦ deriv (g τ) (y (projIcc a b hab.le τ)) * (c * v (projIcc a b hab.le τ)))
            = fun τ ↦ c * (deriv (g τ) (y (projIcc a b hab.le τ)) * v (projIcc a b hab.le τ)) := by
          ext τ; ring
        rw [heq, integral_const_mul] }
    (∫ τ in Ioc a b, |deriv (g τ) (y (projIcc a b hab.le τ))|)
    (fun v ↦ norm_integral_mul_continuousMap_le hab
      (integrableOn_deriv_caratheodory_comp hab hg_meas hg_c1 hα_cont hw_int hderiv_bound y) v)

private lemma hasFDerivAt_caratheodoryDerivCLM (hab : a < b)
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hg_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |g τ x| ≤ α |x| * w τ)
    (hderiv_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |deriv (g τ) x| ≤ α |x| * w τ)
    (y : C(Icc a b, ℝ)) :
    HasFDerivAt
      (fun z : C(Icc a b, ℝ) ↦ ∫ τ in Ioc a b, g τ (z (projIcc a b hab.le τ)))
      (caratheodoryDerivCLM hab hg_meas hg_c1 hα_cont hw_int hderiv_bound y) y := by
  let Φ : C(Icc a b, ℝ) → ℝ := fun z ↦ ∫ τ in Ioc a b, g τ (z (projIcc a b hab.le τ))
  let L := caratheodoryDerivCLM hab hg_meas hg_c1 hα_cont hw_int hderiv_bound y
  rw [hasFDerivAt_iff_tendsto, tendsto_nhds_iff_seq_tendsto]
  intro z_k hz_k
  obtain ⟨R, _, hy_R, hzk_le⟩ := exists_seq_norm_bound hz_k
  obtain ⟨M, hM_nn, hM⟩ := exists_nonneg_bound_on_Icc hα_cont R
  let q (k : ℕ) (τ : ℝ) : ℝ :=
    ‖z_k k - y‖⁻¹ *
      (g τ (z_k k (projIcc a b hab.le τ)) - g τ (y (projIcc a b hab.le τ)) -
        deriv (g τ) (y (projIcc a b hab.le τ)) *
          (z_k k (projIcc a b hab.le τ) - y (projIcc a b hab.le τ)))
  have hi1 (k : ℕ) := integrableOn_caratheodory_comp hab hg_meas hg_c1 hα_cont hw_int hg_bound
    (z_k k)
  have hi2 := integrableOn_caratheodory_comp hab hg_meas hg_c1 hα_cont hw_int hg_bound y
  have hi3 (k : ℕ) := integrableOn_deriv_mul_continuousMap hab hg_meas hg_c1 hα_cont hw_int
    hderiv_bound y (z_k k - y)
  have hterm_eq (k : ℕ) :
      ‖z_k k - y‖⁻¹ * ‖Φ (z_k k) - Φ y - L (z_k k - y)‖ = ‖∫ τ in Ioc a b, q k τ‖ := by
    have hi12 : IntegrableOn
        (fun τ ↦ g τ (z_k k (projIcc a b hab.le τ)) - g τ (y (projIcc a b hab.le τ)))
        (Ioc a b) volume := (hi1 k).sub hi2
    have hsub : Φ (z_k k) - Φ y - L (z_k k - y) =
        ∫ τ in Ioc a b,
          (g τ (z_k k (projIcc a b hab.le τ)) - g τ (y (projIcc a b hab.le τ)) -
            deriv (g τ) (y (projIcc a b hab.le τ)) *
              (z_k k (projIcc a b hab.le τ) - y (projIcc a b hab.le τ))) := by
      dsimp only [Φ, L, caratheodoryDerivCLM]
      rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        ← integral_sub (hi1 k) hi2, ← integral_sub hi12 (hi3 k)]
      rfl
    rw [hsub, ← Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (z_k k - y))), ← norm_mul,
      ← integral_const_mul]
  refine (tendsto_congr hterm_eq).mpr ?_
  rw [← tendsto_zero_iff_norm_tendsto_zero, show (0 : ℝ) = ∫ _ in Ioc a b, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun τ ↦ 2 * M * |w τ|) ?_ ?_ ?_ ?_
  · exact fun k ↦ (((hi1 k).aestronglyMeasurable.sub hi2.aestronglyMeasurable).sub
      (hi3 k).aestronglyMeasurable).const_mul _
  · exact hw_int.norm.const_mul (2 * M)
  · intro k
    filter_upwards [hg_c1, hderiv_bound] with τ hτ_c1 hτ_db
    have hd_on_R : ∀ x ∈ Icc (-R) R, ‖deriv (g τ) x‖ ≤ M * |w τ| := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le_bound_mul_abs (hτ_db x) (hM x (abs_le.mpr hx))
    have hzk_mem : z_k k (projIcc a b hab.le τ) ∈ Icc (-R) R :=
      abs_le.mp ((Real.norm_eq_abs _ ▸
        ContinuousMap.norm_coe_le_norm (z_k k) (projIcc a b hab.le τ)).trans (hzk_le k))
    have hy_mem : y (projIcc a b hab.le τ) ∈ Icc (-R) R :=
      abs_le.mp ((Real.norm_eq_abs _ ▸
        ContinuousMap.norm_coe_le_norm y (projIcc a b hab.le τ)).trans hy_R)
    have hmvt : |g τ (z_k k (projIcc a b hab.le τ)) - g τ (y (projIcc a b hab.le τ))| ≤
        (M * |w τ|) * |z_k k (projIcc a b hab.le τ) - y (projIcc a b hab.le τ)| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
          (fun x _ ↦ (hτ_c1.differentiable one_ne_zero).differentiableAt) hd_on_R hy_mem hzk_mem
    have hlin : |deriv (g τ) (y (projIcc a b hab.le τ)) *
          (z_k k (projIcc a b hab.le τ) - y (projIcc a b hab.le τ))| ≤
        (M * |w τ|) * |z_k k (projIcc a b hab.le τ) - y (projIcc a b hab.le τ)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸ hd_on_R _ hy_mem) (abs_nonneg _)
    have hdiff_le : |z_k k (projIcc a b hab.le τ) - y (projIcc a b hab.le τ)| ≤ ‖z_k k - y‖ := by
      simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
        ContinuousMap.norm_coe_le_norm (z_k k - y) (projIcc a b hab.le τ)
    rw [Real.norm_eq_abs]
    dsimp only [q]
    by_cases hnorm : ‖z_k k - y‖ = 0
    · rw [hnorm, inv_zero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hM_nn) (abs_nonneg _)
    · have hpos : 0 < ‖z_k k - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      have hM_nn' : 0 ≤ 2 * M * |w τ| := mul_nonneg (mul_nonneg zero_le_two hM_nn) (abs_nonneg _)
      have hsum_le : |g τ (z_k k (projIcc a b hab.le τ)) - g τ (y (projIcc a b hab.le τ)) -
            deriv (g τ) (y (projIcc a b hab.le τ)) *
              (z_k k (projIcc a b hab.le τ) - y (projIcc a b hab.le τ))| ≤
          (2 * M * |w τ|) * ‖z_k k - y‖ := by
        have htri := abs_sub (g τ (z_k k (projIcc a b hab.le τ)) - g τ (y (projIcc a b hab.le τ)))
          (deriv (g τ) (y (projIcc a b hab.le τ)) *
            (z_k k (projIcc a b hab.le τ) - y (projIcc a b hab.le τ)))
        exact (by linarith : _ ≤ (2 * M * |w τ|) *
          |z_k k (projIcc a b hab.le τ) - y (projIcc a b hab.le τ)|).trans
          (mul_le_mul_of_nonneg_left hdiff_le hM_nn')
      exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)).trans_eq
        (by field_simp [hpos.ne'])
  · filter_upwards [hg_c1] with τ hτ_c1
    rw [Metric.tendsto_nhds]
    intro ε hε
    let u₀ : ℝ := y (projIcc a b hab.le τ)
    have hd : HasDerivAt (g τ) (deriv (g τ) u₀) u₀ :=
      (hτ_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((Metric.tendsto_nhds.mp (hasFDerivAt_iff_tendsto.mp hd.hasFDerivAt)) (ε / 2) hε2)
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hz_k).eventually
      (gt_mem_nhds hδ_pos)] with k hk_lt
    rw [Real.dist_eq, sub_zero]
    dsimp only [q]
    by_cases hnorm : ‖z_k k - y‖ = 0
    · rw [hnorm, inv_zero, zero_mul, abs_zero]
      exact hε
    · have hpos : 0 < ‖z_k k - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
      let wk : ℝ := z_k k (projIcc a b hab.le τ)
      have hwk_le : |wk - u₀| ≤ ‖z_k k - y‖ := by
        simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
          ContinuousMap.norm_coe_le_norm (z_k k - y) (projIcc a b hab.le τ)
      by_cases hwk : wk = u₀
      · simp only [wk, u₀] at hwk
        simp only [hwk, sub_self, mul_zero, abs_zero]
        exact hε
      · have hwk_pos : 0 < |wk - u₀| := abs_pos.mpr (sub_ne_zero.mpr hwk)
        have hsmall := hδ (by rw [Real.dist_eq]; exact hwk_le.trans_lt hk_lt)
        simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hsmall
        rw [abs_mul, abs_abs, abs_of_pos (inv_pos.mpr hwk_pos),
          mul_comm (wk - u₀) (deriv (g τ) u₀)] at hsmall
        have hrem_lt : |g τ wk - g τ u₀ - deriv (g τ) u₀ * (wk - u₀)| < ε / 2 * |wk - u₀| :=
          ((inv_mul_lt_iff₀ hwk_pos).mp hsmall).trans_eq (mul_comm _ _)
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        calc ‖z_k k - y‖⁻¹ * |g τ wk - g τ u₀ - deriv (g τ) u₀ * (wk - u₀)|
            ≤ ‖z_k k - y‖⁻¹ * (ε / 2 * ‖z_k k - y‖) :=
              mul_le_mul_of_nonneg_left
                (hrem_lt.le.trans (mul_le_mul_of_nonneg_left hwk_le hε2.le))
                (inv_nonneg.mpr hpos.le)
          _ = ε / 2 := by field_simp [hpos.ne']
          _ < ε := half_lt_self hε

/-- Fréchet differentiability of the Carathéodory interval functional
$\Phi(y) = \int_a^b g(\tau, y(\tau))\,d\tau$ on `C(Set.Icc a b, ℝ)` at every point `y`. -/
theorem hasFDerivAt_integral_caratheodory (hab : a < b)
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hg_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |g τ x| ≤ α |x| * w τ)
    (hderiv_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |deriv (g τ) x| ≤ α |x| * w τ)
    (y : C(Icc a b, ℝ)) :
    HasFDerivAt
      (fun z : C(Icc a b, ℝ) ↦ ∫ τ in Ioc a b, g τ (z (projIcc a b hab.le τ)))
      (fderiv ℝ (fun z : C(Icc a b, ℝ) ↦ ∫ τ in Ioc a b, g τ (z (projIcc a b hab.le τ))) y) y := by
  have hd := hasFDerivAt_caratheodoryDerivCLM hab hg_meas hg_c1 hα_cont hw_int hg_bound
    hderiv_bound y
  rwa [hd.fderiv]

/-- Explicit integral formula for the Fréchet derivative of
$\Phi(y) = \int_a^b g(\tau, y(\tau))\,d\tau$ on `C(Set.Icc a b, ℝ)`. -/
theorem fderiv_integral_caratheodory (hab : a < b)
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hg_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |g τ x| ≤ α |x| * w τ)
    (hderiv_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |deriv (g τ) x| ≤ α |x| * w τ)
    (y v : C(Icc a b, ℝ)) :
    fderiv ℝ (fun z : C(Icc a b, ℝ) ↦ ∫ τ in Ioc a b, g τ (z (projIcc a b hab.le τ))) y v =
      ∫ τ in Ioc a b, deriv (g τ) (y (projIcc a b hab.le τ)) * v (projIcc a b hab.le τ) := by
  have hd := hasFDerivAt_caratheodoryDerivCLM hab hg_meas hg_c1 hα_cont hw_int hg_bound
    hderiv_bound y
  rw [hd.fderiv]
  rfl

/-- Continuous Fréchet differentiability (`ContDiff ℝ 1`) of the Carathéodory interval functional
$\Phi(y) = \int_a^b g(\tau, y(\tau))\,d\tau$ on `C(Set.Icc a b, ℝ)`. -/
theorem contDiff_integral_caratheodory (hab : a < b)
    (hg_meas : ∀ x : ℝ, AEStronglyMeasurable (fun τ ↦ g τ x) (volume.restrict (Ioc a b)))
    (hg_c1 : ∀ᵐ τ ∂volume.restrict (Ioc a b), ContDiff ℝ 1 (g τ))
    (hα_cont : ContinuousOn α (Ici 0)) (hw_int : IntegrableOn w (Ioc a b) volume)
    (hg_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |g τ x| ≤ α |x| * w τ)
    (hderiv_bound : ∀ᵐ τ ∂volume.restrict (Ioc a b), ∀ x : ℝ, |deriv (g τ) x| ≤ α |x| * w τ) :
    ContDiff ℝ 1
      (fun y : C(Icc a b, ℝ) ↦ ∫ τ in Ioc a b, g τ (y (projIcc a b hab.le τ))) := by
  let Φ : C(Icc a b, ℝ) → ℝ := fun y ↦ ∫ τ in Ioc a b, g τ (y (projIcc a b hab.le τ))
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_caratheodoryDerivCLM hab hg_meas hg_c1 hα_cont hw_int hg_bound
    hderiv_bound y).differentiableAt, ?_⟩
  rw [continuous_iff_seqContinuous]
  intro y_k y hy
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_le (k : ℕ) :
      ‖fderiv ℝ Φ (y_k k) - fderiv ℝ Φ y‖ ≤
        ∫ τ in Ioc a b,
          |deriv (g τ) (y_k k (projIcc a b hab.le τ)) -
            deriv (g τ) (y (projIcc a b hab.le τ))| := by
    have hk_int := integrableOn_deriv_caratheodory_comp hab hg_meas hg_c1 hα_cont hw_int
      hderiv_bound (y_k k)
    have hy_int := integrableOn_deriv_caratheodory_comp hab hg_meas hg_c1 hα_cont hw_int
      hderiv_bound y
    refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ abs_nonneg _) fun v ↦ ?_
    rw [sub_apply,
      fderiv_integral_caratheodory hab hg_meas hg_c1 hα_cont hw_int hg_bound hderiv_bound (y_k k) v,
      fderiv_integral_caratheodory hab hg_meas hg_c1 hα_cont hw_int hg_bound hderiv_bound y v,
      ← integral_sub
        (integrableOn_deriv_mul_continuousMap hab hg_meas hg_c1 hα_cont hw_int hderiv_bound
          (y_k k) v)
        (integrableOn_deriv_mul_continuousMap hab hg_meas hg_c1 hα_cont hw_int hderiv_bound y v)]
    have hcongr : (fun τ ↦ deriv (g τ) (y_k k (projIcc a b hab.le τ)) * v (projIcc a b hab.le τ) -
          deriv (g τ) (y (projIcc a b hab.le τ)) * v (projIcc a b hab.le τ)) =
        fun τ ↦ (deriv (g τ) (y_k k (projIcc a b hab.le τ)) -
          deriv (g τ) (y (projIcc a b hab.le τ))) * v (projIcc a b hab.le τ) := by
      ext τ; ring
    simpa only [hcongr, Pi.sub_apply] using
      norm_integral_mul_continuousMap_le hab (hk_int.sub hy_int) v
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le
    (tendsto_integral_abs_deriv_sub_zero hab hg_meas hg_c1 hα_cont hw_int hderiv_bound hy)

end CaratheodoryCalculus

/-! ### 5. Ambrosetti–Rabinowitz sub- and super-quadratic bounds and sharpness counterexample -/

private lemma monotoneOn_rpow_neg_mul_of_ar {h : ℝ → ℝ} {μ : ℝ} (hh : ContDiff ℝ 1 h)
    (h_ar : ∀ r > 0, μ * h r ≤ r * deriv h r) :
    MonotoneOn (fun r : ℝ ↦ r ^ (-μ) * h r) (Ioi 0) := by
  have hd_pos : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ s ^ (-μ) * h s)
        (r ^ (-μ - 1) * (r * deriv h r - μ * h r)) r := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-μ)) ((-μ) * r ^ (-μ - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')
    have hd2 : HasDerivAt h (deriv h r) r :=
      (hh.differentiable one_ne_zero).differentiableAt.hasDerivAt
    refine (hd1.mul hd2).congr_deriv ?_
    have hrpow : r ^ (-μ) = r ^ (-μ - 1) * r := by
      have h1 := Real.rpow_add_one hr_pos.ne' (-μ - 1)
      ring_nf at h1 ⊢
      exact h1
    rw [hrpow]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun r hr ↦ (hd_pos r hr).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun r hr ↦ (hd_pos r hr).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro r hr
    rw [(hd_pos r hr).deriv]
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (sub_nonneg.mpr (h_ar r hr))

private lemma ar_pos_ray_bounds {h : ℝ → ℝ} {μ : ℝ} (hh : ContDiff ℝ 1 h)
    (h_ar : ∀ r > 0, μ * h r ≤ r * deriv h r) :
    (∀ r : ℝ, 0 < r → r ≤ 1 → h r ≤ h 1 * r ^ μ) ∧
      (∀ r : ℝ, 1 ≤ r → h 1 * r ^ μ ≤ h r) := by
  have hmono := monotoneOn_rpow_neg_mul_of_ar hh h_ar
  have hcancel (r : ℝ) (hr : 0 < r) : r ^ μ * (r ^ (-μ) * h r) = h r := by
    rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
  constructor
  · intro r hr0 hr1
    have hle := hmono hr0 (zero_lt_one' ℝ) hr1
    dsimp only at hle
    rw [Real.one_rpow, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr0.le μ)
    rwa [hcancel r hr0, mul_comm (r ^ μ) (h 1)] at hmul
  · intro r hr1
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hle := hmono (zero_lt_one' ℝ) hr0 hr1
    dsimp only at hle
    rw [Real.one_rpow, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr0.le μ)
    rwa [hcancel r hr0, mul_comm (r ^ μ) (h 1)] at hmul

/-- **Pointwise Ambrosetti–Rabinowitz bounds.** Under standing Carathéodory-$C^1$ regularity and
`AssumptionH2With` alone (without `(H1)`), for every $i \le N$ and almost every
$\tau \in (s_i, t_{i+1}]$:
1. $0 < m_i(\tau)$ and $0 < M_i(\tau)$,
2. $F_i(\tau, 0) = 0$,
3. $F_i(\tau, x) \le M_i(\tau) |x|^{\mu_i}$ for all $|x| \le 1$, and
4. $m_i(\tau) |x|^{\mu_i} - m_i(\tau) \le F_i(\tau, x)$ for all $x \in \mathbb{R}$. -/
theorem ambrosetti_rabinowitz_pointwise_bounds {N : ℕ} {s t : ℕ → ℝ} {F : ℕ → ℝ → ℝ → ℝ}
    {μ : ℕ → ℝ} (hC1 : IsCaratheodoryC1 N s t F) (hH2 : AssumptionH2With N s t F μ)
    {i : ℕ} (hi : i ≤ N) :
    ∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
      0 < unitSphereMin (F i) τ ∧
      0 < unitSphereMax (F i) τ ∧
      F i τ 0 = 0 ∧
      (∀ x : ℝ, |x| ≤ 1 → F i τ x ≤ unitSphereMax (F i) τ * |x| ^ (μ i)) ∧
      (∀ x : ℝ, unitSphereMin (F i) τ * |x| ^ (μ i) - unitSphereMin (F i) τ ≤ F i τ x) := by
  have hμ_pos : 0 < μ i := by linarith [(hH2 i hi).1]
  filter_upwards [(hC1 i hi).2, (hH2 i hi).2] with τ hτ_c1 hτ_ar
  have hg_pos {x : ℝ} (hx : x ≠ 0) : 0 < F i τ x :=
    pos_of_mul_pos_right (hτ_ar x hx).1 hμ_pos.le
  have hmin_pos : 0 < unitSphereMin (F i) τ := by
    rw [unitSphereMin_eq_min]
    exact lt_min (hg_pos (by norm_num)) (hg_pos one_ne_zero)
  have hmax_pos : 0 < unitSphereMax (F i) τ :=
    hmin_pos.trans_le (unitSphereMin_le_unitSphereMax (F i) τ)
  have hg_zero : F i τ 0 = 0 := by
    let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hseq_ne (n : ℕ) : seq n ≠ 0 := one_div_ne_zero (by positivity)
    have hseq_tend : Tendsto seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hg_tend : Tendsto (fun n ↦ F i τ (seq n)) atTop (𝓝 (F i τ 0)) :=
      (hτ_c1.continuous.tendsto 0).comp hseq_tend
    have hd_tend : Tendsto (fun n ↦ seq n * deriv (F i τ) (seq n)) atTop
        (𝓝 (0 * deriv (F i τ) 0)) :=
      hseq_tend.mul (((hτ_c1.continuous_deriv le_rfl).tendsto 0).comp hseq_tend)
    rw [zero_mul] at hd_tend
    have h0_le : 0 ≤ F i τ 0 :=
      ge_of_tendsto hg_tend (Eventually.of_forall fun n ↦ (hg_pos (hseq_ne n)).le)
    have hμ_le_zero : μ i * F i τ 0 ≤ 0 :=
      le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hg_tend) hd_tend
        (Eventually.of_forall fun n ↦ (hτ_ar (seq n) (hseq_ne n)).2)
    exact le_antisymm (nonpos_of_mul_nonpos_right hμ_le_zero hμ_pos) h0_le
  have hpos_ray := ar_pos_ray_bounds hτ_c1 fun r hr ↦ (hτ_ar r hr.ne').2
  have hneg_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ F i τ (-r)) := hτ_c1.comp contDiff_neg
  have hneg_ray := ar_pos_ray_bounds (μ := μ i) hneg_c1 fun r hr ↦ by
    have hd_neg : HasDerivAt (fun s : ℝ ↦ F i τ (-s)) (-deriv (F i τ) (-r)) r :=
      (((hτ_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt.scomp r
        (hasDerivAt_neg r))).congr_deriv (by simp [smul_eq_mul])
    rw [hd_neg.deriv]
    exact (hτ_ar (-r) (neg_ne_zero.mpr hr.ne')).2.trans_eq (by ring)
  refine ⟨hmin_pos, hmax_pos, hg_zero, ?_, ?_⟩
  · intro x hx
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have h1 := hneg_ray.1 (-x) (neg_pos.mpr hx_neg) (by rwa [abs_of_neg hx_neg] at hx)
      rw [neg_neg] at h1
      rw [unitSphereMax_eq_max, abs_of_neg hx_neg]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (neg_nonneg.mpr hx_neg.le) _))
    · rw [hg_zero, abs_zero, Real.zero_rpow hμ_pos.ne', mul_zero]
    · have h1 := hpos_ray.1 x hx_pos (by rwa [abs_of_pos hx_pos] at hx)
      rw [unitSphereMax_eq_max, abs_of_pos hx_pos]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hx_pos.le _))
  · intro x
    by_cases hx : |x| ≤ 1
    · have hrpow_le : |x| ^ (μ i) ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx hμ_pos.le
      have hlhs_nonpos : unitSphereMin (F i) τ * |x| ^ (μ i) - unitSphereMin (F i) τ ≤ 0 := by
        nlinarith
      have hrhs_nonneg : 0 ≤ F i τ x := by
        by_cases hx0 : x = 0
        · rw [hx0, hg_zero]
        · exact (hg_pos hx0).le
      exact hlhs_nonpos.trans hrhs_nonneg
    · replace hx : 1 < |x| := not_le.mp hx
      have hdrop : unitSphereMin (F i) τ * |x| ^ (μ i) - unitSphereMin (F i) τ ≤
          unitSphereMin (F i) τ * |x| ^ (μ i) := by linarith
      rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
      · rw [abs_of_neg hx_neg] at hx hdrop ⊢
        have h1 := hneg_ray.2 (-x) hx.le
        rw [neg_neg] at h1
        refine hdrop.trans ((mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg (neg_nonneg.mpr hx_neg.le) _)).trans h1)
        rw [unitSphereMin_eq_min]; exact min_le_left _ _
      · rw [abs_zero] at hx; linarith
      · rw [abs_of_pos hx_pos] at hx hdrop ⊢
        refine hdrop.trans ((mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg hx_pos.le _)).trans (hpos_ray.2 x hx.le))
        rw [unitSphereMin_eq_min]; exact min_le_right _ _

/-- **Full $L^1$ Ambrosetti–Rabinowitz growth bounds.** Under standing Carathéodory-$C^1$
regularity, `AssumptionH1`, and `AssumptionH2With`, for each $i \le N$ the unit-sphere extrema
$M_i = \mathrm{unitSphereMax}(F_i)$ and $m_i = \mathrm{unitSphereMin}(F_i)$ are integrable on
$(s_i, t_{i+1}]$, and there exists an integrable almost everywhere positive function $b_i$ on
$(s_i, t_{i+1}]$ satisfying both the local sub-quadratic upper bound for $|x| \le 1$ and the
global super-quadratic lower bound on $\mathbb{R}$. -/
theorem lemma_2_3_growth_bounds {N : ℕ} {s t : ℕ → ℝ} {F : ℕ → ℝ → ℝ → ℝ} {μ : ℕ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F)
    (hH2 : AssumptionH2With N s t F μ) {i : ℕ} (hi : i ≤ N) :
    IntegrableOn (unitSphereMax (F i)) (Ioc (s i) (t (i + 1))) volume ∧
    IntegrableOn (unitSphereMin (F i)) (Ioc (s i) (t (i + 1))) volume ∧
    ∃ b_i : ℝ → ℝ,
      IntegrableOn b_i (Ioc (s i) (t (i + 1))) volume ∧
      (∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
        0 < unitSphereMax (F i) τ ∧ 0 < unitSphereMin (F i) τ ∧ 0 < b_i τ) ∧
      (∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
        ∀ x : ℝ, |x| ≤ 1 → F i τ x ≤ unitSphereMax (F i) τ * |x| ^ (μ i)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioc (s i) (t (i + 1))),
        ∀ x : ℝ, unitSphereMin (F i) τ * |x| ^ (μ i) - b_i τ ≤ F i τ x) := by
  obtain ⟨α, b, _, _, hH1_i⟩ := hH1
  obtain ⟨hb_int, hb_ae⟩ := hH1_i i hi
  have hint_pt (x : ℝ) : IntegrableOn (fun τ ↦ F i τ x) (Ioc (s i) (t (i + 1))) volume := by
    refine (hb_int.const_mul (α |x|)).mono' ((hC1 i hi).1 x) ?_
    filter_upwards [hb_ae] with τ hτ
    simpa only [Real.norm_eq_abs] using (hτ.2.2 x).1
  have hint_max : IntegrableOn (unitSphereMax (F i)) (Ioc (s i) (t (i + 1))) volume := by
    have heq : unitSphereMax (F i) = fun τ ↦ F i τ (-1) ⊔ F i τ 1 := by
      ext τ; exact unitSphereMax_eq_max (F i) τ
    exact heq ▸ (hint_pt (-1)).sup (hint_pt 1)
  have hint_min : IntegrableOn (unitSphereMin (F i)) (Ioc (s i) (t (i + 1))) volume := by
    have heq : unitSphereMin (F i) = fun τ ↦ F i τ (-1) ⊓ F i τ 1 := by
      ext τ; exact unitSphereMin_eq_min (F i) τ
    exact heq ▸ (hint_pt (-1)).inf (hint_pt 1)
  have hpw := ambrosetti_rabinowitz_pointwise_bounds hC1 hH2 hi
  refine ⟨hint_max, hint_min, unitSphereMin (F i), hint_min, ?_, ?_, ?_⟩
  · filter_upwards [hpw] with τ hτ using ⟨hτ.2.1, hτ.1, hτ.1⟩
  · filter_upwards [hpw] with τ hτ using hτ.2.2.2.1
  · filter_upwards [hpw] with τ hτ using hτ.2.2.2.2

/-- **Sharpness counterexample when `(H1)` is omitted.** For $N = 1$, $T = 1$,
$s_0 = 0 < t_1 = 1/3 < s_1 = 2/3 < t_2 = 1$, $\mu_i = 3$, and
$F_i(\tau, x) = (\tau - s_i)^{-1} x^4$ for $\tau > s_i$ (and $0$ otherwise), the standing
impulsive-partition, Carathéodory-$C^1$, and `(H2)` hypotheses all hold, yet neither
$m_0 = \mathrm{unitSphereMin}(F_0)$ nor $M_0 = \mathrm{unitSphereMax}(F_0)$ is Lebesgue
integrable on $(s_0, t_1]$. -/
theorem erratum_le2_not_integrableOn_without_assumptionH1 :
    let s : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 2 / 3
    let t : ℕ → ℝ := fun i ↦ if i ≤ 1 then 1 / 3 else 1
    let μ : ℕ → ℝ := fun _ ↦ 3
    let F : ℕ → ℝ → ℝ → ℝ :=
      fun i τ x ↦ if s i < τ then (τ - s i)⁻¹ * x ^ 4 else 0
    IsImpulsivePartition 1 1 s t ∧
      IsCaratheodoryC1 1 s t F ∧
      AssumptionH2With 1 s t F μ ∧
      ¬ IntegrableOn (unitSphereMin (F 0)) (Ioc (s 0) (t 1)) volume ∧
      ¬ IntegrableOn (unitSphereMax (F 0)) (Ioc (s 0) (t 1)) volume := by
  intro s t μ F
  have hpart : IsImpulsivePartition 1 1 s t := by
    refine ⟨by simp [s], by simp [t], ?_, ?_⟩
    · intro i hi; interval_cases i <;> norm_num [s, t]
    · intro i hi
      obtain rfl : i = 1 := by rw [Finset.mem_Icc] at hi; omega
      norm_num [s, t]
  have hC1 : IsCaratheodoryC1 1 s t F := by
    intro i _
    constructor
    · intro x
      have hcont : ContinuousOn (fun τ : ℝ ↦ (τ - s i)⁻¹ * x ^ 4) (Ioc (s i) (t (i + 1))) :=
        ((continuousOn_id.sub continuousOn_const).inv₀
          (fun τ (hτ : τ ∈ Ioc (s i) (t (i + 1))) ↦ sub_ne_zero.mpr hτ.1.ne')).mul
          continuousOn_const
      refine (hcont.aestronglyMeasurable measurableSet_Ioc).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      simp [F, hτ.1]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hfun : F i τ = fun x : ℝ ↦ (τ - s i)⁻¹ * x ^ 4 := by ext x; simp [F, hτ.1]
      exact hfun ▸ contDiff_const.mul (contDiff_id.pow 4)
  have hH2 : AssumptionH2With 1 s t F μ := by
    intro i _
    refine ⟨by norm_num [μ], ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ x hx
    have hfun : F i τ = fun z : ℝ ↦ (τ - s i)⁻¹ * z ^ 4 := by ext z; simp [F, hτ.1]
    have hd : HasDerivAt (F i τ) ((τ - s i)⁻¹ * (4 * x ^ 3)) x := by
      rw [hfun]
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one] using
        ((hasDerivAt_pow 4 x).const_mul (τ - s i)⁻¹)
    have hinv_pos : 0 < (τ - s i)⁻¹ := inv_pos.mpr (sub_pos.mpr hτ.1)
    have hx4_pos : 0 < x ^ 4 := by have := sq_pos_of_ne_zero hx; nlinarith
    have hprod_pos : 0 < (τ - s i)⁻¹ * x ^ 4 := mul_pos hinv_pos hx4_pos
    rw [hd.deriv, hfun]
    dsimp only [μ]
    exact ⟨by linarith, by nlinarith⟩
  have hnot_inv : ¬ IntegrableOn (fun τ : ℝ ↦ τ⁻¹) (Ioc 0 (1 / 3)) volume := by
    intro h_int
    have h_ii : IntervalIntegrable (fun τ : ℝ ↦ τ⁻¹) volume 0 (1 / 3) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr h_int
    rw [intervalIntegrable_inv_iff] at h_ii
    rcases h_ii with h_eq | h_not_mem
    · norm_num at h_eq
    · exact h_not_mem Set.left_mem_uIcc
  have hmin_eq : EqOn (unitSphereMin (F 0)) (fun τ : ℝ ↦ τ⁻¹) (Ioc (s 0) (t 1)) := by
    intro τ hτ
    have h0_lt : 0 < τ := by simpa [s] using hτ.1
    rw [unitSphereMin_eq_min]
    norm_num [F, s, h0_lt]
  have hmax_eq : EqOn (unitSphereMax (F 0)) (fun τ : ℝ ↦ τ⁻¹) (Ioc (s 0) (t 1)) := by
    intro τ hτ
    have h0_lt : 0 < τ := by simpa [s] using hτ.1
    rw [unitSphereMax_eq_max]
    norm_num [F, s, h0_lt]
  have hIoc_eq : Ioc (s 0) (t 1) = Ioc 0 (1 / 3) := by simp [s, t]
  refine ⟨hpart, hC1, hH2, ?_, ?_⟩
  · rw [integrableOn_congr_fun hmin_eq measurableSet_Ioc, hIoc_eq]; exact hnot_inv
  · rw [integrableOn_congr_fun hmax_eq measurableSet_Ioc, hIoc_eq]; exact hnot_inv

end Papers.arxiv_2103_16114
