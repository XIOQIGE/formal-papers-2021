module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil Łopuszański, Jacek Miękisz, "Random
   walks with asymmetric time delays", arXiv:2104.05342 (v1), https://arxiv.org/abs/2104.05342,
   DOI: https://doi.org/10.1103/PhysRevE.105.064131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deterministic Dynamics with Time Delays (`arXiv:2104.05342v1`)

Formalization of the section *Deterministic dynamics with time delays* (including Figure 1) from
Kamil Łopuszański and Jacek Miękisz, *"Random walks with asymmetric time delays"*,
`arXiv:2104.05342v1`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `detStep`, `IsValidHistory`, `detTraj`: one-step deterministic update rule, nearest-neighbor
  initial history predicate, and recursive trajectory on `ℤ`.
- `phaseSpace`, `invariantStrip`: the phase space `Ω = {(m, n) | |m - n| ≤ τ}` and the
  invariant strip `T = {(m, n) | |m + n| ≤ 1}`.
- `IsAntiSymmetricFitness`: strict anti-monotonicity of `fA` together with `fB x = fA (-x)`,
  reducing the sign of `fA m - fB n` to the sign of `-(m + n)`.
- `detTraj_zero_stationary`, `detTraj_unique_stationary`: uniqueness of the origin as a stationary
  state.
- `detTraj_unit_cycle_right`, `detTraj_unit_cycle_left`: immediate periodic cycles of amplitude `1`
  and period `2 * τ + 2` after a single step away from `0` (for `1 ≤ τ`).
- `detTraj_one_sided_period_and_bound`, `detTraj_one_sided_cycle_amplitude`: convergence of
  one-sided initial histories to a `(2 * τ + 2)`-periodic cycle bounded by `⌈τ / 2⌉`, attaining
  amplitude `⌈τ / 2⌉` when the initial history starts at distance at least `⌈τ / 2⌉` from `0`.
- `invariantStrip_step_snd_eq_neg`, `invariantStrip_invariant`, `invariantStrip_attracting`:
  invariance and global attraction of `T ∩ Ω`, and the one-step rule `(i, j) ↦ (k, -i)` on `T`.
- `detTraj_half_period_antisymm`, `detTraj_period_dvd`, `detTraj_cycle_mean_zero`: half-period
  anti-symmetry `x (t + τ + 1) = -x t`, period dividing `2 * τ + 2`, and zero cycle average.
- `counterexample_asymmetric_not_invariant`: explicit counterexample showing that monotonicity plus
  sign-crossing of `fA, fB` without anti-symmetry does not keep `T ∩ Ω` invariant.

## Source correspondence

- One-step rule and valid history (`detStep`, `IsValidHistory`, `detTraj`): Section
  *Deterministic dynamics with time delays*, paragraph 1.
- Stationary state (`detTraj_zero_stationary`, `detTraj_unique_stationary`), unit-amplitude cycle
  (`detTraj_unit_cycle_right`, `detTraj_unit_cycle_left`), and one-sided initial histories
  (`detTraj_one_sided_period_and_bound`, `detTraj_one_sided_cycle_amplitude`): paragraph 2.
- Phase space `Ω`, invariant strip `T`, one-step rule `(i, j) → (k, -i)`, Equation (1), Figure 1,
  and zero cycle mean: paragraphs 3–5.

## Formalization notes

1. In paragraph 1 of *Deterministic dynamics with time delays*, the paper assumes only that `fA`
   is decreasing, `fB` is increasing, `fA(0) = fB(0)`, `fA > fB` on `(-∞, 0)`, and `fA < fB` on
   `(0, ∞)`. Under those weaker hypotheses alone, `T ∩ Ω` need not be invariant and a one-step
   transition `(i, j) → (k, l)` from `T` need not satisfy `l = -i`, as shown in
   `counterexample_asymmetric_not_invariant` (`τ = 2`, `init = ![1, 0, -1]`). Strengthening to
   anti-symmetric fitness (`StrictAnti fA` and `fB x = fA (-x)`, satisfied by the paper's smooth
   hyperbolic-tangent model `smoothFitnessA`/`smoothFitnessB` at `d = 0`, though not by the
   step-function model since `stepFitnessA 0` is constant on `(-∞, 0]`) restores all invariance
   and symmetry results.
2. In paragraph 2, sentence 3, starting strictly on one side of `0` with small amplitude
   `0 < |init i| < ⌈τ / 2⌉` (for instance `τ = 3` and `init = ![1, 1, 1, 1]`) enters a cycle of
   amplitude strictly below `⌈τ / 2⌉`; starting at distance `|init i| ≥ ⌈τ / 2⌉` guarantees exact
   amplitude `⌈τ / 2⌉` (`detTraj_one_sided_cycle_amplitude`).
-/

public section

namespace Papers.arxiv_2104_05342

/-! ### Deterministic Step Rule, Valid Histories, and Trajectories -/

/-- One-step deterministic update of a walker at position `n` given delayed position `m` and
fitness functions `fA`, `fB`. -/
noncomputable def detStep (fA fB : ℤ → ℝ) (m n : ℤ) : ℤ :=
  if 0 < fA m - fB n then n + 1 else if fA m - fB n < 0 then n - 1 else n

@[simp]
theorem detStep_of_pos (fA fB : ℤ → ℝ) (m n : ℤ) (h : 0 < fA m - fB n) :
    detStep fA fB m n = n + 1 := by
  simp [detStep, h]

@[simp]
theorem detStep_of_neg (fA fB : ℤ → ℝ) (m n : ℤ) (h : fA m - fB n < 0) :
    detStep fA fB m n = n - 1 := by
  have hnot : ¬ 0 < fA m - fB n := not_lt.mpr (le_of_lt h)
  simp [detStep, hnot, h]

@[simp]
theorem detStep_of_zero (fA fB : ℤ → ℝ) (m n : ℤ) (h : fA m - fB n = 0) :
    detStep fA fB m n = n := by
  simp [detStep, h]

theorem detStep_sub_abs_le_one (fA fB : ℤ → ℝ) (m n : ℤ) :
    |detStep fA fB m n - n| ≤ 1 := by
  unfold detStep
  split_ifs <;> norm_num

/-- A length-`(τ + 1)` initial history `init` is valid when consecutive states differ by at most
`1` in `ℤ`. -/
def IsValidHistory (τ : ℕ) (init : Fin (τ + 1) → ℤ) : Prop :=
  ∀ i : Fin τ, |init i.succ - init i.castSucc| ≤ 1

/-- Deterministic trajectory with delay `τ` initialized by `init : Fin (τ + 1) → ℤ`, shifted in
time so `t = 0, ..., τ` correspond to `init 0, ..., init τ`. -/
noncomputable def detTraj (fA fB : ℤ → ℝ) (τ : ℕ) (init : Fin (τ + 1) → ℤ) : ℕ → ℤ
  | t =>
    if h : t ≤ τ then init ⟨t, Nat.lt_succ_of_le h⟩
    else detStep fA fB (detTraj fA fB τ init (t - τ - 1)) (detTraj fA fB τ init (t - 1))
termination_by t => t

theorem detTraj_of_le (fA fB : ℤ → ℝ) (τ : ℕ) (init : Fin (τ + 1) → ℤ) {t : ℕ} (ht : t ≤ τ) :
    detTraj fA fB τ init t = init ⟨t, Nat.lt_succ_of_le ht⟩ := by
  rw [detTraj]
  simp [ht]

theorem detTraj_step (fA fB : ℤ → ℝ) (τ : ℕ) (init : Fin (τ + 1) → ℤ) (t : ℕ) :
    detTraj fA fB τ init (t + τ + 1) =
      detStep fA fB (detTraj fA fB τ init t) (detTraj fA fB τ init (t + τ)) := by
  have hnot : ¬ t + τ + 1 ≤ τ := by omega
  have h1 : t + τ + 1 - τ - 1 = t := by omega
  have h2 : t + τ + 1 - 1 = t + τ := by omega
  rw [detTraj]
  simp [hnot, h1, h2]

theorem detTraj_step_abs_le_one (fA fB : ℤ → ℝ) (τ : ℕ) (init : Fin (τ + 1) → ℤ)
    (hinit : IsValidHistory τ init) (t : ℕ) :
    |detTraj fA fB τ init (t + 1) - detTraj fA fB τ init t| ≤ 1 := by
  by_cases ht : t < τ
  · have ht0 : t ≤ τ := Nat.le_of_lt ht
    have ht1 : t + 1 ≤ τ := ht
    rw [detTraj_of_le fA fB τ init ht1, detTraj_of_le fA fB τ init ht0]
    exact hinit ⟨t, ht⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + τ := ⟨t - τ, by omega⟩
    rw [show s + τ + 1 = s + τ + 1 from rfl, detTraj_step]
    exact detStep_sub_abs_le_one fA fB _ _

/-! ### Phase Space `Ω` and Invariant Strip `T` -/

/-- Phase space `Ω = {(m, n) ∈ ℤ² | |m - n| ≤ τ}` of delayed-present position pairs. -/
def phaseSpace (τ : ℕ) : Set (ℤ × ℤ) :=
  { p | |p.1 - p.2| ≤ (τ : ℤ) }

/-- Anti-diagonal strip `T = {(m, n) ∈ ℤ² | |m + n| ≤ 1}`. -/
def invariantStrip : Set (ℤ × ℤ) :=
  { p | |p.1 + p.2| ≤ 1 }

@[simp]
theorem mem_phaseSpace_iff (τ : ℕ) (p : ℤ × ℤ) :
    p ∈ phaseSpace τ ↔ |p.1 - p.2| ≤ (τ : ℤ) :=
  Iff.rfl

@[simp]
theorem mem_invariantStrip_iff (p : ℤ × ℤ) :
    p ∈ invariantStrip ↔ |p.1 + p.2| ≤ 1 :=
  Iff.rfl

private theorem detTraj_sub_abs_le_of_le (fA fB : ℤ → ℝ) (τ : ℕ) (init : Fin (τ + 1) → ℤ)
    (hinit : IsValidHistory τ init) (t : ℕ) :
    ∀ k ≤ τ, |detTraj fA fB τ init t - detTraj fA fB τ init (t + k)| ≤ (k : ℤ)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := detTraj_sub_abs_le_of_le fA fB τ init hinit t k (Nat.le_of_succ_le hk)
    have hstep := detTraj_step_abs_le_one fA fB τ init hinit (t + k)
    have htri :
        |detTraj fA fB τ init t - detTraj fA fB τ init (t + (k + 1))| ≤
          |detTraj fA fB τ init t - detTraj fA fB τ init (t + k)| +
            |detTraj fA fB τ init (t + k + 1) - detTraj fA fB τ init (t + k)| := by
      rw [← Nat.add_assoc]
      have heq :
          detTraj fA fB τ init t - detTraj fA fB τ init (t + k + 1) =
            (detTraj fA fB τ init t - detTraj fA fB τ init (t + k)) -
              (detTraj fA fB τ init (t + k + 1) - detTraj fA fB τ init (t + k)) := by
        ring
      rw [heq]
      exact abs_sub _ _
    push_cast
    linarith

theorem detTraj_mem_phaseSpace (fA fB : ℤ → ℝ) (τ : ℕ) (init : Fin (τ + 1) → ℤ)
    (hinit : IsValidHistory τ init) (t : ℕ) :
    (detTraj fA fB τ init t, detTraj fA fB τ init (t + τ)) ∈ phaseSpace τ :=
  detTraj_sub_abs_le_of_le fA fB τ init hinit t τ (le_refl τ)

/-! ### Anti-Symmetric Fitness Functions -/

/-- Anti-symmetric fitness condition: `fA` is strictly decreasing and `fB x = fA (-x)`. -/
def IsAntiSymmetricFitness (fA fB : ℤ → ℝ) : Prop :=
  StrictAnti fA ∧ ∀ x : ℤ, fB x = fA (-x)

namespace IsAntiSymmetricFitness

theorem strictMono_fB {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB) :
    StrictMono fB := by
  intro a b hab
  rw [hf.2 a, hf.2 b]
  exact hf.1 (neg_lt_neg hab)

theorem fA_zero_eq_fB_zero {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB) :
    fA 0 = fB 0 := by
  rw [hf.2 0, neg_zero]

theorem fB_lt_fA_of_neg {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {x : ℤ} (hx : x < 0) : fB x < fA x := by
  rw [hf.2 x]
  exact hf.1 (by omega)

theorem fA_lt_fB_of_pos {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {x : ℤ} (hx : 0 < x) : fA x < fB x := by
  rw [hf.2 x]
  exact hf.1 (by omega)

theorem pos_iff_add_neg {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB) (m n : ℤ) :
    0 < fA m - fB n ↔ m + n < 0 := by
  rw [sub_pos, hf.2 n, hf.1.lt_iff_gt]
  omega

theorem neg_iff_add_pos {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB) (m n : ℤ) :
    fA m - fB n < 0 ↔ 0 < m + n := by
  rw [sub_lt_zero, hf.2 n, hf.1.lt_iff_gt]
  omega

theorem zero_iff_add_zero {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB) (m n : ℤ) :
    fA m - fB n = 0 ↔ m + n = 0 := by
  rw [sub_eq_zero, hf.2 n, hf.1.injective.eq_iff]
  omega

end IsAntiSymmetricFitness

private theorem detStep_of_add_neg {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {m n : ℤ} (h : m + n < 0) : detStep fA fB m n = n + 1 :=
  detStep_of_pos fA fB m n ((hf.pos_iff_add_neg m n).mpr h)

private theorem detStep_of_add_pos {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {m n : ℤ} (h : 0 < m + n) : detStep fA fB m n = n - 1 :=
  detStep_of_neg fA fB m n ((hf.neg_iff_add_pos m n).mpr h)

private theorem detStep_of_add_zero {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {m n : ℤ} (h : m + n = 0) : detStep fA fB m n = n :=
  detStep_of_zero fA fB m n ((hf.zero_iff_add_zero m n).mpr h)

private theorem detTraj_neg {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    (τ : ℕ) (init : Fin (τ + 1) → ℤ) (t : ℕ) :
    detTraj fA fB τ (fun i => -init i) t = -detTraj fA fB τ init t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t ≤ τ
    · simp [detTraj_of_le, ht]
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + τ + 1 := ⟨t - τ - 1, by omega⟩
      rw [detTraj_step, detTraj_step, ih s (by omega), ih (s + τ) (by omega)]
      set m := detTraj fA fB τ init s
      set n := detTraj fA fB τ init (s + τ)
      rcases lt_trichotomy (m + n) 0 with hlt | heq | hgt
      · rw [detStep_of_add_neg hf hlt, detStep_of_add_pos hf (by omega)]
        ring
      · rw [detStep_of_add_zero hf heq, detStep_of_add_zero hf (by omega)]
      · rw [detStep_of_add_pos hf hgt, detStep_of_add_neg hf (by omega)]
        ring

/-! ### Invariant Strip `T`, Half-Period Anti-Symmetry, and Global Attraction -/

theorem invariantStrip_step_snd_eq_neg {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (t : ℕ)
    (hmem : (detTraj fA fB τ init t, detTraj fA fB τ init (t + τ)) ∈ invariantStrip) :
    detTraj fA fB τ init (t + τ + 1) = -detTraj fA fB τ init t := by
  have _ := hτ
  rw [detTraj_step]
  rw [mem_invariantStrip_iff, abs_le] at hmem
  set m := detTraj fA fB τ init t
  set n := detTraj fA fB τ init (t + τ)
  rcases lt_trichotomy (m + n) 0 with hlt | heq | hgt
  · rw [detStep_of_add_neg hf hlt]
    omega
  · rw [detStep_of_add_zero hf heq]
    omega
  · rw [detStep_of_add_pos hf hgt]
    omega

theorem invariantStrip_invariant {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (hinit : IsValidHistory τ init) (t : ℕ)
    (hmem : (detTraj fA fB τ init t, detTraj fA fB τ init (t + τ)) ∈ invariantStrip) :
    (detTraj fA fB τ init (t + 1), detTraj fA fB τ init (t + τ + 1)) ∈ invariantStrip := by
  rw [mem_invariantStrip_iff, invariantStrip_step_snd_eq_neg hf hτ init t hmem, ← sub_eq_add_neg]
  exact detTraj_step_abs_le_one fA fB τ init hinit t

private theorem invariantStrip_mem_of_ge {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (hinit : IsValidHistory τ init) {T₀ : ℕ}
    (hT₀ : (detTraj fA fB τ init T₀, detTraj fA fB τ init (T₀ + τ)) ∈ invariantStrip) :
    ∀ t ≥ T₀, (detTraj fA fB τ init t, detTraj fA fB τ init (t + τ)) ∈ invariantStrip := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = T₀ + k := ⟨t - T₀, by omega⟩
  clear ht
  induction k with
  | zero => simpa using hT₀
  | succ k ih =>
    have hstep := invariantStrip_invariant hf hτ init hinit (T₀ + k) ih
    have hidx1 : T₀ + (k + 1) = T₀ + k + 1 := by omega
    have hidx2 : T₀ + k + 1 + τ = T₀ + k + τ + 1 := by omega
    rw [hidx1, hidx2]
    exact hstep

theorem detTraj_half_period_antisymm {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (hinit : IsValidHistory τ init) {T₀ : ℕ}
    (hT₀ : (detTraj fA fB τ init T₀, detTraj fA fB τ init (T₀ + τ)) ∈ invariantStrip)
    (t : ℕ) (ht : T₀ ≤ t) :
    detTraj fA fB τ init (t + τ + 1) = -detTraj fA fB τ init t :=
  invariantStrip_step_snd_eq_neg hf hτ init t
    (invariantStrip_mem_of_ge hf hτ init hinit hT₀ t ht)

theorem detTraj_period_dvd {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (hinit : IsValidHistory τ init) {T₀ : ℕ}
    (hT₀ : (detTraj fA fB τ init T₀, detTraj fA fB τ init (T₀ + τ)) ∈ invariantStrip)
    (t : ℕ) (ht : T₀ ≤ t) :
    detTraj fA fB τ init (t + (2 * τ + 2)) = detTraj fA fB τ init t := by
  have h1 := detTraj_half_period_antisymm hf hτ init hinit hT₀ (t + τ + 1) (by omega)
  have h2 := detTraj_half_period_antisymm hf hτ init hinit hT₀ t ht
  have hidx : t + (2 * τ + 2) = t + τ + 1 + τ + 1 := by omega
  rw [hidx, h1, h2, neg_neg]

theorem detTraj_cycle_mean_zero {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (hinit : IsValidHistory τ init) {T₀ : ℕ}
    (hT₀ : (detTraj fA fB τ init T₀, detTraj fA fB τ init (T₀ + τ)) ∈ invariantStrip)
    (t : ℕ) (ht : T₀ ≤ t) :
    (∑ k ∈ Finset.range (2 * τ + 2), (detTraj fA fB τ init (t + k) : ℝ)) /
      (2 * τ + 2 : ℝ) = 0 := by
  have hsum : ∑ k ∈ Finset.range (2 * τ + 2), detTraj fA fB τ init (t + k) = 0 := by
    have h2 : 2 * τ + 2 = (τ + 1) + (τ + 1) := by omega
    rw [h2, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hanti := detTraj_half_period_antisymm hf hτ init hinit hT₀ (t + k) (by omega)
    have hidx : t + (τ + 1 + k) = (t + k) + τ + 1 := by omega
    rw [hidx, hanti]
    ring
  have hsumR :
      ∑ k ∈ Finset.range (2 * τ + 2), (detTraj fA fB τ init (t + k) : ℝ) =
        ((∑ k ∈ Finset.range (2 * τ + 2), detTraj fA fB τ init (t + k) : ℤ) : ℝ) := by
    induction (Finset.range (2 * τ + 2)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsumR, hsum, Int.cast_zero, zero_div]

private def blockBound (x : ℕ → ℤ) (t : ℕ) : ℕ → ℕ
  | 0 => (x t).natAbs
  | k + 1 => max (blockBound x t k) (x (t + k + 1)).natAbs

private theorem natAbs_le_blockBound (x : ℕ → ℤ) (t : ℕ) :
    ∀ {k n : ℕ}, k ≤ n → (x (t + k)).natAbs ≤ blockBound x t n
  | 0, 0, _ => by simp [blockBound]
  | k + 1, 0, hk => by omega
  | k, n + 1, hk => by
    rw [blockBound]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (natAbs_le_blockBound x t (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)

private theorem blockBound_le_of_forall (x : ℕ → ℤ) (t M : ℕ) :
    ∀ n : ℕ, (∀ k ≤ n, (x (t + k)).natAbs ≤ M) → blockBound x t n ≤ M
  | 0, h => by simpa [blockBound] using h 0 (le_refl 0)
  | n + 1, h => by
    rw [blockBound]
    exact max_le
      (blockBound_le_of_forall x t M n fun k hk => h k (Nat.le_succ_of_le hk))
      (h (n + 1) (le_refl (n + 1)))

private theorem natAbs_step_lt_blockBound {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    (τ : ℕ) (init : Fin (τ + 1) → ℤ) (t : ℕ)
    (hout : (detTraj fA fB τ init t, detTraj fA fB τ init (t + τ)) ∉ invariantStrip) :
    1 ≤ blockBound (detTraj fA fB τ init) t τ ∧
      (detTraj fA fB τ init (t + τ + 1)).natAbs ≤ blockBound (detTraj fA fB τ init) t τ - 1 := by
  set M := blockBound (detTraj fA fB τ init) t τ
  have hm : (detTraj fA fB τ init t).natAbs ≤ M := by
    simpa using natAbs_le_blockBound (detTraj fA fB τ init) t (k := 0) (Nat.zero_le τ)
  have hn : (detTraj fA fB τ init (t + τ)).natAbs ≤ M :=
    natAbs_le_blockBound (detTraj fA fB τ init) t (le_refl τ)
  rw [mem_invariantStrip_iff, not_le, lt_abs] at hout
  dsimp only at hout
  rw [detTraj_step]
  generalize hx0 : detTraj fA fB τ init t = x0 at hm hout ⊢
  generalize hx1 : detTraj fA fB τ init (t + τ) = x1 at hn hout ⊢
  rcases lt_trichotomy (x0 + x1) 0 with hlt | heq | hgt
  · rw [detStep_of_add_neg hf hlt]
    omega
  · exfalso
    omega
  · rw [detStep_of_add_pos hf hgt]
    omega

private theorem natAbs_step_le_blockBound {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    (τ : ℕ) (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (t : ℕ) :
    (detTraj fA fB τ init (t + τ + 1)).natAbs ≤ blockBound (detTraj fA fB τ init) t τ := by
  by_cases hmem : (detTraj fA fB τ init t, detTraj fA fB τ init (t + τ)) ∈ invariantStrip
  · rw [invariantStrip_step_snd_eq_neg hf hτ init t hmem, Int.natAbs_neg]
    simpa using natAbs_le_blockBound (detTraj fA fB τ init) t (k := 0) (Nat.zero_le τ)
  · exact le_trans (natAbs_step_lt_blockBound hf τ init t hmem).2 (Nat.sub_le _ _)

private theorem blockBound_succ_le {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (t : ℕ) :
    blockBound (detTraj fA fB τ init) (t + 1) τ ≤ blockBound (detTraj fA fB τ init) t τ := by
  refine blockBound_le_of_forall (detTraj fA fB τ init) (t + 1) _ τ fun k hk => ?_
  by_cases hkeq : k = τ
  · rw [hkeq]
    have hidx : t + 1 + τ = t + τ + 1 := by omega
    rw [hidx]
    exact natAbs_step_le_blockBound hf τ hτ init t
  · have hlt : k < τ := Nat.lt_of_le_of_ne hk hkeq
    have hidx : t + 1 + k = t + (k + 1) := by omega
    rw [hidx]
    exact natAbs_le_blockBound (detTraj fA fB τ init) t hlt

private theorem blockBound_mono {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) {s t : ℕ} (hst : s ≤ t) :
    blockBound (detTraj fA fB τ init) t τ ≤ blockBound (detTraj fA fB τ init) s τ := by
  obtain ⟨k, rfl⟩ : ∃ k, t = s + k := ⟨t - s, by omega⟩
  clear hst
  induction k with
  | zero => simp
  | succ k ih =>
    have hidx : s + (k + 1) = s + k + 1 := by omega
    rw [hidx]
    exact le_trans (blockBound_succ_le hf hτ init (s + k)) ih

private theorem eventually_mem_invariantStrip {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) :
    ∃ T₀ : ℕ, (detTraj fA fB τ init T₀, detTraj fA fB τ init (T₀ + τ)) ∈ invariantStrip := by
  suffices h : ∀ M : ℕ, ∀ t : ℕ, blockBound (detTraj fA fB τ init) t τ ≤ M →
      ∃ T₀ ≥ t, (detTraj fA fB τ init T₀, detTraj fA fB τ init (T₀ + τ)) ∈ invariantStrip from
    let ⟨T₀, _, hmem⟩ := h (blockBound (detTraj fA fB τ init) 0 τ) 0 (le_refl _)
    ⟨T₀, hmem⟩
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro t hM
    by_cases hex : ∃ k ≤ τ,
        (detTraj fA fB τ init (t + k), detTraj fA fB τ init (t + k + τ)) ∈ invariantStrip
    · obtain ⟨k, _, hk⟩ := hex
      exact ⟨t + k, by omega, hk⟩
    · push Not at hex
      have hpos : 1 ≤ blockBound (detTraj fA fB τ init) t τ :=
        (natAbs_step_lt_blockBound hf τ init t (hex 0 (Nat.zero_le τ))).1
      have hdrop : blockBound (detTraj fA fB τ init) (t + τ + 1) τ ≤
          blockBound (detTraj fA fB τ init) t τ - 1 := by
        refine blockBound_le_of_forall (detTraj fA fB τ init) (t + τ + 1) _ τ fun k hk => ?_
        have hidx : t + τ + 1 + k = (t + k) + τ + 1 := by omega
        rw [hidx]
        have hlt := (natAbs_step_lt_blockBound hf τ init (t + k) (hex k hk)).2
        have hmono := blockBound_mono hf hτ init (s := t) (t := t + k) (by omega)
        omega
      obtain ⟨T₀, hT₀ge, hT₀mem⟩ :=
        ih (blockBound (detTraj fA fB τ init) t τ - 1) (by omega) (t + τ + 1) hdrop
      exact ⟨T₀, by omega, hT₀mem⟩

theorem invariantStrip_attracting {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (hinit : IsValidHistory τ init) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      (detTraj fA fB τ init t, detTraj fA fB τ init (t + τ)) ∈ invariantStrip ∩ phaseSpace τ := by
  obtain ⟨T₀, hT₀⟩ := eventually_mem_invariantStrip hf hτ init
  refine ⟨T₀, fun t ht => ⟨?_, ?_⟩⟩
  · exact invariantStrip_mem_of_ge hf hτ init hinit hT₀ t ht
  · exact detTraj_mem_phaseSpace fA fB τ init hinit t

/-! ### Stationary State, Immediate Unit Cycles, and One-Sided Initial Conditions -/

theorem detTraj_zero_stationary {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    (τ t : ℕ) : detTraj fA fB τ 0 t = 0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t ≤ τ
    · simp [detTraj_of_le, ht]
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + τ + 1 := ⟨t - τ - 1, by omega⟩
      rw [detTraj_step, ih s (by omega), ih (s + τ) (by omega)]
      exact detStep_of_add_zero hf rfl

theorem detTraj_unique_stationary {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    (τ : ℕ) (init : Fin (τ + 1) → ℤ) (c : ℤ)
    (hc : ∀ t : ℕ, detTraj fA fB τ init t = c) : c = 0 := by
  have hstep := detTraj_step fA fB τ init 0
  rw [hc (0 + τ + 1), hc 0, hc (0 + τ)] at hstep
  rcases lt_trichotomy c 0 with hlt | heq | hgt
  · rw [detStep_of_add_neg hf (by omega)] at hstep
    omega
  · exact heq
  · rw [detStep_of_add_pos hf (by omega)] at hstep
    omega

theorem detTraj_unit_cycle_right {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) :
    let init : Fin (τ + 1) → ℤ := fun i => if i = Fin.last τ then 1 else 0
    (∀ t : ℕ, detTraj fA fB τ init (t + (2 * τ + 2)) = detTraj fA fB τ init t) ∧
      ((∀ t : ℕ, |detTraj fA fB τ init t| ≤ 1) ∧ ∃ t : ℕ, |detTraj fA fB τ init t| = 1) := by
  intro init
  have hinit : IsValidHistory τ init := by
    intro i
    have hcast : i.castSucc ≠ Fin.last τ := Fin.ne_of_lt i.castSucc_lt_last
    dsimp [init]
    rw [ite_eq_right_iff.mpr fun h => absurd h hcast]
    split_ifs <;> norm_num
  have hzero : ∀ k < τ, detTraj fA fB τ init k = 0 := by
    intro k hk
    have hne : (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (τ + 1)) ≠ Fin.last τ := by
      simp [Fin.ext_iff]
      omega
    simp [detTraj_of_le fA fB τ init (Nat.le_of_lt hk), init, hne]
  have htau : detTraj fA fB τ init τ = 1 := by
    have heq : (⟨τ, Nat.lt_succ_self τ⟩ : Fin (τ + 1)) = Fin.last τ := by ext; rfl
    simp [detTraj_of_le fA fB τ init (le_refl τ), init, heq]
  have hstrip :
      (detTraj fA fB τ init 0, detTraj fA fB τ init (0 + τ)) ∈ invariantStrip := by
    rw [mem_invariantStrip_iff, zero_add, hzero 0 hτ, htau]
    norm_num
  refine ⟨fun t => detTraj_period_dvd hf hτ init hinit hstrip t (Nat.zero_le t), ?_, ?_⟩
  · intro t
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 * τ + 2 ∧ t = (2 * τ + 2) * q + r :=
      ⟨t / (2 * τ + 2), t % (2 * τ + 2), Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
    have hper : detTraj fA fB τ init ((2 * τ + 2) * q + r) = detTraj fA fB τ init r := by
      induction q with
      | zero => simp
      | succ q ih =>
        have hidx : (2 * τ + 2) * (q + 1) + r = (2 * τ + 2) * q + r + (2 * τ + 2) := by ring
        rw [hidx, detTraj_period_dvd hf hτ init hinit hstrip _ (Nat.zero_le _), ih]
    rw [hper]
    by_cases hr1 : r < τ
    · rw [hzero r hr1]; norm_num
    · by_cases hr2 : r = τ
      · subst hr2; rw [htau]; norm_num
      · obtain ⟨k, rfl⟩ : ∃ k, r = k + τ + 1 := ⟨r - τ - 1, by omega⟩
        rw [detTraj_half_period_antisymm hf hτ init hinit hstrip k (Nat.zero_le k), abs_neg]
        by_cases hk : k < τ
        · rw [hzero k hk]; norm_num
        · have hkeq : k = τ := by omega
          subst hkeq; rw [htau]; norm_num
  · exact ⟨τ, by rw [htau]; norm_num⟩

theorem detTraj_unit_cycle_left {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) :
    let init : Fin (τ + 1) → ℤ := fun i => if i = Fin.last τ then -1 else 0
    (∀ t : ℕ, detTraj fA fB τ init (t + (2 * τ + 2)) = detTraj fA fB τ init t) ∧
      ((∀ t : ℕ, |detTraj fA fB τ init t| ≤ 1) ∧ ∃ t : ℕ, |detTraj fA fB τ init t| = 1) := by
  intro init
  let initR : Fin (τ + 1) → ℤ := fun i => if i = Fin.last τ then 1 else 0
  have hrel : init = fun i => -initR i := by
    ext i
    dsimp [init, initR]
    split_ifs <;> ring
  obtain ⟨hper, hle, t₀, heq⟩ := detTraj_unit_cycle_right hf hτ
  refine ⟨fun t => ?_, fun t => ?_, ⟨t₀, ?_⟩⟩
  · rw [hrel, detTraj_neg hf, detTraj_neg hf, hper t]
  · rw [hrel, detTraj_neg hf, abs_neg]
    exact hle t
  · rw [hrel, detTraj_neg hf, abs_neg]
    exact heq

private theorem one_sided_pos_descent {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    (τ : ℕ) (init : Fin (τ + 1) → ℤ) (hpos : ∀ i : Fin (τ + 1), 0 < init i) :
    let a : ℕ := (init (Fin.last τ)).toNat
    ∀ k ≤ a, detTraj fA fB τ init (τ + k) = (a : ℤ) - (k : ℤ) := by
  intro a k hk
  have ha : (a : ℤ) = init (Fin.last τ) := Int.toNat_of_nonneg (le_of_lt (hpos (Fin.last τ)))
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have heq : (⟨τ, Nat.lt_succ_self τ⟩ : Fin (τ + 1)) = Fin.last τ := by ext; rfl
      simp [detTraj_of_le fA fB τ init (le_refl τ), heq, ha]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have ihk := ih k' (by omega) (by omega)
      have hidx : τ + (k' + 1) = k' + τ + 1 := by omega
      rw [hidx, detTraj_step, show k' + τ = τ + k' by omega, ihk]
      have hxk : 0 < detTraj fA fB τ init k' := by
        by_cases hkt : k' ≤ τ
        · rw [detTraj_of_le fA fB τ init hkt]
          exact hpos _
        · obtain ⟨j, rfl⟩ : ∃ j, k' = τ + j := ⟨k' - τ, by omega⟩
          rw [ih j (by omega) (by omega)]
          omega
      rw [detStep_of_add_pos hf (by omega)]
      push_cast
      ring

private theorem one_sided_pos_analysis {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (hinit : IsValidHistory τ init)
    (hpos : ∀ i : Fin (τ + 1), 0 < init i) :
    let t₁ : ℕ := τ + (init (Fin.last τ)).toNat
    (detTraj fA fB τ init t₁, detTraj fA fB τ init (t₁ + τ)) ∈ invariantStrip ∧
      (∀ k ≤ τ, |detTraj fA fB τ init (t₁ + k)| ≤ ((τ + 1 : ℤ) / 2)) ∧
      ((∀ i : Fin (τ + 1), ((τ + 1 : ℤ) / 2) ≤ init i) →
        ∃ k ≤ τ, |detTraj fA fB τ init (t₁ + k)| = ((τ + 1 : ℤ) / 2)) := by
  intro t₁
  set a : ℕ := (init (Fin.last τ)).toNat
  have ha_pos : 1 ≤ a := by
    have h := hpos (Fin.last τ)
    omega
  have hdesc := one_sided_pos_descent hf τ init hpos
  have hx_pos : ∀ j < t₁, 1 ≤ detTraj fA fB τ init j := by
    intro j hj
    by_cases hjt : j ≤ τ
    · rw [detTraj_of_le fA fB τ init hjt]
      exact hpos _
    · obtain ⟨k, rfl⟩ : ∃ k, j = τ + k := ⟨j - τ, by omega⟩
      rw [hdesc k (by omega)]
      omega
  have hxt₁ : detTraj fA fB τ init t₁ = 0 := by
    rw [show t₁ = τ + a from rfl, hdesc a (le_refl a)]
    ring
  let z : ℕ → ℤ := fun k => -detTraj fA fB τ init (t₁ + k)
  let b : ℕ → ℤ := fun k => detTraj fA fB τ init (a + k)
  have hz_def : ∀ k, z k = -detTraj fA fB τ init (t₁ + k) := fun _ => rfl
  have hb_pos : ∀ k < τ, 1 ≤ b k := fun k hk => hx_pos (a + k) (by omega)
  have hz_step : ∀ k < τ,
      (z k < b k → z (k + 1) = z k + 1) ∧
      (z k = b k → z (k + 1) = z k) ∧
      (b k < z k → z (k + 1) = z k - 1) := by
    intro k hk
    have hidx : t₁ + (k + 1) = (a + k) + τ + 1 := by omega
    have htr : detTraj fA fB τ init (t₁ + (k + 1)) = detStep fA fB (b k) (-z k) := by
      dsimp [b, z]
      rw [hidx, detTraj_step, neg_neg, show a + k + τ = t₁ + k by omega]
    refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
    · rw [hz_def (k + 1), htr, detStep_of_add_pos hf (by linarith)]
      ring
    · rw [hz_def (k + 1), htr, detStep_of_add_zero hf (by linarith), neg_neg]
    · rw [hz_def (k + 1), htr, detStep_of_add_neg hf (by linarith)]
      ring
  have hz0 : z 0 = 0 := by simp [z, hxt₁]
  have hz1 : z 1 = 1 := by
    have hb0 : 0 < b 0 := by linarith [hb_pos 0 hτ]
    have h := (hz_step 0 hτ).1 (by linarith)
    linarith
  have hz_ge_one : ∀ k, 1 ≤ k → k ≤ τ → 1 ≤ z k := by
    intro k hk1 hkτ
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hk1 with h0 | hgt1
      · cases h0; linarith
      · have ihk := ih (by omega) (by omega)
        have hbk := hb_pos k (by omega)
        obtain ⟨h1, h2, h3⟩ := hz_step k (by omega)
        rcases lt_trichotomy (z k) (b k) with hlt | heq | hgt
        · linarith [h1 hlt]
        · linarith [h2 heq]
        · linarith [h3 hgt]
  have hz_le_k : ∀ k ≤ τ, z k ≤ (k : ℤ) := by
    intro k hk
    induction k with
    | zero => simp [hz0]
    | succ k ih =>
      have ihk := ih (by omega)
      obtain ⟨h1, h2, h3⟩ := hz_step k (by omega)
      push_cast
      rcases lt_trichotomy (z k) (b k) with hlt | heq | hgt
      · linarith [h1 hlt]
      · linarith [h2 heq]
      · linarith [h3 hgt]
  have hb_top : b (τ - 1) = 1 := by
    dsimp [b]
    rw [show a + (τ - 1) = τ + (a - 1) by omega, hdesc (a - 1) (by omega)]
    omega
  have hb_le : ∀ k < τ, b k ≤ (τ : ℤ) - (k : ℤ) := by
    intro k hk
    obtain ⟨d, hd⟩ : ∃ d, k + d = τ - 1 := ⟨τ - 1 - k, by omega⟩
    induction d generalizing k with
    | zero =>
      have hkeq : k = τ - 1 := by omega
      subst hkeq
      rw [hb_top]
      omega
    | succ d ih =>
      have ihk := ih (k + 1) (by omega) (by omega)
      have hdiff := detTraj_step_abs_le_one fA fB τ init hinit (a + k)
      have hb_diff : |b (k + 1) - b k| ≤ 1 := by
        simpa [b, Nat.add_assoc] using hdiff
      rw [abs_le] at hb_diff
      push_cast at ihk
      omega
  have hz_add_le : ∀ k ≤ τ, z k + (k : ℤ) ≤ (τ : ℤ) + 1 := by
    intro k hk
    induction k with
    | zero => simp [hz0]; omega
    | succ k ih =>
      have ihk := ih (by omega)
      have hbk := hb_le k (by omega)
      obtain ⟨h1, h2, h3⟩ := hz_step k (by omega)
      push_cast
      rcases lt_trichotomy (z k) (b k) with hlt | heq | hgt
      · linarith [h1 hlt]
      · linarith [h2 heq]
      · linarith [h3 hgt]
  have hz_tau : z τ = 1 := by
    have hge := hz_ge_one τ hτ (le_refl τ)
    have hle := hz_add_le τ (le_refl τ)
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_invariantStrip_iff, hxt₁]
    have hxt : detTraj fA fB τ init (t₁ + τ) = -1 := by
      have := hz_def τ
      omega
    rw [hxt]
    norm_num
  · intro k hk
    have h1 := hz_le_k k hk
    have h2 := hz_add_le k hk
    have hz_nonneg : 0 ≤ z k := by
      rcases Nat.eq_zero_or_pos k with rfl | hposk
      · simp [hz0]
      · linarith [hz_ge_one k hposk hk]
    have habs : |detTraj fA fB τ init (t₁ + k)| = z k := by
      rw [← abs_neg, ← hz_def k, abs_of_nonneg hz_nonneg]
    rw [habs]
    omega
  · intro hlarge
    let m : ℕ := (τ + 1) / 2
    have hm_le : m ≤ τ := by omega
    have hz_exact : ∀ j ≤ m, z j = (j : ℤ) := by
      intro j hj
      induction j with
      | zero => exact hz0
      | succ j ih =>
        have ihj := ih (by omega)
        have hbj : (j : ℤ) < b j := by
          dsimp [b]
          by_cases haj : a + j ≤ τ
          · rw [detTraj_of_le fA fB τ init haj]
            have hl := hlarge ⟨a + j, Nat.lt_succ_of_le haj⟩
            omega
          · rw [show a + j = τ + (a + j - τ) by omega, hdesc (a + j - τ) (by omega)]
            omega
        rw [(hz_step j (by omega)).1 (by omega), ihj]
        push_cast
        ring
    refine ⟨m, hm_le, ?_⟩
    have hzm := hz_exact m (le_refl m)
    have habs : |detTraj fA fB τ init (t₁ + m)| = z m := by
      rw [← abs_neg, ← hz_def m, abs_of_nonneg (by omega)]
    rw [habs, hzm]
    omega

theorem detTraj_one_sided_period_and_bound {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (hinit : IsValidHistory τ init)
    (hside : (∀ i : Fin (τ + 1), 0 < init i) ∨ (∀ i : Fin (τ + 1), init i < 0)) :
    ∃ T₀ : ℕ,
      (∀ t ≥ T₀, detTraj fA fB τ init (t + (2 * τ + 2)) = detTraj fA fB τ init t) ∧
      (∀ t ≥ T₀, |detTraj fA fB τ init t| ≤ ((τ + 1 : ℤ) / 2)) := by
  suffices hpos_case : ∀ init' : Fin (τ + 1) → ℤ, IsValidHistory τ init' →
      (∀ i, 0 < init' i) →
      ∃ T₀ : ℕ,
        (∀ t ≥ T₀, detTraj fA fB τ init' (t + (2 * τ + 2)) = detTraj fA fB τ init' t) ∧
        (∀ t ≥ T₀, |detTraj fA fB τ init' t| ≤ ((τ + 1 : ℤ) / 2)) by
    rcases hside with hpos | hneg
    · exact hpos_case init hinit hpos
    · have hinitN : IsValidHistory τ (fun i => -init i) := by
        intro i
        have hi := hinit i
        rw [show -init i.succ - -init i.castSucc = -(init i.succ - init i.castSucc) by ring,
          abs_neg]
        exact hi
      obtain ⟨T₀, hper, hbd⟩ := hpos_case (fun i => -init i) hinitN fun i => by linarith [hneg i]
      refine ⟨T₀, fun t ht => ?_, fun t ht => ?_⟩
      · have hp := hper t ht
        rw [detTraj_neg hf, detTraj_neg hf] at hp
        omega
      · have hb := hbd t ht
        rw [detTraj_neg hf, abs_neg] at hb
        exact hb
  intro init' hinit' hpos'
  obtain ⟨hstrip, hbd0, _⟩ := one_sided_pos_analysis hf hτ init' hinit' hpos'
  set T₀ : ℕ := τ + (init' (Fin.last τ)).toNat
  refine ⟨T₀, fun t ht => detTraj_period_dvd hf hτ init' hinit' hstrip t ht, fun t ht => ?_⟩
  obtain ⟨q, r, hr, htr⟩ : ∃ q r, r < 2 * τ + 2 ∧ t - T₀ = (2 * τ + 2) * q + r :=
    ⟨(t - T₀) / (2 * τ + 2), (t - T₀) % (2 * τ + 2), Nat.mod_lt _ (by omega),
      (Nat.div_add_mod _ _).symm⟩
  have ht_eq : t = T₀ + ((2 * τ + 2) * q + r) := by omega
  rw [ht_eq]
  clear htr ht_eq
  have hper : detTraj fA fB τ init' (T₀ + ((2 * τ + 2) * q + r)) =
      detTraj fA fB τ init' (T₀ + r) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hidx : T₀ + ((2 * τ + 2) * (q + 1) + r) =
          T₀ + ((2 * τ + 2) * q + r) + (2 * τ + 2) := by ring
      rw [hidx, detTraj_period_dvd hf hτ init' hinit' hstrip _ (by omega), ih]
  rw [hper]
  by_cases hrτ : r ≤ τ
  · exact hbd0 r hrτ
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + τ + 1 := ⟨r - τ - 1, by omega⟩
    have hidx : T₀ + (k + τ + 1) = (T₀ + k) + τ + 1 := by omega
    rw [hidx, detTraj_half_period_antisymm hf hτ init' hinit' hstrip (T₀ + k) (by omega), abs_neg]
    exact hbd0 k (by omega)

theorem detTraj_one_sided_cycle_amplitude {fA fB : ℤ → ℝ} (hf : IsAntiSymmetricFitness fA fB)
    {τ : ℕ} (hτ : 1 ≤ τ) (init : Fin (τ + 1) → ℤ) (hinit : IsValidHistory τ init)
    (hside : (∀ i : Fin (τ + 1), ((τ + 1 : ℤ) / 2) ≤ init i) ∨
      (∀ i : Fin (τ + 1), init i ≤ -((τ + 1 : ℤ) / 2))) :
    ∃ T₀ : ℕ,
      (∀ t ≥ T₀, detTraj fA fB τ init (t + (2 * τ + 2)) = detTraj fA fB τ init t) ∧
      (∀ t ≥ T₀, |detTraj fA fB τ init t| ≤ ((τ + 1 : ℤ) / 2)) ∧
      (∃ t ≥ T₀, |detTraj fA fB τ init t| = ((τ + 1 : ℤ) / 2)) := by
  have hm_pos : (1 : ℤ) ≤ (τ + 1 : ℤ) / 2 := by omega
  rcases hside with hpos | hneg
  · obtain ⟨T₀, hper, hbd⟩ := detTraj_one_sided_period_and_bound hf hτ init hinit
      (Or.inl fun i => lt_of_lt_of_le (by omega) (hpos i))
    obtain ⟨_, _, hex⟩ :=
      one_sided_pos_analysis hf hτ init hinit fun i => lt_of_lt_of_le (by omega) (hpos i)
    obtain ⟨k, hkτ, hkeq⟩ := hex hpos
    set t₁ : ℕ := τ + (init (Fin.last τ)).toNat
    have hper_q : ∀ n : ℕ, detTraj fA fB τ init (t₁ + k + n * (2 * τ + 2)) =
        detTraj fA fB τ init (t₁ + k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hidx : t₁ + k + (n + 1) * (2 * τ + 2) =
            t₁ + k + n * (2 * τ + 2) + (2 * τ + 2) := by ring
        have hstrip := (one_sided_pos_analysis hf hτ init hinit
          fun i => lt_of_lt_of_le (by omega) (hpos i)).1
        rw [hidx, detTraj_period_dvd hf hτ init hinit hstrip _ (by omega), ih]
    let N : ℕ := T₀ + t₁ + k
    have hge : T₀ ≤ t₁ + k + N * (2 * τ + 2) := by
      have hmul : N ≤ N * (2 * τ + 2) := Nat.le_mul_of_pos_right N (by omega)
      omega
    refine ⟨T₀, hper, hbd, t₁ + k + N * (2 * τ + 2), hge, ?_⟩
    rw [hper_q N, hkeq]
  · have hinitN : IsValidHistory τ (fun i => -init i) := by
      intro i
      have hi := hinit i
      rw [show -init i.succ - -init i.castSucc = -(init i.succ - init i.castSucc) by ring,
        abs_neg]
      exact hi
    obtain ⟨T₀, hper, hbd⟩ := detTraj_one_sided_period_and_bound hf hτ init hinit
      (Or.inr fun i => lt_of_le_of_lt (hneg i) (by omega))
    obtain ⟨_, _, hex⟩ :=
      one_sided_pos_analysis hf hτ (fun i => -init i) hinitN fun i => by linarith [hneg i]
    obtain ⟨k, hkτ, hkeq⟩ := hex fun i => by linarith [hneg i]
    set t₁ : ℕ := τ + (-init (Fin.last τ)).toNat
    have hstripN := (one_sided_pos_analysis hf hτ (fun i => -init i) hinitN
      fun i => by linarith [hneg i]).1
    have hstrip : (detTraj fA fB τ init t₁, detTraj fA fB τ init (t₁ + τ)) ∈ invariantStrip := by
      rw [mem_invariantStrip_iff] at hstripN ⊢
      rw [detTraj_neg hf, detTraj_neg hf] at hstripN
      rw [show -detTraj fA fB τ init t₁ + -detTraj fA fB τ init (t₁ + τ) =
        -(detTraj fA fB τ init t₁ + detTraj fA fB τ init (t₁ + τ)) by ring, abs_neg] at hstripN
      exact hstripN
    have hper_q : ∀ n : ℕ, detTraj fA fB τ init (t₁ + k + n * (2 * τ + 2)) =
        detTraj fA fB τ init (t₁ + k) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hidx : t₁ + k + (n + 1) * (2 * τ + 2) =
            t₁ + k + n * (2 * τ + 2) + (2 * τ + 2) := by ring
        rw [hidx, detTraj_period_dvd hf hτ init hinit hstrip _ (by omega), ih]
    let N : ℕ := T₀ + t₁ + k
    have hge : T₀ ≤ t₁ + k + N * (2 * τ + 2) := by
      have hmul : N ≤ N * (2 * τ + 2) := Nat.le_mul_of_pos_right N (by omega)
      omega
    refine ⟨T₀, hper, hbd, t₁ + k + N * (2 * τ + 2), hge, ?_⟩
    rw [detTraj_neg hf, abs_neg] at hkeq
    rw [hper_q N, hkeq]

/-! ### Formalization Note Counterexample -/

/-- Counterexample showing that the weaker conditions in paragraph 1 of *Deterministic dynamics
with time delays* (`StrictAnti fA`, `StrictMono fB`, `fA 0 = fB 0`, `fB < fA` on `(-∞, 0)`,
`fA < fB` on `(0, ∞)`) without anti-symmetry do not keep `T ∩ Ω` invariant and violate the
one-step rule `(i, j) → (k, -i)`. -/
theorem counterexample_asymmetric_not_invariant :
    let fA : ℤ → ℝ := fun x => if x ≤ 0 then -(x : ℝ) else -10 * (x : ℝ)
    let fB : ℤ → ℝ := fun x => (x : ℝ)
    let init : Fin 3 → ℤ := ![1, 0, -1]
    (StrictAnti fA ∧ StrictMono fB ∧ fA 0 = fB 0 ∧
      (∀ x < 0, fB x < fA x) ∧ (∀ x > 0, fA x < fB x)) ∧
    IsValidHistory 2 init ∧
    (detTraj fA fB 2 init 0, detTraj fA fB 2 init 2) ∈ invariantStrip ∩ phaseSpace 2 ∧
    (detTraj fA fB 2 init 1, detTraj fA fB 2 init 3) ∉ invariantStrip ∧
    detTraj fA fB 2 init 3 ≠ -detTraj fA fB 2 init 0 := by
  intro fA fB init
  have hAnti : StrictAnti fA := by
    intro a b hab
    dsimp [fA]
    have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
    · simp [ha, hb]; linarith
    · have haR : (a : ℝ) ≤ 0 := by exact_mod_cast ha
      have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (not_le.mp hb)
      simp [ha, hb]; linarith
    · omega
    · simp [ha, hb]; linarith
  have hMono : StrictMono fB := fun a b hab => (Int.cast_lt (R := ℝ)).mpr hab
  have h0 : fA 0 = fB 0 := by simp [fA, fB]
  have hneg : ∀ x < 0, fB x < fA x := by
    intro x hx
    have hxR : (x : ℝ) < 0 := by exact_mod_cast hx
    simp [fA, fB, le_of_lt hx]
    linarith
  have hpos : ∀ x > 0, fA x < fB x := by
    intro x hx
    have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    simp [fA, fB, not_le.mpr hx]
    linarith
  have hvalid : IsValidHistory 2 init := by
    intro i
    rcases i with ⟨_ | _ | k, hk⟩
    · norm_num [init]
    · norm_num [init]
    · omega
  have hx0 : detTraj fA fB 2 init 0 = 1 := by
    simp [detTraj_of_le fA fB 2 init (by omega : 0 ≤ 2), init]
  have hx1 : detTraj fA fB 2 init 1 = 0 := by
    simp [detTraj_of_le fA fB 2 init (by omega : 1 ≤ 2), init]
  have hx2 : detTraj fA fB 2 init 2 = -1 := by
    simp [detTraj_of_le fA fB 2 init (by omega : 2 ≤ 2), init]
  have hx3 : detTraj fA fB 2 init 3 = -2 := by
    have hstep := detTraj_step fA fB 2 init 0
    rw [hx0, hx2] at hstep
    have hdiff : fA 1 - fB (-1) < 0 := by simp [fA, fB]
    rw [hstep, detStep_of_neg fA fB 1 (-1) hdiff]
    norm_num
  refine ⟨⟨hAnti, hMono, h0, hneg, hpos⟩, hvalid, ?_, ?_, ?_⟩
  · simp only [Set.mem_inter_iff, mem_invariantStrip_iff, mem_phaseSpace_iff, hx0, hx2]
    norm_num
  · simp only [mem_invariantStrip_iff, hx1, hx3]
    norm_num
  · simp [hx0, hx3]

end Papers.arxiv_2104_05342
