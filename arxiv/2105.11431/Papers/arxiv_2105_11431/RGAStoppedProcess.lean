module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.RGAProcess
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopped RGA Processes, Large-$n$ Estimates, and Bounded Increments

Stopping times, shifted line-availability processes, deterministic step-rate bounds, and
one-step bounded-increment inequalities for the random greedy toroidal $n$-queens algorithm of
Luria and Simkin (`arXiv:2105.11431v2`, Section 3).

## Source correspondence

* `torus.tex`:
  - Section `` (`torus.tex:272-299,316-323`): stopping times $\tau, \tau_\ell$
    (`rgaStopTime`, `rgaLineStopTime`), shifted processes $S_\ell^+(t), S_\ell^-(t)$
    (`shiftedUpperProc`, `shiftedLowerProc`), adaptedness, and $O(1)$ increment bounds.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

open MeasureTheory Filter

/-! ### Stopping Times and Shifted Processes -/

/-- Predicate expressing that at time $t$ some unoccupied line violates
$\varepsilon(t)$. -/
def rgaBadAt {n T : ℕ} (ω : RGATraj n T) (t : ℕ) : Prop :=
  ∃ ℓ : Line n, ¬rgaLineOccupied ω t ℓ ∧
    rgaEps n t < |(rgaLineAvail ω t ℓ : ℝ) - expectedLineAvail n t|

/-- Definitional unfolding of `rgaBadAt`. -/
theorem rgaBadAt_def {n T : ℕ} (ω : RGATraj n T) (t : ℕ) :
    rgaBadAt ω t ↔
      ∃ ℓ : Line n, ¬rgaLineOccupied ω t ℓ ∧
        rgaEps n t < |(rgaLineAvail ω t ℓ : ℝ) - expectedLineAvail n t| := Iff.rfl

/-- At time $0$ for $n \ge 1$, no line violates the concentration band. -/
theorem not_rgaBadAt_zero {n T : ℕ} (hn : 1 ≤ n) (ω : RGATraj n T) : ¬rgaBadAt ω 0 := by
  rintro ⟨_, _, hgt⟩
  simp only [rgaLineAvail_zero, expectedLineAvail_zero, sub_self, abs_zero] at hgt
  linarith [rgaEps_pos_of_le_horizon hn (Nat.zero_le _)]

/-- Global stopping time $\tau$: smallest $t \le T$ with `rgaBadAt ω t`, or $T + 1$ if none. -/
noncomputable def rgaStopTime {n T : ℕ} (ω : RGATraj n T) : ℕ :=
  @dite _ (∃ t ≤ T, rgaBadAt ω t) (Classical.propDecidable _)
    (fun h => @Nat.find (fun t => t ≤ T ∧ rgaBadAt ω t) (Classical.decPred _) h) (fun _ => T + 1)

/-- Definitional unfolding of `rgaStopTime`. -/
theorem rgaStopTime_def {n T : ℕ} (ω : RGATraj n T) :
    rgaStopTime ω =
      @dite _ (∃ t ≤ T, rgaBadAt ω t) (Classical.propDecidable _)
        (fun h => @Nat.find (fun t => t ≤ T ∧ rgaBadAt ω t) (Classical.decPred _) h)
        (fun _ => T + 1) := by rw [rgaStopTime]

/-- `rgaStopTime ω` is at most $T + 1$. -/
theorem rgaStopTime_le_succ {n T : ℕ} (ω : RGATraj n T) : rgaStopTime ω ≤ T + 1 := by
  rw [rgaStopTime_def]; by_cases h : ∃ t ≤ T, rgaBadAt ω t
  · rw [dite_eq_left h]; exact Nat.le_succ_of_le (@Nat.find_spec _ (Classical.decPred _) h).1
  · rw [dite_eq_right h]

/-- Characterization of `t < rgaStopTime ω` for $t \le T$. -/
theorem lt_rgaStopTime_iff {n T : ℕ} {ω : RGATraj n T} {t : ℕ} (ht : t ≤ T) :
    t < rgaStopTime ω ↔ ∀ s ≤ t, ¬rgaBadAt ω s := by
  rw [rgaStopTime_def]; by_cases h : ∃ s ≤ T, rgaBadAt ω s
  · rw [dite_eq_left h]
    refine ⟨fun hlt s hs hbad =>
      @Nat.find_min _ (Classical.decPred _) h _ (lt_of_le_of_lt hs hlt) ⟨le_trans hs ht, hbad⟩,
      fun hno => by_contra fun hle => ?_⟩
    push Not at hle; exact hno _ hle (@Nat.find_spec _ (Classical.decPred _) h).2
  · rw [dite_eq_right h]
    exact ⟨fun _ s hs hbad => h ⟨s, le_trans hs ht, hbad⟩, fun _ => by omega⟩

/-- Characterization of `t ≤ rgaStopTime ω` for $t \le T$. -/
theorem le_rgaStopTime_iff {n T : ℕ} {ω : RGATraj n T} {t : ℕ} (ht : t ≤ T) :
    t ≤ rgaStopTime ω ↔ ∀ s < t, ¬rgaBadAt ω s := by
  rw [rgaStopTime_def]; by_cases h : ∃ s ≤ T, rgaBadAt ω s
  · rw [dite_eq_left h]
    refine ⟨fun hle s hs hbad =>
      @Nat.find_min _ (Classical.decPred _) h _ (lt_of_lt_of_le hs hle) ⟨le_trans hs.le ht, hbad⟩,
      fun hno => by_contra fun hlt => ?_⟩
    push Not at hlt; exact hno _ hlt (@Nat.find_spec _ (Classical.decPred _) h).2
  · rw [dite_eq_right h]
    exact ⟨fun _ s hs hbad => h ⟨s, le_trans hs.le ht, hbad⟩, fun _ => by omega⟩

/-- For $n \ge 1$, `rgaStopTime ω ≥ 1`. -/
theorem one_le_rgaStopTime {n T : ℕ} (hn : 1 ≤ n) (ω : RGATraj n T) : 1 ≤ rgaStopTime ω := by
  by_cases hT : 1 ≤ T
  · exact (le_rgaStopTime_iff hT).mpr fun s hs => (Nat.lt_one_iff.mp hs) ▸ not_rgaBadAt_zero hn ω
  · obtain rfl : T = 0 := by omega
    rw [rgaStopTime_def]; by_cases h : ∃ t ≤ 0, rgaBadAt ω t
    · obtain ⟨t, ht, hbad⟩ := h
      exact absurd hbad ((Nat.eq_zero_of_le_zero ht) ▸ not_rgaBadAt_zero hn ω)
    · rw [dite_eq_right h]

/-- The last time $s \le T$ at which line $\ell$ is unoccupied. -/
noncomputable def rgaLastUnoccupied {n T : ℕ} (ω : RGATraj n T) (ℓ : Line n) : ℕ :=
  ((Finset.range (T + 1)).filter fun s => ¬rgaLineOccupied ω s ℓ).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos T), not_rgaLineOccupied_zero ω ℓ⟩⟩

/-- `rgaLastUnoccupied ω ℓ ≤ T`. -/
theorem rgaLastUnoccupied_le {n T : ℕ} (ω : RGATraj n T) (ℓ : Line n) :
    rgaLastUnoccupied ω ℓ ≤ T :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)

/-- For $t \le T$, $t \le \text{rgaLastUnoccupied}\,\omega\,\ell$ iff $\ell$ is unoccupied
at $t$. -/
theorem le_rgaLastUnoccupied_iff {n T : ℕ} {ω : RGATraj n T} {ℓ : Line n} {t : ℕ} (ht : t ≤ T) :
    t ≤ rgaLastUnoccupied ω ℓ ↔ ¬rgaLineOccupied ω t ℓ :=
  ⟨fun hle hocc => (Finset.mem_filter.mp (Finset.max'_mem
      ((Finset.range (T + 1)).filter fun s => ¬rgaLineOccupied ω s ℓ) _)).2
      (rgaLineOccupied_mono hle hocc),
   fun hunocc => Finset.le_max' _ t
     (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), hunocc⟩)⟩

/-- Line-specific stopping time $\tau_\ell = \min(\tau, \text{rgaLastUnoccupied}\,\omega\,\ell)$. -/
noncomputable def rgaLineStopTime {n T : ℕ} (ω : RGATraj n T) (ℓ : Line n) : ℕ :=
  min (rgaStopTime ω) (rgaLastUnoccupied ω ℓ)

/-- Definitional unfolding of `rgaLineStopTime`. -/
theorem rgaLineStopTime_def {n T : ℕ} (ω : RGATraj n T) (ℓ : Line n) :
    rgaLineStopTime ω ℓ = min (rgaStopTime ω) (rgaLastUnoccupied ω ℓ) := by rw [rgaLineStopTime]

/-- `rgaLineStopTime ω ℓ ≤ T`. -/
theorem rgaLineStopTime_le {n T : ℕ} (ω : RGATraj n T) (ℓ : Line n) :
    rgaLineStopTime ω ℓ ≤ T := le_trans (min_le_right _ _) (rgaLastUnoccupied_le ω ℓ)

/-- For $t \le T$, $t \le \tau_\ell \iff t \le \tau \land \neg\text{rgaLineOccupied}\,\omega\,t\,
\ell$. -/
theorem le_rgaLineStopTime_iff {n T : ℕ} {ω : RGATraj n T} {ℓ : Line n} {t : ℕ} (ht : t ≤ T) :
    t ≤ rgaLineStopTime ω ℓ ↔ t ≤ rgaStopTime ω ∧ ¬rgaLineOccupied ω t ℓ := by
  rw [rgaLineStopTime_def, le_min_iff, le_rgaLastUnoccupied_iff ht]

/-- For $t < T$, $t + 1 \le \tau_\ell \iff t < \tau \land \neg\text{rgaLineOccupied}\,\omega\,
(t+1)\,\ell$. -/
theorem succ_le_rgaLineStopTime_iff {n T : ℕ} {ω : RGATraj n T} {ℓ : Line n} {t : ℕ} (ht : t < T) :
    t + 1 ≤ rgaLineStopTime ω ℓ ↔ t < rgaStopTime ω ∧ ¬rgaLineOccupied ω (t + 1) ℓ := by
  rw [le_rgaLineStopTime_iff ht, Nat.succ_le_iff]

/-- Unified signed shifted line-availability process freezing after $\tau_\ell$. -/
noncomputable def shiftedSignedProc {n T : ℕ} (sgn : ℝ) (ℓ : Line n) :
    ℕ → RGATraj n T → ℝ
  | 0, ω => sgn * ((rgaLineAvail ω 0 ℓ : ℝ) - expectedLineAvail n 0) - rgaEps n 0 / 2
  | t + 1, ω =>
      if t + 1 ≤ rgaLineStopTime ω ℓ then
        sgn * ((rgaLineAvail ω (t + 1) ℓ : ℝ) - expectedLineAvail n (t + 1)) -
          rgaEps n (t + 1) / 2
      else shiftedSignedProc sgn ℓ t ω

/-- Step equation for `shiftedSignedProc` at time `t + 1`. -/
theorem shiftedSignedProc_succ {n T : ℕ} (sgn : ℝ) (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) :
    shiftedSignedProc sgn ℓ (t + 1) ω =
      if t + 1 ≤ rgaLineStopTime ω ℓ then
        sgn * ((rgaLineAvail ω (t + 1) ℓ : ℝ) - expectedLineAvail n (t + 1)) -
          rgaEps n (t + 1) / 2
      else shiftedSignedProc sgn ℓ t ω := by rw [shiftedSignedProc]

/-- The shifted upper process $S_\ell^+(t)$ from `torus.tex:281` (using `rgaEps`), freezing after
$\tau_\ell$ (hence for all $t > T$). -/
noncomputable def shiftedUpperProc {n T : ℕ} (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) : ℝ :=
  shiftedSignedProc 1 ℓ t ω

/-- The shifted lower process $S_\ell^-(t)$ from `torus.tex:289` (using `rgaEps`), freezing after
$\tau_\ell$ (hence for all $t > T$). -/
noncomputable def shiftedLowerProc {n T : ℕ} (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) : ℝ :=
  shiftedSignedProc (-1) ℓ t ω

/-- Definitional unfolding of `shiftedUpperProc`. -/
theorem shiftedUpperProc_def {n T : ℕ} (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) :
    shiftedUpperProc ℓ t ω = shiftedSignedProc 1 ℓ t ω := by rw [shiftedUpperProc]

/-- Definitional unfolding of `shiftedLowerProc`. -/
theorem shiftedLowerProc_def {n T : ℕ} (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) :
    shiftedLowerProc ℓ t ω = shiftedSignedProc (-1) ℓ t ω := by rw [shiftedLowerProc]

@[simp] theorem shiftedUpperProc_zero {n T : ℕ} (ℓ : Line n) (ω : RGATraj n T) :
    shiftedUpperProc ℓ 0 ω = -rgaEps n 0 / 2 := by
  simp [shiftedUpperProc, shiftedSignedProc]; ring

@[simp] theorem shiftedLowerProc_zero {n T : ℕ} (ℓ : Line n) (ω : RGATraj n T) :
    shiftedLowerProc ℓ 0 ω = -rgaEps n 0 / 2 := by
  simp [shiftedLowerProc, shiftedSignedProc]; ring

/-- Recursive step equation for `shiftedUpperProc`. -/
theorem shiftedUpperProc_succ {n T : ℕ} (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) :
    shiftedUpperProc ℓ (t + 1) ω =
      if t + 1 ≤ rgaLineStopTime ω ℓ then
        (rgaLineAvail ω (t + 1) ℓ : ℝ) - expectedLineAvail n (t + 1) - rgaEps n (t + 1) / 2
      else shiftedUpperProc ℓ t ω := by simp [shiftedUpperProc, shiftedSignedProc]

/-- Recursive step equation for `shiftedLowerProc`. -/
theorem shiftedLowerProc_succ {n T : ℕ} (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) :
    shiftedLowerProc ℓ (t + 1) ω =
      if t + 1 ≤ rgaLineStopTime ω ℓ then
        expectedLineAvail n (t + 1) - (rgaLineAvail ω (t + 1) ℓ : ℝ) - rgaEps n (t + 1) / 2
      else shiftedLowerProc ℓ t ω := by
  simp only [shiftedLowerProc, shiftedSignedProc]; split_ifs <;> [ring; rfl]

/-- Explicit formula for `shiftedSignedProc` prior to stopping (`t ≤ rgaLineStopTime ω ℓ`). -/
theorem shiftedSignedProc_eq_of_le {n T : ℕ} (sgn : ℝ) (ℓ : Line n) {t : ℕ}
    {ω : RGATraj n T} (h : t ≤ rgaLineStopTime ω ℓ) :
    shiftedSignedProc sgn ℓ t ω =
      sgn * ((rgaLineAvail ω t ℓ : ℝ) - expectedLineAvail n t) - rgaEps n t / 2 := by
  cases t with | zero => rw [shiftedSignedProc] | succ t => rw [shiftedSignedProc, ite_eq_left h]

/-- When $t \le \tau_\ell$, `shiftedUpperProc ℓ t ω` equals
$S_\ell(t) - s(t) - \varepsilon(t)/2$. -/
theorem shiftedUpperProc_eq_of_le {n T : ℕ} (ℓ : Line n) {t : ℕ} {ω : RGATraj n T}
    (h : t ≤ rgaLineStopTime ω ℓ) :
    shiftedUpperProc ℓ t ω =
      (rgaLineAvail ω t ℓ : ℝ) - expectedLineAvail n t - rgaEps n t / 2 := by
  rw [shiftedUpperProc, shiftedSignedProc_eq_of_le 1 ℓ h, one_mul]

/-- When $t \le \tau_\ell$, `shiftedLowerProc ℓ t ω` equals
$s(t) - S_\ell(t) - \varepsilon(t)/2$. -/
theorem shiftedLowerProc_eq_of_le {n T : ℕ} (ℓ : Line n) {t : ℕ} {ω : RGATraj n T}
    (h : t ≤ rgaLineStopTime ω ℓ) :
    shiftedLowerProc ℓ t ω =
      expectedLineAvail n t - (rgaLineAvail ω t ℓ : ℝ) - rgaEps n t / 2 := by
  rw [shiftedLowerProc, shiftedSignedProc_eq_of_le (-1) ℓ h]; ring

/-- For $t \ge T$, `shiftedUpperProc ℓ` is frozen. -/
theorem shiftedUpperProc_succ_of_ge {n T : ℕ} (ℓ : Line n) {t : ℕ} (ht : T ≤ t)
    (ω : RGATraj n T) : shiftedUpperProc ℓ (t + 1) ω = shiftedUpperProc ℓ t ω := by
  rw [shiftedUpperProc_succ, ite_eq_right (by have := rgaLineStopTime_le ω ℓ; omega)]

/-- For $t \ge T$, `shiftedLowerProc ℓ` is frozen. -/
theorem shiftedLowerProc_succ_of_ge {n T : ℕ} (ℓ : Line n) {t : ℕ} (ht : T ≤ t)
    (ω : RGATraj n T) : shiftedLowerProc ℓ (t + 1) ω = shiftedLowerProc ℓ t ω := by
  rw [shiftedLowerProc_succ, ite_eq_right (by have := rgaLineStopTime_le ω ℓ; omega)]

/-- Prefix agreement through time $t$ implies agreement of `rgaBadAt` at all times $s \le t$. -/
theorem rgaBadAt_iff_of_prefixProj_eq {n T t s : ℕ} {ω₁ ω₂ : RGATraj n T}
    (hs : s ≤ t) (h : rgaPrefixProj t ω₁ = rgaPrefixProj t ω₂) :
    rgaBadAt ω₁ s ↔ rgaBadAt ω₂ s := by
  have hproj_s : rgaPrefixProj s ω₁ = rgaPrefixProj s ω₂ := by
    rw [rgaPrefixProj_comp_eq hs]
    exact congrArg (fun (q : RGATraj n (min t T)) (i : Fin (min s T)) =>
      q ⟨i.1, lt_of_lt_of_le i.2 (min_le_min_right T hs)⟩) h
  simp only [rgaBadAt_def, rgaLineOccupied_def, rgaLineAvail_def,
    rgaBoard_eq_of_prefixProj_eq hproj_s]

private theorem le_rgaLineStopTime_iff_of_prefixProj_eq {n T t : ℕ} {ω₁ ω₂ : RGATraj n T}
    (ℓ : Line n) (h : rgaPrefixProj t ω₁ = rgaPrefixProj t ω₂) :
    t ≤ rgaLineStopTime ω₁ ℓ ↔ t ≤ rgaLineStopTime ω₂ ℓ := by
  by_cases ht : t ≤ T
  · rw [le_rgaLineStopTime_iff ht, le_rgaLineStopTime_iff ht,
      le_rgaStopTime_iff ht, le_rgaStopTime_iff ht]
    have hocc : rgaLineOccupied ω₁ t ℓ ↔ rgaLineOccupied ω₂ t ℓ := by
      simp [rgaLineOccupied_def, rgaBoard_eq_of_prefixProj_eq h]
    have hbad : ∀ s < t, (¬rgaBadAt ω₁ s ↔ ¬rgaBadAt ω₂ s) :=
      fun s hs => not_congr (rgaBadAt_iff_of_prefixProj_eq hs.le h)
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun s hs => (hbad s hs).mp (h1 s hs), mt hocc.mpr h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun s hs => (hbad s hs).mpr (h1 s hs), mt hocc.mp h2⟩⟩
  · have := rgaLineStopTime_le ω₁ ℓ; have := rgaLineStopTime_le ω₂ ℓ; exact ⟨by omega, by omega⟩

/-- Prefix agreement through time $t$ implies agreement of `shiftedSignedProc sgn ℓ t`. -/
theorem shiftedSignedProc_eq_of_prefixProj_eq {n T : ℕ} (sgn : ℝ) (ℓ : Line n) (t : ℕ)
    {ω₁ ω₂ : RGATraj n T} (hproj : rgaPrefixProj t ω₁ = rgaPrefixProj t ω₂) :
    shiftedSignedProc sgn ℓ t ω₁ = shiftedSignedProc sgn ℓ t ω₂ := by
  induction t with
  | zero => simp [shiftedSignedProc]
  | succ t ih =>
    have hproj_t : rgaPrefixProj t ω₁ = rgaPrefixProj t ω₂ := by
      rw [rgaPrefixProj_comp_eq (Nat.le_succ t)]
      exact congrArg (fun (q : RGATraj n (min (t + 1) T)) (i : Fin (min t T)) =>
        q ⟨i.1, lt_of_lt_of_le i.2 (min_le_min_right T (Nat.le_succ t))⟩) hproj
    simp only [shiftedSignedProc, le_rgaLineStopTime_iff_of_prefixProj_eq ℓ hproj,
      rgaLineAvail_def, rgaBoard_eq_of_prefixProj_eq hproj]
    split_ifs <;> [rfl; exact ih hproj_t]

/-- `shiftedUpperProc ℓ` is strongly adapted to `rgaFiltration n T`. -/
theorem stronglyAdapted_shiftedUpperProc {n T : ℕ} (ℓ : Line n) :
    StronglyAdapted (rgaFiltration n T) (shiftedUpperProc (n := n) (T := T) ℓ) :=
  fun t => stronglyMeasurable_rgaFiltration_iff
    fun _ _ hproj => shiftedSignedProc_eq_of_prefixProj_eq 1 ℓ t hproj

/-- `shiftedLowerProc ℓ` is strongly adapted to `rgaFiltration n T`. -/
theorem stronglyAdapted_shiftedLowerProc {n T : ℕ} (ℓ : Line n) :
    StronglyAdapted (rgaFiltration n T) (shiftedLowerProc (n := n) (T := T) ℓ) :=
  fun t => stronglyMeasurable_rgaFiltration_iff
    fun _ _ hproj => shiftedSignedProc_eq_of_prefixProj_eq (-1) ℓ t hproj

/-! ### Explicit Large-$n$ Regime and Deterministic Step Estimates -/

/-- Explicit quantitative largeness condition on $n$ for bounded increments and supermartingale
drift across the entire horizon $T = \lfloor (1 - n^{-\alpha}) n \rfloor$. -/
def IsLargeRGAN (n : ℕ) : Prop :=
  1000 ≤ n ∧
    (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ (1 : ℝ) / 100 ∧
    (n : ℝ) ^ (50 * rgaAlpha - (49 : ℝ) / 100) ≤ (1 : ℝ) / 10000 ∧
    (n : ℝ) ^ (52 * rgaAlpha - (49 : ℝ) / 100) ≤ (1 : ℝ) / 10000 ∧
    (n : ℝ) ^ (53 * rgaAlpha - (49 : ℝ) / 100) ≤ (1 : ℝ) / 10000 ∧
    (n : ℝ) ^ (rgaAlpha - (1 : ℝ)) ≤ (1 : ℝ) / 10000

/-- Definitional unfolding of `IsLargeRGAN`. -/
theorem isLargeRGAN_def (n : ℕ) :
    IsLargeRGAN n ↔
      1000 ≤ n ∧
        (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ (1 : ℝ) / 100 ∧
        (n : ℝ) ^ (50 * rgaAlpha - (49 : ℝ) / 100) ≤ (1 : ℝ) / 10000 ∧
        (n : ℝ) ^ (52 * rgaAlpha - (49 : ℝ) / 100) ≤ (1 : ℝ) / 10000 ∧
        (n : ℝ) ^ (53 * rgaAlpha - (49 : ℝ) / 100) ≤ (1 : ℝ) / 10000 ∧
        (n : ℝ) ^ (rgaAlpha - (1 : ℝ)) ≤ (1 : ℝ) / 10000 := Iff.rfl

private theorem eventually_rpow_le {c ε : ℝ} (hc : c < 0) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ℝ) ^ c ≤ ε := by
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ c) atTop (nhds 0) := by
    have h1 := tendsto_rpow_neg_atTop (neg_pos.mpr hc)
    simp_rw [neg_neg] at h1; exact h1.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
  exact ⟨N, fun n hn => le_of_lt (hN n hn)⟩

/-- `IsLargeRGAN n` holds for all sufficiently large $n$. -/
theorem eventually_isLargeRGAN : ∃ N₀ : ℕ, ∀ n ≥ N₀, IsLargeRGAN n := by
  obtain ⟨N₁, hN₁⟩ := eventually_rpow_le (c := -(1 : ℝ) / 2) (ε := 1 / 100)
    (by norm_num) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_rpow_le (c := 50 * rgaAlpha - (49 : ℝ) / 100) (ε := 1 / 10000)
    (by rw [rgaAlpha_def]; norm_num) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := eventually_rpow_le (c := 52 * rgaAlpha - (49 : ℝ) / 100) (ε := 1 / 10000)
    (by rw [rgaAlpha_def]; norm_num) (by norm_num)
  obtain ⟨N₄, hN₄⟩ := eventually_rpow_le (c := 53 * rgaAlpha - (49 : ℝ) / 100) (ε := 1 / 10000)
    (by rw [rgaAlpha_def]; norm_num) (by norm_num)
  obtain ⟨N₅, hN₅⟩ := eventually_rpow_le (c := rgaAlpha - 1) (ε := 1 / 10000)
    (by rw [rgaAlpha_def]; norm_num) (by norm_num)
  exact ⟨max 1000 (max N₁ (max N₂ (max N₃ (max N₄ N₅)))), fun n hn =>
    ⟨by omega, hN₁ n (by omega), hN₂ n (by omega), hN₃ n (by omega),
      hN₄ n (by omega), hN₅ n (by omega)⟩⟩

/-- Upper bound $(n p(t))^{-1} \le 10^{-4}$ for `IsLargeRGAN n` and $t \le T$. -/
theorem inv_n_mul_p_le {n t : ℕ} (hn : IsLargeRGAN n) (ht : t ≤ rgaHorizon n) :
    ((n : ℝ) * rgaProbFrac n t)⁻¹ ≤ (1 : ℝ) / 10000 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := hn.1; omega)
  have hnp : (n : ℝ) ^ (1 - rgaAlpha) ≤ (n : ℝ) * rgaProbFrac n t := by
    calc (n : ℝ) ^ (1 - rgaAlpha) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-rgaAlpha) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
      _ ≤ (n : ℝ) * rgaProbFrac n t := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (rgaProbFrac_ge_of_le_horizon (by have := hn.1; omega) ht)
            hn_pos.le
  calc ((n : ℝ) * rgaProbFrac n t)⁻¹ ≤ ((n : ℝ) ^ (1 - rgaAlpha))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) hnp
    _ = (n : ℝ) ^ (rgaAlpha - 1) := by rw [← Real.rpow_neg hn_pos.le]; ring_nf
    _ ≤ 1 / 10000 := hn.2.2.2.2.2

/-- Upper bound $\varepsilon(t) / s(t) \le 10^{-4}$ for `IsLargeRGAN n` and
$t \le T$. -/
theorem eps_div_expected_le {n t : ℕ} (hn : IsLargeRGAN n) (ht : t ≤ rgaHorizon n) :
    rgaEps n t / expectedLineAvail n t ≤ (1 : ℝ) / 10000 := by
  have hn1 : 1 ≤ n := by have := hn.1; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp_pos := rgaProbFrac_pos_of_le_horizon hn1 ht
  have hpow : (n : ℝ) ^ ((51 : ℝ) / 100) / (n : ℝ) = (n : ℝ) ^ (-(49 : ℝ) / 100) := by
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hn_pos]; norm_num
  have h1 : (n : ℝ) ^ (-(53 * rgaAlpha)) ≤ (rgaProbFrac n t) ^ 53 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _)
      (rgaProbFrac_ge_of_le_horizon hn1 ht) 53
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at h
    rwa [show (-rgaAlpha) * ((53 : ℕ) : ℝ) = -(53 * rgaAlpha) by push_cast; ring] at h
  have hp53 : ((rgaProbFrac n t) ^ 53)⁻¹ ≤ (n : ℝ) ^ (53 * rgaAlpha) :=
    (inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) h1).trans_eq
      (by rw [← Real.rpow_neg hn_pos.le, neg_neg])
  calc rgaEps n t / expectedLineAvail n t
      = (n : ℝ) ^ (-(49 : ℝ) / 100) * ((rgaProbFrac n t) ^ 53)⁻¹ := by
        rw [rgaEps_def, expectedLineAvail_def, ← hpow]; field_simp
    _ ≤ (n : ℝ) ^ (-(49 : ℝ) / 100) * (n : ℝ) ^ (53 * rgaAlpha) :=
        mul_le_mul_of_nonneg_left hp53 (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (53 * rgaAlpha - (49 : ℝ) / 100) := by rw [← Real.rpow_add hn_pos]; ring_nf
    _ ≤ 1 / 10000 := hn.2.2.2.2.1

/-- Lower bound $20 / n \le \varepsilon(t) / (n p(t))$ for `IsLargeRGAN n` and
$t \le T$. -/
theorem twenty_div_n_le_eps_div_np {n t : ℕ} (hn : IsLargeRGAN n) (ht : t ≤ rgaHorizon n) :
    (20 : ℝ) / n ≤ rgaEps n t / ((n : ℝ) * rgaProbFrac n t) := by
  have hn1 : 1 ≤ n := by have := hn.1; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp_pos := rgaProbFrac_pos_of_le_horizon hn1 ht
  have hle := hn.2.1
  rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le,
    inv_le_comm₀ (Real.rpow_pos_of_pos hn_pos _) (by norm_num : (0 : ℝ) < 1 / 100)] at hle
  norm_num at hle
  have h1 : (20 : ℝ) ≤ (n : ℝ) ^ ((51 : ℝ) / 100) :=
    le_trans (by linarith) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num))
  have hp51 : (1 : ℝ) ≤ ((rgaProbFrac n t) ^ 51)⁻¹ :=
    (one_le_inv₀ (pow_pos hp_pos 51)).mpr (pow_le_one₀ hp_pos.le (rgaProbFrac_le_one n t))
  rw [rgaEps_def, show (n : ℝ) ^ ((51 : ℝ) / 100) * ((rgaProbFrac n t) ^ 50)⁻¹ /
      ((n : ℝ) * rgaProbFrac n t) =
      ((n : ℝ) ^ ((51 : ℝ) / 100) * ((rgaProbFrac n t) ^ 51)⁻¹) / n by field_simp]
  exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le

/-- One-step difference estimate for $s(t) = n p(t)^3$: $|s(t+1) - s(t) + 3 p(t)^2| \le 4 / n$. -/
theorem abs_expectedLineAvail_step_sub {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ rgaHorizon n) :
    |expectedLineAvail n (t + 1) - expectedLineAvail n t + 3 * (rgaProbFrac n t) ^ 2| ≤
      (4 : ℝ) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos := rgaProbFrac_pos_of_le_horizon hn ht
  have hp_le := rgaProbFrac_le_one n t
  have hdiff : rgaProbFrac n (t + 1) = rgaProbFrac n t - (1 : ℝ) / n := by
    rw [rgaProbFrac_def, rgaProbFrac_def, Nat.cast_add, Nat.cast_one]; ring
  rw [show expectedLineAvail n (t + 1) - expectedLineAvail n t + 3 * (rgaProbFrac n t) ^ 2 =
      3 * rgaProbFrac n t / n - 1 / (n : ℝ) ^ 2 by
    rw [expectedLineAvail_def, expectedLineAvail_def, hdiff]; field_simp; ring, abs_le]
  have h1 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / n :=
    div_le_div_of_nonneg_left (by norm_num) hn_pos
      (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
  have h3 : 3 * rgaProbFrac n t / n ≤ 3 / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have h2 : 0 ≤ 3 * rgaProbFrac n t / n := by positivity
  have h4 : (1 : ℝ) / n ≤ 4 / n := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
  have h34 : (3 : ℝ) / n ≤ 4 / n := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
  have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- One-step growth bounds for $\varepsilon(t)$:
$49 \varepsilon(t)/(np(t)) \le \varepsilon(t+1) -
\varepsilon(t) \le 52 \varepsilon(t)/(np(t))$. -/
theorem rgaEps_step_bounds {n t : ℕ} (hn : IsLargeRGAN n) (ht : t < rgaHorizon n) :
    49 * rgaEps n t / ((n : ℝ) * rgaProbFrac n t) ≤ rgaEps n (t + 1) - rgaEps n t ∧
      rgaEps n (t + 1) - rgaEps n t ≤ 52 * rgaEps n t / ((n : ℝ) * rgaProbFrac n t) := by
  have hn1 : 1 ≤ n := by have := hn.1; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp_pos := rgaProbFrac_pos_of_le_horizon hn1 ht.le
  have heps_pos := rgaEps_pos_of_le_horizon hn1 ht.le
  let δ : ℝ := ((n : ℝ) * rgaProbFrac n t)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (mul_pos hn_pos hp_pos)
  have hδ_le : δ ≤ (1 : ℝ) / 10000 := inv_n_mul_p_le hn ht.le
  have hnp_eq : (n : ℝ) * rgaProbFrac n t = (n : ℝ) - t := by
    rw [rgaProbFrac_def]; field_simp
  have hnm_ne : (n : ℝ) - t ≠ 0 := by
    rw [← hnp_eq]; exact (mul_pos hn_pos hp_pos).ne'
  have hp_ratio : rgaProbFrac n (t + 1) = rgaProbFrac n t * (1 - δ) := by
    dsimp [δ]
    rw [hnp_eq, rgaProbFrac_def, rgaProbFrac_def, Nat.cast_add, Nat.cast_one]
    field_simp [hn_pos.ne', hnm_ne]
    ring
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hsub : rgaEps n (t + 1) - rgaEps n t = rgaEps n t * (((1 - δ) ^ 50)⁻¹ - 1) := by
    rw [rgaEps_def, rgaEps_def, hp_ratio, mul_pow, mul_inv]; ring
  rw [hsub,
    show 49 * rgaEps n t / ((n : ℝ) * rgaProbFrac n t) = rgaEps n t * (49 * δ) by
      simp only [δ, div_eq_mul_inv]; ring,
    show 52 * rgaEps n t / ((n : ℝ) * rgaProbFrac n t) = rgaEps n t * (52 * δ) by
      simp only [δ, div_eq_mul_inv]; ring]
  have hbern_lb : 1 - 50 * δ ≤ (1 - δ) ^ 50 := by
    linarith [one_add_mul_le_pow (a := -δ) (by linarith) 50,
      show (1 + (-δ) : ℝ) ^ 50 = (1 - δ) ^ 50 by ring,
      show 1 + ((50 : ℕ) : ℝ) * (-δ) = 1 - 50 * δ by norm_num; ring]
  have hbern_ub : (1 - δ) ^ 50 ≤ 1 - 50 * δ + 1225 * δ ^ 2 := by
    have hgen : ∀ k : ℕ, (1 - δ) ^ k ≤ 1 - (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 :=
      fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          have h1 := mul_le_mul_of_nonneg_right ih h1mδ_pos.le
          have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by
            cases k with
            | zero => simp
            | succ m =>
              rw [show (↑(m + 1) : ℝ) * ((↑(m + 1) : ℝ) - 1) = ((m : ℝ) + 1) * m by
                push_cast; ring]
              positivity
          nlinarith
    simpa [show (50 : ℝ) * (50 - 1) / 2 = 1225 by norm_num] using hgen 50
  have hpow_pos : 0 < (1 - δ) ^ 50 := pow_pos h1mδ_pos 50
  have hlb : 49 * δ ≤ ((1 - δ) ^ 50)⁻¹ - 1 := by
    rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ hpow_pos]
    calc (49 * δ + 1) * (1 - δ) ^ 50 ≤ (49 * δ + 1) * (1 - 50 * δ + 1225 * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hbern_ub (by positivity)
      _ = 1 - δ - 1225 * δ ^ 2 + 60025 * δ ^ 3 := by ring
      _ ≤ 1 := by nlinarith
  have hub : ((1 - δ) ^ 50)⁻¹ - 1 ≤ 52 * δ := by
    rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hpow_pos]
    calc (1 : ℝ) ≤ 1 + 2 * δ - 2600 * δ ^ 2 := by nlinarith
      _ = (52 * δ + 1) * (1 - 50 * δ) := by ring
      _ ≤ (52 * δ + 1) * (1 - δ) ^ 50 := mul_le_mul_of_nonneg_left hbern_lb (by positivity)
  exact ⟨mul_le_mul_of_nonneg_left hlb heps_pos.le, mul_le_mul_of_nonneg_left hub heps_pos.le⟩

private theorem abs_rgaEps_step_le_one {n t : ℕ} (hn : IsLargeRGAN n) (ht : t < rgaHorizon n) :
    |rgaEps n (t + 1) - rgaEps n t| ≤ 1 := by
  have hn1 : 1 ≤ n := by have := hn.1; omega
  have hp_pos := rgaProbFrac_pos_of_le_horizon hn1 ht.le
  obtain ⟨hlb, hub⟩ := rgaEps_step_bounds hn ht
  have heps_nn : 0 ≤ rgaEps n t := (rgaEps_pos_of_le_horizon hn1 ht.le).le
  rw [abs_of_nonneg (le_trans (by positivity) hlb)]
  have h1 : rgaEps n t / ((n : ℝ) * rgaProbFrac n t) =
      (rgaEps n t / expectedLineAvail n t) * (rgaProbFrac n t) ^ 2 := by
    rw [expectedLineAvail_def]; field_simp
  have hp2 : (rgaProbFrac n t) ^ 2 ≤ 1 := by nlinarith [rgaProbFrac_le_one n t]
  have hrat := eps_div_expected_le hn ht.le
  have hrat_nn : 0 ≤ rgaEps n t / expectedLineAvail n t := by
    rw [expectedLineAvail_def]; positivity
  calc rgaEps n (t + 1) - rgaEps n t
      ≤ 52 * rgaEps n t / ((n : ℝ) * rgaProbFrac n t) := hub
    _ = 52 * ((rgaEps n t / expectedLineAvail n t) * (rgaProbFrac n t) ^ 2) := by rw [← h1]; ring
    _ ≤ 52 * ((1 / 10000) * 1) := by nlinarith
    _ ≤ 1 := by norm_num

/-! ### Combinatorial One-Step Line-Availability Analysis -/

private theorem card_line_eliminated_le_four {n : ℕ} (Q : Finset (Board n)) (q : Board n)
    (ℓ : Line n) (hqℓ : q ∉ lineSquares n ℓ) :
    availableCountOnLine Q ℓ - availableCountOnLine (insert q Q) ℓ ≤ 4 := by
  have hsub : lineSquares n ℓ ∩ availablePositions (insert q Q) ⊆
      lineSquares n ℓ ∩ availablePositions Q :=
    Finset.inter_subset_inter_left (availablePositions_antitone (Finset.subset_insert q Q))
  rw [availableCountOnLine_def, availableCountOnLine_def, ← Finset.card_sdiff_of_subset hsub]
  have hsdiff : (lineSquares n ℓ ∩ availablePositions Q) \
      (lineSquares n ℓ ∩ availablePositions (insert q Q)) ⊆
      (linesOfSquare q).biUnion fun ℓ' => lineSquares n ℓ ∩ lineSquares n ℓ' := by
    intro p hp; simp only [Finset.mem_sdiff, Finset.mem_inter, mem_availablePositions_iff,
      Finset.mem_insert] at hp
    have hshare : ShareLine p q := by
      by_contra hns; exact hp.2 ⟨hp.1.1, fun r hr => hr.elim (· ▸ hns) (hp.1.2 r)⟩
    obtain ⟨ℓ', hpℓ', hqℓ'⟩ := (shareLine_iff_exists_line p q).mp hshare
    exact Finset.mem_biUnion.mpr ⟨ℓ', mem_lineSquares_iff_mem_linesOfSquare.mp hqℓ',
      Finset.mem_inter.mpr ⟨hp.1.1, hpℓ'⟩⟩
  calc ((lineSquares n ℓ ∩ availablePositions Q) \
          (lineSquares n ℓ ∩ availablePositions (insert q Q))).card
      ≤ ((linesOfSquare q).biUnion fun ℓ' => lineSquares n ℓ ∩ lineSquares n ℓ').card :=
        Finset.card_le_card hsdiff
    _ ≤ ∑ ℓ' ∈ linesOfSquare q, (lineSquares n ℓ ∩ lineSquares n ℓ').card := Finset.card_biUnion_le
    _ ≤ ∑ ℓ' ∈ linesOfSquare q, if ℓ'.1 = ℓ.1 then 0 else
          if ℓ.1 = .row ∨ ℓ.1 = .col ∨ ℓ'.1 = .row ∨ ℓ'.1 = .col then 1 else 2 := by
        refine Finset.sum_le_sum fun ℓ' hℓ' => ?_
        have hne : ℓ ≠ ℓ' := fun h => hqℓ (mem_lineSquares_iff_mem_linesOfSquare.mpr (h ▸ hℓ'))
        split_ifs with hk hrc
        · rcases ℓ with ⟨k, i⟩; rcases ℓ' with ⟨k', i'⟩; dsimp at hk; subst hk
          rw [Finset.disjoint_iff_inter_eq_empty.mp (disjoint_lineSquares_of_kind_eq (n := n)
            (k := k') (i := i) (j := i') fun h => hne (Prod.ext rfl h)), Finset.card_empty]
        · exact card_inter_lineSquares_le_one hne (by tauto)
        · exact card_inter_lineSquares_le hne
    _ ≤ 4 := by
        rw [linesOfSquare_def, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton]
        rcases ℓ with ⟨k, i⟩; cases k <;> simp

private theorem abs_shiftedSignedProc_sub_le {n T : ℕ} {sgn : ℝ} (hsgn : |sgn| = 1)
    (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n) (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) :
    |shiftedSignedProc sgn ℓ (t + 1) ω - shiftedSignedProc sgn ℓ t ω| ≤ 8 := by
  by_cases hstop : t + 1 ≤ rgaLineStopTime ω ℓ
  · have ht_lt_T : t < T :=
      lt_of_lt_of_le (Nat.lt_succ_self t) (hstop.trans (rgaLineStopTime_le ω ℓ))
    have ht_lt_H : t < rgaHorizon n := lt_of_lt_of_le ht_lt_T hT
    have hn1 : 1 ≤ n := by have := hn.1; omega
    rw [shiftedSignedProc_eq_of_le sgn ℓ hstop,
      shiftedSignedProc_eq_of_le sgn ℓ (Nat.le_of_succ_le hstop)]
    have hocc1 := ((le_rgaLineStopTime_iff (Nat.succ_le_iff.mpr ht_lt_T)).mp hstop).2
    have hS_diff : |(rgaLineAvail ω (t + 1) ℓ : ℝ) - (rgaLineAvail ω t ℓ : ℝ)| ≤ 4 := by
      have hle : rgaLineAvail ω (t + 1) ℓ ≤ rgaLineAvail ω t ℓ := by
        rw [rgaLineAvail_def, rgaLineAvail_def]
        exact availableCountOnLine_antitone (rgaBoard_mono ω (Nat.le_succ t)) ℓ
      have hsub_le : rgaLineAvail ω t ℓ - rgaLineAvail ω (t + 1) ℓ ≤ 4 := by
        rw [rgaLineAvail_def, rgaLineAvail_def, rgaBoard_succ ω ht_lt_T]
        cases hstep : ω ⟨t, ht_lt_T⟩ with
        | none => simp
        | some q =>
          rw [Option.toFinset_some, Finset.union_comm, ← Finset.insert_eq]
          exact card_line_eliminated_le_four _ q ℓ fun hmem => hocc1
            ((rgaLineOccupied_def ω (t + 1) ℓ).mpr (Finset.not_disjoint_iff.mpr
              ⟨q, hmem, by rw [rgaBoard_succ ω ht_lt_T, hstep]; simp⟩))
      have hsub' : (rgaLineAvail ω t ℓ : ℝ) - (rgaLineAvail ω (t + 1) ℓ : ℝ) ≤ 4 := by
        rw [← Nat.cast_sub hle]; exact_mod_cast hsub_le
      have hle' : (rgaLineAvail ω (t + 1) ℓ : ℝ) ≤ (rgaLineAvail ω t ℓ : ℝ) := by exact_mod_cast hle
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hs_diff : |expectedLineAvail n (t + 1) - expectedLineAvail n t| ≤ 3 + 4 / (n : ℝ) := by
      have h1 := abs_expectedLineAvail_step_sub hn1 ht_lt_H.le
      have hp_pos := rgaProbFrac_pos_of_le_horizon hn1 ht_lt_H.le
      have hp2 : (rgaProbFrac n t) ^ 2 ≤ 1 := by nlinarith [rgaProbFrac_le_one n t]
      rw [abs_le] at h1 ⊢; exact ⟨by nlinarith, by nlinarith⟩
    have heps_diff := abs_rgaEps_step_le_one hn ht_lt_H
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h4n : (4 : ℝ) / n ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr
      (by linarith [show (1000 : ℝ) ≤ n by exact_mod_cast hn.1])
    rw [show (sgn * ((rgaLineAvail ω (t + 1) ℓ : ℝ) - expectedLineAvail n (t + 1)) -
          rgaEps n (t + 1) / 2) -
        (sgn * ((rgaLineAvail ω t ℓ : ℝ) - expectedLineAvail n t) - rgaEps n t / 2) =
        sgn * (((rgaLineAvail ω (t + 1) ℓ : ℝ) - (rgaLineAvail ω t ℓ : ℝ)) -
          (expectedLineAvail n (t + 1) - expectedLineAvail n t)) -
        (rgaEps n (t + 1) - rgaEps n t) / 2 by ring]
    calc |sgn * (((rgaLineAvail ω (t + 1) ℓ : ℝ) - (rgaLineAvail ω t ℓ : ℝ)) -
            (expectedLineAvail n (t + 1) - expectedLineAvail n t)) -
          (rgaEps n (t + 1) - rgaEps n t) / 2|
        ≤ |sgn * (((rgaLineAvail ω (t + 1) ℓ : ℝ) - (rgaLineAvail ω t ℓ : ℝ)) -
            (expectedLineAvail n (t + 1) - expectedLineAvail n t))| +
          |(rgaEps n (t + 1) - rgaEps n t) / 2| := abs_sub _ _
      _ = |(rgaLineAvail ω (t + 1) ℓ : ℝ) - (rgaLineAvail ω t ℓ : ℝ) -
            (expectedLineAvail n (t + 1) - expectedLineAvail n t)| +
          |rgaEps n (t + 1) - rgaEps n t| / 2 := by
          rw [abs_mul, hsgn, one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |(rgaLineAvail ω (t + 1) ℓ : ℝ) - (rgaLineAvail ω t ℓ : ℝ)| +
            |expectedLineAvail n (t + 1) - expectedLineAvail n t| +
            |rgaEps n (t + 1) - rgaEps n t| / 2 := by gcongr; exact abs_sub _ _
      _ ≤ 8 := by linarith
  · rw [shiftedSignedProc_succ, ite_eq_right hstop, sub_self, abs_zero]; norm_num

/-- Bounded one-step increment of `shiftedUpperProc`: $|S_\ell^+(t+1) - S_\ell^+(t)| \le 8$. -/
theorem abs_shiftedUpperProc_sub_le {n T : ℕ} (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n)
    (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) :
    |shiftedUpperProc ℓ (t + 1) ω - shiftedUpperProc ℓ t ω| ≤ 8 :=
  abs_shiftedSignedProc_sub_le (by norm_num) hn hT ℓ t ω

/-- Bounded one-step increment of `shiftedLowerProc`: $|S_\ell^-(t+1) - S_\ell^-(t)| \le 8$. -/
theorem abs_shiftedLowerProc_sub_le {n T : ℕ} (hn : IsLargeRGAN n) (hT : T ≤ rgaHorizon n)
    (ℓ : Line n) (t : ℕ) (ω : RGATraj n T) :
    |shiftedLowerProc ℓ (t + 1) ω - shiftedLowerProc ℓ t ω| ≤ 8 :=
  abs_shiftedSignedProc_sub_le (by norm_num) hn hT ℓ t ω

end Papers.arxiv_2105_11431
