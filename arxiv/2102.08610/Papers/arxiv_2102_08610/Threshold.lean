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

public import «Papers».arxiv_2102_08610.Laxity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar Interval Projection and Boundary-Sum Laxity Threshold

This module formalizes the scalar interval projection $[x]_0^c$, per-step active charging caps, the
valley-filling threshold charging rate formula, existence of a boundary-sum laxity threshold $L(t)$
via the intermediate value theorem, and uniqueness of the resulting rate vector under standard Lean
axioms, following Section II-C of Niangjun Chen, Christian Kurniawan, Yorie Nakahira, Lijun Chen,
and Steven H. Low, *Smoothed Least-Laxity-First Algorithm for EV Charging* (`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».clampRate`: scalar interval projection $[x]_0^c$.
* `Papers.«arxiv-2102.08610».Instance.stepCap`,
  `Papers.«arxiv-2102.08610».Instance.thresholdRate`,
  `Papers.«arxiv-2102.08610».Instance.thresholdSum`,
  `Papers.«arxiv-2102.08610».Instance.targetPower`: threshold charging rate and active power sum.
* `Papers.«arxiv-2102.08610».Instance.exists_threshold`,
  `Papers.«arxiv-2102.08610».Instance.thresholdRate_unique`,
  `Papers.«arxiv-2102.08610».Instance.sLLFThreshold`: existence, rate uniqueness, and canonical
  threshold selection.

## Source correspondence

* `\label{eq:threshold}`, `\label{eq:threshold2}`: `clampRate`, `Instance.stepCap`,
  `Instance.thresholdRate`, `Instance.thresholdSum`, `Instance.targetPower`,
  `Instance.exists_threshold`, `Instance.thresholdRate_unique`, `Instance.sLLFThreshold`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2102_08610

section ClampRate

/-- Scalar projection $[x]_0^c = \max(0, \min(c, x))$ onto $[0, c]$ for $0 \le c$. -/
def clampRate (c x : ℝ) : ℝ :=
  max 0 (min c x)

theorem clampRate_def (c x : ℝ) : clampRate c x = max 0 (min c x) := by
  rfl

/-- `clampRate c x` is always non-negative. -/
theorem clampRate_nonneg (c x : ℝ) : 0 ≤ clampRate c x :=
  le_max_left 0 (min c x)

/-- When $0 \le c$, `clampRate c x` never exceeds the upper cap $c$. -/
theorem clampRate_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : clampRate c x ≤ c :=
  max_le hc (min_le_left c x)

/-- When $c \le 0$, `clampRate c x` vanishes. -/
theorem clampRate_of_nonpos {c : ℝ} (hc : c ≤ 0) (x : ℝ) : clampRate c x = 0 :=
  max_eq_left (le_trans (min_le_left c x) hc)

@[simp]
theorem clampRate_zero_left (x : ℝ) : clampRate 0 x = 0 :=
  clampRate_of_nonpos le_rfl x

/-- When $x \le 0$, `clampRate c x` vanishes. -/
theorem clampRate_of_le_zero (c : ℝ) {x : ℝ} (hx : x ≤ 0) : clampRate c x = 0 :=
  max_eq_left (le_trans (min_le_right c x) hx)

/-- When $0 \le c \le x$, `clampRate c x` saturates at the upper cap $c$. -/
theorem clampRate_of_ge {c x : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) : clampRate c x = c := by
  rw [clampRate_def, min_eq_left hx, max_eq_right hc]

/-- On $[0, c]$, `clampRate c` is the identity. -/
theorem clampRate_eq_self {c x : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) : clampRate c x = x := by
  rw [clampRate_def, min_eq_right hxc, max_eq_right hx0]

/-- `clampRate c` is monotone in its second argument. -/
theorem clampRate_mono (c : ℝ) : Monotone (clampRate c) :=
  fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_left c hxy)

/-- `clampRate c` is continuous in its second argument. -/
private theorem continuous_clampRate (c : ℝ) : Continuous (clampRate c) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- If `0 < clampRate c x`, then `clampRate c x ≤ x`. -/
theorem clampRate_le_self_of_pos {c x : ℝ} (hpos : 0 < clampRate c x) : clampRate c x ≤ x := by
  have hx : 0 < x := by
    by_contra hxle
    linarith [clampRate_of_le_zero c (not_lt.mp hxle)]
  have hc : 0 < c := by
    by_contra hcle
    linarith [clampRate_of_nonpos (not_lt.mp hcle) x]
  rw [clampRate_def, max_eq_right (le_min hc.le hx.le)]
  exact min_le_right c x

/-- If `clampRate c x < c`, then `x ≤ clampRate c x`. -/
theorem le_clampRate_of_lt_cap {c x : ℝ} (hlt : clampRate c x < c) : x ≤ clampRate c x := by
  have hc : 0 < c := lt_of_le_of_lt (clampRate_nonneg c x) hlt
  have hxc : x < c := by
    by_contra hge
    linarith [clampRate_of_ge hc.le (not_lt.mp hge)]
  rw [clampRate_def, min_eq_right hxc.le]
  exact le_max_right 0 x

end ClampRate

namespace Instance

section Threshold

variable {V : Type*}

/-- Non-negative per-step charging cap $\min(\bar{r}_i, \max(e_i(t), 0))$ of EV $i$. -/
def stepCap (I : Instance V) (remE : V → ℝ) (i : V) : ℝ :=
  min (I.rBar i) (max (remE i) 0)

theorem stepCap_def (I : Instance V) (remE : V → ℝ) (i : V) :
    I.stepCap remE i = min (I.rBar i) (max (remE i) 0) := by
  rfl

/-- `stepCap` equals $\min(\bar{r}_i, e_i(t))$ whenever $0 \le e_i(t)$. -/
theorem stepCap_of_nonneg (I : Instance V) {remE : V → ℝ} {i : V} (h : 0 ≤ remE i) :
    I.stepCap remE i = min (I.rBar i) (remE i) := by
  rw [stepCap_def, max_eq_left h]

/-- `stepCap` is non-negative. -/
theorem stepCap_nonneg (I : Instance V) (remE : V → ℝ) (i : V) : 0 ≤ I.stepCap remE i :=
  le_min (I.rBar_nonneg i) (le_max_right (remE i) 0)

/-- `stepCap` never exceeds $\bar{r}_i$. -/
theorem stepCap_le_rBar (I : Instance V) (remE : V → ℝ) (i : V) :
    I.stepCap remE i ≤ I.rBar i :=
  min_le_left _ _

/-- When $0 \le e_i(t)$, `stepCap` never exceeds $e_i(t)$. -/
theorem stepCap_le_remE_of_nonneg (I : Instance V) {remE : V → ℝ} {i : V} (h : 0 ≤ remE i) :
    I.stepCap remE i ≤ remE i := by
  rw [I.stepCap_of_nonneg h]
  exact min_le_right _ _

/-- Threshold charging rate $r_i^*(t) = [\bar{r}_i(L - \ell_i(t) + 1)]_0^{c_i}$ for active EVs at
time $t$, and $0$ for inactive EVs. -/
noncomputable def thresholdRate (I : Instance V) (remE : V → ℝ) (t : ℕ) (L : ℝ) (i : V) : ℝ :=
  if I.a i ≤ t ∧ t < I.d i then
    clampRate (I.stepCap remE i) (I.rBar i * (L - I.laxityOfRem remE t i + 1))
  else 0

theorem thresholdRate_def (I : Instance V) (remE : V → ℝ) (t : ℕ) (L : ℝ) (i : V) :
    I.thresholdRate remE t L i =
      if I.a i ≤ t ∧ t < I.d i then
        clampRate (I.stepCap remE i) (I.rBar i * (L - I.laxityOfRem remE t i + 1))
      else 0 := by
  rfl

theorem thresholdRate_of_active (I : Instance V) (remE : V → ℝ) {t : ℕ} (L : ℝ) {i : V}
    (h : I.a i ≤ t ∧ t < I.d i) :
    I.thresholdRate remE t L i =
      clampRate (I.stepCap remE i) (I.rBar i * (L - I.laxityOfRem remE t i + 1)) :=
  ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)

theorem thresholdRate_of_inactive (I : Instance V) (remE : V → ℝ) {t : ℕ} (L : ℝ) {i : V}
    (h : ¬(I.a i ≤ t ∧ t < I.d i)) :
    I.thresholdRate remE t L i = 0 :=
  ite_eq_right_iff.mpr (fun ha ↦ absurd ha h)

theorem thresholdRate_nonneg (I : Instance V) (remE : V → ℝ) (t : ℕ) (L : ℝ) (i : V) :
    0 ≤ I.thresholdRate remE t L i := by
  rw [thresholdRate_def]
  split_ifs
  · exact clampRate_nonneg _ _
  · exact le_rfl

theorem thresholdRate_le_stepCap (I : Instance V) (remE : V → ℝ) (t : ℕ) (L : ℝ) (i : V) :
    I.thresholdRate remE t L i ≤ I.stepCap remE i := by
  rw [thresholdRate_def]
  split_ifs
  · exact clampRate_le (I.stepCap_nonneg remE i) _
  · exact I.stepCap_nonneg remE i

theorem thresholdRate_le_rBar (I : Instance V) (remE : V → ℝ) (t : ℕ) (L : ℝ) (i : V) :
    I.thresholdRate remE t L i ≤ I.rBar i :=
  le_trans (I.thresholdRate_le_stepCap remE t L i) (I.stepCap_le_rBar remE i)

theorem thresholdRate_mono (I : Instance V) (remE : V → ℝ) (t : ℕ) (i : V) :
    Monotone (fun L ↦ I.thresholdRate remE t L i) := by
  intro L₁ L₂ hL
  dsimp only
  rw [thresholdRate_def, thresholdRate_def]
  split_ifs
  · refine clampRate_mono _ ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (I.rBar_nonneg i)
  · exact le_rfl

/-- Total active charging power $\sum_{i \in \mathscr{V}_t} r_i^*(t)$ as a function of the laxity
threshold $L$. -/
noncomputable def thresholdSum [Fintype V] (I : Instance V) (remE : V → ℝ) (t : ℕ)
    (L : ℝ) : ℝ :=
  ∑ i ∈ I.activeEVs t, I.thresholdRate remE t L i

theorem thresholdSum_def [Fintype V] (I : Instance V) (remE : V → ℝ) (t : ℕ) (L : ℝ) :
    I.thresholdSum remE t L = ∑ i ∈ I.activeEVs t, I.thresholdRate remE t L i := by
  rfl

theorem thresholdSum_eq_sum_univ [Fintype V] (I : Instance V) (remE : V → ℝ) (t : ℕ) (L : ℝ) :
    I.thresholdSum remE t L = ∑ i : V, I.thresholdRate remE t L i := by
  rw [thresholdSum_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_activeEVs_iff] at hi
  exact I.thresholdRate_of_inactive remE L hi

/-- Boundary target power $\min(P(t), \sum_{i \in \mathscr{V}_t} c_i)$ for the threshold equation
at time $t$. -/
noncomputable def targetPower [Fintype V] (I : Instance V) (remE : V → ℝ) (t : ℕ) : ℝ :=
  min (I.P t) (∑ i ∈ I.activeEVs t, I.stepCap remE i)

theorem targetPower_def [Fintype V] (I : Instance V) (remE : V → ℝ) (t : ℕ) :
    I.targetPower remE t = min (I.P t) (∑ i ∈ I.activeEVs t, I.stepCap remE i) := by
  rfl

/-- Continuity of `thresholdRate` in the threshold parameter $L$. -/
private theorem continuous_thresholdRate (I : Instance V) (remE : V → ℝ) (t : ℕ) (i : V) :
    Continuous (fun L ↦ I.thresholdRate remE t L i) := by
  by_cases hact : I.a i ≤ t ∧ t < I.d i
  · have heq : (fun L ↦ I.thresholdRate remE t L i) =
        fun L ↦ clampRate (I.stepCap remE i)
          (I.rBar i * (L - I.laxityOfRem remE t i + 1)) := by
      ext L
      exact I.thresholdRate_of_active remE L hact
    rw [heq]
    exact (continuous_clampRate _).comp
      (continuous_const.mul ((continuous_id.sub continuous_const).add continuous_const))
  · have heq : (fun L ↦ I.thresholdRate remE t L i) = fun _ ↦ 0 := by
      ext L
      exact I.thresholdRate_of_inactive remE L hact
    rw [heq]
    exact continuous_const

/-- Existence of a threshold $L \in \mathbb{R}$ solving the boundary equation
$\sum_{i \in \mathscr{V}_t} [\bar{r}_i(L - \ell_i(t) + 1)]_0^{c_i} =
\min(P(t), \sum_{i \in \mathscr{V}_t} c_i)$. -/
theorem exists_threshold [Fintype V] (I : Instance V) (remE : V → ℝ) (t : ℕ) :
    ∃ L : ℝ, I.thresholdSum remE t L = I.targetPower remE t := by
  by_cases hne : (I.activeEVs t).Nonempty
  · let Llo : ℝ := (I.activeEVs t).inf' hne (fun i ↦ I.laxityOfRem remE t i - 1)
    let Lhi : ℝ := (I.activeEVs t).sup' hne (fun i ↦ I.laxityOfRem remE t i)
    have hle : Llo ≤ Lhi := by
      rcases hne with ⟨i₀, hi₀⟩
      have h₁ : Llo ≤ I.laxityOfRem remE t i₀ - 1 := Finset.inf'_le _ hi₀
      have h₂ : I.laxityOfRem remE t i₀ ≤ Lhi :=
        Finset.le_sup' (fun i ↦ I.laxityOfRem remE t i) hi₀
      linarith
    have hsum_lo : I.thresholdSum remE t Llo = 0 := by
      rw [thresholdSum_def]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [I.thresholdRate_of_active remE Llo (mem_activeEVs_iff.mp hi)]
      refine clampRate_of_le_zero _ ?_
      have hli : Llo ≤ I.laxityOfRem remE t i - 1 := Finset.inf'_le _ hi
      exact mul_nonpos_of_nonneg_of_nonpos (I.rBar_nonneg i) (by linarith)
    have hsum_hi : I.thresholdSum remE t Lhi = ∑ i ∈ I.activeEVs t, I.stepCap remE i := by
      rw [thresholdSum_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [I.thresholdRate_of_active remE Lhi (mem_activeEVs_iff.mp hi)]
      refine clampRate_of_ge (I.stepCap_nonneg remE i) ?_
      have hli : I.laxityOfRem remE t i ≤ Lhi :=
        Finset.le_sup' (fun j ↦ I.laxityOfRem remE t j) hi
      have h1 : 1 ≤ Lhi - I.laxityOfRem remE t i + 1 := by linarith
      calc
        I.stepCap remE i ≤ I.rBar i := I.stepCap_le_rBar remE i
        _ = I.rBar i * 1 := (mul_one _).symm
        _ ≤ I.rBar i * (Lhi - I.laxityOfRem remE t i + 1) :=
            mul_le_mul_of_nonneg_left h1 (I.rBar_nonneg i)
    have hcont : Continuous (I.thresholdSum remE t) := by
      classical
      rw [show I.thresholdSum remE t =
          fun L ↦ ∑ i ∈ I.activeEVs t, I.thresholdRate remE t L i from
        funext (I.thresholdSum_def remE t)]
      refine Finset.induction_on (I.activeEVs t) ?_ fun i s hi ih ↦ ?_
      · simp only [Finset.sum_empty]
        exact continuous_const
      · have heq : (fun L ↦ ∑ x ∈ insert i s, I.thresholdRate remE t L x) =
            fun L ↦ I.thresholdRate remE t L i + ∑ x ∈ s, I.thresholdRate remE t L x := by
          ext L
          exact Finset.sum_insert hi
        rw [heq]
        exact (I.continuous_thresholdRate remE t i).add ih
    have htgt_nonneg : 0 ≤ I.targetPower remE t := by
      rw [targetPower_def]
      exact le_min (I.P_nonneg t) (Finset.sum_nonneg fun i _ ↦ I.stepCap_nonneg remE i)
    have htgt_le : I.targetPower remE t ≤ ∑ i ∈ I.activeEVs t, I.stepCap remE i :=
      min_le_right _ _
    have hmem : I.targetPower remE t ∈
        Set.Icc (I.thresholdSum remE t Llo) (I.thresholdSum remE t Lhi) := by
      rw [hsum_lo, hsum_hi]
      exact ⟨htgt_nonneg, htgt_le⟩
    rcases intermediate_value_Icc hle hcont.continuousOn hmem with ⟨L, _, hL⟩
    exact ⟨L, hL⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ?_⟩
    simp [thresholdSum_def, targetPower_def, hne, I.P_nonneg t]

/-- Rate uniqueness: any two thresholds $L_1, L_2$ achieving the same total active power induce
identical charging rates for all EVs. -/
theorem thresholdRate_unique [Fintype V] (I : Instance V) (remE : V → ℝ) (t : ℕ)
    {L₁ L₂ : ℝ} (hsum : I.thresholdSum remE t L₁ = I.thresholdSum remE t L₂) (i : V) :
    I.thresholdRate remE t L₁ i = I.thresholdRate remE t L₂ i := by
  by_cases hi : i ∈ I.activeEVs t
  · rcases le_total L₁ L₂ with hle | hge
    · have hpoint : ∀ j ∈ I.activeEVs t,
          I.thresholdRate remE t L₁ j ≤ I.thresholdRate remE t L₂ j :=
        fun j _ ↦ I.thresholdRate_mono remE t j hle
      exact (Finset.sum_eq_sum_iff_of_le hpoint).mp hsum i hi
    · have hpoint : ∀ j ∈ I.activeEVs t,
          I.thresholdRate remE t L₂ j ≤ I.thresholdRate remE t L₁ j :=
        fun j _ ↦ I.thresholdRate_mono remE t j hge
      exact ((Finset.sum_eq_sum_iff_of_le hpoint).mp hsum.symm i hi).symm
  · rw [mem_activeEVs_iff] at hi
    rw [I.thresholdRate_of_inactive remE L₁ hi, I.thresholdRate_of_inactive remE L₂ hi]

/-- Canonical laxity threshold $L(t)$ selected for `(I, remE, t)`. -/
noncomputable def sLLFThreshold [Fintype V] (I : Instance V) (remE : V → ℝ) (t : ℕ) : ℝ :=
  Classical.choose (I.exists_threshold remE t)

theorem sLLFThreshold_spec [Fintype V] (I : Instance V) (remE : V → ℝ) (t : ℕ) :
    I.thresholdSum remE t (I.sLLFThreshold remE t) = I.targetPower remE t :=
  Classical.choose_spec (I.exists_threshold remE t)

end Threshold

end Instance

end Papers.arxiv_2102_08610
