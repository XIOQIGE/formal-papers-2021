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

public import «Papers».arxiv_2102_08610.Infeasibility
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Rate Augmentation Achievability for sLLF

This module formalizes the achievable power-rate augmentation ratio and proof of Theorem 2
under standard Lean axioms, following Section III-A-2 and Appendix C of Niangjun Chen, Christian
Kurniawan, Yorie Nakahira, Lijun Chen, and Steven H. Low, *Smoothed Least-Laxity-First Algorithm
for EV Charging* (`arXiv:2102.08610v1`).

## Main declarations

* `Papers.«arxiv-2102.08610».thm2EVTerm`,
  `Papers.«arxiv-2102.08610».thm2EVTerm_eq_sup_div_sub_sup`,
  `Papers.«arxiv-2102.08610».thm2Epsilon`: per-EV and instance-level Theorem 2 power-rate
  augmentation formulas.
* `Papers.«arxiv-2102.08610».thm_achievable_rate`: Theorem 2 establishing that `sLLF` is
  `thm2Epsilon I`-power+rate feasible on any offline-feasible instance with `0 < I.PMin` and
  `0 ≤ thm2Epsilon I`.
* `Papers.«arxiv-2102.08610».thm_achievable_rate_of_exists_rBar_le`,
  `Papers.«arxiv-2102.08610».thm_achievable_rate_nonneg`: specializations replacing `0 ≤ ε` with
  `∃ i, ∃ τ ∈ [a_i, d_i], \bar{r}_i \le P(τ)` and `max (thm2Epsilon I) 0`.
* `Papers.«arxiv-2102.08610».thm2WitnessInstance`,
  `Papers.«arxiv-2102.08610».thm2_nonvacuous_witness`: non-vacuity witness satisfying all
  Theorem 2 hypotheses with heterogeneous arrivals, peak rates, and time-varying station power.

## Source correspondence

* `\label{thm:achievable_rate}`: `thm2EVTerm`, `thm2EVTerm_eq_sup_div_sub_sup`, `thm2Epsilon`,
  `thm_achievable_rate`, `thm_achievable_rate_of_exists_rBar_le`, `thm_achievable_rate_nonneg`.
* `\label{apdxS:proof of th 2}`, `\label{eq:S_tot}`–`\label{eq:rate_eq2}`:
  `isPowerRateFeasibleOn_of_thm2Epsilon_le` and `thm_achievable_rate`.

## Formalization notes

* In `\label{thm:achievable_rate}`, the printed statement omits the positive-power assumption
  $0 < P_{\min}$ (preventing division by zero in $P(\tau_1)/P(\tau_2)$ and $\bar{r}_i/P(\tau)$) and
  the non-negativity guard $0 \le \epsilon$, which can fail when $\bar{r}_i > \min_\tau P(\tau)$ for
  all $i$ (`erratum_thm2_requires_PMin_pos_and_eps_nonneg` in `Errata.lean` and
  `README.md#formalization-notes`).
  `thm_achievable_rate` enforces $0 < P_{\min}$ and $0 \le \epsilon$, while
  `thm_achievable_rate_nonneg` establishes unconditional $\max(\epsilon, 0)$-power+rate feasibility.
-/

public section

namespace Papers.arxiv_2102_08610

section Theorem2Formula

/-- Per-vehicle Theorem 2 power-rate augmentation term
$\max_{\tau \in [a_i, d_i]} P(\tau) / \min_{\tau \in [a_i, d_i]} P(\tau) -
\bar{r}_i / \min_{\tau \in [a_i, d_i]} P(\tau)$. -/
noncomputable def thm2EVTerm {V : Type*} (I : Instance V) (i : V) : ℝ :=
  (Finset.Icc (I.a i) (I.d i)).sup' ⟨I.a i, Finset.left_mem_Icc.mpr (I.a_lt_d i).le⟩ I.P /
    (Finset.Icc (I.a i) (I.d i)).inf' ⟨I.a i, Finset.left_mem_Icc.mpr (I.a_lt_d i).le⟩ I.P -
  I.rBar i /
    (Finset.Icc (I.a i) (I.d i)).inf' ⟨I.a i, Finset.left_mem_Icc.mpr (I.a_lt_d i).le⟩ I.P

theorem thm2EVTerm_def {V : Type*} (I : Instance V) (i : V) :
    let Ii := Finset.Icc (I.a i) (I.d i)
    let hne : Ii.Nonempty := ⟨I.a i, Finset.left_mem_Icc.mpr (I.a_lt_d i).le⟩
    thm2EVTerm I i = Ii.sup' hne I.P / Ii.inf' hne I.P - I.rBar i / Ii.inf' hne I.P := by
  rfl

/-- Equivalence between `thm2EVTerm` and the double-maximum expression
$\max_{\tau_1, \tau_2 \in [a_i, d_i]} P(\tau_1) / P(\tau_2) -
\max_{\tau \in [a_i, d_i]} \bar{r}_i / P(\tau)$ from Theorem 2 when $0 < P_{\min}$. -/
theorem thm2EVTerm_eq_sup_div_sub_sup {V : Type*} (I : Instance V) (i : V)
    (hPMin : 0 < I.PMin) :
    let Ii := Finset.Icc (I.a i) (I.d i)
    let hne : Ii.Nonempty := ⟨I.a i, Finset.left_mem_Icc.mpr (I.a_lt_d i).le⟩
    thm2EVTerm I i =
      (Ii ×ˢ Ii).sup' (hne.product hne) (fun τ ↦ I.P τ.1 / I.P τ.2) -
        Ii.sup' hne (fun τ ↦ I.rBar i / I.P τ) := by
  intro Ii hne
  let pMax := Ii.sup' hne I.P
  let pMin := Ii.inf' hne I.P
  have hpMin_pos : 0 < pMin :=
    lt_of_lt_of_le hPMin (Finset.le_inf' hne I.P fun τ _ ↦ I.PMin_le τ)
  have hpMax_nn : 0 ≤ pMax :=
    le_trans (I.P_nonneg (I.a i))
      (Finset.le_sup' I.P (Finset.left_mem_Icc.mpr (I.a_lt_d i).le))
  have h1 : (Ii ×ˢ Ii).sup' (hne.product hne) (fun τ ↦ I.P τ.1 / I.P τ.2) = pMax / pMin := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (hne.product hne) _ fun τ hτ ↦ ?_
      rw [Finset.mem_product] at hτ
      have hτ1 : I.P τ.1 ≤ pMax := Finset.le_sup' I.P hτ.1
      have hτ2 : pMin ≤ I.P τ.2 := Finset.inf'_le I.P hτ.2
      have hp2_pos : 0 < I.P τ.2 := lt_of_lt_of_le hpMin_pos hτ2
      exact le_trans (div_le_div_of_nonneg_right hτ1 hp2_pos.le)
        (div_le_div_of_nonneg_left hpMax_nn hpMin_pos hτ2)
    · obtain ⟨τ₁, hτ₁, hmax⟩ := Finset.exists_mem_eq_sup' hne I.P
      obtain ⟨τ₂, hτ₂, hmin⟩ := Finset.exists_mem_eq_inf' hne I.P
      have hmem : (τ₁, τ₂) ∈ Ii ×ˢ Ii := Finset.mem_product.mpr ⟨hτ₁, hτ₂⟩
      calc
        pMax / pMin = I.P τ₁ / I.P τ₂ := by dsimp [pMax, pMin]; rw [hmax, hmin]
        _ ≤ (Ii ×ˢ Ii).sup' (hne.product hne) (fun τ ↦ I.P τ.1 / I.P τ.2) :=
          Finset.le_sup' (fun τ : ℕ × ℕ ↦ I.P τ.1 / I.P τ.2) hmem
  have h2 : Ii.sup' hne (fun τ ↦ I.rBar i / I.P τ) = I.rBar i / pMin := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne _ fun τ hτ ↦ ?_
      have hτ_ge : pMin ≤ I.P τ := Finset.inf'_le I.P hτ
      exact div_le_div_of_nonneg_left (I.rBar_nonneg i) hpMin_pos hτ_ge
    · obtain ⟨τ₂, hτ₂, hmin⟩ := Finset.exists_mem_eq_inf' hne I.P
      calc
        I.rBar i / pMin = I.rBar i / I.P τ₂ := by dsimp [pMin]; rw [hmin]
        _ ≤ Ii.sup' hne (fun τ ↦ I.rBar i / I.P τ) :=
          Finset.le_sup' (fun τ ↦ I.rBar i / I.P τ) hτ₂
  rw [thm2EVTerm_def, h1, h2]

/-- Theorem 2 power-rate augmentation ratio
$\epsilon = \max_{i \in \mathscr{V}} (\max_{\tau \in [a_i, d_i]} P(\tau) /
\min_{\tau \in [a_i, d_i]} P(\tau) - \bar{r}_i / \min_{\tau \in [a_i, d_i]} P(\tau))$. -/
noncomputable def thm2Epsilon {V : Type*} [Fintype V] [Nonempty V] (I : Instance V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (thm2EVTerm I)

theorem thm2Epsilon_def {V : Type*} [Fintype V] [Nonempty V] (I : Instance V) :
    thm2Epsilon I = Finset.univ.sup' Finset.univ_nonempty (thm2EVTerm I) := by
  rfl

/-- Each vehicle's Theorem 2 term is bounded above by `thm2Epsilon I`. -/
theorem thm2EVTerm_le_thm2Epsilon {V : Type*} [Fintype V] [Nonempty V] (I : Instance V)
    (i : V) : thm2EVTerm I i ≤ thm2Epsilon I := by
  rw [thm2Epsilon_def]
  exact Finset.le_sup' (thm2EVTerm I) (Finset.mem_univ i)

/-- If some time slot $\tau \in [a_i, d_i]$ satisfies $\bar{r}_i \le P(\tau)$, then
`0 ≤ thm2EVTerm I i`. -/
theorem thm2EVTerm_nonneg_of_exists_rBar_le {V : Type*} (I : Instance V) {i : V}
    (hex : ∃ τ ∈ Finset.Icc (I.a i) (I.d i), I.rBar i ≤ I.P τ) :
    0 ≤ thm2EVTerm I i := by
  have hne : (Finset.Icc (I.a i) (I.d i)).Nonempty :=
    ⟨I.a i, Finset.left_mem_Icc.mpr (I.a_lt_d i).le⟩
  rcases hex with ⟨τ, hτ, hrτ⟩
  have hmax : I.rBar i ≤ (Finset.Icc (I.a i) (I.d i)).sup' hne I.P :=
    le_trans hrτ (Finset.le_sup' I.P hτ)
  have hmin : 0 ≤ (Finset.Icc (I.a i) (I.d i)).inf' hne I.P :=
    Finset.le_inf' hne I.P fun s _ ↦ I.P_nonneg s
  rw [thm2EVTerm_def, ← sub_div]
  exact div_nonneg (sub_nonneg.mpr hmax) hmin

/-- If at least one EV satisfies $\bar{r}_i \le P(\tau)$ for some $\tau \in [a_i, d_i]$, then
`0 ≤ thm2Epsilon I`. -/
theorem thm2Epsilon_nonneg_of_exists_rBar_le {V : Type*} [Fintype V] [Nonempty V]
    (I : Instance V) (hex : ∃ i, ∃ τ ∈ Finset.Icc (I.a i) (I.d i), I.rBar i ≤ I.P τ) :
    0 ≤ thm2Epsilon I := by
  rcases hex with ⟨i, hi⟩
  exact le_trans (thm2EVTerm_nonneg_of_exists_rBar_le I hi) (thm2EVTerm_le_thm2Epsilon I i)

end Theorem2Formula

section Achievability

private theorem quadratic_augmentation_nonneg {pMin pMax rBar eps : ℝ}
    (hpMin : 0 < pMin) (hminmax : pMin ≤ pMax) (hrBar : 0 < rBar)
    (heps0 : 0 ≤ eps) (heps : pMax / pMin - rBar / pMin ≤ eps) :
    0 ≤ eps ^ 2 * pMin + (1 + eps) * rBar - pMax := by
  by_cases hr : pMax ≤ rBar
  · nlinarith
  · have hrlt : rBar < pMax := not_le.mp hr
    let epsj : ℝ := pMax / pMin - rBar / pMin
    have hepsj_pos : 0 < epsj := by
      dsimp [epsj]
      rw [← sub_div]
      exact div_pos (sub_pos.mpr hrlt) hpMin
    have hepsj_mul : epsj * pMin = pMax - rBar := by
      dsimp [epsj]
      rw [sub_mul, div_mul_cancel₀ _ hpMin.ne', div_mul_cancel₀ _ hpMin.ne']
    have hid :
        eps ^ 2 * pMin + (1 + eps) * rBar - pMax =
          (eps - epsj) * ((eps + epsj) * pMin + rBar) + epsj * (pMax - pMin) := by
      calc
        eps ^ 2 * pMin + (1 + eps) * rBar - pMax
          = (eps ^ 2 - epsj ^ 2) * pMin + (eps - epsj) * rBar +
              epsj * (epsj * pMin + rBar) + (rBar - pMax) := by ring
        _ = (eps - epsj) * ((eps + epsj) * pMin + rBar) +
              epsj * pMax - epsj * pMin := by rw [hepsj_mul]; ring
        _ = (eps - epsj) * ((eps + epsj) * pMin + rBar) + epsj * (pMax - pMin) := by ring
    rw [hid]
    have h1 : 0 ≤ eps - epsj := sub_nonneg.mpr heps
    have h2 : 0 ≤ (eps + epsj) * pMin + rBar := by positivity
    have h3 : 0 ≤ epsj * (pMax - pMin) := mul_nonneg hepsj_pos.le (sub_nonneg.mpr hminmax)
    exact add_nonneg (mul_nonneg h1 h2) h3

private theorem deficient_singleton_at_earliestNegTime {V : Type*} [Fintype V]
    {I J : Instance V} (hd : J.d = I.d) (he : J.e = I.e)
    (hrBar : ∀ i, I.rBar i ≤ J.rBar i) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J)
    {Vtilde : Finset V} {j₀ : V} (hj₀V : j₀ ∈ Vtilde)
    (hlaxT : (J.restrict Vtilde).laxity (sLLF.run (J.restrict Vtilde)) ⟨j₀, hj₀V⟩
      (J.earliestNegTime hn) < 0) :
    let tMinus := J.earliestNegTime hn
    let Jtilde := J.restrict Vtilde
    let rStar_tilde : {x : V // x ∈ Vtilde} → ℕ → ℝ := fun v τ ↦ rStar v.1 τ
    let j₀_tilde : {x : V // x ∈ Vtilde} := ⟨j₀, hj₀V⟩
    energySupplied (sLLF.run Jtilde) {j₀_tilde} 0 (tMinus - 1) <
      energySupplied rStar_tilde {j₀_tilde} 0 (tMinus - 1) := by
  intro tMinus Jtilde rStar_tilde j₀_tilde
  have hI : I.IsOfflineFeasible := Instance.isOfflineFeasible_iff.mpr ⟨rStar, hrStar⟩
  have ht1 : 1 ≤ tMinus := Instance.one_le_earliestNegTime hI hd he hrBar hn
  have hrange : Finset.Icc 0 (tMinus - 1) = Finset.range tMinus := by
    ext τ
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  have heT : Jtilde.e j₀_tilde = I.e j₀ := by
    rw [J.restrict_e, he]
  have hJ_e : energySupplied (sLLF.run Jtilde) {j₀_tilde} 0 (tMinus - 1) =
      I.e j₀ - Jtilde.remEnergy (sLLF.run Jtilde) j₀_tilde tMinus := by
    rw [energySupplied_singleton, hrange, Jtilde.remEnergy_def, heT]
    ring
  have hS_e : energySupplied rStar_tilde {j₀_tilde} 0 (tMinus - 1) =
      I.e j₀ - I.remEnergy rStar j₀ tMinus := by
    dsimp only [rStar_tilde, j₀_tilde]
    rw [energySupplied_singleton, hrange, I.remEnergy_def]
    ring
  have hlaxT' := hlaxT
  rw [Jtilde.laxity_eq, J.restrict_d, J.restrict_rBar, hd] at hlaxT'
  have hT_gt : max ((I.d j₀ : ℝ) - (tMinus : ℝ)) 0 * J.rBar j₀ <
      Jtilde.remEnergy (sLLF.run Jtilde) j₀_tilde tMinus :=
    (lt_div_iff₀ (J.rBar_pos j₀)).mp (by linarith)
  have hlaxS : 0 ≤ I.laxity rStar j₀ tMinus :=
    I.laxity_nonneg_of_isFeasibleSchedule hrStar j₀ tMinus
  rw [I.laxity_eq] at hlaxS
  have hS_le : I.remEnergy rStar j₀ tMinus ≤
      max ((I.d j₀ : ℝ) - (tMinus : ℝ)) 0 * I.rBar j₀ :=
    (div_le_iff₀ (I.rBar_pos j₀)).mp (by linarith)
  have hmul : max ((I.d j₀ : ℝ) - (tMinus : ℝ)) 0 * I.rBar j₀ ≤
      max ((I.d j₀ : ℝ) - (tMinus : ℝ)) 0 * J.rBar j₀ :=
    mul_le_mul_of_nonneg_left (hrBar j₀) (le_max_right _ _)
  rw [hJ_e, hS_e]
  linarith

private theorem energySupplied_zero_eq_zero_of_lt_a {V : Type*} {I : Instance V} {r : V → ℕ → ℝ}
    (hr : I.RateConstrained r) {i : V} {t : ℕ} (ht : t < I.a i) :
    energySupplied r {i} 0 t = 0 := by
  rw [energySupplied_singleton]
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  rw [Finset.mem_Icc] at hτ
  exact I.rate_eq_zero_of_lt_a hr (lt_of_le_of_lt hτ.2 ht)

private theorem remEnergy_pos_of_deficient {V : Type*} [Fintype V]
    {I J : Instance V} (he : J.e = I.e) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) {Vtilde : Finset V}
    {j : {x : V // x ∈ Vtilde}} {t : ℕ}
    (hj_lt : energySupplied (sLLF.run (J.restrict Vtilde)) {j} 0 t <
      energySupplied (fun v s ↦ rStar v.1 s) {j} 0 t) :
    0 < (J.restrict Vtilde).remEnergy (sLLF.run (J.restrict Vtilde)) j (t + 1) := by
  let Jtilde := J.restrict Vtilde
  let rStar_tilde : {x : V // x ∈ Vtilde} → ℕ → ℝ := fun v s ↦ rStar v.1 s
  have hT_e : energySupplied (sLLF.run Jtilde) {j} 0 t =
      I.e j.1 - Jtilde.remEnergy (sLLF.run Jtilde) j (t + 1) := by
    have h := Jtilde.remEnergy_succ_eq_sub_energySupplied (sLLF.run Jtilde) j t
    rw [J.restrict_e, he] at h
    linarith
  have hS_e : energySupplied rStar_tilde {j} 0 t =
      I.e j.1 - I.remEnergy rStar j.1 (t + 1) := by
    have h := I.remEnergy_succ_eq_sub_energySupplied rStar j.1 t
    rw [energySupplied_singleton] at h ⊢
    linarith
  have hS_nn : 0 ≤ I.remEnergy rStar j.1 (t + 1) :=
    I.remEnergy_nonneg_of_isFeasibleSchedule hrStar j.1 (t + 1)
  linarith

private theorem stay_bounds_of_deficient {V : Type*} [Fintype V]
    {I J : Instance V} (ha : J.a = I.a) (he : J.e = I.e)
    {rStar : V → ℕ → ℝ} (hrStar : I.IsFeasibleSchedule rStar) (hn : ¬ sLLF.IsFeasibleOn J)
    {Vtilde : Finset V} {j : {x : V // x ∈ Vtilde}} {t : ℕ}
    (ht_lt : t < J.earliestNegTime hn)
    (hj_lt : energySupplied (sLLF.run (J.restrict Vtilde)) {j} 0 t <
      energySupplied (fun v τ ↦ rStar v.1 τ) {j} 0 t) :
    (J.restrict Vtilde).a j ≤ t ∧ t < (J.restrict Vtilde).d j := by
  let Jtilde := J.restrict Vtilde
  let rStar_tilde : {x : V // x ∈ Vtilde} → ℕ → ℝ := fun v τ ↦ rStar v.1 τ
  have haj : Jtilde.a j ≤ t := by
    by_contra hlt
    have hta : t < I.a j.1 := by simpa [Jtilde, ha] using not_le.mp hlt
    have hS0 : energySupplied rStar_tilde {j} 0 t = 0 := by
      have h := energySupplied_zero_eq_zero_of_lt_a hrStar.rateConstrained hta
      simpa only [energySupplied_singleton, rStar_tilde] using h
    have hT0 : 0 ≤ energySupplied (sLLF.run Jtilde) {j} 0 t := by
      rw [energySupplied_singleton]
      exact Finset.sum_nonneg fun τ _ ↦ Jtilde.rate_nonneg (sLLF_rateConstrained Jtilde) j τ
    linarith
  have htd : t < Jtilde.d j := by
    by_contra hle
    have hdt : J.d j.1 ≤ t := by simpa [Jtilde] using not_lt.mp hle
    have hd_lt_tMinus : J.d j.1 < J.earliestNegTime hn := lt_of_le_of_lt hdt ht_lt
    have hlax_d : 0 ≤ J.laxity (sLLF.run J) j.1 (J.d j.1) :=
      J.laxity_nonneg_of_lt_earliestNegTime hn hd_lt_tMinus j.1
    rw [J.laxity_of_d_le (sLLF.run J) j.1 le_rfl] at hlax_d
    have hdiv0 : J.remEnergy (sLLF.run J) j.1 (J.d j.1) / J.rBar j.1 = 0 :=
      le_antisymm (neg_nonneg.mp hlax_d)
        (div_nonneg (remEnergy_sLLF_nonneg J j.1 (J.d j.1)) (J.rBar_nonneg j.1))
    have hremJ0 : J.remEnergy (sLLF.run J) j.1 (J.d j.1) = 0 :=
      (div_eq_zero_iff.mp hdiv0).resolve_right (J.rBar_ne_zero j.1)
    have hremTd_le : Jtilde.remEnergy (sLLF.run Jtilde) j (J.d j.1) ≤
        J.remEnergy (sLLF.run J) j.1 (J.d j.1) :=
      remEnergy_restrict_le J Vtilde (J.d j.1) j.1 j.2
    have hremTd0 : Jtilde.remEnergy (sLLF.run Jtilde) j (J.d j.1) = 0 :=
      le_antisymm (hremJ0 ▸ hremTd_le) (remEnergy_sLLF_nonneg Jtilde j (J.d j.1))
    have hremTt0 : Jtilde.remEnergy (sLLF.run Jtilde) j (t + 1) = 0 :=
      le_antisymm
        (hremTd0 ▸ Jtilde.remEnergy_anti (sLLF_rateConstrained Jtilde) j (by omega))
        (remEnergy_sLLF_nonneg Jtilde j (t + 1))
    have hpos := remEnergy_pos_of_deficient he hrStar hj_lt
    linarith
  exact ⟨haj, htd⟩

private theorem run_eq_rBar_of_mem_Tu {V : Type*} [Fintype V]
    {I J : Instance V} (he : J.e = I.e) {rStar : V → ℕ → ℝ}
    (hrStar : I.IsFeasibleSchedule rStar) {Vtilde : Finset V}
    {j : {x : V // x ∈ Vtilde}} {t τ : ℕ}
    (hact : j ∈ (J.restrict Vtilde).activeEVs τ) (hτt : τ ≤ t)
    (hj_lt : energySupplied (sLLF.run (J.restrict Vtilde)) {j} 0 t <
      energySupplied (fun v s ↦ rStar v.1 s) {j} 0 t)
    (hsum_lt : ∑ v : {x : V // x ∈ Vtilde}, sLLF.run (J.restrict Vtilde) v τ <
      (J.restrict Vtilde).P τ) :
    sLLF.run (J.restrict Vtilde) j τ = (J.restrict Vtilde).rBar j := by
  let Jtilde := J.restrict Vtilde
  have hfull := sLLF_run_eq_min_of_sum_lt_P Jtilde hsum_lt hact
  have hrem_pos := remEnergy_pos_of_deficient he hrStar hj_lt
  have hrem_succ_pos : 0 < Jtilde.remEnergy (sLLF.run Jtilde) j (τ + 1) :=
    lt_of_lt_of_le hrem_pos
      (Jtilde.remEnergy_anti (sLLF_rateConstrained Jtilde) j (Nat.add_le_add_right hτt 1))
  have hrBar_le : Jtilde.rBar j ≤ Jtilde.remEnergy (sLLF.run Jtilde) j τ := by
    by_contra hlt
    have hmin : sLLF.run Jtilde j τ = Jtilde.remEnergy (sLLF.run Jtilde) j τ := by
      rw [hfull, min_eq_right (not_le.mp hlt).le]
    have h0 : Jtilde.remEnergy (sLLF.run Jtilde) j (τ + 1) = 0 := by
      rw [Jtilde.remEnergy_succ, hmin, sub_self]
    linarith
  rw [hfull, min_eq_left hrBar_le]

/-- General achievability bound: `sLLF` is `ε`-power+rate feasible on any offline-feasible
instance `I` with `0 < I.PMin` whenever `0 ≤ ε` and `thm2Epsilon I ≤ ε`. -/
theorem isPowerRateFeasibleOn_of_thm2Epsilon_le {V : Type*} [Fintype V] [Nonempty V]
    (I : Instance V) (hPMin : 0 < I.PMin) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : thm2Epsilon I ≤ ε) (hε1 : 0 < 1 + ε) (hI : I.IsOfflineFeasible) :
    sLLF.IsPowerRateFeasibleOn I ε hε1 := by
  classical
  by_contra hn
  rw [OnlineAlgorithm.isPowerRateFeasibleOn_iff] at hn
  let J := I.powerRateAugmented ε hε1
  rcases Instance.isOfflineFeasible_iff.mp hI with ⟨rStar, hrStar⟩
  have ha : J.a = I.a := I.powerRateAugmented_a ε hε1
  have hd : J.d = I.d := I.powerRateAugmented_d ε hε1
  have he : J.e = I.e := I.powerRateAugmented_e ε hε1
  have hrBar : ∀ i, I.rBar i ≤ J.rBar i := fun i ↦ by
    rw [I.powerRateAugmented_rBar]
    nlinarith [I.rBar_nonneg i]
  let tMinus := J.earliestNegTime hn
  let Vtilde := J.infeasVtilde tMinus
  let Jtilde := J.restrict Vtilde
  let rStar_tilde : {x : V // x ∈ Vtilde} → ℕ → ℝ := fun v τ ↦ rStar v.1 τ
  have ht1 : 1 ≤ tMinus := Instance.one_le_earliestNegTime hI hd he hrBar hn
  rcases Instance.infeasF_nonempty (I := I) (J := J) hI ha hd he hrBar hn with ⟨j₀, hj₀⟩
  let j₀_tilde : {x : V // x ∈ Vtilde} := ⟨j₀, J.infeasF_subset_infeasVtilde tMinus hj₀⟩
  have hj₀_single := deficient_singleton_at_earliestNegTime hd he hrBar hrStar hn
    (J.infeasF_subset_infeasVtilde tMinus hj₀) (laxity_restrict_lt_zero_of_mem_F J hj₀)
  have hj₀_univ := energySupplied_Vtilde_restrict_lt ha hd he hrBar hrStar hn
  let deficientSet : Finset {x : V // x ∈ Vtilde} :=
    Finset.univ.filter fun v ↦
      ∃ s < tMinus,
        energySupplied (sLLF.run Jtilde) {v} 0 s < energySupplied rStar_tilde {v} 0 s ∧
        energySupplied (sLLF.run Jtilde) Finset.univ 0 s <
          energySupplied rStar_tilde Finset.univ 0 s
  have hDefNe : deficientSet.Nonempty :=
    ⟨j₀_tilde, Finset.mem_filter.mpr ⟨Finset.mem_univ _, tMinus - 1, by omega, hj₀_single,
      hj₀_univ⟩⟩
  obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_mem_eq_inf' hDefNe (fun v ↦ Jtilde.a v)
  obtain ⟨t, ht_lt, hj_single, hj_univ⟩ := (Finset.mem_filter.mp hj_mem).2
  obtain ⟨haj, htd⟩ := stay_bounds_of_deficient ha he hrStar hn ht_lt hj_single
  change Jtilde.a j ≤ t at haj
  change t < Jtilde.d j at htd
  have hj_single_stay :
      energySupplied (sLLF.run Jtilde) {j} (Jtilde.a j) t <
        energySupplied rStar_tilde {j} (Jtilde.a j) t := by
    by_cases ha0 : Jtilde.a j = 0
    · rwa [ha0]
    · have hapos : 0 < Jtilde.a j := Nat.pos_of_ne_zero ha0
      have hT0 : energySupplied (sLLF.run Jtilde) {j} 0 (Jtilde.a j - 1) = 0 :=
        energySupplied_zero_eq_zero_of_lt_a (sLLF_rateConstrained Jtilde) (by omega)
      have hS0 : energySupplied rStar_tilde {j} 0 (Jtilde.a j - 1) = 0 := by
        have hlt : Jtilde.a j - 1 < I.a j.1 := by
          have : Jtilde.a j - 1 < Jtilde.a j := by omega
          simpa [Jtilde, J, ha] using this
        simpa only [energySupplied_singleton, rStar_tilde] using
          energySupplied_zero_eq_zero_of_lt_a hrStar.rateConstrained hlt
      have hTsp := energySupplied_add_split (sLLF.run Jtilde) ({j} : Finset _)
        (Nat.zero_le _) (show Jtilde.a j - 1 < t by omega)
      have hSsp := energySupplied_add_split rStar_tilde ({j} : Finset _)
        (Nat.zero_le _) (show Jtilde.a j - 1 < t by omega)
      have hsucc : Jtilde.a j - 1 + 1 = Jtilde.a j := Nat.sub_add_cancel hapos
      rw [hT0, zero_add, hsucc] at hTsp
      rw [hS0, zero_add, hsucc] at hSsp
      linarith
  have hj_univ_stay :
      energySupplied (sLLF.run Jtilde) Finset.univ (Jtilde.a j) t <
        energySupplied rStar_tilde Finset.univ (Jtilde.a j) t := by
    by_cases ha0 : Jtilde.a j = 0
    · rwa [ha0]
    · have hapos : 0 < Jtilde.a j := Nat.pos_of_ne_zero ha0
      let tPrev := Jtilde.a j - 1
      have hprev_ge :
          energySupplied rStar_tilde Finset.univ 0 tPrev ≤
            energySupplied (sLLF.run Jtilde) Finset.univ 0 tPrev := by
        by_contra hlt_prev
        have hlt_sum :
            (∑ v : {x : V // x ∈ Vtilde}, ∑ τ ∈ Finset.Icc 0 tPrev, sLLF.run Jtilde v τ) <
              ∑ v : {x : V // x ∈ Vtilde}, ∑ τ ∈ Finset.Icc 0 tPrev, rStar_tilde v τ := by
          simpa only [energySupplied_def] using not_le.mp hlt_prev
        obtain ⟨k, _, hk_lt⟩ := Finset.exists_lt_of_sum_lt hlt_sum
        have hk_single :
            energySupplied (sLLF.run Jtilde) {k} 0 tPrev <
              energySupplied rStar_tilde {k} 0 tPrev := by
          simpa only [energySupplied_singleton] using hk_lt
        have hk_mem : k ∈ deficientSet :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, tPrev, by omega, hk_single, not_le.mp hlt_prev⟩
        have hle_ak : Jtilde.a j ≤ Jtilde.a k :=
          hj_min ▸ Finset.inf'_le (fun v ↦ Jtilde.a v) hk_mem
        have hS0 : energySupplied rStar_tilde {k} 0 tPrev = 0 := by
          have hlt : tPrev < I.a k.1 := by
            have hja : Jtilde.a j ≤ I.a k.1 := by simpa [Jtilde, J, ha] using hle_ak
            omega
          simpa only [energySupplied_singleton, rStar_tilde] using
            energySupplied_zero_eq_zero_of_lt_a hrStar.rateConstrained hlt
        have hT0 : 0 ≤ energySupplied (sLLF.run Jtilde) {k} 0 tPrev := by
          rw [energySupplied_singleton]
          exact Finset.sum_nonneg fun τ _ ↦ Jtilde.rate_nonneg (sLLF_rateConstrained Jtilde) k τ
        linarith
      have hTsp := energySupplied_add_split (sLLF.run Jtilde) Finset.univ
        (Nat.zero_le _) (show tPrev < t by omega)
      have hSsp := energySupplied_add_split rStar_tilde Finset.univ
        (Nat.zero_le _) (show tPrev < t by omega)
      have hsucc : tPrev + 1 = Jtilde.a j := Nat.sub_add_cancel hapos
      rw [hsucc] at hTsp hSsp
      linarith
  let I_jt := Finset.Icc (Jtilde.a j) t
  let To := I_jt.filter fun τ ↦ ∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ = (1 + ε) * I.P τ
  let Tu := I_jt.filter fun τ ↦ ∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ < (1 + ε) * I.P τ
  have hTo_sub : To ⊆ I_jt := Finset.filter_subset _ _
  have hTu_sub : Tu ⊆ I_jt := Finset.filter_subset _ _
  have hdisj : Disjoint To Tu := by
    rw [Finset.disjoint_left]
    intro τ hτo hτu
    rw [Finset.mem_filter] at hτo hτu
    linarith
  have hunion : To ∪ Tu = I_jt := by
    ext τ
    simp only [To, Tu, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hτ
      have hleP : ∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ ≤ (1 + ε) * I.P τ := by
        rw [sum_univ_sLLF_run, J.restrict_P, I.powerRateAugmented_P]
        exact min_le_left _ _
      rcases eq_or_lt_of_le hleP with heqP | hltP
      · exact Or.inl ⟨hτ, heqP⟩
      · exact Or.inr ⟨hτ, hltP⟩
  have hcard : To.card + Tu.card = I_jt.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hTu_rate : ∀ τ ∈ Tu, sLLF.run Jtilde j τ = (1 + ε) * I.rBar j.1 := by
    intro τ hτ
    rw [Finset.mem_filter, Finset.mem_Icc] at hτ
    have hact : j ∈ Jtilde.activeEVs τ := Instance.mem_activeEVs_iff.mpr ⟨hτ.1.1, by omega⟩
    have hP_lt : ∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ < Jtilde.P τ := by
      simpa [Jtilde, J] using hτ.2
    have hr := run_eq_rBar_of_mem_Tu he hrStar hact hτ.1.2 hj_single hP_lt
    simpa [Jtilde, J] using hr
  have hrate_ineq : ε * (Tu.card : ℝ) < (To.card : ℝ) := by
    have h1 : (Tu.card : ℝ) * ((1 + ε) * I.rBar j.1) = ∑ τ ∈ Tu, sLLF.run Jtilde j τ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_congr rfl fun τ hτ ↦ hTu_rate τ hτ).symm
    have h2 : ∑ τ ∈ Tu, sLLF.run Jtilde j τ ≤
        energySupplied (sLLF.run Jtilde) {j} (Jtilde.a j) t := by
      rw [energySupplied_singleton]
      exact Finset.sum_le_sum_of_subset_of_nonneg hTu_sub
        fun τ _ _ ↦ Jtilde.rate_nonneg (sLLF_rateConstrained Jtilde) j τ
    have h3 : energySupplied rStar_tilde {j} (Jtilde.a j) t ≤ (I_jt.card : ℝ) * I.rBar j.1 := by
      rw [energySupplied_singleton]
      calc
        ∑ τ ∈ I_jt, rStar_tilde j τ ≤ ∑ _τ ∈ I_jt, I.rBar j.1 :=
          Finset.sum_le_sum fun τ _ ↦ I.rate_le_rBar hrStar.rateConstrained j.1 τ
        _ = (I_jt.card : ℝ) * I.rBar j.1 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul_lt : (Tu.card : ℝ) * ((1 + ε) * I.rBar j.1) < (I_jt.card : ℝ) * I.rBar j.1 :=
      by linarith
    have hcard_lt : (Tu.card : ℝ) * (1 + ε) < (I_jt.card : ℝ) := by
      nlinarith [I.rBar_pos j.1]
    have hcard_cast : (I_jt.card : ℝ) = (To.card : ℝ) + (Tu.card : ℝ) := by
      exact_mod_cast hcard.symm
    linarith
  let Ij := Finset.Icc (I.a j.1) (I.d j.1)
  let hne : Ij.Nonempty := ⟨I.a j.1, Finset.left_mem_Icc.mpr (I.a_lt_d j.1).le⟩
  let pMin := Ij.inf' hne I.P
  let pMax := Ij.sup' hne I.P
  have hpMin_pos : 0 < pMin :=
    lt_of_lt_of_le hPMin (Finset.le_inf' hne I.P fun s _ ↦ I.PMin_le s)
  have hminmax : pMin ≤ pMax :=
    le_trans (Finset.inf'_le I.P (Finset.left_mem_Icc.mpr (I.a_lt_d j.1).le))
      (Finset.le_sup' I.P (Finset.left_mem_Icc.mpr (I.a_lt_d j.1).le))
  have hI_jt_sub : I_jt ⊆ Ij := by
    intro τ hτ
    rw [Finset.mem_Icc] at hτ ⊢
    have hja : Jtilde.a j = I.a j.1 := by simp [Jtilde, J]
    have hjd : Jtilde.d j = I.d j.1 := by simp [Jtilde, J]
    exact ⟨hja ▸ hτ.1, le_trans hτ.2 (hjd ▸ htd.le)⟩
  have hstar_le_P : ∀ τ ∈ I_jt, ∑ v : {x : V // x ∈ Vtilde}, rStar_tilde v τ ≤ I.P τ := by
    intro τ hτ
    have hτIj := hI_jt_sub hτ
    rw [Finset.mem_Icc] at hτIj
    have hτT : τ ∈ I.timeHorizon := I.mem_timeHorizon_iff.mpr (le_trans hτIj.2 (I.d_le_T j.1))
    have hsum_sub : ∑ v : {x : V // x ∈ Vtilde}, rStar_tilde v τ ≤ ∑ x : V, rStar x τ := by
      rw [Finset.univ_eq_attach, Finset.sum_attach Vtilde (fun x ↦ rStar x τ)]
      exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ I.rate_nonneg hrStar.rateConstrained x τ
    exact le_trans hsum_sub ((I.powerConstrained_iff.mp hrStar.powerConstrained) τ hτT)
  have hTo_lb : ∀ τ ∈ To,
      ε * pMin ≤ (∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ) -
        ∑ v : {x : V // x ∈ Vtilde}, rStar_tilde v τ := by
    intro τ hτ
    have hτ_mem := hTo_sub hτ
    have hτ_eq : ∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ = (1 + ε) * I.P τ :=
      (Finset.mem_filter.mp hτ).2
    have hp_ge : pMin ≤ I.P τ := Finset.inf'_le I.P (hI_jt_sub hτ_mem)
    have h1 : ε * pMin ≤ ε * I.P τ := mul_le_mul_of_nonneg_left hp_ge hε0
    have h2 := hstar_le_P τ hτ_mem
    linarith
  have hTu_lb : ∀ τ ∈ Tu,
      (1 + ε) * I.rBar j.1 - pMax ≤
        (∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ) -
          ∑ v : {x : V // x ∈ Vtilde}, rStar_tilde v τ := by
    intro τ hτ
    have hτ_mem := hTu_sub hτ
    have hp_le : I.P τ ≤ pMax := Finset.le_sup' I.P (hI_jt_sub hτ_mem)
    have hj_le_sum : sLLF.run Jtilde j τ ≤ ∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ :=
      Finset.single_le_sum (fun v _ ↦ Jtilde.rate_nonneg (sLLF_rateConstrained Jtilde) v τ)
        (Finset.mem_univ j)
    have hr := hTu_rate τ hτ
    have h2 := hstar_le_P τ hτ_mem
    linarith
  have hdiff_neg :
      ∑ τ ∈ I_jt, ((∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ) -
        ∑ v : {x : V // x ∈ Vtilde}, rStar_tilde v τ) < 0 := by
    have hswap1 :
        energySupplied (sLLF.run Jtilde) Finset.univ (Jtilde.a j) t =
          ∑ τ ∈ I_jt, ∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ := by
      rw [energySupplied_def, Finset.sum_comm]
    have hswap2 :
        energySupplied rStar_tilde Finset.univ (Jtilde.a j) t =
          ∑ τ ∈ I_jt, ∑ v : {x : V // x ∈ Vtilde}, rStar_tilde v τ := by
      rw [energySupplied_def, Finset.sum_comm]
    rw [Finset.sum_sub_distrib, ← hswap1, ← hswap2]
    linarith
  have hsplit_lb :
      (To.card : ℝ) * (ε * pMin) + (Tu.card : ℝ) * ((1 + ε) * I.rBar j.1 - pMax) ≤
        ∑ τ ∈ I_jt, ((∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ) -
          ∑ v : {x : V // x ∈ Vtilde}, rStar_tilde v τ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hTo_sum : (To.card : ℝ) * (ε * pMin) ≤
        ∑ τ ∈ To, ((∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ) -
          ∑ v : {x : V // x ∈ Vtilde}, rStar_tilde v τ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hTo_lb
    have hTu_sum : (Tu.card : ℝ) * ((1 + ε) * I.rBar j.1 - pMax) ≤
        ∑ τ ∈ Tu, ((∑ v : {x : V // x ∈ Vtilde}, sLLF.run Jtilde v τ) -
          ∑ v : {x : V // x ∈ Vtilde}, rStar_tilde v τ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hTu_lb
    exact add_le_add hTo_sum hTu_sum
  have hcomb : (Tu.card : ℝ) * (ε ^ 2 * pMin + (1 + ε) * I.rBar j.1 - pMax) < 0 := by
    have hrate' : (Tu.card : ℝ) * ε ≤ (To.card : ℝ) := by linarith
    have hmul : (Tu.card : ℝ) * ε * (ε * pMin) ≤ (To.card : ℝ) * (ε * pMin) :=
      mul_le_mul_of_nonneg_right hrate' (mul_nonneg hε0 hpMin_pos.le)
    have heq : (Tu.card : ℝ) * ε * (ε * pMin) +
        (Tu.card : ℝ) * ((1 + ε) * I.rBar j.1 - pMax) =
        (Tu.card : ℝ) * (ε ^ 2 * pMin + (1 + ε) * I.rBar j.1 - pMax) := by ring
    linarith
  have hterm_le : pMax / pMin - I.rBar j.1 / pMin ≤ ε := by
    have hdef : thm2EVTerm I j.1 = pMax / pMin - I.rBar j.1 / pMin := thm2EVTerm_def I j.1
    exact le_trans (hdef ▸ thm2EVTerm_le_thm2Epsilon I j.1) hε
  have hquad := quadratic_augmentation_nonneg hpMin_pos hminmax (I.rBar_pos j.1) hε0 hterm_le
  have hprod_nn : 0 ≤ (Tu.card : ℝ) * (ε ^ 2 * pMin + (1 + ε) * I.rBar j.1 - pMax) :=
    mul_nonneg (Nat.cast_nonneg _) hquad
  linarith

/-- **Theorem 2** (`thm:achievable_rate`): on any offline-feasible instance `I` with positive
minimum power `0 < I.PMin` and non-negative `thm2Epsilon I`, `sLLF` is
`thm2Epsilon I`-power+rate feasible. -/
theorem thm_achievable_rate {V : Type*} [Fintype V] [Nonempty V] (I : Instance V)
    (hPMin : 0 < I.PMin) (hε : 0 ≤ thm2Epsilon I) (hI : I.IsOfflineFeasible)
    (hε1 : 0 < 1 + thm2Epsilon I := add_pos_of_pos_of_nonneg zero_lt_one hε) :
    sLLF.IsPowerRateFeasibleOn I (thm2Epsilon I) hε1 :=
  isPowerRateFeasibleOn_of_thm2Epsilon_le I hPMin hε le_rfl hε1 hI

/-- Specialization of Theorem 2 replacing `0 ≤ thm2Epsilon I` with the existence of some EV $i$
and slot $\tau \in [a_i, d_i]$ such that $\bar{r}_i \le P(\tau)$. -/
theorem thm_achievable_rate_of_exists_rBar_le {V : Type*} [Fintype V] [Nonempty V]
    (I : Instance V) (hPMin : 0 < I.PMin)
    (hex : ∃ i, ∃ τ ∈ Finset.Icc (I.a i) (I.d i), I.rBar i ≤ I.P τ)
    (hI : I.IsOfflineFeasible)
    (hε1 : 0 < 1 + thm2Epsilon I :=
      add_pos_of_pos_of_nonneg zero_lt_one (thm2Epsilon_nonneg_of_exists_rBar_le I hex)) :
    sLLF.IsPowerRateFeasibleOn I (thm2Epsilon I) hε1 :=
  thm_achievable_rate I hPMin (thm2Epsilon_nonneg_of_exists_rBar_le I hex) hI hε1

/-- Unconditional non-negative Theorem 2 bound: `sLLF` is `max (thm2Epsilon I) 0`-power+rate
feasible on every offline-feasible instance with `0 < I.PMin`. -/
theorem thm_achievable_rate_nonneg {V : Type*} [Fintype V] [Nonempty V]
    (I : Instance V) (hPMin : 0 < I.PMin) (hI : I.IsOfflineFeasible)
    (hε1 : 0 < 1 + max (thm2Epsilon I) 0 :=
      add_pos_of_pos_of_nonneg zero_lt_one (le_max_right (thm2Epsilon I) 0)) :
    sLLF.IsPowerRateFeasibleOn I (max (thm2Epsilon I) 0) hε1 :=
  isPowerRateFeasibleOn_of_thm2Epsilon_le I hPMin (le_max_right _ _) (le_max_left _ _) hε1 hI

end Achievability

section NonVacuity

/-- Concrete 2-EV witness instance with $T = 2$, $P = (1, 2, 1)$, $\bar{r} = (1/2, 1)$,
$a = (0, 1)$, $d = (2, 2)$, and $e = (1, 1)$, yielding `thm2Epsilon = 3 / 2`. -/
noncomputable def thm2WitnessInstance : Instance (Fin 2) where
  T := 2
  a := ![0, 1]
  d := ![2, 2]
  e := ![1, 1]
  rBar := ![1 / 2, 1]
  P := fun t ↦ if t = 1 then 2 else 1
  rBarMin := 1 / 2
  rBarMax := 1
  PMin := 1
  PMax := 2
  a_lt_d i := by fin_cases i <;> decide
  d_le_T i := by fin_cases i <;> decide
  e_nonneg i := by fin_cases i <;> norm_num
  rBarMin_pos := by norm_num
  rBarMin_le i := by fin_cases i <;> norm_num
  le_rBarMax i := by fin_cases i <;> norm_num
  PMin_nonneg := by norm_num
  PMin_le t := by split_ifs <;> norm_num
  le_PMax t := by split_ifs <;> norm_num

@[simp]
theorem thm2WitnessInstance_T : thm2WitnessInstance.T = 2 := by rfl

@[simp]
theorem thm2WitnessInstance_a (i : Fin 2) :
    thm2WitnessInstance.a i = if i.1 = 0 then 0 else 1 := by
  fin_cases i <;> rfl

@[simp]
theorem thm2WitnessInstance_d (i : Fin 2) : thm2WitnessInstance.d i = 2 := by
  fin_cases i <;> rfl

@[simp]
theorem thm2WitnessInstance_e (i : Fin 2) : thm2WitnessInstance.e i = 1 := by
  fin_cases i <;> rfl

theorem thm2WitnessInstance_rBar (i : Fin 2) :
    thm2WitnessInstance.rBar i = if i.1 = 0 then 1 / 2 else 1 := by
  fin_cases i <;> rfl

@[simp]
theorem thm2WitnessInstance_P (t : ℕ) :
    thm2WitnessInstance.P t = if t = 1 then 2 else 1 := by rfl

@[simp]
theorem thm2WitnessInstance_PMin : thm2WitnessInstance.PMin = 1 := by rfl

@[simp]
theorem thm2WitnessInstance_PMax : thm2WitnessInstance.PMax = 2 := by rfl

/-- Positivity of $1 + \epsilon$ on `thm2WitnessInstance`. -/
theorem thm2WitnessInstance_one_add_thm2Epsilon_pos :
    0 < 1 + thm2Epsilon thm2WitnessInstance := by
  have h0 : 0 ≤ thm2EVTerm thm2WitnessInstance 0 := by
    refine thm2EVTerm_nonneg_of_exists_rBar_le thm2WitnessInstance ⟨0, by decide, ?_⟩
    simp [thm2WitnessInstance_rBar]
    norm_num
  linarith [le_trans h0 (thm2EVTerm_le_thm2Epsilon thm2WitnessInstance 0)]

/-- Non-vacuity witness for Theorem 2: `thm2WitnessInstance` satisfies `0 < PMin`,
`0 ≤ thm2Epsilon`, `IsOfflineFeasible`, achieves `thm2Epsilon = 3 / 2`, and therefore `sLLF`
is `(3 / 2)`-power+rate feasible on it. -/
theorem thm2_nonvacuous_witness :
    let I := thm2WitnessInstance
    0 < I.PMin ∧ 0 ≤ thm2Epsilon I ∧ I.IsOfflineFeasible ∧ thm2Epsilon I = 3 / 2 ∧
      sLLF.IsPowerRateFeasibleOn I (thm2Epsilon I)
        thm2WitnessInstance_one_add_thm2Epsilon_pos := by
  intro I
  have hPMin : 0 < I.PMin := by simp [I]
  have hsup (i : Fin 2) : (Finset.Icc (I.a i) (I.d i)).sup'
      ⟨I.a i, Finset.left_mem_Icc.mpr (I.a_lt_d i).le⟩ I.P = 2 := by
    refine le_antisymm
      (Finset.sup'_le _ _ fun t _ ↦ by simpa [I] using I.le_PMax t) ?_
    have h1mem : 1 ∈ Finset.Icc (I.a i) (I.d i) := by fin_cases i <;> decide
    have hP1 : I.P 1 = 2 := by simp [I]
    exact hP1 ▸ Finset.le_sup' I.P h1mem
  have hinf (i : Fin 2) : (Finset.Icc (I.a i) (I.d i)).inf'
      ⟨I.a i, Finset.left_mem_Icc.mpr (I.a_lt_d i).le⟩ I.P = 1 := by
    refine le_antisymm ?_
      (Finset.le_inf' _ _ fun t _ ↦ by simpa [I] using I.PMin_le t)
    have h2mem : 2 ∈ Finset.Icc (I.a i) (I.d i) := by fin_cases i <;> decide
    have hP2 : I.P 2 = 1 := by simp [I]
    exact hP2 ▸ Finset.inf'_le I.P h2mem
  have hterm0 : thm2EVTerm I 0 = 3 / 2 := by
    rw [thm2EVTerm_def, hsup 0, hinf 0]
    simp [I, thm2WitnessInstance_rBar]
    norm_num
  have hterm1 : thm2EVTerm I 1 = 1 := by
    rw [thm2EVTerm_def, hsup 1, hinf 1]
    simp [I, thm2WitnessInstance_rBar]
    norm_num
  have heps_eq : thm2Epsilon I = 3 / 2 := by
    refine le_antisymm ?_ (hterm0 ▸ thm2EVTerm_le_thm2Epsilon I 0)
    rw [thm2Epsilon_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · change thm2EVTerm I 0 ≤ 3 / 2; linarith [hterm0]
    · change thm2EVTerm I 1 ≤ 3 / 2; linarith [hterm1]
  have hε0 : 0 ≤ thm2Epsilon I := by linarith
  have hFeas : I.IsOfflineFeasible := by
    let r : Fin 2 → ℕ → ℝ := fun i t ↦
      match i with
      | ⟨0, _⟩ => if t = 0 ∨ t = 1 then 1 / 2 else 0
      | ⟨1, _⟩ => if t = 1 then 1 else 0
    rw [Instance.isOfflineFeasible_iff]
    refine ⟨r, Instance.isFeasibleSchedule_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Instance.rateConstrained_iff]
      refine ⟨fun i t hai hdi ↦ ?_, fun i t hna ↦ ?_⟩
      · fin_cases i <;> simp [I, thm2WitnessInstance_rBar] at hai hdi ⊢ <;>
          dsimp [r] <;> split_ifs <;> norm_num
      · fin_cases i <;> simp [I] at hna <;> dsimp [r] <;> split_ifs <;> first | rfl | omega
    · rw [Instance.powerConstrained_iff]
      intro t ht
      rw [Instance.mem_timeHorizon_iff] at ht
      simp only [I, thm2WitnessInstance_T, thm2WitnessInstance_P] at ht ⊢
      have hF2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [hF2, Finset.sum_pair (by decide)]
      dsimp [r]
      interval_cases t <;> norm_num
    · rw [Instance.energyConstrained_iff]
      intro i
      rw [Instance.timeHorizon_def]
      simp only [I, thm2WitnessInstance_T, thm2WitnessInstance_e]
      have hIic : Finset.Iic 2 = {0, 1, 2} := by decide
      rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      fin_cases i <;> dsimp [r] <;> norm_num
  exact ⟨hPMin, hε0, hFeas, heps_eq, thm_achievable_rate I hPMin hε0 hFeas⟩

end NonVacuity

end Papers.arxiv_2102_08610
