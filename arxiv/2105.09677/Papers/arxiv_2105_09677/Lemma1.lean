module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Shchegolev, "On rate of
   convergence estimates for homogeneous discrete-time nonlinear Markov chains",
   arXiv:2105.09677, https://arxiv.org/abs/2105.09677. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bihari–Butkovsky Discrete Integral Decay Lemma

Formalization of Lemma 1 (``) of Shchegolev (`arXiv:2105.09677`), bounding positive
sequences satisfying `a_{n+1} ≤ a_n (1 - ψ(a_n))` by the inverse of
`g(x) = ∫_x^{a₀} 1 / (t * ψ(t)) dt`, together with the quadratic specialization `ψ(t) = λ₂ * t`
yielding `a_n ≤ a₀ / (1 + a₀ * λ₂ * n)`.

## Main declarations

* `Papers.arxiv_2105_09677.integralTime`: the integral transform
  `x ↦ ∫ t in x..a₀, 1 / (t * ψ t)`.
* `Papers.arxiv_2105_09677.invIntegralTime`: its inverse `g⁻¹ : ℝ → ℝ` on `[0, ∞)`.
* `Papers.arxiv_2105_09677.le_invIntegralTime_of_rec_le`: Lemma 1 (`a n ≤ g⁻¹ n`), proved
  without requiring `a 0 ≤ 1` or `ψ 0 = 0`.
* `Papers.arxiv_2105_09677.le_div_of_rec_le_mul`: specialization to `a_{n+1} ≤ a_n (1 - λ₂ a_n)`
  giving `a n ≤ a 0 / (1 + a 0 * λ₂ * n)`.

## Source correspondence

* `main.tex` (`arXiv:2105.09677`, Section 2, Lemma 1 ``,
  lines 222–253).

## Formalization Notes

None in Lemma 1 itself.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2105_09677

section Lemma1

/-- The integral transform `g(x) = ∫ t in x..a₀, 1 / (t * ψ t)` associated to initial value `a₀`
and decay function `ψ`. -/
noncomputable def integralTime (a₀ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in x..a₀, 1 / (t * ψ t)

/-- Definitional unfolding of `integralTime`. -/
theorem integralTime_def (a₀ : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    integralTime a₀ ψ x = ∫ t in x..a₀, 1 / (t * ψ t) :=
  rfl

/-- At the initial value `a₀`, the integral transform `integralTime a₀ ψ a₀` vanishes. -/
@[simp]
theorem integralTime_self (a₀ : ℝ) (ψ : ℝ → ℝ) : integralTime a₀ ψ a₀ = 0 := by
  simp [integralTime]

private lemma uIcc_subset_Ioi_of_pos_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    uIcc x y ⊆ Ioi 0 := fun _ ht ↦
  (lt_min hx hy).trans_le ht.1

private lemma intervalIntegrable_inv_mul (ψ : ℝ → ℝ)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_pos : ∀ x, 0 < x → 0 < ψ x)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun t ↦ 1 / (t * ψ t)) volume x y := by
  refine ContinuousOn.intervalIntegrable ?_
  have hsub : uIcc x y ⊆ Ioi 0 := uIcc_subset_Ioi_of_pos_bounds hx hy
  refine ContinuousOn.div continuousOn_const
    (continuousOn_id.mul (hψ_cont.mono (hsub.trans Ioi_subset_Ici_self))) fun t ht ↦ ?_
  have htpos : 0 < t := hsub ht
  exact (mul_pos htpos (hψ_pos t htpos)).ne'

/-- `integralTime a₀ ψ` is strictly decreasing on `Ioc 0 a₀`. -/
theorem strictAntiOn_integralTime {a₀ : ℝ} (ψ : ℝ → ℝ)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_pos : ∀ x, 0 < x → 0 < ψ x) :
    StrictAntiOn (integralTime a₀ ψ) (Ioc 0 a₀) := by
  intro x hx y hy hxy
  have hsub : integralTime a₀ ψ x - integralTime a₀ ψ y = ∫ t in x..y, 1 / (t * ψ t) := by
    simp only [integralTime]
    have h1 := intervalIntegrable_inv_mul ψ hψ_cont hψ_pos hx.1 hy.1
    have h2 := intervalIntegrable_inv_mul ψ hψ_cont hψ_pos hy.1 (hx.1.trans hxy |>.trans_le hy.2)
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hpos : 0 < ∫ t in x..y, 1 / (t * ψ t) := by
    refine intervalIntegral.integral_pos hxy ?_ ?_ ?_
    · refine ContinuousOn.div continuousOn_const
        (continuousOn_id.mul (hψ_cont.mono (fun t ht ↦ (hx.1.trans_le ht.1).le))) fun t ht ↦ ?_
      exact (mul_pos (hx.1.trans_le ht.1) (hψ_pos t (hx.1.trans_le ht.1))).ne'
    · intro t ht
      exact (div_pos one_pos (mul_pos (hx.1.trans ht.1) (hψ_pos t (hx.1.trans ht.1)))).le
    · exact ⟨x, left_mem_Icc.mpr hxy.le,
        div_pos one_pos (mul_pos hx.1 (hψ_pos x hx.1))⟩
  linarith

/-- `integralTime a₀ ψ` is continuous on `Ioc 0 a₀`. -/
theorem continuousOn_integralTime {a₀ : ℝ} (ha₀ : 0 < a₀) (ψ : ℝ → ℝ)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_pos : ∀ x, 0 < x → 0 < ψ x) :
    ContinuousOn (integralTime a₀ ψ) (Ioc 0 a₀) := by
  intro x hx
  have hxc : x ∈ Icc (x / 2) a₀ := ⟨by linarith [hx.1], hx.2⟩
  have hInt : IntervalIntegrable (fun t ↦ 1 / (t * ψ t)) volume (x / 2) a₀ :=
    intervalIntegrable_inv_mul ψ hψ_cont hψ_pos (half_pos hx.1) ha₀
  have hcont_prim : ContinuousOn (fun y ↦ ∫ t in a₀..y, 1 / (t * ψ t)) (Icc (x / 2) a₀) := by
    have h1 := (intervalIntegral.continuousOn_primitive_interval' hInt
      Set.right_mem_uIcc).mono Set.Icc_subset_uIcc
    exact h1
  have hcont_g : ContinuousOn (integralTime a₀ ψ) (Icc (x / 2) a₀) := by
    refine hcont_prim.neg.congr fun y _ ↦ ?_
    rw [integralTime, intervalIntegral.integral_symm]; rfl
  have hnhds : Icc (x / 2) a₀ ∩ Ioc 0 a₀ ∈ 𝓝[Ioc 0 a₀] x := by
    rw [mem_nhdsWithin]
    refine ⟨Ioi (x / 2), isOpen_Ioi, half_lt_self hx.1, fun z hz ↦ ?_⟩
    exact ⟨⟨hz.1.le, hz.2.2⟩, hz.2⟩
  exact (hcont_g.mono inter_subset_left x ⟨hxc, hx⟩).mono_of_mem_nhdsWithin hnhds

/-- `integralTime a₀ ψ x → +∞` as `x → 0⁺` whenever `0 < ψ ≤ 1` on `(0, a₀]`. -/
theorem tendsto_integralTime_atTop {a₀ : ℝ} (ha₀ : 0 < a₀) (ψ : ℝ → ℝ)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_pos : ∀ x, 0 < x → 0 < ψ x)
    (hψ_le : ∀ x, 0 ≤ x → ψ x ≤ 1) :
    Tendsto (integralTime a₀ ψ) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log a₀ - Real.log x) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left _ (Real.log a₀) h1
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioc_mem_nhdsGT ha₀] with x hx
  have hinv_le : ∀ t ∈ Icc x a₀, (1 : ℝ) / t ≤ 1 / (t * ψ t) := fun t ht ↦ by
    have htpos : 0 < t := hx.1.trans_le ht.1
    have hmul : t * ψ t ≤ t * 1 := mul_le_mul_of_nonneg_left (hψ_le t htpos.le) htpos.le
    rw [mul_one] at hmul
    exact one_div_le_one_div_of_le (mul_pos htpos (hψ_pos t htpos)) hmul
  have hint_log : ∫ t in x..a₀, (1 : ℝ) / t = Real.log a₀ - Real.log x := by
    simp only [one_div]
    rw [integral_inv_of_pos hx.1 ha₀, Real.log_div ha₀.ne' hx.1.ne']
  calc
    Real.log a₀ - Real.log x = ∫ t in x..a₀, (1 : ℝ) / t := hint_log.symm
    _ ≤ ∫ t in x..a₀, 1 / (t * ψ t) :=
      intervalIntegral.integral_mono_on hx.2
        (ContinuousOn.intervalIntegrable fun t ht ↦ by
          have htpos : 0 < t := uIcc_subset_Ioi_of_pos_bounds hx.1 ha₀ ht
          exact (continuousAt_const.div continuousAt_id htpos.ne').continuousWithinAt)
        (intervalIntegrable_inv_mul ψ hψ_cont hψ_pos hx.1 ha₀)
        hinv_le

/-- Existence and uniqueness of the preimage under `integralTime a₀ ψ` for any `y ≥ 0`. -/
theorem existsUnique_integralTime_eq {a₀ : ℝ} (ha₀ : 0 < a₀) (ψ : ℝ → ℝ)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_pos : ∀ x, 0 < x → 0 < ψ x)
    (hψ_le : ∀ x, 0 ≤ x → ψ x ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    ∃! x ∈ Ioc 0 a₀, integralTime a₀ ψ x = y := by
  have htop := tendsto_integralTime_atTop ha₀ ψ hψ_cont hψ_pos hψ_le
  obtain ⟨x₁, hx₁_ge, hx₁_mem⟩ := ((htop.eventually_ge_atTop y).and (Ioc_mem_nhdsGT ha₀)).exists
  have hcont : ContinuousOn (integralTime a₀ ψ) (Icc x₁ a₀) :=
    (continuousOn_integralTime ha₀ ψ hψ_cont hψ_pos).mono
      (Icc_subset_Ioc_left hx₁_mem.1)
  have hy_mem : y ∈ Icc (integralTime a₀ ψ a₀) (integralTime a₀ ψ x₁) := by
    rw [integralTime_self]
    exact ⟨hy, hx₁_ge⟩
  obtain ⟨x, hx_icc, hx_eq⟩ := intermediate_value_Icc' hx₁_mem.2 hcont hy_mem
  refine ⟨x, ⟨Icc_subset_Ioc_left hx₁_mem.1 hx_icc, hx_eq⟩, ?_⟩
  intro z ⟨hz_mem, hz_eq⟩
  exact (strictAntiOn_integralTime ψ hψ_cont hψ_pos).injOn hz_mem
    (Icc_subset_Ioc_left hx₁_mem.1 hx_icc) (hz_eq.trans hx_eq.symm)

/-- Inverse `g⁻¹ : ℝ → ℝ` of `integralTime a₀ ψ` on `[0, ∞)` (set to `0` off `[0, ∞)`). -/
noncomputable def invIntegralTime (a₀ : ℝ) (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if _hy : 0 ≤ y then
    let _inst : Decidable (∃ x ∈ Ioc 0 a₀, integralTime a₀ ψ x = y) := Classical.propDecidable _
    if h : ∃ x ∈ Ioc 0 a₀, integralTime a₀ ψ x = y then
      Classical.choose h
    else 0
  else 0

/-- Definitional unfolding of `invIntegralTime`. -/
theorem invIntegralTime_def (a₀ : ℝ) (ψ : ℝ → ℝ) (y : ℝ) :
    invIntegralTime a₀ ψ y =
      if _hy : 0 ≤ y then
        let _inst : Decidable (∃ x ∈ Ioc 0 a₀, integralTime a₀ ψ x = y) := Classical.propDecidable _
        if h : ∃ x ∈ Ioc 0 a₀, integralTime a₀ ψ x = y then
          Classical.choose h
        else 0
      else 0 :=
  rfl

/-- Specification of `invIntegralTime` whenever `0 < a₀`, `0 ≤ y`, `ψ` is continuous on `[0, ∞)`,
strictly positive on `(0, ∞)`, and bounded above by `1` on `[0, ∞)`. -/
theorem invIntegralTime_spec {a₀ : ℝ} (ha₀ : 0 < a₀) (ψ : ℝ → ℝ)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_pos : ∀ x, 0 < x → 0 < ψ x)
    (hψ_le : ∀ x, 0 ≤ x → ψ x ≤ 1) {y : ℝ} (hy : 0 ≤ y) :
    invIntegralTime a₀ ψ y ∈ Ioc 0 a₀ ∧ integralTime a₀ ψ (invIntegralTime a₀ ψ y) = y := by
  classical
  obtain ⟨x, hx, -⟩ := existsUnique_integralTime_eq ha₀ ψ hψ_cont hψ_pos hψ_le hy
  have hex : ∃ x ∈ Ioc 0 a₀, integralTime a₀ ψ x = y := ⟨x, hx⟩
  unfold invIntegralTime
  split
  · exact Classical.choose_spec hex
  · exact absurd hy ‹_›

/-- Characterization `x ≤ invIntegralTime a₀ ψ y ↔ y ≤ integralTime a₀ ψ x` for
`x ∈ (0, a₀]` and `0 ≤ y`. -/
theorem le_invIntegralTime_iff {a₀ : ℝ} (ha₀ : 0 < a₀) (ψ : ℝ → ℝ)
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_pos : ∀ x, 0 < x → 0 < ψ x)
    (hψ_le : ∀ x, 0 ≤ x → ψ x ≤ 1) {x y : ℝ} (hx : x ∈ Ioc 0 a₀) (hy : 0 ≤ y) :
    x ≤ invIntegralTime a₀ ψ y ↔ y ≤ integralTime a₀ ψ x := by
  obtain ⟨hmem, heq⟩ := invIntegralTime_spec ha₀ ψ hψ_cont hψ_pos hψ_le hy
  have hanti := strictAntiOn_integralTime (a₀ := a₀) ψ hψ_cont hψ_pos
  conv_rhs => rw [← heq]
  exact (hanti.le_iff_ge hmem hx).symm

/-- Discrete Bihari–Butkovsky decay inequality: if `a : ℕ → ℝ` is a positive sequence satisfying
`a (n + 1) ≤ a n * (1 - ψ (a n))` for a continuous non-decreasing function `ψ : [0, ∞) → (-∞, 1]`
strictly positive on `(0, ∞)`, then `a n ≤ invIntegralTime (a 0) ψ n` for all `n : ℕ`. -/
theorem le_invIntegralTime_of_rec_le {a : ℕ → ℝ} {ψ : ℝ → ℝ}
    (ha_pos : ∀ n : ℕ, 0 < a n)
    (hrec : ∀ n : ℕ, a (n + 1) ≤ a n * (1 - ψ (a n)))
    (hψ_cont : ContinuousOn ψ (Ici 0)) (hψ_mono : MonotoneOn ψ (Ici 0))
    (hψ_pos : ∀ x : ℝ, 0 < x → 0 < ψ x)
    (hψ_le : ∀ x : ℝ, 0 ≤ x → ψ x ≤ 1) (n : ℕ) :
    a n ≤ invIntegralTime (a 0) ψ n := by
  have ha_anti : ∀ k : ℕ, a (k + 1) ≤ a k := fun k ↦ by
    have h1 : 1 - ψ (a k) ≤ 1 := sub_le_self 1 (hψ_pos (a k) (ha_pos k)).le
    exact (hrec k).trans (mul_le_of_le_one_right (ha_pos k).le h1)
  have ha_mem : ∀ k : ℕ, a k ∈ Ioc 0 (a 0) := fun k ↦ by
    refine ⟨ha_pos k, ?_⟩
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ha_anti k).trans ih
  have hstep : ∀ k : ℕ, (k : ℝ) ≤ integralTime (a 0) ψ (a k) := fun k ↦ by
    induction k with
    | zero => simp [integralTime_self]
    | succ k ih =>
      have hdiff : integralTime (a 0) ψ (a (k + 1)) - integralTime (a 0) ψ (a k) =
          ∫ t in (a (k + 1))..(a k), 1 / (t * ψ t) := by
        simp only [integralTime]
        have h1 := intervalIntegrable_inv_mul ψ hψ_cont hψ_pos (ha_pos (k + 1)) (ha_pos k)
        have h2 := intervalIntegrable_inv_mul ψ hψ_cont hψ_pos (ha_pos k) (ha_pos 0)
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hconst_le : ∀ t ∈ Icc (a (k + 1)) (a k),
          1 / (a k * ψ (a k)) ≤ 1 / (t * ψ t) := fun t ht ↦ by
        have htpos : 0 < t := (ha_pos (k + 1)).trans_le ht.1
        have hψt : ψ t ≤ ψ (a k) := hψ_mono htpos.le (ha_pos k).le ht.2
        have hmul : t * ψ t ≤ a k * ψ (a k) :=
          mul_le_mul ht.2 hψt (hψ_pos t htpos).le (ha_pos k).le
        exact one_div_le_one_div_of_le (mul_pos htpos (hψ_pos t htpos)) hmul
      have hint_ge : (a k - a (k + 1)) / (a k * ψ (a k)) ≤
          ∫ t in (a (k + 1))..(a k), 1 / (t * ψ t) := by
        have h1 := intervalIntegral.integral_mono_on (ha_anti k)
          intervalIntegrable_const
          (intervalIntegrable_inv_mul ψ hψ_cont hψ_pos (ha_pos (k + 1)) (ha_pos k))
          hconst_le
        simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, mul_comm,
          mul_assoc] using h1
      have hge1 : 1 ≤ (a k - a (k + 1)) / (a k * ψ (a k)) := by
        have hden : 0 < a k * ψ (a k) := mul_pos (ha_pos k) (hψ_pos (a k) (ha_pos k))
        rw [le_div_iff₀ hden, one_mul]
        linarith [hrec k]
      push_cast
      linarith
  exact (le_invIntegralTime_iff (ha_pos 0) ψ hψ_cont hψ_pos hψ_le (ha_mem n)
    (Nat.cast_nonneg n)).mpr (hstep n)

/-- Specialization of the discrete integral decay bound to the quadratic recurrence
`a (n + 1) ≤ a n * (1 - lam₂ * a n)` for `0 < lam₂ < 1` and `0 < a 0 ≤ 1`, yielding
`a n ≤ a 0 / (1 + a 0 * lam₂ * n)`. -/
theorem le_div_of_rec_le_mul {a : ℕ → ℝ} {lam₂ : ℝ} (hlam₂_pos : 0 < lam₂) (hlam₂_lt : lam₂ < 1)
    (ha_pos : ∀ n : ℕ, 0 < a n) (ha_zero_le : a 0 ≤ 1)
    (hrec : ∀ n : ℕ, a (n + 1) ≤ a n * (1 - lam₂ * a n)) (n : ℕ) :
    a n ≤ a 0 / (1 + a 0 * lam₂ * n) := by
  let ψ : ℝ → ℝ := fun t ↦ min (lam₂ * t) 1
  have hψ_cont : ContinuousOn ψ (Ici 0) :=
    ((continuous_const.mul continuous_id).min continuous_const).continuousOn
  have hψ_mono : MonotoneOn ψ (Ici 0) := fun x _ y _ hxy ↦
    min_le_min (mul_le_mul_of_nonneg_left hxy hlam₂_pos.le) le_rfl
  have hψ_pos : ∀ x, 0 < x → 0 < ψ x := fun x hx ↦ lt_min (mul_pos hlam₂_pos hx) one_pos
  have hψ_le : ∀ x, 0 ≤ x → ψ x ≤ 1 := fun x _ ↦ min_le_right _ _
  have hrec' : ∀ k, a (k + 1) ≤ a k * (1 - ψ (a k)) := fun k ↦ by
    have hk_le : a k ≤ 1 := by
      induction k with
      | zero => exact ha_zero_le
      | succ k ih =>
        have h1 : 1 - lam₂ * a k ≤ 1 := sub_le_self 1 (mul_pos hlam₂_pos (ha_pos k)).le
        exact (hrec k).trans ((mul_le_of_le_one_right (ha_pos k).le h1).trans ih)
    have hmin : ψ (a k) = lam₂ * a k := min_eq_left (by nlinarith)
    simpa [hmin] using hrec k
  have hlem := le_invIntegralTime_of_rec_le ha_pos hrec' hψ_cont hψ_mono hψ_pos hψ_le n
  let xstar : ℝ := a 0 / (1 + a 0 * lam₂ * n)
  have hden_pos : 0 < 1 + a 0 * lam₂ * n := by positivity [ha_pos 0]
  have hxstar_mem : xstar ∈ Ioc 0 (a 0) := by
    refine ⟨div_pos (ha_pos 0) hden_pos, ?_⟩
    exact div_le_self (ha_pos 0).le
      (by linarith [mul_nonneg (ha_pos 0).le (mul_nonneg hlam₂_pos.le (Nat.cast_nonneg n))])
  have hint_eq : integralTime (a 0) ψ xstar = n := by
    have hcongr : ∀ t ∈ uIcc xstar (a 0), 1 / (t * ψ t) = (1 / lam₂) * t ^ (-2 : ℝ) := fun t ht ↦ by
      rw [uIcc_of_le hxstar_mem.2] at ht
      have htpos : 0 < t := hxstar_mem.1.trans_le ht.1
      have htle : t ≤ 1 := ht.2.trans ha_zero_le
      have hmin : ψ t = lam₂ * t := min_eq_left (by nlinarith)
      rw [hmin]
      have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast]
      rw [hrpow]
      field_simp [htpos.ne', hlam₂_pos.ne']
    have h0_notin : (0 : ℝ) ∉ uIcc xstar (a 0) := fun h0 ↦
      (uIcc_subset_Ioi_of_pos_bounds hxstar_mem.1 (ha_pos 0) h0).ne rfl
    rw [integralTime_def, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0_notin⟩)]
    have hpow1 : a 0 ^ (-2 + 1 : ℝ) = (a 0)⁻¹ := by
      rw [show (-2 + 1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hpow2 : xstar ^ (-2 + 1 : ℝ) = xstar⁻¹ := by
      rw [show (-2 + 1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [hpow1, hpow2]
    dsimp only [xstar]
    field_simp [hlam₂_pos.ne', (ha_pos 0).ne', hden_pos.ne']
    ring
  have hinv_eq : invIntegralTime (a 0) ψ n = xstar := by
    have huniq := existsUnique_integralTime_eq (ha_pos 0) ψ hψ_cont hψ_pos hψ_le (Nat.cast_nonneg n)
    have hspec := invIntegralTime_spec (ha_pos 0) ψ hψ_cont hψ_pos hψ_le (Nat.cast_nonneg n)
    exact huniq.unique hspec ⟨hxstar_mem, hint_eq⟩
  rwa [hinv_eq] at hlem

end Lemma1

end Papers.arxiv_2105_09677
