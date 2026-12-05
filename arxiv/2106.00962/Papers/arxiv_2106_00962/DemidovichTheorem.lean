module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Convergent dynamics of
   optimal nonlinear damping control", arXiv:2106.00962 (v1), https://arxiv.org/abs/2106.00962.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00962.Defs
public import Papers.arxiv_2106_00962.ConvergentDynamics
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Demidovich's Convergence Theorem (`arXiv:2106.00962v1`, Section 2.1, Theorem 1)

Proof of Theorem 1 of Michael Ruderman,
*Convergent dynamics of optimal nonlinear damping control* (`arXiv:2106.00962v1`), **without** any
global Lipschitz hypothesis on $f$, inside `namespace Papers.arxiv_2106_00962` under standard
Lean axioms (`Automatica2021_mr_v1.tex`, lines 142–235):

* **Forward existence (no global Lipschitz)**: `exists_forwardSolution_Ico_of_demidovich` and
  `exists_nonautForwardSolution_of_demidovich` via Cauchy--Peano local existence, local forward
  uniqueness, and compact-interval ultimate boundedness.
* **Theorem 1**: `isExponentiallyConvergentSystem_of_demidovich`,
  `isConvergentSystem_of_demidovich`, and the `2 ≤ n` specialization
  `isConvergentSystem_of_demidovich_of_two_le` via uniform geometric Cauchy convergence and FTC.
* **`EuclideanSpace ℝ (Fin n)` bridge & benchmark witness**: norm-equivalence bridges and the
  $2$-dimensional non-autonomous forced witness `demidovichPlanarForcedField`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2106_00962

/-! ### 1. Forward existence under Demidovich's Jacobian condition (no global Lipschitz) -/

section DemidovichThm

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
  {Jf : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ}

/-- **Finite-horizon forward existence under Demidovich's condition (no global Lipschitz)**:
every `(t₀, x₀)` admits a solution on `Ioo (t₀ - δ) T` for any `T > t₀`. -/
theorem exists_forwardSolution_Ico_of_demidovich [NeZero n] (hP : P.PosDef)
    (hf_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) (hf0 : ∀ t : ℝ, ‖f 0 t‖ ≤ B)
    (t₀ : ℝ) (x₀ : Fin n → ℝ) {T : ℝ} (hT : t₀ < T) :
    ∃ δ > 0, ∃ γ : ℝ → (Fin n → ℝ), γ t₀ = x₀ ∧
      ∀ t ∈ Ioo (t₀ - δ) T, HasDerivAt γ (f (γ t) t) t := by
  obtain ⟨c₁, hc₁, _, _, hray⟩ := exists_pos_rayleigh_bounds_of_posDef hP
  obtain ⟨R, _, hult⟩ := demidovichQuadraticForm_le_max_on_Icc_of_norm_zero_le hP hf hJ hf0
  let M_stay : ℝ := Real.sqrt (max (demidovichQuadraticForm P x₀) R / c₁)
  have hnorm_of_quad : ∀ v : Fin n → ℝ,
      demidovichQuadraticForm P v ≤ max (demidovichQuadraticForm P x₀) R → ‖v‖ ≤ M_stay :=
    fun v hv ↦ (Real.sqrt_sq (norm_nonneg v)).symm.trans_le <| Real.sqrt_le_sqrt <|
      (le_div_iff₀ hc₁).mpr (by rw [mul_comm]; exact (hray v).1.trans hv)
  have hx₀_stay : ‖x₀‖ ≤ M_stay := hnorm_of_quad x₀ (le_max_left _ _)
  obtain ⟨L_box, hL_box⟩ := ((isCompact_closedBall (0 : Fin n → ℝ) (M_stay + 1)).prod
    (isCompact_Icc (a := t₀ - 1) (b := T + 1))).exists_bound_of_continuousOn hf_cont.continuousOn
  let L : ℝ := max L_box 0
  have hL_nonneg : 0 ≤ L := le_max_right _ _
  have hf_box : ∀ t ∈ Icc (t₀ - 1) (T + 1), ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) (M_stay + 1),
      ‖f x t‖ ≤ L := fun t ht x hx ↦ (hL_box (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)
  let h : ℝ := min (1 / 4 : ℝ) (1 / (2 * (L + 1)))
  have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
  have hh_le_quarter : h ≤ 1 / 4 := min_le_left _ _
  have hL_mul : L * (2 * h) ≤ 1 := by
    have h1 : h * (2 * (L + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L + 1))).mp (min_le_right _ _)
    have h2h : 2 * h ≤ 1 / (L + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left h2h hL_nonneg).trans <|
      by rw [mul_one_div]; exact (div_le_one (by linarith)).mpr (by linarith)
  let N : ℕ := Nat.ceil ((T - t₀) / h)
  have hN_ge : T ≤ t₀ + (N : ℝ) * h := by
    linarith [(div_le_iff₀ hh_pos).mp (Nat.le_ceil ((T - t₀) / h))]
  have hN_lt : t₀ + ((N : ℝ) + 2) * h ≤ T + 1 := by
    have h1 := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_pos (sub_pos.mpr hT) hh_pos).le) hh_pos
    rw [add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at h1
    linarith
  have hF_cont : Continuous (Function.uncurry fun t y ↦ f y t) := hf_cont.comp continuous_swap
  have hstep_peano : ∀ (t_c : ℝ) (x_c : Fin n → ℝ),
      t₀ - 1 ≤ t_c - h → t_c + 2 * h ≤ T + 1 → ‖x_c‖ ≤ M_stay →
      ∃ ψ : ℝ → (Fin n → ℝ), ψ t_c = x_c ∧
        ∀ t ∈ Ioo (t_c - h) (t_c + 2 * h), HasDerivAt ψ (f (ψ t) t) t := by
    intro t_c x_c hlo hhi hx_c
    have hball_sub : Metric.closedBall x_c 1 ⊆ Metric.closedBall (0 : Fin n → ℝ) (M_stay + 1) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      linarith [show ‖y‖ ≤ ‖y - x_c‖ + ‖x_c‖ by simpa using norm_add_le (y - x_c) x_c]
    have hmul : L * max ((t_c + 2 * h) - t_c) (t_c - (t_c - h)) ≤ 1 := by
      rwa [show (t_c + 2 * h) - t_c = 2 * h by ring, show t_c - (t_c - h) = h by ring,
        max_eq_left (by linarith)]
    obtain ⟨ψ, _, hψ_init, _, hψ_deriv⟩ :=
      ODE.exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn (f := fun t y ↦ f y t)
        (tmin := t_c - h) (tmax := t_c + 2 * h) (t₀ := t_c) (a := 1) (L := L) (x₀ := x_c)
        ⟨by linarith, by linarith⟩ zero_le_one hL_nonneg hmul hF_cont.continuousOn
        (fun t ht x hx ↦ hf_box t ⟨hlo.trans ht.1, ht.2.trans hhi⟩ x (hball_sub hx))
    exact ⟨ψ, hψ_init, hψ_deriv⟩
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ φ : ℝ → (Fin n → ℝ), φ t₀ = x₀ ∧
        ∀ t ∈ Ioo (t₀ - h) (t₀ + ((k : ℝ) + 2) * h), HasDerivAt φ (f (φ t) t) t := by
    intro k; induction k with
    | zero =>
      intro _
      have hhi : t₀ + 2 * h ≤ T + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      simpa using hstep_peano t₀ x₀ (by linarith) hhi hx₀_stay
    | succ k ih =>
      intro hkN
      obtain ⟨φ, hφ_init, hφ_deriv⟩ := ih (Nat.le_of_succ_le hkN)
      let t_mid : ℝ := t₀ + ((k : ℝ) + 1) * h
      have ht_mid_gt : t₀ < t_mid := by dsimp [t_mid]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hsub_mid : Icc t₀ t_mid ⊆ Ioo (t₀ - h) (t₀ + ((k : ℝ) + 2) * h) := fun s hs ↦
        ⟨by linarith [hs.1], by dsimp [t_mid] at hs; linarith [hs.2]⟩
      have hx_mid_stay : ‖φ t_mid‖ ≤ M_stay := hnorm_of_quad (φ t_mid) <| by
        rw [← hφ_init]
        exact hult t₀ t_mid φ
          (fun s hs ↦ (hφ_deriv s (hsub_mid hs)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hφ_deriv s (hsub_mid (Ico_subset_Icc_self hs))).hasDerivWithinAt)
          t_mid ⟨ht_mid_gt.le, le_rfl⟩
      have hk_le : ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hkN
      obtain ⟨ψ, hψ_init, hψ_deriv⟩ := hstep_peano t_mid (φ t_mid)
        (by dsimp [t_mid]; nlinarith [Nat.cast_nonneg (α := ℝ) k])
        (by dsimp [t_mid]; nlinarith) hx_mid_stay
      let φ' : ℝ → (Fin n → ℝ) := fun t ↦ if t < t_mid then φ t else ψ t
      have hagree : EqOn φ ψ (Ico t_mid (t₀ + ((k : ℝ) + 2) * h)) :=
        eqOn_Ico_of_hasDerivAt_demidovich hP hf hJ
          (fun s hs ↦ hφ_deriv s ⟨by linarith [hs.1], hs.2⟩)
          (fun s hs ↦ hψ_deriv s ⟨by linarith [hs.1], by dsimp [t_mid]; linarith [hs.2]⟩)
          hψ_init.symm
      refine ⟨φ', by simp [φ', ht_mid_gt, hφ_init], fun t ht ↦ ?_⟩
      by_cases hlt : t < t₀ + ((k : ℝ) + 2) * h
      · have heq : φ' =ᶠ[𝓝 t] φ := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo (t₀ - h) (t₀ + ((k : ℝ) + 2) * h), Ioo_mem_nhds ht.1 hlt, fun s hs ↦ by
            by_cases hsm : s < t_mid
            · simp [φ', hsm]
            · simp only [φ', hsm, ↓reduceIte]; exact (hagree ⟨not_lt.mp hsm, hs.2⟩).symm⟩
        have hd := (hφ_deriv t ⟨ht.1, hlt⟩).congr_of_eventuallyEq heq
        rwa [← heq.eq_of_nhds] at hd
      · have ht_gt : t_mid < t := by dsimp [t_mid]; linarith [not_lt.mp hlt]
        have ht_hi : t < t_mid + 2 * h := by
          have h2 := ht.2; push_cast at h2; dsimp [t_mid]; linarith
        have heq : φ' =ᶠ[𝓝 t] ψ := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo t_mid (t_mid + 2 * h), Ioo_mem_nhds ht_gt ht_hi, fun s hs ↦ by
            simp [φ', not_lt.mpr hs.1.le]⟩
        have hd := (hψ_deriv t ⟨by linarith, ht_hi⟩).congr_of_eventuallyEq heq
        rwa [← heq.eq_of_nhds] at hd
  obtain ⟨φ, hφ_init, hφ_deriv⟩ := hind N le_rfl
  exact ⟨h, hh_pos, φ, hφ_init, fun t ht ↦ hφ_deriv t ⟨ht.1, by nlinarith [ht.2]⟩⟩

/-- **Global forward existence under Demidovich's condition (no global Lipschitz)**:
every `(t₀, x₀)` admits a forward solution on `[t₀, ∞)`. -/
theorem exists_nonautForwardSolution_of_demidovich [NeZero n] (hP : P.PosDef)
    (hf_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) (hf0 : ∀ t : ℝ, ‖f 0 t‖ ≤ B)
    (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    ∃ γ : ℝ → (Fin n → ℝ), γ t₀ = x₀ ∧ IsNonautForwardSolution f t₀ γ := by
  choose δ hδ_pos γSeq hγ_init hγ_deriv using fun m : ℕ ↦
    exists_forwardSolution_Ico_of_demidovich hP hf_cont hf hJ hf0 t₀ x₀
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : t₀ < t₀ + ((m : ℝ) + 1))
  have hcompat : ∀ {m k : ℕ}, m ≤ k →
      EqOn (γSeq m) (γSeq k) (Ico t₀ (t₀ + ((m : ℝ) + 1))) := fun {m k} hmk ↦ by
    have hmk' : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
    exact eqOn_Ico_of_hasDerivAt_demidovich hP hf hJ
      (fun s hs ↦ hγ_deriv m s ⟨by linarith [hs.1, hδ_pos m], hs.2⟩)
      (fun s hs ↦ hγ_deriv k s ⟨by linarith [hs.1, hδ_pos k], by linarith [hs.2]⟩)
      (by rw [hγ_init m, hγ_init k])
  let γ : ℝ → (Fin n → ℝ) := fun t ↦ if t < t₀ then γSeq 0 t else γSeq (Nat.floor (t - t₀)) t
  refine ⟨γ, by simp [γ, hγ_init 0], isNonautForwardSolution_iff.mpr fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | hlt
  · have heq : γ =ᶠ[𝓝 t₀] γSeq 0 := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo (t₀ - δ 0) (t₀ + 1), Ioo_mem_nhds (by linarith [hδ_pos 0]) (by linarith), fun s hs ↦ by
        by_cases hst : s < t₀
        · simp [γ, hst]
        · have hfl : Nat.floor (s - t₀) = 0 := Nat.floor_eq_zero.mpr (by linarith [hs.2])
          simp [γ, hst, hfl]⟩
    have hd := (hγ_deriv 0 t₀ ⟨by linarith [hδ_pos 0], by linarith⟩).congr_of_eventuallyEq heq
    rwa [← heq.eq_of_nhds] at hd
  · let K : ℕ := Nat.floor (t - t₀) + 1
    have ht_lt_K : t < t₀ + (K : ℝ) := by
      have := Nat.lt_floor_add_one (t - t₀); dsimp [K]; push_cast; linarith
    have heq : γ =ᶠ[𝓝 t] γSeq K := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioo t₀ (t₀ + (K : ℝ)), Ioo_mem_nhds hlt ht_lt_K, fun s hs ↦ by
        have hst : ¬ s < t₀ := not_lt.mpr hs.1.le
        simp only [γ, hst, ↓reduceIte]
        have hfl_le : Nat.floor (s - t₀) ≤ K :=
          Nat.le_of_lt ((Nat.floor_lt (sub_nonneg.mpr hs.1.le)).mpr (by linarith [hs.2]))
        exact hcompat hfl_le ⟨hs.1.le, by linarith [Nat.lt_floor_add_one (s - t₀)]⟩⟩
    have hd := (hγ_deriv K t ⟨by linarith [hδ_pos K], by linarith⟩).congr_of_eventuallyEq heq
    rwa [← heq.eq_of_nhds] at hd

/-! ### 2. Demidovich's Theorem 1 (without global Lipschitz) -/

/-- **Theorem 1: Demidovich's Exponential and Uniform Convergence Theorem**
(without any global Lipschitz hypothesis on `f`). -/
theorem isExponentiallyConvergentSystem_of_demidovich [NeZero n] (hP : P.PosDef)
    (hf_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) (hf0 : ∀ t : ℝ, ‖f 0 t‖ ≤ B) :
    IsExponentiallyConvergentSystem f ∧ IsUniformlyConvergentSystem f ∧ IsConvergentSystem f := by
  obtain ⟨c₁, hc₁, _, _, hray⟩ := exists_pos_rayleigh_bounds_of_posDef hP
  obtain ⟨R, hR, hult⟩ := demidovichQuadraticForm_le_max_of_norm_zero_le hP hf hJ hf0
  obtain ⟨α, hα, β, hβ, hcontr⟩ := hasPairwiseExponentialContraction_of_demidovich hP hf hJ
  let M : ℝ := Real.sqrt (R / c₁)
  choose xSeq hxSeq_init hxSeq_sol using fun k : ℕ ↦
    exists_nonautForwardSolution_of_demidovich hP hf_cont hf hJ hf0 (-(k : ℝ)) 0
  have hxSeq_bound : ∀ (k : ℕ) {t : ℝ}, -(k : ℝ) ≤ t → ‖xSeq k t‖ ≤ M := fun k t ht ↦ by
    have hV := hult (-(k : ℝ)) (xSeq k) (hxSeq_sol k) t ht
    rw [hxSeq_init k, demidovichQuadraticForm_zero, max_eq_right hR] at hV
    exact (Real.sqrt_sq (norm_nonneg (xSeq k t))).symm.trans_le <| Real.sqrt_le_sqrt <|
      (le_div_iff₀ hc₁).mpr (by rw [mul_comm]; exact (hray (xSeq k t)).1.trans hV)
  have hstep : ∀ {T t : ℝ} {k : ℕ}, -T ≤ t → T ≤ (k : ℝ) →
      dist (xSeq k t) (xSeq (k + 1) t) ≤ (α * M * Real.exp (β * T)) * (Real.exp (-β)) ^ k := by
    intro T t k hT_le hTk
    rw [dist_eq_norm]
    have hk_le : -((k + 1 : ℕ) : ℝ) ≤ -(k : ℝ) := by push_cast; linarith
    have hcontr_k := (hasPairwiseExponentialContraction_iff.mp hcontr).2.2 (-(k : ℝ))
      (xSeq k) (xSeq (k + 1)) (hxSeq_sol k) ((hxSeq_sol (k + 1)).mono hk_le) t (by linarith)
    have hinit_diff : ‖xSeq k (-(k : ℝ)) - xSeq (k + 1) (-(k : ℝ))‖ ≤ M := by
      rw [hxSeq_init k, zero_sub, norm_neg]; exact hxSeq_bound (k + 1) hk_le
    have hexp_le : Real.exp (-β * (t - -(k : ℝ))) ≤ Real.exp (β * T) * (Real.exp (-β)) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hα.le) hinit_diff
      (norm_nonneg _) (by positivity)
    linarith
  have hr_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx_tendsto : ∀ t : ℝ, ∃ y : Fin n → ℝ, Tendsto (fun k ↦ xSeq k t) atTop (𝓝 y) := fun t ↦ by
    let K₀ : ℕ := Nat.ceil |t|
    have hK₀ : |t| ≤ (K₀ : ℝ) := Nat.le_ceil _
    have hcauchy : CauchySeq (fun j ↦ xSeq (j + K₀) t) :=
      cauchySeq_of_le_geometric (Real.exp (-β))
        (α * M * Real.exp (β * |t|) * (Real.exp (-β)) ^ K₀) hr_lt fun j ↦ by
          have h1 := hstep (T := |t|) (t := t) (k := j + K₀) (neg_abs_le t)
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
          rw [show j + K₀ + 1 = j + 1 + K₀ by omega, pow_add] at h1
          linarith
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    exact ⟨y, (tendsto_add_atTop_iff_nat K₀).mp hy⟩
  choose x_bar hx_bar_tendsto using hx_tendsto
  have hx_bar_bound : ∀ t : ℝ, ‖x_bar t‖ ≤ M := fun t ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (-t)
    exact le_of_tendsto (hx_bar_tendsto t).norm ((eventually_ge_atTop N).mono fun k hk ↦
      hxSeq_bound k (by have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith))
  have hunif : ∀ T : ℝ, 0 < T → TendstoUniformlyOn xSeq x_bar atTop (Icc (-T) T) := fun T _ ↦ by
    let K₀ : ℕ := Nat.ceil T
    have hK₀ : T ≤ (K₀ : ℝ) := Nat.le_ceil T
    have htail : ∀ k ≥ K₀, ∀ t ∈ Icc (-T) T, dist (xSeq k t) (x_bar t) ≤
        (α * M * Real.exp (β * T)) * (Real.exp (-β)) ^ k / (1 - Real.exp (-β)) := by
      intro k hk t ht
      have hshift : ∀ j : ℕ, dist (xSeq (j + k) t) (xSeq ((j + 1) + k) t) ≤
          (α * M * Real.exp (β * T) * (Real.exp (-β)) ^ k) * (Real.exp (-β)) ^ j := fun j ↦ by
        have hk' : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have h1 := hstep (T := T) (t := t) (k := j + k) ht.1
          (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
        rw [show j + k + 1 = (j + 1) + k by omega, pow_add] at h1
        linarith
      simpa [pow_zero, mul_one] using dist_le_of_le_geometric_of_tendsto (Real.exp (-β))
        (α * M * Real.exp (β * T) * (Real.exp (-β)) ^ k) hr_lt hshift
        ((tendsto_add_atTop_iff_nat k).mpr (hx_bar_tendsto t)) 0
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend0 : Tendsto (fun k : ℕ ↦
        (α * M * Real.exp (β * T)) * (Real.exp (-β)) ^ k / (1 - Real.exp (-β))) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-β)).le hr_lt
      simpa using (hpow.const_mul (α * M * Real.exp (β * T))).div_const (1 - Real.exp (-β))
    filter_upwards [eventually_ge_atTop K₀, htend0.eventually (Iio_mem_nhds hε)] with k hk hlt t ht
    rw [dist_comm]; exact (htail k hk t ht).trans_lt hlt
  have hx_bar_sol : IsNonautGlobalSolution f x_bar := isNonautGlobalSolution_iff.mpr fun t ↦ by
    let T : ℝ := |t| + 1
    have hT_pos : 0 < T := by positivity
    let K₀ : ℕ := Nat.ceil T
    have hK₀ : T ≤ (K₀ : ℝ) := Nat.le_ceil T
    have hxSeq_cont : ∀ k ≥ K₀, ContinuousOn (xSeq k) (Icc (-T) T) := fun k hk s hs ↦
      (isNonautForwardSolution_iff.mp (hxSeq_sol k) s (by
        have : (K₀ : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr hk; linarith [hs.1])).continuousAt.continuousWithinAt
    have hx_bar_cont : ContinuousOn x_bar (Icc (-T) T) :=
      (hunif T hT_pos).continuousOn ((eventually_ge_atTop K₀).frequently.mono hxSeq_cont)
    have hf_uc : UniformContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2)
        (Metric.closedBall (0 : Fin n → ℝ) M ×ˢ Icc (-T) T) :=
      ((isCompact_closedBall (0 : Fin n →
        ℝ) M).prod isCompact_Icc).uniformContinuousOn_of_continuous
        hf_cont.continuousOn
    have hf_unif : TendstoUniformlyOn (fun k s ↦ f (xSeq k s) s) (fun s ↦ f (x_bar s) s)
        atTop (Icc (-T) T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hf_uc ε hε
      filter_upwards [eventually_ge_atTop K₀,
        Metric.tendstoUniformlyOn_iff.mp (hunif T hT_pos) δ hδ] with k hk hclose s hs
      have hks : -(k : ℝ) ≤ s := by
        have : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith [hs.1]
      exact hδ_uc (x_bar s, s) ⟨by simp [hx_bar_bound s], hs⟩
        (xSeq k s, s) ⟨by simp [hxSeq_bound k hks], hs⟩
        (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hclose s hs)
    have hcomp_cont : ContinuousOn (fun s ↦ f (x_bar s) s) (Icc (-T) T) :=
      hf_cont.comp_continuousOn (hx_bar_cont.prodMk continuousOn_id)
    have hftc_eq : ∀ u ∈ Icc (-T) T, x_bar u = x_bar (-T) + ∫ s in (-T)..u, f (x_bar s) s := by
      intro u hu
      have hsub_u : uIcc (-T) u ⊆ Icc (-T) T := uIcc_subset_Icc ⟨by linarith, by linarith⟩ hu
      have h_int_lim : Tendsto (fun k ↦ ∫ s in (-T)..u, f (xSeq k s) s)
          atTop (𝓝 (∫ s in (-T)..u, f (x_bar s) s)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hden : 0 < 2 * T + 1 := by linarith
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hf_unif (ε / (2 * T + 1)) (div_pos hε hden))
        refine ⟨max K₀ N₁, fun k hk ↦ ?_⟩
        have hint_k : IntervalIntegrable (fun s ↦ f (xSeq k s) s) volume (-T) u :=
          (hf_cont.comp_continuousOn
            ((hxSeq_cont k (le_of_max_le_left hk)).prodMk continuousOn_id)).mono hsub_u
            |>.intervalIntegrable
        rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_k
          ((hcomp_cont.mono hsub_u).intervalIntegrable)]
        have hnorm_le : ‖∫ s in (-T)..u, (f (xSeq k s) s - f (x_bar s) s)‖ ≤
            (ε / (2 * T + 1)) * |u - (-T)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
            rw [← dist_eq_norm, dist_comm]
            exact (hN₁ k (le_of_max_le_right hk) s (hsub_u (uIoc_subset_uIcc hs))).le
        have habs : |u - (-T)| ≤ 2 * T := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        calc ‖∫ s in (-T)..u, (f (xSeq k s) s - f (x_bar s) s)‖
          _ ≤ (ε / (2 * T + 1)) * (2 * T) :=
              hnorm_le.trans (mul_le_mul_of_nonneg_left habs (div_pos hε hden).le)
          _ < (ε / (2 * T + 1)) * (2 * T + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden)
          _ = ε := div_mul_cancel₀ ε hden.ne'
      have h_ev_eq : ∀ᶠ k in atTop,
          (∫ s in (-T)..u, f (xSeq k s) s) = xSeq k u - xSeq k (-T) := by
        filter_upwards [eventually_ge_atTop K₀] with k hk
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦
          isNonautForwardSolution_iff.mp (hxSeq_sol k) s (by
            have : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith [(hsub_u hs).1])) ?_
        exact (hf_cont.comp_continuousOn
          ((hxSeq_cont k hk).prodMk continuousOn_id)).mono hsub_u |>.intervalIntegrable
      have hEq := tendsto_nhds_unique (h_int_lim.congr' h_ev_eq)
        ((hx_bar_tendsto u).sub (hx_bar_tendsto (-T)))
      rw [hEq]; abel
    have ht_lo : -T < t := by dsimp [T]; linarith [neg_abs_le t]
    have ht_hi : t < T := by dsimp [T]; linarith [le_abs_self t]
    have hderiv_int : HasDerivAt (fun u ↦ x_bar (-T) + ∫ s in (-T)..u, f (x_bar s) s)
        (f (x_bar t) t) t := by
      have hint : IntervalIntegrable (fun s ↦ f (x_bar s) s) volume (-T) t :=
        (hcomp_cont.mono
          (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨ht_lo.le, ht_hi.le⟩)).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter (fun s ↦ f (x_bar s) s) (𝓝 t) volume :=
        (hcomp_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨ht_lo, ht_hi⟩
      simpa using (intervalIntegral.integral_hasDerivAt_right hint hmeas
        (hcomp_cont.continuousAt (Icc_mem_nhds ht_lo ht_hi))).const_add (x_bar (-T))
    exact hderiv_int.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Icc (-T) T, Icc_mem_nhds ht_lo ht_hi, hftc_eq⟩)
  have hfull := isExponentiallyConvergentSystem_of_hasPairwiseExponentialContraction hcontr
    (isBoundedNonautGlobalSolution_iff.mpr ⟨hx_bar_sol, M, Real.sqrt_nonneg _, hx_bar_bound⟩)
  exact ⟨hfull.2.2.1, hfull.2.2.2.1, hfull.2.2.2.2⟩

/-- **Theorem 1: Demidovich's Convergence Theorem** (no global Lipschitz). -/
theorem isConvergentSystem_of_demidovich [NeZero n] (hP : P.PosDef)
    (hf_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) (hf0 : ∀ t : ℝ, ‖f 0 t‖ ≤ B) :
    IsConvergentSystem f :=
  (isExponentiallyConvergentSystem_of_demidovich hP hf_cont hf hJ hf0).2.2

/-- **Dimension `2 ≤ n` specialization of Demidovich's Theorem 1** ($2 \le n < \infty$). -/
theorem isConvergentSystem_of_demidovich_of_two_le (hn : 2 ≤ n) (hP : P.PosDef)
    (hf_cont : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
    (hf : ∀ (x : Fin n → ℝ) (t : ℝ),
      HasFDerivAt (fun y ↦ f y t) (Matrix.mulVecLin (Jf x t)).toContinuousLinearMap x)
    (hJ : IsUniformlyNegDefDemidovich P Jf) (hf0 : ∀ t : ℝ, ‖f 0 t‖ ≤ B) :
    IsExponentiallyConvergentSystem f ∧ IsUniformlyConvergentSystem f ∧ IsConvergentSystem f := by
  have : NeZero n := ⟨by omega⟩
  exact isExponentiallyConvergentSystem_of_demidovich hP hf_cont hf hJ hf0

end DemidovichThm

/-! ### 3. `EuclideanSpace ℝ (Fin n)` norm-equivalence bridge -/

/-- The sup norm on `Fin n → ℝ` is bounded above by the Euclidean `ℓ²` norm. -/
theorem norm_le_euclideanNorm {n : ℕ} (v : Fin n → ℝ) :
    ‖v‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [← Real.sqrt_sq (norm_nonneg (v i))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin n ↦ ‖v j‖ ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- The Euclidean `ℓ²` norm on `EuclideanSpace ℝ (Fin n)` is bounded by `Real.sqrt n * ‖v‖`. -/
theorem euclideanNorm_le_sqrt_mul_norm {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ≤ Real.sqrt n * ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2
      _ ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      _ = (n : ℝ) * ‖v‖ ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg v)])

/-- Equivalence of `IsUniformlyNegDefDemidovich` between `Fin n → ℝ` and
`EuclideanSpace ℝ (Fin n)`. -/
theorem isUniformlyNegDefDemidovich_iff_euclidean {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} {Jf : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsUniformlyNegDefDemidovich P Jf ↔
      ∃ c > 0, ∀ (x : Fin n → ℝ) (t : ℝ) (v : Fin n → ℝ),
        v ⬝ᵥ demidovichMatrix P (Jf x t) *ᵥ v ≤
          -c * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [isUniformlyNegDefDemidovich_iff]
  refine ⟨fun ⟨c, hc, hJ⟩ ↦ ⟨c / n, div_pos hc hn_pos, fun x t v ↦ ?_⟩,
    fun ⟨c, hc, hJ⟩ ↦ ⟨c, hc, fun x t v ↦ ?_⟩⟩
  · have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (euclideanNorm_le_sqrt_mul_norm v) 2
      rwa [mul_pow, Real.sq_sqrt hn_pos.le] at h1
    have hmul := mul_le_mul_of_nonpos_left hsq (show -(c / n) ≤ 0 by linarith [div_pos hc hn_pos])
    have heq : -(c / n) * ((n : ℝ) * ‖v‖ ^ 2) = -c * ‖v‖ ^ 2 := by field_simp [hn_pos.ne']
    linarith [hJ x t v]
  · nlinarith [hJ x t v, pow_le_pow_left₀ (norm_nonneg _) (norm_le_euclideanNorm v) 2]

/-- Equivalence of pairwise exponential contraction between `Fin n → ℝ` and
`EuclideanSpace ℝ (Fin n)`. -/
theorem hasPairwiseExponentialContraction_iff_euclidean {n : ℕ} [NeZero n]
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} :
    (∃ α β : ℝ, HasPairwiseExponentialContraction f α β) ↔
      ∃ α > 0, ∃ β > 0, ∀ (t₀ : ℝ) (x₁ x₂ : ℝ → (Fin n → ℝ)),
        IsNonautForwardSolution f t₀ x₁ → IsNonautForwardSolution f t₀ x₂ → ∀ t ≥ t₀,
          ‖(WithLp.toLp 2 (x₁ t - x₂ t) : EuclideanSpace ℝ (Fin n))‖ ≤
            α * Real.exp (-β * (t - t₀)) *
              ‖(WithLp.toLp 2 (x₁ t₀ - x₂ t₀) : EuclideanSpace ℝ (Fin n))‖ := by
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  constructor
  · rintro ⟨α, β, hcontr⟩
    rcases hasPairwiseExponentialContraction_iff.mp hcontr with ⟨hα, hβ, hbound⟩
    refine ⟨Real.sqrt n * α, mul_pos hsqn hα, β, hβ, fun t₀ x₁ x₂ hx₁ hx₂ t ht ↦ ?_⟩
    have h1 := (euclideanNorm_le_sqrt_mul_norm (x₁ t - x₂ t)).trans
      (mul_le_mul_of_nonneg_left (hbound t₀ x₁ x₂ hx₁ hx₂ t ht) hsqn.le)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_le_euclideanNorm (x₁ t₀ - x₂ t₀))
        (by positivity : 0 ≤ α * Real.exp (-β * (t - t₀)))) hsqn.le
    linarith
  · rintro ⟨α, hα, β, hβ, hbound⟩
    refine ⟨α * Real.sqrt n, β, hasPairwiseExponentialContraction_iff.mpr
      ⟨mul_pos hα hsqn, hβ, fun t₀ x₁ x₂ hx₁ hx₂ t ht ↦ ?_⟩⟩
    have h1 := (norm_le_euclideanNorm (x₁ t - x₂ t)).trans (hbound t₀ x₁ x₂ hx₁ hx₂ t ht)
    have h2 := mul_le_mul_of_nonneg_left
      (euclideanNorm_le_sqrt_mul_norm (x₁ t₀ - x₂ t₀)) (by positivity : 0 ≤
        α * Real.exp (-β * (t - t₀)))
    linarith

/-! ### 4. Intended-domain benchmark witness ($n = 2$ non-autonomous forced system) -/

/-- Explicit $2$-dimensional forced vector field $f(x, t) = -x + (\cos t, \sin t)^T$. -/
@[expose] noncomputable def demidovichPlanarForcedField (x : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  -x + ![Real.cos t, Real.sin t]

/-- Definitional expansion of `demidovichPlanarForcedField`. -/
theorem demidovichPlanarForcedField_def (x : Fin 2 → ℝ) (t : ℝ) :
    demidovichPlanarForcedField x t = -x + ![Real.cos t, Real.sin t] := rfl

/-- Periodic limit solution $\bar{x}(t) = \frac{1}{2}(\cos t + \sin t, \sin t - \cos t)^T$. -/
@[expose] noncomputable def demidovichPlanarForcedLimitTraj (t : ℝ) : Fin 2 → ℝ :=
  ![(1 / 2 : ℝ) * (Real.cos t + Real.sin t), (1 / 2 : ℝ) * (Real.sin t - Real.cos t)]

/-- Definitional expansion of `demidovichPlanarForcedLimitTraj`. -/
theorem demidovichPlanarForcedLimitTraj_def (t : ℝ) :
    demidovichPlanarForcedLimitTraj t =
      ![(1 / 2 : ℝ) * (Real.cos t + Real.sin t), (1 / 2 : ℝ) * (Real.sin t - Real.cos t)] := rfl

/-- Non-vacuity and intended-domain verification of Theorem 1 on
`demidovichPlanarForcedField`. -/
theorem demidovichPlanarForcedField_isExponentiallyConvergentSystem :
    demidovichPlanarForcedField 0 0 ≠ 0 ∧ (∀ t : ℝ, ‖demidovichPlanarForcedField 0 t‖ ≤ 1) ∧
      IsUniformlyNegDefDemidovich (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (fun _ _ ↦ -(1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      IsDemidovichLimitSolution demidovichPlanarForcedField demidovichPlanarForcedLimitTraj ∧
      IsExponentiallyConvergentSystem demidovichPlanarForcedField ∧
      IsUniformlyConvergentSystem demidovichPlanarForcedField ∧
      IsConvergentSystem demidovichPlanarForcedField := by
  have hf0_ne : demidovichPlanarForcedField 0 0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [demidovichPlanarForcedField_def] at h0
  have hf0_bound : ∀ t : ℝ, ‖demidovichPlanarForcedField 0 t‖ ≤ 1 := fun t ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i
      · simpa [demidovichPlanarForcedField_def] using Real.abs_cos_le_one t
      · simpa [demidovichPlanarForcedField_def] using Real.abs_sin_le_one t
  have hJ : IsUniformlyNegDefDemidovich (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ _ ↦ -(1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine isUniformlyNegDefDemidovich_iff.mpr ⟨1, zero_lt_one, fun _ _ v ↦ ?_⟩
    rw [show demidovichMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1) = -1 by
      ext i j; simp [demidovichMatrix_apply]; ring,
      Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
    have hsq := pow_le_pow_left₀ (norm_nonneg v) (norm_le_euclideanNorm v) 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two] at hsq
    have hnorm : ‖v‖ ^ 2 ≤ v 0 * v 0 + v 1 * v 1 := by simpa [sq] using hsq
    dsimp only [dotProduct]; rw [Fin.sum_univ_two]; linarith
  have hf_fderiv : ∀ (x : Fin 2 → ℝ) (t : ℝ), HasFDerivAt (fun y ↦ demidovichPlanarForcedField y t)
      (Matrix.mulVecLin (-(1 : Matrix (Fin 2) (Fin 2) ℝ))).toContinuousLinearMap x := fun x t ↦ by
    rw [show (Matrix.mulVecLin (-(1 : Matrix (Fin 2) (Fin 2) ℝ))).toContinuousLinearMap =
      -(ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) by ext v i; simp]
    exact (hasFDerivAt_id x).neg.add_const ![Real.cos t, Real.sin t]
  have htraj_sol : IsNonautGlobalSolution demidovichPlanarForcedField
      demidovichPlanarForcedLimitTraj := isNonautGlobalSolution_iff.mpr fun t ↦
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · dsimp [demidovichPlanarForcedLimitTraj, demidovichPlanarForcedField]
        exact (((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)).const_mul
          (1 / 2 : ℝ)).congr_deriv (by ring)
      · dsimp [demidovichPlanarForcedLimitTraj, demidovichPlanarForcedField]
        exact (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).const_mul
          (1 / 2 : ℝ)).congr_deriv (by ring)
  have htraj_neg : ∃ M₀ ≥ 0, ∀ t ≤ 0, ‖demidovichPlanarForcedLimitTraj t‖ ≤ M₀ := by
    refine ⟨1, zero_le_one, fun t _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
    fin_cases i
    · change |(1 / 2 : ℝ) * (Real.cos t + Real.sin t)| ≤ 1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t, abs_add_le (Real.cos t) (Real.sin t)]
    · change |(1 / 2 : ℝ) * (Real.sin t - Real.cos t)| ≤ 1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t, abs_sub (Real.sin t) (Real.cos t)]
  have hthm := isExponentiallyConvergentSystem_of_demidovich_of_exists_globalSolution
    Matrix.PosDef.one hf_fderiv hJ hf0_bound htraj_sol htraj_neg
  exact ⟨hf0_ne, hf0_bound, hJ, hthm.2.1, hthm.2.2.2.1, hthm.2.2.2.2.1, hthm.2.2.2.2.2⟩

end Papers.arxiv_2106_00962
