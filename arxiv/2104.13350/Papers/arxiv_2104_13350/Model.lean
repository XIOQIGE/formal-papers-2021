module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Doldo, Jamol Pender, "Queues with
   Updating Information: Finding the Amplitude of Oscillations", arXiv:2104.13350 (v1),
   https://arxiv.org/abs/2104.13350, DOI: https://doi.org/10.1142/S0218127422300063. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_13350.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Updating Queueing FDE System, Step Recurrence, Global Trajectories, and Conservation

Formalizes the $N$-dimensional updating queueing functional differential equation system
(``, ``), interval closed-form solutions (``), the
discrete update-step recurrence (``), global existence and uniqueness of
continuous trajectories from arbitrary initial queue lengths, discrete and continuous-time total
queue-length relaxation to $\rho = \lambda / \mu$, and nonnegativity invariance from Section 2 of
Philip Doldo and Jamol Pender, *Queues with Updating Information: Finding the Amplitude of
Oscillations* (`arXiv:2104.13350v1`).

## Main declarations

- Updating-queue FDE and interval closed form:
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol`,
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol.eq_on_Icc`,
  `Papers.arxiv_2104_13350.isUpdatingQueueSol_iff_piecewise_hasDerivAt`.
- Discrete step map and global trajectories:
  `Papers.arxiv_2104_13350.updatingQueueStep`,
  `Papers.arxiv_2104_13350.continuous_updatingQueueStep`,
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol.step_succ`,
  `Papers.arxiv_2104_13350.updatingQueueTraj`,
  `Papers.arxiv_2104_13350.isUpdatingQueueSol_updatingQueueTraj`,
  `Papers.arxiv_2104_13350.eqOn_updatingQueueTraj_of_isUpdatingQueueSol`.
- Total queue-length conservation and nonnegativity invariance:
  `Papers.arxiv_2104_13350.sum_updatingQueueStep_sub_rho`,
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol.sum_grid_sub_rho`,
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol.tendsto_sum_grid_atTop`,
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol.sum_sub_rho_eq_exp`,
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol.sum_eq_rho_of_init`,
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol.tendsto_sum_atTop`,
  `Papers.arxiv_2104_13350.IsUpdatingQueueSol.nonneg_of_nonneg`.

## Source correspondence

`deterministic_update_system.tex`, Section 2
(``, lines 171–225) and Section 3 (lines 592–597):
- $N$-dimensional FDE system `` (lines 173, 594) and two-dimensional specialization
  `` (line 184).
- Interval ODE reduction (line 193), closed-form interval solution `` (line 216),
  and discrete recurrence `` (line 223).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2104_13350

/-! ### 1. Updating Queueing FDE System and Discrete Step Map -/

section UpdatingQueueFDE

/-- Continuous solution predicate on $[0, \infty)$ for the $N$-dimensional updating queueing
functional differential equation $\dot{q}_i(t) = \lambda p_i(q(\Phi(t, \Delta))) - \mu q_i(t)$,
where $p_i(x) = \exp(-\theta x_i) / \sum_{j=1}^N \exp(-\theta x_j)$, expressed via continuity on
`[0, ∞)` and right-hand derivatives within `[t, ∞)` at every `t ≥ 0`. -/
def IsUpdatingQueueSol (N : ℕ) (lam μ θ Δ : ℝ) (q : ℝ → Fin N → ℝ) : Prop :=
  ContinuousOn q (Ici (0 : ℝ)) ∧
    ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ q s i)
        (lam * logitChoice θ (q (updateTime Δ t)) i - μ * q t i) (Ici t) t

/-- Definitional expansion of `IsUpdatingQueueSol`. -/
lemma isUpdatingQueueSol_def (N : ℕ) (lam μ θ Δ : ℝ) (q : ℝ → Fin N → ℝ) :
    IsUpdatingQueueSol N lam μ θ Δ q =
      (ContinuousOn q (Ici (0 : ℝ)) ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ q s i)
            (lam * logitChoice θ (q (updateTime Δ t)) i - μ * q t i) (Ici t) t) := by rfl

/-- Unfolding equivalence for `IsUpdatingQueueSol`. -/
@[simp, grind =]
lemma isUpdatingQueueSol_iff {N : ℕ} {lam μ θ Δ : ℝ} {q : ℝ → Fin N → ℝ} :
    IsUpdatingQueueSol N lam μ θ Δ q ↔
      ContinuousOn q (Ici (0 : ℝ)) ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N,
          HasDerivWithinAt (fun s ↦ q s i)
            (lam * logitChoice θ (q (updateTime Δ t)) i - μ * q t i) (Ici t) t := by rfl

/-- Interval closed-form formula: on $t \in [k\Delta, (k+1)\Delta]$, any solution of
`IsUpdatingQueueSol` with $\mu \neq 0$ and $\Delta > 0$ evolves as exponential relaxation toward
$(\lambda / \mu) p_i(q(k\Delta))$. -/
theorem IsUpdatingQueueSol.eq_on_Icc {N : ℕ} {lam μ θ Δ : ℝ} {q : ℝ → Fin N → ℝ}
    (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : μ ≠ 0) (hΔ : 0 < Δ) (k : ℕ)
    {t : ℝ} (ht : t ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) (i : Fin N) :
    q t i = q ((k : ℝ) * Δ) i * Real.exp (-μ * (t - (k : ℝ) * Δ)) +
      (lam / μ) * logitChoice θ (q ((k : ℝ) * Δ)) i *
        (1 - Real.exp (-μ * (t - (k : ℝ) * Δ))) := by
  have hk_nonneg : 0 ≤ (k : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg k) hΔ.le
  have hsub : Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) ⊆ Ici (0 : ℝ) :=
    fun _ hs ↦ hk_nonneg.trans hs.1
  have hcont : ContinuousOn (fun s ↦ q s i) (Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) :=
    ((continuous_apply i).comp_continuousOn hq.1).mono hsub
  have hderiv : ∀ s ∈ Ico ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ),
      HasDerivWithinAt (fun u ↦ q u i)
        (lam * logitChoice θ (q ((k : ℝ) * Δ)) i - μ * q s i) (Ici s) s := fun s hs ↦ by
    have hs0 : s ∈ Ici (0 : ℝ) := hsub ⟨hs.1, hs.2.le⟩
    simpa only [updateTime_eq_natCast_mul_of_mem_Ico hΔ k hs] using hq.2 s hs0 i
  rw [ode_soln_unique_of_hasDerivWithinAt_Ici hμ hcont hderiv ht]; ring

/-- Discrete update step map advancing queue lengths across one interval of length $\Delta$. -/
noncomputable def updatingQueueStep (lam μ θ Δ : ℝ) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i * Real.exp (-μ * Δ) + (lam / μ) * logitChoice θ x i * (1 - Real.exp (-μ * Δ))

/-- Definitional expansion of `updatingQueueStep`. -/
lemma updatingQueueStep_def (lam μ θ Δ : ℝ) {N : ℕ} (x : Fin N → ℝ) :
    updatingQueueStep lam μ θ Δ x = fun i ↦
      x i * Real.exp (-μ * Δ) + (lam / μ) * logitChoice θ x i * (1 - Real.exp (-μ * Δ)) := by rfl

/-- Pointwise evaluation of `updatingQueueStep`. -/
@[simp, grind =]
lemma updatingQueueStep_apply (lam μ θ Δ : ℝ) {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    updatingQueueStep lam μ θ Δ x i =
      x i * Real.exp (-μ * Δ) + (lam / μ) * logitChoice θ x i * (1 - Real.exp (-μ * Δ)) := by rfl

/-- Continuity of the discrete update step map `updatingQueueStep`. -/
theorem continuous_updatingQueueStep (lam μ θ Δ : ℝ) {N : ℕ} [NeZero N] :
    Continuous (updatingQueueStep lam μ θ Δ (N := N)) := by
  refine continuous_pi fun i ↦ ?_
  simp_rw [updatingQueueStep_apply]
  exact ((continuous_apply i).mul continuous_const).add
    ((continuous_const.mul (continuous_logitChoice θ i)).mul continuous_const)

/-- Discrete step recurrence: for any solution of `IsUpdatingQueueSol` with $\mu \neq 0$ and
$\Delta > 0$, $q((k+1)\Delta) = \mathrm{updatingQueueStep}(q(k\Delta))$. -/
theorem IsUpdatingQueueSol.step_succ {N : ℕ} {lam μ θ Δ : ℝ} {q : ℝ → Fin N → ℝ}
    (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : μ ≠ 0) (hΔ : 0 < Δ) (k : ℕ) :
    q (((k + 1 : ℕ) : ℝ) * Δ) = updatingQueueStep lam μ θ Δ (q ((k : ℝ) * Δ)) := by
  ext i
  have hle : (k : ℝ) * Δ ≤ ((k + 1 : ℕ) : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔ.le
  have hmem : ((k + 1 : ℕ) : ℝ) * Δ ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) := ⟨hle, le_rfl⟩
  have h := hq.eq_on_Icc hμ hΔ k hmem i
  have hdiff : ((k + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ = Δ := by push_cast; ring
  rwa [hdiff] at h

/-- Characterization of `IsUpdatingQueueSol` via continuity on `[0, ∞)` and two-sided
derivatives on every open interval `(kΔ, (k+1)Δ)`. -/
theorem isUpdatingQueueSol_iff_piecewise_hasDerivAt {N : ℕ} {lam μ θ Δ : ℝ}
    (hμ : μ ≠ 0) (hΔ : 0 < Δ) {q : ℝ → Fin N → ℝ} :
    IsUpdatingQueueSol N lam μ θ Δ q ↔
      ContinuousOn q (Ici (0 : ℝ)) ∧
        ∀ k : ℕ, ∀ t ∈ Ioo ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ), ∀ i : Fin N,
          HasDerivAt (fun s ↦ q s i)
            (lam * logitChoice θ (q (updateTime Δ t)) i - μ * q t i) t := by
  constructor
  · intro hq
    refine ⟨hq.1, fun k t ht i ↦ ?_⟩
    have hqt : q t i = ProbabilityTheory.affineRelaxationFrom (q ((k : ℝ) * Δ) i)
        (lam * logitChoice θ (q ((k : ℝ) * Δ)) i) μ ((k : ℝ) * Δ) t := by
      rw [hq.eq_on_Icc hμ hΔ k (Ioo_subset_Icc_self ht) i, ode_soln_eq_explicit]; ring
    have heq : (fun s ↦ q s i) =ᶠ[𝓝 t]
        ProbabilityTheory.affineRelaxationFrom (q ((k : ℝ) * Δ) i)
          (lam * logitChoice θ (q ((k : ℝ) * Δ)) i) μ ((k : ℝ) * Δ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [hq.eq_on_Icc hμ hΔ k (Ioo_subset_Icc_self hs) i, ode_soln_eq_explicit]; ring
    have hd := (ProbabilityTheory.hasDerivAt_affineRelaxationFrom hμ (q ((k : ℝ) * Δ) i)
      (lam * logitChoice θ (q ((k : ℝ) * Δ)) i) ((k : ℝ) * Δ) t).congr_of_eventuallyEq heq
    rw [updateTime_eq_natCast_mul_of_mem_Ico hΔ k ⟨ht.1.le, ht.2⟩, hqt]
    exact hd
  · rintro ⟨hcont, hpiece⟩
    refine ⟨hcont, fun t (ht : 0 ≤ t) i ↦ ?_⟩
    set k : ℕ := Int.toNat ⌊t / Δ⌋
    have ht_ico : t ∈ Ico ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) := mem_Ico_natFloor hΔ ht
    have hsub : Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) ⊆ Ici (0 : ℝ) := fun _ hs ↦
      (mul_nonneg (Nat.cast_nonneg k) hΔ.le).trans hs.1
    let f : ℝ → ℝ := ProbabilityTheory.affineRelaxationFrom (q ((k : ℝ) * Δ) i)
      (lam * logitChoice θ (q ((k : ℝ) * Δ)) i) μ ((k : ℝ) * Δ)
    let g : ℝ → ℝ := fun s ↦ q s i - f s
    have hcont_i : ContinuousOn (fun s ↦ q s i) (Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) :=
      ((continuous_apply i).comp_continuousOn hcont).mono hsub
    have hg_cont : ContinuousOn g (Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) :=
      hcont_i.sub (ProbabilityTheory.continuous_affineRelaxationFrom _ _ _ _).continuousOn
    have hg_deriv : ∀ s ∈ Ioo ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ),
        HasDerivAt g (-μ * g s) s := fun s hs ↦ by
      have hqs := hpiece k s hs i
      rw [updateTime_eq_natCast_mul_of_mem_Ico hΔ k ⟨hs.1.le, hs.2⟩] at hqs
      have hfs : HasDerivAt f (lam * logitChoice θ (q ((k : ℝ) * Δ)) i - μ * f s) s :=
        ProbabilityTheory.hasDerivAt_affineRelaxationFrom hμ _ _ _ s
      refine (hqs.sub hfs).congr_deriv ?_
      dsimp [g]; ring
    have hg_zero : ∀ s ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ), g s = 0 := by
      intro s hs
      rcases hs.1.eq_or_lt with hleft | hgt
      · rw [← hleft]; simp [g, f]
      · let h : ℝ → ℝ := fun u ↦ Real.exp (μ * u) * g u
        have hh_cont : ContinuousOn h (Icc ((k : ℝ) * Δ) s) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            hg_cont).mono (Icc_subset_Icc_right hs.2)
        have hh_deriv : ∀ u ∈ Ioo ((k : ℝ) * Δ) s, HasDerivAt h 0 u := fun u hu ↦ by
          have he : HasDerivAt (fun x : ℝ ↦ Real.exp (μ * x)) (μ * Real.exp (μ * u)) u := by
            simpa [mul_one, mul_comm] using ((hasDerivAt_id u).const_mul μ).exp
          exact (he.mul (hg_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩)).congr_deriv (by ring)
        obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope h hgt hh_cont
          (fun u hu ↦ (hh_deriv u hu).differentiableAt.differentiableWithinAt)
        rw [(hh_deriv c hc_mem).deriv, eq_comm, div_eq_zero_iff, sub_eq_zero] at hc
        have hc' := hc.resolve_right (sub_ne_zero.mpr hgt.ne')
        have hka : h ((k : ℝ) * Δ) = 0 := by simp [h, g, f]
        rw [hka] at hc'
        exact (mul_eq_zero.mp hc').resolve_left (Real.exp_ne_zero _)
    have hf_deriv : HasDerivWithinAt f
        (lam * logitChoice θ (q ((k : ℝ) * Δ)) i - μ * f t) (Ici t) t :=
      (ProbabilityTheory.hasDerivAt_affineRelaxationFrom hμ (q ((k : ℝ) * Δ) i)
        (lam * logitChoice θ (q ((k : ℝ) * Δ)) i) ((k : ℝ) * Δ) t).hasDerivWithinAt
    have hq_eq_f : Set.EqOn (fun s ↦ q s i) f (Ico t (((k + 1 : ℕ) : ℝ) * Δ)) := fun s hs ↦
      sub_eq_zero.mp (hg_zero s ⟨ht_ico.1.trans hs.1, hs.2.le⟩)
    have hmem_nhds : Ico t (((k + 1 : ℕ) : ℝ) * Δ) ∈ 𝓝[Ici t] t := by
      refine mem_nhdsWithin.mpr ⟨Iio (((k + 1 : ℕ) : ℝ) * Δ), isOpen_Iio, ht_ico.2, ?_⟩
      intro s ⟨hs_lt, hs_ci⟩
      exact ⟨hs_ci, hs_lt⟩
    have hq_t : q t i = f t := hq_eq_f ⟨le_rfl, ht_ico.2⟩
    have hderiv_q := hf_deriv.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem_nhds hq_eq_f) hq_t
    rw [updateTime_eq_natCast_mul_of_mem_Ico hΔ k ht_ico, hq_t]
    exact hderiv_q

/-- Canonical global trajectory on `[0, ∞)` constructed piecewise from initial state
`q₀ : Fin N → ℝ` via iterates of `updatingQueueStep` and `affineRelaxationFrom`. -/
noncomputable def updatingQueueTraj (lam μ θ Δ : ℝ) {N : ℕ} (q₀ : Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  if 0 ≤ t then
    let k : ℕ := Int.toNat ⌊t / Δ⌋
    let xk : Fin N → ℝ := (updatingQueueStep lam μ θ Δ)^[k] q₀
    ProbabilityTheory.affineRelaxationFrom (xk i) (lam * logitChoice θ xk i) μ ((k : ℝ) * Δ) t
  else q₀ i

/-- Definitional expansion of `updatingQueueTraj`. -/
lemma updatingQueueTraj_def (lam μ θ Δ : ℝ) {N : ℕ} (q₀ : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    updatingQueueTraj lam μ θ Δ q₀ t i =
      if 0 ≤ t then
        let k : ℕ := Int.toNat ⌊t / Δ⌋
        let xk : Fin N → ℝ := (updatingQueueStep lam μ θ Δ)^[k] q₀
        ProbabilityTheory.affineRelaxationFrom (xk i) (lam * logitChoice θ xk i) μ ((k : ℝ) * Δ) t
      else q₀ i := by rfl

/-- Initial value of `updatingQueueTraj` at `t = 0`. -/
@[simp, grind =]
theorem updatingQueueTraj_zero (lam μ θ Δ : ℝ) {N : ℕ} (q₀ : Fin N → ℝ) :
    updatingQueueTraj lam μ θ Δ q₀ 0 = q₀ := by
  ext i
  simp [updatingQueueTraj]

/-- Grid values of `updatingQueueTraj` at $k\Delta$ coincide with the $k$-th iterate of
`updatingQueueStep`. -/
@[simp, grind =]
theorem updatingQueueTraj_natCast_mul (lam μ θ Δ : ℝ) {N : ℕ} (q₀ : Fin N → ℝ)
    (hΔ : 0 < Δ) (k : ℕ) :
    updatingQueueTraj lam μ θ Δ q₀ ((k : ℝ) * Δ) = (updatingQueueStep lam μ θ Δ)^[k] q₀ := by
  ext i
  have ht : 0 ≤ (k : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg k) hΔ.le
  have hk_fl : Int.toNat ⌊(k : ℝ) * Δ / Δ⌋ = k := by
    rw [mul_div_cancel_right₀ _ hΔ.ne']; simp
  simp [updatingQueueTraj, ht, hk_fl]

private lemma updatingQueueTraj_eq_on_Icc (lam μ θ : ℝ) {Δ : ℝ} {N : ℕ} (q₀ : Fin N → ℝ)
    (hΔ : 0 < Δ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) (i : Fin N) :
    updatingQueueTraj lam μ θ Δ q₀ t i =
      ProbabilityTheory.affineRelaxationFrom (((updatingQueueStep lam μ θ Δ)^[k] q₀) i)
        (lam * logitChoice θ ((updatingQueueStep lam μ θ Δ)^[k] q₀) i) μ ((k : ℝ) * Δ) t := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k) hΔ.le).trans ht.1
    have hfl : ⌊t / Δ⌋ = (k : ℤ) := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hΔ).mpr ht.1,
        (div_lt_iff₀ hΔ).mpr (by simpa [Nat.cast_add, Nat.cast_one, Int.cast_add] using hlt)⟩
    have hk_fl : Int.toNat ⌊t / Δ⌋ = k := by rw [hfl]; simp
    simp [updatingQueueTraj, ht0, hk_fl]
  · rw [updatingQueueTraj_natCast_mul lam μ θ Δ q₀ hΔ (k + 1), Function.iterate_succ_apply']
    rw [updatingQueueStep_apply, ode_soln_eq_explicit]
    have hdiff : ((k + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ = Δ := by push_cast; ring
    rw [hdiff]; ring

/-- Global existence: `updatingQueueTraj` solves `IsUpdatingQueueSol` on `[0, ∞)` for every
initial vector `q₀ : Fin N → ℝ` (whenever $\mu \neq 0$ and $\Delta > 0$). -/
theorem isUpdatingQueueSol_updatingQueueTraj {N : ℕ} {lam μ θ Δ : ℝ}
    (hμ : μ ≠ 0) (hΔ : 0 < Δ) (q₀ : Fin N → ℝ) :
    IsUpdatingQueueSol N lam μ θ Δ (updatingQueueTraj lam μ θ Δ q₀) := by
  refine (isUpdatingQueueSol_iff_piecewise_hasDerivAt hμ hΔ).mpr ⟨?_, ?_⟩
  · refine continuousOn_pi.mpr fun i t (ht : 0 ≤ t) ↦ ?_
    set k : ℕ := Int.toNat ⌊t / Δ⌋
    have ht_ico : t ∈ Ico ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) := mem_Ico_natFloor hΔ ht
    rcases ht_ico.1.eq_or_lt with hleft | hgt
    · rcases eq_zero_or_pos k with hk0 | hkpos
      · have ht0 : t = 0 := by rw [← hleft, hk0]; simp
        subst ht0
        have heq : EqOn (fun s ↦ updatingQueueTraj lam μ θ Δ q₀ s i)
            (ProbabilityTheory.affineRelaxationFrom (q₀ i) (lam * logitChoice θ q₀ i) μ 0)
            (Icc 0 Δ) := fun s hs ↦ by
          have hs' : s ∈ Icc (((0 : ℕ) : ℝ) * Δ) (((0 + 1 : ℕ) : ℝ) * Δ) := by simpa using hs
          simpa using updatingQueueTraj_eq_on_Icc lam μ θ q₀ hΔ 0 hs' i
        have hc : ContinuousOn (fun s ↦ updatingQueueTraj lam μ θ Δ q₀ s i) (Icc 0 Δ) :=
          (ProbabilityTheory.continuous_affineRelaxationFrom _ _ _ _).continuousOn.congr heq
        have hc_within : ContinuousWithinAt
            (fun s ↦ updatingQueueTraj lam μ θ Δ q₀ s i) (Icc 0 Δ) 0 :=
          hc 0 ⟨le_rfl, hΔ.le⟩
        have hnhds : Icc 0 Δ ∈ 𝓝[Ici (0 : ℝ)] (0 : ℝ) :=
          mem_nhdsWithin.mpr ⟨Iio Δ, isOpen_Iio, hΔ, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
        exact hc_within.mono_of_mem_nhdsWithin hnhds
      · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        have h1 : ContinuousOn (fun s ↦ updatingQueueTraj lam μ θ Δ q₀ s i)
            (Icc ((k' : ℝ) * Δ) (((k' + 1 : ℕ) : ℝ) * Δ)) :=
          (ProbabilityTheory.continuous_affineRelaxationFrom _ _ _ _).continuousOn.congr
            fun s hs ↦ updatingQueueTraj_eq_on_Icc lam μ θ q₀ hΔ k' hs i
        have h2 : ContinuousOn (fun s ↦ updatingQueueTraj lam μ θ Δ q₀ s i)
            (Icc (((k' + 1 : ℕ) : ℝ) * Δ) (((k' + 2 : ℕ) : ℝ) * Δ)) :=
          (ProbabilityTheory.continuous_affineRelaxationFrom _ _ _ _).continuousOn.congr
            fun s hs ↦ updatingQueueTraj_eq_on_Icc lam μ θ q₀ hΔ (k' + 1) hs i
        have hunion := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
        have hIoo_sub : Ioo ((k' : ℝ) * Δ) (((k' + 2 : ℕ) : ℝ) * Δ) ⊆
            Icc ((k' : ℝ) * Δ) (((k' + 1 : ℕ) : ℝ) * Δ) ∪
              Icc (((k' + 1 : ℕ) : ℝ) * Δ) (((k' + 2 : ℕ) : ℝ) * Δ) := fun s hs ↦ by
          rcases le_total s (((k' + 1 : ℕ) : ℝ) * Δ) with hle | hge
          · exact Or.inl ⟨hs.1.le, hle⟩
          · exact Or.inr ⟨hge, hs.2.le⟩
        have hmem_t : t ∈ Ioo ((k' : ℝ) * Δ) (((k' + 2 : ℕ) : ℝ) * Δ) := by
          rw [← hleft, hk']
          refine ⟨mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self k') hΔ,
            mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self (k' + 1)) hΔ⟩
        exact ((hunion.mono hIoo_sub).continuousAt
          (Ioo_mem_nhds hmem_t.1 hmem_t.2)).continuousWithinAt
    · have h1 : ContinuousOn (fun s ↦ updatingQueueTraj lam μ θ Δ q₀ s i)
          (Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ)) :=
        (ProbabilityTheory.continuous_affineRelaxationFrom _ _ _ _).continuousOn.congr
          fun s hs ↦ updatingQueueTraj_eq_on_Icc lam μ θ q₀ hΔ k hs i
      exact ((h1.mono Ioo_subset_Icc_self).continuousAt
        (Ioo_mem_nhds hgt ht_ico.2)).continuousWithinAt
  · intro k t ht i
    have hqt := updatingQueueTraj_eq_on_Icc lam μ θ q₀ hΔ k (Ioo_subset_Icc_self ht) i
    have heq : (fun s ↦ updatingQueueTraj lam μ θ Δ q₀ s i) =ᶠ[𝓝 t]
        ProbabilityTheory.affineRelaxationFrom (((updatingQueueStep lam μ θ Δ)^[k] q₀) i)
          (lam * logitChoice θ ((updatingQueueStep lam μ θ Δ)^[k] q₀) i) μ ((k : ℝ) * Δ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact updatingQueueTraj_eq_on_Icc lam μ θ q₀ hΔ k (Ioo_subset_Icc_self hs) i
    have hd := (ProbabilityTheory.hasDerivAt_affineRelaxationFrom hμ
      (((updatingQueueStep lam μ θ Δ)^[k] q₀) i)
      (lam * logitChoice θ ((updatingQueueStep lam μ θ Δ)^[k] q₀) i) ((k : ℝ) * Δ) t
      ).congr_of_eventuallyEq heq
    rw [updateTime_eq_natCast_mul_of_mem_Ico hΔ k ⟨ht.1.le, ht.2⟩,
      updatingQueueTraj_natCast_mul lam μ θ Δ q₀ hΔ k, hqt]
    exact hd

/-- Global uniqueness on `[0, ∞)`: any solution of `IsUpdatingQueueSol` with $\mu \neq 0$ and
$\Delta > 0$ agrees on `[0, ∞)` with `updatingQueueTraj` started at `q 0`. -/
theorem eqOn_updatingQueueTraj_of_isUpdatingQueueSol {N : ℕ} {lam μ θ Δ : ℝ} {q : ℝ → Fin N → ℝ}
    (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : μ ≠ 0) (hΔ : 0 < Δ) :
    Set.EqOn q (updatingQueueTraj lam μ θ Δ (q 0)) (Ici (0 : ℝ)) := by
  have hgrid : ∀ k : ℕ, q ((k : ℝ) * Δ) = (updatingQueueStep lam μ θ Δ)^[k] (q 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hq.step_succ hμ hΔ k, ih, Function.iterate_succ_apply']
  intro t (ht : 0 ≤ t)
  set k : ℕ := Int.toNat ⌊t / Δ⌋
  have ht_ico : t ∈ Ico ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) := mem_Ico_natFloor hΔ ht
  ext i
  rw [hq.eq_on_Icc hμ hΔ k (Ico_subset_Icc_self ht_ico) i,
    updatingQueueTraj_eq_on_Icc lam μ θ (q 0) hΔ k (Ico_subset_Icc_self ht_ico) i,
    ode_soln_eq_explicit, hgrid k]
  ring

end UpdatingQueueFDE

/-! ### 2. Total Queue-Length Conservation and Nonnegativity Invariance -/

section ConservationAndNonnegativity

/-- One-step total queue-length identity:
$\sum_i \mathrm{step}(x)_i - \rho = e^{-\mu\Delta} (\sum_i x_i - \rho)$. -/
theorem sum_updatingQueueStep_sub_rho {N : ℕ} [NeZero N] (lam μ θ Δ : ℝ) (x : Fin N → ℝ) :
    (∑ i : Fin N, updatingQueueStep lam μ θ Δ x i) - lam / μ =
      Real.exp (-μ * Δ) * ((∑ i : Fin N, x i) - lam / μ) := by
  simp only [updatingQueueStep_apply, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_logitChoice, mul_one]
  ring

/-- Total queue-length conservation at grid times $k\Delta$:
$\sum_i q_i(k\Delta) - \rho = e^{-\mu k\Delta} (\sum_i q_i(0) - \rho)$. -/
theorem IsUpdatingQueueSol.sum_grid_sub_rho {N : ℕ} [NeZero N] {lam μ θ Δ : ℝ}
    {q : ℝ → Fin N → ℝ} (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : μ ≠ 0) (hΔ : 0 < Δ)
    (k : ℕ) :
    (∑ i : Fin N, q ((k : ℝ) * Δ) i) - lam / μ =
      Real.exp (-μ * ((k : ℝ) * Δ)) * ((∑ i : Fin N, q 0 i) - lam / μ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hq.step_succ hμ hΔ k, sum_updatingQueueStep_sub_rho, ih]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring

/-- For $\mu > 0$, $\Delta > 0$, and $N > 0$, the total queue length at update times $k\Delta$
converges exponentially to $\rho = \lambda / \mu$. -/
theorem IsUpdatingQueueSol.tendsto_sum_grid_atTop {N : ℕ} [NeZero N] {lam μ θ Δ : ℝ}
    {q : ℝ → Fin N → ℝ} (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : 0 < μ) (hΔ : 0 < Δ) :
    Tendsto (fun k : ℕ ↦ ∑ i : Fin N, q ((k : ℝ) * Δ) i) atTop (𝓝 (lam / μ)) := by
  have hrew : (fun k : ℕ ↦ ∑ i : Fin N, q ((k : ℝ) * Δ) i) =
      fun k : ℕ ↦ lam / μ + Real.exp (-μ * ((k : ℝ) * Δ)) * ((∑ i : Fin N, q 0 i) - lam / μ) := by
    ext k; linarith [hq.sum_grid_sub_rho hμ.ne' hΔ k]
  rw [hrew]
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-μ * ((k : ℝ) * Δ))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hmul : Tendsto (fun k : ℕ ↦ (k : ℝ) * (-μ * Δ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by nlinarith)
    exact hmul.congr fun k ↦ by ring
  simpa using tendsto_const_nhds.add (hexp.mul_const _)

/-- Continuous-time total queue-length relaxation: for any solution of the $N$-queue updating
functional differential equation with $N > 0$, $\mu \neq 0$, and $\Delta > 0$, the deviation
$\sum_{i} q_i(t) - \lambda / \mu$ decays as $e^{-\mu t} (\sum_{i} q_i(0) - \lambda / \mu)$ for all
$t \ge 0$. -/
theorem IsUpdatingQueueSol.sum_sub_rho_eq_exp {N : ℕ} [NeZero N] {lam μ θ Δ : ℝ}
    {q : ℝ → Fin N → ℝ} (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : μ ≠ 0) (hΔ : 0 < Δ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    (∑ i : Fin N, q t i) - lam / μ =
      Real.exp (-μ * t) * ((∑ i : Fin N, q 0 i) - lam / μ) := by
  set k : ℕ := Int.toNat ⌊t / Δ⌋
  have ht_icc : t ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) :=
    Ico_subset_Icc_self (mem_Ico_natFloor hΔ ht)
  have hq_sum : (∑ i : Fin N, q t i) - lam / μ =
      Real.exp (-μ * (t - (k : ℝ) * Δ)) * ((∑ i : Fin N, q ((k : ℝ) * Δ) i) - lam / μ) := by
    have hpt : ∀ i : Fin N, q t i =
        q ((k : ℝ) * Δ) i * Real.exp (-μ * (t - (k : ℝ) * Δ)) +
          (lam / μ) * logitChoice θ (q ((k : ℝ) * Δ)) i *
            (1 - Real.exp (-μ * (t - (k : ℝ) * Δ))) :=
      hq.eq_on_Icc hμ hΔ k ht_icc
    simp only [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_logitChoice, mul_one]
    ring
  rw [hq_sum, hq.sum_grid_sub_rho hμ hΔ k, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Invariance of the total queue-length hyperplane $\sum_i q_i = \lambda / \mu$: if
$\sum_i q_i(0) = \lambda / \mu$, then $\sum_i q_i(t) = \lambda / \mu$ for all $t \ge 0$. -/
theorem IsUpdatingQueueSol.sum_eq_rho_of_init {N : ℕ} [NeZero N] {lam μ θ Δ : ℝ}
    {q : ℝ → Fin N → ℝ} (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : μ ≠ 0) (hΔ : 0 < Δ)
    (hinit : ∑ i : Fin N, q 0 i = lam / μ) :
    ∀ t ∈ Ici (0 : ℝ), ∑ i : Fin N, q t i = lam / μ := by
  intro t ht
  have h := hq.sum_sub_rho_eq_exp hμ hΔ ht
  rw [hinit, sub_self, mul_zero, sub_eq_zero] at h
  exact h

/-- Continuous-time asymptotic conservation of total queue length: for $N > 0$, $\mu > 0$, and
$\Delta > 0$, the total queue length $\sum_i q_i(t)$ converges to $\lambda / \mu$ as
$t \to \infty$. -/
theorem IsUpdatingQueueSol.tendsto_sum_atTop {N : ℕ} [NeZero N] {lam μ θ Δ : ℝ}
    {q : ℝ → Fin N → ℝ} (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : 0 < μ) (hΔ : 0 < Δ) :
    Tendsto (fun t : ℝ ↦ ∑ i : Fin N, q t i) atTop (𝓝 (lam / μ)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hmul : Tendsto (fun t : ℝ ↦ t * (-μ)) atTop atBot :=
      tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr hμ)
    exact hmul.congr fun t ↦ by ring
  have hlim : Tendsto
      (fun t : ℝ ↦ lam / μ + Real.exp (-μ * t) * ((∑ i : Fin N, q 0 i) - lam / μ))
      atTop (𝓝 (lam / μ)) := by
    simpa using tendsto_const_nhds.add (hexp.mul_const _)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  linarith [hq.sum_sub_rho_eq_exp hμ.ne' hΔ ht]

/-- Nonnegativity invariance: if $\lambda \ge 0$, $\mu > 0$, $\Delta > 0$, and $q(0) \ge 0$
coordinatewise, then $q(t) \ge 0$ for all $t \ge 0$. -/
theorem IsUpdatingQueueSol.nonneg_of_nonneg {N : ℕ} {lam μ θ Δ : ℝ} {q : ℝ → Fin N → ℝ}
    (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hlam : 0 ≤ lam) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hq0 : ∀ i : Fin N, 0 ≤ q 0 i) :
    ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N, 0 ≤ q t i := by
  have hgrid : ∀ k : ℕ, ∀ i : Fin N, 0 ≤ q ((k : ℝ) * Δ) i := by
    intro k
    induction k with
    | zero => simpa using hq0
    | succ k ih =>
      intro i
      rw [hq.step_succ hμ.ne' hΔ k, updatingQueueStep_apply]
      have h1 : 0 ≤ q ((k : ℝ) * Δ) i * Real.exp (-μ * Δ) :=
        mul_nonneg (ih i) (Real.exp_nonneg _)
      have h2 : 0 ≤ (lam / μ) * logitChoice θ (q ((k : ℝ) * Δ)) i * (1 - Real.exp (-μ * Δ)) := by
        refine mul_nonneg (mul_nonneg (div_nonneg hlam hμ.le) (logitChoice_nonneg _ _ _)) ?_
        linarith [Real.exp_le_one_iff.mpr (by nlinarith : -μ * Δ ≤ 0)]
      linarith
  intro t (ht : 0 ≤ t) i
  set k : ℕ := Int.toNat ⌊t / Δ⌋
  have ht_ico : t ∈ Ico ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) := mem_Ico_natFloor hΔ ht
  rw [hq.eq_on_Icc hμ.ne' hΔ k (Ico_subset_Icc_self ht_ico) i]
  have h1 : 0 ≤ q ((k : ℝ) * Δ) i * Real.exp (-μ * (t - (k : ℝ) * Δ)) :=
    mul_nonneg (hgrid k i) (Real.exp_nonneg _)
  have h2 : 0 ≤ (lam / μ) * logitChoice θ (q ((k : ℝ) * Δ)) i *
      (1 - Real.exp (-μ * (t - (k : ℝ) * Δ))) := by
    refine mul_nonneg (mul_nonneg (div_nonneg hlam hμ.le) (logitChoice_nonneg _ _ _)) ?_
    linarith [Real.exp_le_one_iff.mpr (by nlinarith [ht_ico.1] : -μ * (t - (k : ℝ) * Δ) ≤ 0)]
  linarith

end ConservationAndNonnegativity

end Papers.arxiv_2104_13350
