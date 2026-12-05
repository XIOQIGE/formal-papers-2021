module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A Generalized
   Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems", arXiv:2102.11383,
   https://arxiv.org/abs/2102.11383, DOI: https://doi.org/10.1016/j.jcp.2022.111160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11383.SchemeAndConservation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# ALE Runge–Kutta Decomposition and Upstream $L^2$ Stability of Fully Discrete EL RK DG

Formalization of Remark 3.5 from `arXiv:2102.11383v1` (*A Generalized Eulerian-Lagrangian
Discontinuous Galerkin Method for Transport Problems*, Xue Hong and Jing-Mei Qiu) in Lean with
standard axioms: the fully discrete `s`-stage Shu–Osher Eulerian-Lagrangian discontinuous Galerkin
(`EL RK DG`) time step decomposes identically into an initial upstream $L^2$ projection step
(`eldgStageZero`, coinciding with `sldgStep`) followed by an `s`-stage moving-mesh arbitrary
Lagrangian–Eulerian Runge–Kutta (`ALE RK DG`) evolution (`aleRKStep`), and the initial projection
step is $L^2$-contractive both cellwise on upstream intervals and globally on periodic broken
polynomial spaces.

## Main declarations

* `eldgStageZero`, `eldgStageZero_def`, `eldgStageZero_eq_sldgStep`: stage-`0` upstream $L^2$
  projection of the EL RK DG step onto the upstream cells $I_j^\star$.
* `aleRKStages`, `aleRKStages_zero`, `aleRKStages_succ`, `aleRKStep`, `aleRKStep_def`: recursive
  `s`-stage Shu–Osher ALE RK DG evolution starting from an arbitrary upstream modal state `U0`.
* `eldgRKStep_eq_aleRKStep_comp_eldgStageZero`,
  `eldgPeriodicRKStep_eq_aleRKStep_comp_eldgStageZero`: exact operator decomposition of one full
  EL RK DG step into `aleRKStep ∘ eldgStageZero` for general and periodic broken initial data.
* `eldgStageZero_l2_le`, `eldgStageZero_periodic_l2_le`: squared $L^2$ contractivity of the
  upstream projection step `eldgStageZero` on continuous upstream data and periodic broken modal
  expansions.

## Source correspondence

* `algorithm_Q1.tex` (`lines 1140–1149`, Remark 3.5):
  `eldgStageZero`, `aleRKStages`, `aleRKStep`, `eldgRKStep_eq_aleRKStep_comp_eldgStageZero`,
  `eldgPeriodicRKStep_eq_aleRKStep_comp_eldgStageZero`, `eldgStageZero_l2_le`,
  `eldgStageZero_periodic_l2_le`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Polynomial

namespace Papers.arxiv_2102_11383

private lemma poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma intervalIntegrable_of_cells :
    ∀ {N : ℕ} (x : Fin (N + 1) → ℝ) {f : ℝ → ℝ},
      (∀ j : Fin N, IntervalIntegrable f volume (x j.castSucc) (x j.succ)) →
      IntervalIntegrable f volume (x 0) (x (Fin.last N))
  | 0, _, _, _ => IntervalIntegrable.refl
  | n + 1, x, _, hf => by
    have ih := intervalIntegrable_of_cells (fun r ↦ x r.castSucc) (fun j ↦ hf j.castSucc)
    simpa [Fin.succ_last] using ih.trans (hf (Fin.last n))

private theorem intervalIntegrable_periodicBrokenEval_sq {N : ℕ} (M : MeshPartition1D N)
    (hN : 0 < N) {k : ℕ} (U : Fin N → Fin (k + 1) → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ (periodicBrokenEval M hN U x) ^ 2) volume a b := by
  have hcell : ∀ j : Fin N,
      IntervalIntegrable (fun x ↦ (periodicBrokenEval M hN U x) ^ 2) volume
        (M.node j.castSucc) (M.node j.succ) := fun j ↦ by
    rw [← M.cellLeft_def, ← M.cellRight_def]
    have hcont : Continuous fun x ↦ (modalEval (M.cellLeft j) (M.cellRight j) (U j) x) ^ 2 := by
      have h1 : Continuous (modalEval (M.cellLeft j) (M.cellRight j) (U j)) := by
        rw [show modalEval (M.cellLeft j) (M.cellRight j) (U j) =
            fun x ↦ (modalPoly (M.cellLeft j) (M.cellRight j) (U j)).eval x from
          funext fun x ↦ (eval_modalPoly _ _ (U j) x).symm]
        exact poly_eval_continuous _
      exact h1.pow 2
    refine (hcont.intervalIntegrable _ _).congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le (M.cellLeft_lt_cellRight j).le] at hx
    rw [periodicBrokenEval_eq_modalEval_of_mem_Ico M hN U (Ioo_subset_Ico_self hx)]
  have hdom : IntervalIntegrable (fun x ↦ (periodicBrokenEval M hN U x) ^ 2) volume
      M.leftDomain (M.leftDomain + M.domainLength) := by
    rw [show M.leftDomain + M.domainLength = M.node (Fin.last N) by
      rw [M.domainLength_def, M.rightDomain_def]; ring, M.leftDomain_def]
    exact intervalIntegrable_of_cells M.node hcell
  have hper : Function.Periodic (fun x ↦ (periodicBrokenEval M hN U x) ^ 2) M.domainLength :=
    fun x ↦ by simp [periodicBrokenEval_periodic M hN U x]
  exact hper.intervalIntegrable (M.domainLength_pos hN).ne' hdom a b

private theorem integral_modalEval_modalProject_sq_le_of_integrable {a b : ℝ} (hab : a < b)
    (k : ℕ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b) :
    ∫ x in a..b, (modalEval a b (modalProject a b k f) x) ^ 2 ≤ ∫ x in a..b, (f x) ^ 2 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  set U : Fin (k + 1) → ℝ := modalProject a b k f
  set P : ℝ → ℝ := modalEval a b U
  have hP_cont : Continuous P := by
    rw [show P = fun x ↦ (modalPoly a b U).eval x from
      funext fun x ↦ (eval_modalPoly a b U x).symm]
    exact poly_eval_continuous _
  have hcross : ∫ x in a..b, f x * P x = ∫ x in a..b, (P x) ^ 2 := by
    have hfun : ∀ x : ℝ, f x * P x =
        ∑ m : Fin (k + 1), U m * (f x * (cellLegendrePoly a b m.val).eval x) := fun x ↦ by
      simp only [P, modalEval_def, Finset.mul_sum]; congr 1; ext m; ring
    simp_rw [hfun]
    have hint_m : ∀ m ∈ (Finset.univ : Finset (Fin (k + 1))),
        IntervalIntegrable (fun x : ℝ ↦ U m * (f x * (cellLegendrePoly a b m.val).eval x))
          volume a b := fun m _ ↦
      (hf.mul_continuousOn (poly_eval_continuous _).continuousOn).const_mul (U m)
    rw [intervalIntegral.integral_finsetSum hint_m, integral_modalEval_sq hab U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      ← mul_inv_cancel_left₀ hba (∫ x in a..b, f x * (cellLegendrePoly a b m.val).eval x)]
    change U m * ((b - a) * U m) = (b - a) * U m ^ 2; ring
  have hsq : ∀ x : ℝ, (f x - P x) ^ 2 = (f x) ^ 2 - (2 * (f x * P x) - (P x) ^ 2) :=
    fun _ ↦ by ring
  have hint_fP : IntervalIntegrable (fun x ↦ 2 * (f x * P x)) volume a b :=
    (hf.mul_continuousOn hP_cont.continuousOn).const_mul 2
  have hint_P2 : IntervalIntegrable (fun x ↦ (P x) ^ 2) volume a b :=
    (hP_cont.pow 2).intervalIntegrable _ _
  have hnonneg : 0 ≤ ∫ x in a..b, (f x - P x) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  simp_rw [hsq] at hnonneg
  rw [intervalIntegral.integral_sub hf2 (hint_fP.sub hint_P2),
    intervalIntegral.integral_sub hint_fP hint_P2, intervalIntegral.integral_const_mul,
    hcross] at hnonneg
  linarith

/-! ### 1. Stage-`0` upstream projection and `s`-stage Shu–Osher ALE RK DG evolution -/

/-- Stage-`0` EL DG modal state $U^{(0)}$ obtained by upstream $L^2$ projection of `uPrev` onto
the upstream cells $I_j^\star$, coinciding with `sldgStep`. -/
noncomputable def eldgStageZero {N : ℕ} (D : DynamicMesh1D N) (k : ℕ) (uPrev : ℝ → ℝ) :
    Fin N → Fin (k + 1) → ℝ :=
  sldgStep D k uPrev

theorem eldgStageZero_def {N : ℕ} (D : DynamicMesh1D N) (k : ℕ) (uPrev : ℝ → ℝ) :
    eldgStageZero D k uPrev = sldgStep D k uPrev := rfl

theorem eldgStageZero_eq_sldgStep {N : ℕ} (D : DynamicMesh1D N) (k : ℕ) (uPrev : ℝ → ℝ) :
    eldgStageZero D k uPrev = sldgStep D k uPrev := rfl

/-- Recursive `s`-stage Shu–Osher ALE Runge–Kutta evolution starting from upstream modal data `U0`
on the moving mesh over $[t_{\mathrm{Start}}, t_{\mathrm{End}}]$. -/
noncomputable def aleRKStages {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a : ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (U0 : Fin N → Fin (k + 1) → ℝ) (r : Fin (s + 1)) : Fin N → Fin (k + 1) → ℝ :=
  match r with
  | ⟨0, _⟩ => U0
  | ⟨i + 1, hm⟩ =>
    let iFin : Fin s := ⟨i, Nat.lt_of_succ_lt_succ hm⟩
    fun j ↦ (D.dynCellWidth j (D.stageTime rk iFin.succ))⁻¹ •
      ∑ l : Fin (i + 1),
        ((rk.alpha iFin l * D.dynCellWidth j (D.stageTime rk ⟨l.val, by omega⟩)) •
          aleRKStages D hN a numFlux rk k U0 ⟨l.val, by omega⟩ j +
          (rk.beta iFin l * D.dt) • eldgSpatialRHS D hN a numFlux
            (aleRKStages D hN a numFlux rk k U0 ⟨l.val, by omega⟩)
            (D.stageTime rk ⟨l.val, by omega⟩) j)
termination_by r.val

@[simp, grind =]
theorem aleRKStages_zero {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a : ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (U0 : Fin N → Fin (k + 1) → ℝ) :
    aleRKStages D hN a numFlux rk k U0 0 = U0 := by
  change aleRKStages D hN a numFlux rk k U0 ⟨0, Nat.zero_lt_succ s⟩ = _
  conv_lhs => unfold aleRKStages

@[simp, grind =]
theorem aleRKStages_succ {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a : ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (U0 : Fin N → Fin (k + 1) → ℝ) (i : Fin s) (j : Fin N) :
    aleRKStages D hN a numFlux rk k U0 i.succ j =
      (D.dynCellWidth j (D.stageTime rk i.succ))⁻¹ •
        ∑ l : Fin (i.val + 1),
          ((rk.alpha i l * D.dynCellWidth j (D.stageTime rk ⟨l.val, by omega⟩)) •
            aleRKStages D hN a numFlux rk k U0 ⟨l.val, by omega⟩ j +
            (rk.beta i l * D.dt) • eldgSpatialRHS D hN a numFlux
              (aleRKStages D hN a numFlux rk k U0 ⟨l.val, by omega⟩)
              (D.stageTime rk ⟨l.val, by omega⟩) j) := by
  change aleRKStages D hN a numFlux rk k U0 ⟨i.val + 1, i.succ.isLt⟩ j = _
  conv_lhs => unfold aleRKStages

/-- Single-step fully discrete ALE Runge–Kutta update $U^{n+1} = U^{(s)}$ advancing upstream
modal data `U0` on the moving mesh. -/
noncomputable def aleRKStep {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a : ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (U0 : Fin N → Fin (k + 1) → ℝ) : Fin N → Fin (k + 1) → ℝ :=
  aleRKStages D hN a numFlux rk k U0 (Fin.last s)

theorem aleRKStep_def {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (a : ℝ → ℝ → ℝ)
    (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (U0 : Fin N → Fin (k + 1) → ℝ) :
    aleRKStep D hN a numFlux rk k U0 = aleRKStages D hN a numFlux rk k U0 (Fin.last s) := rfl

/-! ### 2. Exact operator decomposition of fully discrete EL RK DG (Remark 3.5) -/

private theorem eldgRKStages_eq_aleRKStages_eldgStageZero {N : ℕ} (D : DynamicMesh1D N)
    (hN : 0 < N) (a : ℝ → ℝ → ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {s : ℕ}
    (rk : ShuOsherRK s) (k : ℕ) (uPrev : ℝ → ℝ) (r : Fin (s + 1)) :
    eldgRKStages D hN a numFlux rk k uPrev r =
      aleRKStages D hN a numFlux rk k (eldgStageZero D k uPrev) r := by
  obtain ⟨m, hm⟩ := r
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | i
    · change eldgRKStages D hN a numFlux rk k uPrev 0 =
        aleRKStages D hN a numFlux rk k (eldgStageZero D k uPrev) 0
      rw [eldgRKStages_zero, aleRKStages_zero, eldgStageZero_eq_sldgStep]
    · set iFin : Fin s := ⟨i, Nat.lt_of_succ_lt_succ hm⟩
      have hi_eq : (⟨i + 1, hm⟩ : Fin (s + 1)) = iFin.succ := rfl
      rw [hi_eq]
      funext j
      rw [eldgRKStages_succ, aleRKStages_succ]
      refine congrArg
        (fun x : Fin (k + 1) → ℝ ↦ (D.dynCellWidth j (D.stageTime rk iFin.succ))⁻¹ • x)
        (Finset.sum_congr rfl fun l _ ↦ ?_)
      have hl : l.val < i + 1 := l.isLt
      rw [ih l.val hl (by omega)]

/-- **Remark 3.5 (Operator Decomposition of Fully Discrete EL RK DG)**: on any dynamic space-time
partition, one full step of `eldgRKStep` decomposes identically into the upstream $L^2$ projection
`eldgStageZero` followed by the `s`-stage Shu–Osher ALE RK evolution `aleRKStep` on the moving mesh.
-/
theorem eldgRKStep_eq_aleRKStep_comp_eldgStageZero {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N)
    (a : ℝ → ℝ → ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {s : ℕ} (rk : ShuOsherRK s) (k : ℕ)
    (uPrev : ℝ → ℝ) :
    eldgRKStep D hN a numFlux rk k uPrev =
      aleRKStep D hN a numFlux rk k (eldgStageZero D k uPrev) := by
  rw [eldgRKStep_def, aleRKStep_def]
  exact eldgRKStages_eq_aleRKStages_eldgStageZero D hN a numFlux rk k uPrev (Fin.last s)

/-- Periodic form of Remark 3.5: advancing broken modal data `Un` under `eldgPeriodicRKStep`
factors as upstream $L^2$ projection of `periodicBrokenEval D.mesh hN Un` followed by `aleRKStep`.
-/
theorem eldgPeriodicRKStep_eq_aleRKStep_comp_eldgStageZero {N : ℕ} (D : DynamicMesh1D N)
    (hN : 0 < N) (a : ℝ → ℝ → ℝ) (numFlux : ℝ → ℝ → ℝ → ℝ → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (k : ℕ) (Un : Fin N → Fin (k + 1) → ℝ) :
    eldgPeriodicRKStep D hN a numFlux rk k Un =
      aleRKStep D hN a numFlux rk k (eldgStageZero D k (periodicBrokenEval D.mesh hN Un)) := by
  rw [eldgPeriodicRKStep_def]
  exact eldgRKStep_eq_aleRKStep_comp_eldgStageZero D hN a numFlux rk k
    (periodicBrokenEval D.mesh hN Un)

/-! ### 3. Squared $L^2$ contractivity of the upstream projection step -/

/-- Cellwise squared $L^2$ contractivity of the upstream projection step `eldgStageZero`: when
every upstream cell has positive width $\Delta x_j^\star > 0$ and `uPrev` is continuous on each
$I_j^\star$, projecting onto $P^k(I_j^\star)$ does not increase the summed squared $L^2$ norm. -/
theorem eldgStageZero_l2_le {N : ℕ} (D : DynamicMesh1D N) (k : ℕ) (uPrev : ℝ → ℝ)
    (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j)
    (hu : ∀ j : Fin N, ContinuousOn uPrev (Icc (D.upstreamLeft j) (D.upstreamRight j))) :
    ∑ j : Fin N,
        ∫ x in D.upstreamLeft j..D.upstreamRight j,
          (modalEval (D.upstreamLeft j) (D.upstreamRight j) (eldgStageZero D k uPrev j) x) ^ 2 ≤
      ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, (uPrev x) ^ 2 := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [eldgStageZero_eq_sldgStep, sldgStep_def]
  exact integral_modalEval_modalProject_sq_le (sub_pos.mp (hup j)) k (hu j)

/-- Periodic squared $L^2$ contractivity of `eldgStageZero` on `periodicBrokenEval D.mesh hN Un`:
under periodic endpoint velocities $\nu_0 = \nu_N$ and positive upstream cell widths
$\Delta x_j^\star > 0$, the upstream projection step never increases the global broken $L^2$ norm.
-/
theorem eldgStageZero_periodic_l2_le {N : ℕ} (D : DynamicMesh1D N) (hN : 0 < N) (k : ℕ)
    (Un : Fin N → Fin (k + 1) → ℝ) (hper : D.IsPeriodicVel)
    (hup : ∀ j : Fin N, 0 < D.upstreamCellWidth j) :
    ∑ j : Fin N,
        ∫ x in D.upstreamLeft j..D.upstreamRight j,
          (modalEval (D.upstreamLeft j) (D.upstreamRight j)
            (eldgStageZero D k (periodicBrokenEval D.mesh hN Un) j) x) ^ 2 ≤
      ∑ j : Fin N,
        ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
          (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x) ^ 2 := by
  set uPer : ℝ → ℝ := periodicBrokenEval D.mesh hN Un
  have hproj :
      (∑ j : Fin N,
        ∫ x in D.upstreamLeft j..D.upstreamRight j,
          (modalEval (D.upstreamLeft j) (D.upstreamRight j)
            (eldgStageZero D k uPer j) x) ^ 2) ≤
      ∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, (uPer x) ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [eldgStageZero_eq_sldgStep, sldgStep_def]
    exact integral_modalEval_modalProject_sq_le_of_integrable (sub_pos.mp (hup j)) k
      (intervalIntegrable_periodicBrokenEval D.mesh hN Un _ _)
      (intervalIntegrable_periodicBrokenEval_sq D.mesh hN Un _ _)
  have hshift :
      (∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, (uPer x) ^ 2) =
      ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j, (uPer x) ^ 2 :=
    D.sum_upstream_intervalIntegral_periodic hper
      (fun x ↦ by simp [uPer, periodicBrokenEval_periodic D.mesh hN Un x])
      (intervalIntegrable_periodicBrokenEval_sq D.mesh hN Un)
  have hcell :
      (∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j, (uPer x) ^ 2) =
      ∑ j : Fin N,
        ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j,
          (modalEval (D.mesh.cellLeft j) (D.mesh.cellRight j) (Un j) x) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le (D.mesh.cellLeft_lt_cellRight j).le] at hx
    simp only [uPer, periodicBrokenEval_eq_modalEval_of_mem_Ico D.mesh hN Un
      (Ioo_subset_Ico_self hx)]
  exact hproj.trans (hshift.trans hcell).le

end Papers.arxiv_2102_11383
