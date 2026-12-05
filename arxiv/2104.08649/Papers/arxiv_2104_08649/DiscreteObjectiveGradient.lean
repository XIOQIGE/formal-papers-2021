module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan H. Vogt and Sarah Strikwerda, "Solving
   Bang-Bang Problems Using The Immersed Interface Method and Integer Programming",
   arXiv:2104.08649 (v1), https://arxiv.org/abs/2104.08649. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.PiecewiseTrapezoid
public import Papers.arxiv_2104_08649.ImmersedInterfaceSchemes
public import Papers.arxiv_2104_08649.LagrangianGradient

/-!
# Composite Trapezoidal Discretization of the Objective and Adjoint Gradient

Formalization of Section 7 (lines 297–330, equations (306)–(329)) of Vogt and Strikwerda:
composite trapezoidal approximations $\hat{J}^{\Delta t}$ and $(g_{\Delta t})_i$ of the
tracking objective and reduced adjoint gradient, $\mathcal{O}(\Delta t^2)$ quadrature convergence
on the piecewise-$C^2$ exact state and adjoint trajectories, first-order
$\mathcal{O}(\Delta t)$ convergence when coupled with the Immersed Interface Method (IIM) state
and adjoint rollouts, and a concrete two-piece (`N = 2`) non-vacuity witness.

## Main declarations

- **Discrete tracking objective**: `discreteTrackingObj`, `discreteTrackingObj_def`,
  `discreteTrackingObjVec`, `discreteTrackingObjVec_def`,
  `discreteTrackingObj_eq_discreteTrackingObjVec`, `discreteTrackingObjVec_nonneg`,
  `discreteTrackingObj_nonneg`.
- **Objective convergence**: `abs_reducedTrackingObj_sub_discreteTrackingObj_le`
  ($\mathcal{O}(\Delta t^2)$ quadrature accuracy on `exactState`, Eq. 306),
  `abs_reducedTrackingObj_sub_discreteTrackingObjVec_IIM_le` ($\mathcal{O}(\Delta t)$ accuracy on
  `stateIIMRollout`).
- **Discrete reduced gradient**: `discreteGradComponent`, `discreteGradComponent_def`,
  `discreteGradComponentSeq`, `discreteGradComponentSeq_def`,
  `discreteGradComponent_eq_discreteGradComponentSeq`, `discreteGradVec`, `discreteGradVec_def`,
  `discreteGradVec_apply`, `discreteGradVecSeq`, `discreteGradVecSeq_def`,
  `discreteGradVecSeq_apply`, `discreteGradVec_eq_discreteGradVecSeq`.
- **Gradient convergence**: `abs_reducedGradComponent_sub_discreteGradComponent_le`
  ($\mathcal{O}(\Delta t^2)$ quadrature accuracy on `exactAdjoint`, Eq. 319),
  `abs_reducedGradComponent_sub_discreteGradComponentSeq_IIM_le` ($\mathcal{O}(\Delta t)$
  accuracy on `adjointIIMAtNode` coupled with `stateIIMRollout`).
- **Concrete witness**: `witness_discreteObjGrad_two_piece`.

## Source correspondence

`paper.tex`, Section 7 (lines 297–330):
- Equations (306)–(315): `discreteTrackingObj`, `discreteTrackingObjVec`,
  `discreteTrackingObj_eq_discreteTrackingObjVec`,
  `abs_reducedTrackingObj_sub_discreteTrackingObj_le`,
  `abs_reducedTrackingObj_sub_discreteTrackingObjVec_IIM_le`.
- Equations (319)–(329): `discreteGradComponent`, `discreteGradComponentSeq`,
  `discreteGradVec`, `discreteGradVecSeq`, `abs_reducedGradComponent_sub_discreteGradComponent_le`,
  `abs_reducedGradComponent_sub_discreteGradComponentSeq_IIM_le`.

## Formalization Notes

- Section 7 writes $\Delta t / 2$ inside the sum for $(g_{\Delta t})_i$ (Eq. 328) under the
  implicit assumption that the subinterval $\Omega_i = [\tau_i, \tau_{i+1}]$ is partitioned into
  $N_t^i$ uniform steps of length $\Delta t = |\Omega_i| / N_t^i$; we make the subinterval mesh
  step $(\tau_{i+1} - \tau_i) / N_t^i$ explicit in `discreteGradComponent` and
  `discreteGradComponentSeq`, and prove exact equality with `meshStep tFinal Nt` under the
  node-alignment hypothesis in `abs_reducedGradComponent_sub_discreteGradComponentSeq_IIM_le`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2104_08649

/-! ### 1. Discrete Tracking Objective Functional -/

section DiscreteObjective

/-- Composite trapezoidal approximation `\hat{J}^{\Delta t}` of `trackingObj` on `[0, tFinal]`
using `Nt` uniform panels (`\label{S:disstateobj}`, Eqs. 306–315). -/
noncomputable def discreteTrackingObj (tFinal : ℝ) (THat T : ℝ → ℝ) (Nt : ℕ) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun t ↦ (1 / 2 : ℝ) * (T t - THat t) ^ 2) 0 tFinal Nt

/-- Definitional unfolding of `discreteTrackingObj`. -/
theorem discreteTrackingObj_def (tFinal : ℝ) (THat T : ℝ → ℝ) (Nt : ℕ) :
    discreteTrackingObj tFinal THat T Nt =
      intervalIntegral.compositeTrapezoidal
        (fun t ↦ (1 / 2 : ℝ) * (T t - THat t) ^ 2) 0 tFinal Nt := rfl

/-- Discrete tracking objective evaluated from a nodal state sequence `T_seq : ℕ → ℝ` on the
uniform mesh `meshNode tFinal Nt` (Eq. 314). -/
noncomputable def discreteTrackingObjVec (tFinal : ℝ) (THat : ℝ → ℝ) (Nt : ℕ)
    (T_seq : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range Nt,
    (meshStep tFinal Nt / 2) *
      ((1 / 2 : ℝ) * (T_seq k - THat (meshNode tFinal Nt k)) ^ 2 +
        (1 / 2 : ℝ) * (T_seq (k + 1) - THat (meshNode tFinal Nt (k + 1))) ^ 2)

/-- Definitional unfolding of `discreteTrackingObjVec`. -/
theorem discreteTrackingObjVec_def (tFinal : ℝ) (THat : ℝ → ℝ) (Nt : ℕ) (T_seq : ℕ → ℝ) :
    discreteTrackingObjVec tFinal THat Nt T_seq =
      ∑ k ∈ Finset.range Nt,
        (meshStep tFinal Nt / 2) *
          ((1 / 2 : ℝ) * (T_seq k - THat (meshNode tFinal Nt k)) ^ 2 +
            (1 / 2 : ℝ) * (T_seq (k + 1) - THat (meshNode tFinal Nt (k + 1))) ^ 2) := rfl

private lemma meshStep_eq_trapezoidalStep (tFinal : ℝ) (Nt : ℕ) :
    meshStep tFinal Nt = intervalIntegral.trapezoidalStep 0 tFinal Nt := by
  rw [meshStep_apply, intervalIntegral.trapezoidalStep_def, sub_zero]

private lemma meshNode_eq_trapezoidalNode (tFinal : ℝ) (Nt k : ℕ) :
    meshNode tFinal Nt k = intervalIntegral.trapezoidalNode 0 tFinal Nt k := by
  rw [meshNode_def, Dynamics.timeGridNode_apply, ← meshStep_def, meshStep_eq_trapezoidalStep,
    intervalIntegral.trapezoidalNode_def]

/-- Whenever `T_seq k = T (meshNode tFinal Nt k)` at every mesh node `k ≤ Nt`,
`discreteTrackingObj` agrees with `discreteTrackingObjVec`. -/
theorem discreteTrackingObj_eq_discreteTrackingObjVec {tFinal : ℝ} {THat T : ℝ → ℝ}
    {Nt : ℕ} {T_seq : ℕ → ℝ} (hT : ∀ k ≤ Nt, T_seq k = T (meshNode tFinal Nt k)) :
    discreteTrackingObj tFinal THat T Nt = discreteTrackingObjVec tFinal THat Nt T_seq := by
  rw [discreteTrackingObj_def, intervalIntegral.compositeTrapezoidal_def,
    discreteTrackingObjVec_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < Nt := Finset.mem_range.mp hk
  rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalNode_succ_sub,
    ← meshStep_eq_trapezoidalStep, ← meshNode_eq_trapezoidalNode, ← meshNode_eq_trapezoidalNode,
    hT k hk_lt.le, hT (k + 1) hk_lt]

/-- Nonnegativity of `discreteTrackingObjVec` when `0 ≤ tFinal`. -/
theorem discreteTrackingObjVec_nonneg {tFinal : ℝ} (htFinal : 0 ≤ tFinal) (THat : ℝ → ℝ)
    (Nt : ℕ) (T_seq : ℕ → ℝ) : 0 ≤ discreteTrackingObjVec tFinal THat Nt T_seq := by
  rw [discreteTrackingObjVec_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hstep : 0 ≤ meshStep tFinal Nt / 2 := div_nonneg (meshStep_nonneg htFinal Nt) zero_le_two
  have h1 : 0 ≤ (1 / 2 : ℝ) * (T_seq k - THat (meshNode tFinal Nt k)) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * (T_seq (k + 1) - THat (meshNode tFinal Nt (k + 1))) ^ 2 := by
    positivity
  exact mul_nonneg hstep (add_nonneg h1 h2)

/-- Nonnegativity of `discreteTrackingObj` when `0 ≤ tFinal`. -/
theorem discreteTrackingObj_nonneg {tFinal : ℝ} (htFinal : 0 ≤ tFinal) (THat T : ℝ → ℝ)
    (Nt : ℕ) : 0 ≤ discreteTrackingObj tFinal THat T Nt := by
  rw [discreteTrackingObj_eq_discreteTrackingObjVec (T_seq := fun k ↦ T (meshNode tFinal Nt k))
    (fun _ _ ↦ rfl)]
  exact discreteTrackingObjVec_nonneg htFinal THat Nt _

end DiscreteObjective

/-! ### 2. Quadrature O(Δt²) and Coupled IIM O(Δt) Objective Convergence -/

section ObjectiveConvergence

private lemma pos_of_partition {tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    (htFinal : 0 < tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) : 0 < N := by
  by_contra h0
  obtain rfl : N = 0 := Nat.eq_zero_of_not_pos h0
  linarith

private lemma compact_abs_bound_Icc {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Set.Icc a b)) : ∃ M ≥ 0, ∀ t ∈ Set.Icc a b, |φ t| ≤ M := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hφ.abs
  exact ⟨|φ x|, abs_nonneg _, fun t ht ↦ hx ht⟩

private lemma compact_piece_sup_bound {τ : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hτ_mono : MonotoneOn τ (Set.Iic N)) {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ i : Fin N, ContinuousOn (φ i) (Set.Icc (τ i.1) (τ (i.1 + 1)))) :
    ∃ M ≥ 0, ∀ i : Fin N, ∀ t ∈ Set.Icc (τ i.1) (τ (i.1 + 1)), |φ i t| ≤ M := by
  classical
  have hbd : ∀ i : Fin N, ∃ M ≥ 0, ∀ t ∈ Set.Icc (τ i.1) (τ (i.1 + 1)), |φ i t| ≤ M := fun i ↦
    compact_abs_bound_Icc (hτ_mono i.isLt.le (Nat.succ_le_of_lt i.isLt) (Nat.le_succ i.1))
      (hφ i)
  let i₀ : Fin N := ⟨0, hN⟩
  refine ⟨Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ (fun i ↦ (hbd i).choose),
    (hbd i₀).choose_spec.1.trans
      (Finset.le_sup' (fun i ↦ (hbd i).choose) (Finset.mem_univ i₀)),
    fun i t ht ↦ ((hbd i).choose_spec.2 t ht).trans
      (Finset.le_sup' (fun i ↦ (hbd i).choose) (Finset.mem_univ i))⟩

private lemma sub_Icc_piece {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ} (hτ0 : τ 0 = 0)
    (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) (i : Fin N) :
    Set.Icc (τ i.1) (τ (i.1 + 1)) ⊆ Set.Icc 0 tFinal := fun _ ht ↦
  ⟨(hτ0 ▸ hτ_mono (Nat.zero_le N) i.isLt.le (Nat.zero_le i.1)).trans ht.1,
    ht.2.trans ((hτ_mono (Nat.succ_le_of_lt i.isLt) (Set.mem_Iic.mpr le_rfl)
      (Nat.succ_le_of_lt i.isLt)).trans hτN.le)⟩

private lemma intervalIntegrable_pwCont {τ : ℕ → ℝ} {N : ℕ} {tFinal : ℝ}
    (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (hτ_mono : MonotoneOn τ (Set.Iic N)) {h : ℝ → ℝ}
    (hh : ∀ i : Fin N, ∃ hi : ℝ → ℝ, ContinuousOn hi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      Set.EqOn h hi (Set.Ioo (τ i.1) (τ (i.1 + 1)))) :
    IntervalIntegrable h volume 0 tFinal := by
  have hint : IntervalIntegrable h volume (τ 0) (τ N) :=
    IntervalIntegrable.trans_iterate fun i hi ↦ by
      obtain ⟨hi_fun, hi_cont, hi_eq⟩ := hh ⟨i, hi⟩
      have hle : τ i ≤ τ (i + 1) := hτ_mono hi.le (Nat.succ_le_of_lt hi) (Nat.le_succ i)
      refine (hi_cont.intervalIntegrable_of_Icc hle).congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hle] at ht
      exact (hi_eq ht).symm
  rwa [hτ0, hτN] at hint

private lemma exists_piece_of_notMem_nodes {τ : ℕ → ℝ} {N : ℕ} {tFinal t : ℝ}
    (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (ht : t ∈ Set.Ioo 0 tFinal)
    (hnot : t ∉ (((Finset.range (N + 1)).image τ : Finset ℝ) : Set ℝ)) :
    ∃ i : Fin N, t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)) := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ τ k ≤ t
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N),
    hτ0 ▸ ht.1.le⟩⟩
  let i₀ := S.max' hS_ne
  have hi₀_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  have hi₀_τ : τ i₀ ≤ t := hi₀_mem.2
  have hi₀_lt : i₀ < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem.1))
    fun heq ↦ by rw [heq, hτN] at hi₀_τ; linarith [ht.2]
  have hne_i : τ i₀ ≠ t := fun heq ↦ hnot (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨i₀, hi₀_mem.1, heq⟩))
  have hne_succ : τ (i₀ + 1) ≠ t := fun heq ↦ hnot (Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨i₀ + 1, Finset.mem_range.mpr (by omega), heq⟩))
  have hgt : t < τ (i₀ + 1) := by
    by_contra hle
    push Not at hle
    exact absurd (Finset.le_max' S (i₀ + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)) (Nat.not_succ_le_self i₀)
  exact ⟨⟨i₀, hi₀_lt⟩, lt_of_le_of_ne hi₀_τ hne_i, lt_of_le_of_ne hgt.le hne_succ.symm⟩

private lemma exists_piece_of_disjoint_nodes {τ : ℕ → ℝ} {N : ℕ} {tFinal c d : ℝ}
    (hτ0 : τ 0 = 0) (hτN : τ N = tFinal) (hcd : c < d) (hsub : Set.Icc c d ⊆ Set.Icc 0 tFinal)
    (hdisj : Disjoint (((Finset.range (N + 1)).image τ : Finset ℝ) : Set ℝ) (Set.Ioo c d)) :
    ∃ i : Fin N, τ i.1 ≤ c ∧ d ≤ τ (i.1 + 1) := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ τ k ≤ c
  have hc0 : 0 ≤ c := (hsub ⟨le_rfl, hcd.le⟩).1
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N),
    hτ0 ▸ hc0⟩⟩
  let i₀ := S.max' hS_ne
  have hi₀_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  have hi₀_τ : τ i₀ ≤ c := hi₀_mem.2
  have hi₀_lt : i₀ < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem.1))
    fun heq ↦ by rw [heq, hτN] at hi₀_τ; linarith [(hsub ⟨hcd.le, le_rfl⟩).2]
  have hc_lt : c < τ (i₀ + 1) := by
    by_contra hle
    push Not at hle
    exact absurd (Finset.le_max' S (i₀ + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)) (Nat.not_succ_le_self i₀)
  have hd_le : d ≤ τ (i₀ + 1) := by
    by_contra hlt
    push Not at hlt
    exact Set.disjoint_left.mp hdisj
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i₀ + 1, Finset.mem_range.mpr (by omega), rfl⟩))
      ⟨hc_lt, hlt⟩
  exact ⟨⟨i₀, hi₀_lt⟩, hi₀_τ, hd_le⟩

private lemma hasDerivAt_half_sq_sub {T THat dT dTHat : ℝ → ℝ} {t : ℝ}
    (hT : HasDerivAt T (dT t) t) (hTHat : HasDerivAt THat (dTHat t) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (T s - THat s) ^ 2)
      ((T t - THat t) * (dT t - dTHat t)) t := by
  have hsq : HasDerivAt (fun s ↦ (T s - THat s) ^ 2)
      ((2 : ℝ) * (T t - THat t) ^ 1 * (dT t - dTHat t)) t :=
    (hT.sub hTHat).fun_pow 2
  convert hsq.const_mul (1 / 2 : ℝ) using 1
  ring

private lemma hasDerivAt_prod_sub {T THat dT ddT dTHat ddTHat : ℝ → ℝ} {t : ℝ}
    (hT : HasDerivAt T (dT t) t) (hdT : HasDerivAt dT (ddT t) t)
    (hTHat : HasDerivAt THat (dTHat t) t) (hdTHat : HasDerivAt dTHat (ddTHat t) t) :
    HasDerivAt (fun s ↦ (T s - THat s) * (dT s - dTHat s))
      ((dT t - dTHat t) ^ 2 + (T t - THat t) * (ddT t - ddTHat t)) t := by
  convert (hT.sub hTHat).mul (hdT.sub hdTHat) using 1
  simp only [Pi.sub_apply]
  ring

/-- **Quadrature $\mathcal{O}(\Delta t^2)$ accuracy on the exact state** (`\label{S:disstateobj}`,
Eq. 306): when `f` is piecewise-$C^1$ on `[τ i, τ (i+1)]` and `THat` is $C^2$ on `[0, tFinal]`,
`|(reducedTrackingObj ... v) - (discreteTrackingObj ... (exactState ... v) Nt)| ≤ C_quad * Δt^2`
for all `0 < Nt`. -/
theorem abs_reducedTrackingObj_sub_discreteTrackingObj_le
    {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ} {f THat THat' THat'' : ℝ → ℝ}
    (v : Fin N → ℝ) (htFinal : 0 < tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hf_ext : ∀ i : Fin N, ∃ fi fi' : ℝ → ℝ,
      ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ContinuousOn fi' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      (∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt fi (fi' t) t) ∧
      Set.EqOn f fi (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hTHat_cont : ContinuousOn THat (Set.Icc 0 tFinal))
    (hTHat'_cont : ContinuousOn THat' (Set.Icc 0 tFinal))
    (hTHat''_cont : ContinuousOn THat'' (Set.Icc 0 tFinal))
    (hTHat_deriv : ∀ t ∈ Set.Ioo 0 tFinal, HasDerivAt THat (THat' t) t)
    (hTHat'_deriv : ∀ t ∈ Set.Ioo 0 tFinal, HasDerivAt THat' (THat'' t) t) :
    ∃ C_quad ≥ 0, ∀ Nt : ℕ, 0 < Nt →
      |reducedTrackingObj K C Ts T0 tFinal τ N f THat v -
        discreteTrackingObj tFinal THat (exactState K C Ts T0 τ N f v) Nt| ≤
        C_quad * meshStep tFinal Nt ^ 2 := by
  classical
  have hN := pos_of_partition htFinal hτ0 hτN
  choose fi fi' hfi_cont hfi'_cont hfi_deriv hfi_eq using hf_ext
  have hf_int := intervalIntegrable_pwCont hτ0 hτN hτ_mono fun i ↦
    ⟨fi i, hfi_cont i, hfi_eq i⟩
  let T := exactState K C Ts T0 τ N f v
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (T t - THat t) ^ 2
  have hT_cont : ContinuousOn T (Set.Icc 0 tFinal) := continuousOn_exactState hf_int
  have hφ_cont : ContinuousOn φ (Set.Icc 0 tFinal) :=
    continuousOn_const.mul ((hT_cont.sub hTHat_cont).pow 2)
  obtain ⟨MT, hMT0, hMT⟩ := compact_abs_bound_Icc htFinal.le hT_cont
  obtain ⟨Mdiff, hMdiff0, hMdiff⟩ :=
    compact_abs_bound_Icc htFinal.le (hT_cont.sub continuousOn_const)
  obtain ⟨MTHat, hMTHat0, hMTHat⟩ := compact_abs_bound_Icc htFinal.le hTHat_cont
  obtain ⟨MTHat', hMTHat'0, hMTHat'⟩ := compact_abs_bound_Icc htFinal.le hTHat'_cont
  obtain ⟨MTHat'', hMTHat''0, hMTHat''⟩ := compact_abs_bound_Icc htFinal.le hTHat''_cont
  obtain ⟨Mf, hMf0, hMf⟩ := compact_piece_sup_bound hN hτ_mono hfi_cont
  obtain ⟨Mf', hMf'0, hMf'⟩ := compact_piece_sup_bound hN hτ_mono hfi'_cont
  let i₀ : Fin N := ⟨0, hN⟩
  let Mv : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ fun i ↦ |v i|
  have hMv0 : 0 ≤ Mv :=
    (abs_nonneg (v i₀)).trans (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ i₀))
  let D1 : ℝ := |K| * Mdiff + |C| * Mv + Mf + MTHat'
  let D2 : ℝ := K ^ 2 * Mdiff + |K| * (|C| * Mv + Mf) + Mf' + MTHat''
  let L : ℝ := (MT + MTHat) * D1
  let M : ℝ := D1 ^ 2 + (MT + MTHat) * D2
  have hD1 : 0 ≤ D1 := by positivity
  have hD2 : 0 ≤ D2 := by positivity
  have hL : 0 ≤ L := by positivity
  have hM : 0 ≤ M := by positivity
  let F : Finset ℝ := (Finset.range (N + 1)).image τ
  have hsub := sub_Icc_piece hτ0 hτN hτ_mono
  let dT : Fin N → ℝ → ℝ := fun i t ↦ -K * (T t - Ts) + C * v i + fi i t
  let ddT : Fin N → ℝ → ℝ := fun i t ↦ K ^ 2 * (T t - Ts) - K * (C * v i + fi i t) + fi' i t
  have hdT_cont : ∀ i, ContinuousOn (dT i) (Set.Icc (τ i.1) (τ (i.1 + 1))) := fun i ↦
    ((((hT_cont.mono (hsub i)).sub continuousOn_const).const_mul (-K)).add
      continuousOn_const).add (hfi_cont i)
  have hddT_cont : ∀ i, ContinuousOn (ddT i) (Set.Icc (τ i.1) (τ (i.1 + 1))) := fun i ↦
    ((((((hT_cont.mono (hsub i)).sub continuousOn_const).const_mul (K ^ 2)).sub
      ((continuousOn_const.add (hfi_cont i)).const_mul K))).add (hfi'_cont i))
  have hdT1 : ∀ i, ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt T (dT i t) t := fun i t ht ↦ by
    have hf_c := ((hfi_cont i).continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hfi_eq i hs).symm)
    simpa only [dT, hfi_eq i ht] using hasDerivAt_exactState_of_mem_Ioo (K := K) (C := C)
      (Ts := Ts) (T0 := T0) hτ0.symm.le hτN.le hτ_mono v hf_int ht hf_c
  have hddT1 : ∀ i, ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt (dT i) (ddT i t) t :=
    fun i t ht ↦ (((((hdT1 i t ht).sub_const Ts).const_mul (-K)).add_const (C * v i)).add
      (hfi_deriv i t ht)).congr_deriv (by simp only [ddT]; ring)
  have hdT_bd : ∀ i, ∀ t ∈ Set.Icc (τ i.1) (τ (i.1 + 1)), |dT i t - THat' t| ≤ D1 := fun i t ht ↦ by
    have hMv_b : |v i| ≤ Mv := Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)
    have h1 : |-K * (T t - Ts) + C * v i + fi i t| ≤ |K| * Mdiff + |C| * Mv + Mf := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
        (hMf i t ht))
      · rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (by simpa using hMdiff t (hsub i ht)) (abs_nonneg K)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hMv_b (abs_nonneg C)
    exact ((abs_sub _ _).trans (add_le_add h1 (hMTHat' t (hsub i ht)))).trans_eq (by dsimp [D1])
  have hddT_bd : ∀ i, ∀ t ∈ Set.Icc (τ i.1) (τ (i.1 + 1)), |ddT i t - THat'' t| ≤ D2 :=
    fun i t ht ↦ by
      have hMv_b : |v i| ≤ Mv := Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)
      have h1 : |K ^ 2 * (T t - Ts) - K * (C * v i + fi i t)| ≤
          K ^ 2 * Mdiff + |K| * (|C| * Mv + Mf) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg K), abs_mul K]
        exact add_le_add (mul_le_mul_of_nonneg_left (by simpa using hMdiff t (hsub i ht))
          (sq_nonneg K)) (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hMv_b (abs_nonneg C)) (hMf i t ht)))
          (abs_nonneg K))
      have h2 := (abs_add_le _ _).trans (add_le_add h1 (hMf' i t ht))
      exact ((abs_sub _ _).trans (add_le_add h2 (hMTHat'' t (hsub i ht)))).trans_eq
        (by dsimp [D2])
  have hTdiff_bd : ∀ t ∈ Set.Icc 0 tFinal, |T t - THat t| ≤ MT + MTHat := fun t ht ↦
    (abs_sub _ _).trans (add_le_add (hMT t ht) (hMTHat t ht))
  have hlip : ∀ x ∈ Set.Icc 0 tFinal, ∀ y ∈ Set.Icc 0 tFinal, |φ x - φ y| ≤ L * |x - y| := by
    let φ' : ℝ → ℝ := fun t ↦
      if h : ∃ i : Fin N, t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)) then
        (T t - THat t) * (dT h.choose t - THat' t)
      else 0
    refine Quadrature.lipschitzOn_of_continuousOn_hasDerivAt_off_finset
      (f' := φ') (F := F) htFinal.le hφ_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · obtain ⟨i, hi⟩ := exists_piece_of_notMem_nodes hτ0 hτN ht.1 ht.2
      have hφ'_eq : φ' t = (T t - THat t) * (dT i t - THat' t) := by
        have hex : ∃ j : Fin N, t ∈ Set.Ioo (τ j.1) (τ (j.1 + 1)) := ⟨i, hi⟩
        simp only [φ', hex, ↓reduceDIte]
        have heq_i : hex.choose = i := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · linarith [hτ_mono (Nat.succ_le_of_lt hex.choose.isLt) i.isLt.le
              (Nat.succ_le_of_lt hlt), hex.choose_spec.2, hi.1]
          · linarith [hτ_mono (Nat.succ_le_of_lt i.isLt) hex.choose.isLt.le
              (Nat.succ_le_of_lt hgt), hi.2, hex.choose_spec.1]
        rw [heq_i]
      rw [hφ'_eq]
      exact hasDerivAt_half_sq_sub (hdT1 i t hi) (hTHat_deriv t ht.1)
    · obtain ⟨i, hi⟩ := exists_piece_of_notMem_nodes hτ0 hτN ht.1 ht.2
      have hex : ∃ j : Fin N, t ∈ Set.Ioo (τ j.1) (τ (j.1 + 1)) := ⟨i, hi⟩
      simp only [φ', hex, ↓reduceDIte, abs_mul]
      exact mul_le_mul (hTdiff_bd t (Set.Ioo_subset_Icc_self ht.1))
        (hdT_bd hex.choose t (Set.Ioo_subset_Icc_self hex.choose_spec)) (abs_nonneg _)
        (by positivity)
  have hC2 : ∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.Icc 0 tFinal →
      Disjoint (F : Set ℝ) (Set.Ioo c d) →
      ∃ g' g'' : ℝ → ℝ, ContinuousOn g' (Set.Icc c d) ∧
        (∀ x ∈ Set.Ioo c d, HasDerivAt φ (g' x) x) ∧
        (∀ x ∈ Set.Ioo c d, HasDerivAt g' (g'' x) x) ∧
        IntervalIntegrable g'' volume c d ∧
        (∀ x ∈ Set.Ioo c d, |g'' x| ≤ M) := by
    intro c d hcd hsub_cd hdisj
    rcases hcd.eq_or_lt with rfl | hlt
    · refine ⟨fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, ?_, ?_, intervalIntegrable_const, ?_⟩
      · intro x hx; simp at hx
      · intro x hx; simp at hx
      · intro x hx; simp at hx
    · obtain ⟨i, hci, hid⟩ := exists_piece_of_disjoint_nodes hτ0 hτN hlt hsub_cd hdisj
      have hsub_piece : Set.Icc c d ⊆ Set.Icc (τ i.1) (τ (i.1 + 1)) := fun _ hx ↦
        ⟨hci.trans hx.1, hx.2.trans hid⟩
      have hle_i : τ i.1 ≤ τ (i.1 + 1) :=
        hτ_mono i.isLt.le (Nat.succ_le_of_lt i.isLt) (Nat.le_succ i.1)
      let g' : ℝ → ℝ := fun t ↦ (T t - THat t) * (dT i t - THat' t)
      let g'' : ℝ → ℝ := fun t ↦ (dT i t - THat' t) ^ 2 + (T t - THat t) * (ddT i t - THat'' t)
      have hg'_cont : ContinuousOn g' (Set.Icc c d) :=
        ((hT_cont.sub hTHat_cont).mono hsub_cd).mul
          (((hdT_cont i).sub (hTHat'_cont.mono (hsub i))).mono hsub_piece)
      have hg''_cont : ContinuousOn g'' (Set.Icc c d) :=
        ((((hdT_cont i).sub (hTHat'_cont.mono (hsub i))).pow 2).add
          (((hT_cont.mono (hsub i)).sub (hTHat_cont.mono (hsub i))).mul
            ((hddT_cont i).sub (hTHat''_cont.mono (hsub i))))).mono hsub_piece
      refine ⟨g', g'', hg'_cont, fun x hx ↦ ?_, fun x hx ↦ ?_,
        hg''_cont.intervalIntegrable_of_Icc hlt.le, fun x hx ↦ ?_⟩
      · have hx_p : x ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)) := ⟨hci.trans_lt hx.1, hx.2.trans_le hid⟩
        have hx_Ioo : x ∈ Set.Ioo 0 tFinal :=
          ⟨lt_of_le_of_lt (hsub i (left_mem_Icc.mpr hle_i)).1 hx_p.1,
            lt_of_lt_of_le hx_p.2 (hsub i (right_mem_Icc.mpr hle_i)).2⟩
        exact hasDerivAt_half_sq_sub (hdT1 i x hx_p) (hTHat_deriv x hx_Ioo)
      · have hx_p : x ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)) := ⟨hci.trans_lt hx.1, hx.2.trans_le hid⟩
        have hx_Ioo : x ∈ Set.Ioo 0 tFinal :=
          ⟨lt_of_le_of_lt (hsub i (left_mem_Icc.mpr hle_i)).1 hx_p.1,
            lt_of_lt_of_le hx_p.2 (hsub i (right_mem_Icc.mpr hle_i)).2⟩
        exact hasDerivAt_prod_sub (hdT1 i x hx_p) (hddT1 i x hx_p) (hTHat_deriv x hx_Ioo)
          (hTHat'_deriv x hx_Ioo)
      · have hx_p := hsub_piece (Set.Ioo_subset_Icc_self hx)
        have hx_0 := hsub_cd (Set.Ioo_subset_Icc_self hx)
        dsimp only [g'', M]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdT_bd i x hx_p) 2
        · rw [abs_mul]
          exact mul_le_mul (hTdiff_bd x hx_0) (hddT_bd i x hx_p) (abs_nonneg _) (by positivity)
  refine ⟨M * tFinal / 12 + (F.card : ℝ) * (L / 2), by positivity, fun Nt hNt ↦ ?_⟩
  have hpw := Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2
    (F := F) htFinal.le hNt hL hM hφ_cont hlip hC2
  rw [reducedTrackingObj_def, trackingObj_def, ← intervalIntegral.integral_const_mul,
    discreteTrackingObj_def]
  refine hpw.trans_eq ?_
  have hNt_ne : (Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt.ne'
  rw [meshStep_apply, sub_zero]
  field_simp

/-- **Coupled $\mathcal{O}(\Delta t)$ convergence of the discrete tracking objective on IIM state
rollouts**: combining `abs_reducedTrackingObj_sub_discreteTrackingObj_le` with the
$\mathcal{O}(\Delta t)$ IIM state error `abs_stateIIMRollout_sub_exactState_le` yields
`|reducedTrackingObj ... v - discreteTrackingObjVec tFinal THat Nt (stateIIMRollout ... Nt)| ≤
  C_obj * meshStep tFinal Nt` on every resolved mesh. -/
theorem abs_reducedTrackingObj_sub_discreteTrackingObjVec_IIM_le
    {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ} {f THat THat' THat'' : ℝ → ℝ}
    (v : Fin N → ℝ) (htFinal : 0 < tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hf_ext : ∀ i : Fin N, ∃ fi fi' : ℝ → ℝ,
      ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ContinuousOn fi' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      (∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt fi (fi' t) t) ∧
      Set.EqOn f fi (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hTHat_cont : ContinuousOn THat (Set.Icc 0 tFinal))
    (hTHat'_cont : ContinuousOn THat' (Set.Icc 0 tFinal))
    (hTHat''_cont : ContinuousOn THat'' (Set.Icc 0 tFinal))
    (hTHat_deriv : ∀ t ∈ Set.Ioo 0 tFinal, HasDerivAt THat (THat' t) t)
    (hTHat'_deriv : ∀ t ∈ Set.Ioo 0 tFinal, HasDerivAt THat' (THat'' t) t) :
    ∃ C_obj ≥ 0, ∀ Nt : ℕ, 0 < Nt →
      (∀ i : Fin N, meshStep tFinal Nt ≤ τ (i.1 + 1) - τ i.1) →
      |reducedTrackingObj K C Ts T0 tFinal τ N f THat v -
        discreteTrackingObjVec tFinal THat Nt
          (stateIIMRollout K C Ts T0 tFinal τ N f v Nt)| ≤
        C_obj * meshStep tFinal Nt := by
  classical
  have hN := pos_of_partition htFinal hτ0 hτN
  obtain ⟨C_quad, hC_quad, hquad⟩ := abs_reducedTrackingObj_sub_discreteTrackingObj_le
    (K := K) (C := C) (Ts := Ts) (T0 := T0) v htFinal hτ0 hτN hτ_mono hf_ext
    hTHat_cont hTHat'_cont hTHat''_cont hTHat_deriv hTHat'_deriv
  obtain ⟨C₁, hC₁, hstate⟩ := abs_stateIIMRollout_sub_exactState_le
    (K := K) (C := C) (Ts := Ts) (T0 := T0) v htFinal hτ0 hτN hτ_mono hf_ext
  choose fi _ hfi_cont _ _ hfi_eq using hf_ext
  have hf_int := intervalIntegrable_pwCont hτ0 hτN hτ_mono fun i ↦
    ⟨fi i, hfi_cont i, hfi_eq i⟩
  let T := exactState K C Ts T0 τ N f v
  obtain ⟨MT, hMT0, hMT⟩ := compact_abs_bound_Icc htFinal.le (continuousOn_exactState hf_int)
  obtain ⟨MTHat, hMTHat0, hMTHat⟩ := compact_abs_bound_Icc htFinal.le hTHat_cont
  let C_nodal : ℝ := tFinal * ((MT + MTHat + C₁ * tFinal / 2) * C₁)
  refine ⟨C_quad * tFinal + C_nodal, by positivity, fun Nt hNt hres ↦ ?_⟩
  have hdt0 := meshStep_nonneg htFinal.le Nt
  have hdt_le : meshStep tFinal Nt ≤ tFinal := by
    have h0 := hres ⟨0, hN⟩
    have h1 := hτ_mono (show (1 : ℕ) ∈ Set.Iic N by simp; omega) (Set.mem_Iic.mpr le_rfl)
      (Nat.succ_le_of_lt hN)
    linarith [hτ0, hτN]
  let T_num := stateIIMRollout K C Ts T0 tFinal τ N f v Nt
  let g_num : ℝ → ℝ := fun t ↦
    if h : ∃ k : ℕ, meshNode tFinal Nt k = t then
      (1 / 2 : ℝ) * (T_num h.choose - THat t) ^ 2
    else 0
  have hg_num_at : ∀ k : ℕ,
      g_num (intervalIntegral.trapezoidalNode 0 tFinal Nt k) =
        (1 / 2 : ℝ) * (T_num k - THat (meshNode tFinal Nt k)) ^ 2 := fun k ↦ by
    rw [← meshNode_eq_trapezoidalNode]
    have hex : ∃ j : ℕ, meshNode tFinal Nt j = meshNode tFinal Nt k := ⟨k, rfl⟩
    dsimp only [g_num]
    rw [dite_eq_left hex, (strictMono_meshNode htFinal hNt).injective hex.choose_spec]
  have hdisc_eq : discreteTrackingObjVec tFinal THat Nt T_num =
      intervalIntegral.compositeTrapezoidal g_num 0 tFinal Nt := by
    rw [discreteTrackingObjVec_def, intervalIntegral.compositeTrapezoidal_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalNode_succ_sub,
      ← meshStep_eq_trapezoidalStep, hg_num_at k, hg_num_at (k + 1)]
  have hnodal : ∀ k ≤ Nt,
      |(1 / 2 : ℝ) * (T (intervalIntegral.trapezoidalNode 0 tFinal Nt k) -
          THat (intervalIntegral.trapezoidalNode 0 tFinal Nt k)) ^ 2 -
        g_num (intervalIntegral.trapezoidalNode 0 tFinal Nt k)| ≤
        ((MT + MTHat + C₁ * tFinal / 2) * C₁) * meshStep tFinal Nt := by
    intro k hk
    rw [hg_num_at k, ← meshNode_eq_trapezoidalNode]
    set a := T (meshNode tFinal Nt k) - THat (meshNode tFinal Nt k)
    set b := T_num k - THat (meshNode tFinal Nt k)
    have hmem := meshNode_mem_Icc htFinal.le hk
    have ha_bd : |a| ≤ MT + MTHat := (abs_sub _ _).trans (add_le_add (hMT _ hmem) (hMTHat _ hmem))
    have hab_bd : |a - b| ≤ C₁ * meshStep tFinal Nt := by
      rw [show a - b = T (meshNode tFinal Nt k) - T_num k by dsimp [a, b]; ring, abs_sub_comm]
      exact hstate Nt hNt hres k hk
    have hb_bd : |b| ≤ MT + MTHat + C₁ * tFinal := by
      have htri : |b| ≤ |a| + |a - b| := by
        rw [abs_sub_comm a b]
        simpa [sub_eq_add_neg, add_comm] using abs_sub_le b a 0
      nlinarith [mul_le_mul_of_nonneg_left hdt_le hC₁]
    have hsum_bd : |a + b| ≤ 2 * (MT + MTHat) + C₁ * tFinal := by
      linarith [abs_add_le a b]
    rw [show (1 / 2 : ℝ) * a ^ 2 - (1 / 2 : ℝ) * b ^ 2 = (1 / 2 : ℝ) * ((a + b) * (a - b)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      (1 / 2 : ℝ) * (|a + b| * |a - b|)
          ≤ (1 / 2 : ℝ) * ((2 * (MT + MTHat) + C₁ * tFinal) * (C₁ * meshStep tFinal Nt)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsum_bd hab_bd (abs_nonneg _) (by positivity))
              (by norm_num)
      _ = ((MT + MTHat + C₁ * tFinal / 2) * C₁) * meshStep tFinal Nt := by ring
  have hstab := Quadrature.abs_compositeTrapezoidal_sub_le_of_nodal_bound
    (f := fun t ↦ (1 / 2 : ℝ) * (T t - THat t) ^ 2) (g := g_num) htFinal.le hNt hnodal
  rw [sub_zero, ← discreteTrackingObj_def, ← hdisc_eq] at hstab
  have hq_lin : C_quad * meshStep tFinal Nt ^ 2 ≤ C_quad * tFinal * meshStep tFinal Nt := by
    nlinarith [mul_le_mul_of_nonneg_left hdt_le hdt0]
  calc
    |reducedTrackingObj K C Ts T0 tFinal τ N f THat v -
        discreteTrackingObjVec tFinal THat Nt T_num|
        ≤ |reducedTrackingObj K C Ts T0 tFinal τ N f THat v -
            discreteTrackingObj tFinal THat T Nt| +
          |discreteTrackingObj tFinal THat T Nt -
            discreteTrackingObjVec tFinal THat Nt T_num| := abs_sub_le _ _ _
    _ ≤ C_quad * meshStep tFinal Nt ^ 2 + C_nodal * meshStep tFinal Nt :=
          add_le_add (hquad Nt hNt) (hstab.trans_eq (by dsimp [C_nodal]; ring))
    _ ≤ (C_quad * tFinal + C_nodal) * meshStep tFinal Nt := by linarith

end ObjectiveConvergence

/-! ### 3. Discrete Adjoint Gradient and O(Δt²) / O(Δt) Convergence -/

section DiscreteGradient

/-- Composite trapezoidal approximation `(g_{\Delta t})_i` of `reducedGradComponent ... i` over
`[\tau_i, \tau_{i+1}]` using `Nti` uniform sub-panels (Eqs. 319–329). -/
noncomputable def discreteGradComponent (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (lam : ℝ → ℝ) (Nti : ℕ) (i : Fin N) : ℝ :=
  intervalIntegral.compositeTrapezoidal (fun t ↦ -C * lam t) (τ i.1) (τ (i.1 + 1)) Nti

/-- Definitional unfolding of `discreteGradComponent`. -/
theorem discreteGradComponent_def (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (lam : ℝ → ℝ) (Nti : ℕ) (i : Fin N) :
    discreteGradComponent C τ N lam Nti i =
      intervalIntegral.compositeTrapezoidal (fun t ↦ -C * lam t) (τ i.1) (τ (i.1 + 1)) Nti := rfl

/-- Sequence-evaluated discrete gradient component `(g_{\Delta t})_i` from local nodal adjoint
values `lamSub : ℕ → ℝ` on `[\tau_i, \tau_{i+1}]` (Eq. 328). -/
noncomputable def discreteGradComponentSeq (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (Nti : ℕ) (i : Fin N) (lamSub : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range Nti,
    ((τ (i.1 + 1) - τ i.1) / (Nti : ℝ) / 2) * (-C * lamSub k + -C * lamSub (k + 1))

/-- Definitional unfolding of `discreteGradComponentSeq`. -/
theorem discreteGradComponentSeq_def (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (Nti : ℕ) (i : Fin N) (lamSub : ℕ → ℝ) :
    discreteGradComponentSeq C τ N Nti i lamSub =
      ∑ k ∈ Finset.range Nti,
        ((τ (i.1 + 1) - τ i.1) / (Nti : ℝ) / 2) * (-C * lamSub k + -C * lamSub (k + 1)) := rfl

/-- Full discrete reduced-space gradient vector `g_{\Delta t} : Fin N → ℝ` from a continuous
adjoint function `lam : ℝ → ℝ`. -/
noncomputable def discreteGradVec (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (lam : ℝ → ℝ) (NtSub : Fin N → ℕ) : Fin N → ℝ :=
  fun i ↦ discreteGradComponent C τ N lam (NtSub i) i

/-- Definitional unfolding of `discreteGradVec`. -/
theorem discreteGradVec_def (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (lam : ℝ → ℝ) (NtSub : Fin N → ℕ) :
    discreteGradVec C τ N lam NtSub =
      fun i ↦ discreteGradComponent C τ N lam (NtSub i) i := rfl

/-- Coordinate evaluation of `discreteGradVec`. -/
@[simp, grind =]
theorem discreteGradVec_apply (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (lam : ℝ → ℝ) (NtSub : Fin N → ℕ) (i : Fin N) :
    discreteGradVec C τ N lam NtSub i = discreteGradComponent C τ N lam (NtSub i) i := rfl

/-- Full discrete reduced-space gradient vector `g_{\Delta t} : Fin N → ℝ` from local nodal
adjoint sequences `lamSub : Fin N → ℕ → ℝ`. -/
noncomputable def discreteGradVecSeq (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (NtSub : Fin N → ℕ) (lamSub : Fin N → ℕ → ℝ) : Fin N → ℝ :=
  fun i ↦ discreteGradComponentSeq C τ N (NtSub i) i (lamSub i)

/-- Definitional unfolding of `discreteGradVecSeq`. -/
theorem discreteGradVecSeq_def (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (NtSub : Fin N → ℕ) (lamSub : Fin N → ℕ → ℝ) :
    discreteGradVecSeq C τ N NtSub lamSub =
      fun i ↦ discreteGradComponentSeq C τ N (NtSub i) i (lamSub i) := rfl

/-- Coordinate evaluation of `discreteGradVecSeq`. -/
@[simp, grind =]
theorem discreteGradVecSeq_apply (C : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (NtSub : Fin N → ℕ) (lamSub : Fin N → ℕ → ℝ) (i : Fin N) :
    discreteGradVecSeq C τ N NtSub lamSub i =
      discreteGradComponentSeq C τ N (NtSub i) i (lamSub i) := rfl

/-- Whenever `lamSub k = lam (trapezoidalNode (τ i.1) (τ (i.1 + 1)) Nti k)` for `k ≤ Nti`,
`discreteGradComponent` agrees with `discreteGradComponentSeq`. -/
theorem discreteGradComponent_eq_discreteGradComponentSeq {C : ℝ} {τ : ℕ → ℝ} {N Nti : ℕ}
    {lam : ℝ → ℝ} {i : Fin N} {lamSub : ℕ → ℝ}
    (hlam : ∀ k ≤ Nti,
      lamSub k = lam (intervalIntegral.trapezoidalNode (τ i.1) (τ (i.1 + 1)) Nti k)) :
    discreteGradComponent C τ N lam Nti i = discreteGradComponentSeq C τ N Nti i lamSub := by
  rw [discreteGradComponent_def, intervalIntegral.compositeTrapezoidal_def,
    discreteGradComponentSeq_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < Nti := Finset.mem_range.mp hk
  rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalNode_succ_sub,
    intervalIntegral.trapezoidalStep_def, hlam k hk_lt.le, hlam (k + 1) hk_lt]

/-- Vector equivalence between `discreteGradVec` and `discreteGradVecSeq`. -/
theorem discreteGradVec_eq_discreteGradVecSeq {C : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {lam : ℝ → ℝ} {NtSub : Fin N → ℕ} {lamSub : Fin N → ℕ → ℝ}
    (hlam : ∀ i : Fin N, ∀ k ≤ NtSub i,
      lamSub i k = lam (intervalIntegral.trapezoidalNode (τ i.1) (τ (i.1 + 1)) (NtSub i) k)) :
    discreteGradVec C τ N lam NtSub = discreteGradVecSeq C τ N NtSub lamSub :=
  funext fun i ↦ discreteGradComponent_eq_discreteGradComponentSeq (hlam i)

/-- **Quadrature $\mathcal{O}(\Delta t^2)$ accuracy of the discrete gradient** (Eq. 319):
on each subinterval `[\tau_i, \tau_{i+1}]` partitioned into `Nti` panels,
`|reducedGradComponent ... i - discreteGradComponent C τ N (exactAdjoint ...) Nti i| ≤
  C_grad2 * ((τ (i.1 + 1) - τ i.1) / Nti) ^ 2`. -/
theorem abs_reducedGradComponent_sub_discreteGradComponent_le
    {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ} {f THat THat' : ℝ → ℝ}
    (v : Fin N → ℝ) (htFinal : 0 < tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hf_ext : ∀ i : Fin N, ∃ fi fi' : ℝ → ℝ,
      ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ContinuousOn fi' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      (∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt fi (fi' t) t) ∧
      Set.EqOn f fi (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hTHat_cont : ContinuousOn THat (Set.Icc 0 tFinal))
    (hTHat'_cont : ContinuousOn THat' (Set.Icc 0 tFinal))
    (hTHat_deriv : ∀ t ∈ Set.Ioo 0 tFinal, HasDerivAt THat (THat' t) t) :
    ∃ C_grad2 ≥ 0, ∀ i : Fin N, ∀ Nti : ℕ, 0 < Nti →
      |reducedGradComponent K C Ts T0 tFinal τ N f THat v i -
        discreteGradComponent C τ N
          (exactAdjoint K tFinal (exactState K C Ts T0 τ N f v) THat 0) Nti i| ≤
        C_grad2 * ((τ (i.1 + 1) - τ i.1) / (Nti : ℝ)) ^ 2 := by
  classical
  have hN := pos_of_partition htFinal hτ0 hτN
  choose fi fi' hfi_cont hfi'_cont hfi_deriv hfi_eq using hf_ext
  have hf_int := intervalIntegrable_pwCont hτ0 hτN hτ_mono fun i ↦
    ⟨fi i, hfi_cont i, hfi_eq i⟩
  let T := exactState K C Ts T0 τ N f v
  let lam := exactAdjoint K tFinal T THat 0
  have hT_cont : ContinuousOn T (Set.Icc 0 tFinal) := continuousOn_exactState hf_int
  have hT_int := hT_cont.intervalIntegrable_of_Icc (μ := volume) htFinal.le
  have hTHat_int := hTHat_cont.intervalIntegrable_of_Icc (μ := volume) htFinal.le
  have hlam_cont : ContinuousOn lam (Set.Icc 0 tFinal) :=
    continuousOn_exactAdjoint hT_int hTHat_int (intervalIntegrable_const (c := 0))
  obtain ⟨Mlam, hMlam0, hMlam⟩ := compact_abs_bound_Icc htFinal.le hlam_cont
  obtain ⟨MT, hMT0, hMT⟩ := compact_abs_bound_Icc htFinal.le hT_cont
  obtain ⟨Mdiff, hMdiff0, hMdiff⟩ :=
    compact_abs_bound_Icc htFinal.le (hT_cont.sub continuousOn_const)
  obtain ⟨MTHat, hMTHat0, hMTHat⟩ := compact_abs_bound_Icc htFinal.le hTHat_cont
  obtain ⟨MTHat', hMTHat'0, hMTHat'⟩ := compact_abs_bound_Icc htFinal.le hTHat'_cont
  obtain ⟨Mf, hMf0, hMf⟩ := compact_piece_sup_bound hN hτ_mono hfi_cont
  let i₀ : Fin N := ⟨0, hN⟩
  let Mv : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ fun i ↦ |v i|
  have hMv0 : 0 ≤ Mv :=
    (abs_nonneg (v i₀)).trans (Finset.le_sup' (fun i ↦ |v i|) (Finset.mem_univ i₀))
  let MT' : ℝ := |K| * Mdiff + |C| * Mv + Mf
  let L : ℝ := |C| * (|K| * Mlam + MT + MTHat)
  let M : ℝ := |C| * (K ^ 2 * Mlam + |K| * (MT + MTHat + 0) + MT' + MTHat' + 0)
  have hMT' : 0 ≤ MT' := by positivity
  have hL : 0 ≤ L := by positivity
  have hM : 0 ≤ M := by positivity
  have hsub := sub_Icc_piece hτ0 hτN hτ_mono
  refine ⟨M * tFinal / 12, by positivity, fun i Nti hNti ↦ ?_⟩
  have hle_i : τ i.1 ≤ τ (i.1 + 1) := hτ_mono i.isLt.le (Nat.succ_le_of_lt i.isLt) (Nat.le_succ i.1)
  have hlen_le : τ (i.1 + 1) - τ i.1 ≤ tFinal := by
    have h0 := (hsub i (left_mem_Icc.mpr hle_i)).1
    have h1 := (hsub i (right_mem_Icc.mpr hle_i)).2
    linarith
  let ψ : ℝ → ℝ := fun t ↦ -C * lam t
  let dT_i : ℝ → ℝ := fun t ↦ -K * (T t - Ts) + C * v i + fi i t
  let dlam : ℝ → ℝ := fun t ↦ K * lam t + (T t - THat t) - 0
  let ddlam : ℝ → ℝ := fun t ↦ K ^ 2 * lam t + K * (T t - THat t - 0) + dT_i t - THat' t - 0
  have hψ_cont : ContinuousOn ψ (Set.Icc (τ i.1) (τ (i.1 + 1))) :=
    continuousOn_const.mul (hlam_cont.mono (hsub i))
  have hdT_deriv : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt T (dT_i t) t := fun t ht ↦ by
    have hf_c := ((hfi_cont i).continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hfi_eq i hs).symm)
    simpa only [dT_i, hfi_eq i ht] using hasDerivAt_exactState_of_mem_Ioo (K := K) (C := C)
      (Ts := Ts) (T0 := T0) hτ0.symm.le hτN.le hτ_mono v hf_int ht hf_c
  have hlam_d1 : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt lam (dlam t) t := fun t ht ↦ by
    have ht_0 := hsub i (Set.Ioo_subset_Icc_self ht)
    have ht_Ioo : t ∈ Set.Ioo 0 tFinal :=
      ⟨lt_of_le_of_lt (hsub i (left_mem_Icc.mpr hle_i)).1 ht.1,
        lt_of_lt_of_le ht.2 (hsub i (right_mem_Icc.mpr hle_i)).2⟩
    exact hasDerivAt_exactAdjoint_of_mem_Ioo hτ0.symm.le hτN.le hτ_mono hT_int hTHat_int
      (intervalIntegrable_const (c := 0)) ht
      (hT_cont.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2))
      (hTHat_cont.continuousAt (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)) continuousAt_const
  have hlam_d2 : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt dlam (ddlam t) t := fun t ht ↦ by
    have ht_Ioo : t ∈ Set.Ioo 0 tFinal :=
      ⟨lt_of_le_of_lt (hsub i (left_mem_Icc.mpr hle_i)).1 ht.1,
        lt_of_lt_of_le ht.2 (hsub i (right_mem_Icc.mpr hle_i)).2⟩
    exact (((((hlam_d1 t ht).const_mul K).add
      ((hdT_deriv t ht).sub (hTHat_deriv t ht_Ioo))).sub (hasDerivAt_const t (0 : ℝ))).congr_deriv
      (by simp only [ddlam, dlam]; ring))
  have hdT_bd : ∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), |dT_i t| ≤ MT' := fun t ht ↦ by
    have ht_Icc := Set.Ioo_subset_Icc_self ht
    have hMv_b : |v i| ≤ Mv := Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ i)
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      (hMf i t ht_Icc))).trans_eq (by dsimp [MT'])
    · rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (by simpa using hMdiff t (hsub i ht_Icc)) (abs_nonneg K)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hMv_b (abs_nonneg C)
  have hlip : ∀ x ∈ Set.Icc (τ i.1) (τ (i.1 + 1)),
      ∀ y ∈ Set.Icc (τ i.1) (τ (i.1 + 1)), |ψ x - ψ y| ≤ L * |x - y| := by
    refine Quadrature.lipschitzOn_of_continuousOn_hasDerivAt_off_finset
      (f' := fun t ↦ -C * dlam t) (F := ∅) hle_i hψ_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [Finset.coe_empty, Set.sdiff_empty] at ht
      exact (hlam_d1 t ht).const_mul (-C)
    · rw [Finset.coe_empty, Set.sdiff_empty] at ht
      have ht_0 := hsub i (Set.Ioo_subset_Icc_self ht)
      rw [abs_mul, abs_neg]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
      have h1 : |K * lam t + (T t - THat t) - 0| ≤ |K| * Mlam + MT + MTHat := by
        rw [sub_zero, add_assoc]
        refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans
          (add_le_add (hMT t ht_0) (hMTHat t ht_0))))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hMlam t ht_0) (abs_nonneg K)
      linarith
  have hpw := Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2
    (F := ∅) hle_i hNti hL hM hψ_cont hlip fun c d hcd hsub_cd _ ↦ ?_
  · rw [reducedGradComponent_def, ← intervalIntegral.integral_const_mul, discreteGradComponent_def]
    refine hpw.trans ?_
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_div, add_zero]
    have hNti_ne : (Nti : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNti.ne'
    have hstep_sq : 0 ≤ ((τ (i.1 + 1) - τ i.1) / (Nti : ℝ)) ^ 2 := sq_nonneg _
    have hid : M * (τ (i.1 + 1) - τ i.1) ^ 3 / (12 * (Nti : ℝ) ^ 2) =
        (M * (τ (i.1 + 1) - τ i.1) / 12) * ((τ (i.1 + 1) - τ i.1) / (Nti : ℝ)) ^ 2 := by
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen_le hM) (by norm_num)) hstep_sq
  · have hsub_Ioo : ∀ x ∈ Set.Ioo c d, x ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)) := fun x hx ↦
      ⟨lt_of_le_of_lt (hsub_cd (left_mem_Icc.mpr hcd)).1 hx.1,
        lt_of_lt_of_le hx.2 (hsub_cd (right_mem_Icc.mpr hcd)).2⟩
    have hdlam_cont : ContinuousOn dlam (Set.Icc c d) :=
      (((hlam_cont.mono (hsub i)).const_mul K).add
        ((hT_cont.mono (hsub i)).sub (hTHat_cont.mono (hsub i)))).sub continuousOn_const |>.mono
        hsub_cd
    have hddlam_cont : ContinuousOn ddlam (Set.Icc c d) :=
      ((((((hlam_cont.mono (hsub i)).const_mul (K ^ 2)).add
        (((hT_cont.mono (hsub i)).sub (hTHat_cont.mono (hsub i))).sub continuousOn_const
          |>.const_mul K))).add
        ((((hT_cont.mono (hsub i)).sub continuousOn_const).const_mul (-K)).add continuousOn_const
          |>.add (hfi_cont i))).sub (hTHat'_cont.mono (hsub i))).sub continuousOn_const |>.mono
        hsub_cd
    refine ⟨fun t ↦ -C * dlam t, fun t ↦ -C * ddlam t, continuousOn_const.mul hdlam_cont,
      fun x hx ↦ (hlam_d1 x (hsub_Ioo x hx)).const_mul (-C),
      fun x hx ↦ (hlam_d2 x (hsub_Ioo x hx)).const_mul (-C),
      (continuousOn_const.mul hddlam_cont).intervalIntegrable_of_Icc hcd,
      fun x hx ↦ ?_⟩
    have hx_p := hsub_Ioo x hx
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    have hderiv2 := abs_deriv_deriv_exactAdjoint_le hτ0.symm.le hτN.le hτ_mono hT_int hTHat_int
      (intervalIntegrable_const (c := 0))
      ((hT_cont.mono (hsub i)).mono Set.Ioo_subset_Icc_self)
      ((hTHat_cont.mono (hsub i)).mono Set.Ioo_subset_Icc_self) continuousOn_const hdT_deriv
      (fun t ht ↦ hTHat_deriv t
        ⟨lt_of_le_of_lt (hsub i (left_mem_Icc.mpr hle_i)).1 ht.1,
          lt_of_lt_of_le ht.2 (hsub i (right_mem_Icc.mpr hle_i)).2⟩)
      (fun t _ ↦ hasDerivAt_const t (0 : ℝ))
      (fun t ht ↦ hMlam t (hsub i (Set.Ioo_subset_Icc_self ht)))
      (fun t ht ↦ hMT t (hsub i (Set.Ioo_subset_Icc_self ht)))
      (fun t ht ↦ hMTHat t (hsub i (Set.Ioo_subset_Icc_self ht)))
      (fun _ _ ↦ le_rfl) hdT_bd
      (fun t ht ↦ hMTHat' t (hsub i (Set.Ioo_subset_Icc_self ht)))
      (fun _ _ ↦ le_rfl) hx_p
    have hdd_eq : deriv (deriv lam) x = ddlam x :=
      ((Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx_p)
        fun t ht ↦ (hlam_d1 t ht).deriv).deriv_eq).trans (hlam_d2 x hx_p).deriv
    rw [← hdd_eq]
    exact hderiv2.trans_eq (by simp)

private lemma trapezoidalNode_subinterval_eq_meshNode {tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ}
    {i : Fin N} {Nt m_i Nti : ℕ} (hNti : 0 < Nti)
    (hm_l : τ i.1 = meshNode tFinal Nt m_i) (hm_r : τ (i.1 + 1) = meshNode tFinal Nt (m_i + Nti)) :
    (τ (i.1 + 1) - τ i.1) / (Nti : ℝ) = meshStep tFinal Nt ∧
      ∀ k : ℕ, intervalIntegral.trapezoidalNode (τ i.1) (τ (i.1 + 1)) Nti k =
        meshNode tFinal Nt (m_i + k) := by
  have hNti_ne : (Nti : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNti.ne'
  have hdiff : τ (i.1 + 1) - τ i.1 = (Nti : ℝ) * meshStep tFinal Nt := by
    rw [hm_l, hm_r, meshNode_def, meshNode_def, Dynamics.timeGridNode_apply,
      Dynamics.timeGridNode_apply, ← meshStep_def]
    push_cast
    ring
  have hstep : (τ (i.1 + 1) - τ i.1) / (Nti : ℝ) = meshStep tFinal Nt := by
    rw [hdiff]
    field_simp
  refine ⟨hstep, fun k ↦ ?_⟩
  rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def, hstep, hm_l,
    meshNode_def, meshNode_def, Dynamics.timeGridNode_apply, Dynamics.timeGridNode_apply,
    ← meshStep_def]
  push_cast
  ring

/-- **Coupled $\mathcal{O}(\Delta t)$ convergence of the discrete reduced gradient on IIM state and
adjoint rollouts**: when the global mesh `Nt` aligns with the partition nodes
`τ i.1 = meshNode tFinal Nt m_i` and `τ (i.1 + 1) = meshNode tFinal Nt (m_i + Nti)`, combining
`abs_reducedGradComponent_sub_discreteGradComponent_le` with
`abs_adjointIIMAtNode_sub_exactAdjoint_le` yields
`|reducedGradComponent ... i - discreteGradComponentSeq ...| ≤ C_grad1 * meshStep tFinal Nt`. -/
theorem abs_reducedGradComponent_sub_discreteGradComponentSeq_IIM_le
    {K C Ts T0 tFinal : ℝ} {τ : ℕ → ℝ} {N : ℕ} {f THat THat' : ℝ → ℝ}
    (v : Fin N → ℝ) (htFinal : 0 < tFinal) (hτ0 : τ 0 = 0) (hτN : τ N = tFinal)
    (hτ_mono : MonotoneOn τ (Set.Iic N))
    (hf_ext : ∀ i : Fin N, ∃ fi fi' : ℝ → ℝ,
      ContinuousOn fi (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      ContinuousOn fi' (Set.Icc (τ i.1) (τ (i.1 + 1))) ∧
      (∀ t ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)), HasDerivAt fi (fi' t) t) ∧
      Set.EqOn f fi (Set.Ioo (τ i.1) (τ (i.1 + 1))))
    (hTHat_cont : ContinuousOn THat (Set.Icc 0 tFinal))
    (hTHat'_cont : ContinuousOn THat' (Set.Icc 0 tFinal))
    (hTHat_deriv : ∀ t ∈ Set.Ioo 0 tFinal, HasDerivAt THat (THat' t) t) :
    ∃ C_grad1 ≥ 0, ∀ Nt : ℕ, 0 < Nt →
      (∀ i : Fin N, meshStep tFinal Nt ≤ τ (i.1 + 1) - τ i.1) →
      ∀ i : Fin N, ∀ m_i Nti : ℕ, 0 < Nti →
        τ i.1 = meshNode tFinal Nt m_i →
        τ (i.1 + 1) = meshNode tFinal Nt (m_i + Nti) →
        |reducedGradComponent K C Ts T0 tFinal τ N f THat v i -
          discreteGradComponentSeq C τ N Nti i
            (fun k ↦ adjointIIMAtNode K tFinal τ N
              (stateIIMRollout K C Ts T0 tFinal τ N f v Nt) THat 0 Nt (m_i + k))| ≤
          C_grad1 * meshStep tFinal Nt := by
  classical
  have hN := pos_of_partition htFinal hτ0 hτN
  obtain ⟨C_grad2, hC_grad2, hquad⟩ := abs_reducedGradComponent_sub_discreteGradComponent_le
    (K := K) (C := C) (Ts := Ts) (T0 := T0) v htFinal hτ0 hτN hτ_mono hf_ext
    hTHat_cont hTHat'_cont hTHat_deriv
  obtain ⟨C₂, hC₂, hadj⟩ := abs_adjointIIMAtNode_sub_exactAdjoint_le
    (K := K) (C := C) (Ts := Ts) (T0 := T0) (g := 0) v htFinal hτ0 hτN hτ_mono hf_ext
    hTHat_cont (fun i ↦ ⟨THat', hTHat'_cont.mono (sub_Icc_piece hτ0 hτN hτ_mono i), fun t ht ↦
      hTHat_deriv t ⟨lt_of_le_of_lt (sub_Icc_piece hτ0 hτN hτ_mono i
        (left_mem_Icc.mpr (hτ_mono i.isLt.le (Nat.succ_le_of_lt i.isLt) (Nat.le_succ i.1)))).1 ht.1,
        lt_of_lt_of_le ht.2 (sub_Icc_piece hτ0 hτN hτ_mono i
          (right_mem_Icc.mpr (hτ_mono i.isLt.le (Nat.succ_le_of_lt i.isLt) (Nat.le_succ i.1)))).2⟩⟩)
    (fun _ ↦ ⟨0, 0, continuousOn_const, continuousOn_const,
      fun t _ ↦ hasDerivAt_const t (0 : ℝ), fun _ _ ↦ rfl⟩)
  refine ⟨C_grad2 * tFinal + tFinal * |C| * C₂, by positivity,
    fun Nt hNt hres i m_i Nti hNti hm_l hm_r ↦ ?_⟩
  have hdt_pos := meshStep_pos htFinal hNt
  obtain ⟨hstep_eq, hnode_eq⟩ := trapezoidalNode_subinterval_eq_meshNode hNti hm_l hm_r
  have hsub_i := sub_Icc_piece hτ0 hτN hτ_mono i
  have hle_i : τ i.1 ≤ τ (i.1 + 1) := hτ_mono i.isLt.le (Nat.succ_le_of_lt i.isLt) (Nat.le_succ i.1)
  have hlen_le : τ (i.1 + 1) - τ i.1 ≤ tFinal := by
    linarith [(hsub_i (left_mem_Icc.mpr hle_i)).1, (hsub_i (right_mem_Icc.mpr hle_i)).2]
  have hdt_le : meshStep tFinal Nt ≤ tFinal := by
    have h0 := hres ⟨0, hN⟩
    have h1 := hτ_mono (show (1 : ℕ) ∈ Set.Iic N by simp; omega) (Set.mem_Iic.mpr le_rfl)
      (Nat.succ_le_of_lt hN)
    linarith [hτ0, hτN]
  have hm_bound : m_i + Nti ≤ Nt := by
    have h1 : meshNode tFinal Nt (m_i + Nti) ≤ tFinal := by
      rw [← hm_r]
      exact (hsub_i (right_mem_Icc.mpr hle_i)).2
    rw [meshNode_def, Dynamics.timeGridNode_apply, zero_add, ← meshStep_def] at h1
    have h2 : ((m_i + Nti : ℕ) : ℝ) * meshStep tFinal Nt ≤ (Nt : ℝ) * meshStep tFinal Nt := by
      rwa [meshStep_def, Dynamics.nat_mul_timeGridStep 0 tFinal hNt.ne', sub_zero]
    exact Nat.cast_le.mp (le_of_mul_le_mul_right h2 hdt_pos)
  let lam := exactAdjoint K tFinal (exactState K C Ts T0 τ N f v) THat 0
  let lam_num := adjointIIMAtNode K tFinal τ N
    (stateIIMRollout K C Ts T0 tFinal τ N f v Nt) THat 0 Nt
  let ψ_num : ℝ → ℝ := fun t ↦
    if h : ∃ k : ℕ, meshNode tFinal Nt k = t then -C * lam_num h.choose else 0
  have hψ_num_at : ∀ k : ℕ,
      ψ_num (intervalIntegral.trapezoidalNode (τ i.1) (τ (i.1 + 1)) Nti k) =
        -C * lam_num (m_i + k) := fun k ↦ by
    rw [hnode_eq k]
    have hex : ∃ j : ℕ, meshNode tFinal Nt j = meshNode tFinal Nt (m_i + k) := ⟨m_i + k, rfl⟩
    dsimp only [ψ_num]
    rw [dite_eq_left hex, (strictMono_meshNode htFinal hNt).injective hex.choose_spec]
  have hdisc_eq : discreteGradComponentSeq C τ N Nti i (fun k ↦ lam_num (m_i + k)) =
      intervalIntegral.compositeTrapezoidal ψ_num (τ i.1) (τ (i.1 + 1)) Nti := by
    rw [discreteGradComponentSeq_def, intervalIntegral.compositeTrapezoidal_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalNode_succ_sub,
      intervalIntegral.trapezoidalStep_def, hψ_num_at k, hψ_num_at (k + 1)]
  have hnodal : ∀ k ≤ Nti,
      |(-C * lam (intervalIntegral.trapezoidalNode (τ i.1) (τ (i.1 + 1)) Nti k)) -
        ψ_num (intervalIntegral.trapezoidalNode (τ i.1) (τ (i.1 + 1)) Nti k)| ≤
        (|C| * C₂) * meshStep tFinal Nt := fun k hk ↦ by
    rw [hψ_num_at k, hnode_eq k, ← mul_sub, abs_mul, abs_neg, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (hadj Nt hNt hres (m_i + k) (by omega))
      (abs_nonneg C)).trans_eq (by ring)
  have hstab := Quadrature.abs_compositeTrapezoidal_sub_le_of_nodal_bound
    (f := fun t ↦ -C * lam t) (g := ψ_num) hle_i hNti hnodal
  rw [← discreteGradComponent_def, ← hdisc_eq] at hstab
  have hq := hquad i Nti hNti
  rw [hstep_eq] at hq
  have hq_lin : C_grad2 * meshStep tFinal Nt ^ 2 ≤ C_grad2 * tFinal * meshStep tFinal Nt := by
    nlinarith [mul_le_mul_of_nonneg_left hdt_le hdt_pos.le]
  calc
    |reducedGradComponent K C Ts T0 tFinal τ N f THat v i -
        discreteGradComponentSeq C τ N Nti i (fun k ↦ lam_num (m_i + k))|
        ≤ |reducedGradComponent K C Ts T0 tFinal τ N f THat v i -
            discreteGradComponent C τ N lam Nti i| +
          |discreteGradComponent C τ N lam Nti i -
            discreteGradComponentSeq C τ N Nti i (fun k ↦ lam_num (m_i + k))| :=
          abs_sub_le _ _ _
    _ ≤ C_grad2 * meshStep tFinal Nt ^ 2 +
          (τ (i.1 + 1) - τ i.1) * ((|C| * C₂) * meshStep tFinal Nt) :=
          add_le_add hq hstab
    _ ≤ C_grad2 * tFinal * meshStep tFinal Nt +
          tFinal * ((|C| * C₂) * meshStep tFinal Nt) :=
          add_le_add hq_lin (mul_le_mul_of_nonneg_right hlen_le (by positivity))
    _ = (C_grad2 * tFinal + tFinal * |C| * C₂) * meshStep tFinal Nt := by ring

end DiscreteGradient

/-! ### 4. Concrete Two-Piece (`N = 2`) Non-Vacuity Witness -/

section Witness

private lemma uniformNode_two_vals :
    uniformNode 2 2 0 = 0 ∧ uniformNode 2 2 1 = 1 ∧ uniformNode 2 2 2 = 2 := by
  have h0 : uniformNode 2 2 0 = 0 := uniformNode_zero 2 2
  have h1 : uniformNode 2 2 1 = 1 := by
    have hsub := uniformNode_succ_sub 2 2 0
    rw [h0] at hsub
    norm_num at hsub
    linarith
  exact ⟨h0, h1, uniformNode_self (by norm_num)⟩

private lemma meshNode_two_vals :
    meshNode 2 2 0 = 0 ∧ meshNode 2 2 1 = 1 ∧ meshNode 2 2 2 = 2 := by
  have h0 : meshNode 2 2 0 = 0 := meshNode_zero 2 2
  have h1 : meshNode 2 2 1 = 1 := by
    have hsub := meshNode_succ_sub 2 2 0
    rw [h0, meshStep_apply] at hsub
    norm_num at hsub
    linarith
  exact ⟨h0, h1, meshNode_self (by norm_num)⟩

private lemma exactState_witness_vals :
    let τ := uniformNode 2 2
    let v : Fin 2 → ℝ := ![1, 0]
    let T := exactState 0 1 0 0 τ 2 0 v
    (∀ t ∈ Set.Icc (0 : ℝ) 1, T t = t) ∧ (∀ t ∈ Set.Icc (1 : ℝ) 2, T t = 1) := by
  intro τ v T
  obtain ⟨hτ0, hτ1, hτ2⟩ := uniformNode_two_vals
  have hmono : MonotoneOn τ (Set.Iic 2) := (monotone_uniformNode (by norm_num) 2).monotoneOn _
  have hb0 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, bangControl τ 2 v s = 1 := fun s hs ↦ by
    have h := bangControl_apply_of_mem_Ioo hmono v (i := (0 : Fin 2)) (t := s)
      (by dsimp only [τ]; simp only [Fin.val_zero, zero_add]; rw [hτ0, hτ1]; exact hs)
    simpa [v] using h
  have hb1 : ∀ s ∈ Set.Ioo (1 : ℝ) 2, bangControl τ 2 v s = 0 := fun s hs ↦ by
    have h := bangControl_apply_of_mem_Ioo hmono v (i := (1 : Fin 2)) (t := s)
      (by dsimp only [τ]; simp only [Fin.val_one, Nat.reduceAdd]; rw [hτ1, hτ2]; exact hs)
    simpa [v] using h
  have h0_piece : ∀ t ∈ Set.Icc (0 : ℝ) 1, T t = t := fun t ht ↦ by
    dsimp only [T]
    rw [exactState_def]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_add, Pi.zero_apply, add_zero]
    have hcongr : ∫ s in (0 : ℝ)..t, bangControl τ 2 v s = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hcnt : ∀ᵐ s ∂volume, s ∉ (({0, t} : Finset ℝ) : Set ℝ) :=
        (Finset.countable_toSet ({0, t} : Finset ℝ)).ae_notMem volume
      filter_upwards [hcnt] with s hs hsu
      rw [Set.uIoc_of_le ht.1] at hsu
      have hs0 : 0 < s := hsu.1
      have hst : s < t := hsu.2.lt_of_ne fun heq ↦ hs (by simp [heq])
      exact hb0 s ⟨hs0, hst.trans_le ht.2⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  refine ⟨h0_piece, fun t ht ↦ ?_⟩
  have h1_val : T 1 = 1 := h0_piece 1 ⟨zero_le_one, le_rfl⟩
  dsimp only [T] at h1_val ⊢
  rw [exactState_def] at h1_val ⊢
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_add, Pi.zero_apply, add_zero]
    at h1_val ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_bangControl τ 2 v 0 1) (intervalIntegrable_bangControl τ 2 v 1 t), h1_val]
  have hcongr : ∫ s in (1 : ℝ)..t, bangControl τ 2 v s = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hcnt : ∀ᵐ s ∂volume, s ∉ (({1, t} : Finset ℝ) : Set ℝ) :=
      (Finset.countable_toSet ({1, t} : Finset ℝ)).ae_notMem volume
    filter_upwards [hcnt] with s hs hsu
    rw [Set.uIoc_of_le ht.1] at hsu
    have hs1 : 1 < s := hsu.1
    have hst : s < t := hsu.2.lt_of_ne fun heq ↦ hs (by simp [heq])
    exact hb1 s ⟨hs1, hst.trans_le ht.2⟩
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_zero, add_zero]

private lemma integral_one_sub_sq : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ 3 / 3)) ((1 - t) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (3 * (1 - t) ^ 2 * (-1)) t := by
      simpa using h1.fun_pow 3
    convert (h2.div_const 3).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1)]
  norm_num

/-- **Concrete `N = 2` non-vacuity witness** for the discrete objective and discrete adjoint
gradient: on `N = 2, K = 0, C = 1, Ts = 0, T0 = 0, tFinal = 2, f = 0, THat = 1, v = ![1, 0]` with
`τ = uniformNode 2 2` and `Nt = 2`:
- `reducedTrackingObj = 1 / 6`, while `discreteTrackingObj` and `discreteTrackingObjVec` on
  `stateIIMRollout` both evaluate to `1 / 4` (quadrature error `1 / 12`);
- `reducedGradComponent` evaluates to `-(1 / 6)` on `[0, 1]` and `0` on `[1, 2]`, while
  `discreteGradComponent` (`Nti = 1`) evaluates to `-(1 / 4)` and `0`, and
  `discreteGradComponentSeq` on `adjointIIMAtNode` evaluates to `0` on both subintervals. -/
theorem witness_discreteObjGrad_two_piece :
    let τ := uniformNode 2 2
    let THat : ℝ → ℝ := fun _ ↦ 1
    let v : Fin 2 → ℝ := ![1, 0]
    let T := exactState 0 1 0 0 τ 2 0 v
    let lam := exactAdjoint 0 2 T THat 0
    reducedTrackingObj 0 1 0 0 2 τ 2 0 THat v = 1 / 6 ∧
    discreteTrackingObj 2 THat T 2 = 1 / 4 ∧
    discreteTrackingObjVec 2 THat 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) = 1 / 4 ∧
    reducedGradComponent 0 1 0 0 2 τ 2 0 THat v 0 = -(1 / 6 : ℝ) ∧
    reducedGradComponent 0 1 0 0 2 τ 2 0 THat v 1 = 0 ∧
    discreteGradComponent 1 τ 2 lam 1 0 = -(1 / 4 : ℝ) ∧
    discreteGradComponent 1 τ 2 lam 1 1 = 0 ∧
    discreteGradComponentSeq 1 τ 2 1 0
      (fun k ↦ adjointIIMAtNode 0 2 τ 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) THat 0 2 (0 + k)) =
      0 ∧
    discreteGradComponentSeq 1 τ 2 1 1
      (fun k ↦ adjointIIMAtNode 0 2 τ 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) THat 0 2 (1 + k)) =
      0 := by
  intro τ THat v T lam
  obtain ⟨hτ0, hτ1, hτ2⟩ := uniformNode_two_vals
  obtain ⟨hm0, hm1, hm2⟩ := meshNode_two_vals
  obtain ⟨hT01, hT12⟩ := exactState_witness_vals
  have hT_cont : ContinuousOn T (Set.Icc 0 2) :=
    continuousOn_exactState (intervalIntegrable_const (c := 0))
  have hint01 : IntervalIntegrable (fun t ↦ (T t - THat t) ^ 2) volume 0 1 :=
    (((hT_cont.mono (Set.Icc_subset_Icc_right (by norm_num))).sub continuousOn_const).pow
      2).intervalIntegrable_of_Icc (by norm_num)
  have hint12 : IntervalIntegrable (fun t ↦ (T t - THat t) ^ 2) volume 1 2 :=
    (((hT_cont.mono (Set.Icc_subset_Icc_left (by norm_num))).sub continuousOn_const).pow
      2).intervalIntegrable_of_Icc (by norm_num)
  have hJ_exact : reducedTrackingObj 0 1 0 0 2 τ 2 0 THat v = 1 / 6 := by
    rw [reducedTrackingObj_def, trackingObj_def,
      ← intervalIntegral.integral_add_adjacent_intervals hint01 hint12]
    have hi01 : ∫ t in (0 : ℝ)..1, (T t - THat t) ^ 2 = 1 / 3 := by
      have hc : ∫ t in (0 : ℝ)..1, (T t - THat t) ^ 2 = ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          change (exactState 0 1 0 0 (uniformNode 2 2) 2 0 ![1, 0] t - 1) ^ 2 = (1 - t) ^ 2
          rw [hT01 t ht]; ring
      rw [hc, integral_one_sub_sq]
    have hi12 : ∫ t in (1 : ℝ)..2, (T t - THat t) ^ 2 = 0 := by
      have hc : ∫ t in (1 : ℝ)..2, (T t - THat t) ^ 2 = ∫ _ in (1 : ℝ)..2, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          change (exactState 0 1 0 0 (uniformNode 2 2) 2 0 ![1, 0] t - 1) ^ 2 = 0
          rw [hT12 t ht]; ring
      rw [hc, intervalIntegral.integral_const, smul_eq_mul, mul_zero]
    rw [hi01, hi12]; norm_num
  have hJ_disc : discreteTrackingObj 2 THat T 2 = 1 / 4 := by
    rw [discreteTrackingObj_eq_discreteTrackingObjVec (T_seq := fun k ↦ T (meshNode 2 2 k))
      (fun _ _ ↦ rfl), discreteTrackingObjVec_def, Finset.sum_range_succ, Finset.sum_range_one,
      hm0, hm1, hm2, meshStep_apply]
    change 2 / ↑2 / 2 * (1 / 2 * (exactState 0 1 0 0 (uniformNode 2 2) 2 0 ![1, 0] 0 - 1) ^ 2 +
      1 / 2 * (exactState 0 1 0 0 (uniformNode 2 2) 2 0 ![1, 0] 1 - 1) ^ 2) +
      2 / ↑2 / 2 * (1 / 2 * (exactState 0 1 0 0 (uniformNode 2 2) 2 0 ![1, 0] 1 - 1) ^ 2 +
      1 / 2 * (exactState 0 1 0 0 (uniformNode 2 2) 2 0 ![1, 0] 2 - 1) ^ 2) = 1 / 4
    rw [hT01 0 ⟨le_rfl, zero_le_one⟩, hT01 1 ⟨zero_le_one, le_rfl⟩, hT12 2 ⟨by norm_num, le_rfl⟩]
    norm_num
  have hroll : stateIIMRollout 0 1 0 0 2 τ 2 0 v 2 0 = 0 ∧
      stateIIMRollout 0 1 0 0 2 τ 2 0 v 2 1 = 1 ∧
      stateIIMRollout 0 1 0 0 2 τ 2 0 v 2 2 = 1 := by
    have h0 : stateIIMRollout 0 1 0 0 2 τ 2 0 v 2 0 = 0 := rfl
    have h1 : stateIIMRollout 0 1 0 0 2 τ 2 0 v 2 1 = 1 := by
      rw [stateIIMRollout_succ, h0, stateIIMStep_def, stateMeshCorrection_def, Fin.sum_univ_one]
      have hsw : ¬ (meshNode 2 2 0 ≤ switchingPoint (N := 2) τ (0 : Fin 1) ∧
          switchingPoint (N := 2) τ (0 : Fin 1) < meshNode 2 2 1) := by
        simp [switchingPoint_def, τ, hτ1, hm1]
      have hctrl : leftControlAt τ 2 v (meshNode 2 2 0) = 1 := by
        rw [hm0, ← hτ0, leftControlAt_zero τ (by norm_num : 0 < 2)]; simp [v]
      have hfrc : stateForcingAt (0 : ℝ → ℝ) 2 2 0 = 0 := by
        simpa [hm0] using stateForcingAt_eq_of_continuousAt (f := (0 : ℝ → ℝ)) (tFinal := 2)
          (Nt := 2) (n := 0) continuousAt_const
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsw, hctrl, hfrc]
      simp [meshStep_apply]
    have h2 : stateIIMRollout 0 1 0 0 2 τ 2 0 v 2 2 = 1 := by
      rw [stateIIMRollout_succ, h1, stateIIMStep_def, stateMeshCorrection_def, Fin.sum_univ_one]
      have hsw : meshNode 2 2 1 ≤ switchingPoint (N := 2) τ (0 : Fin 1) ∧
          switchingPoint (N := 2) τ (0 : Fin 1) < meshNode 2 2 2 := by
        simp [switchingPoint_def, τ, hτ1, hm1, hm2]
      have hctrl : leftControlAt τ 2 v (meshNode 2 2 1) = 1 := by
        rw [hm1]; exact (leftControlAt_apply_of_mem_Ioc
          ((monotone_uniformNode (by norm_num) 2).monotoneOn _) v (i := (0 : Fin 2))
          (by simp [hτ0]) (by simp [hτ0, hτ1])).trans (by simp [v])
      have hfrc : stateForcingAt (0 : ℝ → ℝ) 2 2 1 = 0 := by
        simpa [hm1] using stateForcingAt_eq_of_continuousAt (f := (0 : ℝ → ℝ)) (tFinal := 2)
          (Nt := 2) (n := 1) continuousAt_const
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw h, hctrl, hfrc]
      simp only [switchingPoint_def, Fin.val_zero, zero_add, hm2, meshStep_apply,
        stateIIMCorrection_def, NumericalAnalysis.iimForwardCorrection_def, stateDerivJump_def,
        NumericalAnalysis.jumpAt_def]
      have hj0 : NumericalAnalysis.rightLimitAt (0 : ℝ → ℝ) (τ 1) -
          NumericalAnalysis.leftLimitAt (0 : ℝ → ℝ) (τ 1) = 0 := by
        change NumericalAnalysis.rightLimitAt (fun _ : ℝ ↦ (0 : ℝ)) (τ 1) -
          NumericalAnalysis.leftLimitAt (fun _ : ℝ ↦ (0 : ℝ)) (τ 1) = 0
        rw [NumericalAnalysis.rightLimitAt_const, NumericalAnalysis.leftLimitAt_const, sub_self]
      rw [hj0]
      dsimp only [τ]
      rw [hτ1]
      simp only [v]
      norm_num
    exact ⟨h0, h1, h2⟩
  have hJ_iim : discreteTrackingObjVec 2 THat 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) = 1 / 4 := by
    rw [discreteTrackingObjVec_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceAdd, hroll.1, hroll.2.1, hroll.2.2, hm0, hm1, hm2, meshStep_apply, THat]
    norm_num
  have hlam12 : ∀ t ∈ Set.Icc (1 : ℝ) 2, lam t = 0 := fun t ht ↦ by
    dsimp only [lam]; rw [exactAdjoint_def]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Pi.zero_apply, add_zero]
    have hc : ∫ s in t..2, (THat s - T s) = ∫ _ in t..2, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.2] at hs
        change 1 - exactState 0 1 0 0 (uniformNode 2 2) 2 0 ![1, 0] s = 0
        rw [hT12 s ⟨ht.1.trans hs.1, hs.2⟩]; ring
    rw [hc, intervalIntegral.integral_const, smul_eq_mul, mul_zero]
  have hlam01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, lam t = (1 - t) ^ 2 / 2 := fun t ht ↦ by
    dsimp only [lam]; rw [exactAdjoint_def]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Pi.zero_apply, add_zero]
    have hint_a : IntervalIntegrable (fun s ↦ THat s - T s) volume t 1 :=
      (continuousOn_const.sub
        (hT_cont.mono (Set.Icc_subset_Icc ht.1 (by norm_num)))).intervalIntegrable_of_Icc ht.2
    have hint_b : IntervalIntegrable (fun s ↦ THat s - T s) volume 1 2 :=
      (continuousOn_const.sub
        (hT_cont.mono (Set.Icc_subset_Icc_left (by norm_num)))).intervalIntegrable_of_Icc
        (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_a hint_b]
    have hb0 : ∫ s in (1 : ℝ)..2, (THat s - T s) = 0 := by
      have hc : ∫ s in (1 : ℝ)..2, (THat s - T s) = ∫ _ in (1 : ℝ)..2, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hs
          change 1 - exactState 0 1 0 0 (uniformNode 2 2) 2 0 ![1, 0] s = 0
          rw [hT12 s hs]; ring
      rw [hc, intervalIntegral.integral_const, smul_eq_mul, mul_zero]
    have ha : ∫ s in t..1, (THat s - T s) = (1 - t) ^ 2 / 2 := by
      have hc : ∫ s in t..1, (THat s - T s) = ∫ s in t..1, (1 - s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le ht.2] at hs
          change 1 - exactState 0 1 0 0 (uniformNode 2 2) 2 0 ![1, 0] s = 1 - s
          rw [hT01 s ⟨ht.1.trans hs.1, hs.2⟩]
      rw [hc]
      have hderiv : ∀ s ∈ Set.uIcc t (1 : ℝ),
          HasDerivAt (fun u : ℝ ↦ -((1 - u) ^ 2 / 2)) (1 - s) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s :=
          ((hasDerivAt_id' s).const_sub (1 : ℝ)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (2 * (1 - s) ^ 1 * (-1)) s := by
          simpa using h1.fun_pow 2
        convert (h2.div_const 2).neg using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).intervalIntegrable t 1)]
      ring
    rw [ha, hb0, add_zero]
  have hg0 : reducedGradComponent 0 1 0 0 2 τ 2 0 THat v 0 = -(1 / 6 : ℝ) := by
    rw [reducedGradComponent_def]
    simp only [Fin.val_zero, zero_add, neg_mul, one_mul]
    dsimp only [τ]; rw [hτ0, hτ1]
    have hc : ∫ t in (0 : ℝ)..1, lam t = ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht; exact hlam01 t ht
    rw [hc, intervalIntegral.integral_div, integral_one_sub_sq]; norm_num
  have hg1 : reducedGradComponent 0 1 0 0 2 τ 2 0 THat v 1 = 0 := by
    rw [reducedGradComponent_def]
    simp only [Fin.val_one, Nat.reduceAdd, neg_mul, one_mul]
    dsimp only [τ]; rw [hτ1, hτ2]
    have hc : ∫ t in (1 : ℝ)..2, lam t = ∫ _ in (1 : ℝ)..2, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht; exact hlam12 t ht
    rw [hc, intervalIntegral.integral_const, smul_eq_mul, mul_zero, neg_zero]
  have hgd0 : discreteGradComponent 1 τ 2 lam 1 0 = -(1 / 4 : ℝ) := by
    rw [discreteGradComponent_def, intervalIntegral.compositeTrapezoidal_one,
      intervalIntegral.trapezoidalRule_def]
    simp only [Fin.val_zero, zero_add]
    dsimp only [τ]
    rw [hτ0, hτ1, hlam01 0 ⟨le_rfl, zero_le_one⟩, hlam01 1 ⟨zero_le_one, le_rfl⟩]
    norm_num
  have hgd1 : discreteGradComponent 1 τ 2 lam 1 1 = 0 := by
    rw [discreteGradComponent_def, intervalIntegral.compositeTrapezoidal_one,
      intervalIntegral.trapezoidalRule_def]
    simp only [Fin.val_one, Nat.reduceAdd]
    dsimp only [τ]
    rw [hτ1, hτ2, hlam12 1 ⟨le_rfl, by norm_num⟩, hlam12 2 ⟨by norm_num, le_rfl⟩]
    norm_num
  have hadj_roll :
      adjointIIMAtNode 0 2 τ 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) THat 0 2 2 = 0 ∧
      adjointIIMAtNode 0 2 τ 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) THat 0 2 1 = 0 ∧
      adjointIIMAtNode 0 2 τ 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) THat 0 2 0 = 0 := by
    have ha2 : adjointIIMAtNode 0 2 τ 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) THat 0 2 2 = 0 := rfl
    have ha1 : adjointIIMAtNode 0 2 τ 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) THat 0 2 1 = 0 := by
      rw [adjointIIMAtNode_def, show (2 - 1 : ℕ) = 1 by rfl, adjointIIMRollout_succ,
        adjointIIMRollout_zero, adjointIIMStep_def, adjointMeshCorrection_def, Fin.sum_univ_one]
      have hsw : ¬ (meshNode 2 2 (2 - 0 - 1) < switchingPoint (N := 2) τ (0 : Fin 1) ∧
          switchingPoint (N := 2) τ (0 : Fin 1) ≤ meshNode 2 2 (2 - 0)) := by
        simp [switchingPoint_def, τ, hτ1, hm1, hm2]
      have hfrc : adjointForcingAt (0 : ℝ → ℝ) 2 2 0 = 0 := by
        simpa [hm2] using adjointForcingAt_eq_of_continuousAt (g := (0 : ℝ → ℝ)) (tFinal := 2)
          (Nt := 2) (k := 0) continuousAt_const
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa [switchingPoint_def] using h)
        (by simpa [switchingPoint_def] using hsw), hroll.2.2, hfrc]
      simp [THat]
    have ha0 : adjointIIMAtNode 0 2 τ 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) THat 0 2 0 = 0 := by
      rw [adjointIIMAtNode_def, show (2 - 0 : ℕ) = 2 by rfl, adjointIIMRollout_succ]
      have hprev : adjointIIMRollout 0 2 τ 2 (stateIIMRollout 0 1 0 0 2 τ 2 0 v 2) THat 0 2 1 = 0 :=
        ha1
      rw [hprev, adjointIIMStep_def, adjointMeshCorrection_def, Fin.sum_univ_one,
        show (2 - 1 : ℕ) = 1 by rfl, show (1 - 1 : ℕ) = 0 by rfl]
      have hfrc : adjointForcingAt (0 : ℝ → ℝ) 2 2 1 = 0 := by
        simpa [hm1] using adjointForcingAt_eq_of_continuousAt (g := (0 : ℝ → ℝ)) (tFinal := 2)
          (Nt := 2) (k := 1) continuousAt_const
      rw [ite_eq_left_iff.mpr fun h ↦
        False.elim (h (by simp [switchingPoint_def, τ, hτ1, hm0, hm1])), hroll.2.1, hfrc]
      simp only [THat, switchingPoint_def, Fin.val_zero, zero_add, hm0, hm1, meshStep_apply,
        adjointIIMCorrection_def, NumericalAnalysis.iimBackwardCorrection_def,
        adjointDerivBackJump_def, NumericalAnalysis.backwardJumpAt_def]
      dsimp only [τ]
      rw [hτ1]
      have hj0 : NumericalAnalysis.leftLimitAt (0 : ℝ → ℝ) 1 -
          NumericalAnalysis.rightLimitAt (0 : ℝ → ℝ) 1 = 0 := by
        change NumericalAnalysis.leftLimitAt (fun _ : ℝ ↦ (0 : ℝ)) 1 -
          NumericalAnalysis.rightLimitAt (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0
        rw [NumericalAnalysis.leftLimitAt_const, NumericalAnalysis.rightLimitAt_const, sub_self]
      norm_num
      exact hj0
    exact ⟨ha2, ha1, ha0⟩
  refine ⟨hJ_exact, hJ_disc, hJ_iim, hg0, hg1, hgd0, hgd1, ?_, ?_⟩
  · rw [discreteGradComponentSeq_def, Finset.sum_range_one]
    simp [hadj_roll.2.2, hadj_roll.2.1]
  · rw [discreteGradComponentSeq_def, Finset.sum_range_one]
    simp [hadj_roll.2.1, hadj_roll.1]

end Witness

end Papers.arxiv_2104_08649
