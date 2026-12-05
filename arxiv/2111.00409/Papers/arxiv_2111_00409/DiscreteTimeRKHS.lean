module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00409.MainOptimization
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Discrete-Time BIBO Stability, Steady-State Representer `φ₀`, and Convolution Representers

This module formalizes the discrete-time BIBO stability equivalence `ℋ_k ⊆ ℓ¹(ℕ)` for Mercer
kernels, the sufficiency of kernel integrability for discrete-time BIBO stability, the existence
and explicit row-sum formula for the discrete-time steady-state (DC) gain representer `φ₀ ∈ H`
(including strong convergence of partial section sums `∑_{t=0}^n k_t → φ₀`), topological properties
of the discrete-time steady-state gain constraint set `𝒢_k([δ_low, δ_high])` over `ℝ` and `EReal`,
and continuous linear discrete-time causal input-convolution functionals `L_τ^u` and their Riesz
representers `φ_τ^u` from Sections IV-A, IV-C, and IV-D and Appendices A-B–A-D of Mohammad
Khosravi and Roy S. Smith, *"Kernel-based Impulse Response Identification with Side-Information on
Steady-State Gain"* (`arXiv:2111.00409v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.isStableKernelDT_of_isIntegrableKernelDT`,
  `Papers.arxiv_2111_00409.tsum_abs_tsum_mul_le_of_isIntegrableKernelDT`, and
  `Papers.arxiv_2111_00409.summable_abs_iff_isStableKernelDT`: kernel integrability
  implies BIBO stability, and the necessary and sufficient BIBO stability characterization for
  `ℋ_k ⊆ ℓ¹(ℕ)`.
* `Papers.arxiv_2111_00409.dcRepDT`, `Papers.arxiv_2111_00409.inner_dcRepDT`,
  `Papers.arxiv_2111_00409.dcRepDT_apply`, `Papers.arxiv_2111_00409.dcRepDT_norm_sq`,
  `Papers.arxiv_2111_00409.tendsto_sum_range_rkhsSection_dcRepDT`,
  `Papers.arxiv_2111_00409.steadyStateConstraintSet_dcRepDT_nonempty_isClosed_convex`, and
  `Papers.arxiv_2111_00409.steadyStateConstraintSetEReal_dcRepDT_nonempty_isClosed_convex`: the
  discrete-time steady-state gain representer `φ₀ ∈ H`, partial section-sum convergence, and
  topological properties of `𝒢_k([δ_low, δ_high])`.
* `Papers.arxiv_2111_00409.inputConvRep_apply_eq_convOpDT`,
  `Papers.arxiv_2111_00409.convOpDTAtRestCLM`,
  `Papers.arxiv_2111_00409.inputConvRep_convOpDTAtRestCLM`,
  `Papers.arxiv_2111_00409.convOpDTBoundedCLM`, and
  `Papers.arxiv_2111_00409.inputConvRep_convOpDTBoundedCLM_apply`: discrete-time causal
  input-convolution continuous linear functionals and their Riesz representers `φ_τ^u`.

## Source correspondence

* `sec_04_MainOptimization.tex`, lines 53–65 (positive-definite BIBO stability theorem) and
  191–206: `isStableKernelDT_of_isIntegrableKernelDT`,
  `tsum_abs_tsum_mul_le_of_isIntegrableKernelDT`, `summable_abs_iff_isStableKernelDT`.
* `sec_04_MainOptimization.tex`, unified `\label{thm:dc_bounded}` (`\label{eqn:phi_0t}`, lines
  229–256, replacing `v1` labels
  `thm:dc_bounded_DT`/`eqn:phi_0t_DT`) and `sec_99_Appendix.tex`, lines 56–115:
  `inner_sum_range_rkhsSection`,
  `norm_sum_range_rkhsSection_sq`, `norm_sum_range_rkhsSection_sub_sq`, `dcRepDT`, `inner_dcRepDT`,
  `dcRepDT_apply`, `dcRepDT_norm_sq`, `tendsto_sum_range_rkhsSection_dcRepDT`.
* `sec_04_MainOptimization.tex`, `\label{thm:G_nonempty_closed_convex}` (line 269) and
  `sec_99_Appendix.tex`, `\label{sec:appendix_proof_G_nonempty_closed_convex}` (line 348):
  `steadyStateConstraintSet_dcRepDT_nonempty_isClosed_convex`,
  `steadyStateConstraintSetEReal_dcRepDT_nonempty_isClosed_convex`.
* `sec_04_MainOptimization.tex`, lines 288–304, and
  `sec_99_Appendix.tex`, lines 380–389:
  `inputConvRep_apply_eq_convOpDT`, `convOpDTAtRestCLM`, `inputConvRep_convOpDTAtRestCLM`,
  `inputConvRep_convOpDTAtRestCLM_apply`, `convOpDTBoundedCLM`,
  `inputConvRep_convOpDTBoundedCLM_apply`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators Matrix ENNReal Topology
open Filter

/-! ### Section 1: Discrete-Time Kernel Integrability and BIBO Stability Equivalence -/

section StabilityCharacterizationDT

private lemma abs_tsum_mul_kernel_le {k : ℕ → ℕ → ℝ} (hk : IsIntegrableKernelDT k)
    {u : ℕ → ℝ} {M : ℝ} (hu : ∀ s : ℕ, |u s| ≤ M) (t : ℕ) :
    |∑' s : ℕ, u s * k t s| ≤ M * ∑' s : ℕ, |k t s| := by
  have hrow : Summable fun s : ℕ ↦ |k t s| := hk.summable_abs_row t
  have hprod : Summable fun s : ℕ ↦ |u s * k t s| := by
    refine Summable.of_nonneg_of_le (fun s ↦ abs_nonneg _) (fun s ↦ ?_) (hrow.mul_left M)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu s) (abs_nonneg (k t s))
  calc
    |∑' s : ℕ, u s * k t s| ≤ ∑' s : ℕ, |u s * k t s| := by
      simpa using norm_tsum_le_tsum_norm (f := fun s : ℕ ↦ u s * k t s) (by simpa using hprod)
    _ ≤ ∑' s : ℕ, M * |k t s| := by
      refine hprod.tsum_le_tsum (fun s ↦ ?_) (hrow.mul_left M)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hu s) (abs_nonneg (k t s))
    _ = M * ∑' s : ℕ, |k t s| := tsum_mul_left

/-- Every integrable discrete-time kernel satisfies the BIBO stability condition
`IsStableKernelDT`. -/
theorem isStableKernelDT_of_isIntegrableKernelDT {k : ℕ → ℕ → ℝ}
    (hk : IsIntegrableKernelDT k) :
    IsStableKernelDT k := by
  rw [isStableKernelDT_iff]
  refine ⟨fun t ↦ hk.summable_abs_row t, fun u M hu ↦ ?_⟩
  exact Summable.of_nonneg_of_le (fun t ↦ abs_nonneg _)
    (fun t ↦ abs_tsum_mul_kernel_le hk hu t) (hk.summable_tsum_abs_row.mul_left M)

/-- Explicit `ℓ¹`-`ℓ^∞` bound for an integrable discrete-time kernel: if `|u s| ≤ M` for all
`s ∈ ℕ`, then `∑' t : ℕ, |∑' s : ℕ, u s * k t s| ≤ M * ∑' t : ℕ, ∑' s : ℕ, |k t s|`. -/
theorem tsum_abs_tsum_mul_le_of_isIntegrableKernelDT {k : ℕ → ℕ → ℝ}
    (hk : IsIntegrableKernelDT k) {u : ℕ → ℝ} {M : ℝ} (hu : ∀ s : ℕ, |u s| ≤ M) :
    ∑' t : ℕ, |∑' s : ℕ, u s * k t s| ≤ M * ∑' t : ℕ, ∑' s : ℕ, |k t s| := by
  have hstab := (isStableKernelDT_iff k).mp (isStableKernelDT_of_isIntegrableKernelDT hk)
  calc
    ∑' t : ℕ, |∑' s : ℕ, u s * k t s| ≤ ∑' t : ℕ, M * ∑' s : ℕ, |k t s| :=
      (hstab.2 u M hu).tsum_le_tsum
        (fun t ↦ abs_tsum_mul_kernel_le hk hu t) (hk.summable_tsum_abs_row.mul_left M)
    _ = M * ∑' t : ℕ, ∑' s : ℕ, |k t s| := tsum_mul_left

private noncomputable def rkhsToL1DTCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hH : ∀ g : H, Summable fun t : ℕ ↦ |g t|) :
    H →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := by
  let ι : H →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    { toFun g := ⟨(g : ℕ → ℝ), memℓp_gen (by simpa using hH g)⟩
      map_add' g₁ g₂ := by
        ext t
        change ⇑(g₁ + g₂) t = (⟨⇑g₁, memℓp_gen (by simpa using hH g₁)⟩ +
          ⟨⇑g₂, memℓp_gen (by simpa using hH g₂)⟩ : lp (fun _ : ℕ ↦ ℝ) 1) t
        rw [lp.coeFn_add, Pi.add_apply, RKHS.coe_add, Pi.add_apply]
      map_smul' c g := by
        ext t
        change ⇑(c • g) t = (c • (⟨⇑g, memℓp_gen (by simpa using hH g)⟩ :
          lp (fun _ : ℕ ↦ ℝ) 1)) t
        rw [lp.coeFn_smul, Pi.smul_apply, RKHS.coe_smul, Pi.smul_apply] }
  refine ContinuousLinearMap.ofSeqClosedGraph (g := ι) fun gn g y hgn hyn ↦ ?_
  ext t
  have h1 : Tendsto (fun n ↦ gn n t) atTop (𝓝 (g t)) :=
    ((RKHS.continuous_eval_const t).tendsto g).comp hgn
  have h2 : Tendsto (fun n ↦ (ι (gn n)) t) atTop (𝓝 (y t)) :=
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 t).continuous.tendsto y).comp hyn
  exact tendsto_nhds_unique h2 h1

private lemma tsum_abs_le_rkhsToL1DTCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hH : ∀ g : H, Summable fun t : ℕ ↦ |g t|) (g : H) :
    (∑' t : ℕ, |g t|) ≤ ‖rkhsToL1DTCLM hH‖ * ‖g‖ := by
  have hnorm : ‖rkhsToL1DTCLM hH g‖ = ∑' t : ℕ, |g t| := by
    have h := lp.norm_rpow_eq_tsum (p := 1) (by simp) (rkhsToL1DTCLM hH g)
    simpa [rkhsToL1DTCLM] using h
  rw [← hnorm]
  exact ContinuousLinearMap.le_opNorm (rkhsToL1DTCLM hH) g

/-- Discrete-time BIBO stability theorem for scalar RKHSs: `ℋ_k ⊆ ℓ¹(ℕ)` if and only if the
reproducing kernel `rkhsScalarKernel H` satisfies `IsStableKernelDT`. -/
theorem summable_abs_iff_isStableKernelDT
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] :
    (∀ g : H, Summable fun t : ℕ ↦ |g t|) ↔ IsStableKernelDT (rkhsScalarKernel H) := by
  rw [isStableKernelDT_iff]
  constructor
  · intro hH
    have hrow : ∀ t : ℕ, Summable fun s : ℕ ↦ |rkhsScalarKernel H t s| := by
      intro t
      have ht := hH (rkhsSection H t)
      simpa only [rkhsSection_apply, rkhsScalarKernel_symm _ t] using ht
    refine ⟨hrow, fun u M hu ↦ ?_⟩
    have hM : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hu 0)
    let ι := rkhsToL1DTCLM hH
    have hsum_ug : ∀ g : H, Summable fun s : ℕ ↦ u s * g s := by
      intro g
      refine Summable.of_norm_bounded ((hH g).mul_left M) fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hu s) (abs_nonneg _)
    let Φlin : H →ₗ[ℝ] ℝ :=
      { toFun g := ∑' s : ℕ, u s * g s
        map_add' g₁ g₂ := by
          have h : (fun s : ℕ ↦ u s * (g₁ + g₂) s) =
              fun s : ℕ ↦ u s * g₁ s + u s * g₂ s := by
            ext s; simp [RKHS.coe_add, mul_add]
          rw [h, (hsum_ug g₁).tsum_add (hsum_ug g₂)]
        map_smul' c g := by
          have h : (fun s : ℕ ↦ u s * (c • g) s) = fun s : ℕ ↦ c * (u s * g s) := by
            ext s; simp [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
          rw [h, tsum_mul_left]
          rfl }
    let Φ : H →L[ℝ] ℝ := LinearMap.mkContinuous Φlin (M * ‖ι‖) fun g ↦ by
      have habs : Summable fun s : ℕ ↦ |u s * g s| := (hsum_ug g).abs
      rw [Real.norm_eq_abs]
      calc
        |∑' s : ℕ, u s * g s| ≤ ∑' s : ℕ, |u s * g s| := by
          simpa using norm_tsum_le_tsum_norm (f := fun s : ℕ ↦ u s * g s) (by simpa using habs)
        _ ≤ ∑' s : ℕ, M * |g s| := by
          refine habs.tsum_le_tsum (fun s ↦ ?_) ((hH g).mul_left M)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hu s) (abs_nonneg _)
        _ = M * ∑' s : ℕ, |g s| := tsum_mul_left
        _ ≤ M * (‖ι‖ * ‖g‖) := mul_le_mul_of_nonneg_left (tsum_abs_le_rkhsToL1DTCLM hH g) hM
        _ = M * ‖ι‖ * ‖g‖ := (mul_assoc _ _ _).symm
    have hh : ∀ t : ℕ, (inputConvRep (H := H) Φ : ℕ → ℝ) t =
        ∑' s : ℕ, u s * rkhsScalarKernel H t s := by
      intro t
      rw [inputConvRep_apply]
      change ∑' s : ℕ, u s * (rkhsSection H t : ℕ → ℝ) s = _
      refine tsum_congr fun s ↦ ?_
      rw [rkhsSection_apply, rkhsScalarKernel_symm]
    simpa only [hh] using hH (inputConvRep Φ)
  · rintro ⟨hrow, hbibo⟩
    have hsum_uk : ∀ (u : lp (fun _ : ℕ ↦ ℝ) ⊤) (t : ℕ),
        Summable fun s : ℕ ↦ u s * rkhsScalarKernel H t s := by
      intro u t
      refine Summable.of_norm_bounded ((hrow t).mul_left ‖u‖) fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero u s) (abs_nonneg _)
    let Tlin : lp (fun _ : ℕ ↦ ℝ) ⊤ →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
      { toFun u := ⟨fun t ↦ ∑' s : ℕ, u s * rkhsScalarKernel H t s,
          memℓp_gen (by
            simpa using hbibo u ‖u‖ fun s ↦ by
              simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero u s)⟩
        map_add' u₁ u₂ := by
          ext t
          change ∑' s : ℕ, (u₁ s + u₂ s) * rkhsScalarKernel H t s = _
          simp_rw [add_mul]
          exact (hsum_uk u₁ t).tsum_add (hsum_uk u₂ t)
        map_smul' c u := by
          ext t
          change ∑' s : ℕ, (c * u s) * rkhsScalarKernel H t s = _
          simp_rw [mul_assoc]
          exact tsum_mul_left }
    let TCLM : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
      ContinuousLinearMap.ofSeqClosedGraph (g := Tlin) fun un u y hun hyn ↦ by
        ext t
        have hy_t : Tendsto (fun n ↦ (Tlin (un n)) t) atTop (𝓝 (y t)) :=
          ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 t).continuous.tendsto y).comp hyn
        have hu_t : Tendsto (fun n ↦ (Tlin (un n)) t) atTop (𝓝 ((Tlin u) t)) := by
          rw [← tendsto_sub_nhds_zero_iff]
          refine squeeze_zero_norm' (a := fun n ↦ ‖un n - u‖ * ∑' s : ℕ, |rkhsScalarKernel H t s|)
            (Eventually.of_forall fun n ↦ ?_) ?_
          · rw [Real.norm_eq_abs]
            have hdiff : (Tlin (un n)) t - (Tlin u) t =
                ∑' s : ℕ, (un n s - u s) * rkhsScalarKernel H t s := by
              change (∑' s : ℕ, un n s * rkhsScalarKernel H t s) -
                  (∑' s : ℕ, u s * rkhsScalarKernel H t s) = _
              rw [← (hsum_uk (un n) t).tsum_sub (hsum_uk u t)]
              refine tsum_congr fun s ↦ ?_
              ring
            rw [hdiff]
            have habs : Summable fun s : ℕ ↦ |(un n s - u s) * rkhsScalarKernel H t s| :=
              (hsum_uk (un n - u) t).abs
            calc
              |∑' s : ℕ, (un n s - u s) * rkhsScalarKernel H t s| ≤
                  ∑' s : ℕ, |(un n s - u s) * rkhsScalarKernel H t s| := by
                simpa using norm_tsum_le_tsum_norm
                  (f := fun s : ℕ ↦ (un n s - u s) * rkhsScalarKernel H t s) (by simpa using habs)
              _ ≤ ∑' s : ℕ, ‖un n - u‖ * |rkhsScalarKernel H t s| := by
                refine habs.tsum_le_tsum (fun s ↦ ?_) ((hrow t).mul_left ‖un n - u‖)
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (by simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (un n - u) s)
                  (abs_nonneg _)
              _ = ‖un n - u‖ * ∑' s : ℕ, |rkhsScalarKernel H t s| := tsum_mul_left
          · simpa [zero_mul] using
              (tendsto_iff_norm_sub_tendsto_zero.mp hun).mul_const
                (∑' s : ℕ, |rkhsScalarKernel H t s|)
        exact tendsto_nhds_unique hy_t hu_t
    intro g
    refine summable_of_sum_le (fun s ↦ abs_nonneg (g s)) (c := ‖g‖ * Real.sqrt ‖TCLM‖) fun F ↦ ?_
    let uF : ℕ → ℝ := fun s ↦ if s ∈ F then (if 0 ≤ g s then 1 else -1) else 0
    have huF_le : ∀ s : ℕ, |uF s| ≤ 1 := by
      intro s; dsimp [uF]; split_ifs <;> norm_num
    let uLp : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
      ⟨uF, memℓp_infty ⟨1, by rintro _ ⟨s, rfl⟩; simpa using huF_le s⟩⟩
    have huLp_norm : ‖uLp‖ ≤ 1 :=
      lp.norm_le_of_forall_le zero_le_one fun s ↦ by simpa using huF_le s
    have hT_le : (∑' t : ℕ, |∑' s : ℕ, uF s * rkhsScalarKernel H t s|) ≤ ‖TCLM‖ := by
      have h1 : ‖TCLM uLp‖ = ∑' t : ℕ, |∑' s : ℕ, uF s * rkhsScalarKernel H t s| := by
        simpa [TCLM, Tlin] using lp.norm_rpow_eq_tsum (p := 1) (by simp) (TCLM uLp)
      rw [← h1]
      exact (ContinuousLinearMap.le_opNorm TCLM uLp).trans
        (mul_le_of_le_one_right (norm_nonneg TCLM) huLp_norm)
    let hF : H := ∑ s ∈ F, uF s • rkhsSection H s
    have hinner : ⟪g, hF⟫_ℝ = ∑ s ∈ F, |g s| := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [real_inner_smul_right, inner_rkhsSection]
      simp only [uF, hs, ↓reduceIte]
      split_ifs with hgs
      · rw [one_mul, abs_of_nonneg hgs]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hgs)]
    have hnorm_sq : ‖hF‖ ^ 2 ≤ ‖TCLM‖ := by
      have htsum_eq : ∀ t : ℕ, ∑ s ∈ F, uF s * rkhsScalarKernel H t s =
          ∑' s : ℕ, uF s * rkhsScalarKernel H t s := by
        intro t
        symm
        refine tsum_eq_sum fun s hs ↦ ?_
        simp [uF, hs]
      calc
        ‖hF‖ ^ 2 = ⟪hF, hF⟫_ℝ := (real_inner_self_eq_norm_sq hF).symm
        _ = ∑ t ∈ F, uF t * (∑ s ∈ F, uF s * rkhsScalarKernel H t s) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [real_inner_smul_left, inner_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [real_inner_smul_right, inner_rkhsSection_rkhsSection, rkhsScalarKernel_symm]
        _ = ∑ t ∈ F, uF t * (∑' s : ℕ, uF s * rkhsScalarKernel H t s) := by
          refine Finset.sum_congr rfl fun t _ ↦ by rw [htsum_eq t]
        _ ≤ ∑ t ∈ F, |∑' s : ℕ, uF s * rkhsScalarKernel H t s| := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          calc
            uF t * (∑' s : ℕ, uF s * rkhsScalarKernel H t s) ≤
                |uF t * (∑' s : ℕ, uF s * rkhsScalarKernel H t s)| := le_abs_self _
            _ = |uF t| * |∑' s : ℕ, uF s * rkhsScalarKernel H t s| := abs_mul _ _
            _ ≤ 1 * |∑' s : ℕ, uF s * rkhsScalarKernel H t s| :=
              mul_le_mul_of_nonneg_right (huF_le t) (abs_nonneg _)
            _ = |∑' s : ℕ, uF s * rkhsScalarKernel H t s| := one_mul _
        _ ≤ ∑' t : ℕ, |∑' s : ℕ, uF s * rkhsScalarKernel H t s| :=
          (hbibo uF 1 huF_le).sum_le_tsum F (fun _ _ ↦ abs_nonneg _)
        _ ≤ ‖TCLM‖ := hT_le
    have hnorm_le : ‖hF‖ ≤ Real.sqrt ‖TCLM‖ := by
      rw [← Real.sqrt_sq (norm_nonneg hF)]
      exact Real.sqrt_le_sqrt hnorm_sq
    calc
      ∑ s ∈ F, |g s| = ⟪g, hF⟫_ℝ := hinner.symm
      _ ≤ ‖g‖ * ‖hF‖ := real_inner_le_norm g hF
      _ ≤ ‖g‖ * Real.sqrt ‖TCLM‖ := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg g)

end StabilityCharacterizationDT

/-! ### Section 2: Discrete-Time Steady-State Gain Representer `φ₀` and Constraint Set -/

section DiscreteTimeDCRepresenter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H ℕ ℝ]

/-- For the partial sum `f_n = ∑_{t=0}^n k_t` of kernel sections in a discrete-time RKHS `H`, the
inner product with any `g ∈ H` equals the finite partial sum `∑_{t=0}^n g(t)`. -/
theorem inner_sum_range_rkhsSection (n : ℕ) (g : H) :
    ⟪∑ t ∈ Finset.range (n + 1), rkhsSection H t, g⟫_ℝ =
      ∑ t ∈ Finset.range (n + 1), g t := by
  rw [sum_inner]
  exact Finset.sum_congr rfl fun t _ ↦ rkhsSection_inner t g

private lemma norm_finset_sum_rkhsSection_sq (S : Finset ℕ) :
    ‖∑ t ∈ S, rkhsSection H t‖ ^ 2 =
      ∑ s ∈ S, ∑ t ∈ S, rkhsScalarKernel H s t := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [inner_rkhsSection_rkhsSection, rkhsScalarKernel_symm]

/-- The squared Hilbert-space norm of the partial section sum `f_n = ∑_{t=0}^n k_t` equals
`∑_{s=0}^n ∑_{t=0}^n k(s, t)`. -/
theorem norm_sum_range_rkhsSection_sq (n : ℕ) :
    ‖∑ t ∈ Finset.range (n + 1), rkhsSection H t‖ ^ 2 =
      ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1), rkhsScalarKernel H s t :=
  norm_finset_sum_rkhsSection_sq (Finset.range (n + 1))

/-- For `m ≤ n`, the squared Hilbert-space norm of the difference `f_n - f_m` of partial section
sums equals `∑_{s=m+1}^n ∑_{t=m+1}^n k(s, t)`. -/
theorem norm_sum_range_rkhsSection_sub_sq {m n : ℕ} (hmn : m ≤ n) :
    ‖(∑ t ∈ Finset.range (n + 1), rkhsSection H t) -
        (∑ t ∈ Finset.range (m + 1), rkhsSection H t)‖ ^ 2 =
      ∑ s ∈ Finset.Ico (m + 1) (n + 1),
        ∑ t ∈ Finset.Ico (m + 1) (n + 1), rkhsScalarKernel H s t := by
  rw [← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hmn)]
  exact norm_finset_sum_rkhsSection_sq (Finset.Ico (m + 1) (n + 1))

/-- If the discrete-time reproducing kernel `rkhsScalarKernel H` is integrable, then every impulse
response `g ∈ H` belongs to `ℓ¹(ℕ)`. -/
theorem summable_abs_of_isIntegrableKernelDT
    (hk : IsIntegrableKernelDT (rkhsScalarKernel H)) (g : H) :
    Summable fun t : ℕ ↦ |g t| :=
  summable_abs_iff_isStableKernelDT.mpr (isStableKernelDT_of_isIntegrableKernelDT hk) g

private noncomputable def dcGainDTCLM
    (hk : IsIntegrableKernelDT (rkhsScalarKernel H)) : H →L[ℝ] ℝ := by
  have hH : ∀ g : H, Summable fun t : ℕ ↦ |g t| := summable_abs_of_isIntegrableKernelDT hk
  let ι := rkhsToL1DTCLM hH
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun g := dcGainDT g
      map_add' g₁ g₂ := by
        change dcGainDT ⇑(g₁ + g₂) = dcGainDT ⇑g₁ + dcGainDT ⇑g₂
        rw [RKHS.coe_add]
        exact dcGainDT_add (hH g₁).of_abs (hH g₂).of_abs
      map_smul' c g := by
        change dcGainDT ⇑(c • g) = c * dcGainDT ⇑g
        rw [RKHS.coe_smul, dcGainDT_smul] }
  refine LinearMap.mkContinuous Llin ‖ι‖ fun g ↦ ?_
  rw [Real.norm_eq_abs]
  exact (abs_dcGainDT_le (hH g)).trans (tsum_abs_le_rkhsToL1DTCLM hH g)

/-- The discrete-time steady-state (DC) gain representer `φ₀ ∈ H` associated with an integrable
reproducing kernel `rkhsScalarKernel H`. -/
noncomputable def dcRepDT (hk : IsIntegrableKernelDT (rkhsScalarKernel H)) : H :=
  inputConvRep (dcGainDTCLM hk)

/-- Riesz representation of the discrete-time steady-state gain operator:
`⟪dcRepDT hk, g⟫_H = dcGainDT g` for all `g ∈ H`. -/
@[simp, grind =]
theorem inner_dcRepDT (hk : IsIntegrableKernelDT (rkhsScalarKernel H)) (g : H) :
    ⟪dcRepDT hk, g⟫_ℝ = dcGainDT g :=
  inner_inputConvRep (dcGainDTCLM hk) g

/-- Symmetric form `dcGainDT g = ⟪dcRepDT hk, g⟫_H` of the discrete-time steady-state gain
representation. -/
theorem dcGainDT_eq_inner_dcRepDT (hk : IsIntegrableKernelDT (rkhsScalarKernel H)) (g : H) :
    dcGainDT g = ⟪dcRepDT hk, g⟫_ℝ :=
  (inner_dcRepDT hk g).symm

/-- Pointwise kernel row-sum formula `(dcRepDT hk)(t) = ∑' s : ℕ, rkhsScalarKernel H t s`. -/
theorem dcRepDT_apply (hk : IsIntegrableKernelDT (rkhsScalarKernel H)) (t : ℕ) :
    ⇑(dcRepDT hk) t = ∑' s : ℕ, rkhsScalarKernel H t s := by
  rw [← inner_rkhsSection (dcRepDT hk) t, inner_dcRepDT hk, dcGainDT_def]
  refine tsum_congr fun s ↦ ?_
  rw [rkhsSection_apply, rkhsScalarKernel_symm]

/-- Squared Hilbert-space norm formula for `dcRepDT hk`:
`‖dcRepDT hk‖² = ⟪dcRepDT hk, dcRepDT hk⟫_H = ∑' t : ℕ, ∑' s : ℕ, rkhsScalarKernel H t s`. -/
theorem dcRepDT_norm_sq (hk : IsIntegrableKernelDT (rkhsScalarKernel H)) :
    ‖dcRepDT hk‖ ^ 2 = ⟪dcRepDT hk, dcRepDT hk⟫_ℝ ∧
      ‖dcRepDT hk‖ ^ 2 = ∑' t : ℕ, ∑' s : ℕ, rkhsScalarKernel H t s := by
  have hself : ‖dcRepDT hk‖ ^ 2 = ⟪dcRepDT hk, dcRepDT hk⟫_ℝ :=
    (real_inner_self_eq_norm_sq (dcRepDT hk)).symm
  refine ⟨hself, ?_⟩
  rw [hself, inner_dcRepDT hk, dcGainDT_def]
  exact tsum_congr fun t ↦ dcRepDT_apply hk t

/-- Convergence of the partial section sums `f_n = ∑_{t=0}^n k_t` in `H` to `dcRepDT hk`. -/
theorem tendsto_sum_range_rkhsSection_dcRepDT
    (hk : IsIntegrableKernelDT (rkhsScalarKernel H)) :
    Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range (n + 1), rkhsSection H t)
      atTop (𝓝 (dcRepDT hk)) := by
  have hk_sum : Summable (Function.uncurry (rkhsScalarKernel H)) := by
    refine Summable.of_norm ?_
    have hk' : Summable fun p : ℕ × ℕ ↦ |rkhsScalarKernel H p.1 p.2| :=
      (isIntegrableKernelDT_iff (rkhsScalarKernel H)).mp hk
    exact hk'.congr fun p ↦ by rw [Function.uncurry_def, Real.norm_eq_abs]
  have hbox_atTop : Tendsto (fun n : ℕ ↦ Finset.range (n + 1) ×ˢ Finset.range (n + 1))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro S
    refine ⟨S.sup fun p ↦ max p.1 p.2, fun n hn p hp ↦ ?_⟩
    have hle : max p.1 p.2 ≤ n := (Finset.le_sup hp).trans hn
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((le_max_left _ _).trans hle),
      Nat.lt_succ_of_le ((le_max_right _ _).trans hle)⟩
  let J : ℝ := ∑' t : ℕ, ∑' s : ℕ, rkhsScalarKernel H t s
  have h1 : Tendsto (fun n : ℕ ↦ ‖∑ t ∈ Finset.range (n + 1), rkhsSection H t‖ ^ 2)
      atTop (𝓝 J) := by
    have htsum : ∑' p : ℕ × ℕ, Function.uncurry (rkhsScalarKernel H) p = J := by
      simpa only [Function.uncurry] using hk_sum.tsum_prod
    have h := hk_sum.hasSum.comp hbox_atTop
    rw [htsum] at h
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply, Finset.sum_product, norm_sum_range_rkhsSection_sq]
    rfl
  have h2 : Tendsto (fun n : ℕ ↦ ⟪∑ t ∈ Finset.range (n + 1), rkhsSection H t, dcRepDT hk⟫_ℝ)
      atTop (𝓝 J) := by
    have hrow_sum : Summable (fun t : ℕ ↦ ⇑(dcRepDT hk) t) :=
      (summable_abs_of_isIntegrableKernelDT hk (dcRepDT hk)).of_abs
    have hJ : ∑' t : ℕ, ⇑(dcRepDT hk) t = J := tsum_congr (dcRepDT_apply hk)
    simpa only [inner_sum_range_rkhsSection, hJ, Function.comp_def] using
      hrow_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsq_zero : Tendsto
      (fun n : ℕ ↦ ‖(∑ t ∈ Finset.range (n + 1), rkhsSection H t) - dcRepDT hk‖ ^ 2)
      atTop (𝓝 0) := by
    have h := (h1.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul h2)).add
      (tendsto_const_nhds (x := ‖dcRepDT hk‖ ^ 2))
    have h0 : J - 2 * J + ‖dcRepDT hk‖ ^ 2 = 0 := by
      rw [(dcRepDT_norm_sq hk).2]; ring
    rw [h0] at h
    exact h.congr fun n ↦ (norm_sub_sq_real _ _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Non-vanishing of `dcRepDT hk` when at least one kernel row sum is non-zero. -/
theorem dcRepDT_ne_zero (hk : IsIntegrableKernelDT (rkhsScalarKernel H))
    (hne : ∃ τ : ℕ, (∑' s : ℕ, rkhsScalarKernel H τ s) ≠ 0) :
    dcRepDT hk ≠ 0 := by
  rcases hne with ⟨τ, hτ⟩
  intro hzero
  have hval := dcRepDT_apply hk τ
  rw [hzero, RKHS.coe_zero, Pi.zero_apply] at hval
  exact hτ hval.symm

/-- Non-emptiness, closedness, and convexity of the discrete-time steady-state constraint set
`steadyStateConstraintSet (dcRepDT hk) δ_low δ_high` under the non-zero row-sum assumption. -/
theorem steadyStateConstraintSet_dcRepDT_nonempty_isClosed_convex
    (hk : IsIntegrableKernelDT (rkhsScalarKernel H))
    (hne : ∃ τ : ℕ, (∑' s : ℕ, rkhsScalarKernel H τ s) ≠ 0)
    {δ_low δ_high : ℝ} (hδ : δ_low ≤ δ_high) :
    (steadyStateConstraintSet (dcRepDT hk) δ_low δ_high).Nonempty ∧
      IsClosed (steadyStateConstraintSet (dcRepDT hk) δ_low δ_high) ∧
      Convex ℝ (steadyStateConstraintSet (dcRepDT hk) δ_low δ_high) :=
  steadyStateConstraintSet_nonempty_isClosed_convex (dcRepDT_ne_zero hk hne) hδ

end DiscreteTimeDCRepresenter

/-- Extended-real non-emptiness, closedness, and convexity of the discrete-time steady-state
constraint set `steadyStateConstraintSetEReal (dcRepDT hk) δ_low δ_high` under the non-zero
row-sum assumption. -/
theorem steadyStateConstraintSetEReal_dcRepDT_nonempty_isClosed_convex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hk : IsIntegrableKernelDT (rkhsScalarKernel H))
    (hne : ∃ τ : ℕ, (∑' s : ℕ, rkhsScalarKernel H τ s) ≠ 0)
    {δ_low δ_high : EReal} (hδ : δ_low ≤ δ_high) (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    (steadyStateConstraintSetEReal (dcRepDT hk) δ_low δ_high).Nonempty ∧
      IsClosed (steadyStateConstraintSetEReal (dcRepDT hk) δ_low δ_high) ∧
      Convex ℝ (steadyStateConstraintSetEReal (dcRepDT hk) δ_low δ_high) :=
  steadyStateConstraintSetEReal_nonempty_isClosed_convex (dcRepDT_ne_zero hk hne) hδ hlow hhigh

/-! ### Section 3: Discrete-Time Causal Input Convolution Functionals and Representers -/

section InputConvolutionDT

/-- In a discrete-time scalar RKHS `H` over `ℕ`, if `L : H →L[ℝ] ℝ` represents the causal input
convolution `convOpDT u τ`, then
`(inputConvRep L)(t) = ∑' s : ℕ, rkhsScalarKernel H t s * u (τ - s)`. -/
theorem inputConvRep_apply_eq_convOpDT
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (L : H →L[ℝ] ℝ) (u : ℤ → ℝ) (τ : ℤ)
    (hL : ∀ g : H, L g = convOpDT u τ g) (t : ℕ) :
    ⇑(inputConvRep (H := H) L) t = ∑' s : ℕ, rkhsScalarKernel H t s * u (τ - s) := by
  rw [inputConvRep_apply, hL (rkhsSection H t), convOpDT_def]
  refine tsum_congr fun s ↦ ?_
  rw [rkhsSection_apply, rkhsScalarKernel_symm]

/-- Continuous linear causal input-convolution functional `L_n^u : H →L[ℝ] ℝ` at `n : ℕ` for a
discrete-time system initially at rest (`∀ τ < 0, u τ = 0`), requiring no kernel integrability. -/
noncomputable def convOpDTAtRestCLM
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (u : ℤ → ℝ) (hu : ∀ τ < 0, u τ = 0) (n : ℕ) : H →L[ℝ] ℝ := by
  let Lsum : H →L[ℝ] ℝ := ∑ s ∈ Finset.range (n + 1), u ((n : ℤ) - s) • RKHS.eval H s
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun g := convOpDT u (n : ℤ) g
      map_add' g₁ g₂ := by
        rw [convOpDT_eq_sum_range hu n, convOpDT_eq_sum_range hu n, convOpDT_eq_sum_range hu n]
        simp [RKHS.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' c g := by
        change convOpDT u (n : ℤ) ⇑(c • g) = c * convOpDT u (n : ℤ) ⇑g
        rw [RKHS.coe_smul, convOpDT_smul] }
  refine LinearMap.mkContinuous Llin ‖Lsum‖ fun g ↦ ?_
  have heq : Llin g = Lsum g := by
    change convOpDT u (n : ℤ) g = _
    rw [convOpDT_eq_sum_range hu n]
    simp [Lsum, sum_apply, mul_comm]
  rw [heq]
  exact ContinuousLinearMap.le_opNorm Lsum g

@[simp, grind =]
theorem convOpDTAtRestCLM_apply
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (u : ℤ → ℝ) (hu : ∀ τ < 0, u τ = 0) (n : ℕ) (g : H) :
    convOpDTAtRestCLM H u hu n g = convOpDT u (n : ℤ) g := by rfl

/-- Explicit finite kernel-section expansion of `inputConvRep (convOpDTAtRestCLM H u hu n)`. -/
theorem inputConvRep_convOpDTAtRestCLM
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (u : ℤ → ℝ) (hu : ∀ τ < 0, u τ = 0) (n : ℕ) :
    inputConvRep (convOpDTAtRestCLM H u hu n) =
      ∑ s ∈ Finset.range (n + 1), u ((n : ℤ) - s) • rkhsSection H s := by
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_inputConvRep, convOpDTAtRestCLM_apply, convOpDT_eq_sum_range hu n, sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [real_inner_smul_left, rkhsSection_inner, mul_comm]

/-- Pointwise kernel-convolution formula for `inputConvRep (convOpDTAtRestCLM H u hu n)`. -/
theorem inputConvRep_convOpDTAtRestCLM_apply
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (u : ℤ → ℝ) (hu : ∀ τ < 0, u τ = 0) (n t : ℕ) :
    ⇑(inputConvRep (convOpDTAtRestCLM H u hu n)) t =
      ∑' s : ℕ, rkhsScalarKernel H t s * u ((n : ℤ) - s) :=
  inputConvRep_apply_eq_convOpDT (convOpDTAtRestCLM H u hu n) u (n : ℤ)
    (convOpDTAtRestCLM_apply H u hu n) t

/-- Continuous linear causal input-convolution functional `L_τ^u : H →L[ℝ] ℝ` on an integrable
discrete-time RKHS `H` for any uniformly bounded input signal `|u τ| ≤ M`. -/
noncomputable def convOpDTBoundedCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hk : IsIntegrableKernelDT (rkhsScalarKernel H))
    {u : ℤ → ℝ} {M : ℝ} (hu : ∀ τ : ℤ, |u τ| ≤ M) (τ : ℤ) : H →L[ℝ] ℝ := by
  have hH : ∀ g : H, Summable fun s : ℕ ↦ |g s| := summable_abs_of_isIntegrableKernelDT hk
  have hM : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hu 0)
  let ι := rkhsToL1DTCLM hH
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun g := convOpDT u τ g
      map_add' g₁ g₂ := by
        change convOpDT u τ ⇑(g₁ + g₂) = convOpDT u τ ⇑g₁ + convOpDT u τ ⇑g₂
        rw [RKHS.coe_add]
        exact convOpDT_add u τ (summable_convOpDT hu τ (hH g₁)) (summable_convOpDT hu τ (hH g₂))
      map_smul' c g := by
        change convOpDT u τ ⇑(c • g) = c * convOpDT u τ ⇑g
        rw [RKHS.coe_smul, convOpDT_smul] }
  refine LinearMap.mkContinuous Llin (M * ‖ι‖) fun g ↦ ?_
  rw [Real.norm_eq_abs]
  calc
    |convOpDT u τ g| ≤ M * ∑' s : ℕ, |g s| := abs_convOpDT_le hu τ (hH g)
    _ ≤ M * (‖ι‖ * ‖g‖) := mul_le_mul_of_nonneg_left (tsum_abs_le_rkhsToL1DTCLM hH g) hM
    _ = M * ‖ι‖ * ‖g‖ := (mul_assoc _ _ _).symm

@[simp, grind =]
theorem convOpDTBoundedCLM_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hk : IsIntegrableKernelDT (rkhsScalarKernel H))
    {u : ℤ → ℝ} {M : ℝ} (hu : ∀ τ : ℤ, |u τ| ≤ M) (τ : ℤ) (g : H) :
    convOpDTBoundedCLM hk hu τ g = convOpDT u τ g := by rfl

/-- Pointwise kernel-convolution formula for `inputConvRep (convOpDTBoundedCLM hk hu τ)`. -/
theorem inputConvRep_convOpDTBoundedCLM_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hk : IsIntegrableKernelDT (rkhsScalarKernel H))
    {u : ℤ → ℝ} {M : ℝ} (hu : ∀ τ : ℤ, |u τ| ≤ M) (τ : ℤ) (t : ℕ) :
    ⇑(inputConvRep (convOpDTBoundedCLM hk hu τ)) t =
      ∑' s : ℕ, rkhsScalarKernel H t s * u (τ - s) :=
  inputConvRep_apply_eq_convOpDT (convOpDTBoundedCLM hk hu τ) u τ
    (convOpDTBoundedCLM_apply hk hu τ) t

end InputConvolutionDT

end Papers.arxiv_2111_00409
