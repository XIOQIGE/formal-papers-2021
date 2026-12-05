module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.HorizonTruncation
public import Papers.arxiv_2111_00407.RepresenterBridge
public import PaperLib.Analysis.PositiveDefinite.StableKernel.DecayKernels
public import PaperLib.Analysis.PositiveDefinite.StableKernel.Representer

import Papers.arxiv_2111_00407.PositiveRealization
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Finite-Dimensional Convex Quadratic Program, Finite-Hankel-Rank Kernels, and Iterative Algorithm

Complete formalization of the finite-dimensional quadratic-program reduction, Toeplitz matrix
factorizations at rest, finite-Hankel-rank kernel classes, exact impulse-response estimation,
single-step horizon bounds for tuned/correlated (TC) and diagonal/correlated (DC) kernels, and the
iterative positivity identification algorithm for M. Khosravi and R. S. Smith,
*Regularized Identification with Internal Positivity Side-Information*, `arXiv:2111.00407v1`,
proved under standard Lean axioms.

## Main declarations

- **Hilbert-space representer theorem on $\mathbb{R} \cup \{+\infty\}$**: `thm_rep_thm_monotone`,
  `thm_rep_thm`.
- **Parametric representation and finite-dimensional convex QP equivalence**:
  `thm_rep_posi_id_general`, `isMinOn_J_trunc_of_qp_min`, `qp_min_gives_J_trunc_min`,
  `thm_rep_posi_id`.
- **Toeplitz kernel matrix factorizations at rest**: `matO_eq_toeplitz_at_rest`,
  `matL_eq_toeplitz_at_rest`, `matK_eq_truncKernelMatrix`, `rem_OLK_at_rest`.
- **Finite-Hankel-rank kernels and exact rational estimation**: `hankelRank_le_of_eventually_zero`,
  `range_hankelCLM_geomModeLp`, `hankelRank_geomMode_eq_one`, `thm_kernel_TC_DC_SS_are_FHR`,
  `hasFiniteHankelRank_augSnd_optSolTrunc`, `thm_rank_Hankel`,
  `thm_rank_Hankel_synthesized_intPos`.
- **Single-step horizon bounds for TC and DC kernels**: `mStar_le_algInitHorizon_tcKernel`,
  `mStar_le_algInitHorizon_dcKernel`, `thm_mstar_TC`,
  `mStar_le_algInitHorizon_tcKernel_of_diag_le`,
  `mStar_le_algInitHorizon_dcKernel_of_sqrt_mul_abs_le`.
- **Iterative identification algorithm, validation metric, and joint non-vacuity**:
  `posiIDIter_eq_upTo`, `alg_posiID_terminates`, `algInitHorizon_at_rest`,
  `alg_posiID_single_step_tc_dc`, `validationMetric_nonneg`, `validationMetric_eq_zero_iff`,
  `posiID_joint_nonvacuity`, `tcKernel_quarter_half_strict_remark_witness`.

## Source correspondence

Anchored to `arXiv:2111.00407v1`:
- `sec_005_TowardsFiniteDim.tex` (`\label{thm:rep_thm}`, `\label{eqn:opt_representer_thm}`,
  lines 417--428): `thm_rep_thm_monotone`, `thm_rep_thm`.
- `sec_005_TowardsFiniteDim.tex` (`\label{thm:rep_posi_id}`, `\label{eqn:hm_rep}`,
  `\label{eqn:min_rho_x_finite_dim}`, `\label{eqn:e}`, `\label{eqn:hm_sum_phi_i}`,
  `\label{eqn:Lu_hm_t}`, `\label{eqn:Lu_tj_hm}`, lines 457--575): `thm_rep_posi_id_general`,
  `isMinOn_J_trunc_of_qp_min`, `qp_min_gives_J_trunc_min`, `thm_rep_posi_id`.
- `sec_005_TowardsFiniteDim.tex` (`\label{rem:OLK_at_rest}`, lines 576--590):
  `matO_eq_toeplitz_at_rest`, `matL_eq_toeplitz_at_rest`, `matK_eq_truncKernelMatrix`,
  `rem_OLK_at_rest`.
- `sec_005_TowardsFiniteDim.tex` (`\label{def:finite_Hankel_rank_kernel}`, `\label{eqn:kernelTC}`,
  `\label{eqn:kernelDC}`, `\label{thm:kernel_TC_DC_SS_are_FHR}`, lines 596--638) and
  `sec_010_Appendix.tex` (`\label{sec:pf_kernel_TC_DC_SS_are_FHR}`, lines 68--87):
  `hankelRank_le_of_eventually_zero`, `range_hankelCLM_geomModeLp`, `hankelRank_geomMode_eq_one`,
  `thm_kernel_TC_DC_SS_are_FHR`.
- `sec_005_TowardsFiniteDim.tex` (`\label{thm:rank_Hankel}`, `\label{eqn:rank_hm_finite}`,
  `\label{eqn:hm_sum_kernel_setion}`, `\label{eqn:h_m_sum_k}`, lines 666--718):
  `hasFiniteHankelRank_augSnd_optSolTrunc`, `thm_rank_Hankel`,
  `thm_rank_Hankel_synthesized_intPos`.
- `sec_005_TowardsFiniteDim.tex` (`\label{thm:mstar_TC}` and unnumbered Remark, lines 724--748):
  `mStar_le_algInitHorizon_tcKernel`, `mStar_le_algInitHorizon_dcKernel`, `thm_mstar_TC`,
  `mStar_le_algInitHorizon_tcKernel_of_diag_le`,
  `mStar_le_algInitHorizon_dcKernel_of_sqrt_mul_abs_le`.
- `sec_006_Algorithm.tex` (`\label{sec:alg}`, `\label{alg:PosiID}`, lines 1--54):
  `posiIDIter_eq_upTo`, `alg_posiID_terminates`, `algInitHorizon_at_rest`,
  `alg_posiID_single_step_tc_dc`, `validationMetric_nonneg`, `validationMetric_eq_zero_iff`,
  `posiID_joint_nonvacuity`.

## Formalization notes

1. In Eq. (59) (`sec_005_TowardsFiniteDim.tex`, lines 462--465 and 555), the first
   summation upper limit is printed as $n_{\mathscr{D}}$ rather than $n_{\mathscr{D}} - 1$, whereas
   there are $n_{\mathscr{D}}$ sampling instants indexed $0, \dots, n_{\mathscr{D}} - 1$ and the
   proof expansion `\label{eqn:hm_sum_phi_i}` (line 541) sums to $n_{\mathscr{D}} - 1$;
   `thm_rep_posi_id_general` and `thm_rep_posi_id` establish the repaired formula `reconstructSeq`.
2. In the unnumbered Remark (`sec_005_TowardsFiniteDim.tex`, lines 746--748), relaxing
   `KernelDominated` to $|\mathbb{k}(t, t)| \le \rho_{\mathrm{d}}^t$ with
   $\rho_{\mathrm{d}} \in (0, \rho)$ is valid for the TC kernel
   (`mStar_le_algInitHorizon_tcKernel_of_diag_le`), whereas for the DC kernel
   $\mathbb{k}_{\mathrm{DC}}(t, t) = \beta^t$ does not control the off-diagonal factor
   $\sqrt{\beta} |\gamma|$, requiring the sharp condition $\sqrt{\beta} |\gamma| \le
   \rho_{\mathrm{d}} < \rho$ (`mStar_le_algInitHorizon_dcKernel_of_sqrt_mul_abs_le`); see
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Hilbert-Space Representer Theorem on $\mathbb{R} \cup \{+\infty\}$ -/

private noncomputable def liftWithTopToEReal : WithTop ℝ → EReal :=
  WithTop.recTopCoe ⊤ Real.toEReal

@[simp]
private lemma liftWithTopToEReal_top : liftWithTopToEReal ⊤ = ⊤ := rfl

@[simp]
private lemma liftWithTopToEReal_coe (r : ℝ) : liftWithTopToEReal (r : WithTop ℝ) = (r : EReal) :=
  rfl

private lemma liftWithTopToEReal_add_coe_le_iff (x y : WithTop ℝ) (a b : ℝ) :
    liftWithTopToEReal x + (a : EReal) ≤ liftWithTopToEReal y + (b : EReal) ↔
      x + (a : WithTop ℝ) ≤ y + (b : WithTop ℝ) := by
  induction x using WithTop.recTopCoe with
  | top =>
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe ry =>
      simp only [liftWithTopToEReal_top, liftWithTopToEReal_coe, ← EReal.coe_add,
        ← WithTop.coe_add, WithTop.top_add, EReal.top_add_coe]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.coe_lt_top (ry + b))),
        fun h ↦ absurd h (not_le_of_gt (WithTop.coe_lt_top (ry + b)))⟩
  | coe rx =>
    induction y using WithTop.recTopCoe with
    | top => simp [← EReal.coe_add]
    | coe ry =>
      simp only [liftWithTopToEReal_coe, ← EReal.coe_add, ← WithTop.coe_add,
        EReal.coe_le_coe_iff, WithTop.coe_le_coe]

/-- Monotone Hilbert-space representer theorem on $\mathbb{R} \cup \{+\infty\}$: if $w^*$ minimizes
$w \mapsto e(\langle w, w_1 \rangle, \dots, \langle w, w_n \rangle) + \kappa(\|w\|)$ over $H$ for a
nondecreasing regularizer $\kappa$ on $[0, \infty)$, then there also exists a global minimizer in
the linear span of $w_1, \dots, w_n$. -/
theorem thm_rep_thm_monotone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (w : Fin n → H) (e : (Fin n → ℝ) → WithTop ℝ) (κ : ℝ → ℝ) (hκ : MonotoneOn κ (Set.Ici 0))
    {w_star : H}
    (hw_star : IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + (κ ‖u‖ : WithTop ℝ))
      Set.univ w_star) :
    ∃ u_star ∈ Submodule.span ℝ (Set.range w),
      IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + (κ ‖u‖ : WithTop ℝ)) Set.univ u_star := by
  let e' : (Fin n → ℝ) → EReal := fun z ↦ liftWithTopToEReal (e z)
  have hw_er : IsMinOn (fun u : H ↦ e' (fun i ↦ ⟪u, w i⟫_ℝ) + ((κ ‖u‖ : ℝ) : EReal))
      Set.univ w_star := by
    rw [isMinOn_iff] at hw_star ⊢
    intro u hu
    exact (liftWithTopToEReal_add_coe_le_iff _ _ _ _).mpr (hw_star u hu)
  rcases RKHS.representer_theorem w e' κ hκ hw_er with ⟨u_star, hu_mem, hu_min⟩
  refine ⟨u_star, hu_mem, ?_⟩
  rw [isMinOn_iff] at hu_min ⊢
  intro u hu
  exact (liftWithTopToEReal_add_coe_le_iff _ _ _ _).mp (hu_min u hu)

/-- Strict Hilbert-space representer theorem on $\mathbb{R} \cup \{+\infty\}$: when $\kappa$ is
strictly increasing on $[0, \infty)$ and $w^*$ attains a finite minimum value $< \top$, every global
minimizer $w^*$ itself belongs to $\mathrm{span}\{w_1, \dots, w_n\}$. -/
theorem thm_rep_thm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (w : Fin n → H) (e : (Fin n → ℝ) → WithTop ℝ) (κ : ℝ → ℝ) (hκ : StrictMonoOn κ (Set.Ici 0))
    {w_star : H}
    (hfin : e (fun i ↦ ⟪w_star, w i⟫_ℝ) + (κ ‖w_star‖ : WithTop ℝ) < ⊤)
    (hw_star : IsMinOn (fun u : H ↦ e (fun i ↦ ⟪u, w i⟫_ℝ) + (κ ‖u‖ : WithTop ℝ))
      Set.univ w_star) :
    w_star ∈ Submodule.span ℝ (Set.range w) := by
  have he_top : e (fun i ↦ ⟪w_star, w i⟫_ℝ) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hfin
    exact lt_irrefl ⊤ hfin
  exact RKHS.mem_span_of_isMinOn_withTop_strictMono w e κ hκ he_top hw_star

/-! ### 2. Finite-Dimensional Convex Quadratic Program Reduction -/

private def stepPairPosSet (ρ a_min : ℝ) (s : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 + p.1 * ρ ^ s ∧ a_min ≤ p.1}

private noncomputable def sliceDataLoss {n_D : ℕ} (D : IdentificationData n_D) (ρ a_min : ℝ)
    (m : ℕ) (a : ℝ) (z : Fin (n_D + (m + 1)) → ℝ) : WithTop ℝ :=
  ((∑ i : Fin n_D,
      (D.y i - a * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) -
        z (Fin.castAdd (m + 1) i)) ^ 2 : ℝ) : WithTop ℝ) +
    ∑ s : Fin (m + 1), indicatorWithTop (stepPairPosSet ρ a_min s.1) (a, z (Fin.natAdd n_D s))

private lemma sum_stepPairPosSet_eq_indicator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) (t_min : ℤ) (ρ a_min : ℝ) (m : ℕ) (a : ℝ) (h : H) :
    (∑ s : Fin (m + 1),
        indicatorWithTop (stepPairPosSet ρ a_min s.1)
          (a, ⟪h, augFeatureVec H D t_min m (Fin.natAdd n_D s)⟫_ℝ)) =
      indicatorWithTop (truncPositivitySet ρ a_min m) (augPair a h) := by
  have hinner : ∀ s : Fin (m + 1),
      ⟪h, augFeatureVec H D t_min m (Fin.natAdd n_D s)⟫_ℝ = h s.1 := fun s ↦ by
    rw [augFeatureVec_natAdd, RKHS.inner_seqKerFun]
  by_cases hmem : augPair a h ∈ truncPositivitySet ρ a_min m
  · rw [indicatorWithTop_of_mem hmem]
    have hm := mem_truncPositivitySet_iff.mp hmem
    simp only [augSnd_augPair, augFst_augPair] at hm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hinner s]
    exact indicatorWithTop_of_mem ⟨hm.1 s.1 (Nat.le_of_lt_succ s.2), hm.2⟩
  · rw [indicatorWithTop_of_notMem hmem]
    have hnot : ¬ (∀ s : Fin (m + 1), (a, h s.1) ∈ stepPairPosSet ρ a_min s.1) := by
      intro hall
      apply hmem
      rw [mem_truncPositivitySet_iff]
      simp only [augSnd_augPair, augFst_augPair]
      exact ⟨fun t htm ↦ (hall ⟨t, Nat.lt_succ_of_le htm⟩).1, (hall ⟨0, Nat.succ_pos m⟩).2⟩
    push Not at hnot
    rcases hnot with ⟨s₀, hs₀⟩
    have htop :
        indicatorWithTop (stepPairPosSet ρ a_min s₀.1)
          (a, ⟪h, augFeatureVec H D t_min m (Fin.natAdd n_D s₀)⟫_ℝ) = ⊤ := by
      rw [hinner s₀]
      exact indicatorWithTop_of_notMem hs₀
    refine top_unique ?_
    rw [← htop]
    exact Finset.single_le_sum
      (f := fun s : Fin (m + 1) ↦
        indicatorWithTop (stepPairPosSet ρ a_min s.1)
          (a, ⟪h, augFeatureVec H D t_min m (Fin.natAdd n_D s)⟫_ℝ))
      (fun _ _ ↦ indicatorWithTop_nonneg _ _) (Finset.mem_univ s₀)

private lemma sliceDataLoss_add_reg_eq_J_trunc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ρ a_min lam : ℝ) (m : ℕ) (a : ℝ) (h : H) :
    sliceDataLoss D ρ a_min m a (fun k ↦ ⟪h, augFeatureVec H D t_min m k⟫_ℝ) +
        ((lam * ‖h‖ ^ 2 : ℝ) : WithTop ℝ) =
      J_trunc D ρ a_min lam m (augPair a h) := by
  dsimp only [sliceDataLoss]
  rw [sum_stepPairPosSet_eq_indicator D t_min ρ a_min m a h, J_trunc_def, augFst_augPair,
    augSnd_augPair, regObjective_apply]
  have hemp :
      (∑ i : Fin n_D,
          (D.y i - a * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) -
            ⟪h, augFeatureVec H D t_min m (Fin.castAdd (m + 1) i)⟫_ℝ) ^ 2) =
        empiricalLoss D ρ a h := by
    rw [empiricalLoss_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [augFeatureVec_castAdd, inner_representerPhi D hu h i]
  rw [hemp]
  by_cases hmem : augPair a h ∈ truncPositivitySet ρ a_min m
  · rw [indicatorWithTop_of_mem hmem, add_zero, add_zero, WithTop.coe_add]
  · rw [indicatorWithTop_of_notMem hmem, WithTop.add_top, WithTop.top_add, WithTop.add_top]

private lemma strictMonoOn_mul_sq {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (fun r : ℝ ↦ lam * r ^ 2) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hrlt
  have h1 : 0 ≤ r₁ := Set.mem_Ici.mp hr₁
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hsq hlam

/-- General finite-dimensional QP reduction without dominant-pole excitation: under finite input
past `VanishesBefore D.u t_min` and $\lambda > 0$, for every finite-value global minimizer $v_m$ of
`J_trunc D ρ a_min lam m`, its RKHS component lies in the span of `augFeatureVec H D t_min m` and
admits a parameter vector $x_m \in \mathbb{R}^{n_{\mathscr{D}} + m + 1}$ reconstructing $h^{(m)}$
both in $H$ and pointwise via `reconstructSeq`, such that $(a^{(m)}, x_m)$ is feasible and globally
optimal for the finite-dimensional convex quadratic program. -/
theorem thm_rep_posi_id_general {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ}
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min) {ρ a_min lam : ℝ}
    (hlam : 0 < lam) (m : ℕ) {v_m : AugmentedRKHS H}
    (hmin : IsMinOn (J_trunc D ρ a_min lam m) Set.univ v_m)
    (hfin : J_trunc D ρ a_min lam m v_m < ⊤) :
    augSnd v_m ∈ Submodule.span ℝ (Set.range (augFeatureVec H D t_min m)) ∧
      ∃ x_m : Fin (n_D + (m + 1)) → ℝ,
        augSnd v_m = reconstructH H D t_min m x_m ∧
          (∀ t : ℕ, augSnd v_m t = reconstructSeq K D m x_m t) ∧
          IsQPFeasible K D.u D.t ρ a_min m (augFst v_m) x_m ∧
          IsMinOn (fun p : ℝ × (Fin (n_D + (m + 1)) → ℝ) ↦ qpObjective K D ρ lam m p.1 p.2)
            {p | IsQPFeasible K D.u D.t ρ a_min m p.1 p.2} (augFst v_m, x_m) := by
  set a_m := augFst v_m
  set h_m := augSnd v_m
  have hv_eta : augPair a_m h_m = v_m := augPair_eta v_m
  have hslice_fin :
      sliceDataLoss D ρ a_min m a_m (fun k ↦ ⟪h_m, augFeatureVec H D t_min m k⟫_ℝ) +
        ((lam * ‖h_m‖ ^ 2 : ℝ) : WithTop ℝ) < ⊤ := by
    rwa [sliceDataLoss_add_reg_eq_J_trunc D hu ρ a_min lam m a_m h_m, hv_eta]
  have hslice_min :
      IsMinOn
        (fun h : H ↦
          sliceDataLoss D ρ a_min m a_m (fun k ↦ ⟪h, augFeatureVec H D t_min m k⟫_ℝ) +
            ((lam * ‖h‖ ^ 2 : ℝ) : WithTop ℝ))
        Set.univ h_m := by
    rw [isMinOn_iff]
    intro h _
    rw [sliceDataLoss_add_reg_eq_J_trunc D hu ρ a_min lam m a_m h_m,
      sliceDataLoss_add_reg_eq_J_trunc D hu ρ a_min lam m a_m h, hv_eta]
    exact isMinOn_iff.mp hmin (augPair a_m h) (Set.mem_univ _)
  have hspan : h_m ∈ Submodule.span ℝ (Set.range (augFeatureVec H D t_min m)) :=
    thm_rep_thm (augFeatureVec H D t_min m) (sliceDataLoss D ρ a_min m a_m)
      (fun r ↦ lam * r ^ 2) (strictMonoOn_mul_sq hlam) hslice_fin hslice_min
  rcases (mem_span_augFeatureVec_iff_exists_reconstructH H D t_min m h_m).mp hspan with
    ⟨x_m, hx_m⟩
  have hv_mem : v_m ∈ truncPositivitySet ρ a_min m := by
    by_contra hnot
    rw [J_trunc_def, indicatorWithTop_of_notMem hnot, WithTop.add_top] at hfin
    exact lt_irrefl ⊤ hfin
  have hfeas : IsQPFeasible K D.u D.t ρ a_min m a_m x_m := by
    rw [isQPFeasible_iff_truncPositivitySet_reconstructH hKH D hu ρ a_min m a_m x_m, ← hx_m, hv_eta]
    exact hv_mem
  refine ⟨hspan, x_m, hx_m, fun t ↦ ?_, hfeas, ?_⟩
  · rw [hx_m, reconstructH_apply hKH D hu m x_m t]
  · rw [isMinOn_iff]
    rintro ⟨a, x⟩ hax
    have hw_mem : augPair a (reconstructH H D t_min m x) ∈ truncPositivitySet ρ a_min m :=
      (isQPFeasible_iff_truncPositivitySet_reconstructH hKH D hu ρ a_min m a x).mp
        (Set.mem_ofPred.mp hax)
    have hle := isMinOn_iff.mp hmin (augPair a (reconstructH H D t_min m x)) (Set.mem_univ _)
    rw [J_trunc_def, J_trunc_def, indicatorWithTop_of_mem hv_mem, indicatorWithTop_of_mem hw_mem,
      add_zero, add_zero, augFst_augPair, augSnd_augPair, WithTop.coe_le_coe] at hle
    dsimp only
    rw [qpObjective_eq_regObjective_reconstructH hKH D hu ρ lam m a_m x_m,
      qpObjective_eq_regObjective_reconstructH hKH D hu ρ lam m a x, ← hx_m]
    exact hle

/-- Converse lifting from the finite-dimensional QP to `J_trunc`: if `J_trunc` admits a finite-value
minimizer and $(a_m, x_m)$ is feasible and globally optimal for the finite-dimensional QP, then the
reconstructed pair `(augPair a_m (reconstructH H D t_min m x_m))` globally minimizes `J_trunc`. -/
theorem isMinOn_J_trunc_of_qp_min {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ}
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min) {ρ a_min lam : ℝ}
    (hlam : 0 < lam) (m : ℕ) {v₀ : AugmentedRKHS H}
    (hv₀_min : IsMinOn (J_trunc D ρ a_min lam m) Set.univ v₀)
    (hv₀_fin : J_trunc D ρ a_min lam m v₀ < ⊤) {a_m : ℝ} {x_m : Fin (n_D + (m + 1)) → ℝ}
    (hfeas : IsQPFeasible K D.u D.t ρ a_min m a_m x_m)
    (hqp_min : IsMinOn (fun p : ℝ × (Fin (n_D + (m + 1)) → ℝ) ↦ qpObjective K D ρ lam m p.1 p.2)
      {p | IsQPFeasible K D.u D.t ρ a_min m p.1 p.2} (a_m, x_m)) :
    IsMinOn (J_trunc D ρ a_min lam m) Set.univ (augPair a_m (reconstructH H D t_min m x_m)) := by
  rcases (thm_rep_posi_id_general hKH D hu hlam m hv₀_min hv₀_fin).2 with
    ⟨x₀, hx₀, _, hfeas₀, _⟩
  have hv₀_mem : v₀ ∈ truncPositivitySet ρ a_min m := by
    by_contra hnot
    rw [J_trunc_def, indicatorWithTop_of_notMem hnot, WithTop.add_top] at hv₀_fin
    exact lt_irrefl ⊤ hv₀_fin
  have hw_mem : augPair a_m (reconstructH H D t_min m x_m) ∈ truncPositivitySet ρ a_min m :=
    (isQPFeasible_iff_truncPositivitySet_reconstructH hKH D hu ρ a_min m a_m x_m).mp hfeas
  have hqp_le : qpObjective K D ρ lam m a_m x_m ≤ qpObjective K D ρ lam m (augFst v₀) x₀ :=
    isMinOn_iff.mp hqp_min (augFst v₀, x₀) (Set.mem_ofPred.mpr hfeas₀)
  rw [qpObjective_eq_regObjective_reconstructH hKH D hu ρ lam m a_m x_m,
    qpObjective_eq_regObjective_reconstructH hKH D hu ρ lam m (augFst v₀) x₀, ← hx₀] at hqp_le
  have hJ_le : J_trunc D ρ a_min lam m (augPair a_m (reconstructH H D t_min m x_m)) ≤
      J_trunc D ρ a_min lam m v₀ := by
    rw [J_trunc_def, J_trunc_def, indicatorWithTop_of_mem hw_mem, indicatorWithTop_of_mem hv₀_mem,
      add_zero, add_zero, augFst_augPair, augSnd_augPair, WithTop.coe_le_coe]
    exact hqp_le
  rw [isMinOn_iff]
  exact fun w hw ↦ le_trans hJ_le (isMinOn_iff.mp hv₀_min w hw)

/-- Converse uniqueness: under dominant-pole excitation and finite input past, every feasible
minimizer $(a_m, x_m)$ of the finite-dimensional QP reconstructs the unique truncated optimizer
`optSolTrunc H D ρ a_min lam m`. -/
theorem qp_min_gives_J_trunc_min {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ}
    (D : IdentificationData n_D) {t_min : ℤ} {ρ a_min lam : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hu : VanishesBefore D.u t_min) (m : ℕ)
    {a_m : ℝ} {x_m : Fin (n_D + (m + 1)) → ℝ}
    (hfeas : IsQPFeasible K D.u D.t ρ a_min m a_m x_m)
    (hqp_min : IsMinOn (fun p : ℝ × (Fin (n_D + (m + 1)) → ℝ) ↦ qpObjective K D ρ lam m p.1 p.2)
      {p | IsQPFeasible K D.u D.t ρ a_min m p.1 p.2} (a_m, x_m)) :
    augPair a_m (reconstructH H D t_min m x_m) = optSolTrunc H D ρ a_min lam m := by
  have hFin : FiniteInputPast D.u := (finiteInputPast_def D.u).mpr ⟨t_min, hu⟩
  have hmin := isMinOn_J_trunc_of_qp_min hKH D hu hlam m
    (isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin m)
    (J_trunc_optSolTrunc_lt_top D hρ ha_min hlam hDom hFin m) hfeas hqp_min
  exact (eq_optSolTrunc_iff_isMinOn D hρ ha_min hlam hDom hFin m _).mpr hmin

/-- Complete finite-dimensional convex QP characterization of the unique horizon-$m$ truncated
optimizer `optSolTrunc H D ρ a_min lam m`: existence of a parameter vector $x_m$, exact RKHS and
pointwise sequence reconstruction, QP feasibility and optimality of $(a^{(m)}, x_m)$, and converse
uniqueness of the reconstructed pair for every QP minimizer $(a', x')$. -/
theorem thm_rep_posi_id {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ}
    (D : IdentificationData n_D) {t_min : ℤ} {ρ a_min lam : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hu : VanishesBefore D.u t_min) (m : ℕ) :
    (∃ x_m : Fin (n_D + (m + 1)) → ℝ,
        augSnd (optSolTrunc H D ρ a_min lam m) = reconstructH H D t_min m x_m ∧
          (∀ t : ℕ, augSnd (optSolTrunc H D ρ a_min lam m) t = reconstructSeq K D m x_m t) ∧
          IsQPFeasible K D.u D.t ρ a_min m (augFst (optSolTrunc H D ρ a_min lam m)) x_m ∧
          IsMinOn (fun p : ℝ × (Fin (n_D + (m + 1)) → ℝ) ↦ qpObjective K D ρ lam m p.1 p.2)
            {p | IsQPFeasible K D.u D.t ρ a_min m p.1 p.2}
            (augFst (optSolTrunc H D ρ a_min lam m), x_m)) ∧
      ∀ (a' : ℝ) (x' : Fin (n_D + (m + 1)) → ℝ),
        IsQPFeasible K D.u D.t ρ a_min m a' x' →
        IsMinOn (fun p : ℝ × (Fin (n_D + (m + 1)) → ℝ) ↦ qpObjective K D ρ lam m p.1 p.2)
          {p | IsQPFeasible K D.u D.t ρ a_min m p.1 p.2} (a', x') →
        a' = augFst (optSolTrunc H D ρ a_min lam m) ∧
          reconstructH H D t_min m x' = augSnd (optSolTrunc H D ρ a_min lam m) := by
  have hFin : FiniteInputPast D.u := (finiteInputPast_def D.u).mpr ⟨t_min, hu⟩
  refine ⟨(thm_rep_posi_id_general hKH D hu hlam m
    (isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin m)
    (J_trunc_optSolTrunc_lt_top D hρ ha_min hlam hDom hFin m)).2, fun a' x' hfeas' hmin' ↦ ?_⟩
  have heq := qp_min_gives_J_trunc_min hKH D hρ ha_min hlam hDom hu m hfeas' hmin'
  exact ⟨by simpa using congrArg augFst heq, by simpa using congrArg augSnd heq⟩

/-! ### 3. Toeplitz Matrix Factorizations at Rest -/

private lemma sum_range_succ_eq_sum_fin {n_D : ℕ} (i : Fin n_D) (f : ℕ → ℝ)
    (hf : ∀ s : ℕ, i.1 < s → f s = 0) :
    (∑ s ∈ Finset.range (i.1 + 1), f s) = ∑ r : Fin n_D, f r.1 := by
  rw [Fin.sum_univ_eq_sum_range f n_D]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.2)) fun s _ hs ↦ ?_
  exact hf s (Nat.lt_of_not_ge fun hle ↦ hs (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))

/-- Toeplitz factorization $O = T_u K_{n_{\mathscr{D}}, n_{\mathscr{D}}} T_u^\top$ when the system
is initially at rest ($u_k = 0$ for all $k < 0$) and $\mathscr{T} = \{0, \dots, n_{\mathscr{D}} -
1\}$. -/
theorem matO_eq_toeplitz_at_rest {n_D : ℕ} (K : ℕ → ℕ → ℝ) {u : ℤ → ℝ} {t : Fin n_D → ℤ}
    (hu : ∀ k < (0 : ℤ), u k = 0) (ht : ∀ i : Fin n_D, t i = (i.1 : ℤ)) :
    matO K u t =
      toeplitzInput u n_D * truncKernelMatrix K n_D n_D * (toeplitzInput u n_D)ᵀ := by
  have hu0 : VanishesBefore u 0 := vanishesBefore_iff.mpr ⟨le_rfl, hu⟩
  ext i j
  have hti : (t i + 1 - 0).toNat = i.1 + 1 := by rw [ht i]; omega
  have htj : (t j + 1 - 0).toNat = j.1 + 1 := by rw [ht j]; omega
  rw [matO_eq_double_sum K hu0 t i j, hti, htj, ht i, ht j]
  have hinner : ∀ s₁ : ℕ,
      (∑ s₂ ∈ Finset.range (j.1 + 1), u ((i.1 : ℤ) - s₁) * K s₁ s₂ * u ((j.1 : ℤ) - s₂)) =
        ∑ r₂ : Fin n_D, u ((i.1 : ℤ) - s₁) * K s₁ r₂.1 * u ((j.1 : ℤ) - r₂.1) := fun s₁ ↦ by
    refine sum_range_succ_eq_sum_fin j _ fun s₂ hs₂ ↦ ?_
    have hneg : (j.1 : ℤ) - (s₂ : ℤ) < 0 := by omega
    rw [hu _ hneg, mul_zero]
  simp_rw [hinner]
  rw [sum_range_succ_eq_sum_fin i
    (fun s₁ ↦ ∑ r₂ : Fin n_D, u ((i.1 : ℤ) - s₁) * K s₁ r₂.1 * u ((j.1 : ℤ) - r₂.1)) fun s₁ hs₁ ↦ by
      have hneg : (i.1 : ℤ) - (s₁ : ℤ) < 0 := by omega
      refine Finset.sum_eq_zero fun r₂ _ ↦ ?_
      rw [hu _ hneg, zero_mul, zero_mul]]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toeplitzInput_apply,
    truncKernelMatrix_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Toeplitz factorization $L = T_u K_{n_{\mathscr{D}}, m + 1}$ for any symmetric kernel when the
system is initially at rest ($u_k = 0$ for all $k < 0$) and $\mathscr{T} = \{0, \dots,
n_{\mathscr{D}} - 1\}$. -/
theorem matL_eq_toeplitz_at_rest {n_D : ℕ} {K : ℕ → ℕ → ℝ} (hK : ∀ s₁ s₂, K s₁ s₂ = K s₂ s₁)
    {u : ℤ → ℝ} {t : Fin n_D → ℤ} (hu : ∀ k < (0 : ℤ), u k = 0)
    (ht : ∀ i : Fin n_D, t i = (i.1 : ℤ)) (m : ℕ) :
    matL K u t m = toeplitzInput u n_D * truncKernelMatrix K n_D (m + 1) := by
  ext i j
  rw [matL_apply, ht i, PositiveSystem.causalReadoutSeq_nat_eq_sum hu i.1]
  have hcongr :
      (∑ s ∈ Finset.range (i.1 + 1), RKHS.kernelSection K j.1 s * u ((i.1 : ℤ) - s)) =
        ∑ s ∈ Finset.range (i.1 + 1), u ((i.1 : ℤ) - s) * K s j.1 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [RKHS.kernelSection_apply, hK j.1 s, mul_comm]
  rw [hcongr, sum_range_succ_eq_sum_fin i (fun s ↦ u ((i.1 : ℤ) - s) * K s j.1) fun s hs ↦ by
    have hneg : (i.1 : ℤ) - (s : ℤ) < 0 := by omega
    rw [hu _ hneg, zero_mul]]
  simp [Matrix.mul_apply, toeplitzInput_apply, truncKernelMatrix_apply]

/-- Identity $K = K_{m + 1, m + 1}$ between the positivity Gram block `matK K m` and the square
truncated kernel matrix `truncKernelMatrix K (m + 1) (m + 1)`. -/
theorem matK_eq_truncKernelMatrix (K : ℕ → ℕ → ℝ) (m : ℕ) :
    matK K m = truncKernelMatrix K (m + 1) (m + 1) := by
  ext i j
  rw [matK_apply, truncKernelMatrix_apply]

/-- Combined Toeplitz matrix factorizations of $(O, L, K)$ for any Mercer kernel on a system
initially at rest with uniform sampling $\mathscr{T} = \{0, \dots, n_{\mathscr{D}} - 1\}$. -/
theorem rem_OLK_at_rest {n_D : ℕ} {K : ℕ → ℕ → ℝ} (hK : RKHS.IsMercerKernel K) {u : ℤ → ℝ}
    {t : Fin n_D → ℤ} (hu : VanishesBefore u 0) (ht : ∀ i : Fin n_D, t i = (i.1 : ℤ)) (m : ℕ) :
    matO K u t = toeplitzInput u n_D * truncKernelMatrix K n_D n_D * (toeplitzInput u n_D)ᵀ ∧
      matL K u t m = toeplitzInput u n_D * truncKernelMatrix K n_D (m + 1) ∧
      matK K m = truncKernelMatrix K (m + 1) (m + 1) :=
  ⟨matO_eq_toeplitz_at_rest K (vanishesBefore_iff.mp hu).2 ht,
    matL_eq_toeplitz_at_rest hK.symm (vanishesBefore_iff.mp hu).2 ht m,
    matK_eq_truncKernelMatrix K m⟩

/-! ### 4. Finite-Hankel-Rank Kernel Classes and Exact Impulse-Response Estimation -/

/-- Any finitely supported sequence $g \in c_{00}$ vanishing from index $n_G$ onward satisfies
$\mathrm{rank}(\mathrm{Hankel}(g)) \le n_G$. -/
theorem hankelRank_le_of_eventually_zero {g : ℕ → ℝ} {n_G : ℕ} (hg : ∀ s ≥ n_G, g s = 0) :
    PositiveSystem.hankelRank g ≤ (n_G : ℕ∞) := by
  rw [PositiveSystem.hankelRank_def]
  refine iSup_le fun p ↦ iSup_le fun q ↦ ?_
  set M := PositiveSystem.truncHankelMatrix g (p + 1) (q + 1)
  let L : (Fin n_G → ℝ) →ₗ[ℝ] (Fin (p + 1) → ℝ) :=
    { toFun := fun z i ↦ if hi : i.1 < n_G then z ⟨i.1, hi⟩ else 0
      map_add' := fun z₁ z₂ ↦ by
        ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c z ↦ by
        ext i; dsimp; split_ifs <;> simp }
  have hsub : LinearMap.range M.mulVecLin ≤ LinearMap.range L := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun k ↦ if hk : k.1 < p + 1 then (M *ᵥ v) ⟨k.1, hk⟩ else 0, ?_⟩
    ext i
    change (if hi : i.1 < n_G then
        (if hk : i.1 < p + 1 then (M *ᵥ v) ⟨i.1, hk⟩ else 0) else 0) = (M *ᵥ v) i
    by_cases hi : i.1 < n_G
    · rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true i.2)]
    · rw [dite_eq_right_of_eq_false (eq_false hi)]
      symm
      dsimp only [M]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [PositiveSystem.truncHankelMatrix_apply, hg (i.1 + j.1) (by omega), zero_mul]
  have hrank : M.rank ≤ n_G := by
    calc
      M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
      _ ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hsub
      _ ≤ Module.finrank ℝ (Fin n_G → ℝ) := LinearMap.finrank_range_le L
      _ = n_G := Module.finrank_fin_fun ℝ
  exact Nat.cast_le.mpr hrank

/-- One-dimensional range identity $\{\mathrm{Hankel}(f_\beta) v \mid v \in \ell^\infty\} =
\{f_\beta c \mid c \in \mathbb{R}\}$ for the geometric mode $f_{\beta, t} = \beta^t$ with
$\beta \in (0, 1)$. -/
theorem range_hankelCLM_geomModeLp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (fun w : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ (w : ℕ → ℝ)) ''
        Set.range (PositiveSystem.hankelCLM (geomModeLp β hβ0 hβ1)) =
      {u : ℕ → ℝ | ∃ c : ℝ, u = fun t : ℕ ↦ geomMode β t * c} := by
  ext u
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨∑' j : ℕ, β ^ j * (v : ℕ → ℝ) j, ?_⟩
    ext i
    dsimp only
    rw [PositiveSystem.hankelCLM_apply_coe]
    have hsum0 := PositiveSystem.summable_hankel_mul (geomModeLp β hβ0 hβ1) v 0
    have hsum : Summable (fun j : ℕ ↦ β ^ j * (v : ℕ → ℝ) j) := by
      simpa [geomModeLp_apply] using hsum0
    have hcongr : (fun j : ℕ ↦ (geomModeLp β hβ0 hβ1 : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j) =
        fun j : ℕ ↦ β ^ i * (β ^ j * (v : ℕ → ℝ) j) := by
      ext j
      rw [geomModeLp_apply, pow_add]
      ring
    rw [hcongr, hsum.tsum_mul_left, geomMode_apply]
  · rintro ⟨c, rfl⟩
    refine ⟨PositiveSystem.hankelCLM (geomModeLp β hβ0 hβ1) (lp.single ⊤ 0 c),
      ⟨lp.single ⊤ 0 c, rfl⟩, ?_⟩
    ext i
    dsimp only
    rw [PositiveSystem.hankelCLM_single, add_zero, geomModeLp_apply, geomMode_apply]

/-- Exact Hankel rank $\mathrm{rank}(\mathrm{Hankel}(f_\beta)) = 1$ of every geometric sequence
$f_{\beta, t} = \beta^t$. -/
theorem hankelRank_geomMode_eq_one (β : ℝ) : PositiveSystem.hankelRank (geomMode β) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [PositiveSystem.hankelRank_def]
    refine iSup_le fun p ↦ iSup_le fun q ↦ ?_
    set M := PositiveSystem.truncHankelMatrix (geomMode β) (p + 1) (q + 1)
    set u₀ : Fin (p + 1) → ℝ := fun i ↦ β ^ i.1
    have hsub : LinearMap.range M.mulVecLin ≤ Submodule.span ℝ ({u₀} : Set (Fin (p + 1) → ℝ)) := by
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨∑ j : Fin (q + 1), β ^ j.1 * v j, ?_⟩
      ext i
      dsimp only [M, u₀, Matrix.mulVecLin_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        PositiveSystem.truncHankelMatrix_apply, geomMode_apply, pow_add, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hrank : M.rank ≤ 1 := by
      calc
        M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
        _ ≤ Module.finrank ℝ (Submodule.span ℝ ({u₀} : Set (Fin (p + 1) → ℝ))) :=
          Submodule.finrank_mono hsub
        _ ≤ ({u₀} : Set (Fin (p + 1) → ℝ)).toFinset.card := finrank_span_le_card _
        _ = 1 := by simp
    exact Nat.cast_le.mpr hrank
  · rw [PositiveSystem.hankelRank_def]
    refine le_iSup_of_le 0 (le_iSup_of_le 0 ?_)
    set M := PositiveSystem.truncHankelMatrix (geomMode β) 1 1
    have hne : M.rank ≠ 0 := by
      intro hr0
      have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hmem : M *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ (⊥ : Submodule ℝ (Fin 1 → ℝ)) := by
        rw [← hbot]; exact ⟨fun _ ↦ 1, rfl⟩
      rw [Submodule.mem_bot] at hmem
      have hval := congrFun hmem 0
      simp [M, Matrix.mulVec, dotProduct, PositiveSystem.truncHankelMatrix_apply,
        geomMode_apply] at hval
    exact Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr hne)

/-- Every finitely supported Mercer kernel, as well as the tuned/correlated
($\mathbb{k}_{\mathrm{TC}}$), diagonal/correlated ($\mathbb{k}_{\mathrm{DC}}$), and stable-spline
($\mathbb{k}_{\mathrm{SS}}$) kernels, has finite Hankel rank. -/
theorem thm_kernel_TC_DC_SS_are_FHR :
    (∀ K : ℕ → ℕ → ℝ, RKHS.IsMercerKernel K → RKHS.IsFinitelySupportedKernel K →
        RKHS.IsFiniteHankelRankKernel K) ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ 1 → RKHS.IsFiniteHankelRankKernel (RKHS.tcKernel β)) ∧
      (∀ β γ : ℝ, 0 ≤ β → |γ| ≤ 1 → RKHS.IsFiniteHankelRankKernel (RKHS.dcKernel β γ)) ∧
      (∀ β : ℝ, 0 ≤ β → β ≤ 1 → RKHS.IsFiniteHankelRankKernel (RKHS.ssKernel β)) :=
  ⟨fun _ hM hfin ↦ RKHS.isFiniteHankelRankKernel_of_isFinitelySupported hM hfin,
    fun _ hβ0 hβ1 ↦ RKHS.isFiniteHankelRankKernel_tcKernel hβ0 hβ1,
    fun _ _ hβ hγ ↦ RKHS.isFiniteHankelRankKernel_dcKernel hβ hγ,
    fun _ hβ0 hβ1 ↦ RKHS.isFiniteHankelRankKernel_ssKernel hβ0 hβ1⟩

/-- For any finite-Hankel-rank kernel $K$, the RKHS residual component $h^{(m)}$ of the unique
horizon-$m$ truncated optimizer has finite Hankel rank for every $m \in \mathbb{N}$. -/
theorem hasFiniteHankelRank_augSnd_optSolTrunc {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    (hK_fhr : RKHS.IsFiniteHankelRankKernel K) {n_D : ℕ} (D : IdentificationData n_D)
    {ρ a_min lam : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min) (hlam : 0 < lam)
    (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (m : ℕ) :
    PositiveSystem.HasFiniteHankelRank ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) ∧
      augSnd (optSolTrunc H D ρ a_min lam m) ∈ finiteRankSubspaceSet H := by
  rcases (finiteInputPast_def D.u).mp hFin with ⟨t_min, hu⟩
  rcases (thm_rep_posi_id hKH D hρ ha_min hlam hDom hu m).1 with ⟨x_m, hx_m, _, _, _⟩
  have hfhr : PositiveSystem.HasFiniteHankelRank ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) := by
    rw [hx_m]
    exact hasFiniteHankelRank_reconstructH hK_fhr hKH D t_min m x_m
  exact ⟨hfhr, mem_finiteRankSubspaceSet_iff.mpr hfhr⟩

/-- Exact finite-Hankel-rank recovery: under a finite-Hankel-rank kernel $K$ dominated by $\rho$,
the truncated RKHS residual $h^{(m)}$ has finite Hankel rank for every $m \in \mathbb{N}$, and for
every $m \ge m^*$, the truncated optimizer $(a^{(m)}, h^{(m)})$ globally solves the full
finite-Hankel-rank identification problem `J_F`. -/
theorem thm_rank_Hankel {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    (hK_fhr : RKHS.IsFiniteHankelRankKernel K) {n_D : ℕ} (D : IdentificationData n_D)
    {ρ a_min lam : ℝ} (hρ : 0 < ρ) (ha_min : 0 < a_min) (hlam : 0 < lam)
    (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hKDom : KernelDominated K ρ) :
    (∀ m : ℕ,
        PositiveSystem.HasFiniteHankelRank ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) ∧
          augSnd (optSolTrunc H D ρ a_min lam m) ∈ finiteRankSubspaceSet H) ∧
      ∀ m : ℕ, mStar H D ρ a_min lam ≤ m →
        IsMinOn (J_F D ρ a_min lam) Set.univ (optSolTrunc H D ρ a_min lam m) := by
  refine ⟨fun m ↦ hasFiniteHankelRank_augSnd_optSolTrunc hKH hK_fhr D hρ.le ha_min.le hlam hDom
    hFin m, fun m hm ↦ ?_⟩
  have heq := (optSolTrunc_eq_optSolInf_iff_mStar_le hKH D ha_min hlam hDom hFin hKDom m).mpr hm
  have hmin_inf : IsMinOn (J_inf D ρ a_min lam) Set.univ (optSolTrunc H D ρ a_min lam m) := by
    rw [heq]
    exact isMinOn_J_inf_optSolInf D hρ.le ha_min.le hlam hDom hFin
  have hfhr :=
    (hasFiniteHankelRank_augSnd_optSolTrunc hKH hK_fhr D hρ.le ha_min.le hlam hDom hFin m).2
  exact isMinOn_J_F_of_isMinOn_J_inf D ρ a_min lam hmin_inf hfhr

/-- Internal positivity of the synthesized impulse response $g_t^{(m)} = h_t^{(m)} + a^{(m)}
\rho^t$ for every horizon $m \ge m^*$ when $\rho \in (0, 1)$ and $K$ is a finite-Hankel-rank
kernel dominated by $\rho$. -/
theorem thm_rank_Hankel_synthesized_intPos {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    (hK_fhr : RKHS.IsFiniteHankelRankKernel K) {n_D : ℕ} (D : IdentificationData n_D)
    {ρ a_min lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha_min : 0 < a_min) (hlam : 0 < lam)
    (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hKDom : KernelDominated K ρ)
    {m : ℕ} (hm : mStar H D ρ a_min lam ≤ m) :
    synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
        ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) ∈ simpleDomPoleSet ρ ∧
      synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
        ⇑(augSnd (optSolTrunc H D ρ a_min lam m)) ∈ intPosSet := by
  have hmin_JF := (thm_rank_Hankel hKH hK_fhr D hρ0 ha_min hlam hDom hFin hKDom).2 m hm
  rw [← augPair_eta (optSolTrunc H D ρ a_min lam m)] at hmin_JF
  exact thm_opt_h_rank hKH D hρ0 hρ1 ha_min hKDom hmin_JF

/-! ### 5. Single-Step Horizon Bound for TC and DC Kernels -/

private lemma tcKernel_sum_seqKerFun_tail {β : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.tcKernel β) H) {N : ℕ} (c : Fin (N + 1) → ℝ) {h : H}
    (hh : h = ∑ s : Fin (N + 1), c s • RKHS.seqKerFun H s.1) {t : ℕ} (ht : N ≤ t) :
    h t = β ^ (t - N) * h N := by
  rw [← RKHS.inner_seqKerFun h t, ← RKHS.inner_seqKerFun h N, hh, sum_inner, sum_inner,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsN : s.1 ≤ N := Nat.le_of_lt_succ s.2
  have hst : s.1 ≤ t := le_trans hsN ht
  rw [inner_smul_left, inner_smul_left, RKHS.inner_seqKerFun_seqKerFun hKH,
    RKHS.inner_seqKerFun_seqKerFun hKH, RKHS.tcKernel_apply, RKHS.tcKernel_apply,
    max_eq_right hst, max_eq_right hsN]
  have hpow : β ^ t = β ^ (t - N) * β ^ N := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  simp only [conj_trivial, hpow]
  ring

private lemma dcKernel_sum_seqKerFun_tail {β γ : ℝ} (hβ0 : 0 ≤ β) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.dcKernel β γ) H) {N : ℕ} (c : Fin (N + 1) → ℝ) {h : H}
    (hh : h = ∑ s : Fin (N + 1), c s • RKHS.seqKerFun H s.1) {t : ℕ} (ht : N ≤ t) :
    h t = (Real.sqrt β * γ) ^ (t - N) * h N := by
  rw [← RKHS.inner_seqKerFun h t, ← RKHS.inner_seqKerFun h N, hh, sum_inner, sum_inner,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsN : s.1 ≤ N := Nat.le_of_lt_succ s.2
  have hst : s.1 ≤ t := le_trans hsN ht
  have habs_t : ((s.1 : ℤ) - (t : ℤ)).natAbs = t - s.1 := by omega
  have habs_N : ((s.1 : ℤ) - (N : ℤ)).natAbs = N - s.1 := by omega
  have hsum_add : s.1 + t = (t - N) + (s.1 + N) := by omega
  have hsub_add : t - s.1 = (t - N) + (N - s.1) := by omega
  rw [inner_smul_left, inner_smul_left, RKHS.inner_seqKerFun_seqKerFun hKH,
    RKHS.inner_seqKerFun_seqKerFun hKH, RKHS.dcKernel_eq_sqrt_pow hβ0,
    RKHS.dcKernel_eq_sqrt_pow hβ0, habs_t, habs_N, hsum_add, hsub_add, pow_add, pow_add,
    mul_pow]
  simp only [conj_trivial]
  ring

private lemma optSolTrunc_succ_eq_of_strict_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ}
    (D : IdentificationData n_D) {t_min : ℤ} {ρ a_min lam : ℝ} (hρ : 0 ≤ ρ) (ha_min : 0 ≤ a_min)
    (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (hu : VanishesBefore D.u t_min) (M : ℕ)
    (hstrict : 0 < augSnd (optSolTrunc H D ρ a_min lam (M + 1)) (M + 1) +
      augFst (optSolTrunc H D ρ a_min lam (M + 1)) * ρ ^ (M + 1)) :
    optSolTrunc H D ρ a_min lam (M + 1) = optSolTrunc H D ρ a_min lam M := by
  have hFin : FiniteInputPast D.u := (finiteInputPast_def D.u).mpr ⟨t_min, hu⟩
  set v₁ := optSolTrunc H D ρ a_min lam (M + 1)
  set v₀ := optSolTrunc H D ρ a_min lam M
  by_contra hne
  have hv₁_mem1 : v₁ ∈ truncPositivitySet ρ a_min (M + 1) :=
    optSolTrunc_mem_truncPositivitySet D hρ ha_min hlam hDom hFin (M + 1)
  have hv₁_mem0 : v₁ ∈ truncPositivitySet ρ a_min M :=
    truncPositivitySet_anti ρ a_min (Nat.le_succ M) hv₁_mem1
  have hv₀_mem0 : v₀ ∈ truncPositivitySet ρ a_min M :=
    optSolTrunc_mem_truncPositivitySet D hρ ha_min hlam hDom hFin M
  have hF_lt : regObjective D ρ lam (augFst v₀) (augSnd v₀) <
      regObjective D ρ lam (augFst v₁) (augSnd v₁) := by
    have hlt := J_trunc_optSolTrunc_lt D hρ ha_min hlam hDom hFin M hne
    rw [J_trunc_def, J_trunc_def, indicatorWithTop_of_mem hv₀_mem0,
      indicatorWithTop_of_mem hv₁_mem0, add_zero, add_zero, WithTop.coe_lt_coe] at hlt
    exact hlt
  set g₀ : ℝ := augSnd v₀ (M + 1) + augFst v₀ * ρ ^ (M + 1)
  set g₁ : ℝ := augSnd v₁ (M + 1) + augFst v₁ * ρ ^ (M + 1)
  by_cases hg₀ : 0 ≤ g₀
  · have hv₀_mem1 : v₀ ∈ truncPositivitySet ρ a_min (M + 1) := by
      rw [mem_truncPositivitySet_iff] at hv₀_mem0 ⊢
      refine ⟨fun s hs ↦ ?_, hv₀_mem0.2⟩
      rcases Nat.of_le_succ hs with hsM | rfl
      · exact hv₀_mem0.1 s hsM
      · exact hg₀
    have hle := isMinOn_iff.mp
      (isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin (M + 1)) v₀ (Set.mem_univ _)
    rw [J_trunc_def, J_trunc_def, indicatorWithTop_of_mem hv₁_mem1,
      indicatorWithTop_of_mem hv₀_mem1, add_zero, add_zero, WithTop.coe_le_coe] at hle
    exact not_lt_of_ge hle hF_lt
  · push Not at hg₀
    have hden_pos : 0 < g₁ - g₀ := by linarith
    set θ : ℝ := g₁ / (g₁ - g₀)
    have hθ_pos : 0 < θ := div_pos hstrict hden_pos
    have h1θ_pos : 0 < 1 - θ := by
      have h1 : 1 - θ = (-g₀) / (g₁ - g₀) := by dsimp [θ]; field_simp [hden_pos.ne']; ring
      rw [h1]
      exact div_pos (by linarith) hden_pos
    set w : AugmentedRKHS H := (1 - θ) • v₁ + θ • v₀
    have hw_mem0 : w ∈ truncPositivitySet ρ a_min M :=
      convex_truncPositivitySet ρ a_min M hv₁_mem0 hv₀_mem0 h1θ_pos.le hθ_pos.le (by ring)
    have hw_step : 0 ≤ augSnd w (M + 1) + augFst w * ρ ^ (M + 1) := by
      have heval : augSnd w (M + 1) + augFst w * ρ ^ (M + 1) = (1 - θ) * g₁ + θ * g₀ := by
        dsimp [w, g₁, g₀]
        rw [← RKHS.inner_seqKerFun (augSnd ((1 - θ) • v₁ + θ • v₀)) (M + 1), augSnd_add,
          augSnd_smul, augSnd_smul, inner_add_left, inner_smul_left, inner_smul_left,
          RKHS.inner_seqKerFun, RKHS.inner_seqKerFun, augFst_add, augFst_smul, augFst_smul]
        simp only [conj_trivial]
        ring
      have hzero : (1 - θ) * g₁ + θ * g₀ = 0 := by
        dsimp [θ]
        field_simp [hden_pos.ne']
        ring
      linarith
    have hw_mem1 : w ∈ truncPositivitySet ρ a_min (M + 1) := by
      rw [mem_truncPositivitySet_iff] at hw_mem0 ⊢
      refine ⟨fun s hs ↦ ?_, hw_mem0.2⟩
      rcases Nat.of_le_succ hs with hsM | rfl
      · exact hw_mem0.1 s hsM
      · exact hw_step
    have hconv := (strictConvexOn_regObjective (H := H) D hDom hu hlam).2
      (Set.mem_univ v₁) (Set.mem_univ v₀) hne h1θ_pos hθ_pos (by ring)
    simp only [smul_eq_mul] at hconv
    have hw_lt : regObjective D ρ lam (augFst w) (augSnd w) <
        regObjective D ρ lam (augFst v₁) (augSnd v₁) := by
      have hcomb_lt : (1 - θ) * regObjective D ρ lam (augFst v₁) (augSnd v₁) +
          θ * regObjective D ρ lam (augFst v₀) (augSnd v₀) <
          regObjective D ρ lam (augFst v₁) (augSnd v₁) := by nlinarith
      exact lt_trans hconv hcomb_lt
    have hle := isMinOn_iff.mp
      (isMinOn_J_trunc_optSolTrunc D hρ ha_min hlam hDom hFin (M + 1)) w (Set.mem_univ _)
    rw [J_trunc_def, J_trunc_def, indicatorWithTop_of_mem hv₁_mem1,
      indicatorWithTop_of_mem hw_mem1, add_zero, add_zero, WithTop.coe_le_coe] at hle
    exact not_lt_of_ge hle hw_lt

private lemma algInitHorizon_eq_succ_toNat {n_D : ℕ} (hn_D : 0 < n_D) (t : Fin n_D → ℤ)
    {t_min : ℤ} (ht_min : t_min ≤ t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) :
    algInitHorizon t t_min = (t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩ - t_min).toNat + 1 := by
  rw [algInitHorizon_def, dite_eq_left_of_eq_true (eq_true hn_D)]
  omega

private lemma sample_sub_t_min_le_toNat {n_D : ℕ} (hn_D : 0 < n_D) (D : IdentificationData n_D)
    {t_min : ℤ} (ht_max : ∀ i : Fin n_D, D.t i ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩)
    (ht_min : t_min ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) (i : Fin n_D) :
    D.t i - t_min ≤ ((D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩ - t_min).toNat : ℤ) := by
  have hi := ht_max i
  omega

private lemma mStar_le_algInitHorizon_tcKernel_of_le {β : ℝ} (hβ0 : 0 ≤ β) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.tcKernel β) H) {n_D : ℕ} (hn_D : 0 < n_D)
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ht_max : ∀ i : Fin n_D, D.t i ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩)
    (ht_min : t_min ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) {ρ a_min lam : ℝ}
    (hρ : 0 < ρ) (ha_min : 0 < a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hβρ : β ≤ ρ) :
    mStar H D ρ a_min lam ≤ algInitHorizon D.t t_min := by
  have hFin : FiniteInputPast D.u := (finiteInputPast_def D.u).mpr ⟨t_min, hu⟩
  set M := (D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩ - t_min).toNat
  rw [algInitHorizon_eq_succ_toNat hn_D D.t ht_min]
  set v := optSolTrunc H D ρ a_min lam (M + 1)
  rcases (thm_rep_posi_id hKH D hρ.le ha_min.le hlam hDom hu (M + 1)).1 with ⟨x_m, hx_m, _, _, _⟩
  have ht_le : ∀ i : Fin n_D, D.t i - t_min ≤ ((M + 1 : ℕ) : ℤ) := fun i ↦ by
    have h0 := sample_sub_t_min_le_toNat hn_D D ht_max ht_min i
    dsimp [M]; omega
  rcases reconstructH_eq_sum_seqKerFun H D t_min (M + 1) (M + 1) le_rfl ht_le x_m with ⟨c, hc⟩
  have hv_sum : augSnd v = ∑ s : Fin ((M + 1) + 1), c s • RKHS.seqKerFun H s.1 := hx_m.trans hc
  have hv_trunc := mem_truncPositivitySet_iff.mp
    (optSolTrunc_mem_truncPositivitySet (H := H) D hρ.le ha_min.le hlam hDom hFin (M + 1))
  have ha_pos : 0 < augFst v := lt_of_lt_of_le ha_min hv_trunc.2
  have hv_all : v ∈ allPositivitySet ρ a_min := by
    rw [mem_allPositivitySet_iff]
    refine ⟨fun t ↦ ?_, hv_trunc.2⟩
    by_cases htm : t ≤ M + 1
    · exact hv_trunc.1 t htm
    · push Not at htm
      have htail := tcKernel_sum_seqKerFun_tail hKH c hv_sum htm.le
      have hpow_ρ : ρ ^ t = ρ ^ (t - (M + 1)) * ρ ^ (M + 1) := by
        rw [← pow_add, Nat.sub_add_cancel htm.le]
      have hpow_le : β ^ (t - (M + 1)) ≤ ρ ^ (t - (M + 1)) :=
        pow_le_pow_left₀ hβ0 hβρ (t - (M + 1))
      have ha_pow_nonneg : 0 ≤ augFst v * ρ ^ (M + 1) :=
        mul_nonneg ha_pos.le (pow_nonneg hρ.le (M + 1))
      have hm_step : 0 ≤ augSnd v (M + 1) + augFst v * ρ ^ (M + 1) :=
        hv_trunc.1 (M + 1) le_rfl
      calc
        0 ≤ β ^ (t - (M + 1)) * (augSnd v (M + 1) + augFst v * ρ ^ (M + 1)) :=
          mul_nonneg (pow_nonneg hβ0 _) hm_step
        _ = β ^ (t - (M + 1)) * augSnd v (M + 1) +
            β ^ (t - (M + 1)) * (augFst v * ρ ^ (M + 1)) := by ring
        _ ≤ β ^ (t - (M + 1)) * augSnd v (M + 1) +
            ρ ^ (t - (M + 1)) * (augFst v * ρ ^ (M + 1)) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hpow_le ha_pow_nonneg) _
        _ = augSnd v t + augFst v * ρ ^ t := by rw [htail, hpow_ρ]; ring
  rw [mStar_def]
  refine Nat.sInf_le ?_
  rw [Set.mem_ofPred, J_inf_def, indicatorWithTop_of_mem hv_all, add_zero]
  exact WithTop.coe_lt_top _

private lemma mStar_le_algInitHorizon_dcKernel_of_le {β γ : ℝ} (hβ0 : 0 ≤ β) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.dcKernel β γ) H) {n_D : ℕ} (hn_D : 0 < n_D)
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ht_max : ∀ i : Fin n_D, D.t i ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩)
    (ht_min : t_min ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) {ρ a_min lam : ℝ}
    (hρ : 0 < ρ) (ha_min : 0 < a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hrρ : Real.sqrt β * |γ| ≤ ρ) :
    mStar H D ρ a_min lam ≤ algInitHorizon D.t t_min := by
  have hFin : FiniteInputPast D.u := (finiteInputPast_def D.u).mpr ⟨t_min, hu⟩
  set M := (D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩ - t_min).toNat
  rw [algInitHorizon_eq_succ_toNat hn_D D.t ht_min]
  set v₁ := optSolTrunc H D ρ a_min lam (M + 1)
  have hv₁_trunc := mem_truncPositivitySet_iff.mp
    (optSolTrunc_mem_truncPositivitySet (H := H) D hρ.le ha_min.le hlam hDom hFin (M + 1))
  have ha_pos : 0 < augFst v₁ := lt_of_lt_of_le ha_min hv₁_trunc.2
  set r : ℝ := Real.sqrt β * γ
  have habs_r : |r| ≤ ρ := by
    dsimp [r]
    rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg β)]
  have hv_all : v₁ ∈ allPositivitySet ρ a_min := by
    rw [mem_allPositivitySet_iff]
    refine ⟨?_, hv₁_trunc.2⟩
    rcases eq_or_lt_of_le (hv₁_trunc.1 (M + 1) le_rfl) with hactive | hstrict
    · intro t
      by_cases htm : t ≤ M + 1
      · exact hv₁_trunc.1 t htm
      · push Not at htm
        rcases (thm_rep_posi_id hKH D hρ.le ha_min.le hlam hDom hu (M + 1)).1 with
          ⟨x₁, hx₁, _, _, _⟩
        have ht_le1 : ∀ i : Fin n_D, D.t i - t_min ≤ ((M + 1 : ℕ) : ℤ) := fun i ↦ by
          have h0 := sample_sub_t_min_le_toNat hn_D D ht_max ht_min i
          dsimp [M]; omega
        rcases reconstructH_eq_sum_seqKerFun H D t_min (M + 1) (M + 1) le_rfl ht_le1 x₁ with
          ⟨c₁, hc₁⟩
        have htail := dcKernel_sum_seqKerFun_tail hβ0 hKH c₁ (hx₁.trans hc₁) htm.le
        have hh_eq : augSnd v₁ (M + 1) = -(augFst v₁ * ρ ^ (M + 1)) := by linarith
        have haM_nonneg : 0 ≤ augFst v₁ * ρ ^ (M + 1) :=
          mul_nonneg ha_pos.le (pow_nonneg hρ.le (M + 1))
        have habs_t : |augSnd v₁ t| ≤ augFst v₁ * ρ ^ t := by
          rw [htail, hh_eq, abs_mul, abs_pow, abs_neg, abs_of_nonneg haM_nonneg]
          calc
            |r| ^ (t - (M + 1)) * (augFst v₁ * ρ ^ (M + 1))
              ≤ ρ ^ (t - (M + 1)) * (augFst v₁ * ρ ^ (M + 1)) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (abs_nonneg r) habs_r _) haM_nonneg
            _ = augFst v₁ * (ρ ^ (t - (M + 1)) * ρ ^ (M + 1)) := by ring
            _ = augFst v₁ * ρ ^ t := by rw [← pow_add, Nat.sub_add_cancel htm.le]
        linarith [neg_abs_le (augSnd v₁ t)]
    · have hv_eq : v₁ = optSolTrunc H D ρ a_min lam M :=
        optSolTrunc_succ_eq_of_strict_step D hρ.le ha_min.le hlam hDom hu M hstrict
      rcases (thm_rep_posi_id hKH D hρ.le ha_min.le hlam hDom hu M).1 with ⟨x₀, hx₀, _, _, _⟩
      have ht_le0 : ∀ i : Fin n_D, D.t i - t_min ≤ (M : ℤ) :=
        sample_sub_t_min_le_toNat hn_D D ht_max ht_min
      rcases reconstructH_eq_sum_seqKerFun H D t_min M M le_rfl ht_le0 x₀ with ⟨c₀, hc₀⟩
      have hv_sum0 : augSnd v₁ = ∑ s : Fin (M + 1), c₀ s • RKHS.seqKerFun H s.1 := by
        rw [hv_eq]; exact hx₀.trans hc₀
      have hr2_le : r ^ 2 ≤ ρ ^ 2 := (sq_abs r).symm ▸ pow_le_pow_left₀ (abs_nonneg r) habs_r 2
      have hpar : ∀ (s q : ℕ), s ≤ M + 1 →
          augSnd v₁ (s + 2 * q) = (r ^ 2) ^ q * augSnd v₁ s →
          0 ≤ augSnd v₁ (s + 2 * q) + augFst v₁ * ρ ^ (s + 2 * q) := fun s q hs hrel ↦ by
        have hpow_q : (r ^ 2) ^ q ≤ (ρ ^ 2) ^ q := pow_le_pow_left₀ (sq_nonneg r) hr2_le q
        have has_nonneg : 0 ≤ augFst v₁ * ρ ^ s := mul_nonneg ha_pos.le (pow_nonneg hρ.le s)
        calc
          0 ≤ (r ^ 2) ^ q * (augSnd v₁ s + augFst v₁ * ρ ^ s) :=
            mul_nonneg (pow_nonneg (sq_nonneg r) q) (hv₁_trunc.1 s hs)
          _ = (r ^ 2) ^ q * augSnd v₁ s + (r ^ 2) ^ q * (augFst v₁ * ρ ^ s) := by ring
          _ ≤ (r ^ 2) ^ q * augSnd v₁ s + (ρ ^ 2) ^ q * (augFst v₁ * ρ ^ s) :=
            add_le_add_right (mul_le_mul_of_nonneg_right hpow_q has_nonneg) _
          _ = augSnd v₁ (s + 2 * q) + augFst v₁ * ρ ^ (s + 2 * q) := by
            rw [hrel, pow_add, pow_mul]; ring
      intro t
      by_cases htM : t ≤ M + 1
      · exact hv₁_trunc.1 t htM
      · push Not at htM
        set q : ℕ := (t - M) / 2
        rcases Nat.mod_two_eq_zero_or_one (t - M) with heven | hodd
        · have ht_eq : t = M + 2 * q := by omega
          rw [ht_eq]
          refine hpar M q (Nat.le_succ M) ?_
          rw [dcKernel_sum_seqKerFun_tail hβ0 hKH c₀ hv_sum0 (by omega),
            show M + 2 * q - M = 2 * q by omega, show Real.sqrt β * γ = r from rfl, pow_mul]
        · have ht_eq : t = (M + 1) + 2 * q := by omega
          rw [ht_eq]
          refine hpar (M + 1) q le_rfl ?_
          rw [dcKernel_sum_seqKerFun_tail hβ0 hKH c₀ hv_sum0 (by omega),
            dcKernel_sum_seqKerFun_tail hβ0 hKH c₀ hv_sum0 (Nat.le_succ M),
            show M + 1 + 2 * q - M = 2 * q + 1 by omega, show M + 1 - M = 1 by omega, pow_one,
            show Real.sqrt β * γ = r from rfl, pow_succ, pow_mul]
          ring
  rw [mStar_def]
  refine Nat.sInf_le ?_
  rw [Set.mem_ofPred, J_inf_def, indicatorWithTop_of_mem hv_all, add_zero]
  exact WithTop.coe_lt_top _

private lemma base_le_sq_of_pow_le_mul_pow_two {β C ρ_d : ℝ} (hβ0 : 0 ≤ β)
    (hρ_d : 0 < ρ_d) (hdom : ∀ t : ℕ, |β ^ t| ≤ C * ρ_d ^ (2 * t)) :
    β ≤ ρ_d ^ 2 := by
  by_contra hgt
  push Not at hgt
  have hsq_pos : 0 < ρ_d ^ 2 := sq_pos_of_pos hρ_d
  have hq1 : 1 < β / ρ_d ^ 2 := (one_lt_div hsq_pos).mpr hgt
  have htend := Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hq1) (C + 1)
  rcases htend.exists with ⟨t, ht⟩
  have hdt := hdom t
  rw [abs_of_nonneg (pow_nonneg hβ0 t), pow_mul] at hdt
  have hpow_pos : 0 < (ρ_d ^ 2) ^ t := pow_pos hsq_pos t
  have hdiv_le : (β / ρ_d ^ 2) ^ t ≤ C := by
    rw [div_pow, div_le_iff₀ hpow_pos]
    exact hdt
  linarith

/-- Single-step horizon bound $m^* \le t_{n_{\mathscr{D}} - 1} - \underline{t} + 1$ for the
tuned/correlated kernel $\mathbb{k}_{\mathrm{TC}}$ with $\beta \in [0, 1)$ under
`KernelDominated (RKHS.tcKernel β) ρ`. -/
theorem mStar_le_algInitHorizon_tcKernel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.tcKernel β) H) {n_D : ℕ} (hn_D : 0 < n_D)
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ht_max : ∀ i : Fin n_D, D.t i ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩)
    (ht_min : t_min ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) {ρ a_min lam : ℝ}
    (ha_min : 0 < a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hKDom : KernelDominated (RKHS.tcKernel β) ρ) :
    mStar H D ρ a_min lam ≤ algInitHorizon D.t t_min := by
  rcases kernelDominated_iff.mp hKDom with ⟨C, _, ρ_d, hρ_d, hρd_lt, hdom⟩
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  have hβ_sq : β ≤ ρ_d ^ 2 :=
    base_le_sq_of_pow_le_mul_pow_two hβ0 hρ_d fun t ↦ by simpa [RKHS.tcKernel_self] using hdom t
  have hβρ : β ≤ ρ := by
    by_cases hρ1 : ρ < 1
    · have hsq_lt : ρ_d ^ 2 < ρ := by nlinarith
      exact le_of_lt (lt_of_le_of_lt hβ_sq hsq_lt)
    · linarith
  exact mStar_le_algInitHorizon_tcKernel_of_le hβ0 hKH hn_D D hu ht_max ht_min hρ ha_min hlam
    hDom hβρ

/-- Single-step horizon bound $m^* \le t_{n_{\mathscr{D}} - 1} - \underline{t} + 1$ for the
diagonal/correlated kernel $\mathbb{k}_{\mathrm{DC}}$ with $\beta \ge 0$ and $|\gamma| \le 1$ under
`KernelDominated (RKHS.dcKernel β γ) ρ`. -/
theorem mStar_le_algInitHorizon_dcKernel {β γ : ℝ} (hβ0 : 0 ≤ β) (hγ : |γ| ≤ 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.dcKernel β γ) H) {n_D : ℕ} (hn_D : 0 < n_D)
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ht_max : ∀ i : Fin n_D, D.t i ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩)
    (ht_min : t_min ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) {ρ a_min lam : ℝ}
    (ha_min : 0 < a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hKDom : KernelDominated (RKHS.dcKernel β γ) ρ) :
    mStar H D ρ a_min lam ≤ algInitHorizon D.t t_min := by
  rcases kernelDominated_iff.mp hKDom with ⟨C, _, ρ_d, hρ_d, hρd_lt, hdom⟩
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  have hβ_sq : β ≤ ρ_d ^ 2 :=
    base_le_sq_of_pow_le_mul_pow_two hβ0 hρ_d fun t ↦ by simpa [RKHS.dcKernel_self] using hdom t
  have hsqrt_le : Real.sqrt β ≤ ρ_d := by
    calc
      Real.sqrt β ≤ Real.sqrt (ρ_d ^ 2) := Real.sqrt_le_sqrt hβ_sq
      _ = ρ_d := Real.sqrt_sq hρ_d.le
  have hrρ : Real.sqrt β * |γ| ≤ ρ := by
    calc
      Real.sqrt β * |γ| ≤ Real.sqrt β * 1 :=
        mul_le_mul_of_nonneg_left hγ (Real.sqrt_nonneg β)
      _ = Real.sqrt β := mul_one _
      _ ≤ ρ := le_trans hsqrt_le hρd_lt.le
  exact mStar_le_algInitHorizon_dcKernel_of_le hβ0 hKH hn_D D hu ht_max ht_min hρ ha_min hlam
    hDom hrρ

/-- Combined practical horizon bound $m^* \le t_{n_{\mathscr{D}} - 1} - \underline{t} + 1$ for both
the TC kernel ($\beta \in [0, 1)$) and the DC kernel ($\beta \in [0, 1)$, $|\gamma| \le 1$) under
dominant-pole kernel dominance. -/
theorem thm_mstar_TC {n_D : ℕ} (hn_D : 0 < n_D) (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min)
    (ht_max : ∀ i : Fin n_D, D.t i ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩)
    (ht_min : t_min ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) {ρ a_min lam : ℝ}
    (ha_min : 0 < a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) :
    (∀ (β : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H ℕ ℝ], 0 ≤ β → β < 1 → RKHS.IsSeqRKHS (RKHS.tcKernel β) H →
        KernelDominated (RKHS.tcKernel β) ρ →
        mStar H D ρ a_min lam ≤ algInitHorizon D.t t_min) ∧
      ∀ (β γ : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H ℕ ℝ], 0 ≤ β → |γ| ≤ 1 → RKHS.IsSeqRKHS (RKHS.dcKernel β γ) H →
        KernelDominated (RKHS.dcKernel β γ) ρ →
        mStar H D ρ a_min lam ≤ algInitHorizon D.t t_min :=
  ⟨fun _ _ _ _ _ _ hβ0 hβ1 hKH hKDom ↦
      mStar_le_algInitHorizon_tcKernel hβ0 hβ1 hKH hn_D D hu ht_max ht_min ha_min hlam hDom hKDom,
    fun _ _ _ _ _ _ _ hβ0 hγ hKH hKDom ↦
      mStar_le_algInitHorizon_dcKernel hβ0 hγ hKH hn_D D hu ht_max ht_min ha_min hlam hDom hKDom⟩

/-- Relaxed diagonal dominance bound for the TC kernel: if $|\mathbb{k}_{\mathrm{TC}}(t, t)| \le
\rho_{\mathrm{d}}^t$ for all $t \in \mathbb{N}$ with $\rho_{\mathrm{d}} \in (0, \rho)$ (without
requiring $\sqrt{\beta} < \rho$), then $m^* \le t_{n_{\mathscr{D}} - 1} - \underline{t} + 1$. -/
theorem mStar_le_algInitHorizon_tcKernel_of_diag_le {β : ℝ} (hβ0 : 0 ≤ β) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.tcKernel β) H) {n_D : ℕ} (hn_D : 0 < n_D)
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ht_max : ∀ i : Fin n_D, D.t i ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩)
    (ht_min : t_min ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) {ρ ρ_d a_min lam : ℝ}
    (hρ_d : 0 < ρ_d) (hρd_lt : ρ_d < ρ) (ha_min : 0 < a_min) (hlam : 0 < lam)
    (hDom : DomPoleExciting D ρ) (hdiag : ∀ t : ℕ, |RKHS.tcKernel β t t| ≤ ρ_d ^ t) :
    mStar H D ρ a_min lam ≤ algInitHorizon D.t t_min := by
  have h1 := hdiag 1
  rw [RKHS.tcKernel_self, pow_one, pow_one, abs_of_nonneg hβ0] at h1
  exact mStar_le_algInitHorizon_tcKernel_of_le hβ0 hKH hn_D D hu ht_max ht_min
    (lt_trans hρ_d hρd_lt) ha_min hlam hDom (le_trans h1 hρd_lt.le)

/-- Sharp off-diagonal relaxation for the DC kernel: if $\sqrt{\beta} |\gamma| \le
\rho_{\mathrm{d}} < \rho$ with $\rho_{\mathrm{d}} > 0$, then $m^* \le t_{n_{\mathscr{D}} - 1} -
\underline{t} + 1$. -/
theorem mStar_le_algInitHorizon_dcKernel_of_sqrt_mul_abs_le {β γ : ℝ} (hβ0 : 0 ≤ β) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS (RKHS.dcKernel β γ) H) {n_D : ℕ} (hn_D : 0 < n_D)
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ht_max : ∀ i : Fin n_D, D.t i ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩)
    (ht_min : t_min ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) {ρ ρ_d a_min lam : ℝ}
    (hρ_d : 0 < ρ_d) (hρd_lt : ρ_d < ρ) (ha_min : 0 < a_min) (hlam : 0 < lam)
    (hDom : DomPoleExciting D ρ) (hsqrt : Real.sqrt β * |γ| ≤ ρ_d) :
    mStar H D ρ a_min lam ≤ algInitHorizon D.t t_min :=
  mStar_le_algInitHorizon_dcKernel_of_le hβ0 hKH hn_D D hu ht_max ht_min (lt_trans hρ_d hρd_lt)
    ha_min hlam hDom (le_trans hsqrt hρd_lt.le)

/-! ### 6. Iterative Positivity Identification Algorithm, Validation Metric, and Non-Vacuity -/

private lemma posiIDIter_congr (Δ_m : ℕ) {isStop₁ isStop₂ : ℕ → Prop}
    (hiff : ∀ m : ℕ, isStop₁ m ↔ isStop₂ m) (m_init k : ℕ) :
    posiIDIter Δ_m isStop₁ m_init k = posiIDIter Δ_m isStop₂ m_init k := by
  have hstep : posiIDStep Δ_m isStop₁ = posiIDStep Δ_m isStop₂ := by
    ext m
    by_cases hs : isStop₁ m
    · rw [posiIDStep_of_stop hs, posiIDStep_of_stop ((hiff m).mp hs)]
    · rw [posiIDStep_of_not_stop hs, posiIDStep_of_not_stop (mt (hiff m).mpr hs)]
  rw [posiIDIter_def, posiIDIter_def, hstep]

private lemma posiIDIter_eq_of_stop {Δ_m : ℕ} {isStop : ℕ → Prop} {m_init k : ℕ}
    (hstop : isStop (posiIDIter Δ_m isStop m_init k)) {j : ℕ} (hkj : k ≤ j) :
    posiIDIter Δ_m isStop m_init j = posiIDIter Δ_m isStop m_init k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, posiIDIter_succ, ih]
    exact posiIDStep_of_stop hstop

private lemma posiIDIter_stop_at_bound {Δ_m M_star : ℕ} (hΔ : 0 < Δ_m) {isStop : ℕ → Prop}
    (hthresh : ∀ m : ℕ, isStop m ↔ M_star ≤ m) (m_init : ℕ) :
    isStop (posiIDIter Δ_m isStop m_init ((M_star - m_init) / Δ_m + 1)) := by
  set k_max := (M_star - m_init) / Δ_m + 1
  by_cases hex : ∃ j < k_max, isStop (posiIDIter Δ_m isStop m_init j)
  · rcases hex with ⟨j, hj, hstop_j⟩
    rwa [posiIDIter_eq_of_stop hstop_j hj.le]
  · push Not at hex
    have hval : ∀ j ≤ k_max, posiIDIter Δ_m isStop m_init j = m_init + j * Δ_m := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hlt : j < k_max := Nat.lt_of_succ_le hj
        rw [posiIDIter_succ, posiIDStep_of_not_stop (hex j hlt), ih hlt.le]
        ring
    rw [hval k_max le_rfl, hthresh]
    have hdiv := Nat.div_add_mod (M_star - m_init) Δ_m
    have hmod := Nat.mod_lt (M_star - m_init) hΔ
    have hcomm : Δ_m * ((M_star - m_init) / Δ_m) = ((M_star - m_init) / Δ_m) * Δ_m :=
      Nat.mul_comm _ _
    dsimp [k_max]
    rw [add_mul, one_mul]
    omega

/-- Exact iterate-by-iterate agreement of the horizon-increasing loop under the infinite-horizon
stopping criterion `IsPosiIDStopping` and the finite-horizon verifiable test
`IsPosiIDStoppingUpTo` up to $m_0$. -/
theorem posiIDIter_eq_upTo {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam C ρ_d : ℝ} (ha_min : 0 < a_min) (hlam : 0 < lam)
    (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hC : 0 ≤ C) (hρ_d : 0 < ρ_d)
    (hρd_lt : ρ_d < ρ) (hK_dom : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) (Δ_m m_init k : ℕ) :
    posiIDIter Δ_m
        (fun m ↦ IsPosiIDStopping
          (synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
            ⇑(augSnd (optSolTrunc H D ρ a_min lam m))))
        m_init k =
      posiIDIter Δ_m
        (fun m ↦ IsPosiIDStoppingUpTo (m0Bound (C0Val D ρ a_min) C a_min lam ρ ρ_d)
          (synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
            ⇑(augSnd (optSolTrunc H D ρ a_min lam m))))
        m_init k :=
  posiIDIter_congr Δ_m
    (isPosiIDStopping_optSolTrunc_iff_upTo hKH D ha_min hlam hDom hFin hC hρ_d hρd_lt hK_dom)
    m_init k

/-- Finite termination and correctness of the iterative positivity identification algorithm: for any
step size $\Delta_m > 0$ and initial horizon $m_{\mathrm{init}}$, the loop satisfies the stopping
condition within at most $\lfloor (m^* - m_{\mathrm{init}}) / \Delta_m \rfloor + 1$ iterations, and
at every stopping iterate $m_k$ the loop stabilizes, recovers `optSolInf`, globally minimizes `J_F`
(for finite-Hankel-rank kernels), and outputs an internally positive impulse response in
$\mathscr{P}_\rho \subseteq \mathscr{P}$ (for $\rho \in (0, 1)$). -/
theorem alg_posiID_terminates {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ}
    (D : IdentificationData n_D) {ρ a_min lam : ℝ} (ha_min : 0 < a_min) (hlam : 0 < lam)
    (hDom : DomPoleExciting D ρ) (hFin : FiniteInputPast D.u) (hKDom : KernelDominated K ρ)
    {Δ_m : ℕ} (hΔ : 0 < Δ_m) (m_init : ℕ) :
    let isStop : ℕ → Prop := fun m ↦
      IsPosiIDStopping
        (synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
          ⇑(augSnd (optSolTrunc H D ρ a_min lam m)))
    (∃ k ≤ (mStar H D ρ a_min lam - m_init) / Δ_m + 1,
        isStop (posiIDIter Δ_m isStop m_init k)) ∧
      ∀ k : ℕ, isStop (posiIDIter Δ_m isStop m_init k) →
        (∀ j ≥ k, posiIDIter Δ_m isStop m_init j = posiIDIter Δ_m isStop m_init k) ∧
          optSolTrunc H D ρ a_min lam (posiIDIter Δ_m isStop m_init k) =
            optSolInf H D ρ a_min lam ∧
          (RKHS.IsFiniteHankelRankKernel K →
            IsMinOn (J_F D ρ a_min lam) Set.univ
              (optSolTrunc H D ρ a_min lam (posiIDIter Δ_m isStop m_init k))) ∧
          (RKHS.IsFiniteHankelRankKernel K → ρ < 1 →
            synthesizedImpulse ρ
                (augFst (optSolTrunc H D ρ a_min lam (posiIDIter Δ_m isStop m_init k)))
                ⇑(augSnd (optSolTrunc H D ρ a_min lam (posiIDIter Δ_m isStop m_init k))) ∈
              intPosSet) := by
  rcases kernelDominated_iff.mp hKDom with ⟨_, _, ρ_d, hρ_d, hρd_lt, _⟩
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  intro isStop
  have hthresh : ∀ m : ℕ, isStop m ↔ mStar H D ρ a_min lam ≤ m := fun m ↦ by
    dsimp [isStop]
    rw [isPosiIDStopping_iff,
      ← optSolTrunc_eq_optSolInf_iff_synthesizedImpulse_nonneg D hρ.le ha_min.le hlam hDom hFin m,
      optSolTrunc_eq_optSolInf_iff_mStar_le hKH D ha_min hlam hDom hFin hKDom m]
  refine ⟨⟨(mStar H D ρ a_min lam - m_init) / Δ_m + 1, le_rfl,
    posiIDIter_stop_at_bound hΔ hthresh m_init⟩, fun k hstop ↦ ?_⟩
  set m_k := posiIDIter Δ_m isStop m_init k
  have hmStar : mStar H D ρ a_min lam ≤ m_k := (hthresh m_k).mp hstop
  refine ⟨fun j hkj ↦ posiIDIter_eq_of_stop hstop hkj,
    (optSolTrunc_eq_optSolInf_iff_mStar_le hKH D ha_min hlam hDom hFin hKDom m_k).mpr hmStar,
    fun hK_fhr ↦ (thm_rank_Hankel hKH hK_fhr D hρ ha_min hlam hDom hFin hKDom).2 m_k hmStar,
    fun hK_fhr hρ1 ↦
      (thm_rank_Hankel_synthesized_intPos hKH hK_fhr D hρ hρ1 ha_min hlam hDom hFin hKDom
        hmStar).2⟩

/-- For uniform consecutive sampling $\mathscr{T} = \{0, \dots, n_{\mathscr{D}} - 1\}$ with
$n_{\mathscr{D}} > 0$ and $\underline{t} \le 0$, the initial horizon `algInitHorizon t t_min`
reduces to $n_{\mathscr{D}} - \underline{t}$. -/
theorem algInitHorizon_at_rest {n_D : ℕ} (hn_D : 0 < n_D) {t : Fin n_D → ℤ}
    (ht : ∀ i : Fin n_D, t i = (i.1 : ℤ)) {t_min : ℤ} (ht_min : t_min ≤ 0) :
    algInitHorizon t t_min = ((n_D : ℤ) - t_min).toNat := by
  have hlast := ht ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩
  simp only at hlast
  have ht_le : t_min ≤ t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩ := by omega
  rw [algInitHorizon_eq_succ_toNat hn_D t ht_le, hlast]
  omega

private lemma stop_zero_and_const_of_mStar_le {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ} (D : IdentificationData n_D) {ρ a_min lam : ℝ}
    (ha_min : 0 < a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ)
    (hFin : FiniteInputPast D.u) (hKDom : KernelDominated K ρ) (Δ_m m_init : ℕ)
    (hmle : mStar H D ρ a_min lam ≤ m_init) :
    let isStop : ℕ → Prop := fun m ↦
      IsPosiIDStopping
        (synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
          ⇑(augSnd (optSolTrunc H D ρ a_min lam m)))
    isStop (posiIDIter Δ_m isStop m_init 0) ∧
      ∀ k : ℕ, posiIDIter Δ_m isStop m_init k = m_init := by
  rcases kernelDominated_iff.mp hKDom with ⟨_, _, ρ_d, hρ_d, hρd_lt, _⟩
  have hρ : 0 < ρ := lt_trans hρ_d hρd_lt
  intro isStop
  have heq := (optSolTrunc_eq_optSolInf_iff_mStar_le hKH D ha_min hlam hDom hFin hKDom _).mpr hmle
  have hstop0 : isStop (posiIDIter Δ_m isStop m_init 0) := by
    rw [posiIDIter_zero]
    dsimp [isStop]
    rw [isPosiIDStopping_iff]
    exact (optSolTrunc_eq_optSolInf_iff_synthesizedImpulse_nonneg D hρ.le ha_min.le hlam hDom
      hFin _).mp heq
  exact ⟨hstop0, fun k ↦ (posiIDIter_eq_of_stop hstop0 (Nat.zero_le k)).trans
    (posiIDIter_zero _ _ _)⟩

/-- Single-iteration termination for TC and DC kernels: when initialized at `algInitHorizon D.t
t_min`, the iterative algorithm satisfies `IsPosiIDStopping` immediately at iteration $k = 0$ and
remains stationary at `algInitHorizon D.t t_min` for all $k \in \mathbb{N}$. -/
theorem alg_posiID_single_step_tc_dc {n_D : ℕ} (hn_D : 0 < n_D) (D : IdentificationData n_D)
    {t_min : ℤ} (hu : VanishesBefore D.u t_min)
    (ht_max : ∀ i : Fin n_D, D.t i ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩)
    (ht_min : t_min ≤ D.t ⟨n_D - 1, Nat.sub_lt hn_D zero_lt_one⟩) {ρ a_min lam : ℝ}
    (ha_min : 0 < a_min) (hlam : 0 < lam) (hDom : DomPoleExciting D ρ) (Δ_m : ℕ) :
    (∀ (β : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H ℕ ℝ], 0 ≤ β → β < 1 → RKHS.IsSeqRKHS (RKHS.tcKernel β) H →
        KernelDominated (RKHS.tcKernel β) ρ →
        let isStop : ℕ → Prop := fun m ↦
          IsPosiIDStopping
            (synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
              ⇑(augSnd (optSolTrunc H D ρ a_min lam m)))
        isStop (posiIDIter Δ_m isStop (algInitHorizon D.t t_min) 0) ∧
          ∀ k : ℕ, posiIDIter Δ_m isStop (algInitHorizon D.t t_min) k =
            algInitHorizon D.t t_min) ∧
      ∀ (β γ : ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [RKHS ℝ H ℕ ℝ], 0 ≤ β → |γ| ≤ 1 → RKHS.IsSeqRKHS (RKHS.dcKernel β γ) H →
        KernelDominated (RKHS.dcKernel β γ) ρ →
        let isStop : ℕ → Prop := fun m ↦
          IsPosiIDStopping
            (synthesizedImpulse ρ (augFst (optSolTrunc H D ρ a_min lam m))
              ⇑(augSnd (optSolTrunc H D ρ a_min lam m)))
        isStop (posiIDIter Δ_m isStop (algInitHorizon D.t t_min) 0) ∧
          ∀ k : ℕ, posiIDIter Δ_m isStop (algInitHorizon D.t t_min) k =
            algInitHorizon D.t t_min := by
  have hFin : FiniteInputPast D.u := (finiteInputPast_def D.u).mpr ⟨t_min, hu⟩
  exact ⟨fun _ _ _ _ _ _ hβ0 hβ1 hKH hKDom ↦
      stop_zero_and_const_of_mStar_le hKH D ha_min hlam hDom hFin hKDom Δ_m _
        (mStar_le_algInitHorizon_tcKernel hβ0 hβ1 hKH hn_D D hu ht_max ht_min ha_min hlam hDom
          hKDom),
    fun _ _ _ _ _ _ _ hβ0 hγ hKH hKDom ↦
      stop_zero_and_const_of_mStar_le hKH D ha_min hlam hDom hFin hKDom Δ_m _
        (mStar_le_algInitHorizon_dcKernel hβ0 hγ hKH hn_D D hu ht_max ht_min ha_min hlam hDom
          hKDom)⟩

/-- Nonnegativity of the cross-validation mean squared prediction error `validationMetric` for
every validation index subset $\mathcal{I}_{\mathrm{V}}$. -/
theorem validationMetric_nonneg {n_D : ℕ} (D : IdentificationData n_D) (I_V : Finset (Fin n_D))
    (ρ a : ℝ) (h : ℕ → ℝ) :
    0 ≤ validationMetric D I_V ρ a h := by
  rw [validationMetric_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On any nonempty validation set $\mathcal{I}_{\mathrm{V}}$, the cross-validation metric vanishes
if and only if the synthesized model reproduces every validation output exactly. -/
theorem validationMetric_eq_zero_iff {n_D : ℕ} (D : IdentificationData n_D)
    {I_V : Finset (Fin n_D)} (hIV : I_V.Nonempty) (ρ a : ℝ) (h : ℕ → ℝ) :
    validationMetric D I_V ρ a h = 0 ↔
      ∀ i ∈ I_V, D.y i =
        a * PositiveSystem.causalReadoutSeq D.u (D.t i) (geomMode ρ) +
          PositiveSystem.causalReadoutSeq D.u (D.t i) h := by
  rw [validationMetric_def]
  have hcard_pos : 0 < (I_V.card : ℝ) := Nat.cast_pos.mpr hIV.card_pos
  have hinv_ne : ((I_V.card : ℝ))⁻¹ ≠ 0 := inv_ne_zero hcard_pos.ne'
  rw [mul_eq_zero, or_iff_right hinv_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall₂_congr fun i _ ↦ ?_
  rw [sq_eq_zero_iff]
  constructor <;> intro heq <;> linarith

/-- Joint intended-domain non-vacuity witness on the concrete sequence RKHS of `tcKernel (1 / 4)`
with dominant pole $\rho = 3 / 4$ (and subdominant decay $\rho_{\mathrm{d}} = 1 / 2$), unit impulse
input $u$, and two output samples $y = [1, 3 / 4]^\top$: all hypotheses of `thm_rep_posi_id`,
`thm_rank_Hankel`, `thm_mstar_TC`, and `alg_posiID_terminates` hold simultaneously, and the
single-step horizon $m_{\mathrm{init}} = 2$ immediately produces an internally positive impulse
response in `intPosSet`. -/
theorem posiID_joint_nonvacuity :
    let K := RKHS.tcKernel (1 / 4 : ℝ)
    let hM : RKHS.IsMercerKernel K := RKHS.isMercerKernel_tcKernel (by norm_num) (by norm_num)
    let H := RKHS.SeqRKHS K hM.posSemidef
    let D : IdentificationData 2 :=
      { u := fun k : ℤ ↦ if k = 0 then 1 else 0
        t := ![0, 1]
        y := ![1, 3 / 4] }
    RKHS.IsSeqRKHS K H ∧
      RKHS.IsFiniteHankelRankKernel K ∧
      RKHS.IsStableKernel K ∧
      VanishesBefore D.u 0 ∧
      FiniteInputPast D.u ∧
      DomPoleExciting D (3 / 4) ∧
      KernelDominated K (3 / 4) ∧
      algInitHorizon D.t 0 = 2 ∧
      mStar H D (3 / 4) (1 / 10) 1 ≤ 2 ∧
      synthesizedImpulse (3 / 4) (augFst (optSolTrunc H D (3 / 4) (1 / 10) 1 2))
        ⇑(augSnd (optSolTrunc H D (3 / 4) (1 / 10) 1 2)) ∈ intPosSet := by
  intro K hM H D
  have hKH : RKHS.IsSeqRKHS K H := RKHS.isSeqRKHS_seqRKHS hM.posSemidef
  have hK_fhr : RKHS.IsFiniteHankelRankKernel K :=
    RKHS.isFiniteHankelRankKernel_tcKernel (by norm_num) (by norm_num)
  have hK_stab : RKHS.IsStableKernel K :=
    RKHS.isStableKernel_tcKernel (by norm_num) (by norm_num)
  have hu : VanishesBefore D.u 0 := by
    rw [vanishesBefore_iff]
    refine ⟨le_rfl, fun t ht ↦ ?_⟩
    dsimp [D]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)
  have hFin : FiniteInputPast D.u := (finiteInputPast_def D.u).mpr ⟨0, hu⟩
  have hDom : DomPoleExciting D (3 / 4) := by
    rw [domPoleExciting_iff]
    refine ⟨0, ?_⟩
    have ht0 : D.t 0 = (0 : ℕ) := rfl
    rw [ht0, PositiveSystem.causalReadoutSeq_nat_eq_sum (vanishesBefore_iff.mp hu).2 0]
    simp [D, geomMode_apply]
  have hKDom : KernelDominated K (3 / 4) := by
    rw [kernelDominated_iff]
    refine ⟨1, by norm_num, 1 / 2, by norm_num, by norm_num, fun t ↦ ?_⟩
    dsimp [K]
    rw [RKHS.tcKernel_self, abs_of_nonneg (pow_nonneg (by norm_num) t), one_mul, pow_mul]
    norm_num
  have ht_max : ∀ i : Fin 2, D.t i ≤ D.t ⟨1, by decide⟩ := by
    rw [Fin.forall_fin_two]
    decide
  have ht_min : (0 : ℤ) ≤ D.t ⟨1, by decide⟩ := by decide
  have hinit : algInitHorizon D.t 0 = 2 := by
    rw [algInitHorizon_def]
    decide
  have hmStar : mStar H D (3 / 4) (1 / 10) 1 ≤ 2 := by
    calc
      mStar H D (3 / 4) (1 / 10) 1 ≤ algInitHorizon D.t 0 :=
        mStar_le_algInitHorizon_tcKernel (by norm_num) (by norm_num) hKH (by decide) D hu ht_max
          ht_min (by norm_num) (by norm_num) hDom hKDom
      _ = 2 := hinit
  have hintPos :
      synthesizedImpulse (3 / 4) (augFst (optSolTrunc H D (3 / 4) (1 / 10) 1 2))
        ⇑(augSnd (optSolTrunc H D (3 / 4) (1 / 10) 1 2)) ∈ intPosSet :=
    (thm_rank_Hankel_synthesized_intPos hKH hK_fhr D (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hDom hFin hKDom hmStar).2
  exact ⟨hKH, hK_fhr, hK_stab, hu, hFin, hDom, hKDom, hinit, hmStar, hintPos⟩

/-- Strictness witness for the relaxed TC diagonal condition: `tcKernel (1 / 4)` with dominant pole
$\rho = 1 / 2$ violates `KernelDominated (tcKernel (1 / 4)) (1 / 2)` (since $1 / 4 = \rho^2$), yet
satisfies $|\mathbb{k}_{\mathrm{TC}}(t, t)| \le (1 / 3)^t$ with $1 / 3 < 1 / 2$ so that
`mStar_le_algInitHorizon_tcKernel_of_diag_le` still applies. -/
theorem tcKernel_quarter_half_strict_remark_witness :
    ¬ KernelDominated (RKHS.tcKernel (1 / 4 : ℝ)) (1 / 2) ∧
      ∀ t : ℕ, |RKHS.tcKernel (1 / 4 : ℝ) t t| ≤ (1 / 3 : ℝ) ^ t := by
  refine ⟨fun hKDom ↦ ?_, fun t ↦ ?_⟩
  · rcases kernelDominated_iff.mp hKDom with ⟨C, _, ρ_d, hρ_d, hρd_lt, hdom⟩
    have hle := base_le_sq_of_pow_le_mul_pow_two (by norm_num : (0 : ℝ) ≤ 1 / 4) hρ_d fun t ↦ by
      simpa [RKHS.tcKernel_self] using hdom t
    nlinarith
  · rw [RKHS.tcKernel_self, abs_of_nonneg (pow_nonneg (by norm_num) t)]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) t

end Papers.arxiv_2111_00407
