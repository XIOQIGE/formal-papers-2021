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

public import Papers.arxiv_2111_00407.RepresenterBridge

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Zero-Spectral-Radius Positive System Identification

Complete formalization of Section 7.3 (zero spectral radius side-information) of M. Khosravi and
R. S. Smith, *Regularized Identification with Internal Positivity Side-Information*,
`arXiv:2111.00407v1`, proved under standard Lean axioms.

## Main declarations

- **Zero spectral radius and finite-support internal positivity**:
  `zsr_minimal_nilpotent_iff_eventually_zero`, `zsr_eventually_zero_iff_tendsto_div_all_pos`,
  `zsr_generatingSeries_eq_polynomial`, `zsr_internallyPositive_iff`,
  `zsr_zeroSpectralRadius_characterization`.
- **Finitely supported kernels on $\{0, \dots, n_g - 1\}^2$**: `IsSupportedBefore`,
  `IsSupportedBefore.isFinitelySupportedKernel`, `IsSupportedBefore.isStableKernel`,
  `IsSupportedBefore.isFiniteHankelRankKernel`, `IsSupportedBefore.apply_eq_zero_of_ge`,
  `IsSupportedBefore.mem_intPosSet_iff`.
- **RKHS objective, finite-dimensional convex QP, and representer equivalence**:
  `zsrObjective`, `zsrFeasibleSet`, `J_ZSR`, `zsrReconstructSeq`, `zsrReconstructSeqVerbatim`,
  `zsrQPObjective`, `IsZSRQPFeasible`, `zsr_zero_horizon_unique_zero`, `zsr_rep_posi_id`,
  `zsr_joint_nonvacuity`.

## Source correspondence

Anchored to `sec_007_Extentions.tex` (`arXiv:2111.00407v1`,
lines 337--390):
- Zero spectral radius finite-support and nonnegativity characterization (lines 338--342):
  `zsr_minimal_nilpotent_iff_eventually_zero`, `zsr_eventually_zero_iff_tendsto_div_all_pos`,
  `zsr_generatingSeries_eq_polynomial`, `zsr_internallyPositive_iff`,
  `zsr_zeroSpectralRadius_characterization`.
- Regularized identification problem `\label{eqn:opt_h_ZSR}`, parametric impulse response
  `\label{eqn:g_rep}`, and convex quadratic program `\label{eqn:min_x_ZSR}` (lines 343--390):
  `IsSupportedBefore`, `zsrObjective`, `zsrFeasibleSet`, `J_ZSR`, `zsrReconstructSeq`,
  `zsrReconstructSeqVerbatim`, `zsrQPObjective`, `IsZSRQPFeasible`, `zsr_rep_posi_id`,
  `zsr_joint_nonvacuity`.

## Formalization notes

In Eq. (102) (`sec_007_Extentions.tex`, line 360), the first summation upper index is
printed as $n_{\mathscr{D}}$ rather than $n_{\mathscr{D}} - 1$, whereas the dataset has sample
indices $i = 0, \dots, n_{\mathscr{D}} - 1$ and
$x = [x_0, \dots, x_{n_{\mathscr{D}} + n_g - 1}]^\top$.
Both the repaired formula `zsrReconstructSeq` and the verbatim formula `zsrReconstructSeqVerbatim`
are formalized here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Zero Spectral Radius and Finite-Support Internal Positivity -/

/-- A minimal state-space realization has nilpotent transition matrix (spectral radius zero) if and
only if its impulse response vanishes eventually (belongs to $c_{00}$). -/
theorem zsr_minimal_nilpotent_iff_eventually_zero {n : ℕ}
    (S : PositiveSystem.LinearStateSpace n) (hmin : PositiveSystem.IsMinimal S) :
    IsNilpotent S.A ↔ ∃ n_g : ℕ, ∀ t ≥ n_g, S.impulseResponse t = 0 :=
  (PositiveSystem.eventually_zero_iff_isNilpotent_minimal S hmin).symm

/-- A finite-Hankel-rank impulse response $g$ satisfies $\lim_{t \to \infty} \rho^{-t} g_t = 0$ for
every $\rho > 0$ (spectral radius $r(G) = 0$) if and only if $g$ is finitely supported. -/
theorem zsr_eventually_zero_iff_tendsto_div_all_pos {g : ℕ → ℝ}
    (hg : PositiveSystem.HasFiniteHankelRank g) :
    (∃ n_g : ℕ, ∀ t ≥ n_g, g t = 0) ↔
      ∀ ρ : ℝ, 0 < ρ → Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds 0) :=
  PositiveSystem.eventually_zero_iff_tendsto_div_all_pos_of_hasFiniteHankelRank hg

/-- When $g_t = 0$ for all $t \ge n_g$, the generating series of $g$ equals the finite polynomial
$\sum_{t=0}^{n_g - 1} g_t X^t$. -/
theorem zsr_generatingSeries_eq_polynomial {g : ℕ → ℝ} {n_g : ℕ} (hg : ∀ t ≥ n_g, g t = 0) :
    PositiveSystem.generatingSeries g =
      ((∑ t ∈ Finset.range n_g, Polynomial.C (g t) * Polynomial.X ^ t : Polynomial ℝ) :
        PowerSeries ℝ) := by
  ext t
  rw [PositiveSystem.coeff_generatingSeries, Polynomial.coeff_coe, ← Polynomial.lcoeff_apply,
    map_sum]
  simp only [Polynomial.lcoeff_apply]
  rcases lt_or_ge t n_g with ht | ht
  · rw [Finset.sum_eq_single t]
    · simp
    · intro k _ hkt
      have htk : t ≠ k := hkt.symm
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, htk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr ht) hmem
  · rw [hg t ht, Finset.sum_eq_zero]
    intro k hk
    have htk : t ≠ k := by
      have hk_lt := Finset.mem_range.mp hk
      omega
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, htk]

/-- Any impulse response $g$ supported on $\{0, \dots, n_g - 1\}$ ($g_t = 0$ for all $t \ge n_g$) is
internally positive if and only if $g_t \ge 0$ for all $0 \le t < n_g$. -/
theorem zsr_internallyPositive_iff {g : ℕ → ℝ} {n_g : ℕ} (hg : ∀ t ≥ n_g, g t = 0) :
    g ∈ intPosSet ↔ ∀ t < n_g, 0 ≤ g t := by
  rw [mem_intPosSet_iff,
    PositiveSystem.isInternallyPositive_iff_nonneg_of_eventually_zero ⟨n_g, hg⟩]
  constructor
  · intro h t _
    exact h t
  · intro h t
    rcases lt_or_ge t n_g with ht | ht
    · exact h t ht
    · rw [hg t ht]

/-- Complete zero-spectral-radius positive realization characterization: if $g$ has finite Hankel
rank and $\lim_{t \to \infty} \rho^{-t} g_t = 0$ for all $\rho > 0$, then $g$ has finite support
$\{0, \dots, n_g - 1\}$ and $g \in \mathscr{P} \iff \forall t < n_g, g_t \ge 0$. -/
theorem zsr_zeroSpectralRadius_characterization {g : ℕ → ℝ}
    (hg_fhr : PositiveSystem.HasFiniteHankelRank g)
    (hg_r0 : ∀ ρ : ℝ, 0 < ρ → Filter.Tendsto (fun t : ℕ ↦ g t / ρ ^ t) Filter.atTop (nhds 0)) :
    ∃ n_g : ℕ, (∀ t ≥ n_g, g t = 0) ∧ (g ∈ intPosSet ↔ ∀ t < n_g, 0 ≤ g t) := by
  obtain ⟨n_g, hn_g⟩ := (zsr_eventually_zero_iff_tendsto_div_all_pos hg_fhr).mpr hg_r0
  exact ⟨n_g, hn_g, zsr_internallyPositive_iff hn_g⟩

/-! ### 2. Kernel Support Before $n_g$ and ZSR RKHS Formulation -/

/-- Predicate asserting that the sequence kernel $K$ vanishes outside $\{0, \dots, n_g - 1\}^2$,
i.e., $K(s, t) = 0$ whenever $s \ge n_g$ or $t \ge n_g$. -/
def IsSupportedBefore (K : ℕ → ℕ → ℝ) (n_g : ℕ) : Prop :=
  ∀ s t : ℕ, n_g ≤ s ∨ n_g ≤ t → K s t = 0

theorem isSupportedBefore_def (K : ℕ → ℕ → ℝ) (n_g : ℕ) :
    IsSupportedBefore K n_g = (∀ s t : ℕ, n_g ≤ s ∨ n_g ≤ t → K s t = 0) := by rfl

@[simp]
lemma isSupportedBefore_iff {K : ℕ → ℕ → ℝ} {n_g : ℕ} :
    IsSupportedBefore K n_g ↔ ∀ s t : ℕ, n_g ≤ s ∨ n_g ≤ t → K s t = 0 := by rfl

/-- Any kernel satisfying `IsSupportedBefore K n_g` is finitely supported. -/
theorem IsSupportedBefore.isFinitelySupportedKernel {K : ℕ → ℕ → ℝ} {n_g : ℕ}
    (hK : IsSupportedBefore K n_g) : RKHS.IsFinitelySupportedKernel K := by
  rw [RKHS.isFinitelySupportedKernel_def]
  exact ⟨n_g, hK⟩

/-- Any kernel satisfying `IsSupportedBefore K n_g` is BIBO/$\ell^1$-stable. -/
theorem IsSupportedBefore.isStableKernel {K : ℕ → ℕ → ℝ} {n_g : ℕ}
    (hK : IsSupportedBefore K n_g) : RKHS.IsStableKernel K :=
  RKHS.isStableKernel_of_isFinitelySupported hK.isFinitelySupportedKernel

/-- Any Mercer kernel satisfying `IsSupportedBefore K n_g` has finite Hankel rank. -/
theorem IsSupportedBefore.isFiniteHankelRankKernel {K : ℕ → ℕ → ℝ} {n_g : ℕ}
    (hM : RKHS.IsMercerKernel K) (hK : IsSupportedBefore K n_g) :
    RKHS.IsFiniteHankelRankKernel K :=
  RKHS.isFiniteHankelRankKernel_of_isFinitelySupported hM hK.isFinitelySupportedKernel

/-- Under `IsSupportedBefore K n_g`, every kernel section $\mathbb{k}_t \in H$ with $t \ge n_g$ is
the zero vector in $H$. -/
theorem IsSupportedBefore.seqKerFun_eq_zero_of_ge {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_g : ℕ} (hK : IsSupportedBefore K n_g) {t : ℕ}
    (ht : n_g ≤ t) : RKHS.seqKerFun H t = 0 := by
  have hsq : ‖RKHS.seqKerFun H t‖ ^ 2 = 0 := by
    rw [RKHS.norm_sq_seqKerFun hKH t]
    exact hK t t (Or.inl ht)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Under `IsSupportedBefore K n_g`, every function $g \in H$ satisfies $g_t = 0$ for all
$t \ge n_g$. -/
theorem IsSupportedBefore.apply_eq_zero_of_ge {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_g : ℕ} (hK : IsSupportedBefore K n_g) (g : H) {t : ℕ}
    (ht : n_g ≤ t) : g t = 0 := by
  rw [← RKHS.inner_seqKerFun g t, hK.seqKerFun_eq_zero_of_ge hKH ht, inner_zero_right]

/-- Under `IsSupportedBefore K n_g`, an element $g \in H$ is internally positive if and only if
$g_t \ge 0$ for all $0 \le t < n_g$. -/
theorem IsSupportedBefore.mem_intPosSet_iff {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_g : ℕ} (hK : IsSupportedBefore K n_g) (g : H) :
    (g : ℕ → ℝ) ∈ intPosSet ↔ ∀ t < n_g, 0 ≤ g t :=
  zsr_internallyPositive_iff fun _ ht ↦ hK.apply_eq_zero_of_ge hKH g ht

/-- Regularized least-squares cost $\sum_{i=0}^{n_{\mathscr{D}} - 1} (y_{t_i} - L_{t_i}^u(g))^2 +
\lambda \|g\|_H^2$ for zero-spectral-radius identification. -/
noncomputable def zsrObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (lam : ℝ) (g : H) : ℝ :=
  (∑ i : Fin n_D, (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) g) ^ 2) +
    lam * ‖g‖ ^ 2

theorem zsrObjective_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (lam : ℝ) (g : H) :
    zsrObjective D lam g =
      (∑ i : Fin n_D, (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) g) ^ 2) +
        lam * ‖g‖ ^ 2 := by rfl

@[simp]
lemma zsrObjective_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (lam : ℝ) (g : H) :
    zsrObjective D lam g =
      (∑ i : Fin n_D, (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) g) ^ 2) +
        lam * ‖g‖ ^ 2 := by rfl

/-- Finite nonnegativity cone $\{g \in H \mid \forall t < n_g, g_t \ge 0\}$ for zero-spectral-radius
identification. -/
def zsrFeasibleSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    (n_g : ℕ) : Set H :=
  {g : H | ∀ t < n_g, 0 ≤ g t}

theorem zsrFeasibleSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] (n_g : ℕ) :
    zsrFeasibleSet (H := H) n_g = {g : H | ∀ t < n_g, 0 ≤ g t} := by rfl

@[simp]
lemma mem_zsrFeasibleSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_g : ℕ} {g : H} :
    g ∈ zsrFeasibleSet n_g ↔ ∀ t < n_g, 0 ≤ g t := by rfl

/-- Extended-real objective $J_{\mathrm{ZSR}}(g) = \mathrm{zsrObjective}(g) +
\delta_{\{g \mid \forall t < n_g,\, g_t \ge 0\}}(g)$ for zero-spectral-radius identification. -/
noncomputable def J_ZSR {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (lam : ℝ) (n_g : ℕ)
    (g : H) : WithTop ℝ :=
  (zsrObjective D lam g : WithTop ℝ) + indicatorWithTop (zsrFeasibleSet n_g) g

theorem J_ZSR_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H ℕ ℝ]
    {n_D : ℕ} (D : IdentificationData n_D) (lam : ℝ) (n_g : ℕ) (g : H) :
    J_ZSR D lam n_g g =
      (zsrObjective D lam g : WithTop ℝ) + indicatorWithTop (zsrFeasibleSet n_g) g := by rfl

/-- Equivalence between unconstrained minimization of `J_ZSR` and constrained minimization of
`zsrObjective` over `zsrFeasibleSet n_g`. -/
theorem isMinOn_J_ZSR_univ_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) (lam : ℝ) (n_g : ℕ) {g : H}
    (hg : g ∈ zsrFeasibleSet n_g) :
    IsMinOn (J_ZSR D lam n_g) Set.univ g ↔
      IsMinOn (zsrObjective D lam) (zsrFeasibleSet n_g) g := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin w hw
    have h := hmin w (Set.mem_univ w)
    rwa [J_ZSR_def, J_ZSR_def, indicatorWithTop_of_mem hg, indicatorWithTop_of_mem hw,
      add_zero, add_zero, WithTop.coe_le_coe] at h
  · intro hmin w _
    by_cases hw : w ∈ zsrFeasibleSet n_g
    · rw [J_ZSR_def, J_ZSR_def, indicatorWithTop_of_mem hg, indicatorWithTop_of_mem hw,
        add_zero, add_zero, WithTop.coe_le_coe]
      exact hmin w hw
    · simp [J_ZSR_def, hw]

/-! ### 3. Finite-Dimensional ZSR Quadratic Program and Representer Theorem -/

/-- Repaired parametric ZSR impulse response sequence
$g_t = \sum_{i=0}^{n_{\mathscr{D}} - 1} x_i L_{t_i}^u(\mathbb{k}_t) +
\sum_{s=0}^{n_g - 1} x_{n_{\mathscr{D}} + s} \mathbb{k}_s(t)$ for $n_g \ge 1$ (where
`(n_g - 1) + 1 = n_g`). -/
noncomputable def zsrReconstructSeq {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (n_g : ℕ) (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) (t : ℕ) : ℝ :=
  reconstructSeq K D (n_g - 1) x t

theorem zsrReconstructSeq_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (n_g : ℕ) (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) (t : ℕ) :
    zsrReconstructSeq K D n_g x t = reconstructSeq K D (n_g - 1) x t := by rfl

@[simp]
lemma zsrReconstructSeq_apply {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (n_g : ℕ) (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) (t : ℕ) :
    zsrReconstructSeq K D n_g x t =
      (∑ i : Fin n_D,
          x (Fin.castAdd ((n_g - 1) + 1) i) * PositiveSystem.causalReadoutSeq D.u (D.t i)
            (RKHS.kernelSection K t)) +
        ∑ s : Fin ((n_g - 1) + 1), x (Fin.natAdd n_D s) * K s.1 t := by
  rw [zsrReconstructSeq_def, reconstructSeq_apply]

/-- Verbatim upper-index-$n_{\mathscr{D}}$ ZSR reconstruction formula
$\sum_{i=0}^{n_{\mathscr{D}}} x_i L_{t_i}^u(\mathbb{k}_t) +
\sum_{s=0}^{n_g - 1} x_{n_{\mathscr{D}} + s} \mathbb{k}_s(t)$ on an extended sampling schedule
`tExt : Fin (n_D + 1) → ℤ`, retained for errata analysis. -/
noncomputable def zsrReconstructSeqVerbatim {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ)
    (tExt : Fin (n_D + 1) → ℤ) (n_g : ℕ) (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) (t : ℕ) : ℝ :=
  reconstructSeqVerbatim K u tExt (n_g - 1) x t

theorem zsrReconstructSeqVerbatim_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ)
    (tExt : Fin (n_D + 1) → ℤ) (n_g : ℕ) (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) (t : ℕ) :
    zsrReconstructSeqVerbatim K u tExt n_g x t =
      reconstructSeqVerbatim K u tExt (n_g - 1) x t := by rfl

@[simp]
lemma zsrReconstructSeqVerbatim_apply {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ)
    (tExt : Fin (n_D + 1) → ℤ) (n_g : ℕ) (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) (t : ℕ) :
    zsrReconstructSeqVerbatim K u tExt n_g x t =
      (∑ i : Fin (n_D + 1),
          x (Fin.castLE (by omega) i) * PositiveSystem.causalReadoutSeq u (tExt i)
            (RKHS.kernelSection K t)) +
        ∑ s : Fin ((n_g - 1) + 1), x (Fin.natAdd n_D s) * K s.1 t := by
  rw [zsrReconstructSeqVerbatim_def, reconstructSeqVerbatim_def]

/-- Objective $\|y - [O\ L] x\|_2^2 + \lambda x^\top \begin{bmatrix} O & L \\ L^\top & K
\end{bmatrix} x$ of the finite-dimensional ZSR convex quadratic program for $n_g \ge 1$. -/
noncomputable def zsrQPObjective {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (lam : ℝ) (n_g : ℕ) (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) : ℝ :=
  (∑ i : Fin n_D, (vecY D i - (qpPredMatrix K D.u D.t (n_g - 1) *ᵥ x) i) ^ 2) +
    lam * dotProduct x (qpGramMatrix K D.u D.t (n_g - 1) *ᵥ x)

theorem zsrQPObjective_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (lam : ℝ) (n_g : ℕ) (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) :
    zsrQPObjective K D lam n_g x =
      (∑ i : Fin n_D, (vecY D i - (qpPredMatrix K D.u D.t (n_g - 1) *ᵥ x) i) ^ 2) +
        lam * dotProduct x (qpGramMatrix K D.u D.t (n_g - 1) *ᵥ x) := by rfl

@[simp]
lemma zsrQPObjective_apply {n_D : ℕ} (K : ℕ → ℕ → ℝ) (D : IdentificationData n_D)
    (lam : ℝ) (n_g : ℕ) (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) :
    zsrQPObjective K D lam n_g x =
      (∑ i : Fin n_D, (vecY D i - (qpPredMatrix K D.u D.t (n_g - 1) *ᵥ x) i) ^ 2) +
        lam * dotProduct x (qpGramMatrix K D.u D.t (n_g - 1) *ᵥ x) := by rfl

/-- Feasibility predicate $[L^\top\ K] x \ge 0$ of the finite-dimensional ZSR convex quadratic
program for $n_g \ge 1$. -/
def IsZSRQPFeasible {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (n_g : ℕ)
    (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) : Prop :=
  ∀ s : Fin ((n_g - 1) + 1), 0 ≤ (qpPosMatrix K u t (n_g - 1) *ᵥ x) s

theorem isZSRQPFeasible_def {n_D : ℕ} (K : ℕ → ℕ → ℝ) (u : ℤ → ℝ) (t : Fin n_D → ℤ) (n_g : ℕ)
    (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) :
    IsZSRQPFeasible K u t n_g x =
      (∀ s : Fin ((n_g - 1) + 1), 0 ≤ (qpPosMatrix K u t (n_g - 1) *ᵥ x) s) := by rfl

@[simp]
lemma isZSRQPFeasible_iff {n_D : ℕ} {K : ℕ → ℕ → ℝ} {u : ℤ → ℝ} {t : Fin n_D → ℤ} {n_g : ℕ}
    {x : Fin (n_D + ((n_g - 1) + 1)) → ℝ} :
    IsZSRQPFeasible K u t n_g x ↔
      ∀ s : Fin ((n_g - 1) + 1), 0 ≤ (qpPosMatrix K u t (n_g - 1) *ᵥ x) s := by rfl

/-- Exact equality between `zsrQPObjective` at $x$ and `zsrObjective` at
`reconstructH H D t_min (n_g - 1) x`. -/
theorem zsrQPObjective_eq_zsrObjective_reconstructH {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) (lam : ℝ) (n_g : ℕ)
    (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) :
    zsrQPObjective K D lam n_g x =
      zsrObjective D lam (reconstructH H D t_min (n_g - 1) x) := by
  rw [zsrQPObjective_def, zsrObjective_def, ← reconstructH_norm_sq hKH D hu (n_g - 1) x]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reconstructH_causalReadout hKH D hu (n_g - 1) x i, vecY_apply]

/-- For $n_g \ge 1$, finite-dimensional ZSR QP feasibility at $x$ is equivalent to membership of
`reconstructH H D t_min (n_g - 1) x` in `zsrFeasibleSet n_g`. -/
theorem isZSRQPFeasible_iff_zsrFeasibleSet_reconstructH {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ} (D : IdentificationData n_D) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) {n_g : ℕ} (hn_g : 0 < n_g)
    (x : Fin (n_D + ((n_g - 1) + 1)) → ℝ) :
    IsZSRQPFeasible K D.u D.t n_g x ↔
      reconstructH H D t_min (n_g - 1) x ∈ zsrFeasibleSet n_g := by
  rw [isZSRQPFeasible_iff, mem_zsrFeasibleSet_iff]
  constructor
  · intro hs t ht
    have hs_lt : t < (n_g - 1) + 1 := by omega
    have h := hs ⟨t, hs_lt⟩
    rwa [← reconstructH_eval_pos hKH D hu (n_g - 1) x ⟨t, hs_lt⟩] at h
  · intro ht s
    have hs_lt : s.1 < n_g := by omega
    rw [← reconstructH_eval_pos hKH D hu (n_g - 1) x s]
    exact ht s.1 hs_lt

/-- Degenerate $n_g = 0$ boundary case: when `IsSupportedBefore K 0`, every $g \in H$ equals $0$,
which uniquely minimizes `J_ZSR D lam 0` and belongs to `intPosSet`. -/
theorem zsr_zero_horizon_unique_zero {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D : ℕ} (D : IdentificationData n_D) (lam : ℝ)
    (hK : IsSupportedBefore K 0) :
    (∀ g : H, g = 0) ∧
      IsMinOn (J_ZSR D lam 0) Set.univ (0 : H) ∧
      ((0 : H) : ℕ → ℝ) ∈ intPosSet := by
  have hall : ∀ g : H, g = 0 := fun g ↦
    RKHS.ext fun t ↦
      (hK.apply_eq_zero_of_ge hKH g (Nat.zero_le t)).trans (congrFun RKHS.coe_zero t).symm
  refine ⟨hall, ?_, ?_⟩
  · rw [isMinOn_iff]
    intro g _
    rw [hall g]
  · rw [RKHS.coe_zero, mem_intPosSet_iff]
    exact PositiveSystem.IsInternallyPositive.zero

private lemma continuous_sum_finset_zsr {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x : X ↦ ∑ i ∈ (∅ : Finset ι), f i x) = fun _ : X ↦ (0 : ℝ) by ext; simp]
    exact continuous_const
  | insert a s ha ih =>
    rw [show (fun x : X ↦ ∑ i ∈ insert a s, f i x) = fun x : X ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inner_starProjection_eq_zsr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : Submodule ℝ H) [S.HasOrthogonalProjection]
    (u : H) {v : H} (hv : v ∈ S) :
    ⟪S.starProjection u, v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hsub : ⟪u - S.starProjection u, v⟫_ℝ = 0 := S.starProjection_inner_eq_zero u v hv
  rw [inner_sub_left, sub_eq_zero] at hsub
  exact hsub.symm

private lemma zsr_strict_midpoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D : ℕ} (D : IdentificationData n_D) {lam : ℝ}
    {t_min : ℤ} (hu : VanishesBefore D.u t_min) (hlam : 0 < lam) {g₁ g₂ : H}
    (hle : zsrObjective D lam g₁ ≤ zsrObjective D lam g₂)
    (hmid : zsrObjective D lam g₂ ≤
      zsrObjective D lam ((1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂)) :
    g₁ = g₂ := by
  have hread : ∀ i : Fin n_D,
      PositiveSystem.causalReadoutSeq D.u (D.t i) ((1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂ : H) =
        (1 / 2 : ℝ) * PositiveSystem.causalReadoutSeq D.u (D.t i) g₁ +
          (1 / 2 : ℝ) * PositiveSystem.causalReadoutSeq D.u (D.t i) g₂ := fun i ↦ by
    rw [← inner_representerPhi D hu _ i, ← inner_representerPhi D hu g₁ i,
      ← inner_representerPhi D hu g₂ i, inner_add_left, inner_smul_left, inner_smul_left]
    simp
  have hloss_le : (∑ i : Fin n_D,
        (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i)
          ((1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂ : H)) ^ 2) ≤
      (1 / 2 : ℝ) * (∑ i : Fin n_D,
          (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) g₁) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin n_D,
          (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) g₂) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hread i]
    have hsq : 0 ≤ (PositiveSystem.causalReadoutSeq D.u (D.t i) g₁ -
        PositiveSystem.causalReadoutSeq D.u (D.t i) g₂) ^ 2 := sq_nonneg _
    nlinarith
  have hnorm_mid := midpoint_norm_sq_H g₁ g₂
  rw [zsrObjective_def] at hle hmid
  rw [zsrObjective_def] at hle hmid
  have hdiff_sq : ‖g₁ - g₂‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖g₁ - g₂‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Zero-Spectral-Radius Representer and Positive Identification Theorem**: for $n_g \ge 1$,
$\lambda > 0$, a sequence RKHS $H$ of a kernel $K$ supported on $\{0, \dots, n_g - 1\}^2$, and an
input $u$ vanishing before $t_{\min} \le 0$:
1. `J_ZSR D lam n_g` admits a unique global minimizer $g^* \in H$;
2. there exists a parameter vector $x^* \in \mathbb{R}^{n_{\mathscr{D}} + n_g}$ solving the convex
   quadratic program `zsrQPObjective` over `IsZSRQPFeasible` such that
   $g^* = \mathrm{reconstructH}\;H\;D\;t_{\min}\;(n_g - 1)\;x^*$;
3. for every $t \in \mathbb{N}$ (and in particular $0 \le t \le n_g$),
   $g_t^* = \mathrm{zsrReconstructSeq}\;K\;D\;n_g\;x^*\;t$, with $g_t^* = 0$ for all $t \ge n_g$;
4. every minimizer $x'$ of the finite-dimensional QP reconstructs $g^*$, and $g^* \in \mathscr{P}$
   is internally positive. -/
theorem zsr_rep_posi_id {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D n_g : ℕ}
    (hn_g : 0 < n_g) {lam : ℝ} (hlam : 0 < lam) (hKH : RKHS.IsSeqRKHS K H)
    (hK : IsSupportedBefore K n_g) {D : IdentificationData n_D} {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) :
    ∃ (g_star : H) (x_star : Fin (n_D + ((n_g - 1) + 1)) → ℝ),
      g_star ∈ zsrFeasibleSet n_g ∧
      IsMinOn (J_ZSR D lam n_g) Set.univ g_star ∧
      (∀ g : H, IsMinOn (J_ZSR D lam n_g) Set.univ g → g = g_star) ∧
      g_star = reconstructH H D t_min (n_g - 1) x_star ∧
      (∀ t : ℕ, g_star t = zsrReconstructSeq K D n_g x_star t) ∧
      IsZSRQPFeasible K D.u D.t n_g x_star ∧
      IsMinOn (zsrQPObjective K D lam n_g) {x | IsZSRQPFeasible K D.u D.t n_g x} x_star ∧
      (∀ x' : Fin (n_D + ((n_g - 1) + 1)) → ℝ,
        IsZSRQPFeasible K D.u D.t n_g x' →
        IsMinOn (zsrQPObjective K D lam n_g) {x | IsZSRQPFeasible K D.u D.t n_g x} x' →
        reconstructH H D t_min (n_g - 1) x' = g_star) ∧
      (g_star : ℕ → ℝ) ∈ intPosSet ∧
      (∀ t ≥ n_g, g_star t = 0) := by
  let m : ℕ := n_g - 1
  let W : Submodule ℝ H := LinearMap.range (reconstructLinMap H D t_min m)
  have : FiniteDimensional ℝ W := Module.Finite.range (reconstructLinMap H D t_min m)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : ProperSpace W := inferInstance
  let objW : W → ℝ := fun w ↦ zsrObjective D lam (w : H)
  have hcont_objW : Continuous objW := by
    have heq : objW = fun w : W ↦
        (∑ i : Fin n_D, (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (w : H)) ^ 2) +
          lam * ‖(w : H)‖ ^ 2 := by
      ext w; exact zsrObjective_def D lam (w : H)
    rw [heq]
    refine (continuous_sum_finset_zsr Finset.univ _ fun i _ ↦ ?_).add
      (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2))
    exact (continuous_const.sub ((continuous_causalReadout_H D hu i).comp
      continuous_subtype_val)).pow 2
  let M₀ : ℝ := objW 0
  have h0_feas : (0 : H) ∈ zsrFeasibleSet n_g := fun t _ ↦ by simp
  let S_sub : Set W := {w | (w : H) ∈ zsrFeasibleSet n_g ∧ objW w ≤ M₀}
  have h0_mem : (0 : W) ∈ S_sub := ⟨h0_feas, le_rfl⟩
  have hS_closed : IsClosed S_sub := by
    have hS_eq : S_sub =
        (⋂ t ∈ Finset.range n_g, {w : W | 0 ≤ (w : H) t}) ∩ {w : W | objW w ≤ M₀} := by
      ext w
      simp only [S_sub, Set.mem_ofPred, mem_zsrFeasibleSet_iff, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_range]
    rw [hS_eq]
    refine IsClosed.inter ?_ (isClosed_le hcont_objW continuous_const)
    exact isClosed_biInter fun t _ ↦
      isClosed_le continuous_const ((continuous_eval_H t).comp continuous_subtype_val)
  have hS_bdd : Bornology.IsBounded S_sub := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : W)]
    refine ⟨Real.sqrt ((|M₀| + 1) / lam), fun w ⟨_, hw_obj⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM_lt : zsrObjective D lam (w : H) ≤ |M₀| + 1 :=
      hw_obj.trans (by linarith [le_abs_self M₀])
    rw [zsrObjective_def] at hM_lt
    have hloss_nn : 0 ≤ ∑ i : Fin n_D,
        (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (w : H)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hw_sq : ‖(w : H)‖ ^ 2 ≤ (|M₀| + 1) / lam := by
      rw [le_div_iff₀ hlam]
      nlinarith
    exact Real.le_sqrt_of_sq_le hw_sq
  have hS_compact : IsCompact S_sub :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  obtain ⟨w_star, hw_star_mem, hw_star_min⟩ :=
    hS_compact.exists_isMinOn ⟨0, h0_mem⟩ hcont_objW.continuousOn
  obtain ⟨x_star, hx_star⟩ := w_star.2
  let g_star : H := w_star.1
  have hx_eq : g_star = reconstructH H D t_min m x_star := by
    change (w_star : H) = reconstructH H D t_min m x_star
    rw [← hx_star, reconstructLinMap_apply]
  have hg_feas : g_star ∈ zsrFeasibleSet n_g := hw_star_mem.1
  have hmin_J : IsMinOn (J_ZSR D lam n_g) Set.univ g_star := by
    rw [isMinOn_iff]
    intro g _
    by_cases hg : g ∈ zsrFeasibleSet n_g
    · rw [J_ZSR_def, J_ZSR_def, indicatorWithTop_of_mem hg_feas, indicatorWithTop_of_mem hg,
        add_zero, add_zero, WithTop.coe_le_coe]
      let g_proj : W := ⟨W.starProjection g, W.starProjection_apply_mem g⟩
      have hproj_coe : (g_proj : H) = W.starProjection g := rfl
      have hproj_read : ∀ i : Fin n_D,
          PositiveSystem.causalReadoutSeq D.u (D.t i) (g_proj : H) =
            PositiveSystem.causalReadoutSeq D.u (D.t i) g := fun i ↦ by
        rw [← inner_representerPhi D hu _ i, ← inner_representerPhi D hu g i, hproj_coe]
        exact inner_starProjection_eq_zsr W g (representerPhi_mem_range_reconstruct H D t_min m i)
      have hproj_eval : ∀ t < n_g, (g_proj : H) t = g t := fun t ht ↦ by
        rw [← RKHS.inner_seqKerFun _ t, ← RKHS.inner_seqKerFun g t, hproj_coe]
        have htm : t < m + 1 := by dsimp [m]; omega
        exact inner_starProjection_eq_zsr W g
          (seqKerFun_mem_range_reconstruct H D t_min m ⟨t, htm⟩)
      have hproj_feas : (g_proj : H) ∈ zsrFeasibleSet n_g := fun t ht ↦ by
        rw [hproj_eval t ht]; exact hg t ht
      have hproj_le : objW g_proj ≤ zsrObjective D lam g := by
        change zsrObjective D lam (g_proj : H) ≤ zsrObjective D lam g
        rw [zsrObjective_def, zsrObjective_def]
        have hloss_eq : (∑ i : Fin n_D,
            (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) (g_proj : H)) ^ 2) =
            ∑ i : Fin n_D,
              (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i) g) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hproj_read i]
        have hnorm_le : ‖(g_proj : H)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
          rw [hproj_coe]
          exact sq_le_sq' (by linarith [norm_nonneg (W.starProjection g), norm_nonneg g])
            (W.norm_starProjection_apply_le g)
        rw [hloss_eq]
        nlinarith
      by_cases hM : objW g_proj ≤ M₀
      · exact le_trans (isMinOn_iff.mp hw_star_min g_proj ⟨hproj_feas, hM⟩) hproj_le
      · push Not at hM
        exact le_trans hw_star_mem.2 (le_trans hM.le hproj_le)
    · simp [J_ZSR_def, hg]
  have huniq_J : ∀ g : H, IsMinOn (J_ZSR D lam n_g) Set.univ g → g = g_star := by
    intro g hg_min
    have hg_lt_top : J_ZSR D lam n_g g < ⊤ := by
      refine lt_of_le_of_lt (isMinOn_iff.mp hg_min g_star (Set.mem_univ _)) ?_
      rw [J_ZSR_def, indicatorWithTop_of_mem hg_feas, add_zero]
      exact WithTop.coe_lt_top _
    have hg_mem : g ∈ zsrFeasibleSet n_g := by
      by_contra hnot
      rw [J_ZSR_def, indicatorWithTop_of_notMem hnot, WithTop.add_top] at hg_lt_top
      exact lt_irrefl ⊤ hg_lt_top
    have hobj_le : zsrObjective D lam g ≤ zsrObjective D lam g_star := by
      have h1 := isMinOn_iff.mp hg_min g_star (Set.mem_univ _)
      rwa [J_ZSR_def, J_ZSR_def, indicatorWithTop_of_mem hg_mem,
        indicatorWithTop_of_mem hg_feas, add_zero, add_zero, WithTop.coe_le_coe] at h1
    let g_mid : H := (1 / 2 : ℝ) • g + (1 / 2 : ℝ) • g_star
    have hmid_feas : g_mid ∈ zsrFeasibleSet n_g := fun t ht ↦ by
      have hval : g_mid t = (1 / 2 : ℝ) * g t + (1 / 2 : ℝ) * g_star t := by
        rw [← RKHS.inner_seqKerFun g_mid t, ← RKHS.inner_seqKerFun g t,
          ← RKHS.inner_seqKerFun g_star t]
        dsimp only [g_mid]
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp
      rw [hval]
      linarith [hg_mem t ht, hg_feas t ht]
    have hmid_ge : zsrObjective D lam g_star ≤ zsrObjective D lam g_mid := by
      have h := isMinOn_iff.mp hmin_J g_mid (Set.mem_univ _)
      rwa [J_ZSR_def, J_ZSR_def, indicatorWithTop_of_mem hg_feas,
        indicatorWithTop_of_mem hmid_feas, add_zero, add_zero, WithTop.coe_le_coe] at h
    exact zsr_strict_midpoint D hu hlam hobj_le hmid_ge
  have hseq_eq : ∀ t : ℕ, g_star t = zsrReconstructSeq K D n_g x_star t := fun t ↦ by
    rw [hx_eq, reconstructH_apply hKH D hu m x_star t, zsrReconstructSeq_def]
  have hqp_feas : IsZSRQPFeasible K D.u D.t n_g x_star := by
    rwa [isZSRQPFeasible_iff_zsrFeasibleSet_reconstructH hKH D hu hn_g, ← hx_eq]
  have hqp_min : IsMinOn (zsrQPObjective K D lam n_g)
      {x | IsZSRQPFeasible K D.u D.t n_g x} x_star := by
    rw [isMinOn_iff]
    intro x hx
    rw [zsrQPObjective_eq_zsrObjective_reconstructH hKH D hu,
      zsrQPObjective_eq_zsrObjective_reconstructH hKH D hu, ← hx_eq]
    have hx_feas : reconstructH H D t_min m x ∈ zsrFeasibleSet n_g :=
      (isZSRQPFeasible_iff_zsrFeasibleSet_reconstructH hKH D hu hn_g x).mp hx
    have h := isMinOn_iff.mp hmin_J (reconstructH H D t_min m x) (Set.mem_univ _)
    rwa [J_ZSR_def, J_ZSR_def, indicatorWithTop_of_mem hg_feas,
      indicatorWithTop_of_mem hx_feas, add_zero, add_zero, WithTop.coe_le_coe] at h
  have hqp_uniq : ∀ x' : Fin (n_D + ((n_g - 1) + 1)) → ℝ,
      IsZSRQPFeasible K D.u D.t n_g x' →
      IsMinOn (zsrQPObjective K D lam n_g) {x | IsZSRQPFeasible K D.u D.t n_g x} x' →
      reconstructH H D t_min m x' = g_star := by
    intro x' hx'_feas hx'_min
    have hle := isMinOn_iff.mp hx'_min x_star hqp_feas
    rw [zsrQPObjective_eq_zsrObjective_reconstructH hKH D hu,
      zsrQPObjective_eq_zsrObjective_reconstructH hKH D hu, ← hx_eq] at hle
    have hx'_zsr : reconstructH H D t_min m x' ∈ zsrFeasibleSet n_g :=
      (isZSRQPFeasible_iff_zsrFeasibleSet_reconstructH hKH D hu hn_g x').mp hx'_feas
    refine huniq_J (reconstructH H D t_min m x') ?_
    rw [isMinOn_iff]
    intro w _
    refine le_trans ?_ (isMinOn_iff.mp hmin_J w (Set.mem_univ _))
    rw [J_ZSR_def, J_ZSR_def, indicatorWithTop_of_mem hx'_zsr,
      indicatorWithTop_of_mem hg_feas, add_zero, add_zero, WithTop.coe_le_coe]
    exact hle
  refine ⟨g_star, x_star, hg_feas, hmin_J, huniq_J, hx_eq, hseq_eq, hqp_feas, hqp_min, hqp_uniq,
    (hK.mem_intPosSet_iff hKH g_star).mpr hg_feas, fun t ht ↦ hK.apply_eq_zero_of_ge hKH g_star ht⟩

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

private def zsrDemoKernel (s t : ℕ) : ℝ :=
  if s = t ∧ s < 2 then 1 else 0

private lemma posSemidef_zsrDemoKernel : Matrix.PosSemidef (Matrix.of zsrDemoKernel) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext s t
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, zsrDemoKernel]
    by_cases hst : s = t
    · subst hst; rfl
    · have hts : t ≠ s := fun h ↦ hst h.symm
      simp [hst, hts]
  · simp only [Finsupp.sum, Matrix.of_apply, zsrDemoKernel]
    refine Finset.sum_nonneg fun s _ ↦ ?_
    by_cases hs : s < 2
    · rw [Finset.sum_eq_single s]
      · simp [hs, mul_self_nonneg]
      · intro t _ hts
        have hst : s ≠ t := hts.symm
        simp [hst]
      · intro hnot
        simp [Finsupp.notMem_support_iff.mp hnot]
    · rw [Finset.sum_eq_zero]
      intro t _
      simp [hs]

/-- Concrete $n_g = 2$ non-vacuity witness on `RKHS.SeqRKHS`: the diagonal kernel supported on
$\{0, 1\}^2$ satisfies all hypotheses of `zsr_rep_posi_id` jointly with a nonzero dataset and yields
an internally positive finite-support impulse response. -/
theorem zsr_joint_nonvacuity :
    ∃ (K : ℕ → ℕ → ℝ) (hK_psd : Matrix.PosSemidef (Matrix.of K))
      (D : IdentificationData 2) (g_star : RKHS.SeqRKHS K hK_psd)
      (x_star : Fin (2 + ((2 - 1) + 1)) → ℝ),
      IsSupportedBefore K 2 ∧
      VanishesBefore D.u 0 ∧
      IsMinOn (J_ZSR D 1 2) Set.univ g_star ∧
      g_star = reconstructH (RKHS.SeqRKHS K hK_psd) D 0 (2 - 1) x_star ∧
      IsZSRQPFeasible K D.u D.t 2 x_star ∧
      IsMinOn (zsrQPObjective K D 1 2) {x | IsZSRQPFeasible K D.u D.t 2 x} x_star ∧
      (g_star : ℕ → ℝ) ∈ intPosSet ∧
      (∀ t ≥ 2, g_star t = 0) := by
  let hK_psd := posSemidef_zsrDemoKernel
  let H := RKHS.SeqRKHS zsrDemoKernel hK_psd
  have hKH : RKHS.IsSeqRKHS zsrDemoKernel H := RKHS.isSeqRKHS_seqRKHS hK_psd
  have hK_supp : IsSupportedBefore zsrDemoKernel 2 := by
    intro s t hst
    dsimp [zsrDemoKernel]
    rcases hst with hs | ht
    · rw [ite_eq_right_iff]; rintro ⟨_, hlt⟩; omega
    · rw [ite_eq_right_iff]; rintro ⟨rfl, hlt⟩; omega
  let D : IdentificationData 2 :=
    { u := fun k : ℤ ↦ if k = 0 then 1 else 0
      t := ![0, 1]
      y := ![1, 1 / 2] }
  have hu : VanishesBefore D.u 0 := by
    rw [vanishesBefore_iff]
    refine ⟨le_rfl, fun k hk ↦ ?_⟩
    change (if k = 0 then (1 : ℝ) else 0) = 0
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hk)
  obtain ⟨g_star, x_star, _, hmin_J, _, hx_eq, _, hqp_feas, hqp_min, _, hint, hzero⟩ :=
    zsr_rep_posi_id (K := zsrDemoKernel) (H := H) (by decide : 0 < 2) zero_lt_one hKH hK_supp hu
  exact ⟨zsrDemoKernel, hK_psd, D, g_star, x_star, hK_supp, hu, hmin_J, hx_eq, hqp_feas, hqp_min,
    hint, hzero⟩

end Papers.arxiv_2111_00407
