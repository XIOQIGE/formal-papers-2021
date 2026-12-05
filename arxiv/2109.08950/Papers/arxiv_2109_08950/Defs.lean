module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, Nazim I. Mahmudov, "Picard
   approximation of a singular backward stochastic nonlinear Volterra integral equation",
   arXiv:2109.08950, https://arxiv.org/abs/2109.08950. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticPartialDifferentialEquation.WienerIntegral
public import PaperLib.Probability.VariationalSPDE.CylindricalIntegral
public import PaperLib.Probability.VariationalSPDE.Solution
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for Singular Backward Stochastic Nonlinear Volterra Integral Equations

This module formalizes the standing stochastic analytic setting, operator space
$\mathcal{L}_2^0 = \mathcal{L}_2(\mathcal{Q}^{1/2}U, \mathcal{H})$, Banach space $M[t, T]$,
mild solution notions for the linear and nonlinear singular BSVIEs (equations `(2.1)` and `(1.1)`
in `main.tex`), Assumptions `H1`, `H11`, `H3`, constants `C₁`–`C₄`,
Picard iteration `(3.1)`, and comparison sequences $\varphi_j$, $\tilde{\varphi}_{j,k}$ from
Arzu Ahmadova and Nazim I. Mahmudov, *"Picard approximation of a singular backward stochastic
nonlinear Volterra integral equation"* (`arXiv:2109.08950`).

## Main declarations

* `Papers.arxiv_2109_08950.IsTraceClassWienerBasis`, `Papers.arxiv_2109_08950.l2ZeroNorm`
* `Papers.arxiv_2109_08950.IsInSpaceM`, `Papers.arxiv_2109_08950.spaceMSqNorm`
* `Papers.arxiv_2109_08950.IsLinearBSVIEAdmissible`,
  `Papers.arxiv_2109_08950.IsLinearBSVIEMildSolution`
* `Papers.arxiv_2109_08950.IsNonlinearBSVIEMildSolution`,
  `Papers.arxiv_2109_08950.IsCaratheodoryBSVIECoeffs`
* `Papers.arxiv_2109_08950.AssumptionH1`, `Papers.arxiv_2109_08950.AssumptionH11`,
  `Papers.arxiv_2109_08950.AssumptionH3`
* `Papers.arxiv_2109_08950.constC1`, `Papers.arxiv_2109_08950.constC2`,
  `Papers.arxiv_2109_08950.constC3`, `Papers.arxiv_2109_08950.constC4`
* `Papers.arxiv_2109_08950.IsPicardSequence`, `Papers.arxiv_2109_08950.phiSeq`,
  `Papers.arxiv_2109_08950.phiTilde`
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2109_08950

/-! ### Standing stochastic basis, trace-class covariance, and $\mathcal{L}_2^0$ norm -/

section TraceClassBasis

section BasisDef

variable {Ω U H κ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Standing trace-class $\mathcal{Q}$-Wiener basis setup (`main.tex:124-129`):
a complete right-continuous filtered probability space $(\Omega, \mathscr{F}, \mathbb{F},
\mathbb{P})$ supporting independent Brownian motions $\{\beta_k\}$, a complete orthonormal basis
$\{e_k\}$ of $U$, summable nonnegative eigenvalues $\{\lambda_k\}$, symmetric trace-class
covariance $\mathcal{Q}$ with $\mathcal{Q} e_k = \lambda_k e_k$, symmetric square root
$\mathcal{Q}^{1/2}$ with $\mathcal{Q}^{1/2} e_k = \sqrt{\lambda_k} e_k$, and filtered
$\mathcal{Q}$-Wiener process $w$ satisfying the Karhunen–Loève identity
$\langle w(t), u \rangle_U = \sum_k \sqrt{\lambda_k} \langle e_k, u \rangle_U \beta_k(t)$. -/
structure IsTraceClassWienerBasis
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ U) (eig : κ → ℝ) (Q Q_sqrt : U →L[ℝ] U)
    (w : ℝ≥0 → Ω → U) : Prop where
  /-- Normal cylindrical Brownian family (probability measure, usual conditions, independent
  continuous Brownian coordinate paths). -/
  normal_cyl : ProbabilityTheory.IsNormalCylindricalBrownian ℱ β P
  /-- Eigenvalues of $\mathcal{Q}$ are nonnegative. -/
  eig_nonneg : ∀ k : κ, 0 ≤ eig k
  /-- Finite trace $\mathrm{tr}\,\mathcal{Q} = \sum_k \lambda_k < \infty$. -/
  summable_eig : Summable eig
  /-- Symmetry of $\mathcal{Q}$. -/
  Q_symmetric : (Q : U →ₗ[ℝ] U).IsSymmetric
  /-- Eigenbasis diagonalization $\mathcal{Q} e_k = \lambda_k e_k$. -/
  Q_apply_basis : ∀ k : κ, Q (e k) = eig k • e k
  /-- Symmetry of $\mathcal{Q}^{1/2}$. -/
  Q_sqrt_symmetric : (Q_sqrt : U →ₗ[ℝ] U).IsSymmetric
  /-- Eigenbasis diagonalization $\mathcal{Q}^{1/2} e_k = \sqrt{\lambda_k} e_k$. -/
  Q_sqrt_apply_basis : ∀ k : κ, Q_sqrt (e k) = Real.sqrt (eig k) • e k
  /-- Filtered $\mathcal{Q}$-Wiener process law and adaptedness. -/
  wiener : ProbabilityTheory.IsFilteredQWiener ℱ Q w P
  /-- Karhunen–Loève expansion $\langle w(t), u \rangle_U = \sum_k \sqrt{\lambda_k}
  \langle e_k, u \rangle_U \beta_k(t)$ almost surely. -/
  karhunen_loeve : ∀ (t : ℝ≥0) (u : U), ∀ᵐ ω ∂P,
    ⟪w t ω, u⟫_ℝ = ∑' k : κ, Real.sqrt (eig k) * ⟪e k, u⟫_ℝ * β k t ω

/-- Definitional characterization of `IsTraceClassWienerBasis`. -/
theorem isTraceClassWienerBasis_iff
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U}
    {w : ℝ≥0 → Ω → U} :
    IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w ↔
      ProbabilityTheory.IsNormalCylindricalBrownian ℱ β P ∧
      (∀ k : κ, 0 ≤ eig k) ∧
      Summable eig ∧
      (Q : U →ₗ[ℝ] U).IsSymmetric ∧
      (∀ k : κ, Q (e k) = eig k • e k) ∧
      (Q_sqrt : U →ₗ[ℝ] U).IsSymmetric ∧
      (∀ k : κ, Q_sqrt (e k) = Real.sqrt (eig k) • e k) ∧
      ProbabilityTheory.IsFilteredQWiener ℱ Q w P ∧
      (∀ (t : ℝ≥0) (u : U), ∀ᵐ ω ∂P,
        ⟪w t ω, u⟫_ℝ = ∑' k : κ, Real.sqrt (eig k) * ⟪e k, u⟫_ℝ * β k t ω) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Composition square identity $\mathcal{Q}^{1/2} \circ \mathcal{Q}^{1/2} = \mathcal{Q}$. -/
theorem IsTraceClassWienerBasis.Q_sqrt_comp_Q_sqrt
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) :
    Q_sqrt.comp Q_sqrt = Q := by
  ext1 u
  have h1 : HasSum (fun k : κ ↦ e.repr u k • (Q_sqrt.comp Q_sqrt) (e k))
      ((Q_sqrt.comp Q_sqrt) u) := by
    simpa only [map_smul] using (e.hasSum_repr u).mapL (Q_sqrt.comp Q_sqrt)
  have h2 : HasSum (fun k : κ ↦ e.repr u k • Q (e k)) (Q u) := by
    simpa only [map_smul] using (e.hasSum_repr u).mapL Q
  have heq : (fun k : κ ↦ e.repr u k • (Q_sqrt.comp Q_sqrt) (e k)) =
      fun k : κ ↦ e.repr u k • Q (e k) := by
    funext k
    simp only [ContinuousLinearMap.comp_apply, hW.Q_sqrt_apply_basis, map_smul, smul_smul,
      hW.Q_apply_basis, Real.mul_self_sqrt (hW.eig_nonneg k)]
  exact h1.unique (heq ▸ h2)

end BasisDef

section L2ZeroNorm

variable {U H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The $\mathcal{L}_2^0 = \mathcal{L}_2(\mathcal{Q}^{1/2}U, \mathcal{H})$ norm
$\|\varphi\|_{\mathcal{L}_2^0} = \|\varphi \circ \mathcal{Q}^{1/2}\|_{\mathrm{HS}}$ for
$\varphi \in \mathcal{L}(U, \mathcal{H})$ (`main.tex:128`). -/
noncomputable def l2ZeroNorm (Q_sqrt : U →L[ℝ] U) (φ : U →L[ℝ] H) : ℝ :=
  (φ ∘L Q_sqrt).hilbertSchmidtNorm

/-- Unfolding equality for `l2ZeroNorm`. -/
theorem l2ZeroNorm_def (Q_sqrt : U →L[ℝ] U) (φ : U →L[ℝ] H) :
    l2ZeroNorm Q_sqrt φ = (φ ∘L Q_sqrt).hilbertSchmidtNorm := by rfl

/-- The $\mathcal{L}_2^0$ norm of the zero operator vanishes. -/
@[simp]
theorem l2ZeroNorm_zero (Q_sqrt : U →L[ℝ] U) :
    l2ZeroNorm Q_sqrt (0 : U →L[ℝ] H) = 0 := by
  simp [l2ZeroNorm_def]

/-- Nonnegativity of `l2ZeroNorm`. -/
theorem l2ZeroNorm_nonneg (Q_sqrt : U →L[ℝ] U) (φ : U →L[ℝ] H) :
    0 ≤ l2ZeroNorm Q_sqrt φ :=
  ContinuousLinearMap.hilbertSchmidtNorm_nonneg _

/-- Homogeneity of `l2ZeroNorm` under real scalar multiplication. -/
@[simp]
theorem l2ZeroNorm_smul (Q_sqrt : U →L[ℝ] U) (r : ℝ) (φ : U →L[ℝ] H) :
    l2ZeroNorm Q_sqrt (r • φ) = |r| * l2ZeroNorm Q_sqrt φ := by
  simp [l2ZeroNorm_def, ContinuousLinearMap.smul_comp, Real.norm_eq_abs]

end L2ZeroNorm

section BasisTrace

variable {Ω U H κ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [MeasurableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Every bounded operator $\varphi \in \mathcal{L}(U, \mathcal{H})$ composed with trace-class
$\mathcal{Q}^{1/2}$ is Hilbert–Schmidt. -/
theorem IsTraceClassWienerBasis.isHilbertSchmidt_comp_Q_sqrt
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) (φ : U →L[ℝ] H) :
    (φ ∘L Q_sqrt).IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable _ e]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (hW.summable_eig.mul_left (‖φ‖ ^ 2))
  simp only [ContinuousLinearMap.comp_apply, hW.Q_sqrt_apply_basis, map_smul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hW.eig_nonneg k)]
  have hle : ‖φ (e k)‖ ≤ ‖φ‖ := by
    simpa [e.orthonormal.1 k] using φ.le_opNorm (e k)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, hW.eig_nonneg k]

/-- Trace formula $\|\varphi\|_{\mathcal{L}_2^0}^2 = \mathrm{tr}[\varphi \mathcal{Q} \varphi^*]$
from `main.tex:128`. -/
theorem IsTraceClassWienerBasis.operatorTrace_comp_Q_comp_adjoint_eq_sq_l2ZeroNorm
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {eig : κ → ℝ} {Q Q_sqrt : U →L[ℝ] U} {w : ℝ≥0 → Ω → U}
    (hW : IsTraceClassWienerBasis ℱ P β e eig Q Q_sqrt w) (φ : U →L[ℝ] H) :
    (φ ∘L Q ∘L ContinuousLinearMap.adjoint φ).operatorTrace =
      l2ZeroNorm Q_sqrt φ ^ 2 := by
  let S : H →L[ℝ] U := ContinuousLinearMap.adjoint (φ ∘L Q_sqrt)
  have hQsqrt_adj : ContinuousLinearMap.adjoint Q_sqrt = Q_sqrt := by
    ext1 x
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hW.Q_sqrt_symmetric y x
  have hS_eq : ContinuousLinearMap.adjoint S ∘L S = φ ∘L Q ∘L ContinuousLinearMap.adjoint φ := by
    simp only [S, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_comp,
      hQsqrt_adj]
    calc (φ ∘L Q_sqrt) ∘L (Q_sqrt ∘L ContinuousLinearMap.adjoint φ)
        = φ ∘L ((Q_sqrt ∘L Q_sqrt) ∘L ContinuousLinearMap.adjoint φ) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = φ ∘L Q ∘L ContinuousLinearMap.adjoint φ := by
          rw [hW.Q_sqrt_comp_Q_sqrt]
  rw [← hS_eq, ContinuousLinearMap.operatorTrace_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [← ContinuousLinearMap.hilbertSchmidtInner_def,
    ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
  change (ContinuousLinearMap.adjoint (φ ∘L Q_sqrt)).hilbertSchmidtNorm ^ 2 =
    l2ZeroNorm Q_sqrt φ ^ 2
  rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint, l2ZeroNorm_def]

end BasisTrace

end TraceClassBasis

/-! ### Banach space $M[t, T]$ (Definition 1.1, `main.tex:148-157`) -/

section SpaceM

variable {Ω U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Membership $(x, y) \in M[t, T]$ (`main.tex:148-157`):
$x \in \mathcal{L}_2^{\mathscr{F}}(\Omega, C([t, T], \mathcal{H}))$ is adapted with continuous
paths on $[t, T]$ and square-integrable running supremum, and $y \in
\mathcal{L}_2^{\mathscr{F}}(\mathcal{D}, \mathcal{L}_2^0)$ is strongly progressive in its second
argument on $[s, T]$ with square-integrable energy over $\mathcal{D}_t \times \Omega$. -/
def IsInSpaceM
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Q_sqrt : U →L[ℝ] U)
    (t T : ℝ≥0) (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) : Prop :=
  (∀ s : ℝ≥0, t ≤ s → s ≤ T → StronglyMeasurable[ℱ s] (x s)) ∧
    (∀ ω : Ω, ContinuousOn (fun s : ℝ≥0 ↦ x s ω) (Set.Icc t T)) ∧
    MeasureTheory.MemLp
      (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t T)) 2 P ∧
    (∀ s : ℝ≥0, t ≤ s → s ≤ T →
      ProbabilityTheory.IsStronglyProgressiveOn ℱ T
        (fun u ω ↦ if s ≤ u then (y s u ω) ∘L Q_sqrt else 0)) ∧
    (∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ u : ℝ≥0, s ≤ u → u ≤ T → ∀ ω : Ω,
      ((y s u ω) ∘L Q_sqrt).IsHilbertSchmidt) ∧
    MeasureTheory.Integrable
      (fun p : (ℝ × ℝ) × Ω ↦
        if p.1.1 ≤ p.1.2
        then l2ZeroNorm Q_sqrt (y p.1.1.toNNReal p.1.2.toNNReal p.2) ^ 2 else 0)
      (((MeasureTheory.volume.restrict (Set.Icc (t : ℝ) T)).prod
        (MeasureTheory.volume.restrict (Set.Icc (t : ℝ) T))).prod P)

/-- Characterization of `IsInSpaceM`. -/
theorem isInSpaceM_iff
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {Q_sqrt : U →L[ℝ] U}
    {t T : ℝ≥0} {x : ℝ≥0 → Ω → H} {y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)} :
    IsInSpaceM ℱ P Q_sqrt t T x y ↔
      (∀ s : ℝ≥0, t ≤ s → s ≤ T → StronglyMeasurable[ℱ s] (x s)) ∧
        (∀ ω : Ω, ContinuousOn (fun s : ℝ≥0 ↦ x s ω) (Set.Icc t T)) ∧
        MeasureTheory.MemLp
          (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t T)) 2 P ∧
        (∀ s : ℝ≥0, t ≤ s → s ≤ T →
          ProbabilityTheory.IsStronglyProgressiveOn ℱ T
            (fun u ω ↦ if s ≤ u then (y s u ω) ∘L Q_sqrt else 0)) ∧
        (∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ u : ℝ≥0, s ≤ u → u ≤ T → ∀ ω : Ω,
          ((y s u ω) ∘L Q_sqrt).IsHilbertSchmidt) ∧
        MeasureTheory.Integrable
          (fun p : (ℝ × ℝ) × Ω ↦
            if p.1.1 ≤ p.1.2
            then l2ZeroNorm Q_sqrt (y p.1.1.toNNReal p.1.2.toNNReal p.2) ^ 2 else 0)
          (((MeasureTheory.volume.restrict (Set.Icc (t : ℝ) T)).prod
            (MeasureTheory.volume.restrict (Set.Icc (t : ℝ) T))).prod P) := by rfl

omit [InnerProductSpace ℝ H] in
/-- Running-supremum squared $L^2$ expectation $\mathbf{E} \sup_{t \le s \le T} \|x(s)\|^2$. -/
noncomputable def xSupSqNorm
    (P : Measure Ω) (t T : ℝ≥0) (x : ℝ≥0 → Ω → H) : ℝ :=
  ∫ ω, (sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t T)) ^ 2 ∂P

omit [InnerProductSpace ℝ H] in
/-- Unfolding equality for `xSupSqNorm`. -/
theorem xSupSqNorm_def (P : Measure Ω) (t T : ℝ≥0) (x : ℝ≥0 → Ω → H) :
    xSupSqNorm P t T x =
      ∫ ω, (sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t T)) ^ 2 ∂P := by rfl

omit [InnerProductSpace ℝ H] in
/-- Zero process has `xSupSqNorm` equal to zero. -/
@[simp]
theorem xSupSqNorm_zero (P : Measure Ω) {t T : ℝ≥0} (ht : t ≤ T) :
    xSupSqNorm P t T (0 : ℝ≥0 → Ω → H) = 0 := by
  have hne : (Set.Icc t T).Nonempty := ⟨t, le_rfl, ht⟩
  simp [xSupSqNorm_def, hne.image_const]

/-- Double-integral energy $\mathbf{E} \int_t^T \int_s^T \|y(s, u)\|_{\mathcal{L}_2^0}^2
\,\mathrm{d}u\,\mathrm{d}s$. -/
noncomputable def yEnergyNormSq
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (t T : ℝ≥0)
    (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) : ℝ :=
  ∫ ω, (∫ s in Set.Icc (t : ℝ) T, ∫ u in Set.Icc s T,
    l2ZeroNorm Q_sqrt (y s.toNNReal u.toNNReal ω) ^ 2) ∂P

/-- Unfolding equality for `yEnergyNormSq`. -/
theorem yEnergyNormSq_def
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (t T : ℝ≥0)
    (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) :
    yEnergyNormSq P Q_sqrt t T y =
      ∫ ω, (∫ s in Set.Icc (t : ℝ) T, ∫ u in Set.Icc s T,
        l2ZeroNorm Q_sqrt (y s.toNNReal u.toNNReal ω) ^ 2) ∂P := by rfl

/-- Zero process has `yEnergyNormSq` equal to zero. -/
@[simp]
theorem yEnergyNormSq_zero
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (t T : ℝ≥0) :
    yEnergyNormSq P Q_sqrt t T (0 : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) = 0 := by
  simp [yEnergyNormSq_def]

/-- Squared norm $\|(x, y)\|_t^2$ on $M[t, T]$ (`main.tex:155`). -/
noncomputable def spaceMSqNorm
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (t T : ℝ≥0)
    (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) : ℝ :=
  xSupSqNorm P t T x + yEnergyNormSq P Q_sqrt t T y

/-- Unfolding equality for `spaceMSqNorm`. -/
theorem spaceMSqNorm_def
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (t T : ℝ≥0)
    (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) :
    spaceMSqNorm P Q_sqrt t T x y =
      xSupSqNorm P t T x + yEnergyNormSq P Q_sqrt t T y := by rfl

/-- Zero pair has `spaceMSqNorm` equal to zero. -/
@[simp]
theorem spaceMSqNorm_zero
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) {t T : ℝ≥0} (ht : t ≤ T) :
    spaceMSqNorm P Q_sqrt t T (0 : ℝ≥0 → Ω → H) (0 : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) = 0 := by
  simp [spaceMSqNorm_def, ht]

omit [InnerProductSpace ℝ H] in
/-- Nonnegativity of `xSupSqNorm`. -/
theorem xSupSqNorm_nonneg (P : Measure Ω) (t T : ℝ≥0) (x : ℝ≥0 → Ω → H) :
    0 ≤ xSupSqNorm P t T x := by
  rw [xSupSqNorm_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `yEnergyNormSq`. -/
theorem yEnergyNormSq_nonneg
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (t T : ℝ≥0)
    (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) :
    0 ≤ yEnergyNormSq P Q_sqrt t T y := by
  rw [yEnergyNormSq_def]
  exact integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `spaceMSqNorm`. -/
theorem spaceMSqNorm_nonneg
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (t T : ℝ≥0)
    (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) :
    0 ≤ spaceMSqNorm P Q_sqrt t T x y := by
  rw [spaceMSqNorm_def]
  exact add_nonneg (xSupSqNorm_nonneg P t T x) (yEnergyNormSq_nonneg P Q_sqrt t T y)

/-- Restriction of membership in $M[t_1, T]$ to $M[t_2, T]$ for $t_1 \le t_2 \le T$. -/
theorem IsInSpaceM.mono_left
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {Q_sqrt : U →L[ℝ] U}
    {t₁ t₂ T : ℝ≥0} (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    {x : ℝ≥0 → Ω → H} {y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hM : IsInSpaceM ℱ P Q_sqrt t₁ T x y) :
    IsInSpaceM ℱ P Q_sqrt t₂ T x y := by
  rw [isInSpaceM_iff] at hM ⊢
  have hsub : Set.Icc t₂ T ⊆ Set.Icc t₁ T := Set.Icc_subset_Icc_left ht₁₂
  have hsubR : Set.Icc (t₂ : ℝ) T ⊆ Set.Icc (t₁ : ℝ) T :=
    Set.Icc_subset_Icc_left (NNReal.coe_le_coe.mpr ht₁₂)
  refine ⟨fun s hs₁ hs₂ ↦ hM.1 s (ht₁₂.trans hs₁) hs₂,
    fun ω ↦ (hM.2.1 ω).mono hsub, ?_,
    fun s hs₁ hs₂ ↦ hM.2.2.2.1 s (ht₁₂.trans hs₁) hs₂,
    fun s hs₁ hs₂ ↦ hM.2.2.2.2.1 s (ht₁₂.trans hs₁) hs₂, ?_⟩
  · have hmeas_sup : Measurable (fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t₂ T)) := by
      let Y : ℝ≥0 → Ω → H := fun s ω ↦ if s ≤ T then x (max t₂ s) ω else 0
      have hY_meas : ∀ s ≤ T, StronglyMeasurable (Y s) := fun s hs ↦ by
        simp only [Y, hs, ↓reduceIte]
        exact (hM.1 (max t₂ s) (ht₁₂.trans (le_max_left _ _)) (max_le ht₂ hs)).mono (ℱ.le _)
      have hY_cont : ∀ ω, ContinuousOn (fun s : ℝ≥0 ↦ Y s ω) (Set.Iic T) := fun ω ↦ by
        refine ((hM.2.1 ω).comp (continuous_const.max continuous_id).continuousOn
          fun s hs ↦ ⟨ht₁₂.trans (le_max_left _ _), max_le ht₂ (mem_Iic.mp hs)⟩).congr ?_
        intro s hs
        simp [Y, mem_Iic.mp hs]
      have hsup_eq (ω : Ω) :
          sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t₂ T) =
            sSup ((fun s : ℝ≥0 ↦ ‖Y s ω‖) '' Set.Iic T) := by
        congr 1; ext r
        simp only [Set.mem_image, Set.mem_Icc, Set.mem_Iic]
        constructor
        · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
          exact ⟨s, hs2, by simp [Y, hs2, max_eq_right hs1]⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨max t₂ s, ⟨le_max_left _ _, max_le ht₂ hs⟩, by simp [Y, hs]⟩
      simp_rw [hsup_eq]
      exact ProbabilityTheory.measurable_sSup_norm_image_Iic hY_meas hY_cont
    refine hM.2.2.1.mono' hmeas_sup.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hbdd1 : BddAbove ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t₁ T) :=
      (isCompact_Icc.image_of_continuousOn
        (continuous_norm.comp_continuousOn (hM.2.1 ω))).bddAbove
    have hnon : ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t₂ T).Nonempty :=
      ⟨‖x t₂ ω‖, t₂, ⟨le_rfl, ht₂⟩, rfl⟩
    have hnonneg : 0 ≤ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Set.Icc t₂ T) :=
      Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    exact csSup_le_csSup hbdd1 hnon (Set.image_mono hsub)
  · refine hM.2.2.2.2.2.mono_measure ?_
    exact Measure.prod_mono
      (Measure.prod_mono (Measure.restrict_mono hsubR le_rfl)
        (Measure.restrict_mono hsubR le_rfl)) le_rfl

end SpaceM

/-! ### Linear and nonlinear singular BSVIE mild solutions (`\eqref{3}`, `\eqref{fbsde}`) -/

section SingularBSVIE

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Admissibility of terminal value and linear coefficients $(\xi, f, g)$ for the linear
singular BSVIE `\eqref{3}` (`main.tex:128-136, 192-204`). -/
structure IsLinearBSVIEAdmissible
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Q_sqrt : U →L[ℝ] U)
    (T : ℝ≥0) (ξ : Ω → H)
    (f : ℝ≥0 → ℝ≥0 → Ω → H) (g : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) : Prop where
  /-- Terminal value $\xi$ is $\mathscr{F}_T$-strongly measurable. -/
  xi_meas : StronglyMeasurable[ℱ T] ξ
  /-- Terminal value $\xi \in \mathcal{L}_2(\Omega, \mathscr{F}_T, \mathcal{H})$. -/
  xi_memLp : MeasureTheory.MemLp ξ 2 P
  /-- For each $t \le T$, $s \mapsto \mathbf{1}_{t \le s} f(t, s)$ is strongly progressive. -/
  f_prog : ∀ t : ℝ≥0, t ≤ T →
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T (fun s ω ↦ if t ≤ s then f t s ω else 0)
  /-- Almost sure square-integrability of $r \mapsto \|f(t, r)\|$ on $[t, T]$. -/
  f_ae_int : ∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂P,
    MeasureTheory.IntegrableOn (fun r : ℝ ↦ ‖f t r.toNNReal ω‖ ^ 2) (Set.Icc (t : ℝ) T)
  /-- Finite $L^2$ expectation $\mathbf{E}\int_t^T \|f(t, r)\|^2\,\mathrm{d}r < \infty$. -/
  f_int : ∀ t : ℝ≥0, t ≤ T →
    MeasureTheory.Integrable (fun ω ↦ ∫ r in Set.Icc (t : ℝ) T, ‖f t r.toNNReal ω‖ ^ 2) P
  /-- Finite double $L^2$ energy of $f$ over $\mathcal{D} \times \Omega$. -/
  f_int_iter : MeasureTheory.Integrable
    (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ∫ u in Set.Icc s T,
      ‖f s.toNNReal u.toNNReal ω‖ ^ 2) P
  /-- For each $t \le T$, $s \mapsto \mathbf{1}_{t \le s} g(t, s) \circ \mathcal{Q}^{1/2}$ is
  strongly progressive. -/
  g_prog : ∀ t : ℝ≥0, t ≤ T →
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ if t ≤ s then (g t s ω) ∘L Q_sqrt else 0)
  /-- Pointwise $\mathcal{L}_2^0$ Hilbert–Schmidt regularity of $g$ on $\mathcal{D}$. -/
  g_hs : ∀ s : ℝ≥0, s ≤ T → ∀ u : ℝ≥0, s ≤ u → u ≤ T → ∀ ω : Ω,
    ((g s u ω) ∘L Q_sqrt).IsHilbertSchmidt
  /-- Almost sure square-integrability of $u \mapsto \|g(s, u)\|_{\mathcal{L}_2^0}$ on $[s, T]$. -/
  g_ae_int : ∀ᵐ ω ∂P, ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) T →
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ l2ZeroNorm Q_sqrt (g s.toNNReal u.toNNReal ω) ^ 2) (Set.Icc s T)
  /-- Finite double $\mathcal{L}_2^0$ energy of $g$ over $\mathcal{D} \times \Omega$. -/
  g_int_iter : MeasureTheory.Integrable
    (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ∫ u in Set.Icc s T,
      l2ZeroNorm Q_sqrt (g s.toNNReal u.toNNReal ω) ^ 2) P

/-- Mild solution $(x, y) \in M[0, T]$ of the linear singular BSVIE `\eqref{3}`
(`main.tex:193-197`):
$x(t) = \xi + \int_t^T (s - t)^{\alpha - 1} f(t, s)\,\mathrm{d}s
+ \int_t^T (s - t)^{\alpha - 1} [g(t, s) + y(t, s)]\,\mathrm{d}w(s)$ $\mathbb{P}$-a.s.
for every $t \in [0, T]$. -/
def IsLinearBSVIEMildSolution
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ U) (Q_sqrt : U →L[ℝ] U)
    (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
    (f : ℝ≥0 → ℝ≥0 → Ω → H) (g : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H))
    (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) : Prop :=
  IsInSpaceM ℱ P Q_sqrt 0 T x y ∧
    ∀ t : ℝ≥0, t ≤ T →
      (∀ᵐ ω ∂P, MeasureTheory.IntegrableOn
        (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) • f t s.toNNReal ω)
        (Set.Icc (t : ℝ) T)) ∧
      ∃ I : ℝ≥0 → Ω → H,
        ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s ω ↦ if s ∈ Set.Ioc t T
            then ((s : ℝ) - (t : ℝ)) ^ (α - 1) • ((g t s ω + y t s ω) ∘L Q_sqrt)
            else 0) I ∧
        (∀ᵐ ω ∂P, x t ω = ξ ω +
          (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) • f t s.toNNReal ω) +
          I T ω)

omit [CompleteSpace H] in
/-- Characterization of `IsLinearBSVIEMildSolution`. -/
theorem isLinearBSVIEMildSolution_iff
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {Q_sqrt : U →L[ℝ] U}
    {T : ℝ≥0} {α : ℝ} {ξ : Ω → H}
    {f : ℝ≥0 → ℝ≥0 → Ω → H} {g : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)}
    {x : ℝ≥0 → Ω → H} {y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)} :
    IsLinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y ↔
      IsInSpaceM ℱ P Q_sqrt 0 T x y ∧
        ∀ t : ℝ≥0, t ≤ T →
          (∀ᵐ ω ∂P, MeasureTheory.IntegrableOn
            (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) • f t s.toNNReal ω)
            (Set.Icc (t : ℝ) T)) ∧
          ∃ I : ℝ≥0 → Ω → H,
            ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T
              (fun s ω ↦ if s ∈ Set.Ioc t T
                then ((s : ℝ) - (t : ℝ)) ^ (α - 1) • ((g t s ω + y t s ω) ∘L Q_sqrt)
                else 0) I ∧
            (∀ᵐ ω ∂P, x t ω = ξ ω +
              (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) • f t s.toNNReal ω) +
              I T ω) := by rfl

/-- Mild solution $(x, y) \in M[0, T]$ of the nonlinear singular BSVIE `\eqref{fbsde}`
(Definition 2.1, `main.tex:132-135, 185-187`). -/
def IsNonlinearBSVIEMildSolution
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ U) (Q_sqrt : U →L[ℝ] U)
    (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H))
    (x : ℝ≥0 → Ω → H) (y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) : Prop :=
  IsInSpaceM ℱ P Q_sqrt 0 T x y ∧
    ∀ t : ℝ≥0, t ≤ T →
      (∀ᵐ ω ∂P, MeasureTheory.IntegrableOn
        (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) •
          f t s.toNNReal ω (x s.toNNReal ω) (y t s.toNNReal ω))
        (Set.Icc (t : ℝ) T)) ∧
      ∃ I : ℝ≥0 → Ω → H,
        ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s ω ↦ if s ∈ Set.Ioc t T
            then ((s : ℝ) - (t : ℝ)) ^ (α - 1) •
              ((g t s ω (x s ω) + y t s ω) ∘L Q_sqrt)
            else 0) I ∧
        (∀ᵐ ω ∂P, x t ω = ξ ω +
          (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) •
            f t s.toNNReal ω (x s.toNNReal ω) (y t s.toNNReal ω)) +
          I T ω)

omit [CompleteSpace H] in
/-- Characterization of `IsNonlinearBSVIEMildSolution`. -/
theorem isNonlinearBSVIEMildSolution_iff
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {Q_sqrt : U →L[ℝ] U}
    {T : ℝ≥0} {α : ℝ} {ξ : Ω → H}
    {f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H}
    {g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)}
    {x : ℝ≥0 → Ω → H} {y : ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)} :
    IsNonlinearBSVIEMildSolution ℱ P β e Q_sqrt T α ξ f g x y ↔
      IsInSpaceM ℱ P Q_sqrt 0 T x y ∧
        ∀ t : ℝ≥0, t ≤ T →
          (∀ᵐ ω ∂P, MeasureTheory.IntegrableOn
            (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) •
              f t s.toNNReal ω (x s.toNNReal ω) (y t s.toNNReal ω))
            (Set.Icc (t : ℝ) T)) ∧
          ∃ I : ℝ≥0 → Ω → H,
            ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T
              (fun s ω ↦ if s ∈ Set.Ioc t T
                then ((s : ℝ) - (t : ℝ)) ^ (α - 1) •
                  ((g t s ω (x s ω) + y t s ω) ∘L Q_sqrt)
                else 0) I ∧
            (∀ᵐ ω ∂P, x t ω = ξ ω +
              (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) •
                f t s.toNNReal ω (x s.toNNReal ω) (y t s.toNNReal ω)) +
              I T ω) := by rfl

end SingularBSVIE

/-! ### Carathéodory measurability, Assumptions `H1`, `H11`, `H3`, constants, and Picard -/

section AssumptionsAndPicard

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Standing measurability and Carathéodory regularity of $(\xi, f, g)$ (`main.tex:77, 136, 142`):
$\xi \in \mathcal{L}_2(\Omega, \mathscr{F}_T, \mathcal{H})$, $f, g$ are progressively
measurable in $(s, \omega)$ for each frozen state, jointly measurable in time $(t, s)$ for each
$(\omega, x, y)$, and continuous in the state arguments $(x, y)$. -/
structure IsCaratheodoryBSVIECoeffs
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Q_sqrt : U →L[ℝ] U)
    (T : ℝ≥0) (ξ : Ω → H)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) : Prop where
  /-- $\xi$ is $\mathscr{F}_T$-strongly measurable. -/
  xi_meas : StronglyMeasurable[ℱ T] ξ
  /-- $\xi$ is square-integrable under $P$. -/
  xi_memLp : MeasureTheory.MemLp ξ 2 P
  /-- Frozen-state strong progressivity of $f(t, s, \omega, x_0, y_0)$. -/
  f_prog : ∀ t : ℝ≥0, t ≤ T → ∀ x₀ : H, ∀ y₀ : U →L[ℝ] H,
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ if t ≤ s then f t s ω x₀ y₀ else 0)
  /-- Joint time strong measurability of $(t, s) \mapsto f(t, s, \omega, x_0, y_0)$. -/
  f_time_meas : ∀ ω : Ω, ∀ x₀ : H, ∀ y₀ : U →L[ℝ] H,
    StronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1.toNNReal p.2.toNNReal ω x₀ y₀)
  /-- Continuity of $(x, y) \mapsto f(t, s, \omega, x, y)$ (Carathéodory condition). -/
  f_cont : ∀ t : ℝ≥0, t ≤ T → ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ ω : Ω,
    Continuous (fun p : H × (U →L[ℝ] H) ↦ f t s ω p.1 p.2)
  /-- Frozen-state strong progressivity of $g(t, s, \omega, x_0) \circ \mathcal{Q}^{1/2}$. -/
  g_prog : ∀ t : ℝ≥0, t ≤ T → ∀ x₀ : H,
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ if t ≤ s then (g t s ω x₀) ∘L Q_sqrt else 0)
  /-- Pointwise $\mathcal{L}_2^0$ Hilbert–Schmidt property of $g(t, s, \omega, x_0)$. -/
  g_hs : ∀ t : ℝ≥0, t ≤ T → ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ ω : Ω, ∀ x₀ : H,
    ((g t s ω x₀) ∘L Q_sqrt).IsHilbertSchmidt
  /-- Continuity of $x \mapsto g(t, s, \omega, x)$ (Carathéodory condition). -/
  g_cont : ∀ t : ℝ≥0, t ≤ T → ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ ω : Ω,
    Continuous (fun x : H ↦ g t s ω x)

/-- **Assumption `\ref{H1}`** (`main.tex:366-368`):
$f(\cdot, \cdot, 0, 0) \in \mathcal{L}_2$ and $g(\cdot, \cdot, 0) \in \mathcal{L}_2^0$. -/
structure AssumptionH1
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Q_sqrt : U →L[ℝ] U)
    (T : ℝ≥0)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)) : Prop where
  /-- Strong progressivity of $u \mapsto \mathbf{1}_{s \le u} f(s, u, \omega, 0, 0)$. -/
  f0_prog : ∀ s : ℝ≥0, s ≤ T →
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun u ω ↦ if s ≤ u then f s u ω 0 0 else 0)
  /-- Almost sure inner integrability of $\|f(s, u, \omega, 0, 0)\|^2$. -/
  f0_ae_int : ∀ᵐ ω ∂P, ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) T →
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ ‖f s.toNNReal u.toNNReal ω 0 0‖ ^ 2) (Set.Icc s T)
  /-- Finite $L^2(\mathcal{D} \times \Omega; \mathcal{H})$ energy at $(0, 0)$. -/
  f0_int : MeasureTheory.Integrable
    (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ∫ u in Set.Icc s T,
      ‖f s.toNNReal u.toNNReal ω 0 0‖ ^ 2) P
  /-- Strong progressivity of $u \mapsto \mathbf{1}_{s \le u} g(s, u, \omega, 0) \circ
  \mathcal{Q}^{1/2}$. -/
  g0_prog : ∀ s : ℝ≥0, s ≤ T →
    ProbabilityTheory.IsStronglyProgressiveOn ℱ T
      (fun u ω ↦ if s ≤ u then (g s u ω 0) ∘L Q_sqrt else 0)
  /-- Pointwise $\mathcal{L}_2^0$ Hilbert–Schmidt property of $g(s, u, \omega, 0)$. -/
  g0_hs : ∀ s : ℝ≥0, s ≤ T → ∀ u : ℝ≥0, s ≤ u → u ≤ T → ∀ ω : Ω,
    ((g s u ω 0) ∘L Q_sqrt).IsHilbertSchmidt
  /-- Almost sure inner integrability of $\|g(s, u, \omega, 0)\|_{\mathcal{L}_2^0}^2$. -/
  g0_ae_int : ∀ᵐ ω ∂P, ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) T →
    MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ l2ZeroNorm Q_sqrt (g s.toNNReal u.toNNReal ω 0) ^ 2) (Set.Icc s T)
  /-- Finite $L^2(\mathcal{D} \times \Omega; \mathcal{L}_2^0)$ energy at $0$. -/
  g0_int : MeasureTheory.Integrable
    (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, ∫ u in Set.Icc s T,
      l2ZeroNorm Q_sqrt (g s.toNNReal u.toNNReal ω 0) ^ 2) P

/-- The constant $\varpi = 1 - 8 \frac{(2T)^{2\alpha}}{2\alpha - 1} c$ from
Assumption `\ref{H11}` (`main.tex:370`). -/
noncomputable def varpi (T : ℝ≥0) (α c : ℝ) : ℝ :=
  1 - 8 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) * c

/-- Unfolding equality for `varpi`. -/
theorem varpi_def (T : ℝ≥0) (α c : ℝ) :
    varpi T α c = 1 - 8 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) * c := by rfl

/-- **Assumption `\ref{H11}`** (`main.tex:369-371`): $\varpi > 0$. -/
def AssumptionH11 (T : ℝ≥0) (α c : ℝ) : Prop :=
  0 < varpi T α c

/-- Characterization of `AssumptionH11`. -/
@[simp, grind =]
theorem assumptionH11_iff {T : ℝ≥0} {α c : ℝ} :
    AssumptionH11 T α c ↔ 0 < varpi T α c := by rfl

/-- **Assumption `\ref{H3}`** (`main.tex:372-401`):
non-Lipschitz Osgood modulus $\rho : \mathbb{R}_+ \to \mathbb{R}_+$ (concave, nondecreasing,
$\rho(0) = 0$, $\rho(u) > 0$ for $u > 0$, $\int_{0+} \frac{\mathrm{d}u}{\rho(u)} = \infty$,
linear growth $\rho(u) \le a + bu$) controlling the increments of $f$ and $g$. -/
structure AssumptionH3
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H))
    (ρ : ℝ → ℝ) (a b c : ℝ) : Prop where
  /-- Nonnegativity of the $y$-Lipschitz constant $c \ge 0$. -/
  c_nonneg : 0 ≤ c
  /-- Nonnegativity of linear-growth intercept $a \ge 0$. -/
  a_nonneg : 0 ≤ a
  /-- Nonnegativity of linear-growth slope $b \ge 0$. -/
  b_nonneg : 0 ≤ b
  /-- Concavity of $\rho$ on $[0, \infty)$. -/
  rho_concave : ConcaveOn ℝ (Set.Ici 0) ρ
  /-- Monotonicity of $\rho$ on $[0, \infty)$. -/
  rho_monotone : MonotoneOn ρ (Set.Ici 0)
  /-- Nonnegativity of $\rho$ on $[0, \infty)$. -/
  rho_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ ρ u
  /-- Boundary condition $\rho(0) = 0$. -/
  rho_zero : ρ 0 = 0
  /-- Strict positivity $\rho(u) > 0$ for $u > 0$. -/
  rho_pos : ∀ u : ℝ, 0 < u → 0 < ρ u
  /-- Osgood divergence $\int_{0+} \frac{\mathrm{d}u}{\rho(u)} = \infty$. -/
  rho_osgood : ∀ δ : ℝ, 0 < δ →
    Filter.Tendsto (fun ε ↦ ∫ u in ε..δ, (ρ u)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  /-- Linear growth bound $\rho(u) \le a + bu$ on $[0, \infty)$. -/
  rho_linear_growth : ∀ u : ℝ, 0 ≤ u → ρ u ≤ a + b * u
  /-- Non-Lipschitz growth estimate for $f$ (`main.tex:375`). -/
  f_lip : ∀ t : ℝ≥0, t ≤ T → ∀ s : ℝ≥0, t ≤ s → s ≤ T →
    ∀ x x' : H, ∀ y y' : U →L[ℝ] H, ∀ᵐ ω ∂P,
      ‖f t s ω x y - f t s ω x' y'‖ ^ 2 ≤
        ρ (‖x - x'‖ ^ 2) + c * l2ZeroNorm Q_sqrt (y - y') ^ 2
  /-- Non-Lipschitz growth estimate for $g$ (`main.tex:377`). -/
  g_lip : ∀ t : ℝ≥0, t ≤ T → ∀ s : ℝ≥0, t ≤ s → s ≤ T →
    ∀ x x' : H, ∀ᵐ ω ∂P,
      l2ZeroNorm Q_sqrt (g t s ω x - g t s ω x') ^ 2 ≤ ρ (‖x - x'‖ ^ 2)

/-- Constant $C_1$ from `\eqref{constants}` (`main.tex:414`). -/
noncomputable def constC1
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (α : ℝ)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H))
    (a : ℝ) (t : ℝ≥0) : ℝ :=
  16 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) *
      ∫ ω, (∫ s in Set.Icc (t : ℝ) T, ∫ u in Set.Icc s T,
        (2 * ‖f s.toNNReal u.toNNReal ω 0 0‖ ^ 2 + 2 * a)) ∂P +
    2 * ∫ ω, (∫ s in Set.Icc (t : ℝ) T, ∫ u in Set.Icc s T,
      (2 * a + 2 * l2ZeroNorm Q_sqrt (g s.toNNReal u.toNNReal ω 0) ^ 2)) ∂P

omit [CompleteSpace H] in
/-- Unfolding equality for `constC1`. -/
theorem constC1_def
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (α : ℝ)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H))
    (a : ℝ) (t : ℝ≥0) :
    constC1 P Q_sqrt T α f g a t =
      16 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) *
          ∫ ω, (∫ s in Set.Icc (t : ℝ) T, ∫ u in Set.Icc s T,
            (2 * ‖f s.toNNReal u.toNNReal ω 0 0‖ ^ 2 + 2 * a)) ∂P +
        2 * ∫ ω, (∫ s in Set.Icc (t : ℝ) T, ∫ u in Set.Icc s T,
          (2 * a + 2 * l2ZeroNorm Q_sqrt (g s.toNNReal u.toNNReal ω 0) ^ 2)) ∂P := by rfl

/-- Constant $C_2$ from `\eqref{constants}` (`main.tex:415`). -/
noncomputable def constC2 (T : ℝ≥0) (α b : ℝ) : ℝ :=
  4 * b * (T : ℝ) * (1 + 36 * ((T : ℝ) ^ (2 * α) / (2 * α - 1)))

/-- Unfolding equality for `constC2`. -/
theorem constC2_def (T : ℝ≥0) (α b : ℝ) :
    constC2 T α b = 4 * b * (T : ℝ) * (1 + 36 * ((T : ℝ) ^ (2 * α) / (2 * α - 1))) := by rfl

/-- Constant $C_3$ from `\eqref{constants}` (`main.tex:416`). -/
noncomputable def constC3 (T : ℝ≥0) (α : ℝ) (t : ℝ≥0) : ℝ :=
  16 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) + 2 * ((T : ℝ) - (t : ℝ))

/-- Unfolding equality for `constC3`. -/
theorem constC3_def (T : ℝ≥0) (α : ℝ) (t : ℝ≥0) :
    constC3 T α t =
      16 * ((2 * (T : ℝ)) ^ (2 * α) / (2 * α - 1)) + 2 * ((T : ℝ) - (t : ℝ)) := by rfl

/-- Constant $C_4$ from `\eqref{constants}` (`main.tex:417`). -/
noncomputable def constC4
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (α : ℝ)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H))
    (ρ : ℝ → ℝ) (a b : ℝ) (t : ℝ≥0) : ℝ :=
  constC3 T α t * ρ (4 * constC1 P Q_sqrt T α f g a t * Real.exp (constC2 T α b * (T : ℝ)))

omit [CompleteSpace H] in
/-- Unfolding equality for `constC4`. -/
theorem constC4_def
    (P : Measure Ω) (Q_sqrt : U →L[ℝ] U) (T : ℝ≥0) (α : ℝ)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H))
    (ρ : ℝ → ℝ) (a b : ℝ) (t : ℝ≥0) :
    constC4 P Q_sqrt T α f g ρ a b t =
      constC3 T α t *
        ρ (4 * constC1 P Q_sqrt T α f g a t * Real.exp (constC2 T α b * (T : ℝ))) := by rfl

/-- Picard iteration sequence `\eqref{9}` (`main.tex:355-363`) in $M[0, T]$:
$(x_0(t), y_0(t, s)) = (\xi, 0)$ and for $j \ge 1$, $(x_j, y_j)$ solves the linear BSVIE with
frozen state $x_{j-1}$ and current $y_j$. -/
def IsPicardSequence
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : κ → ℝ≥0 → Ω → ℝ)
    (e : HilbertBasis κ ℝ U) (Q_sqrt : U →L[ℝ] U)
    (T : ℝ≥0) (α : ℝ) (ξ : Ω → H)
    (f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H)
    (g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H))
    (xSeq : ℕ → ℝ≥0 → Ω → H)
    (ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)) : Prop :=
  (∀ j : ℕ, IsInSpaceM ℱ P Q_sqrt 0 T (xSeq j) (ySeq j)) ∧
    (∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂P, xSeq 0 t ω = ξ ω) ∧
    (∀ t : ℝ≥0, t ≤ T → ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ᵐ ω ∂P, ySeq 0 t s ω = 0) ∧
    ∀ j : ℕ, 1 ≤ j → ∀ t : ℝ≥0, t ≤ T →
      (∀ᵐ ω ∂P, MeasureTheory.IntegrableOn
        (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) •
          f t s.toNNReal ω (xSeq (j - 1) s.toNNReal ω) (ySeq j t s.toNNReal ω))
        (Set.Icc (t : ℝ) T)) ∧
      ∃ I : ℝ≥0 → Ω → H,
        ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s ω ↦ if s ∈ Set.Ioc t T
            then ((s : ℝ) - (t : ℝ)) ^ (α - 1) •
              ((g t s ω (xSeq (j - 1) s ω) + ySeq j t s ω) ∘L Q_sqrt)
            else 0) I ∧
        (∀ᵐ ω ∂P, xSeq j t ω = ξ ω +
          (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) •
            f t s.toNNReal ω (xSeq (j - 1) s.toNNReal ω) (ySeq j t s.toNNReal ω)) +
          I T ω)

omit [CompleteSpace H] in
/-- Characterization of `IsPicardSequence`. -/
theorem isPicardSequence_iff
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {Q_sqrt : U →L[ℝ] U}
    {T : ℝ≥0} {α : ℝ} {ξ : Ω → H}
    {f : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H) → H}
    {g : ℝ≥0 → ℝ≥0 → Ω → H → (U →L[ℝ] H)}
    {xSeq : ℕ → ℝ≥0 → Ω → H}
    {ySeq : ℕ → ℝ≥0 → ℝ≥0 → Ω → (U →L[ℝ] H)} :
    IsPicardSequence ℱ P β e Q_sqrt T α ξ f g xSeq ySeq ↔
      (∀ j : ℕ, IsInSpaceM ℱ P Q_sqrt 0 T (xSeq j) (ySeq j)) ∧
        (∀ t : ℝ≥0, t ≤ T → ∀ᵐ ω ∂P, xSeq 0 t ω = ξ ω) ∧
        (∀ t : ℝ≥0, t ≤ T → ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ᵐ ω ∂P, ySeq 0 t s ω = 0) ∧
        ∀ j : ℕ, 1 ≤ j → ∀ t : ℝ≥0, t ≤ T →
          (∀ᵐ ω ∂P, MeasureTheory.IntegrableOn
            (fun s : ℝ ↦ (s - (t : ℝ)) ^ (α - 1) •
              f t s.toNNReal ω (xSeq (j - 1) s.toNNReal ω) (ySeq j t s.toNNReal ω))
            (Set.Icc (t : ℝ) T)) ∧
          ∃ I : ℝ≥0 → Ω → H,
            ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T
              (fun s ω ↦ if s ∈ Set.Ioc t T
                then ((s : ℝ) - (t : ℝ)) ^ (α - 1) •
                  ((g t s ω (xSeq (j - 1) s ω) + ySeq j t s ω) ∘L Q_sqrt)
                else 0) I ∧
            (∀ᵐ ω ∂P, xSeq j t ω = ξ ω +
              (∫ s in Set.Icc (t : ℝ) T, (s - (t : ℝ)) ^ (α - 1) •
                f t s.toNNReal ω (xSeq (j - 1) s.toNNReal ω) (ySeq j t s.toNNReal ω)) +
              I T ω) := by rfl

/-- Comparison sequence $\varphi_j(t)$ from `main.tex:523-524` ($\varphi_1(t) = C_4 (T - t)$,
$\varphi_{j+1}(t) = C_3 \int_t^T \rho(\varphi_j(s))\,\mathrm{d}s$ for $j \ge 1$). -/
noncomputable def phiSeq
    (C₃ C₄ : ℝ) (ρ : ℝ → ℝ) (T : ℝ≥0) : ℕ → ℝ≥0 → ℝ
  | 0, _ => 0
  | 1, t => C₄ * ((T : ℝ) - (t : ℝ))
  | j + 2, t => C₃ * ∫ s in Set.Icc (t : ℝ) T, ρ (phiSeq C₃ C₄ ρ T (j + 1) s.toNNReal)

/-- Evaluation of `phiSeq` at $j = 1$. -/
@[simp]
theorem phiSeq_one (C₃ C₄ : ℝ) (ρ : ℝ → ℝ) (T t : ℝ≥0) :
    phiSeq C₃ C₄ ρ T 1 t = C₄ * ((T : ℝ) - (t : ℝ)) := by rfl

/-- Evaluation of `phiSeq` at $j + 1$ for $j \ge 1$. -/
@[simp]
theorem phiSeq_succ (C₃ C₄ : ℝ) (ρ : ℝ → ℝ) (T : ℝ≥0) {j : ℕ} (hj : 1 ≤ j) (t : ℝ≥0) :
    phiSeq C₃ C₄ ρ T (j + 1) t =
      C₃ * ∫ s in Set.Icc (t : ℝ) T, ρ (phiSeq C₃ C₄ ρ T j s.toNNReal) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

/-- Difference supremum energy $\tilde{\varphi}_{j, k}(t) = \mathbf{E}\sup_{t \le s \le T}
\|x_{j+k}(s) - x_j(s)\|^2$ from `main.tex:525`. -/
noncomputable def phiTilde
    (P : Measure Ω) (T : ℝ≥0) (xSeq : ℕ → ℝ≥0 → Ω → H)
    (j k : ℕ) (t : ℝ≥0) : ℝ :=
  xSupSqNorm P t T (fun s ω ↦ xSeq (j + k) s ω - xSeq j s ω)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Unfolding equality for `phiTilde`. -/
theorem phiTilde_def
    (P : Measure Ω) (T : ℝ≥0) (xSeq : ℕ → ℝ≥0 → Ω → H)
    (j k : ℕ) (t : ℝ≥0) :
    phiTilde P T xSeq j k t =
      xSupSqNorm P t T (fun s ω ↦ xSeq (j + k) s ω - xSeq j s ω) := by rfl

/-- At the terminal horizon $t = T$, `phiSeq` vanishes for every $j \ge 1$. -/
@[simp]
theorem phiSeq_terminal (C₃ C₄ : ℝ) (ρ : ℝ → ℝ) (T : ℝ≥0) {j : ℕ} (hj : 1 ≤ j) :
    phiSeq C₃ C₄ ρ T j T = 0 := by
  rcases eq_or_lt_of_le hj with rfl | hgt
  · simp
  · obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
    have hm1 : 1 ≤ m := by omega
    subst hm
    rw [phiSeq_succ C₃ C₄ ρ T hm1 T, Set.Icc_self,
      MeasureTheory.setIntegral_measure_zero _ (measure_singleton _), mul_zero]

end AssumptionsAndPicard

end Papers.arxiv_2109_08950
