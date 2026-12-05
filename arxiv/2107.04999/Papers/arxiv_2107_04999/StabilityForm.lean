module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foued Mtiri, Abdelbaki Selmi, Cherif Zaidi,
   "On the Classification of Stable Solutions of some elliptic equations in half-space",
   arXiv:2107.04999, https://arxiv.org/abs/2107.04999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04999.Defs
import PaperLib.Analysis.PDE.HalfBallDivergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Stability Quadratic Form, Morse Index, and Weak Formulation in the Half-Space

Formalizes Remark 1.1, the half-ball weak formulation, and the Dirichlet cutoff approximation
lemma from Mtiri–Selmi–Zaidi (`arXiv:2107.04999`).

## Main declarations

* `Papers.arxiv_2107_04999.isStableSol_iff_hasMorseIndexEq_zero`,
  `Papers.arxiv_2107_04999.HasMorseIndexEq.exists_isStableOutsideCompact`: equivalence between
  stability and Morse index zero, and stability outside a compact set for finite Morse index
  solutions.
* `Papers.arxiv_2107_04999.halfBall_weak_identity`: weak integral identity on $B_{2R}^+$ for
  classical solutions of the mixed Neumann or Dirichlet–Neumann problem.
* `Papers.arxiv_2107_04999.stabilityForm_nonneg_of_isMixedDirichletSol`: nonnegativity of the
  quadratic form $Q_u(\varphi)$ for mixed Dirichlet–Neumann solutions on $C^1_c$ test functions
  vanishing on $\Sigma_2$.

## Source correspondence

From `main.tex`:

* Remark 1.1 (i)–(ii) — `isStableSol_iff_hasMorseIndexEq_zero`,
  `HasMorseIndexEq.exists_isStableOutsideCompact`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_04999

/-! ### Support, Linearity, and Integrability Helpers -/

section Helpers

/-- Measurability of the open upper half-space $\mathbb{R}^N_+$. -/
lemma measurableSet_upperHalfSpace {N : ℕ} (hN : 2 ≤ N) :
    MeasurableSet (upperHalfSpace hN) :=
  (isOpen_upperHalfSpace hN).measurableSet

private lemma measurableSet_flatBoundary {N : ℕ} (hN : 2 ≤ N) :
    MeasurableSet (flatBoundary hN) :=
  (isClosed_eq (EuclideanSpace.proj (lastIdx hN)).continuous continuous_const).measurableSet

/-- Measurability of the nonlinear boundary half-hyperplane $\Sigma_1$. -/
lemma measurableSet_sigmaOne {N : ℕ} (hN : 2 ≤ N) :
    MeasurableSet (sigmaOne hN) :=
  (measurableSet_flatBoundary hN).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (firstIdx hN)).continuous).measurableSet

private lemma measurableSet_sigmaTwo {N : ℕ} (hN : 2 ≤ N) :
    MeasurableSet (sigmaTwo hN) :=
  (measurableSet_flatBoundary hN).inter
    (isOpen_lt (EuclideanSpace.proj (firstIdx hN)).continuous continuous_const).measurableSet

/-- Measurability of the open half-ball $B_R^+$. -/
lemma measurableSet_halfBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (halfBall hN R) :=
  measurableSet_ball.inter (measurableSet_upperHalfSpace hN)

/-- Measurability of the open upper half-annulus $A_R^+$. -/
lemma measurableSet_halfAnnulus {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (halfAnnulus hN R) := by
  have heq : halfAnnulus hN R = upperHalfSpace hN ∩ ({x | R < ‖x‖} ∩ {x | ‖x‖ < 2 * R}) := by
    ext x; simp [halfAnnulus_def]
  rw [heq]
  exact (measurableSet_upperHalfSpace hN).inter
    ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet)

/-- Measurability of the flat boundary disk $\Sigma_1 \cap B_R$. -/
lemma measurableSet_sigmaOneBall {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    MeasurableSet (sigmaOneBall hN R) :=
  measurableSet_ball.inter (measurableSet_sigmaOne hN)

/-- Continuity on $\overline{\mathbb{R}^N_+}$ implies integrability on every half-ball $B_R^+$. -/
lemma integrableOn_halfBall_of_continuousOn {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f (closedUpperHalfSpace hN)) :
    IntegrableOn f (halfBall hN R) :=
  ((hf.mono inter_subset_right).integrableOn_compact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).inter_right
      (isClosed_closedUpperHalfSpace hN))).mono_set
    (inter_subset_inter Metric.ball_subset_closedBall
      (upperHalfSpace_subset_closedUpperHalfSpace hN))

/-- A $C^1(\overline{\mathbb{R}^N_+})$ function admits a globally continuous vector field
extending its gradient on $\mathbb{R}^N_+$. -/
lemma exists_continuous_gradient_ext {N : ℕ} (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 1 u (closedUpperHalfSpace hN)) :
    ∃ guExt : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      Continuous guExt ∧ ∀ x ∈ upperHalfSpace hN, guExt x = gradient u x := by
  have hcl : {x : EuclideanSpace ℝ (Fin N) | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} =
      closedUpperHalfSpace hN := (closedUpperHalfSpace_eq_setOf_inner_nonneg hN).symm
  obtain ⟨uExt, huExt, huExt_eq⟩ :=
    EllipticPDE.exists_contDiff_one_eqOn_closedHalfSpace (norm_inwardUnitNormal hN) (hcl ▸ hu)
  rw [hcl] at huExt_eq
  refine ⟨gradient uExt,
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      (huExt.continuous_fderiv one_ne_zero), fun x hx ↦ ?_⟩
  have hev : uExt =ᶠ[𝓝 x] u := by
    filter_upwards [(isOpen_upperHalfSpace hN).mem_nhds hx] with y hy
    exact huExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hy)
  simp only [_root_.gradient, hev.fderiv_eq]

/-- Squared gradient norm of a $C^1(\overline{\mathbb{R}^N_+})$ function is integrable on
every half-ball $B_R^+$. -/
lemma integrableOn_halfBall_gradient_sq {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 1 u (closedUpperHalfSpace hN)) :
    IntegrableOn (fun x ↦ ‖gradient u x‖ ^ 2) (halfBall hN R) := by
  obtain ⟨guExt, hgu_cont, hgu_eq⟩ := exists_continuous_gradient_ext hN hu
  exact (integrableOn_halfBall_of_continuousOn hN R (hgu_cont.norm.pow 2).continuousOn).congr_fun
    (fun x hx ↦ show ‖guExt x‖ ^ 2 = ‖gradient u x‖ ^ 2 by rw [hgu_eq x hx.2])
    (measurableSet_halfBall hN R)

private lemma integrableOn_halfBall_inner_gradient {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {u phi : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 1 u (closedUpperHalfSpace hN))
    (hphi : ContDiffOn ℝ 1 phi (closedUpperHalfSpace hN)) :
    IntegrableOn (fun x ↦ ⟪gradient u x, gradient phi x⟫_ℝ) (halfBall hN R) := by
  obtain ⟨guExt, hgu_cont, hgu_eq⟩ := exists_continuous_gradient_ext hN hu
  obtain ⟨gphiExt, hgphi_cont, hgphi_eq⟩ := exists_continuous_gradient_ext hN hphi
  exact (integrableOn_halfBall_of_continuousOn hN R (hgu_cont.inner
    hgphi_cont).continuousOn).congr_fun
    (fun x hx ↦ show ⟪guExt x, gphiExt x⟫_ℝ = _ by rw [hgu_eq x hx.2, hgphi_eq x hx.2])
    (measurableSet_halfBall hN R)

private lemma integrableOn_flatBoundary_continuous_compactSupport {N : ℕ} (hN : 2 ≤ N)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    IntegrableOn g (flatBoundary hN) μHE[N - 1] := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1 = N - 1 := by simp
  rw [flatBoundary_eq_setOf_inner_zero hN, ← hdim]
  exact TauCeti.integrableOn_setOf_inner_eq (norm_inwardUnitNormal hN) 0 hg hgc

/-- Globally continuous functions are integrable on $\Sigma_1 \cap B_R$ with respect to
$(N - 1)$-dimensional Hausdorff measure. -/
lemma integrableOn_sigmaOneBall_of_continuous {N : ℕ} (hN : 2 ≤ N) (R : ℝ)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g) :
    IntegrableOn g (sigmaOneBall hN R) μHE[N - 1] := by
  obtain ⟨_, _, hcut⟩ :=
    EllipticPDE.exists_smooth_radial_ball_cutoff (E := EuclideanSpace ℝ (Fin N))
  obtain ⟨χ, hχ_cd, hχ_supp, _, _, hχ_one, _, _⟩ :=
    hcut (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  refine ((integrableOn_flatBoundary_continuous_compactSupport hN
    (hχ_cd.continuous.mul hg) hχ_supp.mul_right).mono_set
    fun _ (hx : _ ∈ Metric.ball 0 R ∩ sigmaOne hN) ↦
      ((mem_sigmaOne_iff hN).mp hx.2).1).congr_fun
    (fun x (hx : x ∈ Metric.ball 0 R ∩ sigmaOne hN) ↦ ?_) (measurableSet_sigmaOneBall hN R)
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
  change χ x * g x = g x
  rw [hχ_one x (hxR.le.trans (le_max_left R 1)), one_mul]

private lemma halfSpaceSupport_zero {N : ℕ} (hN : 2 ≤ N) : halfSpaceSupport hN 0 = ∅ := by
  simp [halfSpaceSupport_def]

private lemma halfSpaceSupport_smul_subset {N : ℕ} (hN : 2 ≤ N) (c : ℝ)
    (phi : EuclideanSpace ℝ (Fin N) → ℝ) :
    halfSpaceSupport hN (c • phi) ⊆ halfSpaceSupport hN phi := by
  refine closure_mono fun x hx ↦ ⟨hx.1, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hx
  exact hx.2.2

private lemma halfSpaceSupport_add_subset {N : ℕ} (hN : 2 ≤ N)
    (psi phi : EuclideanSpace ℝ (Fin N) → ℝ) :
    halfSpaceSupport hN (psi + phi) ⊆ halfSpaceSupport hN psi ∪ halfSpaceSupport hN phi := by
  rw [halfSpaceSupport_def, halfSpaceSupport_def, halfSpaceSupport_def, ← closure_union]
  refine closure_mono fun x hx ↦ ?_
  by_cases hpsi : psi x = 0
  · exact Or.inr ⟨hx.1, fun hphi ↦ hx.2 (by simp [hpsi, hphi])⟩
  · exact Or.inl ⟨hx.1, hpsi⟩

private lemma isNeumannTestFun_zero {N : ℕ} (hN : 2 ≤ N) : IsNeumannTestFun hN 0 :=
  ⟨contDiffOn_const, by simp [halfSpaceSupport_zero]⟩

private lemma isNeumannTestFun_smul {N : ℕ} (hN : 2 ≤ N) (c : ℝ)
    {phi : EuclideanSpace ℝ (Fin N) → ℝ} (hphi : IsNeumannTestFun hN phi) :
    IsNeumannTestFun hN (c • phi) :=
  ⟨contDiffOn_const.smul hphi.1,
    hphi.2.of_isClosed_subset isClosed_closure (halfSpaceSupport_smul_subset hN c phi)⟩

private lemma isNeumannTestFun_add {N : ℕ} (hN : 2 ≤ N) {psi phi : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpsi : IsNeumannTestFun hN psi) (hphi : IsNeumannTestFun hN phi) :
    IsNeumannTestFun hN (psi + phi) :=
  ⟨hpsi.1.add hphi.1,
    (hpsi.2.union hphi.2).of_isClosed_subset isClosed_closure
      (halfSpaceSupport_add_subset hN psi phi)⟩

private lemma isDirichletTestFun_zero {N : ℕ} (hN : 2 ≤ N) : IsDirichletTestFun hN 0 :=
  ⟨isNeumannTestFun_zero hN, by simp [halfSpaceSupport_zero]⟩

private lemma isDirichletTestFun_smul {N : ℕ} (hN : 2 ≤ N) (c : ℝ)
    {phi : EuclideanSpace ℝ (Fin N) → ℝ} (hphi : IsDirichletTestFun hN phi) :
    IsDirichletTestFun hN (c • phi) :=
  ⟨isNeumannTestFun_smul hN c hphi.1, (halfSpaceSupport_smul_subset hN c phi).trans hphi.2⟩

private lemma isDirichletTestFun_add {N : ℕ} (hN : 2 ≤ N) {psi phi : EuclideanSpace ℝ (Fin N) → ℝ}
    (hpsi : IsDirichletTestFun hN psi) (hphi : IsDirichletTestFun hN phi) :
    IsDirichletTestFun hN (psi + phi) :=
  ⟨isNeumannTestFun_add hN hpsi.1 hphi.1,
    (halfSpaceSupport_add_subset hN psi phi).trans (union_subset hpsi.2 hphi.2)⟩

private lemma eq_zero_of_notMem_halfSpaceSupport {N : ℕ} (hN : 2 ≤ N)
    {phi : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hxH : x ∈ closedUpperHalfSpace hN) (hxS : x ∉ halfSpaceSupport hN phi) : phi x = 0 := by
  by_contra hne; exact hxS (subset_closure ⟨hxH, hne⟩)

private lemma gradient_eq_zero_of_notMem_halfSpaceSupport {N : ℕ} (hN : 2 ≤ N)
    {phi : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hxU : x ∈ upperHalfSpace hN) (hxS : x ∉ halfSpaceSupport hN phi) :
    gradient phi x = 0 := by
  have hev : phi =ᶠ[𝓝 x] 0 := by
    filter_upwards [((isOpen_upperHalfSpace hN).inter isClosed_closure.isOpen_compl).mem_nhds
      ⟨hxU, hxS⟩] with y hy
    exact eq_zero_of_notMem_halfSpaceSupport hN
      (upperHalfSpace_subset_closedUpperHalfSpace hN hy.1) hy.2
  simp [_root_.gradient, hev.fderiv_eq, fderiv_zero]

private lemma stabilityForm_integrands_integrable {N : ℕ} (hN : 2 ≤ N) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) {u phi : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN)) (hphi : IsNeumannTestFun hN phi) :
    IntegrableOn (fun x ↦ ‖gradient phi x‖ ^ 2) (upperHalfSpace hN) ∧
    IntegrableOn (fun x ↦ phi x ^ 2) (upperHalfSpace hN) ∧
    IntegrableOn (fun x ↦ |u x| ^ (p - 1) * phi x ^ 2) (upperHalfSpace hN) ∧
    IntegrableOn (fun x ↦ |u x| ^ (q - 1) * phi x ^ 2) (sigmaOne hN) μHE[N - 1] := by
  have hcl : {x : EuclideanSpace ℝ (Fin N) | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} =
      closedUpperHalfSpace hN := (closedUpperHalfSpace_eq_setOf_inner_nonneg hN).symm
  obtain ⟨uExt, huExt, huExt_eq⟩ :=
    EllipticPDE.exists_contDiff_two_eqOn_closedHalfSpace (norm_inwardUnitNormal hN) (hcl ▸ hu)
  obtain ⟨phiExt, hphiExt, hphiExt_eq⟩ :=
    EllipticPDE.exists_contDiff_one_eqOn_closedHalfSpace (norm_inwardUnitNormal hN) (hcl ▸ hphi.1)
  rw [hcl] at huExt_eq hphiExt_eq
  obtain ⟨R, hR_sub⟩ := hphi.2.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let R₁ := max R 1
  have hsub_ball : halfSpaceSupport hN phi ⊆ Metric.closedBall 0 R₁ :=
    hR_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  obtain ⟨_, _, hcut⟩ :=
    EllipticPDE.exists_smooth_radial_ball_cutoff (E := EuclideanSpace ℝ (Fin N))
  obtain ⟨χ, hχ_cd, hχ_supp, _, _, hχ_one, _, _⟩ :=
    hcut (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  have hgradExt_cont : Continuous (gradient phiExt) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      (hphiExt.continuous_fderiv one_ne_zero)
  have hU_grad : ∀ x ∈ upperHalfSpace hN,
      ‖gradient phi x‖ ^ 2 = χ x * ‖gradient phiExt x‖ ^ 2 := by
    intro x hx
    have hev : phi =ᶠ[𝓝 x] phiExt := by
      filter_upwards [(isOpen_upperHalfSpace hN).mem_nhds hx] with y hy
      exact (hphiExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hy)).symm
    have hgeq : gradient phi x = gradient phiExt x := by simp only [_root_.gradient, hev.fderiv_eq]
    by_cases hxS : x ∈ halfSpaceSupport hN phi
    · have hxb : ‖x‖ ≤ R₁ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball hxS
      rw [hgeq, hχ_one x hxb, one_mul]
    · have hg0 := gradient_eq_zero_of_notMem_halfSpaceSupport hN hx hxS
      have hgExt0 : gradient phiExt x = 0 := hgeq.symm.trans hg0
      simp [hg0, hgExt0]
  have hC_val : ∀ x ∈ closedUpperHalfSpace hN, phi x ^ 2 = χ x * phiExt x ^ 2 := by
    intro x hx
    by_cases hxS : x ∈ halfSpaceSupport hN phi
    · have hxb : ‖x‖ ≤ R₁ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball hxS
      rw [hphiExt_eq hx, hχ_one x hxb, one_mul]
    · have hv0 := eq_zero_of_notMem_halfSpaceSupport hN hx hxS
      have hvExt0 : phiExt x = 0 := (hphiExt_eq hx).trans hv0
      simp [hv0, hvExt0]
  have hp_cont : Continuous fun x ↦ |uExt x| ^ (p - 1) * (χ x * phiExt x ^ 2) :=
    ((huExt.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      (hχ_cd.continuous.mul (hphiExt.continuous.pow 2)))
  have hq_cont : Continuous fun x ↦ |uExt x| ^ (q - 1) * (χ x * phiExt x ^ 2) :=
    ((huExt.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      (hχ_cd.continuous.mul (hphiExt.continuous.pow 2)))
  refine ⟨
    ((hχ_cd.continuous.mul (hgradExt_cont.norm.pow 2)).integrable_of_hasCompactSupport
      hχ_supp.mul_right).integrableOn.congr_fun
      (fun x hx ↦ (hU_grad x hx).symm) (measurableSet_upperHalfSpace hN),
    ((hχ_cd.continuous.mul (hphiExt.continuous.pow 2)).integrable_of_hasCompactSupport
      hχ_supp.mul_right).integrableOn.congr_fun
      (fun x hx ↦ (hC_val x (upperHalfSpace_subset_closedUpperHalfSpace hN hx)).symm)
      (measurableSet_upperHalfSpace hN),
    (hp_cont.integrable_of_hasCompactSupport (hχ_supp.mul_right).mul_left).integrableOn.congr_fun
      (fun x hx ↦ ?_) (measurableSet_upperHalfSpace hN),
    ((integrableOn_flatBoundary_continuous_compactSupport hN hq_cont
      (hχ_supp.mul_right).mul_left).mono_set
      fun _ hx ↦ ((mem_sigmaOne_iff hN).mp hx).1).congr_fun (fun x hx ↦ ?_)
      (measurableSet_sigmaOne hN)⟩
  · have hxC := upperHalfSpace_subset_closedUpperHalfSpace hN hx
    change |uExt x| ^ (p - 1) * (χ x * phiExt x ^ 2) = |u x| ^ (p - 1) * phi x ^ 2
    rw [huExt_eq hxC, ← hC_val x hxC]
  · have hxC := sigmaOne_subset_closedUpperHalfSpace hN hx
    change |uExt x| ^ (q - 1) * (χ x * phiExt x ^ 2) = |u x| ^ (q - 1) * phi x ^ 2
    rw [huExt_eq hxC, ← hC_val x hxC]

private lemma stabilityForm_zero_value {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : stabilityForm hN p q lam u 0 = 0 := by
  have hg0 : ∀ x, gradient (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := fun x ↦ by
    simp [_root_.gradient, fderiv_zero]
  simp [stabilityForm_def]

private lemma fderiv_const_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) : fderiv ℝ (c • f) x = c • fderiv ℝ f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [zero_smul, fderiv_zero]
  · by_cases hf : DifferentiableAt ℝ f x
    · exact ((hf.hasFDerivAt).const_smul c).fderiv
    · have hcf : ¬DifferentiableAt ℝ (c • f) x := fun hdiff ↦ hf (by
        have heq : f = c⁻¹ • (c • f) := by ext y; simp [inv_mul_cancel_left₀ hc]
        exact heq ▸ hdiff.const_smul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf,
        smul_zero]

private lemma stabilityForm_smul {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u phi : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ) :
    stabilityForm hN p q lam u (c • phi) = c ^ 2 * stabilityForm hN p q lam u phi := by
  have hgrad : ∀ x, ‖gradient (c • phi) x‖ ^ 2 = c ^ 2 * ‖gradient phi x‖ ^ 2 := fun x ↦ by
    simp only [_root_.gradient, fderiv_const_smul_real, map_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [stabilityForm_def, hgrad, Pi.smul_apply, smul_eq_mul, mul_pow]
  have h2 : (∫ x in sigmaOne hN, |u x| ^ (q - 1) * (c ^ 2 * phi x ^ 2) ∂μHE[N - 1]) =
      c ^ 2 * ∫ x in sigmaOne hN, |u x| ^ (q - 1) * phi x ^ 2 ∂μHE[N - 1] := by
    rw [← integral_const_mul]; congr 1 with x; ring
  have h4 : (∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * (c ^ 2 * phi x ^ 2)) =
      c ^ 2 * ∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * phi x ^ 2 := by
    rw [← integral_const_mul]; congr 1 with x; ring
  rw [integral_const_mul, integral_const_mul, h2, h4]; ring

private lemma stabilityForm_eq_zero_of_eqOn {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u phi : EuclideanSpace ℝ (Fin N) → ℝ) (h0 : ∀ x ∈ closedUpperHalfSpace hN, phi x = 0) :
    stabilityForm hN p q lam u phi = 0 := by
  have hU : ∀ x ∈ upperHalfSpace hN, phi x = 0 ∧ gradient phi x = 0 := by
    intro x hx
    have hev : phi =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_upperHalfSpace hN).mem_nhds hx] with y hy
      exact h0 y (upperHalfSpace_subset_closedUpperHalfSpace hN hy)
    exact ⟨h0 x (upperHalfSpace_subset_closedUpperHalfSpace hN hx),
      by simp [_root_.gradient, hev.fderiv_eq, fderiv_zero]⟩
  have h1 : ∫ x in upperHalfSpace hN, ‖gradient phi x‖ ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hU x hx).2]
  have h2 : ∫ x in sigmaOne hN, |u x| ^ (q - 1) * phi x ^ 2 ∂μHE[N - 1] = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp [h0 x (sigmaOne_subset_closedUpperHalfSpace hN hx)]
  have h3 : ∫ x in upperHalfSpace hN, phi x ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hU x hx).1]
  have h4 : ∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * phi x ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [(hU x hx).1]
  simp [stabilityForm_def, h1, h2, h3, h4]

private lemma stabilityForm_add_of_disjoint_support {N : ℕ} (hN : 2 ≤ N) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (lam : ℝ) {u psi phi : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN))
    (hpsi : IsNeumannTestFun hN psi) (hphi : IsNeumannTestFun hN phi)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsClosed K)
    (hpsiK : halfSpaceSupport hN psi ⊆ K) (hphiK : Disjoint (halfSpaceSupport hN phi) K) :
    stabilityForm hN p q lam u (psi + phi) =
      stabilityForm hN p q lam u psi + stabilityForm hN p q lam u phi := by
  obtain ⟨hg_psi, hv_psi, hp_psi, hq_psi⟩ := stabilityForm_integrands_integrable hN hp hq hu hpsi
  obtain ⟨hg_phi, hv_phi, hp_phi, hq_phi⟩ := stabilityForm_integrands_integrable hN hp hq hu hphi
  have hU_pt : ∀ x ∈ upperHalfSpace hN,
      (‖gradient (psi + phi) x‖ ^ 2 = ‖gradient psi x‖ ^ 2 + ‖gradient phi x‖ ^ 2) ∧
      ((psi x + phi x) ^ 2 = psi x ^ 2 + phi x ^ 2) := by
    intro x hx
    have hxC := upperHalfSpace_subset_closedUpperHalfSpace hN hx
    by_cases hxK : x ∈ K
    · have hxS : x ∉ halfSpaceSupport hN phi := Set.disjoint_right.mp hphiK hxK
      have hev : (psi + phi) =ᶠ[𝓝 x] psi := by
        filter_upwards [((isOpen_upperHalfSpace hN).inter
          isClosed_closure.isOpen_compl).mem_nhds ⟨hx, hxS⟩] with y hy
        simp [eq_zero_of_notMem_halfSpaceSupport hN
          (upperHalfSpace_subset_closedUpperHalfSpace hN hy.1) hy.2]
      simp [show gradient (psi + phi) x = gradient psi x by simp [_root_.gradient, hev.fderiv_eq],
        gradient_eq_zero_of_notMem_halfSpaceSupport hN hx hxS,
        eq_zero_of_notMem_halfSpaceSupport hN hxC hxS]
    · have hxS : x ∉ halfSpaceSupport hN psi := fun hmem ↦ hxK (hpsiK hmem)
      have hev : (psi + phi) =ᶠ[𝓝 x] phi := by
        filter_upwards [((isOpen_upperHalfSpace hN).inter hK.isOpen_compl).mem_nhds ⟨hx, hxK⟩]
          with y hy
        simp [eq_zero_of_notMem_halfSpaceSupport hN
          (upperHalfSpace_subset_closedUpperHalfSpace hN hy.1) (fun hmem ↦ hy.2 (hpsiK hmem))]
      simp [show gradient (psi + phi) x = gradient phi x by simp [_root_.gradient, hev.fderiv_eq],
        gradient_eq_zero_of_notMem_halfSpaceSupport hN hx hxS,
        eq_zero_of_notMem_halfSpaceSupport hN hxC hxS]
  have hS_pt : ∀ x ∈ sigmaOne hN, (psi x + phi x) ^ 2 = psi x ^ 2 + phi x ^ 2 := by
    intro x hx; have hxC := sigmaOne_subset_closedUpperHalfSpace hN hx
    by_cases hxK : x ∈ K
    · simp [eq_zero_of_notMem_halfSpaceSupport hN hxC (Set.disjoint_right.mp hphiK hxK)]
    · simp [eq_zero_of_notMem_halfSpaceSupport hN hxC (fun hmem ↦ hxK (hpsiK hmem))]
  have h1 := (setIntegral_congr_fun (measurableSet_upperHalfSpace hN)
    fun x hx ↦ (hU_pt x hx).1).trans (integral_add hg_psi hg_phi)
  have h2 : (∫ x in sigmaOne hN, |u x| ^ (q - 1) * (psi + phi) x ^ 2 ∂μHE[N - 1]) =
      (∫ x in sigmaOne hN, |u x| ^ (q - 1) * psi x ^ 2 ∂μHE[N - 1]) +
      (∫ x in sigmaOne hN, |u x| ^ (q - 1) * phi x ^ 2 ∂μHE[N - 1]) :=
    (setIntegral_congr_fun (measurableSet_sigmaOne hN) fun x hx ↦ by
      dsimp only [Pi.add_apply]; rw [hS_pt x hx]; ring).trans (integral_add hq_psi hq_phi)
  have h3 : (∫ x in upperHalfSpace hN, (psi + phi) x ^ 2) =
      (∫ x in upperHalfSpace hN, psi x ^ 2) + (∫ x in upperHalfSpace hN, phi x ^ 2) :=
    (setIntegral_congr_fun (measurableSet_upperHalfSpace hN)
      fun x hx ↦ (hU_pt x hx).2).trans (integral_add hv_psi hv_phi)
  have h4 : (∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * (psi + phi) x ^ 2) =
      (∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * psi x ^ 2) +
      (∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * phi x ^ 2) :=
    (setIntegral_congr_fun (measurableSet_upperHalfSpace hN) fun x hx ↦ by
      dsimp only [Pi.add_apply]; rw [(hU_pt x hx).2]; ring).trans (integral_add hp_psi hp_phi)
  rw [stabilityForm_def, stabilityForm_def, stabilityForm_def, h1, h2, h3, h4]
  ring

private lemma setIntegral_inter_ball_eq {N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : MeasurableSet S) {f : EuclideanSpace ℝ (Fin N) → ℝ} {R : ℝ}
    (hsupp : ∀ x ∈ S, x ∉ Metric.ball 0 R → f x = 0) :
    (∫ x in S, f x ∂μ) = ∫ x in Metric.ball 0 R ∩ S, f x ∂μ := by
  rw [inter_comm, ← setIntegral_indicator measurableSet_ball]
  refine setIntegral_congr_fun hS fun x hx ↦ ?_
  by_cases hxb : x ∈ Metric.ball 0 R <;> simp [hxb, hsupp x hx]

/-- Restriction of the stability quadratic form $Q_u(\varphi)$ to the half-ball $B_R^+$ and
flat boundary disk $\Sigma_1 \cap B_R$ when $\varphi$ vanishes outside $B_R$. -/
lemma stabilityForm_eq_halfBall_of_supp {N : ℕ} (hN : 2 ≤ N) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (lam : ℝ) {u phi : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN)) (hphi : IsNeumannTestFun hN phi)
    {R : ℝ} (hsupp : ∀ x ∈ closedUpperHalfSpace hN, x ∉ Metric.ball 0 R → phi x = 0) :
    stabilityForm hN p q lam u phi =
      (∫ x in halfBall hN R, ‖gradient phi x‖ ^ 2) -
      q * (∫ x in sigmaOneBall hN R, |u x| ^ (q - 1) * phi x ^ 2 ∂μHE[N - 1]) +
      lam * (∫ x in halfBall hN R, phi x ^ 2) -
      p * (∫ x in halfBall hN R, |u x| ^ (p - 1) * phi x ^ 2) := by
  have _ := stabilityForm_integrands_integrable hN hp hq hu hphi
  have hU_sub := upperHalfSpace_subset_closedUpperHalfSpace hN
  obtain ⟨gphi, hgphi_cont, hgphi_eq⟩ := exists_continuous_gradient_ext hN hphi.1
  have h1 := setIntegral_inter_ball_eq (μ := volume) (measurableSet_upperHalfSpace hN)
    (f := fun x ↦ ‖gradient phi x‖ ^ 2) (R := R) fun x hx hxb ↦ by
      have hg0 : gphi x = 0 := by
        have hnot_ball : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R := hxb
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot_ball
        have ht_lim : Tendsto (fun t : ℝ ↦ (1 + t) • x) (𝓝[>] 0) (𝓝 x) := by
          have hc : Continuous (fun t : ℝ ↦ (1 + t) • x) :=
            (continuous_const.add continuous_id).smul continuous_const
          simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        have ht_zero : (fun t : ℝ ↦ gphi ((1 + t) • x)) =ᶠ[𝓝[>] 0] 0 := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have hx_ne : x ≠ 0 := by rintro rfl; simp at hx
          have hyU : (1 + t) • x ∈ upperHalfSpace hN := by
            simp only [mem_upperHalfSpace_iff, PiLp.smul_apply, smul_eq_mul]
            exact mul_pos (by linarith) ((mem_upperHalfSpace_iff hN).mp hx)
          have hy_out : R < ‖(1 + t) • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
            have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
            nlinarith
          have hev : phi =ᶠ[𝓝 ((1 + t) • x)] 0 := by
            have hopen : IsOpen (upperHalfSpace hN ∩ {y : EuclideanSpace ℝ (Fin N) | R < ‖y‖}) :=
              (isOpen_upperHalfSpace hN).inter (isOpen_lt continuous_const continuous_norm)
            filter_upwards [hopen.mem_nhds ⟨hyU, hy_out⟩] with y hy
            exact hsupp y (hU_sub hy.1) (by
              rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hy.2.le)
          rw [hgphi_eq _ hyU]
          simp [_root_.gradient, hev.fderiv_eq]
        exact tendsto_nhds_unique (hgphi_cont.continuousAt.tendsto.comp ht_lim)
          (tendsto_const_nhds.congr' ht_zero.symm)
      rw [← hgphi_eq x hx, hg0, norm_zero, zero_pow two_ne_zero]
  have h2 := setIntegral_inter_ball_eq (μ := μHE[N - 1]) (measurableSet_sigmaOne hN)
    (f := fun x ↦ |u x| ^ (q - 1) * phi x ^ 2) (R := R) fun x hx hxb ↦ by
      simp [hsupp x (sigmaOne_subset_closedUpperHalfSpace hN hx) hxb]
  have h3 := setIntegral_inter_ball_eq (μ := volume) (measurableSet_upperHalfSpace hN)
    (f := fun x ↦ phi x ^ 2) (R := R) fun x hx hxb ↦ by simp [hsupp x (hU_sub hx) hxb]
  have h4 := setIntegral_inter_ball_eq (μ := volume) (measurableSet_upperHalfSpace hN)
    (f := fun x ↦ |u x| ^ (p - 1) * phi x ^ 2) (R := R) fun x hx hxb ↦ by
      simp [hsupp x (hU_sub hx) hxb]
  rw [stabilityForm_def, halfBall_def, sigmaOneBall_def, h1, h2, h3, h4]

end Helpers

/-! ### Remark 1.1: Stability and Finite Morse Index -/

section Remark1_1

private lemma stable_iff_morseIndexZero_aux {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (P : (EuclideanSpace ℝ (Fin N) → ℝ) → Prop)
    (hP_zero : P 0) (hP_smul : ∀ c : ℝ, ∀ phi, P phi → P (c • phi)) :
    (∀ phi, P phi → 0 ≤ stabilityForm hN p q lam u phi) ↔
      ((∃ X : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
          Module.finrank ℝ X = 0 ∧ (∀ phi ∈ X, P phi) ∧
          (∀ phi ∈ X, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) ∧
        ∀ M : ℕ, 0 < M → ¬∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
          Module.finrank ℝ Y = M ∧ (∀ phi ∈ Y, P phi) ∧
          (∀ phi ∈ Y, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) := by
  constructor
  · intro hst
    refine ⟨⟨⊥, finrank_bot ℝ _, fun phi hphi ↦ ?_, fun phi hphi hne ↦ ?_⟩, fun M hM hY ↦ ?_⟩
    · rw [Submodule.mem_bot] at hphi; simpa [hphi] using hP_zero
    · rw [Submodule.mem_bot] at hphi; exact absurd hphi hne
    · obtain ⟨Y, hY_dim, hY_test, hY_neg⟩ := hY
      have hpos : 0 < Module.finrank ℝ Y := hY_dim ▸ hM
      have : FiniteDimensional ℝ Y := Module.finite_of_finrank_pos hpos
      have : Nontrivial Y := Module.finrank_pos_iff.mp hpos
      obtain ⟨⟨phi, hphiY⟩, hne⟩ := exists_ne (0 : Y)
      exact not_lt_of_ge (hst phi (hY_test phi hphiY))
        (hY_neg phi hphiY fun h0 ↦ hne (Subtype.ext h0))
  · rintro ⟨_, hmax⟩ phi hphi
    by_contra hlt; push Not at hlt
    have hphi0 : phi ≠ 0 := by
      rintro rfl; rw [stabilityForm_zero_value] at hlt; exact lt_irrefl 0 hlt
    refine hmax 1 zero_lt_one ⟨Submodule.span ℝ {phi}, finrank_span_singleton hphi0,
      fun psi hpsi ↦ ?_, fun psi hpsi hne ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hpsi; exact hP_smul c phi hphi
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hpsi
      have hc : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
      rw [stabilityForm_smul]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hlt

/-- **Remark 1.1 (i).** A classical solution $u$ of the mixed Neumann or Dirichlet–Neumann
problem is stable if and only if its Morse index equals $0$. -/
theorem isStableSol_iff_hasMorseIndexEq_zero {N : ℕ} (hN : 2 ≤ N) (p q lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsStableSol hN p q lam u ↔ HasMorseIndexEq hN p q lam u 0 := by
  simp only [IsStableSol_def, HasMorseIndexEq_def]
  exact or_congr
    (and_congr_right fun _ ↦ stable_iff_morseIndexZero_aux hN p q lam u (IsNeumannTestFun hN)
      (isNeumannTestFun_zero hN) (fun c _ h ↦ isNeumannTestFun_smul hN c h))
    (and_congr_right fun _ ↦ stable_iff_morseIndexZero_aux hN p q lam u (IsDirichletTestFun hN)
      (isDirichletTestFun_zero hN) (fun c _ h ↦ isDirichletTestFun_smul hN c h))

private lemma exists_isStableOutsideCompact_aux {N : ℕ} (hN : 2 ≤ N) {p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (lam : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace hN)) {K : ℕ}
    (P : (EuclideanSpace ℝ (Fin N) → ℝ) → Prop)
    (hP_N : ∀ phi, P phi → IsNeumannTestFun hN phi)
    (hP_smul : ∀ c : ℝ, ∀ phi, P phi → P (c • phi))
    (hP_add : ∀ psi phi, P psi → P phi → P (psi + phi))
    (hX_ex : ∃ X : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
      Module.finrank ℝ X = K ∧ (∀ phi ∈ X, P phi) ∧
      (∀ phi ∈ X, phi ≠ 0 → stabilityForm hN p q lam u phi < 0))
    (hmax : ∀ M : ℕ, K < M → ¬∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin N) → ℝ),
      Module.finrank ℝ Y = M ∧ (∀ phi ∈ Y, P phi) ∧
      (∀ phi ∈ Y, phi ≠ 0 → stabilityForm hN p q lam u phi < 0)) :
    ∃ Kset : Set (EuclideanSpace ℝ (Fin N)),
      IsCompact Kset ∧ ∀ phi, P phi ∧ Disjoint (halfSpaceSupport hN phi) Kset →
        0 ≤ stabilityForm hN p q lam u phi := by
  obtain ⟨X, hX_dim, hX_test, hX_neg⟩ := hX_ex
  have : FiniteDimensional ℝ X := by
    let b := Module.Free.chooseBasis ℝ X
    by_contra hnotfin
    have hinf : Infinite (Module.Free.ChooseBasisIndex ℝ X) := by
      rw [← not_finite_iff_infinite]
      exact fun hfin ↦ hnotfin (Module.Finite.of_basis b)
    let emb : Fin (K + 1) ↪ Module.Free.ChooseBasisIndex ℝ X :=
      Fin.valEmbedding.trans (Infinite.natEmbedding _)
    let v : Fin (K + 1) → EuclideanSpace ℝ (Fin N) → ℝ := fun i ↦ (b (emb i) : _)
    have hv_li : LinearIndependent ℝ v :=
      (LinearMap.linearIndependent_iff X.subtype (Submodule.ker_subtype X)).mpr
        (b.linearIndependent.comp emb emb.injective)
    let Y := Submodule.span ℝ (Set.range v)
    have hYX : Y ≤ X := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b (emb i)).2)
    refine hmax (K + 1) (Nat.lt_succ_self K)
      ⟨Y, (finrank_span_eq_card hv_li).trans (Fintype.card_fin (K + 1)),
        fun phi hphi ↦ hX_test phi (hYX hphi),
        fun phi hphi hne ↦ hX_neg phi (hYX hphi) hne⟩
  have hX_supp_ex : ∃ Kset : Set (EuclideanSpace ℝ (Fin N)),
      IsCompact Kset ∧ ∀ psi ∈ X, halfSpaceSupport hN psi ⊆ Kset := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · refine ⟨∅, isCompact_empty, fun psi hpsi ↦ ?_⟩
      rw [Submodule.finrank_eq_zero.mp hX_dim, Submodule.mem_bot] at hpsi
      simp [hpsi, halfSpaceSupport_zero]
    · let B : Module.Basis (Fin K) ℝ X := Module.finBasisOfFinrankEq ℝ X hX_dim
      refine ⟨⋃ i : Fin K, halfSpaceSupport hN (B i : EuclideanSpace ℝ (Fin N) → ℝ),
        isCompact_iUnion fun i ↦ (hP_N _ (hX_test _ (B i).2)).2, fun psi hpsi ↦ ?_⟩
      have hfun : psi =
          ∑ i : Fin K, B.repr ⟨psi, hpsi⟩ i • (B i : EuclideanSpace ℝ (Fin N) → ℝ) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (B.sum_repr ⟨psi, hpsi⟩).symm
      rw [hfun, halfSpaceSupport_def]
      refine closure_minimal (fun x hx ↦ ?_) (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ne_eq] at hx
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.2
      exact mem_iUnion.mpr ⟨i, subset_closure ⟨hx.1, right_ne_zero_of_mul hi⟩⟩
  obtain ⟨Kset, hK_comp, hX_supp⟩ := hX_supp_ex
  refine ⟨Kset, hK_comp, fun phi ⟨hphiP, hphi_disj⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hphi_ne_on : ¬∀ x ∈ closedUpperHalfSpace hN, phi x = 0 := fun hall ↦ by
    rw [stabilityForm_eq_zero_of_eqOn hN p q lam u phi hall] at hlt; exact lt_irrefl 0 hlt
  have hphi0 : phi ≠ 0 := fun h0 ↦ hphi_ne_on fun x _ ↦ by simp [h0]
  have hdisj_sub : Disjoint X (Submodule.span ℝ {phi}) := by
    rw [Submodule.disjoint_def]; intro psi hpsiX hpsiS
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hpsiS
    by_cases hc : c = 0
    · simp [hc]
    · have hphiX : phi ∈ X := by simpa [hc] using X.smul_mem c⁻¹ hpsiX
      exfalso; refine hphi_ne_on fun x hxH ↦ ?_
      by_cases hxK : x ∈ Kset
      · exact eq_zero_of_notMem_halfSpaceSupport hN hxH (Set.disjoint_right.mp hphi_disj hxK)
      · exact eq_zero_of_notMem_halfSpaceSupport hN hxH fun hmem ↦ hxK (hX_supp phi hphiX hmem)
  have hY_dim : Module.finrank ℝ ↥(X ⊔ Submodule.span ℝ {phi}) = K + 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq X (Submodule.span ℝ {phi})
    rw [disjoint_iff.mp hdisj_sub, finrank_bot ℝ (EuclideanSpace ℝ (Fin N) → ℝ), add_zero, hX_dim,
      finrank_span_singleton hphi0] at hsum
    exact hsum
  refine hmax (K + 1) (Nat.lt_succ_self K)
    ⟨X ⊔ Submodule.span ℝ {phi}, hY_dim, fun w hw ↦ ?_, fun w hw hw0 ↦ ?_⟩
  · obtain ⟨psi, hpsiX, z, hzS, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzS
    exact hP_add psi (c • phi) (hX_test psi hpsiX) (hP_smul c phi hphiP)
  · obtain ⟨psi, hpsiX, z, hzS, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzS
    rw [stabilityForm_add_of_disjoint_support hN hp hq lam hu (hP_N psi (hX_test psi hpsiX))
      (isNeumannTestFun_smul hN c (hP_N phi hphiP)) hK_comp.isClosed (hX_supp psi hpsiX)
      (disjoint_of_subset_left (halfSpaceSupport_smul_subset hN c phi) hphi_disj),
      stabilityForm_smul]
    by_cases hpsi0 : psi = 0
    · have hc : c ≠ 0 := fun h0 ↦ hw0 (by simp [hpsi0, h0])
      simp [hpsi0, stabilityForm_zero_value, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hlt]
    · have h1 := hX_neg psi hpsiX hpsi0
      have h2 : c ^ 2 * stabilityForm hN p q lam u phi ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hlt.le
      linarith

/-- **Remark 1.1 (ii).** Any classical solution $u$ of the mixed Neumann or Dirichlet–Neumann
problem with finite Morse index $K \in \mathbb{N}$ is stable outside a compact set. -/
theorem HasMorseIndexEq.exists_isStableOutsideCompact {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) {u : EuclideanSpace ℝ (Fin N) → ℝ} {K : ℕ}
    (hu : HasMorseIndexEq hN p q lam u K) :
    ∃ Kset : Set (EuclideanSpace ℝ (Fin N)), IsStableOutsideCompact hN p q lam u Kset := by
  rcases hu with ⟨hsol, hX, hmax⟩ | ⟨hsol, hX, hmax⟩
  · obtain ⟨Kset, hcomp, hst⟩ :=
      exists_isStableOutsideCompact_aux hN hp hq lam hsol.1 (IsNeumannTestFun hN)
        (fun _ h ↦ h) (fun c _ h ↦ isNeumannTestFun_smul hN c h)
        (fun _ _ h1 h2 ↦ isNeumannTestFun_add hN h1 h2) hX hmax
    exact ⟨Kset, hcomp, Or.inl ⟨hsol, fun phi hphi ↦ hst phi hphi⟩⟩
  · obtain ⟨Kset, hcomp, hst⟩ :=
      exists_isStableOutsideCompact_aux hN hp hq lam hsol.1 (IsDirichletTestFun hN)
        (fun _ h ↦ h.1) (fun c _ h ↦ isDirichletTestFun_smul hN c h)
        (fun _ _ h1 h2 ↦ isDirichletTestFun_add hN h1 h2) hX hmax
    exact ⟨Kset, hcomp, Or.inr ⟨hsol, fun phi hphi ↦ hst phi hphi⟩⟩

end Remark1_1

/-! ### Half-Ball Weak Identity -/

section HalfBallWeakIdentity

private lemma hausdorffMeasure_ridge_ball_eq_zero {N : ℕ} (hN : 2 ≤ N) (R : ℝ) :
    μHE[N - 1]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩
        {x | x (lastIdx hN) = 0 ∧ x (firstIdx hN) = 0}) = 0 := by
  let ridge : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    (LinearMap.ker (EuclideanSpace.proj (lastIdx hN)).toLinearMap) ⊓
    (LinearMap.ker (EuclideanSpace.proj (firstIdx hN)).toLinearMap)
  have hridge_eq : (ridge : Set (EuclideanSpace ℝ (Fin N))) =
      {x | x (lastIdx hN) = 0 ∧ x (firstIdx hN) = 0} := by ext x; simp [ridge]
  have hdim_le : Module.finrank ℝ ridge ≤ N - 2 := by
    let f : ridge →ₗ[ℝ] ({i : Fin N // i ≠ lastIdx hN ∧ i ≠ firstIdx hN} → ℝ) :=
      { toFun := fun x i ↦ (x : EuclideanSpace ℝ (Fin N)) i.1
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
    have hinj : Function.Injective f := by
      intro x y hxy; ext i
      by_cases hi1 : i = lastIdx hN
      · subst hi1; exact x.2.1.trans y.2.1.symm
      · by_cases hi2 : i = firstIdx hN
        · subst hi2; exact x.2.2.trans y.2.2.symm
        · exact congrFun hxy ⟨i, hi1, hi2⟩
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi] at hle
    have hset : ({i : Fin N // i ≠ lastIdx hN ∧ i ≠ firstIdx hN}) ≃
        ({i : Fin N // i ∉ ({lastIdx hN, firstIdx hN} : Finset (Fin N))}) :=
      Equiv.subtypeEquivRight fun i ↦ by simp [not_or]
    have hcard : Fintype.card {i : Fin N // i ≠ lastIdx hN ∧ i ≠ firstIdx hN} = N - 2 := by
      rw [Fintype.card_congr hset, Fintype.card_subtype_compl, Fintype.card_fin]
      rw [Fintype.card_coe, Finset.card_pair (firstIdx_ne_lastIdx hN).symm]
    omega
  have hfin_d : μHE[Module.finrank ℝ ridge]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ ridge) ≠ ⊤ := by
    let S : Set (EuclideanSpace ℝ (Fin N)) := ridge
    have hpre := (isometry_subtype_coe (s := S)).euclideanHausdorffMeasure_preimage
      (d := Module.finrank ℝ ridge) (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R)
    rw [Subtype.range_coe,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ridge)] at hpre
    rw [← hpre]
    refine (Bornology.IsBounded.measure_lt_top
      ((isBounded_ball (x := (0 : ridge)) (r := max R 0)).subset ?_)).ne
    intro x hx
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le hx (le_max_left R 0)
  rw [← hridge_eq]
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top
      (by omega : Module.finrank ℝ ridge < N - 1)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R ∩ ridge) with h0 | htop
  · exact h0
  · exact absurd htop hfin_d

/-- **Half-ball weak identity.** If $u$ is a classical solution of the mixed Neumann or
Dirichlet–Neumann problem and $\varphi \in C^1(\overline{\mathbb{R}^N_+})$ vanishes outside
$B_{2R}$ (and on $\Sigma_2$ in the Dirichlet–Neumann case), then
$$\int_{B_{2R}^+} (\nabla u \cdot \nabla \varphi + \lambda u \varphi)
  = \int_{B_{2R}^+} |u|^{p-1} u \varphi + \int_{\Sigma_1 \cap B_{2R}} |u|^{q-1} u \varphi.$$ -/
theorem halfBall_weak_identity {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ} (hp : 1 < p) (hq : 1 < q)
    {u phi : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsHalfSpaceMixedSol hN p q lam u)
    {R : ℝ} (hR : 0 < R) (hphi_c1 : ContDiffOn ℝ 1 phi (closedUpperHalfSpace hN))
    (hphi_supp : ∀ x ∈ closedUpperHalfSpace hN, x ∉ Metric.ball 0 (2 * R) → phi x = 0)
    (hphi_dir : IsMixedDirichletSol hN p q lam u → ∀ x ∈ sigmaTwo hN, phi x = 0) :
    ∫ x in halfBall hN (2 * R), (⟪gradient u x, gradient phi x⟫_ℝ + lam * u x * phi x) =
      (∫ x in halfBall hN (2 * R), |u x| ^ (p - 1) * u x * phi x) +
      (∫ x in sigmaOneBall hN (2 * R), |u x| ^ (q - 1) * u x * phi x ∂μHE[N - 1]) := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    simpa [finrank_euclideanSpace_fin] using hN
  have hdim_sub : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1 = N - 1 := by simp
  have hcl : {x : EuclideanSpace ℝ (Fin N) | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} =
      closedUpperHalfSpace hN := (closedUpperHalfSpace_eq_setOf_inner_nonneg hN).symm
  have hop : {x : EuclideanSpace ℝ (Fin N) | 0 < ⟪x, inwardUnitNormal hN⟫_ℝ} =
      upperHalfSpace hN := (upperHalfSpace_eq_setOf_inner_pos hN).symm
  have hfl : {x : EuclideanSpace ℝ (Fin N) | ⟪x, inwardUnitNormal hN⟫_ℝ = 0} =
      flatBoundary hN := (flatBoundary_eq_setOf_inner_zero hN).symm
  have hgreen := EllipticPDE.integral_mul_laplacian_halfBall hdim (norm_inwardUnitNormal hN)
    (mul_pos two_pos hR) (hcl ▸ hu.contDiffOn) (hcl ▸ hphi_c1)
  have hhb : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ∩ upperHalfSpace hN =
      halfBall hN (2 * R) := rfl
  rw [hop, hfl, hcl, hdim_sub, hhb] at hgreen
  have hsphere_zero :
      (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ∩ upperHalfSpace hN,
        phi x * ⟪gradient u x, (2 * R)⁻¹ • x⟫_ℝ ∂μHE[N - 1]) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hnot_ball : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) := by
      have hxs : ‖x‖ = 2 * R := by simpa [Metric.mem_sphere, dist_zero_right] using hx.1
      rw [Metric.mem_ball, dist_zero_right, hxs]; exact lt_irrefl _
    rw [hphi_supp x (upperHalfSpace_subset_closedUpperHalfSpace hN hx.2) hnot_ball, zero_mul]
  rw [hsphere_zero, zero_sub] at hgreen
  have hu_cont : ContinuousOn u (closedUpperHalfSpace hN) := hu.contDiffOn.continuousOn
  have hphi_cont : ContinuousOn phi (closedUpperHalfSpace hN) := hphi_c1.continuousOn
  have hbulk_eq :
      (∫ x in halfBall hN (2 * R), (phi x * Δ u x + ⟪gradient phi x, gradient u x⟫_ℝ)) =
      (∫ x in halfBall hN (2 * R), (⟪gradient u x, gradient phi x⟫_ℝ + lam * u x * phi x)) -
      (∫ x in halfBall hN (2 * R), |u x| ^ (p - 1) * u x * phi x) := by
    have hcongr : (∫ x in halfBall hN (2 * R), (phi x * Δ u x + ⟪gradient phi x, gradient u x⟫_ℝ)) =
        ∫ x in halfBall hN (2 * R),
          ((⟪gradient u x, gradient phi x⟫_ℝ + lam * u x * phi x) -
            |u x| ^ (p - 1) * u x * phi x) := by
      refine setIntegral_congr_fun (measurableSet_halfBall hN (2 * R)) fun x hx ↦ ?_
      rw [real_inner_comm (gradient phi x) (gradient u x)]
      linear_combination -phi x * hu.pde_eq hx.2
    rw [hcongr]
    exact integral_sub
      ((integrableOn_halfBall_inner_gradient hN (2 * R)
        (hu.contDiffOn.of_le one_le_two) hphi_c1).add
        (integrableOn_halfBall_of_continuousOn hN (2 * R)
          ((continuousOn_const.mul hu_cont).mul hphi_cont)))
      (integrableOn_halfBall_of_continuousOn hN (2 * R)
        (((hu_cont.abs.rpow_const fun _ _ ↦ Or.inr (by linarith [hp])).mul hu_cont).mul
          hphi_cont))
  have hflat_eq :
      -(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ∩ flatBoundary hN,
        phi x * fderivWithin ℝ u (closedUpperHalfSpace hN) x (inwardUnitNormal hN)
          ∂μHE[N - 1]) =
      ∫ x in sigmaOneBall hN (2 * R), |u x| ^ (q - 1) * u x * phi x ∂μHE[N - 1] := by
    rw [← integral_neg]
    let B₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ∩ sigmaTwo hN
    let B₀ := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ∩
      {x | x (lastIdx hN) = 0 ∧ x (firstIdx hN) = 0}
    have hfd_neg : ∀ x,
        -(phi x * fderivWithin ℝ u (closedUpperHalfSpace hN) x (inwardUnitNormal hN)) =
          phi x * outwardNormalDeriv hN u x := fun x ↦ by
      have hneg_v : outwardUnitNormal hN = -inwardUnitNormal hN := rfl
      simp only [outwardNormalDeriv_def, hneg_v, map_neg]; ring
    have hsplit : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) ∩ flatBoundary hN =
        sigmaOneBall hN (2 * R) ∪ (B₂ ∪ B₀) := by
      ext x
      simp only [B₂, B₀, mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_flatBoundary_iff,
        sigmaOneBall_def, mem_sigmaOne_iff, mem_sigmaTwo_iff, mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxb, hxN⟩
        rcases lt_trichotomy (x (firstIdx hN)) 0 with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hxb, hxN, hlt⟩)
        · exact Or.inr (Or.inr ⟨hxb, hxN, heq⟩)
        · exact Or.inl ⟨hxb, hxN, hgt⟩
      · rintro (⟨hxb, hxN, _⟩ | ⟨hxb, hxN, _⟩ | ⟨hxb, hxN, _⟩) <;> exact ⟨hxb, hxN⟩
    have hdisj₁ : Disjoint (sigmaOneBall hN (2 * R)) (B₂ ∪ B₀) := by
      rw [Set.disjoint_left]; rintro x hx1 (hx2 | hx0)
      · linarith [((mem_sigmaOne_iff hN).mp hx1.2).2, ((mem_sigmaTwo_iff hN).mp hx2.2).2]
      · linarith [((mem_sigmaOne_iff hN).mp hx1.2).2, hx0.2.2]
    have hdisj₂ : Disjoint B₂ B₀ := by
      rw [Set.disjoint_left]; intro x hx2 hx0
      linarith [((mem_sigmaTwo_iff hN).mp hx2.2).2, hx0.2.2]
    have hmeas_B₂ : MeasurableSet B₂ := measurableSet_ball.inter (measurableSet_sigmaTwo hN)
    have hmeas_B₀ : MeasurableSet B₀ :=
      measurableSet_ball.inter ((measurableSet_flatBoundary hN).inter
        (isClosed_eq (EuclideanSpace.proj (firstIdx hN)).continuous continuous_const).measurableSet)
    obtain ⟨uExt, huExt, huExt_eq⟩ :=
      EllipticPDE.exists_contDiff_two_eqOn_closedHalfSpace (norm_inwardUnitNormal hN)
        (hcl ▸ hu.contDiffOn)
    obtain ⟨phiExt, hphiExt, hphiExt_eq⟩ :=
      EllipticPDE.exists_contDiff_one_eqOn_closedHalfSpace (norm_inwardUnitNormal hN)
        (hcl ▸ hphi_c1)
    rw [hcl] at huExt_eq hphiExt_eq
    have hint_S₁ : IntegrableOn
        (fun x ↦ -(phi x * fderivWithin ℝ u (closedUpperHalfSpace hN) x (inwardUnitNormal hN)))
        (sigmaOneBall hN (2 * R)) μHE[N - 1] := by
      have hcont_g : Continuous fun x ↦ |uExt x| ^ (q - 1) * uExt x * phiExt x :=
        ((huExt.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul
          huExt.continuous).mul hphiExt.continuous
      refine (integrableOn_sigmaOneBall_of_continuous hN (2 * R) hcont_g).congr_fun
        (fun x hx ↦ ?_) (measurableSet_sigmaOneBall hN (2 * R))
      have hxC := sigmaOne_subset_closedUpperHalfSpace hN hx.2
      change |uExt x| ^ (q - 1) * uExt x * phiExt x =
        -(phi x * fderivWithin ℝ u (closedUpperHalfSpace hN) x (inwardUnitNormal hN))
      rw [hfd_neg x, hu.sigmaOne_eq hx.2, huExt_eq hxC, hphiExt_eq hxC]; ring
    have hzero_B₂ : ∀ x ∈ B₂,
        -(phi x * fderivWithin ℝ u (closedUpperHalfSpace hN) x (inwardUnitNormal hN)) = 0 := by
      intro x hx; rw [hfd_neg x]
      rcases hu with huN | huD
      · rw [huN.2.2.2 x hx.2, mul_zero]
      · rw [hphi_dir huD x hx.2, zero_mul]
    have hint_B₂ : IntegrableOn
        (fun x ↦ -(phi x * fderivWithin ℝ u (closedUpperHalfSpace hN) x (inwardUnitNormal hN)))
        B₂ μHE[N - 1] :=
      (integrableOn_zero (μ := μHE[N - 1]) (s := B₂)).congr_fun
        (fun x hx ↦ (hzero_B₂ x hx).symm) hmeas_B₂
    have hint_B₀ : IntegrableOn
        (fun x ↦ -(phi x * fderivWithin ℝ u (closedUpperHalfSpace hN) x (inwardUnitNormal hN)))
        B₀ μHE[N - 1] := by
      rw [IntegrableOn, Measure.restrict_eq_zero.mpr (hausdorffMeasure_ridge_ball_eq_zero hN (2
        * R))]
      exact integrable_zero_measure
    rw [hsplit, setIntegral_union hdisj₁ (hmeas_B₂.union hmeas_B₀) hint_S₁ (hint_B₂.union hint_B₀),
      setIntegral_union hdisj₂ hmeas_B₀ hint_B₂ hint_B₀,
      setIntegral_eq_zero_of_forall_eq_zero hzero_B₂,
      Measure.restrict_eq_zero.mpr (hausdorffMeasure_ridge_ball_eq_zero hN (2 * R)),
      integral_zero_measure, add_zero, add_zero]
    refine setIntegral_congr_fun (measurableSet_sigmaOneBall hN (2 * R)) fun x hx ↦ ?_
    rw [hfd_neg x, hu.sigmaOne_eq hx.2]; ring
  linarith

end HalfBallWeakIdentity

/-! ### Dirichlet Cutoff Approximation Lemma -/

section DirichletCutoffApproximation

private def posPartSq (t : ℝ) : ℝ := max t 0 ^ 2

private lemma hasDerivAt_posPartSq (t : ℝ) : HasDerivAt posPartSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : posPartSq =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs; simp [posPartSq, max_eq_right hs.le]
    simpa [max_eq_right hlt.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero, max_self, mul_zero]
    refine squeeze_zero_norm (E := ℝ) (fun s : ℝ ↦ ?_)
      (tendsto_abs_nhdsNE_zero.mono_right nhdsWithin_le_nhds)
    rcases eq_or_ne s 0 with rfl | hs
    · simp [posPartSq]
    · rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
      simp only [zero_add, posPartSq, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero]
      rcases le_total s 0 with hs0 | hs0
      · simp [max_eq_right hs0]
      · rw [max_eq_left hs0, abs_pow, abs_of_nonneg hs0, sq, ← mul_assoc,
          inv_mul_cancel₀ hs, one_mul]
  · have hev : posPartSq =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [posPartSq, max_eq_left hs.le]
    simpa [max_eq_left hgt.le] using ((hasDerivAt_id t).pow 2).congr_of_eventuallyEq hev

private lemma contDiff_one_posPartSq : ContDiff ℝ 1 posPartSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPartSq t).differentiableAt, ?_⟩
  rw [show deriv posPartSq = fun t ↦ 2 * max t 0 from
    funext fun t ↦ (hasDerivAt_posPartSq t).deriv]
  exact continuous_const.mul (continuous_id.max continuous_const)

private def ridgeDistSq {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  posPartSq (x (firstIdx hN)) + x (lastIdx hN) ^ 2

private def ridgeDist {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (ridgeDistSq hN x)

private def ridgeProj {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦
    if i = lastIdx hN then 0 else if i = firstIdx hN then min (x i) 0 else x i

private lemma ridgeProj_mem_closedUpperHalfSpace {N : ℕ} (hN : 2 ≤ N)
    (x : EuclideanSpace ℝ (Fin N)) : ridgeProj hN x ∈ closedUpperHalfSpace hN := by
  simp [closedUpperHalfSpace_def, ridgeProj]

private lemma ridgeProj_norm_le {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖ridgeProj hN x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  change ‖ridgeProj hN x i‖ ^ 2 ≤ ‖x i‖ ^ 2
  simp only [ridgeProj, Real.norm_eq_abs, sq_abs]
  by_cases h1 : i = lastIdx hN
  · simp only [h1, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · by_cases h2 : i = firstIdx hN
    · simp only [h2, firstIdx_ne_lastIdx hN, ↓reduceIte]
      rcases le_total (x (firstIdx hN)) 0 with hxi | hxi
      · simp [min_eq_left hxi]
      · simp only [min_eq_right hxi, zero_pow two_ne_zero]
        exact sq_nonneg _
    · simp [h1, h2]

private lemma norm_sub_ridgeProj_eq {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖x - ridgeProj hN x‖ = ridgeDist hN x := by
  rw [EuclideanSpace.norm_eq, ridgeDist, ridgeDistSq, posPartSq]
  congr 1
  have hsum : ∑ i : Fin N, ‖(x - ridgeProj hN x) i‖ ^ 2 =
      ‖(x - ridgeProj hN x) (firstIdx hN)‖ ^ 2 + ‖(x - ridgeProj hN x) (lastIdx hN)‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ {firstIdx hN, lastIdx hN}) fun i _ hi ↦ ?_,
      Finset.sum_pair (firstIdx_ne_lastIdx hN)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [ridgeProj, hi.1, hi.2]
  rw [hsum]
  simp only [PiLp.sub_apply, ridgeProj, firstIdx_ne_lastIdx hN, ↓reduceIte,
    sub_zero, Real.norm_eq_abs, sq_abs]
  congr 1
  rcases le_total (x (firstIdx hN)) 0 with hxi | hxi
  · simp [min_eq_left hxi, max_eq_right hxi]
  · simp [min_eq_right hxi, max_eq_left hxi]

private lemma ridgeDist_pos_of_mem_upperHalfSpace {N : ℕ} (hN : 2 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ upperHalfSpace hN) : 0 < ridgeDist hN x := by
  refine Real.sqrt_pos.mpr ?_; rw [ridgeDistSq]
  have h1 : 0 ≤ posPartSq (x (firstIdx hN)) := sq_nonneg _
  have h2 : 0 < x (lastIdx hN) ^ 2 := sq_pos_of_pos ((mem_upperHalfSpace_iff hN).mp hx)
  linarith

private lemma ridgeDist_pos_of_mem_sigmaOne {N : ℕ} (hN : 2 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ sigmaOne hN) : 0 < ridgeDist hN x := by
  refine Real.sqrt_pos.mpr ?_; rw [ridgeDistSq]
  have h1 : 0 < posPartSq (x (firstIdx hN)) := by
    rw [posPartSq, max_eq_left ((mem_sigmaOne_iff hN).mp hx).2.le]
    exact sq_pos_of_pos ((mem_sigmaOne_iff hN).mp hx).2
  have h2 : 0 ≤ x (lastIdx hN) ^ 2 := sq_nonneg _
  linarith

private lemma contDiff_one_ridgeDistSq {N : ℕ} (hN : 2 ≤ N) : ContDiff ℝ 1 (ridgeDistSq hN) :=
  (contDiff_one_posPartSq.comp (EuclideanSpace.proj (𝕜 := ℝ) (firstIdx hN)).contDiff).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (lastIdx hN)).contDiff.pow 2)

private lemma hasGradientAt_coord {N : ℕ} (i : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) (EuclideanSpace.single i 1) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) =
      ⇑(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) := by
    ext y; simp [EuclideanSpace.inner_single_left]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt

private lemma norm_gradient_ridgeDistSq_le {N : ℕ} (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖gradient (ridgeDistSq hN) x‖ ≤ 2 * ridgeDist hN x := by
  have hd : HasGradientAt (ridgeDistSq hN)
      ((2 * max (x (firstIdx hN)) 0) • EuclideanSpace.single (firstIdx hN) 1 +
        (2 * x (lastIdx hN)) • EuclideanSpace.single (lastIdx hN) 1) x := by
    have h1 : HasFDerivAt (posPartSq ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ y (firstIdx hN))
        ((2 * max (x (firstIdx hN)) 0) •
          toDual ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single (firstIdx hN) 1)) x := by
      simpa only [hasGradientAt_iff_hasFDerivAt, map_smul] using
        (hasDerivAt_posPartSq (x (firstIdx hN))).comp_hasGradientAt
          (g := fun y : EuclideanSpace ℝ (Fin N) ↦ y (firstIdx hN))
          (hasGradientAt_coord (firstIdx hN) x)
    have h2 : HasFDerivAt ((id ^ 2) ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ y (lastIdx hN))
        ((2 * x (lastIdx hN)) •
          toDual ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace.single (lastIdx hN) 1)) x := by
      have h2' := ((hasDerivAt_id (x (lastIdx hN))).pow 2).comp_hasGradientAt
        (g := fun y : EuclideanSpace ℝ (Fin N) ↦ y (lastIdx hN))
        (hasGradientAt_coord (lastIdx hN) x)
      rw [hasGradientAt_iff_hasFDerivAt, map_smul] at h2'
      convert h2' using 2
      norm_num
    rw [show ridgeDistSq hN =
      (posPartSq ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ y (firstIdx hN)) +
        ((id ^ 2) ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ y (lastIdx hN)) from rfl]
    simpa only [hasGradientAt_iff_hasFDerivAt, map_add, map_smul] using HasFDerivAt.add h1 h2
  have hsq_rt : Real.sqrt (ridgeDistSq hN x) ^ 2 = ridgeDistSq hN x :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hd.gradient]
  dsimp only [ridgeDist]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le (Real.sqrt_nonneg _)),
    mul_pow, hsq_rt, ridgeDistSq, posPartSq,
    norm_add_sq_real, norm_smul, norm_smul, PiLp.norm_single,
    PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, mul_one]
  have horth : ⟪(2 * max (x (firstIdx hN)) 0) • EuclideanSpace.single (firstIdx hN) (1 : ℝ),
      (2 * x (lastIdx hN)) • EuclideanSpace.single (lastIdx hN) (1 : ℝ)⟫_ℝ = 0 := by
    simp [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
      firstIdx_ne_lastIdx hN]
  rw [horth]; simp only [Real.norm_eq_abs, sq_abs]; ring_nf; exact le_rfl

private def ridgeCutoff {N : ℕ} (hN : 2 ≤ N) (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.smoothTransition ((4 * ridgeDistSq hN x - ε ^ 2) / (3 * ε ^ 2))

private lemma ridgeCutoff_contDiff {N : ℕ} (hN : 2 ≤ N) (ε : ℝ) :
    ContDiff ℝ 1 (ridgeCutoff hN ε) :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    (((contDiff_const.mul (contDiff_one_ridgeDistSq hN)).sub contDiff_const).div_const _)

private lemma ridgeCutoff_range {N : ℕ} (hN : 2 ≤ N) (ε : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ ridgeCutoff hN ε x ∧ ridgeCutoff hN ε x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma ridgeCutoff_eq_zero {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ridgeDist hN x ≤ ε / 2) :
    ridgeCutoff hN ε x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity : 0 ≤ 3 * ε ^ 2))
  have hsq : ridgeDistSq hN x ≤ (ε / 2) ^ 2 := by
    rw [ridgeDistSq, posPartSq, ← Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (half_pos hε)]
    exact hx
  nlinarith

private lemma ridgeCutoff_eq_one {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ε ≤ ridgeDist hN x) :
    ridgeCutoff hN ε x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity : 0 < 3 * ε ^ 2), one_mul]
  have hsq : ε ^ 2 ≤ ridgeDistSq hN x := by
    rw [ridgeDistSq, posPartSq, ← Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hε]
    exact hx
  nlinarith

private lemma eventually_ridgeCutoff_eq_one {N : ℕ} (hN : 2 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hd : 0 < ridgeDist hN x) :
    ∀ᶠ n : ℕ in atTop, ridgeCutoff hN (1 / ((n : ℝ) + 1)) x = 1 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hd
  filter_upwards [eventually_ge_atTop N₀] with n hn
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hε_lt : ε < ridgeDist hN x :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)) hN₀
  exact ridgeCutoff_eq_one hN hε hε_lt.le

private lemma norm_gradient_ridgeCutoff_le {N : ℕ} (hN : 2 ≤ N) {L₁ : ℝ}
    (hL₁ : ∀ τ : ℝ, ‖deriv Real.smoothTransition τ‖ ≤ L₁)
    {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin N)) :
    ‖gradient (ridgeCutoff hN ε) x‖ ≤ (8 * L₁ / 3) / ε := by
  have hL₁0 : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
  have hden : 0 < 3 * ε ^ 2 := by positivity
  have hS : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hd_inner : DifferentiableAt ℝ (ridgeDistSq hN) x :=
    ((contDiff_one_ridgeDistSq hN).differentiable one_ne_zero) x
  have hd_aff : HasGradientAt (fun y ↦ (4 * ridgeDistSq hN y - ε ^ 2) / (3 * ε ^ 2))
      ((4 / (3 * ε ^ 2)) • gradient (ridgeDistSq hN) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hg : HasFDerivAt (fun y ↦ (4 * ridgeDistSq hN y - ε ^ 2) / (3 * ε ^ 2))
        ((3 * ε ^ 2)⁻¹ • ((4 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin N))
          (gradient (ridgeDistSq hN) x))) x := by
      simpa only [div_eq_mul_inv, Pi.smul_apply, smul_eq_mul] using
        (((hasGradientAt_iff_hasFDerivAt.mp hd_inner.hasGradientAt).const_smul
          (4 : ℝ)).sub_const (ε ^ 2)).mul_const (3 * ε ^ 2)⁻¹
    refine hg.congr_fderiv ?_
    rw [map_smul, smul_smul, div_eq_mul_inv, mul_comm]
  have hd_comp : HasGradientAt (ridgeCutoff hN ε)
      ((deriv Real.smoothTransition ((4 * ridgeDistSq hN x - ε ^ 2) / (3 * ε ^ 2)) *
        (4 / (3 * ε ^ 2))) • gradient (ridgeDistSq hN) x) x := by
    rw [show ridgeCutoff hN ε =
      Real.smoothTransition ∘ fun y ↦ (4 * ridgeDistSq hN y - ε ^ 2) / (3 * ε ^ 2) from rfl]
    simpa only [smul_smul] using
      ((hS ((4 * ridgeDistSq hN x - ε ^ 2) / (3 * ε ^ 2))).hasDerivAt).comp_hasGradientAt
        (g := fun y ↦ (4 * ridgeDistSq hN y - ε ^ 2) / (3 * ε ^ 2)) hd_aff
  rw [hd_comp.gradient]
  by_cases hx : ε < ridgeDist hN x
  · have hgt1 : 1 < (4 * ridgeDistSq hN x - ε ^ 2) / (3 * ε ^ 2) := by
      rw [lt_div_iff₀ hden, one_mul]
      have hsq : ε ^ 2 < ridgeDistSq hN x := by
        rw [ridgeDistSq, posPartSq, ← Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine sq_lt_sq.mpr ?_
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hε]
        exact hx
      nlinarith
    have hev : Real.smoothTransition =ᶠ[𝓝 ((4 * ridgeDistSq hN x - ε ^ 2) / (3 * ε ^ 2))]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt1] with t ht
      exact Real.smoothTransition.one_of_one_le ht.le
    rw [hev.deriv_eq, deriv_const, zero_mul, zero_smul, norm_zero]; positivity
  · push Not at hx
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (by norm_num) hden)]
    have hder :
        |deriv Real.smoothTransition ((4 * ridgeDistSq hN x - ε ^ 2) / (3 * ε ^ 2))| ≤ L₁ := by
      simpa using hL₁ ((4 * ridgeDistSq hN x - ε ^ 2) / (3 * ε ^ 2))
    have hg_le : ‖gradient (ridgeDistSq hN) x‖ ≤ 2 * ε :=
      (norm_gradient_ridgeDistSq_le hN x).trans (mul_le_mul_of_nonneg_left hx two_pos.le)
    have hε2 : ε ≠ 0 := hε.ne'
    calc |deriv Real.smoothTransition _| * (4 / (3 * ε ^ 2)) * ‖gradient (ridgeDistSq hN) x‖
        ≤ L₁ * (4 / (3 * ε ^ 2)) * (2 * ε) := by gcongr
      _ = (8 * L₁ / 3) / ε := by field_simp; ring

private lemma tendsto_integral_mul_ridgeCutoff_sq {N : ℕ} (hN : 2 ≤ N)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : MeasurableSet S) {w phi : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_nn : ∀ x ∈ S, 0 ≤ w x) (hw_cont : ContinuousOn w S)
    (hphi_cont : ContinuousOn phi S) (hdom : IntegrableOn (fun x ↦ w x * phi x ^ 2) S μ)
    (hdist : ∀ x ∈ S, 0 < ridgeDist hN x) :
    Tendsto
      (fun n : ℕ ↦
        ∫ x in S, w x * (ridgeCutoff hN (1 / ((n : ℝ) + 1)) x * phi x) ^ 2 ∂μ)
      atTop (𝓝 (∫ x in S, w x * phi x ^ 2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ w x * phi x ^ 2) (fun n ↦ ?_) hdom
    (fun n ↦ ?_) ?_
  · let ε : ℝ := 1 / ((n : ℝ) + 1)
    exact (hw_cont.mul (((ridgeCutoff_contDiff hN ε).continuous.continuousOn.mul
      hphi_cont).pow 2)).aestronglyMeasurable hS
  · filter_upwards [ae_restrict_mem hS] with x hx
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hw0 := hw_nn x hx
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [mul_pow, ← mul_assoc]
    calc w x * ridgeCutoff hN ε x ^ 2 * phi x ^ 2
        ≤ w x * 1 * phi x ^ 2 := by
          gcongr
          exact pow_le_one₀ (ridgeCutoff_range hN ε x).1 (ridgeCutoff_range hN ε x).2
      _ = w x * phi x ^ 2 := by ring
  · filter_upwards [ae_restrict_mem hS] with x hx
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (eventually_ridgeCutoff_eq_one hN (hdist x hx))
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
    rw [hN₀ n hn, one_mul]

/-- **Dirichlet cutoff approximation lemma.** If $u$ solves the mixed Dirichlet–Neumann problem
and is stable outside $\mathcal{K}$ against $C^1_c((\mathbb{R}^N_+ \cup \Sigma_1) \setminus
\mathcal{K})$ test functions, then $Q_u(\varphi) \ge 0$ for every $\varphi \in
C^1_c(\overline{\mathbb{R}^N_+} \setminus \mathcal{K})$ that vanishes pointwise on $\Sigma_2$. -/
theorem stabilityForm_nonneg_of_isMixedDirichletSol {N : ℕ} (hN : 2 ≤ N) {p q lam : ℝ}
    (hp : 1 < p) (hq : 1 < q) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (huD : IsMixedDirichletSol hN p q lam u) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hst : ∀ psi, IsDirichletTestFunOutside hN K psi → 0 ≤ stabilityForm hN p q lam u psi)
    {phi : EuclideanSpace ℝ (Fin N) → ℝ} (hphi : IsNeumannTestFunOutside hN K phi)
    (hphi_sig2 : ∀ x ∈ sigmaTwo hN, phi x = 0) :
    0 ≤ stabilityForm hN p q lam u phi := by
  have hcl : {x : EuclideanSpace ℝ (Fin N) | 0 ≤ ⟪x, inwardUnitNormal hN⟫_ℝ} =
      closedUpperHalfSpace hN := (closedUpperHalfSpace_eq_setOf_inner_nonneg hN).symm
  obtain ⟨phiExt, hphiExt, hphiExt_eq⟩ :=
    EllipticPDE.exists_contDiff_one_eqOn_closedHalfSpace (norm_inwardUnitNormal hN) (hcl ▸ hphi.1.1)
  rw [hcl] at hphiExt_eq
  obtain ⟨R, hR_sub⟩ := hphi.1.2.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let R₁ := max R 1
  have hsub_ball : halfSpaceSupport hN phi ⊆ Metric.closedBall 0 R₁ :=
    hR_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁).exists_bound_of_continuousOn
      (hphiExt.continuous_fderiv one_ne_zero).continuousOn
  let L := max M 0
  have hL0 : 0 ≤ L := le_max_right M 0
  have hlip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁,
        |phiExt x - phiExt y| ≤ L * ‖x - y‖ := fun x hx y hy ↦ by
    simpa [Real.norm_eq_abs, dist_eq_norm] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) R₁).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hphiExt.differentiable one_ne_zero z)
        (fun z hz ↦ (hM z hz).trans (le_max_left M 0)) hy hx
  have hphi_proj_zero : ∀ x : EuclideanSpace ℝ (Fin N), phi (ridgeProj hN x) = 0 := by
    intro x
    let y := ridgeProj hN x
    have hyN : y (lastIdx hN) = 0 := by simp [y, ridgeProj]
    have hy1 : y (firstIdx hN) ≤ 0 := by simp [y, ridgeProj, firstIdx_ne_lastIdx hN]
    rcases lt_or_eq_of_le hy1 with hlt | heq
    · exact hphi_sig2 y ⟨hyN, hlt⟩
    · have ht : Tendsto (fun t : ℝ ↦ y - t • EuclideanSpace.single (firstIdx hN) 1)
          (𝓝[>] 0) (𝓝 y) := by
        have hcont : Continuous (fun t : ℝ ↦ y - t • EuclideanSpace.single (firstIdx hN) 1) :=
          continuous_const.sub (continuous_id.smul continuous_const)
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0,
          y - t • EuclideanSpace.single (firstIdx hN) 1 ∈ sigmaTwo hN := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
        exact ⟨by simp [hyN, PiLp.sub_apply, PiLp.smul_apply, firstIdx_ne_lastIdx hN],
          by simp [heq, PiLp.sub_apply, PiLp.smul_apply, ht0]⟩
      have hlim : Tendsto (fun t : ℝ ↦ phi (y - t • EuclideanSpace.single (firstIdx hN) 1))
          (𝓝[>] 0) (𝓝 (phi y)) :=
        (hphi.1.1.continuousOn y (ridgeProj_mem_closedUpperHalfSpace hN x)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
            (hmem.mono fun _ hts ↦ sigmaTwo_subset_closedUpperHalfSpace hN hts))
      have hev0 :
          (fun t : ℝ ↦ phi (y - t • EuclideanSpace.single (firstIdx hN) 1)) =ᶠ[𝓝[>] 0] 0 :=
        hmem.mono fun _ hts ↦ hphi_sig2 _ hts
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev0.symm)
  have hphi_dist_bound : ∀ {ε : ℝ}, 0 < ε → ∀ x ∈ closedUpperHalfSpace hN,
      ridgeDist hN x ≤ ε → |phi x| ≤ L * ε := by
    intro ε _ x hxH hdist
    by_cases hxS : x ∈ halfSpaceSupport hN phi
    · have hxb : x ∈ Metric.closedBall 0 R₁ := hsub_ball hxS
      have hyb : ridgeProj hN x ∈ Metric.closedBall 0 R₁ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hxb ⊢
        exact (ridgeProj_norm_le hN x).trans hxb
      rw [← hphiExt_eq hxH]
      have hy0 : phiExt (ridgeProj hN x) = 0 := by
        rw [hphiExt_eq (ridgeProj_mem_closedUpperHalfSpace hN x), hphi_proj_zero x]
      calc |phiExt x| = |phiExt x - phiExt (ridgeProj hN x)| := by simp [hy0]
        _ ≤ L * ‖x - ridgeProj hN x‖ := hlip x hxb (ridgeProj hN x) hyb
        _ = L * ridgeDist hN x := by rw [norm_sub_ridgeProj_eq hN x]
        _ ≤ L * ε := mul_le_mul_of_nonneg_left hdist hL0
    · rw [eq_zero_of_notMem_halfSpaceSupport hN hxH hxS, abs_zero]; positivity
  obtain ⟨L₁, hL₁⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  let seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    ridgeCutoff hN (1 / ((n : ℝ) + 1)) x * phi x
  have hseq_adm : ∀ n : ℕ, IsDirichletTestFunOutside hN K (seq n) := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hsupp_sub : halfSpaceSupport hN (seq n) ⊆ halfSpaceSupport hN phi :=
      closure_mono fun x hx ↦ ⟨hx.1, right_ne_zero_of_mul hx.2⟩
    refine ⟨⟨⟨(ridgeCutoff_contDiff hN ε).contDiffOn.mul hphi.1.1,
      hphi.1.2.of_isClosed_subset isClosed_closure hsupp_sub⟩, ?_⟩,
      disjoint_of_subset_left hsupp_sub hphi.2⟩
    have hsub_closed : halfSpaceSupport hN (seq n) ⊆ {x | ε / 2 ≤ ridgeDist hN x} := by
      refine (isClosed_le continuous_const
        ((contDiff_one_ridgeDistSq hN).continuous.sqrt)).closure_subset_iff.mpr ?_
      rintro x ⟨_, hne⟩; by_contra hlt; simp only [Set.mem_ofPred_eq, not_le] at hlt
      have hcut0 : ridgeCutoff hN (1 / ((n : ℝ) + 1)) x = 0 := ridgeCutoff_eq_zero hN hε hlt.le
      simp only [seq, hcut0, zero_mul, ne_eq, not_true_eq_false] at hne
    intro x hx
    have hdist_pos : 0 < ridgeDist hN x := lt_of_lt_of_le (half_pos hε) (hsub_closed hx)
    by_cases hxN : x (lastIdx hN) = 0
    · refine Or.inr ⟨hxN, ?_⟩; by_contra hx1
      have hx1' : x (firstIdx hN) ≤ 0 := not_lt.mp hx1
      have h0 : ridgeDist hN x = 0 := by
        simp [ridgeDist, ridgeDistSq, posPartSq, hxN, max_eq_right hx1']
      linarith
    · refine Or.inl ?_
      have hcl_sub : halfSpaceSupport hN (seq n) ⊆ closedUpperHalfSpace hN :=
        (isClosed_closedUpperHalfSpace hN).closure_subset_iff.mpr fun _ h ↦ h.1
      exact lt_of_le_of_ne (hcl_sub hx) (Ne.symm hxN)
  obtain ⟨hg_int, hv_int, hp_int, hq_int⟩ :=
    stabilityForm_integrands_integrable hN hp hq huD.1 hphi.1
  have hlim_grad : Tendsto
      (fun n : ℕ ↦ ∫ x in upperHalfSpace hN, ‖gradient (seq n) x‖ ^ 2)
      atTop (𝓝 (∫ x in upperHalfSpace hN, ‖gradient phi x‖ ^ 2)) := by
    let Cg := 8 * L₁ / 3 * L
    have hCg0 : 0 ≤ Cg := by dsimp [Cg]; have := (norm_nonneg _).trans (hL₁ 0); positivity
    have hdom : IntegrableOn (fun x ↦ 2 * ‖gradient phi x‖ ^ 2 +
        2 * Cg ^ 2 * (halfSpaceSupport hN phi).indicator (fun _ ↦ (1 : ℝ)) x)
        (upperHalfSpace hN) :=
      (hg_int.const_mul 2).add
        (((integrableOn_const (hs := hphi.1.2.measure_lt_top.ne)).integrable_indicator
          isClosed_closure.measurableSet).integrableOn.const_mul _)
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
    · obtain ⟨gnExt, hgn_cont, hgn_eq⟩ := exists_continuous_gradient_ext hN (hseq_adm n).1.1.1
      refine (hgn_cont.norm.pow 2).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_upperHalfSpace hN)] with x hx
      exact show ‖gnExt x‖ ^ 2 = ‖gradient (seq n) x‖ ^ 2 by rw [hgn_eq x hx]
    · filter_upwards [ae_restrict_mem (measurableSet_upperHalfSpace hN)] with x hx
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hxC := upperHalfSpace_subset_closedUpperHalfSpace hN hx
      have hprod_grad : gradient (seq n) x =
          ridgeCutoff hN ε x • gradient phi x + phi x • gradient (ridgeCutoff hN ε) x := by
        have h1 : DifferentiableAt ℝ (ridgeCutoff hN ε) x :=
          (ridgeCutoff_contDiff hN ε).differentiable one_ne_zero x
        have h2 : DifferentiableAt ℝ phi x := by
          have hev : phiExt =ᶠ[𝓝 x] phi := by
            filter_upwards [(isOpen_upperHalfSpace hN).mem_nhds hx] with y hy
            exact hphiExt_eq (upperHalfSpace_subset_closedUpperHalfSpace hN hy)
          exact (hphiExt.differentiable one_ne_zero x).congr_of_eventuallyEq hev.symm
        simp only [seq, ε, _root_.gradient, fderiv_fun_mul h1 h2, map_add, map_smul]
      have hterm2 : ‖phi x • gradient (ridgeCutoff hN ε) x‖ ≤
          Cg * (halfSpaceSupport hN phi).indicator (fun _ ↦ (1 : ℝ)) x := by
        by_cases hxS : x ∈ halfSpaceSupport hN phi
        · simp only [Set.indicator_of_mem hxS, mul_one, norm_smul, Real.norm_eq_abs]
          by_cases hdist : ridgeDist hN x ≤ ε
          · calc |phi x| * ‖gradient (ridgeCutoff hN ε) x‖
                ≤ (L * ε) * ((8 * L₁ / 3) / ε) :=
                  mul_le_mul (hphi_dist_bound hε x hxC hdist)
                    (norm_gradient_ridgeCutoff_le hN hL₁ hε x) (norm_nonneg _) (by positivity)
              _ = Cg := by simp only [Cg]; field_simp
          · push Not at hdist
            have hev1 : ridgeCutoff hN ε =ᶠ[𝓝 x] 1 := by
              have hopen : IsOpen {y | ε < ridgeDist hN y} :=
                isOpen_lt continuous_const ((contDiff_one_ridgeDistSq hN).continuous.sqrt)
              filter_upwards [hopen.mem_nhds hdist] with y hy
              exact ridgeCutoff_eq_one hN hε hy.le
            have hg0 : gradient (ridgeCutoff hN ε) x = 0 := by
              simp [_root_.gradient, hev1.fderiv_eq]
            simp [hg0, hCg0]
        · simp [Set.indicator_of_notMem hxS, eq_zero_of_notMem_halfSpaceSupport hN hxC hxS]
      have hnorm_le : ‖gradient (seq n) x‖ ≤
          ‖gradient phi x‖ + Cg * (halfSpaceSupport hN phi).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [hprod_grad]
        refine (norm_add_le _ _).trans (add_le_add ?_ hterm2)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ridgeCutoff_range hN ε x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (ridgeCutoff_range hN ε x).2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq : (‖gradient phi x‖ +
          Cg * (halfSpaceSupport hN phi).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ≤
          2 * ‖gradient phi x‖ ^ 2 +
          2 * Cg ^ 2 * (halfSpaceSupport hN phi).indicator (fun _ ↦ (1 : ℝ)) x := by
        by_cases hxS : x ∈ halfSpaceSupport hN phi
        · simp only [Set.indicator_of_mem hxS, mul_one]; nlinarith [sq_nonneg (‖gradient phi x‖
          - Cg)]
        · simp [Set.indicator_of_notMem hxS]; nlinarith [sq_nonneg ‖gradient phi x‖]
      have hrhs_nn : 0 ≤ ‖gradient phi x‖ +
          Cg * (halfSpaceSupport hN phi).indicator (fun _ ↦ (1 : ℝ)) x := by
        have := mul_nonneg hCg0
          (Set.indicator_nonneg (s := halfSpaceSupport hN phi) (fun _ _ ↦ zero_le_one) x)
        positivity
      exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn |>.mpr hnorm_le).trans hsq
    · filter_upwards [ae_restrict_mem (measurableSet_upperHalfSpace hN)] with x hx
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (ridgeDist_pos_of_mem_upperHalfSpace hN hx)
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hev : seq n =ᶠ[𝓝 x] phi := by
        let ε : ℝ := 1 / ((n : ℝ) + 1)
        have hε : 0 < ε := by positivity
        have hdist_gt : ε < ridgeDist hN x :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hn 1)) hN₀
        have hopen : IsOpen (upperHalfSpace hN ∩ {y | ε < ridgeDist hN y}) :=
          (isOpen_upperHalfSpace hN).inter
            (isOpen_lt continuous_const ((contDiff_one_ridgeDistSq hN).continuous.sqrt))
        filter_upwards [hopen.mem_nhds ⟨hx, hdist_gt⟩] with y hy
        have hcut1 : ridgeCutoff hN (1 / ((n : ℝ) + 1)) y = 1 := ridgeCutoff_eq_one hN hε hy.2.le
        simp only [seq, hcut1, one_mul]
      simp [_root_.gradient, hev.fderiv_eq]
  have hU_sub := upperHalfSpace_subset_closedUpperHalfSpace hN
  have hS_sub := sigmaOne_subset_closedUpperHalfSpace hN
  have hlim_val : Tendsto (fun n : ℕ ↦ ∫ x in upperHalfSpace hN, (seq n x) ^ 2)
      atTop (𝓝 (∫ x in upperHalfSpace hN, phi x ^ 2)) := by
    simpa [seq] using tendsto_integral_mul_ridgeCutoff_sq hN (measurableSet_upperHalfSpace hN)
      (fun _ _ ↦ zero_le_one) continuousOn_const (hphi.1.1.continuousOn.mono hU_sub)
      (by simpa using hv_int) (fun _ hx ↦ ridgeDist_pos_of_mem_upperHalfSpace hN hx)
  have hlim_p : Tendsto (fun n : ℕ ↦ ∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * (seq n x) ^ 2)
      atTop (𝓝 (∫ x in upperHalfSpace hN, |u x| ^ (p - 1) * phi x ^ 2)) :=
    tendsto_integral_mul_ridgeCutoff_sq hN (measurableSet_upperHalfSpace hN)
      (fun _ _ ↦ by positivity)
      ((huD.1.continuousOn.mono hU_sub).abs.rpow_const fun _ _ ↦ Or.inr (by linarith))
      (hphi.1.1.continuousOn.mono hU_sub) hp_int
      (fun _ hx ↦ ridgeDist_pos_of_mem_upperHalfSpace hN hx)
  have hlim_q : Tendsto
      (fun n : ℕ ↦ ∫ x in sigmaOne hN, |u x| ^ (q - 1) * (seq n x) ^ 2 ∂μHE[N - 1])
      atTop (𝓝 (∫ x in sigmaOne hN, |u x| ^ (q - 1) * phi x ^ 2 ∂μHE[N - 1])) :=
    tendsto_integral_mul_ridgeCutoff_sq hN (measurableSet_sigmaOne hN)
      (fun _ _ ↦ by positivity)
      ((huD.1.continuousOn.mono hS_sub).abs.rpow_const fun _ _ ↦ Or.inr (by linarith))
      (hphi.1.1.continuousOn.mono hS_sub) hq_int
      (fun _ hx ↦ ridgeDist_pos_of_mem_sigmaOne hN hx)
  have hlim_Q : Tendsto (fun n : ℕ ↦ stabilityForm hN p q lam u (seq n))
      atTop (𝓝 (stabilityForm hN p q lam u phi)) := by
    simp only [stabilityForm_def]
    exact ((hlim_grad.sub (hlim_q.const_mul q)).add (hlim_val.const_mul lam)).sub
      (hlim_p.const_mul p)
  exact ge_of_tendsto' hlim_Q fun n ↦ hst (seq n) (hseq_adm n)

end DirichletCutoffApproximation

end Papers.arxiv_2107_04999
