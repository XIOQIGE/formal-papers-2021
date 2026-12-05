module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Matti Lassas, Salla-Maaria
   Latva-Äijö, Samuli Siltanen, Filippo Zanetti, "Material-separating regularizer for
   multi-energy X-ray tomography", arXiv:2107.03535, https://arxiv.org/abs/2107.03535, DOI:
   https://doi.org/10.1088/1361-6420/ac4427. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoscoConvergence
public import Papers.arxiv_2107_03535.ContinuousDiscretization

import TauCeti.Analysis.Convex.Midpoint
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Continuous Dual-Energy Regularization and Discretization Convergence

This module formalizes the variational functionals, existence and uniqueness of minimizers,
Mosco/`Γ`-convergence, and continuum limit theorem (Theorem 2.1) from Section 2
of Gondzio, Lassas, Latva-Äijö, Siltanen, and Zanetti (`arXiv:2107.03535`):
1. Continuous and discretized quadratic functionals `H`, `H_N`, `Q`, `Q_N`, extended-real objectives
   `F`, `F_N`, associated symmetric bilinear form `contQuadFormBilin`, coercivity bounds under
   `-2α < β < 2α`, weak sequential lower semicontinuity, and projection monotonicity
   `F_N(P_N g) ≤ F_N(g)`.
2. Existence and uniqueness of constrained subspace minimizers `ḡ_N`, global continuous minimizers
   `g*`, and global auxiliary minimizers `g*_N ∈ P_N²`.
3. Mosco convergence `F_N →^M F`, norm `Γ`-convergence `F_N →^Γ F`, uniform norm-coercivity,
   convergence of minimum values `F_N(g*_N) → F(g*)`, weak convergence `g*_N ⇀ g*`, quadratic form
   convergence `Q(g*_N) → Q(g*)`, the Hilbert Legendre property, and strong norm convergence
   `‖g*_N - g*‖ → 0` (Theorem 2.1).

## Main declarations

- **Variational functionals & bilinear form**: `Papers.arxiv_2107_03535.contQuadH`,
  `Papers.arxiv_2107_03535.contQuadH_def`, `Papers.arxiv_2107_03535.approxQuadH`,
  `Papers.arxiv_2107_03535.approxQuadH_def`, `Papers.arxiv_2107_03535.contQuadFormQ`,
  `Papers.arxiv_2107_03535.contQuadFormQ_def`, `Papers.arxiv_2107_03535.approxQuadFormQ`,
  `Papers.arxiv_2107_03535.approxQuadFormQ_def`, `Papers.arxiv_2107_03535.contObjF`,
  `Papers.arxiv_2107_03535.contObjF_def`, `Papers.arxiv_2107_03535.approxObjF`,
  `Papers.arxiv_2107_03535.approxObjF_def`, `Papers.arxiv_2107_03535.contObjF_of_mem`,
  `Papers.arxiv_2107_03535.contObjF_of_notMem`, `Papers.arxiv_2107_03535.approxObjF_of_mem`,
  `Papers.arxiv_2107_03535.approxObjF_of_notMem`, `Papers.arxiv_2107_03535.contQuadFormBilin`,
  `Papers.arxiv_2107_03535.contQuadFormBilin_def`, `Papers.arxiv_2107_03535.contQuadFormBilin_symm`,
  `Papers.arxiv_2107_03535.contQuadFormBilin_diag`, `Papers.arxiv_2107_03535.contQuadFormQ_ge`,
  `Papers.arxiv_2107_03535.approxQuadFormQ_ge`, `Papers.arxiv_2107_03535.continuous_contQuadFormQ`,
  `Papers.arxiv_2107_03535.continuous_contQuadH`, `Papers.arxiv_2107_03535.continuous_approxQuadH`,
  `Papers.arxiv_2107_03535.approxObjF_dualPixelProj_le`,
  `Papers.arxiv_2107_03535.isWeakSeqLowerSemicontinuous_contObjF`,
  `Papers.arxiv_2107_03535.isWeakSeqLowerSemicontinuous_approxObjF`.
- **Existence, uniqueness, and subspace invariance**:
  `Papers.arxiv_2107_03535.existsUnique_isMinOn_subspace`,
  `Papers.arxiv_2107_03535.existsUnique_isMinOn_contObjF`,
  `Papers.arxiv_2107_03535.existsUnique_isMinOn_approxObjF`,
  `Papers.arxiv_2107_03535.approxMinimizer_mem_subspace`,
  `Papers.arxiv_2107_03535.approxMinimizer_eq_subspaceMinimizer`.
- **Mosco convergence and continuum limit**:
  `Papers.arxiv_2107_03535.approxQuadH_tendsto_contQuadH`,
  `Papers.arxiv_2107_03535.tendstoMosco_approxObjF`,
  `Papers.arxiv_2107_03535.tendstoGamma_approxObjF`,
  `Papers.arxiv_2107_03535.isUniformNormCoercive_approxObjF`,
  `Papers.arxiv_2107_03535.tendsto_iInf_approxObjF`,
  `Papers.arxiv_2107_03535.tendsto_toWeakSpace_approxMinimizers`,
  `Papers.arxiv_2107_03535.tendsto_contQuadFormQ_minimizers`,
  `Papers.arxiv_2107_03535.tendsto_approxQuadFormQ_minimizers`,
  `Papers.arxiv_2107_03535.tendsto_norm_zero_of_tendsto_weak_of_stronglyPositive`,
  `Papers.arxiv_2107_03535.discreteCont_tendsto_minimizers`,
  `Papers.arxiv_2107_03535.discreteCont_tendsto_minimizers_of_abs_lt`,
  `Papers.arxiv_2107_03535.discreteCont_tendsto_minimizers_of_pos_lt`.

## Source correspondence

- Equation (10) (`main.tex` lines 359–399): `contQuadH`, `approxQuadH`,
  `contQuadFormQ`, `approxQuadFormQ`, `contObjF`, `approxObjF`, `approxObjF_dualPixelProj_le`,
  `isWeakSeqLowerSemicontinuous_contObjF`, `isWeakSeqLowerSemicontinuous_approxObjF`,
  `existsUnique_isMinOn_subspace`, `existsUnique_isMinOn_contObjF`,
  `existsUnique_isMinOn_approxObjF`, `approxMinimizer_mem_subspace`,
  `approxMinimizer_eq_subspaceMinimizer`.
- Theorem 2.1 (`main.tex` lines 414–530): `approxQuadH_tendsto_contQuadH`,
  `tendstoMosco_approxObjF`, `isUniformNormCoercive_approxObjF`, `tendstoGamma_approxObjF`,
  `tendsto_iInf_approxObjF`, `tendsto_toWeakSpace_approxMinimizers`,
  `tendsto_contQuadFormQ_minimizers`, `tendsto_approxQuadFormQ_minimizers`,
  `tendsto_norm_zero_of_tendsto_weak_of_stronglyPositive`, `discreteCont_tendsto_minimizers`,
  `discreteCont_tendsto_minimizers_of_abs_lt`, `discreteCont_tendsto_minimizers_of_pos_lt`.

## Formalization Notes

- **Missing lower bound `-α < β` in Theorem 2.1 (`main.tex` lines 414–415)**:
  The paper states only `α > β` in Theorem 2.1, omitting the positivity assumption on
  `α` and the lower bound `-α < β` (or the sharp coercivity bound `-2α < β` since
  `|S(g)| ≤ (1/2) ‖g‖²`, cf. Equation (9) at `main.tex` line 335 vs. discrete `L` with
  off-diagonal `1` in
  line 550). For `β ≤ -2α` (for example `α = 1, β = -2`, `A = 0`, `m = 0`), `Q(g) = 0` for
  every equal-component nonnegative pair `g = (u, u)`, and for `β < -2α`, `F` is unbounded below.
  We prove `discreteCont_tendsto_minimizers` under the sharp coercivity condition
  `-2α < β ∧ β < 2α` (with specializations `discreteCont_tendsto_minimizers_of_abs_lt` for
  `-α < β < α` and `discreteCont_tendsto_minimizers_of_pos_lt` for `0 < β < α`).
-/

@[expose] public section

noncomputable section

open Function MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2107_03535

/-! ### Variational Functionals, Minimizers, Mosco Convergence, and Continuum Limit -/

section VariationalConvergence

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}
variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]

/-- Continuous quadratic variational functional `H(g) = ‖m - A g‖² + α R(g) + β S(g)`. -/
def contQuadH (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) : ℝ :=
  ‖m - A g‖ ^ 2 + α * contRegR g + β * contSepS g

/-- Definitional unfolding of `contQuadH`. -/
theorem contQuadH_def (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    contQuadH A m α β g = ‖m - A g‖ ^ 2 + α * contRegR g + β * contSepS g := rfl

/-- Auxiliary discretized quadratic functional
`H_N(g) = ‖m - A(P_N g)‖² + α R(g) + β S(P_N g)`. -/
def approxQuadH (A : DualEnergySpace Ω →L[ℝ] ℋ) (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω)
    (m : ℋ) (α β : ℝ) (g : DualEnergySpace Ω) : ℝ :=
  ‖m - A (P g)‖ ^ 2 + α * contRegR g + β * contSepS (P g)

/-- Definitional unfolding of `approxQuadH`. -/
theorem approxQuadH_def (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (m : ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    approxQuadH A P m α β g = ‖m - A (P g)‖ ^ 2 + α * contRegR g + β * contSepS (P g) := rfl

/-- Continuous homogeneous quadratic form `Q(g) = ‖A g‖² + α R(g) + β S(g)`. -/
def contQuadFormQ (A : DualEnergySpace Ω →L[ℝ] ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) : ℝ :=
  ‖A g‖ ^ 2 + α * contRegR g + β * contSepS g

/-- Definitional unfolding of `contQuadFormQ`. -/
theorem contQuadFormQ_def (A : DualEnergySpace Ω →L[ℝ] ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    contQuadFormQ A α β g = ‖A g‖ ^ 2 + α * contRegR g + β * contSepS g := rfl

/-- Auxiliary discretized quadratic form `Q_N(g) = ‖A(P_N g)‖² + α R(g) + β S(P_N g)`. -/
def approxQuadFormQ (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (α β : ℝ)
    (g : DualEnergySpace Ω) : ℝ :=
  ‖A (P g)‖ ^ 2 + α * contRegR g + β * contSepS (P g)

/-- Definitional unfolding of `approxQuadFormQ`. -/
theorem approxQuadFormQ_def (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    approxQuadFormQ A P α β g = ‖A (P g)‖ ^ 2 + α * contRegR g + β * contSepS (P g) := rfl

/-- Extended-real continuous objective `F(g) = H(g) + χ_{L²_+(Ω)²}(g)`. -/
def contObjF (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) : EReal :=
  (contQuadH A m α β g : EReal) + indicatorNonnegL2PairCone Ω g

/-- Definitional unfolding of `contObjF`. -/
theorem contObjF_def (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    contObjF A m α β g = (contQuadH A m α β g : EReal) + indicatorNonnegL2PairCone Ω g := rfl

/-- Extended-real auxiliary discretized objective `F_N(g) = H_N(g) + χ_{L²_+(Ω)²}(g)`. -/
def approxObjF (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (m : ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) : EReal :=
  (approxQuadH A P m α β g : EReal) + indicatorNonnegL2PairCone Ω g

/-- Definitional unfolding of `approxObjF`. -/
theorem approxObjF_def (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (m : ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    approxObjF A P m α β g = (approxQuadH A P m α β g : EReal) + indicatorNonnegL2PairCone Ω g :=
  rfl

/-- Evaluation of `contObjF` inside `nonnegL2PairCone Ω`. -/
@[simp, grind =]
theorem contObjF_of_mem (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ) (α β : ℝ)
    {g : DualEnergySpace Ω} (hg : g ∈ nonnegL2PairCone Ω) :
    contObjF A m α β g = (contQuadH A m α β g : EReal) := by
  rw [contObjF_def, indicatorNonnegL2PairCone_of_mem hg, add_zero]

/-- Evaluation of `contObjF` outside `nonnegL2PairCone Ω`. -/
@[simp, grind =]
theorem contObjF_of_notMem (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ) (α β : ℝ)
    {g : DualEnergySpace Ω} (hg : g ∉ nonnegL2PairCone Ω) :
    contObjF A m α β g = ⊤ := by
  rw [contObjF_def, indicatorNonnegL2PairCone_of_notMem hg, EReal.coe_add_top]

/-- Evaluation of `approxObjF` inside `nonnegL2PairCone Ω`. -/
@[simp, grind =]
theorem approxObjF_of_mem (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (m : ℋ) (α β : ℝ)
    {g : DualEnergySpace Ω} (hg : g ∈ nonnegL2PairCone Ω) :
    approxObjF A P m α β g = (approxQuadH A P m α β g : EReal) := by
  rw [approxObjF_def, indicatorNonnegL2PairCone_of_mem hg, add_zero]

/-- Evaluation of `approxObjF` outside `nonnegL2PairCone Ω`. -/
@[simp, grind =]
theorem approxObjF_of_notMem (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (m : ℋ) (α β : ℝ)
    {g : DualEnergySpace Ω} (hg : g ∉ nonnegL2PairCone Ω) :
    approxObjF A P m α β g = ⊤ := by
  rw [approxObjF_def, indicatorNonnegL2PairCone_of_notMem hg, EReal.coe_add_top]

/-- Continuous symmetric bilinear form associated with `contQuadFormQ`. -/
def contQuadFormBilin (A : DualEnergySpace Ω →L[ℝ] ℋ) (α β : ℝ) :
    DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp A A + α • (innerSL ℝ) +
    ((β / 2 : ℝ) •
      ((innerSL ℝ).bilinearComp (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0)
        (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1) +
      (innerSL ℝ).bilinearComp (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1)
        (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0)))

/-- Definitional unfolding of `contQuadFormBilin`. -/
theorem contQuadFormBilin_def (A : DualEnergySpace Ω →L[ℝ] ℋ) (α β : ℝ) :
    contQuadFormBilin A α β =
      (innerSL ℝ).bilinearComp A A + α • (innerSL ℝ) +
        ((β / 2 : ℝ) •
          ((innerSL ℝ).bilinearComp (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0)
            (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1) +
          (innerSL ℝ).bilinearComp (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1)
            (PiLp.proj 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0))) := rfl

/-- Symmetry of `contQuadFormBilin`. -/
theorem contQuadFormBilin_symm (A : DualEnergySpace Ω →L[ℝ] ℋ) (α β : ℝ)
    (g h : DualEnergySpace Ω) :
    contQuadFormBilin A α β g h = contQuadFormBilin A α β h g := by
  simp only [contQuadFormBilin, add_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply ℝ, smul_eq_mul, PiLp.proj_apply]
  rw [real_inner_comm (A g) (A h), real_inner_comm g h, real_inner_comm (g 0) (h 1),
    real_inner_comm (g 1) (h 0)]
  ring

/-- Diagonal evaluation `contQuadFormBilin A α β g g = contQuadFormQ A α β g`. -/
@[simp, grind =]
theorem contQuadFormBilin_diag (A : DualEnergySpace Ω →L[ℝ] ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    contQuadFormBilin A α β g g = contQuadFormQ A α β g := by
  simp only [contQuadFormBilin, add_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply ℝ, smul_eq_mul, PiLp.proj_apply,
    contQuadFormQ_def, contRegR_eq_norm_sq, contSepS_eq_inner, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (g 1) (g 0)]
  ring

/-- Coercivity lower bound `Q_N(g) ≥ (α - |β|/2) ‖g‖²` whenever `‖P g‖ ≤ ‖g‖`. -/
theorem approxQuadFormQ_ge (A : DualEnergySpace Ω →L[ℝ] ℋ)
    {P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω}
    (hP_norm : ∀ g : DualEnergySpace Ω, ‖P g‖ ≤ ‖g‖)
    (α β : ℝ) (g : DualEnergySpace Ω) :
    (α - |β| / 2) * ‖g‖ ^ 2 ≤ approxQuadFormQ A P α β g := by
  rw [approxQuadFormQ_def, contRegR_eq_norm_sq]
  have hsep : -(|β| * ((1 / 2 : ℝ) * ‖g‖ ^ 2)) ≤ β * contSepS (P g) := by
    have hPg_le : ‖P g‖ ^ 2 ≤ ‖g‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hP_norm g) 2
    have habs : |contSepS (P g)| ≤ (1 / 2 : ℝ) * ‖g‖ ^ 2 :=
      (abs_contSepS_le_half_norm_sq (P g)).trans (by linarith)
    have h1 := mul_le_mul_of_nonneg_left habs (abs_nonneg β)
    have h2 : -(|β| * |contSepS (P g)|) ≤ β * contSepS (P g) := by
      rw [← abs_mul]
      exact neg_abs_le (β * contSepS (P g))
    linarith
  linarith [sq_nonneg ‖A (P g)‖]

/-- Coercivity lower bound `Q(g) ≥ (α - |β|/2) ‖g‖²`. -/
theorem contQuadFormQ_ge (A : DualEnergySpace Ω →L[ℝ] ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    (α - |β| / 2) * ‖g‖ ^ 2 ≤ contQuadFormQ A α β g :=
  approxQuadFormQ_ge A (P := ContinuousLinearMap.id ℝ (DualEnergySpace Ω))
    (fun _ ↦ le_rfl) α β g

private lemma approxQuadFormQ_expansion (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (m : ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    approxQuadH A P m α β g = approxQuadFormQ A P α β g - 2 * ⟪m, A (P g)⟫_ℝ + ‖m‖ ^ 2 := by
  rw [approxQuadH_def, approxQuadFormQ_def, norm_sub_sq_real]
  ring

private lemma contQuadFormQ_expansion (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ) (α β : ℝ)
    (g : DualEnergySpace Ω) :
    contQuadH A m α β g = contQuadFormQ A α β g - 2 * ⟪m, A g⟫_ℝ + ‖m‖ ^ 2 :=
  approxQuadFormQ_expansion A (ContinuousLinearMap.id ℝ (DualEnergySpace Ω)) m α β g

/-- Continuity of `contQuadFormQ`. -/
theorem continuous_contQuadFormQ (A : DualEnergySpace Ω →L[ℝ] ℋ) (α β : ℝ) :
    Continuous (contQuadFormQ A α β) := by
  have heq : contQuadFormQ A α β =
      fun g ↦ ‖A g‖ ^ 2 + α * ‖g‖ ^ 2 + β * ⟪g 0, g 1⟫_ℝ := by
    funext g; rw [contQuadFormQ_def, contRegR_eq_norm_sq, contSepS_eq_inner]
  rw [heq]
  have hp0 : Continuous (fun g : DualEnergySpace Ω ↦ g 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0
  have hp1 : Continuous (fun g : DualEnergySpace Ω ↦ g 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1
  exact (((A.continuous.norm.pow 2).add (continuous_const.mul (continuous_norm.pow 2))).add
    (continuous_const.mul (hp0.inner hp1)))

/-- Continuity of `contQuadH`. -/
theorem continuous_contQuadH (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ) (α β : ℝ) :
    Continuous (contQuadH A m α β) := by
  have heq : contQuadH A m α β =
      fun g ↦ contQuadFormQ A α β g - 2 * ⟪m, A g⟫_ℝ + ‖m‖ ^ 2 :=
    funext (contQuadFormQ_expansion A m α β)
  rw [heq]
  exact ((continuous_contQuadFormQ A α β).sub
    (continuous_const.mul (continuous_const.inner A.continuous))).add continuous_const

/-- Continuity of `approxQuadH`. -/
theorem continuous_approxQuadH (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (m : ℋ) (α β : ℝ) :
    Continuous (approxQuadH A P m α β) := by
  have heq : approxQuadH A P m α β =
      fun g ↦ ‖m - A (P g)‖ ^ 2 + α * ‖g‖ ^ 2 + β * ⟪P g 0, P g 1⟫_ℝ := by
    funext g; rw [approxQuadH_def, contRegR_eq_norm_sq, contSepS_eq_inner]
  rw [heq]
  have hp0 : Continuous (fun g : DualEnergySpace Ω ↦ P g 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0).comp P.continuous
  have hp1 : Continuous (fun g : DualEnergySpace Ω ↦ P g 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1).comp P.continuous
  exact ((((continuous_const.sub (A.continuous.comp P.continuous)).norm.pow 2).add
    (continuous_const.mul (continuous_norm.pow 2))).add
    (continuous_const.mul (hp0.inner hp1)))

/-- Monotonicity under projection: `F_N(P_N g) ≤ F_N(g)` for `0 ≤ α`. -/
theorem approxObjF_dualPixelProj_le (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α : ℝ} (hα : 0 ≤ α) (β : ℝ)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) (g : DualEnergySpace Ω) :
    approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β
      (dualPixelProj Ω U hU_meas hU_lt_top N g) ≤
      approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β g := by
  let P := dualPixelProj Ω U hU_meas hU_lt_top N
  by_cases hg : g ∈ nonnegL2PairCone Ω
  · have hPg : P g ∈ nonnegL2PairCone Ω :=
      dualPixelProj_mem_nonnegL2PairCone Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top N hg
    rw [approxObjF_of_mem A P m α β hPg, approxObjF_of_mem A P m α β hg,
      EReal.coe_le_coe_iff, approxQuadH_def, approxQuadH_def,
      dualPixelProj_idem Ω U hU_meas hU_lt_top N g, contRegR_eq_norm_sq, contRegR_eq_norm_sq]
    have hnorm : ‖P g‖ ^ 2 ≤ ‖g‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_dualPixelProj_le_norm Ω U hU_meas hU_lt_top N g) 2
    linarith [mul_le_mul_of_nonneg_left hnorm hα]
  · rw [approxObjF_of_notMem A P m α β hg]
    exact le_top

private lemma approxQuadH_parallelogram (A : DualEnergySpace Ω →L[ℝ] ℋ)
    (P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω) (m : ℋ) (α β : ℝ)
    (g h : DualEnergySpace Ω) :
    (1 / 2 : ℝ) * approxQuadH A P m α β g + (1 / 2 : ℝ) * approxQuadH A P m α β h -
      approxQuadH A P m α β ((1 / 2 : ℝ) • (g + h)) =
      approxQuadFormQ A P α β ((1 / 2 : ℝ) • (g - h)) := by
  have heq_Q (z : DualEnergySpace Ω) : approxQuadFormQ A P α β z =
      ⟪A (P z), A (P z)⟫_ℝ + α * ⟪z, z⟫_ℝ + β * ⟪P z 0, P z 1⟫_ℝ := by
    rw [approxQuadFormQ_def, contRegR_eq_norm_sq, contSepS_eq_inner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have heq_H (z : DualEnergySpace Ω) : approxQuadH A P m α β z =
      approxQuadFormQ A P α β z - 2 * ⟪m, A (P z)⟫_ℝ + ‖m‖ ^ 2 :=
    approxQuadFormQ_expansion A P m α β z
  rw [heq_H g, heq_H h, heq_H ((1 / 2 : ℝ) • (g + h)), heq_Q g, heq_Q h,
    heq_Q ((1 / 2 : ℝ) • (g + h)), heq_Q ((1 / 2 : ℝ) • (g - h))]
  have hAP_add : A (P ((1 / 2 : ℝ) • (g + h))) = (1 / 2 : ℝ) • (A (P g) + A (P h)) := by
    rw [map_smul, map_add, map_smul, map_add]
  have hAP_sub : A (P ((1 / 2 : ℝ) • (g - h))) = (1 / 2 : ℝ) • (A (P g) - A (P h)) := by
    rw [map_smul, map_sub, map_smul, map_sub]
  have hPp_add (i : Fin 2) : P ((1 / 2 : ℝ) • (g + h)) i = (1 / 2 : ℝ) • (P g i + P h i) := by
    rw [map_smul, map_add]; rfl
  have hPp_sub (i : Fin 2) : P ((1 / 2 : ℝ) • (g - h)) i = (1 / 2 : ℝ) • (P g i - P h i) := by
    rw [map_smul, map_sub]; rfl
  rw [hAP_add, hAP_sub, hPp_add 0, hPp_add 1, hPp_sub 0, hPp_sub 1]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, RCLike.conj_to_real]
  rw [real_inner_comm (A (P h)) (A (P g)), real_inner_comm h g]
  ring

private lemma approxQuadH_midpoint_strong_convex (A : DualEnergySpace Ω →L[ℝ] ℋ)
    {P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω}
    (hP_norm : ∀ g : DualEnergySpace Ω, ‖P g‖ ≤ ‖g‖) (m : ℋ) (α β : ℝ) :
    ∀ g h : DualEnergySpace Ω,
      approxQuadH A P m α β ((1 / 2 : ℝ) • (g + h)) ≤
        (1 / 2 : ℝ) * approxQuadH A P m α β g + (1 / 2 : ℝ) * approxQuadH A P m α β h -
          ((2 * (α - |β| / 2)) / 8) * ‖g - h‖ ^ 2 := by
  intro g h
  have hQ_coerc := approxQuadFormQ_ge A hP_norm α β ((1 / 2 : ℝ) • (g - h))
  have hnorm_half : ‖(1 / 2 : ℝ) • (g - h)‖ ^ 2 = (1 / 4 : ℝ) * ‖g - h‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
  have hpar := approxQuadH_parallelogram A P m α β g h
  rw [hnorm_half] at hQ_coerc
  linarith

private lemma contQuadH_midpoint_strong_convex (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    (α β : ℝ) :
    ∀ g h : DualEnergySpace Ω,
      contQuadH A m α β ((1 / 2 : ℝ) • (g + h)) ≤
        (1 / 2 : ℝ) * contQuadH A m α β g + (1 / 2 : ℝ) * contQuadH A m α β h -
          ((2 * (α - |β| / 2)) / 8) * ‖g - h‖ ^ 2 :=
  approxQuadH_midpoint_strong_convex A (P := ContinuousLinearMap.id ℝ (DualEnergySpace Ω))
    (fun _ ↦ le_rfl) m α β

private lemma approxQuadH_convexOn (A : DualEnergySpace Ω →L[ℝ] ℋ)
    {P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω}
    (hP_norm : ∀ g : DualEnergySpace Ω, ‖P g‖ ≤ ‖g‖) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α ≤ β) (hβ_high : β ≤ 2 * α) :
    ConvexOn ℝ univ (approxQuadH A P m α β) := by
  refine TauCeti.convexOn_of_midpoint convex_univ
    (continuous_approxQuadH A P m α β).continuousOn.upperSemicontinuousOn fun g _ h _ ↦ ?_
  have hc : 0 ≤ α - |β| / 2 := by
    have : |β| ≤ 2 * α := abs_le.mpr ⟨by linarith, hβ_high⟩
    linarith
  have hQ_coerc : 0 ≤ approxQuadFormQ A P α β ((1 / 2 : ℝ) • (g - h)) :=
    (mul_nonneg hc (sq_nonneg _)).trans
      (approxQuadFormQ_ge A hP_norm α β ((1 / 2 : ℝ) • (g - h)))
  have hpar := approxQuadH_parallelogram A P m α β g h
  have hmid : midpoint ℝ g h = (1 / 2 : ℝ) • (g + h) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
  rw [hmid]
  linarith

private lemma contQuadH_convexOn (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α ≤ β) (hβ_high : β ≤ 2 * α) :
    ConvexOn ℝ univ (contQuadH A m α β) :=
  approxQuadH_convexOn A (P := ContinuousLinearMap.id ℝ (DualEnergySpace Ω))
    (fun _ ↦ le_rfl) m hβ_low hβ_high

private lemma approxQuadH_lower_quad_explicit (A : DualEnergySpace Ω →L[ℝ] ℋ)
    {P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω}
    (hP_norm : ∀ g : DualEnergySpace Ω, ‖P g‖ ≤ ‖g‖) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α) (g : DualEnergySpace Ω) :
    ((α - |β| / 2) / 2) * ‖g‖ ^ 2 - (2 * ‖m‖ ^ 2 * ‖A‖ ^ 2) / (α - |β| / 2) ≤
      approxQuadH A P m α β g := by
  let c : ℝ := α - |β| / 2
  have hc : 0 < c := by
    have : |β| < 2 * α := abs_lt.mpr ⟨by linarith, hβ_high⟩
    dsimp [c]; linarith
  have hQ := approxQuadFormQ_ge A hP_norm α β g
  have hcs : |⟪m, A (P g)⟫_ℝ| ≤ ‖m‖ * ‖A‖ * ‖g‖ := by
    calc |⟪m, A (P g)⟫_ℝ| ≤ ‖m‖ * ‖A (P g)‖ := abs_real_inner_le_norm m (A (P g))
      _ ≤ ‖m‖ * (‖A‖ * ‖P g‖) := mul_le_mul_of_nonneg_left (A.le_opNorm (P g)) (norm_nonneg m)
      _ ≤ ‖m‖ * (‖A‖ * ‖g‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hP_norm g) (norm_nonneg A)) (norm_nonneg m)
      _ = ‖m‖ * ‖A‖ * ‖g‖ := by ring
  have hyoung : 2 * ‖m‖ * ‖A‖ * ‖g‖ ≤ (c / 2) * ‖g‖ ^ 2 + (2 * ‖m‖ ^ 2 * ‖A‖ ^ 2) / c := by
    rw [add_div' _ _ _ hc.ne', le_div_iff₀ hc]
    nlinarith [sq_nonneg (c * ‖g‖ - 2 * ‖m‖ * ‖A‖)]
  have hupper : 2 * ⟪m, A (P g)⟫_ℝ ≤ 2 * ‖m‖ * ‖A‖ * ‖g‖ := by
    have h1 : 2 * ⟪m, A (P g)⟫_ℝ ≤ 2 * |⟪m, A (P g)⟫_ℝ| := by
      linarith [le_abs_self ⟪m, A (P g)⟫_ℝ]
    have h2 : 2 * |⟪m, A (P g)⟫_ℝ| ≤ 2 * (‖m‖ * ‖A‖ * ‖g‖) :=
      mul_le_mul_of_nonneg_left hcs zero_le_two
    linarith
  dsimp only [c] at hc hyoung
  have hsplit : ((α - |β| / 2) / 2) * ‖g‖ ^ 2 - (2 * ‖m‖ ^ 2 * ‖A‖ ^ 2) / (α - |β| / 2) =
      (α - |β| / 2) * ‖g‖ ^ 2 -
        (((α - |β| / 2) / 2) * ‖g‖ ^ 2 + (2 * ‖m‖ ^ 2 * ‖A‖ ^ 2) / (α - |β| / 2)) := by
    ring
  linarith [hsplit, approxQuadFormQ_expansion A P m α β g, sq_nonneg ‖m‖]

private lemma isWeakSeqLowerSemicontinuous_add_indicator {H : DualEnergySpace Ω → ℝ}
    (hH_conv : ConvexOn ℝ univ H) (hH_cont : Continuous H) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun g ↦ (H g : EReal) + indicatorNonnegL2PairCone Ω g) := by
  have hH_weak : TauCeti.IsWeakSeqLowerSemicontinuous (fun g ↦ (H g : EReal)) :=
    TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
      hH_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        (hH_cont.lowerSemicontinuous.lowerSemicontinuousOn univ)
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
  intro g u hu
  exact (add_le_add ((TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_weak) hu)
    ((TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
      (isWeakSeqLowerSemicontinuous_indicatorNonnegL2PairCone Ω)) hu)).trans EReal.le_liminf_add

/-- Sequential weak lower semicontinuity of `contObjF` under `-2α ≤ β ≤ 2α`. -/
theorem isWeakSeqLowerSemicontinuous_contObjF (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α ≤ β) (hβ_high : β ≤ 2 * α) :
    TauCeti.IsWeakSeqLowerSemicontinuous (contObjF A m α β) :=
  isWeakSeqLowerSemicontinuous_add_indicator
    (contQuadH_convexOn A m hβ_low hβ_high) (continuous_contQuadH A m α β)

/-- Sequential weak lower semicontinuity of `approxObjF`. -/
theorem isWeakSeqLowerSemicontinuous_approxObjF (A : DualEnergySpace Ω →L[ℝ] ℋ)
    {P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω}
    (hP_norm : ∀ g : DualEnergySpace Ω, ‖P g‖ ≤ ‖g‖) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α ≤ β) (hβ_high : β ≤ 2 * α) :
    TauCeti.IsWeakSeqLowerSemicontinuous (approxObjF A P m α β) :=
  isWeakSeqLowerSemicontinuous_add_indicator
    (approxQuadH_convexOn A hP_norm m hβ_low hβ_high) (continuous_approxQuadH A P m α β)

section ExistenceAndUniqueness

private lemma existsUnique_isMinOn_closedConvex {S : Set (DualEnergySpace Ω)}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {H : DualEnergySpace Ω → ℝ} (hH_cont : Continuous H) (hH_conv : ConvexOn ℝ univ H)
    {μ : ℝ} (hμ : 0 < μ)
    (hH_strong : ∀ g h : DualEnergySpace Ω,
      H ((1 / 2 : ℝ) • (g + h)) ≤ (1 / 2 : ℝ) * H g + (1 / 2 : ℝ) * H h - (μ / 8) * ‖g - h‖ ^ 2)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hquad : ∀ g : DualEnergySpace Ω, c₀ * ‖g‖ ^ 2 - c₁ ≤ H g) :
    ∃! g₀ : DualEnergySpace Ω, g₀ ∈ S ∧ IsMinOn H S g₀ := by
  have hcoerc : TauCeti.IsNormCoerciveOn (fun g ↦ (H g : EReal)) S :=
    TauCeti.isNormCoerciveOn_of_rpow_norm_le hc₀ one_le_two (β := c₁) fun g _ ↦
      EReal.coe_le_coe_iff.mpr (by simpa only [Real.rpow_two] using hquad g)
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ (DualEnergySpace Ω)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hH_lsc := hH_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
    (hH_cont.lowerSemicontinuous.lowerSemicontinuousOn univ)
  obtain ⟨g₀, hg₀S, hmin, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hrefl
    hS_ne (hS_closed.isWeakSeqClosed_of_convex hS_conv)
    (hH_lsc.mono (subset_univ S)) (Or.inr hcoerc)
  have hmin_real : IsMinOn H S g₀ :=
    isMinOn_iff.mpr fun g hg ↦ EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin g hg)
  have hquad_min : ∀ g ∈ S, ((μ / 2) / 2) * ‖g - g₀‖ ^ 2 ≤ H g - H g₀ := fun g hg ↦ by
    linarith [TauCeti.quadratic_growth_of_midpoint_strong_convex hS_conv
      (fun x _ y _ ↦ hH_strong x y) hg₀S hmin_real g hg]
  exact (TauCeti.existsUnique_isMinOn_of_quadratic_growth hg₀S (half_pos hμ) hquad_min).2

private lemma mem_nonnegL2PairCone_of_isMinOn {H : DualEnergySpace Ω → ℝ}
    {g : DualEnergySpace Ω}
    (hg_min : IsMinOn (fun x ↦ (H x : EReal) + indicatorNonnegL2PairCone Ω x) univ g) :
    g ∈ nonnegL2PairCone Ω := by
  by_contra hnot
  have hle := isMinOn_iff.mp hg_min 0 (mem_univ _)
  rw [indicatorNonnegL2PairCone_of_notMem hnot, EReal.coe_add_top,
    indicatorNonnegL2PairCone_of_mem (zero_mem_nonnegL2PairCone Ω), add_zero] at hle
  exact not_le_of_gt (EReal.coe_lt_top (H 0)) hle

private lemma existsUnique_isMinOn_add_indicator {H : DualEnergySpace Ω → ℝ}
    (hH_cont : Continuous H) (hH_conv : ConvexOn ℝ univ H)
    {μ : ℝ} (hμ : 0 < μ)
    (hH_strong : ∀ g h : DualEnergySpace Ω,
      H ((1 / 2 : ℝ) • (g + h)) ≤ (1 / 2 : ℝ) * H g + (1 / 2 : ℝ) * H h - (μ / 8) * ‖g - h‖ ^ 2)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hquad : ∀ g : DualEnergySpace Ω, c₀ * ‖g‖ ^ 2 - c₁ ≤ H g) :
    ∃! gStar : DualEnergySpace Ω,
      IsMinOn (fun g ↦ (H g : EReal) + indicatorNonnegL2PairCone Ω g) univ gStar := by
  obtain ⟨g₀, ⟨hg₀_mem, hg₀_min⟩, huniq⟩ := existsUnique_isMinOn_closedConvex
    (nonempty_nonnegL2PairCone Ω) (isClosed_nonnegL2PairCone Ω) (convex_nonnegL2PairCone Ω)
    hH_cont hH_conv hμ hH_strong hc₀ hquad
  have hmin_univ :
      IsMinOn (fun g ↦ (H g : EReal) + indicatorNonnegL2PairCone Ω g) univ g₀ := by
    rw [isMinOn_iff]
    intro g _
    by_cases hg : g ∈ nonnegL2PairCone Ω
    · rw [indicatorNonnegL2PairCone_of_mem hg₀_mem, add_zero,
        indicatorNonnegL2PairCone_of_mem hg, add_zero, EReal.coe_le_coe_iff]
      exact isMinOn_iff.mp hg₀_min g hg
    · rw [indicatorNonnegL2PairCone_of_notMem hg, EReal.coe_add_top]
      exact le_top
  refine ⟨g₀, hmin_univ, fun g hg_min ↦ ?_⟩
  have hg_mem := mem_nonnegL2PairCone_of_isMinOn hg_min
  have hg_cone : IsMinOn H (nonnegL2PairCone Ω) g := by
    rw [isMinOn_iff]
    intro y hy
    have hle := isMinOn_iff.mp hg_min y (mem_univ _)
    rwa [indicatorNonnegL2PairCone_of_mem hg_mem, add_zero,
      indicatorNonnegL2PairCone_of_mem hy, add_zero, EReal.coe_le_coe_iff] at hle
  exact (huniq g ⟨hg_mem, hg_cone⟩).trans (huniq g₀ ⟨hg₀_mem, hg₀_min⟩).symm

/-- Existence and uniqueness of the constrained finite-dimensional subspace minimizer of
`contQuadH A m α β` on `nonnegL2PairCone Ω ∩ dualApproxSubspace Ω U hU_meas hU_lt_top N` under
`-2α < β < 2α`. -/
theorem existsUnique_isMinOn_subspace (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α)
    {ι : ℕ → Type*}
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) (N : ℕ) [Finite (ι N)] :
    ∃! g₀ : DualEnergySpace Ω,
      g₀ ∈ nonnegL2PairCone Ω ∩
        (dualApproxSubspace Ω U hU_meas hU_lt_top N : Set (DualEnergySpace Ω)) ∧
        IsMinOn (contQuadH A m α β)
          (nonnegL2PairCone Ω ∩
            (dualApproxSubspace Ω U hU_meas hU_lt_top N : Set (DualEnergySpace Ω)))
          g₀ := by
  have hc : 0 < α - |β| / 2 := by
    have : |β| < 2 * α := abs_lt.mpr ⟨by linarith, hβ_high⟩
    linarith
  exact existsUnique_isMinOn_closedConvex
    (S := nonnegL2PairCone Ω ∩
      (dualApproxSubspace Ω U hU_meas hU_lt_top N : Set (DualEnergySpace Ω)))
    ⟨0, zero_mem_nonnegL2PairCone Ω, Submodule.zero_mem _⟩
    ((isClosed_nonnegL2PairCone Ω).inter (isClosed_dualApproxSubspace Ω U hU_meas hU_lt_top N))
    ((convex_nonnegL2PairCone Ω).inter (dualApproxSubspace Ω U hU_meas hU_lt_top N).convex)
    (continuous_contQuadH A m α β) (contQuadH_convexOn A m hβ_low.le hβ_high.le)
    (by positivity) (contQuadH_midpoint_strong_convex A m α β) (half_pos hc)
    (approxQuadH_lower_quad_explicit A (P := ContinuousLinearMap.id ℝ (DualEnergySpace Ω))
      (fun _ ↦ le_rfl) m hβ_low hβ_high)

/-- Existence and uniqueness of the global minimizer `g*` of `contObjF` under `-2α < β < 2α`. -/
theorem existsUnique_isMinOn_contObjF (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α) :
    ∃! gStar : DualEnergySpace Ω, IsMinOn (contObjF A m α β) univ gStar := by
  have hc : 0 < α - |β| / 2 := by
    have : |β| < 2 * α := abs_lt.mpr ⟨by linarith, hβ_high⟩
    linarith
  exact existsUnique_isMinOn_add_indicator (continuous_contQuadH A m α β)
    (contQuadH_convexOn A m hβ_low.le hβ_high.le) (by positivity)
    (contQuadH_midpoint_strong_convex A m α β) (half_pos hc)
    (approxQuadH_lower_quad_explicit A (P := ContinuousLinearMap.id ℝ (DualEnergySpace Ω))
      (fun _ ↦ le_rfl) m hβ_low hβ_high)

/-- Existence and uniqueness of the global minimizer `g*_N` of `approxObjF` for any contractive
continuous linear map `P` under `-2α < β < 2α`. -/
theorem existsUnique_isMinOn_approxObjF (A : DualEnergySpace Ω →L[ℝ] ℋ)
    {P : DualEnergySpace Ω →L[ℝ] DualEnergySpace Ω}
    (hP_norm : ∀ g : DualEnergySpace Ω, ‖P g‖ ≤ ‖g‖) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α) :
    ∃! gStarN : DualEnergySpace Ω, IsMinOn (approxObjF A P m α β) univ gStarN := by
  have hc : 0 < α - |β| / 2 := by
    have : |β| < 2 * α := abs_lt.mpr ⟨by linarith, hβ_high⟩
    linarith
  exact existsUnique_isMinOn_add_indicator (continuous_approxQuadH A P m α β)
    (approxQuadH_convexOn A hP_norm m hβ_low.le hβ_high.le) (by positivity)
    (approxQuadH_midpoint_strong_convex A hP_norm m α β) (half_pos hc)
    (approxQuadH_lower_quad_explicit A hP_norm m hβ_low hβ_high)

end ExistenceAndUniqueness

/-- For `0 < α`, every global minimizer of `approxObjF` with `P = dualPixelProj ... N` lies in
`nonnegL2PairCone Ω ∩ dualApproxSubspace ... N` and satisfies `F_N(g*_N) = F(g*_N)`. -/
theorem approxMinimizer_mem_subspace (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hα : 0 < α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) {gN : DualEnergySpace Ω}
    (hmin : IsMinOn (approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) univ gN) :
    gN ∈ nonnegL2PairCone Ω ∧
      gN ∈ dualApproxSubspace Ω U hU_meas hU_lt_top N ∧
        approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β gN = contObjF A m α β gN := by
  let P := dualPixelProj Ω U hU_meas hU_lt_top N
  have hgN_cone : gN ∈ nonnegL2PairCone Ω := mem_nonnegL2PairCone_of_isMinOn hmin
  have hPgN_cone : P gN ∈ nonnegL2PairCone Ω :=
    dualPixelProj_mem_nonnegL2PairCone Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top N hgN_cone
  have hle_P : approxObjF A P m α β gN ≤ approxObjF A P m α β (P gN) :=
    isMinOn_iff.mp hmin (P gN) (mem_univ _)
  rw [approxObjF_of_mem A P m α β hgN_cone, approxObjF_of_mem A P m α β hPgN_cone,
    EReal.coe_le_coe_iff, approxQuadH_def, approxQuadH_def,
    dualPixelProj_idem Ω U hU_meas hU_lt_top N gN,
    contRegR_eq_norm_sq, contRegR_eq_norm_sq] at hle_P
  have hnorm_le : ‖gN‖ ^ 2 ≤ ‖P gN‖ ^ 2 := by nlinarith
  have hpy := dualPixelProj_sub_orthogonal Ω U hU_meas hU_lt_top N gN
  have hsub_zero : gN - P gN = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖gN - P gN‖, norm_nonneg (gN - P gN)])
  have hPg_eq : P gN = gN := (sub_eq_zero.mp hsub_zero).symm
  have hgN_sub : gN ∈ dualApproxSubspace Ω U hU_meas hU_lt_top N :=
    (dualPixelProj_eq_self_iff Ω U hU_meas hU_lt_top N gN).mp hPg_eq
  refine ⟨hgN_cone, hgN_sub, ?_⟩
  rw [approxObjF_of_mem A P m α β hgN_cone, contObjF_of_mem A m α β hgN_cone,
    approxQuadH_def, contQuadH_def, hPg_eq]

/-- Under `-2α < β < 2α`, any global minimizer of `approxObjF` equals the unique subspace
minimizer of `contQuadH` on `nonnegL2PairCone Ω ∩ dualApproxSubspace ... N`. -/
theorem approxMinimizer_eq_subspaceMinimizer
    (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (N : ℕ) {gN gBar : DualEnergySpace Ω}
    (hminN : IsMinOn (approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) univ gN)
    (hminBar : gBar ∈ nonnegL2PairCone Ω ∩
        (dualApproxSubspace Ω U hU_meas hU_lt_top N : Set (DualEnergySpace Ω)) ∧
      IsMinOn (contQuadH A m α β)
        (nonnegL2PairCone Ω ∩
          (dualApproxSubspace Ω U hU_meas hU_lt_top N : Set (DualEnergySpace Ω)))
        gBar) :
    gN = gBar := by
  have hα : 0 < α := by linarith
  obtain ⟨hgN_cone, hgN_sub, hFN_eq⟩ :=
    approxMinimizer_mem_subspace A m hα U hU_meas hU_disj hU_cover hU_pos hU_lt_top N hminN
  have hminN_sub : IsMinOn (contQuadH A m α β)
      (nonnegL2PairCone Ω ∩
        (dualApproxSubspace Ω U hU_meas hU_lt_top N : Set (DualEnergySpace Ω)))
      gN := fun g ⟨hg_cone, hg_sub⟩ ↦ by
    have hPg_eq : dualPixelProj Ω U hU_meas hU_lt_top N g = g :=
      (dualPixelProj_eq_self_iff Ω U hU_meas hU_lt_top N g).mpr hg_sub
    have hle : approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β gN ≤
        approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β g :=
      isMinOn_iff.mp hminN g (mem_univ _)
    rw [hFN_eq, contObjF_of_mem A m α β hgN_cone,
      approxObjF_of_mem A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β hg_cone,
      approxQuadH_def, hPg_eq, ← contQuadH_def, EReal.coe_le_coe_iff] at hle
    exact hle
  obtain ⟨_, -, huniq⟩ := existsUnique_isMinOn_subspace A m hβ_low hβ_high U hU_meas hU_lt_top N
  exact (huniq gN ⟨⟨hgN_cone, hgN_sub⟩, hminN_sub⟩).trans (huniq gBar hminBar).symm

/-- Pointwise convergence `H_N(g) → H(g)` for every `g ∈ DualEnergySpace Ω` as pixel diameters
vanish. -/
theorem approxQuadH_tendsto_contQuadH (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ) (α β : ℝ)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    (g : DualEnergySpace Ω) :
    Tendsto (fun N ↦ approxQuadH A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β g)
      atTop (𝓝 (contQuadH A m α β g)) := by
  have hP := dualPixelProj_tendsto Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top hU_diam g
  have h1 : Tendsto (fun N ↦ ‖m - A (dualPixelProj Ω U hU_meas hU_lt_top N g)‖ ^ 2)
      atTop (𝓝 (‖m - A g‖ ^ 2)) :=
    ((continuous_const.sub A.continuous).norm.pow 2).continuousAt.tendsto.comp hP
  have h2 : Tendsto (fun N ↦ contSepS (dualPixelProj Ω U hU_meas hU_lt_top N g))
      atTop (𝓝 (contSepS g)) := by
    simp_rw [contSepS_eq_inner]
    have hp0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 0).continuousAt.tendsto.comp hP
    have hp1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ L2Omega Ω) 1).continuousAt.tendsto.comp hP
    exact hp0.inner hp1
  simp_rw [approxQuadH_def, contQuadH_def]
  exact ((h1.add tendsto_const_nhds).add (h2.const_mul β))

private lemma dualPixelProj_tendsto_toWeakSpace
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    {uSeq : ℕ → DualEnergySpace Ω} {u : DualEnergySpace Ω}
    (hu : Tendsto (fun N ↦ toWeakSpace ℝ (DualEnergySpace Ω) (uSeq N)) atTop
      (𝓝 (toWeakSpace ℝ (DualEnergySpace Ω) u))) :
    Tendsto (fun N ↦ toWeakSpace ℝ (DualEnergySpace Ω)
      (dualPixelProj Ω U hU_meas hU_lt_top N (uSeq N))) atTop
      (𝓝 (toWeakSpace ℝ (DualEnergySpace Ω) u)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro ℓ
  obtain ⟨v, hv⟩ := (InnerProductSpace.toDual ℝ (DualEnergySpace Ω)).surjective ℓ
  have hℓ_eq (z : DualEnergySpace Ω) : ℓ z = ⟪v, z⟫_ℝ := by
    rw [← hv, InnerProductSpace.toDual_apply_apply]
  simp_rw [hℓ_eq]
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  let B : ℝ := max M 0
  have hv_strong := dualPixelProj_tendsto Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top hU_diam v
  have hterm1 : Tendsto (fun N ↦ ⟪dualPixelProj Ω U hU_meas hU_lt_top N v - v, uSeq N⟫_ℝ)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hv_strong).mul_const B)
    have huN_le : ‖uSeq N‖ ≤ B := (hM (uSeq N) (mem_range_self N)).trans (le_max_left M 0)
    calc ‖⟪dualPixelProj Ω U hU_meas hU_lt_top N v - v, uSeq N⟫_ℝ‖
        ≤ ‖dualPixelProj Ω U hU_meas hU_lt_top N v - v‖ * ‖uSeq N‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖dualPixelProj Ω U hU_meas hU_lt_top N v - v‖ * B :=
          mul_le_mul_of_nonneg_left huN_le (norm_nonneg _)
  have hterm2 : Tendsto (fun N ↦ ⟪v, uSeq N⟫_ℝ) atTop (𝓝 ⟪v, u⟫_ℝ) := by
    simpa [hℓ_eq] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu ℓ
  have heq (N : ℕ) : ⟪v, dualPixelProj Ω U hU_meas hU_lt_top N (uSeq N)⟫_ℝ =
      ⟪dualPixelProj Ω U hU_meas hU_lt_top N v - v, uSeq N⟫_ℝ + ⟪v, uSeq N⟫_ℝ := by
    rw [← inner_dualPixelProj_eq, ← inner_add_left, sub_add_cancel]
  simp_rw [heq]
  simpa using hterm1.add hterm2

/-- Mosco convergence `F_N →^M F` under `-2α ≤ β ≤ 2α` for vanishing pixel diameters. -/
theorem tendstoMosco_approxObjF (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α ≤ β) (hβ_high : β ≤ 2 * α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N) :
    TauCeti.TendstoMosco
      (fun N ↦ approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β)
      (contObjF A m α β) := by
  let P := fun N ↦ dualPixelProj Ω U hU_meas hU_lt_top N
  have hH_weak := TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
    (contQuadH_convexOn A m hβ_low hβ_high).isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      ((continuous_contQuadH A m α β).lowerSemicontinuous.lowerSemicontinuousOn univ)
  rw [TauCeti.tendstoMosco_iff]
  refine ⟨fun g u hu ↦ ?_, fun g ↦ ?_⟩
  · have hPu : Tendsto (fun N ↦ toWeakSpace ℝ (DualEnergySpace Ω) (P N (u N))) atTop
        (𝓝 (toWeakSpace ℝ (DualEnergySpace Ω) g)) :=
      dualPixelProj_tendsto_toWeakSpace U hU_meas hU_disj hU_cover hU_pos hU_lt_top hU_diam hu
    have hH_Pu : (contQuadH A m α β g : EReal) ≤
        liminf (fun N ↦ (contQuadH A m α β (P N (u N)) : EReal)) atTop :=
      (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hH_weak) hPu
    have hdiff_nonneg (N : ℕ) : (0 : EReal) ≤
        ((α * (‖u N‖ ^ 2 - ‖P N (u N)‖ ^ 2) : ℝ) : EReal) := by
      rw [EReal.coe_nonneg]
      have hα_nn : 0 ≤ α := by linarith
      have hpy := dualPixelProj_sub_orthogonal Ω U hU_meas hU_lt_top N (u N)
      have hdiff : ‖u N‖ ^ 2 - ‖P N (u N)‖ ^ 2 = ‖u N - P N (u N)‖ ^ 2 := by linarith
      rw [hdiff]
      exact mul_nonneg hα_nn (sq_nonneg _)
    have happrox_eq (N : ℕ) : (approxQuadH A (P N) m α β (u N) : EReal) =
        (contQuadH A m α β (P N (u N)) : EReal) +
          ((α * (‖u N‖ ^ 2 - ‖P N (u N)‖ ^ 2) : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      rw [approxQuadH_def, contQuadH_def, contRegR_eq_norm_sq, contRegR_eq_norm_sq]
      ring
    have hH_le : (contQuadH A m α β g : EReal) ≤
        liminf (fun N ↦ (approxQuadH A (P N) m α β (u N) : EReal)) atTop := by
      refine hH_Pu.trans (liminf_le_liminf (Eventually.of_forall fun N ↦ ?_))
      rw [happrox_eq N]
      exact le_add_of_nonneg_right (hdiff_nonneg N)
    have h_ind := (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
      (isWeakSeqLowerSemicontinuous_indicatorNonnegL2PairCone Ω)) hu
    change (contQuadH A m α β g : EReal) + indicatorNonnegL2PairCone Ω g ≤
      liminf (fun N ↦ (approxQuadH A (P N) m α β (u N) : EReal) +
        indicatorNonnegL2PairCone Ω (u N)) atTop
    exact (add_le_add hH_le h_ind).trans EReal.le_liminf_add
  · by_cases hg : g ∈ nonnegL2PairCone Ω
    · refine ⟨fun N ↦ P N g, dualPixelProj_tendsto Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top
        hU_diam g, ?_⟩
      have hPN_cone (N : ℕ) : P N g ∈ nonnegL2PairCone Ω :=
        dualPixelProj_mem_nonnegL2PairCone Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top N hg
      have heq (N : ℕ) :
          approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β (P N g) =
            (contQuadH A m α β (P N g) : EReal) := by
        rw [approxObjF_of_mem A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β (hPN_cone N),
          approxQuadH_def, dualPixelProj_idem Ω U hU_meas hU_lt_top N g, contQuadH_def]
      rw [show (fun N ↦ approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β (P N g)) =
          fun N ↦ (contQuadH A m α β (P N g) : EReal) from funext heq]
      have hlim := (continuous_coe_real_ereal.tendsto (contQuadH A m α β g)).comp
        ((continuous_contQuadH A m α β).continuousAt.tendsto.comp
          (dualPixelProj_tendsto Ω U hU_meas hU_disj hU_cover hU_pos hU_lt_top hU_diam g))
      dsimp only [Function.comp_def] at hlim
      dsimp only [P]
      rw [hlim.limsup_eq, contObjF_of_mem A m α β hg]
    · refine ⟨fun _ ↦ g, tendsto_const_nhds, ?_⟩
      rw [contObjF_of_notMem A m α β hg]
      exact le_top

/-- Norm `Γ`-convergence `F_N →^Γ F` under `-2α ≤ β ≤ 2α` for vanishing pixel diameters. -/
theorem tendstoGamma_approxObjF (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α ≤ β) (hβ_high : β ≤ 2 * α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N) :
    TauCeti.TendstoGamma
      (fun N ↦ approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β)
      (contObjF A m α β) :=
  (tendstoMosco_approxObjF A m hβ_low hβ_high U hU_meas hU_disj hU_cover hU_pos hU_lt_top
    hU_diam).tendstoGamma

/-- Uniform norm-coercivity (equicoercivity) of `(F_N)` under `-2α < β < 2α`. -/
theorem isUniformNormCoercive_approxObjF (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤) :
    TauCeti.IsUniformNormCoercive
      (fun N ↦ approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) := by
  have hc : 0 < α - |β| / 2 := by
    have : |β| < 2 * α := abs_lt.mpr ⟨by linarith, hβ_high⟩
    linarith
  refine TauCeti.isUniformNormCoercive_of_rpow_norm_le (half_pos hc) one_le_two
    (β := (2 * ‖m‖ ^ 2 * ‖A‖ ^ 2) / (α - |β| / 2)) fun N g ↦ ?_
  by_cases hg : g ∈ nonnegL2PairCone Ω
  · rw [approxObjF_of_mem A _ m α β hg, EReal.coe_le_coe_iff, Real.rpow_two]
    exact approxQuadH_lower_quad_explicit A (norm_dualPixelProj_le_norm Ω U hU_meas hU_lt_top N)
      m hβ_low hβ_high g
  · rw [approxObjF_of_notMem A _ m α β hg]
    exact le_top

section ConvergenceTheorems

/-- Convergence of minimum values `H(g*_N) → H(g*)` (equivalently `F_N(g*_N) → F(g*)`) under
`-2α < β < 2α` as maximal pixel diameter tends to `0`. -/
theorem tendsto_iInf_approxObjF (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    {gStarN : ℕ → DualEnergySpace Ω} {gStar : DualEnergySpace Ω}
    (hminN : ∀ N, IsMinOn (approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) univ
      (gStarN N))
    (hmin : IsMinOn (contObjF A m α β) univ gStar) :
    Tendsto (fun N ↦ contQuadH A m α β (gStarN N)) atTop (𝓝 (contQuadH A m α β gStar)) := by
  have hα : 0 < α := by linarith
  have hM := tendstoMosco_approxObjF A m hβ_low.le hβ_high.le U hU_meas hU_disj hU_cover hU_pos
    hU_lt_top hU_diam
  have hcoerc := isUniformNormCoercive_approxObjF A m hβ_low hβ_high U hU_meas hU_lt_top
  have hinf :=
    hM.tendsto_iInf TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hcoerc
  have hgStar_cone : gStar ∈ nonnegL2PairCone Ω := mem_nonnegL2PairCone_of_isMinOn hmin
  have hiInf_eq : (⨅ g, contObjF A m α β g) = (contQuadH A m α β gStar : EReal) :=
    le_antisymm ((iInf_le _ gStar).trans_eq (contObjF_of_mem A m α β hgStar_cone))
      (le_iInf fun g ↦ (contObjF_of_mem A m α β hgStar_cone) ▸ hmin (mem_univ g))
  have hiInfN_eq (N : ℕ) :
      (⨅ g, approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β g) =
        (contQuadH A m α β (gStarN N) : EReal) := by
    obtain ⟨hgN_cone, -, hFN_eq⟩ :=
      approxMinimizer_mem_subspace A m hα U hU_meas hU_disj hU_cover hU_pos hU_lt_top N (hminN N)
    refine le_antisymm ?_ ?_
    · rw [← contObjF_of_mem A m α β hgN_cone, ← hFN_eq]
      exact iInf_le _ (gStarN N)
    · rw [← contObjF_of_mem A m α β hgN_cone, ← hFN_eq]
      exact le_iInf fun g ↦ hminN N (mem_univ g)
  simp_rw [hiInfN_eq, hiInf_eq] at hinf
  exact EReal.tendsto_coe.mp hinf

/-- Weak convergence `g*_N ⇀ g*` in `DualEnergySpace Ω` under `-2α < β < 2α` for pixel partitions
whose maximal diameter vanishes. -/
theorem tendsto_toWeakSpace_approxMinimizers (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    {gStarN : ℕ → DualEnergySpace Ω} {gStar : DualEnergySpace Ω}
    (hminN : ∀ N, IsMinOn (approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) univ
      (gStarN N))
    (hmin : IsMinOn (contObjF A m α β) univ gStar) :
    Tendsto (fun N ↦ toWeakSpace ℝ (DualEnergySpace Ω) (gStarN N)) atTop
      (𝓝 (toWeakSpace ℝ (DualEnergySpace Ω) gStar)) := by
  have hM := tendstoMosco_approxObjF A m hβ_low.le hβ_high.le U hU_meas hU_disj hU_cover hU_pos
    hU_lt_top hU_diam
  have hcoerc := isUniformNormCoercive_approxObjF A m hβ_low hβ_high U hU_meas hU_lt_top
  obtain ⟨_, -, huniq⟩ := existsUnique_isMinOn_contObjF A m hβ_low hβ_high
  exact hM.tendsto_toWeakSpace_of_unique_isMinOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hcoerc hmin
    (fun y hy ↦ (huniq y hy).trans (huniq gStar hmin).symm) hminN

/-- Convergence of the quadratic form `Q(g*_N) → Q(g*)` for minimizers under `-2α < β < 2α`. -/
theorem tendsto_contQuadFormQ_minimizers (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    {gStarN : ℕ → DualEnergySpace Ω} {gStar : DualEnergySpace Ω}
    (hminN : ∀ N, IsMinOn (approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) univ
      (gStarN N))
    (hmin : IsMinOn (contObjF A m α β) univ gStar) :
    Tendsto (fun N ↦ contQuadFormQ A α β (gStarN N)) atTop (𝓝 (contQuadFormQ A α β gStar)) := by
  have hH_lim := tendsto_iInf_approxObjF A m hβ_low hβ_high U hU_meas hU_disj hU_cover hU_pos
    hU_lt_top hU_diam hminN hmin
  have hweak := tendsto_toWeakSpace_approxMinimizers A m hβ_low hβ_high U hU_meas hU_disj hU_cover
    hU_pos hU_lt_top hU_diam hminN hmin
  let ℓ : StrongDual ℝ (DualEnergySpace Ω) := (innerSL ℝ m).comp A
  have hℓ_lim : Tendsto (fun N ↦ ⟪m, A (gStarN N)⟫_ℝ) atTop (𝓝 ⟪m, A gStar⟫_ℝ) := by
    simpa [ℓ] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak ℓ
  have heq (g : DualEnergySpace Ω) :
      contQuadFormQ A α β g = contQuadH A m α β g + 2 * ⟪m, A g⟫_ℝ - ‖m‖ ^ 2 := by
    linarith [contQuadFormQ_expansion A m α β g]
  simp_rw [heq]
  exact (hH_lim.add (hℓ_lim.const_mul 2)).sub_const (‖m‖ ^ 2)

/-- Convergence of the discretized quadratic form `Q_N(g*_N) → Q(g*)` under `-2α < β < 2α`. -/
theorem tendsto_approxQuadFormQ_minimizers (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    {gStarN : ℕ → DualEnergySpace Ω} {gStar : DualEnergySpace Ω}
    (hminN : ∀ N, IsMinOn (approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) univ
      (gStarN N))
    (hmin : IsMinOn (contObjF A m α β) univ gStar) :
    Tendsto (fun N ↦ approxQuadFormQ A (dualPixelProj Ω U hU_meas hU_lt_top N) α β (gStarN N))
      atTop (𝓝 (contQuadFormQ A α β gStar)) := by
  have hα : 0 < α := by linarith
  have heq (N : ℕ) :
      approxQuadFormQ A (dualPixelProj Ω U hU_meas hU_lt_top N) α β (gStarN N) =
        contQuadFormQ A α β (gStarN N) := by
    obtain ⟨-, hgN_sub, -⟩ :=
      approxMinimizer_mem_subspace A m hα U hU_meas hU_disj hU_cover hU_pos hU_lt_top N (hminN N)
    have hPg := (dualPixelProj_eq_self_iff Ω U hU_meas hU_lt_top N (gStarN N)).mpr hgN_sub
    rw [approxQuadFormQ_def, contQuadFormQ_def, hPg]
  simp_rw [heq]
  exact tendsto_contQuadFormQ_minimizers A m hβ_low hβ_high U hU_meas hU_disj hU_cover hU_pos
    hU_lt_top hU_diam hminN hmin

end ConvergenceTheorems

/-- **Hilbert Legendre property**: if `B` is a strongly positive continuous symmetric bilinear form
on a real inner product space `Y`, `y_N ⇀ y` weakly, and `B(y_N, y_N) → B(y, y)`, then
`‖y_N - y‖ → 0`. -/
theorem tendsto_norm_zero_of_tendsto_weak_of_stronglyPositive {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (B : Y →L[ℝ] Y →L[ℝ] ℝ)
    (hB_symm : ∀ x y : Y, B x y = B y x)
    {c : ℝ} (hc : 0 < c) (hB_coerc : ∀ x : Y, c * ‖x‖ ^ 2 ≤ B x x)
    {ySeq : ℕ → Y} {y : Y}
    (hy_weak : Tendsto (fun n ↦ toWeakSpace ℝ Y (ySeq n)) atTop (𝓝 (toWeakSpace ℝ Y y)))
    (hy_B : Tendsto (fun n ↦ B (ySeq n) (ySeq n)) atTop (𝓝 (B y y))) :
    Tendsto (fun n ↦ ‖ySeq n - y‖) atTop (𝓝 0) := by
  have hBy_lim : Tendsto (fun n ↦ B (ySeq n) y) atTop (𝓝 (B y y)) := by
    let ℓ : StrongDual ℝ Y := B.flip y
    simpa [ℓ, ContinuousLinearMap.flip_apply] using
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hy_weak ℓ
  have heq (n : ℕ) : B (ySeq n - y) (ySeq n - y) =
      B (ySeq n) (ySeq n) - 2 * B (ySeq n) y + B y y := by
    simp only [map_sub, sub_apply, hB_symm y (ySeq n)]
    ring
  have hBdiff_lim : Tendsto (fun n ↦ B (ySeq n - y) (ySeq n - y)) atTop (𝓝 0) := by
    simp_rw [heq]
    have hlim_zero : (B y y - 2 * B y y + B y y) = 0 := by ring
    simpa [hlim_zero] using (hy_B.sub (hBy_lim.const_mul 2)).add_const (B y y)
  have hsq_lim : Tendsto (fun n ↦ ‖ySeq n - y‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (hBdiff_lim.div_const c |>.trans_eq (by simp))
    rw [le_div_iff₀ hc, mul_comm]
    exact hB_coerc (ySeq n - y)
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim

section MainTheorem

/-- **Continuum convergence of discretized minimizers** under the sharp coercivity range
`-2α < β < 2α`: `‖g*_N - g*‖ → 0` and `g*_N → g*` in `L²(Ω)²`. -/
theorem discreteCont_tendsto_minimizers (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -2 * α < β) (hβ_high : β < 2 * α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    {gStarN : ℕ → DualEnergySpace Ω} {gStar : DualEnergySpace Ω}
    (hminN : ∀ N, IsMinOn (approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) univ
      (gStarN N))
    (hmin : IsMinOn (contObjF A m α β) univ gStar) :
    Tendsto (fun N ↦ ‖gStarN N - gStar‖) atTop (𝓝 0) ∧ Tendsto gStarN atTop (𝓝 gStar) := by
  have hweak := tendsto_toWeakSpace_approxMinimizers A m hβ_low hβ_high U hU_meas hU_disj hU_cover
    hU_pos hU_lt_top hU_diam hminN hmin
  have hQ_lim := tendsto_contQuadFormQ_minimizers A m hβ_low hβ_high U hU_meas hU_disj hU_cover
    hU_pos hU_lt_top hU_diam hminN hmin
  have hc : 0 < α - |β| / 2 := by
    have : |β| < 2 * α := abs_lt.mpr ⟨by linarith, hβ_high⟩
    linarith
  have hB_lim : Tendsto (fun N ↦ contQuadFormBilin A α β (gStarN N) (gStarN N)) atTop
      (𝓝 (contQuadFormBilin A α β gStar gStar)) := by
    simpa only [contQuadFormBilin_diag] using hQ_lim
  have hnorm_zero := tendsto_norm_zero_of_tendsto_weak_of_stronglyPositive
    (contQuadFormBilin A α β) (contQuadFormBilin_symm A α β) hc
    (fun g ↦ by rw [contQuadFormBilin_diag]; exact contQuadFormQ_ge A α β g) hweak hB_lim
  exact ⟨hnorm_zero, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero⟩

/-- Strong continuum convergence of discretized minimizers specialized to `-α < β < α`. -/
theorem discreteCont_tendsto_minimizers_of_abs_lt (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_low : -α < β) (hβ_high : β < α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    {gStarN : ℕ → DualEnergySpace Ω} {gStar : DualEnergySpace Ω}
    (hminN : ∀ N, IsMinOn (approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) univ
      (gStarN N))
    (hmin : IsMinOn (contObjF A m α β) univ gStar) :
    Tendsto (fun N ↦ ‖gStarN N - gStar‖) atTop (𝓝 0) ∧ Tendsto gStarN atTop (𝓝 gStar) :=
  discreteCont_tendsto_minimizers A m (by linarith) (by linarith) U hU_meas hU_disj hU_cover hU_pos
    hU_lt_top hU_diam hminN hmin

/-- Strong continuum convergence of discretized minimizers specialized to `0 < β < α`. -/
theorem discreteCont_tendsto_minimizers_of_pos_lt (A : DualEnergySpace Ω →L[ℝ] ℋ) (m : ℋ)
    {α β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < α)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (U : (N : ℕ) → ι N → Set (EuclideanSpace ℝ (Fin 2)))
    (hU_meas : ∀ N j, MeasurableSet (U N j))
    (hU_disj : ∀ N, Pairwise (Disjoint on (U N)))
    (hU_cover : ∀ N, ⋃ j, U N j = Ω)
    (hU_pos : ∀ N j, 0 < volume (U N j))
    (hU_lt_top : ∀ N j, volume (U N j) < ⊤)
    (hU_diam : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ N j, ∀ x ∈ U N j, ∀ y ∈ U N j, dist x y ≤ δ N)
    {gStarN : ℕ → DualEnergySpace Ω} {gStar : DualEnergySpace Ω}
    (hminN : ∀ N, IsMinOn (approxObjF A (dualPixelProj Ω U hU_meas hU_lt_top N) m α β) univ
      (gStarN N))
    (hmin : IsMinOn (contObjF A m α β) univ gStar) :
    Tendsto (fun N ↦ ‖gStarN N - gStar‖) atTop (𝓝 0) ∧ Tendsto gStarN atTop (𝓝 gStar) :=
  discreteCont_tendsto_minimizers A m (by linarith) (by linarith) U hU_meas hU_disj hU_cover hU_pos
    hU_lt_top hU_diam hminN hmin

end MainTheorem

end VariationalConvergence

end Papers.arxiv_2107_03535
