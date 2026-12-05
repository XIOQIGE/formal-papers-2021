module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04412.GrushinDirectIntegralInclusion
public import Papers.arxiv_2101_04412.OperatorSchemes

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Direct Integral Scheme: Theorems 1 and 2

This module formalizes Theorems 1 and 2 from Section 2 (`Constant-fiber direct integral scheme`,
`Quantum_confinement.tex:346-364`) of Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin
planes* (`arXiv:2101.04412v1`), proved under standard Lean axioms.

## Main results

* `Papers.«arxiv-2101.04412».grushinDirectIntegralOp_isClosed_symmetric_extension`:
  Theorem 1(1), showing that $B_\alpha$ is a closed symmetric extension of
  $A_\alpha$.
* `Papers.«arxiv-2101.04412».isSelfAdjoint_grushinDirectIntegralOp_of_ae_isEssentiallySelfAdjoint`:
  Theorem 1(2), proving that if $A_\alpha(\xi)$ is essentially self-adjoint for
  a.e. $\xi \in \mathbb{R}$, then $B_\alpha$ is self-adjoint.
* `Papers.«arxiv-2101.04412».ae_isEssentiallySelfAdjoint_of_isSelfAdjoint_grushinDirectIntegralOp`:
  Theorem 1(3), proving the converse that self-adjointness of $B_\alpha$ implies
  essential self-adjointness of $A_\alpha(\xi)$ for a.e. $\xi \in \mathbb{R}$.
* `Papers.«arxiv-2101.04412».adjoint_grushinSchrodingerOp_le_grushinDirectIntegralOp`:
  Theorem 1(4), proving $A_\alpha^* \le B_\alpha$ whenever $B_\alpha$ is
  self-adjoint.
* `Papers.«arxiv-2101.04412».theorem_1_directIntegral`: consolidated statement of all four parts of
  Theorem 1.
* `Papers.«arxiv-2101.04412».isEssentiallySelfAdjoint_grushinSchrodingerOp_iff`,
  `Papers.«arxiv-2101.04412».isEssentiallySelfAdjoint_grushinLaplaceBeltramiOp_iff_ae_fiber`,
  and
`Papers.«arxiv-2101.04412».isEssentiallySelfAdjoint_grushinLaplaceBeltramiHalfPlaneOp_iff_ae_fiber`
  (`Quantum_confinement.tex:357-364`): Theorem 2, establishing that $A_\alpha$
  (and equivalently $\Delta_\alpha$ on $M_\alpha$ or the weighted half-plane) is essentially
  self-adjoint iff $A_\alpha(\xi)$ is essentially self-adjoint for a.e. $\xi \in \mathbb{R}$.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Distributions ENNReal FourierTransform InnerProductSpace
  LineDeriv LinearPMap SchwartzMap Topology

noncomputable section

namespace Papers.arxiv_2101_04412

/-! ### 1. Auxiliary Fiber-Difference and Cutoff Machinery -/

private lemma contDiffOn_rpow_two_mul_pos (α : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ (2 * α)) grushinOpenPosReal := fun _ hx ↦
  (Real.contDiffAt_rpow_const_of_ne (n := (∞ : ℕ∞ω))
    (mem_grushinOpenPosReal_iff.mp hx).ne').contDiffWithinAt

private def mulPow2AlphaTestFun (α : ℝ) (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    𝓓(grushinOpenPosReal, ℂ) :=
  (TestFunction.exists_coe_eq_smul_of_contDiffOn (contDiffOn_rpow_two_mul_pos α) φ).choose

private lemma mulPow2AlphaTestFun_apply (α : ℝ) (φ : 𝓓(grushinOpenPosReal, ℂ)) (x : ℝ) :
    mulPow2AlphaTestFun α φ x = ((x ^ (2 * α) : ℝ) : ℂ) * φ x := by
  have h :=
    (TestFunction.exists_coe_eq_smul_of_contDiffOn (contDiffOn_rpow_two_mul_pos α) φ).choose_spec
  simpa [mulPow2AlphaTestFun, Complex.real_smul] using congrFun h x

private lemma grushinFiberOp_apply_eq_zero_sub (α ξ : ℝ) (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    grushinFiberOp α ξ ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
        ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩ =
      grushinFiberOp α 0 ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
        ambientToLp_mem_grushinFiberOp_domain α 0 φ⟩ -
      ((ξ ^ 2 : ℝ) : ℂ) •
        TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) (mulPow2AlphaTestFun α φ) := by
  apply Lp.ext
  let μₓ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let A0 := grushinFiberOp α 0 ⟨TestFunction.ambientToLp 2 μₓ φ,
    ambientToLp_mem_grushinFiberOp_domain α 0 φ⟩
  let mφ := TestFunction.ambientToLp 2 μₓ (mulPow2AlphaTestFun α φ)
  filter_upwards [grushinFiberOp_apply_ambientToLp_ae α ξ φ,
    grushinFiberOp_apply_ambientToLp_ae α 0 φ,
    Lp.coeFn_sub A0 (((ξ ^ 2 : ℝ) : ℂ) • mφ),
    Lp.coeFn_smul (((ξ ^ 2 : ℝ) : ℂ)) mφ,
    TestFunction.coeFn_ambientToLp (p := 2) (ν := μₓ) (mulPow2AlphaTestFun α φ)] with
    x hξ h0 hsub hsmul hm
  rw [hξ, hsub, Pi.sub_apply, h0, hsmul, Pi.smul_apply, hm, mulPow2AlphaTestFun_apply]
  simp only [grushinFiberPotential_def, smul_eq_mul]
  push_cast
  ring

private lemma grushinFiberOp_sub_apply_norm (α ξ ξ₀ : ℝ) (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    ‖grushinFiberOp α ξ ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
          ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩ -
        grushinFiberOp α ξ₀ ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
          ambientToLp_mem_grushinFiberOp_domain α ξ₀ φ⟩‖ =
      |ξ ^ 2 - ξ₀ ^ 2| *
        ‖TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ)))
          (mulPow2AlphaTestFun α φ)‖ := by
  rw [grushinFiberOp_apply_eq_zero_sub α ξ φ, grushinFiberOp_apply_eq_zero_sub α ξ₀ φ,
    sub_sub_sub_cancel_left, ← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm]

/-! ### 2. Theorem 1(1) and 1(2): Closed Symmetric Extension and Self-Adjointness -/

/-- **Theorem 1(1)** (`Quantum_confinement.tex:348`):
$B_\alpha$ is a closed symmetric extension of $A_\alpha$. -/
theorem grushinDirectIntegralOp_isClosed_symmetric_extension (α : ℝ) :
    (grushinDirectIntegralOp α).IsClosed ∧
      (grushinDirectIntegralOp α).IsFormalAdjoint (grushinDirectIntegralOp α) ∧
      grushinSchrodingerOp α ≤ grushinDirectIntegralOp α :=
  ⟨isClosed_grushinDirectIntegralOp α, isFormalAdjoint_grushinDirectIntegralOp α,
    grushinSchrodingerOp_le_grushinDirectIntegralOp α⟩

private lemma continuousOn_resolvent_grushinFiberOp_closure (α : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (v : GrushinFiberL2) :
    ContinuousOn (fun ξ : ℝ ↦ ((grushinFiberOp α ξ).closure).resolvent z v)
      {ξ : ℝ | (grushinFiberOp α ξ).IsEssentiallySelfAdjoint} := by
  let S : Set ℝ := {ξ : ℝ | (grushinFiberOp α ξ).IsEssentiallySelfAdjoint}
  intro ξ₀ hξ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let T₀ := (grushinFiberOp α ξ₀).closure
  have hT₀ : IsSelfAdjoint T₀ := hξ₀.isSelfAdjoint_closure
  have hz₀ : z ∈ T₀.resolventSet := hT₀.mem_resolventSet_of_im_ne_zero hz
  have hnorm₀ : ‖T₀.resolvent z‖ ≤ |z.im|⁻¹ := hT₀.norm_resolvent_le hz
  let y₀ : GrushinFiberL2 := T₀.resolvent z v
  have hy₀ : y₀ ∈ T₀.domain := LinearPMap.resolvent_mem_domain hz₀ v
  have hv₀ : z • y₀ - T₀ ⟨y₀, hy₀⟩ = v := LinearPMap.smul_sub_apply_resolvent hz₀ v
  have him_pos : 0 < |z.im| := abs_pos.mpr hz
  have hden_pos : 0 < 3 * (‖z‖ + 1) := by positivity
  let η : ℝ := |z.im| * ε / (3 * (‖z‖ + 1))
  have hη_pos : 0 < η := div_pos (mul_pos him_pos hε) hden_pos
  have hmem_cl : (y₀, T₀ ⟨y₀, hy₀⟩) ∈ closure ((grushinFiberOp α ξ₀).graph :
      Set (GrushinFiberL2 × GrushinFiberL2)) := by
    have hgraph : (y₀, T₀ ⟨y₀, hy₀⟩) ∈ T₀.graph :=
      (LinearPMap.mem_graph_iff T₀).mpr ⟨⟨y₀, hy₀⟩, rfl, rfl⟩
    rwa [← (isClosable_grushinFiberOp α ξ₀).graph_closure_eq_closure_graph] at hgraph
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp hmem_cl η hη_pos
  obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff (grushinFiberOp α ξ₀)).mp hp_mem
  have hx_dom : (x : GrushinFiberL2) ∈ posRealTestSubmodule := by
    rw [← grushinFiberOp_domain α ξ₀]; exact x.2
  obtain ⟨φ, hφ_eq⟩ := (mem_posRealTestSubmodule_iff _).mp hx_dom
  let μₓ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let u : GrushinFiberL2 := TestFunction.ambientToLp 2 μₓ φ
  have hxu : (x : GrushinFiberL2) = u := hφ_eq.symm
  have hp1 : p.1 = u := hx1.symm.trans hxu
  have hp2 : p.2 = grushinFiberOp α ξ₀ ⟨u, ambientToLp_mem_grushinFiberOp_domain α ξ₀ φ⟩ := by
    rw [← hx2]
    exact congrArg (grushinFiberOp α ξ₀) (Subtype.ext hxu)
  rw [Prod.dist_eq, max_lt_iff] at hp_dist
  have hdist1 : ‖u - y₀‖ < η := by
    rw [← dist_eq_norm, dist_comm, ← hp1]
    exact hp_dist.1
  have hdist2 : ‖grushinFiberOp α ξ₀ ⟨u, ambientToLp_mem_grushinFiberOp_domain α ξ₀ φ⟩ -
      T₀ ⟨y₀, hy₀⟩‖ < η := by
    rw [← dist_eq_norm, dist_comm, ← hp2]
    exact hp_dist.2
  let A0u := grushinFiberOp α ξ₀ ⟨u, ambientToLp_mem_grushinFiberOp_domain α ξ₀ φ⟩
  have hres_diff : ‖(z • u - A0u) - v‖ < |z.im| * ε / 3 := by
    have hsplit : (z • u - A0u) - v = z • (u - y₀) - (A0u - T₀ ⟨y₀, hy₀⟩) := by
      rw [← hv₀, smul_sub]; abel
    rw [hsplit]
    calc
      ‖z • (u - y₀) - (A0u - T₀ ⟨y₀, hy₀⟩)‖
          ≤ ‖z • (u - y₀)‖ + ‖A0u - T₀ ⟨y₀, hy₀⟩‖ := norm_sub_le _ _
      _ = ‖z‖ * ‖u - y₀‖ + ‖A0u - T₀ ⟨y₀, hy₀⟩‖ := by rw [norm_smul]
      _ < ‖z‖ * η + η := by
          have h1 : ‖z‖ * ‖u - y₀‖ ≤ ‖z‖ * η :=
            mul_le_mul_of_nonneg_left hdist1.le (norm_nonneg z)
          linarith
      _ = (‖z‖ + 1) * η := by ring
      _ = |z.im| * ε / 3 := by
          dsimp only [η]
          field_simp [hden_pos.ne']
  let C : ℝ := ‖TestFunction.ambientToLp 2 μₓ (mulPow2AlphaTestFun α φ)‖
  have hcont_aux : ContinuousAt (fun ξ : ℝ ↦ |z.im|⁻¹ * (|ξ ^ 2 - ξ₀ ^ 2| * C)) ξ₀ :=
    (continuousAt_const.mul
      (((continuousAt_id.pow 2).sub continuousAt_const).abs.mul continuousAt_const))
  have hval_aux : |z.im|⁻¹ * (|ξ₀ ^ 2 - ξ₀ ^ 2| * C) = 0 := by simp
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont_aux (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun {ξ} hξ hdist_ξ ↦ ?_⟩
  let Tξ := (grushinFiberOp α ξ).closure
  have hTξ : IsSelfAdjoint Tξ := hξ.isSelfAdjoint_closure
  have hzξ : z ∈ Tξ.resolventSet := hTξ.mem_resolventSet_of_im_ne_zero hz
  have hnormξ : ‖Tξ.resolvent z‖ ≤ |z.im|⁻¹ := hTξ.norm_resolvent_le hz
  let Aξu := grushinFiberOp α ξ ⟨u, ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩
  have hu_resξ : Tξ.resolvent z (z • u - Aξu) = u := by
    have hdom_cl : u ∈ Tξ.domain :=
      (grushinFiberOp α ξ).le_closure.1 (ambientToLp_mem_grushinFiberOp_domain α ξ φ)
    have hcl_eq : Tξ ⟨u, hdom_cl⟩ = Aξu := ((grushinFiberOp α ξ).le_closure.2 rfl).symm
    rw [← hcl_eq]
    exact LinearPMap.resolvent_smul_sub_apply hzξ ⟨u, hdom_cl⟩
  have hu_res0 : T₀.resolvent z (z • u - A0u) = u := by
    have hdom_cl : u ∈ T₀.domain :=
      (grushinFiberOp α ξ₀).le_closure.1 (ambientToLp_mem_grushinFiberOp_domain α ξ₀ φ)
    have hcl_eq : T₀ ⟨u, hdom_cl⟩ = A0u := ((grushinFiberOp α ξ₀).le_closure.2 rfl).symm
    rw [← hcl_eq]
    exact LinearPMap.resolvent_smul_sub_apply hz₀ ⟨u, hdom_cl⟩
  have hstep1 : ‖Tξ.resolvent z v - u‖ ≤ |z.im|⁻¹ * ‖v - (z • u - Aξu)‖ := by
    conv_lhs => rw [← hu_resξ, ← map_sub]
    exact (Tξ.resolvent z).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right hnormξ (norm_nonneg _))
  have hstep2 : ‖u - T₀.resolvent z v‖ ≤ |z.im|⁻¹ * ‖(z • u - A0u) - v‖ := by
    conv_lhs => rw [← hu_res0, ← map_sub]
    exact (T₀.resolvent z).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right hnorm₀ (norm_nonneg _))
  have hstep_ξ : ‖v - (z • u - Aξu)‖ ≤ ‖(z • u - A0u) - v‖ + |ξ ^ 2 - ξ₀ ^ 2| * C := by
    have heq : v - (z • u - Aξu) = (Aξu - A0u) - ((z • u - A0u) - v) := by abel
    rw [heq]
    have hA_diff : ‖Aξu - A0u‖ = |ξ ^ 2 - ξ₀ ^ 2| * C :=
      grushinFiberOp_sub_apply_norm α ξ ξ₀ φ
    linarith [norm_sub_le (Aξu - A0u) ((z • u - A0u) - v), hA_diff]
  have haux_lt : |z.im|⁻¹ * (|ξ ^ 2 - ξ₀ ^ 2| * C) < ε / 3 := by
    have hlt := hδ hdist_ξ
    rw [hval_aux, Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity)] at hlt
    exact hlt
  have hterm1 : |z.im|⁻¹ * ‖(z • u - A0u) - v‖ < ε / 3 := by
    calc
      |z.im|⁻¹ * ‖(z • u - A0u) - v‖
          < |z.im|⁻¹ * (|z.im| * ε / 3) :=
            mul_lt_mul_of_pos_left hres_diff (inv_pos.mpr him_pos)
      _ = ε / 3 := by field_simp [him_pos.ne']
  rw [dist_eq_norm, show Tξ.resolvent z v - T₀.resolvent z v =
      (Tξ.resolvent z v - u) + (u - T₀.resolvent z v) by abel]
  have htri := norm_add_le (Tξ.resolvent z v - u) (u - T₀.resolvent z v)
  have hmul_le : |z.im|⁻¹ * ‖v - (z • u - Aξu)‖ ≤
      |z.im|⁻¹ * ‖(z • u - A0u) - v‖ + |z.im|⁻¹ * (|ξ ^ 2 - ξ₀ ^ 2| * C) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hstep_ξ (inv_nonneg.mpr (abs_nonneg _))
  linarith

private lemma aestronglyMeasurable_resolvent_grushinFiberOp_closure (α : ℝ)
    (h : ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint)
    {z : ℂ} (hz : z.im ≠ 0) (v : GrushinFiberL2) :
    AEStronglyMeasurable (fun ξ : ℝ ↦ ((grushinFiberOp α ξ).closure).resolvent z v)
      (volume : Measure ℝ) := by
  let S : Set ℝ := {ξ : ℝ | (grushinFiberOp α ξ).IsEssentiallySelfAdjoint}
  obtain ⟨N, hSc_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let M : Set ℝ := Nᶜ
  have hM_meas : MeasurableSet M := hN_meas.compl
  have hM_sub : M ⊆ S := compl_subset_comm.mp hSc_sub
  have hMc_zero : (volume : Measure ℝ) Mᶜ = 0 := by simpa [M] using hN_zero
  have haesm : AEStronglyMeasurable (fun ξ : ℝ ↦ ((grushinFiberOp α ξ).closure).resolvent z v)
      ((volume : Measure ℝ).restrict M) :=
    ((continuousOn_resolvent_grushinFiberOp_closure α hz v).mono hM_sub).aestronglyMeasurable
      hM_meas
  have hvol_eq : (volume : Measure ℝ).restrict M = volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hMc_zero)
  rwa [hvol_eq] at haesm

/-- **Theorem 1(2)** (`Quantum_confinement.tex:349`):
if $A_\alpha(\xi)$ is essentially self-adjoint for almost every $\xi \in \mathbb{R}$, then
$B_\alpha = \int_\mathbb{R}^\oplus \overline{A_\alpha(\xi)}\,\mathrm{d}\xi$ is self-adjoint. -/
theorem isSelfAdjoint_grushinDirectIntegralOp_of_ae_isEssentiallySelfAdjoint (α : ℝ)
    (h : ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint) :
    IsSelfAdjoint (grushinDirectIntegralOp α) := by
  rw [grushinDirectIntegralOp_def]
  exact MeasureTheory.isSelfAdjoint_fiberedOp (volume : Measure ℝ)
    (fun ξ ↦ (grushinFiberOp α ξ).closure)
    (h.mono fun _ hξ ↦ hξ.isSelfAdjoint_closure)
    (fun v ↦ aestronglyMeasurable_resolvent_grushinFiberOp_closure α h
      (by simp : Complex.I.im ≠ 0) v)
    (fun v ↦ aestronglyMeasurable_resolvent_grushinFiberOp_closure α h
      (by simp : (-Complex.I).im ≠ 0) v)

/-! ### 3. Theorem 1(3): Converse Essential Self-Adjointness of Fibers -/

private lemma ae_mem_range_smul_sub_of_isSelfAdjoint_directIntegral (α : ℝ)
    (hB : IsSelfAdjoint (grushinDirectIntegralOp α)) {z : ℂ} (hz : z.im ≠ 0)
    (d : GrushinFiberL2) :
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      d ∈ Set.range (fun x : (grushinFiberOp α ξ).closure.domain ↦
        z • (x : GrushinFiberL2) - (grushinFiberOp α ξ).closure x) := by
  rw [grushinDirectIntegralOp_def] at hB
  let A := fun ξ : ℝ ↦ (grushinFiberOp α ξ).closure
  have hall : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ R : ℕ,
      ξ ∈ Set.Icc (-(R : ℝ)) (R : ℝ) →
        d ∈ Set.range (fun x : (A ξ).domain ↦ z • (x : GrushinFiberL2) - A ξ x) := by
    rw [ae_all_iff]
    intro R
    let sR : Set ℝ := Set.Icc (-(R : ℝ)) (R : ℝ)
    have hsR_meas : MeasurableSet sR := measurableSet_Icc
    have hsR_fin : (volume : Measure ℝ) sR ≠ ⊤ := measure_Icc_lt_top.ne
    let g : GrushinDirectIntL2 := indicatorConstLp 2 hsR_meas hsR_fin d
    obtain ⟨u, hu⟩ := hB.smul_sub_surjective hz g
    filter_upwards [fiberedOp_apply_ae_mem (volume : Measure ℝ) A u,
      Lp.coeFn_sub (z • (u : GrushinDirectIntL2)) (MeasureTheory.fiberedOp volume A u),
      Lp.coeFn_smul z (u : GrushinDirectIntL2),
      indicatorConstLp_coeFn (p := 2) (hs := hsR_meas) (hμs := hsR_fin) (c := d)] with
      ξ ⟨hmem, hAξ⟩ hsub hsmul hind hξR
    refine ⟨⟨(u : GrushinDirectIntL2) ξ, hmem⟩, ?_⟩
    have hpt : (z • (u : GrushinDirectIntL2) - MeasureTheory.fiberedOp volume A u) ξ = g ξ :=
      congrArg (fun f : GrushinDirectIntL2 ↦ (f : ℝ → GrushinFiberL2) ξ) hu
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hAξ] at hpt
    dsimp only
    rw [hpt, hind, Set.indicator_of_mem hξR]
  filter_upwards [hall] with ξ hξ
  let R : ℕ := Nat.ceil |ξ|
  have hle : |ξ| ≤ (R : ℝ) := Nat.le_ceil |ξ|
  exact hξ R (abs_le.mp hle)

/-- **Theorem 1(3)** (`Quantum_confinement.tex:350`):
if $B_\alpha$ is self-adjoint, then $A_\alpha(\xi)$ is essentially self-adjoint for almost every
$\xi \in \mathbb{R}$. -/
theorem ae_isEssentiallySelfAdjoint_of_isSelfAdjoint_grushinDirectIntegralOp (α : ℝ)
    (hB : IsSelfAdjoint (grushinDirectIntegralOp α)) :
    ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense GrushinFiberL2
  have hI : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ d ∈ D,
      d ∈ Set.range (fun x : (grushinFiberOp α ξ).closure.domain ↦
        Complex.I • (x : GrushinFiberL2) - (grushinFiberOp α ξ).closure x) :=
    (ae_ball_iff hD_count).mpr fun d _ ↦
      ae_mem_range_smul_sub_of_isSelfAdjoint_directIntegral α hB (by simp) d
  have hNegI : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ d ∈ D,
      d ∈ Set.range (fun x : (grushinFiberOp α ξ).closure.domain ↦
        (-Complex.I) • (x : GrushinFiberL2) - (grushinFiberOp α ξ).closure x) :=
    (ae_ball_iff hD_count).mpr fun d _ ↦
      ae_mem_range_smul_sub_of_isSelfAdjoint_directIntegral α hB (by simp) d
  filter_upwards [hI, hNegI] with ξ hIξ hNegIξ
  let T := (grushinFiberOp α ξ).closure
  have hsym : T.IsFormalAdjoint T := (isFormalAdjoint_grushinFiberOp α ξ).closure
  have hcl : T.IsClosed := (isClosable_grushinFiberOp α ξ).closure_isClosed
  have hclI : IsClosed (Set.range fun x : T.domain ↦ Complex.I • (x : GrushinFiberL2) - T x) :=
    hsym.isClosed_range_smul_sub hcl (by simp)
  have hclNegI :
      IsClosed (Set.range fun x : T.domain ↦ (-Complex.I) • (x : GrushinFiberL2) - T x) :=
    hsym.isClosed_range_smul_sub hcl (by simp)
  have hsurjI : Set.range (fun x : T.domain ↦ Complex.I • (x : GrushinFiberL2) - T x) = univ :=
    eq_univ_of_univ_subset (hD_dense.closure_eq ▸ closure_minimal hIξ hclI)
  have hsurjNegI :
      Set.range (fun x : T.domain ↦ (-Complex.I) • (x : GrushinFiberL2) - T x) = univ :=
    eq_univ_of_univ_subset (hD_dense.closure_eq ▸ closure_minimal hNegIξ hclNegI)
  have hplus :
      ∀ φ : GrushinFiberL2, ∃ ψ : T.domain, T ψ + Complex.I • (ψ : GrushinFiberL2) = φ := by
    intro φ
    have hmem : -φ ∈ Set.range (fun x : T.domain ↦ (-Complex.I) • (x : GrushinFiberL2) - T x) := by
      rw [hsurjNegI]; trivial
    obtain ⟨ψ, hψ⟩ := hmem
    refine ⟨ψ, ?_⟩
    dsimp only at hψ
    rw [neg_smul] at hψ
    have hneg := congrArg Neg.neg hψ
    simpa [sub_eq_add_neg, add_comm] using hneg
  have hminus :
      ∀ φ : GrushinFiberL2, ∃ ψ : T.domain, T ψ - Complex.I • (ψ : GrushinFiberL2) = φ := by
    intro φ
    have hmem : -φ ∈ Set.range (fun x : T.domain ↦ Complex.I • (x : GrushinFiberL2) - T x) := by
      rw [hsurjI]; trivial
    obtain ⟨ψ, hψ⟩ := hmem
    refine ⟨ψ, ?_⟩
    have hneg := congrArg Neg.neg hψ
    simpa [sub_eq_add_neg, add_comm] using hneg
  exact (LinearPMap.isEssentiallySelfAdjoint_def _).mpr
    ⟨dense_grushinFiberOp_domain α ξ, isClosable_grushinFiberOp α ξ,
      LinearPMap.isSelfAdjoint_of_surjective_addSub T hsym hplus hminus⟩

/-- Combined equivalence from Theorem 1(2)–(3)
(`Quantum_confinement.tex:349-350`): $B_\alpha$ is self-adjoint iff $A_\alpha(\xi)$ is essentially
self-adjoint for a.e. $\xi \in \mathbb{R}$. -/
theorem isSelfAdjoint_grushinDirectIntegralOp_iff (α : ℝ) :
    IsSelfAdjoint (grushinDirectIntegralOp α) ↔
      ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint :=
  ⟨ae_isEssentiallySelfAdjoint_of_isSelfAdjoint_grushinDirectIntegralOp α,
   isSelfAdjoint_grushinDirectIntegralOp_of_ae_isEssentiallySelfAdjoint α⟩

/-! ### 4. Theorem 1(4): Adjoint Inclusion $A_\alpha^* \le B_\alpha$ -/

private def prodPlaneTestFun (φ : 𝓓(grushinOpenPosReal, ℂ)) {ζ : ℝ → ℂ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) : 𝓓(grushinPlaneOpen, ℂ) where
  toFun p := φ p.1 * ζ p.2
  contDiff' := (φ.contDiff.comp contDiff_fst).mul (hζ_cd.comp contDiff_snd)
  hasCompactSupport' := by
    refine IsCompact.of_isClosed_subset (φ.hasCompactSupport.prod hζ_cs) isClosed_closure ?_
    refine closure_minimal (fun p hp ↦ ?_) (φ.hasCompactSupport.isClosed.prod hζ_cs.isClosed)
    have h1 : φ p.1 ≠ 0 := fun h ↦ hp (by simp [h])
    have h2 : ζ p.2 ≠ 0 := fun h ↦ hp (by simp [h])
    exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩
  tsupport_subset' := by
    refine (closure_minimal (fun p hp ↦ ?_)
      (φ.hasCompactSupport.isClosed.prod hζ_cs.isClosed)).trans ?_
    · have h1 : φ p.1 ≠ 0 := fun h ↦ hp (by simp [h])
      have h2 : ζ p.2 ≠ 0 := fun h ↦ hp (by simp [h])
      exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩
    · intro p hp
      exact mem_grushinPlaneOpen_iff.mpr (mem_grushinOpenPosReal_iff.mp (φ.tsupport_subset hp.1))

private lemma prodPlaneTestFun_apply (φ : 𝓓(grushinOpenPosReal, ℂ)) {ζ : ℝ → ℂ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) (p : ℝ × ℝ) :
    prodPlaneTestFun φ hζ_cd hζ_cs p = φ p.1 * ζ p.2 := rfl

private lemma bochnerFourier_secondDeriv_real {ζ : ℝ → ℂ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) (ξ : ℝ) :
    bochnerFourier (fun y : ℝ ↦ deriv (deriv ζ) y) ξ =
      -((ξ ^ 2 : ℝ) : ℂ) * bochnerFourier ζ ξ := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ₀ : 𝓓(grushinOpenPosReal, ℂ) :=
    { toFun := fun x ↦ (b x : ℂ)
      contDiff' := Complex.ofRealCLM.contDiff.comp b.contDiff
      hasCompactSupport' := b.hasCompactSupport.comp_left Complex.ofReal_zero
      tsupport_subset' := by
        refine (tsupport_comp_subset Complex.ofReal_zero b).trans ?_
        rw [b.tsupport_eq]
        intro x hx
        change x ∈ grushinOpenPosReal
        rw [mem_grushinOpenPosReal_iff]
        have hx' : |x - 1| ≤ 1 / 2 := by
          simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx
        linarith [(abs_le.mp hx').1] }
  have hφ₀_one : φ₀ 1 = 1 := by
    change (b 1 : ℂ) = 1
    simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))]
  let Ψ := prodPlaneTestFun φ₀ hζ_cd hζ_cs
  have hΨ_one : (fun y : ℝ ↦ Ψ (1, y)) = ζ := funext fun y ↦ by
    simp [Ψ, prodPlaneTestFun_apply, hφ₀_one]
  simpa [hΨ_one] using bochnerFourier_secondDeriv_snd Ψ ξ 1

private lemma bochnerFourier_const_mul_real (c : ℂ) (ζ : ℝ → ℂ) (ξ : ℝ) :
    bochnerFourier (fun y : ℝ ↦ c * ζ y) ξ = c * bochnerFourier ζ ξ := by
  rw [bochnerFourier_def, bochnerFourier_def]
  simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
    Complex.real_smul, smul_eq_mul, mul_left_comm (Complex.exp _), integral_const_mul]
  ring

private lemma ambientToLp_sliceFourierTest_prod (φ : 𝓓(grushinOpenPosReal, ℂ)) {ζ : ℝ → ℂ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ) (ξ : ℝ) :
    TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ)))
        (sliceFourierTest (prodPlaneTestFun φ hζ_cd hζ_cs) ξ) =
      bochnerFourier ζ ξ • TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ := by
  apply Lp.ext
  let μₓ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  filter_upwards [TestFunction.coeFn_ambientToLp (p := 2) (ν := μₓ)
      (sliceFourierTest (prodPlaneTestFun φ hζ_cd hζ_cs) ξ),
    Lp.coeFn_smul (bochnerFourier ζ ξ) (TestFunction.ambientToLp 2 μₓ φ),
    TestFunction.coeFn_ambientToLp (p := 2) (ν := μₓ) φ] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, sliceFourierTest_apply]
  change bochnerFourier (fun y : ℝ ↦ φ x * ζ y) ξ = bochnerFourier ζ ξ * φ x
  rw [bochnerFourier_const_mul_real, mul_comm]

private lemma norm_bochnerFourier_sub_le {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (ξ : ℝ) :
    ‖bochnerFourier f ξ - bochnerFourier g ξ‖ ≤
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * ∫ y : ℝ, ‖f y - g y‖ ∂volume := by
  have hsub : bochnerFourier f ξ - bochnerFourier g ξ =
      bochnerFourier (fun y ↦ f y - g y) ξ := by
    rw [bochnerFourier_def, bochnerFourier_def, bochnerFourier_def]
    simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
      Complex.real_smul, smul_eq_mul, ← mul_sub]
    congr 1
    have hf' : Integrable (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * f y) volume :=
      hf.bdd_mul ((Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul
          continuous_const)).aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
    have hg' : Integrable (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * g y) volume :=
      hg.bdd_mul ((Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul
          continuous_const)).aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
    rw [← integral_sub hf' hg']
    refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [hsub, bochnerFourier_def]
  simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
    Complex.real_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma exists_schwartz_cutoff_approx {g : ℝ → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (hg_cs : HasCompactSupport g) :
    ∃ ζ : ℕ → ℝ → ℂ,
      (∀ n, ContDiff ℝ ∞ (ζ n) ∧ HasCompactSupport (ζ n)) ∧
      Tendsto (fun n ↦ ∫ ξ : ℝ, ‖bochnerFourier (ζ n) ξ - (g ξ : ℂ)‖ ^ 2 ∂volume)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ξ : ℝ,
          ‖bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ -
            (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ))‖ ^ 2 ∂volume)
        atTop (𝓝 0) := by
  let g_S : 𝓢(ℝ, ℂ) := (hg_cs.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg_cd)
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have he_ne : -(2 * Real.pi)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hpi_ne)
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (-(2 * Real.pi)⁻¹) he_ne)
  let ψ_S : 𝓢(ℝ, ℂ) :=
    ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e (𝓕 g_S)
  have hψ_eq : ∀ y : ℝ, ψ_S y = bochnerFourier (g_S : ℝ → ℂ) (-y) := fun y ↦ by
    rw [bochnerFourier_eq_smul_fourier]
    have he_val : e y = (-(2 * Real.pi)⁻¹) * y := by simp [e, smul_eq_mul]
    have hneg : (2 * Real.pi)⁻¹ • (-y) = (-(2 * Real.pi)⁻¹) * y := by simp [smul_eq_mul]
    have hψ_val : ψ_S y = ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • (𝓕 g_S) (e y) := rfl
    rw [hψ_val, he_val, hneg, SchwartzMap.fourier_coe]
    simp only [Module.finrank_self, Nat.cast_one]
  have hψ_four : ∀ ξ : ℝ, bochnerFourier (ψ_S : ℝ → ℂ) ξ = (g ξ : ℂ) := fun ξ ↦ by
    have hfn : (ψ_S : ℝ → ℂ) = fun y ↦ bochnerFourier (g_S : ℝ → ℂ) (-y) := funext hψ_eq
    rw [hfn, MeasureTheory.Lp.bochnerFourier_bochnerFourier_neg_schwartz g_S ξ]
    rfl
  let ψ₁ : 𝓢(ℝ, ℂ) := LineDeriv.lineDerivOp (1 : ℝ) ψ_S
  let ψ₂ : 𝓢(ℝ, ℂ) := LineDeriv.lineDerivOp (1 : ℝ) ψ₁
  have hψ₁_eq : ∀ y : ℝ, deriv (ψ_S : ℝ → ℂ) y = ψ₁ y := fun y ↦ by
    change deriv (ψ_S : ℝ → ℂ) y = fderiv ℝ (ψ_S : ℝ → ℂ) y 1
    rfl
  have hψ₂_eq : ∀ y : ℝ, deriv (deriv (ψ_S : ℝ → ℂ)) y = ψ₂ y := fun y ↦ by
    have hfun : deriv (ψ_S : ℝ → ℂ) = (ψ₁ : ℝ → ℂ) := funext hψ₁_eq
    rw [hfun]
    change deriv (ψ₁ : ℝ → ℂ) y = fderiv ℝ (ψ₁ : ℝ → ℂ) y 1
    rfl
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hθ_cd : ContDiff ℝ ∞ (θ : ℝ → ℝ) := θ.contDiff
  have hθ_cs : HasCompactSupport (θ : ℝ → ℝ) := θ.hasCompactSupport
  have hθ'_cd : ContDiff ℝ ∞ (deriv (θ : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp hθ_cd).2
  have hθ'_cs : HasCompactSupport (deriv (θ : ℝ → ℝ)) := hθ_cs.deriv
  have hθ''_cd : ContDiff ℝ ∞ (deriv (deriv (θ : ℝ → ℝ))) := (contDiff_infty_iff_deriv.mp hθ'_cd).2
  have hθ''_cs : HasCompactSupport (deriv (deriv (θ : ℝ → ℝ))) := hθ'_cs.deriv
  obtain ⟨M₁, hM₁⟩ := hθ'_cd.continuous.bounded_above_of_compact_support hθ'_cs
  obtain ⟨M₂, hM₂⟩ := hθ''_cd.continuous.bounded_above_of_compact_support hθ''_cs
  let C₁ : ℝ := max M₁ 0
  let C₂ : ℝ := max M₂ 0
  have hC₁ : ∀ t : ℝ, ‖deriv (θ : ℝ → ℝ) t‖ ≤ C₁ := fun t ↦ (hM₁ t).trans (le_max_left _ _)
  have hC₂ : ∀ t : ℝ, ‖deriv (deriv (θ : ℝ → ℝ)) t‖ ≤ C₂ := fun t ↦
    (hM₂ t).trans (le_max_left _ _)
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ by dsimp only [R]; positivity
  have hR_inv_le : ∀ n : ℕ, (R n)⁻¹ ≤ 1 := fun n ↦ by
    rw [inv_le_one₀ (hR_pos n)]; dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let ζ : ℕ → ℝ → ℂ := fun n y ↦ ((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ_S y
  have hζ_reg : ∀ n, ContDiff ℝ ∞ (ζ n) ∧ HasCompactSupport (ζ n) := fun n ↦ by
    refine ⟨(Complex.ofRealCLM.contDiff.comp (hθ_cd.comp (contDiff_const.mul contDiff_id))).mul
      (ψ_S.smooth (⊤ : ℕ∞)), ?_⟩
    have hcomp : HasCompactSupport (fun y : ℝ ↦ θ ((R n)⁻¹ * y)) :=
      hθ_cs.comp_homeomorph (Homeomorph.mulLeft₀ (R n)⁻¹ (inv_ne_zero (hR_pos n).ne'))
    exact (hcomp.comp_left Complex.ofReal_zero).mul_right
  have hζ_d2 : ∀ n y, deriv (deriv (ζ n)) y =
      ((((R n)⁻¹ ^ 2 * deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ_S y) +
      ((((2 * (R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₁ y) +
      ((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₂ y) := fun n y ↦ by
    have hχ_d : ∀ t : ℝ, HasDerivAt (fun s ↦ ((θ ((R n)⁻¹ * s) : ℝ) : ℂ))
        ((((R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * t) : ℝ) : ℂ)) t := fun t ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (R n)⁻¹ * s) (R n)⁻¹ t := by
        simpa using (hasDerivAt_id t).const_mul (R n)⁻¹
      have hd2 : HasDerivAt (fun s : ℝ ↦ θ ((R n)⁻¹ * s))
          (deriv (θ : ℝ → ℝ) ((R n)⁻¹ * t) * (R n)⁻¹) t :=
        ((hθ_cd.differentiable (by simp)).differentiableAt.hasDerivAt).comp t hd1
      have hd3 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd2
      exact hd3.congr_deriv (by simp [Complex.ofRealCLM_apply, mul_comm])
    have hψ_d : ∀ t : ℝ, HasDerivAt (ψ_S : ℝ → ℂ) (ψ₁ t) t := fun t ↦ by
      rw [← hψ₁_eq t]
      exact ((ψ_S.smooth (⊤ : ℕ∞)).differentiable (by simp)).differentiableAt.hasDerivAt
    have hζ_d1 : deriv (ζ n) = fun t : ℝ ↦
        (((R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * t) : ℝ) : ℂ) * ψ_S t +
        ((θ ((R n)⁻¹ * t) : ℝ) : ℂ) * ψ₁ t := funext fun t ↦ ((hχ_d t).mul (hψ_d t)).deriv
    rw [hζ_d1]
    have hχ'_d : HasDerivAt (fun s ↦ (((R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * s) : ℝ) : ℂ))
        ((((R n)⁻¹ ^ 2 * deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y) : ℝ) : ℂ)) y := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (R n)⁻¹ * s) (R n)⁻¹ y := by
        simpa using (hasDerivAt_id y).const_mul (R n)⁻¹
      have hd2 : HasDerivAt (fun s : ℝ ↦ deriv (θ : ℝ → ℝ) ((R n)⁻¹ * s))
          (deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y) * (R n)⁻¹) y :=
        ((hθ'_cd.differentiable (by simp)).differentiableAt.hasDerivAt).comp y hd1
      have hd3 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hd2.const_mul (R n)⁻¹)
      exact hd3.congr_deriv (by simp only [Complex.ofRealCLM_apply]; push_cast; ring)
    have hψ₁_d : HasDerivAt (ψ₁ : ℝ → ℂ) (ψ₂ y) y := by
      rw [← hψ₂_eq y]
      have hd :=
        ((ψ₁.smooth (⊤ : ℕ∞)).differentiable (by simp)).differentiableAt.hasDerivAt (x := y)
      simpa [show deriv (ψ_S : ℝ → ℂ) = (ψ₁ : ℝ → ℂ) from funext hψ₁_eq] using hd
    have hsum : HasDerivAt (fun t : ℝ ↦
        (((R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * t) : ℝ) : ℂ) * ψ_S t +
        ((θ ((R n)⁻¹ * t) : ℝ) : ℂ) * ψ₁ t)
        (((((R n)⁻¹ ^ 2 * deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ_S y +
          (((R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₁ y) +
          ((((R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₁ y +
          ((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₂ y)) y :=
      (hχ'_d.mul (hψ_d y)).add ((hχ_d y).mul hψ₁_d)
    rw [hsum.deriv]
    push_cast
    ring
  have hθ_one_ev : ∀ y : ℝ, ∀ᶠ n in atTop,
      θ ((R n)⁻¹ * y) = 1 ∧ deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y) = 0 ∧
      deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y) = 0 := fun y ↦ by
    refine eventually_atTop.mpr ⟨Nat.floor |y| + 1, fun n hn ↦ ?_⟩
    have hy_lt : |y| < R n := by
      have h1 : |y| < (Nat.floor |y| : ℝ) + 1 := Nat.lt_floor_add_one |y|
      have h2 : ((Nat.floor |y| + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [R]
      push_cast at h2
      linarith
    have hmem : (R n)⁻¹ * y ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_inv,
        abs_of_pos (hR_pos n), inv_mul_lt_iff₀ (hR_pos n), mul_one]
      exact hy_lt
    have hev : (θ : ℝ → ℝ) =ᶠ[𝓝 ((R n)⁻¹ * y)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with t ht
      exact θ.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
    have hev' : deriv (θ : ℝ → ℝ) =ᶠ[𝓝 ((R n)⁻¹ * y)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with t ht
      have hloc : (θ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
        exact θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
      rw [hloc.deriv_eq, deriv_const]
    exact ⟨hev.self_of_nhds, hev'.self_of_nhds, by rw [hev'.deriv_eq, deriv_const]⟩
  have hbd0 : ∀ n y, ‖ζ n y - ψ_S y‖ ≤ 2 * ‖ψ_S y‖ := fun n y ↦ by
    have hθ_bd : ‖((θ ((R n)⁻¹ * y) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (θ.nonneg)]
      exact θ.le_one
    calc
      ‖ζ n y - ψ_S y‖ ≤ ‖ζ n y‖ + ‖ψ_S y‖ := norm_sub_le _ _
      _ = ‖((θ ((R n)⁻¹ * y) : ℝ) : ℂ)‖ * ‖ψ_S y‖ + ‖ψ_S y‖ := by rw [norm_mul]
      _ ≤ 1 * ‖ψ_S y‖ + ‖ψ_S y‖ := by gcongr
      _ = 2 * ‖ψ_S y‖ := by ring
  let B₂ : ℝ → ℝ := fun y ↦ C₂ * ‖ψ_S y‖ + 2 * C₁ * ‖ψ₁ y‖ + 2 * ‖ψ₂ y‖
  have hbd2 : ∀ n y, ‖deriv (deriv (ζ n)) y - ψ₂ y‖ ≤ B₂ y := fun n y ↦ by
    rw [hζ_d2 n y]
    have hθ_bd : ‖((θ ((R n)⁻¹ * y) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (θ.nonneg)]
      exact θ.le_one
    have hinv_le : (R n)⁻¹ ≤ 1 := hR_inv_le n
    have hinv_pos : 0 ≤ (R n)⁻¹ := (inv_pos.mpr (hR_pos n)).le
    have h1 : ‖((((R n)⁻¹ ^ 2 * deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ_S y)‖ ≤
        C₂ * ‖ψ_S y‖ := by
      rw [norm_mul, Complex.norm_real, norm_mul, norm_pow, Real.norm_eq_abs,
        abs_of_nonneg hinv_pos]
      have hsq : (R n)⁻¹ ^ 2 ≤ 1 := by nlinarith
      have h1a : (R n)⁻¹ ^ 2 * ‖deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y)‖ ≤ 1 * C₂ :=
        mul_le_mul hsq (hC₂ _) (norm_nonneg _) zero_le_one
      simpa using mul_le_mul_of_nonneg_right h1a (norm_nonneg (ψ_S y))
    have h2 : ‖((((2 * (R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₁ y))‖ ≤
        2 * C₁ * ‖ψ₁ y‖ := by
      rw [norm_mul, Complex.norm_real, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hinv_pos]
      have h2a : 2 * (R n)⁻¹ * ‖deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y)‖ ≤ 2 * 1 * C₁ := by
        have := mul_le_mul hinv_le (hC₁ ((R n)⁻¹ * y)) (norm_nonneg _) zero_le_one
        nlinarith
      simpa using mul_le_mul_of_nonneg_right h2a (norm_nonneg (ψ₁ y))
    have h3 : ‖((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₂ y - ψ₂ y‖ ≤ 2 * ‖ψ₂ y‖ := by
      calc
        ‖((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₂ y - ψ₂ y‖
            ≤ ‖((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₂ y‖ + ‖ψ₂ y‖ := norm_sub_le _ _
        _ = ‖((θ ((R n)⁻¹ * y) : ℝ) : ℂ)‖ * ‖ψ₂ y‖ + ‖ψ₂ y‖ := by rw [norm_mul]
        _ ≤ 1 * ‖ψ₂ y‖ + ‖ψ₂ y‖ := by gcongr
        _ = 2 * ‖ψ₂ y‖ := by ring
    have heq : ((((R n)⁻¹ ^ 2 * deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ_S y) +
        ((((2 * (R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₁ y) +
          ((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₂ y) - ψ₂ y =
        ((((R n)⁻¹ ^ 2 * deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ_S y) +
        ((((2 * (R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₁ y) +
          (((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₂ y - ψ₂ y)) := by ring
    rw [heq]
    dsimp only [B₂]
    linarith [norm_add_le
      ((((R n)⁻¹ ^ 2 * deriv (deriv (θ : ℝ → ℝ)) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ_S y)
      ((((2 * (R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₁ y) +
        (((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₂ y - ψ₂ y)),
      norm_add_le
        ((((2 * (R n)⁻¹ * deriv (θ : ℝ → ℝ) ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₁ y))
        (((θ ((R n)⁻¹ * y) : ℝ) : ℂ) * ψ₂ y - ψ₂ y)]
  have hB₂_int : Integrable B₂ volume :=
    ((ψ_S.integrable.norm.const_mul C₂).add (ψ₁.integrable.norm.const_mul (2 * C₁))).add
      (ψ₂.integrable.norm.const_mul 2)
  have hB₂_sq_int : Integrable (fun y ↦ B₂ y ^ 2) volume := by
    have h0 := (ψ_S.memLp 2 volume).norm.integrable_sq
    have h1 := (ψ₁.memLp 2 volume).norm.integrable_sq
    have h2 := (ψ₂.memLp 2 volume).norm.integrable_sq
    have hbound : ∀ y, ‖B₂ y ^ 2‖ ≤
        3 * (C₂ ^ 2 * ‖ψ_S y‖ ^ 2 + (2 * C₁) ^ 2 * ‖ψ₁ y‖ ^ 2 + 4 * ‖ψ₂ y‖ ^ 2) := fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [B₂]
      nlinarith [sq_nonneg (C₂ * ‖ψ_S y‖ - 2 * C₁ * ‖ψ₁ y‖),
        sq_nonneg (C₂ * ‖ψ_S y‖ - 2 * ‖ψ₂ y‖),
        sq_nonneg (2 * C₁ * ‖ψ₁ y‖ - 2 * ‖ψ₂ y‖)]
    refine Integrable.mono'
      (((h0.const_mul (C₂ ^ 2)).add (h1.const_mul ((2 * C₁) ^ 2))).add
        (h2.const_mul 4) |>.const_mul 3)
      (hB₂_int.aestronglyMeasurable.pow 2) (Eventually.of_forall hbound)
  have ht0_L1 : Tendsto (fun n ↦ ∫ y : ℝ, ‖ζ n y - ψ_S y‖ ∂volume) atTop (𝓝 0) := by
    rw [← integral_zero (ℝ) (ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ 2 * ‖ψ_S y‖)
      (fun n ↦ (((hζ_reg n).1.continuous.sub ψ_S.continuous).norm).aestronglyMeasurable)
      (ψ_S.integrable.norm.const_mul 2)
      (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hbd0 n y)
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr'
        ((hθ_one_ev y).mono fun n ⟨h1, _, _⟩ ↦ by simp [ζ, h1]))
  have ht0_L2 : Tendsto (fun n ↦ ∫ y : ℝ, ‖ζ n y - ψ_S y‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    rw [← integral_zero (ℝ) (ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ 4 * ‖ψ_S y‖ ^ 2)
      (fun n ↦ ((((hζ_reg n).1.continuous.sub ψ_S.continuous).norm).pow 2).aestronglyMeasurable)
      ((ψ_S.memLp 2 volume).norm.integrable_sq.const_mul 4)
      (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hbd0 n y, norm_nonneg (ζ n y - ψ_S y), norm_nonneg (ψ_S y)])
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr'
        ((hθ_one_ev y).mono fun n ⟨h1, _, _⟩ ↦ by simp [ζ, h1]))
  have hζ_d2_cd : ∀ n : ℕ, ContDiff ℝ ∞ (deriv (deriv (ζ n))) := fun n ↦
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (hζ_reg n).1).2).2
  have ht2_L1 : Tendsto (fun n ↦ ∫ y : ℝ, ‖deriv (deriv (ζ n)) y - ψ₂ y‖ ∂volume)
      atTop (𝓝 0) := by
    rw [← integral_zero (ℝ) (ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence B₂
      (fun n ↦ (((hζ_d2_cd n).continuous.sub ψ₂.continuous).norm).aestronglyMeasurable)
      hB₂_int
      (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hbd2 n y)
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr'
        ((hθ_one_ev y).mono fun n ⟨h1, h2, h3⟩ ↦ by simp [hζ_d2 n y, h1, h2, h3]))
  have ht2_L2 : Tendsto (fun n ↦ ∫ y : ℝ, ‖deriv (deriv (ζ n)) y - ψ₂ y‖ ^ 2 ∂volume)
      atTop (𝓝 0) := by
    rw [← integral_zero (ℝ) (ℝ) (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ B₂ y ^ 2)
      (fun n ↦ ((((hζ_d2_cd n).continuous.sub ψ₂.continuous).norm).pow 2).aestronglyMeasurable)
      hB₂_sq_int
      (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle := hbd2 n y
        have hnn : 0 ≤ ‖deriv (deriv (ζ n)) y - ψ₂ y‖ := norm_nonneg _
        nlinarith)
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr'
        ((hθ_one_ev y).mono fun n ⟨h1, h2, h3⟩ ↦ by simp [hζ_d2 n y, h1, h2, h3]))
  have hψ₂_four : ∀ ξ : ℝ, bochnerFourier (ψ₂ : ℝ → ℂ) ξ = -((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ) := by
    intro ξ
    have hlim1 : Tendsto (fun n ↦ bochnerFourier (ζ n) ξ) atTop (𝓝 (g ξ : ℂ)) := by
      rw [← hψ_four ξ, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_bochnerFourier_sub_le
          ((hζ_reg n).1.continuous.integrable_of_hasCompactSupport (hζ_reg n).2) ψ_S.integrable ξ)
        (by simpa using ht0_L1.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2)))
    have hlim2 : Tendsto (fun n ↦ bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ)
        atTop (𝓝 (bochnerFourier (ψ₂ : ℝ → ℂ) ξ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_bochnerFourier_sub_le
          ((hζ_d2_cd n).continuous.integrable_of_hasCompactSupport (hζ_reg n).2.deriv.deriv)
          ψ₂.integrable ξ)
        (by simpa using ht2_L1.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2)))
    have hlim2' : Tendsto (fun n ↦ bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ)
        atTop (𝓝 (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ))) := by
      have heq : (fun n ↦ bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ) =
          fun n ↦ -((ξ ^ 2 : ℝ) : ℂ) * bochnerFourier (ζ n) ξ :=
        funext fun n ↦ bochnerFourier_secondDeriv_real (hζ_reg n).1 (hζ_reg n).2 ξ
      rw [heq]
      exact hlim1.const_mul _
    exact tendsto_nhds_unique hlim2 hlim2'
  refine ⟨ζ, hζ_reg, ?_, ?_⟩
  · refine ht0_L2.congr fun n ↦ ?_
    have hζ_int : Integrable (ζ n) volume :=
      (hζ_reg n).1.continuous.integrable_of_hasCompactSupport (hζ_reg n).2
    have hζ_l2 : MemLp (ζ n) 2 volume :=
      (hζ_reg n).1.continuous.memLp_of_hasCompactSupport (hζ_reg n).2
    have hpl := Integrable.integral_norm_sq_bochnerFourier_eq
      (hζ_int.sub ψ_S.integrable) (hζ_l2.sub (ψ_S.memLp 2 volume))
    simp only [Pi.sub_apply] at hpl
    rw [← hpl]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hsub : bochnerFourier (fun y ↦ ζ n y - ψ_S y) ξ =
        bochnerFourier (ζ n) ξ - (g ξ : ℂ) := by
      rw [← hψ_four ξ, bochnerFourier_def, bochnerFourier_def, bochnerFourier_def]
      simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
        Complex.real_smul, smul_eq_mul, ← mul_sub]
      congr 1
      have h1 : Integrable (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * ζ n y)
          volume := hζ_int.bdd_mul ((Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul
          continuous_const)).aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
      have h2 : Integrable (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * ψ_S y)
          volume := ψ_S.integrable.bdd_mul ((Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul
          continuous_const)).aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hsub
  · refine ht2_L2.congr fun n ↦ ?_
    have hd2_cont : Continuous (fun y : ℝ ↦ deriv (deriv (ζ n)) y) :=
      (hζ_d2_cd n).continuous
    have hd2_cs : HasCompactSupport (fun y : ℝ ↦ deriv (deriv (ζ n)) y) :=
      (hζ_reg n).2.deriv.deriv
    have hd2_int : Integrable (fun y : ℝ ↦ deriv (deriv (ζ n)) y) volume :=
      hd2_cont.integrable_of_hasCompactSupport hd2_cs
    have hd2_l2 : MemLp (fun y : ℝ ↦ deriv (deriv (ζ n)) y) 2 volume :=
      hd2_cont.memLp_of_hasCompactSupport hd2_cs
    have hpl := Integrable.integral_norm_sq_bochnerFourier_eq
      (hd2_int.sub ψ₂.integrable) (hd2_l2.sub (ψ₂.memLp 2 volume))
    simp only [Pi.sub_apply] at hpl
    rw [← hpl]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hsub : bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y - ψ₂ y) ξ =
        bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ - (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ)) := by
      rw [← hψ₂_four ξ, bochnerFourier_def, bochnerFourier_def, bochnerFourier_def]
      simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial,
        Complex.real_smul, smul_eq_mul, ← mul_sub]
      congr 1
      have h1 : Integrable (fun y : ℝ ↦
          Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * deriv (deriv (ζ n)) y) volume :=
        hd2_int.bdd_mul ((Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul
            continuous_const)).aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
          rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
      have h2 : Integrable (fun y : ℝ ↦ Complex.exp (-(↑(ξ * y) : ℂ) * Complex.I) * ψ₂ y)
          volume := ψ₂.integrable.bdd_mul ((Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).mul
          continuous_const)).aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I])
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hsub

private lemma norm_sq_directInt_eq_integral (f : GrushinDirectIntL2) :
    ‖f‖ ^ 2 = ∫ ξ : ℝ, ‖f ξ‖ ^ 2 ∂volume := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f ξ))

private lemma locallyIntegrable_inner_right (u : GrushinDirectIntL2) (v : GrushinFiberL2) :
    LocallyIntegrable (fun ξ : ℝ ↦ ⟪(u : GrushinDirectIntL2) ξ, v⟫_ℂ) volume := by
  intro ξ
  obtain ⟨s, hs_mem, hs_int⟩ := (Lp.memLp u).locallyIntegrable (by norm_num) ξ
  refine ⟨s, hs_mem, (hs_int.norm.mul_const ‖v‖).mono'
    ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
      hs_int.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ norm_inner_le_norm _ _)⟩

private lemma ae_inner_fiber_eq_of_mem_adjoint_domain (α : ℝ)
    (u : (grushinSchrodingerOp α)†.domain) (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    ∀ᵐ ξ ∂(volume : Measure ℝ),
      ⟪((u : GrushinDirectIntL2) ξ),
          grushinFiberOp α ξ ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
            ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩⟫_ℂ =
        ⟪(((grushinSchrodingerOp α)† u : GrushinDirectIntL2) ξ),
          TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ⟫_ℂ := by
  let μₓ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let φL2 : GrushinFiberL2 := TestFunction.ambientToLp 2 μₓ φ
  let A0φ : GrushinFiberL2 :=
    grushinFiberOp α 0 ⟨φL2, ambientToLp_mem_grushinFiberOp_domain α 0 φ⟩
  let mφ : GrushinFiberL2 := TestFunction.ambientToLp 2 μₓ (mulPow2AlphaTestFun α φ)
  let v : GrushinDirectIntL2 := (grushinSchrodingerOp α)† u
  let F : ℝ → ℂ := fun ξ ↦
    ⟪(u : GrushinDirectIntL2) ξ, A0φ - ((ξ ^ 2 : ℝ) : ℂ) • mφ⟫_ℂ - ⟪v ξ, φL2⟫_ℂ
  have hF_loc : LocallyIntegrable F volume := by
    have h1 : LocallyIntegrable (fun ξ : ℝ ↦ ⟪(u : GrushinDirectIntL2) ξ, A0φ⟫_ℂ) volume :=
      locallyIntegrable_inner_right (u : GrushinDirectIntL2) A0φ
    have h2 : LocallyIntegrable (fun ξ : ℝ ↦ ((ξ ^ 2 : ℝ) : ℂ) *
        ⟪(u : GrushinDirectIntL2) ξ, mφ⟫_ℂ) volume :=
      (locallyIntegrable_inner_right (u : GrushinDirectIntL2) mφ).continuous_mul
        (Complex.continuous_ofReal.comp (continuous_id.pow 2))
    have h3 : LocallyIntegrable (fun ξ : ℝ ↦ ⟪v ξ, φL2⟫_ℂ) volume :=
      locallyIntegrable_inner_right v φL2
    have hFeq : F = fun ξ : ℝ ↦
        ⟪(u : GrushinDirectIntL2) ξ, A0φ⟫_ℂ -
          ((ξ ^ 2 : ℝ) : ℂ) * ⟪(u : GrushinDirectIntL2) ξ, mφ⟫_ℂ - ⟪v ξ, φL2⟫_ℂ := by
      ext ξ; simp [F, inner_sub_right, inner_smul_right]
    rw [hFeq]
    exact (h1.sub h2).sub h3
  have hF_ae : ∀ᵐ ξ ∂(volume : Measure ℝ), F ξ = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_loc fun g hg_cd hg_cs ↦ ?_
    obtain ⟨ζ, hζ_reg, ht0, ht2⟩ := exists_schwartz_cutoff_approx hg_cd hg_cs
    have hz_mem : MemLp (fun ξ : ℝ ↦ (g ξ : ℂ) • φL2) 2 volume :=
      ((Complex.continuous_ofReal.comp hg_cd.continuous).smul
        continuous_const).memLp_of_hasCompactSupport
        ((hg_cs.comp_left Complex.ofReal_zero).smul_right)
    have hw_mem : MemLp (fun ξ : ℝ ↦ (g ξ : ℂ) • (A0φ - ((ξ ^ 2 : ℝ) : ℂ) • mφ)) 2 volume := by
      refine Continuous.memLp_of_hasCompactSupport ?_ ?_
      · exact (Complex.continuous_ofReal.comp hg_cd.continuous).smul
          (continuous_const.sub ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).smul
            continuous_const))
      · exact (hg_cs.comp_left Complex.ofReal_zero).smul_right
    let z_lim : GrushinDirectIntL2 := hz_mem.toLp _
    let w_lim : GrushinDirectIntL2 := hw_mem.toLp _
    let Ψ : ℕ → 𝓓(grushinPlaneOpen, ℂ) := fun n ↦
      prodPlaneTestFun φ (hζ_reg n).1 (hζ_reg n).2
    let w : ℕ → GrushinDirectIntL2 := fun n ↦
      grushinPartialFourierEquiv (TestFunction.ambientToLp 2
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) (Ψ n))
    let Aw : ℕ → GrushinDirectIntL2 := fun n ↦
      grushinSchrodingerOp α ⟨w n, grushinSchrodingerOp_domain_mem α (Ψ n)⟩
    have hw_tend : Tendsto w atTop (𝓝 z_lim) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n ↦ ‖w n - z_lim‖ ^ 2) atTop (𝓝 0) := by
        have heq : (fun n ↦ ‖w n - z_lim‖ ^ 2) =
            fun n ↦ (∫ ξ : ℝ, ‖bochnerFourier (ζ n) ξ - (g ξ : ℂ)‖ ^ 2 ∂volume) * ‖φL2‖ ^ 2 := by
          funext n
          rw [norm_sq_directInt_eq_integral, ← integral_mul_const]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (w n) z_lim,
            grushinPartialFourierEquiv_ambientToLp_slice (Ψ n),
            hz_mem.coeFn_toLp] with ξ hsub hslice hzl
          rw [hsub, Pi.sub_apply, hslice, hzl,
            ambientToLp_sliceFourierTest_prod φ (hζ_reg n).1 (hζ_reg n).2 ξ,
            ← sub_smul, norm_smul, mul_pow]
        rw [heq]
        simpa using ht0.mul_const (‖φL2‖ ^ 2)
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hAw_tend : Tendsto Aw atTop (𝓝 w_lim) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n ↦ ‖Aw n - w_lim‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _)
          (g := fun n ↦
            2 * (∫ ξ : ℝ, ‖bochnerFourier (ζ n) ξ - (g ξ : ℂ)‖ ^ 2 ∂volume) * ‖A0φ‖ ^ 2 +
            2 * (∫ ξ : ℝ, ‖bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ -
              (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ))‖ ^ 2 ∂volume) * ‖mφ‖ ^ 2)
          (fun n ↦ ?_) ?_
        · rw [norm_sq_directInt_eq_integral]
          have h1 : Integrable (fun ξ : ℝ ↦
              2 * ‖bochnerFourier (ζ n) ξ - (g ξ : ℂ)‖ ^ 2 * ‖A0φ‖ ^ 2) volume := by
            have hζ_int : Integrable (ζ n) volume :=
              (hζ_reg n).1.continuous.integrable_of_hasCompactSupport (hζ_reg n).2
            have hζ_l2 : MemLp (ζ n) 2 volume :=
              (hζ_reg n).1.continuous.memLp_of_hasCompactSupport (hζ_reg n).2
            have hg_l2 : MemLp (fun ξ : ℝ ↦ (g ξ : ℂ)) 2 volume :=
              (Complex.continuous_ofReal.comp hg_cd.continuous).memLp_of_hasCompactSupport
                (hg_cs.comp_left Complex.ofReal_zero)
            exact ((((hζ_int.memLp_bochnerFourier_two hζ_l2).sub
              hg_l2).norm.integrable_sq).const_mul 2).mul_const _
          have h2 : Integrable (fun ξ : ℝ ↦
              2 * ‖bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ -
                (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ))‖ ^ 2 * ‖mφ‖ ^ 2) volume := by
            have hd2_cont : Continuous (fun y : ℝ ↦ deriv (deriv (ζ n)) y) :=
              (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp
                (hζ_reg n).1).2).2.continuous
            have hd2_cs : HasCompactSupport (fun y : ℝ ↦ deriv (deriv (ζ n)) y) :=
              (hζ_reg n).2.deriv.deriv
            have hd2_int : Integrable (fun y : ℝ ↦ deriv (deriv (ζ n)) y) volume :=
              hd2_cont.integrable_of_hasCompactSupport hd2_cs
            have hd2_l2 : MemLp (fun y : ℝ ↦ deriv (deriv (ζ n)) y) 2 volume :=
              hd2_cont.memLp_of_hasCompactSupport hd2_cs
            have hq_l2 : MemLp (fun ξ : ℝ ↦ -((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ)) 2 volume :=
              ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).neg.mul
                (Complex.continuous_ofReal.comp hg_cd.continuous)).memLp_of_hasCompactSupport
                (hg_cs.comp_left Complex.ofReal_zero).mul_left
            exact ((((hd2_int.memLp_bochnerFourier_two hd2_l2).sub
              hq_l2).norm.integrable_sq).const_mul 2).mul_const _
          calc
            ∫ ξ : ℝ, ‖(Aw n - w_lim) ξ‖ ^ 2 ∂volume
                ≤ ∫ ξ : ℝ, (2 * ‖bochnerFourier (ζ n) ξ - (g ξ : ℂ)‖ ^ 2 * ‖A0φ‖ ^ 2 +
                    2 * ‖bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ -
                      (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ))‖ ^ 2 * ‖mφ‖ ^ 2) ∂volume := by
                  refine integral_mono_ae ((Lp.memLp (Aw n - w_lim)).norm.integrable_sq)
                    (h1.add h2) ?_
                  filter_upwards [Lp.coeFn_sub (Aw n) w_lim,
                    grushinSchrodingerOp_apply_ambientToLp_slice α (Ψ n),
                    hw_mem.coeFn_toLp] with ξ hsub hslice hwl
                  rw [hsub, Pi.sub_apply, hslice, hwl]
                  have hlin : grushinFiberOp α ξ
                      ⟨TestFunction.ambientToLp 2 μₓ (sliceFourierTest (Ψ n) ξ),
                        ambientToLp_mem_grushinFiberOp_domain α ξ _⟩ =
                      bochnerFourier (ζ n) ξ • grushinFiberOp α ξ
                        ⟨φL2, ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩ := by
                    have hsub_dom :
                        (⟨TestFunction.ambientToLp 2 μₓ (sliceFourierTest (Ψ n) ξ),
                          ambientToLp_mem_grushinFiberOp_domain α ξ _⟩ :
                            (grushinFiberOp α ξ).domain) =
                        bochnerFourier (ζ n) ξ •
                          ⟨φL2, ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩ :=
                      Subtype.ext (ambientToLp_sliceFourierTest_prod φ (hζ_reg n).1
                        (hζ_reg n).2 ξ)
                    rw [hsub_dom, (grushinFiberOp α ξ).map_smul]
                  rw [hlin, grushinFiberOp_apply_eq_zero_sub α ξ φ, smul_sub, smul_sub,
                    smul_smul, smul_smul]
                  have hd2 := bochnerFourier_secondDeriv_real (hζ_reg n).1 (hζ_reg n).2 ξ
                  have hsplit :
                      (bochnerFourier (ζ n) ξ • A0φ -
                        (bochnerFourier (ζ n) ξ * ((ξ ^ 2 : ℝ) : ℂ)) • mφ) -
                      ((g ξ : ℂ) • A0φ - ((g ξ : ℂ) * ((ξ ^ 2 : ℝ) : ℂ)) • mφ) =
                      (bochnerFourier (ζ n) ξ - (g ξ : ℂ)) • A0φ +
                      (bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ -
                        (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ))) • mφ := by
                    rw [hd2, sub_smul, sub_smul]
                    have h1m : (-((ξ ^ 2 : ℝ) : ℂ) * bochnerFourier (ζ n) ξ) • mφ =
                        -((bochnerFourier (ζ n) ξ * ((ξ ^ 2 : ℝ) : ℂ)) • mφ) := by
                      rw [← neg_smul]; congr 1; ring
                    have h2m : (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ)) • mφ =
                        -(((g ξ : ℂ) * ((ξ ^ 2 : ℝ) : ℂ)) • mφ) := by
                      rw [← neg_smul]; congr 1; ring
                    rw [h1m, h2m]; abel
                  rw [hsplit]
                  have htri := norm_add_le
                    ((bochnerFourier (ζ n) ξ - (g ξ : ℂ)) • A0φ)
                    ((bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ -
                      (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ))) • mφ)
                  simp only [norm_smul] at htri
                  nlinarith [sq_nonneg
                    (‖bochnerFourier (ζ n) ξ - (g ξ : ℂ)‖ * ‖A0φ‖ -
                      ‖bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ -
                        (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ))‖ * ‖mφ‖),
                    norm_nonneg ((bochnerFourier (ζ n) ξ - (g ξ : ℂ)) • A0φ +
                      (bochnerFourier (fun y ↦ deriv (deriv (ζ n)) y) ξ -
                        (-((ξ ^ 2 : ℝ) : ℂ) * (g ξ : ℂ))) • mφ)]
            _ = _ := by
                  rw [integral_add h1 h2, integral_mul_const, integral_mul_const,
                    integral_const_mul, integral_const_mul]
        · simpa using ((ht0.const_mul 2).mul_const (‖A0φ‖ ^ 2)).add
            ((ht2.const_mul 2).mul_const (‖mφ‖ ^ 2))
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hinner_eq : ⟪(u : GrushinDirectIntL2), w_lim⟫_ℂ = ⟪v, z_lim⟫_ℂ := by
      have h_eq_n : ∀ n : ℕ, ⟪(u : GrushinDirectIntL2), Aw n⟫_ℂ = ⟪v, w n⟫_ℂ := fun n ↦
        (LinearPMap.adjoint_isFormalAdjoint (dense_grushinSchrodingerOp_domain α) u
          ⟨w n, grushinSchrodingerOp_domain_mem α (Ψ n)⟩).symm
      have hlimL : Tendsto (fun n ↦ ⟪(u : GrushinDirectIntL2), Aw n⟫_ℂ)
          atTop (𝓝 ⟪(u : GrushinDirectIntL2), w_lim⟫_ℂ) :=
        tendsto_const_nhds.inner hAw_tend
      have hlimR : Tendsto (fun n ↦ ⟪v, w n⟫_ℂ) atTop (𝓝 ⟪v, z_lim⟫_ℂ) :=
        tendsto_const_nhds.inner hw_tend
      exact tendsto_nhds_unique (hlimL.congr h_eq_n) hlimR
    have hL : ⟪(u : GrushinDirectIntL2), w_lim⟫_ℂ =
        ∫ ξ : ℝ, (g ξ : ℂ) * ⟪(u : GrushinDirectIntL2) ξ,
          A0φ - ((ξ ^ 2 : ℝ) : ℂ) • mφ⟫_ℂ ∂volume := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw_mem.coeFn_toLp] with ξ hξ
      rw [hξ, inner_smul_right]
    have hR : ⟪v, z_lim⟫_ℂ = ∫ ξ : ℝ, (g ξ : ℂ) * ⟪v ξ, φL2⟫_ℂ ∂volume := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hz_mem.coeFn_toLp] with ξ hξ
      rw [hξ, inner_smul_right]
    have hint1 : Integrable (fun ξ : ℝ ↦ (g ξ : ℂ) *
        ⟪(u : GrushinDirectIntL2) ξ, A0φ - ((ξ ^ 2 : ℝ) : ℂ) • mφ⟫_ℂ) volume := by
      refine (L2.integrable_inner (u : GrushinDirectIntL2) w_lim).congr ?_
      filter_upwards [hw_mem.coeFn_toLp] with ξ hξ
      rw [hξ, inner_smul_right]
    have hint2 : Integrable (fun ξ : ℝ ↦ (g ξ : ℂ) * ⟪v ξ, φL2⟫_ℂ) volume := by
      refine (L2.integrable_inner v z_lim).congr ?_
      filter_upwards [hz_mem.coeFn_toLp] with ξ hξ
      rw [hξ, inner_smul_right]
    have hsub_int : ∫ ξ : ℝ, g ξ • F ξ ∂volume =
        ∫ ξ : ℝ, (g ξ : ℂ) * ⟪(u : GrushinDirectIntL2) ξ,
            A0φ - ((ξ ^ 2 : ℝ) : ℂ) • mφ⟫_ℂ ∂volume -
          ∫ ξ : ℝ, (g ξ : ℂ) * ⟪v ξ, φL2⟫_ℂ ∂volume := by
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp [F, Complex.real_smul, mul_sub]
    rw [hsub_int, ← hL, ← hR, hinner_eq, sub_self]
  filter_upwards [hF_ae] with ξ hξ
  rw [grushinFiberOp_apply_eq_zero_sub α ξ φ]
  exact sub_eq_zero.mp hξ

private def grushinFiberTriple (α : ℝ) (φ : 𝓓(grushinOpenPosReal, ℂ)) :
    GrushinFiberL2 × GrushinFiberL2 × GrushinFiberL2 :=
  (TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
   grushinFiberOp α 0
     ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
       ambientToLp_mem_grushinFiberOp_domain α 0 φ⟩,
   TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) (mulPow2AlphaTestFun α φ))

private lemma exists_countable_dense_grushinFiberTriple (α : ℝ) :
    ∃ C : Set 𝓓(grushinOpenPosReal, ℂ),
      C.Countable ∧
        Set.range (grushinFiberTriple α) ⊆ closure (grushinFiberTriple α '' C) := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have _ : Fact ((2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) := ⟨by norm_num⟩
  have _ : SecondCountableTopology GrushinFiberL2 := inferInstance
  obtain ⟨S₀, hS₀_count, hS₀_sub, hS₀_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Set.range (grushinFiberTriple α))
  let C : Set 𝓓(grushinOpenPosReal, ℂ) := Set.range (fun p : S₀ ↦ (hS₀_sub p.2).choose)
  have hC_count : C.Countable := by
    have : Countable S₀ := hS₀_count.to_subtype
    exact Set.countable_range _
  have hS₀_sub_img : S₀ ⊆ grushinFiberTriple α '' C := fun p hp ↦
    ⟨(hS₀_sub hp).choose, ⟨⟨p, hp⟩, rfl⟩, (hS₀_sub hp).choose_spec⟩
  exact ⟨C, hC_count, hS₀_dense.trans (closure_mono hS₀_sub_img)⟩

private lemma continuous_fiberTripleEval (ξ : ℝ) (uξ vξ : GrushinFiberL2) :
    Continuous (fun p : GrushinFiberL2 × GrushinFiberL2 × GrushinFiberL2 ↦
      ⟪uξ, p.2.1 - ((ξ ^ 2 : ℝ) : ℂ) • p.2.2⟫_ℂ - ⟪vξ, p.1⟫_ℂ) := by
  have h1 : Continuous (fun p : GrushinFiberL2 × GrushinFiberL2 × GrushinFiberL2 ↦ p.1) :=
    continuous_fst
  have h2 : Continuous (fun p : GrushinFiberL2 × GrushinFiberL2 × GrushinFiberL2 ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have h3 : Continuous (fun p : GrushinFiberL2 × GrushinFiberL2 × GrushinFiberL2 ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have h23 : Continuous (fun p : GrushinFiberL2 × GrushinFiberL2 × GrushinFiberL2 ↦
      p.2.1 - ((ξ ^ 2 : ℝ) : ℂ) • p.2.2) := h2.sub (h3.const_smul (((ξ ^ 2 : ℝ) : ℂ)))
  exact (Continuous.inner (𝕜 := ℂ) continuous_const h23).sub
    (Continuous.inner (𝕜 := ℂ) continuous_const h1)

private lemma fiber_closure_eq_of_dense_inner (α ξ : ℝ)
    (hξ_esa : (grushinFiberOp α ξ).IsEssentiallySelfAdjoint)
    {C : Set 𝓓(grushinOpenPosReal, ℂ)}
    (hrange_cl : Set.range (grushinFiberTriple α) ⊆ closure (grushinFiberTriple α '' C))
    {uξ vξ : GrushinFiberL2}
    (hξ : ∀ φ ∈ C,
      ⟪uξ, grushinFiberOp α ξ ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ,
        ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩⟫_ℂ =
      ⟪vξ, TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) φ⟫_ℂ) :
    ∃ hmem : uξ ∈ (grushinFiberOp α ξ).closure.domain,
      (grushinFiberOp α ξ).closure ⟨uξ, hmem⟩ = vξ := by
  let μₓ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : GrushinFiberL2 × GrushinFiberL2 × GrushinFiberL2 → ℂ := fun p ↦
    ⟪uξ, p.2.1 - ((ξ ^ 2 : ℝ) : ℂ) • p.2.2⟫_ℂ - ⟪vξ, p.1⟫_ℂ
  have hG_cont : Continuous G := continuous_fiberTripleEval ξ uξ vξ
  have hG_zero : ∀ p ∈ grushinFiberTriple α '' C, G p = 0 := by
    rintro _ ⟨ψ, hψC, rfl⟩
    dsimp only [G, grushinFiberTriple]
    rw [← grushinFiberOp_apply_eq_zero_sub α ξ ψ, hξ ψ hψC, sub_self]
  have hall_φ : ∀ φ : 𝓓(grushinOpenPosReal, ℂ),
      ⟪vξ, TestFunction.ambientToLp 2 μₓ φ⟫_ℂ =
        ⟪uξ, grushinFiberOp α ξ ⟨TestFunction.ambientToLp 2 μₓ φ,
          ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩⟫_ℂ := by
    intro φ
    have hmem_zero : grushinFiberTriple α φ ∈ G ⁻¹' {0} :=
      (closure_minimal (fun p hp ↦ Set.mem_preimage.mpr (hG_zero p hp))
        (isClosed_singleton.preimage hG_cont)) (hrange_cl ⟨φ, rfl⟩)
    have hG_cl : G (grushinFiberTriple α φ) = 0 := Set.mem_singleton_iff.mp hmem_zero
    dsimp only [G, grushinFiberTriple] at hG_cl
    rw [← grushinFiberOp_apply_eq_zero_sub α ξ φ] at hG_cl
    exact (sub_eq_zero.mp hG_cl).symm
  have hall_x : ∀ x : (grushinFiberOp α ξ).domain,
      ⟪vξ, (x : GrushinFiberL2)⟫_ℂ = ⟪uξ, grushinFiberOp α ξ x⟫_ℂ := by
    intro x
    have hx_dom : (x : GrushinFiberL2) ∈ posRealTestSubmodule := by
      rw [← grushinFiberOp_domain α ξ]; exact x.2
    obtain ⟨φ, hφ⟩ := (mem_posRealTestSubmodule_iff _).mp hx_dom
    have hsub : x = ⟨TestFunction.ambientToLp 2 μₓ φ,
        ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩ := Subtype.ext hφ.symm
    rw [hsub]
    exact hall_φ φ
  have hu_adj : uξ ∈ (grushinFiberOp α ξ)†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists uξ ⟨vξ, hall_x⟩
  have hadj_eq : (grushinFiberOp α ξ)† ⟨uξ, hu_adj⟩ = vξ :=
    LinearPMap.adjoint_apply_eq (dense_grushinFiberOp_domain α ξ) ⟨uξ, hu_adj⟩ hall_x
  have hcl_eq_adj : (grushinFiberOp α ξ).closure = (grushinFiberOp α ξ)† :=
    hξ_esa.closure_eq_adjoint
  have hu_cl : uξ ∈ (grushinFiberOp α ξ).closure.domain := by
    rw [hcl_eq_adj]; exact hu_adj
  refine ⟨hu_cl, ?_⟩
  rw [← hadj_eq]
  revert hu_cl
  rw [hcl_eq_adj]
  intro _
  rfl

/-- **Theorem 1(4)** (`Quantum_confinement.tex:351`):
if $B_\alpha$ is self-adjoint, then $A_\alpha^* \le B_\alpha$. -/
theorem adjoint_grushinSchrodingerOp_le_grushinDirectIntegralOp (α : ℝ)
    (hB : IsSelfAdjoint (grushinDirectIntegralOp α)) :
    (grushinSchrodingerOp α)† ≤ grushinDirectIntegralOp α := by
  classical
  have hfib_esa : ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint :=
    ae_isEssentiallySelfAdjoint_of_isSelfAdjoint_grushinDirectIntegralOp α hB
  obtain ⟨C, hC_count, hrange_cl⟩ := exists_countable_dense_grushinFiberTriple α
  let μₓ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hstep : ∀ u : (grushinSchrodingerOp α)†.domain,
      ∃ huB : (u : GrushinDirectIntL2) ∈ (grushinDirectIntegralOp α).domain,
        grushinDirectIntegralOp α ⟨(u : GrushinDirectIntL2), huB⟩ =
          (grushinSchrodingerOp α)† u := by
    intro u
    let v : GrushinDirectIntL2 := (grushinSchrodingerOp α)† u
    have hC_ae : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ φ ∈ C,
        ⟪(u : GrushinDirectIntL2) ξ,
          grushinFiberOp α ξ ⟨TestFunction.ambientToLp 2 μₓ φ,
            ambientToLp_mem_grushinFiberOp_domain α ξ φ⟩⟫_ℂ =
        ⟪v ξ, TestFunction.ambientToLp 2 μₓ φ⟫_ℂ :=
      (ae_ball_iff hC_count).mpr fun φ _ ↦
        ae_inner_fiber_eq_of_mem_adjoint_domain α u φ
    have hcl_ae : ∀ᵐ ξ ∂(volume : Measure ℝ),
        ∃ hmem : (u : GrushinDirectIntL2) ξ ∈ (grushinFiberOp α ξ).closure.domain,
          (grushinFiberOp α ξ).closure ⟨(u : GrushinDirectIntL2) ξ, hmem⟩ = v ξ := by
      filter_upwards [hC_ae, hfib_esa] with ξ hξ hξ_esa
      exact fiber_closure_eq_of_dense_inner α ξ hξ_esa hrange_cl hξ
    have huB_fib : (u : GrushinDirectIntL2) ∈
        (MeasureTheory.fiberedOp (volume : Measure ℝ)
          (fun ξ ↦ (grushinFiberOp α ξ).closure)).domain := by
      rw [mem_fiberedOp_domain_iff]
      refine ⟨hcl_ae.mono fun _ ⟨h, _⟩ ↦ h, (Lp.memLp v).ae_eq ?_⟩
      filter_upwards [hcl_ae] with ξ ⟨hmem, heq⟩
      simp only [hmem, ↓reduceDIte, heq]
    have huB : (u : GrushinDirectIntL2) ∈ (grushinDirectIntegralOp α).domain := by
      rw [grushinDirectIntegralOp_def]; exact huB_fib
    refine ⟨huB, Lp.ext ?_⟩
    have hcongr : grushinDirectIntegralOp α ⟨(u : GrushinDirectIntL2), huB⟩ =
        MeasureTheory.fiberedOp (volume : Measure ℝ) (fun ξ ↦ (grushinFiberOp α ξ).closure)
          ⟨(u : GrushinDirectIntL2), huB_fib⟩ := by
      revert huB
      rw [grushinDirectIntegralOp_def]
      intro _
      rfl
    rw [hcongr]
    filter_upwards [fiberedOp_apply_ae_mem (volume : Measure ℝ)
        (fun ξ ↦ (grushinFiberOp α ξ).closure) ⟨(u : GrushinDirectIntL2), huB_fib⟩,
      hcl_ae] with ξ ⟨h1, heq1⟩ ⟨h2, heq2⟩
    rw [heq1, show (⟨(u : GrushinDirectIntL2) ξ, h1⟩ : (grushinFiberOp α ξ).closure.domain) =
      ⟨(u : GrushinDirectIntL2) ξ, h2⟩ from Subtype.ext rfl, heq2]
  refine ⟨fun u hu ↦ (hstep ⟨u, hu⟩).1, ?_⟩
  intro x y hxy
  obtain ⟨huB, heq⟩ := hstep x
  rw [← heq]
  exact congrArg (grushinDirectIntegralOp α) (Subtype.ext hxy)

/-- **Theorem 1** (`Quantum_confinement.tex:346-353`):
consolidated statement of all four parts relating $A_\alpha$ and the constant-fiber direct
integral $B_\alpha = \int_\mathbb{R}^\oplus \overline{A_\alpha(\xi)}\,\mathrm{d}\xi$. -/
theorem theorem_1_directIntegral (α : ℝ) :
    ((grushinDirectIntegralOp α).IsClosed ∧
      (grushinDirectIntegralOp α).IsFormalAdjoint (grushinDirectIntegralOp α) ∧
      grushinSchrodingerOp α ≤ grushinDirectIntegralOp α) ∧
    ((∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint) →
      IsSelfAdjoint (grushinDirectIntegralOp α)) ∧
    (IsSelfAdjoint (grushinDirectIntegralOp α) →
      ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint) ∧
    (IsSelfAdjoint (grushinDirectIntegralOp α) →
      (grushinSchrodingerOp α)† ≤ grushinDirectIntegralOp α) :=
  ⟨grushinDirectIntegralOp_isClosed_symmetric_extension α,
   isSelfAdjoint_grushinDirectIntegralOp_of_ae_isEssentiallySelfAdjoint α,
   ae_isEssentiallySelfAdjoint_of_isSelfAdjoint_grushinDirectIntegralOp α,
   adjoint_grushinSchrodingerOp_le_grushinDirectIntegralOp α⟩

/-! ### 5. Theorem 2: Fiberwise Essential Self-Adjointness Criterion -/

/-- **Theorem 2** (`Quantum_confinement.tex:357-364`):
$A_\alpha$ is essentially self-adjoint if and only if $A_\alpha(\xi)$ is essentially self-adjoint
for almost every $\xi \in \mathbb{R}$. -/
theorem isEssentiallySelfAdjoint_grushinSchrodingerOp_iff (α : ℝ) :
    (grushinSchrodingerOp α).IsEssentiallySelfAdjoint ↔
      ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_iff_isSelfAdjoint_extension
    (dense_grushinSchrodingerOp_domain α)
    (grushinSchrodingerOp_le_grushinDirectIntegralOp α)
    (isClosed_grushinDirectIntegralOp α)
    (isFormalAdjoint_grushinDirectIntegralOp α)
    (adjoint_grushinSchrodingerOp_le_grushinDirectIntegralOp α)).trans
    (isSelfAdjoint_grushinDirectIntegralOp_iff α)

/-- Whenever $A_\alpha$ is essentially self-adjoint, its closure coincides with the direct integral
operator $B_\alpha$ (`Quantum_confinement.tex:361-363`). -/
theorem closure_grushinSchrodingerOp_eq_directIntegral_of_isEssentiallySelfAdjoint (α : ℝ)
    (h : (grushinSchrodingerOp α).IsEssentiallySelfAdjoint) :
    (grushinSchrodingerOp α).closure = grushinDirectIntegralOp α :=
  (closure_eq_and_isSelfAdjoint_of_isEssentiallySelfAdjoint
    (grushinSchrodingerOp_le_grushinDirectIntegralOp α)
    (isClosed_grushinDirectIntegralOp α)
    (isFormalAdjoint_grushinDirectIntegralOp α) h).1

/-- Contrapositive half of Theorem 2 (`Quantum_confinement.tex:361-362`):
if $A_\alpha(\xi)$ fails to be essentially self-adjoint on a set of positive measure, then
$A_\alpha$ is not essentially self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_grushinSchrodingerOp_of_not_ae (α : ℝ)
    (h : ¬ ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint) :
    ¬ (grushinSchrodingerOp α).IsEssentiallySelfAdjoint := fun hA ↦
  h ((isEssentiallySelfAdjoint_grushinSchrodingerOp_iff α).mp hA)

/-- **Theorem 2** (`Quantum_confinement.tex:357-364`) transported to the
minimal Laplace–Beltrami operator $\Delta_\alpha$ on the Riemannian manifold $M_\alpha$:
$\Delta_\alpha$ is essentially self-adjoint if and only if $A_\alpha(\xi)$ is essentially
self-adjoint for almost every $\xi \in \mathbb{R}$. -/
theorem isEssentiallySelfAdjoint_grushinLaplaceBeltramiOp_iff_ae_fiber (α : ℝ) :
    (grushinLaplaceBeltramiOp α).IsEssentiallySelfAdjoint ↔
      ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_grushinLaplaceBeltramiOp_iff α).trans
    (isEssentiallySelfAdjoint_grushinSchrodingerOp_iff α)

/-- **Theorem 2** (`Quantum_confinement.tex:357-364`) transported to the
minimal Laplace–Beltrami operator on the weighted half-plane
$L^2(\mathbb{R}^+ \times \mathbb{R}, x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}y)$:
it is essentially self-adjoint if and only if $A_\alpha(\xi)$ is essentially self-adjoint for
almost every $\xi \in \mathbb{R}$. -/
theorem isEssentiallySelfAdjoint_grushinLaplaceBeltramiHalfPlaneOp_iff_ae_fiber (α : ℝ) :
    (grushinLaplaceBeltramiHalfPlaneOp α).IsEssentiallySelfAdjoint ↔
      ∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_grushinLaplaceBeltramiHalfPlaneOp_iff α).trans
    (isEssentiallySelfAdjoint_grushinLaplaceBeltramiOp_iff_ae_fiber α)

/-- **Remark 1** (`Quantum_confinement.tex:397-399`): any vector $u \in \mathcal{H}$ admitted by
a finitely-supported section $f : \mathbb{R} \to L^2(\mathbb{R}^+, \mathrm{d}x)$
($u =_{\text{a.e.}} f$) is identically zero in `GrushinDirectIntL2`. -/
theorem eq_zero_of_ae_eq_finite_support {u : GrushinDirectIntL2} {f : ℝ → GrushinFiberL2}
    (hf_fin : {ξ : ℝ | f ξ ≠ 0}.Finite) (hu : (u : ℝ → GrushinFiberL2) =ᵐ[volume] f) :
    u = 0 := by
  apply Lp.ext
  filter_upwards [hu, ae_eq_zero_of_finite_support_real hf_fin,
    Lp.coeFn_zero GrushinFiberL2 2 (volume : Measure ℝ)] with ξ h1 h2 h3
  rw [h1, h2, h3]

end Papers.arxiv_2101_04412
