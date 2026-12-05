module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2104_10537.BoundaryTrace
public import Papers.arxiv_2104_10537.EnergyActionPotential
public import Papers.arxiv_2104_10537.EnergyConservation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized Weak Solution Theorems for 1D Pressureless Gas Dynamics

This module completes Section 3 and Theorem `` of `arXiv:2104.10537v1` under
standard Lean axioms by deducing the weak kinetic-energy / momentum conservation equation
$q_t + (2E)_x = 0$ from $H_x = -q$ and $H_t = 2E$, deriving the second equation
`\eqref{e3.30}` of `\eqref{system_m}` and `\eqref{e1.1}` via $dq = u\,dm$ and
$dE = \frac{1}{2} u^2\,dm$, and assembling the complete Section 3 weak-solution theorem and
Theorem `` together with a joint non-vacuity witness.

## Main declarations

- `weak_qE_second_eq`: weak form of $q_t + (2E)_x = 0$ on $(0, \infty)^2$ (`\eqref{System_mqE}`).
- `weak_system_m_second_eq`: weak momentum equation `\eqref{e3.30}` for `(u, interiorMassMeasure)`
  on $(0, \infty)^2$ (`\eqref{system_m}`, `\eqref{e1.1}`).
- `weak_mqE_system`, `weak_system_m_and_euler`: Section 3 main theorems stating that `(m, q, E)`
  weakly solves `\eqref{System_mqE}`, `(u, m)` solves `\eqref{system_m}`, `(ρ, u)` solves
  `\eqref{e1.1}`, and `dq = u dm`, `dE = (1 / 2) u ^ 2 dm` hold on `(0, R]`.
- `thm_boundary_solution`, `exists_admissible_thm_boundary_witness`: Theorem ``
  bundling the weak PDE `\eqref{e1.1}`, initial velocity/mass/density traces as $t \searrow 0$,
  boundary velocity, density, and flux traces as $x \searrow 0$ in the active boundary regime
  $G(0, t) < F(0, t)$, and boundary Dirac-mass / inward-velocity properties when
  $F(0, t) \le G(0, t)$, together with an active joint witness.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Equation `\eqref{System_mqE}`, `\eqref{e3.30}`, and Section 3 Theorem (lines 129--135,
    1194--1208): `weak_qE_second_eq`, `weak_system_m_second_eq`, `weak_mqE_system`,
    `weak_system_m_and_euler`.
  - Theorem `` (lines 1249--1254): `thm_boundary_solution`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Second Weak Equation of `\eqref{System_mqE}`, `\eqref{e3.30}`, and Section 3 Theorems -/

section WeakSolutionSystem

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Weak second equation $q_t + (2E)_x = 0$ of `\eqref{System_mqE}` on $(0, \infty)^2$:
for every `C²` test function `φ : ℝ × ℝ → ℝ` with compact support in `(0, ∞)²`,
`(∫ p, ∂_t φ(p) * q(p.1, p.2)) + ∫ p, ∂_x φ(p) * (2 * E(p.1, p.2)) = 0`. -/
theorem weak_qE_second_eq {φ : ℝ × ℝ → ℝ} (hφ_diff : ContDiff ℝ 2 φ)
    (hφ_supp : HasCompactSupport φ) (hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    (∫ p, fderiv ℝ φ p (0, 1) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2) +
      ∫ p, fderiv ℝ φ p (1, 0) * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2) = 0 := by
  let φ_t : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (0, 1)
  let φ_x : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0)
  have hφ_c1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_diff.fderiv_right (by norm_num)
  have hφt_diff : ContDiff ℝ 1 φ_t := hφ_c1.clm_apply contDiff_const
  have hφx_diff : ContDiff ℝ 1 φ_x := hφ_c1.clm_apply contDiff_const
  have hfderiv_eq_zero : ∀ p ∉ tsupport φ, fderiv ℝ φ p = 0 := fun p hp ↦
    ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
      (by filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp] with _ hw
          exact image_eq_zero_of_notMem_tsupport hw)).fderiv
  have hsub_t : Function.support φ_t ⊆ tsupport φ := fun p hp ↦ by
    by_contra hnot; exact hp (by simp [φ_t, hfderiv_eq_zero p hnot])
  have hsub_x : Function.support φ_x ⊆ tsupport φ := fun p hp ↦ by
    by_contra hnot; exact hp (by simp [φ_x, hfderiv_eq_zero p hnot])
  have hφt_supp : HasCompactSupport φ_t :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp hsub_t
  have hφx_supp : HasCompactSupport φ_x :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp hsub_x
  have hφt_pos : tsupport φ_t ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 :=
    (closure_minimal hsub_t (isClosed_tsupport φ)).trans hφ_pos
  have hφx_pos : tsupport φ_x ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 :=
    (closure_minimal hsub_x (isClosed_tsupport φ)).trans hφ_pos
  have hHx := integral_fderiv_space_actionPotential_eq_momentumPotential hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hφt_diff hφt_supp hφt_pos
  have hHt := integral_fderiv_time_actionPotential_eq_two_energy hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hφx_diff hφx_supp hφx_pos
  have hderiv_eq : ∀ p : ℝ × ℝ, fderiv ℝ φ_t p (1, 0) = fderiv ℝ φ_x p (0, 1) := fun p ↦ by
    have h1 : fderiv ℝ φ_t p = (fderiv ℝ (fderiv ℝ φ) p).flip (0, 1) :=
      (((hφ_c1.differentiable one_ne_zero).differentiableAt (x := p)).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)).congr_fderiv (by simp) |>.fderiv
    have h2 : fderiv ℝ φ_x p = (fderiv ℝ (fderiv ℝ φ) p).flip (1, 0) :=
      (((hφ_c1.differentiable one_ne_zero).differentiableAt (x := p)).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)).congr_fderiv (by simp) |>.fderiv
    have hsymm : fderiv ℝ (fderiv ℝ φ) p (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ φ) p (0, 1) (1, 0) :=
      (hφ_diff.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
    simpa [h1, h2] using hsymm
  have hlhs_eq :
      (∫ p, fderiv ℝ φ_t p (1, 0) * actionPotential ρ₀ u₀ ρ_b u_b p.1 p.2) =
        ∫ p, fderiv ℝ φ_x p (0, 1) * actionPotential ρ₀ u₀ ρ_b u_b p.1 p.2 := by
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [hderiv_eq p]
  change _ = ∫ p, φ_t p * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2 at hHx
  change _ = -∫ p, φ_x p * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2) at hHt
  linarith

/-- Distributional momentum equation `\eqref{e3.30}` (second equation of `\eqref{system_m}` and
`\eqref{e1.1}`) on $(0, \infty)^2$: for every `C³` test function `ψ : ℝ × ℝ → ℝ` with compact
support in `(0, ∞)²`,
`∫ t in Ioi 0, ∫ x, (∂_t ψ(x, t) * u(x, t) + ∂_x ψ(x, t) * u(x, t) ^ 2)
  ∂(interiorMassMeasure t) = 0`. -/
theorem weak_system_m_second_eq {ψ : ℝ × ℝ → ℝ} (hψ_diff : ContDiff ℝ 3 ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_pos : tsupport ψ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0) :
    (∫ t in Set.Ioi 0,
      ∫ x, (fderiv ℝ ψ (x, t) (0, 1) * velocity ρ₀ u₀ ρ_b u_b x t +
        fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2)
          ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) = 0 := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ ψ p (1, 0)
  have hψ_fderiv_c2 : ContDiff ℝ 2 (fderiv ℝ ψ) := hψ_diff.fderiv_right (by norm_num)
  have hφ_diff : ContDiff ℝ 2 φ := hψ_fderiv_c2.clm_apply contDiff_const
  have hφ_c1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_diff.fderiv_right (by norm_num)
  have hsupp_sub : Function.support φ ⊆ tsupport ψ := fun p hp ↦ by
    by_contra hnot
    have hf0 : fderiv ℝ ψ p = 0 :=
      ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
        (by filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with _ hw
            exact image_eq_zero_of_notMem_tsupport hw)).fderiv
    exact hp (by simp [φ, hf0])
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hψ_supp hsupp_sub
  have hφ_pos : tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 :=
    (closure_minimal hsupp_sub (isClosed_tsupport ψ)).trans hψ_pos
  have hsys := weak_qE_second_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hφ_diff hφ_supp hφ_pos
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, hab₁, ha₂, hab₂, hsupp⟩ :=
    exists_compact_box_subset_Ioi_prod hψ_supp hψ_pos
  have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have hb₂ : 0 < b₂ := ha₂.trans hab₂
  have hK_box : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
  have hψ_fd_zero : ∀ p ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, fderiv ℝ ψ p = 0 := fun p hp ↦ by
    have hnot : p ∉ tsupport ψ := fun hm ↦
      hp ⟨⟨(hsupp hm).1.1.le, (hsupp hm).1.2.le⟩, ⟨(hsupp hm).2.1.le, (hsupp hm).2.2.le⟩⟩
    exact ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
      (by filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with _ hw
          exact image_eq_zero_of_notMem_tsupport hw)).fderiv
  have hφ_fd_zero : ∀ p ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, fderiv ℝ φ p = 0 := fun p hp ↦ by
    have hnot : p ∉ tsupport φ := fun hm ↦ by
      have h := hsupp (closure_minimal hsupp_sub (isClosed_tsupport ψ) hm)
      exact hp ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩
    exact ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
      (by filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with _ hw
          exact image_eq_zero_of_notMem_tsupport hw)).fderiv
  let Q_term : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (0, 1) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2
  let E_term : ℝ × ℝ → ℝ :=
    fun p ↦ fderiv ℝ φ p (1, 0) * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2)
  obtain ⟨hV1, hu₀_le, hub_le⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  let V := velocitySupBound u₀ u_b
  have hV_pos : 0 < V := zero_lt_one.trans_le hV1
  have hV_nn : 0 ≤ V := hV_pos.le
  have hQ_int : Integrable Q_term volume := by
    let Cq := max (|momentumPotential ρ₀ u₀ ρ_b u_b 0 a₂| +
        V * (massPotential ρ₀ u₀ ρ_b u_b b₁ a₂ - massPotential ρ₀ u₀ ρ_b u_b 0 a₂))
      (|momentumPotential ρ₀ u₀ ρ_b u_b 0 b₂| +
        V * (massPotential ρ₀ u₀ ρ_b u_b b₁ b₂ - massPotential ρ₀ u₀ ρ_b u_b 0 b₂))
    have hcont_fd : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)) :=
      hφ_c1.continuous.clm_apply continuous_const
    have hcomp_fd : HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)) :=
      HasCompactSupport.of_support_subset_isCompact hK_box fun p hp ↦ by
        by_contra hnot; exact hp (by simp [hφ_fd_zero p hnot])
    have hclamp : Measurable (fun p : ℝ × ℝ ↦
        (⟨(p.1, max 0 p.2), trivial, le_max_left 0 p.2⟩ :
          ↥((Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)))) :=
      ((continuous_fst.prodMk (continuous_const.max continuous_snd)).subtype_mk
        fun p ↦ ⟨trivial, le_max_left 0 p.2⟩).measurable
    have hQ_meas : Measurable (fun p : ℝ × ℝ ↦
        fderiv ℝ φ p (0, 1) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 (max 0 p.2)) :=
      hcont_fd.measurable.mul
        ((measurable_momentumPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp hclamp)
    refine ((hcont_fd.norm.integrable_of_hasCompactSupport hcomp_fd.norm).mul_const Cq).mono'
      (hQ_meas.aestronglyMeasurable.congr (Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
        · simp [Q_term, max_eq_right (ha₂.le.trans hp.2.1)]
        · simp [Q_term, hφ_fd_zero p hp]))
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    · have hx_pos : 0 < p.1 := ha₁.trans_le hp.1.1
      have hanti := antitone_momentumPotential_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos
      have hq_a₂ : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 a₂| ≤ Cq := by
        have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le
          hx_pos.le (t := a₂)
        rw [max_self] at hb
        have hm_le := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd a₂ hp.1.2
        refine le_trans ?_ (le_max_left _ _)
        linarith [abs_sub_abs_le_abs_sub (momentumPotential ρ₀ u₀ ρ_b u_b p.1 a₂)
          (momentumPotential ρ₀ u₀ ρ_b u_b 0 a₂), mul_le_mul_of_nonneg_left hm_le hV_nn]
      have hq_b₂ : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 b₂| ≤ Cq := by
        have hb := abs_momentumPotential_sub_le_mul_massPotential_sub hρ₀_meas hu₀_meas hρ₀_pos
          hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hu₀_le hub_le
          hx_pos.le (t := b₂)
        rw [max_self] at hb
        have hm_le := monotone_massPotential_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd b₂ hp.1.2
        refine le_trans ?_ (le_max_right _ _)
        linarith [abs_sub_abs_le_abs_sub (momentumPotential ρ₀ u₀ ρ_b u_b p.1 b₂)
          (momentumPotential ρ₀ u₀ ρ_b u_b 0 b₂), mul_le_mul_of_nonneg_left hm_le hV_nn]
      have hq_t : |momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2| ≤ Cq := abs_le.mpr
        ⟨by linarith [hanti hp.2.2, (abs_le.mp hq_b₂).1],
          by linarith [hanti hp.2.1, (abs_le.mp hq_a₂).2]⟩
      dsimp only [Q_term]
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (fderiv ℝ φ p (0, 1))]
      exact mul_le_mul_of_nonneg_left hq_t (norm_nonneg _)
    · simp [Q_term, hφ_fd_zero p hp]
  have hE_int : Integrable E_term volume := by
    let R₀ := b₁ + V * b₂
    have hR₀_nn : 0 ≤ R₀ := by positivity
    let I₁ := ∫ η in Set.Ioc (0 : ℝ) R₀, |ρ₀ η * u₀ η|
    let I₂ := ∫ ξ in Set.Ioc (0 : ℝ) b₂, |ρ_b ξ * u_b ξ ^ 2|
    have hI₁ : 0 ≤ I₁ := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
    have hI₂ : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
    let Ce := V * (I₁ + I₂)
    have hcont_fd : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
      hφ_c1.continuous.clm_apply continuous_const
    have hcomp_fd : HasCompactSupport (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (1, 0)) :=
      HasCompactSupport.of_support_subset_isCompact hK_box fun p hp ↦ by
        by_contra hnot; exact hp (by simp [hφ_fd_zero p hnot])
    have hm_E := measurable_energyPotential_prod_Ioi hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    have hE_meas : Measurable (fun p : ℝ × ℝ ↦
        fderiv ℝ φ p (1, 0) *
          (2 * if 0 < p.2 then energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2 else 0)) :=
      hcont_fd.measurable.mul (measurable_const.mul hm_E)
    have hint_w1 : IntegrableOn (fun η ↦ |ρ₀ η * u₀ η|) (Set.Ioc (0 : ℝ) R₀) volume :=
      ((intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd le_rfl hR₀_nn).congr
        fun _ _ ↦ mul_comm _ _).1.abs
    have hint_w2 : IntegrableOn (fun ξ ↦ |ρ_b ξ * u_b ξ ^ 2|) (Set.Ioc (0 : ℝ) b₂) volume :=
      (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hb₂.le).1.abs
    refine ((hcont_fd.norm.integrable_of_hasCompactSupport hcomp_fd.norm).mul_const Ce).mono'
      (hE_meas.aestronglyMeasurable.congr (Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
        · simp [E_term, ha₂.trans_le hp.2.1]
        · simp [E_term, hφ_fd_zero p hp]))
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    · have hp1 : 0 < p.1 := ha₁.trans_le hp.1.1
      have hp2 : 0 < p.2 := ha₂.trans_le hp.2.1
      have hE_bd : |2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2| ≤ Ce := by
        rcases le_or_gt (initPotential ρ₀ u₀ p.1 p.2) (bdryPotential ρ_b u_b p.1 p.2) with
          hle | hlt
        · rw [energyPotential_of_pos_of_le hp1 hle, show (2 : ℝ) * ((1 / 2) * _) = _ by ring]
          have hy0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2
          have hy_ub : yMin ρ₀ u₀ p.1 p.2 ≤ R₀ :=
            (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd p.1 p.2).trans
              (yMax_le_cutoff_of_mem_box hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hub_bdd
                hp1.le hp.1.2 hp2.le hp.2.2)
          rw [intervalIntegral.integral_of_le hy0, ← Real.norm_eq_abs]
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          have hmono1 : (∫ η in Set.Ioc (0 : ℝ) (yMin ρ₀ u₀ p.1 p.2),
              ‖ρ₀ η * u₀ η *
                velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η p.2) p.2‖) ≤
              ∫ η in Set.Ioc (0 : ℝ) (yMin ρ₀ u₀ p.1 p.2), V * |ρ₀ η * u₀ η| := by
            refine MeasureTheory.integral_mono_ae
              ((intervalIntegrable_initEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp2 hy0).1.norm)
              ((hint_w1.mono_set (Set.Ioc_subset_Ioc_right hy_ub)).const_mul V) ?_
            filter_upwards with η
            rw [Real.norm_eq_abs, abs_mul]
            have hv : |velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η p.2) p.2| ≤ V :=
              (abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
                hρb_pos hub_pos hρb_bdd hub_bdd hV_nn hV_pos hu₀_le hub_le
                (initCharCurve_nonneg η p.2) hp2).trans_eq (max_self _)
            exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_eq (mul_comm _ _)
          have hmono2 : (∫ η in Set.Ioc (0 : ℝ) (yMin ρ₀ u₀ p.1 p.2), V * |ρ₀ η * u₀ η|) ≤
              V * I₁ := by
            rw [MeasureTheory.integral_const_mul]
            exact mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set
              hint_w1 (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right hy_ub h)) hV_nn
          exact (hmono1.trans hmono2).trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right hI₂) hV_nn)
        · rw [energyPotential_of_bdry_lt hp1.le hlt,
            show (2 : ℝ) * (-(1 / 2) * _) = -_ by ring, abs_neg]
          have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp1.le p.2
          have hτ_ub : tauMin ρ_b u_b p.1 p.2 ≤ b₂ :=
            ((tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp1.le p.2).trans
              (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp1.le
                hp2.le)).trans hp.2.2
          rw [intervalIntegral.integral_of_le hτ0, ← Real.norm_eq_abs]
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          have hmono1 : (∫ ξ in Set.Ioc (0 : ℝ) (tauMin ρ_b u_b p.1 p.2),
              ‖ρ_b ξ * u_b ξ ^ 2 *
                velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ p.2) p.2‖) ≤
              ∫ ξ in Set.Ioc (0 : ℝ) (tauMin ρ_b u_b p.1 p.2), V * |ρ_b ξ * u_b ξ ^ 2| := by
            refine MeasureTheory.integral_mono_ae
              ((intervalIntegrable_bdryEnergyIntegrand hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
                hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hp2 hτ0).1.norm)
              ((hint_w2.mono_set (Set.Ioc_subset_Ioc_right hτ_ub)).const_mul V) ?_
            filter_upwards with ξ
            rw [Real.norm_eq_abs, abs_mul]
            have hv : |velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ p.2) p.2| ≤ V :=
              (abs_velocity_le_max hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
                hρb_pos hub_pos hρb_bdd hub_bdd hV_nn hV_pos hu₀_le hub_le
                (bdryCharCurve_nonneg ξ p.2) hp2).trans_eq (max_self _)
            exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_eq (mul_comm _ _)
          have hmono2 : (∫ ξ in Set.Ioc (0 : ℝ) (tauMin ρ_b u_b p.1 p.2),
              V * |ρ_b ξ * u_b ξ ^ 2|) ≤ V * I₂ := by
            rw [MeasureTheory.integral_const_mul]
            exact mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set
              hint_w2 (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioc_right hτ_ub h)) hV_nn
          exact (hmono1.trans hmono2).trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left hI₁) hV_nn)
      dsimp only [E_term]
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (fderiv ℝ φ p (1, 0))]
      exact mul_le_mul_of_nonneg_left hE_bd (norm_nonneg _)
    · simp [E_term, hφ_fd_zero p hp]
  have hfub_Q : (∫ p, Q_term p) = ∫ t in Set.Ioi 0, ∫ x, Q_term (x, t) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm Q_term hQ_int,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      have hz : ∀ x, Q_term (x, t) = 0 := fun x ↦ by
        have hf0 : fderiv ℝ φ (x, t) = 0 := hφ_fd_zero (x, t) fun hm ↦
          ht (Set.mem_Ioi.mpr (ha₂.trans_le hm.2.1))
        simp [Q_term, hf0]
      simp [hz]
  have hfub_E : (∫ p, E_term p) = ∫ t in Set.Ioi 0, ∫ x, E_term (x, t) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm E_term hE_int,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp [ht]
    · simp only [Set.indicator_of_notMem ht]
      have hz : ∀ x, E_term (x, t) = 0 := fun x ↦ by
        have hf0 : fderiv ℝ φ (x, t) = 0 := hφ_fd_zero (x, t) fun hm ↦
          ht (Set.mem_Ioi.mpr (ha₂.trans_le hm.2.1))
        simp [E_term, hf0]
      simp [hz]
  have hslice_Q : ∀ t ∈ Set.Ioi (0 : ℝ), (∫ x, Q_term (x, t)) =
      -∫ x, fderiv ℝ ψ (x, t) (0, 1) * velocity ρ₀ u₀ ρ_b u_b x t
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := fun t ht ↦ by
    let η_t : ℝ → ℝ := fun x ↦ fderiv ℝ ψ (x, t) (0, 1)
    have hη_diff : ContDiff ℝ 1 η_t :=
      ((hψ_fderiv_c2.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)).clm_apply
        contDiff_const
    have hsupp_η : Function.support η_t ⊆ Set.Icc a₁ b₁ := fun x hx ↦ by
      by_contra hnot
      have hp_not : (x, t) ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := fun hm ↦ hnot hm.1
      exact hx (by simp [η_t, hψ_fd_zero (x, t) hp_not])
    have hη_supp : HasCompactSupport η_t :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_η
    have hη_pos : tsupport η_t ⊆ Set.Ioi 0 := fun x hx ↦
      ha₁.trans_le ((closure_minimal hsupp_η isCompact_Icc.isClosed) hx).1
    have hibp := integral_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hη_diff
      hη_supp hη_pos
    rw [hibp, neg_neg]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hd_η : HasDerivAt η_t (fderiv ℝ (fderiv ℝ ψ) (x, t) (1, 0) (0, 1)) x :=
      (((hψ_fderiv_c2.of_le one_le_two).differentiable (by norm_num)).differentiableAt
        (x := (x, t)).hasFDerivAt.comp_hasDerivAt x
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t))).clm_apply
        (hasDerivAt_const x ((0 : ℝ), (1 : ℝ))) |>.congr_deriv (by simp)
    have hd_φ : fderiv ℝ φ (x, t) (0, 1) = fderiv ℝ (fderiv ℝ ψ) (x, t) (0, 1) (1, 0) := by
      have hf : HasFDerivAt φ ((fderiv ℝ (fderiv ℝ ψ) (x, t)).flip (1, 0)) (x, t) :=
        (((hψ_fderiv_c2.of_le one_le_two).differentiable (by norm_num)).differentiableAt
          (x := (x, t)).hasFDerivAt).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (x, t))
          |>.congr_fderiv (by simp)
      simpa using DFunLike.congr_fun hf.fderiv (0, 1)
    have hsymm : fderiv ℝ (fderiv ℝ ψ) (x, t) (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ ψ) (x, t) (1, 0) (0, 1) :=
      ((hψ_diff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt.isSymmSndFDerivAt
        (by simp)).eq (0, 1) (1, 0)
    dsimp only [Q_term]; rw [hd_φ, hsymm, hd_η.deriv]
  have hslice_E : ∀ t ∈ Set.Ioi (0 : ℝ), (∫ x, E_term (x, t)) =
      -∫ x, fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := fun t ht ↦ by
    let φ_t : ℝ → ℝ := fun x ↦ φ (x, t)
    have hφt_diff : ContDiff ℝ 1 φ_t :=
      (hφ_diff.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
    have hsupp_φt : Function.support φ_t ⊆ Set.Icc a₁ b₁ := fun x hx ↦ by
      by_contra hnot
      have hp_not : (x, t) ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := fun hm ↦ hnot hm.1
      exact hx (by simp [φ_t, φ, hψ_fd_zero (x, t) hp_not])
    have hφt_supp : HasCompactSupport φ_t :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_φt
    have hφt_pos : tsupport φ_t ⊆ Set.Ioi 0 := fun x hx ↦
      ha₁.trans_le ((closure_minimal hsupp_φt isCompact_Icc.isClosed) hx).1
    have hibp := integral_half_sq_velocity_interiorMassMeasure_eq_neg_integral_deriv_mul hρ₀_meas
      hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
      hφt_diff hφt_supp hφt_pos
    have hmul2 : (∫ x, fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
        2 * ∫ x, φ_t x * ((1 / 2) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2)
          ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [φ_t, φ]; ring
    rw [hmul2, hibp, mul_neg, neg_neg, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hd : HasDerivAt φ_t (fderiv ℝ φ (x, t) (1, 0)) x := by
      have hf := ((hφ_diff.of_le one_le_two).differentiable (by norm_num)).differentiableAt
        (x := (x, t)).hasFDerivAt
      have hcomp := hf.comp_hasDerivAt x
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t))
      refine hcomp.congr_deriv ?_
      change (fderiv ℝ φ (x, t)) (1, 0) = (fderiv ℝ φ (x, t)) (1, 0)
      rfl
    dsimp only [E_term]; rw [hd.deriv]; ring
  change (∫ p, Q_term p) + ∫ p, E_term p = 0 at hsys
  rw [hfub_Q, hfub_E, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hslice_Q,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hslice_E,
    MeasureTheory.integral_neg, MeasureTheory.integral_neg] at hsys
  have hcombine : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ x, (fderiv ℝ ψ (x, t) (0, 1) * velocity ρ₀ u₀ ρ_b u_b x t +
          fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2)
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      (∫ x, fderiv ℝ ψ (x, t) (0, 1) * velocity ρ₀ u₀ ρ_b u_b x t
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) +
        (∫ x, fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2
          ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) := fun t ht ↦ by
    let μ_m := interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
    have hsupp₁ : Function.support (fun x ↦
        fderiv ℝ ψ (x, t) (0, 1) * velocity ρ₀ u₀ ρ_b u_b x t) ⊆ Set.Ioc 0 b₁ := fun x hx ↦ by
      by_contra hnot
      have hx_not : x ∉ Set.Icc a₁ b₁ := fun hm ↦ hnot ⟨ha₁.trans_le hm.1, hm.2⟩
      have hp_not : (x, t) ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := fun hm ↦ hx_not hm.1
      exact hx (by simp [hψ_fd_zero (x, t) hp_not])
    have hint₁ : Integrable (fun x ↦ fderiv ℝ ψ (x, t) (0, 1) * velocity ρ₀ u₀ ρ_b u_b x t)
        μ_m := by
      refine (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp₁).mp ?_
      have hcont : ContinuousOn (fun x ↦ fderiv ℝ ψ (x, t) (0, 1)) (Set.Icc 0 b₁) :=
        ((hψ_fderiv_c2.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const).continuousOn
      obtain ⟨C₁, hC₁⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
        (isCompact_Icc.image_of_continuousOn hcont).isBounded
      have hint_u := integrable_velocity_restrict_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht b₁
      have hmeas : Measurable (fun x ↦ fderiv ℝ ψ (x, t) (0, 1) *
          if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) :=
        ((hψ_fderiv_c2.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const).measurable.mul
          (measurable_ite_velocity_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le)
      refine (hint_u.norm.const_mul (max 0 C₁)).mono'
        (hmeas.aestronglyMeasurable.congr
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              have hite : (if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) =
                  velocity ρ₀ u₀ ρ_b u_b x t := ite_eq_left_iff.mpr fun h ↦ absurd hx.1.le h
              rw [hite]))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hm_img := hC₁ ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm_img
      exact mul_le_mul_of_nonneg_right (hm_img.trans (le_max_right 0 C₁)) (abs_nonneg _)
    have hsupp₂ : Function.support (fun x ↦
        fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2) ⊆ Set.Ioc 0 b₁ := fun x hx ↦ by
      by_contra hnot
      have hx_not : x ∉ Set.Icc a₁ b₁ := fun hm ↦ hnot ⟨ha₁.trans_le hm.1, hm.2⟩
      have hp_not : (x, t) ∉ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := fun hm ↦ hx_not hm.1
      exact hx (by simp [hψ_fd_zero (x, t) hp_not])
    have hint₂ : Integrable (fun x ↦ fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2)
        μ_m := by
      refine (MeasureTheory.integrableOn_iff_integrable_of_support_subset hsupp₂).mp ?_
      have hcont : ContinuousOn (fun x ↦ 2 * fderiv ℝ ψ (x, t) (1, 0)) (Set.Icc 0 b₁) :=
        (continuous_const.mul ((hψ_fderiv_c2.continuous.comp
          (continuous_id.prodMk continuous_const)).clm_apply continuous_const)).continuousOn
      obtain ⟨C₂, hC₂⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
        (isCompact_Icc.image_of_continuousOn hcont).isBounded
      have hint_u2 := integrable_half_sq_velocity_restrict_Ioc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht b₁
      have hmeas : Measurable (fun x ↦ (2 * fderiv ℝ ψ (x, t) (1, 0)) *
          ((1 / 2) * (if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) ^ 2)) :=
        ((continuous_const.mul ((hψ_fderiv_c2.continuous.comp
          (continuous_id.prodMk continuous_const)).clm_apply continuous_const)).measurable).mul
          (measurable_const.mul ((measurable_ite_velocity_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).pow_const 2))
      refine (hint_u2.norm.const_mul (max 0 C₂)).mono'
        (hmeas.aestronglyMeasurable.congr
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              have hite : (if 0 ≤ x then velocity ρ₀ u₀ ρ_b u_b x t else 0) =
                  velocity ρ₀ u₀ ρ_b u_b x t := ite_eq_left_iff.mpr fun h ↦ absurd hx.1.le h
              rw [hite]; ring))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [show fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2 =
          (2 * fderiv ℝ ψ (x, t) (1, 0)) * ((1 / 2) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2) by ring,
        Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hm_img := hC₂ ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm_img
      exact mul_le_mul_of_nonneg_right (hm_img.trans (le_max_right 0 C₂)) (abs_nonneg _)
    exact MeasureTheory.integral_add hint₁ hint₂
  have hint_t₁ : IntegrableOn (fun t ↦
      ∫ x, fderiv ℝ ψ (x, t) (0, 1) * velocity ρ₀ u₀ ρ_b u_b x t
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) (Set.Ioi 0) volume := by
    rw [Measure.volume_eq_prod] at hQ_int
    exact hQ_int.integral_prod_right.integrableOn (s := Set.Ioi 0) |>.neg.congr_fun
      (fun t ht ↦ by dsimp only [Pi.neg_apply]; rw [hslice_Q t ht, neg_neg])
      measurableSet_Ioi
  have hint_t₂ : IntegrableOn (fun t ↦
      ∫ x, fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) (Set.Ioi 0) volume := by
    rw [Measure.volume_eq_prod] at hE_int
    exact hE_int.integral_prod_right.integrableOn (s := Set.Ioi 0) |>.neg.congr_fun
      (fun t ht ↦ by dsimp only [Pi.neg_apply]; rw [hslice_E t ht, neg_neg])
      measurableSet_Ioi
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcombine,
    MeasureTheory.integral_add hint_t₁ hint_t₂]
  linarith

/-- Section 3 weak-solution theorem for `\eqref{System_mqE}`: `(m, q, E)` globally satisfies
$m_t + q_x = 0$ and $q_t + (2E)_x = 0$ in the sense of distributions on $(0, \infty)^2$. -/
theorem weak_mqE_system :
    (∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 →
      (∫ p, fderiv ℝ φ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2) +
        (∫ p, fderiv ℝ φ p (1, 0) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2) = 0) ∧
    (∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 →
      (∫ p, fderiv ℝ φ p (0, 1) * momentumPotential ρ₀ u₀ ρ_b u_b p.1 p.2) +
        ∫ p, fderiv ℝ φ p (1, 0) * (2 * energyPotential ρ₀ u₀ ρ_b u_b p.1 p.2) = 0) :=
  ⟨fun h1 h2 h3 ↦ integral_fderiv_massPotential_add_momentumPotential_eq_zero hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd h1 h2 h3,
   fun h1 h2 h3 ↦ weak_qE_second_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd h1 h2 h3⟩

/-- Section 3 main weak-solution theorem (`\eqref{system_m}` and `\eqref{e1.1}`): the pair
`(u, m)` is a global weak solution of `\eqref{system_m}`, `(interiorMassMeasure, u)` solves the
pressureless Euler system `\eqref{e1.1}` on $(0, \infty)^2$, and `dq = u dm`,
`dE = (1 / 2) u ^ 2 dm` hold as Radon--Nikodym derivatives on every `(0, R]`. -/
theorem weak_system_m_and_euler :
    (∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 →
      (∫ p, fderiv ℝ φ p (0, 1) * massPotential ρ₀ u₀ ρ_b u_b p.1 p.2) -
        (∫ t in Set.Ioi 0, ∫ x, φ (x, t) * velocity ρ₀ u₀ ρ_b u_b x t
          ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) = 0) ∧
    (∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ 3 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 →
      (∫ t in Set.Ioi 0, ∫ x, (fderiv ℝ φ (x, t) (0, 1) +
          fderiv ℝ φ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t)
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) = 0) ∧
    (∀ {ψ : ℝ × ℝ → ℝ}, ContDiff ℝ 3 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 →
      (∫ t in Set.Ioi 0, ∫ x, (fderiv ℝ ψ (x, t) (0, 1) * velocity ρ₀ u₀ ρ_b u_b x t +
          fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2)
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) = 0) ∧
    (∀ {t : ℝ} (_ht : 0 < t) (R : ℝ),
      SignedMeasure.rnDeriv
        (momentumSignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t R)
        ((interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)) =ᵐ[
        (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)]
        fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) ∧
    (∀ {t : ℝ} (ht : 0 < t) (R : ℝ),
      SignedMeasure.rnDeriv
        (energySignedMeasureOn hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t ht R)
        ((interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)) =ᵐ[
        (interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t).restrict (Set.Ioc 0 R)]
        fun x ↦ (1 / 2) * (velocity ρ₀ u₀ ρ_b u_b x t) ^ 2) :=
  ⟨fun h1 h2 h3 ↦ weak_system_m_first_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd h1 h2 h3,
   fun h1 h2 h3 ↦ weak_continuity_eq_interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd h1 h2 h3,
   fun h1 h2 h3 ↦ weak_system_m_second_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd h1 h2 h3,
   fun ht R ↦ rnDeriv_momentumSignedMeasureOn_ae_eq_velocity hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht R,
   fun ht R ↦ rnDeriv_energySignedMeasureOn_ae_eq_half_sq_velocity hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht R⟩

end WeakSolutionSystem

/-! ### 2. Theorem `` and Active Non-Vacuity Witness -/

section BoundaryTheorem

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Theorem ``: the pair `(densityMeasure, velocity)` solves the
pressureless gas dynamics system `\eqref{e1.1}` on $(0, \infty)^2$; satisfies the initial
conditions `u(x, t) → u₀(x)` a.e. on `(0, ∞)`, `ρ = ∂_x m`, `m(x, t) → ∫_0^x ρ₀(y) dy` for all
`x ≥ 0`, and `∫ φ ∂(densityMeasure t) → ∫_{Ioi 0} φ ρ₀` as `t → 0⁺`; satisfies the boundary
velocity trace `u(x, t) → u_b(t)` as `x → 0⁺` for a.e. `t > 0` with `G(0, t) < F(0, t)`; and
when `u_b` is `C¹` and `ρ_b` is locally Lipschitz on `[0, ∞)`, satisfies `ρ(x, t) → ρ_b(t)`,
`u(x, t) → u_b(t)`, and `ρ(x, t) u(x, t) → ρ_b(t) u_b(t)` as `x → 0⁺` at every `t > 0` with
`G(0, t) < F(0, t)`. -/
theorem thm_boundary_solution :
    (∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ 3 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 →
      (∫ t in Set.Ioi 0, ∫ x, (fderiv ℝ φ (x, t) (0, 1) +
          fderiv ℝ φ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t)
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) = 0) ∧
    (∀ {ψ : ℝ × ℝ → ℝ}, ContDiff ℝ 3 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioi 0 ×ˢ Set.Ioi 0 →
      (∫ t in Set.Ioi 0, ∫ x, (fderiv ℝ ψ (x, t) (0, 1) * velocity ρ₀ u₀ ρ_b u_b x t +
          fderiv ℝ ψ (x, t) (1, 0) * velocity ρ₀ u₀ ρ_b u_b x t ^ 2)
        ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) = 0) ∧
    (∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun t ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 (u₀ x))) ∧
    (∀ (t : ℝ) {φ : ℝ → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi 0 →
      (∫ x, φ x ∂interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
        -∫ x, deriv φ x * massPotential ρ₀ u₀ ρ_b u_b x t) ∧
    (∀ {x : ℝ}, 0 ≤ x →
      Tendsto (fun t ↦ massPotential ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0)
        (𝓝 (∫ y in (0 : ℝ)..x, ρ₀ y))) ∧
    (∀ {φ : ℝ → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi 0 →
      Tendsto (fun t ↦ ∫ x, φ x ∂densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) (𝓝[>] 0)
        (𝓝 (∫ x in Set.Ioi 0, φ x * ρ₀ x))) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      bdryPotential ρ_b u_b 0 t < initPotential ρ₀ u₀ 0 t →
        Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 (u_b t))) ∧
    (∀ {t₀ : ℝ}, 0 < t₀ → bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀ →
      ContDiffOn ℝ 1 u_b (Set.Ici 0) → LocallyLipschitzOn (Set.Ici 0) ρ_b →
      Tendsto (fun x ↦ deriv (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t₀) x) (𝓝[>] 0)
          (𝓝 (ρ_b t₀)) ∧
        Tendsto (fun x ↦ velocity ρ₀ u₀ ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 (u_b t₀)) ∧
        Tendsto (fun x ↦ deriv (fun z ↦ massPotential ρ₀ u₀ ρ_b u_b z t₀) x *
          velocity ρ₀ u₀ ρ_b u_b x t₀) (𝓝[>] 0) (𝓝 (ρ_b t₀ * u_b t₀))) :=
  ⟨fun h1 h2 h3 ↦ weak_continuity_eq_interiorMassMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd h1 h2 h3,
   fun h1 h2 h3 ↦ weak_system_m_second_eq hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd h1 h2 h3,
   ae_tendsto_velocity_nhdsGT_zero_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd,
   fun t {_φ} h1 h2 h3 ↦ integral_interiorMassMeasure_eq_neg_integral_deriv_mul hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t h1 h2 h3,
   fun hx ↦ tendsto_massPotential_nhdsGT_zero_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx,
   fun h1 h2 h3 ↦ tendsto_integral_densityMeasure_nhdsGT_zero_time hρ₀_meas hu₀_meas hρ₀_pos
      hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd h1 h2 h3,
   ae_tendsto_velocity_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd,
   fun ht₀ hlt hub_c1 hρb_lip ↦
    ⟨tendsto_deriv_massPotential_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt hub_c1 hρb_lip,
     tendsto_velocity_nhdsGT_zero_of_contDiffOn_bdry hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt hub_c1 hρb_lip,
     tendsto_deriv_massPotential_mul_velocity_nhdsGT_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
        hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₀ hlt hub_c1 hρb_lip⟩⟩

end BoundaryTheorem

section Witness

/-- Active non-vacuity witness for `weak_mqE_system`, `weak_system_m_and_euler`, and
`thm_boundary_solution`: exhibits concrete admissible data `(ρ₀, u₀, ρ_b, u_b)` with
`u₀ ≠ u_b` together with `t₀ > 0` in the active boundary regime `G(0, t₀) < F(0, t₀)` and smooth
boundary regularity (`ContDiffOn ℝ 1 u_b (Set.Ici 0)` and `LocallyLipschitzOn (Set.Ici 0) ρ_b`),
showing all hypotheses of `thm_boundary_solution` are jointly satisfiable. -/
theorem exists_admissible_thm_boundary_witness :
    ∃ (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (t₀ : ℝ),
      0 < t₀ ∧ u₀ 0 ≠ u_b 0 ∧
      Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ x ≥ 0, 0 < ρ₀ x) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ s ≥ 0, 0 < ρ_b s) ∧ (∀ s ≥ 0, 0 < u_b s) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      bdryPotential ρ_b u_b 0 t₀ < initPotential ρ₀ u₀ 0 t₀ ∧
      ContDiffOn ℝ 1 u_b (Set.Ici 0) ∧
      LocallyLipschitzOn (Set.Ici 0) ρ_b :=
  exists_admissible_smooth_bdryTrace_witness

end Witness

end Papers.arxiv_2104_10537
