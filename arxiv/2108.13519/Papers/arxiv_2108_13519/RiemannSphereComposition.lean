module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Infinite Compositions
   and Complex Dynamics; Generalizing Schr\"{o}der and Abel Functions", arXiv:2108.13519,
   https://arxiv.org/abs/2108.13519. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13519.GoodAsymptotics
public import Papers.arxiv_2108_13519.InfiniteComposition
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Papers.arxiv_2108_13519.LocalInverseAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.Conformal.NormalFamilies

/-!
# Riemann-Sphere Infinite Compositions and Inverse Perturbations

This module formalizes the Riemann-sphere infinite compositions and inverse perturbation limit
criteria from Section 4 of Nixon (`arXiv:2108.13519`). For an entire map $f : \mathbb{C} \to
\mathbb{C}$ and a holomorphic weight $p : \Omega \to \mathbb{C}$ regular at $\infty$ with
$p(\infty) = 0$, the infinite right-composition
$$P_\lambda(w) = \Omega_{j=1}^\infty p(\lambda^{-j} w) f(z) \bullet z$$
converges locally uniformly on $\mathcal{D}_\lambda \times \mathbb{C}$ (where
$\mathcal{D}_\lambda = \{w \neq 0 \mid \forall j \ge 1,\ \lambda^{-j} w \in \Omega\}$) to a
holomorphic function satisfying $P_\lambda(\lambda w) = p(w) f(P_\lambda(w))$.

Specializing to $p(w) = (w + 1)^{-1}$ yields $P_\lambda(w)$ holomorphic away from $0$ and
$-\lambda^{j+1}$ ($j \in \mathbb{N}$) with $P_\lambda(\lambda w) = f(P_\lambda(w)) / (w + 1)$,
the change-of-variables bridge $P_\lambda(w) = \tilde{P}_\lambda(w^{-1})$ relating it to the
almost-Schröder function, the local-inverse error $f^{-1}(P_\lambda(\lambda w)) - P_\lambda(w) =
O(w)$ as $w \to 0$ along paths where $f(P_\lambda(w)) \to \infty$, and the pointwise and uniform
limit criteria for the inverse perturbations
$v_n(w) = f^{\circ -n}(P_\lambda(\lambda^n w)) - P_\lambda(w)$. All results are proved under
standard Lean axioms.

## Main declarations

* `riemannSphereSchroderTerm`, `riemannSphereSchroderDomain`, `riemannSphereSchroder`: general
  Riemann-sphere infinite right-composition for weights with $p(\infty) = 0$.
* `isOpen_riemannSphereSchroderDomain`,
  `riemannSphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn`: openness of the pole-free
  domain, locally uniform convergence, holomorphy, and functional equation
  $P_\lambda(\lambda w) = p(w) f(P_\lambda(w))$.
* `sphereSchroderWeight`, `sphereSchroderDomain`, `sphereSchroder`: specialization to
  $p(w) = (w + 1)^{-1}$, with `isOpen_sphereSchroderDomain` and
  `sphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn`.
* `sphereSchroder_eq_almostSchroder_inv`: change-of-variables bridge
  `sphereSchroder lam f w = almostSchroder lam f w⁻¹` for `w ≠ 0`.
* `sphereSchroder_local_inv_sub_bound`, `sphereSchroder_local_inv_isBigO`: quantitative and
  asymptotic $O(w)$ bounds for $f^{-1}(P_\lambda(\lambda w)) - P_\lambda(w)$.
* `sphereSchroderPerturb`, `sphereSchroderPerturb_limit_schroder_eq`,
  `sphereSchroderPerturb_tendstoUniformlyOn_schroder_eq`: $n$-th inverse perturbation $v_n$ and
  limit criterion for $\Phi_\lambda(\lambda w) = f(\Phi_\lambda(w))$.

## Source correspondence

* `main.tex`, Section 4, lines 354–410: Riemann-sphere infinite
  composition with $p(\infty) = 0$ (lines 356–365), specialization $p(w) = (w + 1)^{-1}$ and $O(w)$
  asymptotic (lines 369–387), and perturbation limit criterion (lines 393–410).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Metric Set Topology

namespace Papers.arxiv_2108_13519

/-! ### 1. General Riemann-Sphere Infinite Composition with $p(\infty) = 0$ -/

/-- Step map $H_j(w, z) = p(\lambda^{-(j+1)} w) f(z)$ of the Riemann-sphere infinite
right-composition (indexed from `j = 0` so `j + 1` ranges over `1, 2, ...`). -/
noncomputable def riemannSphereSchroderTerm (p f : ℂ → ℂ) (lam : ℂ) (j : ℕ) (w z : ℂ) : ℂ :=
  p (lam ^ (-(j + 1 : ℤ)) * w) * f z

theorem riemannSphereSchroderTerm_def (p f : ℂ → ℂ) (lam : ℂ) :
    riemannSphereSchroderTerm p f lam =
      fun (j : ℕ) w z ↦ p (lam ^ (-(j + 1 : ℤ)) * w) * f z := by
  rfl

@[simp]
theorem riemannSphereSchroderTerm_apply (p f : ℂ → ℂ) (lam : ℂ) (j : ℕ) (w z : ℂ) :
    riemannSphereSchroderTerm p f lam j w z = p (lam ^ (-(j + 1 : ℤ)) * w) * f z := by
  rfl

/-- Shifting `j ↦ j + 1` at argument `lam * w` recovers `riemannSphereSchroderTerm` at `w`. -/
theorem riemannSphereSchroderTerm_succ_mul {lam : ℂ} (hlam : lam ≠ 0) (p f : ℂ → ℂ)
    (j : ℕ) (w z : ℂ) :
    riemannSphereSchroderTerm p f lam (j + 1) (lam * w) z =
      riemannSphereSchroderTerm p f lam j w z := by
  simp only [riemannSphereSchroderTerm_apply]
  congr 2
  have hexp : -(((j + 1 : ℕ) : ℤ) + 1) = -(j + 1 : ℤ) - 1 := by push_cast; ring
  rw [hexp, zpow_sub_one₀ hlam, mul_assoc, inv_mul_cancel_left₀ hlam]

/-- Domain $\{w \in \mathbb{C} \mid w \neq 0 \wedge \forall j \in \mathbb{N},\ \lambda^{-(j+1)} w
\in \Omega\}$ on which all backward-scaled arguments $\lambda^{-(j+1)} w$ lie in $\Omega$. -/
def riemannSphereSchroderDomain (Ω : Set ℂ) (lam : ℂ) : Set ℂ :=
  {w : ℂ | w ≠ 0 ∧ ∀ j : ℕ, lam ^ (-(j + 1 : ℤ)) * w ∈ Ω}

theorem riemannSphereSchroderDomain_def (Ω : Set ℂ) (lam : ℂ) :
    riemannSphereSchroderDomain Ω lam =
      {w : ℂ | w ≠ 0 ∧ ∀ j : ℕ, lam ^ (-(j + 1 : ℤ)) * w ∈ Ω} := by
  rfl

@[simp]
theorem mem_riemannSphereSchroderDomain_iff {Ω : Set ℂ} {lam w : ℂ} :
    w ∈ riemannSphereSchroderDomain Ω lam ↔
      w ≠ 0 ∧ ∀ j : ℕ, lam ^ (-(j + 1 : ℤ)) * w ∈ Ω := by
  rfl

/-- Characterization of membership of `lam * w` in `riemannSphereSchroderDomain Ω lam` when
`lam ≠ 0`. -/
theorem mul_mem_riemannSphereSchroderDomain_iff {Ω : Set ℂ} {lam w : ℂ} (hlam : lam ≠ 0) :
    lam * w ∈ riemannSphereSchroderDomain Ω lam ↔
      w ∈ Ω ∧ w ∈ riemannSphereSchroderDomain Ω lam := by
  simp only [mem_riemannSphereSchroderDomain_iff]
  constructor
  · rintro ⟨hlw_ne, hlw⟩
    have hw_ne : w ≠ 0 := right_ne_zero_of_mul hlw_ne
    have h0 : w ∈ Ω := by
      have h := hlw 0
      simpa [inv_mul_cancel_left₀ hlam] using h
    refine ⟨h0, hw_ne, fun j ↦ ?_⟩
    have h := hlw (j + 1)
    have hexp : -(((j + 1 : ℕ) : ℤ) + 1) = -(j + 1 : ℤ) - 1 := by push_cast; ring
    rwa [hexp, zpow_sub_one₀ hlam, mul_assoc, inv_mul_cancel_left₀ hlam] at h
  · rintro ⟨hw_Ω, hw_ne, hw_all⟩
    refine ⟨mul_ne_zero hlam hw_ne, fun j ↦ ?_⟩
    rcases j with _ | j
    · simpa [inv_mul_cancel_left₀ hlam] using hw_Ω
    · have hexp : -(((j + 1 : ℕ) : ℤ) + 1) = -(j + 1 : ℤ) - 1 := by push_cast; ring
      rw [hexp, zpow_sub_one₀ hlam, mul_assoc, inv_mul_cancel_left₀ hlam]
      exact hw_all j

/-- Limit $P_\lambda(w) = \Omega_{j=1}^\infty p(\lambda^{-j} w) f(z) \bullet 0$ of the
Riemann-sphere infinite right-composition. -/
noncomputable def riemannSphereSchroder (p f : ℂ → ℂ) (lam w : ℂ) : ℂ :=
  omegaCompLimit (riemannSphereSchroderTerm p f lam) w 0

theorem riemannSphereSchroder_def (p f : ℂ → ℂ) (lam w : ℂ) :
    riemannSphereSchroder p f lam w = omegaCompLimit (riemannSphereSchroderTerm p f lam) w 0 := by
  rfl

/-- If `Ω` is open and contains a punctured neighborhood `{z ≠ 0 | z⁻¹ ∈ ball 0 ρ}` of `∞`, then
`riemannSphereSchroderDomain Ω lam` is open for every `0 < ‖lam‖ < 1`. -/
theorem isOpen_riemannSphereSchroderDomain {Ω : Set ℂ} {lam : ℂ} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1) (hρ : 0 < ρ)
    (hΩ_inf : ∀ z : ℂ, z ≠ 0 → z⁻¹ ∈ ball 0 ρ → z ∈ Ω) :
    IsOpen (riemannSphereSchroderDomain Ω lam) := by
  rw [Metric.isOpen_iff]
  intro w₀ ⟨hw₀_ne, hw₀_mem⟩
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp hlam_pos.ne'
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hrad_pos : 0 < ρ * (‖w₀‖ / 2) := by positivity
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hrad_pos hlam_lt
  have hfin_open :
      IsOpen (⋂ j ∈ Finset.range J, (fun w : ℂ ↦ lam ^ (-(j + 1 : ℤ)) * w) ⁻¹' Ω) :=
    isOpen_biInter_finset fun j _ ↦ hΩ.preimage (continuous_const.mul continuous_id)
  have hw₀_fin :
      w₀ ∈ ⋂ j ∈ Finset.range J, (fun w : ℂ ↦ lam ^ (-(j + 1 : ℤ)) * w) ⁻¹' Ω :=
    mem_iInter₂.mpr fun j _ ↦ hw₀_mem j
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hfin_open w₀ hw₀_fin
  refine ⟨min r₀ (‖w₀‖ / 2), lt_min hr₀_pos (half_pos hw₀_pos), fun w hw ↦ ?_⟩
  have hw_r₀ : w ∈ ball w₀ r₀ := ball_subset_ball (min_le_left _ _) hw
  have hw_half : dist w w₀ < ‖w₀‖ / 2 := lt_of_lt_of_le hw (min_le_right _ _)
  have hw_norm : ‖w₀‖ / 2 ≤ ‖w‖ := by
    have htri : ‖w₀‖ ≤ ‖w‖ + ‖w - w₀‖ := by
      simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' w₀ w
    rw [dist_eq_norm] at hw_half
    linarith
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (half_pos hw₀_pos) hw_norm
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  refine ⟨hw_ne, fun j ↦ ?_⟩
  by_cases hj : j < J
  · exact (mem_iInter₂.mp (hr₀_sub hw_r₀)) j (Finset.mem_range.mpr hj)
  · push Not at hj
    set z : ℂ := lam ^ (-(j + 1 : ℤ)) * w
    have hz_ne : z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hlam_ne) hw_ne
    refine hΩ_inf z hz_ne ?_
    rw [mem_ball_zero_iff]
    have hz_inv : z⁻¹ = lam ^ (j + 1) * w⁻¹ := by
      dsimp only [z]
      rw [mul_inv, ← zpow_neg, neg_neg]
      norm_cast
    rw [hz_inv, norm_mul, norm_pow, norm_inv, ← div_eq_mul_inv, div_lt_iff₀ hw_pos]
    calc
      ‖lam‖ ^ (j + 1) ≤ ‖lam‖ ^ J :=
        pow_le_pow_of_le_one hlam_pos.le hlam_lt.le (by omega)
      _ < ρ * (‖w₀‖ / 2) := hJ
      _ ≤ ρ * ‖w‖ := mul_le_mul_of_nonneg_left hw_norm hρ.le

private lemma riemannSphereSchroder_local_ball
    {Ω : Set ℂ} {p q f : ℂ → ℂ} {lam w₀ : ℂ} {ρ : ℝ}
    (hp : DifferentiableOn ℂ p Ω) (hf : Differentiable ℂ f)
    (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1) (hρ : 0 < ρ)
    (hq : DifferentiableOn ℂ q (ball 0 ρ)) (hq0 : q 0 = 0)
    (hpq : ∀ z : ℂ, z ≠ 0 → z⁻¹ ∈ ball 0 ρ → z ∈ Ω ∧ p z = q z⁻¹)
    (hD_open : IsOpen (riemannSphereSchroderDomain Ω lam))
    (hw₀ : w₀ ∈ riemannSphereSchroderDomain Ω lam) :
    ∃ r > 0, ball w₀ r ⊆ riemannSphereSchroderDomain Ω lam ∧
      TendstoLocallyUniformlyOn
        (fun n (wz : ℂ × ℂ) ↦ omegaCompParam (riemannSphereSchroderTerm p f lam) n wz.1 wz.2)
        (fun wz ↦ riemannSphereSchroder p f lam wz.1) atTop (ball w₀ r ×ˢ Set.univ) ∧
      DifferentiableOn ℂ (riemannSphereSchroder p f lam) (ball w₀ r) ∧
      (∀ w ∈ ball w₀ r,
        riemannSphereSchroder p f lam w =
          riemannSphereSchroderTerm p f lam 0 w
            (omegaCompLimit (fun j ↦ riemannSphereSchroderTerm p f lam (j + 1)) w 0)) := by
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp hlam_pos.ne'
  have hr3 : 0 < ρ / 3 := by positivity
  have hsub3 : closedBall (0 : ℂ) (2 * (ρ / 3)) ⊆ ball (0 : ℂ) ρ :=
    closedBall_subset_ball (by linarith)
  obtain ⟨M_q_raw, hMq_raw⟩ :=
    (isCompact_closedBall (0 : ℂ) (2 * (ρ / 3))).exists_bound_of_continuousOn
      (hq.mono hsub3).continuousOn
  let L_q : ℝ := max M_q_raw 0 / (ρ / 3)
  have hLq_nn : 0 ≤ L_q := by positivity
  have hq_bound : ∀ ζ ∈ closedBall (0 : ℂ) (ρ / 4), ‖q ζ‖ ≤ L_q * ‖ζ‖ := fun ζ hζ ↦ by
    simpa [dist_eq_norm, hq0] using TauCeti.dist_le_of_forall_mem_closedBall_two_mul_norm_le
      isOpen_ball hq hr3 hsub3 (fun u hu ↦ (hMq_raw u hu).trans (le_max_left _ _))
      (closedBall_subset_ball (by linarith) hζ) (mem_ball_self hr3)
  obtain ⟨r_D, hrD_pos, hrD_sub⟩ := Metric.isOpen_iff.mp hD_open w₀ hw₀
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀.1
  let r : ℝ := min (r_D / 2) (‖w₀‖ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hrD_pos) (half_pos hw₀_pos)
  have hcb_sub : closedBall w₀ r ⊆ riemannSphereSchroderDomain Ω lam :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrD_pos))).trans hrD_sub
  have hb_sub : ball w₀ r ⊆ riemannSphereSchroderDomain Ω lam :=
    ball_subset_closedBall.trans hcb_sub
  have hH_diff : ∀ j, DifferentiableOn ℂ
      (fun wz : ℂ × ℂ ↦ riemannSphereSchroderTerm p f lam j wz.1 wz.2)
      (ball w₀ r ×ˢ (Set.univ : Set ℂ)) := fun j ↦
    (hp.comp (differentiableOn_fst.const_mul _)
      (show MapsTo (fun wz : ℂ × ℂ ↦ lam ^ (-(j + 1 : ℤ)) * wz.1)
        (ball w₀ r ×ˢ (Set.univ : Set ℂ)) Ω from fun wz hwz ↦ (hb_sub hwz.1).2 j)).mul
      (hf.differentiableOn.comp differentiableOn_snd (mapsTo_univ _ _))
  have hH_sum : ∀ N ⊆ (Set.univ : Set ℂ), IsCompact N →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ w ∈ ball w₀ r, ∀ z ∈ N,
        ‖riemannSphereSchroderTerm p f lam j w z - 0‖ ≤ M j := by
    intro N _ hN_comp
    obtain ⟨M_f_raw, hMf_raw⟩ := hN_comp.exists_bound_of_continuousOn hf.continuous.continuousOn
    let M_f : ℝ := max M_f_raw 0
    have hMf : ∀ z ∈ N, ‖f z‖ ≤ M_f := fun z hz ↦ (hMf_raw z hz).trans (le_max_left _ _)
    have hp_j_bdd : ∀ j : ℕ, ∃ C ≥ 0, ∀ w ∈ closedBall w₀ r,
        ‖p (lam ^ (-(j + 1 : ℤ)) * w)‖ ≤ C := fun j ↦ by
      obtain ⟨C, hC⟩ := (isCompact_closedBall w₀ r).exists_bound_of_continuousOn
        (hp.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
          fun w hw ↦ (hcb_sub hw).2 j)
      exact ⟨max C 0, le_max_right _ _, fun w hw ↦ (hC w hw).trans (le_max_left _ _)⟩
    choose C_p hCp_nn hCp using hp_j_bdd
    obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < (ρ / 4) * (‖w₀‖ / 2) by positivity) hlam_lt
    let K_tail : ℝ := L_q / (‖w₀‖ / 2) * M_f
    let M : ℕ → ℝ := fun j ↦ if j < J then C_p j * M_f else K_tail * ‖lam‖ ^ (j + 1)
    have hM_sum : Summable M := by
      rw [← summable_nat_add_iff J]
      refine ((summable_geometric_of_lt_one hlam_pos.le hlam_lt).mul_left
        (K_tail * ‖lam‖ ^ (J + 1))).congr fun k ↦ ?_
      simp only [M, show ¬ (k + J < J) by omega, ↓reduceIte]; ring
    refine ⟨M, hM_sum, fun j w hw z hz ↦ ?_⟩
    rw [sub_zero, riemannSphereSchroderTerm_apply, norm_mul]
    by_cases hj : j < J
    · simp only [M, hj, ↓reduceIte]
      exact mul_le_mul (hCp j w (ball_subset_closedBall hw)) (hMf z hz) (norm_nonneg _) (hCp_nn j)
    · simp only [M, hj, ↓reduceIte]
      push Not at hj
      have hw_half : dist w w₀ < ‖w₀‖ / 2 := lt_of_lt_of_le hw (min_le_right _ _)
      have hw_norm : ‖w₀‖ / 2 ≤ ‖w‖ := by
        have htri : ‖w₀‖ ≤ ‖w‖ + ‖w - w₀‖ := by
          simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' w₀ w
        rw [dist_eq_norm] at hw_half; linarith
      have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (half_pos hw₀_pos) hw_norm
      set ζ : ℂ := lam ^ (-(j + 1 : ℤ)) * w
      have hζ_ne : ζ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hlam_ne) (norm_ne_zero_iff.mp hw_pos.ne')
      have hζ_inv : ζ⁻¹ = lam ^ (j + 1) * w⁻¹ := by
        dsimp only [ζ]; rw [mul_inv, ← zpow_neg, neg_neg]; norm_cast
      have hζ_inv_norm : ‖ζ⁻¹‖ ≤ ‖lam‖ ^ (j + 1) / (‖w₀‖ / 2) := by
        rw [hζ_inv, norm_mul, norm_pow, norm_inv, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (pow_nonneg hlam_pos.le _) (half_pos hw₀_pos) hw_norm
      have hζ_inv_le : ‖ζ⁻¹‖ ≤ ρ / 4 := hζ_inv_norm.trans <| (div_le_iff₀ (half_pos hw₀_pos)).mpr <|
        (pow_le_pow_of_le_one hlam_pos.le hlam_lt.le (by omega)).trans hJ.le
      have hp_eq : p ζ = q ζ⁻¹ :=
        (hpq ζ hζ_ne (mem_ball_zero_iff.mpr (by linarith))).2
      have hp_le : ‖p ζ‖ ≤ (L_q / (‖w₀‖ / 2)) * ‖lam‖ ^ (j + 1) := by
        rw [hp_eq]
        exact (hq_bound ζ⁻¹ (by rwa [mem_closedBall, dist_zero_right])).trans <|
          (mul_le_mul_of_nonneg_left hζ_inv_norm hLq_nn).trans_eq (by ring)
      exact (mul_le_mul hp_le (hMf z hz) (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [K_tail]; ring)
  obtain ⟨hloc_b, _, hdiff_b, hsh_b⟩ :=
    infiniteComposition_tendstoLocallyUniformlyOn_and_differentiableOn
      isOpen_ball isOpen_univ (mem_univ (0 : ℂ)) hH_diff (fun _ ↦ mapsTo_univ _ _) hH_sum
  exact ⟨r, hr_pos, hb_sub, hloc_b, hdiff_b, hsh_b⟩

/-- If `p : ℂ → ℂ` is holomorphic on an open set `Ω` containing a neighborhood of `∞` and vanishes
at `∞` via `p z = q z⁻¹` for a holomorphic `q` on `ball 0 ρ` with `q 0 = 0`, and `f : ℂ → ℂ` is
entire, then for `0 < ‖lam‖ < 1` the finite right-compositions converge locally uniformly on
`riemannSphereSchroderDomain Ω lam ×ˢ Set.univ` to a holomorphic map
`riemannSphereSchroder p f lam` satisfying `P_λ(λ w) = p(w) * f(P_λ(w))`. -/
theorem riemannSphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn
    {Ω : Set ℂ} {p q f : ℂ → ℂ} {lam : ℂ} {ρ : ℝ}
    (hΩ : IsOpen Ω) (hp : DifferentiableOn ℂ p Ω) (hf : Differentiable ℂ f)
    (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1) (hρ : 0 < ρ)
    (hq : DifferentiableOn ℂ q (ball 0 ρ)) (hq0 : q 0 = 0)
    (hpq : ∀ z : ℂ, z ≠ 0 → z⁻¹ ∈ ball 0 ρ → z ∈ Ω ∧ p z = q z⁻¹) :
    TendstoLocallyUniformlyOn
      (fun n (wz : ℂ × ℂ) ↦ omegaCompParam (riemannSphereSchroderTerm p f lam) n wz.1 wz.2)
      (fun wz ↦ riemannSphereSchroder p f lam wz.1) atTop
      (riemannSphereSchroderDomain Ω lam ×ˢ Set.univ) ∧
    DifferentiableOn ℂ (riemannSphereSchroder p f lam) (riemannSphereSchroderDomain Ω lam) ∧
    (∀ w ∈ riemannSphereSchroderDomain Ω lam, w ∈ Ω →
      lam * w ∈ riemannSphereSchroderDomain Ω lam ∧
        riemannSphereSchroder p f lam (lam * w) =
          p w * f (riemannSphereSchroder p f lam w)) := by
  set D : Set ℂ := riemannSphereSchroderDomain Ω lam
  have hD_open : IsOpen D :=
    isOpen_riemannSphereSchroderDomain hΩ hlam_pos hlam_lt hρ (fun z hz hzb ↦ (hpq z hz hzb).1)
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp hlam_pos.ne'
  choose rad hrad_pos _ hrad_loc hrad_diff hrad_shift using fun w₀ (hw₀ : w₀ ∈ D) ↦
    riemannSphereSchroder_local_ball hp hf hlam_pos hlam_lt hρ hq hq0 hpq hD_open hw₀
  refine ⟨?_, fun w₀ hw₀ ↦ ((hrad_diff w₀ hw₀).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (hrad_pos w₀ hw₀)))).differentiableWithinAt, ?_⟩
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (hD_open.prod isOpen_univ)]
    intro K hK_sub hK_comp
    have hKD_sub : Prod.fst '' K ⊆ D := by rintro _ ⟨wz, hwz, rfl⟩; exact (hK_sub hwz).1
    obtain ⟨t, ht⟩ := (hK_comp.image continuous_fst).elim_finite_subcover
      (fun w : D ↦ ball w.1 (rad w.1 w.2)) (fun _ ↦ isOpen_ball)
      (fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hKD_sub hw⟩, mem_ball_self (hrad_pos w (hKD_sub hw))⟩)
    have hK_union : K ⊆ ⋃ w ∈ t, (ball w.1 (rad w.1 w.2) ×ˢ Set.univ) := fun wz hwz ↦ by
      obtain ⟨w, hwt, hw_b⟩ := mem_iUnion₂.mp (ht (mem_image_of_mem Prod.fst hwz))
      exact mem_iUnion₂.mpr ⟨w, hwt, ⟨hw_b, mem_univ _⟩⟩
    exact ((tendstoLocallyUniformlyOn_iff_forall_isCompact
      (isOpen_biUnion fun _ _ ↦ isOpen_ball.prod isOpen_univ)).mp
        (tendstoLocallyUniformlyOn_biUnion (fun _ _ ↦ isOpen_ball.prod isOpen_univ)
          (fun w _ ↦ hrad_loc w.1 w.2))) K hK_union hK_comp
  · intro w hw_D hw_Ω
    have hlw_D : lam * w ∈ D :=
      (mul_mem_riemannSphereSchroderDomain_iff hlam_ne).mpr ⟨hw_Ω, hw_D⟩
    refine ⟨hlw_D, ?_⟩
    have hsh := hrad_shift (lam * w) hlw_D (lam * w) (mem_ball_self (hrad_pos (lam * w) hlw_D))
    have hparam_eq : (fun n ↦ omegaCompParam
          (fun j ↦ riemannSphereSchroderTerm p f lam (j + 1)) n (lam * w) 0) =
        (fun n ↦ omegaCompParam (riemannSphereSchroderTerm p f lam) n w 0) := by
      ext n; simp only [omegaCompParam_def]; congr 1; ext j z
      exact riemannSphereSchroderTerm_succ_mul hlam_ne p f j w z
    have hlim_eq : omegaCompLimit
          (fun j ↦ riemannSphereSchroderTerm p f lam (j + 1)) (lam * w) 0 =
        riemannSphereSchroder p f lam w := by
      rw [riemannSphereSchroder_def, omegaCompLimit_def, omegaCompLimit_def, hparam_eq]
    rw [hsh, hlim_eq, riemannSphereSchroderTerm_apply]
    simp [inv_mul_cancel_left₀ hlam_ne]

/-! ### 2. Specialization to $p(w) = (w + 1)^{-1}$ and Local $O(w)$ Asymptotic at $0$ -/

/-- Rational multiplier weight $p(w) = (w + 1)^{-1}$ vanishing at $\infty$ on the Riemann sphere. -/
noncomputable def sphereSchroderWeight (w : ℂ) : ℂ :=
  (w + 1)⁻¹

theorem sphereSchroderWeight_def : sphereSchroderWeight = fun w : ℂ ↦ (w + 1)⁻¹ := by
  rfl

@[simp]
theorem sphereSchroderWeight_apply (w : ℂ) : sphereSchroderWeight w = (w + 1)⁻¹ := by
  rfl

/-- Pole-free punctured domain $\{w \in \mathbb{C} \mid w \neq 0 \wedge \forall j \in \mathbb{N},\
w \neq -\lambda^{j+1}\}$ for $P_\lambda(w)$ with weight $p(w) = (w + 1)^{-1}$. -/
def sphereSchroderDomain (lam : ℂ) : Set ℂ :=
  {w : ℂ | w ≠ 0 ∧ ∀ j : ℕ, w ≠ -lam ^ (j + 1)}

theorem sphereSchroderDomain_def (lam : ℂ) :
    sphereSchroderDomain lam = {w : ℂ | w ≠ 0 ∧ ∀ j : ℕ, w ≠ -lam ^ (j + 1)} := by
  rfl

@[simp]
theorem mem_sphereSchroderDomain_iff {lam w : ℂ} :
    w ∈ sphereSchroderDomain lam ↔ w ≠ 0 ∧ ∀ j : ℕ, w ≠ -lam ^ (j + 1) := by
  rfl

/-- Infinite right-composition $P_\lambda(w) = \Omega_{j=1}^\infty \frac{f(z)}{\lambda^{-j} w + 1}
\bullet 0$ for an entire function `f : ℂ → ℂ`. -/
noncomputable def sphereSchroder (lam : ℂ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  riemannSphereSchroder sphereSchroderWeight f lam w

theorem sphereSchroder_def (lam : ℂ) (f : ℂ → ℂ) (w : ℂ) :
    sphereSchroder lam f w = riemannSphereSchroder sphereSchroderWeight f lam w := by
  rfl

/-- Identification of `sphereSchroderDomain lam` with the general Riemann-sphere domain for
`Ω = {z : ℂ | z + 1 ≠ 0}`. -/
theorem sphereSchroderDomain_eq (lam : ℂ) :
    sphereSchroderDomain lam = riemannSphereSchroderDomain {z : ℂ | z + 1 ≠ 0} lam := by
  ext w
  simp only [mem_sphereSchroderDomain_iff, mem_riemannSphereSchroderDomain_iff, mem_ofPred_eq]
  by_cases hlam : lam = 0
  · subst hlam
    refine ⟨fun ⟨hw, _⟩ ↦ ⟨hw, fun j ↦ ?_⟩,
      fun ⟨hw, _⟩ ↦ ⟨hw, fun j ↦ by simpa [zero_pow (Nat.succ_ne_zero j)] using hw⟩⟩
    rw [show -(j + 1 : ℤ) = -(((j + 1 : ℕ) : ℤ)) by push_cast; rfl, zpow_neg, zpow_natCast,
      zero_pow (Nat.succ_ne_zero j), inv_zero, zero_mul, zero_add]
    exact one_ne_zero
  · refine and_congr_right fun _ ↦ forall_congr' fun j ↦ not_congr ?_
    have hpow_ne : lam ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hlam
    rw [show lam ^ (-(j + 1 : ℤ)) = (lam ^ (j + 1))⁻¹ by
      rw [show -(j + 1 : ℤ) = -(((j + 1 : ℕ) : ℤ)) by push_cast; rfl, zpow_neg, zpow_natCast]]
    refine ⟨fun h_eq ↦ by rw [h_eq]; field_simp [hpow_ne]; ring, fun h_sum ↦ ?_⟩
    have hmul := congr_arg (fun u ↦ lam ^ (j + 1) * u) h_sum
    rw [mul_add, mul_one, mul_zero, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul] at hmul
    exact eq_neg_of_add_eq_zero_left hmul

private lemma sphereSchroderWeight_infinity_chart :
    IsOpen {z : ℂ | z + 1 ≠ 0} ∧
      DifferentiableOn ℂ sphereSchroderWeight {z : ℂ | z + 1 ≠ 0} ∧
      DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ / (1 + ζ)) (ball 0 1) ∧
      (∀ z : ℂ, z ≠ 0 → z⁻¹ ∈ ball 0 1 →
        z ∈ {u : ℂ | u + 1 ≠ 0} ∧ sphereSchroderWeight z = z⁻¹ / (1 + z⁻¹)) := by
  have h1ζ_ne : ∀ ζ ∈ ball (0 : ℂ) 1, 1 + ζ ≠ 0 := fun ζ hζ h0 ↦ by
    rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hζ
    exact lt_irrefl 1 hζ
  refine ⟨isOpen_ne.preimage (continuous_id.add continuous_const),
    (differentiableOn_id.add (differentiableOn_const 1)).inv (fun _ hz ↦ hz),
    differentiableOn_id.div ((differentiableOn_const 1).add differentiableOn_id) h1ζ_ne,
    fun z hz hzb ↦ ?_⟩
  have h1z : 1 + z⁻¹ ≠ 0 := h1ζ_ne z⁻¹ hzb
  have hz1 : z + 1 ≠ 0 := fun h0 ↦ h1z (by simp [eq_neg_of_add_eq_zero_left h0])
  exact ⟨hz1, by rw [sphereSchroderWeight_apply]; field_simp [hz, hz1, h1z]⟩

/-- The punctured pole-free domain `sphereSchroderDomain lam` is open for `0 < ‖lam‖ < 1`. -/
theorem isOpen_sphereSchroderDomain {lam : ℂ} (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1) :
    IsOpen (sphereSchroderDomain lam) := by
  obtain ⟨hΩ_open, _, _, hpq⟩ := sphereSchroderWeight_infinity_chart
  rw [sphereSchroderDomain_eq]
  exact isOpen_riemannSphereSchroderDomain hΩ_open hlam_pos hlam_lt zero_lt_one
    (fun z hz hzb ↦ (hpq z hz hzb).1)

/-- Locally uniform convergence on `sphereSchroderDomain lam ×ˢ Set.univ`, holomorphy on
`sphereSchroderDomain lam`, and the functional equation
`sphereSchroder lam f (lam * w) = f (sphereSchroder lam f w) / (w + 1)` for any entire `f : ℂ → ℂ`
and `0 < ‖lam‖ < 1`. -/
theorem sphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn
    {f : ℂ → ℂ} {lam : ℂ} (hf : Differentiable ℂ f)
    (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1) :
    TendstoLocallyUniformlyOn
      (fun n (wz : ℂ × ℂ) ↦
        omegaCompParam (riemannSphereSchroderTerm sphereSchroderWeight f lam) n wz.1 wz.2)
      (fun wz ↦ sphereSchroder lam f wz.1) atTop
      (sphereSchroderDomain lam ×ˢ Set.univ) ∧
    DifferentiableOn ℂ (sphereSchroder lam f) (sphereSchroderDomain lam) ∧
    (∀ w ∈ sphereSchroderDomain lam, w + 1 ≠ 0 →
      lam * w ∈ sphereSchroderDomain lam ∧
        sphereSchroder lam f (lam * w) = f (sphereSchroder lam f w) / (w + 1)) := by
  obtain ⟨hΩ_open, hp_diff, hq_diff, hpq⟩ := sphereSchroderWeight_infinity_chart
  obtain ⟨hloc, hdiff, hfeq⟩ :=
    riemannSphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn
      hΩ_open hp_diff hf hlam_pos hlam_lt zero_lt_one hq_diff (by simp) hpq
  rw [← sphereSchroderDomain_eq] at hloc hdiff
  refine ⟨hloc, hdiff, fun w hw hw1 ↦ ?_⟩
  rw [sphereSchroderDomain_eq] at hw ⊢
  obtain ⟨hlw_mem, hlw_eq⟩ := hfeq w hw hw1
  exact ⟨hlw_mem, by simpa [sphereSchroder_def, sphereSchroderWeight_apply, div_eq_inv_mul]
    using hlw_eq⟩


/-- Change-of-variables bridge `w ≠ 0 → sphereSchroder lam f w = almostSchroder lam f w⁻¹`
relating `sphereSchroder` near `0` to `almostSchroder` near `∞`. -/
theorem sphereSchroder_eq_almostSchroder_inv {lam w : ℂ} (hw : w ≠ 0) (f : ℂ → ℂ) :
    sphereSchroder lam f w = almostSchroder lam f w⁻¹ := by
  rw [sphereSchroder_def, riemannSphereSchroder_def, almostSchroder_def, omegaCompLimit_def,
    omegaCompLimit_def]
  congr 1; ext n; simp only [omegaCompParam_def]; congr 1; ext j z
  simp only [riemannSphereSchroderTerm_apply, sphereSchroderWeight_apply, almostSchroderTerm_apply]
  congr 1
  calc (lam ^ (-(j + 1 : ℤ)) * w + 1)⁻¹
    _ = (w * (lam ^ (-(j + 1 : ℤ)) + w⁻¹))⁻¹ := by
      congr 1; rw [mul_add, mul_inv_cancel₀ hw, mul_comm]
    _ = (lam ^ (-(j + 1 : ℤ)) + w⁻¹)⁻¹ * w⁻¹ := mul_inv_rev _ _
    _ = w⁻¹ / (lam ^ (-(j + 1 : ℤ)) + w⁻¹) := by rw [div_eq_mul_inv, mul_comm]

/-- Localized quantitative pointwise local-inverse bound: if `‖f u‖ ≤ b * ‖deriv f u‖` for
`u ∈ A` with `R ≤ ‖u‖`, `ball (sphereSchroder lam f w) r_A ⊆ A`, and `g` is a left-inverse of
`f` on `closedBall (sphereSchroder lam f w) (2 * b * ‖w‖)`, then for `w ∈ sphereSchroderDomain lam`
with `‖w‖ ≤ min (1 / 16) (r_A / (96 * b))` and `R + r_A ≤ ‖P_λ(w)‖`,
`‖g (P_λ(λ w)) - P_λ(w)‖ ≤ 2 * b * ‖w‖`. -/
theorem sphereSchroder_local_inv_sub_bound_on
    {f g : ℂ → ℂ} {b R r_A : ℝ} {A : Set ℂ} {lam w : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ u ∈ A, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1)
    (hw_dom : w ∈ sphereSchroderDomain lam)
    (hw_norm : ‖w‖ ≤ min (1 / 16) (r_A / (96 * b)))
    (hP_norm : R + r_A ≤ ‖sphereSchroder lam f w‖)
    (hP_ball : ball (sphereSchroder lam f w) r_A ⊆ A)
    (hfP : f (sphereSchroder lam f w) ≠ 0)
    (hg : ∀ z ∈ closedBall (sphereSchroder lam f w) (2 * b * ‖w‖), g (f z) = z) :
    f (g (sphereSchroder lam f (lam * w))) = sphereSchroder lam f (lam * w) ∧
      ‖g (sphereSchroder lam f (lam * w)) - sphereSchroder lam f w‖ ≤ 2 * b * ‖w‖ := by
  have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one] at hw_norm
    have h16 : (1 : ℝ) ≤ 1 / 16 := hw_norm.trans (min_le_left _ _)
    norm_num at h16
  have hfeq : sphereSchroder lam f (lam * w) = f (sphereSchroder lam f w) / (1 + w) := by
    simpa [add_comm] using ((sphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn
      hf hlam_pos hlam_lt).2.2 w hw_dom hw1).2
  rw [hfeq]
  exact local_inv_on_closedBall_sub_bound_on hf hb hrA hbound hP_norm hP_ball hfP hw_norm hg

/-- Quantitative pointwise local-inverse bound: if `‖f u‖ ≤ b * ‖deriv f u‖` for `R ≤ ‖u‖` and
`g` is a left-inverse of `f` on `closedBall (sphereSchroder lam f w) (2 * b * ‖w‖)`, then for
`w ∈ sphereSchroderDomain lam` with `‖w‖ ≤ 1 / 16` and `2 * R + 8 * b + 1 ≤ ‖P_λ(w)‖`,
`‖g (P_λ(λ w)) - P_λ(w)‖ ≤ 2 * b * ‖w‖`. -/
theorem sphereSchroder_local_inv_sub_bound
    {f g : ℂ → ℂ} {b R : ℝ} {lam w : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1)
    (hw_dom : w ∈ sphereSchroderDomain lam) (hw_norm : ‖w‖ ≤ 1 / 16)
    (hP_norm : 2 * R + 8 * b + 1 ≤ ‖sphereSchroder lam f w‖)
    (hfP : f (sphereSchroder lam f w) ≠ 0)
    (hg : ∀ z ∈ closedBall (sphereSchroder lam f w) (2 * b * ‖w‖), g (f z) = z) :
    f (g (sphereSchroder lam f (lam * w))) = sphereSchroder lam f (lam * w) ∧
      ‖g (sphereSchroder lam f (lam * w)) - sphereSchroder lam f w‖ ≤ 2 * b * ‖w‖ := by
  have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one] at hw_norm; norm_num at hw_norm
  have hfeq : sphereSchroder lam f (lam * w) = f (sphereSchroder lam f w) / (1 + w) := by
    simpa [add_comm] using ((sphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn
      hf hlam_pos hlam_lt).2.2 w hw_dom hw1).2
  rw [hfeq]
  exact local_inv_on_closedBall_sub_bound hf hb hR hbound hP_norm hfP hw_norm hg

/-- Filter asymptotic $f^{-1}(P_\lambda(\lambda w)) - P_\lambda(w) = O(w)$ along any filter `l`
approaching `0` inside `sphereSchroderDomain lam` along which `‖f (sphereSchroder lam f w)‖ → ∞`
and `g` acts locally as a left-inverse of `f`. -/
theorem sphereSchroder_local_inv_isBigO
    {f g : ℂ → ℂ} {b R : ℝ} {lam : ℂ} {l : Filter ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1)
    (hw_zero : Tendsto id l (𝓝 0))
    (hw_dom : ∀ᶠ w in l, w ∈ sphereSchroderDomain lam)
    (hfP_top : Tendsto (fun w ↦ ‖f (sphereSchroder lam f w)‖) l atTop)
    (hg : ∀ᶠ w in l, ∀ z ∈ closedBall (sphereSchroder lam f w) (2 * b * ‖w‖), g (f z) = z) :
    (fun w ↦ g (sphereSchroder lam f (lam * w)) - sphereSchroder lam f w) =O[l] id := by
  obtain ⟨M_K, hMK⟩ :=
    (isCompact_closedBall (0 : ℂ) (2 * R + 8 * b + 1)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
  have hev_small : ∀ᶠ w in l, ‖w‖ ≤ 1 / 16 := by
    filter_upwards [hw_zero.eventually (ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 16 by norm_num))]
      with w hw
    exact (show ‖w‖ < 1 / 16 by simpa [id_eq] using hw).le
  rw [isBigO_iff]; refine ⟨2 * b, ?_⟩
  filter_upwards [hw_dom, hev_small, hfP_top.eventually (Ici_mem_atTop (max M_K 0 + 1)), hg]
    with w hw_d hw_s hf_big hg_w
  have hfP_ne : f (sphereSchroder lam f w) ≠ 0 :=
    norm_ne_zero_iff.mp (lt_of_lt_of_le (by positivity) hf_big).ne'
  have hP_norm : 2 * R + 8 * b + 1 ≤ ‖sphereSchroder lam f w‖ := by
    by_contra hlt; push Not at hlt
    linarith [hMK _ (show sphereSchroder lam f w ∈ closedBall 0 (2 * R + 8 * b + 1) by
      rw [mem_closedBall, dist_zero_right]; exact hlt.le), le_max_left M_K 0]
  exact (sphereSchroder_local_inv_sub_bound hf hb hR hbound hlam_pos hlam_lt hw_d hw_s
    hP_norm hfP_ne hg_w).2

/-! ### 3. Perturbation Limit Criterion and Weighted Banach Fixed-Point Theorem -/

/-- The $n$-th inverse perturbation $v_n(w) = g^{\circ n}(P_\lambda(\lambda^n w)) - P_\lambda(w)$
measuring the deviation of backward iterates of $P_\lambda$ from a Schröder coordinate. -/
noncomputable def sphereSchroderPerturb (lam : ℂ) (f g : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  g^[n] (sphereSchroder lam f (lam ^ n * w)) - sphereSchroder lam f w

theorem sphereSchroderPerturb_def (lam : ℂ) (f g : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    sphereSchroderPerturb lam f g n w =
      g^[n] (sphereSchroder lam f (lam ^ n * w)) - sphereSchroder lam f w := by
  rfl

@[simp]
theorem sphereSchroderPerturb_zero (lam : ℂ) (f g : ℂ → ℂ) (w : ℂ) :
    sphereSchroderPerturb lam f g 0 w = 0 := by
  simp [sphereSchroderPerturb_def]

/-- One-step fixed-point recurrence
$v_{n+1}(w) = g(P_\lambda(\lambda w) + v_n(\lambda w)) - P_\lambda(w)$. -/
theorem sphereSchroderPerturb_succ (lam : ℂ) (f g : ℂ → ℂ) (n : ℕ) (w : ℂ) :
    sphereSchroderPerturb lam f g (n + 1) w =
      g (sphereSchroder lam f (lam * w) + sphereSchroderPerturb lam f g n (lam * w)) -
        sphereSchroder lam f w := by
  simp only [sphereSchroderPerturb_def, Function.iterate_succ_apply', pow_succ, mul_assoc,
    add_sub_cancel]

/-- Pointwise limit criterion: if `W` is invariant under `w ↦ lam * w`, `f` is continuous,
`sphereSchroderPerturb lam f g n` converges pointwise on `W` to `v`, and `g` cancels `f` along the
shifted approximants eventually, then `Φ(w) = P_λ(w) + v(w)` satisfies `Φ(λ w) = f(Φ(w))` on `W`. -/
theorem sphereSchroderPerturb_limit_schroder_eq
    {lam : ℂ} {f g v : ℂ → ℂ} {W : Set ℂ}
    (hf_cont : Continuous f) (hW : MapsTo (fun w ↦ lam * w) W W)
    (hv : ∀ w ∈ W, Tendsto (fun n ↦ sphereSchroderPerturb lam f g n w) atTop (𝓝 (v w)))
    (hfg : ∀ w ∈ W, ∀ᶠ n in atTop,
      f (g^[n + 1] (sphereSchroder lam f (lam ^ (n + 1) * w))) =
        g^[n] (sphereSchroder lam f (lam ^ (n + 1) * w))) :
    ∀ w ∈ W,
      sphereSchroder lam f (lam * w) + v (lam * w) =
        f (sphereSchroder lam f w + v w) := by
  intro w hw
  have h1 : Tendsto (fun n ↦ g^[n] (sphereSchroder lam f (lam ^ n * w))) atTop
      (𝓝 (sphereSchroder lam f w + v w)) := by
    simpa [sphereSchroderPerturb_def, add_sub_cancel] using
      (hv w hw).const_add (sphereSchroder lam f w)
  have h1_shift : Tendsto (fun n ↦ f (g^[n + 1] (sphereSchroder lam f (lam ^ (n + 1) * w)))) atTop
      (𝓝 (f (sphereSchroder lam f w + v w))) :=
    (hf_cont.tendsto _).comp (h1.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun n ↦ g^[n] (sphereSchroder lam f (lam ^ (n + 1) * w))) atTop
      (𝓝 (f (sphereSchroder lam f w + v w))) :=
    h1_shift.congr' (hfg w hw)
  have h3 : Tendsto (fun n ↦ g^[n] (sphereSchroder lam f (lam ^ (n + 1) * w))) atTop
      (𝓝 (sphereSchroder lam f (lam * w) + v (lam * w))) := by
    have hlw := (hv (lam * w) (hW hw)).const_add (sphereSchroder lam f (lam * w))
    refine hlw.congr fun n ↦ ?_
    simp only [sphereSchroderPerturb_def, pow_succ, mul_assoc, add_sub_cancel]
  exact tendsto_nhds_unique h3 h2

/-- Uniform-limit criterion: if `sphereSchroderPerturb lam f g n` converges uniformly on a
`lam`-invariant set `W` to `v`, `f` is continuous, and `g` cancels `f` along the shifted
approximants, then `Φ(w) = P_λ(w) + v(w)` satisfies `Φ(λ w) = f(Φ(w))` on `W`. -/
theorem sphereSchroderPerturb_tendstoUniformlyOn_schroder_eq
    {lam : ℂ} {f g v : ℂ → ℂ} {W : Set ℂ}
    (hf_cont : Continuous f) (hW : MapsTo (fun w ↦ lam * w) W W)
    (hunif : TendstoUniformlyOn (sphereSchroderPerturb lam f g) v atTop W)
    (hfg : ∀ w ∈ W, ∀ᶠ n in atTop,
      f (g^[n + 1] (sphereSchroder lam f (lam ^ (n + 1) * w))) =
        g^[n] (sphereSchroder lam f (lam ^ (n + 1) * w))) :
    ∀ w ∈ W,
      sphereSchroder lam f (lam * w) + v (lam * w) =
        f (sphereSchroder lam f w + v w) :=
  sphereSchroderPerturb_limit_schroder_eq hf_cont hW (fun _ hw ↦ hunif.tendsto_at hw) hfg

/-- Holomorphy of the $n$-th inverse perturbation `sphereSchroderPerturb lam f g n` on any
`lam`-invariant set `W ⊆ sphereSchroderDomain lam` when `g` is holomorphic on `B_dom` and the
shifted approximants remain in `B_dom`. -/
theorem sphereSchroderPerturb_differentiableOn
    {f g : ℂ → ℂ} {lam : ℂ} {W B_dom : Set ℂ}
    (hf : Differentiable ℂ f) (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1)
    (hW_dom : W ⊆ sphereSchroderDomain lam) (hW_inv : MapsTo (fun w ↦ lam * w) W W)
    (hg_diff : DifferentiableOn ℂ g B_dom)
    (h_mem : ∀ n : ℕ, ∀ w ∈ W,
      sphereSchroder lam f (lam * w) + sphereSchroderPerturb lam f g n (lam * w) ∈ B_dom) :
    ∀ n : ℕ, DifferentiableOn ℂ (sphereSchroderPerturb lam f g n) W := by
  have hP_diff : DifferentiableOn ℂ (sphereSchroder lam f) W :=
    (sphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn hf hlam_pos hlam_lt).2.1.mono
      hW_dom
  have hscale_diff : DifferentiableOn ℂ (fun w : ℂ ↦ lam * w) W :=
    ((differentiable_const lam).mul differentiable_id).differentiableOn
  intro n
  induction n with
  | zero =>
    exact (differentiableOn_const (0 : ℂ)).congr fun w _ ↦ sphereSchroderPerturb_zero lam f g w
  | succ n ih =>
    have hsum_diff : DifferentiableOn ℂ
        (fun w ↦ sphereSchroder lam f (lam * w) + sphereSchroderPerturb lam f g n (lam * w)) W :=
      (hP_diff.comp hscale_diff hW_inv).add (ih.comp hscale_diff hW_inv)
    have hcomp_diff : DifferentiableOn ℂ
        (fun w ↦ g (sphereSchroder lam f (lam * w) + sphereSchroderPerturb lam f g n (lam * w)))
        W :=
      hg_diff.comp hsum_diff (h_mem n)
    refine (hcomp_diff.sub hP_diff).congr fun w _ ↦ ?_
    rw [sphereSchroderPerturb_succ]; rfl

end Papers.arxiv_2108_13519
