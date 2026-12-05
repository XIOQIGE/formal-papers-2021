module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2107_12056.LeftExtension
public import Papers.arxiv_2107_12056.RescaledGronwall

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Subsonic Left Estimates and Continuity of Sonic Time and Flow

This module formalizes Section 4.1 (Lemma 4.3 through Proposition 4.7)
and Appendix D of `arXiv:2107.12056v1` under standard Lean axioms,
proving positivity, $\{\omega < 0\}$ invariance, uniform subsonic a priori bounds, uniform left
extension, upper semicontinuity of the sonic time $s(y_*)$, sequential left extension, and uniform
$C^0$ and $C^1$ convergence of `(lphLeftRho γ y_star, lphLeftOmega γ y_star)` across
$y_* \in [y_f(\gamma), y_F(\gamma)]$.

## Main declarations

- `lphLeftRho_pos`, `lphLeft_trivial_invariance`, `exists_lphLeft_apriori_bounds`,
  `exists_lphLeft_extension`, `no_uniform_subsonic_at_pos_sonicTime`: density positivity
  (`\label{L:RHOPOSITIVE}`), $\{\omega < 0\}$ invariance (`\label{lemma:trivialinvariance}`),
  uniform a priori bounds (`\label{lemma:apriori}`), and uniform left extension
  (`\label{lemma:extension}`).
- `exists_sonicTime_lt_add`, `sonicTime_upperSemicontinuous`, `limsup_sonicTime_le`,
  `sonicTime_seq_lt_sub_tau`, `exists_lphLeft_uniform_convergence`,
  `exists_lphLeft_uniform_C1_convergence`, `witness_sonicContinuity`: upper semicontinuity of
  $s(y_*)$, sequential left extension, uniform $C^0$/$C^1$ convergence (`\label{prop:sonictime}`,
  `\label{app:continuity}`), and concrete witness at $\gamma = 7/6$.

## Source correspondence

Corresponds to Section 4.1 (Lemmas 4.3–4.6 and Proposition 4.7) and
Appendix D of `arXiv:2107.12056v1`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2107_12056

/-! ### 1. Section 4.1 Positivity, Invariance, A Priori Bounds, and Left Extension -/

section LeftEstimates

private lemma epRHS_abs_le_of_bounds {γ y_lo y_hi M η y ρ ω : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy_lo : 0 < y_lo) (hη : 0 < η)
    (hy : y ∈ Set.Icc y_lo y_hi) (hρ_pos : 0 < ρ) (hρ : ρ ≤ M) (hω : |ω| ≤ M)
    (hG : η ≤ epG γ y ρ ω) :
    let H_max : ℝ := 2 * M ^ 2 + |γ - 1| * M + |γ - 1| * |2 - γ| + 4 * π / (4 - 3 * γ) * M ^ 2
    let L : ℝ := y_hi * M * H_max / η + (4 + 3 * M) / y_lo + 1
    ‖epRhoRHS γ y ρ ω‖ ≤ L ∧ ‖epOmegaRHS γ y ρ ω‖ ≤ L := by
  intro H_max L
  have hy_pos : 0 < y := hy_lo.trans_le hy.1
  have hyhi_pos : 0 < y_hi := hy_pos.trans_le hy.2
  have hM_nn : 0 ≤ M := (abs_nonneg ω).trans hω
  have h43 : 0 < 4 - 3 * γ := by linarith
  have h4pi : 0 < 4 * π / (4 - 3 * γ) := by positivity
  have hH_nn : 0 ≤ H_max := by positivity
  have hH : |epH γ ρ ω| ≤ H_max := by
    rw [epH_def]
    have h1 : |2 * ω ^ 2| ≤ 2 * M ^ 2 := by
      rw [abs_mul, abs_of_pos two_pos, abs_sq]; nlinarith [sq_abs ω, abs_nonneg ω]
    have h2 : |(γ - 1) * ω| ≤ |γ - 1| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    have h3 : |(γ - 1) * (2 - γ)| ≤ |γ - 1| * |2 - γ| := (abs_mul _ _).le
    have h4 : |4 * π / (4 - 3 * γ) * ρ * ω| ≤ 4 * π / (4 - 3 * γ) * M ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos h4pi, abs_of_pos hρ_pos, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hρ hω (abs_nonneg ω) hM_nn) h4pi.le).trans_eq
        (by ring)
    have ht1 := abs_sub (2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ))
      (4 * π / (4 - 3 * γ) * ρ * ω)
    have ht2 := abs_add_le (2 * ω ^ 2 + (γ - 1) * ω) ((γ - 1) * (2 - γ))
    have ht3 := abs_add_le (2 * ω ^ 2) ((γ - 1) * ω)
    dsimp [H_max]; linarith
  have hF1 : |epRhoRHS γ y ρ ω| ≤ y_hi * M * H_max / η := by
    rw [epRhoRHS_def, abs_div, abs_mul, abs_mul, abs_of_pos hy_pos, abs_of_pos hρ_pos,
      abs_of_pos (hη.trans_le hG)]
    exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul hy.2 hρ hρ_pos.le hyhi_pos.le)
      hH (abs_nonneg _) (mul_nonneg hyhi_pos.le hM_nn)) hη hG
  have hF2a : |(4 - 3 * γ - 3 * ω) / y| ≤ (4 + 3 * M) / y_lo := by
    rw [abs_div, abs_of_pos hy_pos]
    have h4 : |4 - 3 * γ| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3 : |3 * ω| ≤ 3 * M := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    exact div_le_div₀ (by positivity)
      ((abs_sub (4 - 3 * γ) (3 * ω)).trans (add_le_add h4 h3)) hy_lo hy.1
  have hF2b : |y * ω * epH γ ρ ω / epG γ y ρ ω| ≤ y_hi * M * H_max / η := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hy_pos, abs_of_pos (hη.trans_le hG)]
    exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul hy.2 hω (abs_nonneg ω) hyhi_pos.le)
      hH (abs_nonneg _) (mul_nonneg hyhi_pos.le hM_nn)) hη hG
  have hF2 : |epOmegaRHS γ y ρ ω| ≤ y_hi * M * H_max / η + (4 + 3 * M) / y_lo := by
    rw [epOmegaRHS_def]; exact (abs_sub _ _).trans ((add_le_add hF2a hF2b).trans_eq (add_comm _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hnn : 0 ≤ (4 + 3 * M) / y_lo := by positivity
  exact ⟨hF1.trans (by dsimp [L]; linarith), hF2.trans (by dsimp [L]; linarith)⟩

private lemma sol_lipschitzOn_of_bounds {γ L : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hS_conv : Convex ℝ S)
    (hder : ∀ y ∈ S, ‖epRhoRHS γ y (ρ y) (ω y)‖ ≤ L ∧ ‖epOmegaRHS γ y (ρ y) (ω y)‖ ≤ L) :
    ∀ x ∈ S, ∀ y ∈ S, |ρ x - ρ y| ≤ L * |x - y| ∧ |ω x - ω y| ≤ L * |x - y| := by
  intro x hx y hy
  have hIcc : Set.Icc (min x y) (max x y) ⊆ S :=
    hS_conv.ordConnected.out (by rcases min_choice x y with h | h <;> rw [h]; exacts [hx, hy])
      (by rcases max_choice x y with h | h <;> rw [h]; exacts [hx, hy])
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hsol.2.2 t (hIcc ht)).2.2.2.1.mono hIcc)
    (fun t ht ↦ (hder t (hIcc ht)).1) (convex_Icc _ _)
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hsol.2.2 t (hIcc ht)).2.2.2.2.mono hIcc)
    (fun t ht ↦ (hder t (hIcc ht)).2) (convex_Icc _ _)
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  simpa only [Real.norm_eq_abs] using And.intro h1 h2

/-- Positivity of density along the maximal left LPH extension on $(s(y_*), y_*]$
(`\label{L:RHOPOSITIVE}`). -/
theorem lphLeftRho_pos {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioc (sonicTime γ y_star) y_star) :
    0 < lphLeftRho γ y_star y :=
  (isClearedEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star).2.2 y hy |>.1

/-- Left invariance of $\{\omega < 0\}$ and density monotonicity along `lphLeft`
(`\label{lemma:trivialinvariance}`): if $\omega(y_0; y_*) = 0$ at $y_0 \in (s(y_*), y_*)$, then
$\omega(y; y_*) < 0$ and $\rho(y; y_*) < \rho(y_0; y_*)$ for all $y \in (s(y_*), y_0)$. -/
theorem lphLeft_trivial_invariance {γ y_star y₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy₀ : y₀ ∈ Set.Ioo (sonicTime γ y_star) y_star)
    (hω₀ : lphLeftOmega γ y_star y₀ = 0) :
    ∀ y ∈ Set.Ioo (sonicTime γ y_star) y₀,
      lphLeftOmega γ y_star y < 0 ∧ lphLeftRho γ y_star y < lphLeftRho γ y_star y₀ :=
  subsonic_omega_neg_and_rho_lt_of_omega_zero hγ1 hγ2 (sonicTime_nonneg hγ1 hγ2 hy_star) hy₀
    (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star) (isSubsonicOn_lphLeft hγ1 hγ2 hy_star) hω₀

/-- Uniform subsonic a priori bounds on `(lphLeftRho γ y_star, lphLeftOmega γ y_star)`
(`\label{lemma:apriori}`). -/
theorem exists_lphLeft_apriori_bounds {γ α : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hα : (4 - 3 * γ) / (γ - 1) < α) :
    ∃ C > 0, ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      ∀ y ∈ Set.Ioo (sonicTime γ y_star) y_star,
        lphLeftRho γ y_star y < C / y ^ (3 + α) ∧
        |lphLeftOmega γ y_star y| ≤
          Real.sqrt γ * C ^ ((γ - 1) / 2) / y ^ (1 + (3 + α) * (γ - 1) / 2) := by
  obtain ⟨C, hC, hap⟩ := exists_subsonic_apriori_bounds hγ1 hγ2 hα
  exact ⟨C, hC, fun y_star hy_star y hy ↦
    hap y_star hy_star (sonicTime γ y_star)
      ⟨sonicTime_nonneg hγ1 hγ2 hy_star, sonicTime_lt_self hγ1 hγ2 hy_star⟩
      (lphLeftRho γ y_star) (lphLeftOmega γ y_star)
      (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star) (isSubsonicOn_lphLeft hγ1 hγ2 hy_star)
      (continuousOn_lphLeftRho_Ioc hγ1 hγ2 hy_star)
      (continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_star)
      (lphLeftRho_self hγ1 hγ2) (lphLeftOmega_self hγ1 hγ2) y hy⟩

/-- Uniform left subsonic extension for `(lphLeftRho, lphLeftOmega)` (`\label{lemma:extension}`):
given $y_0 > 0$ and $\eta > 0$, there exist $\tau \in (0, y_0)$, $C_\eta > 0$, and $M > 0$
depending only on $\gamma, y_0, \eta$ such that whenever $y_* \in [y_f(\gamma), y_F(\gamma)]$,
$y_0 \in (s(y_*), y_*)$, and $G(y_0, \rho(y_0; y_*), \omega(y_0; y_*)) \ge \eta$, we have
$s(y_*) < y_0 - \tau$ and $C_\eta \le \rho \le M$, $|\omega| \le M$, $G \ge \eta / 2$ on
$[y_0 - \tau, y_0]$. -/
theorem exists_lphLeft_extension {γ y₀ η : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy₀ : 0 < y₀) (hη : 0 < η) :
    ∃ τ ∈ Set.Ioo 0 y₀, ∃ C_η > 0, ∃ M > 0,
      ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
        y₀ ∈ Set.Ioo (sonicTime γ y_star) y_star →
        η ≤ epG γ y₀ (lphLeftRho γ y_star y₀) (lphLeftOmega γ y_star y₀) →
        sonicTime γ y_star < y₀ - τ ∧
        ∀ y ∈ Set.Icc (y₀ - τ) y₀,
          C_η ≤ lphLeftRho γ y_star y ∧ lphLeftRho γ y_star y ≤ M ∧
          |lphLeftOmega γ y_star y| ≤ M ∧
          η / 2 ≤ epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) := by
  obtain ⟨τ₀, hτ₀, C_η, hC_η, M, hM, hext⟩ := exists_subsonic_left_extension hγ1 hγ2 hy₀ hη
  refine ⟨τ₀ / 2, ⟨by linarith [hτ₀.1], by linarith [hτ₀.2]⟩, C_η, hC_η, M, hM, ?_⟩
  intro y_star hy_star hy₀_mem hG₀
  let b := (y₀ + y_star) / 2
  have hb_mem : b ∈ Set.Ioo y₀ y_star :=
    ⟨by dsimp [b]; linarith [hy₀_mem.2], by dsimp [b]; linarith [hy₀_mem.2]⟩
  obtain ⟨ρ_ext, ω_ext, hρ_ext, hω_ext, hsol_ext, hbds⟩ := hext y_star hy_star
    (sonicTime γ y_star) ⟨sonicTime_nonneg hγ1 hγ2 hy_star, hy₀_mem.1⟩ b hb_mem
    (lphLeftRho γ y_star) (lphLeftOmega γ y_star)
    (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star) (isSubsonicOn_lphLeft hγ1 hγ2 hy_star)
    (continuousOn_lphLeftRho_Ioc hγ1 hγ2 hy_star) (continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_star)
    (lphLeftRho_self hγ1 hγ2) (lphLeftOmega_self hγ1 hγ2) hG₀
  let ρ_gl : ℝ → ℝ := fun y ↦ if y ≤ y₀ then ρ_ext y else lphLeftRho γ y_star y
  let ω_gl : ℝ → ℝ := fun y ↦ if y ≤ y₀ then ω_ext y else lphLeftOmega γ y_star y
  have hsub_ext : IsSubsonicOn γ (Set.Ioo (y₀ - τ₀) y_star) ρ_gl ω_gl := fun y hy ↦ by
    dsimp [ρ_gl, ω_gl]; split_ifs with hya
    · exact (half_pos hη).trans_le (hbds y ⟨hy.1.le, hya⟩).2.2.2
    · exact isSubsonicOn_lphLeft hγ1 hγ2 hy_star y ⟨hy₀_mem.1.trans (not_le.mp hya), hy.2⟩
  have hgl_Ico := glue_isEulerPoissonSolOn_Ico (a := y₀ - τ₀) (y₀ := y₀) (y_star := y_star)
    (by linarith [hτ₀.1]) hy₀_mem.2
    (isEulerPoissonSolOn_mono_sub hsol_ext fun _ hy ↦ ⟨hy.1, hy.2.trans hb_mem.1.le⟩)
    (isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star)
      fun _ hy ↦ ⟨hy₀_mem.1.trans_le hy.1, hy.2⟩)
    (hρ_ext ⟨le_rfl, hb_mem.1.le⟩) (hω_ext ⟨le_rfl, hb_mem.1.le⟩)
  have hν := lphNu_pos hγ1 hγ2
  let c := max y₀ (y_star - 2 * lphNu γ)
  have hloc_c1 : Set.EqOn ρ_gl (lphLocalRho γ y_star) (Set.Ioo c y_star) := fun y hy ↦ by
    dsimp [ρ_gl]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd ((le_max_left y₀ _).trans_lt hy.1) (not_lt_of_ge h),
      (eqOn_lphLeft_lphLocal γ y_star).1
        ⟨(le_max_right y₀ _).trans_lt hy.1, hy.2.trans (by linarith)⟩]
  have hloc_c2 : Set.EqOn ω_gl (lphLocalOmega γ y_star) (Set.Ioo c y_star) := fun y hy ↦ by
    dsimp [ω_gl]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd ((le_max_left y₀ _).trans_lt hy.1) (not_lt_of_ge h),
      (eqOn_lphLeft_lphLocal γ y_star).2
        ⟨(le_max_right y₀ _).trans_lt hy.1, hy.2.trans (by linarith)⟩]
  obtain ⟨hs_le, heq1, heq2⟩ := sonicTime_le_and_eqOn_lphLeft_of_isSubsonicOn hγ1 hγ2 hy_star
    (sub_nonneg.mpr hτ₀.2.le) (by linarith [hτ₀.1, hy₀_mem.2]) (max_lt hy₀_mem.2 (by linarith))
    (isEulerPoissonSolOn_mono_sub hgl_Ico fun _ hy ↦ ⟨hy.1.le, hy.2⟩) hsub_ext hloc_c1 hloc_c2
  refine ⟨hs_le.trans_lt (by linarith [hτ₀.1]), fun y hy ↦ ?_⟩
  have hy_sub : y ∈ Set.Ioo (y₀ - τ₀) y_star :=
    ⟨by linarith [hτ₀.1, hy.1], hy.2.trans_lt hy₀_mem.2⟩
  rw [(heq1 hy_sub).symm.trans (ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h),
    (heq2 hy_sub).symm.trans (ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h)]
  exact hbds y ⟨by linarith [hτ₀.1, hy.1], hy.2⟩

private lemma continuous_epG_of_gt {γ : ℝ} (hγ1 : 1 < γ) :
    Continuous (fun z : ℝ × ℝ × ℝ ↦ epG γ z.1 z.2.1 z.2.2) :=
  ((continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp
    (continuous_fst.comp continuous_snd))).sub ((continuous_fst.pow 2).mul
    ((continuous_snd.comp continuous_snd).pow 2))).congr fun z ↦ (epG_def γ z.1 z.2.1 z.2.2).symm

private lemma hasDerivWithinAt_right_limit_comp {f f_rhs : ℝ → ℝ} {s₀ b : ℝ}
    (hs_lt : s₀ < b) (hcont : ContinuousOn f (Set.Icc s₀ b))
    (hlim : Tendsto f_rhs (𝓝[>] s₀) (𝓝 (f_rhs s₀)))
    (hd : ∀ t ∈ Set.Ioo s₀ b, HasDerivAt f (f_rhs t) t) :
    HasDerivWithinAt f (f_rhs s₀) (Set.Icc s₀ b) s₀ := by
  have hnhds_eq : 𝓝[Set.Icc s₀ b \ {s₀}] s₀ = 𝓝[>] s₀ := by
    rw [show Set.Icc s₀ b \ {s₀} = Set.Ioc s₀ b by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun ⟨hx, hne⟩ ↦ ⟨lt_of_le_of_ne hx.1 (Ne.symm hne), hx.2⟩,
        fun hx ↦ ⟨⟨hx.1.le, hx.2⟩, hx.1.ne'⟩⟩]
    exact nhdsWithin_Ioc_eq_nhdsGT hs_lt
  rw [hasDerivWithinAt_iff_tendsto_slope, hnhds_eq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, _, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hlim (Metric.ball_mem_nhds _ hε))
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi s₀)
    (Iio_mem_nhds (lt_min (by linarith : s₀ < s₀ + δ₁) hs_lt))] with y hy
  have hy_lt : y < b := hy.2.trans_le (min_le_right _ _)
  obtain ⟨t, ht_Ioo, ht_eq⟩ := exists_hasDerivAt_eq_slope f f_rhs hy.1
    (hcont.mono fun _ ht ↦ ⟨ht.1, ht.2.trans hy_lt.le⟩)
    fun z hz ↦ hd z ⟨hz.1, hz.2.trans hy_lt⟩
  rw [Real.dist_eq, slope_def_field, ← ht_eq]
  have hb := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_Ioo.1)]
    linarith [ht_Ioo.2, hy.2.trans_le (min_le_left _ _)], ht_Ioo.1⟩
  simpa [Real.dist_eq] using hb

private lemma hasDerivWithinAt_right_limit_sol {γ s₀ b ρ_s ω_s : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hs_pos : 0 < s₀) (hs_lt : s₀ < b)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioc s₀ b) ρ ω)
    (hρ_lim : Tendsto ρ (𝓝[>] s₀) (𝓝 ρ_s)) (hω_lim : Tendsto ω (𝓝[>] s₀) (𝓝 ω_s))
    (hρ_s : 0 < ρ_s) (hG_s : epG γ s₀ ρ_s ω_s ≠ 0) :
    let ρ_bar := fun y ↦ if y ≤ s₀ then ρ_s else ρ y
    let ω_bar := fun y ↦ if y ≤ s₀ then ω_s else ω y
    IsEulerPoissonSolOn γ (Set.Icc s₀ b) ρ_bar ω_bar := by
  intro ρ_bar ω_bar
  have hρ_on : Set.EqOn ρ_bar ρ (Set.Ioc s₀ b) := fun _ hy ↦
    ite_eq_right_iff.mpr fun h ↦ absurd hy.1 (not_lt_of_ge h)
  have hω_on : Set.EqOn ω_bar ω (Set.Ioc s₀ b) := fun _ hy ↦
    ite_eq_right_iff.mpr fun h ↦ absurd hy.1 (not_lt_of_ge h)
  have hev_ρ : ρ_bar =ᶠ[𝓝[>] s₀] ρ := eventually_nhdsWithin_iff.mpr
    (Filter.Eventually.of_forall fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt_of_ge h))
  have hev_ω : ω_bar =ᶠ[𝓝[>] s₀] ω := eventually_nhdsWithin_iff.mpr
    (Filter.Eventually.of_forall fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt_of_ge h))
  have hρ_bar_s : ρ_bar s₀ = ρ_s := ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
  have hω_bar_s : ω_bar s₀ = ω_s := ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
  have hpt_lim : Tendsto (fun t ↦ (t, ρ_bar t, ω_bar t)) (𝓝[>] s₀) (𝓝 (s₀, ρ_s, ω_s)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      ((hρ_lim.congr' hev_ρ.symm).prodMk_nhds (hω_lim.congr' hev_ω.symm))
  have hcont_at :
      ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ epRhoRHS γ z.1 z.2.1 z.2.2) (s₀, ρ_s, ω_s) ∧
      ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ epOmegaRHS γ z.1 z.2.1 z.2.2) (s₀, ρ_s, ω_s) := by
    have hG_at := (continuous_epG_of_gt hγ1).continuousAt (x := (s₀, ρ_s, ω_s))
    have hr := (continuous_fst.comp continuous_snd).continuousAt (x := (s₀, ρ_s, ω_s))
    have hw := (continuous_snd.comp continuous_snd).continuousAt (x := (s₀, ρ_s, ω_s))
    have hH_at : ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ epH γ z.2.1 z.2.2) (s₀, ρ_s, ω_s) :=
      ((((continuousAt_const.mul (hw.pow 2)).add (continuousAt_const.mul hw)).add
        continuousAt_const).sub ((continuousAt_const.mul hr).mul hw)).congr
        (Filter.Eventually.of_forall fun z ↦ (epH_def γ z.2.1 z.2.2).symm)
    refine ⟨(((continuousAt_fst.mul hr).mul hH_at).div hG_at hG_s).congr
        (Filter.Eventually.of_forall fun z ↦ (epRhoRHS_def γ z.1 z.2.1 z.2.2).symm),
      ((((continuousAt_const.sub (continuousAt_const.mul hw)).div continuousAt_fst hs_pos.ne').sub
        (((continuousAt_fst.mul hw).mul hH_at).div hG_at hG_s)).congr
        (Filter.Eventually.of_forall fun z ↦ (epOmegaRHS_def γ z.1 z.2.1 z.2.2).symm))⟩
  have hbar_c : ContinuousOn ρ_bar (Set.Icc s₀ b) ∧ ContinuousOn ω_bar (Set.Icc s₀ b) := by
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩ <;>
    · rcases eq_or_lt_of_le hy.1 with rfl | hlt
      · first
        | exact (continuousWithinAt_Ioi_iff_Ici.mp
            ((hρ_lim.congr' hev_ρ.symm).trans (by rw [hρ_bar_s]))).mono fun _ hz ↦ hz.1
        | exact (continuousWithinAt_Ioi_iff_Ici.mp
            ((hω_lim.congr' hev_ω.symm).trans (by rw [hω_bar_s]))).mono fun _ hz ↦ hz.1
      · have hnhds : Set.Ioc s₀ b ∈ 𝓝[Set.Icc s₀ b] y := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Set.Ioi s₀, Ioi_mem_nhds hlt, fun _ ht ↦ ⟨ht.1, ht.2.2⟩⟩
        first
        | exact ((hsol.1.continuousOn y ⟨hlt, hy.2⟩).congr hρ_on
            (hρ_on ⟨hlt, hy.2⟩)).mono_of_mem_nhdsWithin hnhds
        | exact ((hsol.2.1.continuousOn y ⟨hlt, hy.2⟩).congr hω_on
            (hω_on ⟨hlt, hy.2⟩)).mono_of_mem_nhdsWithin hnhds
  have hd_in : ∀ t ∈ Set.Ioo s₀ b,
      HasDerivAt ρ_bar (epRhoRHS γ t (ρ_bar t) (ω_bar t)) t ∧
      HasDerivAt ω_bar (epOmegaRHS γ t (ρ_bar t) (ω_bar t)) t := fun t ht ↦ by
    have ht_nhds : Set.Ioc s₀ b ∈ 𝓝 t :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ hz ↦ ⟨hz.1, hz.2.le⟩
    have hd_lph := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol ht_nhds
    rw [← hρ_on ⟨ht.1, ht.2.le⟩, ← hω_on ⟨ht.1, ht.2.le⟩] at hd_lph
    exact ⟨hd_lph.1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem ht_nhds fun _ hz ↦ hρ_on hz),
      hd_lph.2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem ht_nhds fun _ hz ↦ hω_on hz)⟩
  have hhd_s₀ :
      HasDerivWithinAt ρ_bar (epRhoRHS γ s₀ ρ_s ω_s) (Set.Icc s₀ b) s₀ ∧
      HasDerivWithinAt ω_bar (epOmegaRHS γ s₀ ρ_s ω_s) (Set.Icc s₀ b) s₀ :=
    ⟨(hasDerivWithinAt_right_limit_comp hs_lt hbar_c.1
        (by rw [hρ_bar_s, hω_bar_s]; exact hcont_at.1.tendsto.comp hpt_lim)
        fun t ht ↦ (hd_in t ht).1).congr_deriv (by rw [hρ_bar_s, hω_bar_s]),
      (hasDerivWithinAt_right_limit_comp hs_lt hbar_c.2
        (by rw [hρ_bar_s, hω_bar_s]; exact hcont_at.2.tendsto.comp hpt_lim)
        fun t ht ↦ (hd_in t ht).2).congr_deriv (by rw [hρ_bar_s, hω_bar_s])⟩
  refine isEulerPoissonSolOn_of_pt_hasDerivWithinAt (uniqueDiffOn_Icc hs_lt) fun y hy ↦ ?_
  rcases eq_or_lt_of_le hy.1 with rfl | hlt
  · rw [hρ_bar_s, hω_bar_s]; exact ⟨hs_pos.ne', hρ_s, hG_s, hhd_s₀.1, hhd_s₀.2⟩
  · have hy_Ioc : y ∈ Set.Ioc s₀ b := ⟨hlt, hy.2⟩
    rcases hsol.2.2 y hy_Ioc with ⟨hy0, hρp, hG0, hdρ, hdω⟩
    rw [← hρ_on hy_Ioc] at hρp hG0 hdρ hdω; rw [← hω_on hy_Ioc] at hG0 hdρ hdω
    have hmem : Set.Ioc s₀ b ∈ 𝓝[Set.Icc s₀ b] y := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Ioi s₀, Ioi_mem_nhds hlt, fun _ ht ↦ ⟨ht.1, ht.2.2⟩⟩
    exact ⟨hy0, hρp, hG0, (hdρ.congr hρ_on (hρ_on hy_Ioc)).mono_of_mem_nhdsWithin hmem,
      (hdω.congr hω_on (hω_on hy_Ioc)).mono_of_mem_nhdsWithin hmem⟩

private lemma cauchy_nhdsGT_of_lipschitz {s₀ b L : ℝ} {f : ℝ → ℝ}
    (hs_lt : s₀ < b) (hL : 0 < L)
    (hlip : ∀ x ∈ Set.Ioc s₀ b, ∀ y ∈ Set.Ioc s₀ b, |f x - f y| ≤ L * |x - y|) :
    Cauchy (Filter.map f (𝓝[>] s₀)) := by
  rw [Metric.cauchy_iff]
  refine ⟨Filter.NeBot.map inferInstance _, fun ε hε ↦ ?_⟩
  obtain ⟨δc, hδc, hδ_eps, hδ_le⟩ : ∃ δc > 0, δc ≤ ε / (3 * L) ∧ δc ≤ b - s₀ :=
    ⟨min (ε / (3 * L)) (b - s₀), lt_min (div_pos hε (by positivity)) (sub_pos.mpr hs_lt),
      min_le_left _ _, min_le_right _ _⟩
  refine ⟨f '' Set.Ioo s₀ (s₀ + δc), Filter.mem_map.mpr ?_, ?_⟩
  · exact Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi s₀)
      (Iio_mem_nhds (lt_add_of_pos_right s₀ hδc)))
      (Set.subset_preimage_image f (Set.Ioo s₀ (s₀ + δc)))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy_lt : |x - y| < ε / (3 * L) :=
      (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩).trans_le hδ_eps
    rw [Real.dist_eq]
    calc |f x - f y|
        ≤ L * |x - y| := hlip x ⟨hx.1, hx.2.le.trans (by linarith)⟩
          y ⟨hy.1, hy.2.le.trans (by linarith)⟩
      _ < L * (ε / (3 * L)) := mul_lt_mul_of_pos_left hxy_lt hL
      _ = ε / 3 := by field_simp [hL.ne']
      _ < ε := div_lt_self hε (by norm_num)

private lemma no_uniform_subsonic_of_bounds_at_pos_sonicTime {γ y_star b η M : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hs_pos : 0 < sonicTime γ y_star) (hs_lt_b : sonicTime γ y_star < b) (hb_lt : b < y_star)
    (hη : 0 < η) (hM : 0 < M)
    (hbds_Ioc : ∀ y ∈ Set.Ioc (sonicTime γ y_star) b,
      1 / M ≤ lphLeftRho γ y_star y ∧ lphLeftRho γ y_star y ≤ M ∧
      |lphLeftOmega γ y_star y| ≤ M ∧
      η ≤ epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y)) : False := by
  let s₀ := sonicTime γ y_star
  have hs₀_pos : 0 < s₀ := hs_pos
  have hb_pos : 0 < b := hs_pos.trans hs_lt_b
  let H_max : ℝ := 2 * M ^ 2 + |γ - 1| * M + |γ - 1| * |2 - γ| + 4 * π / (4 - 3 * γ) * M ^ 2
  let L_bd : ℝ := b * M * H_max / η + (4 + 3 * M) / s₀ + 1
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hH_nn : 0 ≤ H_max := by positivity
  have hL_pos : 0 < L_bd := by positivity
  have hsol_Ioc := isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star)
    (show Set.Ioc s₀ b ⊆ Set.Ioo s₀ y_star from fun _ hy ↦ ⟨hy.1, hy.2.trans_lt hb_lt⟩)
  have hlip := sol_lipschitzOn_of_bounds hsol_Ioc (convex_Ioc s₀ b) fun y hy ↦ by
    obtain ⟨hρ_lo, hρ_le, hω_le, hG⟩ := hbds_Ioc y hy
    exact epRHS_abs_le_of_bounds hγ1 hγ2 hs_pos hη ⟨hy.1.le, hy.2⟩
      (lt_of_lt_of_le (by positivity) hρ_lo) hρ_le hω_le hG
  obtain ⟨ρ_s, hρ_lim⟩ := cauchy_map_iff_exists_tendsto.mp
    (cauchy_nhdsGT_of_lipschitz hs_lt_b hL_pos fun x hx y hy ↦ (hlip x hx y hy).1)
  obtain ⟨ω_s, hω_lim⟩ := cauchy_map_iff_exists_tendsto.mp
    (cauchy_nhdsGT_of_lipschitz hs_lt_b hL_pos fun x hx y hy ↦ (hlip x hx y hy).2)
  have hev_Ioc : ∀ᶠ y in 𝓝[>] s₀, y ∈ Set.Ioc s₀ b :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi s₀) (Iio_mem_nhds hs_lt_b))
      fun _ hy ↦ ⟨hy.1, hy.2.le⟩
  have hρ_s_low : 1 / M ≤ ρ_s := isClosed_Ici.mem_of_tendsto hρ_lim
    (hev_Ioc.mono fun y hy ↦ (hbds_Ioc y hy).1)
  have hρ_s_hi : ρ_s ≤ M := isClosed_Iic.mem_of_tendsto hρ_lim
    (hev_Ioc.mono fun y hy ↦ (hbds_Ioc y hy).2.1)
  have hω_s_abs : |ω_s| ≤ M := isClosed_Iic.mem_of_tendsto hω_lim.abs
    (hev_Ioc.mono fun y hy ↦ (hbds_Ioc y hy).2.2.1)
  have hρ_s_pos : 0 < ρ_s := lt_of_lt_of_le (by positivity) hρ_s_low
  have hG_s : η ≤ epG γ s₀ ρ_s ω_s := isClosed_Ici.mem_of_tendsto
    ((continuous_epG_of_gt hγ1).continuousAt.tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hρ_lim.prodMk_nhds hω_lim)))
    (hev_Ioc.mono fun y hy ↦ (hbds_Ioc y hy).2.2.2)
  obtain ⟨δ_p, hδ_p, hpic⟩ := exists_picard_step_nonSonic γ hs_pos (M := 2 * M) (by positivity) hη
  obtain ⟨ρ_loc, ω_loc, hsol_loc, hρ_loc, hω_loc, _, _, hloc_bds, _⟩ :=
    hpic ρ_s ω_s ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hρ_s_low)
      (by rw [abs_of_pos hρ_s_pos]; linarith) (hG_s.trans (le_abs_self _))
  let y₀ := min (s₀ + δ_p) b
  have hs_lt_y₀ : s₀ < y₀ := lt_min (by linarith [hδ_p.1]) hs_lt_b
  have hy₀_lt_ys : y₀ < y_star := (min_le_right _ _).trans_lt hb_lt
  have hsol_bar := hasDerivWithinAt_right_limit_sol hγ1 hs_pos hs_lt_b hsol_Ioc
    hρ_lim hω_lim hρ_s_pos (lt_of_lt_of_le hη hG_s).ne'
  have heq_loc_bar := eqOn_of_isEulerPoissonSolOn_Icc ⟨le_rfl, hs_lt_y₀.le⟩
    (isEulerPoissonSolOn_mono_sub hsol_loc
      fun _ hy ↦ ⟨by linarith [hy.1, hδ_p.1], hy.2.trans (min_le_left _ _)⟩)
    (isEulerPoissonSolOn_mono_sub hsol_bar fun _ hy ↦ ⟨hy.1, hy.2.trans (min_le_right _ _)⟩)
    (hρ_loc.trans (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h).symm)
    (hω_loc.trans (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h).symm)
  have hloc_eq_1 : ∀ y ∈ Set.Ioc s₀ y₀, ρ_loc y = lphLeftRho γ y_star y := fun y hy ↦
    (heq_loc_bar.1 ⟨hy.1.le, hy.2⟩).trans
      (ite_eq_right_iff.mpr fun h ↦ absurd hy.1 (not_lt_of_ge h))
  have hloc_eq_2 : ∀ y ∈ Set.Ioc s₀ y₀, ω_loc y = lphLeftOmega γ y_star y := fun y hy ↦
    (heq_loc_bar.2 ⟨hy.1.le, hy.2⟩).trans
      (ite_eq_right_iff.mpr fun h ↦ absurd hy.1 (not_lt_of_ge h))
  have hν := lphNu_pos hγ1 hγ2
  have hgl_ext := glue_isEulerPoissonSolOn_Ico (a := s₀ - δ_p) (y₀ := y₀) (y_star := y_star)
    (by linarith [hs_lt_y₀, hδ_p.1]) hy₀_lt_ys
    (isEulerPoissonSolOn_mono_sub hsol_loc
      fun _ hy ↦ ⟨by linarith [hy.1, hδ_p.1], hy.2.trans (min_le_left _ _)⟩)
    (isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star)
      fun _ hy ↦ ⟨hs_lt_y₀.trans_le hy.1, hy.2⟩)
    (hloc_eq_1 y₀ ⟨hs_lt_y₀, le_rfl⟩) (hloc_eq_2 y₀ ⟨hs_lt_y₀, le_rfl⟩)
  have hsub_ext : IsSubsonicOn γ (Set.Ico (s₀ - δ_p) y_star)
      (fun y ↦ if y ≤ y₀ then ρ_loc y else lphLeftRho γ y_star y)
      (fun y ↦ if y ≤ y₀ then ω_loc y else lphLeftOmega γ y_star y) := fun y hy ↦ by
    dsimp only; split_ifs with hya
    · exact (div_pos hη (by norm_num)).trans_le
        ((hloc_bds y ⟨hy.1, hya.trans (min_le_left _ _)⟩).2.2.2.1 hG_s)
    · exact isSubsonicOn_lphLeft hγ1 hγ2 hy_star y ⟨hs_lt_y₀.trans (not_le.mp hya), hy.2⟩
  have hmax_eq : max (s₀ - δ_p) (y_star - 2 * lphNu γ) = y_star - 2 * lphNu γ :=
    max_eq_right (by linarith [sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_star, hδ_p.1])
  have hmem_ext : s₀ - δ_p ∈ sonicTimeSet γ y_star := by
    refine ⟨⟨by linarith [hδ_p.2], by linarith [hδ_p.1, sonicTime_lt_self hγ1 hγ2 hy_star]⟩,
      _, _, hgl_ext, hsub_ext, ?_, ?_⟩ <;>
    · intro y hy; rw [hmax_eq] at hy
      have hy_s₀ : s₀ < y := (sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_star).trans_lt hy.1
      have hy_loc : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
        ⟨hy.1, hy.2.trans (by linarith)⟩
      dsimp only; split_ifs with hya
      · first
        | exact (hloc_eq_1 y ⟨hy_s₀, hya⟩).trans ((eqOn_lphLeft_lphLocal γ y_star).1 hy_loc)
        | exact (hloc_eq_2 y ⟨hy_s₀, hya⟩).trans ((eqOn_lphLeft_lphLocal γ y_star).2 hy_loc)
      · first
        | exact (eqOn_lphLeft_lphLocal γ y_star).1 hy_loc
        | exact (eqOn_lphLeft_lphLocal γ y_star).2 hy_loc
  have hle_s := csInf_le (bddBelow_sonicTimeSet γ y_star) hmem_ext
  rw [← sonicTime_def] at hle_s; dsimp [s₀] at hle_s; linarith [hδ_p.1]

/-- If $s(y_*) > 0$, there cannot be a uniform positive lower bound $G \ge \eta > 0$ on
$(s(y_*), y_* - \nu(\gamma)]$. -/
theorem no_uniform_subsonic_at_pos_sonicTime {γ y_star η : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hs_pos : 0 < sonicTime γ y_star) (hη : 0 < η) :
    ¬ ∀ y ∈ Set.Ioc (sonicTime γ y_star) (y_star - lphNu γ),
        η ≤ epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) := by
  intro hall
  let s₀ := sonicTime γ y_star
  let α : ℝ := (4 - 3 * γ) / (γ - 1) + 1
  obtain ⟨C_ap, hC_ap, hap⟩ :=
    exists_lphLeft_apriori_bounds hγ1 hγ2 (α := α) (by dsimp [α]; linarith)
  let ρ_min : ℝ := (η / γ) ^ (1 / (γ - 1))
  have hρ_min_pos : 0 < ρ_min := Real.rpow_pos_of_pos (div_pos hη (by linarith)) _
  let M : ℝ := max (C_ap / s₀ ^ (3 + α) +
    Real.sqrt γ * C_ap ^ ((γ - 1) / 2) / s₀ ^ (1 + (3 + α) * (γ - 1) / 2) + 1) (1 / ρ_min + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have h3α : 0 ≤ 3 + α := by
    have : 0 ≤ (4 - 3 * γ) / (γ - 1) := div_nonneg (by linarith) (by linarith)
    dsimp [α]; linarith
  have hpow_exp : 0 ≤ 1 + (3 + α) * (γ - 1) / 2 :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg h3α (by linarith)) zero_le_two)
  refine no_uniform_subsonic_of_bounds_at_pos_sonicTime hγ1 hγ2 hy_star hs_pos
    (sonicTime_lt_sub_lphNu hγ1 hγ2 hy_star) (by linarith [lphNu_pos hγ1 hγ2]) hη hM_pos ?_
  intro y hy
  have hG := hall y hy
  have hy_ys : y < y_star := hy.2.trans_lt (by linarith [lphNu_pos hγ1 hγ2])
  have ⟨hρ_lt, hω_le⟩ := hap y_star hy_star y ⟨hy.1, hy_ys⟩
  have hρ_low : 1 / M ≤ lphLeftRho γ y_star y := by
    have hM : 1 / ρ_min ≤ M := (by linarith : 1 / ρ_min ≤ 1 / ρ_min + 1).trans (le_max_right _ _)
    exact ((div_le_iff₀ hM_pos).mpr ((mul_one_div_cancel hρ_min_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hM hρ_min_pos.le))).trans
      (rho_ge_of_epG_ge hγ1 hη (lphLeftRho_pos hγ1 hγ2 hy_star ⟨hy.1, hy_ys.le⟩) hG)
  have hd1 := div_le_div_of_nonneg_left hC_ap.le
    (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_le_rpow hs_pos.le hy.1.le h3α)
  have hd2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sqrt γ * C_ap ^ ((γ - 1) / 2))
    (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_le_rpow hs_pos.le hy.1.le hpow_exp)
  have hM_ap := le_max_left (C_ap / s₀ ^ (3 + α) +
    Real.sqrt γ * C_ap ^ ((γ - 1) / 2) / s₀ ^ (1 + (3 + α) * (γ - 1) / 2) + 1) (1 / ρ_min + 1)
  have h_w_nn : 0 ≤ Real.sqrt γ * C_ap ^ ((γ - 1) / 2) / s₀ ^ (1 + (3 + α) * (γ - 1) / 2) := by
    positivity
  have h_r_nn : 0 ≤ C_ap / s₀ ^ (3 + α) := by positivity
  exact ⟨hρ_low, hρ_lt.le.trans (hd1.trans (by dsimp [M] at hM_ap ⊢; linarith)),
    hω_le.trans (hd2.trans (by dsimp [M] at hM_ap ⊢; linarith)), hG⟩

end LeftEstimates

/-! ### 2. Continuity of Sonic Time and Flow (`\label{prop:sonictime}`, `\label{app:continuity}`) -/

section SonicContinuity

private lemma exists_lphLeft_min_epG {γ y_star a b : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (ha : sonicTime γ y_star < a) (hab : a ≤ b) (hb : b < y_star) :
    ∃ η > 0, ∀ y ∈ Set.Icc a b,
      η ≤ epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) := by
  have hsub : Set.Icc a b ⊆ Set.Ioc (sonicTime γ y_star) y_star :=
    fun _ hy ↦ ⟨ha.trans_le hy.1, hy.2.trans hb.le⟩
  have hGc := continuousOn_epG_of (γ := γ)
    ((continuousOn_lphLeftRho_Ioc hγ1 hγ2 hy_star).mono hsub)
    ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_star).mono hsub)
    fun y hy ↦ lphLeftRho_pos hγ1 hγ2 hy_star (hsub hy)
  obtain ⟨y_m, hy_m, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hGc
  exact ⟨epG γ y_m (lphLeftRho γ y_star y_m) (lphLeftOmega γ y_star y_m),
    isSubsonicOn_lphLeft hγ1 hγ2 hy_star y_m ⟨ha.trans_le hy_m.1, hy_m.2.trans_lt hb⟩,
    fun y hy ↦ hmin hy⟩

private lemma exists_lphLeft_uniform_bound {γ y₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy₀ : 0 < y₀) :
    ∃ M > 0, ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      ∀ y ∈ Set.Ioo (sonicTime γ y_star) y_star, y₀ ≤ y →
        lphLeftRho γ y_star y ≤ M ∧ |lphLeftOmega γ y_star y| ≤ M := by
  let α : ℝ := (4 - 3 * γ) / (γ - 1) + 1
  obtain ⟨C, hC, hap⟩ := exists_lphLeft_apriori_bounds hγ1 hγ2 (α := α) (by dsimp [α]; linarith)
  let M : ℝ := C / y₀ ^ (3 + α) +
    Real.sqrt γ * C ^ ((γ - 1) / 2) / y₀ ^ (1 + (3 + α) * (γ - 1) / 2) + 1
  have h3α : 0 ≤ 3 + α := by
    have : 0 ≤ (4 - 3 * γ) / (γ - 1) := div_nonneg (by linarith) (by linarith)
    dsimp [α]; linarith
  have hpow_exp : 0 ≤ 1 + (3 + α) * (γ - 1) / 2 :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg h3α (by linarith)) zero_le_two)
  refine ⟨M, by positivity, fun y_star hy_star y hy hy_ge ↦ ?_⟩
  obtain ⟨hρ_lt, hω_le⟩ := hap y_star hy_star y hy
  have hd1 := div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hy₀ _)
    (Real.rpow_le_rpow hy₀.le hy_ge h3α)
  have hd2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sqrt γ * C ^ ((γ - 1) / 2))
    (Real.rpow_pos_of_pos hy₀ _) (Real.rpow_le_rpow hy₀.le hy_ge hpow_exp)
  exact ⟨hρ_lt.le.trans (hd1.trans (by dsimp [M]; linarith [show 0 ≤ Real.sqrt γ *
      C ^ ((γ - 1) / 2) / y₀ ^ (1 + (3 + α) * (γ - 1) / 2) by positivity])),
    hω_le.trans (hd2.trans (by dsimp [M]; linarith [show 0 ≤ C / y₀ ^ (3 + α) by positivity]))⟩

private lemma compact_lphLocal_collar {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
      |p.2 - p.1| ≤ (3 / 2) * lphNu γ} := by
  have hν := lphNu_pos hγ1 hγ2
  let S : Set (ℝ × ℝ) := Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ×ˢ
    Set.Icc (farFieldSonicPoint γ - (3 / 2) * lphNu γ) (friedmanSonicPoint γ + (3 / 2) * lphNu γ)
  have hK : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hC : IsClosed {p : ℝ × ℝ | p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
      |p.2 - p.1| ≤ (3 / 2) * lphNu γ} :=
    (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_Iic.preimage (continuous_snd.sub continuous_fst).abs)
  exact hK.of_isClosed_subset hC fun ⟨_, _⟩ ⟨hp1, hp2⟩ ↦
    ⟨hp1, ⟨by linarith [(abs_le.mp hp2).1, hp1.1], by linarith [(abs_le.mp hp2).2, hp1.2]⟩⟩

private lemma exists_lphLeft_rescaled_tail_delta {γ y_star : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    {r_lo : ℝ} (hr_lo : 0 < r_lo) {ε_init : ℝ} (hε : 0 < ε_init) :
    let z₁ := 1 - lphNu γ / y_star
    ∃ δ > 0, ∀ y_tilde ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      |y_tilde - y_star| < δ →
      |lphLeftRho γ y_star (y_star * z₁) - lphLeftRho γ y_tilde (y_tilde * z₁)| +
        |lphLeftOmega γ y_star (y_star * z₁) - lphLeftOmega γ y_tilde (y_tilde * z₁)| < ε_init ∧
      y_tilde * z₁ ∈ Set.Ioo (y_tilde - (3 / 2) * lphNu γ) (y_tilde - lphNu γ / 2) ∧
      r_lo / 2 < y_tilde * (r_lo / y_star) ∧
      y_star - (3 / 2) * lphNu γ < y_tilde * z₁ := by
  intro z₁
  have hν := lphNu_pos hγ1 hγ2
  have hys_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_star.1
  have h2ν_ys : 2 * lphNu γ < y_star := (two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2).trans_le
    hy_star.1
  have hys_z₁ : y_star * z₁ = y_star - lphNu γ := by
    dsimp [z₁]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hys_pos.ne']
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ |
    p.1 ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧ |p.2 - p.1| ≤ (3 / 2) * lphNu γ}
  have hpt_ys : (y_star, y_star * z₁) ∈ K := ⟨hy_star, by
    rw [hys_z₁, show y_star - lphNu γ - y_star = -lphNu γ by ring, abs_neg, abs_of_pos hν]
    linarith⟩
  have hev : ∀ᶠ t in 𝓝[Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)] y_star,
      (t, t * z₁) ∈ K := by
    filter_upwards [inter_mem_nhdsWithin _
      (Metric.ball_mem_nhds y_star (by positivity : 0 < lphNu γ / 2))] with t ht
    have hdist : |t - y_star| < lphNu γ / 2 := by simpa [Real.dist_eq] using ht.2
    have ht_pos : 0 < t := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) ht.1.1
    have h2 : lphNu γ / y_star ≤ 1 := (div_le_one hys_pos).mpr (by linarith)
    refine ⟨ht.1, ?_⟩
    rw [show t * z₁ - t = -(t * (lphNu γ / y_star)) by dsimp [z₁]; ring, abs_neg, abs_mul,
      abs_of_pos ht_pos, abs_of_pos (div_pos hν hys_pos)]
    have hle : t ≤ y_star + lphNu γ / 2 := by linarith [(abs_lt.mp hdist).2]
    calc t * (lphNu γ / y_star) ≤ (y_star + lphNu γ / 2) * (lphNu γ / y_star) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg hν.le hys_pos.le)
      _ = lphNu γ + (lphNu γ / 2) * (lphNu γ / y_star) := by field_simp [hys_pos.ne']
      _ ≤ lphNu γ + (lphNu γ / 2) * 1 := by gcongr
      _ = (3 / 2) * lphNu γ := by ring
  have hmap_k : Tendsto (fun t : ℝ ↦ (t, t * z₁))
      (𝓝[Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)] y_star)
      (𝓝[K] (y_star, y_star * z₁)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousOn_id.prodMk (continuousOn_id.mul continuousOn_const)) y_star hy_star).tendsto
      hev
  have hcρ := ((continuousOn_lphLocalRho_uncurried hγ1 hγ2).continuousWithinAt hpt_ys).tendsto.comp
    hmap_k
  have hcω :=
    ((continuousOn_lphLocalOmega_uncurried hγ1 hγ2).continuousWithinAt hpt_ys).tendsto.comp hmap_k
  have hlim0 : Tendsto (fun t : ℝ ↦
        |lphLocalRho γ y_star (y_star * z₁) - lphLocalRho γ t (t * z₁)| +
        |lphLocalOmega γ y_star (y_star * z₁) - lphLocalOmega γ t (t * z₁)|)
      (𝓝[Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)] y_star) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := lphLocalRho γ y_star (y_star * z₁))).sub hcρ).abs.add
      ((tendsto_const_nhds (x := lphLocalOmega γ y_star (y_star * z₁))).sub hcω).abs
  obtain ⟨δ_c, hδ_c, hball_c⟩ := Metric.mem_nhdsWithin_iff.mp (hlim0 (Metric.ball_mem_nhds 0 hε))
  let z₀ := r_lo / y_star
  have hz₀_pos : 0 < z₀ := div_pos hr_lo hys_pos
  have hz₁_pos : 0 < z₁ := by
    dsimp [z₁]; linarith [(div_lt_one hys_pos).mpr (by linarith : lphNu γ < y_star)]
  refine ⟨min δ_c (min (lphNu γ / 4) (min (r_lo / (2 * z₀)) (lphNu γ / (2 * z₁)))),
    lt_min hδ_c (lt_min (by positivity) (lt_min (div_pos hr_lo (by positivity))
      (div_pos hν (by positivity)))), fun y_tilde hy_tilde hdiff ↦ ?_⟩
  have hdiff_c : |y_tilde - y_star| < δ_c := hdiff.trans_le (min_le_left _ _)
  have hdiff_ν : |y_tilde - y_star| < lphNu γ / 4 :=
    hdiff.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdiff_z : |y_tilde - y_star| < r_lo / (2 * z₀) :=
    hdiff.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdiff_z₁ : |y_tilde - y_star| < lphNu γ / (2 * z₁) :=
    hdiff.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hzt_mem : y_tilde * z₁ ∈ Set.Ioo (y_tilde - (3 / 2) * lphNu γ) (y_tilde - lphNu γ / 2) := by
    have hdiff_z1 : y_tilde * z₁ - y_tilde = -(y_tilde / y_star) * lphNu γ := by
      dsimp [z₁]; field_simp [hys_pos.ne']; ring
    have hlo : 1 / 2 < y_tilde / y_star :=
      (lt_div_iff₀ hys_pos).mpr (by linarith [(abs_lt.mp hdiff_ν).1])
    have hhi : y_tilde / y_star < 3 / 2 :=
      (div_lt_iff₀ hys_pos).mpr (by linarith [(abs_lt.mp hdiff_ν).2])
    constructor <;> nlinarith
  have hval := hball_c ⟨by simpa [Real.dist_eq] using hdiff_c, hy_tilde⟩
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hval
  have hloc_ys : y_star * z₁ ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) := by
    rw [hys_z₁]; exact ⟨by linarith, by linarith⟩
  have hloc_yt : y_tilde * z₁ ∈ Set.Ioo (y_tilde - 2 * lphNu γ) (y_tilde + 2 * lphNu γ) :=
    ⟨by linarith [hzt_mem.1], hzt_mem.2.trans (by linarith)⟩
  have hinit_lt :
      |lphLeftRho γ y_star (y_star * z₁) - lphLeftRho γ y_tilde (y_tilde * z₁)| +
      |lphLeftOmega γ y_star (y_star * z₁) - lphLeftOmega γ y_tilde (y_tilde * z₁)| < ε_init := by
    rwa [(eqOn_lphLeft_lphLocal γ y_star).1 hloc_ys, (eqOn_lphLeft_lphLocal γ y_tilde).1 hloc_yt,
      (eqOn_lphLeft_lphLocal γ y_star).2 hloc_ys, (eqOn_lphLeft_lphLocal γ y_tilde).2 hloc_yt]
  have hyt_z₀ : r_lo / 2 < y_tilde * z₀ := by
    have h1 := mul_lt_mul_of_pos_right (abs_lt.mp hdiff_z).1 hz₀_pos
    have hys_z0 : y_star * z₀ = r_lo := mul_div_cancel₀ _ hys_pos.ne'
    have hrz : r_lo / (2 * z₀) * z₀ = r_lo / 2 := by field_simp [hz₀_pos.ne']
    linarith [show (y_tilde - y_star) * z₀ = y_tilde * z₀ - r_lo by rw [sub_mul, hys_z0],
      show -(r_lo / (2 * z₀)) * z₀ = -(r_lo / 2) by linarith]
  have hyt_z₁_ys : y_star - (3 / 2) * lphNu γ < y_tilde * z₁ := by
    have h1 := mul_lt_mul_of_pos_right (abs_lt.mp hdiff_z₁).1 hz₁_pos
    have hrz : lphNu γ / (2 * z₁) * z₁ = lphNu γ / 2 := by field_simp [hz₁_pos.ne']
    linarith [show (y_tilde - y_star) * z₁ = y_tilde * z₁ - (y_star - lphNu γ) by
        rw [sub_mul, hys_z₁],
      show -(lphNu γ / (2 * z₁)) * z₁ = -(lphNu γ / 2) by linarith]
  exact ⟨hinit_lt, hzt_mem, hyt_z₀, hyt_z₁_ys⟩

/-- **Proposition 4.7(i) ($\varepsilon$-$\delta$ upper semicontinuity of $s(y_*)$)**
(`\label{prop:sonictime}`): for every $y_* \in [y_f(\gamma), y_F(\gamma)]$ and $\varepsilon > 0$,
there exists $\delta > 0$ such that $s(\tilde y_*) < s(y_*) + \varepsilon$ whenever
$\tilde y_* \in [y_f(\gamma), y_F(\gamma)]$ and $|\tilde y_* - y_*| < \delta$. -/
theorem exists_sonicTime_lt_add {γ y_star ε : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ y_tilde ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      |y_tilde - y_star| < δ → sonicTime γ y_tilde < sonicTime γ y_star + ε := by
  have hν := lphNu_pos hγ1 hγ2
  by_cases hbig : y_star - (5 / 4) * lphNu γ ≤ sonicTime γ y_star + ε / 2
  · refine ⟨(3 / 4) * lphNu γ, by positivity, fun y_tilde hy_tilde hdiff ↦ ?_⟩
    have hlt := (sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_tilde).trans_lt
      (show y_tilde - 2 * lphNu γ < y_star - (5 / 4) * lphNu γ by linarith [(abs_lt.mp hdiff).2])
    linarith
  · push Not at hbig
    let y_ring := sonicTime γ y_star + ε / 2
    have hr_pos : 0 < y_ring := by dsimp [y_ring]; linarith [sonicTime_nonneg hγ1 hγ2 hy_star]
    have hys_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_star.1
    let z₀ := y_ring / y_star
    let z₁ := 1 - lphNu γ / y_star
    have hz₀_pos : 0 < z₀ := div_pos hr_pos hys_pos
    have hz₁_lt : z₁ < 1 := by dsimp [z₁]; linarith [div_pos hν hys_pos]
    have hz₀₁ : z₀ < z₁ := by
      have := div_lt_div_of_pos_right
        (show y_ring < y_star - lphNu γ by dsimp [y_ring]; linarith) hys_pos
      rwa [sub_div, div_self hys_pos.ne'] at this
    have hys_z₀ : y_star * z₀ = y_ring := mul_div_cancel₀ _ hys_pos.ne'
    have hys_z₁ : y_star * z₁ = y_star - lphNu γ := by
      dsimp [z₁]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hys_pos.ne']
    obtain ⟨η, hη, hG_min⟩ := exists_lphLeft_min_epG (a := y_ring) (b := y_star - lphNu γ)
      hγ1 hγ2 hy_star (by dsimp [y_ring]; linarith) (by dsimp [y_ring]; linarith) (by linarith)
    obtain ⟨M, hM, hM_bd⟩ := exists_lphLeft_uniform_bound hγ1 hγ2 (by positivity : 0 < y_ring / 2)
    obtain ⟨δ_p, hδ_p, δ_init, hδ_init, _, _, hstab⟩ :=
      subsonic_rescaled_gronwall_stability hγ1 hγ2 hz₀_pos hz₀₁ hz₁_lt hη hM
    obtain ⟨δ_loc, hδ_loc, hloc_prep⟩ :=
      exists_lphLeft_rescaled_tail_delta hγ1 hγ2 hy_star hr_pos hδ_init
    let δ := min δ_p (min δ_loc ((ε / 2 / y_ring) * y_star))
    refine ⟨δ, lt_min hδ_p (lt_min hδ_loc (mul_pos (div_pos (by linarith) hr_pos) hys_pos)),
      fun y_tilde hy_tilde hdiff ↦ ?_⟩
    have hdiff_p : |y_star - y_tilde| < δ_p := by
      rw [abs_sub_comm]; exact hdiff.trans_le (min_le_left _ _)
    obtain ⟨hinit, hzt_mem, hyt_z₀, _⟩ := hloc_prep y_tilde hy_tilde
      (hdiff.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hyt_pos : 0 < y_tilde := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_tilde.1
    by_cases h_ge : z₀ ≤ sonicTime γ y_tilde / y_tilde
    · exfalso
      let Z := sonicTime γ y_tilde / y_tilde
      have hZ_lt : Z < z₁ := (div_lt_iff₀ hyt_pos).mpr
        ((sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_tilde).trans_lt (by linarith [hzt_mem.1]))
      have hyt_Z : y_tilde * Z = sonicTime γ y_tilde := mul_div_cancel₀ _ hyt_pos.ne'
      have hs_tilde_pos : 0 < sonicTime γ y_tilde := by
        linarith [hyt_z₀, mul_le_mul_of_nonneg_left h_ge hyt_pos.le]
      have hr_sub : Set.Icc (y_star * z₀) (y_star * z₁) ⊆ Set.Ioo (sonicTime γ y_star) y_star :=
        fun y hy ↦ by
          rw [hys_z₀, hys_z₁] at hy
          exact ⟨(by dsimp [y_ring]; linarith : sonicTime γ y_star < y_ring).trans_le hy.1,
            hy.2.trans_lt (by linarith)⟩
      have hsol_ref :=
        isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star) hr_sub
      have hbd_ref : ∀ y ∈ Set.Icc (y_star * z₀) (y_star * z₁),
          η ≤ epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) ∧
          lphLeftRho γ y_star y ≤ M ∧ |lphLeftOmega γ y_star y| ≤ M := fun y hy ↦ by
        have hy' := hy; rw [hys_z₀, hys_z₁] at hy'
        exact ⟨hG_min y hy',
          hM_bd y_star hy_star y (hr_sub hy) ((half_lt_self hr_pos).le.trans hy'.1)⟩
      have hsol_t := isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_tilde)
        (show Set.Ioc (y_tilde * Z) (y_tilde * z₁) ⊆ Set.Ioo (sonicTime γ y_tilde) y_tilde from
          fun y hy ↦ ⟨hyt_Z ▸ hy.1, hy.2.trans_lt (by linarith [hzt_mem.2])⟩)
      have hbd_t : ∀ y ∈ Set.Ioc (y_tilde * Z) (y_tilde * z₁),
          lphLeftRho γ y_tilde y ≤ M ∧ |lphLeftOmega γ y_tilde y| ≤ M := fun y hy ↦
        hM_bd y_tilde hy_tilde y ⟨hyt_Z ▸ hy.1, hy.2.trans_lt (by linarith [hzt_mem.2])⟩
          (hyt_z₀.le.trans ((mul_le_mul_of_nonneg_left h_ge hyt_pos.le).trans hy.1.le))
      have hgron := hstab y_star hy_star y_tilde hy_tilde hdiff_p Z ⟨h_ge, hZ_lt⟩
        (lphLeftRho γ y_star) (lphLeftOmega γ y_star) (lphLeftRho γ y_tilde)
        (lphLeftOmega γ y_tilde) hsol_ref hbd_ref hsol_t hbd_t hinit
      let η_unif := min (η / 2) (farFieldSonicPoint γ * (friedmanOmega γ) ^ 2 * (lphNu γ / 2))
      have hη_unif : 0 < η_unif := lt_min (by positivity)
        (mul_pos (mul_pos (farFieldSonicPoint_pos hγ1 hγ2)
          (sq_pos_of_pos (friedmanOmega_pos hγ2))) (by positivity))
      refine no_uniform_subsonic_at_pos_sonicTime hγ1 hγ2 hy_tilde hs_tilde_pos hη_unif
        fun y hy ↦ ?_
      by_cases hy_le : y ≤ y_tilde * z₁
      · refine (min_le_left _ _).trans ?_
        have hG := (hgron (y / y_tilde)
          ⟨(div_lt_div_of_pos_right (hyt_Z ▸ hy.1) hyt_pos).trans_eq' (by simp [Z, hyt_pos.ne']),
           (div_le_iff₀ hyt_pos).mpr (by linarith)⟩).2
        rwa [rescaledG_def, mul_div_cancel₀ _ hyt_pos.ne'] at hG
      · push Not at hy_le
        refine (min_le_right _ _).trans ?_
        have hy_loc : y ∈ Set.Ioo (y_tilde - 2 * lphNu γ) (y_tilde + 2 * lphNu γ) :=
          ⟨(by linarith [hzt_mem.1] : y_tilde - 2 * lphNu γ < y_tilde * z₁).trans hy_le,
           hy.2.trans_lt (by linarith)⟩
        rw [(eqOn_lphLeft_lphLocal γ y_tilde).1 hy_loc, (eqOn_lphLeft_lphLocal γ y_tilde).2 hy_loc]
        have hbd := epG_lphLocal_lower_bound_left hγ1 hγ2 hy_tilde
          ⟨hy_loc.1.le, hy.2.trans (by linarith)⟩
        have hgap : lphNu γ / 2 ≤ y_tilde - y := by linarith [hy.2]
        nlinarith [mul_le_mul_of_nonneg_left hgap
          (mul_nonneg (farFieldSonicPoint_pos hγ1 hγ2).le (sq_nonneg (friedmanOmega γ)))]
    · push Not at h_ge
      have hlt_yring : sonicTime γ y_tilde < y_tilde * z₀ :=
        (div_lt_iff₀ hyt_pos).mp h_ge |>.trans_eq (mul_comm _ _).symm
      have h1 : |y_tilde - y_star| < (ε / 2 / y_ring) * y_star :=
        hdiff.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := mul_lt_mul_of_pos_right (abs_lt.mp h1).2 hz₀_pos
      rw [mul_assoc, hys_z₀, show ε / 2 / y_ring * y_ring = ε / 2 by field_simp [hr_pos.ne']] at h2
      have heq : y_tilde * z₀ = y_ring + (y_tilde - y_star) * z₀ := by rw [← hys_z₀]; ring
      dsimp [y_ring] at heq; linarith

/-- **Proposition 4.7(i) (upper semicontinuity)**: $s$ is `UpperSemicontinuousWithinAt` on
$[y_f(\gamma), y_F(\gamma)]$ at every $y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem sonicTime_upperSemicontinuous {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    UpperSemicontinuousWithinAt (sonicTime γ)
      (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) y_star := by
  intro y hy
  obtain ⟨δ, hδ, hlt⟩ := exists_sonicTime_lt_add hγ1 hγ2 hy_star (sub_pos.mpr hy)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds y_star hδ] with y_tilde hball hy_tilde
  rw [Metric.mem_ball, Real.dist_eq] at hball; linarith [hlt y_tilde hy_tilde hball]

/-- **Proposition 4.7(i) ($\limsup$ inequality)**:
$\limsup_{\tilde y_* \to y_*, \, \tilde y_* \in [y_f(\gamma), y_F(\gamma)]}
s(\tilde y_*) \le s(y_*)$. -/
theorem limsup_sonicTime_le {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    Filter.limsup (sonicTime γ)
      (𝓝[Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)] y_star) ≤
        sonicTime γ y_star := by
  have hne : (𝓝[Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)] y_star).NeBot :=
    nhdsWithin_neBot_of_mem hy_star
  have hcob : Filter.IsCoboundedUnder (· ≤ ·)
      (𝓝[Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)] y_star) (sonicTime γ) :=
    ⟨0, fun a ha ↦ by
      rw [eventually_map] at ha
      obtain ⟨y_tilde, hle, hy_tilde_mem⟩ := (ha.and self_mem_nhdsWithin).exists
      exact (sonicTime_nonneg hγ1 hγ2 hy_tilde_mem).trans hle⟩
  have hbdd : Filter.IsBoundedUnder (· ≤ ·)
      (𝓝[Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)] y_star) (sonicTime γ) :=
    ⟨sonicTime γ y_star + 1, eventually_map.mpr
      (sonicTime_upperSemicontinuous hγ1 hγ2 hy_star (sonicTime γ y_star + 1) (by linarith) |>.mono
        fun _ h ↦ h.le)⟩
  rw [limsup_le_iff hcob hbdd]
  exact fun b hb ↦ sonicTime_upperSemicontinuous hγ1 hγ2 hy_star b hb

private lemma lphLeft_rescaled_interior_close {γ y_star y_tilde y y_ring τ z₀ z₁ η M L K_lip ε : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy_tilde : y_tilde ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hys_pos : 0 < y_star) (hyt_pos : 0 < y_tilde) (hr_pos : 0 < y_ring) (hτ_pos : 0 < τ)
    (hz₀_pos : 0 < z₀) (hz₀₁ : z₀ < z₁) (hz₁_lt : z₁ < 1)
    (hys_z₀ : y_star * z₀ = y_ring) (hys_z₁ : y_star * z₁ = y_star - lphNu γ)
    (hL : 0 < L) (hK_lip : 0 < K_lip)
    (hr_sub : Set.Icc y_ring (y_star - lphNu γ) ⊆ Set.Ioo (sonicTime γ y_star) y_star)
    (hG_min : ∀ w ∈ Set.Icc y_ring (y_star - lphNu γ),
      η ≤ epG γ w (lphLeftRho γ y_star w) (lphLeftOmega γ y_star w))
    (hM_bd : ∀ ys ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      ∀ w ∈ Set.Ioo (sonicTime γ ys) ys, y_ring / 2 ≤ w →
        lphLeftRho γ ys w ≤ M ∧ |lphLeftOmega γ ys w| ≤ M)
    (hlip_raw : ∀ x ∈ Set.Icc y_ring (y_star - lphNu γ), ∀ w ∈ Set.Icc y_ring (y_star - lphNu γ),
      |lphLeftRho γ y_star x - lphLeftRho γ y_star w| ≤ K_lip * |x - w| ∧
      |lphLeftOmega γ y_star x - lphLeftOmega γ y_star w| ≤ K_lip * |x - w|)
    (hstab_pt :
      IsEulerPoissonSolOn γ (Set.Icc (y_star * z₀) (y_star * z₁))
        (lphLeftRho γ y_star) (lphLeftOmega γ y_star) →
      (∀ w ∈ Set.Icc (y_star * z₀) (y_star * z₁),
        η ≤ epG γ w (lphLeftRho γ y_star w) (lphLeftOmega γ y_star w) ∧
          lphLeftRho γ y_star w ≤ M ∧ |lphLeftOmega γ y_star w| ≤ M) →
      IsEulerPoissonSolOn γ (Set.Ioc (y_tilde * z₀) (y_tilde * z₁))
        (lphLeftRho γ y_tilde) (lphLeftOmega γ y_tilde) →
      (∀ w ∈ Set.Ioc (y_tilde * z₀) (y_tilde * z₁),
        lphLeftRho γ y_tilde w ≤ M ∧ |lphLeftOmega γ y_tilde w| ≤ M) →
      ∀ z ∈ Set.Ioc z₀ z₁,
        |lphLeftRho γ y_star (y_star * z) - lphLeftRho γ y_tilde (y_tilde * z)| +
          |lphLeftOmega γ y_star (y_star * z) - lphLeftOmega γ y_tilde (y_tilde * z)| ≤
          (|lphLeftRho γ y_star (y_star * z₁) - lphLeftRho γ y_tilde (y_tilde * z₁)| +
            |lphLeftOmega γ y_star (y_star * z₁) - lphLeftOmega γ y_tilde (y_tilde * z₁)| +
            L * |y_star - y_tilde|) * Real.exp (L * (z₁ - z)))
    (husc_lt : sonicTime γ y_tilde < y_ring - τ / 2)
    (hzt_hi : y_tilde * z₁ < y_tilde) (hyt_z₀ : y_ring / 2 < y_tilde * z₀)
    (hdiff_τ2 : |y_tilde - y_star| < τ / 2)
    (hinit_gron :
      |lphLeftRho γ y_star (y_star * z₁) - lphLeftRho γ y_tilde (y_tilde * z₁)| +
      |lphLeftOmega γ y_star (y_star * z₁) - lphLeftOmega γ y_tilde (y_tilde * z₁)| <
      ε / (3 * Real.exp (L * z₁)))
    (hparam2 : L * |y_star - y_tilde| < ε / (3 * Real.exp (L * z₁)) / 2)
    (hdiff_k : |y_tilde - y_star| < ε / (6 * K_lip))
    (hy_lo : y_ring + τ ≤ y) (hy_hi : y ≤ y_star - lphNu γ) (hy_tail : y < y_tilde * z₁) :
    |lphLeftRho γ y_tilde y - lphLeftRho γ y_star y| +
    |lphLeftOmega γ y_tilde y - lphLeftOmega γ y_star y| < ε := by
  have hz₀_le_1 : z₀ ≤ 1 := hz₀₁.le.trans hz₁_lt.le
  have hz₀_lo : y_ring - τ / 2 ≤ y_tilde * z₀ := by
    have h1 : -(τ / 2) ≤ (y_tilde - y_star) * z₀ := by
      nlinarith [mul_le_mul_of_nonneg_left hz₀_le_1 hτ_pos.le, (abs_lt.mp hdiff_τ2).1]
    rw [sub_mul, hys_z₀] at h1; linarith
  have hz₀_hi : y_tilde * z₀ ≤ y_ring + τ / 2 := by
    have h1 : (y_tilde - y_star) * z₀ ≤ τ / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hz₀_le_1 hτ_pos.le, (abs_lt.mp hdiff_τ2).2]
    rw [sub_mul, hys_z₀] at h1; linarith
  obtain ⟨z, hz_def⟩ : ∃ z : ℝ, z = y / y_tilde := ⟨y / y_tilde, rfl⟩
  have hz_gt_z₀ : z₀ < z := by
    rw [hz_def, lt_div_iff₀ hyt_pos, mul_comm]; exact hz₀_hi.trans_lt (by linarith)
  have hz_lt_z₁ : z < z₁ := by
    rw [hz_def, div_lt_iff₀ hyt_pos, mul_comm]; exact hy_tail
  have hyt_z : y_tilde * z = y := by rw [hz_def, mul_div_cancel₀ _ hyt_pos.ne']
  have hIoc_sub : Set.Ioc (y_tilde * z₀) (y_tilde * z₁) ⊆ Set.Ioo (sonicTime γ y_tilde) y_tilde :=
    fun w hw ↦ ⟨(husc_lt.trans_le hz₀_lo).trans hw.1, hw.2.trans_lt hzt_hi⟩
  have hsol_t :=
    isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_tilde) hIoc_sub
  have hbd_t : ∀ w ∈ Set.Ioc (y_tilde * z₀) (y_tilde * z₁),
      lphLeftRho γ y_tilde w ≤ M ∧ |lphLeftOmega γ y_tilde w| ≤ M := fun w hw ↦
    hM_bd y_tilde hy_tilde w (hIoc_sub hw) (hyt_z₀.le.trans hw.1.le)
  have hsol_ref' : IsEulerPoissonSolOn γ (Set.Icc (y_star * z₀) (y_star * z₁))
      (lphLeftRho γ y_star) (lphLeftOmega γ y_star) := by
    rw [hys_z₀, hys_z₁]
    exact isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star) hr_sub
  have hbd_ref' : ∀ w ∈ Set.Icc (y_star * z₀) (y_star * z₁),
      η ≤ epG γ w (lphLeftRho γ y_star w) (lphLeftOmega γ y_star w) ∧
      lphLeftRho γ y_star w ≤ M ∧ |lphLeftOmega γ y_star w| ≤ M := fun w hw ↦ by
    rw [hys_z₀, hys_z₁] at hw
    exact ⟨hG_min w hw, hM_bd y_star hy_star w (hr_sub hw) ((half_lt_self hr_pos).le.trans hw.1)⟩
  have hgron := hstab_pt hsol_ref' hbd_ref' hsol_t hbd_t z ⟨hz_gt_z₀, hz_lt_z₁.le⟩
  rw [hyt_z] at hgron
  have hz_pos : 0 < z := hz₀_pos.trans hz_gt_z₀
  have hz_le_1 : z ≤ 1 := hz_lt_z₁.le.trans hz₁_lt.le
  have h_exp : 0 < Real.exp (L * z₁) := Real.exp_pos _
  have hexp_le : Real.exp (L * (z₁ - z)) ≤ Real.exp (L * z₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self z₁ hz_pos.le) hL.le)
  have hgron_bd : |lphLeftRho γ y_star (y_star * z) - lphLeftRho γ y_tilde y| +
      |lphLeftOmega γ y_star (y_star * z) - lphLeftOmega γ y_tilde y| < ε / 2 := by
    have hnn : 0 ≤ |lphLeftRho γ y_star (y_star * z₁) - lphLeftRho γ y_tilde (y_tilde * z₁)| +
        |lphLeftOmega γ y_star (y_star * z₁) - lphLeftOmega γ y_tilde (y_tilde * z₁)| +
        L * |y_star - y_tilde| := by positivity
    have hsum := (mul_le_mul_of_nonneg_left hexp_le hnn).trans_lt
      (mul_lt_mul_of_pos_right (add_lt_add hinit_gron hparam2) h_exp)
    have heq : (ε / (3 * Real.exp (L * z₁)) + ε / (3 * Real.exp (L * z₁)) / 2) *
        Real.exp (L * z₁) = ε / 2 := by field_simp [h_exp.ne']; ring
    exact hgron.trans_lt (hsum.trans_eq heq)
  have hdiff_z : |y_star * z - y| = z * |y_tilde - y_star| := by
    rw [show y_star * z - y = -(z * (y_tilde - y_star)) by
      rw [hz_def]; field_simp [hyt_pos.ne']; ring, abs_neg, abs_mul, abs_of_pos hz_pos]
  have hdx_tau : |y_star * z - y| ≤ τ / 2 := by
    rw [hdiff_z]
    exact (mul_le_mul hz_le_1 hdiff_τ2.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hysz_mem : y_star * z ∈ Set.Icc y_ring (y_star - lphNu γ) :=
    ⟨by linarith [(abs_le.mp hdx_tau).1],
     by rw [← hys_z₁]; exact mul_le_mul_of_nonneg_left hz_lt_z₁.le hys_pos.le⟩
  have hlip_pt := hlip_raw (y_star * z) hysz_mem y ⟨by linarith, hy_hi⟩
  have hdx_eps : 2 * K_lip * |y_star * z - y| < ε / 3 := by
    rw [hdiff_z]
    have h1 : z * |y_tilde - y_star| < 1 * (ε / (6 * K_lip)) :=
      (mul_le_mul_of_nonneg_right hz_le_1 (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hdiff_k one_pos)
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * K_lip)
    rwa [one_mul, show 2 * K_lip * (ε / (6 * K_lip)) = ε / 3 by field_simp [hK_lip.ne']; ring] at h2
  have htri1 := abs_sub_le (lphLeftRho γ y_tilde y) (lphLeftRho γ y_star (y_star * z))
    (lphLeftRho γ y_star y)
  have htri2 := abs_sub_le (lphLeftOmega γ y_tilde y) (lphLeftOmega γ y_star (y_star * z))
    (lphLeftOmega γ y_star y)
  rw [abs_sub_comm (lphLeftRho γ y_tilde y) (lphLeftRho γ y_star (y_star * z))] at htri1
  rw [abs_sub_comm (lphLeftOmega γ y_tilde y) (lphLeftOmega γ y_star (y_star * z))] at htri2
  have hsum_lip :
      |lphLeftRho γ y_star (y_star * z) - lphLeftRho γ y_star y| +
      |lphLeftOmega γ y_star (y_star * z) - lphLeftOmega γ y_star y| < ε / 3 :=
    (add_le_add hlip_pt.1 hlip_pt.2).trans_lt (by linarith)
  linarith [abs_nonneg (lphLeftRho γ y_tilde y - lphLeftRho γ y_star y),
    abs_nonneg (lphLeftOmega γ y_tilde y - lphLeftOmega γ y_star y)]

/-- **Proposition 4.7(iii) (uniform convergence of `(lphLeftRho, lphLeftOmega)` away from
$s(y_*)$)** (`\label{prop:sonictime}`): for every $y_* \in [y_f(\gamma), y_F(\gamma)]$,
$y_0 > s(y_*)$, and $\varepsilon > 0$, there exist $\delta > 0$ and $\tau > 0$ such that
$s(\tilde y_*) < y_0 - \tau$ and $|(\rho(y; \tilde y_*), \omega(y; \tilde y_*)) -
(\rho(y; y_*), \omega(y; y_*))| < \varepsilon$ uniformly for $y \in [y_0 - \tau, y_* - \nu(\gamma)]$
whenever $\tilde y_* \in [y_f(\gamma), y_F(\gamma)]$ and $|\tilde y_* - y_*| < \delta$. -/
theorem exists_lphLeft_uniform_convergence {γ y_star y₀ ε : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hs_lt : sonicTime γ y_star < y₀) (hε : 0 < ε) :
    ∃ δ > 0, ∃ τ > 0,
      ∀ y_tilde ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
        |y_tilde - y_star| < δ →
        sonicTime γ y_tilde < y₀ - τ ∧
        ∀ y ∈ Set.Icc (y₀ - τ) (y_star - lphNu γ),
          |lphLeftRho γ y_tilde y - lphLeftRho γ y_star y| +
          |lphLeftOmega γ y_tilde y - lphLeftOmega γ y_star y| < ε := by
  have hν := lphNu_pos hγ1 hγ2
  have hys_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_star.1
  let y_hi := min y₀ (y_star - (3 / 2) * lphNu γ)
  have hs_lt_hi : sonicTime γ y_star < y_hi :=
    lt_min hs_lt ((sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_star).trans_lt (by linarith))
  let τ : ℝ := (y_hi - sonicTime γ y_star) / 4
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  let y_ring := sonicTime γ y_star + τ
  have hr_pos : 0 < y_ring :=
    lt_of_le_of_lt (sonicTime_nonneg hγ1 hγ2 hy_star) (by dsimp [y_ring]; linarith)
  have hr_hi : y_ring < y_star - lphNu γ := by
    have := min_le_right y₀ (y_star - (3 / 2) * lphNu γ); dsimp [y_ring, τ, y_hi] at *; linarith
  let z₀ := y_ring / y_star
  let z₁ := 1 - lphNu γ / y_star
  have hz₀_pos : 0 < z₀ := div_pos hr_pos hys_pos
  have hz₁_lt : z₁ < 1 := by dsimp [z₁]; linarith [div_pos hν hys_pos]
  have hz₀₁ : z₀ < z₁ := by
    have := div_lt_div_of_pos_right hr_hi hys_pos
    rwa [sub_div, div_self hys_pos.ne'] at this
  have hys_z₀ : y_star * z₀ = y_ring := mul_div_cancel₀ _ hys_pos.ne'
  have hys_z₁ : y_star * z₁ = y_star - lphNu γ := by
    dsimp [z₁]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hys_pos.ne']
  obtain ⟨η, hη, hG_min⟩ := exists_lphLeft_min_epG (a := y_ring) (b := y_star - lphNu γ)
    hγ1 hγ2 hy_star (by dsimp [y_ring]; linarith) hr_hi.le (by linarith)
  obtain ⟨M, hM, hM_bd⟩ := exists_lphLeft_uniform_bound hγ1 hγ2 (by positivity : 0 < y_ring / 2)
  obtain ⟨δ_p, hδ_p, δ_init, hδ_init, L, hL, hstab⟩ :=
    subsonic_rescaled_gronwall_stability hγ1 hγ2 hz₀_pos hz₀₁ hz₁_lt hη hM
  have h_exp : 0 < Real.exp (L * z₁) := Real.exp_pos _
  let ε_gron := ε / (3 * Real.exp (L * z₁))
  obtain ⟨δ₁, hδ₁, hprep1⟩ := exists_lphLeft_rescaled_tail_delta hγ1 hγ2 hy_star hr_pos
    (lt_min hδ_init (by positivity : 0 < ε_gron))
  obtain ⟨δ_usc, hδ_usc, husc⟩ :=
    exists_sonicTime_lt_add hγ1 hγ2 hy_star (by positivity : 0 < τ / 2)
  have hys_sub_pos : 0 < y_star - lphNu γ := by
    linarith [two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2, hy_star.1]
  have hr_sub : Set.Icc y_ring (y_star - lphNu γ) ⊆ Set.Ioo (sonicTime γ y_star) y_star :=
    fun _ hy ↦ ⟨(by dsimp [y_ring]; linarith : sonicTime γ y_star < y_ring).trans_le hy.1,
      hy.2.trans_lt (by linarith)⟩
  obtain ⟨K_lip, hK_lip, hlip_raw⟩ : ∃ K_lip > 0,
      ∀ x ∈ Set.Icc y_ring (y_star - lphNu γ), ∀ y ∈ Set.Icc y_ring (y_star - lphNu γ),
        |lphLeftRho γ y_star x - lphLeftRho γ y_star y| ≤ K_lip * |x - y| ∧
        |lphLeftOmega γ y_star x - lphLeftOmega γ y_star y| ≤ K_lip * |x - y| := by
    let H_max : ℝ := 2 * M ^ 2 + |γ - 1| * M + |γ - 1| * |2 - γ| + 4 * π / (4 - 3 * γ) * M ^ 2
    have h43 : 0 < 4 - 3 * γ := by linarith
    have hH_nn : 0 ≤ H_max := by positivity
    exact ⟨(y_star - lphNu γ) * M * H_max / η + (4 + 3 * M) / y_ring + 1, by positivity,
      sol_lipschitzOn_of_bounds
        (isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star) hr_sub)
        (convex_Icc y_ring (y_star - lphNu γ)) fun t ht ↦
          epRHS_abs_le_of_bounds hγ1 hγ2 hr_pos hη ht
            (lphLeftRho_pos hγ1 hγ2 hy_star ⟨(hr_sub ht).1, (hr_sub ht).2.le⟩)
            (hM_bd y_star hy_star t (hr_sub ht) ((half_lt_self hr_pos).le.trans ht.1)).1
            (hM_bd y_star hy_star t (hr_sub ht) ((half_lt_self hr_pos).le.trans ht.1)).2
            (hG_min t ht)⟩
  obtain ⟨r_uc, hr_uc_pos, hr_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_lphLocal_collar hγ1 hγ2).uniformContinuousOn_of_continuous
      ((continuousOn_lphLocalRho_uncurried hγ1 hγ2).prodMk
        (continuousOn_lphLocalOmega_uncurried hγ1 hγ2))) (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hδ_p_le, hδ_1_le, hδ_usc_le, hδ_L_le, hδ_ν_le, hδ_uc_le, hδ_τ_le, hδ_K_le⟩ :
      ∃ δ > 0, δ ≤ δ_p ∧ δ ≤ δ₁ ∧ δ ≤ δ_usc ∧ δ ≤ ε_gron / (2 * L) ∧
        δ ≤ lphNu γ / 2 ∧ δ ≤ r_uc ∧ δ ≤ τ / 2 ∧ δ ≤ ε / (6 * K_lip) := by
    let δ₀ := min δ_p (min δ₁ (min δ_usc (min (ε_gron / (2 * L))
      (min (lphNu γ / 2) (min r_uc (min (τ / 2) (ε / (6 * K_lip))))))))
    refine ⟨δ₀, lt_min hδ_p (lt_min hδ₁ (lt_min hδ_usc (lt_min (by positivity)
      (lt_min (by positivity) (lt_min hr_uc_pos (lt_min (by positivity) (by positivity))))))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))))⟩
  refine ⟨δ, hδ, τ, hτ_pos, fun y_tilde hy_tilde hdiff ↦ ?_⟩
  have husc_lt : sonicTime γ y_tilde < y_ring - τ / 2 := by
    have h1 := husc y_tilde hy_tilde (hdiff.trans_le hδ_usc_le); dsimp [y_ring]; linarith
  refine ⟨husc_lt.trans (by
    have := min_le_left y₀ (y_star - (3 / 2) * lphNu γ); dsimp [y_ring, τ, y_hi] at *; linarith),
    fun y hy ↦ ?_⟩
  have hdiff_p : |y_star - y_tilde| < δ_p := by rw [abs_sub_comm]; exact hdiff.trans_le hδ_p_le
  obtain ⟨hinit_both, hzt_mem, hyt_z₀, hyt_z₁_ys⟩ :=
    hprep1 y_tilde hy_tilde (hdiff.trans_le hδ_1_le)
  have hdiff_ν : |y_tilde - y_star| < lphNu γ / 2 := hdiff.trans_le hδ_ν_le
  have hyt_pos : 0 < y_tilde := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_tilde.1
  by_cases hy_tail : y_tilde * z₁ ≤ y
  · have hy_loc_ys : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
      ⟨by linarith [hyt_z₁_ys, hy_tail], hy.2.trans_lt (by linarith)⟩
    have hy_loc_yt : y ∈ Set.Ioo (y_tilde - 2 * lphNu γ) (y_tilde + 2 * lphNu γ) :=
      ⟨by linarith [hzt_mem.1, hy_tail], hy.2.trans_lt (by linarith [(abs_lt.mp hdiff_ν).1])⟩
    have huc := hr_uc (y_tilde, y)
      ⟨hy_tilde, abs_le.mpr ⟨by linarith [hzt_mem.1, hy_tail],
        by linarith [hy.2, (abs_lt.mp hdiff_ν).1]⟩⟩
      (y_star, y)
      ⟨hy_star, abs_le.mpr ⟨by linarith [hyt_z₁_ys, hy_tail], by linarith [hy.2]⟩⟩
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff]
          exact ⟨hdiff.trans_le hδ_uc_le, hr_uc_pos⟩)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at huc
    rw [(eqOn_lphLeft_lphLocal γ y_tilde).1 hy_loc_yt, (eqOn_lphLeft_lphLocal γ y_star).1 hy_loc_ys,
      (eqOn_lphLeft_lphLocal γ y_tilde).2 hy_loc_yt, (eqOn_lphLeft_lphLocal γ y_star).2 hy_loc_ys]
    linarith
  · push Not at hy_tail
    have hparam2 : L * |y_star - y_tilde| < ε_gron / 2 := by
      have h1 : |y_star - y_tilde| < ε_gron / (2 * L) := by
        rw [abs_sub_comm]; exact hdiff.trans_le hδ_L_le
      have h2 := mul_lt_mul_of_pos_left h1 hL
      rwa [show L * (ε_gron / (2 * L)) = ε_gron / 2 by field_simp [hL.ne']] at h2
    have hy_lo : y_ring + τ ≤ y := by
      have := min_le_left y₀ (y_star - (3 / 2) * lphNu γ)
      have := hy.1; dsimp [y_ring, τ, y_hi] at *; linarith
    exact lphLeft_rescaled_interior_close hγ1 hγ2 hy_star hy_tilde hys_pos hyt_pos hr_pos hτ_pos
      hz₀_pos hz₀₁ hz₁_lt hys_z₀ hys_z₁ hL hK_lip hr_sub hG_min hM_bd hlip_raw
      (fun h1 h2 h3 h4 z hz ↦
        (hstab y_star hy_star y_tilde hy_tilde hdiff_p z₀ ⟨le_rfl, hz₀₁⟩
          (lphLeftRho γ y_star) (lphLeftOmega γ y_star)
          (lphLeftRho γ y_tilde) (lphLeftOmega γ y_tilde) h1 h2 h3 h4
          (hinit_both.trans_le (min_le_left _ _)) z hz).1)
      husc_lt (by linarith [hzt_mem.2]) hyt_z₀ (hdiff.trans_le hδ_τ_le)
      (hinit_both.trans_le (min_le_right _ _)) hparam2 (hdiff.trans_le hδ_K_le) hy_lo hy.2 hy_tail

/-- **Proposition 4.7(ii) (uniform sequential left extension across $y_*^n \to y_*$)**
(`\label{prop:sonictime}`): if $y_*^n \to y_*$ in $[y_f(\gamma), y_F(\gamma)]$,
$y_0 \in (0, y_* - \nu(\gamma))$, $s(y_*^n) < y_0$, the profiles $(\rho(\cdot; y_*^n),
\omega(\cdot; y_*^n))$ are uniformly bounded on $[y_0, y_*]$ and satisfy $G \ge \eta > 0$ on
$[y_0, y_* - \nu(\gamma)]$ for all $n$, then there exists $\tau \in (0, y_0)$ (depending only on
$\gamma, y_0, \eta$) such that $s(y_*) < y_0 - \tau$ and $s(y_*^n) < y_0 - \tau$ for all $n$. -/
theorem sonicTime_seq_lt_sub_tau {γ y_star y₀ η : ℝ} {y_seq : ℕ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy_seq : ∀ n, y_seq n ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (htend : Tendsto y_seq atTop (𝓝 y_star))
    (hy₀ : y₀ ∈ Set.Ioo 0 (y_star - lphNu γ)) (hη : 0 < η)
    (hs_seq : ∀ n, sonicTime γ (y_seq n) < y₀)
    (hbdd : ∃ B, ∀ n, ∀ y ∈ Set.Icc y₀ y_star,
      |lphLeftRho γ (y_seq n) y| ≤ B ∧ |lphLeftOmega γ (y_seq n) y| ≤ B)
    (hG_seq : ∀ n, ∀ y ∈ Set.Icc y₀ (y_star - lphNu γ),
      η ≤ epG γ y (lphLeftRho γ (y_seq n) y) (lphLeftOmega γ (y_seq n) y)) :
    ∃ τ > 0, τ < y₀ ∧ sonicTime γ y_star < y₀ - τ ∧ ∀ n, sonicTime γ (y_seq n) < y₀ - τ := by
  have hy_sub_ys : ∀ n, y_star - lphNu γ < y_seq n := fun n ↦
    ((epG_lphLeft_pos_iff hγ1 hγ2 (hy_seq n)).mp
      (hη.trans_le (hG_seq n (y_star - lphNu γ) ⟨hy₀.2.le, le_rfl⟩))).2
  obtain ⟨τ₀, hτ₀, C_ext, hC_ext, M_ext, hM_ext, hext⟩ :=
    exists_lphLeft_extension hγ1 hγ2 hy₀.1 hη
  have hseq_ext : ∀ n, sonicTime γ (y_seq n) < y₀ - τ₀ ∧
      ∀ y ∈ Set.Icc (y₀ - τ₀) y₀,
        C_ext ≤ lphLeftRho γ (y_seq n) y ∧ lphLeftRho γ (y_seq n) y ≤ M_ext ∧
        |lphLeftOmega γ (y_seq n) y| ≤ M_ext ∧
        η / 2 ≤ epG γ y (lphLeftRho γ (y_seq n) y) (lphLeftOmega γ (y_seq n) y) := fun n ↦
    hext (y_seq n) (hy_seq n) ⟨hs_seq n, hy₀.2.trans (hy_sub_ys n)⟩
      (hG_seq n y₀ ⟨le_rfl, hy₀.2.le⟩)
  obtain ⟨B, hB⟩ := hbdd
  have hys_sub : sonicTime γ y_star < y₀ - τ₀ / 2 := by
    by_contra h_ge; push Not at h_ge
    have hs_pos : 0 < sonicTime γ y_star := by linarith [hτ₀.1, hτ₀.2, h_ge]
    let η' := min (η / 2) η
    have hη' : 0 < η' := lt_min (by positivity) hη
    let ρ_min : ℝ := (η' / γ) ^ (1 / (γ - 1))
    have hρ_min_pos : 0 < ρ_min := Real.rpow_pos_of_pos (div_pos hη' (by linarith)) _
    let M : ℝ := max (max M_ext B) (max (1 / C_ext) (1 / ρ_min)) + 1
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)))
    refine no_uniform_subsonic_of_bounds_at_pos_sonicTime hγ1 hγ2 hy_star hs_pos
      (sonicTime_lt_sub_lphNu hγ1 hγ2 hy_star) (by linarith [lphNu_pos hγ1 hγ2]) hη' hM_pos ?_
    intro y hy
    have hν := lphNu_pos hγ1 hγ2
    have hy_pt_lim : ∀ ε > 0, ∀ᶠ n in atTop,
        |lphLeftRho γ (y_seq n) y - lphLeftRho γ y_star y| +
        |lphLeftOmega γ (y_seq n) y - lphLeftOmega γ y_star y| < ε := fun ε hε ↦ by
      obtain ⟨δ', hδ', τ', hτ', hconv'⟩ :=
        exists_lphLeft_uniform_convergence hγ1 hγ2 hy_star hy.1 hε
      filter_upwards [htend.eventually (Metric.ball_mem_nhds y_star hδ')] with n hn
      rw [Real.dist_eq] at hn
      exact (hconv' (y_seq n) (hy_seq n) hn).2 y ⟨by linarith, hy.2⟩
    have hρ_lim : Tendsto (fun n ↦ lphLeftRho γ (y_seq n) y) atTop
        (𝓝 (lphLeftRho γ y_star y)) := Metric.tendsto_atTop.mpr fun ε hε ↦
      let ⟨N, hN⟩ := eventually_atTop.mp (hy_pt_lim ε hε)
      ⟨N, fun n hn ↦ by
        rw [Real.dist_eq]
        linarith [hN n hn, abs_nonneg (lphLeftOmega γ (y_seq n) y - lphLeftOmega γ y_star y)]⟩
    have hω_lim : Tendsto (fun n ↦ lphLeftOmega γ (y_seq n) y) atTop
        (𝓝 (lphLeftOmega γ y_star y)) := Metric.tendsto_atTop.mpr fun ε hε ↦
      let ⟨N, hN⟩ := eventually_atTop.mp (hy_pt_lim ε hε)
      ⟨N, fun n hn ↦ by
        rw [Real.dist_eq]
        linarith [hN n hn, abs_nonneg (lphLeftRho γ (y_seq n) y - lphLeftRho γ y_star y)]⟩
    have hG_lim : Tendsto
        (fun n ↦ epG γ y (lphLeftRho γ (y_seq n) y) (lphLeftOmega γ (y_seq n) y))
        atTop (𝓝 (epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y))) :=
      (continuous_epG_of_gt hγ1).continuousAt.tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (hρ_lim.prodMk_nhds hω_lim))
    have hy_ge_ext : y₀ - τ₀ ≤ y := by linarith [h_ge.trans_lt hy.1, hτ₀.1]
    have hbd_n : ∀ n, lphLeftRho γ (y_seq n) y ≤ M ∧ |lphLeftOmega γ (y_seq n) y| ≤ M ∧
        η' ≤ epG γ y (lphLeftRho γ (y_seq n) y) (lphLeftOmega γ (y_seq n) y) := fun n ↦ by
      by_cases hy_le : y ≤ y₀
      · obtain ⟨_, h1, h2, h3⟩ := (hseq_ext n).2 y ⟨hy_ge_ext, hy_le⟩
        have hM1 : M_ext ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans
          (le_add_of_nonneg_right zero_le_one))
        exact ⟨h1.trans hM1, h2.trans hM1, (min_le_left _ _).trans h3⟩
      · obtain ⟨h1, h2⟩ := hB n y ⟨(not_le.mp hy_le).le, hy.2.trans (by linarith)⟩
        have hM2 : B ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans
          (le_add_of_nonneg_right zero_le_one))
        exact ⟨(le_abs_self _).trans (h1.trans hM2), h2.trans hM2,
          (min_le_right _ _).trans (hG_seq n y ⟨(not_le.mp hy_le).le, hy.2⟩)⟩
    have hG_ys : η' ≤ epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) :=
      isClosed_Ici.mem_of_tendsto hG_lim (Filter.Eventually.of_forall fun n ↦ (hbd_n n).2.2)
    have hρ_ys : lphLeftRho γ y_star y ≤ M :=
      isClosed_Iic.mem_of_tendsto hρ_lim (Filter.Eventually.of_forall fun n ↦ (hbd_n n).1)
    have hω_ys : |lphLeftOmega γ y_star y| ≤ M :=
      isClosed_Iic.mem_of_tendsto hω_lim.abs (Filter.Eventually.of_forall fun n ↦ (hbd_n n).2.1)
    have hρ_low : 1 / M ≤ lphLeftRho γ y_star y := by
      have hM_r : 1 / ρ_min ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans
        (le_add_of_nonneg_right zero_le_one))
      have hpos_ρ := lphLeftRho_pos hγ1 hγ2 hy_star ⟨hy.1, hy.2.trans (by linarith)⟩
      exact ((div_le_iff₀ hM_pos).mpr ((mul_one_div_cancel hρ_min_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hM_r hρ_min_pos.le))).trans
          (rho_ge_of_epG_ge (η := η') hγ1 hη' hpos_ρ hG_ys)
    exact ⟨hρ_low, hρ_ys, hω_ys, hG_ys⟩
  exact ⟨τ₀ / 2, by linarith [hτ₀.1], by linarith [hτ₀.1, hτ₀.2], hys_sub,
    fun n ↦ by linarith [(hseq_ext n).1, hτ₀.1]⟩

/-- **Proposition 4.7(iii) + $C^1$ uniform convergence on compact subintervals**:
for $y_* \in [y_f(\gamma), y_F(\gamma)]$, $[a, b] \subset (s(y_*), y_*)$, and $\varepsilon > 0$,
there exists $\delta > 0$ such that every $\tilde y_* \in [y_f(\gamma), y_F(\gamma)]$ with
$|\tilde y_* - y_*| < \delta$ satisfies $s(\tilde y_*) < a$, $b < \tilde y_*$, and uniform
$\varepsilon$-closeness of $\rho$, $\omega$, $\rho'$, and $\omega'$ on $[a, b]$. -/
theorem exists_lphLeft_uniform_C1_convergence {γ y_star a b ε : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (ha : sonicTime γ y_star < a) (hab : a ≤ b) (hb : b < y_star) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y_tilde ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      |y_tilde - y_star| < δ →
      sonicTime γ y_tilde < a ∧ b < y_tilde ∧
      ∀ y ∈ Set.Icc a b,
        |lphLeftRho γ y_tilde y - lphLeftRho γ y_star y| < ε ∧
        |lphLeftOmega γ y_tilde y - lphLeftOmega γ y_star y| < ε ∧
        |deriv (lphLeftRho γ y_tilde) y - deriv (lphLeftRho γ y_star) y| < ε ∧
        |deriv (lphLeftOmega γ y_tilde) y - deriv (lphLeftOmega γ y_star) y| < ε := by
  have hν := lphNu_pos hγ1 hγ2
  let y₀ := min a (y_star - (3 / 2) * lphNu γ)
  have hs_lt_y₀ : sonicTime γ y_star < y₀ :=
    lt_min ha ((sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_star).trans_lt (by linarith))
  have ha_pos : 0 < a := (sonicTime_nonneg hγ1 hγ2 hy_star).trans_lt ha
  obtain ⟨η_ab, hη_ab, hG_ab⟩ := exists_lphLeft_min_epG hγ1 hγ2 hy_star ha hab hb
  obtain ⟨M_ab, hM_ab, hM_bd⟩ := exists_lphLeft_uniform_bound hγ1 hγ2 ha_pos
  let c_lo : ℝ := (η_ab / 2 / γ) ^ (1 / (γ - 1))
  let K_rhs : Set (ℝ × ℝ × ℝ) :=
    Set.Icc a b ×ˢ (Set.Icc c_lo M_ab ×ˢ Set.Icc (-M_ab) M_ab) ∩
      (fun z : ℝ × ℝ × ℝ ↦ epG γ z.1 z.2.1 z.2.2) ⁻¹' Set.Ici (η_ab / 2)
  have hGc_all : Continuous (fun z : ℝ × ℝ × ℝ ↦ epG γ z.1 z.2.1 z.2.2) := continuous_epG_of_gt hγ1
  have hK_cp : IsCompact K_rhs :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      (hGc_all.continuousOn.preimage_isClosed_of_isClosed
        (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)) isClosed_Ici) inter_subset_left
  have hF_cont : ContinuousOn
      (fun z : ℝ × ℝ × ℝ ↦ (epRhoRHS γ z.1 z.2.1 z.2.2, epOmegaRHS γ z.1 z.2.1 z.2.2)) K_rhs := by
    have hG_ne : ∀ z ∈ K_rhs, epG γ z.1 z.2.1 z.2.2 ≠ 0 :=
      fun z hz h0 ↦ by have hle : η_ab / 2 ≤ epG γ z.1 z.2.1 z.2.2 := hz.2; linarith
    have hy_ne : ∀ z ∈ K_rhs, z.1 ≠ 0 := fun z hz ↦ (ha_pos.trans_le hz.1.1.1).ne'
    have hr := (continuous_fst.comp continuous_snd).continuousOn (s := K_rhs)
    have hw := (continuous_snd.comp continuous_snd).continuousOn (s := K_rhs)
    have hH : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ epH γ z.2.1 z.2.2) K_rhs :=
      ((((continuousOn_const.mul (hw.pow 2)).add (continuousOn_const.mul hw)).add
        continuousOn_const).sub ((continuousOn_const.mul hr).mul hw)).congr
        fun z _ ↦ epH_def γ z.2.1 z.2.2
    exact ((((continuousOn_fst.mul hr).mul hH).div hGc_all.continuousOn hG_ne).congr
        fun z _ ↦ epRhoRHS_def γ z.1 z.2.1 z.2.2).prodMk
      ((((continuousOn_const.sub (continuousOn_const.mul hw)).div continuousOn_fst hy_ne).sub
        (((continuousOn_fst.mul hw).mul hH).div hGc_all.continuousOn hG_ne)).congr
        fun z _ ↦ epOmegaRHS_def γ z.1 z.2.1 z.2.2)
  obtain ⟨r_rhs, hr_rhs_pos, hr_rhs⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_cp.uniformContinuousOn_of_continuous hF_cont) ε hε
  obtain ⟨r_G, hr_G_pos, hr_G⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      (hGc_all.continuousOn (s := Set.Icc a b ×ˢ (Set.Icc 0 M_ab ×ˢ Set.Icc (-M_ab) M_ab))))
    (η_ab / 2) (by positivity)
  let ε₀ := min ε (min r_rhs r_G)
  have hε₀ : 0 < ε₀ := lt_min hε (lt_min hr_rhs_pos hr_G_pos)
  obtain ⟨δ_c, hδ_c, τ_c, _, hconv⟩ :=
    exists_lphLeft_uniform_convergence hγ1 hγ2 hy_star hs_lt_y₀ hε₀
  obtain ⟨r_uc, hr_uc_pos, hr_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_lphLocal_collar hγ1 hγ2).uniformContinuousOn_of_continuous
      (((continuousOn_lphLocalRho_uncurried hγ1 hγ2).prodMk
        (continuousOn_lphLocalOmega_uncurried hγ1 hγ2)).prodMk
      ((continuousOn_deriv_lphLocalRho_uncurried hγ1 hγ2).prodMk
        (continuousOn_deriv_lphLocalOmega_uncurried hγ1 hγ2))))
    (min ε ε₀) (lt_min hε hε₀)
  let δ := min δ_c (min r_uc (min ((y_star - b) / 2) (lphNu γ / 2)))
  refine ⟨δ, lt_min hδ_c (lt_min hr_uc_pos (lt_min (by linarith) (by positivity))),
    fun y_tilde hy_tilde hdiff ↦ ?_⟩
  have hdiff_c : |y_tilde - y_star| < δ_c := hdiff.trans_le (min_le_left _ _)
  have hdiff_uc : |y_tilde - y_star| < r_uc :=
    hdiff.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdiff_b : |y_tilde - y_star| < (y_star - b) / 2 :=
    hdiff.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdiff_ν : |y_tilde - y_star| < lphNu γ / 2 :=
    hdiff.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb_yt : b < y_tilde := by linarith [(abs_lt.mp hdiff_b).1]
  have hs_yt_a : sonicTime γ y_tilde < a := by
    have h1 := (hconv y_tilde hy_tilde hdiff_c).1; have h2 : y₀ ≤ a := min_le_left _ _; linarith
  refine ⟨hs_yt_a, hb_yt, fun y hy ↦ ?_⟩
  have h_c0 : |lphLeftRho γ y_tilde y - lphLeftRho γ y_star y| < ε₀ ∧
      |lphLeftOmega γ y_tilde y - lphLeftOmega γ y_star y| < ε₀ := by
    by_cases hy_le : y ≤ y_star - lphNu γ
    · have hsum := (hconv y_tilde hy_tilde hdiff_c).2 y
        ⟨by linarith [min_le_left a (y_star - (3 / 2) * lphNu γ), hy.1], hy_le⟩
      exact ⟨by linarith [abs_nonneg (lphLeftOmega γ y_tilde y - lphLeftOmega γ y_star y)],
        by linarith [abs_nonneg (lphLeftRho γ y_tilde y - lphLeftRho γ y_star y)]⟩
    · push Not at hy_le
      have hy_loc_ys : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
        ⟨by linarith, hy.2.trans_lt (by linarith)⟩
      have hy_loc_yt : y ∈ Set.Ioo (y_tilde - 2 * lphNu γ) (y_tilde + 2 * lphNu γ) :=
        ⟨by linarith [(abs_lt.mp hdiff_ν).2], (hy.2.trans_lt hb_yt).trans (by linarith)⟩
      have huc := hr_uc (y_tilde, y)
        ⟨hy_tilde, abs_le.mpr ⟨by linarith [(abs_lt.mp hdiff_ν).2], by linarith [hy.2, hb_yt]⟩⟩
        (y_star, y) ⟨hy_star, abs_le.mpr ⟨by linarith, by linarith [hy.2]⟩⟩
        (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff]
            exact ⟨hdiff_uc, hr_uc_pos⟩)
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, max_lt_iff] at huc
      rw [(eqOn_lphLeft_lphLocal γ y_tilde).1 hy_loc_yt,
        (eqOn_lphLeft_lphLocal γ y_star).1 hy_loc_ys,
        (eqOn_lphLeft_lphLocal γ y_tilde).2 hy_loc_yt,
        (eqOn_lphLeft_lphLocal γ y_star).2 hy_loc_ys]
      exact ⟨huc.1.1.trans_le (min_le_right _ _), huc.1.2.trans_le (min_le_right _ _)⟩
  have hy_Ioo_ys : y ∈ Set.Ioo (sonicTime γ y_star) y_star := ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  have hy_Ioo_yt : y ∈ Set.Ioo (sonicTime γ y_tilde) y_tilde :=
    ⟨hs_yt_a.trans_le hy.1, hy.2.trans_lt hb_yt⟩
  have hd_ys := hasDerivAt_of_isEulerPoissonSolOn_nhds
    (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star) (Ioo_mem_nhds hy_Ioo_ys.1 hy_Ioo_ys.2)
  have hd_yt := hasDerivAt_of_isEulerPoissonSolOn_nhds
    (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_tilde) (Ioo_mem_nhds hy_Ioo_yt.1 hy_Ioo_yt.2)
  rw [hd_ys.1.deriv, hd_ys.2.deriv, hd_yt.1.deriv, hd_yt.2.deriv]
  have hρ_ys_pos := lphLeftRho_pos hγ1 hγ2 hy_star ⟨hy_Ioo_ys.1, hy_Ioo_ys.2.le⟩
  have hρ_yt_pos := lphLeftRho_pos hγ1 hγ2 hy_tilde ⟨hy_Ioo_yt.1, hy_Ioo_yt.2.le⟩
  have hbd_ys := hM_bd y_star hy_star y hy_Ioo_ys hy.1
  have hbd_yt := hM_bd y_tilde hy_tilde y hy_Ioo_yt hy.1
  have hG_ys : η_ab / 2 ≤ epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) := by
    linarith [hG_ab y hy]
  have hc_ys : c_lo ≤ lphLeftRho γ y_star y :=
    rho_ge_of_epG_ge (η := η_ab / 2) hγ1 (half_pos hη_ab) hρ_ys_pos hG_ys
  have hG_diff := hr_G (y, lphLeftRho γ y_tilde y, lphLeftOmega γ y_tilde y)
    ⟨hy, ⟨hρ_yt_pos.le, hbd_yt.1⟩, abs_le.mp hbd_yt.2⟩
    (y, lphLeftRho γ y_star y, lphLeftOmega γ y_star y)
    ⟨hy, ⟨hρ_ys_pos.le, hbd_ys.1⟩, abs_le.mp hbd_ys.2⟩
    (by rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff, max_lt_iff]
        exact ⟨hr_G_pos, h_c0.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
          h_c0.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
  rw [Real.dist_eq] at hG_diff
  have hG_yt : η_ab / 2 ≤ epG γ y (lphLeftRho γ y_tilde y) (lphLeftOmega γ y_tilde y) := by
    linarith [hG_ab y hy, (abs_lt.mp hG_diff).1]
  have hc_yt : c_lo ≤ lphLeftRho γ y_tilde y :=
    rho_ge_of_epG_ge (η := η_ab / 2) hγ1 (half_pos hη_ab) hρ_yt_pos hG_yt
  have hder := hr_rhs (y, lphLeftRho γ y_tilde y, lphLeftOmega γ y_tilde y)
    ⟨⟨hy, ⟨hc_yt, hbd_yt.1⟩, abs_le.mp hbd_yt.2⟩, hG_yt⟩
    (y, lphLeftRho γ y_star y, lphLeftOmega γ y_star y)
    ⟨⟨hy, ⟨hc_ys, hbd_ys.1⟩, abs_le.mp hbd_ys.2⟩, hG_ys⟩
    (by rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff, max_lt_iff]
        exact ⟨hr_rhs_pos, h_c0.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
          h_c0.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hder
  exact ⟨h_c0.1.trans_le (min_le_left _ _), h_c0.2.trans_le (min_le_left _ _), hder.1, hder.2⟩

/-- Concrete non-vacuity witness at $\gamma = 7/6$: $s(y_f(7/6)) = 0$ and
$y_f(7/6) \in \mathcal{X}(7/6)$. -/
theorem witness_sonicContinuity :
    sonicTime (7 / 6) (farFieldSonicPoint (7 / 6)) = 0 ∧
      farFieldSonicPoint (7 / 6) ∈ sonicSetX (7 / 6) :=
  ⟨sonicTime_farField (by norm_num) (by norm_num),
    farFieldSonicPoint_mem_sonicSetX (by norm_num) (by norm_num)⟩

end SonicContinuity

end Papers.arxiv_2107_12056

end
