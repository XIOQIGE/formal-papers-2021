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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2107_12056.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2107_12056.NonSonicODE

/-!
# Subsonic Left-Trajectory Positivity, Uniform A Priori Bounds, and Left Extension

This module formalizes the general subsonic left-trajectory estimates and uniform local left
extension of Section 4.1 in `arXiv:2107.12056v1` under standard Lean axioms, stated directly on
canonical `IsEulerPoissonSolOn` and `IsSubsonicOn` trajectories.

## Main declarations

- `isEulerPoissonSolOn_mono_sub`: restriction of `IsEulerPoissonSolOn` to any subset.
- `subsonic_log_rho_bound`: logarithmic density oscillation and positive lower bound on compact
  subsonic intervals (`\label{L:RHOPOSITIVE}`).
- `subsonic_omega_neg_and_rho_lt_of_omega_zero`: left invariance of $\{\omega < 0\}$ and strict
  monotonicity of $\rho$ below a zero of $\omega$ (`\label{lemma:trivialinvariance}`).
- `subsonic_cube_mul_rho_mul_omega_lt`: strict monotonicity of $y^3 \rho(y) \omega(y)$ and the
  momentum upper bound (`\label{ineq:rhoupper1}`).
- `exists_subsonic_apriori_bounds`: uniform-in-$y_*$ subsonic a priori bounds on $\rho(y)$ and
  $|\omega(y)|$ for every $\alpha > \frac{4 - 3\gamma}{\gamma - 1}$ (`\label{lemma:apriori}`).
- `rho_ge_of_epG_ge`, `glue_isEulerPoissonSolOn_Icc`: explicit density lower bound from a uniform
  subsonicity gap $G \ge \eta > 0$ and $C^1$ gluing of non-sonic solutions across an interior
  point.
- `exists_subsonic_left_extension`: uniform left extension from any point $y_0 > 0$ where
  $G(y_0, \rho(y_0), \omega(y_0)) \ge \eta > 0$ (`\label{lemma:extension}`).
- `witness_subsonic_estimates_friedman`: concrete witness instantiating the subsonic bounds on
  the Friedman solution on $(0, y_F(7/6))$.

## Source correspondence

Corresponds to Section 4.1 of `arXiv:2107.12056v1` (Lemmas 4.3–4.6).
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2107_12056

/-! ### 1. Logarithmic Density Bound and Left Invariance of $\{\omega < 0\}$ -/

section PositivityAndInvariance

/-- Restriction of a non-sonic Euler-Poisson solution `IsEulerPoissonSolOn` from $S$ to any subset
$T \subseteq S$. -/
theorem isEulerPoissonSolOn_mono_sub {γ : ℝ} {S T : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hTS : T ⊆ S) : IsEulerPoissonSolOn γ T ρ ω := by
  rw [isEulerPoissonSolOn_def] at hsol ⊢
  refine ⟨hsol.1.mono hTS, hsol.2.1.mono hTS, fun y hy ↦ ?_⟩
  rcases hsol.2.2 y (hTS hy) with ⟨hy0, hρ, hG, hdρ, hdω⟩
  exact ⟨hy0, hρ, hG, hdρ.mono hTS, hdω.mono hTS⟩

private lemma continuousOn_epG_of_sol {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) : ContinuousOn (fun y ↦ epG γ y (ρ y) (ω y)) S := by
  have hrpow : ContinuousOn (fun y ↦ ρ y ^ (γ - 1)) S := fun y hy ↦
    (Real.continuousAt_rpow_const (ρ y) (γ - 1)
      (Or.inl (hsol.2.2 y hy).2.1.ne')).comp_continuousWithinAt (hsol.1.continuousOn y hy)
  exact ((continuousOn_const.mul hrpow).sub
    ((continuousOn_pow 2).mul (hsol.2.1.continuousOn.pow 2))).congr
    fun y _ ↦ epG_def γ y (ρ y) (ω y)

private lemma continuousOn_epH_of_sol {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) : ContinuousOn (fun y ↦ epH γ (ρ y) (ω y)) S := by
  have hωc := hsol.2.1.continuousOn
  exact ((((continuousOn_const.mul (hωc.pow 2)).add (continuousOn_const.mul hωc)).add
    continuousOn_const).sub ((continuousOn_const.mul hsol.1.continuousOn).mul hωc)).congr
    fun y _ ↦ epH_def γ (ρ y) (ω y)

/-- **Logarithmic density oscillation and positive lower bound on compact subsonic intervals**
(`\label{L:RHOPOSITIVE}`): along any non-sonic subsonic solution $(\rho, \omega)$ on $[y_1, y_2]$
with $0 < y_1 \le y_2$, the variation of $\log \rho$ is controlled by the integral of
$|y \, h(\rho(y), \omega(y)) / G(y, \rho(y), \omega(y))|$, yielding an explicit strictly positive
lower bound for $\rho(y)$ on $[y_1, y_2]$. -/
theorem subsonic_log_rho_bound {γ y₁ y₂ : ℝ} {ρ ω : ℝ → ℝ}
    (hy₁ : 0 < y₁) (hy₁₂ : y₁ ≤ y₂)
    (hsol : IsEulerPoissonSolOn γ (Set.Icc y₁ y₂) ρ ω)
    (hsub : IsSubsonicOn γ (Set.Icc y₁ y₂) ρ ω) :
    let I : ℝ := ∫ y in y₁..y₂, |y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)|
    |Real.log (ρ y₁) - Real.log (ρ y₂)| ≤ I ∧
      ∀ y ∈ Set.Icc y₁ y₂, 0 < ρ y ∧ ρ y₂ * Real.exp (-I) ≤ ρ y := by
  intro I
  let f : ℝ → ℝ := fun y ↦ y * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)
  have hf_cont : ContinuousOn f (Set.Icc y₁ y₂) :=
    (continuousOn_id.mul (continuousOn_epH_of_sol hsol)).div (continuousOn_epG_of_sol hsol)
      fun y hy ↦ (hsub y hy).ne'
  have hlog_cont : ContinuousOn (fun y ↦ Real.log (ρ y)) (Set.Icc y₁ y₂) := fun y hy ↦
    (Real.continuousAt_log (hsol.2.2 y hy).2.1.ne').comp_continuousWithinAt
      (hsol.1.continuousOn y hy)
  have hlog_deriv : ∀ y ∈ Set.Ioo y₁ y₂, HasDerivAt (fun t ↦ Real.log (ρ t)) (f y) y := by
    intro y hy
    have hρpos : 0 < ρ y := (hsol.2.2 y (Ioo_subset_Icc_self hy)).2.1
    obtain ⟨hdρ, _⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Icc_mem_nhds hy.1 hy.2)
    refine ((Real.hasDerivAt_log hρpos.ne').comp y hdρ).congr_deriv ?_
    dsimp [f]; rw [epRhoRHS_def]; field_simp [hρpos.ne', (hy₁.trans hy.1).ne']
  have hbound_sub :
      ∀ a b : ℝ, y₁ ≤ a → a ≤ b → b ≤ y₂ → |Real.log (ρ a) - Real.log (ρ b)| ≤ I := by
    intro a b h1a hab hb2
    have hsub_ab : Set.Icc a b ⊆ Set.Icc y₁ y₂ := Icc_subset_Icc h1a hb2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hlog_cont.mono hsub_ab)
      (fun y hy ↦ hlog_deriv y ⟨lt_of_le_of_lt h1a hy.1, lt_of_lt_of_le hy.2 hb2⟩)
      ((hf_cont.mono hsub_ab).intervalIntegrable_of_Icc hab)
    have h1 : IntervalIntegrable (fun y ↦ |f y|) volume y₁ a :=
      (hf_cont.abs.mono (Icc_subset_Icc le_rfl (hab.trans hb2))).intervalIntegrable_of_Icc h1a
    have h2 : IntervalIntegrable (fun y ↦ |f y|) volume a b :=
      (hf_cont.abs.mono hsub_ab).intervalIntegrable_of_Icc hab
    have h3 : IntervalIntegrable (fun y ↦ |f y|) volume b y₂ :=
      (hf_cont.abs.mono (Icc_subset_Icc (h1a.trans hab) le_rfl)).intervalIntegrable_of_Icc hb2
    have hnn1 : 0 ≤ ∫ y in y₁..a, |f y| := integral_nonneg h1a fun _ _ ↦ abs_nonneg _
    have hnn3 : 0 ≤ ∫ y in b..y₂, |f y| := integral_nonneg hb2 fun _ _ ↦ abs_nonneg _
    have hs1 := integral_add_adjacent_intervals h1 h2
    have hs2 := integral_add_adjacent_intervals (h1.trans h2) h3
    rw [abs_sub_comm, ← hftc]
    exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (by dsimp [I, f] at hs1 hs2 ⊢; linarith)
  refine ⟨hbound_sub y₁ y₂ le_rfl hy₁₂ le_rfl, fun y hy ↦ ?_⟩
  have hρy : 0 < ρ y := (hsol.2.2 y hy).2.1
  have hρ2 : 0 < ρ y₂ := (hsol.2.2 y₂ ⟨hy₁₂, le_rfl⟩).2.1
  have hexp : Real.exp (Real.log (ρ y₂) - I) ≤ Real.exp (Real.log (ρ y)) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound_sub y y₂ hy.1 hy.2 le_rfl)).1])
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hρ2, Real.exp_log hρy] at hexp
  exact ⟨hρy, hexp⟩

private lemma quad_epH_pos {γ x : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < 2 * x ^ 2 + (γ - 1) * x + (γ - 1) * (2 - γ) := by
  have h1 : 0 ≤ 2 * (x + (γ - 1) / 4) ^ 2 := by positivity
  have h2 : 0 < (γ - 1) * (17 - 9 * γ) / 8 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  linarith [show 2 * x ^ 2 + (γ - 1) * x + (γ - 1) * (2 - γ) =
    2 * (x + (γ - 1) / 4) ^ 2 + (γ - 1) * (17 - 9 * γ) / 8 by ring]

private lemma epH_pos_of_omega_neg {γ ρ ω : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hρ : 0 < ρ) (hω : ω < 0) : 0 < epH γ ρ ω := by
  rw [epH_def]
  have hterm : 4 * π / (4 - 3 * γ) * ρ * ω < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (div_pos (by positivity) (by linarith)) hρ) hω
  linarith [quad_epH_pos hγ1 hγ2 (x := ω)]

private lemma eventually_lt_nhdsLT_of_hasDerivAt_pos {f : ℝ → ℝ} {d z : ℝ}
    (hd : HasDerivAt f d z) (hd_pos : 0 < d) : ∀ᶠ t in 𝓝[<] z, f t < f z := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono z fun t (ht : t ∈ Set.Iio z) ↦ ht.ne)
  filter_upwards [h1.eventually (Ioi_mem_nhds hd_pos), self_mem_nhdsWithin] with t hsl hlt
  rw [slope_def_field] at hsl; by_contra hge; push Not at hge
  linarith [div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_neg.mpr hlt).le]

private lemma eventually_gt_nhdsGT_of_hasDerivAt_pos {f : ℝ → ℝ} {d z : ℝ}
    (hd : HasDerivAt f d z) (hd_pos : 0 < d) : ∀ᶠ t in 𝓝[>] z, f z < f t := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono z fun t (ht : t ∈ Set.Ioi z) ↦ ht.ne')
  filter_upwards [h1.eventually (Ioi_mem_nhds hd_pos), self_mem_nhdsWithin] with t hsl hgt
  rw [slope_def_field] at hsl; linarith [(lt_div_iff₀ (sub_pos.mpr hgt)).mp hsl]

/-- **Left invariance of $\{\omega < 0\}$ and density monotonicity**
(`\label{lemma:trivialinvariance}`): along any subsonic solution $(\rho, \omega)$ on $(a, b)$
with $0 \le a$ and $y_0 \in (a, b)$, if $\omega(y_0) = 0$ then $\omega(y) < 0$ and
$\rho(y) < \rho(y_0)$ for all $y \in (a, y_0)$. -/
theorem subsonic_omega_neg_and_rho_lt_of_omega_zero {γ a b y₀ : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (ha : 0 ≤ a) (hy₀ : y₀ ∈ Set.Ioo a b)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo a b) ρ ω)
    (hsub : IsSubsonicOn γ (Set.Ioo a b) ρ ω) (hω₀ : ω y₀ = 0) :
    ∀ y ∈ Set.Ioo a y₀, ω y < 0 ∧ ρ y < ρ y₀ := by
  have hdω_zero : ∀ z ∈ Set.Ioo a b, ω z = 0 → HasDerivAt ω ((4 - 3 * γ) / z) z :=
    fun z hz hωz ↦
      ((hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ioo_mem_nhds hz.1 hz.2)).2).congr_deriv
        (by rw [epOmegaRHS_def, hωz]; ring)
  have hno_pos : ∀ y ∈ Set.Ioo a y₀, ¬ (0 < ω y) := by
    intro y hy hωy_pos
    let S : Set ℝ := Set.Icc y y₀ ∩ ω ⁻¹' Set.Iic 0
    have hS_ne : S.Nonempty := ⟨y₀, ⟨hy.2.le, le_rfl⟩, hω₀.le⟩
    have hS_bdd : BddBelow S := ⟨y, fun _ ht ↦ ht.1.1⟩
    let z : ℝ := sInf S
    have hz_Icc : z ∈ Set.Icc y y₀ :=
      ⟨le_csInf hS_ne fun _ ht ↦ ht.1.1, csInf_le hS_bdd ⟨⟨hy.2.le, le_rfl⟩, hω₀.le⟩⟩
    have hz_Ioo : z ∈ Set.Ioo a b :=
      ⟨lt_of_lt_of_le hy.1 hz_Icc.1, lt_of_le_of_lt hz_Icc.2 hy₀.2⟩
    have hω_cont : ContinuousOn ω (Set.Icc y y₀) :=
      hsol.2.1.continuousOn.mono fun t ht ↦
        ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hy₀.2⟩
    have hz_S : z ∈ S :=
      (hω_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem hS_ne hS_bdd
    have hy_lt_z : y < z :=
      (eq_or_lt_of_le hz_Icc.1).elim (fun h ↦ by linarith [show ω y ≤ 0 from h ▸ hz_S.2]) id
    have hω_pos_lt : ∀ t ∈ Set.Ico y z, 0 < ω t := fun t ht ↦ by
      by_contra hle; push Not at hle
      linarith [csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hz_Icc.2⟩, hle⟩, ht.2]
    have hωz_nn : 0 ≤ ω z := ContinuousWithinAt.closure_le (s := Set.Ico y z)
      (by rw [closure_Ico hy_lt_z.ne]; exact ⟨hy_lt_z.le, le_rfl⟩) continuousWithinAt_const
      ((hω_cont z hz_Icc).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hz_Icc.2⟩)
      fun t ht ↦ (hω_pos_lt t ht).le
    have hωz : ω z = 0 := le_antisymm hz_S.2 hωz_nn
    obtain ⟨t, ht_lt, ht_Ico⟩ :=
      ((eventually_lt_nhdsLT_of_hasDerivAt_pos (hdω_zero z hz_Ioo hωz)
        (div_pos (by linarith) (lt_of_le_of_lt ha hz_Ioo.1))).and
        (Ico_mem_nhdsLT hy_lt_z)).exists
    linarith [hω_pos_lt t ht_Ico, hωz]
  have hω_neg : ∀ y ∈ Set.Ioo a y₀, ω y < 0 := fun y hy ↦ by
    rcases lt_trichotomy (ω y) 0 with hneg | hzero | hpos
    · exact hneg
    · obtain ⟨t, ht_gt, ht_Ioo⟩ := ((eventually_gt_nhdsGT_of_hasDerivAt_pos
        (hdω_zero y ⟨hy.1, hy.2.trans hy₀.2⟩ hzero)
        (div_pos (by linarith) (lt_of_le_of_lt ha hy.1))).and (Ioo_mem_nhdsGT hy.2)).exists
      exact absurd (hzero ▸ ht_gt) (hno_pos t ⟨hy.1.trans ht_Ioo.1, ht_Ioo.2⟩)
    · exact absurd hpos (hno_pos y hy)
  intro y hy
  refine ⟨hω_neg y hy, ?_⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ρ (fun t ↦ epRhoRHS γ t (ρ t) (ω t)) hy.2
    (hsol.1.continuousOn.mono fun t ht ↦
      ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hy₀.2⟩)
    fun t ht ↦ (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol
      (Ioo_mem_nhds (hy.1.trans ht.1) (ht.2.trans hy₀.2))).1
  have hc_ab : c ∈ Set.Ioo a b := ⟨hy.1.trans hc.1, hc.2.trans hy₀.2⟩
  have hpos_c : 0 < epRhoRHS γ c (ρ c) (ω c) := by
    rw [epRhoRHS_def]
    exact div_pos (mul_pos (mul_pos (lt_of_le_of_lt ha hc_ab.1) (hsol.2.2 c hc_ab).2.1)
      (epH_pos_of_omega_neg hγ1 hγ2 (hsol.2.2 c hc_ab).2.1 (hω_neg c ⟨hy.1.trans hc.1, hc.2⟩)))
      (hsub c hc_ab)
  rw [hslope] at hpos_c; linarith [(lt_div_iff₀ (sub_pos.mpr hy.2)).mp hpos_c]

end PositivityAndInvariance

/-! ### 2. Momentum Monotonicity and Uniform Subsonic A Priori Bounds -/

section AprioriBounds

/-- **Momentum monotonicity and upper bound** (`\label{ineq:rhoupper1}`): along any non-sonic
solution $(\rho, \omega)$ on $(a, y_*)$ continuous up to $y_*$, $y \mapsto y^3 \rho(y) \omega(y)$
is strictly increasing on $(a, y_*]$, so $\rho(y)\omega(y) < \rho(y_*)\omega(y_*) y_*^3 / y^3$ for
every $y \in (a, y_*)$. -/
theorem subsonic_cube_mul_rho_mul_omega_lt {γ a y_star : ℝ} {ρ ω : ℝ → ℝ}
    (hγ2 : γ < 4 / 3) (ha : 0 ≤ a)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo a y_star) ρ ω)
    (hρ_cont : ContinuousOn ρ (Set.Ioc a y_star))
    (hω_cont : ContinuousOn ω (Set.Ioc a y_star)) :
    ∀ y ∈ Set.Ioo a y_star, ρ y * ω y < ρ y_star * ω y_star * y_star ^ 3 / y ^ 3 := by
  intro y hy
  let F : ℝ → ℝ := fun z ↦ z ^ 3 * ρ z * ω z
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun z ↦ (4 - 3 * γ) * z ^ 2 * ρ z) hy.2
    (((continuousOn_pow 3).mul (hρ_cont.mono (Icc_subset_Ioc_left hy.1))).mul
      (hω_cont.mono (Icc_subset_Ioc_left hy.1)))
    fun z hz ↦ hasDerivAt_cube_mul_rho_mul_omega hsol (Ioo_mem_nhds (hy.1.trans hz.1) hz.2)
  have hc_Ioo : c ∈ Set.Ioo a y_star := ⟨hy.1.trans hc.1, hc.2⟩
  have hpos_c : 0 < (4 - 3 * γ) * c ^ 2 * ρ c :=
    mul_pos (mul_pos (by linarith) (sq_pos_of_pos (lt_of_le_of_lt ha hc_Ioo.1)))
      (hsol.2.2 c hc_Ioo).2.1
  rw [hslope] at hpos_c
  have hF_lt : F y < F y_star := by linarith [(lt_div_iff₀ (sub_pos.mpr hy.2)).mp hpos_c]
  rw [lt_div_iff₀ (pow_pos (lt_of_le_of_lt ha hy.1) 3)]; dsimp [F] at hF_lt; linarith

private lemma sonic_rho_mul_omega_cube_bounds {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ m₀ M₀ : ℝ, 0 < m₀ ∧ m₀ ≤ M₀ ∧
      ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
        m₀ ≤ sonicRho0 γ y_star * sonicOmega0 γ y_star * y_star ^ 3 ∧
        sonicRho0 γ y_star * sonicOmega0 γ y_star * y_star ^ 3 ≤ M₀ := by
  let S := Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)
  let f : ℝ → ℝ := fun y ↦ sonicRho0 γ y * sonicOmega0 γ y * y ^ 3
  have hS_ne : S.Nonempty :=
    ⟨farFieldSonicPoint γ, le_rfl, (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le⟩
  have hf_cont : ContinuousOn f S :=
    ((sonicRho0_continuousOn hγ1 hγ2).mul (sonicOmega0_continuousOn hγ1 hγ2)).mul
      (continuousOn_pow 3)
  obtain ⟨y_min, hy_min, hmin⟩ := isCompact_Icc.exists_isMinOn hS_ne hf_cont
  obtain ⟨y_max, hy_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hS_ne hf_cont
  exact ⟨f y_min, f y_max, mul_pos (mul_pos (sonicRho0_pos hγ1 hγ2 hy_min)
    (sonicOmega0_pos hγ1 hγ2 hy_min))
    (pow_pos (lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_min.1) 3),
    hmin hy_max, fun y hy ↦ ⟨hmin hy, hmax hy⟩⟩

private lemma omega_abs_le_of_subsonic_rho_lt {γ y ρ ω C α : ℝ}
    (hγ1 : 1 < γ) (hy : 0 < y) (hC : 0 < C)
    (hG : 0 < epG γ y ρ ω) (hρ_pos : 0 < ρ) (hρ_lt : ρ < C / y ^ (3 + α)) :
    |ω| ≤ Real.sqrt γ * C ^ ((γ - 1) / 2) / y ^ (1 + (3 + α) * (γ - 1) / 2) := by
  have hγpos : 0 < γ := by linarith
  have hsq_le : y ^ 2 * ω ^ 2 ≤ γ * ρ ^ (γ - 1) := by rw [epG_def] at hG; linarith
  set R : ℝ := Real.sqrt γ * C ^ ((γ - 1) / 2) / y ^ (1 + (3 + α) * (γ - 1) / 2)
  have hR_nn : 0 ≤ R := by positivity
  have hsq_R : R ^ 2 = γ * (C / y ^ (3 + α)) ^ (γ - 1) / y ^ 2 := by
    dsimp [R]
    rw [div_pow, mul_pow, Real.sq_sqrt hγpos.le, Real.div_rpow hC.le (Real.rpow_nonneg hy.le _),
      ← Real.rpow_natCast (C ^ _) 2, ← Real.rpow_mul hC.le,
      ← Real.rpow_natCast (y ^ _) 2, ← Real.rpow_mul hy.le, ← Real.rpow_mul hy.le,
      show ((γ - 1) / 2) * (2 : ℕ) = γ - 1 by push_cast; ring,
      show (1 + (3 + α) * (γ - 1) / 2) * (2 : ℕ) = 2 + (3 + α) * (γ - 1) by push_cast; ring,
      Real.rpow_add hy, Real.rpow_two]
    field_simp [(sq_pos_of_pos hy).ne', (Real.rpow_pos_of_pos hy _).ne']
  have hωsq : |ω| ^ 2 ≤ R ^ 2 := by
    rw [sq_abs, hsq_R, le_div_iff₀ (sq_pos_of_pos hy), mul_comm (ω ^ 2) (y ^ 2)]
    exact hsq_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hρ_pos.le hρ_lt.le (by linarith)) hγpos.le)
  nlinarith [sq_nonneg (|ω| - R), abs_nonneg ω]

private lemma rpow_neg_two_sub_gamma_ge {γ y y₂ δ c_star α : ℝ} {ρ ω : ℝ → ℝ}
    (hγ2 : γ < 4 / 3) (hy_pos : 0 < y) (hyy₂ : y < y₂) (hα_pos : 0 < α)
    (hsol : IsEulerPoissonSolOn γ (Set.Ico y y₂) ρ ω)
    (hρ_cont : ContinuousOn ρ (Set.Icc y y₂)) (hρ₂_pos : 0 < ρ y₂)
    (hdiff : ∀ t ∈ Set.Ioo y y₂, -(c_star * δ * t ^ (α + 1) * ρ t ^ (3 - γ)) ≤
      epRhoRHS γ t (ρ t) (ω t)) :
    ρ y₂ ^ (-(2 - γ)) - δ * c_star * (2 - γ) / (2 + α) * y₂ ^ (2 + α) +
        δ * c_star * (2 - γ) / (2 + α) * y ^ (2 + α) ≤ ρ y ^ (-(2 - γ)) := by
  let ψ : ℝ → ℝ := fun t ↦ ρ t ^ (-(2 - γ)) - δ * c_star * (2 - γ) / (2 + α) * t ^ (2 + α)
  have hρ_pos_Icc : ∀ t ∈ Set.Icc y y₂, 0 < ρ t := fun t ht ↦
    (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ hρ₂_pos) (fun h ↦ (hsol.2.2 t ⟨ht.1, h⟩).2.1)
  have hψ_cont : ContinuousOn ψ (Set.Icc y y₂) := by
    have h1 : ContinuousOn (fun t ↦ ρ t ^ (-(2 - γ))) (Set.Icc y y₂) := fun t ht ↦
      (Real.continuousAt_rpow_const (ρ t) (-(2 - γ))
        (Or.inl (hρ_pos_Icc t ht).ne')).comp_continuousWithinAt (hρ_cont t ht)
    have h2 : ContinuousOn (fun t : ℝ ↦ t ^ (2 + α)) (Set.Icc y y₂) := fun t ht ↦
      (Real.continuousAt_rpow_const t (2 + α)
        (Or.inl (lt_of_lt_of_le hy_pos ht.1).ne')).continuousWithinAt
    exact h1.sub (continuousOn_const.mul h2)
  have hψ_deriv : ∀ t ∈ Set.Ioo y y₂,
      HasDerivAt ψ (-(2 - γ) * ρ t ^ (-(3 - γ)) * epRhoRHS γ t (ρ t) (ω t) -
        δ * c_star * (2 - γ) * t ^ (α + 1)) t := by
    intro t ht
    have hρt : 0 < ρ t := (hsol.2.2 t ⟨ht.1.le, ht.2⟩).2.1
    obtain ⟨hdρ, _⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ico_mem_nhds ht.1 ht.2)
    refine (((Real.hasDerivAt_rpow_const (p := -(2 - γ))
      (Or.inl hρt.ne')).comp t hdρ).congr_deriv
      (by rw [show -(2 - γ) - 1 = -(3 - γ) by ring])).sub
      ((((Real.hasDerivAt_rpow_const (p := 2 + α)
        (Or.inl (hy_pos.trans ht.1).ne')).const_mul _).congr_deriv
        (by rw [show 2 + α - 1 = α + 1 by ring]; field_simp [(show 2 + α ≠ 0 by linarith)])))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ hyy₂ hψ_cont hψ_deriv
  have hρc : 0 < ρ c := (hsol.2.2 c ⟨hc.1.le, hc.2⟩).2.1
  have hrc_mul : ρ c ^ (-(3 - γ)) * ρ c ^ (3 - γ) = 1 := by
    rw [← Real.rpow_add hρc, neg_add_cancel, Real.rpow_zero]
  have hnonpos : (ψ y₂ - ψ y) / (y₂ - y) ≤ 0 := by
    rw [← hslope]
    have hmul := mul_le_mul_of_nonneg_left (hdiff c hc)
      (mul_nonneg (show 0 ≤ 2 - γ by linarith) (Real.rpow_nonneg hρc.le (-(3 - γ))))
    have hsimp : (2 - γ) * ρ c ^ (-(3 - γ)) * -(c_star * δ * c ^ (α + 1) * ρ c ^ (3 - γ)) =
        -(δ * c_star * (2 - γ) * c ^ (α + 1)) := by
      calc _ = -(δ * c_star * (2 - γ) * c ^ (α + 1)) * (ρ c ^ (-(3 - γ)) * ρ c ^ (3 - γ)) := by
                ring
        _ = _ := by rw [hrc_mul, mul_one]
    linarith
  have := (div_nonpos_iff.mp hnonpos).resolve_left fun h ↦ by linarith [h.2, hyy₂]
  dsimp [ψ] at this; linarith [this.1]

private lemma subsonic_step3_diff_bound {γ α m₀ yF c_star δ t ρ_t ω_t : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hα_pos : 0 < α) (hm₀ : 0 < m₀) (hyF : 0 < yF)
    (ht_pos : 0 < t) (ht_le : t ≤ yF) (hδ_pos : 0 < δ) (hρ_pos : 0 < ρ_t) (hω_pos : 0 < ω_t)
    (hω_lt : ω_t < δ * t ^ α) (hρ_gt : m₀ / (2 * δ) / t ^ (3 + α) < ρ_t)
    (hG_pos : 0 < epG γ t ρ_t ω_t) (hc_star : c_star = 8 * π / (γ * (4 - 3 * γ)))
    (hδ_B₂ : δ ^ (γ + 1) ≤ γ / 2 * (m₀ / 2) ^ (γ - 1) / yF ^ (2 + (3 + α) * (γ - 1) + 2 * α)) :
    -(c_star * δ * t ^ (α + 1) * ρ_t ^ (3 - γ)) ≤ epRhoRHS γ t ρ_t ω_t := by
  have hγpos : 0 < γ := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hG_ge : γ / 2 * ρ_t ^ (γ - 1) ≤ epG γ t ρ_t ω_t := by
    rw [epG_def]
    have h1 : t ^ 2 * ω_t ^ 2 ≤ δ ^ 2 * t ^ (2 + 2 * α) := by
      have hpow : t ^ 2 * (t ^ α) ^ 2 = t ^ (2 + 2 * α) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_add ht_pos]; push_cast; ring_nf
      calc t ^ 2 * ω_t ^ 2 ≤ t ^ 2 * (δ * t ^ α) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        _ = δ ^ 2 * t ^ (2 + 2 * α) := by rw [← hpow]; ring
    have hkey : δ ^ 2 * t ^ (2 + 2 * α) ≤ γ / 2 * (m₀ / (2 * δ) / t ^ (3 + α)) ^ (γ - 1) := by
      have hrew : (m₀ / (2 * δ) / t ^ (3 + α)) ^ (γ - 1) =
          (m₀ / 2) ^ (γ - 1) / (δ ^ (γ - 1) * t ^ ((3 + α) * (γ - 1))) := by
        rw [show m₀ / (2 * δ) / t ^ (3 + α) = (m₀ / 2) / (δ * t ^ (3 + α)) by ring,
          Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hδ_pos.le (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
      rw [hrew, ← mul_div_assoc, le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hδ_pos _)
        (Real.rpow_pos_of_pos ht_pos _))]
      have hδc : δ ^ 2 * δ ^ (γ - 1) = δ ^ (γ + 1) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ_pos]; norm_num; ring_nf
      have htc : t ^ (2 + 2 * α) * t ^ ((3 + α) * (γ - 1)) =
          t ^ (2 + (3 + α) * (γ - 1) + 2 * α) := by rw [← Real.rpow_add ht_pos]; ring_nf
      rw [show δ ^ 2 * t ^ (2 + 2 * α) * (δ ^ (γ - 1) * t ^ ((3 + α) * (γ - 1))) =
        (δ ^ 2 * δ ^ (γ - 1)) * (t ^ (2 + 2 * α) * t ^ ((3 + α) * (γ - 1))) by ring, hδc, htc]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le ht_le (by positivity))
        (Real.rpow_nonneg hδ_pos.le _)).trans
        ((le_div_iff₀ (Real.rpow_pos_of_pos hyF _)).mp hδ_B₂)
    have h2 : (m₀ / (2 * δ) / t ^ (3 + α)) ^ (γ - 1) ≤ ρ_t ^ (γ - 1) :=
      Real.rpow_le_rpow (by positivity) hρ_gt.le (by linarith)
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ γ / 2 by linarith)]
  have hH_ge : -(4 * π / (4 - 3 * γ) * δ * t ^ α * ρ_t) ≤ epH γ ρ_t ω_t := by
    rw [epH_def]
    have hmul := mul_le_mul_of_nonneg_left hω_lt.le
      (show 0 ≤ 4 * π / (4 - 3 * γ) * ρ_t by positivity)
    linarith [quad_epH_pos hγ1 hγ2 (x := ω_t),
      show 4 * π / (4 - 3 * γ) * ρ_t * (δ * t ^ α) =
        4 * π / (4 - 3 * γ) * δ * t ^ α * ρ_t by ring]
  rw [epRhoRHS_def, le_div_iff₀ hG_pos]
  have h1 : -(4 * π / (4 - 3 * γ) * δ * t ^ (α + 1) * ρ_t ^ 2) ≤ t * ρ_t * epH γ ρ_t ω_t := by
    have hpow : t * t ^ α = t ^ (α + 1) := by rw [mul_comm, Real.rpow_add_one ht_pos.ne']
    exact (by rw [← hpow]; ring : _ = t * ρ_t * -(4 * π / (4 - 3 * γ) * δ * t ^ α * ρ_t)).trans_le
      (mul_le_mul_of_nonneg_left hH_ge (mul_pos ht_pos hρ_pos).le)
  have h2 : -(c_star * δ * t ^ (α + 1) * ρ_t ^ (3 - γ)) * epG γ t ρ_t ω_t ≤
      -(4 * π / (4 - 3 * γ) * δ * t ^ (α + 1) * ρ_t ^ 2) := by
    have hc_pos : 0 < c_star := by rw [hc_star]; exact div_pos (by positivity) (mul_pos hγpos h43)
    have hmul := mul_le_mul_of_nonneg_left hG_ge (mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le
      hδ_pos.le) (Real.rpow_nonneg ht_pos.le (α + 1))) (Real.rpow_nonneg hρ_pos.le (3 - γ)))
    have hρpow : ρ_t ^ (3 - γ) * ρ_t ^ (γ - 1) = ρ_t ^ 2 := by
      rw [← Real.rpow_add hρ_pos, show 3 - γ + (γ - 1) = (2 : ℕ) by push_cast; ring,
        Real.rpow_natCast]
    have hsimpl : c_star * δ * t ^ (α + 1) * ρ_t ^ (3 - γ) * (γ / 2 * ρ_t ^ (γ - 1)) =
        4 * π / (4 - 3 * γ) * δ * t ^ (α + 1) * ρ_t ^ 2 := by
      rw [hc_star, show 8 * π / (γ * (4 - 3 * γ)) * δ * t ^ (α + 1) * ρ_t ^ (3 - γ) *
          (γ / 2 * ρ_t ^ (γ - 1)) = (8 * π / (γ * (4 - 3 * γ)) * (γ / 2)) * δ * t ^ (α + 1) *
          (ρ_t ^ (3 - γ) * ρ_t ^ (γ - 1)) by ring, hρpow]
      field_simp [hγpos.ne', h43.ne']; ring
    linarith
  exact h2.trans h1

private lemma subsonic_step3_half_cancel {γ α M₀ yF c_star δ y₂ ρ₂ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hα_pos : 0 < α) (hM₀ : 0 < M₀) (hyF : 0 < yF)
    (hc_star : 0 < c_star) (hδ_pos : 0 < δ) (hy₂_pos : 0 < y₂) (hy₂_le : y₂ ≤ yF)
    (hρ₂_pos : 0 < ρ₂) (hρ₂_hi : ρ₂ ≤ M₀ / δ / y₂ ^ (3 + α))
    (hexp : 0 < 2 + α - (3 + α) * (2 - γ))
    (hδ_B₃ : δ ^ (γ - 1) ≤ 1 / (2 * (M₀ ^ (2 - γ) * (c_star * (2 - γ) / (2 + α)) *
      yF ^ (2 + α - (3 + α) * (2 - γ))))) :
    δ * c_star * (2 - γ) / (2 + α) * y₂ ^ (2 + α) ≤ (1 / 2) * ρ₂ ^ (-(2 - γ)) := by
  have h2g : 0 < 2 - γ := by linarith
  have h2a : 0 < 2 + α := by linarith
  have hρ₂_inv_ge : (δ / M₀) ^ (2 - γ) * y₂ ^ ((3 + α) * (2 - γ)) ≤ ρ₂ ^ (-(2 - γ)) := by
    have hinv := Real.rpow_le_rpow_of_nonpos hρ₂_pos hρ₂_hi (show -(2 - γ) ≤ 0 by linarith)
    have hpos_arg : 0 < M₀ / δ / y₂ ^ (3 + α) :=
      div_pos (div_pos hM₀ hδ_pos) (Real.rpow_pos_of_pos hy₂_pos _)
    have heq : (M₀ / δ / y₂ ^ (3 + α)) ^ (-(2 - γ)) =
        (δ / M₀) ^ (2 - γ) * y₂ ^ ((3 + α) * (2 - γ)) := by
      rw [Real.rpow_neg hpos_arg.le, ← Real.inv_rpow hpos_arg.le,
        show (M₀ / δ / y₂ ^ (3 + α))⁻¹ = (δ / M₀) * y₂ ^ (3 + α) by
          field_simp [hM₀.ne', hδ_pos.ne', (Real.rpow_pos_of_pos hy₂_pos _).ne'],
        Real.mul_rpow (div_nonneg hδ_pos.le hM₀.le) (Real.rpow_nonneg hy₂_pos.le _),
        ← Real.rpow_mul hy₂_pos.le]
    rwa [heq] at hinv
  have hden_pos : 0 < 2 * (M₀ ^ (2 - γ) * (c_star * (2 - γ) / (2 + α)) *
      yF ^ (2 + α - (3 + α) * (2 - γ))) :=
    mul_pos two_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hM₀ _)
      (div_pos (mul_pos hc_star h2g) h2a)) (Real.rpow_pos_of_pos hyF _))
  have h1 := (le_div_iff₀ hden_pos).mp hδ_B₃
  have h2 : 2 * (M₀ ^ (2 - γ) * (c_star * (2 - γ) / (2 + α)) *
      y₂ ^ (2 + α - (3 + α) * (2 - γ))) * δ ^ (γ - 1) ≤ 1 := by
    have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy₂_pos.le hy₂_le hexp.le)
      (mul_nonneg (Real.rpow_nonneg hM₀.le (2 - γ))
        (div_nonneg (mul_nonneg hc_star.le h2g.le) h2a.le))
    nlinarith [Real.rpow_nonneg hδ_pos.le (γ - 1)]
  have hrew_δ : δ ^ (γ - 1) * δ ^ (2 - γ) = δ := by
    rw [← Real.rpow_add hδ_pos, show γ - 1 + (2 - γ) = 1 by ring, Real.rpow_one]
  have hrew_y : y₂ ^ (2 + α - (3 + α) * (2 - γ)) * y₂ ^ ((3 + α) * (2 - γ)) = y₂ ^ (2 + α) := by
    rw [← Real.rpow_add hy₂_pos, sub_add_cancel]
  have hfac_nn : 0 ≤ δ ^ (2 - γ) / (2 * M₀ ^ (2 - γ)) * y₂ ^ ((3 + α) * (2 - γ)) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hδ_pos.le _)
      (mul_nonneg two_pos.le (Real.rpow_nonneg hM₀.le _))) (Real.rpow_nonneg hy₂_pos.le _)
  have hmul := mul_le_mul_of_nonneg_right h2 hfac_nn
  have hL : 2 * (M₀ ^ (2 - γ) * (c_star * (2 - γ) / (2 + α)) *
        y₂ ^ (2 + α - (3 + α) * (2 - γ))) * δ ^ (γ - 1) *
      (δ ^ (2 - γ) / (2 * M₀ ^ (2 - γ)) * y₂ ^ ((3 + α) * (2 - γ))) =
      δ * c_star * (2 - γ) / (2 + α) * y₂ ^ (2 + α) := by
    calc _ = (δ ^ (γ - 1) * δ ^ (2 - γ)) *
          (y₂ ^ (2 + α - (3 + α) * (2 - γ)) * y₂ ^ ((3 + α) * (2 - γ))) *
          (c_star * (2 - γ) / (2 + α)) * (2 * M₀ ^ (2 - γ) / (2 * M₀ ^ (2 - γ))) := by ring
      _ = δ * y₂ ^ (2 + α) * (c_star * (2 - γ) / (2 + α)) * 1 := by
          rw [hrew_δ, hrew_y, div_self (mul_pos two_pos (Real.rpow_pos_of_pos hM₀ _)).ne']
      _ = _ := by ring
  have hR : 1 * (δ ^ (2 - γ) / (2 * M₀ ^ (2 - γ)) * y₂ ^ ((3 + α) * (2 - γ))) =
      1 / 2 * ((δ / M₀) ^ (2 - γ) * y₂ ^ ((3 + α) * (2 - γ))) := by
    rw [Real.div_rpow hδ_pos.le hM₀.le]; ring
  linarith

/-- **Uniform subsonic a priori bounds** (`\label{lemma:apriori}`): for $\gamma \in (1, 4/3)$ and
$\alpha > \frac{4 - 3\gamma}{\gamma - 1}$, there exists $C > 0$ depending only on $\gamma$ and
$\alpha$ (independent of $y_* \in [y_f(\gamma), y_F(\gamma)]$ and $a \in [0, y_*)$) such that
every subsonic Euler-Poisson solution $(\rho, \omega)$ on $(a, y_*)$ continuous up to $y_*$ with
sonic boundary data $(\rho_0(y_*), \omega_0(y_*))$ satisfies
$\rho(y) < C / y^{3 + \alpha}$ and
$|\omega(y)| \le \sqrt{\gamma} C^{(\gamma - 1)/2} / y^{1 + (3 + \alpha)(\gamma - 1)/2}$ on
$(a, y_*)$. -/
theorem exists_subsonic_apriori_bounds {γ α : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hα : (4 - 3 * γ) / (γ - 1) < α) :
    ∃ C > 0, ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
      ∀ a ∈ Set.Ico 0 y_star, ∀ ρ ω : ℝ → ℝ,
        IsEulerPoissonSolOn γ (Set.Ioo a y_star) ρ ω →
        IsSubsonicOn γ (Set.Ioo a y_star) ρ ω →
        ContinuousOn ρ (Set.Ioc a y_star) →
        ContinuousOn ω (Set.Ioc a y_star) →
        ρ y_star = sonicRho0 γ y_star →
        ω y_star = sonicOmega0 γ y_star →
        ∀ y ∈ Set.Ioo a y_star,
          ρ y < C / y ^ (3 + α) ∧
          |ω y| ≤ Real.sqrt γ * C ^ ((γ - 1) / 2) / y ^ (1 + (3 + α) * (γ - 1) / 2) := by
  have hγpos : 0 < γ := by linarith
  have hγm1 : 0 < γ - 1 := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have h2g : 0 < 2 - γ := by linarith
  have hα_pos : 0 < α := lt_trans (div_pos h43 hγm1) hα
  have hyF_pos : 0 < friedmanSonicPoint γ := friedmanSonicPoint_pos hγ1 hγ2
  have hexp_gap : 0 < 2 + α - (3 + α) * (2 - γ) := by
    have := (div_lt_iff₀ hγm1).mp hα; nlinarith
  obtain ⟨m₀, M₀, hm₀, hmM, hC_star⟩ := sonic_rho_mul_omega_cube_bounds hγ1 hγ2
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hm₀ hmM
  let yF := friedmanSonicPoint γ
  let c_star : ℝ := 8 * π / (γ * (4 - 3 * γ))
  have hc_star : 0 < c_star := div_pos (by positivity) (mul_pos hγpos h43)
  let B₁ : ℝ := (4 - 3 * γ) / (6 * yF ^ α)
  let B₂ : ℝ := (γ / 2 * (m₀ / 2) ^ (γ - 1) / yF ^ (2 + (3 + α) * (γ - 1) + 2 * α)) ^
    (1 / (γ + 1))
  let B₃ : ℝ := (1 / (2 * (M₀ ^ (2 - γ) * (c_star * (2 - γ) / (2 + α)) *
    yF ^ (2 + α - (3 + α) * (2 - γ))))) ^ (1 / (γ - 1))
  let δ : ℝ := min (1 / 2) (min B₁ (min B₂ B₃)) / 2
  have hB₁ : 0 < B₁ := div_pos h43 (mul_pos (by norm_num) (Real.rpow_pos_of_pos hyF_pos _))
  have hB₂ : 0 < B₂ := Real.rpow_pos_of_pos (div_pos
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos hyF_pos _)) _
  have hB₃ : 0 < B₃ := Real.rpow_pos_of_pos (div_pos one_pos
    (mul_pos two_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hM₀_pos _)
      (div_pos (mul_pos hc_star h2g) (by linarith))) (Real.rpow_pos_of_pos hyF_pos _)))) _
  have hmin_pos : 0 < min (1 / 2) (min B₁ (min B₂ B₃)) :=
    lt_min (by norm_num) (lt_min hB₁ (lt_min hB₂ hB₃))
  have hδ_pos : 0 < δ := div_pos hmin_pos two_pos
  have hδ_lt_B₁ : δ < B₁ :=
    lt_of_lt_of_le (half_lt_self hmin_pos) ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_B₂ : δ < B₂ := lt_of_lt_of_le (half_lt_self hmin_pos)
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_lt_B₃ : δ < B₃ := lt_of_lt_of_le (half_lt_self hmin_pos)
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ_B₂ : δ ^ (γ + 1) ≤
      γ / 2 * (m₀ / 2) ^ (γ - 1) / yF ^ (2 + (3 + α) * (γ - 1) + 2 * α) := by
    have hle := Real.rpow_le_rpow hδ_pos.le hδ_lt_B₂.le (show 0 ≤ γ + 1 by linarith)
    dsimp only [B₂] at hle
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one] at hle
  have hδ_B₃ : δ ^ (γ - 1) ≤ 1 / (2 * (M₀ ^ (2 - γ) * (c_star * (2 - γ) / (2 + α)) *
      yF ^ (2 + α - (3 + α) * (2 - γ)))) := by
    have hle := Real.rpow_le_rpow hδ_pos.le hδ_lt_B₃.le hγm1.le
    dsimp only [B₃] at hle
    rwa [← Real.rpow_mul (div_nonneg zero_le_one (mul_nonneg two_pos.le (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg hM₀_pos.le _) (div_nonneg (mul_nonneg hc_star.le h2g.le) (by linarith)))
      (Real.rpow_nonneg hyF_pos.le _)))), one_div_mul_cancel hγm1.ne', Real.rpow_one] at hle
  let C : ℝ := (2 : ℝ) ^ (1 / (2 - γ)) * (M₀ / δ) + 1
  have h2pow_gt1 : 1 < (2 : ℝ) ^ (1 / (2 - γ)) :=
    Real.one_lt_rpow one_lt_two (div_pos one_pos h2g)
  have hM₀δ_pos : 0 < M₀ / δ := div_pos hM₀_pos hδ_pos
  have hC_pos : 0 < C := by dsimp [C]; nlinarith
  have hM₀δ_lt_C : M₀ / δ < C := by dsimp [C]; nlinarith
  refine ⟨C, hC_pos, fun y_star hy_star a ha ρ ω hsol hsub hρc hωc hρ_ys hω_ys ↦ ?_⟩
  have hmom := subsonic_cube_mul_rho_mul_omega_lt hγ2 ha.1 hsol hρc hωc
  set C_star : ℝ := ρ y_star * ω y_star * y_star ^ 3
  have hCstar_le : C_star ≤ M₀ := by
    dsimp [C_star]; rw [hρ_ys, hω_ys]; exact (hC_star y_star hy_star).2
  have hCstar_ge : m₀ ≤ C_star := by
    dsimp [C_star]; rw [hρ_ys, hω_ys]; exact (hC_star y_star hy_star).1
  have hCstar_pos : 0 < C_star := lt_of_lt_of_le hm₀ hCstar_ge
  have hω_ys_ge : (4 - 3 * γ) / 3 ≤ ω y_star := by
    rw [hω_ys]; exact (sonicOmega0_mem_Icc hγ1 hγ2 hy_star).1
  have hδ_ys_lt_ω : δ * y_star ^ α < ω y_star := by
    have h1 := Real.rpow_le_rpow (lt_of_le_of_lt ha.1 ha.2).le hy_star.2 hα_pos.le
    have hmul := mul_lt_mul_of_pos_right hδ_lt_B₁ (Real.rpow_pos_of_pos hyF_pos α)
    have heq : B₁ * yF ^ α = (4 - 3 * γ) / 6 := by
      dsimp [B₁]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hyF_pos α).ne']
    linarith [mul_le_mul_of_nonneg_left h1 hδ_pos.le]
  have hρ_bound_pos : ∀ y ∈ Set.Ioo a y_star, 0 < ω y → ρ y < C / y ^ (3 + α) := by
    intro y hy hωy_pos
    have hy_pos : 0 < y := lt_of_le_of_lt ha.1 hy.1
    by_cases hge : δ * y ^ α ≤ ω y
    · have hpow : y ^ 3 * y ^ α = y ^ (3 + α) := by
        rw [← Real.rpow_natCast y 3, ← Real.rpow_add hy_pos]; norm_cast
      have hρ_lt : ρ y < C_star / δ / y ^ (3 + α) := by
        rw [div_div, lt_div_iff₀ (mul_pos hδ_pos (Real.rpow_pos_of_pos hy_pos _))]
        have hlt' := (lt_div_iff₀ (pow_pos hy_pos 3)).mp
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hge (hsol.2.2 y hy).2.1.le) (hmom y hy))
        linarith [show ρ y * (δ * y ^ (3 + α)) = ρ y * (δ * y ^ α) * y ^ 3 by rw [← hpow]; ring]
      exact hρ_lt.trans (div_lt_div_of_pos_right
        (lt_of_le_of_lt (div_le_div_of_nonneg_right hCstar_le hδ_pos.le) hM₀δ_lt_C)
        (Real.rpow_pos_of_pos hy_pos _))
    · push Not at hge
      by_cases hρ_small : ρ y ≤ C_star / (2 * δ) / y ^ (3 + α)
      · exact lt_of_le_of_lt hρ_small (div_lt_div_of_pos_right
          (lt_of_le_of_lt (by rw [div_le_div_iff₀ (by positivity) hδ_pos]; nlinarith) hM₀δ_lt_C)
          (Real.rpow_pos_of_pos hy_pos _))
      · push Not at hρ_small
        let T : Set ℝ := (Set.Icc y y_star ∩ (fun z ↦ ω z - δ * z ^ α) ⁻¹' Set.Ici 0) ∪
          (Set.Icc y y_star ∩ (fun z ↦ C_star / (2 * δ) / z ^ (3 + α) - ρ z) ⁻¹' Set.Ici 0)
        have hT_ne : T.Nonempty :=
          ⟨y_star, Or.inl ⟨⟨hy.2.le, le_rfl⟩, sub_nonneg.mpr hδ_ys_lt_ω.le⟩⟩
        have hT_bdd : BddBelow T := ⟨y, fun _ hz ↦ hz.elim (fun h ↦ h.1.1) (fun h ↦ h.1.1)⟩
        let y₂ : ℝ := sInf T
        have hy₂_Icc : y₂ ∈ Set.Icc y y_star :=
          ⟨le_csInf hT_ne fun _ hz ↦ hz.elim (fun h ↦ h.1.1) (fun h ↦ h.1.1),
           csInf_le hT_bdd (Or.inl ⟨⟨hy.2.le, le_rfl⟩, sub_nonneg.mpr hδ_ys_lt_ω.le⟩)⟩
        have hpow_α_cont : ContinuousOn (fun z : ℝ ↦ δ * z ^ α) (Set.Icc y y_star) :=
          continuousOn_const.mul fun z hz ↦ (Real.continuousAt_rpow_const z α
            (Or.inl (lt_of_lt_of_le hy_pos hz.1).ne')).continuousWithinAt
        have hpow_3α_cont : ContinuousOn (fun z : ℝ ↦ C_star / (2 * δ) / z ^ (3 + α))
            (Set.Icc y y_star) :=
          continuousOn_const.div (fun z hz ↦ (Real.continuousAt_rpow_const z (3 + α)
            (Or.inl (lt_of_lt_of_le hy_pos hz.1).ne')).continuousWithinAt)
            fun z hz ↦ (Real.rpow_pos_of_pos (lt_of_lt_of_le hy_pos hz.1) _).ne'
        have hρ_y_ys := hρc.mono (Icc_subset_Ioc_left hy.1)
        have hω_y_ys := hωc.mono (Icc_subset_Ioc_left hy.1)
        have hy₂_T : y₂ ∈ T :=
          (((hω_y_ys.sub hpow_α_cont).preimage_isClosed_of_isClosed
              isClosed_Icc isClosed_Ici).union
            ((hpow_3α_cont.sub hρ_y_ys).preimage_isClosed_of_isClosed isClosed_Icc
              isClosed_Ici)).csInf_mem hT_ne hT_bdd
        have hy_lt_y₂ : y < y₂ := (eq_or_lt_of_le hy₂_Icc.1).elim (fun h_eq ↦ by
          rcases h_eq ▸ hy₂_T with ⟨_, h1⟩ | ⟨_, h2⟩
          · linarith [show 0 ≤ ω y - δ * y ^ α from h1]
          · linarith [show 0 ≤ C_star / (2 * δ) / y ^ (3 + α) - ρ y from h2]) id
        have hy₂_pos : 0 < y₂ := hy_pos.trans hy_lt_y₂
        have hmem_Ico : ∀ t ∈ Set.Ico y y₂,
            0 < ω t ∧ ω t < δ * t ^ α ∧ C_star / (2 * δ) / t ^ (3 + α) < ρ t := by
          intro t ht
          have hnotT : t ∉ T := fun h ↦ by linarith [csInf_le hT_bdd h, ht.2]
          refine ⟨(eq_or_lt_of_le ht.1).elim (fun h ↦ h ▸ hωy_pos) fun hyt ↦ by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with h0 | hneg
            · linarith [(subsonic_omega_neg_and_rho_lt_of_omega_zero hγ1 hγ2 ha.1
                ⟨hy.1.trans hyt, lt_of_lt_of_le ht.2 hy₂_Icc.2⟩ hsol hsub h0 y ⟨hy.1, hyt⟩).1]
            · obtain ⟨z₀, hz₀_Icc, hωz₀⟩ := intermediate_value_Icc' hyt.le
                (hω_y_ys.mono (Icc_subset_Icc le_rfl (ht.2.le.trans hy₂_Icc.2)))
                ⟨hneg.le, hωy_pos.le⟩
              have hy_lt_z₀ : y < z₀ :=
                (eq_or_lt_of_le hz₀_Icc.1).elim (fun h ↦ by linarith [h ▸ hωz₀]) id
              linarith [(subsonic_omega_neg_and_rho_lt_of_omega_zero hγ1 hγ2 ha.1
                ⟨hy.1.trans hy_lt_z₀,
                  lt_of_le_of_lt hz₀_Icc.2 (lt_of_lt_of_le ht.2 hy₂_Icc.2)⟩
                hsol hsub hωz₀ y ⟨hy.1, hy_lt_z₀⟩).1],
            by by_contra h; push Not at h
               exact hnotT (Or.inl ⟨⟨ht.1, ht.2.le.trans hy₂_Icc.2⟩, sub_nonneg.mpr h⟩),
            by by_contra h; push Not at h
               exact hnotT (Or.inr ⟨⟨ht.1, ht.2.le.trans hy₂_Icc.2⟩, sub_nonneg.mpr h⟩)⟩
        have hρ_y₂_lo : C_star / (2 * δ) / y₂ ^ (3 + α) ≤ ρ y₂ :=
          ContinuousWithinAt.closure_le (s := Set.Ico y y₂)
            (by rw [closure_Ico hy_lt_y₂.ne]; exact ⟨hy_lt_y₂.le, le_rfl⟩)
            ((hpow_3α_cont y₂ hy₂_Icc).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hy₂_Icc.2⟩)
            ((hρ_y_ys y₂ hy₂_Icc).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hy₂_Icc.2⟩)
            fun t ht ↦ (hmem_Ico t ht).2.2.le
        have hρ_y₂_hi : ρ y₂ ≤ C_star / δ / y₂ ^ (3 + α) := by
          rcases hy₂_T with ⟨_, hω₂'⟩ | ⟨_, hρ₂'⟩
          · rcases eq_or_lt_of_le hy₂_Icc.2 with h_eq | hy₂_lt
            · exfalso
              have hle_ys : ω y_star ≤ δ * y_star ^ α :=
                ContinuousWithinAt.closure_le (s := Set.Ico y y_star)
                  (by rw [closure_Ico hy.2.ne]; exact ⟨hy.2.le, le_rfl⟩)
                  ((hω_y_ys y_star ⟨hy.2.le, le_rfl⟩).mono Ico_subset_Icc_self)
                  ((hpow_α_cont y_star ⟨hy.2.le, le_rfl⟩).mono Ico_subset_Icc_self)
                  fun t ht ↦ (hmem_Ico t (h_eq ▸ ht)).2.1.le
              linarith
            · have hy₂_Ioo : y₂ ∈ Set.Ioo a y_star := ⟨lt_of_lt_of_le hy.1 hy₂_Icc.1, hy₂_lt⟩
              have hpow : y₂ ^ 3 * y₂ ^ α = y₂ ^ (3 + α) := by
                rw [← Real.rpow_natCast y₂ 3, ← Real.rpow_add hy₂_pos]; norm_cast
              rw [div_div, le_div_iff₀ (mul_pos hδ_pos (Real.rpow_pos_of_pos hy₂_pos _))]
              have hlt' := (lt_div_iff₀ (pow_pos hy₂_pos 3)).mp (lt_of_le_of_lt
                (mul_le_mul_of_nonneg_left (sub_nonneg.mp hω₂') (hsol.2.2 y₂ hy₂_Ioo).2.1.le)
                (hmom y₂ hy₂_Ioo))
              linarith [show ρ y₂ * (δ * y₂ ^ (3 + α)) = ρ y₂ * (δ * y₂ ^ α) * y₂ ^ 3 by
                rw [← hpow]; ring]
          · exact (sub_nonneg.mp hρ₂').trans (div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_left hCstar_pos.le hδ_pos (by linarith))
              (Real.rpow_nonneg hy₂_pos.le _))
        have hρ₂_pos : 0 < ρ y₂ := lt_of_lt_of_le
          (div_pos (div_pos hCstar_pos (by positivity)) (Real.rpow_pos_of_pos hy₂_pos _))
          hρ_y₂_lo
        have hrpow_y := rpow_neg_two_sub_gamma_ge hγ2 hy_pos hy_lt_y₂ hα_pos
          (isEulerPoissonSolOn_mono_sub hsol fun t ht ↦
            ⟨lt_of_lt_of_le hy.1 ht.1, ht.2.trans_le hy₂_Icc.2⟩)
          (hρ_y_ys.mono (Icc_subset_Icc le_rfl hy₂_Icc.2)) hρ₂_pos fun t ht ↦ by
            obtain ⟨hωt_pos, hωt_lt, hρt_gt⟩ := hmem_Ico t ⟨ht.1.le, ht.2⟩
            have ht_Ioo : t ∈ Set.Ioo a y_star := ⟨hy.1.trans ht.1, ht.2.trans_le hy₂_Icc.2⟩
            exact subsonic_step3_diff_bound hγ1 hγ2 hα_pos hm₀ hyF_pos (hy_pos.trans ht.1)
              (ht.2.le.trans (hy₂_Icc.2.trans hy_star.2)) hδ_pos (hsol.2.2 t ht_Ioo).2.1 hωt_pos
              hωt_lt (lt_of_le_of_lt (div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_right hCstar_ge (by positivity))
                (Real.rpow_nonneg (hy_pos.trans ht.1).le _)) hρt_gt) (hsub t ht_Ioo) rfl hδ_B₂
        have hρ₂_M : ρ y₂ ≤ M₀ / δ / y₂ ^ (3 + α) :=
          hρ_y₂_hi.trans (div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hCstar_le hδ_pos.le) (Real.rpow_nonneg hy₂_pos.le _))
        have hhalf := subsonic_step3_half_cancel hγ1 hγ2 hα_pos hM₀_pos hyF_pos hc_star hδ_pos
          hy₂_pos (hy₂_Icc.2.trans hy_star.2) hρ₂_pos hρ₂_M hexp_gap hδ_B₃
        have hρy_inv : (1 / 2) * ρ y₂ ^ (-(2 - γ)) ≤ ρ y ^ (-(2 - γ)) := by
          have : 0 ≤ δ * c_star * (2 - γ) / (2 + α) * y ^ (2 + α) :=
            mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hδ_pos.le hc_star.le) h2g.le)
              (by linarith)) (Real.rpow_nonneg hy_pos.le _)
          linarith
        have hρy_le : ρ y ≤ (2 : ℝ) ^ (1 / (2 - γ)) * ρ y₂ := by
          have h1 := Real.rpow_le_rpow_of_nonpos
            (mul_pos (by norm_num) (Real.rpow_pos_of_pos hρ₂_pos _)) hρy_inv
            (show -(1 / (2 - γ)) ≤ 0 by rw [neg_nonpos]; positivity)
          rw [← Real.rpow_mul (hsol.2.2 y hy).2.1.le, neg_mul_neg, mul_one_div_cancel h2g.ne',
            Real.rpow_one, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hρ₂_pos.le _),
            ← Real.rpow_mul hρ₂_pos.le, neg_mul_neg, mul_one_div_cancel h2g.ne', Real.rpow_one,
            Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), one_div, inv_inv] at h1
          exact h1
        have hρ₂_y : ρ y₂ ≤ M₀ / δ / y ^ (3 + α) :=
          hρ₂_M.trans (div_le_div_of_nonneg_left (div_nonneg hM₀_pos.le hδ_pos.le)
            (Real.rpow_pos_of_pos hy_pos _)
            (Real.rpow_le_rpow hy_pos.le hy_lt_y₂.le (by linarith)))
        calc ρ y ≤ (2 : ℝ) ^ (1 / (2 - γ)) * ρ y₂ := hρy_le
          _ ≤ (2 : ℝ) ^ (1 / (2 - γ)) * (M₀ / δ / y ^ (3 + α)) :=
              mul_le_mul_of_nonneg_left hρ₂_y (Real.rpow_nonneg (by norm_num) _)
          _ = ((2 : ℝ) ^ (1 / (2 - γ)) * (M₀ / δ)) / y ^ (3 + α) := (mul_div_assoc _ _ _).symm
          _ < C / y ^ (3 + α) :=
              div_lt_div_of_pos_right (by dsimp [C]; linarith) (Real.rpow_pos_of_pos hy_pos _)
  intro y hy
  have hy_pos : 0 < y := lt_of_le_of_lt ha.1 hy.1
  have hρ_lt : ρ y < C / y ^ (3 + α) := by
    by_cases hωy : 0 < ω y
    · exact hρ_bound_pos y hy hωy
    · push Not at hωy
      have hω_ys_pos : 0 < ω y_star := lt_of_lt_of_le (by linarith) hω_ys_ge
      obtain ⟨z₀, hz₀_Icc, hωz₀⟩ := intermediate_value_Icc hy.2.le
        (hωc.mono (Icc_subset_Ioc_left hy.1)) ⟨hωy, hω_ys_pos.le⟩
      have hz₀_lt_ys : z₀ < y_star :=
        (eq_or_lt_of_le hz₀_Icc.2).elim (fun h ↦ by linarith [h ▸ hωz₀]) id
      have hz₀_Ioo : z₀ ∈ Set.Ioo a y_star := ⟨lt_of_lt_of_le hy.1 hz₀_Icc.1, hz₀_lt_ys⟩
      have hρ_le_z₀ : ρ y ≤ ρ z₀ := (eq_or_lt_of_le hz₀_Icc.1).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
        (subsonic_omega_neg_and_rho_lt_of_omega_zero hγ1 hγ2 ha.1 hz₀_Ioo
          hsol hsub hωz₀ y ⟨hy.1, hlt⟩).2.le
      have hω_pos_Ioo : ∀ t ∈ Set.Ioo z₀ y_star, 0 < ω t := fun t ht ↦ by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hneg
        · linarith [(subsonic_omega_neg_and_rho_lt_of_omega_zero hγ1 hγ2 ha.1
            ⟨hz₀_Ioo.1.trans ht.1, ht.2⟩ hsol hsub h0 z₀ ⟨hz₀_Ioo.1, ht.1⟩).1]
        · obtain ⟨w, hw_Icc, hωw⟩ := intermediate_value_Icc ht.2.le
            (hωc.mono (Icc_subset_Ioc_left (hz₀_Ioo.1.trans ht.1))) ⟨hneg.le, hω_ys_pos.le⟩
          have hw_lt : w < y_star :=
            (eq_or_lt_of_le hw_Icc.2).elim (fun h ↦ by linarith [h ▸ hωw]) id
          linarith [(subsonic_omega_neg_and_rho_lt_of_omega_zero hγ1 hγ2 ha.1
            ⟨hz₀_Ioo.1.trans (ht.1.trans_le hw_Icc.1), hw_lt⟩ hsol hsub hωw z₀
            ⟨hz₀_Ioo.1, ht.1.trans_le hw_Icc.1⟩).1]
      have hpos_dρ : 0 < epRhoRHS γ z₀ (ρ z₀) (ω z₀) := by
        rw [epRhoRHS_def]
        exact div_pos (mul_pos (mul_pos (lt_of_le_of_lt ha.1 hz₀_Ioo.1)
          (hsol.2.2 z₀ hz₀_Ioo).2.1) (by rw [hωz₀, epH_zero_omega]; exact mul_pos hγm1 h2g))
          (hsub z₀ hz₀_Ioo)
      obtain ⟨t, ht_ρ, ht_Ioo⟩ := ((eventually_gt_nhdsGT_of_hasDerivAt_pos
        (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ioo_mem_nhds hz₀_Ioo.1 hz₀_lt_ys)).1
        hpos_dρ).and (Ioo_mem_nhdsGT hz₀_lt_ys)).exists
      exact (lt_of_le_of_lt hρ_le_z₀ ht_ρ).trans
        ((hρ_bound_pos t ⟨hz₀_Ioo.1.trans ht_Ioo.1, ht_Ioo.2⟩ (hω_pos_Ioo t ht_Ioo)).trans
          (div_lt_div_of_pos_left hC_pos (Real.rpow_pos_of_pos hy_pos _)
            (Real.rpow_lt_rpow hy_pos.le (lt_of_le_of_lt hz₀_Icc.1 ht_Ioo.1) (by linarith))))
  exact ⟨hρ_lt, omega_abs_le_of_subsonic_rho_lt hγ1 hy_pos hC_pos (hsub y hy)
    (hsol.2.2 y hy).2.1 hρ_lt⟩

end AprioriBounds

/-! ### 3. Uniform Left Subsonic Extension (`\label{lemma:extension}`) -/

section SubsonicExtension

/-- Uniform density lower bound $(\eta / \gamma)^{1/(\gamma - 1)} \le \rho$ whenever $\rho > 0$
and $G(y, \rho, \omega) \ge \eta > 0$ (`\label{E:RLB}`). -/
theorem rho_ge_of_epG_ge {γ y ρ ω η : ℝ} (hγ1 : 1 < γ) (hη : 0 < η)
    (hρ : 0 < ρ) (hG : η ≤ epG γ y ρ ω) : (η / γ) ^ (1 / (γ - 1)) ≤ ρ := by
  have hγpos : 0 < γ := by linarith
  have hγm1 : 0 < γ - 1 := by linarith
  have h1 : η / γ ≤ ρ ^ (γ - 1) := by
    rw [epG_def] at hG; rw [div_le_iff₀ hγpos]; nlinarith [sq_nonneg y, sq_nonneg ω]
  have h2 := Real.rpow_le_rpow (div_nonneg hη.le hγpos.le) h1 (div_nonneg zero_le_one hγm1.le)
  rwa [← Real.rpow_mul hρ.le, mul_one_div_cancel hγm1.ne', Real.rpow_one] at h2

/-- $C^1$ gluing of two non-sonic Euler-Poisson solutions across an interior point $y_0 \in (a, b)$
at which their values coincide. -/
theorem glue_isEulerPoissonSolOn_Icc {γ a y₀ b : ℝ} {ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ}
    (hay₀ : a < y₀) (hy₀b : y₀ < b)
    (hsol₁ : IsEulerPoissonSolOn γ (Set.Icc a y₀) ρ₁ ω₁)
    (hsol₂ : IsEulerPoissonSolOn γ (Set.Icc y₀ b) ρ₂ ω₂)
    (hρ_eq : ρ₁ y₀ = ρ₂ y₀) (hω_eq : ω₁ y₀ = ω₂ y₀) :
    let ρ := fun y ↦ if y ≤ y₀ then ρ₁ y else ρ₂ y
    let ω := fun y ↦ if y ≤ y₀ then ω₁ y else ω₂ y
    IsEulerPoissonSolOn γ (Set.Icc a b) ρ ω := by
  intro ρ ω
  have hρ_on1 : Set.EqOn ρ ρ₁ (Set.Icc a y₀) := fun y hy ↦ by simp [ρ, hy.2]
  have hω_on1 : Set.EqOn ω ω₁ (Set.Icc a y₀) := fun y hy ↦ by simp [ω, hy.2]
  have hρ_on2 : Set.EqOn ρ ρ₂ (Set.Icc y₀ b) := fun y hy ↦ by
    dsimp [ρ]; split_ifs with h
    · rw [le_antisymm h hy.1, hρ_eq]
    · rfl
  have hω_on2 : Set.EqOn ω ω₂ (Set.Icc y₀ b) := fun y hy ↦ by
    dsimp [ω]; split_ifs with h
    · rw [le_antisymm h hy.1, hω_eq]
    · rfl
  have hpt : ∀ y ∈ Set.Icc a b, y ≠ 0 ∧ 0 < ρ y ∧ epG γ y (ρ y) (ω y) ≠ 0 ∧
      HasDerivWithinAt ρ (epRhoRHS γ y (ρ y) (ω y)) (Set.Icc a b) y ∧
      HasDerivWithinAt ω (epOmegaRHS γ y (ρ y) (ω y)) (Set.Icc a b) y := by
    intro y hy
    rcases lt_trichotomy y y₀ with hlt | rfl | hgt
    · have hy1 : y ∈ Set.Icc a y₀ := ⟨hy.1, hlt.le⟩
      rcases hsol₁.2.2 y hy1 with ⟨hy0, hρp, hG0, hdρ, hdω⟩
      have hev : Set.Icc a b ∩ Set.Iio y₀ ⊆ Set.Icc a y₀ := fun t ht ↦ ⟨ht.1.1, ht.2.le⟩
      rw [hρ_on1 hy1, hω_on1 hy1]
      exact ⟨hy0, hρp, hG0,
        (hasDerivWithinAt_inter (Iio_mem_nhds hlt)).mp
          ((hdρ.mono hev).congr (fun t ht ↦ hρ_on1 (hev ht)) (hρ_on1 hy1)),
        (hasDerivWithinAt_inter (Iio_mem_nhds hlt)).mp
          ((hdω.mono hev).congr (fun t ht ↦ hω_on1 (hev ht)) (hω_on1 hy1))⟩
    · have hy1 : y ∈ Set.Icc a y := ⟨hay₀.le, le_rfl⟩
      have hy2 : y ∈ Set.Icc y b := ⟨le_rfl, hy₀b.le⟩
      rcases hsol₁.2.2 y hy1 with ⟨hy0, hρp, hG0, hdρ1, hdω1⟩
      rcases hsol₂.2.2 y hy2 with ⟨_, _, _, hdρ2, hdω2⟩
      have hunion : Set.Icc a b = Set.Icc a y ∪ Set.Icc y b :=
        (Icc_union_Icc_eq_Icc hay₀.le hy₀b.le).symm
      rw [hρ_on1 hy1, hω_on1 hy1]
      exact ⟨hy0, hρp, hG0,
        by rw [hunion]; refine (hdρ1.congr hρ_on1 (hρ_on1 hy1)).union ?_
           rw [hρ_eq, hω_eq]; exact hdρ2.congr hρ_on2 (hρ_on2 hy2),
        by rw [hunion]; refine (hdω1.congr hω_on1 (hω_on1 hy1)).union ?_
           rw [hρ_eq, hω_eq]; exact hdω2.congr hω_on2 (hω_on2 hy2)⟩
    · have hy2 : y ∈ Set.Icc y₀ b := ⟨hgt.le, hy.2⟩
      rcases hsol₂.2.2 y hy2 with ⟨hy0, hρp, hG0, hdρ, hdω⟩
      have hev : Set.Icc a b ∩ Set.Ioi y₀ ⊆ Set.Icc y₀ b := fun t ht ↦ ⟨ht.2.le, ht.1.2⟩
      rw [hρ_on2 hy2, hω_on2 hy2]
      exact ⟨hy0, hρp, hG0,
        (hasDerivWithinAt_inter (Ioi_mem_nhds hgt)).mp
          ((hdρ.mono hev).congr (fun t ht ↦ hρ_on2 (hev ht)) (hρ_on2 hy2)),
        (hasDerivWithinAt_inter (Ioi_mem_nhds hgt)).mp
          ((hdω.mono hev).congr (fun t ht ↦ hω_on2 (hev ht)) (hω_on2 hy2))⟩
  have hρc : ContinuousOn ρ (Set.Icc a b) := fun y hy ↦ (hpt y hy).2.2.2.1.continuousWithinAt
  have hωc : ContinuousOn ω (Set.Icc a b) := fun y hy ↦ (hpt y hy).2.2.2.2.continuousWithinAt
  have hGc : ContinuousOn (fun y ↦ epG γ y (ρ y) (ω y)) (Set.Icc a b) := by
    have hrpow : ContinuousOn (fun y ↦ ρ y ^ (γ - 1)) (Set.Icc a b) := fun y hy ↦
      (Real.continuousAt_rpow_const (ρ y) (γ - 1)
        (Or.inl (hpt y hy).2.1.ne')).comp_continuousWithinAt (hρc y hy)
    exact ((continuousOn_const.mul hrpow).sub
      ((continuousOn_pow 2).mul (hωc.pow 2))).congr fun y _ ↦ epG_def γ y (ρ y) (ω y)
  have hHc : ContinuousOn (fun y ↦ epH γ (ρ y) (ω y)) (Set.Icc a b) :=
    ((((continuousOn_const.mul (hωc.pow 2)).add (continuousOn_const.mul hωc)).add
      continuousOn_const).sub ((continuousOn_const.mul hρc).mul hωc)).congr
      fun y _ ↦ epH_def γ (ρ y) (ω y)
  have hdρ_cont : ContinuousOn (fun y ↦ epRhoRHS γ y (ρ y) (ω y)) (Set.Icc a b) :=
    (((continuousOn_id.mul hρc).mul hHc).div hGc fun y hy ↦ (hpt y hy).2.2.1).congr
      fun y _ ↦ epRhoRHS_def γ y (ρ y) (ω y)
  have hdω_cont : ContinuousOn (fun y ↦ epOmegaRHS γ y (ρ y) (ω y)) (Set.Icc a b) :=
    (((continuousOn_const.sub (continuousOn_const.mul hωc)).div continuousOn_id
      fun y hy ↦ (hpt y hy).1).sub (((continuousOn_id.mul hωc).mul hHc).div hGc
      fun y hy ↦ (hpt y hy).2.2.1)).congr fun y _ ↦ epOmegaRHS_def γ y (ρ y) (ω y)
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc (hay₀.trans hy₀b)
  exact ⟨(contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun y hy ↦ (hpt y hy).2.2.2.1.differentiableWithinAt,
       hdρ_cont.congr fun y hy ↦ (hpt y hy).2.2.2.1.derivWithin (hud y hy)⟩,
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun y hy ↦ (hpt y hy).2.2.2.2.differentiableWithinAt,
       hdω_cont.congr fun y hy ↦ (hpt y hy).2.2.2.2.derivWithin (hud y hy)⟩, hpt⟩

/-- **Uniform left subsonic extension** (`\label{lemma:extension}`): given $\gamma \in (1, 4/3)$,
$y_0 > 0$, and $\eta > 0$, there exist $\tau \in (0, y_0)$, $C_\eta > 0$, and $M > 0$ depending
only on $\gamma$, $y_0$, and $\eta$ such that any subsonic Euler-Poisson solution $(\rho, \omega)$
on $(a, y_*)$ (with $a < y_0 < b < y_* \in [y_f(\gamma), y_F(\gamma)]$) satisfying the sonic
boundary condition at $y_*$ and $G(y_0, \rho(y_0), \omega(y_0)) \ge \eta$ extends to a non-sonic
solution $(\rho_{\mathrm{ext}}, \omega_{\mathrm{ext}})$ on $[y_0 - \tau, b]$ agreeing with
$(\rho, \omega)$ on $[y_0, b]$ and obeying $C_\eta \le \rho_{\mathrm{ext}} \le M$,
$|\omega_{\mathrm{ext}}| \le M$, and $G \ge \eta / 2$ on $[y_0 - \tau, y_0]$. -/
theorem exists_subsonic_left_extension {γ y₀ η : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy₀ : 0 < y₀) (hη : 0 < η) :
    ∃ τ ∈ Set.Ioo 0 y₀, ∃ C_η > 0, ∃ M > 0,
      ∀ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ),
        ∀ a ∈ Set.Ico 0 y₀, ∀ b ∈ Set.Ioo y₀ y_star, ∀ ρ ω : ℝ → ℝ,
          IsEulerPoissonSolOn γ (Set.Ioo a y_star) ρ ω →
          IsSubsonicOn γ (Set.Ioo a y_star) ρ ω →
          ContinuousOn ρ (Set.Ioc a y_star) →
          ContinuousOn ω (Set.Ioc a y_star) →
          ρ y_star = sonicRho0 γ y_star →
          ω y_star = sonicOmega0 γ y_star →
          η ≤ epG γ y₀ (ρ y₀) (ω y₀) →
          ∃ ρ_ext ω_ext : ℝ → ℝ,
            Set.EqOn ρ_ext ρ (Set.Icc y₀ b) ∧
            Set.EqOn ω_ext ω (Set.Icc y₀ b) ∧
            IsEulerPoissonSolOn γ (Set.Icc (y₀ - τ) b) ρ_ext ω_ext ∧
            ∀ y ∈ Set.Icc (y₀ - τ) y₀,
              C_η ≤ ρ_ext y ∧ ρ_ext y ≤ M ∧ |ω_ext y| ≤ M ∧
              η / 2 ≤ epG γ y (ρ_ext y) (ω_ext y) := by
  let α : ℝ := (4 - 3 * γ) / (γ - 1) + 1
  obtain ⟨C_ap, _, hap⟩ :=
    exists_subsonic_apriori_bounds hγ1 hγ2 (α := α) (by dsimp [α]; linarith)
  let ρ_min : ℝ := (η / γ) ^ (1 / (γ - 1))
  have hρ_min_pos : 0 < ρ_min := Real.rpow_pos_of_pos (div_pos hη (by linarith)) _
  let M₀ : ℝ := max (C_ap / y₀ ^ (3 + α) +
    Real.sqrt γ * C_ap ^ ((γ - 1) / 2) / y₀ ^ (1 + (3 + α) * (γ - 1) / 2) + 1) (1 / ρ_min + 1)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨δ_p, hδ_p_mem, hpic⟩ := exists_picard_step_nonSonic γ hy₀ hM₀_pos hη
  let B : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (y₀ - δ_p) (y₀ + δ_p) ×ˢ
      (Set.Icc (1 / (2 * M₀)) (2 * M₀) ×ˢ Set.Icc (-(2 * M₀)) (2 * M₀))
  have hB_compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hG_cont : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ epG γ z.1 z.2.1 z.2.2) B := by
    have hrpow : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ z.2.1 ^ (γ - 1)) B := fun z hz ↦
      (Real.continuousAt_rpow_const z.2.1 (γ - 1)
        (Or.inl (lt_of_lt_of_le (by positivity) hz.2.1.1).ne')).comp_continuousWithinAt
        (f := fun w : ℝ × ℝ × ℝ ↦ w.2.1)
        (continuous_fst.comp continuous_snd).continuousWithinAt
    exact ((continuousOn_const.mul hrpow).sub
      ((continuous_fst.pow 2).continuousOn.mul
        ((continuous_snd.comp continuous_snd).pow 2).continuousOn)).congr
      fun z _ ↦ epG_def γ z.1 z.2.1 z.2.2
  obtain ⟨rG, hrG_pos, hrG⟩ := Metric.uniformContinuousOn_iff.mp
    (hB_compact.uniformContinuousOn_of_continuous hG_cont) (η / 2) (by positivity)
  let B' : Set (ℝ × ℝ × ℝ) :=
    B ∩ (fun z : ℝ × ℝ × ℝ ↦ |epG γ z.1 z.2.1 z.2.2|) ⁻¹' Set.Ici (η / 4)
  have hB'_compact : IsCompact B' := hB_compact.of_isClosed_subset
    (hG_cont.abs.preimage_isClosed_of_isClosed
      (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)) isClosed_Ici) inter_subset_left
  have hR_cont : ContinuousOn
      (fun z : ℝ × ℝ × ℝ ↦
        |epRhoRHS γ z.1 z.2.1 z.2.2| + |epOmegaRHS γ z.1 z.2.1 z.2.2|) B' := by
    have hH : ContinuousOn (fun z : ℝ × ℝ × ℝ ↦ epH γ z.2.1 z.2.2) B' :=
      ((((continuousOn_const.mul
            ((continuous_snd.comp continuous_snd).pow 2).continuousOn).add
          (continuousOn_const.mul (continuous_snd.comp continuous_snd).continuousOn)).add
        continuousOn_const).sub
        ((continuousOn_const.mul (continuous_fst.comp continuous_snd).continuousOn).mul
          (continuous_snd.comp continuous_snd).continuousOn)).congr
        fun z _ ↦ epH_def γ z.2.1 z.2.2
    have hG_ne : ∀ z ∈ B', epG γ z.1 z.2.1 z.2.2 ≠ 0 := fun z hz h0 ↦ by
      have hle : η / 4 ≤ |epG γ z.1 z.2.1 z.2.2| := hz.2; rw [h0, abs_zero] at hle; linarith
    refine ((((continuous_fst.continuousOn.mul
        (continuous_fst.comp continuous_snd).continuousOn).mul hH).div
      (hG_cont.mono inter_subset_left) hG_ne).congr
        fun z _ ↦ epRhoRHS_def γ z.1 z.2.1 z.2.2).abs.add ?_
    exact ((((continuousOn_const.sub
        (continuousOn_const.mul (continuous_snd.comp continuous_snd).continuousOn)).div
        continuous_fst.continuousOn fun z hz ↦ by
          have hz1 : y₀ - δ_p ≤ z.1 := hz.1.1.1; linarith [hδ_p_mem.2]).sub
      (((continuous_fst.continuousOn.mul (continuous_snd.comp continuous_snd).continuousOn).mul
        hH).div (hG_cont.mono inter_subset_left) hG_ne)).congr
        fun z _ ↦ epOmegaRHS_def γ z.1 z.2.1 z.2.2).abs
  obtain ⟨K_rhs, hK_rhs⟩ := hB'_compact.exists_bound_of_continuousOn hR_cont
  let K : ℝ := max K_rhs 0 + 1
  have hK_pos : 0 < K := by positivity
  let τ : ℝ := min δ_p (rG / (2 * K))
  have hτ_pos : 0 < τ := lt_min hδ_p_mem.1 (div_pos hrG_pos (by positivity))
  refine ⟨τ, ⟨hτ_pos, lt_of_le_of_lt (min_le_left _ _) hδ_p_mem.2⟩,
    1 / (2 * M₀), by positivity, 2 * M₀, by positivity, ?_⟩
  intro y_star hy_star a ha b hb ρ ω hsol hsub hρc hωc hρ_ys hω_ys hG₀
  have hy₀_Ioo : y₀ ∈ Set.Ioo a y_star := ⟨ha.2, hb.1.trans hb.2⟩
  have ⟨hρ₀_lt, hω₀_le⟩ := hap y_star hy_star a ⟨ha.1, ha.2.trans (hb.1.trans hb.2)⟩
    ρ ω hsol hsub hρc hωc hρ_ys hω_ys y₀ hy₀_Ioo
  have hρ₀_pos : 0 < ρ y₀ := (hsol.2.2 y₀ hy₀_Ioo).2.1
  have hρ₀_low : 1 / M₀ ≤ ρ y₀ := by
    have hM : 1 / ρ_min ≤ M₀ :=
      (by linarith : 1 / ρ_min ≤ 1 / ρ_min + 1).trans (le_max_right _ _)
    have h1 : 1 ≤ ρ_min * M₀ :=
      (mul_one_div_cancel hρ_min_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hM hρ_min_pos.le)
    exact ((div_le_iff₀ hM₀_pos).mpr h1).trans (rho_ge_of_epG_ge hγ1 hη hρ₀_pos hG₀)
  have hsum₀ : |ρ y₀| + |ω y₀| ≤ M₀ := by
    rw [abs_of_pos hρ₀_pos]; linarith [le_max_left
      (C_ap / y₀ ^ (3 + α) + Real.sqrt γ * C_ap ^ ((γ - 1) / 2) /
        y₀ ^ (1 + (3 + α) * (γ - 1) / 2) + 1) (1 / ρ_min + 1)]
  obtain ⟨ρ_loc, ω_loc, hsol_loc, hρ_loc₀, hω_loc₀, _, _, hloc_bds, _⟩ :=
    hpic (ρ y₀) (ω y₀) hρ₀_low hsum₀ (hG₀.trans (le_abs_self _))
  have hτ_le_δp : τ ≤ δ_p := min_le_left _ _
  have hsol_left := isEulerPoissonSolOn_mono_sub hsol_loc
    (show Set.Icc (y₀ - τ) y₀ ⊆ Set.Icc (y₀ - δ_p) (y₀ + δ_p) from
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2, hδ_p_mem.1]⟩)
  have hsol_right := isEulerPoissonSolOn_mono_sub hsol
    (show Set.Icc y₀ b ⊆ Set.Ioo a y_star from
      fun y hy ↦ ⟨lt_of_lt_of_le ha.2 hy.1, lt_of_le_of_lt hy.2 hb.2⟩)
  let ρ_ext : ℝ → ℝ := fun y ↦ if y ≤ y₀ then ρ_loc y else ρ y
  let ω_ext : ℝ → ℝ := fun y ↦ if y ≤ y₀ then ω_loc y else ω y
  refine ⟨ρ_ext, ω_ext, ?_, ?_, glue_isEulerPoissonSolOn_Icc (by linarith) hb.1
    hsol_left hsol_right hρ_loc₀ hω_loc₀, ?_⟩
  · intro y hy; dsimp [ρ_ext]; split_ifs with h
    · rw [le_antisymm h hy.1, hρ_loc₀]
    · rfl
  · intro y hy; dsimp [ω_ext]; split_ifs with h
    · rw [le_antisymm h hy.1, hω_loc₀]
    · rfl
  · intro y hy
    rw [show ρ_ext y = ρ_loc y by simp [ρ_ext, hy.2],
      show ω_ext y = ω_loc y by simp [ω_ext, hy.2]]
    have hy_dp : y ∈ Set.Icc (y₀ - δ_p) (y₀ + δ_p) :=
      ⟨by linarith [hy.1], by linarith [hy.2, hδ_p_mem.1]⟩
    obtain ⟨hρ_lo, hsum_hi, _, _, _⟩ := hloc_bds y hy_dp
    refine ⟨hρ_lo, by linarith [le_abs_self (ρ_loc y), abs_nonneg (ω_loc y)],
      by linarith [abs_nonneg (ρ_loc y)], ?_⟩
    have hmem_B' : ∀ t ∈ Set.Icc (y₀ - τ) y₀, (t, ρ_loc t, ω_loc t) ∈ B' := fun t ht ↦ by
      have ht_dp : t ∈ Set.Icc (y₀ - δ_p) (y₀ + δ_p) :=
        ⟨by linarith [ht.1], by linarith [ht.2, hδ_p_mem.1]⟩
      obtain ⟨h1, h2, h3, _, _⟩ := hloc_bds t ht_dp
      exact ⟨⟨ht_dp, ⟨h1, by linarith [le_abs_self (ρ_loc t), abs_nonneg (ω_loc t)]⟩,
        ⟨by linarith [neg_le_abs (ω_loc t), abs_nonneg (ρ_loc t)],
         by linarith [le_abs_self (ω_loc t), abs_nonneg (ρ_loc t)]⟩⟩, h3⟩
    have hder_bd : ∀ t ∈ Set.Icc (y₀ - τ) y₀,
        ‖epRhoRHS γ t (ρ_loc t) (ω_loc t)‖ ≤ K ∧
        ‖epOmegaRHS γ t (ρ_loc t) (ω_loc t)‖ ≤ K := by
      intro t ht
      have hK_t := hK_rhs (t, ρ_loc t, ω_loc t) (hmem_B' t ht)
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hK_t
      have hK_le : K_rhs ≤ K := (le_max_left _ _).trans (by dsimp [K]; linarith)
      exact ⟨by rw [Real.norm_eq_abs]; linarith [abs_nonneg (epOmegaRHS γ t (ρ_loc t) (ω_loc t))],
        by rw [Real.norm_eq_abs]; linarith [abs_nonneg (epRhoRHS γ t (ρ_loc t) (ω_loc t))]⟩
    have hdy : |y - y₀| ≤ τ := by rw [abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hdist_ρ : |ρ_loc y - ρ y₀| ≤ K * τ := by
      rw [← hρ_loc₀]
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hsol_left.2.2 t ht).2.2.2.1) (fun t ht ↦ (hder_bd t ht).1)
        (convex_Icc _ _) ⟨by linarith [hτ_pos], le_rfl⟩ hy
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left hdy hK_pos.le)
    have hdist_ω : |ω_loc y - ω y₀| ≤ K * τ := by
      rw [← hω_loc₀]
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hsol_left.2.2 t ht).2.2.2.2) (fun t ht ↦ (hder_bd t ht).2)
        (convex_Icc _ _) ⟨by linarith [hτ_pos], le_rfl⟩ hy
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left hdy hK_pos.le)
    have hKτ_lt : K * τ < rG := by
      have h2 := mul_le_mul_of_nonneg_left (min_le_right δ_p (rG / (2 * K))) hK_pos.le
      rw [show K * (rG / (2 * K)) = rG / 2 by field_simp [hK_pos.ne']] at h2; linarith
    have hτ_lt_rG : τ < rG := by
      nlinarith [show 1 ≤ K by dsimp [K]; linarith [le_max_right K_rhs 0]]
    have hdist_all : dist (y, ρ_loc y, ω_loc y) (y₀, ρ y₀, ω y₀) < rG := by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq]; exact lt_of_le_of_lt hdy hτ_lt_rG,
        by rw [Real.dist_eq]; exact lt_of_le_of_lt hdist_ρ hKτ_lt,
        by rw [Real.dist_eq]; exact lt_of_le_of_lt hdist_ω hKτ_lt⟩
    have hG_diff := hrG (y, ρ_loc y, ω_loc y) (hmem_B' y hy).1 (y₀, ρ y₀, ω y₀)
      (by simpa [hρ_loc₀, hω_loc₀] using (hmem_B' y₀ ⟨by linarith, le_rfl⟩).1) hdist_all
    rw [Real.dist_eq] at hG_diff; linarith [(abs_lt.mp hG_diff).1]

end SubsonicExtension

/-! ### 4. Concrete Non-Vacuity Witness on the Subsonic Friedman Trajectory -/

section Witness

/-- Concrete witness instantiating the subsonic momentum bound and uniform a priori bounds on the
explicit Friedman subsonic trajectory at $\gamma = 7/6$ on $(0, y_F(7/6))$. -/
theorem witness_subsonic_estimates_friedman :
    let γ : ℝ := 7 / 6
    let yF : ℝ := friedmanSonicPoint γ
    (∀ y ∈ Set.Ioo 0 yF,
      friedmanRho * friedmanOmega γ < friedmanRho * friedmanOmega γ * yF ^ 3 / y ^ 3) ∧
    (∃ C > 0, ∀ y ∈ Set.Ioo 0 yF,
      friedmanRho < C / y ^ ((3 : ℝ) + 4) ∧
      |friedmanOmega γ| ≤ Real.sqrt γ * C ^ ((γ - 1) / 2) / y ^ (1 + (3 + 4) * (γ - 1) / 2)) := by
  intro γ yF
  have hγ1 : 1 < γ := by norm_num [γ]
  have hγ2 : γ < 4 / 3 := by norm_num [γ]
  have hyF_pos : 0 < yF := friedmanSonicPoint_pos hγ1 hγ2
  have hsub := witness_friedman_subsonic_not_sonic.1
  have hsol := witness_friedman_subsonic_not_sonic.2.1
  have hmom := subsonic_cube_mul_rho_mul_omega_lt hγ2 le_rfl hsol
    continuousOn_const continuousOn_const
  obtain ⟨C, hC, hap⟩ := exists_subsonic_apriori_bounds hγ1 hγ2 (α := 4) (by norm_num [γ])
  have hyF_mem : yF ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩
  have hρ_ys : friedmanRho = sonicRho0 γ yF := by
    rw [sonicRho0_def, sonicOmega0_friedman hγ1 hγ2,
      sonicDensityOfOmega_friedman (by norm_num [γ])]
  have hω_ys : friedmanOmega γ = sonicOmega0 γ yF := (sonicOmega0_friedman hγ1 hγ2).symm
  exact ⟨hmom, C, hC, hap yF hyF_mem 0 ⟨le_rfl, hyF_pos⟩ (fun _ ↦ friedmanRho)
    (fun _ ↦ friedmanOmega γ) hsol hsub continuousOn_const continuousOn_const hρ_ys hω_ys⟩

end Witness

end Papers.arxiv_2107_12056
