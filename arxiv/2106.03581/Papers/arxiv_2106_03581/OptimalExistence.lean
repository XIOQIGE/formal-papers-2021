module

/- Source paper attribution (adapted work):
   Title: "Nonlinear Inequalities with Double Riesz Potentials"
   Authors: Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source: arXiv:2106.03581 (v1), https://arxiv.org/abs/2106.03581
     (Potential Analysis, 2021, DOI: 10.1007/s11118-021-09962-9)
   Copyright (c) 2021 Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (CC BY 4.0, Section 5).
   Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
     paper above. No endorsement by the original authors or licensor is implied. -/

public import Papers.arxiv_2106_03581.Nonexistence
public import Papers.arxiv_2106_03581.RieszAsymptotics

/-!
# Sharp Radial Existence and Optimal Parameter Characterization

This module formalizes the sharp radial existence propositions from Section 5 ("Optimal decay")
and the main existence and nonexistence equivalence theorem from Section 1 of Ghergu, Liu,
Miyamoto, and Moroz (`arXiv:2106.03581v1`) for the double-nonlocal Riesz potential inequality
$$u \ge I_\alpha * ((I_\beta * u^p) u^q) \quad \text{a.e. in } \mathbb{R}^N.$$

Using the asymptotic Riesz potential estimates from `RieszAsymptotics.lean` together with the
scaling homogeneity of `doubleRieszPotential`, we construct explicit positive continuous radial
solutions $U(x) = \lambda u_0(x)$ across the four optimal existence regimes:
1. the supercritical regime $p > \beta / (N - \alpha)$, $p + q > (N + \beta) / (N - \alpha)$,
   and $q > \beta / (N - \alpha)$ with sharp decay $U(x) \le C \lVert x \rVert^{-(N - \alpha)}$;
2. the sublinear subcritical regime
   $1 - \frac{N - \alpha - \beta}{N} p < q < \beta / (N - \alpha) < 1$ with sharp decay
   $U(x) \le C \lVert x \rVert^{-(N - \alpha - \beta) / (1 - q)}$;
3. the borderline dimension regime $\alpha + \beta = N$, $p > N / (N - \alpha)$, and $q = 1$ with
   near-optimal decay $U(x) \le C \lVert x \rVert^{-(N - \alpha - m)}$ for every $m > 0$;
4. the logarithmic borderline regime $p > N / (N - \alpha)$ and $q = \beta / (N - \alpha) < 1$
   with decay $U(x) \le C \lVert x \rVert^{-(N - \alpha)} (\log \lVert x \rVert)^m$ for every
   $m \ge (N - \alpha) / (N - \alpha - \beta)$.

Finally, combining these four constructions with the nonexistence results in `Preliminaries.lean`
and `Nonexistence.lean`, we prove the exact necessary and sufficient parameter characterization
for the existence of nontrivial nonnegative locally integrable solutions.

## Main declarations

* `Papers.arxiv_2106_03581.exists_radial_solution_of_gt_div`
* `Papers.arxiv_2106_03581.exists_radial_solution_of_sublinear_subcritical`
* `Papers.arxiv_2106_03581.exists_radial_solution_of_eq_dim_eq_one`
* `Papers.arxiv_2106_03581.exists_radial_solution_of_eq_div_lt_one`
* `Papers.arxiv_2106_03581.exists_nontrivial_doubleRieszSolution_iff`

## Source correspondence

* `\label{sharp-B1}`, `\label{cdd1}`, `\label{ulim}`:
  `Papers.arxiv_2106_03581.exists_radial_solution_of_gt_div`.
* `\label{sharp-B2}`:
  `Papers.arxiv_2106_03581.exists_radial_solution_of_sublinear_subcritical`.
* `\label{sharp-B1plus}`:
  `Papers.arxiv_2106_03581.exists_radial_solution_of_eq_dim_eq_one`.
* `\label{sharp-B1plusplus}`:
  `Papers.arxiv_2106_03581.exists_radial_solution_of_eq_div_lt_one`.
* `\label{t1}`:
  `Papers.arxiv_2106_03581.exists_nontrivial_doubleRieszSolution_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_03581

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal

/-! ### 1. Radial profile, logarithmic growth, and scaling helpers -/

private lemma one_add_norm_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 < 1 + ‖x‖ :=
  add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)

private lemma one_le_one_add_norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 1 ≤ 1 + ‖x‖ :=
  le_add_of_nonneg_right (norm_nonneg x)

private lemma continuous_one_add_norm_rpow (N : ℕ) (r : ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin N) ↦ (1 + ‖x‖) ^ r :=
  Continuous.rpow_const (continuous_const.add continuous_norm) fun x ↦
    Or.inl (one_add_norm_pos x).ne'

private lemma exp_one_add_norm_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    0 < Real.exp 1 + ‖x‖ :=
  add_pos_of_pos_of_nonneg (Real.exp_pos 1) (norm_nonneg x)

private lemma one_le_log_exp_one_add_norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    1 ≤ Real.log (Real.exp 1 + ‖x‖) := by
  have h1 : Real.exp 1 ≤ Real.exp 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + ‖x‖) := Real.log_le_log (Real.exp_pos 1) h1

private lemma continuous_log_exp_one_add_norm (N : ℕ) :
    Continuous fun x : EuclideanSpace ℝ (Fin N) ↦ Real.log (Real.exp 1 + ‖x‖) :=
  Continuous.log (continuous_const.add continuous_norm) fun x ↦ (exp_one_add_norm_pos x).ne'

private lemma log_exp_one_add_norm_le_rpow {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin N)) :
    Real.log (Real.exp 1 + ‖x‖) ≤ (1 + ε⁻¹) * (1 + ‖x‖) ^ ε := by
  have hx_pos : 0 < 1 + ‖x‖ := one_add_norm_pos x
  have hx_ge : 1 ≤ 1 + ‖x‖ := one_le_one_add_norm x
  have he_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hmul : Real.exp 1 + ‖x‖ ≤ Real.exp 1 * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
  have hlog1 : Real.log (Real.exp 1 + ‖x‖) ≤ 1 + Real.log (1 + ‖x‖) := by
    calc Real.log (Real.exp 1 + ‖x‖)
        ≤ Real.log (Real.exp 1 * (1 + ‖x‖)) :=
          Real.log_le_log (exp_one_add_norm_pos x) hmul
      _ = Real.log (Real.exp 1) + Real.log (1 + ‖x‖) :=
          Real.log_mul (Real.exp_pos 1).ne' hx_pos.ne'
      _ = 1 + Real.log (1 + ‖x‖) := by rw [Real.log_exp]
  have hrpow_ge : 1 ≤ (1 + ‖x‖) ^ ε := Real.one_le_rpow hx_ge hε.le
  have hrpow_pos : 0 < (1 + ‖x‖) ^ ε := zero_lt_one.trans_le hrpow_ge
  have hlog2 : Real.log (1 + ‖x‖) ≤ ε⁻¹ * (1 + ‖x‖) ^ ε := by
    have h1 : ε * Real.log (1 + ‖x‖) = Real.log ((1 + ‖x‖) ^ ε) :=
      (Real.log_rpow hx_pos ε).symm
    have h2 : Real.log ((1 + ‖x‖) ^ ε) ≤ (1 + ‖x‖) ^ ε - 1 :=
      Real.log_le_sub_one_of_pos hrpow_pos
    have h3 : ε * Real.log (1 + ‖x‖) ≤ (1 + ‖x‖) ^ ε := by linarith
    calc Real.log (1 + ‖x‖)
        = ε⁻¹ * (ε * Real.log (1 + ‖x‖)) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * (1 + ‖x‖) ^ ε := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hε.le)
  calc Real.log (Real.exp 1 + ‖x‖)
      ≤ 1 + Real.log (1 + ‖x‖) := hlog1
    _ ≤ (1 + ‖x‖) ^ ε + ε⁻¹ * (1 + ‖x‖) ^ ε := add_le_add hrpow_ge hlog2
    _ = (1 + ε⁻¹) * (1 + ‖x‖) ^ ε := by ring

private lemma log_exp_one_add_norm_le_two_mul_log_norm {N : ℕ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : Real.exp 1 ≤ ‖x‖) :
    Real.log (Real.exp 1 + ‖x‖) ≤ 2 * Real.log ‖x‖ := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx_pos : 0 < ‖x‖ := (Real.exp_pos 1).trans_le hx
  have hsq : Real.exp 1 + ‖x‖ ≤ ‖x‖ ^ (2 : ℕ) := by
    calc Real.exp 1 + ‖x‖
        ≤ ‖x‖ + ‖x‖ := by linarith
      _ = 2 * ‖x‖ := by ring
      _ ≤ Real.exp 1 * ‖x‖ := mul_le_mul_of_nonneg_right he2 hx_pos.le
      _ ≤ ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right hx hx_pos.le
      _ = ‖x‖ ^ (2 : ℕ) := (sq ‖x‖).symm
  calc Real.log (Real.exp 1 + ‖x‖)
      ≤ Real.log (‖x‖ ^ (2 : ℕ)) := Real.log_le_log (exp_one_add_norm_pos x) hsq
    _ = (2 : ℕ) * Real.log ‖x‖ := Real.log_pow ‖x‖ 2
    _ = 2 * Real.log ‖x‖ := by norm_num

private lemma not_ae_eq_zero_of_pos {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ∀ x, 0 < u x) :
    ¬ (u =ᵐ[volume] 0) := by
  intro hzero
  have hvol_ne : (volume : Measure (EuclideanSpace ℝ (Fin N))) ≠ 0 := by
    intro h0
    have hpos := Metric.measure_ball_pos
      (volume : Measure (EuclideanSpace ℝ (Fin N))) 0 zero_lt_one
    rw [h0] at hpos
    simp at hpos
  have : NeZero (volume : Measure (EuclideanSpace ℝ (Fin N))) := ⟨hvol_ne⟩
  obtain ⟨x, hx⟩ := hzero.exists
  exact (hu x).ne' hx

private lemma rieszPotentialOfReal_mul_ofReal_le {N : ℕ} {β p q a b : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (ha : 0 ≤ a)
    {y : EuclideanSpace ℝ (Fin N)}
    (h1 : rieszPotentialOfReal N β (fun z ↦ u₀ z ^ p) y ≤ ENNReal.ofReal a)
    (h2 : a * u₀ y ^ q ≤ b) :
    rieszPotentialOfReal N β (fun z ↦ u₀ z ^ p) y * ENNReal.ofReal (u₀ y ^ q) ≤
      ENNReal.ofReal b := by
  calc rieszPotentialOfReal N β (fun z ↦ u₀ z ^ p) y * ENNReal.ofReal (u₀ y ^ q)
      ≤ ENNReal.ofReal a * ENNReal.ofReal (u₀ y ^ q) := mul_le_mul_left h1 _
    _ = ENNReal.ofReal (a * u₀ y ^ q) := (ENNReal.ofReal_mul ha).symm
    _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal h2

private lemma doubleRieszPotential_le_rieszPotentialOfReal {N : ℕ} {α β p q : ℝ}
    {u₀ v : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : ∀ y, rieszPotentialOfReal N β (fun z ↦ u₀ z ^ p) y *
      ENNReal.ofReal (u₀ y ^ q) ≤ ENNReal.ofReal (v y))
    (x : EuclideanSpace ℝ (Fin N)) :
    doubleRieszPotential N α β p q u₀ x ≤ rieszPotentialOfReal N α v x := by
  rw [doubleRieszPotential_def, rieszPotentialOfReal_def]
  exact rieszPotentialENN_mono_ae (.of_forall h) x

private lemma isDoubleRieszSolution_of_le_mul
    {N : ℕ} {α β p q c₂ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 < p + q)
    (hc₂ : 0 < c₂)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu₀_cont : Continuous u₀) (hu₀_pos : ∀ x, 0 < u₀ x)
    (hu₀_rad : ∀ x y, ‖x‖ = ‖y‖ → u₀ x = u₀ y)
    (hdom : ∀ x, doubleRieszPotential N α β p q u₀ x ≤ ENNReal.ofReal (c₂ * u₀ x)) :
    ∃ U : EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ x, U x = c₂ ^ (-(1 / (p + q - 1))) * u₀ x) ∧
      Continuous U ∧ (∀ x, 0 < U x) ∧ (∀ x y, ‖x‖ = ‖y‖ → U x = U y) ∧
      IsDoubleRieszSolution N α β p q U ∧ ¬ (U =ᵐ[volume] 0) := by
  have hpq1 : 0 < p + q - 1 := sub_pos.mpr hpq
  set lam : ℝ := c₂ ^ (-(1 / (p + q - 1)))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hc₂ _
  have hscale : lam ^ (p + q) * c₂ = lam := by
    calc lam ^ (p + q) * c₂
        = (c₂ ^ (-(1 / (p + q - 1)))) ^ (p + q) * c₂ ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = c₂ ^ (-(1 / (p + q - 1)) * (p + q)) * c₂ ^ (1 : ℝ) := by
          rw [← Real.rpow_mul hc₂.le]
      _ = c₂ ^ (-(1 / (p + q - 1)) * (p + q) + 1) := by
          rw [← Real.rpow_add hc₂]
      _ = c₂ ^ (-(1 / (p + q - 1))) := by
          congr 1; field_simp [hpq1.ne']; ring
  have hsol : ∀ x, doubleRieszPotential N α β p q (fun y ↦ lam * u₀ y) x ≤
      ENNReal.ofReal (lam * u₀ x) := by
    intro x
    rw [doubleRieszPotential_const_mul hp hq hlam_pos.le
      (.of_forall fun y ↦ (hu₀_pos y).le) x]
    calc ENNReal.ofReal (lam ^ (p + q)) * doubleRieszPotential N α β p q u₀ x
        ≤ ENNReal.ofReal (lam ^ (p + q)) * ENNReal.ofReal (c₂ * u₀ x) :=
          mul_le_mul_right (hdom x) _
      _ = ENNReal.ofReal (lam ^ (p + q) * (c₂ * u₀ x)) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hlam_pos.le _)).symm
      _ = ENNReal.ofReal (lam * u₀ x) := by rw [← mul_assoc, hscale]
  refine ⟨fun x ↦ lam * u₀ x, fun _ ↦ rfl, continuous_const.mul hu₀_cont,
    fun x ↦ mul_pos hlam_pos (hu₀_pos x),
    fun x y hxy ↦ by dsimp only; rw [hu₀_rad x y hxy],
    isDoubleRieszSolution_iff.mpr
      ⟨(continuous_const.mul hu₀_cont).locallyIntegrable,
        .of_forall fun x ↦ (mul_pos hlam_pos (hu₀_pos x)).le,
        .of_forall fun x ↦ (hsol x).trans_lt ENNReal.ofReal_lt_top,
        .of_forall hsol⟩,
    not_ae_eq_zero_of_pos fun x ↦ mul_pos hlam_pos (hu₀_pos x)⟩

/-! ### 2. Sharp existence propositions in Section 5 -/

/-- Sharp existence in the supercritical regime `p > β / (N - α)`, `p + q > (N + β) / (N - α)`,
and `q > β / (N - α)` (Proposition 5.4 / `\label{sharp-B1}` of `arXiv:2106.03581v1`): there exists
a positive continuous radial solution `u` with `u(x) * ‖x‖^(N - α) ≤ C` for all `x`. -/
theorem exists_radial_solution_of_gt_div
    {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q)
    (hp_div : β / ((N : ℝ) - α) < p)
    (hpq_div : ((N : ℝ) + β) / ((N : ℝ) - α) < p + q)
    (hq_div : β / ((N : ℝ) - α) < q) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous u ∧ (∀ x, 0 < u x) ∧ (∀ x y, ‖x‖ = ‖y‖ → u x = u y) ∧
      IsDoubleRieszSolution N α β p q u ∧ ¬ (u =ᵐ[volume] 0) ∧
      ∃ C > 0, ∀ x, u x * ‖x‖ ^ ((N : ℝ) - α) ≤ C := by
  let E := EuclideanSpace ℝ (Fin N)
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hp_mul : β < p * ((N : ℝ) - α) := by
    have := (div_lt_iff₀ hsubα).mp hp_div; linarith
  have hq_mul : β < q * ((N : ℝ) - α) := by
    have := (div_lt_iff₀ hsubα).mp hq_div; linarith
  have hpq_mul : (N : ℝ) + β < (p + q) * ((N : ℝ) - α) := by
    have := (div_lt_iff₀ hsubα).mp hpq_div; linarith
  have hpq_gt_one : 1 < p + q := by
    have hgt1 : 1 < ((N : ℝ) + β) / ((N : ℝ) - α) :=
      (one_lt_div hsubα).mpr (by linarith)
    exact hgt1.trans hpq_div
  let u₀ : E → ℝ := fun x ↦ (1 + ‖x‖) ^ (-((N : ℝ) - α))
  have hu₀_cont : Continuous u₀ := continuous_one_add_norm_rpow N (-((N : ℝ) - α))
  have hu₀_pos : ∀ x, 0 < u₀ x := fun x ↦ Real.rpow_pos_of_pos (one_add_norm_pos x) _
  have hu₀_p_eq : ∀ x, u₀ x ^ p = (1 + ‖x‖) ^ (-(p * ((N : ℝ) - α))) := fun x ↦ by
    dsimp only [u₀]; rw [← Real.rpow_mul (one_add_norm_pos x).le]; congr 1; ring
  have hu₀_q_eq : ∀ x, u₀ x ^ q = (1 + ‖x‖) ^ (-(q * ((N : ℝ) - α))) := fun x ↦ by
    dsimp only [u₀]; rw [← Real.rpow_mul (one_add_norm_pos x).le]; congr 1; ring
  have hu₀_p_cont : Continuous fun x : E ↦ u₀ x ^ p :=
    (continuous_one_add_norm_rpow N (-(p * ((N : ℝ) - α)))).congr fun x ↦ (hu₀_p_eq x).symm
  obtain ⟨c₁, hc₁_pos, hc₁⟩ :=
    exists_rieszPotentialOfReal_le_one_add_norm_rpow hβ₀ hβN hp_mul zero_le_one
      hu₀_p_cont.locallyIntegrable (.of_forall fun x ↦ Real.rpow_nonneg (hu₀_pos x).le p)
      fun x ↦ by rw [hu₀_p_eq x, one_mul]
  have houter : ∃ C₁ > 0, ∃ s₂ : ℝ, (N : ℝ) < s₂ ∧
      ∀ y : E, rieszPotentialOfReal N β (fun z ↦ u₀ z ^ p) y * ENNReal.ofReal (u₀ y ^ q) ≤
        ENNReal.ofReal (C₁ * (1 + ‖y‖) ^ (-s₂)) := by
    rcases lt_trichotomy (p * ((N : ℝ) - α)) (N : ℝ) with hpN_lt | hpN_eq | hpN_gt
    · refine ⟨c₁, hc₁_pos, (p + q) * ((N : ℝ) - α) - β, by linarith, fun y ↦ ?_⟩
      have h1 := hc₁ y
      simp only [hpN_lt, ↓reduceIte] at h1
      refine rieszPotentialOfReal_mul_ofReal_le
        (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (one_add_norm_pos y).le _)) h1 ?_
      rw [hu₀_q_eq y, mul_assoc, ← Real.rpow_add (one_add_norm_pos y)]
      exact le_of_eq (by congr 2; ring)
    · set ε : ℝ := (q * ((N : ℝ) - α) - β) / 2
      have hε_pos : 0 < ε := by dsimp only [ε]; linarith
      refine ⟨c₁ * (1 + ε⁻¹), by positivity, (N : ℝ) - β + q * ((N : ℝ) - α) - ε,
        by dsimp only [ε]; linarith, fun y ↦ ?_⟩
      have h1 := hc₁ y
      simp only [hpN_eq, lt_irrefl, ↓reduceIte] at h1
      have hlog := log_exp_one_add_norm_le_rpow hε_pos y
      refine rieszPotentialOfReal_mul_ofReal_le
        (mul_nonneg hc₁_pos.le (mul_nonneg (Real.rpow_nonneg (one_add_norm_pos y).le _)
          (zero_le_one.trans (one_le_log_exp_one_add_norm y)))) h1 ?_
      calc c₁ * ((1 + ‖y‖) ^ (β - (N : ℝ)) * Real.log (Real.exp 1 + ‖y‖)) * u₀ y ^ q
          ≤ c₁ * ((1 + ‖y‖) ^ (β - (N : ℝ)) * ((1 + ε⁻¹) * (1 + ‖y‖) ^ ε)) * u₀ y ^ q := by
            gcongr
        _ = c₁ * (1 + ε⁻¹) * ((1 + ‖y‖) ^ (β - (N : ℝ)) * (1 + ‖y‖) ^ ε *
              (1 + ‖y‖) ^ (-(q * ((N : ℝ) - α)))) := by
            rw [hu₀_q_eq y]; ring
        _ = c₁ * (1 + ε⁻¹) * (1 + ‖y‖) ^ (-((N : ℝ) - β + q * ((N : ℝ) - α) - ε)) := by
            congr 1; rw [← Real.rpow_add (one_add_norm_pos y),
              ← Real.rpow_add (one_add_norm_pos y)]
            congr 1; ring
    · set ε : ℝ := (q * ((N : ℝ) - α) - β) / 2
      have hε_pos : 0 < ε := by dsimp only [ε]; linarith
      refine ⟨c₁ * (1 + ε⁻¹), by positivity, (N : ℝ) - β + q * ((N : ℝ) - α) - ε,
        by dsimp only [ε]; linarith, fun y ↦ ?_⟩
      have h1 := hc₁ y
      simp only [not_lt.mpr hpN_gt.le, hpN_gt.ne', ↓reduceIte] at h1
      have h1_le : (1 : ℝ) ≤ (1 + ε⁻¹) * (1 + ‖y‖) ^ ε := by
        have h1a : (1 : ℝ) ≤ 1 + ε⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hε_pos.le)
        have h1b : (1 : ℝ) ≤ (1 + ‖y‖) ^ ε := Real.one_le_rpow (one_le_one_add_norm y) hε_pos.le
        nlinarith
      refine rieszPotentialOfReal_mul_ofReal_le
        (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (one_add_norm_pos y).le _)) h1 ?_
      calc c₁ * (1 + ‖y‖) ^ (β - (N : ℝ)) * u₀ y ^ q
          = c₁ * ((1 + ‖y‖) ^ (β - (N : ℝ)) * 1) * u₀ y ^ q := by ring
        _ ≤ c₁ * ((1 + ‖y‖) ^ (β - (N : ℝ)) * ((1 + ε⁻¹) * (1 + ‖y‖) ^ ε)) * u₀ y ^ q := by
            gcongr
        _ = c₁ * (1 + ε⁻¹) * ((1 + ‖y‖) ^ (β - (N : ℝ)) * (1 + ‖y‖) ^ ε *
              (1 + ‖y‖) ^ (-(q * ((N : ℝ) - α)))) := by
            rw [hu₀_q_eq y]; ring
        _ = c₁ * (1 + ε⁻¹) * (1 + ‖y‖) ^ (-((N : ℝ) - β + q * ((N : ℝ) - α) - ε)) := by
            congr 1; rw [← Real.rpow_add (one_add_norm_pos y),
              ← Real.rpow_add (one_add_norm_pos y)]
            congr 1; ring
  obtain ⟨C₁, hC₁_pos, s₂, hs₂_gt_N, houter_bound⟩ := houter
  let v₂ : E → ℝ := fun y ↦ C₁ * (1 + ‖y‖) ^ (-s₂)
  have hv₂_cont : Continuous v₂ := continuous_const.mul (continuous_one_add_norm_rpow N (-s₂))
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    exists_rieszPotentialOfReal_le_one_add_norm_rpow hα₀ hαN (hαN.trans hs₂_gt_N) hC₁_pos.le
      hv₂_cont.locallyIntegrable (.of_forall fun y ↦ mul_nonneg hC₁_pos.le
        (Real.rpow_nonneg (one_add_norm_pos y).le _)) fun _ ↦ le_rfl
  have hdom : ∀ x : E, doubleRieszPotential N α β p q u₀ x ≤ ENNReal.ofReal (c₂ * u₀ x) := by
    intro x
    have h2 := hc₂ x
    simp only [not_lt.mpr hs₂_gt_N.le, hs₂_gt_N.ne', ↓reduceIte] at h2
    have hexp : α - (N : ℝ) = -((N : ℝ) - α) := by ring
    rw [hexp] at h2
    exact (doubleRieszPotential_le_rieszPotentialOfReal houter_bound x).trans h2
  obtain ⟨U, hU_eq, hU_cont, hU_pos, hU_rad, hU_sol, hU_ne⟩ :=
    isDoubleRieszSolution_of_le_mul hp hq hpq_gt_one hc₂_pos hu₀_cont hu₀_pos
      (fun x y hxy ↦ by dsimp only [u₀]; rw [hxy]) hdom
  set lam : ℝ := c₂ ^ (-(1 / (p + q - 1)))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hc₂_pos _
  refine ⟨U, hU_cont, hU_pos, hU_rad, hU_sol, hU_ne, lam, hlam_pos, fun x ↦ ?_⟩
  rw [hU_eq x]
  dsimp only [u₀]
  have hrpow_le : ‖x‖ ^ ((N : ℝ) - α) ≤ (1 + ‖x‖) ^ ((N : ℝ) - α) :=
    Real.rpow_le_rpow (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) hsubα.le
  calc lam * (1 + ‖x‖) ^ (-((N : ℝ) - α)) * ‖x‖ ^ ((N : ℝ) - α)
      ≤ lam * (1 + ‖x‖) ^ (-((N : ℝ) - α)) * (1 + ‖x‖) ^ ((N : ℝ) - α) :=
        mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hlam_pos.le
          (Real.rpow_nonneg (one_add_norm_pos x).le _))
    _ = lam * ((1 + ‖x‖) ^ (-((N : ℝ) - α)) * (1 + ‖x‖) ^ ((N : ℝ) - α)) := by ring
    _ = lam := by
        rw [← Real.rpow_add (one_add_norm_pos x), neg_add_cancel, Real.rpow_zero, mul_one]

/-- Sharp existence in the sublinear regime `1 - ((N - α - β) / N) * p < q < β / (N - α) < 1`
(Proposition 5.5 / `\label{sharp-B2}` of `arXiv:2106.03581v1`): there exists a positive continuous
radial solution `u` with `u(x) * ‖x‖^((N - α - β) / (1 - q)) ≤ C` for all `x`. -/
theorem exists_radial_solution_of_sublinear_subcritical
    {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q)
    (hq_low : 1 - ((N : ℝ) - α - β) / (N : ℝ) * p < q)
    (hq_high : q < β / ((N : ℝ) - α))
    (hq_one : q < 1) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous u ∧ (∀ x, 0 < u x) ∧ (∀ x y, ‖x‖ = ‖y‖ → u x = u y) ∧
      IsDoubleRieszSolution N α β p q u ∧ ¬ (u =ᵐ[volume] 0) ∧
      ∃ C > 0, ∀ x, u x * ‖x‖ ^ (((N : ℝ) - α - β) / (1 - q)) ≤ C := by
  let E := EuclideanSpace ℝ (Fin N)
  have hN_pos : (0 : ℝ) < N := hα₀.trans hαN
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have h1q : 0 < 1 - q := sub_pos.mpr hq_one
  have hdim : 0 < (N : ℝ) - α - β := by
    by_contra hle
    push Not at hle
    have hmul : ((N : ℝ) - α - β) / (N : ℝ) * p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hle hN_pos.le) hp.le
    linarith
  have hpq_gt_one : 1 < p + q := by
    have h1 : 1 - q < ((N : ℝ) - α - β) / (N : ℝ) * p := by linarith
    have h2 : ((N : ℝ) - α - β) / (N : ℝ) * p < p := by
      have hfrac : ((N : ℝ) - α - β) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by linarith)
      exact mul_lt_of_lt_one_left hp hfrac
    linarith
  set k : ℝ := ((N : ℝ) - α - β) / (1 - q)
  have hk_pos : 0 < k := div_pos hdim h1q
  have hpk_gt_N : (N : ℝ) < p * k := by
    have h1 : 1 - q < ((N : ℝ) - α - β) / (N : ℝ) * p := by linarith
    have h2 : (1 - q) * (N : ℝ) < ((N : ℝ) - α - β) * p := by
      have := mul_lt_mul_of_pos_right h1 hN_pos
      calc (1 - q) * (N : ℝ) < ((N : ℝ) - α - β) / (N : ℝ) * p * (N : ℝ) := this
        _ = ((N : ℝ) - α - β) * p := by field_simp [hN_pos.ne']
    dsimp only [k]
    rw [mul_div_assoc', lt_div_iff₀ h1q]
    linarith
  let u₀ : E → ℝ := fun x ↦ (1 + ‖x‖) ^ (-k)
  have hu₀_cont : Continuous u₀ := continuous_one_add_norm_rpow N (-k)
  have hu₀_pos : ∀ x, 0 < u₀ x := fun x ↦ Real.rpow_pos_of_pos (one_add_norm_pos x) _
  have hu₀_p_eq : ∀ x, u₀ x ^ p = (1 + ‖x‖) ^ (-(p * k)) := fun x ↦ by
    dsimp only [u₀]; rw [← Real.rpow_mul (one_add_norm_pos x).le]; congr 1; ring
  have hu₀_q_eq : ∀ x, u₀ x ^ q = (1 + ‖x‖) ^ (-(q * k)) := fun x ↦ by
    dsimp only [u₀]; rw [← Real.rpow_mul (one_add_norm_pos x).le]; congr 1; ring
  have hu₀_p_cont : Continuous fun x : E ↦ u₀ x ^ p :=
    (continuous_one_add_norm_rpow N (-(p * k))).congr fun x ↦ (hu₀_p_eq x).symm
  obtain ⟨c₁, hc₁_pos, hc₁⟩ :=
    exists_rieszPotentialOfReal_le_one_add_norm_rpow hβ₀ hβN (hβN.trans hpk_gt_N) zero_le_one
      hu₀_p_cont.locallyIntegrable (.of_forall fun x ↦ Real.rpow_nonneg (hu₀_pos x).le p)
      fun x ↦ by rw [hu₀_p_eq x, one_mul]
  set s₂ : ℝ := ((N : ℝ) - β - α * q) / (1 - q)
  have hs₂_gt_α : α < s₂ := by
    dsimp only [s₂]; rw [lt_div_iff₀ h1q]; linarith
  have hs₂_lt_N : s₂ < (N : ℝ) := by
    have hq_mul : q * ((N : ℝ) - α) < β := (lt_div_iff₀ hsubα).mp hq_high
    dsimp only [s₂]; rw [div_lt_iff₀ h1q]; linarith
  have hexp_eq : β - (N : ℝ) - q * k = -s₂ := by
    dsimp only [k, s₂]; field_simp [h1q.ne']; ring
  have hα_sub_s₂ : α - s₂ = -k := by
    dsimp only [k, s₂]; field_simp [h1q.ne']; ring
  let v₂ : E → ℝ := fun y ↦ c₁ * (1 + ‖y‖) ^ (-s₂)
  have hv₂_cont : Continuous v₂ := continuous_const.mul (continuous_one_add_norm_rpow N (-s₂))
  have hdom_inner : ∀ y : E,
      rieszPotentialOfReal N β (fun z ↦ u₀ z ^ p) y * ENNReal.ofReal (u₀ y ^ q) ≤
        ENNReal.ofReal (v₂ y) := by
    intro y
    have h1 := hc₁ y
    simp only [not_lt.mpr hpk_gt_N.le, hpk_gt_N.ne', ↓reduceIte] at h1
    refine rieszPotentialOfReal_mul_ofReal_le
      (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (one_add_norm_pos y).le _)) h1 ?_
    dsimp only [v₂]
    rw [hu₀_q_eq y, mul_assoc, ← Real.rpow_add (one_add_norm_pos y), ← sub_eq_add_neg, hexp_eq]
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    exists_rieszPotentialOfReal_le_one_add_norm_rpow hα₀ hαN hs₂_gt_α hc₁_pos.le
      hv₂_cont.locallyIntegrable (.of_forall fun y ↦ mul_nonneg hc₁_pos.le
        (Real.rpow_nonneg (one_add_norm_pos y).le _)) fun _ ↦ le_rfl
  have hdom : ∀ x : E, doubleRieszPotential N α β p q u₀ x ≤ ENNReal.ofReal (c₂ * u₀ x) := by
    intro x
    have h2 := hc₂ x
    simp only [hs₂_lt_N, ↓reduceIte, hα_sub_s₂] at h2
    exact (doubleRieszPotential_le_rieszPotentialOfReal hdom_inner x).trans h2
  obtain ⟨U, hU_eq, hU_cont, hU_pos, hU_rad, hU_sol, hU_ne⟩ :=
    isDoubleRieszSolution_of_le_mul hp hq hpq_gt_one hc₂_pos hu₀_cont hu₀_pos
      (fun x y hxy ↦ by dsimp only [u₀]; rw [hxy]) hdom
  set lam : ℝ := c₂ ^ (-(1 / (p + q - 1)))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hc₂_pos _
  refine ⟨U, hU_cont, hU_pos, hU_rad, hU_sol, hU_ne, lam, hlam_pos, fun x ↦ ?_⟩
  rw [hU_eq x]
  dsimp only [u₀]
  have hrpow_le : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
    Real.rpow_le_rpow (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) hk_pos.le
  calc lam * (1 + ‖x‖) ^ (-k) * ‖x‖ ^ k
      ≤ lam * (1 + ‖x‖) ^ (-k) * (1 + ‖x‖) ^ k :=
        mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hlam_pos.le
          (Real.rpow_nonneg (one_add_norm_pos x).le _))
    _ = lam * ((1 + ‖x‖) ^ (-k) * (1 + ‖x‖) ^ k) := by ring
    _ = lam := by
        rw [← Real.rpow_add (one_add_norm_pos x), neg_add_cancel, Real.rpow_zero, mul_one]

/-- Sharp existence in the borderline case `α + β = N`, `p > N / (N - α)`, and `q = 1`
(Proposition 5.6 / `\label{sharp-B1plus}` of `arXiv:2106.03581v1`): for every `m > 0`, there exists
a positive continuous radial solution `u` with `u(x) * ‖x‖^(N - α - m) ≤ C` for `‖x‖ ≥ 1`. -/
theorem exists_radial_solution_of_eq_dim_eq_one
    {N : ℕ} {α β p q m : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hdim : α + β = (N : ℝ))
    (hp : (N : ℝ) / ((N : ℝ) - α) < p)
    (hq : q = 1) (hm : 0 < m) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous u ∧ (∀ x, 0 < u x) ∧ (∀ x y, ‖x‖ = ‖y‖ → u x = u y) ∧
      IsDoubleRieszSolution N α β p q u ∧ ¬ (u =ᵐ[volume] 0) ∧
      ∃ C > 0, ∀ x, 1 ≤ ‖x‖ → u x * ‖x‖ ^ ((N : ℝ) - α - m) ≤ C := by
  let E := EuclideanSpace ℝ (Fin N)
  have hsubα : (N : ℝ) - α = β := by linarith
  have hp_pos : 0 < p := (div_pos (hα₀.trans hαN) hβ₀).trans (by rwa [hsubα] at hp)
  have hq_pos : 0 < q := by linarith
  have hpq_gt_one : 1 < p + q := by linarith
  have hβ_sub : 0 < β - (N : ℝ) / p := by
    have h1 : (N : ℝ) < p * β := by
      have := (div_lt_iff₀ hβ₀).mp (by rwa [hsubα] at hp); linarith
    have h2 : (N : ℝ) / p < β := (div_lt_iff₀ hp_pos).mpr (by linarith)
    linarith
  set δ : ℝ := min (m / 2) ((β - (N : ℝ) / p) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hm) (half_pos hβ_sub)
  have hδ_le_m : δ ≤ m := (min_le_left _ _).trans (by linarith)
  have hδ_lt_sub : δ < β - (N : ℝ) / p := (min_le_right _ _).trans_lt (by linarith)
  set k : ℝ := β - δ
  have hk_pos : 0 < k := by
    have : 0 < (N : ℝ) / p := div_pos (hα₀.trans hαN) hp_pos
    dsimp only [k]; linarith
  have hk_lt_β : k < β := by dsimp only [k]; linarith
  have hpk_gt_N : (N : ℝ) < p * k := by
    have hk_gt : (N : ℝ) / p < k := by dsimp only [k]; linarith
    have := mul_lt_mul_of_pos_left hk_gt hp_pos
    rwa [mul_div_cancel₀ _ hp_pos.ne'] at this
  let u₀ : E → ℝ := fun x ↦ (1 + ‖x‖) ^ (-k)
  have hu₀_cont : Continuous u₀ := continuous_one_add_norm_rpow N (-k)
  have hu₀_pos : ∀ x, 0 < u₀ x := fun x ↦ Real.rpow_pos_of_pos (one_add_norm_pos x) _
  have hu₀_p_eq : ∀ x, u₀ x ^ p = (1 + ‖x‖) ^ (-(p * k)) := fun x ↦ by
    dsimp only [u₀]; rw [← Real.rpow_mul (one_add_norm_pos x).le]; congr 1; ring
  have hu₀_p_cont : Continuous fun x : E ↦ u₀ x ^ p :=
    (continuous_one_add_norm_rpow N (-(p * k))).congr fun x ↦ (hu₀_p_eq x).symm
  obtain ⟨c₁, hc₁_pos, hc₁⟩ :=
    exists_rieszPotentialOfReal_le_one_add_norm_rpow hβ₀ hβN (hβN.trans hpk_gt_N) zero_le_one
      hu₀_p_cont.locallyIntegrable (.of_forall fun x ↦ Real.rpow_nonneg (hu₀_pos x).le p)
      fun x ↦ by rw [hu₀_p_eq x, one_mul]
  set s₂ : ℝ := (N : ℝ) - β + k
  have hs₂_gt_α : α < s₂ := by dsimp only [s₂]; linarith
  have hs₂_lt_N : s₂ < (N : ℝ) := by dsimp only [s₂]; linarith
  have hα_sub_s₂ : α - s₂ = -k := by dsimp only [s₂]; linarith
  let v₂ : E → ℝ := fun y ↦ c₁ * (1 + ‖y‖) ^ (-s₂)
  have hv₂_cont : Continuous v₂ := continuous_const.mul (continuous_one_add_norm_rpow N (-s₂))
  have hdom_inner : ∀ y : E,
      rieszPotentialOfReal N β (fun z ↦ u₀ z ^ p) y * ENNReal.ofReal (u₀ y ^ q) ≤
        ENNReal.ofReal (v₂ y) := by
    intro y
    have h1 := hc₁ y
    simp only [not_lt.mpr hpk_gt_N.le, hpk_gt_N.ne', ↓reduceIte] at h1
    refine rieszPotentialOfReal_mul_ofReal_le
      (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (one_add_norm_pos y).le _)) h1 ?_
    dsimp only [v₂, u₀]
    rw [hq, Real.rpow_one, mul_assoc, ← Real.rpow_add (one_add_norm_pos y)]
    exact le_of_eq (by congr 2; dsimp only [s₂]; ring)
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    exists_rieszPotentialOfReal_le_one_add_norm_rpow hα₀ hαN hs₂_gt_α hc₁_pos.le
      hv₂_cont.locallyIntegrable (.of_forall fun y ↦ mul_nonneg hc₁_pos.le
        (Real.rpow_nonneg (one_add_norm_pos y).le _)) fun _ ↦ le_rfl
  have hdom : ∀ x : E, doubleRieszPotential N α β p q u₀ x ≤ ENNReal.ofReal (c₂ * u₀ x) := by
    intro x
    have h2 := hc₂ x
    simp only [hs₂_lt_N, ↓reduceIte, hα_sub_s₂] at h2
    exact (doubleRieszPotential_le_rieszPotentialOfReal hdom_inner x).trans h2
  obtain ⟨U, hU_eq, hU_cont, hU_pos, hU_rad, hU_sol, hU_ne⟩ :=
    isDoubleRieszSolution_of_le_mul hp_pos hq_pos hpq_gt_one hc₂_pos hu₀_cont hu₀_pos
      (fun x y hxy ↦ by dsimp only [u₀]; rw [hxy]) hdom
  set lam : ℝ := c₂ ^ (-(1 / (p + q - 1)))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hc₂_pos _
  refine ⟨U, hU_cont, hU_pos, hU_rad, hU_sol, hU_ne, lam, hlam_pos, fun x hx1 ↦ ?_⟩
  rw [hU_eq x]
  dsimp only [u₀]
  have hexp_le : (N : ℝ) - α - m ≤ k := by dsimp only [k]; linarith
  have hrpow1 : ‖x‖ ^ ((N : ℝ) - α - m) ≤ ‖x‖ ^ k :=
    Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
  have hrpow2 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
    Real.rpow_le_rpow (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) hk_pos.le
  calc lam * (1 + ‖x‖) ^ (-k) * ‖x‖ ^ ((N : ℝ) - α - m)
      ≤ lam * (1 + ‖x‖) ^ (-k) * (1 + ‖x‖) ^ k :=
        mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) (mul_nonneg hlam_pos.le
          (Real.rpow_nonneg (one_add_norm_pos x).le _))
    _ = lam * ((1 + ‖x‖) ^ (-k) * (1 + ‖x‖) ^ k) := by ring
    _ = lam := by
        rw [← Real.rpow_add (one_add_norm_pos x), neg_add_cancel, Real.rpow_zero, mul_one]

/-- Sharp existence in the logarithmic borderline case `p > N / (N - α)` and `q = β / (N - α) < 1`
(Proposition 5.7 / `\label{sharp-B1plusplus}` of `arXiv:2106.03581v1`): for every
`m ≥ (N - α) / (N - α - β)`, there exists a positive continuous radial solution `u` with
`u(x) * ‖x‖^(N - α) * (log ‖x‖)^(-m) ≤ C` for `‖x‖ ≥ Real.exp 1`. -/
theorem exists_radial_solution_of_eq_div_lt_one
    {N : ℕ} {α β p q m : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : (N : ℝ) / ((N : ℝ) - α) < p)
    (hq_eq : q = β / ((N : ℝ) - α))
    (hq_one : q < 1)
    (hm : ((N : ℝ) - α) / ((N : ℝ) - α - β) ≤ m) :
    ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous u ∧ (∀ x, 0 < u x) ∧ (∀ x y, ‖x‖ = ‖y‖ → u x = u y) ∧
      IsDoubleRieszSolution N α β p q u ∧ ¬ (u =ᵐ[volume] 0) ∧
      ∃ C > 0, ∀ x, Real.exp 1 ≤ ‖x‖ →
        u x * ‖x‖ ^ ((N : ℝ) - α) * Real.log ‖x‖ ^ (-m) ≤ C := by
  let E := EuclideanSpace ℝ (Fin N)
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hq_pos : 0 < q := by rw [hq_eq]; exact div_pos hβ₀ hsubα
  have hq_mul : q * ((N : ℝ) - α) = β := by rw [hq_eq]; exact div_mul_cancel₀ β hsubα.ne'
  have hdim : 0 < (N : ℝ) - α - β := by
    have hlt : β < (N : ℝ) - α := (div_lt_one hsubα).mp (hq_eq ▸ hq_one)
    linarith
  have hm_pos : 0 < m := (div_pos hsubα hdim).trans_le hm
  have hp_gt_one : 1 < p :=
    ((one_lt_div hsubα).mpr (by linarith)).trans hp
  have hpq_gt_one : 1 < p + q := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt_one
  have hp_mul : (N : ℝ) < p * ((N : ℝ) - α) := by
    have := (div_lt_iff₀ hsubα).mp hp; linarith
  let u₀ : E → ℝ := fun x ↦
    (1 + ‖x‖) ^ (-((N : ℝ) - α)) * Real.log (Real.exp 1 + ‖x‖) ^ m
  have hu₀_cont : Continuous u₀ :=
    (continuous_one_add_norm_rpow N (-((N : ℝ) - α))).mul
      (Continuous.rpow_const (continuous_log_exp_one_add_norm N) fun x ↦
        Or.inl (zero_lt_one.trans_le (one_le_log_exp_one_add_norm x)).ne')
  have hu₀_pos : ∀ x, 0 < u₀ x := fun x ↦
    mul_pos (Real.rpow_pos_of_pos (one_add_norm_pos x) _)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_log_exp_one_add_norm x)) _)
  set δ : ℝ := (p * ((N : ℝ) - α) - (N : ℝ)) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set s₁ : ℝ := (N : ℝ) + δ
  have hs₁_gt_N : (N : ℝ) < s₁ := by dsimp only [s₁]; linarith
  set ε : ℝ := δ / (m * p)
  have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos hm_pos hp_pos)
  set C₀ : ℝ := (1 + ε⁻¹) ^ (m * p)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (by positivity) _
  have hu₀_p_bound : ∀ x : E, u₀ x ^ p ≤ C₀ * (1 + ‖x‖) ^ (-s₁) := by
    intro x
    have hlog_ge : 1 ≤ Real.log (Real.exp 1 + ‖x‖) := one_le_log_exp_one_add_norm x
    have hlog_pos : 0 < Real.log (Real.exp 1 + ‖x‖) := zero_lt_one.trans_le hlog_ge
    have hlog_le : Real.log (Real.exp 1 + ‖x‖) ≤ (1 + ε⁻¹) * (1 + ‖x‖) ^ ε :=
      log_exp_one_add_norm_le_rpow hε_pos x
    have hpow_log : Real.log (Real.exp 1 + ‖x‖) ^ (m * p) ≤ C₀ * (1 + ‖x‖) ^ δ := by
      calc Real.log (Real.exp 1 + ‖x‖) ^ (m * p)
          ≤ ((1 + ε⁻¹) * (1 + ‖x‖) ^ ε) ^ (m * p) :=
            Real.rpow_le_rpow hlog_pos.le hlog_le (mul_nonneg hm_pos.le hp_pos.le)
        _ = C₀ * ((1 + ‖x‖) ^ ε) ^ (m * p) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (one_add_norm_pos x).le _)
        _ = C₀ * (1 + ‖x‖) ^ δ := by
            congr 1; rw [← Real.rpow_mul (one_add_norm_pos x).le]
            congr 1; dsimp only [ε]; field_simp [hm_pos.ne', hp_pos.ne']
    calc u₀ x ^ p
        = ((1 + ‖x‖) ^ (-((N : ℝ) - α))) ^ p * (Real.log (Real.exp 1 + ‖x‖) ^ m) ^ p :=
          Real.mul_rpow (Real.rpow_nonneg (one_add_norm_pos x).le _)
            (Real.rpow_nonneg hlog_pos.le _)
      _ = (1 + ‖x‖) ^ (-(p * ((N : ℝ) - α))) * Real.log (Real.exp 1 + ‖x‖) ^ (m * p) := by
          rw [← Real.rpow_mul (one_add_norm_pos x).le, ← Real.rpow_mul hlog_pos.le]
          congr 1; congr 1; ring
      _ ≤ (1 + ‖x‖) ^ (-(p * ((N : ℝ) - α))) * (C₀ * (1 + ‖x‖) ^ δ) :=
          mul_le_mul_of_nonneg_left hpow_log
            (Real.rpow_nonneg (one_add_norm_pos x).le _)
      _ = C₀ * ((1 + ‖x‖) ^ (-(p * ((N : ℝ) - α))) * (1 + ‖x‖) ^ δ) := by ring
      _ = C₀ * (1 + ‖x‖) ^ (-s₁) := by
          congr 1; rw [← Real.rpow_add (one_add_norm_pos x)]
          congr 1; dsimp only [s₁, δ]; ring
  have hu₀_p_cont : Continuous fun x : E ↦ u₀ x ^ p :=
    Continuous.rpow_const hu₀_cont fun x ↦ Or.inl (hu₀_pos x).ne'
  obtain ⟨c₁, hc₁_pos, hc₁⟩ :=
    exists_rieszPotentialOfReal_le_one_add_norm_rpow hβ₀ hβN (hβN.trans hs₁_gt_N) hC₀_pos.le
      hu₀_p_cont.locallyIntegrable (.of_forall fun x ↦ Real.rpow_nonneg (hu₀_pos x).le p)
      hu₀_p_bound
  let v₂ : E → ℝ := fun y ↦
    c₁ * (1 + ‖y‖) ^ (-(N : ℝ)) * Real.log (Real.exp 1 + ‖y‖) ^ (m * q)
  have hv₂_cont : Continuous v₂ :=
    (continuous_const.mul (continuous_one_add_norm_rpow N (-(N : ℝ)))).mul
      (Continuous.rpow_const (continuous_log_exp_one_add_norm N) fun y ↦
        Or.inl (zero_lt_one.trans_le (one_le_log_exp_one_add_norm y)).ne')
  have hv₂_nn : ∀ y : E, 0 ≤ v₂ y := fun y ↦
    mul_nonneg (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (one_add_norm_pos y).le _))
      (Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_one_add_norm y)) _)
  have hdom_inner : ∀ y : E,
      rieszPotentialOfReal N β (fun z ↦ u₀ z ^ p) y * ENNReal.ofReal (u₀ y ^ q) ≤
        ENNReal.ofReal (v₂ y) := by
    intro y
    have h1 := hc₁ y
    simp only [not_lt.mpr hs₁_gt_N.le, hs₁_gt_N.ne', ↓reduceIte] at h1
    have hlog_pos : 0 < Real.log (Real.exp 1 + ‖y‖) :=
      zero_lt_one.trans_le (one_le_log_exp_one_add_norm y)
    have hu₀_q : u₀ y ^ q = (1 + ‖y‖) ^ (-β) * Real.log (Real.exp 1 + ‖y‖) ^ (m * q) := by
      dsimp only [u₀]
      rw [Real.mul_rpow (Real.rpow_nonneg (one_add_norm_pos y).le _)
          (Real.rpow_nonneg hlog_pos.le _),
        ← Real.rpow_mul (one_add_norm_pos y).le, ← Real.rpow_mul hlog_pos.le]
      congr 2; linarith
    refine rieszPotentialOfReal_mul_ofReal_le
      (mul_nonneg hc₁_pos.le (Real.rpow_nonneg (one_add_norm_pos y).le _)) h1 ?_
    dsimp only [v₂]
    rw [hu₀_q, ← mul_assoc, mul_assoc c₁, ← Real.rpow_add (one_add_norm_pos y)]
    exact le_of_eq (by congr 3; ring)
  have hσ_gt : -1 < m * q := by
    have : 0 < m * q := mul_pos hm_pos hq_pos; linarith
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    exists_rieszPotentialOfReal_le_one_add_norm_mul_log hα₀ hαN hσ_gt hc₁_pos.le
      hv₂_cont.locallyIntegrable (.of_forall hv₂_nn) fun _ ↦ le_rfl
  have hmq_le : m * q + 1 ≤ m := by
    have h1q : 1 - q = ((N : ℝ) - α - β) / ((N : ℝ) - α) := by
      rw [hq_eq]; field_simp [hsubα.ne']
    have hmul1 : 1 ≤ m * (1 - q) := by
      rw [h1q]
      have := mul_le_mul_of_nonneg_right hm (div_nonneg hdim.le hsubα.le)
      rwa [div_mul_div_cancel₀ hdim.ne', div_self hsubα.ne'] at this
    linarith
  have hdom : ∀ x : E, doubleRieszPotential N α β p q u₀ x ≤ ENNReal.ofReal (c₂ * u₀ x) := by
    intro x
    have hlog_pow : Real.log (Real.exp 1 + ‖x‖) ^ (m * q + 1) ≤
        Real.log (Real.exp 1 + ‖x‖) ^ m :=
      Real.rpow_le_rpow_of_exponent_le (one_le_log_exp_one_add_norm x) hmq_le
    have hle : c₂ * (1 + ‖x‖) ^ (α - (N : ℝ)) * Real.log (Real.exp 1 + ‖x‖) ^ (m * q + 1) ≤
        c₂ * u₀ x := by
      dsimp only [u₀]
      have hexp : α - (N : ℝ) = -((N : ℝ) - α) := by ring
      rw [hexp, mul_assoc c₂]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_pow
          (Real.rpow_nonneg (one_add_norm_pos x).le _)) hc₂_pos.le
    exact (doubleRieszPotential_le_rieszPotentialOfReal hdom_inner x).trans
      ((hc₂ x).trans (ENNReal.ofReal_le_ofReal hle))
  obtain ⟨U, hU_eq, hU_cont, hU_pos, hU_rad, hU_sol, hU_ne⟩ :=
    isDoubleRieszSolution_of_le_mul hp_pos hq_pos hpq_gt_one hc₂_pos hu₀_cont hu₀_pos
      (fun x y hxy ↦ by dsimp only [u₀]; rw [hxy]) hdom
  set lam : ℝ := c₂ ^ (-(1 / (p + q - 1)))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hc₂_pos _
  refine ⟨U, hU_cont, hU_pos, hU_rad, hU_sol, hU_ne, lam * 2 ^ m, by positivity, fun x hx ↦ ?_⟩
  rw [hU_eq x]
  dsimp only [u₀]
  have hlog_norm_ge : 1 ≤ Real.log ‖x‖ := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ‖x‖ := Real.log_le_log (Real.exp_pos 1) hx
  have hlog_norm_pos : 0 < Real.log ‖x‖ := zero_lt_one.trans_le hlog_norm_ge
  have hlog_le2 : Real.log (Real.exp 1 + ‖x‖) ≤ 2 * Real.log ‖x‖ :=
    log_exp_one_add_norm_le_two_mul_log_norm hx
  have hlog_pow_le : Real.log (Real.exp 1 + ‖x‖) ^ m * Real.log ‖x‖ ^ (-m) ≤ 2 ^ m := by
    calc Real.log (Real.exp 1 + ‖x‖) ^ m * Real.log ‖x‖ ^ (-m)
        ≤ (2 * Real.log ‖x‖) ^ m * Real.log ‖x‖ ^ (-m) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (zero_le_one.trans (one_le_log_exp_one_add_norm x))
              hlog_le2 hm_pos.le)
            (Real.rpow_nonneg hlog_norm_pos.le _)
      _ = 2 ^ m * (Real.log ‖x‖ ^ m * Real.log ‖x‖ ^ (-m)) := by
          rw [Real.mul_rpow zero_le_two hlog_norm_pos.le]; ring
      _ = 2 ^ m := by
          rw [← Real.rpow_add hlog_norm_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hrpow_norm : (1 + ‖x‖) ^ (-((N : ℝ) - α)) * ‖x‖ ^ ((N : ℝ) - α) ≤ 1 := by
    have hle_rpow : ‖x‖ ^ ((N : ℝ) - α) ≤ (1 + ‖x‖) ^ ((N : ℝ) - α) :=
      Real.rpow_le_rpow (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) hsubα.le
    calc (1 + ‖x‖) ^ (-((N : ℝ) - α)) * ‖x‖ ^ ((N : ℝ) - α)
        ≤ (1 + ‖x‖) ^ (-((N : ℝ) - α)) * (1 + ‖x‖) ^ ((N : ℝ) - α) :=
          mul_le_mul_of_nonneg_left hle_rpow (Real.rpow_nonneg (one_add_norm_pos x).le _)
      _ = 1 := by
          rw [← Real.rpow_add (one_add_norm_pos x), neg_add_cancel, Real.rpow_zero]
  calc lam * ((1 + ‖x‖) ^ (-((N : ℝ) - α)) * Real.log (Real.exp 1 + ‖x‖) ^ m) *
          ‖x‖ ^ ((N : ℝ) - α) * Real.log ‖x‖ ^ (-m)
      = lam * ((1 + ‖x‖) ^ (-((N : ℝ) - α)) * ‖x‖ ^ ((N : ℝ) - α)) *
          (Real.log (Real.exp 1 + ‖x‖) ^ m * Real.log ‖x‖ ^ (-m)) := by ring
    _ ≤ lam * 1 * 2 ^ m := by
        have h1 : lam * ((1 + ‖x‖) ^ (-((N : ℝ) - α)) * ‖x‖ ^ ((N : ℝ) - α)) ≤ lam * 1 :=
          mul_le_mul_of_nonneg_left hrpow_norm hlam_pos.le
        exact mul_le_mul h1 hlog_pow_le
          (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_one_add_norm x)) _)
            (Real.rpow_nonneg hlog_norm_pos.le _))
          (mul_nonneg hlam_pos.le zero_le_one)
    _ = lam * 2 ^ m := by ring

/-! ### 3. Main characterization theorem in Section 1 -/

/-- Main existence and nonexistence characterization (Theorem 1.1 / `\label{t1}` of
`arXiv:2106.03581v1`): for `0 < α < N`, `0 < β < N`, and `p, q > 0`, the double Riesz potential
inequality `u ≥ I_α * ((I_β * u^p) u^q)` admits a nontrivial nonnegative solution `u ∈ L^1_loc(ℝ^N)`
if and only if `p > β / (N - α)`, `p + q > (N + β) / (N - α)`, and
* `q > β / (N - α)` if `β > N - α`,
* `q ≥ 1` if `β = N - α`,
* `q > 1 - ((N - α - β) / N) * p` if `β < N - α`. -/
theorem exists_nontrivial_doubleRieszSolution_iff
    {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q) :
    (∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
      IsDoubleRieszSolution N α β p q u ∧ ¬ (u =ᵐ[volume] 0)) ↔
    (β / ((N : ℝ) - α) < p ∧
      ((N : ℝ) + β) / ((N : ℝ) - α) < p + q ∧
      (if (N : ℝ) - α < β then β / ((N : ℝ) - α) < q
       else if β = (N : ℝ) - α then 1 ≤ q
       else 1 - ((N : ℝ) - α - β) / (N : ℝ) * p < q)) := by
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hN_pos : (0 : ℝ) < N := hα₀.trans hαN
  constructor
  · rintro ⟨u, hu, hne⟩
    have hp_gt : β / ((N : ℝ) - α) < p := by
      by_contra hle
      push Not at hle
      exact hne (eq_zero_ae_of_le_div_or_le_div_sub_one hα₀ hαN hβ₀ hβN hp hq (Or.inl hle) hu)
    have hpq_gt : ((N : ℝ) + β) / ((N : ℝ) - α) < p + q := by
      by_contra hle
      push Not at hle
      rcases lt_or_ge (p + q) 1 with hpq1 | hpq1
      · exact hne (eq_zero_ae_of_add_lt_one hα₀ hαN hβ₀ hβN hp hq hpq1 hu)
      · exact hne (eq_zero_ae_of_one_le_add_le_div hα₀ hαN hβ₀ hβN hp hq hpq1 hle hu)
    have hpq_ge_one : 1 ≤ p + q := by
      have hgt1 : 1 < ((N : ℝ) + β) / ((N : ℝ) - α) :=
        (one_lt_div hsubα).mpr (by linarith)
      linarith
    refine ⟨hp_gt, hpq_gt, ?_⟩
    split_ifs with hgt heq
    · by_contra hle
      push Not at hle
      rcases lt_trichotomy q 1 with hq1 | rfl | hq1
      · have hsub_le : q ≤ 1 - ((N : ℝ) - α - β) / (N : ℝ) * p := by
          have hneg : ((N : ℝ) - α - β) / (N : ℝ) * p ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hN_pos.le) hp.le
          linarith
        exact hne (eq_zero_ae_of_lt_one_and_le_sub_mul hα₀ hαN hβ₀ hβN hp hq
          hpq_ge_one hq1 hsub_le hu)
      · exact hne (eq_zero_ae_of_gt_dim_and_eq_one hα₀ hαN hβ₀ hβN hp (by linarith) rfl hu)
      · exact hne (eq_zero_ae_of_gt_dim_and_one_lt_le_div hα₀ hαN hβ₀ hβN hp
          (by linarith) hq1 hle hu)
    · by_contra hlt
      push Not at hlt
      have hsub_le : q ≤ 1 - ((N : ℝ) - α - β) / (N : ℝ) * p := by
        have hzero : (N : ℝ) - α - β = 0 := by linarith
        rw [hzero, zero_div, zero_mul, sub_zero]
        exact hlt.le
      exact hne (eq_zero_ae_of_lt_one_and_le_sub_mul hα₀ hαN hβ₀ hβN hp hq
        hpq_ge_one hlt hsub_le hu)
    · by_contra hle
      push Not at hle
      have hlt_β : β < (N : ℝ) - α := by
        rcases lt_trichotomy β ((N : ℝ) - α) with h | h | h
        · exact h
        · exact False.elim (heq h)
        · exact False.elim (hgt h)
      have hq1 : q < 1 := by
        have hpos : 0 < ((N : ℝ) - α - β) / (N : ℝ) * p :=
          mul_pos (div_pos (by linarith) hN_pos) hp
        linarith
      exact hne (eq_zero_ae_of_lt_one_and_le_sub_mul hα₀ hαN hβ₀ hβN hp hq
        hpq_ge_one hq1 hle hu)
  · rintro ⟨hp_div, hpq_div, hbranch⟩
    split_ifs at hbranch with hgt heq
    · obtain ⟨u, _, _, _, hu_sol, hu_ne, _⟩ :=
        exists_radial_solution_of_gt_div hα₀ hαN hβ₀ hβN hp hq hp_div hpq_div hbranch
      exact ⟨u, hu_sol, hu_ne⟩
    · rcases hbranch.lt_or_eq with hq1 | hq1
      · have hq_div : β / ((N : ℝ) - α) < q := by
          rwa [heq, div_self hsubα.ne']
        obtain ⟨u, _, _, _, hu_sol, hu_ne, _⟩ :=
          exists_radial_solution_of_gt_div hα₀ hαN hβ₀ hβN hp hq hp_div hpq_div hq_div
        exact ⟨u, hu_sol, hu_ne⟩
      · have hdim : α + β = (N : ℝ) := by linarith
        have hp_N : (N : ℝ) / ((N : ℝ) - α) < p := by
          have h1 : ((N : ℝ) + β) / ((N : ℝ) - α) - 1 < p := by linarith
          have h2 : ((N : ℝ) + β) / ((N : ℝ) - α) - 1 = (N : ℝ) / ((N : ℝ) - α) := by
            field_simp [hsubα.ne']; linarith
          rwa [h2] at h1
        obtain ⟨u, _, _, _, hu_sol, hu_ne, _⟩ :=
          exists_radial_solution_of_eq_dim_eq_one hα₀ hαN hβ₀ hβN hdim hp_N hq1.symm zero_lt_one
        exact ⟨u, hu_sol, hu_ne⟩
    · have hlt_β : β < (N : ℝ) - α := by
        rcases lt_trichotomy β ((N : ℝ) - α) with h | h | h
        · exact h
        · exact False.elim (heq h)
        · exact False.elim (hgt h)
      have hdiv_lt_one : β / ((N : ℝ) - α) < 1 := (div_lt_one hsubα).mpr hlt_β
      rcases lt_trichotomy q (β / ((N : ℝ) - α)) with hq_lt | hq_eq | hq_gt
      · obtain ⟨u, _, _, _, hu_sol, hu_ne, _⟩ :=
          exists_radial_solution_of_sublinear_subcritical hα₀ hαN hβ₀ hβN hp hq
            hbranch hq_lt (hq_lt.trans hdiv_lt_one)
        exact ⟨u, hu_sol, hu_ne⟩
      · have hp_N : (N : ℝ) / ((N : ℝ) - α) < p := by
          have h1 : ((N : ℝ) + β) / ((N : ℝ) - α) - β / ((N : ℝ) - α) < p := by linarith
          have h2 : ((N : ℝ) + β) / ((N : ℝ) - α) - β / ((N : ℝ) - α) =
              (N : ℝ) / ((N : ℝ) - α) := by
            field_simp [hsubα.ne']; ring
          rwa [h2] at h1
        obtain ⟨u, _, _, _, hu_sol, hu_ne, _⟩ :=
          exists_radial_solution_of_eq_div_lt_one hα₀ hαN hβ₀ hβN hp_N hq_eq
            (hq_eq ▸ hdiv_lt_one) le_rfl
        exact ⟨u, hu_sol, hu_ne⟩
      · obtain ⟨u, _, _, _, hu_sol, hu_ne, _⟩ :=
          exists_radial_solution_of_gt_div hα₀ hαN hβ₀ hβN hp hq hp_div hpq_div hq_gt
        exact ⟨u, hu_sol, hu_ne⟩

end Papers.arxiv_2106_03581
