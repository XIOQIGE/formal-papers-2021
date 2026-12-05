module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_00539.AugmentationDefs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sample Radial Augmentation Families: Local Lipschitz Gradients and Coercivity

Local Lipschitz continuity on closed balls and polynomial radial dominance of the gradients of
`radialPowerAug`, `hingePowerAug`, and `expTaylorAug` on an arbitrary real inner product space `E`.

## Main declarations

- **Local Lipschitz continuity of gradients**:
  `Papers.arxiv_2104_00539.exists_lipschitz_closedBall_gradient_radialPowerAug`,
  `Papers.arxiv_2104_00539.exists_lipschitz_closedBall_gradient_hingePowerAug`,
  `Papers.arxiv_2104_00539.exists_lipschitz_closedBall_gradient_expTaylorAug`.
- **Polynomial radial dominance**:
  `Papers.arxiv_2104_00539.exists_radialDominance_gradient_radialPowerAug`,
  `Papers.arxiv_2104_00539.exists_radialDominance_gradient_hingePowerAug`,
  `Papers.arxiv_2104_00539.exists_radialDominance_gradient_expTaylorAug`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.00539v1`):

- `` (lines 478–494) and `` (lines 715–731):
  local Lipschitz gradient continuity on closed balls and polynomial radial dominance.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2104_00539

/-! ### Private analytical helpers -/

private lemma exp_sub_sum_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp u - ∑ p ∈ Finset.range n, u ^ p / (p.factorial : ℝ) :=
  sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hu n)

private lemma exp_sub_sum_le_exp (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - ∑ p ∈ Finset.range n, u ^ p / (p.factorial : ℝ) ≤ Real.exp u :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma abs_rpow_sub_rpow_mul_le {p R a b : ℝ} (hp : 0 ≤ p) (hR : 0 < R)
    (hb0 : 0 ≤ b) (hba : b ≤ a) (haR : a ≤ R) :
    |a ^ p - b ^ p| * b ≤ p * R ^ p * (a - b) := by
  rcases eq_or_lt_of_le hb0 with rfl | hbpos
  · simp only [mul_zero]
    exact mul_nonneg (mul_nonneg hp (Real.rpow_nonneg hR.le p)) (sub_nonneg.mpr hba)
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ p) (Set.Icc b a) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (hbpos.trans_le hs.1).ne'
  have hderiv : ∀ s ∈ Set.Ioo b a, HasDerivAt (fun s : ℝ ↦ s ^ p) (p * s ^ (p - 1)) s :=
    fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (hbpos.trans hs.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ p)
    (fun s : ℝ ↦ p * s ^ (p - 1)) hlt hcont hderiv
  have hcpos : 0 < c := hbpos.trans hc.1
  have hsub : 0 < a - b := sub_pos.mpr hlt
  have heq : a ^ p - b ^ p = p * c ^ (p - 1) * (a - b) := by
    rw [hslope, div_mul_cancel₀ _ hsub.ne']
  have habs : |a ^ p - b ^ p| = p * c ^ (p - 1) * (a - b) := by
    rw [heq, abs_of_nonneg (mul_nonneg (mul_nonneg hp (Real.rpow_nonneg hcpos.le _)) hsub.le)]
  have hcb : c ^ (p - 1) * b ≤ R ^ p := by
    rcases le_or_gt p 1 with hp1 | hp1
    · have h1 : c ^ (p - 1) ≤ b ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hbpos hc.1.le (sub_nonpos.mpr hp1)
      calc c ^ (p - 1) * b ≤ b ^ (p - 1) * b := by gcongr
        _ = b ^ p := by rw [← Real.rpow_add_one hbpos.ne']; ring_nf
        _ ≤ R ^ p := Real.rpow_le_rpow hbpos.le (hba.trans haR) hp
    · have h1 : c ^ (p - 1) ≤ R ^ (p - 1) :=
        Real.rpow_le_rpow hcpos.le (hc.2.le.trans haR) (sub_nonneg.mpr hp1.le)
      calc c ^ (p - 1) * b ≤ R ^ (p - 1) * R := by
            gcongr; exact hba.trans haR
        _ = R ^ p := by rw [← Real.rpow_add_one hR.ne']; ring_nf
  calc |a ^ p - b ^ p| * b = p * (c ^ (p - 1) * b) * (a - b) := by rw [habs]; ring
    _ ≤ p * R ^ p * (a - b) := by gcongr

private lemma norm_rpow_smul_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p R : ℝ} (hp : 0 ≤ p) (hR : 0 < R) {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖‖x‖ ^ p • x - ‖y‖ ^ p • y‖ ≤ (1 + p) * R ^ p * ‖x - y‖ := by
  suffices h : ∀ a b : E, ‖a‖ ≤ R → ‖b‖ ≤ R → ‖b‖ ≤ ‖a‖ →
      ‖‖a‖ ^ p • a - ‖b‖ ^ p • b‖ ≤ (1 + p) * R ^ p * ‖a - b‖ by
    rcases le_total ‖y‖ ‖x‖ with hyx | hxy
    · exact h x y hx hy hyx
    · simpa only [norm_sub_rev] using h y x hy hx hxy
  intro a b haR hbR hba
  calc ‖‖a‖ ^ p • a - ‖b‖ ^ p • b‖
      = ‖‖a‖ ^ p • (a - b) + (‖a‖ ^ p - ‖b‖ ^ p) • b‖ := by
        congr 1; simp only [smul_sub, sub_smul]; abel
    _ ≤ ‖‖a‖ ^ p • (a - b)‖ + ‖(‖a‖ ^ p - ‖b‖ ^ p) • b‖ := norm_add_le _ _
    _ = ‖a‖ ^ p * ‖a - b‖ + |‖a‖ ^ p - ‖b‖ ^ p| * ‖b‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg a) p)]
    _ ≤ R ^ p * ‖a - b‖ + p * R ^ p * (‖a‖ - ‖b‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg a) haR hp) (norm_nonneg _))
          (abs_rpow_sub_rpow_mul_le hp hR (norm_nonneg b) hba haR)
    _ ≤ R ^ p * ‖a - b‖ + p * R ^ p * ‖a - b‖ := by
        gcongr; exact norm_sub_norm_le a b
    _ = (1 + p) * R ^ p * ‖a - b‖ := by ring

private lemma lipschitz_radial_scalar_closedBall {r R M B : ℝ} {f f' : ℝ → ℝ}
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hf_lt : ∀ s, s < r → f s = 0) (hf_r : f r = 0)
    (hf_cont : ContinuousOn f (Set.Ici r))
    (hf_deriv : ∀ s, r < s → s ≤ R → HasDerivAt f (f' s) s)
    (hf_deriv_bound : ∀ s, r < s → s ≤ R → |f' s| ≤ M)
    (hf_bound : ∀ s, r ≤ s → s ≤ R → |f s| ≤ B) :
    (∀ u v, 0 ≤ u → u ≤ R → 0 ≤ v → v ≤ R → |f u - f v| ≤ M * |u - v|) ∧
      (∀ s, 0 ≤ s → s ≤ R → |f s| ≤ B) := by
  have hordered : ∀ u v, 0 ≤ u → u ≤ v → v ≤ R → |f v - f u| ≤ M * (v - u) := by
    intro u v hu huv hvR
    rcases le_or_gt v r with hvr | hrv
    · have hfu : f u = 0 := (eq_or_lt_of_le (huv.trans hvr)).elim (fun h ↦ h ▸ hf_r) (hf_lt u)
      have hfv : f v = 0 := (eq_or_lt_of_le hvr).elim (fun h ↦ h ▸ hf_r) (hf_lt v)
      rw [hfv, hfu, sub_zero, abs_zero]
      exact mul_nonneg hM (sub_nonneg.mpr huv)
    rcases le_or_gt r u with hru | hur
    · rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      have hIcc : ContinuousOn f (Set.Icc u v) := hf_cont.mono fun s hs ↦ hru.trans hs.1
      have hd : ∀ s ∈ Set.Ioo u v, HasDerivAt f (f' s) s :=
        fun s hs ↦ hf_deriv s (hru.trans_lt hs.1) (hs.2.le.trans hvR)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hIcc hd
      have hc' : |f' c| ≤ M := hf_deriv_bound c (hru.trans_lt hc.1) (hc.2.le.trans hvR)
      have hsub : 0 < v - u := sub_pos.mpr hlt
      calc |f v - f u| = |f' c * (v - u)| := by rw [hslope, div_mul_cancel₀ _ hsub.ne']
        _ = |f' c| * (v - u) := by rw [abs_mul, abs_of_pos hsub]
        _ ≤ M * (v - u) := by gcongr
    · have hIcc : ContinuousOn f (Set.Icc r v) := hf_cont.mono fun s hs ↦ hs.1
      have hd : ∀ s ∈ Set.Ioo r v, HasDerivAt f (f' s) s :=
        fun s hs ↦ hf_deriv s hs.1 (hs.2.le.trans hvR)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hrv hIcc hd
      have hc' : |f' c| ≤ M := hf_deriv_bound c hc.1 (hc.2.le.trans hvR)
      have hsub : 0 < v - r := sub_pos.mpr hrv
      have hfu : f u = 0 := hf_lt u hur
      calc |f v - f u| = |f v - f r| := by rw [hfu, hf_r]
        _ = |f' c * (v - r)| := by rw [hslope, div_mul_cancel₀ _ hsub.ne']
        _ = |f' c| * (v - r) := by rw [abs_mul, abs_of_pos hsub]
        _ ≤ M * (v - r) := by gcongr
        _ ≤ M * (v - u) := by gcongr
  refine ⟨fun u v hu huR hv hvR ↦ ?_, fun s hs hsR ↦ ?_⟩
  · rcases le_total u v with huv | hvu
    · rw [abs_sub_comm (f u) (f v), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hordered u v hu huv hvR
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hordered v u hv hvu huR
  · by_cases hsr : s < r
    · simpa [hf_lt s hsr] using hB
    · exact hf_bound s (not_lt.mp hsr) hsR

private lemma exists_lipschitz_radial_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r R M B : ℝ} {f f' : ℝ → ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf_lt : ∀ s, s < r → f s = 0) (hf_r : f r = 0) (hf_cont : ContinuousOn f (Set.Ici r))
    (hf_deriv : ∀ s, r < s → s ≤ R → HasDerivAt f (f' s) s)
    (hf_deriv_bound : ∀ s, r < s → s ≤ R → |f' s| ≤ M)
    (hf_bound : ∀ s, r ≤ s → s ≤ R → |f s| ≤ B) :
    ∃ c > 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f ‖x‖ • x - f ‖y‖ • y‖ ≤ c * ‖x - y‖ := by
  obtain ⟨hLip, hBd⟩ := lipschitz_radial_scalar_closedBall hM hB hf_lt hf_r hf_cont hf_deriv
    hf_deriv_bound hf_bound
  refine ⟨M * max R 0 + B + 1, by positivity, fun x y hx hy ↦ ?_⟩
  have hRmax : R ≤ max R 0 := le_max_left R 0
  calc ‖f ‖x‖ • x - f ‖y‖ • y‖
      = ‖(f ‖x‖ - f ‖y‖) • x + f ‖y‖ • (x - y)‖ := by
        congr 1; simp only [sub_smul, smul_sub]; abel
    _ ≤ ‖(f ‖x‖ - f ‖y‖) • x‖ + ‖f ‖y‖ • (x - y)‖ := norm_add_le _ _
    _ = |f ‖x‖ - f ‖y‖| * ‖x‖ + |f ‖y‖| * ‖x - y‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ M * |‖x‖ - ‖y‖| * max R 0 + B * ‖x - y‖ := by
        gcongr
        · exact hLip ‖x‖ ‖y‖ (norm_nonneg x) hx (norm_nonneg y) hy
        · exact hx.trans hRmax
        · exact hBd ‖y‖ (norm_nonneg y) hy
    _ ≤ M * ‖x - y‖ * max R 0 + B * ‖x - y‖ := by
        gcongr; exact abs_norm_sub_norm_le x y
    _ = (M * max R 0 + B) * ‖x - y‖ := by ring
    _ ≤ (M * max R 0 + B + 1) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma exists_rpow_dominance {a Θ : ℝ} {d : ℕ} {t : ℝ} (ha : 0 < a) (hΘ : 0 < Θ)
    (hdt : (d : ℝ) + 1 < t) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s : ℝ, R ≤ s → Θ * s * (s ^ d + 1) ≤ a * s ^ t := by
  set ε : ℝ := t - ((d : ℝ) + 1)
  have hε : 0 < ε := sub_pos.mpr hdt
  set R : ℝ := max 1 ((2 * Θ / a) ^ ε⁻¹)
  refine ⟨R, le_max_left 1 _, fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := (le_max_left 1 _).trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hs_pow : (2 * Θ / a) ^ ε⁻¹ ≤ s := (le_max_right 1 _).trans hs
  have hs_eps : 2 * Θ / a ≤ s ^ ε := by
    have hbase : 0 ≤ 2 * Θ / a := by positivity
    calc 2 * Θ / a = ((2 * Θ / a) ^ ε⁻¹) ^ ε := by
          rw [← Real.rpow_mul hbase, inv_mul_cancel₀ hε.ne', Real.rpow_one]
      _ ≤ s ^ ε := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hs_pow hε.le
  have hmul : 2 * Θ ≤ a * s ^ ε := by
    simpa [mul_comm a] using (div_le_iff₀ ha).mp hs_eps
  have hsd : 1 ≤ s ^ d := one_le_pow₀ hs1
  have hpow_split : s ^ t = s * s ^ d * s ^ ε := by
    calc s ^ t = s ^ ((1 : ℝ) + (d : ℝ) + ε) := by congr 1; simp only [ε]; ring
      _ = s ^ (1 : ℝ) * s ^ (d : ℝ) * s ^ ε := by rw [Real.rpow_add hs0, Real.rpow_add hs0]
      _ = s * s ^ d * s ^ ε := by rw [Real.rpow_one, Real.rpow_natCast]
  calc Θ * s * (s ^ d + 1) ≤ Θ * s * (s ^ d + s ^ d) := by gcongr
    _ = (2 * Θ) * (s * s ^ d) := by ring
    _ ≤ (a * s ^ ε) * (s * s ^ d) := by gcongr
    _ = a * s ^ t := by rw [hpow_split]; ring

/-! ### Local Lipschitz continuity of gradients -/

section LocalLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `gradient (radialPowerAug δ t)` is Lipschitz on every closed ball `‖x‖ ≤ R` (`R > 0`)
whenever `2 ≤ t`, or `E` is a subsingleton and `1 < t`. -/
theorem exists_lipschitz_closedBall_gradient_radialPowerAug (δ : ℝ) {t : ℝ}
    (ht : 2 ≤ t ∨ (Subsingleton E ∧ 1 < t)) {R : ℝ} (hR : 0 < R) :
    ∃ c > 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖gradient (radialPowerAug δ t) x - gradient (radialPowerAug δ t) y‖ ≤ c * ‖x - y‖ := by
  rcases ht with ht2 | ⟨hE, _⟩
  · have hp : 0 ≤ t - 2 := sub_nonneg.mpr ht2
    have ht1 : 1 < t := by linarith
    refine ⟨|δ * t| * (1 + (t - 2)) * R ^ (t - 2) + 1, by positivity, fun x y hx hy ↦ ?_⟩
    rw [gradient_radialPowerAug δ ht1 x, gradient_radialPowerAug δ ht1 y]
    have hsmul : (δ * t * ‖x‖ ^ (t - 2)) • x - (δ * t * ‖y‖ ^ (t - 2)) • y =
        (δ * t) • (‖x‖ ^ (t - 2) • x - ‖y‖ ^ (t - 2) • y) := by
      simp [smul_sub, smul_smul, mul_assoc]
    rw [hsmul, norm_smul, Real.norm_eq_abs]
    calc |δ * t| * ‖‖x‖ ^ (t - 2) • x - ‖y‖ ^ (t - 2) • y‖
        ≤ |δ * t| * ((1 + (t - 2)) * R ^ (t - 2) * ‖x - y‖) := by
          gcongr; exact norm_rpow_smul_sub_le hp hR hx hy
      _ = |δ * t| * (1 + (t - 2)) * R ^ (t - 2) * ‖x - y‖ := by ring
      _ ≤ (|δ * t| * (1 + (t - 2)) * R ^ (t - 2) + 1) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · refine ⟨1, zero_lt_one, fun x y _ _ ↦ ?_⟩
    simp [Subsingleton.elim x y]

/-- `gradient (hingePowerAug δ r t)` is Lipschitz on every closed ball `‖x‖ ≤ R` (`R > 0`)
whenever `0 < r` and either `2 ≤ t` or `Subsingleton E ∧ 1 < t`. -/
theorem exists_lipschitz_closedBall_gradient_hingePowerAug (δ : ℝ) {r t : ℝ} (hr : 0 < r)
    (ht : 2 ≤ t ∨ (Subsingleton E ∧ 1 < t)) {R : ℝ} (hR : 0 < R) :
    ∃ c > 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖gradient (hingePowerAug δ r t) x - gradient (hingePowerAug δ r t) y‖ ≤ c * ‖x - y‖ := by
  rcases ht with ht2 | ⟨hE, _⟩
  · have ht1 : 1 < t := by linarith
    have hp : 0 ≤ t - 2 := sub_nonneg.mpr ht2
    let f : ℝ → ℝ := fun s ↦ if s < r then 0 else δ * t * (s - r) ^ (t - 1) / s
    let f' : ℝ → ℝ := fun s ↦
      δ * t * ((t - 1) * (s - r) ^ (t - 2) / s - (s - r) ^ (t - 1) / s ^ 2)
    set R' : ℝ := max R r
    set M : ℝ := |δ| * t * ((t - 1) * R' ^ (t - 2) / r + R' ^ (t - 1) / r ^ 2)
    set B : ℝ := |δ| * t * R' ^ (t - 1) / r
    have hM : 0 ≤ M := by positivity
    have hB : 0 ≤ B := by positivity
    have hf_lt : ∀ s, s < r → f s = 0 := fun s hs ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hs h)
    have hf_r : f r = 0 := by
      simp [f, Real.zero_rpow (sub_pos.mpr ht1).ne']
    have hf_cont : ContinuousOn f (Set.Ici r) := by
      have hg : ContinuousOn (fun s : ℝ ↦ δ * t * (s - r) ^ (t - 1) / s) (Set.Ici r) := by
        refine ContinuousOn.div ?_ continuousOn_id fun s hs ↦ (hr.trans_le hs).ne'
        exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
          fun s hs ↦ Or.inr (sub_nonneg.mpr ht1.le))
      exact hg.congr fun s hs ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs))
    have hf_deriv : ∀ s, r < s → s ≤ R → HasDerivAt f (f' s) s := by
      intro s hrs _
      have hs0 : s ≠ 0 := (hr.trans hrs).ne'
      have hsr : 0 < s - r := sub_pos.mpr hrs
      have hsub : HasDerivAt (fun u : ℝ ↦ u - r) 1 s := (hasDerivAt_id s).sub_const r
      have hpow : HasDerivAt (fun u : ℝ ↦ δ * t * (u - r) ^ (t - 1))
          (δ * t * ((t - 1) * (s - r) ^ (t - 2))) s := by
        have h1 := ((Real.hasDerivAt_rpow_const (p := t - 1) (Or.inl hsr.ne')).comp s hsub)
          |>.const_mul (δ * t)
        refine h1.congr_deriv ?_
        rw [mul_one, show t - 1 - 1 = t - 2 by ring]
      have hdiv : HasDerivAt (fun u : ℝ ↦ δ * t * (u - r) ^ (t - 1) / u) (f' s) s := by
        refine (hpow.div (hasDerivAt_id s) hs0).congr_deriv ?_
        dsimp only [f', id_eq]
        field_simp
      refine hdiv.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hrs] with u hu
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hu.le))
    have hf_deriv_bound : ∀ s, r < s → s ≤ R → |f' s| ≤ M := by
      intro s hrs hsR
      have hs0 : 0 < s := hr.trans hrs
      have hsr0 : 0 ≤ s - r := (sub_pos.mpr hrs).le
      have hsrR : s - r ≤ R' := by linarith [le_max_left R r]
      have hpow2 : (s - r) ^ (t - 2) ≤ R' ^ (t - 2) := Real.rpow_le_rpow hsr0 hsrR hp
      have hpow1 : (s - r) ^ (t - 1) ≤ R' ^ (t - 1) :=
        Real.rpow_le_rpow hsr0 hsrR (sub_nonneg.mpr ht1.le)
      have hsinv : s⁻¹ ≤ r⁻¹ := inv_anti₀ hr hrs.le
      have hs2inv : (s ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hr) (by gcongr)
      simp only [f']
      calc |δ * t * ((t - 1) * (s - r) ^ (t - 2) / s - (s - r) ^ (t - 1) / s ^ 2)|
          = |δ| * t * |(t - 1) * (s - r) ^ (t - 2) / s - (s - r) ^ (t - 1) / s ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans ht1)]
        _ ≤ |δ| * t * (|(t - 1) * (s - r) ^ (t - 2) / s| + |(s - r) ^ (t - 1) / s ^ 2|) := by
            gcongr; exact abs_sub _ _
        _ = |δ| * t * ((t - 1) * (s - r) ^ (t - 2) * s⁻¹ + (s - r) ^ (t - 1) * (s ^ 2)⁻¹) := by
            rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le)
                (Real.rpow_nonneg hsr0 _)) hs0.le),
              abs_of_nonneg (div_nonneg (Real.rpow_nonneg hsr0 _) (sq_nonneg s)),
              div_eq_mul_inv, div_eq_mul_inv]
        _ ≤ |δ| * t * ((t - 1) * R' ^ (t - 2) * r⁻¹ + R' ^ (t - 1) * (r ^ 2)⁻¹) := by
            gcongr
        _ = M := by simp only [M, div_eq_mul_inv]
    have hf_bound : ∀ s, r ≤ s → s ≤ R → |f s| ≤ B := by
      intro s hrs hsR
      have hs0 : 0 < s := hr.trans_le hrs
      have hsr0 : 0 ≤ s - r := sub_nonneg.mpr hrs
      have hsrR : s - r ≤ R' := by linarith [le_max_left R r]
      have hpow1 : (s - r) ^ (t - 1) ≤ R' ^ (t - 1) :=
        Real.rpow_le_rpow hsr0 hsrR (sub_nonneg.mpr ht1.le)
      simp only [f, not_lt.mpr hrs, ↓reduceIte]
      calc |δ * t * (s - r) ^ (t - 1) / s|
          = |δ| * t * (s - r) ^ (t - 1) * s⁻¹ := by
            rw [div_eq_mul_inv, abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_one.trans ht1),
              abs_of_nonneg (Real.rpow_nonneg hsr0 _), abs_of_pos (inv_pos.mpr hs0)]
        _ ≤ |δ| * t * R' ^ (t - 1) * r⁻¹ := by gcongr
        _ = B := by simp only [B, div_eq_mul_inv]
    obtain ⟨c, hc, hLip⟩ := exists_lipschitz_radial_smul (E := E) hM hB hf_lt hf_r hf_cont
      hf_deriv hf_deriv_bound hf_bound
    refine ⟨c, hc, fun x y hx hy ↦ ?_⟩
    have hgrad_eq : ∀ z : E, gradient (hingePowerAug δ r t) z = f ‖z‖ • z := fun z ↦ by
      rw [gradient_hingePowerAug δ hr ht1 z]
      by_cases hz : ‖z‖ < r
      · simp [f, hz]
      · simp [f, hz]
    rw [hgrad_eq x, hgrad_eq y]
    exact hLip x y hx hy
  · refine ⟨1, zero_lt_one, fun x y _ _ ↦ ?_⟩
    simp [Subsingleton.elim x y]

/-- `gradient (expTaylorAug r q)` is Lipschitz on every closed ball `‖x‖ ≤ R` (`R > 0`)
whenever `0 < r` and `1 ≤ q`. -/
theorem exists_lipschitz_closedBall_gradient_expTaylorAug {r : ℝ} (hr : 0 < r) {q : ℕ}
    (hq : 1 ≤ q) {R : ℝ} (hR : 0 < R) :
    ∃ c > 0, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖gradient (expTaylorAug r q) x - gradient (expTaylorAug r q) y‖ ≤ c * ‖x - y‖ := by
  let g : ℝ → ℝ := fun u ↦ Real.exp u - ∑ p ∈ Finset.range q, u ^ p / (p.factorial : ℝ)
  let g' : ℝ → ℝ := fun u ↦ Real.exp u - ∑ p ∈ Finset.range (q - 1), u ^ p / (p.factorial : ℝ)
  let f : ℝ → ℝ := fun s ↦ if s < r then 0 else g (s - r) / s
  let f' : ℝ → ℝ := fun s ↦ (g' (s - r) * s - g (s - r)) / s ^ 2
  set R' : ℝ := max R r
  set M : ℝ := (Real.exp R' * R' + Real.exp R') / r ^ 2
  set B : ℝ := Real.exp R' / r
  have hM : 0 ≤ M := by positivity
  have hB : 0 ≤ B := by positivity
  have hf_lt : ∀ s, s < r → f s = 0 := fun s hs ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hs h)
  have hf_r : f r = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
    simp only [f, g, lt_self_iff_false, ↓reduceIte, sub_self]
    rw [exp_sub_sum_zero m, zero_div]
  have hf_cont : ContinuousOn f (Set.Ici r) := by
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_exp_sub_sum q u).continuousAt
    have hdiv : ContinuousOn (fun s : ℝ ↦ g (s - r) / s) (Set.Ici r) :=
      (hg_cont.comp (continuous_id.sub continuous_const)).continuousOn.div continuousOn_id
        fun s hs ↦ (hr.trans_le hs).ne'
    exact hdiv.congr fun s hs ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs))
  have hf_deriv : ∀ s, r < s → s ≤ R → HasDerivAt f (f' s) s := by
    intro s hrs _
    have hs0 : s ≠ 0 := (hr.trans hrs).ne'
    have hg_deriv : HasDerivAt (fun u : ℝ ↦ g (u - r)) (g' (s - r)) s := by
      have h1 : HasDerivAt g (g' (s - r)) (s - r) := hasDerivAt_exp_sub_sum q (s - r)
      have h2 : HasDerivAt (fun u : ℝ ↦ u - r) 1 s := (hasDerivAt_id s).sub_const r
      exact (h1.comp s h2).congr_deriv (mul_one _)
    have hdiv : HasDerivAt (fun u : ℝ ↦ g (u - r) / u) (f' s) s := by
      refine (hg_deriv.div (hasDerivAt_id s) hs0).congr_deriv ?_
      dsimp only [f', id_eq]
      ring
    refine hdiv.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hrs] with u hu
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hu.le))
  have hf_deriv_bound : ∀ s, r < s → s ≤ R → |f' s| ≤ M := by
    intro s hrs hsR
    have hs0 : 0 < s := hr.trans hrs
    have hsr0 : 0 ≤ s - r := (sub_pos.mpr hrs).le
    have hsrR : s - r ≤ R' := by linarith [le_max_left R r]
    have hsR' : s ≤ R' := hsR.trans (le_max_left R r)
    have hg_nonneg : 0 ≤ g (s - r) := exp_sub_sum_nonneg q hsr0
    have hg'_nonneg : 0 ≤ g' (s - r) := exp_sub_sum_nonneg (q - 1) hsr0
    have hg_le : g (s - r) ≤ Real.exp R' :=
      (exp_sub_sum_le_exp q hsr0).trans (Real.exp_le_exp.mpr hsrR)
    have hg'_le : g' (s - r) ≤ Real.exp R' :=
      (exp_sub_sum_le_exp (q - 1) hsr0).trans (Real.exp_le_exp.mpr hsrR)
    simp only [f']
    calc |(g' (s - r) * s - g (s - r)) / s ^ 2|
        = |g' (s - r) * s - g (s - r)| / s ^ 2 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hs0)]
      _ ≤ (|g' (s - r) * s| + |g (s - r)|) / s ^ 2 := by
          gcongr; exact abs_sub _ _
      _ = (g' (s - r) * s + g (s - r)) / s ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg hg'_nonneg hs0.le), abs_of_nonneg hg_nonneg]
      _ ≤ (Real.exp R' * R' + Real.exp R') / r ^ 2 := by
          gcongr
      _ = M := rfl
  have hf_bound : ∀ s, r ≤ s → s ≤ R → |f s| ≤ B := by
    intro s hrs hsR
    have hs0 : 0 < s := hr.trans_le hrs
    have hsr0 : 0 ≤ s - r := sub_nonneg.mpr hrs
    have hsrR : s - r ≤ R' := by linarith [le_max_left R r]
    have hg_nonneg : 0 ≤ g (s - r) := exp_sub_sum_nonneg q hsr0
    have hg_le : g (s - r) ≤ Real.exp R' :=
      (exp_sub_sum_le_exp q hsr0).trans (Real.exp_le_exp.mpr hsrR)
    simp only [f, not_lt.mpr hrs, ↓reduceIte]
    calc |g (s - r) / s| = g (s - r) / s := abs_of_nonneg (div_nonneg hg_nonneg hs0.le)
      _ ≤ Real.exp R' / r := by gcongr
      _ = B := rfl
  obtain ⟨c, hc, hLip⟩ := exists_lipschitz_radial_smul (E := E) hM hB hf_lt hf_r hf_cont
    hf_deriv hf_deriv_bound hf_bound
  refine ⟨c, hc, fun x y hx hy ↦ ?_⟩
  have hgrad_eq : ∀ z : E, gradient (expTaylorAug r q) z = f ‖z‖ • z := fun z ↦ by
    rw [gradient_expTaylorAug hr hq z]
    by_cases hz : ‖z‖ < r
    · simp [f, hz]
    · simp [f, g, hz]
  rw [hgrad_eq x, hgrad_eq y]
  exact hLip x y hx hy

end LocalLipschitz

/-! ### Polynomial radial dominance -/

section RadialDominance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Polynomial radial dominance for `radialPowerAug δ t` whenever `0 < δ`, `(d : ℝ) + 1 < t`,
and `0 < Θ`. -/
theorem exists_radialDominance_gradient_radialPowerAug {δ : ℝ} (hδ : 0 < δ) (d : ℕ) {t : ℝ}
    (hdt : (d : ℝ) + 1 < t) {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ R > 0, ∀ x : E, R ≤ ‖x‖ →
      Θ * ‖x‖ * (‖x‖ ^ d + 1) ≤ ⟪x, gradient (radialPowerAug δ t) x⟫_ℝ := by
  have ht1 : 1 < t := by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hpos : 0 < δ * t := mul_pos hδ (zero_lt_one.trans ht1)
  obtain ⟨R, hR1, hdom⟩ := exists_rpow_dominance hpos hΘ hdt
  refine ⟨R, zero_lt_one.trans_le hR1, fun x hx ↦ ?_⟩
  rw [inner_self_gradient_radialPowerAug δ ht1 x]
  exact hdom ‖x‖ hx

/-- Polynomial radial dominance for `hingePowerAug δ r t` whenever `0 < δ`, `0 < r`,
`(d : ℝ) + 1 < t`, and `0 < Θ`. -/
theorem exists_radialDominance_gradient_hingePowerAug {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (d : ℕ) {t : ℝ} (hdt : (d : ℝ) + 1 < t) {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ R > 0, ∀ x : E, R ≤ ‖x‖ →
      Θ * ‖x‖ * (‖x‖ ^ d + 1) ≤ ⟪x, gradient (hingePowerAug δ r t) x⟫_ℝ := by
  have ht1 : 1 < t := by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hscale_pos : 0 < δ * t / (2 : ℝ) ^ (t - 1) := by positivity
  obtain ⟨R₀, _, hdom⟩ := exists_rpow_dominance hscale_pos hΘ hdt
  refine ⟨max R₀ (2 * r), lt_of_lt_of_le (by positivity) (le_max_right R₀ (2 * r)), fun x hx ↦ ?_⟩
  have hxR₀ : R₀ ≤ ‖x‖ := (le_max_left R₀ (2 * r)).trans hx
  have hx2r : 2 * r ≤ ‖x‖ := (le_max_right R₀ (2 * r)).trans hx
  have hxr : r ≤ ‖x‖ := by linarith
  have hhalf : ‖x‖ / 2 ≤ ‖x‖ - r := by linarith
  have hx0 : 0 < ‖x‖ := hr.trans_le hxr
  rw [inner_self_gradient_hingePowerAug δ hr ht1 hxr]
  calc Θ * ‖x‖ * (‖x‖ ^ d + 1)
      ≤ (δ * t / (2 : ℝ) ^ (t - 1)) * ‖x‖ ^ t := hdom ‖x‖ hxR₀
    _ = δ * t * (‖x‖ / 2) ^ (t - 1) * ‖x‖ := by
        have hxt : ‖x‖ ^ t = ‖x‖ ^ (t - 1) * ‖x‖ := by
          conv_lhs => rw [← sub_add_cancel t 1, Real.rpow_add_one hx0.ne']
        rw [Real.div_rpow hx0.le zero_le_two, hxt]
        ring
    _ ≤ δ * t * (‖x‖ - r) ^ (t - 1) * ‖x‖ := by gcongr

/-- Polynomial radial dominance for `expTaylorAug r q` whenever `0 < r`, `1 ≤ q`, and `0 < Θ`,
for every polynomial degree `d : ℕ`. -/
theorem exists_radialDominance_gradient_expTaylorAug {r : ℝ} (hr : 0 < r) {q : ℕ} (hq : 1 ≤ q)
    (d : ℕ) {Θ : ℝ} (hΘ : 0 < Θ) :
    ∃ R > 0, ∀ x : E, R ≤ ‖x‖ →
      Θ * ‖x‖ * (‖x‖ ^ d + 1) ≤ ⟪x, gradient (expTaylorAug r q) x⟫_ℝ := by
  set N : ℕ := max q (d + 1)
  have hqN : q ≤ N := le_max_left q (d + 1)
  have hdN : (d : ℝ) + 1 < ((N + 1 : ℕ) : ℝ) := by
    have h1 : d + 1 ≤ N := le_max_right q (d + 1)
    exact_mod_cast Nat.lt_succ_of_le h1
  have ha_pos : 0 < (1 : ℝ) / ((N.factorial : ℝ) * (2 : ℝ) ^ N) := by positivity
  obtain ⟨R₀, _, hdom⟩ := exists_rpow_dominance ha_pos hΘ hdN
  refine ⟨max R₀ (2 * r), lt_of_lt_of_le (by positivity) (le_max_right R₀ (2 * r)), fun x hx ↦ ?_⟩
  have hxR₀ : R₀ ≤ ‖x‖ := (le_max_left R₀ (2 * r)).trans hx
  have hx2r : 2 * r ≤ ‖x‖ := (le_max_right R₀ (2 * r)).trans hx
  have hxr : r ≤ ‖x‖ := by linarith
  have hhalf : ‖x‖ / 2 ≤ ‖x‖ - r := by linarith
  have hsub0 : 0 ≤ ‖x‖ - r := sub_nonneg.mpr hxr
  have htail : (‖x‖ - r) ^ N / (N.factorial : ℝ) ≤
      Real.exp (‖x‖ - r) - ∑ p ∈ Finset.range q, (‖x‖ - r) ^ p / (p.factorial : ℝ) := by
    have hrange : Finset.range q ⊆ Finset.range (N + 1) :=
      Finset.range_mono (hqN.trans (Nat.le_succ N))
    have hmem : N ∈ Finset.range (N + 1) \ Finset.range q :=
      Finset.mem_sdiff.mpr ⟨Finset.self_mem_range_succ N, by simpa using hqN⟩
    have hsingle : (‖x‖ - r) ^ N / (N.factorial : ℝ) ≤
        ∑ p ∈ Finset.range (N + 1) \ Finset.range q, (‖x‖ - r) ^ p / (p.factorial : ℝ) :=
      Finset.single_le_sum (f := fun p ↦ (‖x‖ - r) ^ p / (p.factorial : ℝ))
        (fun p _ ↦ by positivity) hmem
    rw [Finset.sum_sdiff_eq_sub hrange] at hsingle
    linarith [Real.sum_le_exp_of_nonneg hsub0 (N + 1)]
  rw [inner_self_gradient_expTaylorAug hr hq hxr]
  calc Θ * ‖x‖ * (‖x‖ ^ d + 1)
      ≤ ((1 : ℝ) / ((N.factorial : ℝ) * (2 : ℝ) ^ N)) * ‖x‖ ^ ((N + 1 : ℕ) : ℝ) :=
        hdom ‖x‖ hxR₀
    _ = ((‖x‖ / 2) ^ N / (N.factorial : ℝ)) * ‖x‖ := by
        rw [Real.rpow_natCast, pow_succ, div_pow]
        ring
    _ ≤ ((‖x‖ - r) ^ N / (N.factorial : ℝ)) * ‖x‖ := by gcongr
    _ ≤ (Real.exp (‖x‖ - r) -
          ∑ p ∈ Finset.range q, (‖x‖ - r) ^ p / (p.factorial : ℝ)) * ‖x‖ := by gcongr

end RadialDominance

end Papers.arxiv_2104_00539

end
