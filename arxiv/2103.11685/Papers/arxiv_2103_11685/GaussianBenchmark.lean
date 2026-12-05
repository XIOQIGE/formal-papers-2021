module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.Revolutions

/-!
# Gaussian Wakefield Multi-Revolution Benchmark

This module formalizes the analytical verification of the Gaussian wakefield initial electric-field
benchmark $E_0(\rho) = 0.4761 \, \rho \exp(-0.0987654321 \, \rho^2)$, $P_0 = 0$ from Section 3.2 of
Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the relativistic model of
cold collisional plasma* (`arXiv:2103.11685`), establishing $n = 2$ complete revolutions
($[0, 4\pi)$) globally on $\mathbb{R}$, $n = 3$ revolutions ($[0, 6\pi)$) outside the critical zone
$|\rho_0| \in (0.67, 1.21)$, and strict failure of the $5/2$-power Chaplygin threshold inside the
critical zone at $\rho_0 = 1$.

## Main declarations

* `Papers.arxiv_2103_11685.exampleGaussianField`: Gaussian wakefield profile
  $E_0(\rho) = 0.4761 \, \rho \exp(-0.0987654321 \, \rho^2)$, smoothness, and spatial derivative.
* `Papers.arxiv_2103_11685.exists_classicalPlasmaSolution_exampleGaussianField_two_revolutions`:
  global $n = 2$ classical $C^2$ solution on $\mathbb{R} \times [0, 4\pi)$ for every
  $\nu \in [0, 2)$.
* `Papers.arxiv_2103_11685.exampleGaussianField_outer_zone_three_revolutions`: $n = 3$
  positivity of the characteristic Jacobian on $[0, 6\pi)$ for $|\rho_0| \le 0.67$ or
  $|\rho_0| \ge 1.21$.
* `Papers.arxiv_2103_11685.exampleGaussianField_critical_zone_at_one`: strict separation at
  $\rho_0 = 1$ proving that the $n = 2$ bound holds while the $5/2$-power bound fails.

## Source correspondence

* Section 3.2 (`\eqref{gauss}` benchmark):
  - `Papers.arxiv_2103_11685.exampleGaussianField`
  - `Papers.arxiv_2103_11685.exists_classicalPlasmaSolution_exampleGaussianField_two_revolutions`
  - `Papers.arxiv_2103_11685.exampleGaussianField_outer_zone_three_revolutions`
  - `Papers.arxiv_2103_11685.exampleGaussianField_critical_zone_at_one`

## Formalization Notes

For the Gaussian initial data in Section 3.2 of `arXiv:2103.11685`, the Chaplygin bound guarantees
$n = 2$ complete revolutions ($[0, 4\pi)$) globally on $\mathbb{R}$, whereas the $6\pi$ ($n = 3$)
bound holds outside the critical zone containing $|\rho_0| \in (0.68, 1.20)$ and reverses inside it
(`Papers.arxiv_2103_11685.exampleGaussianField_critical_zone_at_one`).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_11685

/-! ### Gaussian wakefield benchmark -/

/-- Gaussian wakefield electric-field profile
$E_0(\rho) = 0.4761 \, \rho \exp(-0.0987654321 \, \rho^2)$ with $P_0 = 0$. -/
def exampleGaussianField (ρ : ℝ) : ℝ :=
  (4761 / 10000 : ℝ) * ρ * Real.exp (-(987654321 / 10000000000 : ℝ) * ρ ^ 2)

theorem exampleGaussianField_def :
    exampleGaussianField = fun ρ ↦
      (4761 / 10000 : ℝ) * ρ * Real.exp (-(987654321 / 10000000000 : ℝ) * ρ ^ 2) := by rfl

@[simp, grind =]
theorem exampleGaussianField_apply (ρ : ℝ) :
    exampleGaussianField ρ =
      (4761 / 10000 : ℝ) * ρ * Real.exp (-(987654321 / 10000000000 : ℝ) * ρ ^ 2) := by rfl

/-- Smoothness ($C^\infty$) of the Gaussian wakefield initial electric field. -/
theorem contDiff_exampleGaussianField : ContDiff ℝ ∞ exampleGaussianField := by
  rw [exampleGaussianField_def]
  exact (contDiff_const.mul contDiff_id).mul ((contDiff_const.mul (contDiff_id.pow 2)).exp)

/-- Spatial derivative of `exampleGaussianField`:
$E_0'(\rho) = 0.4761 (1 - 2 \cdot 0.0987654321 \, \rho^2) \exp(-0.0987654321 \, \rho^2)$. -/
theorem hasDerivAt_exampleGaussianField (ρ : ℝ) :
    HasDerivAt exampleGaussianField
      ((4761 / 10000 : ℝ) * (1 - 2 * (987654321 / 10000000000 : ℝ) * ρ ^ 2) *
        Real.exp (-(987654321 / 10000000000 : ℝ) * ρ ^ 2)) ρ := by
  have hpow : HasDerivAt (fun r : ℝ ↦ -(987654321 / 10000000000 : ℝ) * r ^ 2)
      (-(987654321 / 10000000000 : ℝ) * (2 * ρ)) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).const_mul (-(987654321 / 10000000000 : ℝ))
  have hfun : exampleGaussianField = fun r ↦
      ((4761 / 10000 : ℝ) * r) * Real.exp (-(987654321 / 10000000000 : ℝ) * r ^ 2) := by
    ext r; rw [exampleGaussianField_apply]
  rw [hfun]
  refine (((hasDerivAt_id ρ).const_mul (4761 / 10000 : ℝ)).mul hpow.exp).congr_deriv ?_
  dsimp [id]; ring

private def gaussC1 : ℝ := 4761 / 10000
private def gaussC2 : ℝ := 987654321 / 10000000000
private def gaussK : ℝ := gaussC1 ^ 2 / (2 * gaussC2)
private def gaussA (s : ℝ) : ℝ := gaussC1 * (1 - 2 * s) * Real.exp (-s)
private def gaussU (s : ℝ) : ℝ := 1 + gaussK * s * Real.exp (-2 * s)

private lemma poly3_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private lemma exp_neg_le_inv_poly3 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6)⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ (by nlinarith [sq_nonneg x]) (poly3_le_exp hx)

private lemma exp_le_poly4_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by
  have h := (abs_sub_le_iff.1 (Real.exp_bound (show |x| ≤ 1 by rw [abs_of_nonneg hx0]; linarith)
    (n := 4) (by norm_num))).1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  rw [abs_of_nonneg hx0] at h; norm_num at h
  have hx4 : 0 ≤ x ^ 4 := by positivity
  linarith

private lemma hasDerivAt_x_exp_neg2 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.exp (-2 * t)) ((1 - 2 * x) * Real.exp (-2 * x)) x :=
  ((hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul (-2 : ℝ)).exp)).congr_deriv
    (by dsimp [id]; ring)

private lemma gaussian_a_u_eq (ρ : ℝ) :
    deriv exampleGaussianField ρ = gaussA (gaussC2 * ρ ^ 2) ∧
    (curvatureLower 0 (exampleGaussianField ρ))⁻¹ = gaussU (gaussC2 * ρ ^ 2) ^ 3 := by
  constructor
  · rw [(hasDerivAt_exampleGaussianField ρ).deriv]
    dsimp [gaussA, gaussC1, gaussC2]; ring_nf
  · rw [curvatureLower_apply, charEnergy_apply, exampleGaussianField_apply]
    have hE2 : ((4761 / 10000 : ℝ) * ρ *
        Real.exp (-(987654321 / 10000000000 : ℝ) * ρ ^ 2)) ^ 2 =
        2 * gaussK * (gaussC2 * ρ ^ 2) * Real.exp (-2 * (gaussC2 * ρ ^ 2)) := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      dsimp [gaussK, gaussC1, gaussC2]; field_simp
    have hsq : √(1 + (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hsq, hE2]; dsimp [gaussU]; field_simp; ring

private lemma gaussA_bounds_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2) :
    0 ≤ gaussA s ∧ gaussA s ≤ gaussC1 ∧ 0 < 1 - gaussA s := by
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 : 0 ≤ gaussA s := mul_nonneg (mul_nonneg (by dsimp [gaussC1]; norm_num) (by linarith))
    (Real.exp_pos _).le
  have h2 : gaussA s ≤ gaussC1 := by
    have hprod : (1 - 2 * s) * Real.exp (-s) ≤ 1 := by nlinarith [Real.exp_pos (-s)]
    dsimp [gaussA]; nlinarith [show 0 ≤ gaussC1 by dsimp [gaussC1]; norm_num]
  exact ⟨h1, h2, by dsimp [gaussC1] at h2; linarith⟩

private lemma gaussU_ge_one {s : ℝ} (hs0 : 0 ≤ s) : 1 ≤ gaussU s := by
  have : 0 ≤ gaussK * s * Real.exp (-2 * s) := by
    have : 0 ≤ gaussK := by dsimp [gaussK, gaussC1, gaussC2]; positivity
    positivity
  dsimp [gaussU]; linarith

private lemma gauss_box_upper {lo hi s : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ≤ s) (hhi : s ≤ hi)
    (hhi_half : hi ≤ 1 / 2) :
    gaussA s ≤ gaussC1 * (1 - 2 * lo) / (1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6) ∧
    gaussU s ≤ 1 + gaussK * hi / (1 + 2 * hi + (2 * hi) ^ 2 / 2 + (2 * hi) ^ 3 / 6) := by
  have hs0 : 0 ≤ s := hlo0.trans hlo
  have hs2 : s ≤ 1 / 2 := hhi.trans hhi_half
  have hc1 : 0 ≤ gaussC1 := by dsimp [gaussC1]; norm_num
  have hK0 : 0 ≤ gaussK := by dsimp [gaussK, gaussC1, gaussC2]; positivity
  constructor
  · have h1 : gaussC1 * (1 - 2 * s) ≤ gaussC1 * (1 - 2 * lo) :=
      mul_le_mul_of_nonneg_left (by linarith) hc1
    have h2 : Real.exp (-s) ≤ (1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6)⁻¹ :=
      (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_inv_poly3 hlo0)
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg hc1 (by linarith))
    simpa [gaussA, div_eq_mul_inv] using h3
  · have hmono : MonotoneOn (fun x : ℝ ↦ x * Real.exp (-2 * x)) (Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun x _ ↦ (hasDerivAt_x_exp_neg2 x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hasDerivAt_x_exp_neg2 x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hasDerivAt_x_exp_neg2 x).deriv]
          exact mul_nonneg (by linarith [hx.2]) (Real.exp_pos _).le
    have hhi0 : 0 ≤ hi := hs0.trans hhi
    have h1 : s * Real.exp (-2 * s) ≤ hi * Real.exp (-2 * hi) :=
      hmono ⟨hs0, hs2⟩ ⟨hhi0, hhi_half⟩ hhi
    have h2 : Real.exp (-2 * hi) ≤ (1 + 2 * hi + (2 * hi) ^ 2 / 2 + (2 * hi) ^ 3 / 6)⁻¹ := by
      simpa [neg_mul] using exp_neg_le_inv_poly3 (show 0 ≤ 2 * hi by linarith)
    have h3 : s * Real.exp (-2 * s) ≤ hi / (1 + 2 * hi + (2 * hi) ^ 2 / 2 + (2 * hi) ^ 3 / 6) :=
      h1.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h2 hhi0)
    have h4 := mul_le_mul_of_nonneg_left h3 hK0
    dsimp [gaussU]; rw [mul_assoc, mul_div_assoc]; linarith

private lemma gauss_s_box_n2 {lo hi s : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ≤ s) (hhi : s ≤ hi)
    (hhi_half : hi ≤ 1 / 2)
    (hbox : let aH := gaussC1 * (1 - 2 * lo) / (1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6)
      let uH := 1 + gaussK * hi / (1 + 2 * hi + (2 * hi) ^ 2 / 2 + (2 * hi) ^ 3 / 6)
      aH * uH ^ 6 < 1 - aH) :
    0 < 1 - gaussA s ∧ |gaussA s| * gaussU s ^ 6 < 1 - gaussA s := by
  have hs0 : 0 ≤ s := hlo0.trans hlo
  obtain ⟨ha0, -, h1a⟩ := gaussA_bounds_Icc hs0 (hhi.trans hhi_half)
  obtain ⟨ha_le, hu_le⟩ := gauss_box_upper hlo0 hlo hhi hhi_half
  refine ⟨h1a, ?_⟩; rw [abs_of_nonneg ha0]
  have hu0 : 0 ≤ gaussU s := zero_le_one.trans (gaussU_ge_one hs0)
  have hprod := mul_le_mul ha_le (pow_le_pow_left₀ hu0 hu_le 6) (pow_nonneg hu0 6) (ha0.trans ha_le)
  dsimp only at hbox; linarith

private lemma gauss_s_box_n25 {lo hi s : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ≤ s) (hhi : s ≤ hi)
    (hhi_half : hi ≤ 1 / 2)
    (hbox : let aH := gaussC1 * (1 - 2 * lo) / (1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6)
      let uH := 1 + gaussK * hi / (1 + 2 * hi + (2 * hi) ^ 2 / 2 + (2 * hi) ^ 3 / 6)
      aH < 1 ∧ aH ^ 2 * uH ^ 15 < (1 - aH) ^ 2) :
    0 < 1 - gaussA s ∧ |gaussA s| * gaussU s ^ (15 / 2 : ℝ) < 1 - gaussA s := by
  have hs0 : 0 ≤ s := hlo0.trans hlo
  obtain ⟨ha0, -, h1a⟩ := gaussA_bounds_Icc hs0 (hhi.trans hhi_half)
  obtain ⟨ha_le, hu_le⟩ := gauss_box_upper hlo0 hlo hhi hhi_half
  have hu_pos : 0 < gaussU s := zero_lt_one.trans_le (gaussU_ge_one hs0)
  refine ⟨h1a, ?_⟩; rw [abs_of_nonneg ha0]; dsimp only at hbox
  refine lt_of_pow_lt_pow_left₀ 2 h1a.le ?_
  rw [mul_pow, ← Real.rpow_natCast (gaussU s ^ (15 / 2 : ℝ)), ← Real.rpow_mul hu_pos.le,
    show (15 / 2 : ℝ) * (2 : ℕ) = (15 : ℕ) by norm_num, Real.rpow_natCast]
  have h1 := mul_le_mul (pow_le_pow_left₀ ha0 ha_le 2) (pow_le_pow_left₀ hu_pos.le hu_le 15)
    (pow_nonneg hu_pos.le 15) (sq_nonneg _)
  have h2 : (1 - gaussC1 * (1 - 2 * lo) / (1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6)) ^ 2 ≤
      (1 - gaussA s) ^ 2 := pow_le_pow_left₀ (by linarith [hbox.1]) (by linarith) 2
  linarith [hbox.2]

private lemma gauss_s_ge_half_n3 {s : ℝ} (hs : 1 / 2 ≤ s) :
    0 < 1 - gaussA s ∧ |gaussA s| * gaussU s ^ 9 < 1 - gaussA s := by
  have hs0 : 0 ≤ s := by linarith
  have hc1_pos : 0 ≤ gaussC1 := by dsimp [gaussC1]; norm_num
  have hK_pos : 0 ≤ gaussK := by dsimp [gaussK, gaussC1, gaussC2]; positivity
  have ha_nonpos : gaussA s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc1_pos (by linarith))
      (Real.exp_pos _).le
  refine ⟨by linarith, ?_⟩
  have habs : |gaussA s| = gaussC1 * (2 * s - 1) * Real.exp (-s) := by
    rw [abs_of_nonpos ha_nonpos]; dsimp [gaussA]; ring
  rw [show 1 - gaussA s = 1 + |gaussA s| by rw [abs_of_nonpos ha_nonpos]; ring]
  have hanti : AntitoneOn (fun x : ℝ ↦ x * Real.exp (-2 * x)) (Ici (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (1 / 2))
      (fun x _ ↦ (hasDerivAt_x_exp_neg2 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_x_exp_neg2 x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; have hx' : (1 / 2 : ℝ) < x := hx
        rw [(hasDerivAt_x_exp_neg2 x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hu_bound : ∀ {lo : ℝ}, 1 / 2 ≤ lo → lo ≤ s →
      gaussU s ≤ 1 + gaussK * lo / (1 + 2 * lo + (2 * lo) ^ 2 / 2 + (2 * lo) ^ 3 / 6) := by
    intro lo hlo2 hlos
    have h2 : Real.exp (-2 * lo) ≤ (1 + 2 * lo + (2 * lo) ^ 2 / 2 + (2 * lo) ^ 3 / 6)⁻¹ := by
      simpa [neg_mul] using exp_neg_le_inv_poly3 (show 0 ≤ 2 * lo by linarith)
    have h3 : s * Real.exp (-2 * s) ≤ lo / (1 + 2 * lo + (2 * lo) ^ 2 / 2 + (2 * lo) ^ 3 / 6) :=
      (hanti hlo2 hs hlos).trans
        (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h2 (by linarith))
    have h4 := mul_le_mul_of_nonneg_left h3 hK_pos
    dsimp [gaussU]; rw [mul_assoc, mul_div_assoc]; linarith
  have hgoal : ∀ {aH uH : ℝ}, |gaussA s| ≤ aH → gaussU s ≤ uH → aH * (uH ^ 9 - 1) < 1 →
      |gaussA s| * gaussU s ^ 9 < 1 + |gaussA s| := fun haH huH hnum ↦ by
    have h1u : 1 ≤ gaussU s := gaussU_ge_one hs0
    have hpow := sub_le_sub_right (pow_le_pow_left₀ (by linarith) huH 9) 1
    linarith [mul_le_mul haH hpow (sub_nonneg.2 (one_le_pow₀ h1u)) ((abs_nonneg _).trans haH)]
  have habs_box : ∀ {lo hi aH : ℝ}, 0 ≤ lo → lo ≤ s → s ≤ hi →
      gaussC1 * (2 * hi - 1) * (1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6)⁻¹ ≤ aH → |gaussA s| ≤ aH := by
    intro lo hi aH hlo0 hlos hshi hnum; rw [habs]
    have h1 := (Real.exp_le_exp.2 (by linarith : -s ≤ -lo)).trans (exp_neg_le_inv_poly3 hlo0)
    have h2 := mul_le_mul_of_nonneg_left (show 2 * s - 1 ≤ 2 * hi - 1 by linarith) hc1_pos
    exact (mul_le_mul h2 h1 (Real.exp_pos _).le (mul_nonneg hc1_pos (by linarith))).trans hnum
  rcases le_or_gt s (3 / 4) with hs34 | hs34
  · exact hgoal (aH := 145 / 1000) (uH := 1216 / 1000)
      (habs_box (by norm_num) hs hs34 (by dsimp [gaussC1]; norm_num))
      ((hu_bound le_rfl hs).trans (by dsimp [gaussK, gaussC1, gaussC2]; norm_num)) (by norm_num)
  rcases le_or_gt s 1 with hs1 | hs1
  · exact hgoal (aH := 227 / 1000) (uH := 1206 / 1000)
      (habs_box (by norm_num) hs34.le hs1 (by dsimp [gaussC1]; norm_num))
      ((hu_bound (by norm_num) hs34.le).trans (by dsimp [gaussK, gaussC1, gaussC2]; norm_num))
      (by norm_num)
  refine hgoal (aH := 239 / 1000) (uH := 1182 / 1000) ?_
    ((hu_bound (by norm_num) hs1.le).trans (by dsimp [gaussK, gaussC1, gaussC2]; norm_num))
    (by norm_num)
  rw [habs]
  have hsos : 2 * (2 * s - 1) ≤ 1 + s + s ^ 2 / 2 + s ^ 3 / 6 := by
    have : 6 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 - 2 * (2 * s - 1)) =
        (s - 5 / 3) ^ 2 * (s + 19 / 3) + (1 / 3) * s + 11 / 27 := by ring
    nlinarith [sq_nonneg (s - 5 / 3)]
  have hdiv : (2 * s - 1) * Real.exp (-s) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (exp_neg_le_inv_poly3 hs0) (by linarith)).trans
      (by rw [← div_eq_mul_inv, div_le_iff₀ (by nlinarith [sq_nonneg s])]; linarith)
  have hmul := mul_le_mul_of_nonneg_left hdiv hc1_pos
  rw [mul_assoc]; dsimp [gaussC1] at hmul ⊢; linarith

private lemma mem_subinterval_of_zip {P : ℝ × ℝ → Prop} {s : ℝ} :
    ∀ {lo hi : ℝ} (pts : List ℝ), lo ≤ s → s ≤ hi →
      (∀ p ∈ List.zip (lo :: pts) (pts ++ [hi]), P p) →
      ∃ p : ℝ × ℝ, p.1 ≤ s ∧ s ≤ p.2 ∧ P p := by
  intro lo hi pts
  induction pts generalizing lo with
  | nil => intro hlo hhi h; exact ⟨(lo, hi), hlo, hhi, h (lo, hi) (by simp)⟩
  | cons m rest ih =>
    intro hlo hhi h
    rcases le_or_gt s m with hsm | hms
    · exact ⟨(lo, m), hlo, hsm, h (lo, m) (by simp)⟩
    · exact ih hms.le hhi fun p hp ↦ h p (by simp [hp])

private lemma gauss_outer_s_n25 {s : ℝ}
    (hs : (0 ≤ s ∧ s ≤ gaussC2 * (67 / 100 : ℝ) ^ 2) ∨ gaussC2 * (121 / 100 : ℝ) ^ 2 ≤ s) :
    0 < 1 - gaussA s ∧ |gaussA s| * gaussU s ^ (15 / 2 : ℝ) < 1 - gaussA s := by
  have chain : ∀ (lo hi : ℝ) (pts : List ℝ), lo ≤ s → s ≤ hi →
      (∀ p ∈ List.zip (lo :: pts) (pts ++ [hi]),
        0 ≤ p.1 ∧ p.2 ≤ 1 / 2 ∧
          (4761 / 10000 : ℝ) * (1 - 2 * p.1) / (1 + p.1 + p.1 ^ 2 / 2 + p.1 ^ 3 / 6) < 1 ∧
          ((4761 / 10000 : ℝ) * (1 - 2 * p.1) / (1 + p.1 + p.1 ^ 2 / 2 + p.1 ^ 3 / 6)) ^ 2 *
            (1 + (4761 / 10000 : ℝ) ^ 2 / (2 * (987654321 / 10000000000)) * p.2 /
              (1 + 2 * p.2 + (2 * p.2) ^ 2 / 2 + (2 * p.2) ^ 3 / 6)) ^ 15 <
            (1 - (4761 / 10000 : ℝ) * (1 - 2 * p.1) /
              (1 + p.1 + p.1 ^ 2 / 2 + p.1 ^ 3 / 6)) ^ 2) →
      0 < 1 - gaussA s ∧ |gaussA s| * gaussU s ^ (15 / 2 : ℝ) < 1 - gaussA s := by
    intro lo hi pts hlo hhi hall
    obtain ⟨⟨a, b⟩, has, hsb, h0, h2, hlt1, hlt2⟩ := mem_subinterval_of_zip pts hlo hhi hall
    exact gauss_s_box_n25 h0 has hsb h2 ⟨hlt1, hlt2⟩
  rcases hs with ⟨hs0, hsL⟩ | hsR
  · refine chain 0 (4434 / 100000) [57 / 5000, 39 / 2000, 51 / 2000, 3 / 100, 167 / 5000, 9 / 250,
      19 / 500, 79 / 2000, 407 / 10000, 417 / 10000, 53 / 1250, 43 / 1000, 87 / 2000,
      439 / 10000, 221 / 5000] hs0 (hsL.trans (by dsimp [gaussC2]; norm_num)) ?_
    intro p hp; simp only [List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> norm_num
  · rcases le_or_gt (1 / 2 : ℝ) s with hs_half | hs_lt
    · obtain ⟨h1a, h9⟩ := gauss_s_ge_half_n3 hs_half
      refine ⟨h1a, (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_lt h9⟩
      rw [← Real.rpow_natCast (gaussU s) 9]
      exact Real.rpow_le_rpow_of_exponent_le (gaussU_ge_one (by linarith)) (by norm_num)
    · refine chain (1446 / 10000) (1 / 2) [1453 / 10000, 731 / 5000, 737 / 5000, 149 / 1000,
        189 / 1250, 1543 / 10000, 793 / 5000, 1649 / 10000, 349 / 2000, 119 / 625, 441 / 2000,
        753 / 2500] ((by dsimp [gaussC2]; norm_num : (1446 / 10000 : ℝ) ≤ _).trans hsR) hs_lt.le ?_
      intro p hp; simp only [List.cons_append, List.nil_append, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> norm_num

/-- Global $n = 2$ revolution benchmark for `exampleGaussianField`: for every
$\rho_0 \in \mathbb{R}$, $1 - E_0'(\rho_0) > 0$ and
$|E_0'(\rho_0)| / K_-(0, E_0(\rho_0))^2 < 1 - E_0'(\rho_0)$; hence for every collision rate
$\nu \in [0, 2)$, a classical $C^2$ solution with $P_0 = 0$, $E_0 = \mathrm{exampleGaussianField}$
exists on $\mathbb{R} \times [0, 4\pi)$. -/
theorem exists_classicalPlasmaSolution_exampleGaussianField_two_revolutions {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν2 : ν < 2) :
    (∀ ρ₀, 0 < 1 - deriv exampleGaussianField ρ₀ ∧
      |deriv exampleGaussianField ρ₀| / curvatureLower 0 (exampleGaussianField ρ₀) ^ 2 <
        1 - deriv exampleGaussianField ρ₀) ∧
    (∃ P E : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν 0 exampleGaussianField (Ico 0 (4 * Real.pi)) P E) := by
  have hpoint : ∀ ρ₀ : ℝ, 0 < 1 - deriv exampleGaussianField ρ₀ ∧
      |deriv exampleGaussianField ρ₀| / curvatureLower 0 (exampleGaussianField ρ₀) ^ 2 <
        1 - deriv exampleGaussianField ρ₀ := by
    intro ρ₀
    let s : ℝ := gaussC2 * ρ₀ ^ 2
    obtain ⟨ha_eq, hu_eq⟩ := gaussian_a_u_eq ρ₀
    rw [div_eq_mul_inv, ← inv_pow, hu_eq, ha_eq, ← pow_mul]
    have hs0 : 0 ≤ s := by dsimp [s, gaussC2]; positivity
    have houter : (0 ≤ s ∧ s ≤ gaussC2 * (67 / 100 : ℝ) ^ 2) ∨
        gaussC2 * (121 / 100 : ℝ) ^ 2 ≤ s →
        0 < 1 - gaussA s ∧ |gaussA s| * gaussU s ^ 6 < 1 - gaussA s := fun h ↦ by
      obtain ⟨h1, h2⟩ := gauss_outer_s_n25 h
      refine ⟨h1, (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_lt h2⟩
      rw [← Real.rpow_natCast _ 6]
      exact Real.rpow_le_rpow_of_exponent_le (gaussU_ge_one hs0) (by norm_num)
    by_cases hsL : s ≤ gaussC2 * (67 / 100 : ℝ) ^ 2
    · exact houter (Or.inl ⟨hs0, hsL⟩)
    by_cases hsR : gaussC2 * (121 / 100 : ℝ) ^ 2 ≤ s
    · exact houter (Or.inr hsR)
    have hlo : (443 / 10000 : ℝ) ≤ s :=
      (by dsimp [gaussC2]; norm_num : (443 / 10000 : ℝ) ≤ gaussC2 * (67 / 100 : ℝ) ^ 2).trans
        (le_of_not_ge hsL)
    have hhi : s ≤ 145 / 1000 :=
      (le_of_not_ge hsR).trans (by dsimp [gaussC2]; norm_num)
    obtain ⟨⟨a, b⟩, has, hsb, h0, h2, hlt⟩ := mem_subinterval_of_zip (lo := 443 / 10000)
      (hi := 145 / 1000) [55 / 1000, 66 / 1000, 77 / 1000, 92 / 1000, 106 / 1000, 125 / 1000]
      hlo hhi (P := fun p ↦ 0 ≤ p.1 ∧ p.2 ≤ 1 / 2 ∧
        (4761 / 10000 : ℝ) * (1 - 2 * p.1) / (1 + p.1 + p.1 ^ 2 / 2 + p.1 ^ 3 / 6) *
          (1 + (4761 / 10000 : ℝ) ^ 2 / (2 * (987654321 / 10000000000)) * p.2 /
            (1 + 2 * p.2 + (2 * p.2) ^ 2 / 2 + (2 * p.2) ^ 3 / 6)) ^ 6 <
          1 - (4761 / 10000 : ℝ) * (1 - 2 * p.1) / (1 + p.1 + p.1 ^ 2 / 2 + p.1 ^ 3 / 6)) (by
        intro p hp; simp only [List.cons_append, List.nil_append, List.zip_cons_cons,
          List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    exact gauss_s_box_n2 h0 has hsb h2 hlt
  obtain ⟨-, -, P, E, hsol⟩ := exists_classicalPlasmaSolution_zero_momentum_multi_revolution
    hν0 hν2 (contDiff_exampleGaussianField.of_le (by simp)) 2 (by norm_num)
    (fun ρ₀ ↦ (hpoint ρ₀).1) (fun ρ₀ ↦ (hpoint ρ₀).2)
  refine ⟨hpoint, P, E, ?_⟩
  have h4pi : (2 * Real.pi * (2 : ℕ) : ℝ) = 4 * Real.pi := by push_cast; ring
  rwa [h4pi] at hsol

/-- Outer-zone $6\pi$ guarantee for `exampleGaussianField`: for every $\rho_0$ with
$|\rho_0| \le 67 / 100$ or $|\rho_0| \ge 121 / 100$,
$|E_0'(\rho_0)| / K_-(0, E_0(\rho_0))^{5/2} < 1 - E_0'(\rho_0)$, and for every $\nu \in [0, 2)$,
the characteristic Jacobian stays strictly positive on $[0, 6\pi)$. -/
theorem exampleGaussianField_outer_zone_three_revolutions {ν : ℝ} (hν0 : 0 ≤ ν) (hν2 : ν < 2)
    {ρ₀ : ℝ} (hρ₀ : |ρ₀| ≤ 67 / 100 ∨ 121 / 100 ≤ |ρ₀|) :
    |deriv exampleGaussianField ρ₀| /
        curvatureLower 0 (exampleGaussianField ρ₀) ^ (5 / 2 : ℝ) <
      1 - deriv exampleGaussianField ρ₀ ∧
    ∀ θ ∈ Ico 0 (6 * Real.pi), 0 < charJacobian ν 0 exampleGaussianField ρ₀ θ := by
  let s : ℝ := gaussC2 * ρ₀ ^ 2
  have hs0 : 0 ≤ s := by dsimp [s, gaussC2]; positivity
  obtain ⟨ha_eq, hu_eq⟩ := gaussian_a_u_eq ρ₀
  have hKm_pos := curvatureLower_pos 0 (exampleGaussianField ρ₀)
  have hKm_le1 := curvatureLower_le_one 0 (exampleGaussianField ρ₀)
  have hu_pos : 0 < gaussU s := zero_lt_one.trans_le (gaussU_ge_one hs0)
  have hs_out : (0 ≤ s ∧ s ≤ gaussC2 * (67 / 100 : ℝ) ^ 2) ∨
      gaussC2 * (121 / 100 : ℝ) ^ 2 ≤ s := hρ₀.elim
    (fun hle ↦ Or.inl ⟨hs0, mul_le_mul_of_nonneg_left
      (by rw [← sq_abs ρ₀]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2)
      (by dsimp [gaussC2]; positivity)⟩)
    (fun hge ↦ Or.inr (mul_le_mul_of_nonneg_left
      (by rw [← sq_abs ρ₀]; exact pow_le_pow_left₀ (by norm_num) hge 2)
      (by dsimp [gaussC2]; positivity)))
  obtain ⟨-, h25⟩ := gauss_outer_s_n25 hs_out
  have hineq : |deriv exampleGaussianField ρ₀| /
      curvatureLower 0 (exampleGaussianField ρ₀) ^ (5 / 2 : ℝ) <
      1 - deriv exampleGaussianField ρ₀ := by
    rw [div_eq_mul_inv, ← Real.inv_rpow hKm_pos.le, hu_eq, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hu_pos.le, show (3 : ℕ) * (5 / 2 : ℝ) = 15 / 2 by norm_num, ha_eq]
    exact h25
  refine ⟨hineq, fun θ hθ ↦ ?_⟩
  have hP₀ : ContDiff ℝ 2 (0 : ℝ → ℝ) := contDiff_const (c := (0 : ℝ))
  have hE₀ : ContDiff ℝ 2 exampleGaussianField := contDiff_exampleGaussianField.of_le (by simp)
  have hθ6 : θ ∈ Ico 0 (6 * dampedHalfTurnTime ν) :=
    ⟨hθ.1, hθ.2.trans_le (by linarith [pi_le_dampedHalfTurnTime hν0 hν2])⟩
  have hJ_eq := charJacobian_eq_one_sub_deriv_add_charETilde (ν := ν)
    (hP₀.of_le one_le_two) (hE₀.of_le one_le_two) ρ₀ θ
  rcases le_or_gt (1 / 2 : ℝ) s with hs_half | hs_lt
  · obtain ⟨-, h9⟩ := gauss_s_ge_half_n3 hs_half
    have h3 : |deriv exampleGaussianField ρ₀| /
        curvatureLower 0 (exampleGaussianField ρ₀) ^ (3 : ℕ) <
        1 - deriv exampleGaussianField ρ₀ := by
      rw [div_eq_mul_inv, ← inv_pow, hu_eq, ← pow_mul, ha_eq]; exact h9
    have hEt := charETilde_abs_le_div_sqrt_pow_of_charPTilde_eq_zero hν0 hν2 hKm_pos hKm_le1 hP₀
      hE₀ (fun t ht ↦ curvatureLower_le_relCurvature_char hν0 0 exampleGaussianField ρ₀ ht)
      6 le_rfl hθ.1 (abs_nonneg (deriv exampleGaussianField ρ₀))
      (by simp [charPTilde_zero]) (by simp [charETilde_zero])
      θ ⟨hθ.1, le_rfl⟩ (by simpa using hθ6.2)
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hKm_pos.le] at hEt
    linarith [(abs_le.1 hEt).1]
  · have hD0 : 0 ≤ deriv exampleGaussianField ρ₀ := by
      rw [ha_eq]; exact (gaussA_bounds_Icc hs0 hs_lt.le).1
    have hlow := charETilde_lower_six_half_turn_zero_momentum hν0 hν2 hE₀ hD0 θ hθ6
    rw [abs_of_nonneg hD0] at hineq; linarith

/-- Critical-zone separation at $\rho_0 = 1$: for `exampleGaussianField`, the $n = 2$ bound
holds while the $5/2$-power ($6\pi$) bound fails strictly:
$|E_0'(1)| / K_-(0, E_0(1))^2 < 1 - E_0'(1) < |E_0'(1)| / K_-(0, E_0(1))^{5/2}$. -/
theorem exampleGaussianField_critical_zone_at_one :
    |deriv exampleGaussianField 1| / curvatureLower 0 (exampleGaussianField 1) ^ 2 <
      1 - deriv exampleGaussianField 1 ∧
    1 - deriv exampleGaussianField 1 <
      |deriv exampleGaussianField 1| / curvatureLower 0 (exampleGaussianField 1) ^ (5 / 2 : ℝ) := by
  refine ⟨((exists_classicalPlasmaSolution_exampleGaussianField_two_revolutions le_rfl
    (by norm_num)).1 1).2, ?_⟩
  obtain ⟨ha_eq, hu_eq⟩ := gaussian_a_u_eq 1
  have hc2_pos : 0 ≤ gaussC2 := by dsimp [gaussC2]; norm_num
  have hc2_half : gaussC2 ≤ 1 / 2 := by dsimp [gaussC2]; norm_num
  have hKm_pos := curvatureLower_pos 0 (exampleGaussianField 1)
  have hu_pos : 0 < gaussU gaussC2 := zero_lt_one.trans_le (gaussU_ge_one hc2_pos)
  rw [show gaussC2 * (1 : ℝ) ^ 2 = gaussC2 by ring] at ha_eq hu_eq
  rw [div_eq_mul_inv, ← Real.inv_rpow hKm_pos.le, hu_eq, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul hu_pos.le, show (3 : ℕ) * (5 / 2 : ℝ) = 15 / 2 by norm_num, ha_eq]
  have hinv_p4 : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 2 →
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12)⁻¹ ≤ Real.exp (-x) := fun hx0 hx1 ↦ by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (exp_le_poly4_of_le_half hx0 hx1)
  have ha_lo : (346 / 1000 : ℝ) ≤ gaussA gaussC2 :=
    (by dsimp [gaussC1, gaussC2]; norm_num : (346 / 1000 : ℝ) ≤ _).trans
      (mul_le_mul_of_nonneg_left (hinv_p4 hc2_pos hc2_half) (by dsimp [gaussC1, gaussC2]; norm_num))
  have hu_lo : (1093 / 1000 : ℝ) ≤ gaussU gaussC2 := by
    have h1 : (1 + 2 * gaussC2 + (2 * gaussC2) ^ 2 / 2 + (2 * gaussC2) ^ 3 / 6 +
        (2 * gaussC2) ^ 4 / 12)⁻¹ ≤ Real.exp (-2 * gaussC2) := by
      have h := hinv_p4 (by linarith : 0 ≤ 2 * gaussC2) (by dsimp [gaussC2]; norm_num)
      simpa [neg_mul] using h
    have hm := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ gaussK * gaussC2 by dsimp [gaussK, gaussC1, gaussC2]; positivity)
    have h2 : 1 + gaussK * gaussC2 * (1 + 2 * gaussC2 + (2 * gaussC2) ^ 2 / 2 +
        (2 * gaussC2) ^ 3 / 6 + (2 * gaussC2) ^ 4 / 12)⁻¹ ≤ gaussU gaussC2 := by
      dsimp [gaussU]; linarith
    exact (by dsimp [gaussK, gaussC1, gaussC2]; norm_num : (1093 / 1000 : ℝ) ≤ _).trans h2
  obtain ⟨ha_pos, -, h1a_pos⟩ := gaussA_bounds_Icc hc2_pos hc2_half
  rw [abs_of_nonneg ha_pos]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg ha_pos (Real.rpow_nonneg hu_pos.le _)) ?_
  rw [mul_pow, ← Real.rpow_natCast (gaussU gaussC2 ^ (15 / 2 : ℝ)), ← Real.rpow_mul hu_pos.le,
    show (15 / 2 : ℝ) * (2 : ℕ) = (15 : ℕ) by norm_num, Real.rpow_natCast]
  have hlhs := pow_le_pow_left₀ h1a_pos.le (by linarith : 1 - gaussA gaussC2 ≤ 1 - 346 / 1000) 2
  have hrhs := mul_le_mul (pow_le_pow_left₀ (by norm_num) ha_lo 2)
    (pow_le_pow_left₀ (by norm_num) hu_lo 15) (by positivity) (sq_nonneg _)
  linarith [show (1 - (346 / 1000 : ℝ)) ^ 2 < (346 / 1000 : ℝ) ^ 2 * (1093 / 1000 : ℝ) ^ 15 by
    norm_num]

end Papers.arxiv_2103_11685

end

end
