module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.StokesSymmetries

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact Evaluations of the Stokes Double-Layer Potential

Establishes closed-form evaluations of `sphereStokesDL` on constant densities (`W`) and
skew-symmetric rigid-rotation densities (`ang × (y - c)`) inside, on, and outside any sphere
`S(c, r)` (`arXiv:2104.14068v1`, Section 6.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductGeometry InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def e2 : ℝ³ := EuclideanSpace.single (2 : Fin 3) 1

private lemma norm_e2 : ‖e2‖ = 1 := by simp [e2]

private lemma rpow_neg3_eq_inv {a : ℝ} (ha : 0 ≤ a) : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
  rw [Real.rpow_neg ha, Real.rpow_ofNat]

private lemma rpow_neg3_sq_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ (-(3 / 2 : ℝ)) = (x ^ 3)⁻¹ := by
  rw [← Real.rpow_ofNat x 2, ← Real.rpow_mul hx,
    show (2 : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num, rpow_neg3_eq_inv hx]

private lemma cos_eq_one_sub_two_sin_sq_half (θ : ℝ) :
    Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.cos_sq_add_sin_sq (θ / 2)]

private lemma sin_eq_two_sin_half_cos_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  have h := Real.sin_two_mul (θ / 2)
  rwa [show 2 * (θ / 2) = θ by ring] at h

private lemma one_sub_two_mul_cos_add_sq_pos {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≠ 1) (t : ℝ)
    (ht : t ≤ 1) : 0 < 1 - 2 * s * t + s ^ 2 := by
  have hsq : 0 < (1 - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs1.symm)
  nlinarith [mul_nonneg hs (sub_nonneg.mpr ht)]

private lemma stresslet_unit_e2_eval (s θ φ : ℝ) (W : ℝ³) :
    let y : ℝ³ := (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)
    let q : ℝ := 1 - 2 * s * Real.cos θ + s ^ 2
    ‖s • e2 - y‖ ^ 2 = q ∧ ⟪s • e2 - y, y⟫_ℝ = s * Real.cos θ - 1 ∧
      ⟪s • e2 - y, W⟫_ℝ =
        -(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
          (s - Real.cos θ) * W 2 := by
  intro y q
  have hysq : ‖y‖ ^ 2 = 1 := by
    rw [norm_eq_of_mem_sphere (SphericalHarmonic.colatSpherePoint θ φ), one_pow]
  have hy0 : y 0 = Real.sin θ * Real.cos φ := by
    simp [y, SphericalHarmonic.coe_colatSpherePoint]
  have hy1 : y 1 = Real.sin θ * Real.sin φ := by
    simp [y, SphericalHarmonic.coe_colatSpherePoint]
  have hy2 : y 2 = Real.cos θ := by simp [y, SphericalHarmonic.coe_colatSpherePoint]
  have hye2 : ⟪e2, y⟫_ℝ = Real.cos θ := by
    rw [e2, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, hy2]
  have hns : ‖s • e2 - y‖ ^ 2 = q := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_e2, one_pow,
      mul_one, hysq, real_inner_smul_left, hye2]
    dsimp [q]; ring
  have hiny : ⟪s • e2 - y, y⟫_ℝ = s * Real.cos θ - 1 := by
    rw [inner_sub_left, real_inner_smul_left, hye2, real_inner_self_eq_norm_sq, hysq]
  have hinW : ⟪s • e2 - y, W⟫_ℝ =
      -(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
        (s - Real.cos θ) * W 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, star_trivial, e2,
      PiLp.single_apply, hy0, hy1, hy2]
    norm_num; ring
  exact ⟨hns, hiny, hinW⟩

private lemma rpow_neg5_eq_of_sq {d q : ℝ} (hd_nn : 0 ≤ d) (hd : d ^ 2 = q) :
    d ^ (-5 : ℝ) = q ^ (-(5 / 2 : ℝ)) := by
  rw [← hd, ← Real.rpow_natCast d 2, ← Real.rpow_mul hd_nn]
  norm_num

private def stokesParaIntegrand (s θ : ℝ) : ℝ :=
  (s * Real.cos θ - 1) * (s - Real.cos θ) ^ 2 *
    (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) * Real.sin θ

private def stokesPerpIntegrand (s θ : ℝ) : ℝ :=
  (s * Real.cos θ - 1) * (1 - Real.cos θ ^ 2) *
    (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) * Real.sin θ

private lemma hasDerivAt_stokes_q {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≠ 1) (θ : ℝ) :
    let q : ℝ → ℝ := fun u ↦ 1 - 2 * s * Real.cos u + s ^ 2
    HasDerivAt (fun u ↦ (q u) ^ (-(3 / 2 : ℝ)))
      ((-(3 / 2 : ℝ) * (q θ) ^ (-(5 / 2 : ℝ))) * (2 * s * Real.sin θ)) θ ∧
    q θ * (q θ) ^ (-(5 / 2 : ℝ)) = (q θ) ^ (-(3 / 2 : ℝ)) := by
  intro q
  have hq_pos : 0 < q θ := one_sub_two_mul_cos_add_sq_pos hs hs1 (Real.cos θ) (Real.cos_le_one θ)
  have hq : HasDerivAt q (2 * s * Real.sin θ) θ := by
    dsimp [q]
    have h0 := ((hasDerivAt_const θ 1).sub ((Real.hasDerivAt_cos θ).const_mul (2 * s))).add_const
      (s ^ 2)
    exact (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hbase := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hq_pos.ne')
  rw [show (-(3 / 2 : ℝ)) - 1 = -(5 / 2 : ℝ) by norm_num] at hbase
  have hqm : q θ * (q θ) ^ (-(5 / 2 : ℝ)) = (q θ) ^ (-(3 / 2 : ℝ)) := by
    rw [mul_comm, ← Real.rpow_add_one hq_pos.ne']; congr 1; norm_num
  exact ⟨hbase.comp θ hq, hqm⟩

private lemma hasDerivAt_stokesPara_antideriv {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≠ 1) (θ : ℝ) :
    let q : ℝ → ℝ := fun u ↦ 1 - 2 * s * Real.cos u + s ^ 2
    let F : ℝ → ℝ := fun u ↦ -(((s - Real.cos u) ^ 3 / 3) * (q u) ^ (-(3 / 2 : ℝ)))
    HasDerivAt F (stokesParaIntegrand s θ) θ := by
  intro q F
  obtain ⟨hrp, hqm⟩ := hasDerivAt_stokes_q hs hs1 θ
  have hsub : HasDerivAt (fun u ↦ s - Real.cos u) (Real.sin θ) θ := by
    have h0 := (hasDerivAt_const θ s).sub (Real.hasDerivAt_cos θ)
    exact (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun u ↦ (s - Real.cos u) ^ 3 / 3)
      ((s - Real.cos θ) ^ 2 * Real.sin θ) θ := by
    refine ((hsub.pow 3).div_const 3).congr_deriv ?_; norm_num; ring
  refine (hp1.mul hrp).neg.congr_deriv ?_
  dsimp [F, q, stokesParaIntegrand] at hqm ⊢
  rw [neg_add]; linear_combination -((s - Real.cos θ) ^ 2 * Real.sin θ) * hqm.symm

private lemma hasDerivAt_stokesPerp_antideriv {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≠ 1) (θ : ℝ) :
    let q : ℝ → ℝ := fun u ↦ 1 - 2 * s * Real.cos u + s ^ 2
    let P : ℝ → ℝ := fun t ↦
      t ^ 3 / 3 + s * t ^ 2 - (2 * s ^ 2 + 1) * t + s * (2 * s ^ 2 + 3) / 3
    let F : ℝ → ℝ := fun u ↦ -(P (Real.cos u) * (q u) ^ (-(3 / 2 : ℝ)))
    HasDerivAt F (stokesPerpIntegrand s θ) θ := by
  intro q P F
  obtain ⟨hrp, hqm⟩ := hasDerivAt_stokes_q hs hs1 θ
  have hP : HasDerivAt P (Real.cos θ ^ 2 + 2 * s * Real.cos θ - (2 * s ^ 2 + 1))
      (Real.cos θ) := by
    dsimp [P]
    have h1 := ((hasDerivAt_id (Real.cos θ)).pow 3).div_const 3
    have h2 := ((hasDerivAt_id (Real.cos θ)).pow 2).const_mul s
    have h3 := (hasDerivAt_id (Real.cos θ)).const_mul (2 * s ^ 2 + 1)
    refine (((h1.add h2).sub h3).add_const (s * (2 * s ^ 2 + 3) / 3)).congr_deriv ?_
    norm_num; ring
  have hPu : HasDerivAt (fun u ↦ P (Real.cos u))
      ((Real.cos θ ^ 2 + 2 * s * Real.cos θ - (2 * s ^ 2 + 1)) * (-Real.sin θ)) θ :=
    hP.comp θ (Real.hasDerivAt_cos θ)
  refine (hPu.mul hrp).neg.congr_deriv ?_
  dsimp [F, P, q, stokesPerpIntegrand] at hqm ⊢
  rw [neg_add]
  linear_combination (Real.cos θ ^ 2 + 2 * s * Real.cos θ - (2 * s ^ 2 + 1)) *
    Real.sin θ * hqm.symm

private lemma integral_stokesPara_ne_one {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≠ 1) :
    -(3 / 2 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesParaIntegrand s θ =
      if s < 1 then 1 else 0 := by
  let q : ℝ → ℝ := fun u ↦ 1 - 2 * s * Real.cos u + s ^ 2
  let F : ℝ → ℝ := fun u ↦ -(((s - Real.cos u) ^ 3 / 3) * (q u) ^ (-(3 / 2 : ℝ)))
  have hne : ∀ θ : ℝ, q θ ≠ 0 := fun θ ↦
    (one_sub_two_mul_cos_add_sq_pos hs hs1 (Real.cos θ) (Real.cos_le_one θ)).ne'
  have hint : IntervalIntegrable (stokesParaIntegrand s) volume 0 π :=
    (((((continuous_const.mul Real.continuous_cos).sub continuous_const).mul
      ((continuous_const.sub Real.continuous_cos).pow 2)).mul
      ((by fun_prop : Continuous q).rpow_const fun θ ↦ Or.inl (hne θ))).mul
      Real.continuous_sin).intervalIntegrable 0 π
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_stokesPara_antideriv hs hs1 θ) hint]
  have hFπ : F π = -(1 / 3 : ℝ) := by
    dsimp [F, q]
    rw [Real.cos_pi, show 1 - 2 * s * (-1) + s ^ 2 = (s + 1) ^ 2 by ring,
      rpow_neg3_sq_eq (by linarith : 0 ≤ s + 1)]
    have hsp : s + 1 ≠ 0 := by linarith
    field_simp [hsp]; ring
  have hF0 : F 0 = if s < 1 then (1 / 3 : ℝ) else -(1 / 3 : ℝ) := by
    dsimp [F, q]
    rw [Real.cos_zero, show 1 - 2 * s * 1 + s ^ 2 = (1 - s) ^ 2 by ring]
    split_ifs with hlt
    · rw [rpow_neg3_sq_eq (sub_nonneg.mpr hlt.le)]
      have hne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne0]; ring
    · have hgt : 1 < s := lt_of_le_of_ne (le_of_not_gt hlt) hs1.symm
      rw [show (1 - s) ^ 2 = (s - 1) ^ 2 by ring, rpow_neg3_sq_eq (sub_nonneg.mpr hgt.le)]
      have hne0 : s - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [hne0]
  change -(3 / 2 : ℝ) * (F π - F 0) = _
  rw [hFπ, hF0]; split_ifs <;> ring

private lemma integral_stokesPerp_ne_one {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≠ 1) :
    -(3 / 4 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesPerpIntegrand s θ =
      if s < 1 then 1 else 0 := by
  let q : ℝ → ℝ := fun u ↦ 1 - 2 * s * Real.cos u + s ^ 2
  let P : ℝ → ℝ := fun t ↦
    t ^ 3 / 3 + s * t ^ 2 - (2 * s ^ 2 + 1) * t + s * (2 * s ^ 2 + 3) / 3
  let F : ℝ → ℝ := fun u ↦ -(P (Real.cos u) * (q u) ^ (-(3 / 2 : ℝ)))
  have hne : ∀ θ : ℝ, q θ ≠ 0 := fun θ ↦
    (one_sub_two_mul_cos_add_sq_pos hs hs1 (Real.cos θ) (Real.cos_le_one θ)).ne'
  have hint : IntervalIntegrable (stokesPerpIntegrand s) volume 0 π :=
    (((((continuous_const.mul Real.continuous_cos).sub continuous_const).mul
      (continuous_const.sub (Real.continuous_cos.pow 2))).mul
      ((by fun_prop : Continuous q).rpow_const fun θ ↦ Or.inl (hne θ))).mul
      Real.continuous_sin).intervalIntegrable 0 π
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_stokesPerp_antideriv hs hs1 θ) hint]
  have hPπ : P (-1) = (2 / 3 : ℝ) * (s + 1) ^ 3 := by dsimp [P]; ring
  have hP0 : P 1 = (2 / 3 : ℝ) * (s - 1) ^ 3 := by dsimp [P]; ring
  have hFπ : F π = -(2 / 3 : ℝ) := by
    dsimp [F, q]
    rw [Real.cos_pi, hPπ, show 1 - 2 * s * (-1) + s ^ 2 = (s + 1) ^ 2 by ring,
      rpow_neg3_sq_eq (by linarith : 0 ≤ s + 1)]
    have hsp : s + 1 ≠ 0 := by linarith
    field_simp [hsp]
  have hF0 : F 0 = if s < 1 then (2 / 3 : ℝ) else -(2 / 3 : ℝ) := by
    dsimp [F, q]
    rw [Real.cos_zero, hP0, show 1 - 2 * s * 1 + s ^ 2 = (1 - s) ^ 2 by ring]
    split_ifs with hlt
    · rw [rpow_neg3_sq_eq (sub_nonneg.mpr hlt.le)]
      have hne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne0]; ring
    · have hgt : 1 < s := lt_of_le_of_ne (le_of_not_gt hlt) hs1.symm
      rw [show (1 - s) ^ 2 = (s - 1) ^ 2 by ring, rpow_neg3_sq_eq (sub_nonneg.mpr hgt.le)]
      have hne0 : s - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [hne0]
  change -(3 / 4 : ℝ) * (F π - F 0) = _
  rw [hFπ, hF0]; split_ifs <;> ring

private lemma rpow_neg5_half_two_sub_two_cos {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) π) :
    (1 - 2 * 1 * Real.cos θ + (1 : ℝ) ^ 2) ^ (-(5 / 2 : ℝ)) =
      (32 * Real.sin (θ / 2) ^ 5)⁻¹ := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
  have hc := cos_eq_one_sub_two_sin_sq_half θ
  have hq_eq : 1 - 2 * 1 * Real.cos θ + (1 : ℝ) ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [hc]; ring
  rw [hq_eq, ← Real.rpow_natCast (2 * Real.sin (θ / 2)) 2,
    ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.sin (θ / 2)),
    show ((2 : ℕ) : ℝ) * -(5 / 2 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow]
  norm_num

private lemma hasDerivAt_sin_half (θ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin (u / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
  have hc := (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
  exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma integral_stokesPara_one :
    -(3 / 2 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesParaIntegrand 1 θ = 1 / 2 := by
  have hcongr : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) π →
      stokesParaIntegrand 1 θ = -(1 / 2 : ℝ) * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) := by
    refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
    have hc := cos_eq_one_sub_two_sin_sq_half θ
    have hs := sin_eq_two_sin_half_cos_half θ
    dsimp [stokesParaIntegrand]
    rw [rpow_neg5_half_two_sub_two_cos hθ, one_mul, hc, hs]
    have hnz : Real.sin (θ / 2) ≠ 0 := hsin_pos.ne'
    field_simp [hnz]; ring
  rw [intervalIntegral.integral_congr_ae hcongr]
  let F : ℝ → ℝ := fun θ ↦ -(1 / 3 : ℝ) * Real.sin (θ / 2) ^ 3
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt F (-(1 / 2 : ℝ) * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2)) θ := fun θ _ ↦
    (((hasDerivAt_sin_half θ).pow 3).const_mul (-(1 / 3 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 π)]
  dsimp [F]
  simp only [zero_div, Real.sin_zero, Real.sin_pi_div_two]
  norm_num

private lemma integral_stokesPerp_one :
    -(3 / 4 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesPerpIntegrand 1 θ = 1 / 2 := by
  have hcongr : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) π →
      stokesPerpIntegrand 1 θ =
        -(1 / 2 : ℝ) * (1 - Real.sin (θ / 2) ^ 2) * Real.cos (θ / 2) := by
    refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])
    have hc := cos_eq_one_sub_two_sin_sq_half θ
    have hs := sin_eq_two_sin_half_cos_half θ
    have h1mc : 1 - Real.cos θ ^ 2 =
        4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := by rw [hc]; ring
    dsimp [stokesPerpIntegrand]
    rw [rpow_neg5_half_two_sub_two_cos hθ, one_mul, h1mc, hc, hs]
    have hnz : Real.sin (θ / 2) ≠ 0 := hsin_pos.ne'
    field_simp [hnz]; ring
  rw [intervalIntegral.integral_congr_ae hcongr]
  let F : ℝ → ℝ := fun θ ↦ -Real.sin (θ / 2) + Real.sin (θ / 2) ^ 3 / 3
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt F (-(1 / 2 : ℝ) * (1 - Real.sin (θ / 2) ^ 2) * Real.cos (θ / 2)) θ :=
    fun θ _ ↦ (((hasDerivAt_sin_half θ).neg).add
      (((hasDerivAt_sin_half θ).pow 3).div_const 3)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 π)]
  dsimp [F]
  simp only [zero_div, Real.sin_zero, Real.sin_pi_div_two]
  norm_num

private lemma integral_stokesPara_all {s : ℝ} (hs : 0 ≤ s) :
    -(3 / 2 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesParaIntegrand s θ =
      if s < 1 then 1 else if s = 1 then (1 / 2 : ℝ) else 0 := by
  by_cases hs1 : s = 1
  · subst hs1; rw [integral_stokesPara_one]; simp
  · rw [integral_stokesPara_ne_one hs hs1]; split_ifs <;> simp

private lemma integral_stokesPerp_all {s : ℝ} (hs : 0 ≤ s) :
    -(3 / 4 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesPerpIntegrand s θ =
      if s < 1 then 1 else if s = 1 then (1 / 2 : ℝ) else 0 := by
  by_cases hs1 : s = 1
  · subst hs1; rw [integral_stokesPerp_one]; simp
  · rw [integral_stokesPerp_ne_one hs hs1]; split_ifs <;> simp

private lemma integral_trig_linear (a b c d e : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π),
      (a * Real.cos φ ^ 2 + b * Real.sin φ ^ 2 + c * (Real.sin φ * Real.cos φ) +
        d * Real.cos φ + e * Real.sin φ) = π * (a + b) := by
  have hi1 : IntervalIntegrable (fun φ ↦ a * Real.cos φ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  have hi2 : IntervalIntegrable (fun φ ↦ b * Real.sin φ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  have hi3 : IntervalIntegrable (fun φ ↦ c * (Real.sin φ * Real.cos φ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  have hi4 : IntervalIntegrable (fun φ ↦ d * Real.cos φ) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  have hi5 : IntervalIntegrable (fun φ ↦ e * Real.sin φ) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5,
    intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
    intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [show ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ ^ 2 = π by rw [integral_cos_sq]; norm_num,
    show ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ ^ 2 = π by rw [integral_sin_sq]; norm_num,
    show ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * Real.cos φ = 0 by
      rw [integral_sin_mul_cos₁, Real.sin_two_pi, Real.sin_zero]; norm_num,
    show ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ = 0 by
      rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self],
    show ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ = 0 by
      rw [integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self]]
  ring

private lemma stresslet_unit_e2_coord_apply {s : ℝ} (hs : 0 ≤ s) (W : ℝ³) (i : Fin 3) :
    sphereStokesDL 0 1 (fun _ ↦ W) (s • e2) i =
      (if s < 1 then 1 else if s = 1 then (1 / 2 : ℝ) else 0) * W i := by
  have hint : Integrable (fun y : S² ↦
      stressletKernel (s • e2) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) W)
      (volume : Measure ℝ³).toSphere :=
    integrable_stresslet_unit_e2 hs (continuousOn_const : ContinuousOn _ _)
  simp only [sphereStokesDL_def, sphereIntegral_def, zero_add, one_pow, one_smul]
  have hint_i : Integrable (fun y : S² ↦
      stressletKernel (s • e2) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) W i)
      (volume : Measure ℝ³).toSphere :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint
  have hi : (∫ y : S², stressletKernel (s • e2) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) W
      ∂(volume : Measure ℝ³).toSphere) i =
      ∫ y : S², stressletKernel (s • e2) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) W i
      ∂(volume : Measure ℝ³).toSphere :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
  rw [hi, SphericalHarmonic.integral_unitSphere3D_real hint_i]
  have hpt : ∀ θ φ : ℝ,
      stressletKernel (s • e2) (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)
        (particleNormal 0 1 (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) W i =
      -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
        (s * Real.cos θ - 1) *
        (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
          (s - Real.cos θ) * W 2) *
        (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) i := fun θ φ ↦ by
    obtain ⟨h1, h2, h3⟩ := stresslet_unit_e2_eval s θ φ W
    rw [stressletKernel_def, particleNormal_def, sub_zero, inv_one, one_smul,
      PiLp.smul_apply, smul_eq_mul, rpow_neg5_eq_of_sq (norm_nonneg _) h1, h2, h3]
  simp_rw [hpt]
  have hθ_perp (c : ℝ) : ∫ θ in (0 : ℝ)..π,
      (-(3 / 4 : ℝ) * (s * Real.cos θ - 1) * (1 - Real.cos θ ^ 2) *
        (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ))) * c * Real.sin θ =
      (if s < 1 then 1 else if s = 1 then (1 / 2 : ℝ) else 0) * c := by
    have hrew : (fun θ ↦ -(3 / 4 : ℝ) * (s * Real.cos θ - 1) * (1 - Real.cos θ ^ 2) *
        (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) * c * Real.sin θ) =
        fun θ ↦ (-(3 / 4 : ℝ) * c) * stokesPerpIntegrand s θ := funext fun θ ↦ by
      dsimp [stokesPerpIntegrand]; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      show -(3 / 4 : ℝ) * c * ∫ θ in (0 : ℝ)..π, stokesPerpIntegrand s θ =
        (-(3 / 4 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesPerpIntegrand s θ) * c by ring,
      integral_stokesPerp_all hs]
  have h0 : ∀ θ φ : ℝ, (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 0 =
      -(Real.sin θ * Real.cos φ) := fun θ φ ↦ by
    simp [e2, SphericalHarmonic.coe_colatSpherePoint]
  have h1 : ∀ θ φ : ℝ, (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 1 =
      -(Real.sin θ * Real.sin φ) := fun θ φ ↦ by
    simp [e2, SphericalHarmonic.coe_colatSpherePoint]
  have h2 : ∀ θ φ : ℝ, (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 2 =
      s - Real.cos θ := fun θ φ ↦ by
    simp [e2, SphericalHarmonic.coe_colatSpherePoint]
  fin_cases i
  · change ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
            (s - Real.cos θ) * W 2) *
          (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 0) * Real.sin θ = _
    simp_rw [h0]
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
            (s - Real.cos θ) * W 2) * -(Real.sin θ * Real.cos φ)) =
        (-(3 / 4 : ℝ) * (s * Real.cos θ - 1) * (1 - Real.cos θ ^ 2) *
          (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ))) * W 0 := fun θ ↦ by
      have hid : ∀ φ : ℝ,
          -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1) *
            (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
              (s - Real.cos θ) * W 2) * -(Real.sin θ * Real.cos φ) =
          (-(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1)) *
            ((Real.sin θ ^ 2 * W 0) * Real.cos φ ^ 2 + 0 * Real.sin φ ^ 2 +
              (Real.sin θ ^ 2 * W 1) * (Real.sin φ * Real.cos φ) +
              (-(s - Real.cos θ) * Real.sin θ * W 2) * Real.cos φ + 0 * Real.sin φ) := fun φ ↦ by
        ring
      simp_rw [hid, intervalIntegral.integral_const_mul, integral_trig_linear]
      rw [Real.sin_sq]; field_simp [Real.pi_ne_zero]; ring
    simp_rw [hφ]; exact hθ_perp (W 0)
  · change ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
            (s - Real.cos θ) * W 2) *
          (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 1) * Real.sin θ = _
    simp_rw [h1]
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
            (s - Real.cos θ) * W 2) * -(Real.sin θ * Real.sin φ)) =
        (-(3 / 4 : ℝ) * (s * Real.cos θ - 1) * (1 - Real.cos θ ^ 2) *
          (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ))) * W 1 := fun θ ↦ by
      have hid : ∀ φ : ℝ,
          -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1) *
            (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
              (s - Real.cos θ) * W 2) * -(Real.sin θ * Real.sin φ) =
          (-(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1)) *
            (0 * Real.cos φ ^ 2 + (Real.sin θ ^ 2 * W 1) * Real.sin φ ^ 2 +
              (Real.sin θ ^ 2 * W 0) * (Real.sin φ * Real.cos φ) +
              0 * Real.cos φ + (-(s - Real.cos θ) * Real.sin θ * W 2) * Real.sin φ) := fun φ ↦ by
        ring
      simp_rw [hid, intervalIntegral.integral_const_mul, integral_trig_linear]
      rw [Real.sin_sq]; field_simp [Real.pi_ne_zero]; ring
    simp_rw [hφ]; exact hθ_perp (W 1)
  · change ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
            (s - Real.cos θ) * W 2) *
          (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 2) * Real.sin θ = _
    simp_rw [h2]
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
            (s - Real.cos θ) * W 2) * (s - Real.cos θ)) =
        (-(3 / 2 : ℝ) * (s * Real.cos θ - 1) * (s - Real.cos θ) ^ 2 *
          (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ))) * W 2 := fun θ ↦ by
      have hid : ∀ φ : ℝ,
          -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1) *
            (-(Real.sin θ * Real.cos φ * W 0 + Real.sin θ * Real.sin φ * W 1) +
              (s - Real.cos θ) * W 2) * (s - Real.cos θ) =
          (-(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1)) *
            ((s - Real.cos θ) ^ 2 * W 2 * Real.cos φ ^ 2 +
              (s - Real.cos θ) ^ 2 * W 2 * Real.sin φ ^ 2 + 0 * (Real.sin φ * Real.cos φ) +
              (-(Real.sin θ * (s - Real.cos θ) * W 0)) * Real.cos φ +
              (-(Real.sin θ * (s - Real.cos θ) * W 1)) * Real.sin φ) := fun φ ↦ by
        have hc1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        linear_combination (-(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^
          (-(5 / 2 : ℝ)) * (s * Real.cos θ - 1) * (s - Real.cos θ) ^ 2 * W 2) * hc1.symm
      simp_rw [hid, intervalIntegral.integral_const_mul, integral_trig_linear]
      field_simp [Real.pi_ne_zero]; ring
    simp_rw [hφ]
    have hrew : (fun θ ↦ -(3 / 2 : ℝ) * (s * Real.cos θ - 1) * (s - Real.cos θ) ^ 2 *
        (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) * W 2 * Real.sin θ) =
        fun θ ↦ (-(3 / 2 : ℝ) * W 2) * stokesParaIntegrand s θ := funext fun θ ↦ by
      dsimp [stokesParaIntegrand]; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      show -(3 / 2 : ℝ) * W 2 * ∫ θ in (0 : ℝ)..π, stokesParaIntegrand s θ =
        (-(3 / 2 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesParaIntegrand s θ) * W 2 by ring,
      integral_stokesPara_all hs]; rfl

private lemma stresslet_unit_e2_skew_apply {s : ℝ} (hs : 0 ≤ s) {T : ℝ³ →L[ℝ] ℝ³}
    (hT : ∀ y : ℝ³, ⟪T y, y⟫_ℝ = 0) (i : Fin 3) :
    sphereStokesDL 0 1 (fun y ↦ T y) (s • e2) i =
      (if s < 1 then s else if s = 1 then (1 / 2 : ℝ) else 0) * T e2 i := by
  have hskew : ∀ u v : ℝ³, ⟪T u, v⟫_ℝ = -⟪u, T v⟫_ℝ := fun u v ↦ by
    have h0 := hT (u + v)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hT u, hT v] at h0
    have hcomm : ⟪T v, u⟫_ℝ = ⟪u, T v⟫_ℝ := real_inner_comm _ _
    linarith
  have he22 : T e2 2 = 0 := by
    have h := hT e2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h
    simpa [e2, starRingEnd_apply] using h
  have hint : Integrable (fun y : S² ↦
      stressletKernel (s • e2) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (T (y : ℝ³)))
      (volume : Measure ℝ³).toSphere :=
    integrable_stresslet_unit_e2 hs T.continuous.continuousOn
  simp only [sphereStokesDL_def, sphereIntegral_def, zero_add, one_pow, one_smul]
  have hint_i : Integrable (fun y : S² ↦
      stressletKernel (s • e2) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (T (y : ℝ³)) i)
      (volume : Measure ℝ³).toSphere :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hint
  have hi : (∫ y : S², stressletKernel (s • e2) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (T (y : ℝ³))
      ∂(volume : Measure ℝ³).toSphere) i =
      ∫ y : S², stressletKernel (s • e2) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) (T (y : ℝ³)) i
      ∂(volume : Measure ℝ³).toSphere :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
  rw [hi, SphericalHarmonic.integral_unitSphere3D_real hint_i]
  have hcoord : ∀ θ φ : ℝ,
      ⟪s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³),
        T (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)⟫_ℝ =
      -(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1)) := fun θ φ ↦ by
    let y : ℝ³ := (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)
    have hy0 : ⟪y, T y⟫_ℝ = 0 := (real_inner_comm (T y) y).trans (hT y)
    have he2y : ⟪e2, T y⟫_ℝ = -⟪y, T e2⟫_ℝ := by
      have hc : ⟪T e2, y⟫_ℝ = ⟪y, T e2⟫_ℝ := real_inner_comm _ _
      linarith [hskew e2 y]
    rw [inner_sub_left, real_inner_smul_left, hy0, sub_zero, he2y,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [y, SphericalHarmonic.coe_colatSpherePoint, star_trivial,
      SphericalHarmonic.polarPoint3D_zero, SphericalHarmonic.polarPoint3D_one,
      SphericalHarmonic.polarPoint3D_two, one_mul, he22]
    ring
  have hpt : ∀ θ φ : ℝ,
      stressletKernel (s • e2) (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)
        (particleNormal 0 1 (SphericalHarmonic.colatSpherePoint θ φ : ℝ³))
        (T (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) i =
      -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
        (s * Real.cos θ - 1) *
        (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
        (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) i := fun θ φ ↦ by
    obtain ⟨h1, h2, _⟩ := stresslet_unit_e2_eval s θ φ 0
    rw [stressletKernel_def, particleNormal_def, sub_zero, inv_one, one_smul,
      PiLp.smul_apply, smul_eq_mul, rpow_neg5_eq_of_sq (norm_nonneg _) h1, h2, hcoord]
  simp_rw [hpt]
  have hθ_perp (c : ℝ) : ∫ θ in (0 : ℝ)..π,
      s * (-(3 / 4 : ℝ) * (s * Real.cos θ - 1) * (1 - Real.cos θ ^ 2) *
        (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ))) * c * Real.sin θ =
      (if s < 1 then s else if s = 1 then (1 / 2 : ℝ) else 0) * c := by
    have hrew : (fun θ ↦ s * (-(3 / 4 : ℝ) * (s * Real.cos θ - 1) * (1 - Real.cos θ ^ 2) *
        (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ))) * c * Real.sin θ) =
        fun θ ↦ (s * c * -(3 / 4 : ℝ)) * stokesPerpIntegrand s θ := funext fun θ ↦ by
      dsimp [stokesPerpIntegrand]; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      show s * c * -(3 / 4 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesPerpIntegrand s θ =
        s * (-(3 / 4 : ℝ) * ∫ θ in (0 : ℝ)..π, stokesPerpIntegrand s θ) * c by ring,
      integral_stokesPerp_all hs]
    split_ifs <;> simp [*]
  have h0 : ∀ θ φ : ℝ, (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 0 =
      -(Real.sin θ * Real.cos φ) := fun θ φ ↦ by
    simp [e2, SphericalHarmonic.coe_colatSpherePoint]
  have h1 : ∀ θ φ : ℝ, (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 1 =
      -(Real.sin θ * Real.sin φ) := fun θ φ ↦ by
    simp [e2, SphericalHarmonic.coe_colatSpherePoint]
  have h2 : ∀ θ φ : ℝ, (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 2 =
      s - Real.cos θ := fun θ φ ↦ by
    simp [e2, SphericalHarmonic.coe_colatSpherePoint]
  fin_cases i
  · change ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
          (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 0) * Real.sin θ = _
    simp_rw [h0]
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
          -(Real.sin θ * Real.cos φ)) =
        s * (-(3 / 4 : ℝ) * (s * Real.cos θ - 1) * (1 - Real.cos θ ^ 2) *
          (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ))) * T e2 0 := fun θ ↦ by
      have hid : ∀ φ : ℝ,
          -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1) *
            (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
            -(Real.sin θ * Real.cos φ) =
          (-(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1) * s) *
            ((Real.sin θ ^ 2 * T e2 0) * Real.cos φ ^ 2 + 0 * Real.sin φ ^ 2 +
              (Real.sin θ ^ 2 * T e2 1) * (Real.sin φ * Real.cos φ) +
              0 * Real.cos φ + 0 * Real.sin φ) := fun φ ↦ by
        ring
      simp_rw [hid, intervalIntegral.integral_const_mul, integral_trig_linear]
      rw [Real.sin_sq]; field_simp [Real.pi_ne_zero]; ring
    simp_rw [hφ]; exact hθ_perp (T e2 0)
  · change ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
          (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 1) * Real.sin θ = _
    simp_rw [h1]
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
          -(Real.sin θ * Real.sin φ)) =
        s * (-(3 / 4 : ℝ) * (s * Real.cos θ - 1) * (1 - Real.cos θ ^ 2) *
          (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ))) * T e2 1 := fun θ ↦ by
      have hid : ∀ φ : ℝ,
          -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1) *
            (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
            -(Real.sin θ * Real.sin φ) =
          (-(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1) * s) *
            (0 * Real.cos φ ^ 2 + (Real.sin θ ^ 2 * T e2 1) * Real.sin φ ^ 2 +
              (Real.sin θ ^ 2 * T e2 0) * (Real.sin φ * Real.cos φ) +
              0 * Real.cos φ + 0 * Real.sin φ) := fun φ ↦ by
        ring
      simp_rw [hid, intervalIntegral.integral_const_mul, integral_trig_linear]
      rw [Real.sin_sq]; field_simp [Real.pi_ne_zero]; ring
    simp_rw [hφ]; exact hθ_perp (T e2 1)
  · change ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
          (s • e2 - (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) 2) * Real.sin θ = _
    simp_rw [h2]
    have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * π),
        -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
          (s * Real.cos θ - 1) *
          (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
          (s - Real.cos θ)) = 0 := fun θ ↦ by
      have hid : ∀ φ : ℝ,
          -(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1) *
            (-(s * Real.sin θ * (Real.cos φ * T e2 0 + Real.sin φ * T e2 1))) *
            (s - Real.cos θ) =
          (-(3 / (4 * Real.pi)) * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-(5 / 2 : ℝ)) *
            (s * Real.cos θ - 1) * -(s * Real.sin θ) * (s - Real.cos θ)) *
            (0 * Real.cos φ ^ 2 + 0 * Real.sin φ ^ 2 + 0 * (Real.sin φ * Real.cos φ) +
              T e2 0 * Real.cos φ + T e2 1 * Real.sin φ) := fun φ ↦ by
        ring
      simp_rw [hid, intervalIntegral.integral_const_mul, integral_trig_linear]; ring
    simp_rw [hφ, zero_mul, intervalIntegral.integral_zero]
    rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, he22, mul_zero]

private lemma unitSphereStokesDL_const_eval (W x : ℝ³) :
    sphereStokesDL 0 1 (fun _ ↦ W) x =
      (if ‖x‖ < 1 then 1 else if ‖x‖ = 1 then (1 / 2 : ℝ) else 0) • W := by
  by_cases hx0 : x = 0
  · subst hx0
    ext i
    have h0 := stresslet_unit_e2_coord_apply le_rfl W i
    simp only [zero_smul] at h0
    rw [h0]; simp
  · have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : S² := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']⟩
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_northPole u
    have hUx : U x = ‖x‖ • e2 := by
      have hxu : x = ‖x‖ • (u : ℝ³) := by simp [u, smul_smul, mul_inv_cancel₀ hnpos.ne']
      calc U x = U (‖x‖ • (u : ℝ³)) := congrArg U hxu
        _ = ‖x‖ • U (u : ℝ³) := map_smul U _ _
        _ = ‖x‖ • e2 := by rw [hU]; rfl
    have hrot := sphereStokesDL_linearIsometryEquiv U (fun _ ↦ W) x
    rw [hUx] at hrot
    have hev : sphereStokesDL 0 1 (fun _ ↦ U W) (‖x‖ • e2) =
        (if ‖x‖ < 1 then 1 else if ‖x‖ = 1 then (1 / 2 : ℝ) else 0) • U W := by
      ext i; rw [stresslet_unit_e2_coord_apply hnpos.le (U W) i]
      split_ifs <;> simp
    rw [hev, ← map_smul] at hrot
    exact U.injective hrot

private lemma unitSphereStokesDL_skew_eval {T : ℝ³ →L[ℝ] ℝ³} (hT : ∀ y : ℝ³, ⟪T y, y⟫_ℝ = 0)
    (x : ℝ³) :
    sphereStokesDL 0 1 (fun y ↦ T y) x =
      (if ‖x‖ < 1 then 1 else if ‖x‖ = 1 then (1 / 2 : ℝ) else 0) • T x := by
  by_cases hx0 : x = 0
  · subst hx0
    ext i
    have h0 := stresslet_unit_e2_skew_apply le_rfl hT i
    simp only [zero_smul] at h0
    rw [h0]; simp
  · have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : S² := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), inv_mul_cancel₀ hnpos.ne']⟩
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_northPole u
    have hUx : U x = ‖x‖ • e2 := by
      have hxu : x = ‖x‖ • (u : ℝ³) := by simp [u, smul_smul, mul_inv_cancel₀ hnpos.ne']
      calc U x = U (‖x‖ • (u : ℝ³)) := congrArg U hxu
        _ = ‖x‖ • U (u : ℝ³) := map_smul U _ _
        _ = ‖x‖ • e2 := by rw [hU]; rfl
    let T' : ℝ³ →L[ℝ] ℝ³ := U.toContinuousLinearMap.comp (T.comp U.symm.toContinuousLinearMap)
    have hT' : ∀ z : ℝ³, ⟪T' z, z⟫_ℝ = 0 := fun z ↦ by
      dsimp [T']
      simpa using (U.inner_map_map (T (U.symm z)) (U.symm z)).trans (hT (U.symm z))
    have hrot : U (sphereStokesDL 0 1 (fun y ↦ T y) x) =
        sphereStokesDL 0 1 (fun z ↦ T' z) (‖x‖ • e2) := by
      simpa [T', hUx] using sphereStokesDL_linearIsometryEquiv U (fun y ↦ T y) x
    have heval : sphereStokesDL 0 1 (fun z ↦ T' z) (‖x‖ • e2) =
        (if ‖x‖ < 1 then 1 else if ‖x‖ = 1 then (1 / 2 : ℝ) else 0) • U (T x) := by
      ext i
      have h := stresslet_unit_e2_skew_apply hnpos.le hT' i
      have hTe2 : T' (‖x‖ • e2) = U (T x) := by dsimp [T']; simp [← hUx]
      have hTe2' : ‖x‖ * T' e2 i = U (T x) i := by
        simpa [map_smul, smul_eq_mul] using congrArg (fun v : ℝ³ ↦ v i) hTe2
      rw [h]
      split_ifs with hlt heq
      · simpa using hTe2'
      · rw [heq, one_mul] at hTe2'; simp only [PiLp.smul_apply, smul_eq_mul, hTe2']
      · simp
    rw [heval, ← map_smul] at hrot
    exact U.injective hrot

/-- Interior value of `sphereStokesDL` on a constant density (`‖x - c‖ < r`). -/
theorem sphereStokesDL_const_of_lt (c : ℝ³) {r : ℝ} (hr : 0 < r) (W : ℝ³) {x : ℝ³}
    (hx : ‖x - c‖ < r) : sphereStokesDL c r (fun _ ↦ W) x = W := by
  rw [sphereStokesDL_eq_unit c hr, unitSphereStokesDL_const_eval]
  have hnorm : ‖r⁻¹ • (x - c)‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_one₀ hr]; exact hx
  simp [hnorm]

/-- On-surface value of `sphereStokesDL` on a constant density (`‖x - c‖ = r`). -/
theorem sphereStokesDL_const_of_eq (c : ℝ³) {r : ℝ} (hr : 0 < r) (W : ℝ³) {x : ℝ³}
    (hx : ‖x - c‖ = r) : sphereStokesDL c r (fun _ ↦ W) x = (1 / 2 : ℝ) • W := by
  rw [sphereStokesDL_eq_unit c hr, unitSphereStokesDL_const_eval]
  have hnorm : ‖r⁻¹ • (x - c)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hx, inv_mul_cancel₀ hr.ne']
  simp [hnorm]

/-- Exterior value of `sphereStokesDL` on a constant density (`r < ‖x - c‖`). -/
theorem sphereStokesDL_const_of_gt (c : ℝ³) {r : ℝ} (hr : 0 < r) (W : ℝ³) {x : ℝ³}
    (hx : r < ‖x - c‖) : sphereStokesDL c r (fun _ ↦ W) x = 0 := by
  rw [sphereStokesDL_eq_unit c hr, unitSphereStokesDL_const_eval]
  have hnorm : 1 < ‖r⁻¹ • (x - c)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), one_lt_inv_mul₀ hr]; exact hx
  simp [not_lt.mpr hnorm.le, hnorm.ne']

private def cross3CLM_se (ang : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 ang
      map_add' := fun a b ↦ InnerProductGeometry.cross3_add_right ang a b
      map_smul' := fun c a ↦ InnerProductGeometry.cross3_smul_right c ang a }

private lemma sphereStokesDL_cross3_eq (c : ℝ³) {r : ℝ} (hr : 0 < r) (ang x : ℝ³) :
    sphereStokesDL c r (fun y ↦ cross3 ang (y - c)) x =
      (if ‖x - c‖ < r then 1 else if ‖x - c‖ = r then (1 / 2 : ℝ) else 0) •
        cross3 ang (x - c) := by
  rw [sphereStokesDL_eq_unit c hr]
  have heq : (fun z : ℝ³ ↦ cross3 ang ((c + r • z) - c)) = fun z ↦ cross3CLM_se (r • ang) z := by
    ext z i
    simp [cross3CLM_se, InnerProductGeometry.cross3_smul_left,
      InnerProductGeometry.cross3_smul_right]
  rw [heq, unitSphereStokesDL_skew_eval (fun z ↦ InnerProductGeometry.inner_cross3_right_self _ _)]
  have hnorm_lt : ‖r⁻¹ • (x - c)‖ < 1 ↔ ‖x - c‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_one₀ hr]
  have hnorm_eq : ‖r⁻¹ • (x - c)‖ = 1 ↔ ‖x - c‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul,
      div_eq_one_iff_eq hr.ne', eq_comm]
  have hval : cross3CLM_se (r • ang) (r⁻¹ • (x - c)) = cross3 ang (x - c) := by
    simp [cross3CLM_se, InnerProductGeometry.cross3_smul_left, smul_smul, inv_mul_cancel₀ hr.ne']
  simp only [hnorm_lt, hnorm_eq, hval]

/-- Interior value of `sphereStokesDL` on `ang × (y - c)` (`‖x - c‖ < r`). -/
theorem sphereStokesDL_cross3_of_lt (c : ℝ³) {r : ℝ} (hr : 0 < r) (ang : ℝ³) {x : ℝ³}
    (hx : ‖x - c‖ < r) :
    sphereStokesDL c r (fun y ↦ cross3 ang (y - c)) x = cross3 ang (x - c) := by
  rw [sphereStokesDL_cross3_eq c hr]; simp [hx]

/-- On-surface value of `sphereStokesDL` on `ang × (y - c)` (`‖x - c‖ = r`). -/
theorem sphereStokesDL_cross3_of_eq (c : ℝ³) {r : ℝ} (hr : 0 < r) (ang : ℝ³) {x : ℝ³}
    (hx : ‖x - c‖ = r) :
    sphereStokesDL c r (fun y ↦ cross3 ang (y - c)) x = (1 / 2 : ℝ) • cross3 ang (x - c) := by
  rw [sphereStokesDL_cross3_eq c hr]; simp [hx]

/-- Exterior value of `sphereStokesDL` on `ang × (y - c)` (`r < ‖x - c‖`). -/
theorem sphereStokesDL_cross3_of_gt (c : ℝ³) {r : ℝ} (hr : 0 < r) (ang : ℝ³) {x : ℝ³}
    (hx : r < ‖x - c‖) : sphereStokesDL c r (fun y ↦ cross3 ang (y - c)) x = 0 := by
  rw [sphereStokesDL_cross3_eq c hr]
  simp [not_lt_of_gt hx, ne_of_gt hx]

end Papers.arxiv_2104_14068

end
