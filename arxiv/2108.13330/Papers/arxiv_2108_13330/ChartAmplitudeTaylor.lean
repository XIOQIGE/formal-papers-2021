module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, Christina Jones, Jillian
   Reale, Svetlana Tlupova, "A Novel Regularization for Higher Accuracy in the Solution of 3D
   Stokes Flow", arXiv:2108.13330v2, https://arxiv.org/abs/2108.13330v2, DOI:
   https://doi.org/10.2140/involve.2022.15.515. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.StokesBoundaryIntegral.TangentAlignedChart
public import Papers.arxiv_2108_13330.RayTaylorPolar

import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Parity-Graded Taylor Decomposition of the Subtracted Stresslet Chart Numerator

This module establishes the near/far annular $O(\delta^5)$ ball integral bound and the
parity-graded Taylor expansion $N(\xi) = P_5(\xi) + P_6(\xi) + P_7(\xi) + R_8(\xi)$ for the
subtracted double-layer integrand numerator in tangent-aligned boundary graph coordinates
(`arXiv:2108.13330`, Section 3).

## Main declarations

- `Papers.«arxiv-2108.13330».integral_ball_le_pow_five_of_split_bounds`: near-field / far-field
  annular decomposition yielding $O(\delta^5)$ planar ball integral bounds.
- `Papers.«arxiv-2108.13330».exists_chart_amplitude_taylor`: parity-graded Taylor decomposition
  $N(\xi) = P_5(\xi) + P_6(\xi) + P_7(\xi) + R_8(\xi)$ into odd degree-$5$ and degree-$7$ terms,
  a radially homogeneous degree-$6$ term, and an $O(\|\xi\|^8)$ remainder.

## Source correspondence

- `Higher_regularization_revised.tex`, Section 3
  (`\label{sec:new_regularization}`, Eqs. (11)–(13)): parity structure of the subtracted
  stresslet numerator in local tangent-aligned surface coordinates.

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2108_13330
/-! ### Section 5: Master $O(\delta^5)$ On-Surface Convergence Theorem and Specializations -/

/-- Near-field/far-field annular decomposition yielding $O(\delta^5)$ planar ball integral bounds.
-/
theorem integral_ball_le_pow_five_of_split_bounds
    {r₁ δ C_in C_out : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₁) (hCin : 0 ≤ C_in) (hCout : 0 ≤ C_out)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r₁)))
    (h_in : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, ξ ≠ 0 → ‖ξ‖ ≤ δ →
      |f ξ| ≤ C_in * ‖ξ‖ ^ 3)
    (h_out : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, ξ ≠ 0 → δ < ‖ξ‖ →
      |f ξ| ≤ C_out * δ ^ 6 * ‖ξ‖ ^ (-3 : ℝ)) :
    IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin 2)) r₁) ∧
      |∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) r₁, f ξ| ≤
        (C_in * Real.pi + C_out * 2 * Real.pi) * δ ^ 5 := by
  let B := ball (0 : EuclideanSpace ℝ (Fin 2)) r₁
  let B₁ := closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ
  let A := closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ \ closedBall 0 δ
  have hB1_m : MeasurableSet B₁ := isClosed_closedBall.measurableSet
  have hA_m : MeasurableSet A :=
    isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
  have hsub : B ⊆ B₁ ∪ A := fun ξ hξ ↦ by
    by_cases hle : ‖ξ‖ ≤ δ
    · exact Or.inl (mem_closedBall_zero_iff.mpr hle)
    · exact Or.inr ⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hξ).le,
        fun h ↦ hle (mem_closedBall_zero_iff.mp h)⟩
  have hdom_in : IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ C_in * ‖ξ‖ ^ 3) B₁ :=
    ((TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin 2))
      (by norm_num : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < (3 : ℝ))).congr_fun
        (fun _ _ ↦ by simp) isOpen_ball.measurableSet).mono_set
      (closedBall_subset_ball (lt_add_one δ)) |>.const_mul C_in
  have hdom_out : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (C_out * δ ^ 6) * ‖ξ‖ ^ (-3 : ℝ)) A :=
    ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := EuclideanSpace ℝ (Fin 2)) hδ).mpr
      (by norm_num)).mono_set (fun _ (hξ : _ ∈ A) ↦ hξ.2) |>.const_mul _
  have hae1 : ∀ᵐ ξ ∂(volume.restrict (B ∩ B₁)), ‖f ξ‖ ≤ C_in * ‖ξ‖ ^ 3 := by
    rw [ae_restrict_iff' (isOpen_ball.measurableSet.inter hB1_m)]
    filter_upwards [show ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2) ∂volume, ξ ≠ 0 by rw [ae_iff]; simp]
      with ξ hξ0 ⟨hξB, hξB1⟩ using h_in ξ hξB hξ0 (mem_closedBall_zero_iff.mp hξB1)
  have hae2 : ∀ᵐ ξ ∂(volume.restrict (B ∩ A)), ‖f ξ‖ ≤ (C_out * δ ^ 6) * ‖ξ‖ ^ (-3 : ℝ) := by
    rw [ae_restrict_iff' (isOpen_ball.measurableSet.inter hA_m)]
    refine Eventually.of_forall fun ξ ⟨hξB, (hξA : ξ ∈ A)⟩ ↦ ?_
    have hgt : δ < ‖ξ‖ := not_le.mp (fun h ↦ hξA.2 (mem_closedBall_zero_iff.mpr h))
    exact h_out ξ hξB (norm_ne_zero_iff.mp (hδ.trans hgt).ne') hgt
  have h_in_int := Integrable.mono' (hdom_in.mono_set inter_subset_right)
    (hf_meas.mono_set inter_subset_left) hae1
  have h_out_int := Integrable.mono' (hdom_out.mono_set inter_subset_right)
    (hf_meas.mono_set inter_subset_left) hae2
  have hunion : B = (B ∩ B₁) ∪ (B ∩ A) := by
    rw [← inter_union_distrib_left]; exact (inter_eq_left.mpr hsub).symm
  refine ⟨by
    change IntegrableOn f B
    rw [hunion]
    exact (h_in_int.add_measure h_out_int).mono_measure
      (Measure.restrict_union_le (B ∩ B₁) (B ∩ A)), ?_⟩
  have hdisj : Disjoint (B ∩ B₁) (B ∩ A) :=
    Disjoint.mono inter_subset_right inter_subset_right
      (Set.disjoint_left.mpr fun _ h1 (h2 : _ ∈ A) ↦ h2.2 h1)
  have h1_le : |∫ ξ in B ∩ B₁, f ξ| ≤ C_in * Real.pi * δ ^ 5 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ ξ in B ∩ B₁, f ξ‖ ≤ ∫ ξ in B ∩ B₁, ‖f ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in B ∩ B₁, C_in * ‖ξ‖ ^ 3 :=
          setIntegral_mono_ae_restrict h_in_int.norm (hdom_in.mono_set inter_subset_right) hae1
      _ ≤ ∫ ξ in B₁, C_in * ‖ξ‖ ^ 3 := setIntegral_mono_set hdom_in
          (Eventually.of_forall fun _ ↦ by positivity) inter_subset_right.eventuallySubset
      _ = C_in * ∫ ξ in B₁, ‖ξ‖ ^ 3 := integral_const_mul _ _
      _ ≤ C_in * (Real.pi * δ ^ 5) :=
          mul_le_mul_of_nonneg_left (integral_closedBall_norm_pow_three_le hδ) hCin
      _ = C_in * Real.pi * δ ^ 5 := by ring
  have h2_le : |∫ ξ in B ∩ A, f ξ| ≤ C_out * 2 * Real.pi * δ ^ 5 := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ ξ in B ∩ A, f ξ‖ ≤ ∫ ξ in B ∩ A, ‖f ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in B ∩ A, (C_out * δ ^ 6) * ‖ξ‖ ^ (-3 : ℝ) :=
          setIntegral_mono_ae_restrict h_out_int.norm (hdom_out.mono_set inter_subset_right) hae2
      _ ≤ ∫ ξ in A, (C_out * δ ^ 6) * ‖ξ‖ ^ (-3 : ℝ) := setIntegral_mono_set hdom_out
          (Eventually.of_forall fun _ ↦ by positivity) inter_subset_right.eventuallySubset
      _ = (C_out * δ ^ 6) * ∫ ξ in A, ‖ξ‖ ^ (-3 : ℝ) := integral_const_mul _ _
      _ ≤ (C_out * δ ^ 6) * (2 * Real.pi * δ⁻¹) :=
          mul_le_mul_of_nonneg_left (integral_annulus_norm_rpow_neg_three_le hδ hδr) (by positivity)
      _ = C_out * 2 * Real.pi * δ ^ 5 := by have hne : δ ≠ 0 := hδ.ne'; field_simp
  change |∫ ξ in B, f ξ| ≤ _
  rw [hunion, setIntegral_union hdisj (isOpen_ball.measurableSet.inter hA_m) h_in_int h_out_int]
  exact (abs_add_le _ _).trans ((add_le_add h1_le h2_le).trans_eq (by ring))

private lemma homog_norm_bound {r₁ M : ℝ} {d : ℕ} (hr₁ : 0 < r₁) (hd : 0 < d)
    {P : EuclideanSpace ℝ (Fin 2) → ℝ} (hsmul : ∀ c ξ, P (c • ξ) = c ^ d * P ξ)
    (hbd : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |P ξ| ≤ M * ‖ξ‖ ^ d)
    (ξ : EuclideanSpace ℝ (Fin 2)) : |P ξ| ≤ M * ‖ξ‖ ^ d := by
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · have h0 := hsmul 0 0; rw [zero_smul, zero_pow hd.ne', zero_mul] at h0; simp [h0, hd.ne']
  · let c : ℝ := r₁ / ‖ξ‖
    have hc : 0 < c := div_pos hr₁ (norm_pos_iff.mpr hξ0)
    have hmem : c • ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hξ0)]
    have hb := hbd (c • ξ) hmem
    rw [hsmul, abs_mul, abs_of_nonneg (pow_nonneg hc.le d), norm_smul,
      Real.norm_of_nonneg hc.le, mul_pow] at hb
    exact le_of_mul_le_mul_left (hb.trans_eq (by ring)) (pow_pos hc d)

/-- Degree-$5$ to degree-$8$ parity-graded Taylor expansion for triple products of chart factors. -/
theorem exists_product_taylor_five_to_eight {r₁ M : ℝ} (hr₁ : 0 < r₁) (hM : 0 ≤ M)
    {F₁ F₂ F₃ A₂ A₃ A₄ R₁ B₂ B₃ B₄ R₂ D₁ D₂ D₃ D₄ R₃ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF₁ : ∀ ξ, F₁ ξ = A₂ ξ + A₃ ξ + A₄ ξ + R₁ ξ)
    (hF₂ : ∀ ξ, F₂ ξ = B₂ ξ + B₃ ξ + B₄ ξ + R₂ ξ)
    (hF₃ : ∀ ξ, F₃ ξ = D₁ ξ + D₂ ξ + D₃ ξ + D₄ ξ + R₃ ξ)
    (hA₂_smul : ∀ c ξ, A₂ (c • ξ) = c ^ 2 * A₂ ξ)
    (hA₃_smul : ∀ c ξ, A₃ (c • ξ) = c ^ 3 * A₃ ξ)
    (hA₄_smul : ∀ c ξ, A₄ (c • ξ) = c ^ 4 * A₄ ξ)
    (hB₂_smul : ∀ c ξ, B₂ (c • ξ) = c ^ 2 * B₂ ξ)
    (hB₃_smul : ∀ c ξ, B₃ (c • ξ) = c ^ 3 * B₃ ξ)
    (hB₄_smul : ∀ c ξ, B₄ (c • ξ) = c ^ 4 * B₄ ξ)
    (hD₁_smul : ∀ c ξ, D₁ (c • ξ) = c * D₁ ξ)
    (hD₂_smul : ∀ c ξ, D₂ (c • ξ) = c ^ 2 * D₂ ξ)
    (hD₃_smul : ∀ c ξ, D₃ (c • ξ) = c ^ 3 * D₃ ξ)
    (hA₄_cont : Continuous A₄) (hA₃_cont : Continuous A₃) (hA₂_cont : Continuous A₂)
    (hB₄_cont : Continuous B₄) (hB₃_cont : Continuous B₃) (hB₂_cont : Continuous B₂)
    (hD₃_cont : Continuous D₃) (hD₂_cont : Continuous D₂) (hD₁_cont : Continuous D₁)
    (hA_bd : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁,
      |A₂ ξ| ≤ M * ‖ξ‖ ^ 2 ∧ |A₃ ξ| ≤ M * ‖ξ‖ ^ 3 ∧ |A₄ ξ| ≤ M * ‖ξ‖ ^ 4 ∧
      |R₁ ξ| ≤ M * ‖ξ‖ ^ 5)
    (hB_bd : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁,
      |B₂ ξ| ≤ M * ‖ξ‖ ^ 2 ∧ |B₃ ξ| ≤ M * ‖ξ‖ ^ 3 ∧ |B₄ ξ| ≤ M * ‖ξ‖ ^ 4 ∧
      |R₂ ξ| ≤ M * ‖ξ‖ ^ 5)
    (hD_bd : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁,
      |D₁ ξ| ≤ M * ‖ξ‖ ∧ |D₂ ξ| ≤ M * ‖ξ‖ ^ 2 ∧ |D₃ ξ| ≤ M * ‖ξ‖ ^ 3 ∧
      |D₄ ξ| ≤ M * ‖ξ‖ ^ 4 ∧ |R₃ ξ| ≤ M * ‖ξ‖ ^ 4) :
    ∃ (P₅ P₆ P₇ R₈ : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ ξ, F₁ ξ * F₂ ξ * F₃ ξ = P₅ ξ + P₆ ξ + P₇ ξ + R₈ ξ) ∧
      (∀ ξ, P₅ (-ξ) = -P₅ ξ) ∧ Continuous P₅ ∧ (∀ ξ, |P₅ ξ| ≤ C * ‖ξ‖ ^ 5) ∧
      Continuous P₆ ∧ (∀ r w, P₆ (r • w) = r ^ 6 * P₆ w) ∧ (∀ ξ, |P₆ ξ| ≤ C * ‖ξ‖ ^ 6) ∧
      (∀ ξ, P₇ (-ξ) = -P₇ ξ) ∧ Continuous P₇ ∧
      (∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |P₇ ξ| ≤ C * ‖ξ‖ ^ 7) ∧
      (∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |R₈ ξ| ≤ C * ‖ξ‖ ^ 8) := by
  let P₅ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ A₂ ξ * B₂ ξ * D₁ ξ
  let P₆ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ A₃ ξ * B₂ ξ * D₁ ξ + A₂ ξ * B₃ ξ * D₁ ξ + A₂ ξ * B₂ ξ * D₂ ξ
  let P₇ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ A₄ ξ * B₂ ξ * D₁ ξ + A₂ ξ * B₄ ξ * D₁ ξ + A₂ ξ * B₂ ξ * D₃ ξ +
      A₃ ξ * B₃ ξ * D₁ ξ + A₃ ξ * B₂ ξ * D₂ ξ + A₂ ξ * B₃ ξ * D₂ ξ
  let R₈ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ F₁ ξ * F₂ ξ * F₃ ξ - P₅ ξ - P₆ ξ - P₇ ξ
  have hA₂_nn := homog_norm_bound hr₁ (by norm_num) hA₂_smul fun ξ h ↦ (hA_bd ξ h).1
  have hA₃_nn := homog_norm_bound hr₁ (by norm_num) hA₃_smul fun ξ h ↦ (hA_bd ξ h).2.1
  have hB₂_nn := homog_norm_bound hr₁ (by norm_num) hB₂_smul fun ξ h ↦ (hB_bd ξ h).1
  have hB₃_nn := homog_norm_bound hr₁ (by norm_num) hB₃_smul fun ξ h ↦ (hB_bd ξ h).2.1
  have hD₁_nn : ∀ ξ, |D₁ ξ| ≤ M * ‖ξ‖ ^ 1 :=
    homog_norm_bound (P := D₁) (d := 1) hr₁ one_pos (fun c ξ ↦ by rw [hD₁_smul, pow_one])
      (fun ξ h ↦ by rw [pow_one]; exact (hD_bd ξ h).1)
  have hD₂_nn := homog_norm_bound hr₁ (by norm_num) hD₂_smul fun ξ h ↦ (hD_bd ξ h).2.1
  let R₀ : ℝ := max r₁ 1
  have hR₀1 : 1 ≤ R₀ := le_max_right r₁ 1
  have hR₀_nn : 0 ≤ R₀ := zero_le_one.trans hR₀1
  let C : ℝ := 200 * (M + 1) ^ 3 * R₀ ^ 24
  have hM3_le : M ^ 3 ≤ (M + 1) ^ 3 := by gcongr; linarith
  have hM3_prod : M ^ 3 ≤ (M + 1) ^ 3 * R₀ ^ 24 :=
    (le_mul_of_one_le_right (pow_nonneg hM 3) (one_le_pow₀ hR₀1)).trans
      (mul_le_mul_of_nonneg_right hM3_le (pow_nonneg hR₀_nn 24))
  have hM3_C : M ^ 3 ≤ C := by
    have h3 : 0 ≤ (M + 1) ^ 3 * R₀ ^ 24 := by positivity
    dsimp only [C]; linarith
  have hprod_deg : ∀ {ξ : EuclideanSpace ℝ (Fin 2)} {x y z : ℝ} {p₁ p₂ p₃ k : ℕ},
      p₁ + p₂ + p₃ = k → |x| ≤ M * ‖ξ‖ ^ p₁ → |y| ≤ M * ‖ξ‖ ^ p₂ → |z| ≤ M * ‖ξ‖ ^ p₃ →
      |x * y * z| ≤ M ^ 3 * ‖ξ‖ ^ k := fun {ξ x y z p₁ p₂ p₃ k} hp hx hy hz ↦ by
    rw [abs_mul, abs_mul]
    calc |x| * |y| * |z| ≤ (M * ‖ξ‖ ^ p₁) * (M * ‖ξ‖ ^ p₂) * (M * ‖ξ‖ ^ p₃) := by gcongr
      _ = M ^ 3 * (‖ξ‖ ^ p₁ * ‖ξ‖ ^ p₂ * ‖ξ‖ ^ p₃) := by ring
      _ = M ^ 3 * ‖ξ‖ ^ k := by rw [← pow_add, ← pow_add, hp]
  refine ⟨P₅, P₆, P₇, R₈, C, by positivity, fun ξ ↦ by dsimp [R₈]; ring,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ; dsimp only [P₅]; rw [← neg_one_smul ℝ ξ, hA₂_smul, hB₂_smul, hD₁_smul]; ring
  · dsimp only [P₅]; fun_prop
  · intro ξ
    exact (hprod_deg rfl (hA₂_nn ξ) (hB₂_nn ξ) (hD₁_nn ξ)).trans
      (mul_le_mul_of_nonneg_right hM3_C (pow_nonneg (norm_nonneg ξ) 5))
  · dsimp only [P₆]; fun_prop
  · intro r w; dsimp only [P₆]
    rw [hA₃_smul, hB₂_smul, hD₁_smul, hA₂_smul, hB₃_smul, hD₂_smul]; ring
  · intro ξ; dsimp only [P₆]
    have h1 := hprod_deg (by omega : 3 + 2 + 1 = 6) (hA₃_nn ξ) (hB₂_nn ξ) (hD₁_nn ξ)
    have h2 := hprod_deg (by omega : 2 + 3 + 1 = 6) (hA₂_nn ξ) (hB₃_nn ξ) (hD₁_nn ξ)
    have h3 := hprod_deg (by omega : 2 + 2 + 2 = 6) (hA₂_nn ξ) (hB₂_nn ξ) (hD₂_nn ξ)
    have hsum : |A₃ ξ * B₂ ξ * D₁ ξ + A₂ ξ * B₃ ξ * D₁ ξ + A₂ ξ * B₂ ξ * D₂ ξ| ≤
        (3 * M ^ 3) * ‖ξ‖ ^ 6 := by
      linarith [abs_add_le (A₃ ξ * B₂ ξ * D₁ ξ + A₂ ξ * B₃ ξ * D₁ ξ) (A₂ ξ * B₂ ξ * D₂ ξ),
        abs_add_le (A₃ ξ * B₂ ξ * D₁ ξ) (A₂ ξ * B₃ ξ * D₁ ξ)]
    exact hsum.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith [hM3_prod, pow_nonneg hM 3])
      (pow_nonneg (norm_nonneg ξ) 6))
  · intro ξ; dsimp only [P₇]
    rw [← neg_one_smul ℝ ξ, hA₄_smul, hB₄_smul, hA₃_smul, hB₃_smul, hD₁_smul,
      hA₂_smul, hB₂_smul, hD₂_smul, hD₃_smul]; ring
  · dsimp only [P₇]; fun_prop
  · intro ξ hξ; dsimp only [P₇]
    rcases hA_bd ξ hξ with ⟨hA2, hA3, hA4, _⟩
    rcases hB_bd ξ hξ with ⟨hB2, hB3, hB4, _⟩
    rcases hD_bd ξ hξ with ⟨hD1, hD2, hD3, _, _⟩
    have hD1' : |D₁ ξ| ≤ M * ‖ξ‖ ^ 1 := by simpa only [pow_one] using hD1
    have t1 : |A₄ ξ * B₂ ξ * D₁ ξ| ≤ (1 : ℕ) * M ^ 3 * ‖ξ‖ ^ 7 := by
      simpa using hprod_deg (by omega : 4 + 2 + 1 = 7) hA4 hB2 hD1'
    have t2 : |A₂ ξ * B₄ ξ * D₁ ξ| ≤ (1 : ℕ) * M ^ 3 * ‖ξ‖ ^ 7 := by
      simpa using hprod_deg (by omega : 2 + 4 + 1 = 7) hA2 hB4 hD1'
    have t3 : |A₂ ξ * B₂ ξ * D₃ ξ| ≤ (1 : ℕ) * M ^ 3 * ‖ξ‖ ^ 7 := by
      simpa using hprod_deg (by omega : 2 + 2 + 3 = 7) hA2 hB2 hD3
    have t4 : |A₃ ξ * B₃ ξ * D₁ ξ| ≤ (1 : ℕ) * M ^ 3 * ‖ξ‖ ^ 7 := by
      simpa using hprod_deg (by omega : 3 + 3 + 1 = 7) hA3 hB3 hD1'
    have t5 : |A₃ ξ * B₂ ξ * D₂ ξ| ≤ (1 : ℕ) * M ^ 3 * ‖ξ‖ ^ 7 := by
      simpa using hprod_deg (by omega : 3 + 2 + 2 = 7) hA3 hB2 hD2
    have t6 : |A₂ ξ * B₃ ξ * D₂ ξ| ≤ (1 : ℕ) * M ^ 3 * ‖ξ‖ ^ 7 := by
      simpa using hprod_deg (by omega : 2 + 3 + 2 = 7) hA2 hB3 hD2
    have hab7 : ∀ {a b : ℕ} {x y : ℝ},
        |x| ≤ a * M ^ 3 * ‖ξ‖ ^ 7 → |y| ≤ b * M ^ 3 * ‖ξ‖ ^ 7 →
        |x + y| ≤ (a + b : ℕ) * M ^ 3 * ‖ξ‖ ^ 7 := fun {a b} {x y} hx hy ↦ by
      push_cast; linarith [abs_add_le x y]
    have hsum7 := hab7 (hab7 (hab7 (hab7 (hab7 t1 t2) t3) t4) t5) t6
    push_cast at hsum7
    exact hsum7.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; have := pow_nonneg hM 3; linarith [hM3_prod])
      (pow_nonneg (norm_nonneg ξ) 7))
  · intro ξ hξ
    have hξ_le : ‖ξ‖ ≤ R₀ := (mem_closedBall_zero_iff.mp hξ).trans (le_max_left r₁ 1)
    rcases hA_bd ξ hξ with ⟨hA2, hA3, hA4, hR1⟩
    rcases hB_bd ξ hξ with ⟨hB2, hB3, hB4, hR2⟩
    rcases hD_bd ξ hξ with ⟨hD1, hD2, hD3, hD4, hR3⟩
    have hle_b : ∀ {x : ℝ} {a b : ℕ}, b ≤ a → a ≤ b + 4 →
        |x| ≤ M * ‖ξ‖ ^ a → |x| ≤ (1 : ℕ) * M * R₀ ^ 4 * ‖ξ‖ ^ b := fun {x a b} hba hab hx ↦ by
      push_cast; rw [one_mul]; refine hx.trans ?_
      rw [mul_assoc, show ‖ξ‖ ^ a = ‖ξ‖ ^ (a - b) * ‖ξ‖ ^ b by rw [← pow_add]; congr 1; omega]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg ξ) b)) hM
      exact (pow_le_pow_left₀ (norm_nonneg _) hξ_le _).trans (pow_le_pow_right₀ hR₀1 (by omega))
    let H_A := A₂ ξ + A₃ ξ + A₄ ξ
    let H_B := B₂ ξ + B₃ ξ + B₄ ξ
    let H_D := D₁ ξ + D₂ ξ + D₃ ξ + D₄ ξ
    have hHA : |H_A| ≤ (3 : ℕ) * M * R₀ ^ 4 * ‖ξ‖ ^ 2 := by
      push_cast; have ha := hle_b (b := 2) le_rfl (by omega) hA2
      have hb := hle_b (b := 2) (by omega) (by omega) hA3
      have hc := hle_b (b := 2) (by omega) (by omega) hA4
      push_cast at ha hb hc; linarith [abs_add_le (A₂ ξ + A₃ ξ) (A₄ ξ), abs_add_le (A₂ ξ) (A₃ ξ)]
    have hHB : |H_B| ≤ (3 : ℕ) * M * R₀ ^ 4 * ‖ξ‖ ^ 2 := by
      push_cast; have ha := hle_b (b := 2) le_rfl (by omega) hB2
      have hb := hle_b (b := 2) (by omega) (by omega) hB3
      have hc := hle_b (b := 2) (by omega) (by omega) hB4
      push_cast at ha hb hc; linarith [abs_add_le (B₂ ξ + B₃ ξ) (B₄ ξ), abs_add_le (B₂ ξ) (B₃ ξ)]
    have hHD : |H_D| ≤ (4 : ℕ) * M * R₀ ^ 4 * ‖ξ‖ ^ 1 := by
      push_cast; have ha := hle_b (b := 1) le_rfl (by omega) (by simpa only [pow_one] using hD1)
      have hb := hle_b (b := 1) (by omega) (by omega) hD2
      have hc := hle_b (b := 1) (by omega) (by omega) hD3
      have hd := hle_b (b := 1) (by omega) (by omega) hD4; push_cast at ha hb hc hd
      linarith [abs_add_le (D₁ ξ + D₂ ξ + D₃ ξ) (D₄ ξ), abs_add_le (D₁ ξ + D₂ ξ) (D₃ ξ),
        abs_add_le (D₁ ξ) (D₂ ξ)]
    have hF₂_bd : |F₂ ξ| ≤ (4 : ℕ) * M * R₀ ^ 4 * ‖ξ‖ ^ 2 := by
      push_cast; rw [hF₂]; have hr := hle_b (b := 2) (by omega) (by omega) hR2
      push_cast at hr hHB; rw [one_mul] at hr; dsimp only [H_B] at hHB
      linarith [abs_add_le (B₂ ξ + B₃ ξ + B₄ ξ) (R₂ ξ)]
    have hF₃_bd : |F₃ ξ| ≤ (5 : ℕ) * M * R₀ ^ 4 * ‖ξ‖ ^ 1 := by
      push_cast; rw [hF₃]; have hr := hle_b (b := 1) (by omega) (by omega) hR3
      push_cast at hr hHD; rw [one_mul] at hr; dsimp only [H_D] at hHD
      linarith [abs_add_le (D₁ ξ + D₂ ξ + D₃ ξ + D₄ ξ) (R₃ ξ)]
    have hB43 : |B₄ ξ + B₃ ξ| ≤ (2 : ℕ) * M * R₀ ^ 4 * ‖ξ‖ ^ 3 := by
      push_cast; have ha := hle_b (b := 3) (by omega) (by omega) hB4
      have hb := hle_b (b := 3) le_rfl (by omega) hB3
      push_cast at ha hb; linarith [abs_add_le (B₄ ξ) (B₃ ξ)]
    have hD234 : |D₂ ξ + D₃ ξ + D₄ ξ| ≤ (3 : ℕ) * M * R₀ ^ 4 * ‖ξ‖ ^ 2 := by
      push_cast; have ha := hle_b (b := 2) le_rfl (by omega) hD2
      have hb := hle_b (b := 2) (by omega) (by omega) hD3
      have hc := hle_b (b := 2) (by omega) (by omega) hD4
      push_cast at ha hb hc; linarith [abs_add_le (D₂ ξ + D₃ ξ) (D₄ ξ), abs_add_le (D₂ ξ) (D₃ ξ)]
    have hD34 : |D₃ ξ + D₄ ξ| ≤ (2 : ℕ) * M * R₀ ^ 4 * ‖ξ‖ ^ 3 := by
      push_cast; have ha := hle_b (b := 3) le_rfl (by omega) hD3
      have hb := hle_b (b := 3) (by omega) (by omega) hD4
      push_cast at ha hb; linarith [abs_add_le (D₃ ξ) (D₄ ξ)]
    have hmul3 : ∀ {x y z : ℝ} (c₁ c₂ c₃ p₁ p₂ p₃ : ℕ), p₁ + p₂ + p₃ = 8 →
        |x| ≤ c₁ * M * R₀ ^ 4 * ‖ξ‖ ^ p₁ → |y| ≤ c₂ * M * R₀ ^ 4 * ‖ξ‖ ^ p₂ →
        |z| ≤ c₃ * M * R₀ ^ 4 * ‖ξ‖ ^ p₃ →
        |x * y * z| ≤ (c₁ * c₂ * c₃ : ℕ) * M ^ 3 * R₀ ^ 12 * ‖ξ‖ ^ 8 :=
      fun {x y z} c₁ c₂ c₃ p₁ p₂ p₃ hp hx hy hz ↦ by
        rw [abs_mul, abs_mul]; push_cast
        calc |x| * |y| * |z|
            ≤ (c₁ * M * R₀ ^ 4 * ‖ξ‖ ^ p₁) * (c₂ * M * R₀ ^ 4 * ‖ξ‖ ^ p₂) *
                (c₃ * M * R₀ ^ 4 * ‖ξ‖ ^ p₃) := by gcongr
          _ = (c₁ * c₂ * c₃) * M ^ 3 * R₀ ^ 12 * (‖ξ‖ ^ p₁ * ‖ξ‖ ^ p₂ * ‖ξ‖ ^ p₃) := by ring
          _ = (c₁ * c₂ * c₃) * M ^ 3 * R₀ ^ 12 * ‖ξ‖ ^ 8 := by rw [← pow_add, ← pow_add, hp]
    have hab8 : ∀ {a b : ℕ} {x y : ℝ},
        |x| ≤ a * M ^ 3 * R₀ ^ 12 * ‖ξ‖ ^ 8 → |y| ≤ b * M ^ 3 * R₀ ^ 12 * ‖ξ‖ ^ 8 →
        |x + y| ≤ (a + b : ℕ) * M ^ 3 * R₀ ^ 12 * ‖ξ‖ ^ 8 := fun {a b} {x y} hx hy ↦ by
      push_cast; linarith [abs_add_le x y]
    rw [show R₈ ξ = R₁ ξ * F₂ ξ * F₃ ξ + (H_A * R₂ ξ * F₃ ξ + (H_A * H_B * R₃ ξ +
        (A₄ ξ * (B₄ ξ + B₃ ξ) * H_D + (A₄ ξ * B₂ ξ * (D₂ ξ + D₃ ξ + D₄ ξ) +
        (A₃ ξ * B₄ ξ * H_D + (A₃ ξ * B₃ ξ * (D₂ ξ + D₃ ξ + D₄ ξ) +
        (A₂ ξ * B₄ ξ * (D₂ ξ + D₃ ξ + D₄ ξ) + (A₂ ξ * B₃ ξ * (D₃ ξ + D₄ ξ) +
        (A₃ ξ * B₂ ξ * (D₃ ξ + D₄ ξ) + A₂ ξ * B₂ ξ * D₄ ξ))))))))) by
      dsimp only [R₈, P₅, P₆, P₇, H_A, H_B, H_D]; rw [hF₁, hF₂, hF₃]; ring]
    have hR_tot :=
      hab8 (hmul3 1 4 5 5 2 1 rfl (hle_b le_rfl (by omega) hR1) hF₂_bd hF₃_bd)
        (hab8 (hmul3 3 1 5 2 5 1 rfl hHA (hle_b le_rfl (by omega) hR2) hF₃_bd)
        (hab8 (hmul3 3 3 1 2 2 4 rfl hHA hHB (hle_b (by omega) (by omega) hR3))
        (hab8 (hmul3 1 2 4 4 3 1 rfl (hle_b le_rfl (by omega) hA4) hB43 hHD)
        (hab8 (hmul3 1 1 3 4 2 2 rfl
            (hle_b le_rfl (by omega) hA4) (hle_b le_rfl (by omega) hB2) hD234)
        (hab8 (hmul3 1 1 4 3 4 1 rfl
            (hle_b le_rfl (by omega) hA3) (hle_b le_rfl (by omega) hB4) hHD)
        (hab8 (hmul3 1 1 3 3 3 2 rfl
            (hle_b le_rfl (by omega) hA3) (hle_b le_rfl (by omega) hB3) hD234)
        (hab8 (hmul3 1 1 3 2 4 2 rfl
            (hle_b le_rfl (by omega) hA2) (hle_b le_rfl (by omega) hB4) hD234)
        (hab8 (hmul3 1 1 2 2 3 3 rfl
            (hle_b le_rfl (by omega) hA2) (hle_b le_rfl (by omega) hB3) hD34)
        (hab8 (hmul3 1 1 2 3 2 3 rfl
            (hle_b le_rfl (by omega) hA3) (hle_b le_rfl (by omega) hB2) hD34)
          (hmul3 1 1 1 2 2 4 rfl
            (hle_b le_rfl (by omega) hA2) (hle_b le_rfl (by omega) hB2)
            (hle_b le_rfl (by omega) hD4)))))))))))
    push_cast at hR_tot
    refine hR_tot.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg ξ) 8))
    have h1 : 70 * M ^ 3 * R₀ ^ 12 ≤ 70 * M ^ 3 * R₀ ^ 24 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₀1 (by norm_num))
        (mul_nonneg (by norm_num) (pow_nonneg hM 3))
    have h2 : 70 * M ^ 3 * R₀ ^ 24 ≤ 70 * (M + 1) ^ 3 * R₀ ^ 24 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM3_le (by norm_num))
        (pow_nonneg hR₀_nn 24)
    have h3 : 0 ≤ (M + 1) ^ 3 * R₀ ^ 24 := by positivity
    dsimp only [C]; linarith

/-- Parity-graded Taylor decomposition $P_5 + P_6 + P_7 + R_8$ of the subtracted stresslet chart
numerator. -/
theorem exists_chart_amplitude_taylor
    {Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_cd : ContDiff ℝ 5 ψ)
    (hψ0 : ψ 0 = 0) (hfderiv0 : fderiv ℝ ψ 0 = 0)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq_cd : ContDiff ℝ 4 q)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {r₁ : ℝ} (hr₁ : 0 < r₁) (i : Fin 3) :
    ∃ (P₅ P₆ P₇ R₈ : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ ξ, ⟪-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))),
          q (x₀ + Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))) - q x₀⟫_ℝ *
        (ψ ξ - fderiv ℝ ψ ξ ξ) *
        (-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))).ofLp i =
        P₅ ξ + P₆ ξ + P₇ ξ + R₈ ξ) ∧
      (∀ ξ, P₅ (-ξ) = -P₅ ξ) ∧ Continuous P₅ ∧ (∀ ξ, |P₅ ξ| ≤ C * ‖ξ‖ ^ 5) ∧
      Continuous P₆ ∧ (∀ r w, P₆ (r • w) = r ^ 6 * P₆ w) ∧ (∀ ξ, |P₆ ξ| ≤ C * ‖ξ‖ ^ 6) ∧
      (∀ ξ, P₇ (-ξ) = -P₇ ξ) ∧ Continuous P₇ ∧
      (∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |P₇ ξ| ≤ C * ‖ξ‖ ^ 7) ∧
      (∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |R₈ ξ| ≤ C * ‖ξ‖ ^ 8) := by
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun ξ ↦ -(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun ξ ↦ x₀ + Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))
  have hjoin_cd : ContDiff ℝ 5 (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ @euclideanSplitJoin 3 ξ (ψ ξ)) :=
    ((contDiff_euclideanSplitJoin_pair (by norm_num : 0 < 3)).of_le (by norm_num)).comp
      (contDiff_id.prodMk hψ_cd)
  have hv_cd : ContDiff ℝ 5 v := (Q.symm.contDiff.comp hjoin_cd).neg
  have hΦ_cd : ContDiff ℝ 5 Φ := contDiff_const.add (Q.symm.contDiff.comp hjoin_cd)
  have hv0 : v 0 = 0 := by
    dsimp only [v]; rw [hψ0, euclideanSplitJoin_zero_zero, map_zero, neg_zero]
  have hΦ0 : Φ 0 = x₀ := by
    dsimp only [Φ]; rw [hψ0, euclideanSplitJoin_zero_zero, map_zero, add_zero]
  let F₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ ψ ξ - fderiv ℝ ψ ξ ξ
  let B₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ (-1 : ℝ) * rayTaylorTerm ψ 2 ξ
  let B₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ (-2 : ℝ) * rayTaylorTerm ψ 3 ξ
  let B₄ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ (-3 : ℝ) * rayTaylorTerm ψ 4 ξ
  let R₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ F₂ ξ - (B₂ ξ + B₃ ξ + B₄ ξ)
  obtain ⟨C_ψ, hCψ_nn, hCψ_rem⟩ := exists_ray_taylor_rem_bound (n := 4) hψ_cd r₁
  obtain ⟨B_d5, hBd5⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁).exists_bound_of_continuousOn
      (hψ_cd.continuous_iteratedFDeriv le_rfl).continuousOn
  let M_d5 : ℝ := max B_d5 0
  have hR₂_bd : ∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁,
      |R₂ ξ| ≤ (C_ψ + M_d5 / 24) * ‖ξ‖ ^ 5 := by
    intro ξ hξ
    have hξ_le : ‖ξ‖ ≤ r₁ := mem_closedBall_zero_iff.mp hξ
    have hψ_part : |ψ ξ - (rayTaylorTerm ψ 2 ξ + rayTaylorTerm ψ 3 ξ + rayTaylorTerm ψ 4 ξ)| ≤
        C_ψ * ‖ξ‖ ^ 5 := by
      have h0 := hCψ_rem ξ hξ
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        rayTaylorTerm_def, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
        hψ0, one_mul, Nat.factorial_one, iteratedFDeriv_one_apply, hfderiv0, zero_apply] at h0
      simp only [← rayTaylorTerm_def] at h0
      exact h0
    let u : ℝ → ℝ := fun t ↦ fderiv ℝ ψ (t • ξ) ξ
    have hu_eq : ∀ t : ℝ, u t = deriv (fun s : ℝ ↦ ψ (s • ξ)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ψ (s • ξ)) (fderiv ℝ ψ (t • ξ) ξ) t := by
        simpa [Function.comp_def] using
          (hψ_cd.differentiable (by norm_num) (t • ξ)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id' t).smul_const ξ)
      exact h1.deriv.symm
    have hu_cd : ContDiff ℝ 4 u :=
      (ContinuousLinearMap.apply ℝ ℝ ξ).contDiff.comp
        ((hψ_cd.fderiv_right (m := 4) (by norm_num : (4 : ℕ∞ω) + 1 ≤ 5)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ ξ).contDiff)
    have hu_iter : ∀ k ≤ 4, ∀ t : ℝ,
        iteratedDeriv k u t = iteratedFDeriv ℝ (k + 1) ψ (t • ξ) (fun _ : Fin (k + 1) ↦ ξ) :=
      fun k hk t ↦ by
        rw [funext hu_eq, ← iteratedDeriv_succ',
          iteratedDeriv_ray_eq hψ_cd ξ (by exact_mod_cast (by omega : k + 1 ≤ 5)) t]
    have hu0 : u 0 = 0 := by dsimp only [u]; rw [zero_smul, hfderiv0]; simp
    have hu_rem := TauCeti.abs_sub_taylorWithinEval_le (f := u) (n := 3) (M := M_d5 * ‖ξ‖ ^ 5)
      (x₀ := 0) (x := 1) (fun t _ ↦ hu_cd.contDiffAt) fun t ht ↦ by
        rw [uIoo_of_le zero_le_one] at ht
        rw [hu_iter 4 le_rfl t, ← Real.norm_eq_abs]
        have ht_mem : t • ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hξ_le
        have hle := (iteratedFDeriv ℝ 5 ψ (t • ξ)).le_opNorm (fun _ : Fin 5 ↦ ξ)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right ((hBd5 _ ht_mem).trans (le_max_left _ _))
          (by positivity))
    have hu_tay : taylorWithinEval u 3 univ 0 1 =
        2 * rayTaylorTerm ψ 2 ξ + 3 * rayTaylorTerm ψ 3 ξ + 4 * rayTaylorTerm ψ 4 ξ := by
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        iteratedDerivWithin_univ, sub_zero, one_pow, mul_one, smul_eq_mul,
        iteratedDeriv_zero, hu0, hu_iter 1 (by omega) 0, hu_iter 2 (by omega) 0,
        hu_iter 3 (by omega) 0, rayTaylorTerm_def, zero_smul]
      norm_num [Nat.factorial_succ]; ring
    rw [hu_tay, sub_zero, abs_one, one_pow, mul_one, show u 1 = fderiv ℝ ψ ξ ξ by
      dsimp only [u]; rw [one_smul]] at hu_rem
    have hR₂_eq : R₂ ξ = (ψ ξ - (rayTaylorTerm ψ 2 ξ + rayTaylorTerm ψ 3 ξ + rayTaylorTerm ψ 4 ξ)) -
        (fderiv ℝ ψ ξ ξ - (2 * rayTaylorTerm ψ 2 ξ + 3 * rayTaylorTerm ψ 3 ξ +
          4 * rayTaylorTerm ψ 4 ξ)) := by dsimp only [R₂, F₂, B₂, B₃, B₄]; ring
    rw [hR₂_eq]
    exact (abs_sub _ _).trans ((add_le_add hψ_part hu_rem).trans_eq
      (by norm_num [Nat.factorial_succ]; ring))
  have hterm_j : ∀ j : Fin 3,
      ∃ (P₅ P₆ P₇ R₈ : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ),
        0 ≤ C ∧
        (∀ ξ, ((v ξ).ofLp j * (v ξ).ofLp i) * F₂ ξ * (q (Φ ξ) - q x₀).ofLp j =
          P₅ ξ + P₆ ξ + P₇ ξ + R₈ ξ) ∧
        (∀ ξ, P₅ (-ξ) = -P₅ ξ) ∧ Continuous P₅ ∧ (∀ ξ, |P₅ ξ| ≤ C * ‖ξ‖ ^ 5) ∧
        Continuous P₆ ∧ (∀ r w, P₆ (r • w) = r ^ 6 * P₆ w) ∧ (∀ ξ, |P₆ ξ| ≤ C * ‖ξ‖ ^ 6) ∧
        (∀ ξ, P₇ (-ξ) = -P₇ ξ) ∧ Continuous P₇ ∧
        (∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |P₇ ξ| ≤ C * ‖ξ‖ ^ 7) ∧
        (∀ ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁, |R₈ ξ| ≤ C * ‖ξ‖ ^ 8) := by
    intro j
    let F₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ (v ξ).ofLp j * (v ξ).ofLp i
    let F₃ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ (q (Φ ξ) - q x₀).ofLp j
    have hF₁_cd : ContDiff ℝ 5 F₁ :=
      ((EuclideanSpace.proj j).contDiff.comp hv_cd).mul
        ((EuclideanSpace.proj i).contDiff.comp hv_cd)
    have hF₃_cd : ContDiff ℝ 4 F₃ := by
      have h1 : ContDiff ℝ 4 (fun ξ ↦ q (Φ ξ) - q x₀) :=
        (hq_cd.comp (hΦ_cd.of_le (by norm_num))).sub contDiff_const
      exact (EuclideanSpace.proj j).contDiff.comp h1
    have hF₁0 : F₁ 0 = 0 := by dsimp only [F₁]; rw [hv0]; simp
    have hF₁d0 : fderiv ℝ F₁ 0 = 0 := by
      have hvj := ((EuclideanSpace.proj j).contDiff.comp hv_cd).differentiable (by norm_num) 0
      have hvi := ((EuclideanSpace.proj i).contDiff.comp hv_cd).differentiable (by norm_num) 0
      have hd := hvj.hasFDerivAt.mul hvi.hasFDerivAt
      rw [Function.comp_apply, Function.comp_apply, hv0, map_zero, zero_smul, map_zero,
        zero_smul, add_zero] at hd
      exact hd.fderiv
    have hF₃0 : F₃ 0 = 0 := by dsimp only [F₃]; rw [hΦ0, sub_self]; simp
    obtain ⟨C₁, hC₁_nn, hR₁_bd⟩ := exists_ray_taylor_rem_bound (n := 4) hF₁_cd r₁
    obtain ⟨C₃, hC₃_nn, hR₃_bd⟩ := exists_ray_taylor_rem_bound (n := 3) hF₃_cd r₁
    let R₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ξ ↦ F₁ ξ - (rayTaylorTerm F₁ 2 ξ + rayTaylorTerm F₁ 3 ξ + rayTaylorTerm F₁ 4 ξ)
    let R₃ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ξ ↦ F₃ ξ - (rayTaylorTerm F₃ 1 ξ + rayTaylorTerm F₃ 2 ξ +
        rayTaylorTerm F₃ 3 ξ + rayTaylorTerm F₃ 4 ξ)
    let M_tot : ℝ := C₁ + (C_ψ + M_d5 / 24) + (C₃ + ‖iteratedFDeriv ℝ 4 F₃ 0‖) +
      ‖iteratedFDeriv ℝ 2 F₁ 0‖ + ‖iteratedFDeriv ℝ 3 F₁ 0‖ + ‖iteratedFDeriv ℝ 4 F₁ 0‖ +
      3 * ‖iteratedFDeriv ℝ 2 ψ 0‖ + 3 * ‖iteratedFDeriv ℝ 3 ψ 0‖ + 3 * ‖iteratedFDeriv ℝ 4 ψ 0‖ +
      ‖iteratedFDeriv ℝ 1 F₃ 0‖ + ‖iteratedFDeriv ℝ 2 F₃ 0‖ + ‖iteratedFDeriv ℝ 3 F₃ 0‖
    have hM_nn : 0 ≤ M_tot := by dsimp only [M_tot]; positivity
    have hup : ∀ {x y : ℝ} {m : ℕ} (ξ : EuclideanSpace ℝ (Fin 2)),
        |y| ≤ x * ‖ξ‖ ^ m → x ≤ M_tot → |y| ≤ M_tot * ‖ξ‖ ^ m := fun {x y m} ξ hy hx ↦
      hy.trans (mul_le_mul_of_nonneg_right hx (pow_nonneg (norm_nonneg ξ) m))
    have hray_bd : ∀ (G : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ) (ξ : EuclideanSpace ℝ (Fin 2)),
        |rayTaylorTerm G m ξ| ≤ ‖iteratedFDeriv ℝ m G 0‖ * ‖ξ‖ ^ m := fun G m ξ ↦
      (abs_rayTaylorTerm_le G m ξ).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _)
          (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr m.factorial_pos))) (by positivity))
    have hnn_other : 0 ≤ C₁ ∧ 0 ≤ C_ψ + M_d5 / 24 ∧ 0 ≤ C₃ + ‖iteratedFDeriv ℝ 4 F₃ 0‖ ∧
        0 ≤ ‖iteratedFDeriv ℝ 2 F₁ 0‖ ∧ 0 ≤ ‖iteratedFDeriv ℝ 3 F₁ 0‖ ∧
        0 ≤ ‖iteratedFDeriv ℝ 4 F₁ 0‖ ∧ 0 ≤ 3 * ‖iteratedFDeriv ℝ 2 ψ 0‖ ∧
        0 ≤ 3 * ‖iteratedFDeriv ℝ 3 ψ 0‖ ∧ 0 ≤ 3 * ‖iteratedFDeriv ℝ 4 ψ 0‖ ∧
        0 ≤ ‖iteratedFDeriv ℝ 1 F₃ 0‖ ∧ 0 ≤ ‖iteratedFDeriv ℝ 2 F₃ 0‖ ∧
        0 ≤ ‖iteratedFDeriv ℝ 3 F₃ 0‖ :=
      ⟨hC₁_nn, by positivity, by positivity, norm_nonneg _, norm_nonneg _, norm_nonneg _,
        by positivity, by positivity, by positivity, norm_nonneg _, norm_nonneg _, norm_nonneg _⟩
    refine exists_product_taylor_five_to_eight hr₁ hM_nn
      (A₂ := rayTaylorTerm F₁ 2) (A₃ := rayTaylorTerm F₁ 3) (A₄ := rayTaylorTerm F₁ 4) (R₁ := R₁)
      (B₂ := B₂) (B₃ := B₃) (B₄ := B₄) (R₂ := R₂)
      (D₁ := rayTaylorTerm F₃ 1) (D₂ := rayTaylorTerm F₃ 2) (D₃ := rayTaylorTerm F₃ 3)
      (D₄ := rayTaylorTerm F₃ 4) (R₃ := R₃)
      (fun ξ ↦ by dsimp only [R₁]; ring) (fun ξ ↦ by dsimp only [R₂]; ring)
      (fun ξ ↦ by dsimp only [R₃]; ring)
      (rayTaylorTerm_smul F₁ 2) (rayTaylorTerm_smul F₁ 3) (rayTaylorTerm_smul F₁ 4)
      (fun c ξ ↦ by dsimp only [B₂]; rw [rayTaylorTerm_smul]; ring)
      (fun c ξ ↦ by dsimp only [B₃]; rw [rayTaylorTerm_smul]; ring)
      (fun c ξ ↦ by dsimp only [B₄]; rw [rayTaylorTerm_smul]; ring)
      (fun c ξ ↦ by rw [rayTaylorTerm_smul, pow_one])
      (rayTaylorTerm_smul F₃ 2) (rayTaylorTerm_smul F₃ 3)
      (continuous_rayTaylorTerm F₁ 4)
      (continuous_rayTaylorTerm F₁ 3)
      (continuous_rayTaylorTerm F₁ 2)
      (continuous_const.mul (continuous_rayTaylorTerm ψ 4))
      (continuous_const.mul (continuous_rayTaylorTerm ψ 3))
      (continuous_const.mul (continuous_rayTaylorTerm ψ 2))
      (continuous_rayTaylorTerm F₃ 3)
      (continuous_rayTaylorTerm F₃ 2)
      (continuous_rayTaylorTerm F₃ 1)
      ?_ ?_ ?_
    · intro ξ hξ
      have hr := hR₁_bd ξ hξ
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        rayTaylorTerm_def, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
        hF₁0, one_mul, Nat.factorial_one, iteratedFDeriv_one_apply, hF₁d0, zero_apply] at hr
      simp only [← rayTaylorTerm_def] at hr
      rcases hnn_other with ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨hup ξ (hray_bd F₁ 2 ξ) ?_, hup ξ (hray_bd F₁ 3 ξ) ?_,
        hup ξ (hray_bd F₁ 4 ξ) ?_, hup ξ hr ?_⟩
      all_goals (dsimp [M_tot]; linarith)
    · intro ξ hξ
      rcases hnn_other with ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      have hbB : ∀ (c : ℝ) (m : ℕ), 0 < c → c ≤ 3 →
          |(-c) * rayTaylorTerm ψ m ξ| ≤ (3 * ‖iteratedFDeriv ℝ m ψ 0‖) * ‖ξ‖ ^ m :=
        fun c m hc0 hc3 ↦ by
          rw [abs_mul, abs_neg, abs_of_pos hc0]
          refine (mul_le_mul_of_nonneg_left (hray_bd ψ m ξ) hc0.le).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc3 (norm_nonneg _))
            (pow_nonneg (norm_nonneg ξ) m)
      refine ⟨hup ξ (hbB 1 2 zero_lt_one (by norm_num)) ?_,
        hup ξ (hbB 2 3 (by norm_num) (by norm_num)) ?_,
        hup ξ (hbB 3 4 (by norm_num) le_rfl) ?_,
        hup ξ (hR₂_bd ξ hξ) ?_⟩
      all_goals (dsimp [M_tot]; linarith)
    · intro ξ hξ
      have hr := hR₃_bd ξ hξ
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        rayTaylorTerm_def, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
        hF₃0, one_mul] at hr
      simp only [← rayTaylorTerm_def] at hr
      have hr' : |R₃ ξ| ≤ (C₃ + ‖iteratedFDeriv ℝ 4 F₃ 0‖) * ‖ξ‖ ^ 4 := by
        dsimp only [R₃]
        rw [show F₃ ξ - (rayTaylorTerm F₃ 1 ξ + rayTaylorTerm F₃ 2 ξ + rayTaylorTerm F₃ 3 ξ +
          rayTaylorTerm F₃ 4 ξ) = (F₃ ξ - (rayTaylorTerm F₃ 1 ξ + rayTaylorTerm F₃ 2 ξ +
          rayTaylorTerm F₃ 3 ξ)) - rayTaylorTerm F₃ 4 ξ by ring]
        exact (abs_sub _ _).trans ((add_le_add hr (hray_bd F₃ 4 ξ)).trans_eq (by ring))
      rcases hnn_other with ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨(hup (m := 1) ξ (by simpa only [pow_one] using hray_bd F₃ 1 ξ) ?_).trans_eq
          (by rw [pow_one]),
        hup ξ (hray_bd F₃ 2 ξ) ?_, hup ξ (hray_bd F₃ 3 ξ) ?_,
        hup ξ (hray_bd F₃ 4 ξ) ?_, hup (m := 4) ξ hr' ?_⟩
      all_goals (dsimp [M_tot]; linarith)
  choose P₅j P₆j P₇j R₈j Cj hCj_nn hCj_eq hCj_odd5 hCj_cont5 hCj_bd5 hCj_cont6 hCj_smul6
    hCj_bd6 hCj_odd7 hCj_cont7 hCj_bd7 hCj_bd8 using hterm_j
  refine ⟨fun ξ ↦ ∑ j : Fin 3, P₅j j ξ, fun ξ ↦ ∑ j : Fin 3, P₆j j ξ,
    fun ξ ↦ ∑ j : Fin 3, P₇j j ξ, fun ξ ↦ ∑ j : Fin 3, R₈j j ξ,
    ∑ j : Fin 3, Cj j, Finset.sum_nonneg fun j _ ↦ hCj_nn j,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun j _ ↦ ?_
    calc (q (Φ ξ) - q x₀).ofLp j * (v ξ).ofLp j * (ψ ξ - fderiv ℝ ψ ξ ξ) * (v ξ).ofLp i
        = ((v ξ).ofLp j * (v ξ).ofLp i) * F₂ ξ * (q (Φ ξ) - q x₀).ofLp j := by dsimp [F₂]; ring
      _ = P₅j j ξ + P₆j j ξ + P₇j j ξ + R₈j j ξ := hCj_eq j ξ
  · intro ξ; simp [hCj_odd5, Finset.sum_neg_distrib]
  · fun_prop
  · intro ξ; exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hCj_bd5 j ξ).trans_eq (Finset.sum_mul _ _ _).symm)
  · fun_prop
  · intro r w; simp [hCj_smul6, Finset.mul_sum]
  · intro ξ; exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hCj_bd6 j ξ).trans_eq (Finset.sum_mul _ _ _).symm)
  · intro ξ; simp [hCj_odd7, Finset.sum_neg_distrib]
  · fun_prop
  · intro ξ hξ; exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hCj_bd7 j ξ hξ).trans_eq (Finset.sum_mul _ _ _).symm)
  · intro ξ hξ; exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hCj_bd8 j ξ hξ).trans_eq (Finset.sum_mul _ _ _).symm)

end Papers.arxiv_2108_13330
end
