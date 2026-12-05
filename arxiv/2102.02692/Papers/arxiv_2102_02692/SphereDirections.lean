module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. Fatelo, N. Martins-Ferreira,
   "Mobility spaces and geodesics for the n-sphere", arXiv:2102.02692v1,
   https://arxiv.org/abs/2102.02692v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02692.SlerpMobi

/-!
# Antipodal Geodesic Choices on the `n`-Sphere (`Proposition 7.2`)

This module formalizes the second half of Section 7 (`\label{sec.Slerp}`, Proposition 7.2
`\label{Slerp2}` and the three examples of antipodal direction fields `v : Sⁿ → Sⁿ` on `S¹`
and `S²`) of Fatelo and Martins-Ferreira, *Mobility spaces and geodesics for the n-sphere*
(`arXiv:2102.02692v1`).

## Main declarations

- `Papers.arxiv_2102_02692.slerpAntipodalOp`,
  `Papers.arxiv_2102_02692.mobiSpaceSphereAntipodal`: Proposition 7.2 (`\label{Slerp2}`),
  extending SLERP to the full unit sphere `Metric.sphere (0 : E) 1` via any orthogonal even map
  `v : Sⁿ → Sⁿ` (`v (-x) = v x` and `⟪x, v x⟫ = 0`).
- `Papers.arxiv_2102_02692.circleAntipodalDir`,
  `Papers.arxiv_2102_02692.mobiSpaceCircleAntipodal`: Example 1 on `S¹` (Section 7, L1192).
- `Papers.arxiv_2102_02692.sphereTwoNorthPoleDir`,
  `Papers.arxiv_2102_02692.mobiSpaceSphereTwoNorthPole`: Example 2 on `S²` routing antipodal
  non-polar points through the north pole and poles through `(1, 0, 0)` (Section 7, L1201).
- `Papers.arxiv_2102_02692.sphereTwoEquatorialDirPaper`,
  `Papers.arxiv_2102_02692.not_even_sphereTwoEquatorialDirPaper`,
  `Papers.arxiv_2102_02692.not_space_homo_sphereTwoEquatorialDirPaper`:
  literal spherical-coordinate Example 3 (`\theta = 0` at both poles, Section 7, L1209) and its
  counterexample at the poles.
- `Papers.arxiv_2102_02692.sphereTwoEquatorialDir`,
  `Papers.arxiv_2102_02692.mobiSpaceSphereTwoEquatorial`: pole-repaired Example 3 on `S²`
  assigning `(0, 1, 0)` to both poles so `v(-x) = v(x)` holds globally.

## Source correspondence

- Proposition 7.2 (`\label{Slerp2}`, Equation (51), `\label{qaqc2}`)
- Section 7 examples of `v : Sⁿ → Sⁿ` on `S¹` and `S²` (L1191–1223)
-/

@[expose] public section

namespace Papers.arxiv_2102_02692

open MobiAlgebra MobiSpace
open scoped RealInnerProductSpace

section PropositionSlerp2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_cos_smul_add_sin_smul_eq_one {x w : Metric.sphere (0 : E) 1}
    (hw : ⟪(x : E), (w : E)⟫ = 0) (θ : ℝ) :
    ‖Real.cos θ • (x : E) + Real.sin θ • (w : E)‖ = 1 := by
  have hsq : ‖Real.cos θ • (x : E) + Real.sin θ • (w : E)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere w, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hw]
    have htrig := Real.sin_sq_add_cos_sq θ
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Extended SLERP ternary operation on `Metric.sphere (0 : E) 1` using an orthogonal direction
choice `v : Sⁿ → Sⁿ` for antipodal pairs `y = -x` (Proposition 7.2, `\label{Slerp2}`). -/
noncomputable def slerpAntipodalOp
    (v : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (hv_ortho : ∀ x : Metric.sphere (0 : E) 1, ⟪(x : E), (v x : E)⟫ = 0)
    (x : Metric.sphere (0 : E) 1) (t : unitInterval) (y : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : E) 1 :=
  @dite _ (y = -x) (Classical.propDecidable _)
    (fun _ ↦ ⟨Real.cos (Real.pi * (t : ℝ)) • (x : E) + Real.sin (Real.pi * (t : ℝ)) • (v x : E),
      mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul_eq_one (hv_ortho x) _)⟩)
    (fun _ ↦ Metric.slerp x y (t : ℝ))

lemma inner_slerp_eq_cos_arccos_sub {x y : Metric.sphere (0 : E) 1} (hxy : x ≠ -y) (a c : ℝ) :
    ⟪(Metric.slerp x y a : E), (Metric.slerp x y c : E)⟫ =
      Real.cos (Real.arccos ⟪(x : E), (y : E)⟫ * (c - a)) := by
  set θ := Real.arccos ⟪(x : E), (y : E)⟫
  have hsinc : Real.sinc θ ≠ 0 := (Metric.sinc_arccos_inner_pos_of_ne_neg hxy).ne'
  have hcos : Real.cos θ = ⟪(x : E), (y : E)⟫ :=
    Real.cos_arccos (Metric.inner_unitSphere_mem_Icc x y).1 (Metric.inner_unitSphere_mem_Icc x y).2
  rw [Metric.coe_slerp_of_ne_neg hxy a, Metric.coe_slerp_of_ne_neg hxy c,
    inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, real_inner_comm (x : E) (y : E), ← hcos,
    Real.arccos_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _)]
  have hc1 := Metric.slerpCoeff₀_add_slerpCoeff₁_mul_cos hsinc c
  have hc2 := Metric.slerpCoeff₀_mul_cos_add_slerpCoeff₁ hsinc c
  have hlin :
      Metric.slerpCoeff₀ θ a * (Metric.slerpCoeff₀ θ c * 1 ^ 2) +
        Metric.slerpCoeff₀ θ a * (Metric.slerpCoeff₁ θ c * Real.cos θ) +
        (Metric.slerpCoeff₁ θ a * (Metric.slerpCoeff₀ θ c * Real.cos θ) +
          Metric.slerpCoeff₁ θ a * (Metric.slerpCoeff₁ θ c * 1 ^ 2)) =
      Metric.slerpCoeff₀ θ a * (Metric.slerpCoeff₀ θ c + Metric.slerpCoeff₁ θ c * Real.cos θ) +
        Metric.slerpCoeff₁ θ a *
          (Metric.slerpCoeff₀ θ c * Real.cos θ + Metric.slerpCoeff₁ θ c) := by
    ring
  rw [hlin, hc1, hc2]
  rcases eq_or_ne θ 0 with hθ0 | hθ_ne
  · simp [hθ0]
  · rw [Metric.slerpCoeff₀_eq_sin_div hθ_ne, Metric.slerpCoeff₁_eq_sin_div hθ_ne]
    have hsin : Real.sin θ ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi
        (lt_of_le_of_ne (Real.arccos_nonneg _) (Ne.symm hθ_ne))
        (Metric.arccos_inner_mem_Ico_of_ne_neg hxy).2).ne'
    have htrig :
        Real.sin ((1 - a) * θ) * Real.cos (c * θ) + Real.sin (a * θ) * Real.cos ((1 - c) * θ) =
          Real.sin θ * Real.cos (θ * (c - a)) := by
      rw [show (1 - a) * θ = θ - a * θ by ring, show (1 - c) * θ = θ - c * θ by ring,
        show θ * (c - a) = c * θ - a * θ by ring,
        Real.sin_sub, Real.cos_sub, Real.cos_sub]
      ring_nf
    field_simp [hsin]
    rw [mul_comm θ c, mul_comm θ (1 - c), htrig]

/-- Equation `(51)` (`\label{qaqc2}`): inner-product identity for `slerpAntipodalOp` valid for all
pairs `(x, y)` on `Sⁿ`, including antipodal pairs `y = -x`. -/
theorem inner_slerpAntipodalOp
    (v : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (hv_ortho : ∀ x : Metric.sphere (0 : E) 1, ⟪(x : E), (v x : E)⟫ = 0)
    (x y : Metric.sphere (0 : E) 1) (a c : unitInterval) :
    ⟪(slerpAntipodalOp v hv_ortho x a y : E), (slerpAntipodalOp v hv_ortho x c y : E)⟫ =
      Real.cos (Real.arccos ⟪(x : E), (y : E)⟫ * ((c : ℝ) - (a : ℝ))) := by
  by_cases hneg : y = -x
  · have hxy_inner : ⟪(x : E), (y : E)⟫ = -1 :=
      (Metric.inner_unitSphere_eq_neg_one_iff x y).mpr (by rw [hneg, neg_neg])
    rw [hxy_inner, Real.arccos_neg_one]
    unfold slerpAntipodalOp
    rw [dite_eq_left hneg, dite_eq_left hneg, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (v x),
      real_inner_comm (x : E) (v x : E), hv_ortho x]
    rw [show Real.pi * ((c : ℝ) - (a : ℝ)) = Real.pi * (c : ℝ) - Real.pi * (a : ℝ) by ring,
      Real.cos_sub]
    ring
  · have hxy : x ≠ -y := fun h ↦ hneg (by rw [h, neg_neg])
    unfold slerpAntipodalOp
    rw [dite_eq_right hneg, dite_eq_right hneg]
    exact inner_slerp_eq_cos_arccos_sub hxy (a : ℝ) (c : ℝ)

lemma arccos_inner_slerpAntipodalOp
    (v : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (hv_ortho : ∀ x : Metric.sphere (0 : E) 1, ⟪(x : E), (v x : E)⟫ = 0)
    (x y : Metric.sphere (0 : E) 1) (a c : unitInterval) :
    Real.arccos ⟪(slerpAntipodalOp v hv_ortho x a y : E),
        (slerpAntipodalOp v hv_ortho x c y : E)⟫ =
      Real.arccos ⟪(x : E), (y : E)⟫ * |(c : ℝ) - (a : ℝ)| := by
  rw [inner_slerpAntipodalOp]
  set Ω := Real.arccos ⟪(x : E), (y : E)⟫
  have hΩ_nonneg : 0 ≤ Ω := Real.arccos_nonneg _
  have hΩ_le : Ω ≤ Real.pi := Real.arccos_le_pi _
  have habs_le : |(c : ℝ) - (a : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [a.2.1, a.2.2, c.2.1, c.2.2], by linarith [a.2.1, a.2.2, c.2.1, c.2.2]⟩
  have hmem : Ω * |(c : ℝ) - (a : ℝ)| ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨mul_nonneg hΩ_nonneg (abs_nonneg _),
      le_trans (mul_le_of_le_one_right hΩ_nonneg habs_le) hΩ_le⟩
  rcases le_total (a : ℝ) (c : ℝ) with hac | hca
  · have hmem' := hmem
    rw [abs_of_nonneg (sub_nonneg.mpr hac)] at hmem' ⊢
    exact Real.arccos_cos hmem'.1 hmem'.2
  · have hmem' := hmem
    rw [abs_of_nonpos (sub_nonpos.mpr hca)] at hmem' ⊢
    rw [show Ω * ((c : ℝ) - (a : ℝ)) = -(Ω * -((c : ℝ) - (a : ℝ))) by ring, Real.cos_neg]
    exact Real.arccos_cos hmem'.1 hmem'.2

/-- Proposition 7.2 (`\label{Slerp2}`): for any even, orthogonal unit direction map `v : Sⁿ → Sⁿ`
(`v (-x) = v x` and `⟪x, v x⟫ = 0`), `slerpAntipodalOp` makes the entire unit sphere `Sⁿ` into a
`unitInterval`-mobi space. -/
@[instance_reducible]
noncomputable def mobiSpaceSphereAntipodal
    (v : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (hv_even : ∀ x : Metric.sphere (0 : E) 1, v (-x) = v x)
    (hv_ortho : ∀ x : Metric.sphere (0 : E) 1, ⟪(x : E), (v x : E)⟫ = 0) :
    MobiSpace unitInterval (Metric.sphere (0 : E) 1) where
  q := slerpAntipodalOp v hv_ortho
  space_0 x y := by
    dsimp [slerpAntipodalOp]
    split_ifs with hneg
    · apply Subtype.ext
      change Real.cos (Real.pi * (0 : ℝ)) • (x : E) + Real.sin (Real.pi * (0 : ℝ)) • (v x : E) = x
      simp
    · exact Metric.slerp_zero x y
  space_1 x y := by
    dsimp [slerpAntipodalOp]
    split_ifs with hneg
    · apply Subtype.ext
      rw [hneg]
      change Real.cos (Real.pi * (1 : ℝ)) • (x : E) + Real.sin (Real.pi * (1 : ℝ)) • (v x : E) =
        -(x : E)
      simp
    · exact Metric.slerp_one (fun h ↦ hneg (by rw [h, neg_neg]))
  space_idem x a := by
    unfold slerpAntipodalOp
    rw [dite_eq_right (Metric.unitSphere_ne_neg_self x)]
    exact Metric.slerp_self x (a : ℝ)
  space_cancel {x y₁ y₂} heq := by
    unfold slerpAntipodalOp at heq
    have hhalf_val : ((half : unitInterval) : ℝ) = 1 / 2 := rfl
    have hantipodal_half : ∀ (z : Metric.sphere (0 : E) 1),
        (⟨Real.cos (Real.pi * ((half : unitInterval) : ℝ)) • (z : E) +
            Real.sin (Real.pi * ((half : unitInterval) : ℝ)) • (v z : E),
          mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul_eq_one (hv_ortho z) _)⟩ :
          Metric.sphere (0 : E) 1) = v z := by
      intro z
      apply Subtype.ext
      change Real.cos (Real.pi * (1 / 2 : ℝ)) • (z : E) +
        Real.sin (Real.pi * (1 / 2 : ℝ)) • (v z : E) = (v z : E)
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      simp
    by_cases h1 : y₁ = -x
    · by_cases h2 : y₂ = -x
      · exact h1.trans h2.symm
      · exfalso
        rw [dite_eq_left h1, dite_eq_right h2, hantipodal_half] at heq
        have hx2 : x ≠ -y₂ := fun h ↦ h2 (by rw [h, neg_neg])
        have hvec := congrArg Subtype.val heq
        rw [hhalf_val, Metric.coe_slerp_half hx2] at hvec
        have hinner := congrArg (fun w : E ↦ ⟪(x : E), w⟫) hvec
        rw [hv_ortho x, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere x] at hinner
        set Ω' := Real.arccos ⟪(x : E), (y₂ : E)⟫
        have hcosΩ' : ⟪(x : E), (y₂ : E)⟫ = Real.cos Ω' :=
          (Real.cos_arccos (Metric.inner_unitSphere_mem_Icc x y₂).1
            (Metric.inner_unitSphere_mem_Icc x y₂).2).symm
        have hΩ'_mem : Ω' ∈ Set.Ico 0 Real.pi := Metric.arccos_inner_mem_Ico_of_ne_neg hx2
        have hcos_half_pos : 0 < Real.cos (Ω' / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hΩ'_mem.1, Real.pi_pos], by linarith [hΩ'_mem.2]⟩
        have hdbl := Real.cos_two_mul (Ω' / 2)
        rw [show 2 * (Ω' / 2) = Ω' by ring] at hdbl
        rw [hcosΩ', hdbl] at hinner
        field_simp [hcos_half_pos.ne'] at hinner
        nlinarith
    · by_cases h2 : y₂ = -x
      · exfalso
        rw [dite_eq_right h1, dite_eq_left h2, hantipodal_half] at heq
        have hx1 : x ≠ -y₁ := fun h ↦ h1 (by rw [h, neg_neg])
        have hvec := congrArg Subtype.val heq
        rw [hhalf_val, Metric.coe_slerp_half hx1] at hvec
        have hinner := congrArg (fun w : E ↦ ⟪(x : E), w⟫) hvec
        rw [hv_ortho x, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere x] at hinner
        set Ω := Real.arccos ⟪(x : E), (y₁ : E)⟫
        have hcosΩ : ⟪(x : E), (y₁ : E)⟫ = Real.cos Ω :=
          (Real.cos_arccos (Metric.inner_unitSphere_mem_Icc x y₁).1
            (Metric.inner_unitSphere_mem_Icc x y₁).2).symm
        have hΩ_mem : Ω ∈ Set.Ico 0 Real.pi := Metric.arccos_inner_mem_Ico_of_ne_neg hx1
        have hcos_half_pos : 0 < Real.cos (Ω / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hΩ_mem.1, Real.pi_pos], by linarith [hΩ_mem.2]⟩
        have hdbl := Real.cos_two_mul (Ω / 2)
        rw [show 2 * (Ω / 2) = Ω by ring] at hdbl
        rw [hcosΩ, hdbl] at hinner
        field_simp [hcos_half_pos.ne'] at hinner
        nlinarith
      · rw [dite_eq_right h1, dite_eq_right h2] at heq
        have hx1 : x ≠ -y₁ := fun h ↦ h1 (by rw [h, neg_neg])
        have hx2 : x ≠ -y₂ := fun h ↦ h2 (by rw [h, neg_neg])
        have hvec := congrArg Subtype.val heq
        rw [hhalf_val, Metric.coe_slerp_half hx1, Metric.coe_slerp_half hx2] at hvec
        set Ω₁ := Real.arccos ⟪(x : E), (y₁ : E)⟫
        set Ω₂ := Real.arccos ⟪(x : E), (y₂ : E)⟫
        have hΩ₁_mem : Ω₁ ∈ Set.Ico 0 Real.pi := Metric.arccos_inner_mem_Ico_of_ne_neg hx1
        have hΩ₂_mem : Ω₂ ∈ Set.Ico 0 Real.pi := Metric.arccos_inner_mem_Ico_of_ne_neg hx2
        have hc1_pos : 0 < Real.cos (Ω₁ / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hΩ₁_mem.1, Real.pi_pos], by linarith [hΩ₁_mem.2]⟩
        have hc2_pos : 0 < Real.cos (Ω₂ / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hΩ₂_mem.1, Real.pi_pos], by linarith [hΩ₂_mem.2]⟩
        have hinner := congrArg (fun w : E ↦ ⟪(x : E), w⟫) hvec
        simp only [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere x] at hinner
        have hcos1 : ⟪(x : E), (y₁ : E)⟫ = Real.cos Ω₁ :=
          (Real.cos_arccos (Metric.inner_unitSphere_mem_Icc x y₁).1
            (Metric.inner_unitSphere_mem_Icc x y₁).2).symm
        have hcos2 : ⟪(x : E), (y₂ : E)⟫ = Real.cos Ω₂ :=
          (Real.cos_arccos (Metric.inner_unitSphere_mem_Icc x y₂).1
            (Metric.inner_unitSphere_mem_Icc x y₂).2).symm
        have hdbl1 := Real.cos_two_mul (Ω₁ / 2)
        have hdbl2 := Real.cos_two_mul (Ω₂ / 2)
        rw [show 2 * (Ω₁ / 2) = Ω₁ by ring] at hdbl1
        rw [show 2 * (Ω₂ / 2) = Ω₂ by ring] at hdbl2
        rw [hcos1, hcos2, hdbl1, hdbl2] at hinner
        have hcos_half_eq : Real.cos (Ω₁ / 2) = Real.cos (Ω₂ / 2) := by
          field_simp [hc1_pos.ne', hc2_pos.ne'] at hinner
          have hmul : 2 * Real.cos (Ω₁ / 2) * Real.cos (Ω₂ / 2) *
              (Real.cos (Ω₁ / 2) - Real.cos (Ω₂ / 2)) = 0 := by linarith
          have hne : 2 * Real.cos (Ω₁ / 2) * Real.cos (Ω₂ / 2) ≠ 0 := by positivity
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
        have hcoeff_eq : 1 / (2 * Real.cos (Ω₁ / 2)) = 1 / (2 * Real.cos (Ω₂ / 2)) := by
          rw [hcos_half_eq]
        have hcoeff_ne : 1 / (2 * Real.cos (Ω₂ / 2)) ≠ 0 :=
          one_div_ne_zero (mul_ne_zero two_ne_zero hc2_pos.ne')
        rw [hcoeff_eq] at hvec
        have hsum_eq : (x : E) + (y₁ : E) = (x : E) + (y₂ : E) :=
          smul_right_injective E hcoeff_ne hvec
        exact Subtype.ext (add_left_cancel hsum_eq)
  space_homo x y a b c := by
    set q := slerpAntipodalOp v hv_ortho
    by_cases hneg : y = -x
    · have hxy_inner : ⟪(x : E), (y : E)⟫ = -1 :=
        (Metric.inner_unitSphere_eq_neg_one_iff x y).mpr (by rw [hneg, neg_neg])
      have hΩ_pi : Real.arccos ⟪(x : E), (y : E)⟫ = Real.pi := by
        rw [hxy_inner, Real.arccos_neg_one]
      have hqa : q x a y =
          ⟨Real.cos (Real.pi * (a : ℝ)) • (x : E) + Real.sin (Real.pi * (a : ℝ)) • (v x : E),
            mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul_eq_one (hv_ortho x) _)⟩ := by
        dsimp only [q]; unfold slerpAntipodalOp; exact dite_eq_left hneg
      have hqc : q x c y =
          ⟨Real.cos (Real.pi * (c : ℝ)) • (x : E) + Real.sin (Real.pi * (c : ℝ)) • (v x : E),
            mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul_eq_one (hv_ortho x) _)⟩ := by
        dsimp only [q]; unfold slerpAntipodalOp; exact dite_eq_left hneg
      have hrhs : q x (p a b c) y =
          ⟨Real.cos (Real.pi * ((p a b c : unitInterval) : ℝ)) • (x : E) +
              Real.sin (Real.pi * ((p a b c : unitInterval) : ℝ)) • (v x : E),
            mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul_eq_one (hv_ortho x) _)⟩ := by
        dsimp only [q]; unfold slerpAntipodalOp; exact dite_eq_left hneg
      by_cases hca_eq : (c : ℝ) = (a : ℝ)
      · have hqc_eq : q x c y = q x a y := by
          have hc_eq_a : c = a := Subtype.ext hca_eq
          rw [hc_eq_a]
        rw [hqc_eq]
        have hlhs : q (q x a y) b (q x a y) = q x a y := by
          change slerpAntipodalOp v hv_ortho (q x a y) b (q x a y) = q x a y
          rw [slerpAntipodalOp, dite_eq_right (Metric.unitSphere_ne_neg_self (q x a y))]
          exact Metric.slerp_self _ _
        have hp_eq : p a b c = a := by
          apply Subtype.ext; rw [unitInterval_mobiP_val, hca_eq]; ring
        rw [hlhs, hp_eq]
      · by_cases hc0a1 : (c : ℝ) = 0 ∧ (a : ℝ) = 1
        · have hqa_neg : q x a y = -x := by
            apply Subtype.ext; rw [hqa]; simp [hc0a1.2]
          have hqc_pos : q x c y = x := by
            apply Subtype.ext; rw [hqc]; simp [hc0a1.1]
          rw [hqa_neg, hqc_pos]
          have hx_neg : x = -(-x) := (neg_neg x).symm
          apply Subtype.ext
          have hlhs : (q (-x) b x : E) =
              Real.cos (Real.pi * (b : ℝ)) • ((-x : Metric.sphere (0 : E) 1) : E) +
                Real.sin (Real.pi * (b : ℝ)) • (v (-x) : E) := by
            dsimp only [q]; unfold slerpAntipodalOp
            rw [dite_eq_left hx_neg]
          rw [hlhs, hv_even x, hrhs, unitInterval_mobiP_val, hc0a1.1, hc0a1.2]
          dsimp only
          rw [show ((-x : Metric.sphere (0 : E) 1) : E) = -(x : E) from rfl, smul_neg]
          have hp_val : Real.pi * ((1 - (b : ℝ)) * 1 + (b : ℝ) * 0) =
              Real.pi - Real.pi * (b : ℝ) := by ring
          rw [hp_val, Real.cos_pi_sub, Real.sin_pi_sub, neg_smul]
        · by_cases hc1a0 : (c : ℝ) = 1 ∧ (a : ℝ) = 0
          · have hqa_pos : q x a y = x := by
              apply Subtype.ext; rw [hqa]; simp [hc1a0.2]
            have hqc_neg : q x c y = -x := by
              apply Subtype.ext; rw [hqc]; simp [hc1a0.1]
            have hp_eq : p a b c = b := by
              apply Subtype.ext; rw [unitInterval_mobiP_val, hc1a0.1, hc1a0.2]; ring
            rw [hqa_pos, hqc_neg, hneg, hp_eq]
          · have habs_lt : |(c : ℝ) - (a : ℝ)| < 1 := by
              rw [abs_lt]
              constructor
              · by_contra hle
                have ha1 : (a : ℝ) = 1 := le_antisymm a.2.2 (by linarith [c.2.1])
                have hc0 : (c : ℝ) = 0 := le_antisymm (by linarith [a.2.2]) c.2.1
                exact hc0a1 ⟨hc0, ha1⟩
              · by_contra hge
                have hc1 : (c : ℝ) = 1 := le_antisymm c.2.2 (by linarith [a.2.1])
                have ha0 : (a : ℝ) = 0 := le_antisymm (by linarith [c.2.2]) a.2.1
                exact hc1a0 ⟨hc1, ha0⟩
            have habs_pos : 0 < |(c : ℝ) - (a : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hca_eq)
            have hθ_q : Real.arccos ⟪(q x a y : E), (q x c y : E)⟫ =
                Real.pi * |(c : ℝ) - (a : ℝ)| := by
              rw [arccos_inner_slerpAntipodalOp, hΩ_pi]
            have hne_q : q x c y ≠ q x a y := by
              intro heq_q
              have h0 := (Metric.arccos_inner_eq_zero_iff (q x a y) (q x c y)).mpr heq_q.symm
              rw [hθ_q] at h0
              nlinarith [Real.pi_pos]
            have hneg_q : q x c y ≠ -(q x a y) := by
              intro heq_neg
              have hpi := (Metric.arccos_inner_eq_pi_iff (q x a y) (q x c y)).mpr
                (by rw [heq_neg, neg_neg])
              rw [hθ_q] at hpi
              nlinarith [Real.pi_pos]
            have hneg_q' : q x a y ≠ -(q x c y) := fun h ↦ hneg_q (by rw [h, neg_neg])
            apply Subtype.ext
            have hlhs : (q (q x a y) b (q x c y) : E) =
                (Real.sin ((1 - (b : ℝ)) * (Real.pi * |(c : ℝ) - (a : ℝ)|)) /
                    Real.sin (Real.pi * |(c : ℝ) - (a : ℝ)|)) • (q x a y : E) +
                  (Real.sin ((b : ℝ) * (Real.pi * |(c : ℝ) - (a : ℝ)|)) /
                    Real.sin (Real.pi * |(c : ℝ) - (a : ℝ)|)) • (q x c y : E) := by
              change (slerpAntipodalOp v hv_ortho (q x a y) b (q x c y) : E) = _
              rw [slerpAntipodalOp, dite_eq_right hneg_q,
                Metric.coe_slerp_of_ne_of_ne_neg (Ne.symm hne_q) hneg_q', hθ_q]
            set d := (c : ℝ) - (a : ℝ)
            have hsin_pid : Real.sin (Real.pi * d) ≠ 0 := by
              have hsin_abs : Real.sin (Real.pi * |d|) ≠ 0 :=
                (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos habs_pos)
                  (by nlinarith [Real.pi_pos])).ne'
              rcases le_total 0 d with hd | hd
              · rwa [abs_of_nonneg hd] at hsin_abs
              · rw [abs_of_nonpos hd, show Real.pi * -d = -(Real.pi * d) by ring,
                  Real.sin_neg, neg_ne_zero] at hsin_abs
                exact hsin_abs
            have hratio1 :
                Real.sin ((1 - (b : ℝ)) * (Real.pi * |d|)) / Real.sin (Real.pi * |d|) =
                  Real.sin (Real.pi * d * (1 - (b : ℝ))) / Real.sin (Real.pi * d) := by
              rcases le_total 0 d with hd | hd
              · rw [abs_of_nonneg hd]; ring_nf
              · rw [abs_of_nonpos hd,
                  show (1 - (b : ℝ)) * (Real.pi * -d) = -(Real.pi * d * (1 - (b : ℝ))) by ring,
                  show Real.pi * -d = -(Real.pi * d) by ring,
                  Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
            have hratio2 :
                Real.sin ((b : ℝ) * (Real.pi * |d|)) / Real.sin (Real.pi * |d|) =
                  Real.sin (Real.pi * d * (b : ℝ)) / Real.sin (Real.pi * d) := by
              rcases le_total 0 d with hd | hd
              · rw [abs_of_nonneg hd]; ring_nf
              · rw [abs_of_nonpos hd,
                  show (b : ℝ) * (Real.pi * -d) = -(Real.pi * d * (b : ℝ)) by ring,
                  show Real.pi * -d = -(Real.pi * d) by ring,
                  Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
            rw [hlhs, hratio1, hratio2, hqa, hqc, hrhs, unitInterval_mobiP_val]
            simp only [smul_add, smul_smul]
            rw [add_add_add_comm, ← add_smul, ← add_smul]
            have hx_c :
                (Real.sin (Real.pi * d * (1 - (b : ℝ))) / Real.sin (Real.pi * d)) *
                    Real.cos (Real.pi * (a : ℝ)) +
                  (Real.sin (Real.pi * d * (b : ℝ)) / Real.sin (Real.pi * d)) *
                    Real.cos (Real.pi * (c : ℝ)) =
                Real.cos (Real.pi * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) := by
              field_simp [hsin_pid]
              rw [show Real.pi * d * (1 - (b : ℝ)) = Real.pi * d - Real.pi * d * (b : ℝ) by ring,
                show Real.pi * (c : ℝ) = Real.pi * (a : ℝ) + Real.pi * d by dsimp [d]; ring,
                show Real.pi * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) =
                  Real.pi * (a : ℝ) + Real.pi * d * (b : ℝ) by dsimp [d]; ring,
                Real.sin_sub, Real.cos_add, Real.cos_add]
              ring_nf
            have hv_c :
                (Real.sin (Real.pi * d * (1 - (b : ℝ))) / Real.sin (Real.pi * d)) *
                    Real.sin (Real.pi * (a : ℝ)) +
                  (Real.sin (Real.pi * d * (b : ℝ)) / Real.sin (Real.pi * d)) *
                    Real.sin (Real.pi * (c : ℝ)) =
                Real.sin (Real.pi * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) := by
              field_simp [hsin_pid]
              rw [show Real.pi * d * (1 - (b : ℝ)) = Real.pi * d - Real.pi * d * (b : ℝ) by ring,
                show Real.pi * (c : ℝ) = Real.pi * (a : ℝ) + Real.pi * d by dsimp [d]; ring,
                show Real.pi * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) =
                  Real.pi * (a : ℝ) + Real.pi * d * (b : ℝ) by dsimp [d]; ring,
                Real.sin_sub, Real.sin_add, Real.sin_add]
              ring_nf
            rw [hx_c, hv_c]
    · have hxy : x ≠ -y := fun h ↦ hneg (by rw [h, neg_neg])
      have hΩ_lt : Real.arccos ⟪(x : E), (y : E)⟫ < Real.pi :=
        (Metric.arccos_inner_mem_Ico_of_ne_neg hxy).2
      have habs_le : |(c : ℝ) - (a : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [a.2.1, a.2.2, c.2.1, c.2.2],
          by linarith [a.2.1, a.2.2, c.2.1, c.2.2]⟩
      have hθ_q : Real.arccos ⟪(q x a y : E), (q x c y : E)⟫ =
          Real.arccos ⟪(x : E), (y : E)⟫ * |(c : ℝ) - (a : ℝ)| :=
        arccos_inner_slerpAntipodalOp v hv_ortho x y a c
      have hneg_q : q x c y ≠ -(q x a y) := by
        intro heq_neg
        have hpi := (Metric.arccos_inner_eq_pi_iff (q x a y) (q x c y)).mpr
          (by rw [heq_neg, neg_neg])
        rw [hθ_q] at hpi
        nlinarith [Real.arccos_nonneg ⟪(x : E), (y : E)⟫, abs_nonneg ((c : ℝ) - (a : ℝ))]
      have hqa_eq : q x a y = Metric.slerp x y (a : ℝ) := by
        dsimp only [q]; unfold slerpAntipodalOp; exact dite_eq_right hneg
      have hqc_eq : q x c y = Metric.slerp x y (c : ℝ) := by
        dsimp only [q]; unfold slerpAntipodalOp; exact dite_eq_right hneg
      have hrhs_eq : q x (p a b c) y = Metric.slerp x y ((p a b c : unitInterval) : ℝ) := by
        dsimp only [q]; unfold slerpAntipodalOp; exact dite_eq_right hneg
      have hlhs_eq : q (q x a y) b (q x c y) = Metric.slerp (q x a y) (q x c y) (b : ℝ) := by
        dsimp only [q]; unfold slerpAntipodalOp; exact dite_eq_right hneg_q
      rw [hlhs_eq, hrhs_eq, hqa_eq, hqc_eq]
      by_cases hxy_eq : y = x
      · subst hxy_eq; simp
      · by_cases hca_eq : (c : ℝ) = (a : ℝ)
        · have hc_a : c = a := Subtype.ext hca_eq
          have hp_a : p a b c = a := by
            apply Subtype.ext; rw [unitInterval_mobiP_val, hca_eq]; ring
          rw [hp_a, hc_a, Metric.slerp_self]
        · set Ω := Real.arccos ⟪(x : E), (y : E)⟫
          have hΩ_pos : 0 < Ω :=
            (Metric.arccos_inner_mem_Ico_of_ne_neg hxy).1.lt_of_ne'
              (mt (Metric.arccos_inner_eq_zero_iff x y).mp (Ne.symm hxy_eq))
          have hne_q' : Metric.slerp x y (a : ℝ) ≠ Metric.slerp x y (c : ℝ) := by
            intro heq'
            have h0 := (Metric.arccos_inner_eq_zero_iff (q x a y) (q x c y)).mpr
              (by rw [hqa_eq, hqc_eq, heq'])
            rw [hθ_q] at h0
            rcases mul_eq_zero.mp h0 with hΩ0 | habs0
            · linarith
            · exact hca_eq (sub_eq_zero.mp (abs_eq_zero.mp habs0))
          have hneg_q' : Metric.slerp x y (a : ℝ) ≠ -(Metric.slerp x y (c : ℝ)) := by
            rw [← hqa_eq, ← hqc_eq]
            exact fun h ↦ hneg_q (by rw [h, neg_neg])
          apply Subtype.ext
          have hθ_q' : Real.arccos ⟪(Metric.slerp x y (a : ℝ) : E),
              (Metric.slerp x y (c : ℝ) : E)⟫ = Ω * |(c : ℝ) - (a : ℝ)| := by
            rw [← hqa_eq, ← hqc_eq]; exact hθ_q
          rw [Metric.coe_slerp_of_ne_of_ne_neg hne_q' hneg_q', hθ_q',
            Metric.coe_slerp_of_ne_of_ne_neg (Ne.symm hxy_eq) hxy,
            Metric.coe_slerp_of_ne_of_ne_neg (Ne.symm hxy_eq) hxy,
            Metric.coe_slerp_of_ne_of_ne_neg (Ne.symm hxy_eq) hxy, unitInterval_mobiP_val]
          simp only [smul_add, smul_smul]
          rw [add_add_add_comm, ← add_smul, ← add_smul]
          set d := (c : ℝ) - (a : ℝ)
          have hsinΩ : Real.sin Ω ≠ 0 :=
            (Metric.sin_arccos_inner_pos_of_ne_of_ne_neg (Ne.symm hxy_eq) hxy).ne'
          have hsin_Ωd : Real.sin (Ω * d) ≠ 0 := by
            have hsin_abs : Real.sin (Ω * |d|) ≠ 0 :=
              (Real.sin_pos_of_pos_of_lt_pi (mul_pos hΩ_pos (abs_pos.mpr (sub_ne_zero.mpr hca_eq)))
                (by nlinarith [habs_le, hΩ_pos, hΩ_lt])).ne'
            rcases le_total 0 d with hd | hd
            · rwa [abs_of_nonneg hd] at hsin_abs
            · rw [abs_of_nonpos hd, show Ω * -d = -(Ω * d) by ring,
                Real.sin_neg, neg_ne_zero] at hsin_abs
              exact hsin_abs
          have hr1 : Real.sin ((1 - (b : ℝ)) * (Ω * |d|)) / Real.sin (Ω * |d|) =
              Real.sin (Ω * d * (1 - (b : ℝ))) / Real.sin (Ω * d) := by
            rcases le_total 0 d with hd | hd
            · rw [abs_of_nonneg hd]; ring_nf
            · rw [abs_of_nonpos hd,
                show (1 - (b : ℝ)) * (Ω * -d) = -(Ω * d * (1 - (b : ℝ))) by ring,
                show Ω * -d = -(Ω * d) by ring, Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
          have hr2 : Real.sin ((b : ℝ) * (Ω * |d|)) / Real.sin (Ω * |d|) =
              Real.sin (Ω * d * (b : ℝ)) / Real.sin (Ω * d) := by
            rcases le_total 0 d with hd | hd
            · rw [abs_of_nonneg hd]; ring_nf
            · rw [abs_of_nonpos hd,
                show (b : ℝ) * (Ω * -d) = -(Ω * d * (b : ℝ)) by ring,
                show Ω * -d = -(Ω * d) by ring, Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
          rw [hr1, hr2]
          have hx_c :
              (Real.sin (Ω * d * (1 - (b : ℝ))) / Real.sin (Ω * d)) *
                  (Real.sin ((1 - (a : ℝ)) * Ω) / Real.sin Ω) +
                (Real.sin (Ω * d * (b : ℝ)) / Real.sin (Ω * d)) *
                  (Real.sin ((1 - (c : ℝ)) * Ω) / Real.sin Ω) =
              Real.sin ((1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) * Ω) / Real.sin Ω := by
            field_simp [hsin_Ωd, hsinΩ]
            rw [show Ω * d * (1 - (b : ℝ)) = Ω * d - Ω * d * (b : ℝ) by ring,
              show Ω * (1 - (c : ℝ)) = Ω * (1 - (a : ℝ)) - Ω * d by dsimp [d]; ring,
              show Ω * (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) =
                Ω * (1 - (a : ℝ)) - Ω * d * (b : ℝ) by dsimp [d]; ring,
              Real.sin_sub, Real.sin_sub, Real.sin_sub]
            ring_nf
          have hy_c :
              (Real.sin (Ω * d * (1 - (b : ℝ))) / Real.sin (Ω * d)) *
                  (Real.sin ((a : ℝ) * Ω) / Real.sin Ω) +
                (Real.sin (Ω * d * (b : ℝ)) / Real.sin (Ω * d)) *
                  (Real.sin ((c : ℝ) * Ω) / Real.sin Ω) =
              Real.sin (((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) * Ω) / Real.sin Ω := by
            field_simp [hsin_Ωd, hsinΩ]
            rw [show Ω * d * (1 - (b : ℝ)) = Ω * d - Ω * d * (b : ℝ) by ring,
              show Ω * (c : ℝ) = Ω * (a : ℝ) + Ω * d by dsimp [d]; ring,
              show Ω * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) =
                Ω * (a : ℝ) + Ω * d * (b : ℝ) by dsimp [d]; ring,
              Real.sin_sub, Real.sin_add, Real.sin_add]
            ring
          rw [hx_c, hy_c]

end PropositionSlerp2

section SphereExamples

lemma circle_norm_sq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
  have h1 : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
    rw [norm_eq_of_mem_sphere x]
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa [Fin.sum_univ_two] using h1

/-- Example 1 on `S¹` (Section 7, L1192): `v(cos θ, sin θ) = (-sin θ, cos θ)` for `θ ∈ [0, π)`
and `(sin θ, -cos θ)` for `θ ∈ [π, 2π)`. -/
noncomputable def circleAntipodalDir
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  let upper : Prop := 0 < (x : EuclideanSpace ℝ (Fin 2)) 1 ∨
    ((x : EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧ 0 < (x : EuclideanSpace ℝ (Fin 2)) 0)
  @dite _ upper (Classical.propDecidable _)
    (fun _ ↦ ⟨!₂[-(x : EuclideanSpace ℝ (Fin 2)) 1, (x : EuclideanSpace ℝ (Fin 2)) 0], by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      linarith [circle_norm_sq x]⟩)
    (fun _ ↦ ⟨!₂[(x : EuclideanSpace ℝ (Fin 2)) 1, -(x : EuclideanSpace ℝ (Fin 2)) 0], by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      linarith [circle_norm_sq x]⟩)

theorem circleAntipodalDir_even (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleAntipodalDir (-x) = circleAntipodalDir x := by
  have hsq := circle_norm_sq x
  have hupper_iff :
      (0 < (-(x : EuclideanSpace ℝ (Fin 2))) 1 ∨
        ((-(x : EuclideanSpace ℝ (Fin 2))) 1 = 0 ∧
          0 < (-(x : EuclideanSpace ℝ (Fin 2))) 0)) ↔
      ¬ (0 < (x : EuclideanSpace ℝ (Fin 2)) 1 ∨
        ((x : EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧
          0 < (x : EuclideanSpace ℝ (Fin 2)) 0)) := by
    simp only [PiLp.neg_apply, Left.neg_pos_iff, neg_eq_zero]
    constructor
    · rintro (h1 | ⟨h1, h0⟩) (h1' | ⟨h1', h0'⟩) <;> linarith
    · intro hnot
      rcases lt_trichotomy ((x : EuclideanSpace ℝ (Fin 2)) 1) 0 with h1_neg | h1_zero | h1_pos
      · exact Or.inl h1_neg
      · rcases lt_trichotomy ((x : EuclideanSpace ℝ (Fin 2)) 0) 0 with h0_neg | h0_zero | h0_pos
        · exact Or.inr ⟨h1_zero, h0_neg⟩
        · exfalso; rw [h0_zero, h1_zero] at hsq; norm_num at hsq
        · exact False.elim (hnot (Or.inr ⟨h1_zero, h0_pos⟩))
      · exact False.elim (hnot (Or.inl h1_pos))
  by_cases hpos : 0 < (x : EuclideanSpace ℝ (Fin 2)) 1 ∨
      ((x : EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧ 0 < (x : EuclideanSpace ℝ (Fin 2)) 0)
  · have hneg : ¬ (0 < ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        EuclideanSpace ℝ (Fin 2)) 1 ∨
        (((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
          EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧
          0 < ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
            EuclideanSpace ℝ (Fin 2)) 0)) :=
      mt hupper_iff.mp (not_not.mpr hpos)
    apply Subtype.ext
    ext i
    unfold circleAntipodalDir
    dsimp only
    rw [dite_eq_right hneg, dite_eq_left hpos]
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  · have hneg : 0 < ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        EuclideanSpace ℝ (Fin 2)) 1 ∨
        (((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
          EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧
          0 < ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
            EuclideanSpace ℝ (Fin 2)) 0) :=
      hupper_iff.mpr hpos
    apply Subtype.ext
    ext i
    unfold circleAntipodalDir
    dsimp only
    rw [dite_eq_left hneg, dite_eq_right hpos]
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

theorem circleAntipodalDir_ortho (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 2)), (circleAntipodalDir x : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
  dsimp [circleAntipodalDir]
  split_ifs <;>
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Example 1 on `S¹` (`mobiSpaceCircleAntipodal`): `S¹` as a `unitInterval`-mobi space
(Section 7, L1192). -/
@[instance_reducible]
noncomputable def mobiSpaceCircleAntipodal :
    MobiSpace unitInterval (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  mobiSpaceSphereAntipodal circleAntipodalDir circleAntipodalDir_even circleAntipodalDir_ortho

lemma sphereTwo_norm_sq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by
    rw [norm_eq_of_mem_sphere x]
  rw [EuclideanSpace.norm_sq_eq] at h1
  simpa [Fin.sum_univ_three] using h1

/-- Example 2 on `S²` (Section 7, L1201): routes non-polar antipodal pairs through the north pole
and routes the poles `(0, 0, ±1)` through `(1, 0, 0)`. -/
noncomputable def sphereTwoNorthPoleDir
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let isPole : Prop := (x : EuclideanSpace ℝ (Fin 3)) 2 = 1 ∨ (x : EuclideanSpace ℝ (Fin 3)) 2 = -1
  @dite _ isPole (Classical.propDecidable _)
    (fun _ ↦ ⟨!₂[1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]⟩)
    (fun hnp ↦
      let r := Real.sqrt (1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2)
      ⟨!₂[-(x : EuclideanSpace ℝ (Fin 3)) 0 * (x : EuclideanSpace ℝ (Fin 3)) 2 / r,
          -(x : EuclideanSpace ℝ (Fin 3)) 1 * (x : EuclideanSpace ℝ (Fin 3)) 2 / r, r], by
        have hsq := sphereTwo_norm_sq x
        have hpos : 0 < 1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
          have hne1 : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun h ↦ hnp (Or.inl h)
          have hne_neg1 : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 := fun h ↦ hnp (Or.inr h)
          have hne_sq : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 ≠ 1 := by
            intro h2
            rcases sq_eq_one_iff.mp h2 with h | h
            · exact hne1 h
            · exact hne_neg1 h
          have hle_sq : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 ≤ 1 := by
            nlinarith [hsq, sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0),
              sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)]
          exact lt_of_le_of_ne (sub_nonneg.mpr hle_sq)
            (Ne.symm (sub_ne_zero.mpr (Ne.symm hne_sq)))
        have hr_sq : r ^ 2 = 1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := Real.sq_sqrt hpos.le
        have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have hxy : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
            r ^ 2 := by linarith
        field_simp [hr_ne]
        linear_combination (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 * hxy + r ^ 2 * hr_sq⟩)

theorem sphereTwoNorthPoleDir_even (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereTwoNorthPoleDir (-x) = sphereTwoNorthPoleDir x := by
  have hpole_iff :
      ((-(x : EuclideanSpace ℝ (Fin 3))) 2 = 1 ∨ (-(x : EuclideanSpace ℝ (Fin 3))) 2 = -1) ↔
      ((x : EuclideanSpace ℝ (Fin 3)) 2 = 1 ∨ (x : EuclideanSpace ℝ (Fin 3)) 2 = -1) := by
    simp only [PiLp.neg_apply]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  by_cases hpole : (x : EuclideanSpace ℝ (Fin 3)) 2 = 1 ∨ (x : EuclideanSpace ℝ (Fin 3)) 2 = -1
  · have hpole_neg : ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) 2 = 1 ∨
        ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) 2 = -1 :=
      hpole_iff.mpr hpole
    unfold sphereTwoNorthPoleDir
    dsimp only
    rw [dite_eq_left hpole_neg, dite_eq_left hpole]
  · have hpole_neg : ¬ (((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) 2 = 1 ∨
        ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)) 2 = -1) :=
      mt hpole_iff.mp hpole
    apply Subtype.ext
    ext i
    unfold sphereTwoNorthPoleDir
    dsimp only
    rw [dite_eq_right hpole_neg, dite_eq_right hpole]
    dsimp only
    rw [show ((-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)) = -(x : EuclideanSpace ℝ (Fin 3)) from rfl]
    simp only [PiLp.neg_apply, neg_sq]
    fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]

theorem sphereTwoNorthPoleDir_ortho (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 3)), (sphereTwoNorthPoleDir x : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
  have hsq := sphereTwo_norm_sq x
  dsimp [sphereTwoNorthPoleDir]
  split_ifs with hnp
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hxy0 : (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
      rcases hnp with h | h <;> rw [h] at hsq <;>
        nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)]
    linarith
  · have hpos : 0 < 1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
      have hne1 : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun h ↦ hnp (Or.inl h)
      have hne_neg1 : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 := fun h ↦ hnp (Or.inr h)
      have hne_sq : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 ≠ 1 := by
        intro h2
        rcases sq_eq_one_iff.mp h2 with h | h
        · exact hne1 h
        · exact hne_neg1 h
      have hle_sq : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 ≤ 1 := by
        nlinarith [hsq, sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0),
          sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)]
      exact lt_of_le_of_ne (sub_nonneg.mpr hle_sq)
        (Ne.symm (sub_ne_zero.mpr (Ne.symm hne_sq)))
    have hr_sq : Real.sqrt (1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2) ^ 2 =
        1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := Real.sq_sqrt hpos.le
    have hr_ne : Real.sqrt (1 - (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hr_ne]
    linear_combination -(x : EuclideanSpace ℝ (Fin 3)) 2 * hsq +
      (x : EuclideanSpace ℝ (Fin 3)) 2 * hr_sq

/-- Example 2 on `S²` (`mobiSpaceSphereTwoNorthPole`): `S²` as a `unitInterval`-mobi space
(Section 7, L1201). -/
@[instance_reducible]
noncomputable def mobiSpaceSphereTwoNorthPole :
    MobiSpace unitInterval (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  mobiSpaceSphereAntipodal sphereTwoNorthPoleDir sphereTwoNorthPoleDir_even
    sphereTwoNorthPoleDir_ortho

/-- North pole `(0, 0, 1) ∈ S²`. -/
noncomputable def northPoleTwo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]⟩

/-- Literal spherical-coordinate Example 3 on `S²` (`main.tex` L1209–1223), which assigns
`(\theta, \varphi) = (0, 0)` at the north pole `(0, 0, 1)` (giving `(0, 1, 0)`) and
`(\theta, \varphi) = (0, \pi)` at the south pole `(0, 0, -1)` (giving `(0, -1, 0)`). -/
noncomputable def sphereTwoEquatorialDirPaper
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let r := Real.sqrt ((x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)
  let upper : Prop := 0 < (x : EuclideanSpace ℝ (Fin 3)) 2 ∨
    ((x : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧
      (0 < (x : EuclideanSpace ℝ (Fin 3)) 1 ∨
        ((x : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ 0 < (x : EuclideanSpace ℝ (Fin 3)) 0)))
  @dite _ (r = 0) (Classical.propDecidable _)
    (fun _ ↦
      @dite _ (0 < (x : EuclideanSpace ℝ (Fin 3)) 2) (Classical.propDecidable _)
        (fun _ ↦ ⟨!₂[0, 1, 0], by
          rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three]⟩)
        (fun _ ↦ ⟨!₂[0, -1, 0], by
          rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three]⟩))
    (fun hr0 ↦
      @dite _ upper (Classical.propDecidable _)
        (fun _ ↦
          ⟨!₂[-(x : EuclideanSpace ℝ (Fin 3)) 1 / r,
            (x : EuclideanSpace ℝ (Fin 3)) 0 / r, 0], by
          have hr_sq : r ^ 2 = (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
              (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := Real.sq_sqrt (by positivity)
          rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
          field_simp [hr0]
          linarith⟩)
        (fun _ ↦
          ⟨!₂[(x : EuclideanSpace ℝ (Fin 3)) 1 / r,
            -(x : EuclideanSpace ℝ (Fin 3)) 0 / r, 0], by
          have hr_sq : r ^ 2 = (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
              (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := Real.sq_sqrt (by positivity)
          rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
          field_simp [hr0]
          linarith⟩))

lemma sphereTwoEquatorialDirPaper_ortho
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 3)),
      (sphereTwoEquatorialDirPaper x : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
  dsimp [sphereTwoEquatorialDirPaper]
  split_ifs with hr0
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hx1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      have hsq0 : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
          (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).mp hr0
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
    linarith
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hx1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      have hsq0 : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
          (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).mp hr0
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
    linarith
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Pole-value parity counterexample (Section 7, Example 3, `main.tex` L1209–1223): the literal
spherical-coordinate definition `sphereTwoEquatorialDirPaper` fails `v(-x) = v(x)` at the poles
`(0, 0, ±1)`. -/
theorem not_even_sphereTwoEquatorialDirPaper :
    ¬ ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      sphereTwoEquatorialDirPaper (-x) = sphereTwoEquatorialDirPaper x := by
  intro heven
  have h := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
    (z : EuclideanSpace ℝ (Fin 3)) 1) (heven northPoleTwo)
  dsimp [sphereTwoEquatorialDirPaper, northPoleTwo] at h
  norm_num at h

/-- Pole-value `(X5)` counterexample (Section 7, Example 3, `main.tex` L1209–1223):
`slerpAntipodalOp` with `sphereTwoEquatorialDirPaper` violates axiom `(X5)` (`space_homo`) at
`(northPoleTwo, 1, 1/2, 0, -northPoleTwo)`. -/
theorem not_space_homo_sphereTwoEquatorialDirPaper :
    ¬ ∀ (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (a b c : unitInterval),
      slerpAntipodalOp sphereTwoEquatorialDirPaper sphereTwoEquatorialDirPaper_ortho
        (slerpAntipodalOp sphereTwoEquatorialDirPaper sphereTwoEquatorialDirPaper_ortho x a y)
        b
        (slerpAntipodalOp sphereTwoEquatorialDirPaper sphereTwoEquatorialDirPaper_ortho x c y) =
      slerpAntipodalOp sphereTwoEquatorialDirPaper sphereTwoEquatorialDirPaper_ortho
        x (p a b c) y := by
  intro hhomo
  have h := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
    (z : EuclideanSpace ℝ (Fin 3)) 1)
    (hhomo northPoleTwo (-northPoleTwo) one half zero)
  have hq1 : slerpAntipodalOp sphereTwoEquatorialDirPaper sphereTwoEquatorialDirPaper_ortho
      northPoleTwo one (-northPoleTwo) = -northPoleTwo := by
    apply Subtype.ext
    unfold slerpAntipodalOp
    rw [dite_eq_left rfl]
    change Real.cos (Real.pi * (1 : ℝ)) • (northPoleTwo : EuclideanSpace ℝ (Fin 3)) +
      Real.sin (Real.pi * (1 : ℝ)) •
        (sphereTwoEquatorialDirPaper northPoleTwo : EuclideanSpace ℝ (Fin 3)) =
      -(northPoleTwo : EuclideanSpace ℝ (Fin 3))
    simp
  have hq0 : slerpAntipodalOp sphereTwoEquatorialDirPaper sphereTwoEquatorialDirPaper_ortho
      northPoleTwo zero (-northPoleTwo) = northPoleTwo := by
    apply Subtype.ext
    unfold slerpAntipodalOp
    rw [dite_eq_left rfl]
    change Real.cos (Real.pi * (0 : ℝ)) • (northPoleTwo : EuclideanSpace ℝ (Fin 3)) +
      Real.sin (Real.pi * (0 : ℝ)) •
        (sphereTwoEquatorialDirPaper northPoleTwo : EuclideanSpace ℝ (Fin 3)) =
      (northPoleTwo : EuclideanSpace ℝ (Fin 3))
    simp
  have hp10 : p (one : unitInterval) half zero = half := by
    apply Subtype.ext
    change (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 0 = 1 / 2
    ring
  rw [hq1, hq0, hp10] at h
  unfold slerpAntipodalOp at h
  rw [dite_eq_left (neg_neg northPoleTwo).symm, dite_eq_left rfl] at h
  dsimp [sphereTwoEquatorialDirPaper, northPoleTwo, half] at h
  norm_num [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring] at h

/-- Pole-repaired Example 3 on `S²` (Section 7, L1209–1223): maps both poles `(0, 0, ±1)` to
`(0, 1, 0)` and rotates the horizontal meridian angle `θ` by `±π/2` according to hemisphere. -/
noncomputable def sphereTwoEquatorialDir
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let r := Real.sqrt ((x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)
  let upper : Prop := 0 < (x : EuclideanSpace ℝ (Fin 3)) 2 ∨
    ((x : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧
      (0 < (x : EuclideanSpace ℝ (Fin 3)) 1 ∨
        ((x : EuclideanSpace ℝ (Fin 3)) 1 = 0 ∧ 0 < (x : EuclideanSpace ℝ (Fin 3)) 0)))
  @dite _ (r = 0) (Classical.propDecidable _)
    (fun _ ↦ ⟨!₂[0, 1, 0], by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]⟩)
    (fun hr0 ↦
      @dite _ upper (Classical.propDecidable _)
        (fun _ ↦
          ⟨!₂[-(x : EuclideanSpace ℝ (Fin 3)) 1 / r,
            (x : EuclideanSpace ℝ (Fin 3)) 0 / r, 0], by
          have hr_sq : r ^ 2 = (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
              (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := Real.sq_sqrt (by positivity)
          rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
          field_simp [hr0]
          linarith⟩)
        (fun _ ↦
          ⟨!₂[(x : EuclideanSpace ℝ (Fin 3)) 1 / r,
            -(x : EuclideanSpace ℝ (Fin 3)) 0 / r, 0], by
          have hr_sq : r ^ 2 = (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
              (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := Real.sq_sqrt (by positivity)
          rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
          field_simp [hr0]
          linarith⟩))

theorem sphereTwoEquatorialDir_even (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereTwoEquatorialDir (-x) = sphereTwoEquatorialDir x := by
  apply Subtype.ext
  ext i
  dsimp [sphereTwoEquatorialDir]
  simp only [neg_sq]
  split_ifs with hr0 hneg hpos
  · rfl
  · exfalso
    rcases hneg with h2 | ⟨h2, h1 | ⟨h1, h0⟩⟩
    · rcases hpos with h2' | ⟨h2', _⟩ <;> linarith
    · rcases hpos with h2' | ⟨_, h1' | ⟨h1', _⟩⟩ <;> linarith
    · rcases hpos with h2' | ⟨_, h1' | ⟨_, h0'⟩⟩ <;> linarith
  · fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
  · fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
  · exfalso
    rename_i hpos'
    have hx01_ne : (x : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 ∨
        (x : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hr0
      simp [hboth.1, hboth.2]
    have hnot2 : ¬ (0 < (x : EuclideanSpace ℝ (Fin 3)) 2) := fun h ↦ hpos' (Or.inl h)
    have hnot2' : ¬ (0 < -(x : EuclideanSpace ℝ (Fin 3)) 2) := fun h ↦ hneg (Or.inl h)
    have hx2 : (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by linarith
    have hnot1 : ¬ (0 < (x : EuclideanSpace ℝ (Fin 3)) 1) :=
      fun h ↦ hpos' (Or.inr ⟨hx2, Or.inl h⟩)
    have hnot1' : ¬ (0 < -(x : EuclideanSpace ℝ (Fin 3)) 1) :=
      fun h ↦ hneg (Or.inr ⟨by simp [hx2], Or.inl h⟩)
    have hx1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by linarith
    have hx0_ne : (x : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 := hx01_ne.resolve_right (not_not.mpr hx1)
    rcases lt_or_gt_of_ne hx0_ne with hlt | hgt
    · exact hneg (Or.inr ⟨by simp [hx2], Or.inr ⟨by simp [hx1], neg_pos.mpr hlt⟩⟩)
    · exact hpos' (Or.inr ⟨hx2, Or.inr ⟨hx1, hgt⟩⟩)

theorem sphereTwoEquatorialDir_ortho (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 3)),
      (sphereTwoEquatorialDir x : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
  dsimp [sphereTwoEquatorialDir]
  split_ifs with hr0
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hx1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      have hsq0 : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
          (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by positivity)).mp hr0
      nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0)]
    linarith
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Pole-repaired Example 3 on `S²` (`mobiSpaceSphereTwoEquatorial`): `S²` as a
`unitInterval`-mobi space (Section 7, L1209). -/
@[instance_reducible]
noncomputable def mobiSpaceSphereTwoEquatorial :
    MobiSpace unitInterval (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  mobiSpaceSphereAntipodal sphereTwoEquatorialDir sphereTwoEquatorialDir_even
    sphereTwoEquatorialDir_ortho

end SphereExamples

end Papers.arxiv_2102_02692

end
