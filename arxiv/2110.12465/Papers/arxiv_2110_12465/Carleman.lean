module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Floridia, H. Takase, M. Yamamoto, "A
   Carleman estimate and an energy method for a first-order symmetric hyperbolic system",
   arXiv:2110.12465, https://arxiv.org/abs/2110.12465, DOI: https://doi.org/10.3934/ipi.2022016.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12465.CarlemanParam

/-!
# Carleman Estimate for First-Order Symmetric Hyperbolic Systems (Theorem 1 and Remark)

Establishes the sharp repaired Carleman estimate `(1.5)` (`carleman_estimate_homogeneous` for
`P = 0`, `carleman_estimate` for general `P ∈ L^∞(Q)`), together with the alternative Step III
multiplier choice `B = A - γ E_N` for large `γ > 0` from the Remark (`carleman_estimate_remark`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

section MainCarlemanTheorems

private theorem weighted_cyl_integral_nonneg {d N : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T s : ℝ) (φ : SpaceTime d → ℝ)
    (g : SpaceTime d → EuclideanSpace ℝ (Fin N)) :
    0 ≤ ∫ z in cylOpenSet Ω T, ‖g z‖ ^ 2 * Real.exp (2 * s * φ z) :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

private theorem weighted_pos_lat_integral_nonneg {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (T s : ℝ) (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (φ : SpaceTime d → ℝ) (u : H1Cyl hΩ.isOpen T N) :
    0 ≤ ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
      ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- Homogeneous Carleman estimate (`P = 0`) with sharp positive constant `c > 0` on `s²`. -/
theorem carleman_estimate_homogeneous {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    {δ : ℝ} (hCond : CarlemanWeightCond Ω T H φ δ) :
    ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < s₀ ∧
      ∀ s : ℝ, s₀ ≤ s →
        ∀ u : H1Cyl hΩ.isOpen T N,
        ∀ F : SpaceTime d → EuclideanSpace ℝ (Fin N),
          MemLp F 2 (volume.restrict (cylOpenSet Ω T)) →
          SatisfiesSystem hΩ.isOpen T H 0 F u →
          s * (∫ x in Ω,
              ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
                h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0))) +
            c * s ^ 2 * (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
            s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
              |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
                h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1))
                ∂latMeasure Ω T ≤
          C * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
            C * s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
              ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1))
                ∂latMeasure Ω T +
            s * (∫ x in Ω,
              ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
                h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T))) := by
  obtain ⟨KA, hKA_nn, hKA⟩ := exists_opNorm_bound_of_carlemanMatrix hΩ hH hφ
  have hδ : 0 < δ := ((carlemanWeightCond_def _ _ _ _ _).mp hCond).1
  let μ : ℝ := min 1 (δ / (KA ^ 2 + 1))
  have hμ_pos : 0 < μ := lt_min one_pos (div_pos hδ (by positivity))
  have hμ_le : μ ≤ δ / (KA ^ 2 + 1) := min_le_right _ _
  have hgap : 0 < 2 * (1 : ℝ) * μ * δ - μ ^ 2 * KA ^ 2 := by
    have h1 : μ * KA ^ 2 ≤ μ * (KA ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hμ_pos.le
    have h2 : μ * (KA ^ 2 + 1) ≤ δ := (le_div_iff₀ (by positivity : 0 < KA ^ 2 + 1)).mp hμ_le
    nlinarith [mul_pos hμ_pos hδ]
  obtain ⟨c₀, C₀, s₀_t, hc₀, hC₀, hs₀_t, hparam⟩ := carleman_homogeneous_param hΩ hT hH hSymm hφ
    hKA_nn hCond hKA one_pos hμ_pos hgap
  let c : ℝ := c₀ / μ
  let C : ℝ := max C₀ (C₀ * μ)
  let s₀ : ℝ := s₀_t * μ
  refine ⟨c, C, s₀, div_pos hc₀ hμ_pos, lt_max_iff.mpr (Or.inl hC₀), mul_pos hs₀_t hμ_pos,
    fun s hs u F hF hsys => ?_⟩
  have hs_div : s₀_t ≤ s / μ := (le_div_iff₀ hμ_pos).mpr hs
  have hp := hparam (s / μ) hs_div u F hF hsys
  have hmul_eq : ∀ a : ℝ, 2 * (s / μ) * μ * a = 2 * s * a := fun a => by
    field_simp [hμ_pos.ne']
  simp_rw [hmul_eq] at hp
  have hscaled := mul_le_mul_of_nonneg_left hp hμ_pos.le
  have hc_term : μ * (c₀ * (s / μ) ^ 2) = c * s ^ 2 := by
    dsimp only [c]
    field_simp [hμ_pos.ne']
  have hs_term : μ * (s / μ * 1) = s := by field_simp [hμ_pos.ne']
  have hC1_le : μ * C₀ ≤ C := by rw [mul_comm]; exact le_max_right _ _
  have hC2_le : μ * (C₀ * (s / μ) * 1) ≤ C * s := by
    have h1 : μ * (C₀ * (s / μ) * 1) = C₀ * s := by field_simp [hμ_pos.ne']
    rw [h1]
    have hs_nn : 0 ≤ s := (mul_pos hs₀_t hμ_pos).le.trans hs
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs_nn
  have hF_nn := weighted_cyl_integral_nonneg Ω T s φ F
  have hpos_nn := weighted_pos_lat_integral_nonneg hΩ T s H φ u
  have hrew_L : μ * (c₀ * (s / μ) ^ 2 *
        (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
      s / μ * 1 * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
          |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
            h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
      s / μ * 1 * (∫ x in Ω,
        ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
          h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0)))) =
      s * (∫ x in Ω,
          ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
            h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0))) +
        c * s ^ 2 * (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
        s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
            p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
            |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
              h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T := by
    calc
      _ = μ * (c₀ * (s / μ) ^ 2) *
            (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
          (μ * (s / μ * 1)) * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
              |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
                h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
          (μ * (s / μ * 1)) * (∫ x in Ω,
            ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
              h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0))) := by ring
      _ = _ := by rw [hc_term, hs_term]; ring
  have hrew_R : μ * (C₀ * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
      C₀ * (s / μ) * 1 * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
          ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
      s / μ * 1 * (∫ x in Ω,
        ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
          h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T)))) ≤
      C * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
        C * s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
            p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
            ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
        s * (∫ x in Ω,
          ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
            h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T))) := by
    have ha := mul_le_mul_of_nonneg_right hC1_le hF_nn
    have hb := mul_le_mul_of_nonneg_right hC2_le hpos_nn
    calc
      _ = (μ * C₀) * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
          (μ * (C₀ * (s / μ) * 1)) * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
              ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
          (μ * (s / μ * 1)) * (∫ x in Ω,
            ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
              h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T))) := by ring
      _ ≤ _ := by rw [hs_term]; linarith only [ha, hb]
  linarith only [hscaled, hrew_L, hrew_R]

/-- Remark (`main.tex:684–695`): Step III also works without rescaling `φ` (`μ = 1`) by choosing
`B = A - γ E_N` for sufficiently large `γ > 0`. -/
theorem carleman_estimate_remark {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    {δ : ℝ} (hCond : CarlemanWeightCond Ω T H φ δ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, γ₀ ≤ γ →
      ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < s₀ ∧
        ∀ s : ℝ, s₀ ≤ s →
          ∀ u : H1Cyl hΩ.isOpen T N,
          ∀ F : SpaceTime d → EuclideanSpace ℝ (Fin N),
            MemLp F 2 (volume.restrict (cylOpenSet Ω T)) →
            SatisfiesSystem hΩ.isOpen T H 0 F u →
            s * (∫ x in Ω,
                ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
                  h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0))) +
              c * s ^ 2 * (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
              s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
                p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
                |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
                  h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1))
                  ∂latMeasure Ω T ≤
            C * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
              C * s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
                p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
                ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1))
                  ∂latMeasure Ω T +
              s * (∫ x in Ω,
                ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
                  h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T))) := by
  obtain ⟨KA, hKA_nn, hKA⟩ := exists_opNorm_bound_of_carlemanMatrix hΩ hH hφ
  have hδ : 0 < δ := ((carlemanWeightCond_def _ _ _ _ _).mp hCond).1
  refine ⟨(KA ^ 2 + 1) / (2 * δ), by positivity, fun γ hγ => ?_⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hgap : 0 < 2 * γ * (1 : ℝ) * δ - (1 : ℝ) ^ 2 * KA ^ 2 := by
    have hmul : (KA ^ 2 + 1) ≤ 2 * γ * δ := by
      have := mul_le_mul_of_nonneg_right hγ (by positivity : 0 ≤ 2 * δ)
      calc
        KA ^ 2 + 1 = (KA ^ 2 + 1) / (2 * δ) * (2 * δ) := by field_simp [hδ.ne']
        _ ≤ γ * (2 * δ) := this
        _ = 2 * γ * δ := by ring
    nlinarith
  obtain ⟨c₀, C₀, s₀, hc₀, hC₀, hs₀, hparam⟩ := carleman_homogeneous_param hΩ hT hH hSymm hφ
    hKA_nn hCond hKA hγ_pos one_pos hgap
  refine ⟨c₀ / γ, max (C₀ / γ) C₀, s₀, div_pos hc₀ hγ_pos,
    lt_max_iff.mpr (Or.inr hC₀), hs₀, fun s hs u F hF hsys => ?_⟩
  have hp := hparam s hs u F hF hsys
  simp only [mul_one] at hp
  have hdiv := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hγ_pos.le)
  have hc_term : γ⁻¹ * (c₀ * s ^ 2) = c₀ / γ * s ^ 2 := by ring
  have hs_term : γ⁻¹ * (s * γ) = s := by field_simp [hγ_pos.ne']
  have hF_nn := weighted_cyl_integral_nonneg Ω T s φ F
  have hpos_nn := weighted_pos_lat_integral_nonneg hΩ T s H φ u
  have hs_nn : 0 ≤ s := hs₀.le.trans hs
  have hC1 : γ⁻¹ * C₀ ≤ max (C₀ / γ) C₀ := by rw [← div_eq_inv_mul]; exact le_max_left _ _
  have hC2 : γ⁻¹ * (C₀ * s * γ) ≤ max (C₀ / γ) C₀ * s := by
    have h1 : γ⁻¹ * (C₀ * s * γ) = C₀ * s := by field_simp [hγ_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs_nn
  have hrew_L : γ⁻¹ * (c₀ * s ^ 2 *
        (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
      s * γ * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
          |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
            h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
      s * γ * (∫ x in Ω,
        ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
          h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0)))) =
      s * (∫ x in Ω,
          ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
            h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0))) +
        (c₀ / γ) * s ^ 2 *
          (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
        s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
            p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
            |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
              h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T := by
    calc
      _ = (γ⁻¹ * (c₀ * s ^ 2)) *
            (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
          (γ⁻¹ * (s * γ)) * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
              |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
                h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
          (γ⁻¹ * (s * γ)) * (∫ x in Ω,
            ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
              h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0))) := by ring
      _ = _ := by rw [hc_term, hs_term]; ring
  have hrew_R : γ⁻¹ * (C₀ * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
      C₀ * s * γ * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
          ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
      s * γ * (∫ x in Ω,
        ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
          h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T)))) ≤
      max (C₀ / γ) C₀ * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
        max (C₀ / γ) C₀ * s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
            p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
            ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
        s * (∫ x in Ω,
          ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
            h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T))) := by
    have ha := mul_le_mul_of_nonneg_right hC1 hF_nn
    have hb := mul_le_mul_of_nonneg_right hC2 hpos_nn
    calc
      _ = (γ⁻¹ * C₀) * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
          (γ⁻¹ * (C₀ * s * γ)) * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
              ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T +
          (γ⁻¹ * (s * γ)) * (∫ x in Ω,
            ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
              h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T))) := by ring
      _ ≤ _ := by rw [hs_term]; linarith only [ha, hb]
  linarith only [hdiv, hrew_L, hrew_R]

/-- Theorem 1 (`main.tex:265–294`, sharp repaired `(1.5)`): Carleman estimate for a general
first-order symmetric hyperbolic system `Lu = ∑ H^k ∂_k u + Pu = F` with `P ∈ L^∞(Q)`. -/
theorem carleman_estimate {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    {P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsLInfMatrixOn (cylOpenSet Ω T) P)
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    {δ : ℝ} (hCond : CarlemanWeightCond Ω T H φ δ) :
    ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < s₀ ∧
      ∀ s : ℝ, s₀ ≤ s →
        ∀ u : H1Cyl hΩ.isOpen T N,
        ∀ F : SpaceTime d → EuclideanSpace ℝ (Fin N),
          MemLp F 2 (volume.restrict (cylOpenSet Ω T)) →
          SatisfiesSystem hΩ.isOpen T H P F u →
          s * (∫ x in Ω,
              ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
                h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * φ (mkST x 0))) +
            c * s ^ 2 * (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) +
            s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
              |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
                h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * φ (mkST p.2 p.1))
                ∂latMeasure Ω T ≤
          C * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
            C * s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
              ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1))
                ∂latMeasure Ω T +
            s * (∫ x in Ω,
              ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
                h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * φ (mkST x T))) := by
  obtain ⟨c₀, C₀, s₁, hc₀, hC₀, hs₁, hhom⟩ :=
    carleman_estimate_homogeneous hΩ hT hH hSymm hφ hCond
  obtain ⟨KP, hKP_nn, hKP⟩ := exists_opNorm_bound_of_isLInfMatrix hP
  let c : ℝ := c₀ / 2
  let C : ℝ := 2 * C₀
  let s₀ : ℝ := max s₁ (max 1 (4 * C₀ * KP ^ 2 / c₀))
  refine ⟨c, C, s₀, by positivity, by positivity, lt_of_lt_of_le hs₁ (le_max_left _ _),
    fun s hs u F hF hsys => ?_⟩
  have hs1 : s₁ ≤ s := (le_max_left _ _).trans hs
  have hs_one : 1 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs_abs : 4 * C₀ * KP ^ 2 / c₀ ≤ s :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  let F₀ : SpaceTime d → EuclideanSpace ℝ (Fin N) :=
    fun z => F z - (P z).toEuclideanLin (h1ValVec u z)
  have hPu_mem : MemLp (fun z => (P z).toEuclideanLin (h1ValVec u z)) 2
      (volume.restrict (cylOpenSet Ω T)) :=
    memLp_matrixMul _ (fun i j => aestronglyMeasurable_isLInfMatrix_cylOpenSet hP i j) hKP
      (h1ValVec_memLp u)
  have hF₀_mem : MemLp F₀ 2 (volume.restrict (cylOpenSet Ω T)) := hF.sub hPu_mem
  have hsys₀ : SatisfiesSystem hΩ.isOpen T H 0 F₀ u := by
    rw [satisfiesSystem_iff]
    filter_upwards [(satisfiesSystem_iff hΩ.isOpen T H P F u).mp hsys] with z hz
    simp only [hyperbolicOp_def, Pi.zero_apply, zero_toEuclideanLin, add_zero] at hz ⊢
    dsimp only [F₀]
    rw [← hz]
    abel
  have hcar := hhom s hs1 u F₀ hF₀_mem hsys₀
  have hF_int : Integrable (fun z => ‖F z‖ ^ 2 * Real.exp (2 * s * φ z))
      (volume.restrict (cylOpenSet Ω T)) :=
    integrable_exp_weight_norm_sq hΩ s hφ hF
  have hu_int : Integrable (fun z => ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z))
      (volume.restrict (cylOpenSet Ω T)) :=
    integrable_exp_weight_norm_sq hΩ s hφ (h1ValVec_memLp u)
  have hF₀_int : Integrable (fun z => ‖F₀ z‖ ^ 2 * Real.exp (2 * s * φ z))
      (volume.restrict (cylOpenSet Ω T)) :=
    integrable_exp_weight_norm_sq hΩ s hφ hF₀_mem
  have hF₀_le : (∫ z in cylOpenSet Ω T, ‖F₀ z‖ ^ 2 * Real.exp (2 * s * φ z)) ≤
      2 * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
        2 * KP ^ 2 * (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) := by
    have hpt : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
        ‖F₀ z‖ ^ 2 * Real.exp (2 * s * φ z) ≤
          2 * (‖F z‖ ^ 2 * Real.exp (2 * s * φ z)) +
            2 * KP ^ 2 * (‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * φ z)) := by
      filter_upwards [hKP] with z hz
      have htri : ‖F₀ z‖ ≤ ‖F z‖ + KP * ‖h1ValVec u z‖ := by
        dsimp only [F₀]
        calc
          ‖F z - (P z).toEuclideanLin (h1ValVec u z)‖
            ≤ ‖F z‖ + ‖(P z).toEuclideanLin (h1ValVec u z)‖ := norm_sub_le _ _
          _ ≤ ‖F z‖ + KP * ‖h1ValVec u z‖ := add_le_add le_rfl (hz (h1ValVec u z))
      have hsq : ‖F₀ z‖ ^ 2 ≤ 2 * ‖F z‖ ^ 2 + 2 * KP ^ 2 * ‖h1ValVec u z‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖F z‖ - KP * ‖h1ValVec u z‖)]
      have hexp : 0 ≤ Real.exp (2 * s * φ z) := (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_right hsq hexp]
    have hmono := integral_mono_ae hF₀_int
      ((hF_int.const_mul 2).add (hu_int.const_mul (2 * KP ^ 2))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hF_int.const_mul 2) (hu_int.const_mul (2 * KP ^ 2)),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hu_nn := weighted_cyl_integral_nonneg Ω T s φ (h1ValVec u)
  have hpos_nn := weighted_pos_lat_integral_nonneg hΩ T s H φ u
  have habs : 2 * C₀ * KP ^ 2 ≤ c * s ^ 2 := by
    have h1 : 4 * C₀ * KP ^ 2 ≤ c₀ * s := by
      have hdiv := (div_le_iff₀ hc₀).mp hs_abs
      linarith only [hdiv]
    have h2 : c₀ * s ≤ c₀ * s ^ 2 := by
      have hs_le : s ≤ s ^ 2 := by nlinarith only [hs_one]
      exact mul_le_mul_of_nonneg_left hs_le hc₀.le
    dsimp only [c]
    linarith only [h1, h2]
  have habs_int := mul_le_mul_of_nonneg_right habs hu_nn
  have hbd_le : C₀ * s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
      ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T ≤
      C * s * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
      ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * φ (mkST p.2 p.1)) ∂latMeasure Ω T := by
    have hs_nn : 0 ≤ s := zero_le_one.trans hs_one
    have hC0C : C₀ * s ≤ C * s := by dsimp only [C]; nlinarith only [hC₀, hs_nn]
    exact mul_le_mul_of_nonneg_right hC0C hpos_nn
  have hC0F := mul_le_mul_of_nonneg_left hF₀_le hC₀.le
  rw [mul_add, ← mul_assoc, ← mul_assoc] at hC0F
  dsimp only [c, C] at *
  linarith only [hcar, hC0F, habs_int, hbd_le]

end MainCarlemanTheorems

end Papers.arxiv_2110_12465
