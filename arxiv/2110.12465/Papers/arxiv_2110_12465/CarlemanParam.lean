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

public import Papers.arxiv_2110_12465.SpaceIBP

/-!
# Parameterized Carleman Estimate (Steps I–III with `(γ, μ)`)

Implements Steps I–III of Section 2 of Floridia–Takase–Yamamoto (`arXiv:2110.12465`) in a single
parameterized theorem `carleman_homogeneous_param` with multiplier `B = A_ψ - γ E_N` and scaled
weight `ψ = μ φ`, supporting both the main scaling (`γ = 1`, small `μ`) in Theorem 1 and the
unscaled large-`γ` choice (`μ = 1`, large `γ`) in the Remark (`main.tex:684–695`). Also provides
`integrable_exp_weight_norm_sq` for `L^∞` absorption.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

section CarlemanHelpers

private theorem isC1OnClosure_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (μ : ℝ) {φ : E → ℝ} (hφ : IsC1OnClosure S φ) :
    IsC1OnClosure S (fun z => μ * φ z) := by
  obtain ⟨W, hW, hSW, hcd⟩ := (isC1OnClosure_iff S φ).mp hφ
  rw [isC1OnClosure_iff]
  exact ⟨W, hW, hSW, contDiffOn_const.mul hcd⟩

private theorem stDeriv_const_mul {d : ℕ} {S : Set (SpaceTime d)} (μ : ℝ)
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure S φ) {z : SpaceTime d} (hz : z ∈ closure S)
    (k : Fin (d + 1)) :
    stDeriv k (fun w => μ * φ w) z = μ * stDeriv k φ z := by
  obtain ⟨W, hW, hSW, hcd⟩ := (isC1OnClosure_iff S φ).mp hφ
  have hdiff : DifferentiableAt ℝ φ z :=
    (hcd.differentiableOn one_ne_zero z (hSW hz)).differentiableAt (hW.mem_nhds (hSW hz))
  have hmul : HasFDerivAt (fun w => μ * φ w) (μ • fderiv ℝ φ z) z :=
    hdiff.hasFDerivAt.const_mul μ
  rw [stDeriv_def, hmul.fderiv, stDeriv_def]
  simp only [smul_apply, smul_eq_mul]

private theorem pointwise_carleman_alg {N : ℕ} (s γ ε : ℝ) (hε : ε ≠ 0)
    (D v A : EuclideanSpace ℝ (Fin N)) :
    -(2 * s * γ) * ⟪D, v⟫_ℝ + s ^ 2 * (2 * γ * ⟪A, v⟫_ℝ - ‖A‖ ^ 2) ≤
      (1 + 1 / ε ^ 2) * ‖D - s • A‖ ^ 2 + s ^ 2 * ε ^ 2 * ‖A - γ • v‖ ^ 2 := by
  set Pw := D - s • A
  set B := A - γ • v
  have hsq1 : 0 ≤ ‖(1 / ε) • Pw - (s * ε) • B‖ ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ‖D‖ ^ 2 := sq_nonneg _
  have hnorm1 : ‖(1 / ε) • Pw - (s * ε) • B‖ ^ 2 =
      (1 / ε ^ 2) * ‖Pw‖ ^ 2 - 2 * s * ⟪Pw, B⟫_ℝ + s ^ 2 * ε ^ 2 * ‖B‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    have hinv : (1 / ε) ^ 2 = 1 / ε ^ 2 := by ring
    have hcross : (1 / ε) * (s * ε) = s := by field_simp [hε]
    rw [hinv, ← mul_assoc (1 / ε) (s * ε), hcross]
    ring
  have hnormPw : ‖Pw‖ ^ 2 = ‖D‖ ^ 2 - 2 * s * ⟪D, A⟫_ℝ + s ^ 2 * ‖A‖ ^ 2 := by
    rw [show Pw = D - s • A from rfl, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_smul_right]
    ring
  have hcross : 2 * s * ⟪Pw, B⟫_ℝ =
      2 * s * ⟪D, A⟫_ℝ - 2 * s * γ * ⟪D, v⟫_ℝ - 2 * s ^ 2 * ‖A‖ ^ 2 +
        2 * s ^ 2 * γ * ⟪A, v⟫_ℝ := by
    simp only [Pw, B, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  linarith

private theorem exp_two_mul_sq (a : ℝ) : (Real.exp a) ^ 2 = Real.exp (2 * a) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem inner_matrix_smul_both {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    ⟪M.toEuclideanLin (c • v), c • v⟫_ℝ = c ^ 2 * ⟪M.toEuclideanLin v, v⟫_ℝ := by
  rw [map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- Weighted `L²(Q)` integrability of `‖g‖² e^{2sψ}` for `g ∈ L²(Q)` and `ψ ∈ C¹(closure Q)`. -/
theorem integrable_exp_weight_norm_sq {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (s : ℝ) {ψ : SpaceTime d → ℝ} (hψ : IsC1OnClosure (cylOpenSet Ω T) ψ)
    {g : SpaceTime d → EuclideanSpace ℝ (Fin N)}
    (hg : MemLp g 2 (volume.restrict (cylOpenSet Ω T))) :
    Integrable (fun z => ‖g z‖ ^ 2 * Real.exp (2 * s * ψ z))
      (volume.restrict (cylOpenSet Ω T)) := by
  obtain ⟨M₀, _, _, _, hψ_bd, _⟩ := isC1OnClosure_bounds hΩ.isBounded T hψ
  have hQ_meas : MeasurableSet (cylOpenSet Ω T) := (isOpen_cylOpenSet hΩ.isOpen T).measurableSet
  have hcont : ContinuousOn (fun z => Real.exp (2 * s * ψ z)) (cylOpenSet Ω T) :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul
      (isC1OnClosure_continuousOn hψ)).mono subset_closure)
  have hm : AEStronglyMeasurable (fun z => ‖g z‖ ^ 2 * Real.exp (2 * s * ψ z))
      (volume.restrict (cylOpenSet Ω T)) :=
    (hg.aestronglyMeasurable.norm.pow 2).mul (hcont.aestronglyMeasurable hQ_meas)
  refine ((hg.integrable_norm_pow two_ne_zero).const_mul
    (Real.exp (2 * |s| * M₀))).mono' hm ?_
  filter_upwards [ae_restrict_mem hQ_meas] with z hz
  have hexp_le : Real.exp (2 * s * ψ z) ≤ Real.exp (2 * |s| * M₀) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 2 * s * ψ z ≤ |2 * s * ψ z| := le_abs_self _
    have h2 : |2 * s * ψ z| = 2 * |s| * |ψ z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    rw [h2] at h1
    exact h1.trans (by gcongr; exact hψ_bd z (subset_closure hz))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)

end CarlemanHelpers

section ParameterizedCarleman

private theorem carlemanMatrix_const_mul {d N : ℕ} {S : Set (SpaceTime d)}
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (μ : ℝ) {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure S φ)
    {z : SpaceTime d} (hz : z ∈ closure S) :
    carlemanMatrix H (fun w => μ * φ w) z = μ • carlemanMatrix H φ z := by
  simp only [carlemanMatrix_def]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [stDeriv_const_mul μ hφ hz k, smul_smul]

private theorem pointwise_carleman_step3 {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    {δ KA : ℝ} (hCond : CarlemanWeightCond Ω T H φ δ)
    (hKA : ∀ z ∈ closure (cylOpenSet Ω T), ∀ v : EuclideanSpace ℝ (Fin N),
      ‖(carlemanMatrix H φ z).toEuclideanLin v‖ ≤ KA * ‖v‖)
    {s γ μ ε c₁ Dden : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hε : ε ≠ 0)
    (hDden : Dden = 2 * μ ^ 2 * KA ^ 2 + 2 * γ ^ 2)
    (hc₁ : c₁ = (2 * γ * μ * δ - μ ^ 2 * KA ^ 2) - ε ^ 2 * Dden)
    {z : SpaceTime d} (hz : z ∈ cylOpenSet Ω T) (D v : EuclideanSpace ℝ (Fin N)) :
    -(2 * s * γ) * ⟪D, v⟫_ℝ + s ^ 2 * c₁ * ‖v‖ ^ 2 ≤
      (1 + 1 / ε ^ 2) *
        ‖D - s • (carlemanMatrix H (fun w => μ * φ w) z).toEuclideanLin v‖ ^ 2 := by
  have hz_cl := subset_closure hz
  let A : EuclideanSpace ℝ (Fin N) := (carlemanMatrix H (fun w => μ * φ w) z).toEuclideanLin v
  have halg := pointwise_carleman_alg s γ ε hε D v A
  have hA_low : μ * δ * ‖v‖ ^ 2 ≤ ⟪A, v⟫_ℝ := by
    dsimp only [A]
    rw [carlemanMatrix_const_mul H μ hφ hz_cl, smul_toEuclideanLin, real_inner_smul_left]
    have hd := ((carlemanWeightCond_def _ _ _ _ _).mp hCond).2 z hz v
    calc
      μ * δ * ‖v‖ ^ 2 = μ * (δ * ‖v‖ ^ 2) := by ring
      _ ≤ μ * ⟪(carlemanMatrix H φ z).toEuclideanLin v, v⟫_ℝ :=
          mul_le_mul_of_nonneg_left hd hμ.le
  have hA_up : ‖A‖ ^ 2 ≤ μ ^ 2 * KA ^ 2 * ‖v‖ ^ 2 := by
    dsimp only [A]
    rw [carlemanMatrix_const_mul H μ hφ hz_cl, smul_toEuclideanLin, norm_smul,
      Real.norm_eq_abs, abs_of_pos hμ]
    have hsq := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hKA z hz_cl v) hμ.le) 2
    calc
      (μ * ‖(carlemanMatrix H φ z).toEuclideanLin v‖) ^ 2
        ≤ (μ * (KA * ‖v‖)) ^ 2 := hsq
      _ = μ ^ 2 * KA ^ 2 * ‖v‖ ^ 2 := by ring
  have hB_up : ‖A - γ • v‖ ^ 2 ≤ Dden * ‖v‖ ^ 2 := by
    have htri : ‖A - γ • v‖ ≤ ‖A‖ + γ * ‖v‖ := by
      calc
        ‖A - γ • v‖ ≤ ‖A‖ + ‖γ • v‖ := norm_sub_le _ _
        _ = ‖A‖ + γ * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
    have hsq : ‖A - γ • v‖ ^ 2 ≤ (‖A‖ + γ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖A‖ + γ * ‖v‖) ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * γ ^ 2 * ‖v‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖A‖ - γ * ‖v‖)]
    calc
      ‖A - γ • v‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * γ ^ 2 * ‖v‖ ^ 2 := hsq.trans h2
      _ ≤ 2 * (μ ^ 2 * KA ^ 2 * ‖v‖ ^ 2) + 2 * γ ^ 2 * ‖v‖ ^ 2 := by gcongr
      _ = Dden * ‖v‖ ^ 2 := by rw [hDden]; ring
  have hquad : c₁ * ‖v‖ ^ 2 ≤ 2 * γ * ⟪A, v⟫_ℝ - ‖A‖ ^ 2 - ε ^ 2 * ‖A - γ • v‖ ^ 2 := by
    have h1 : 2 * γ * (μ * δ * ‖v‖ ^ 2) ≤ 2 * γ * ⟪A, v⟫_ℝ :=
      mul_le_mul_of_nonneg_left hA_low (by positivity)
    have h2 : ε ^ 2 * ‖A - γ • v‖ ^ 2 ≤ ε ^ 2 * (Dden * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hB_up (sq_nonneg ε)
    have h3 : c₁ * ‖v‖ ^ 2 =
        2 * γ * (μ * δ * ‖v‖ ^ 2) - μ ^ 2 * KA ^ 2 * ‖v‖ ^ 2 - ε ^ 2 * (Dden * ‖v‖ ^ 2) := by
      rw [hc₁]; ring
    linarith only [h1, h2, h3, hA_up]
  have hsquad := mul_le_mul_of_nonneg_left hquad (sq_nonneg s)
  have hrew1 : s ^ 2 * c₁ * ‖v‖ ^ 2 = s ^ 2 * (c₁ * ‖v‖ ^ 2) := by ring
  linarith only [halg, hsquad, hrew1]

private theorem lat_split_bound {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    {KB : ℝ} (hKB : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d) ∂latMeasure Ω T,
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(bdryMatrix Ω H p.2 p.1).toEuclideanLin v‖ ≤ KB * ‖v‖)
    (w : H1Cyl hΩ.isOpen T N) :
    ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
        |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
          h1LatTrace hΩ T w p⟫_ℝ| ∂latMeasure Ω T -
      KB * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
        ‖h1LatTrace hΩ T w p‖ ^ 2 ∂latMeasure Ω T ≤
      - ∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
        h1LatTrace hΩ T w p⟫_ℝ ∂latMeasure Ω T := by
  let S_neg : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1}
  let S_pos : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p : ℝ × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1}
  have hS_neg_meas : MeasurableSet S_neg := measurableSet_nonposBoundary_prod hΩ T hH
  have hS_pos_meas : MeasurableSet S_pos := by
    have heq : S_pos = (Ioo 0 T ×ˢ frontier Ω) \ S_neg := by
      ext ⟨t, x⟩
      simp only [S_pos, S_neg, mem_ofPred_eq, Set.mem_sdiff, mem_prod]
      tauto
    rw [heq]
    exact (measurableSet_Ioo.prod isClosed_frontier.measurableSet).diff hS_neg_meas
  have hS_disj : Disjoint S_neg S_pos := by
    rw [Set.disjoint_left]
    intro p h1 h2
    exact h2.2.2 h1.2
  have hBm : ∀ i j, AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      bdryMatrix Ω H p.2 p.1 i j) (latMeasure Ω T) := fun i j =>
    aestronglyMeasurable_bdryMatrix hΩ hT hH i j
  have hlat_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
        h1LatTrace hΩ T w p⟫_ℝ) (latMeasure Ω T) :=
    integrable_inner_bounded_matrix _ hBm hKB (h1LatTrace_memLp hΩ T w)
      (h1LatTrace_memLp hΩ T w)
  have hlat_split : ∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
        h1LatTrace hΩ T w p⟫_ℝ ∂latMeasure Ω T =
      (∫ p in S_neg, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
        h1LatTrace hΩ T w p⟫_ℝ ∂latMeasure Ω T) +
      (∫ p in S_pos, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
        h1LatTrace hΩ T w p⟫_ℝ ∂latMeasure Ω T) := by
    have hunion : S_neg ∪ S_pos = Ioo 0 T ×ˢ frontier Ω := by
      ext ⟨t, x⟩
      simp only [S_neg, S_pos, mem_union, mem_ofPred_eq, mem_prod, Set.mem_sdiff]
      refine ⟨?_, fun ⟨ht, hx⟩ => ?_⟩
      · rintro (⟨ht, hx⟩ | ⟨ht, hx, _⟩)
        · exact ⟨ht, nonposBoundary_subset_frontier Ω H t hx⟩
        · exact ⟨ht, hx⟩
      · by_cases h : x ∈ nonposBoundary Ω H t
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr ⟨ht, hx, h⟩
    have hfull : ∫ p in S_neg ∪ S_pos,
        ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
          h1LatTrace hΩ T w p⟫_ℝ ∂latMeasure Ω T =
        ∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
          h1LatTrace hΩ T w p⟫_ℝ ∂latMeasure Ω T := by
      rw [hunion, Measure.restrict_eq_self_of_ae_mem (ae_latMeasure_Ioo_prod_frontier hΩ T)]
    rw [← hfull]
    exact setIntegral_union hS_disj hS_pos_meas hlat_int.integrableOn hlat_int.integrableOn
  have hS_neg_eq : - ∫ p in S_neg,
        ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
          h1LatTrace hΩ T w p⟫_ℝ ∂latMeasure Ω T =
      ∫ p in S_neg, |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
        h1LatTrace hΩ T w p⟫_ℝ| ∂latMeasure Ω T := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hS_neg_meas fun p hp => ?_
    have hnp := (mem_nonposBoundary_iff.mp hp.2).2 (h1LatTrace hΩ T w p)
    rw [abs_of_nonpos hnp]
  have hS_pos_le : ∫ p in S_pos,
        ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
          h1LatTrace hΩ T w p⟫_ℝ ∂latMeasure Ω T ≤
      KB * ∫ p in S_pos, ‖h1LatTrace hΩ T w p‖ ^ 2 ∂latMeasure Ω T := by
    rw [← integral_const_mul]
    have hdom : IntegrableOn (fun p => KB * ‖h1LatTrace hΩ T w p‖ ^ 2) S_pos (latMeasure Ω T) :=
      (((h1LatTrace_memLp hΩ T w).integrable_norm_pow two_ne_zero).const_mul KB).integrableOn
    refine integral_mono_ae hlat_int.integrableOn hdom ?_
    filter_upwards [ae_restrict_of_ae hKB] with p hp
    have hcs : ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
        h1LatTrace hΩ T w p⟫_ℝ ≤
        |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
          h1LatTrace hΩ T w p⟫_ℝ| := le_abs_self _
    have hcs2 := abs_real_inner_le_norm
      ((bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p)) (h1LatTrace hΩ T w p)
    have h1 := mul_le_mul_of_nonneg_right (hp (h1LatTrace hΩ T w p))
      (norm_nonneg (h1LatTrace hΩ T w p))
    have h3 : ‖(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p)‖ *
        ‖h1LatTrace hΩ T w p‖ ≤ KB * ‖h1LatTrace hΩ T w p‖ ^ 2 := by
      simpa only [mul_assoc, sq] using h1
    exact hcs.trans (hcs2.trans h3)
  linarith only [hlat_split, hS_neg_eq, hS_pos_le]

private theorem deriv_sum_bound {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    {Kd : ℝ} (hKd : ∀ k j : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T),
      ∀ v : EuclideanSpace ℝ (Fin N),
        ‖(stMatrixDeriv j (H k) z).toEuclideanLin v‖ ≤ Kd * ‖v‖)
    (w : H1Cyl hΩ.isOpen T N) :
    - ∑ k : Fin (d + 1), (∫ z in cylOpenSet Ω T,
        ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ) ≤
      ((d : ℝ) + 1) * Kd * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) := by
  have hQ_meas : MeasurableSet (cylOpenSet Ω T) := (isOpen_cylOpenSet hΩ.isOpen T).measurableSet
  have hw_sq_int : Integrable (fun z => ‖h1ValVec w z‖ ^ 2)
      (volume.restrict (cylOpenSet Ω T)) := by
    simpa using (h1ValVec_memLp w).integrable_norm_pow two_ne_zero
  have hterm_le : ∀ k : Fin (d + 1),
      - (∫ z in cylOpenSet Ω T,
        ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ) ≤
      Kd * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) := by
    intro k
    have hk_m : ∀ i j, AEStronglyMeasurable (fun z => stMatrixDeriv k (H k) z i j)
        (volume.restrict (cylOpenSet Ω T)) := fun i j =>
      aestronglyMeasurable_deriv_isC1Matrix_cylOpenSet hΩ (hH k) k i j
    have hk_bd : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
        ∀ v : EuclideanSpace ℝ (Fin N),
          ‖(stMatrixDeriv k (H k) z).toEuclideanLin v‖ ≤ Kd * ‖v‖ := by
      filter_upwards [ae_restrict_mem hQ_meas] with z hz v
      exact hKd k k z (subset_closure hz) v
    have hk_int : Integrable (fun z =>
        ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ)
        (volume.restrict (cylOpenSet Ω T)) :=
      integrable_inner_bounded_matrix _ hk_m hk_bd (h1ValVec_memLp w) (h1ValVec_memLp w)
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono_ae hk_int.neg (hw_sq_int.const_mul _) ?_
    filter_upwards [hk_bd] with z hz
    have hcs : -⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ ≤
        |⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ| :=
      neg_le_abs _
    have hcs2 := abs_real_inner_le_norm
      ((stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z)) (h1ValVec w z)
    have h1 := mul_le_mul_of_nonneg_right (hz (h1ValVec w z)) (norm_nonneg (h1ValVec w z))
    have h3 : ‖(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z)‖ * ‖h1ValVec w z‖ ≤
        Kd * ‖h1ValVec w z‖ ^ 2 := by
      simpa only [mul_assoc, sq] using h1
    exact hcs.trans (hcs2.trans h3)
  calc
    - ∑ k : Fin (d + 1), (∫ z in cylOpenSet Ω T,
        ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ)
      = ∑ k : Fin (d + 1), (- ∫ z in cylOpenSet Ω T,
          ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ) := by
          rw [← Finset.sum_neg_distrib]
    _ ≤ ∑ _k : Fin (d + 1), Kd * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => hterm_le k
    _ = ((d : ℝ) + 1) * Kd * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) := by
        simp; ring

/-- Parameterized homogeneous Carleman estimate `(2.8)` for `P = 0` using weight `ψ = μ φ` and
Step III multiplier `B = A_ψ - γ E_N` whenever `2 γ μ δ - μ² KA² > 0`. -/
theorem carleman_homogeneous_param {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    {φ : SpaceTime d → ℝ} (hφ : IsC1OnClosure (cylOpenSet Ω T) φ)
    {δ KA : ℝ} (_ : 0 ≤ KA) (hCond : CarlemanWeightCond Ω T H φ δ)
    (hKA : ∀ z ∈ closure (cylOpenSet Ω T), ∀ v : EuclideanSpace ℝ (Fin N),
      ‖(carlemanMatrix H φ z).toEuclideanLin v‖ ≤ KA * ‖v‖)
    {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (hgap : 0 < 2 * γ * μ * δ - μ ^ 2 * KA ^ 2) :
    ∃ c₀ C₀ s₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < s₀ ∧
      ∀ s : ℝ, s₀ ≤ s →
        ∀ u : H1Cyl hΩ.isOpen T N,
        ∀ F : SpaceTime d → EuclideanSpace ℝ (Fin N),
          MemLp F 2 (volume.restrict (cylOpenSet Ω T)) →
          SatisfiesSystem hΩ.isOpen T H 0 F u →
          c₀ * s ^ 2 *
              (∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * μ * φ z)) +
            s * γ * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1},
              |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
                h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * μ * φ (mkST p.2 p.1))
                ∂latMeasure Ω T +
            s * γ * (∫ x in Ω,
              ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
                h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * μ * φ (mkST x 0))) ≤
          C₀ * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * μ * φ z)) +
            C₀ * s * γ * ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1},
              ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * μ * φ (mkST p.2 p.1))
                ∂latMeasure Ω T +
            s * γ * (∫ x in Ω,
              ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
                h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * μ * φ (mkST x T))) := by
  let Δ : ℝ := 2 * γ * μ * δ - μ ^ 2 * KA ^ 2
  let Dden : ℝ := 2 * μ ^ 2 * KA ^ 2 + 2 * γ ^ 2
  have hDden_pos : 0 < Dden := by positivity
  let ε : ℝ := Real.sqrt (Δ / (2 * Dden))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hgap (by positivity))
  have hε_sq : ε ^ 2 = Δ / (2 * Dden) := Real.sq_sqrt (div_nonneg hgap.le (by positivity))
  let c₁ : ℝ := Δ / 2
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_eq : c₁ = (2 * γ * μ * δ - μ ^ 2 * KA ^ 2) - ε ^ 2 * Dden := by
    rw [hε_sq]
    field_simp [hDden_pos.ne']
    dsimp only [Δ]
    ring
  obtain ⟨Kd, _, hKd⟩ := exists_deriv_opNorm_bound_of_isC1Matrix_family hΩ hH
  obtain ⟨KB, _, hKB⟩ := exists_opNorm_bound_of_bdryMatrix hΩ hT hH
  let C₁ : ℝ := γ * ((d : ℝ) + 1) * Kd
  let c₀ : ℝ := c₁ / 2
  let C₀ : ℝ := max (1 + 1 / ε ^ 2) KB
  let s₀ : ℝ := max 1 (2 * C₁ / c₁)
  refine ⟨c₀, C₀, s₀, by positivity, by positivity, by positivity, fun s hs u F hF hsys => ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs_ge : 2 * C₁ / c₁ ≤ s := le_trans (le_max_right _ _) hs
  let ψ : SpaceTime d → ℝ := fun z => μ * φ z
  have hψ : IsC1OnClosure (cylOpenSet Ω T) ψ := isC1OnClosure_const_mul μ hφ
  let χ : SpaceTime d → ℝ := fun z => Real.exp (s * ψ z)
  have hχ : IsC1OnClosure (cylOpenSet Ω T) χ := isC1OnClosure_exp_mul s hψ
  let w : H1Cyl hΩ.isOpen T N := h1CylMulC1 hΩ hχ u
  let A_ψ : SpaceTime d → Matrix (Fin N) (Fin N) ℝ := carlemanMatrix H ψ
  have hQ_meas : MeasurableSet (cylOpenSet Ω T) := (isOpen_cylOpenSet hΩ.isOpen T).measurableSet
  have hw_val_ae : h1ValVec w =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => χ z • h1ValVec u z :=
    h1ValVec_h1CylMulC1_ae hΩ hχ u
  have hw_par_ae : ∀ k : Fin (d + 1), h1PartialVec w k =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => χ z • h1PartialVec u k z + (s * stDeriv k ψ z) • h1ValVec w z := by
    intro k
    filter_upwards [h1PartialVec_h1CylMulC1_ae hΩ hχ u k, hw_val_ae,
      ae_restrict_mem hQ_meas] with z hz1 hz2 hzq
    rw [hz1, stDeriv_exp_mul s hψ (subset_closure hzq) k, hz2, smul_smul]
  have hw_par_all : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T), ∀ k : Fin (d + 1),
      h1PartialVec w k z = χ z • h1PartialVec u k z + (s * stDeriv k ψ z) • h1ValVec w z :=
    eventually_all.mpr hw_par_ae
  have hsys' : (fun z => ∑ k : Fin (d + 1), (H k z).toEuclideanLin (h1PartialVec u k z)) =ᵐ[
      volume.restrict (cylOpenSet Ω T)] F := by
    filter_upwards [(satisfiesSystem_iff hΩ.isOpen T H 0 F u).mp hsys] with z hz
    simpa [hyperbolicOp_def, zero_toEuclideanLin] using hz
  let Dfun : SpaceTime d → EuclideanSpace ℝ (Fin N) := fun z =>
    ∑ k : Fin (d + 1), (H k z).toEuclideanLin (h1PartialVec w k z)
  let Afun : SpaceTime d → EuclideanSpace ℝ (Fin N) := fun z =>
    (A_ψ z).toEuclideanLin (h1ValVec w z)
  have hPw_eq : (fun z => Dfun z - s • Afun z) =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => χ z • F z := by
    filter_upwards [hw_par_all, hsys'] with z hpk hF_eq
    have hsum : Dfun z =
        χ z • (∑ k : Fin (d + 1), (H k z).toEuclideanLin (h1PartialVec u k z)) +
          s • Afun z := by
      dsimp only [Dfun, Afun, A_ψ]
      simp_rw [hpk, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      congr 1
      rw [carlemanMatrix_def, sum_toEuclideanLin, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_toEuclideanLin, smul_smul]
    rw [hsum, hF_eq]
    abel
  have hpt_ae : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
      -(2 * s * γ) * ⟪Dfun z, h1ValVec w z⟫_ℝ + s ^ 2 * c₁ * ‖h1ValVec w z‖ ^ 2 ≤
        (1 + 1 / ε ^ 2) * ‖Dfun z - s • Afun z‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hQ_meas] with z hz
    exact pointwise_carleman_step3 hφ hCond hKA hγ hμ hε_pos.ne' rfl hc₁_eq hz
      (Dfun z) (h1ValVec w z)
  obtain ⟨KH, _, hKH⟩ := exists_opNorm_bound_of_isC1Matrix_family hΩ hH
  have hKH_ae : ∀ k : Fin (d + 1), ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(H k z).toEuclideanLin v‖ ≤ KH * ‖v‖ := fun k => by
    filter_upwards [ae_restrict_mem hQ_meas] with z hz v
    exact hKH k z (subset_closure hz) v
  have hHm : ∀ k : Fin (d + 1), ∀ i j, AEStronglyMeasurable (fun z => H k z i j)
      (volume.restrict (cylOpenSet Ω T)) := fun k i j =>
    aestronglyMeasurable_isC1Matrix_cylOpenSet hΩ (hH k) i j
  have hD_int : ∀ k : Fin (d + 1), Integrable
      (fun z => ⟪(H k z).toEuclideanLin (h1PartialVec w k z), h1ValVec w z⟫_ℝ)
      (volume.restrict (cylOpenSet Ω T)) := fun k =>
    integrable_inner_bounded_matrix _ (hHm k) (hKH_ae k) (h1PartialVec_memLp w k) (h1ValVec_memLp w)
  have hD_sum_int : Integrable (fun z => ⟪Dfun z, h1ValVec w z⟫_ℝ)
      (volume.restrict (cylOpenSet Ω T)) := by
    have heq : (fun z => ⟪Dfun z, h1ValVec w z⟫_ℝ) =
        fun z => ∑ k : Fin (d + 1),
          ⟪(H k z).toEuclideanLin (h1PartialVec w k z), h1ValVec w z⟫_ℝ := by
      funext z; dsimp only [Dfun]; rw [sum_inner]
    rw [heq]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hD_int k
  have hw_sq_int : Integrable (fun z => ‖h1ValVec w z‖ ^ 2)
      (volume.restrict (cylOpenSet Ω T)) := by
    simpa using (h1ValVec_memLp w).integrable_norm_pow two_ne_zero
  have hPw_int : Integrable (fun z => ‖Dfun z - s • Afun z‖ ^ 2)
      (volume.restrict (cylOpenSet Ω T)) := by
    obtain ⟨Mχ, _, _, _, hχ_bd, _⟩ := isC1OnClosure_bounds hΩ.isBounded T hχ
    have hχF_mem : MemLp (fun z => χ z • F z) 2 (volume.restrict (cylOpenSet Ω T)) := by
      have hχ_cont : ContinuousOn χ (cylOpenSet Ω T) :=
        (isC1OnClosure_continuousOn hχ).mono subset_closure
      refine ((hF.norm.const_mul Mχ).mono'
        ((hχ_cont.aestronglyMeasurable hQ_meas).smul hF.aestronglyMeasurable) ?_)
      filter_upwards [ae_restrict_mem hQ_meas] with z hz
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hχ_bd z (subset_closure hz)) (norm_nonneg _)
    have hχF_sq : Integrable (fun z => ‖χ z • F z‖ ^ 2) (volume.restrict (cylOpenSet Ω T)) := by
      simpa using hχF_mem.integrable_norm_pow two_ne_zero
    refine hχF_sq.congr ?_
    filter_upwards [hPw_eq] with z hz
    rw [hz]
  have hint_mono := integral_mono_ae
    ((hD_sum_int.const_mul (-(2 * s * γ))).add (hw_sq_int.const_mul (s ^ 2 * c₁)))
    (hPw_int.const_mul (1 + 1 / ε ^ 2)) hpt_ae
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add (hD_sum_int.const_mul _) (hw_sq_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_mono
  have hD_split : (∫ z in cylOpenSet Ω T, ⟪Dfun z, h1ValVec w z⟫_ℝ) =
      (∫ z in cylOpenSet Ω T, ⟪(H 0 z).toEuclideanLin (h1PartialVec w 0 z), h1ValVec w z⟫_ℝ) +
        ∑ k : Fin d, ∫ z in cylOpenSet Ω T,
          ⟪(H k.succ z).toEuclideanLin (h1PartialVec w k.succ z), h1ValVec w z⟫_ℝ := by
    have heq : (fun z => ⟪Dfun z, h1ValVec w z⟫_ℝ) =
        fun z => ∑ k : Fin (d + 1),
          ⟪(H k z).toEuclideanLin (h1PartialVec w k z), h1ValVec w z⟫_ℝ := by
      funext z; dsimp only [Dfun]; rw [sum_inner]
    rw [heq, MeasureTheory.integral_finsetSum Finset.univ fun k _ => hD_int k, Fin.sum_univ_succ]
  have htime := time_ibp_h1Cyl hΩ hT ⟨hT, le_rfl⟩ (hH 0) (hSymm 0) w
  have hspace := space_ibp_h1Cyl hΩ hT ⟨hT, le_rfl⟩ hH hSymm w
  have hlat_bd := lat_split_bound hΩ hT hH hKB w
  have hderiv_bound := deriv_sum_bound hΩ hH hKd w
  have hsum_deriv_eq : (∫ z in cylOpenSet Ω T,
        ⟪(stMatrixDeriv 0 (H 0) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ) +
      (∑ k : Fin d, ∫ z in cylOpenSet Ω T,
        ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ) =
      ∑ k : Fin (d + 1), ∫ z in cylOpenSet Ω T,
        ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ :=
    (Fin.sum_univ_succ fun k => ∫ z in cylOpenSet Ω T,
      ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ).symm
  let S_neg : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ nonposBoundary Ω H p.1}
  let S_pos : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p : ℝ × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ nonposBoundary Ω H p.1}
  have hIBP_lower : s * γ * (∫ x in Ω,
        ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 w x),
          h1TimeTrace hΩ T 0 w x⟫_ℝ) -
      s * γ * (∫ x in Ω,
        ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T w x),
          h1TimeTrace hΩ T T w x⟫_ℝ) +
      s * γ * ∫ p in S_neg,
        |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
          h1LatTrace hΩ T w p⟫_ℝ| ∂latMeasure Ω T -
      s * γ * (KB * ∫ p in S_pos, ‖h1LatTrace hΩ T w p‖ ^ 2 ∂latMeasure Ω T) -
      s * C₁ * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) ≤
      -(2 * s * γ) * (∫ z in cylOpenSet Ω T, ⟪Dfun z, h1ValVec w z⟫_ℝ) := by
    have hcomb : -(2 * s * γ) * (∫ z in cylOpenSet Ω T, ⟪Dfun z, h1ValVec w z⟫_ℝ) =
        s * γ * (∫ x in Ω, ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 w x),
            h1TimeTrace hΩ T 0 w x⟫_ℝ) -
          s * γ * (∫ x in Ω, ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T w x),
            h1TimeTrace hΩ T T w x⟫_ℝ) +
          s * γ * (- ∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
            h1LatTrace hΩ T w p⟫_ℝ ∂latMeasure Ω T) -
          s * γ * (- ∑ k : Fin (d + 1), ∫ z in cylOpenSet Ω T,
            ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec w z), h1ValVec w z⟫_ℝ) := by
      rw [hD_split, htime, hspace, ← hsum_deriv_eq]
      ring
    have hmul_lat := mul_le_mul_of_nonneg_left hlat_bd (by positivity : 0 ≤ s * γ)
    have hmul_der := mul_le_mul_of_nonneg_left hderiv_bound (by positivity : 0 ≤ s * γ)
    have hC1_mul : s * γ * (((d : ℝ) + 1) * Kd * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2)) =
        s * C₁ * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) := by
      dsimp only [C₁]; ring
    linarith only [hcomb, hmul_lat, hmul_der, hC1_mul]
  have hs_absorb : c₀ * s ^ 2 ≤ s ^ 2 * c₁ - s * C₁ := by
    have h2 : C₁ ≤ (c₁ / 2) * s := by
      have hdiv := (div_le_iff₀ hc₁_pos).mp hs_ge
      linarith only [hdiv]
    have h1 : s * C₁ ≤ (c₁ / 2) * s ^ 2 := by nlinarith only [h2, hs_pos]
    dsimp only [c₀]
    linarith only [h1]
  have hw_nn : 0 ≤ ∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hmain_w : c₀ * s ^ 2 * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) +
        s * γ * ∫ p in S_neg,
          |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
            h1LatTrace hΩ T w p⟫_ℝ| ∂latMeasure Ω T +
        s * γ * (∫ x in Ω,
          ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 w x),
            h1TimeTrace hΩ T 0 w x⟫_ℝ) ≤
      (1 + 1 / ε ^ 2) * (∫ z in cylOpenSet Ω T, ‖Dfun z - s • Afun z‖ ^ 2) +
        KB * s * γ * ∫ p in S_pos, ‖h1LatTrace hΩ T w p‖ ^ 2 ∂latMeasure Ω T +
        s * γ * (∫ x in Ω,
          ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T w x),
            h1TimeTrace hΩ T T w x⟫_ℝ) := by
    have hsc := mul_le_mul_of_nonneg_right hs_absorb hw_nn
    have hrew_sub : s * γ * (KB * ∫ p in S_pos, ‖h1LatTrace hΩ T w p‖ ^ 2 ∂latMeasure Ω T) =
        KB * s * γ * ∫ p in S_pos, ‖h1LatTrace hΩ T w p‖ ^ 2 ∂latMeasure Ω T := by ring
    have hrew_abs : (s ^ 2 * c₁ - s * C₁) * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) =
        s ^ 2 * c₁ * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) -
          s * C₁ * (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) := by ring
    linarith only [hint_mono, hIBP_lower, hsc, hrew_sub, hrew_abs]
  have hQ_u : (∫ z in cylOpenSet Ω T, ‖h1ValVec w z‖ ^ 2) =
      ∫ z in cylOpenSet Ω T, ‖h1ValVec u z‖ ^ 2 * Real.exp (2 * s * μ * φ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hw_val_ae] with z hz
    rw [hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp only [χ, ψ]
    rw [exp_two_mul_sq, mul_comm (Real.exp _)]
    congr 2; ring
  have hQ_F : (∫ z in cylOpenSet Ω T, ‖Dfun z - s • Afun z‖ ^ 2) =
      ∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * μ * φ z) := by
    refine integral_congr_ae ?_
    filter_upwards [hPw_eq] with z hz
    rw [hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp only [χ, ψ]
    rw [exp_two_mul_sq, mul_comm (Real.exp _)]
    congr 2; ring
  have hT0_u : (∫ x in Ω, ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 w x),
        h1TimeTrace hΩ T 0 w x⟫_ℝ) =
      ∫ x in Ω, ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
        h1TimeTrace hΩ T 0 u x⟫_ℝ * Real.exp (2 * s * μ * φ (mkST x 0)) := by
    refine integral_congr_ae ?_
    filter_upwards [h1TimeTrace_h1CylMulC1_ae hΩ hT ⟨le_rfl, hT.le⟩ hχ u] with x hx
    rw [hx, inner_matrix_smul_both]
    dsimp only [χ, ψ]
    rw [exp_two_mul_sq, mul_comm (Real.exp _)]
    congr 2; ring
  have hTT_u : (∫ x in Ω, ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T w x),
        h1TimeTrace hΩ T T w x⟫_ℝ) =
      ∫ x in Ω, ⟪(H 0 (mkST x T)).toEuclideanLin (h1TimeTrace hΩ T T u x),
        h1TimeTrace hΩ T T u x⟫_ℝ * Real.exp (2 * s * μ * φ (mkST x T)) := by
    refine integral_congr_ae ?_
    filter_upwards [h1TimeTrace_h1CylMulC1_ae hΩ hT ⟨hT.le, le_rfl⟩ hχ u] with x hx
    rw [hx, inner_matrix_smul_both]
    dsimp only [χ, ψ]
    rw [exp_two_mul_sq, mul_comm (Real.exp _)]
    congr 2; ring
  have hlat_neg_u : ∫ p in S_neg,
        |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T w p),
          h1LatTrace hΩ T w p⟫_ℝ| ∂latMeasure Ω T =
      ∫ p in S_neg,
        |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
          h1LatTrace hΩ T u p⟫_ℝ| * Real.exp (2 * s * μ * φ (mkST p.2 p.1))
          ∂latMeasure Ω T := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (h1LatTrace_h1CylMulC1_ae hΩ T hχ u)] with p hp
    rw [hp, inner_matrix_smul_both, abs_mul, abs_of_nonneg (sq_nonneg _)]
    dsimp only [χ, ψ]
    rw [exp_two_mul_sq, mul_comm (Real.exp _)]
    congr 2; ring
  have hlat_pos_u : ∫ p in S_pos, ‖h1LatTrace hΩ T w p‖ ^ 2 ∂latMeasure Ω T =
      ∫ p in S_pos, ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * μ * φ (mkST p.2 p.1))
        ∂latMeasure Ω T := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (h1LatTrace_h1CylMulC1_ae hΩ T hχ u)] with p hp
    rw [hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp only [χ, ψ]
    rw [exp_two_mul_sq, mul_comm (Real.exp _)]
    congr 2; ring
  rw [hQ_u, hQ_F, hT0_u, hTT_u, hlat_neg_u, hlat_pos_u] at hmain_w
  have hF_nn : 0 ≤ ∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * μ * φ z) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hpos_nn : 0 ≤ ∫ p in S_pos,
      ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * μ * φ (mkST p.2 p.1)) ∂latMeasure Ω T :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hC1 : 1 + 1 / ε ^ 2 ≤ C₀ := le_max_left _ _
  have hC2 : KB ≤ C₀ := le_max_right _ _
  have hle1 : (1 + 1 / ε ^ 2) *
      (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * μ * φ z)) ≤
      C₀ * (∫ z in cylOpenSet Ω T, ‖F z‖ ^ 2 * Real.exp (2 * s * μ * φ z)) :=
    mul_le_mul_of_nonneg_right hC1 hF_nn
  have hle2 : KB * s * γ * ∫ p in S_pos,
      ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * μ * φ (mkST p.2 p.1)) ∂latMeasure Ω T ≤
      C₀ * s * γ * ∫ p in S_pos,
      ‖h1LatTrace hΩ T u p‖ ^ 2 * Real.exp (2 * s * μ * φ (mkST p.2 p.1)) ∂latMeasure Ω T :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hs_pos.le) hγ.le) hpos_nn
  linarith only [hmain_w, hle1, hle2]

end ParameterizedCarleman

end Papers.arxiv_2110_12465
