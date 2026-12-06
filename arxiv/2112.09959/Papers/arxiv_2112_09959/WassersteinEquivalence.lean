module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.AmbiguitySets
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.MeasureTheory.OptimalTransport.Brenier

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Gelbrich–Wasserstein Equivalence and Convexity/Compactness of Moment Balls

Formalization of Sections 3.1 and 3.3 and Appendix B (first part) of Nguyen, Shafiee, Filipović,
and Kuhn, *"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`):

- **Theorem 1 (`theorem:gelbrich`)**: Gelbrich lower bound `gelbrichDist ≤ wassersteinDist2`.
- **Lemma 4 (`lemma:affine-coupling`) & Theorem 2 (`theorem:Wasserstein=Gelbrich`)**:
  exact equality `wassersteinDist2 Q₁ Q₂ = gelbrichDist μ₁ μ₂ S₁ S₂` for positive semidefinite
  affine pushforwards `Q₂ = Q₁ ∘ (x ↦ A x + b)⁻¹`, proved via Brenier's subdifferential
  optimality criterion (`TauCeti.IsCoupling.isOptimalCoupling_of_ae_mem_subdifferential`) with
  quadratic potential `u(x) = (1/2) ⟪x, A x⟫ + ⟪b, x⟫`, together with the unique parameter
  formula `(optimal-affine)` when `S₁ ≻ 0`.
- **Proposition 1 (`prop:gelbrich-projection`)**: projection of `W_ρ(P_hat)` onto mean-covariance
  space is contained in `U_ρ(μHat, SHat)`, with equality when `SHat ≻ 0`.
- **Theorem 3 (`theorem:gelbrich:amb`) & Corollary 1 (`cor:gelbrich-risk`)**:
  `W_ρ(P_hat) ⊆ G_ρ(μHat, SHat)` and worst-case / optimal Gelbrich risk upper bounds Wasserstein
  risk, with equality on single-step PSD affine pushforwards `generatedPreStructuralSet P_hat`
  when `SHat ≻ 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Gelbrich Bound and Exactness for PSD Affine Pushforwards -/

section GelbrichWassersteinEq

variable {n : ℕ}

private lemma isProb_map_affine {Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure Q] (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (Q.map (fun x ↦ A.toEuclideanLin x + b)) :=
  ⟨by
    rw [Measure.map_apply (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      A.toEuclideanLin x + b).measurable MeasurableSet.univ]
    simp⟩

private lemma sqrt_transpose_eq' {S : Matrix (Fin n) (Fin n) ℝ} :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma sqrt_mul_transpose_self' {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  rw [sqrt_transpose_eq']
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg

/-- **Theorem 1 (`theorem:gelbrich`) — Gelbrich bound (squared form)**:
for any `Q₁, Q₂ ∈ M2 n`, `G²((μ₁, S₁), (μ₂, S₂)) ≤ W_2(Q₁, Q₂)²`. -/
theorem gelbrichDistSq_le_wassersteinDist2_sq
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n) (h₂ : Q₂ ∈ M2 n) :
    gelbrichDistSq (∫ x, x ∂Q₁) (∫ x, x ∂Q₂) (TauCeti.covMatrix Q₁) (TauCeti.covMatrix Q₂) ≤
      wassersteinDist2 Q₁ Q₂ ^ 2 := by
  have _ := h₁.1
  have _ := h₂.1
  rw [wassersteinDist2_def]
  exact MeasureTheory.gelbrich_le_wassersteinEDist_toReal_sq h₁.2 h₂.2

/-- **Theorem 1 (`theorem:gelbrich`) — Gelbrich bound**:
for any `Q₁, Q₂ ∈ M2 n`, `G((μ₁, S₁), (μ₂, S₂)) ≤ W_2(Q₁, Q₂)`. -/
theorem gelbrichDist_le_wassersteinDist2
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n) (h₂ : Q₂ ∈ M2 n) :
    gelbrichDist (∫ x, x ∂Q₁) (∫ x, x ∂Q₂) (TauCeti.covMatrix Q₁) (TauCeti.covMatrix Q₂) ≤
      wassersteinDist2 Q₁ Q₂ :=
  Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg, gelbrichDistSq_le_wassersteinDist2_sq h₁ h₂⟩

private lemma memLp_coord {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : MemLp id 2 Q)
    (i : Fin n) : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) 2 Q := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    hQ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  have hv := hA.dotProduct_mulVec_nonneg (fun i ↦ v i)
  simp only [dotProduct, star_trivial, Matrix.mulVec] at hv
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hv

private lemma wassersteinDist2_eq_sqrt_integral_of_posSemidef_affine
    {Q₁ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) :
    wassersteinDist2 Q₁ (Q₁.map (fun x ↦ A.toEuclideanLin x + b)) =
      Real.sqrt (∫ x, ‖x - (A.toEuclideanLin x + b)‖ ^ 2 ∂Q₁) := by
  have _ := h₁.1
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ A.toEuclideanLin x + b
  let Q₂ : Measure (EuclideanSpace ℝ (Fin n)) := Q₁.map T
  have h₂ : Q₂ ∈ M2 n := affine_map_mem_M2 h₁ A b
  have _ := h₂.1
  have hTmeas : Measurable T := (by fun_prop : Continuous T).measurable
  have hTlaw : ProbabilityTheory.HasLaw T Q₂ Q₁ :=
    ProbabilityTheory.hasLaw_map hTmeas.aemeasurable
  let u : EuclideanSpace ℝ (Fin n) → EReal :=
    fun x ↦ (((1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ + ⟪b, x⟫ : ℝ) : EReal)
  have hsub : ∀ x : EuclideanSpace ℝ (Fin n),
      T x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) u x := by
    intro x
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    simp only [innerₗ_apply_apply, T]
    have hquad : 0 ≤ (1 / 2 : ℝ) * ⟪y - x, A.toEuclideanLin (y - x)⟫ :=
      mul_nonneg (by norm_num) (inner_toEuclideanLin_nonneg_of_posSemidef hA (y - x))
    have hsym : ⟪y, A.toEuclideanLin x⟫ = ⟪x, A.toEuclideanLin y⟫ := by
      have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
      have hAh : Aᴴ = A := hA.isHermitian.eq
      calc ⟪y, A.toEuclideanLin x⟫ = ⟪(A.toEuclideanLin).adjoint y, x⟫ := by
            rw [LinearMap.adjoint_inner_left]
        _ = ⟪A.toEuclideanLin y, x⟫ := by rw [← hadj, hAh]
        _ = ⟪x, A.toEuclideanLin y⟫ := real_inner_comm _ _
    have hexpand : ⟪y - x, A.toEuclideanLin (y - x)⟫ =
        ⟪y, A.toEuclideanLin y⟫ - 2 * ⟪x, A.toEuclideanLin y⟫ + ⟪x, A.toEuclideanLin x⟫ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      linarith [hsym]
    have hlin : ⟪b, y - x⟫ = ⟪b, y⟫ - ⟪b, x⟫ := inner_sub_right b y x
    have hlin2 : ⟪y - x, A.toEuclideanLin x + b⟫ =
        ⟪x, A.toEuclideanLin y⟫ - ⟪x, A.toEuclideanLin x⟫ + (⟪b, y⟫ - ⟪b, x⟫) := by
      have h1 : ⟪y - x, A.toEuclideanLin x⟫ =
          ⟪x, A.toEuclideanLin y⟫ - ⟪x, A.toEuclideanLin x⟫ := by
        rw [inner_sub_left, hsym]
      have h2 : ⟪y - x, b⟫ = ⟪b, y⟫ - ⟪b, x⟫ := by
        rw [real_inner_comm, inner_sub_right]
      rw [inner_add_right, h1, h2]
    linarith
  set π := TauCeti.graphPlan T Q₁
  have hπ : TauCeti.IsCoupling π Q₁ Q₂ := TauCeti.isCoupling_graphPlan hTlaw
  have _ : IsProbabilityMeasure π := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst MeasurableSet.univ,
      ← Measure.fst, hπ.fst_eq, measure_univ]⟩
  have hae_sub : ∀ᵐ z ∂π,
      z.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) u z.1 := by
    have h1 : ∀ᵐ x ∂Q₁,
        T x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) u x :=
      .of_forall hsub
    rw [← hπ.measurePreserving_fst.map_eq] at h1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1,
      TauCeti.ae_snd_eq_graphPlan hTmeas.aemeasurable] with z hz hz'
    rwa [hz']
  have hπopt := hπ.isOptimalCoupling_of_ae_mem_subdifferential h₁.2 h₂.2 hae_sub
  have hsubLp : MemLp (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 - z.2)
      2 π :=
    (h₁.2.comp_measurePreserving hπ.measurePreserving_fst).sub
      (h₂.2.comp_measurePreserving hπ.measurePreserving_snd)
  have hint : Integrable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm hsubLp.aestronglyMeasurable).mp hsubLp
  have hWsq : wassersteinDist2 Q₁ Q₂ ^ 2 = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := by
    let c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
    have hpt : ∀ z, edist z.1 z.2 ^ 2 = 2 * c z := by
      intro z
      simp only [c, eDist_eq_eNorm_sub]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by simp
      rw [h2, ENNReal.mul_div_cancel (by norm_num) (by norm_num),
        ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have hcost_eq : ∫⁻ z, edist z.1 z.2 ^ 2 ∂π =
        TauCeti.transportCost
          (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ edist z.1 z.2 ^ 2)
          Q₁ Q₂ := by
      refine le_antisymm (TauCeti.le_transportCost fun σ hσ ↦ ?_)
        (TauCeti.transportCost_le_lintegral hπ _)
      have hle_c := hπopt.lintegral_le hσ
      have h2π : ∫⁻ z, edist z.1 z.2 ^ 2 ∂π = 2 * ∫⁻ z, c z ∂π := by
        simp_rw [hpt]
        exact lintegral_const_mul' 2 c (by simp)
      have h2σ : ∫⁻ z, edist z.1 z.2 ^ 2 ∂σ = 2 * ∫⁻ z, c z ∂σ := by
        simp_rw [hpt]
        exact lintegral_const_mul' 2 c (by simp)
      rw [h2π, h2σ]
      exact mul_le_mul_of_nonneg_left hle_c (by simp)
    have hw2 : TauCeti.wassersteinEDist 2 Q₁ Q₂ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
      rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
        TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
          ENNReal.ofNat_ne_top]
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two,
        TauCeti.lintegral_edist_sq_eq_ofReal_integral hint] using hcost_eq.symm
    have hpow : TauCeti.wassersteinEDist 2 Q₁ Q₂ ^ (2 : ℝ) =
        ENNReal.ofReal (wassersteinDist2 Q₁ Q₂ ^ 2) := by
      rw [wassersteinDist2_def, ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (MeasureTheory.wassersteinEDist_two_ne_top_of_memLp h₁.2 h₂.2)]
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).mp
      (hpow.symm.trans hw2)
  have hint_graph : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = ∫ x, ‖x - T x‖ ^ 2 ∂Q₁ :=
    TauCeti.integral_graphPlan hTmeas.aemeasurable hint.aestronglyMeasurable
  change wassersteinDist2 Q₁ Q₂ = Real.sqrt (∫ x, ‖x - T x‖ ^ 2 ∂Q₁)
  have hWnn : 0 ≤ wassersteinDist2 Q₁ Q₂ := ENNReal.toReal_nonneg
  rw [← Real.sqrt_sq hWnn, hWsq, hint_graph]

private lemma trace_cfc_sqrt_mul_right {S B : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hB : B.PosSemidef) :
    Matrix.trace (CFC.sqrt (CFC.sqrt S * (B * S * Bᵀ) * CFC.sqrt S)) =
      Matrix.trace (CFC.sqrt S * B * CFC.sqrt S) := by
  set L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  have hLpsd : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hX : (L * B * L).PosSemidef := by
    have h1 : L * B * Lᴴ = L * B * L := by rw [hLpsd.isHermitian.eq]
    rw [← h1]
    exact hB.mul_mul_conjTranspose_same L
  have hsq : (L * B * L) * (L * B * L) = L * (B * S * Bᵀ) * L := by
    have hSS : L * L = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
    have hBt : Bᵀ = B := hB.isHermitian.eq
    calc (L * B * L) * (L * B * L)
        = L * B * (L * L) * B * L := by simp only [Matrix.mul_assoc]
      _ = L * (B * S * Bᵀ) * L := by rw [hSS, hBt]; simp only [Matrix.mul_assoc]
  have hY : (L * (B * S * Bᵀ) * L).PosSemidef := by
    rw [← hsq]
    have h1 : (L * B * L) * (L * B * L)ᴴ = (L * B * L) * (L * B * L) := by
      rw [hX.isHermitian.eq]
    rw [← h1]
    exact Matrix.posSemidef_self_mul_conjTranspose (L * B * L)
  have hrt : CFC.sqrt (L * (B * S * Bᵀ) * L) = L * B * L :=
    (CFC.sqrt_eq_iff (L * (B * S * Bᵀ) * L) (L * B * L) hY.nonneg hX.nonneg).mpr hsq
  rw [hrt]

private lemma integral_id_map_affine {Q₁ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ∫ x, x ∂(Q₁.map (fun x ↦ A.toEuclideanLin x + b)) =
      A.toEuclideanLin (∫ x, x ∂Q₁) + b := by
  have _ := h₁.1
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x + b) Q₁ :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      A.toEuclideanLin x + b).aemeasurable
  change ∫ x, id x ∂(Q₁.map (fun x ↦ A.toEuclideanLin x + b)) = _
  rw [integral_map hmeas continuous_id.aestronglyMeasurable]
  dsimp only [id_eq]
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x) Q₁ :=
    (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' h₁.2).integrable one_le_two
  have hint2 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ b) Q₁ := integrable_const b
  rw [integral_add hint1 hint2, integral_const, probReal_univ, one_smul]
  congr 1
  exact A.toEuclideanLin.toContinuousLinearMap.integral_comp_comm (integrable_id_of_mem_M2 h₁)

private lemma covMatrix_map_affine {Q₁ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    TauCeti.covMatrix (Q₁.map (fun x ↦ A.toEuclideanLin x + b)) =
      A * TauCeti.covMatrix Q₁ * Aᵀ := by
  have _ := h₁.1
  let Q₂ := Q₁.map (fun x ↦ A.toEuclideanLin x + b)
  have h₂ : Q₂ ∈ M2 n := affine_map_mem_M2 h₁ A b
  have _ := h₂.1
  have hmean : ∫ x, x ∂Q₂ = A.toEuclideanLin (∫ x, x ∂Q₁) + b :=
    integral_id_map_affine h₁ A b
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x + b) Q₁ :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      A.toEuclideanLin x + b).aemeasurable
  have hcoord_q1 : ∀ k : Fin n, MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) 2 Q₁ :=
    memLp_coord h₁.2
  have hmean_q1 : ∀ k : Fin n, ∫ x, x k ∂Q₁ = (∫ y, y ∂Q₁) k := fun k ↦
    (eval_integral_piLp (q := 2) (fun r ↦ (hcoord_q1 r).integrable one_le_two) k).symm
  have hcoord_q2 : ∀ k : Fin n, MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) 2 Q₂ :=
    memLp_coord h₂.2
  have hmean_q2 : ∀ k : Fin n, ∫ x, x k ∂Q₂ = (∫ y, y ∂Q₂) k := fun k ↦
    (eval_integral_piLp (q := 2) (fun r ↦ (hcoord_q2 r).integrable one_le_two) k).symm
  ext i j
  rw [TauCeti.covMatrix_apply, covariance, hmean_q2 i, hmean_q2 j]
  set m₂ : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂Q₂
  have hfun : AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i - m₂ i) * (x j - m₂ j)) Q₂ := by fun_prop
  rw [integral_map hmeas hfun.aestronglyMeasurable]
  have hm₂ : ∀ k : Fin n, m₂ k = (A.toEuclideanLin (∫ y, y ∂Q₁)) k + b k := fun k ↦ by
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) hmean
    simpa only [m₂, PiLp.add_apply] using hk
  have hdiff : ∀ (k : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      (A.toEuclideanLin x + b) k - m₂ k = (A.toEuclideanLin (x - ∫ y, y ∂Q₁)) k := fun k x ↦ by
    rw [hm₂ k, PiLp.add_apply, map_sub, PiLp.sub_apply]
    ring
  have hcoord : ∀ (k : Fin n) (x : EuclideanSpace ℝ (Fin n)),
      (A.toEuclideanLin (x - ∫ y, y ∂Q₁)) k = ∑ r, A k r * (x r - (∫ y, y ∂Q₁) r) := by
    intro k x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.sub_apply]
  have hexp : ∀ x : EuclideanSpace ℝ (Fin n),
      ((A.toEuclideanLin x + b) i - m₂ i) * ((A.toEuclideanLin x + b) j - m₂ j) =
        ∑ r, ∑ s, A i r * ((x r - (∫ y, y ∂Q₁) r) * (x s - (∫ y, y ∂Q₁) s)) * A j s := by
    intro x
    rw [hdiff i x, hdiff j x, hcoord i x, hcoord j x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  simp_rw [hexp]
  have hint_prod : ∀ r s : Fin n,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        A i r * ((x r - (∫ y, y ∂Q₁) r) * (x s - (∫ y, y ∂Q₁) s)) * A j s) Q₁ := by
    intro r s
    have hcr2 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x r - (∫ y, y ∂Q₁) r) 2 Q₁ :=
      (memLp_coord h₁.2 r).sub (memLp_const _)
    have hcs2 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x s - (∫ y, y ∂Q₁) s) 2 Q₁ :=
      (memLp_coord h₁.2 s).sub (memLp_const _)
    have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦
        A i r * ((x r - (∫ y, y ∂Q₁) r) * (x s - (∫ y, y ∂Q₁) s)) * A j s) =
        fun x ↦ (A i r * ((x r - (∫ y, y ∂Q₁) r) * (x s - (∫ y, y ∂Q₁) s))) * A j s := by
      ext x; ring
    rw [hfn]
    exact ((hcr2.integrable_mul hcs2).const_mul (A i r)).mul_const (A j s)
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hint_prod r s]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ hint_prod r s]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hfn2 : (fun x : EuclideanSpace ℝ (Fin n) ↦
      A i r * ((x r - (∫ y, y ∂Q₁) r) * (x s - (∫ y, y ∂Q₁) s)) * A j s) =
      fun x ↦ (A i r * A j s) * ((x r - (∫ y, y ∂Q₁) r) * (x s - (∫ y, y ∂Q₁) s)) := by
    ext x; ring
  simp_rw [hfn2]
  rw [integral_const_mul, TauCeti.covMatrix_apply, covariance, Matrix.transpose_apply,
    hmean_q1 r, hmean_q1 s]
  ring

private lemma gelbrichDistSq_map_affine {Q₁ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) :
    gelbrichDistSq (∫ x, x ∂Q₁) (∫ x, x ∂(Q₁.map (fun x ↦ A.toEuclideanLin x + b)))
        (TauCeti.covMatrix Q₁) (TauCeti.covMatrix (Q₁.map (fun x ↦ A.toEuclideanLin x + b))) =
      ∫ x, ‖x - (A.toEuclideanLin x + b)‖ ^ 2 ∂Q₁ := by
  have _ := h₁.1
  let Q₂ := Q₁.map (fun x ↦ A.toEuclideanLin x + b)
  have h₂ : Q₂ ∈ M2 n := affine_map_mem_M2 h₁ A b
  have _ := h₂.1
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ A.toEuclideanLin x + b
  have hTmeas : Measurable T := (by fun_prop : Continuous T).measurable
  let π := TauCeti.graphPlan T Q₁
  have hπ : TauCeti.IsCoupling π Q₁ Q₂ :=
    TauCeti.isCoupling_graphPlan (ProbabilityTheory.hasLaw_map hTmeas.aemeasurable)
  have hsubLp : MemLp (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 - z.2)
      2 π :=
    (h₁.2.comp_measurePreserving hπ.measurePreserving_fst).sub
      (h₂.2.comp_measurePreserving hπ.measurePreserving_snd)
  have hint : Integrable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ 2) π :=
    (memLp_two_iff_integrable_sq_norm hsubLp.aestronglyMeasurable).mp hsubLp
  have hcost := MeasureTheory.integral_norm_sub_sq_eq_of_isCoupling hπ h₁.2 h₂.2
  have hint_graph : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = ∫ x, ‖x - T x‖ ^ 2 ∂Q₁ :=
    TauCeti.integral_graphPlan hTmeas.aemeasurable hint.aestronglyMeasurable
  have hcross : crossCovMatrix π Prod.fst Prod.snd =
      TauCeti.covMatrix Q₁ * A := by
    have hmean := integral_id_map_affine h₁ A b
    have hmean1 : ∀ r : Fin n, (∫ x, x ∂Q₁) r = ∫ x, x r ∂Q₁ := fun r ↦
      eval_integral_piLp (q := 2) (fun s ↦ (memLp_coord h₁.2 s).integrable one_le_two) r
    have hmean2 : ∀ r : Fin n, (∫ y, y ∂Q₂) r = ∫ y, y r ∂Q₂ := fun r ↦
      eval_integral_piLp (q := 2) (fun s ↦ (memLp_coord h₂.2 s).integrable one_le_two) r
    ext i j
    rw [crossCovMatrix_apply, covariance]
    have hfst : ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), z.1 i ∂π =
        (∫ x, x ∂Q₁) i := by
      rw [hmean1 i, ← hπ.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable]
      fun_prop
    have hsnd : ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), z.2 j ∂π =
        (∫ y, y ∂Q₂) j := by
      rw [hmean2 j, ← hπ.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable]
      fun_prop
    rw [hfst, hsnd]
    have hfun : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (z.1 i - (∫ x, x ∂Q₁) i) * (z.2 j - (∫ y, y ∂Q₂) j)) π := by
      have h1 : MemLp (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          z.1 i - (∫ x, x ∂Q₁) i) 2 π :=
        ((memLp_coord h₁.2 i).comp_measurePreserving hπ.measurePreserving_fst).sub
          (memLp_const _)
      have h2 : MemLp (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          z.2 j - (∫ y, y ∂Q₂) j) 2 π :=
        ((memLp_coord h₂.2 j).comp_measurePreserving hπ.measurePreserving_snd).sub
          (memLp_const _)
      exact h1.integrable_mul h2
    dsimp only [π]
    rw [TauCeti.integral_graphPlan hTmeas.aemeasurable hfun.aestronglyMeasurable]
    have hdiff_j : ∀ x : EuclideanSpace ℝ (Fin n),
        (T x) j - (∫ y, y ∂Q₂) j = (A.toEuclideanLin (x - ∫ y, y ∂Q₁)) j := fun x ↦ by
      have hq2 : (∫ y, y ∂Q₂) j = (A.toEuclideanLin (∫ y, y ∂Q₁) + b) j :=
        congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) hmean
      rw [hq2]
      simp only [T, PiLp.add_apply, map_sub, PiLp.sub_apply]
      ring
    have hcoord : ∀ x : EuclideanSpace ℝ (Fin n),
        (A.toEuclideanLin (x - ∫ y, y ∂Q₁)) j = ∑ k, A j k * (x k - (∫ y, y ∂Q₁) k) := fun x ↦ by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.sub_apply]
    have hexp : ∀ x : EuclideanSpace ℝ (Fin n),
        (x i - (∫ y, y ∂Q₁) i) * ((T x) j - (∫ y, y ∂Q₂) j) =
          ∑ k, ((x i - (∫ y, y ∂Q₁) i) * (x k - (∫ y, y ∂Q₁) k)) * A k j := by
      intro x
      rw [hdiff_j x, hcoord x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hAjk : A j k = A k j := (congrFun (congrFun hA.isHermitian.eq j) k).symm
      rw [hAjk]
      ring
    simp_rw [hexp]
    have hint_k : ∀ k : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((x i - (∫ y, y ∂Q₁) i) * (x k - (∫ y, y ∂Q₁) k)) * A k j) Q₁ := by
      intro k
      have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x i - (∫ y, y ∂Q₁) i) 2 Q₁ :=
        (memLp_coord h₁.2 i).sub (memLp_const _)
      have h2 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x k - (∫ y, y ∂Q₁) k) 2 Q₁ :=
        (memLp_coord h₁.2 k).sub (memLp_const _)
      exact (h1.integrable_mul h2).mul_const (A k j)
    rw [integral_finsetSum _ fun k _ ↦ hint_k k, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_mul_const, TauCeti.covMatrix_apply, covariance, hmean1 i, hmean1 k]
  have htrace : Matrix.trace (TauCeti.covMatrix Q₁ * A) =
      Matrix.trace (CFC.sqrt (CFC.sqrt (TauCeti.covMatrix Q₁) *
        TauCeti.covMatrix Q₂ * CFC.sqrt (TauCeti.covMatrix Q₁))) := by
    have hS₁ : (TauCeti.covMatrix Q₁).PosSemidef := posSemidef_covMatrix_of_mem_M2 h₁
    rw [covMatrix_map_affine h₁ A b, trace_cfc_sqrt_mul_right hS₁ hA]
    calc (TauCeti.covMatrix Q₁ * A).trace
        = (CFC.sqrt (TauCeti.covMatrix Q₁) * CFC.sqrt (TauCeti.covMatrix Q₁) * A).trace := by
            rw [CFC.sqrt_mul_sqrt_self _ hS₁.nonneg]
      _ = (CFC.sqrt (TauCeti.covMatrix Q₁) * (CFC.sqrt (TauCeti.covMatrix Q₁) * A)).trace := by
            rw [Matrix.mul_assoc]
      _ = (CFC.sqrt (TauCeti.covMatrix Q₁) * A * CFC.sqrt (TauCeti.covMatrix Q₁)).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [gelbrichDistSq_def, ← htrace, ← hcross, ← hcost, hint_graph]

/-- **Lemma 4 (`lemma:affine-coupling`) — 2-Wasserstein distance of perfectly correlated
distributions (`\cite[Theorem~2.13]{ref:cuestaalbertos1993optimal}`)**:
if `Q₁ ∈ M2 n` has zero mean and covariance `S₁ = TauCeti.covMatrix Q₁`, and
`Q₂ = Q₁ ∘ (x ↦ A x)⁻¹` for `A ∈ S_+^n`, then
`W_2(Q₁, Q₂) = √(E_{Q₁}[‖ξ - A ξ‖²]) = √(Tr(S₁ + A S₁ A - 2 S₁^(1/2) A S₁^(1/2)))`. -/
theorem wassersteinDist2_linear_posSemidef_eq
    {Q₁ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n) (hmean : ∫ x, x ∂Q₁ = 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    wassersteinDist2 Q₁ (Q₁.map (fun x ↦ A.toEuclideanLin x)) =
        Real.sqrt (∫ x, ‖x - A.toEuclideanLin x‖ ^ 2 ∂Q₁) ∧
      Real.sqrt (∫ x, ‖x - A.toEuclideanLin x‖ ^ 2 ∂Q₁) =
        Real.sqrt (Matrix.trace (TauCeti.covMatrix Q₁ + A * TauCeti.covMatrix Q₁ * A -
          2 • (CFC.sqrt (TauCeti.covMatrix Q₁) * A * CFC.sqrt (TauCeti.covMatrix Q₁)))) := by
  have hS₁ : (TauCeti.covMatrix Q₁).PosSemidef := posSemidef_covMatrix_of_mem_M2 h₁
  have hw := wassersteinDist2_eq_sqrt_integral_of_posSemidef_affine h₁ hA 0
  simp only [add_zero] at hw
  have hm0 := integral_id_map_affine h₁ A 0
  simp only [add_zero] at hm0
  have hc0 := covMatrix_map_affine h₁ A 0
  simp only [add_zero] at hc0
  have hg := gelbrichDistSq_map_affine h₁ hA 0
  simp only [add_zero] at hg
  have hAt : Aᵀ = A := hA.isHermitian.eq
  rw [gelbrichDistSq_def, hc0, trace_cfc_sqrt_mul_right hS₁ hA, hm0, hmean, map_zero,
    sub_self, norm_zero, zero_pow two_ne_zero, zero_add, hAt] at hg
  refine ⟨hw, congrArg Real.sqrt ?_⟩
  have htr2 : ∀ X : Matrix (Fin n) (Fin n) ℝ, ((2 : ℕ) • X).trace = 2 * X.trace := fun X ↦ by
    simp [Matrix.trace, Matrix.diag, two_mul, Finset.sum_add_distrib]
  rw [← hg, Matrix.trace_sub, Matrix.trace_add, htr2]

/-- **General Theorem 2 (`theorem:Wasserstein=Gelbrich`)**:
for any `Q₁ ∈ M2 n` and any positive semidefinite affine pushforward
`Q₂ = Q₁ ∘ (x ↦ A x + b)⁻¹` with `A ∈ S_+^n` and `b ∈ ℝ^n`,
`W_2(Q₁, Q₂) = G((μ₁, S₁), (μ₂, S₂))`. -/
theorem wassersteinDist2_affine_posSemidef_eq
    {Q₁ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) :
    wassersteinDist2 Q₁ (Q₁.map (fun x ↦ A.toEuclideanLin x + b)) =
      gelbrichDist (∫ x, x ∂Q₁) (∫ x, x ∂(Q₁.map (fun x ↦ A.toEuclideanLin x + b)))
        (TauCeti.covMatrix Q₁)
        (TauCeti.covMatrix (Q₁.map (fun x ↦ A.toEuclideanLin x + b))) := by
  rw [wassersteinDist2_eq_sqrt_integral_of_posSemidef_affine h₁ hA b, gelbrichDist_def,
    gelbrichDistSq_map_affine h₁ hA b]

/-- The optimal positive semidefinite linear operator `A = S₁^(-1/2) (S₁^(1/2) S₂ S₁^(1/2))^(1/2)
S₁^(-1/2)` from equation `(optimal-affine)`. -/
@[expose]
def optimalTransportMatrix (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (CFC.sqrt S₁)⁻¹ * CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) * (CFC.sqrt S₁)⁻¹

lemma posSemidef_optimalTransportMatrix {S₁ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef)
    (S₂ : Matrix (Fin n) (Fin n) ℝ) :
    (optimalTransportMatrix S₁ S₂).PosSemidef := by
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S₁
  have hL : L.PosDef := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)).posDef_iff_isUnit.mpr
    (by
      have hsq : IsUnit (L * L) := by
        rw [CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg]
        exact hS₁.isUnit
      exact isUnit_of_mul_isUnit_left hsq)
  have hLinvh : L⁻¹ᴴ = L⁻¹ := hL.inv.isHermitian.eq
  have hmid : (CFC.sqrt (L * S₂ * L)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have heq : L⁻¹ * CFC.sqrt (L * S₂ * L) * L⁻¹ᴴ = optimalTransportMatrix S₁ S₂ := by
    rw [hLinvh]
    rfl
  rw [← heq]
  exact hmid.mul_mul_conjTranspose_same L⁻¹

lemma optimalTransportMatrix_mul_eq {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef)
    (hS₂ : S₂.PosSemidef) :
    optimalTransportMatrix S₁ S₂ * S₁ * (optimalTransportMatrix S₁ S₂)ᵀ = S₂ := by
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S₁
  let M : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (L * S₂ * L)
  have hL : L.PosDef := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)).posDef_iff_isUnit.mpr
    (by
      have hsq : IsUnit (L * L) := by
        rw [CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg]
        exact hS₁.isUnit
      exact isUnit_of_mul_isUnit_left hsq)
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL.isUnit
  have hLinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hLdet
  have hLLinv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hLdet
  have hLL : L * L = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hLSL : (L * S₂ * L).PosSemidef := by
    have h1 : L * S₂ * Lᴴ = L * S₂ * L := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, sqrt_transpose_eq']
    rw [← h1]
    exact hS₂.mul_mul_conjTranspose_same L
  have hMM : M * M = L * S₂ * L := CFC.sqrt_mul_sqrt_self _ hLSL.nonneg
  have hAt : (optimalTransportMatrix S₁ S₂)ᵀ = optimalTransportMatrix S₁ S₂ :=
    (posSemidef_optimalTransportMatrix hS₁ S₂).isHermitian.eq
  rw [hAt]
  change L⁻¹ * M * L⁻¹ * S₁ * (L⁻¹ * M * L⁻¹) = S₂
  rw [← hLL]
  calc L⁻¹ * M * L⁻¹ * (L * L) * (L⁻¹ * M * L⁻¹)
      = L⁻¹ * M * (L⁻¹ * L) * (L * L⁻¹) * M * L⁻¹ := by simp only [Matrix.mul_assoc]
    _ = L⁻¹ * (M * M) * L⁻¹ := by
        rw [hLinvL, Matrix.mul_one, hLLinv, Matrix.mul_one, Matrix.mul_assoc L⁻¹ M M]
    _ = (L⁻¹ * L) * S₂ * (L * L⁻¹) := by
        rw [hMM]
        simp only [Matrix.mul_assoc]
    _ = S₂ := by rw [hLinvL, hLLinv, Matrix.one_mul, Matrix.mul_one]

/-- **Theorem 2 (`theorem:Wasserstein=Gelbrich`) — Tightness of the Gelbrich bound and unique
optimal affine parameters `(optimal-affine)`**:
if `Q₁, Q₂ ∈ M2 n` have covariance matrices `S₁, S₂ ∈ S_+^n` with `S₁ ≻ 0` and `Q₂` is a
positive semidefinite affine pushforward `Q₁.map (x ↦ A x + b)` (`A ∈ S_+^n`), then the
parameters `(A, b)` are uniquely determined by `(μ₁, S₁)` and `(μ₂, S₂)` via
`A = optimalTransportMatrix S₁ S₂` and `b = μ₂ - A μ₁`, and
`W_2(Q₁, Q₂) = G((μ₁, S₁), (μ₂, S₂))`. -/
theorem wassersteinDist2_eq_gelbrichDist_of_posDef
    {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))} (h₁ : Q₁ ∈ M2 n)
    (hS₁ : (TauCeti.covMatrix Q₁).PosDef)
    {A : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)} (hA : A.PosSemidef)
    (haff : Q₂ = Q₁.map (fun x ↦ A.toEuclideanLin x + b)) :
    A = optimalTransportMatrix (TauCeti.covMatrix Q₁) (TauCeti.covMatrix Q₂) ∧
      b = ∫ x, x ∂Q₂ - A.toEuclideanLin (∫ x, x ∂Q₁) ∧
      wassersteinDist2 Q₁ Q₂ =
        gelbrichDist (∫ x, x ∂Q₁) (∫ x, x ∂Q₂) (TauCeti.covMatrix Q₁) (TauCeti.covMatrix Q₂) := by
  let S₁ := TauCeti.covMatrix Q₁
  let S₂ := TauCeti.covMatrix Q₂
  let L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S₁
  have hL : L.PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₁)).posDef_iff_isUnit.mpr (by
      have hsq : IsUnit (L * L) := by
        rw [CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg]
        exact hS₁.isUnit
      exact isUnit_of_mul_isUnit_left hsq)
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL.isUnit
  have hLinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hLdet
  have hLLinv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hLdet
  have hLL : L * L = S₁ := CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg
  have hcov_eq : S₂ = A * S₁ * Aᵀ := by
    change TauCeti.covMatrix Q₂ = _
    rw [haff, covMatrix_map_affine h₁ A b]
  have hAt : Aᵀ = A := hA.isHermitian.eq
  have hLAL : (L * A * L).PosSemidef := by
    have h1 : L * A * Lᴴ = L * A * L := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, sqrt_transpose_eq']
    rw [← h1]
    exact hA.mul_mul_conjTranspose_same L
  have hsq_eq : (L * A * L) * (L * A * L) = L * S₂ * L := by
    rw [hcov_eq, hAt, ← hLL]
    simp only [Matrix.mul_assoc]
  have hLSL_psd : (L * S₂ * L).PosSemidef := by
    rw [← hsq_eq]
    have h1 : (L * A * L) * (L * A * L)ᴴ = (L * A * L) * (L * A * L) := by
      rw [hLAL.isHermitian.eq]
    rw [← h1]
    exact Matrix.posSemidef_self_mul_conjTranspose (L * A * L)
  have hsqrt_eq : CFC.sqrt (L * S₂ * L) = L * A * L :=
    (CFC.sqrt_eq_iff (L * S₂ * L) (L * A * L) hLSL_psd.nonneg hLAL.nonneg).mpr hsq_eq
  have hA_eq : A = optimalTransportMatrix S₁ S₂ := by
    dsimp [optimalTransportMatrix, L]
    rw [hsqrt_eq]
    calc A = (L⁻¹ * L) * A * (L * L⁻¹) := by rw [hLinvL, hLLinv, Matrix.one_mul, Matrix.mul_one]
      _ = L⁻¹ * (L * A * L) * L⁻¹ := by simp only [Matrix.mul_assoc]
  have hb_eq : b = ∫ x, x ∂Q₂ - A.toEuclideanLin (∫ x, x ∂Q₁) := by
    rw [haff, integral_id_map_affine h₁ A b]
    abel
  refine ⟨hA_eq, hb_eq, ?_⟩
  rw [haff]
  exact wassersteinDist2_affine_posSemidef_eq h₁ hA b

end GelbrichWassersteinEq

/-! ### 2. Projection, Equivalence of Ambiguity Sets, and Worst-Case / Optimal Risk Bounds -/

section AmbiguitySetEquivalence

variable {n : ℕ}

/-- **Proposition 1 (`prop:gelbrich-projection`), Part 1**:
the projection of the 2-Wasserstein ball `W_ρ(P_hat)` onto the space of mean-covariance pairs
is contained in `U_ρ(μHat, SHat)`. -/
theorem image_moments_wassersteinAmbiguitySet_subset
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S) (ρ : ℝ) :
    (fun Q ↦ (∫ x, x ∂Q, TauCeti.covMatrix Q)) '' wassersteinAmbiguitySet S ρ P_hat ⊆
      meanCovBall ρ (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat) := by
  rintro ⟨μ, cov⟩ ⟨Q, ⟨hQS, hW⟩, hpair⟩
  rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
  have hcovQ := posSemidef_covMatrix_of_mem_M2 (hS hQS)
  have hcovP := posSemidef_covMatrix_of_mem_M2 (hS hP)
  refine ⟨hcovQ, ?_⟩
  rw [gelbrichDist_comm hcovQ hcovP]
  exact (gelbrichDist_le_wassersteinDist2 (hS hP) (hS hQS)).trans hW

/-- **Proposition 1 (`prop:gelbrich-projection`), Part 2**:
when `S` is a structural ambiguity set containing `P_hat` and `SHat ≻ 0`, the projection of
`W_ρ(P_hat)` onto mean-covariance space coincides with `U_ρ(μHat, SHat)`. -/
theorem image_moments_wassersteinAmbiguitySet_eq_of_posDef
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S) (ρ : ℝ)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef) :
    (fun Q ↦ (∫ x, x ∂Q, TauCeti.covMatrix Q)) '' wassersteinAmbiguitySet S ρ P_hat =
      meanCovBall ρ (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat) := by
  refine Subset.antisymm (image_moments_wassersteinAmbiguitySet_subset hS.subset_M2 hP ρ) ?_
  rintro ⟨μ, cov⟩ ⟨hcov, hG⟩
  let A : Matrix (Fin n) (Fin n) ℝ := optimalTransportMatrix (TauCeti.covMatrix P_hat) cov
  let b : EuclideanSpace ℝ (Fin n) := μ - A.toEuclideanLin (∫ x, x ∂P_hat)
  have hA : A.PosSemidef := posSemidef_optimalTransportMatrix hSHat cov
  let Q : Measure (EuclideanSpace ℝ (Fin n)) :=
    P_hat.map (fun x ↦ A.toEuclideanLin x + b)
  have hQS : Q ∈ S := hS.map_affine_of_posSemidef hP hA b
  have hmeanQ : ∫ x, x ∂Q = μ := by
    rw [integral_id_map_affine (hS.mem_M2 hP) A b]
    simp [b]
  have hcovQ : TauCeti.covMatrix Q = cov := by
    rw [covMatrix_map_affine (hS.mem_M2 hP) A b]
    exact optimalTransportMatrix_mul_eq hSHat hcov
  have hW : wassersteinDist2 P_hat Q ≤ ρ := by
    rw [wassersteinDist2_affine_posSemidef_eq (hS.mem_M2 hP) hA b, hmeanQ, hcovQ,
      gelbrichDist_comm hSHat.posSemidef hcov]
    exact hG
  exact ⟨Q, ⟨hQS, hW⟩, Prod.ext hmeanQ hcovQ⟩

/-- **Theorem 3 (`theorem:gelbrich:amb`), Part 1**:
the 2-Wasserstein ball `W_ρ(P_hat)` is always contained in the Gelbrich ambiguity set
`G_ρ(μHat, SHat)`. -/
theorem wassersteinAmbiguitySet_subset_gelbrichAmbiguitySet
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S) (ρ : ℝ) :
    wassersteinAmbiguitySet S ρ P_hat ⊆
      gelbrichAmbiguitySet S ρ (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat) := by
  intro Q ⟨hQS, hW⟩
  have hcovQ := posSemidef_covMatrix_of_mem_M2 (hS hQS)
  have hcovP := posSemidef_covMatrix_of_mem_M2 (hS hP)
  refine ⟨hQS, hcovQ, ?_⟩
  rw [gelbrichDist_comm hcovQ hcovP]
  exact (gelbrichDist_le_wassersteinDist2 (hS hP) (hS hQS)).trans hW

/-- **Theorem 3 (`theorem:gelbrich:amb`), Part 2**:
when `S` is the family of single-step positive semidefinite affine pushforwards of `P_hat`
(`generatedPreStructuralSet P_hat`, Definition 6) and `SHat ≻ 0`, `W_ρ(P_hat)` and
`G_ρ(μHat, SHat)` coincide. (Note: when `P_hat` is non-Gaussian with `n ≥ 2` and `S` is
taken to be the iterated structural closure `generatedStructuralSet P_hat`, the inclusion can be
strict; see `errata1b_generatedStructuralSet_wasserstein_strict_subset_gelbrich` in
`ErrataWitnessesStructural`.) -/
theorem wassersteinAmbiguitySet_eq_gelbrichAmbiguitySet_of_posDef
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ M2 n) (ρ : ℝ)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef) :
    wassersteinAmbiguitySet (generatedPreStructuralSet P_hat) ρ P_hat =
      gelbrichAmbiguitySet (generatedPreStructuralSet P_hat) ρ
        (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat) := by
  refine Subset.antisymm
    (wassersteinAmbiguitySet_subset_gelbrichAmbiguitySet
      (generatedPreStructuralSet_subset_M2 hP) (self_mem_generatedPreStructuralSet P_hat) ρ) ?_
  intro Q ⟨hQ, hcovQ, hG⟩
  rcases hQ with ⟨A, b, hA, rfl⟩
  refine ⟨⟨A, b, hA, rfl⟩, ?_⟩
  rw [wassersteinDist2_affine_posSemidef_eq hP hA b, gelbrichDist_comm hSHat.posSemidef hcovQ]
  exact hG

/-- **Corollary 1 (`cor:gelbrich-risk`), Part 1 — Worst-case risk bound**:
for any functional `R` bounded above on `G_ρ(μHat, SHat)` and any `ρ ≥ 0` (so `P_hat ∈ W_ρ`),
the worst-case risk over `W_ρ(P_hat)` is bounded above by the worst-case risk over
`G_ρ(μHat, SHat)`. -/
theorem worstCaseRisk_wasserstein_le_gelbrich
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (R : Measure (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hbdd : BddAbove (R '' gelbrichAmbiguitySet S ρ (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat))) :
    sSup (R '' wassersteinAmbiguitySet S ρ P_hat) ≤
      sSup (R '' gelbrichAmbiguitySet S ρ (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat)) := by
  have hP_W : P_hat ∈ wassersteinAmbiguitySet S ρ P_hat := by
    refine ⟨hP, ?_⟩
    simpa [wassersteinDist2_def] using hρ
  exact csSup_le_csSup hbdd ⟨R P_hat, mem_image_of_mem R hP_W⟩
    (image_mono (wassersteinAmbiguitySet_subset_gelbrichAmbiguitySet hS hP ρ))

/-- **Corollary 1 (`cor:gelbrich-risk`), Part 2 — Exact equality for generated ambiguity set**:
when `S = generatedPreStructuralSet P_hat` and `SHat ≻ 0`, the worst-case risk over `W_ρ(P_hat)`
coincides with the worst-case risk over `G_ρ(μHat, SHat)`. -/
theorem worstCaseRisk_wasserstein_eq_gelbrich
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ M2 n) (ρ : ℝ)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef)
    (R : Measure (EuclideanSpace ℝ (Fin n)) → ℝ) :
    sSup (R '' wassersteinAmbiguitySet (generatedPreStructuralSet P_hat) ρ P_hat) =
      sSup (R '' gelbrichAmbiguitySet (generatedPreStructuralSet P_hat) ρ
        (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat)) := by
  rw [wassersteinAmbiguitySet_eq_gelbrichAmbiguitySet_of_posDef hP ρ hSHat]

/-- **Corollary 1 (`cor:gelbrich-risk`), Part 3 — Optimal Gelbrich risk bound**:
for any nonempty admissible loss class `L`, the optimal worst-case risk over `W_ρ(P_hat)` is
bounded above by the optimal worst-case risk over `G_ρ(μHat, SHat)`. -/
theorem optimalRisk_wasserstein_le_gelbrich
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {L : Set (EuclideanSpace ℝ (Fin n) → ℝ)} (hL : L.Nonempty)
    (risk : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hbdd : ∀ ℓ ∈ L, BddAbove ((fun Q ↦ risk Q ℓ) ''
      gelbrichAmbiguitySet S ρ (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat)))
    (hbdd_inf : BddBelow ((fun ℓ ↦ sSup ((fun Q ↦ risk Q ℓ) ''
      wassersteinAmbiguitySet S ρ P_hat)) '' L)) :
    sInf ((fun ℓ ↦ sSup ((fun Q ↦ risk Q ℓ) '' wassersteinAmbiguitySet S ρ P_hat)) '' L) ≤
      sInf ((fun ℓ ↦ sSup ((fun Q ↦ risk Q ℓ) ''
        gelbrichAmbiguitySet S ρ (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat))) '' L) := by
  refine le_csInf ?_ ?_
  · rcases hL with ⟨ℓ, hℓ⟩
    exact ⟨_, mem_image_of_mem _ hℓ⟩
  · rintro y ⟨ℓ, hℓ, rfl⟩
    exact (csInf_le hbdd_inf (mem_image_of_mem _ hℓ)).trans
      (worstCaseRisk_wasserstein_le_gelbrich hS hP hρ (fun Q ↦ risk Q ℓ) (hbdd ℓ hℓ))

/-- **Corollary 1 (`cor:gelbrich-risk`), Part 4 — Exact optimal risk equality**:
when `S = generatedPreStructuralSet P_hat` and `SHat ≻ 0`, the optimal worst-case risk over
`W_ρ(P_hat)` coincides with the optimal worst-case risk over `G_ρ(μHat, SHat)`. -/
theorem optimalRisk_wasserstein_eq_gelbrich
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ M2 n) (ρ : ℝ)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef)
    (L : Set (EuclideanSpace ℝ (Fin n) → ℝ))
    (risk : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) :
    sInf ((fun ℓ ↦ sSup ((fun Q ↦ risk Q ℓ) ''
        wassersteinAmbiguitySet (generatedPreStructuralSet P_hat) ρ P_hat)) '' L) =
      sInf ((fun ℓ ↦ sSup ((fun Q ↦ risk Q ℓ) ''
        gelbrichAmbiguitySet (generatedPreStructuralSet P_hat) ρ
          (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat))) '' L) := by
  simp_rw [worstCaseRisk_wasserstein_eq_gelbrich hP ρ hSHat]

end AmbiguitySetEquivalence

end Papers.arxiv_2112_09959

end
