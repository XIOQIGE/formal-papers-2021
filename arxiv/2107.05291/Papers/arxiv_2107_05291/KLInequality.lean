module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.ProjectedInverse

/-!
# Whitened Objective Calculus and Kurdyka–Łojasiewicz Inequality (`prop:KL`)

Formalization of the whitened objective `H̃_ε(u) = H_ε(G_*⁻^{1/2} u) - H_ε(v*)` and the
Kurdyka–Łojasiewicz inequality (`prop:KL`) for *A stochastic Gauss-Newton algorithm for
regularized semi-discrete optimal transport* (`arXiv:2107.05291`):

1. **Whitened spectral identities & calculus (`cfc_sqrt_posSemidef`, `cfc_sqrt_transpose`,
   `gradHTilde`, `hessHTilde`, `eigMax_cfc_sqrt`, `eigMax_covariancePseudoInverse`)**: gradient and
   Hessian of `H̃_ε`, uniform gradient bound `\eqref{eq:boundgradient:Htilde}`, Hessian spectral
   bound `\eqref{eq:boundlambdamax:Htilde}`, and Taylor upper bound `\eqref{TAYLOR1tildeH}`.
2. **Trace & eigenvalue bounds + `prop:KL` (`klLowerConst`, `kl_inequality_of_one_le_gamma`,
   `kl_inequality_at_minimizer`, `kl_inequality_general`)**:
   proves the explicit KL constant `m_ε = ε * orthLambdaMin G_* * min 1 (ε / 4)`
   (`\eqref{eq:choicem}`) whenever `1 ≤ orthLambdaMin Γ_*` (and under the repaired keystone
   condition) by pairing convexity `H̃_ε(u) ≤ ‖∇H̃_ε(u)‖ ‖u - u*‖` with the trace inequality
   `orthLambdaMin G_* ≤ orthLambdaMin (∇² H_ε(v*)) ≤ (ε J)⁻¹ ≤ (2ε)⁻¹` (avoiding the missing
   factor of `2` in `\eqref{eq:m1}`), together with the qualitative KL inequality under
   `0 < orthLambdaMin G_*` alone.

## Source correspondence

* Section 6.4 (`subsec:nonasymp-proof`, `\eqref{eq:boundgradient:Htilde}`,
  `\eqref{eq:boundlambdamax:Htilde}`, `\eqref{TAYLOR1tildeH}`, `prop:KL`, `\eqref{eq:KL}`,
  `\eqref{eq:choicem}`) and Appendix B (`Appendix-KL`) of `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_05291

/-! ### 1. Spectral Identities for `CFC.sqrt` and `G⁻` -/

section WhitenedSpectral

lemma cfc_sqrt_isHermitian {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    (CFC.sqrt A).IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian

lemma cfc_sqrt_posSemidef {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    (CFC.sqrt A).PosSemidef :=
  Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)

lemma cfc_sqrt_transpose {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (cfc_sqrt_isHermitian A).eq]

lemma inner_toEuclideanLin_transpose {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ)
    (u v : EuclideanSpace ℝ (Fin J)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma inner_conj_toEuclideanLin_eq {J : ℕ} {S : Matrix (Fin J) (Fin J) ℝ}
    (hS : S.IsHermitian) (M : Matrix (Fin J) (Fin J) ℝ) (w : EuclideanSpace ℝ (Fin J)) :
    ⟪S.toEuclideanLin w, M.toEuclideanLin (S.toEuclideanLin w)⟫_ℝ =
      ⟪w, (S * M * S).toEuclideanLin w⟫_ℝ := by
  have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin S M w
  rwa [hS.eq] at h1

private lemma toEuclideanLin_mul_apply_kl {J : ℕ} (A B : Matrix (Fin J) (Fin J) ℝ)
    (v : EuclideanSpace ℝ (Fin J)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma posSemidef_inner_nonneg_kl {J : ℕ} {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin J)) :
    0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hA.re_dotProduct_nonneg v.ofLp

/-- `(eigMax (CFC.sqrt A)) ^ 2 = eigMax A` for any positive semidefinite matrix `A`. -/
theorem eigMax_cfc_sqrt_sq {J : ℕ} (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) : (eigMax (CFC.sqrt A)) ^ 2 = eigMax A := by
  set S := CFC.sqrt A
  have hS_psd : S.PosSemidef := cfc_sqrt_posSemidef A
  have hS_nonneg : 0 ≤ eigMax S := eigMax_nonneg_of_posSemidef hJ hS_psd
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Fin J),
      ‖S.toEuclideanLin w‖ ^ 2 = ⟪w, A.toEuclideanLin w⟫_ℝ := fun w ↦ by
    have h1 := inner_conj_toEuclideanLin_eq hS_psd.isHermitian (1 : Matrix (Fin J) (Fin J) ℝ) w
    have hconj : S * 1 * S = A := by
      rw [Matrix.mul_one]
      exact CFC.sqrt_mul_sqrt_self A hA.nonneg
    rw [hconj] at h1
    simpa [real_inner_self_eq_norm_sq] using h1
  have hle : (eigMax S) ^ 2 ≤ eigMax A := by
    obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ S
    have h1 : eigMax S ≤ ‖S.toEuclideanLin v‖ := by
      rw [← hveq]
      calc ⟪v, S.toEuclideanLin v⟫_ℝ ≤ |⟪v, S.toEuclideanLin v⟫_ℝ| := le_abs_self _
        _ ≤ ‖v‖ * ‖S.toEuclideanLin v‖ := abs_real_inner_le_norm v _
        _ = ‖S.toEuclideanLin v‖ := by rw [hv1, one_mul]
    have h2 : (eigMax S) ^ 2 ≤ ‖S.toEuclideanLin v‖ ^ 2 :=
      pow_le_pow_left₀ hS_nonneg h1 2
    have h3 : ‖S.toEuclideanLin v‖ ^ 2 ≤ eigMax A := by
      rw [hnorm_sq v]
      simpa [hv1] using rayleigh_le_eigMax A v
    exact h2.trans h3
  have hge : eigMax A ≤ (eigMax S) ^ 2 := by
    obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ A
    have h1 : ‖S.toEuclideanLin v‖ ≤ eigMax S := by
      simpa [hv1] using norm_mulVec_le_eigMax_mul hJ hS_psd v
    have h2 : ‖S.toEuclideanLin v‖ ^ 2 ≤ (eigMax S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [hnorm_sq v, hveq] at h2
  exact le_antisymm hle hge

theorem eigMax_cfc_sqrt {J : ℕ} (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) : eigMax (CFC.sqrt A) = Real.sqrt (eigMax A) := by
  have hsq := eigMax_cfc_sqrt_sq hJ hA
  rw [← hsq, Real.sqrt_sq (eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef A))]

/-- Largest eigenvalue of the Moore–Penrose pseudoinverse `G⁻` equals `(orthLambdaMin G)⁻¹` when
`G.PosSemidef`, `G *ᵥ v_J = 0`, and `0 < orthLambdaMin G`. -/
theorem eigMax_covariancePseudoInverse {J : ℕ} (hJ2 : 2 ≤ J) {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) (hGpos : 0 < orthLambdaMin G) :
    eigMax G.covariancePseudoInverse = (orthLambdaMin G)⁻¹ := by
  have hJ : 0 < J := by omega
  have hGG : G * G.covariancePseudoInverse = projJ J :=
    mul_covariancePseudoInverse_eq_projJ_of_pos hJ2 hG hGv hGpos
  have hge : (orthLambdaMin G)⁻¹ ≤ eigMax G.covariancePseudoInverse := by
    obtain ⟨v, hv_orth, hv1, hveq⟩ := exists_unit_mem_vJOrth_eq_orthLambdaMin hJ2 G
    let S₁ := CFC.sqrt G
    let u : EuclideanSpace ℝ (Fin J) := S₁.toEuclideanLin v
    have hS1_herm : S₁.IsHermitian := cfc_sqrt_isHermitian G
    have hu_norm : ‖u‖ ^ 2 = orthLambdaMin G := by
      have h1 := inner_conj_toEuclideanLin_eq hS1_herm (1 : Matrix (Fin J) (Fin J) ℝ) v
      have hconj : S₁ * 1 * S₁ = G := by
        rw [Matrix.mul_one]; exact CFC.sqrt_mul_sqrt_self G hG.nonneg
      rw [hconj, hveq] at h1
      simpa [u, real_inner_self_eq_norm_sq] using h1
    have hquad : ⟪u, G.covariancePseudoInverse.toEuclideanLin u⟫_ℝ = 1 := by
      have h1 := inner_conj_toEuclideanLin_eq hS1_herm G.covariancePseudoInverse v
      have hcomm : S₁ * G.covariancePseudoInverse = G.covariancePseudoInverse * S₁ := by
        have hsqrt : S₁ = cfc Real.sqrt G := by
          rw [show S₁ = CFC.sqrt G from rfl, CFC.sqrt_eq_real_sqrt (a := G) (ha := hG.nonneg),
            cfcₙ_eq_cfc]
        rw [hsqrt]
        exact hG.isHermitian.cfc_mul_eq_mul_cfc hG.isHermitian
          (commute_covariancePseudoInverse G).eq Real.sqrt
      have hconj : S₁ * G.covariancePseudoInverse * S₁ = projJ J := by
        rw [hcomm, Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self G hG.nonneg,
          (commute_covariancePseudoInverse G).symm.eq, hGG]
      have hPv : (projJ J).toEuclideanLin v = v := (projJ_mulVec_eq_self_iff hJ v).mpr hv_orth
      rw [hconj, hPv, real_inner_self_eq_norm_sq, hv1, one_pow] at h1
      exact h1
    have hray := rayleigh_le_eigMax G.covariancePseudoInverse u
    rw [hquad, hu_norm, mul_comm] at hray
    exact (inv_le_iff_one_le_mul₀' hGpos).mpr hray
  have hle : eigMax G.covariancePseudoInverse ≤ (orthLambdaMin G)⁻¹ := by
    refine eigMax_le_of_forall hJ _ fun v ↦ ?_
    let z : EuclideanSpace ℝ (Fin J) := G.covariancePseudoInverse.toEuclideanLin v
    have hz_orth : z ∈ vJOrth J := by
      refine (projJ_mulVec_eq_self_iff hJ z).mp ?_
      dsimp only [z]
      rw [← toEuclideanLin_mul_apply_kl, projJ_mul_covariancePseudoInverse hG.isHermitian hGv]
    have hGz : G.toEuclideanLin z = (projJ J).toEuclideanLin v := by
      dsimp only [z]
      rw [← toEuclideanLin_mul_apply_kl, hGG]
    have hzv : ⟪z, G.toEuclideanLin z⟫_ℝ = ⟪z, v⟫_ℝ := by
      rw [hGz]
      have h1 := inner_toEuclideanLin_transpose (projJ J) z v
      rw [projJ_transpose, (projJ_mulVec_eq_self_iff hJ z).mpr hz_orth] at h1
      exact h1.symm
    have hnorm : orthLambdaMin G * ‖z‖ ≤ ‖v‖ := by
      by_cases hz0 : ‖z‖ = 0
      · simp [hz0, norm_nonneg]
      · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
        have hray := orthLambdaMin_mul_norm_sq_le G hz_orth
        rw [hzv] at hray
        have hcs : ⟪z, v⟫_ℝ ≤ ‖v‖ * ‖z‖ := by
          rw [real_inner_comm]
          exact (le_abs_self _).trans (abs_real_inner_le_norm v z)
        have hmul : (orthLambdaMin G * ‖z‖) * ‖z‖ ≤ ‖v‖ * ‖z‖ := by
          calc (orthLambdaMin G * ‖z‖) * ‖z‖ = orthLambdaMin G * ‖z‖ ^ 2 := by ring
            _ ≤ ⟪z, v⟫_ℝ := hray
            _ ≤ ‖v‖ * ‖z‖ := hcs
        exact le_of_mul_le_mul_right hmul hz_pos
    have hz_le : ‖z‖ ≤ (orthLambdaMin G)⁻¹ * ‖v‖ := by
      refine le_of_mul_le_mul_left ?_ hGpos
      calc orthLambdaMin G * ‖z‖ ≤ ‖v‖ := hnorm
        _ = orthLambdaMin G * ((orthLambdaMin G)⁻¹ * ‖v‖) := by field_simp [hGpos.ne']
    calc ⟪v, G.covariancePseudoInverse.toEuclideanLin v⟫_ℝ
        = ⟪v, z⟫_ℝ := rfl
      _ ≤ ‖v‖ * ‖z‖ := (le_abs_self _).trans (abs_real_inner_le_norm v z)
      _ ≤ ‖v‖ * ((orthLambdaMin G)⁻¹ * ‖v‖) := by gcongr
      _ = (orthLambdaMin G)⁻¹ * ‖v‖ ^ 2 := by ring
  exact le_antisymm hle hge

theorem orthLambdaMin_le_eigMax {J : ℕ} (hJ2 : 2 ≤ J) (A : Matrix (Fin J) (Fin J) ℝ) :
    orthLambdaMin A ≤ eigMax A := by
  obtain ⟨v, _, hv1, hveq⟩ := exists_unit_mem_vJOrth_eq_orthLambdaMin hJ2 A
  rw [← hveq]
  simpa [hv1] using rayleigh_le_eigMax A v

/-- If `G.PosSemidef`, `G *ᵥ v_J = 0`, `0 < orthLambdaMin G`, `H.IsHermitian`, `H *ᵥ v_J = 0`,
and `1 ≤ orthLambdaMin (gammaMatrix G H)`, then `G ≤ H` in the Loewner order. -/
theorem loewner_le_of_one_le_orthLambdaMin_gammaMatrix {J : ℕ} (hJ2 : 2 ≤ J)
    {G H : Matrix (Fin J) (Fin J) ℝ} (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0)
    (hGpos : 0 < orthLambdaMin G) (hH : H.IsHermitian) (hHv : H.mulVec (vJ J).ofLp = 0)
    (hΓ : 1 ≤ orthLambdaMin (gammaMatrix G H)) : G ≤ H := by
  set S₁ := CFC.sqrt G
  set S₂ := CFC.sqrt G.covariancePseudoInverse
  have hΓv : (gammaMatrix G H).mulVec (vJ J).ofLp = 0 :=
    gammaMatrix_mulVec_vJ H hG.isHermitian hGv
  have hP_le : projJ J ≤ gammaMatrix G H := by
    have hloew := orthLambdaMin_smul_projJ_le (gammaMatrix_isHermitian G hH) hΓv
    have hsmul : (1 : ℝ) • projJ J ≤ orthLambdaMin (gammaMatrix G H) • projJ J := by
      rw [Matrix.le_iff]
      have heq : orthLambdaMin (gammaMatrix G H) • projJ J - (1 : ℝ) • projJ J =
          (orthLambdaMin (gammaMatrix G H) - 1) • projJ J := by rw [← sub_smul]
      rw [heq]
      exact (posSemidef_projJ (by omega)).smul (sub_nonneg.mpr hΓ)
    simpa only [one_smul] using hsmul.trans hloew
  rw [Matrix.le_iff] at hP_le ⊢
  have hconj := hP_le.conjTranspose_mul_mul_same S₁
  have hS1_herm : S₁.IsHermitian := cfc_sqrt_isHermitian G
  have hS1S2 : S₁ * S₂ = projJ J := cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse hG hGv hGpos
  have hS2S1 : S₂ * S₁ = projJ J := cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt hG hGv hGpos
  have hPHP : projJ J * H * projJ J = H := by
    rw [projJ_mul_eq_self_of_isHermitian hH hHv, mul_projJ_eq_self_of_mulVec_vJ hHv]
  have hS1PS1 : S₁ * projJ J * S₁ = G := by
    rw [cfc_sqrt_mul_projJ hG hGv, CFC.sqrt_mul_sqrt_self G hG.nonneg]
  have heq : S₁ᴴ * (gammaMatrix G H - projJ J) * S₁ = H - G := by
    rw [hS1_herm.eq, gammaMatrix_def, Matrix.mul_sub, Matrix.sub_mul]
    have ht1 : S₁ * (S₂ * H * S₂) * S₁ = H := by
      calc S₁ * (S₂ * H * S₂) * S₁ = (S₁ * S₂) * H * (S₂ * S₁) := by
            simp only [Matrix.mul_assoc]
        _ = projJ J * H * projJ J := by rw [hS1S2, hS2S1]
        _ = H := hPHP
    rw [ht1, hS1PS1]
  rwa [heq] at hconj

/-- Trace upper bound for the population Hessian:
`orthLambdaMin (hessHEps c ε μ ν v) ≤ (ε * J)⁻¹ ≤ (2 * ε)⁻¹` whenever `2 ≤ J`. -/
theorem orthLambdaMin_hessHEps_le_inv_two_mul_eps {X : Type*} [MeasurableSpace X] {J : ℕ}
    (hJ2 : 2 ≤ J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X)
    [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    orthLambdaMin (hessHEps c ε μ ν v) ≤ (2 * ε)⁻¹ := by
  have hJ : 0 < J := by omega
  let H := hessHEps c ε μ ν v
  have hloew := orthLambdaMin_smul_projJ_le (hessHEps_isHermitian c ε μ ν v)
    (hessHEps_mulVec_vJ hJ c ε μ hν hc_meas v)
  rw [Matrix.le_iff] at hloew
  have htr_nn : 0 ≤ (H - orthLambdaMin H • projJ J).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_nonneg fun i _ ↦ hloew.diag_nonneg
  have htr_proj : (projJ J).trace = (J : ℝ) - 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, projJ_apply, ↓reduceIte]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub, mul_one,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne')]
  have htr_le : orthLambdaMin H * ((J : ℝ) - 1) ≤ H.trace := by
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr_proj] at htr_nn
    linarith
  have htr_H : H.trace ≤ ((J : ℝ) - 1) / (ε * (J : ℝ)) := by
    have hpt : ∀ x : X, (hesshEps c ε ν x v).trace ≤ ((J : ℝ) - 1) / (ε * (J : ℝ)) := fun x ↦ by
      let π := fun j : Fin J ↦ (gibbsWeight c ε ν x v).ofLp j
      have hsum_pi : ∑ j : Fin J, π j = 1 := by
        simpa [π] using gibbsWeight_sum_eq_one c ε hJ hν x v
      have hcs : (1 : ℝ) / (J : ℝ) ≤ ∑ j : Fin J, π j ^ 2 := by
        have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
        have hsq : 0 ≤ ∑ j : Fin J, (π j - (J : ℝ)⁻¹) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hexp : ∑ j : Fin J, (π j - (J : ℝ)⁻¹) ^ 2 =
            ∑ j : Fin J, π j ^ 2 - (1 : ℝ) / (J : ℝ) := by
          have hs : ∀ j : Fin J, (π j - (J : ℝ)⁻¹) ^ 2 =
              π j ^ 2 - 2 * (J : ℝ)⁻¹ * π j + ((J : ℝ)⁻¹) ^ 2 := fun _ ↦ by ring
          simp_rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hsum_pi, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hJpos.ne']
          ring
        linarith
      have htr_x : (hesshEps c ε ν x v).trace = ε⁻¹ * (1 - ∑ j : Fin J, π j ^ 2) := by
        simp only [Matrix.trace, Matrix.diag_apply, hesshEps_def, Matrix.smul_apply,
          Matrix.sub_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.vecMulVec_apply,
          smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← sq]
        change ε⁻¹ * (∑ i : Fin J, π i - ∑ i : Fin J, π i ^ 2) = _
        rw [hsum_pi]
      rw [htr_x]
      have h1sub : 1 - ∑ j : Fin J, π j ^ 2 ≤ ((J : ℝ) - 1) / (J : ℝ) := by
        have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
        calc 1 - ∑ j : Fin J, π j ^ 2 ≤ 1 - 1 / (J : ℝ) := by linarith
          _ = ((J : ℝ) - 1) / (J : ℝ) := by field_simp [hJne]
      calc ε⁻¹ * (1 - ∑ j : Fin J, π j ^ 2) ≤ ε⁻¹ * (((J : ℝ) - 1) / (J : ℝ)) :=
            mul_le_mul_of_nonneg_left h1sub (inv_nonneg.mpr hε.le)
        _ = ((J : ℝ) - 1) / (ε * (J : ℝ)) := by ring
    have hint_diag : ∀ i : Fin J, Integrable (fun x ↦ hesshEps c ε ν x v i i) μ :=
      fun i ↦ integrable_hesshEps hJ c ε μ hν hc_meas v i i
    have htr_eq : H.trace = ∫ x, (hesshEps c ε ν x v).trace ∂μ := by
      simp only [Matrix.trace, Matrix.diag_apply, H, hessHEps_apply]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_diag i]
    rw [htr_eq]
    calc ∫ x, (hesshEps c ε ν x v).trace ∂μ
        ≤ ∫ _x : X, ((J : ℝ) - 1) / (ε * (J : ℝ)) ∂μ :=
          integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint_diag i)
            (integrable_const _) hpt
      _ = ((J : ℝ) - 1) / (ε * (J : ℝ)) := by simp
  have hJ_le_2 : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
  have hJm1_pos : (0 : ℝ) < (J : ℝ) - 1 := by linarith
  have hle_J : orthLambdaMin H ≤ (ε * (J : ℝ))⁻¹ := by
    refine le_of_mul_le_mul_right ?_ hJm1_pos
    calc orthLambdaMin H * ((J : ℝ) - 1) ≤ H.trace := htr_le
      _ ≤ ((J : ℝ) - 1) / (ε * (J : ℝ)) := htr_H
      _ = (ε * (J : ℝ))⁻¹ * ((J : ℝ) - 1) := by ring
  exact hle_J.trans (inv_anti₀ (by positivity) (by nlinarith))

end WhitenedSpectral

/-! ### 2. Whitened Objective Calculus & Uniform Bounds -/

section WhitenedCalculus

/-- Whitened gradient `∇H̃_ε(u) = G_*⁻^{1/2} ∇H_ε(G_*⁻^{1/2} u)`. -/
noncomputable def gradHTilde {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    EuclideanSpace ℝ (Fin J) :=
  (CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin
    (gradHEps c ε μ ν
      ((CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin u))

/-- Whitened Hessian `∇²H̃_ε(u) = G_*⁻^{1/2} ∇²H_ε(G_*⁻^{1/2} u) G_*⁻^{1/2}`. -/
noncomputable def hessHTilde {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    Matrix (Fin J) (Fin J) ℝ :=
  let S := CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse
  S * hessHEps c ε μ ν (S.toEuclideanLin u) * S

theorem gradHTilde_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    gradHTilde c ε μ ν vStar u =
      (CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin
        (gradHEps c ε μ ν
          ((CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin u)) := rfl

theorem hessHTilde_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    hessHTilde c ε μ ν vStar u =
      CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse *
        hessHEps c ε μ ν
          ((CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin u) *
        CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse := rfl

theorem hessHTilde_isHermitian {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    (hessHTilde c ε μ ν vStar u).IsHermitian := by
  rw [hessHTilde_def]
  exact isHermitian_sqrt_mul_mul_sqrt _ (hessHEps_isHermitian c ε μ ν _)

theorem hessHTilde_posSemidef {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (μ : Measure X) [IsFiniteMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (vStar u : EuclideanSpace ℝ (Fin J)) :
    (hessHTilde c ε μ ν vStar u).PosSemidef := by
  let S := CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse
  have hS : Sᴴ = S := (cfc_sqrt_isHermitian _).eq
  have hpsd :=
    (hessHEps_posSemidef hJ c hε μ hν hc_meas (S.toEuclideanLin u)).conjTranspose_mul_mul_same S
  rw [hS] at hpsd
  exact hpsd

theorem hTilde_nonneg {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (u : EuclideanSpace ℝ (Fin J)) :
    0 ≤ hTilde c ε μ ν vStar u := by
  rw [hTilde_def, sub_nonneg]
  exact hvStar_min (Set.mem_univ _)

theorem cfc_sqrt_pinv_toEuclideanLin_mem_vJOrth {X : Type*} [MeasurableSpace X] {J : ℕ}
    (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (vStar u : EuclideanSpace ℝ (Fin J)) :
    (CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin u ∈ vJOrth J := by
  refine (projJ_mulVec_eq_self_iff hJ _).mp ?_
  rw [← toEuclideanLin_mul_apply_kl,
    projJ_mul_cfc_sqrt_covariancePseudoInverse
      (gradCov_isHermitian c ε μ ν vStar)
      (gradCov_mulVec_vJ c ε μ hν hν_sum hc_meas vStar)]

theorem cfc_sqrt_pinv_toEuclideanLin_uStar {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    (CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin
        ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar) = vStar := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  rw [← toEuclideanLin_mul_apply_kl,
    cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt
      (gradCov_posSemidef c ε μ hν hν_sum hc_meas vStar)
      (gradCov_mulVec_vJ c ε μ hν hν_sum hc_meas vStar) hGpos,
    (projJ_mulVec_eq_self_iff hJ vStar).mpr hvStar_orth]

theorem hTilde_at_uStar {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    hTilde c ε μ ν vStar ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar) = 0 := by
  rw [hTilde_def, cfc_sqrt_pinv_toEuclideanLin_uStar c ε μ hν hν_sum hc_meas hvStar_orth hGpos,
    sub_self]

theorem gradHTilde_at_uStar {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    gradHTilde c ε μ ν vStar ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar) = 0 := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  rw [gradHTilde_def, cfc_sqrt_pinv_toEuclideanLin_uStar c ε μ hν hν_sum hc_aem hvStar_orth hGpos,
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min, map_zero]

theorem hasGradientAt_hTilde {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (vStar u : EuclideanSpace ℝ (Fin J)) :
    HasGradientAt (hTilde c ε μ ν vStar) (gradHTilde c ε μ ν vStar u) u := by
  let S := CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse
  let L := S.toEuclideanLin.toContinuousLinearMap
  have hS_lin : HasFDerivAt (fun x ↦ S.toEuclideanLin x) L u := L.hasFDerivAt
  have hH := (hasGradientAt_HEps c hε μ hν hν_sum hc_int (S.toEuclideanLin u)).hasFDerivAt
  have hcomp := (hH.comp u hS_lin).sub_const (HEps c ε μ ν vStar)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, L,
    LinearMap.coe_toContinuousLinearMap', gradHTilde_def]
  have hsym := inner_toEuclideanLin_transpose S (gradHEps c ε μ ν (S.toEuclideanLin u)) h
  rw [cfc_sqrt_transpose] at hsym
  exact hsym.symm

theorem hasFDerivAt_gradHTilde {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (vStar u : EuclideanSpace ℝ (Fin J)) :
    HasFDerivAt (gradHTilde c ε μ ν vStar)
      ((hessHTilde c ε μ ν vStar u).toEuclideanLin.toContinuousLinearMap) u := by
  let S := CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse
  let L := S.toEuclideanLin.toContinuousLinearMap
  have hS_lin : HasFDerivAt (fun x ↦ S.toEuclideanLin x) L u := L.hasFDerivAt
  have hg := hasFDerivAt_gradHEps c hε μ hν hν_sum hc_meas (S.toEuclideanLin u)
  have h1 := hg.comp u hS_lin
  have hcomp : HasFDerivAt (fun x ↦ S.toEuclideanLin
      (gradHEps c ε μ ν (S.toEuclideanLin x)))
      (L.comp ((hessHEps c ε μ ν (S.toEuclideanLin u)).toEuclideanLin.toContinuousLinearMap.comp L))
      u := L.hasFDerivAt.comp u h1
  refine hcomp.congr_fderiv ?_
  ext h i
  simp [hessHTilde_def, S, L, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

theorem continuous_hTilde {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (vStar : EuclideanSpace ℝ (Fin J)) : Continuous (hTilde c ε μ ν vStar) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (hasGradientAt_hTilde c hε μ hν hν_sum hc_int vStar u).differentiableAt.continuousAt

theorem continuous_gradHTilde {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (vStar : EuclideanSpace ℝ (Fin J)) : Continuous (gradHTilde c ε μ ν vStar) :=
  continuous_iff_continuousAt.mpr fun u ↦
    (hasFDerivAt_gradHTilde c hε μ hν hν_sum hc_meas vStar u).differentiableAt.continuousAt

/-- `\eqref{eq:boundgradient:Htilde}`:
`‖∇H̃_ε(u)‖ ≤ 2 λ_max(G_*⁻^{1/2})` for all `u`. -/
theorem norm_gradHTilde_le {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (vStar u : EuclideanSpace ℝ (Fin J)) :
    ‖gradHTilde c ε μ ν vStar u‖ ≤
      2 * eigMax (CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse) := by
  let S := CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse
  rw [gradHTilde_def]
  calc ‖S.toEuclideanLin (gradHEps c ε μ ν (S.toEuclideanLin u))‖
      ≤ eigMax S * ‖gradHEps c ε μ ν (S.toEuclideanLin u)‖ :=
        norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef _) _
    _ ≤ eigMax S * 2 :=
        mul_le_mul_of_nonneg_left (norm_gradHEps_le c ε μ hν hν_sum _)
          (eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef _))
    _ = 2 * eigMax S := by ring

/-- `\eqref{eq:boundlambdamax:Htilde}`:
`λ_max(∇² H̃_ε(u)) ≤ ε⁻¹ λ_max(G_*⁻)` for all `u`. -/
theorem eigMax_hessHTilde_le {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (vStar u : EuclideanSpace ℝ (Fin J)) :
    eigMax (hessHTilde c ε μ ν vStar u) ≤
      ε⁻¹ * eigMax (gradCov c ε μ ν vStar).covariancePseudoInverse := by
  let G := gradCov c ε μ ν vStar
  let S := CFC.sqrt G.covariancePseudoInverse
  have hS_herm : S.IsHermitian := cfc_sqrt_isHermitian _
  have hS_psd : S.PosSemidef := cfc_sqrt_posSemidef _
  refine eigMax_le_of_forall hJ _ fun w ↦ ?_
  let z : EuclideanSpace ℝ (Fin J) := S.toEuclideanLin w
  have hquad : ⟪w, (hessHTilde c ε μ ν vStar u).toEuclideanLin w⟫_ℝ =
      ⟪z, (hessHEps c ε μ ν (S.toEuclideanLin u)).toEuclideanLin z⟫_ℝ :=
    (inner_conj_toEuclideanLin_eq hS_herm (hessHEps c ε μ ν (S.toEuclideanLin u)) w).symm
  have hz_norm : ‖z‖ ^ 2 ≤ eigMax G.covariancePseudoInverse * ‖w‖ ^ 2 := by
    have hmul : ‖z‖ ≤ eigMax S * ‖w‖ := norm_mulVec_le_eigMax_mul hJ hS_psd w
    have h1 := pow_le_pow_left₀ (norm_nonneg z) hmul 2
    rw [mul_pow, eigMax_cfc_sqrt_sq hJ (posSemidef_covariancePseudoInverse G)] at h1
    exact h1
  calc ⟪w, (hessHTilde c ε μ ν vStar u).toEuclideanLin w⟫_ℝ
      = ⟪z, (hessHEps c ε μ ν (S.toEuclideanLin u)).toEuclideanLin z⟫_ℝ := hquad
    _ ≤ eigMax (hessHEps c ε μ ν (S.toEuclideanLin u)) * ‖z‖ ^ 2 := rayleigh_le_eigMax _ z
    _ ≤ ε⁻¹ * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (eigMax_hessHEps_le hJ c hε.le μ hν hc_meas _) (sq_nonneg _)
    _ ≤ ε⁻¹ * (eigMax G.covariancePseudoInverse * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hz_norm (inv_nonneg.mpr hε.le)
    _ = (ε⁻¹ * eigMax G.covariancePseudoInverse) * ‖w‖ ^ 2 := by ring

/-- `\eqref{TAYLOR1tildeH}`:
`H̃_ε(u) ≤ (2ε)⁻¹ λ_max(G_*⁻) ‖u - u*‖²` where `u* = G_*^{1/2} v*`. -/
theorem hTilde_le_quad {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (u : EuclideanSpace ℝ (Fin J)) :
    let G := gradCov c ε μ ν vStar
    let uStar := (CFC.sqrt G).toEuclideanLin vStar
    hTilde c ε μ ν vStar u ≤ (2 * ε)⁻¹ * eigMax G.covariancePseudoInverse * ‖u - uStar‖ ^ 2 := by
  dsimp only
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  let G := gradCov c ε μ ν vStar
  let S := CFC.sqrt G.covariancePseudoInverse
  let uStar := (CFC.sqrt G).toEuclideanLin vStar
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hSuStar : S.toEuclideanLin uStar = vStar :=
    cfc_sqrt_pinv_toEuclideanLin_uStar c ε μ hν hν_sum hc_aem hvStar_orth hGpos
  have hdiff : S.toEuclideanLin u - vStar = S.toEuclideanLin (u - uStar) := by
    rw [map_sub, hSuStar]
  have hnorm : ‖S.toEuclideanLin u - vStar‖ ^ 2 ≤
      eigMax G.covariancePseudoInverse * ‖u - uStar‖ ^ 2 := by
    rw [hdiff]
    have hmul : ‖S.toEuclideanLin (u - uStar)‖ ≤ eigMax S * ‖u - uStar‖ :=
      norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G.covariancePseudoInverse) (u - uStar)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rwa [mul_pow, eigMax_cfc_sqrt_sq hJ (posSemidef_covariancePseudoInverse G)] at h1
  calc hTilde c ε μ ν vStar u = HEps c ε μ ν (S.toEuclideanLin u) - HEps c ε μ ν vStar := rfl
    _ ≤ (2 * ε)⁻¹ * ‖S.toEuclideanLin u - vStar‖ ^ 2 :=
        HEps_sub_min_le c hε μ hν hν_sum hc_int hvStar_min (S.toEuclideanLin u)
    _ ≤ (2 * ε)⁻¹ * (eigMax G.covariancePseudoInverse * ‖u - uStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (2 * ε)⁻¹ * eigMax G.covariancePseudoInverse * ‖u - uStar‖ ^ 2 := by ring

end WhitenedCalculus

/-! ### 3. Kurdyka–Łojasiewicz Inequality (`prop:KL`) -/

section KLInequality

/-- Explicit KL constant `\eqref{eq:choicem}`:
`m_ε = ε * orthLambdaMin(G_ε(v*)) * min 1 (ε / 4)`. -/
noncomputable def klLowerConst {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar : EuclideanSpace ℝ (Fin J)) : ℝ :=
  ε * orthLambdaMin (gradCov c ε μ ν vStar) * min 1 (ε / 4)

theorem klLowerConst_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar : EuclideanSpace ℝ (Fin J)) :
    klLowerConst c ε μ ν vStar =
      ε * orthLambdaMin (gradCov c ε μ ν vStar) * min 1 (ε / 4) := rfl

theorem klLowerConst_pos {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) (ν : Fin J → ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    0 < klLowerConst c ε μ ν vStar :=
  mul_pos (mul_pos hε hGpos) (lt_min zero_lt_one (by linarith))

private lemma one_sub_exp_neg_div_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (1 - Real.exp (-b)) / b ≤ (1 - Real.exp (-a)) / a := by
  let φ : ℝ → ℝ := fun t ↦ t * (1 - Real.exp (-a)) - a * (1 - Real.exp (-t))
  have hφ0 : φ a = 0 := by dsimp [φ]; ring
  have hφ' : ∀ t : ℝ, HasDerivAt φ ((1 - Real.exp (-a)) - a * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (1 - Real.exp (-a))) (1 - Real.exp (-a)) t := by
      simpa using (hasDerivAt_id t).mul_const (1 - Real.exp (-a))
    have h2 : HasDerivAt (fun s : ℝ ↦ a * (1 - Real.exp (-s))) (a * Real.exp (-t)) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      simpa using ((hexp.const_sub 1).const_mul a)
    exact h1.sub h2
  have hb_pos : 0 < b := ha.trans_le hab
  have hsub_ge : 0 ≤ (1 - Real.exp (-a)) - a * Real.exp (-a) := by
    have hexp := Real.add_one_le_exp a
    have hmul := mul_le_mul_of_nonneg_left (show 1 + a ≤ Real.exp a by linarith)
      (Real.exp_pos (-a)).le
    rw [mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hmono_φ : MonotoneOn φ (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t _ ↦ (hφ' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ' t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
    rw [(hφ' t).deriv]
    have hta : a ≤ t := (interior_subset ht).1
    have hexp_le : Real.exp (-t) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hta)
    nlinarith [hsub_ge, ha]
  have hφb : 0 ≤ φ b :=
    hφ0 ▸ hmono_φ (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp only [φ] at hφb
  exact (div_le_div_iff₀ hb_pos ha).mpr (by linarith)

/-- Local self-concordant lower bound `\eqref{eq:LocalConvexitytildeH}`:
`((1 - exp(-δ)) / δ) ⟪u - u*, ∇² H̃_ε(u*)(u - u*)⟫ ≤ ⟪∇H̃_ε(u), u - u*⟫` where
`δ = (√2 / ε) λ_max(G_*⁻^{1/2}) ‖u - u*‖`. -/
theorem localStrongConvexity_hTilde {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    {u : EuclideanSpace ℝ (Fin J)}
    (hu : u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar)
    (hu_orth : u ∈ vJOrth J) :
    let G := gradCov c ε μ ν vStar
    let S := CFC.sqrt G.covariancePseudoInverse
    let uStar := (CFC.sqrt G).toEuclideanLin vStar
    let δ := (Real.sqrt 2 / ε) * eigMax S * ‖u - uStar‖
    ((1 - Real.exp (-δ)) / δ) *
        ⟪u - uStar, (S * hessHEps c ε μ ν vStar * S).toEuclideanLin (u - uStar)⟫_ℝ ≤
      ⟪gradHTilde c ε μ ν vStar u, u - uStar⟫_ℝ := by
  dsimp only
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  let G := gradCov c ε μ ν vStar
  let S := CFC.sqrt G.covariancePseudoInverse
  let uStar := (CFC.sqrt G).toEuclideanLin vStar
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  have hSuStar : S.toEuclideanLin uStar = vStar :=
    cfc_sqrt_pinv_toEuclideanLin_uStar c ε μ hν hν_sum hc_aem hvStar_orth hGpos
  have hSv_ne : S.toEuclideanLin u ≠ vStar := by
    intro heq
    apply hu
    have h1 := congrArg (CFC.sqrt G).toEuclideanLin heq
    rw [← toEuclideanLin_mul_apply_kl,
      cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse
        (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
        (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos,
      (projJ_mulVec_eq_self_iff hJ u).mpr hu_orth] at h1
    exact h1
  have hlsc := localStrongConvexity_HEps c hε μ hν hν_sum hc_int hgrad0 (S.toEuclideanLin u)
  have hdiff : S.toEuclideanLin u - vStar = S.toEuclideanLin (u - uStar) := by
    rw [map_sub, hSuStar]
  have hδv_pos : 0 < (Real.sqrt 2 / ε) * ‖S.toEuclideanLin u - vStar‖ :=
    mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) hε)
      (norm_pos_iff.mpr (sub_ne_zero.mpr hSv_ne))
  have hδv_le : (Real.sqrt 2 / ε) * ‖S.toEuclideanLin u - vStar‖ ≤
      (Real.sqrt 2 / ε) * eigMax S * ‖u - uStar‖ := by
    rw [hdiff, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G.covariancePseudoInverse) _)
      (by positivity)
  have hmono_phi := one_sub_exp_neg_div_antitone hδv_pos hδv_le
  have hquad_eq :
      ⟪S.toEuclideanLin u - vStar,
        (hessHEps c ε μ ν vStar).toEuclideanLin (S.toEuclideanLin u - vStar)⟫_ℝ =
      ⟪u - uStar, (S * hessHEps c ε μ ν vStar * S).toEuclideanLin (u - uStar)⟫_ℝ := by
    rw [hdiff]
    exact inner_conj_toEuclideanLin_eq (cfc_sqrt_isHermitian _) _ (u - uStar)
  have hquad_nn : 0 ≤
      ⟪S.toEuclideanLin u - vStar,
        (hessHEps c ε μ ν vStar).toEuclideanLin (S.toEuclideanLin u - vStar)⟫_ℝ :=
    posSemidef_inner_nonneg_kl (hessHEps_posSemidef hJ c hε.le μ hν hc_aem vStar) _
  have hgrad_eq : ⟪gradHEps c ε μ ν (S.toEuclideanLin u), S.toEuclideanLin u - vStar⟫_ℝ =
      ⟪gradHTilde c ε μ ν vStar u, u - uStar⟫_ℝ := by
    rw [hdiff, gradHTilde_def]
    have h1 := inner_toEuclideanLin_transpose S
      (gradHEps c ε μ ν (S.toEuclideanLin u)) (u - uStar)
    rw [cfc_sqrt_transpose] at h1
    exact h1.symm
  rw [← hgrad_eq, ← hquad_eq]
  exact (mul_le_mul_of_nonneg_right hmono_phi hquad_nn).trans hlsc

/-- Near-minimizer quadratic lower bound on `H_ε(v) - H_ε(v*)`:
if `‖v - v*‖ ≤ ε / √2` with `v ∈ vJOrth J`,
`(1 / 8) * orthLambdaMin (∇² H_ε(v*)) * ‖v - v*‖² ≤ H_ε(v) - H_ε(v*)`. -/
theorem HEps_sub_min_ge_near {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ2 : 2 ≤ J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    {v : EuclideanSpace ℝ (Fin J)} (hv_orth : v ∈ vJOrth J)
    (hv_le : ‖v - vStar‖ ≤ ε / Real.sqrt 2) :
    (1 / 8 : ℝ) * orthLambdaMin (hessHEps c ε μ ν vStar) * ‖v - vStar‖ ^ 2 ≤
      HEps c ε μ ν v - HEps c ε μ ν vStar := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let w := v - vStar
  by_cases hw0 : w = 0
  · have hveq : v = vStar := sub_eq_zero.mp hw0
    subst hveq; simp
  have hw_orth : w ∈ vJOrth J := (vJOrth J).sub_mem hv_orth hvStar_orth
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  let φ : ℝ → ℝ := fun t ↦ HEps c ε μ ν (vStar + t • w) - HEps c ε μ ν vStar
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪gradHEps c ε μ ν (vStar + t • w), w⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ vStar + s • w) w t :=
      (((hasDerivAt_id t).smul_const w).const_add vStar).congr_deriv (by simp)
    have hg := ((hasGradientAt_HEps c hε μ hν hν_sum hc_int
      (vStar + t • w)).hasFDerivAt.comp_hasDerivAt t hline).sub_const (HEps c ε μ ν vStar)
    exact hg.congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])
  have hδ_le1 : (Real.sqrt 2 / ε) * ‖w‖ ≤ 1 := by
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc (Real.sqrt 2 / ε) * ‖w‖ ≤ (Real.sqrt 2 / ε) * (ε / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
      _ = 1 := by field_simp [hε.ne', hsqrt2.ne']
  have hhalf_lt : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
    have h3 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    have hsum : ∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / ↑i.factorial = 5 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]; ring
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith
    have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hexp1
    linarith
  have hφ_slope : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      (1 / 4 : ℝ) * orthLambdaMin (hessHEps c ε μ ν vStar) * ‖w‖ ^ 2 ≤
        ⟪gradHEps c ε μ ν (vStar + t • w), w⟫_ℝ := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have htw_ne : t • w ≠ 0 := smul_ne_zero ht_pos.ne' hw0
    have hlsc := localStrongConvexity_HEps c hε μ hν hν_sum hc_int hgrad0 (vStar + t • w)
    rw [add_sub_cancel_left] at hlsc
    let δt := (Real.sqrt 2 / ε) * ‖t • w‖
    have hδt_pos : 0 < δt :=
      mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) hε) (norm_pos_iff.mpr htw_ne)
    have hδt_le1 : δt ≤ 1 := by
      dsimp only [δt]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have h1 : t * ((Real.sqrt 2 / ε) * ‖w‖) ≤ 1 * 1 :=
        mul_le_mul ht.2 hδ_le1 (by positivity) zero_le_one
      linarith
    have hexp_bound : (1 / 2 : ℝ) ≤ (1 - Real.exp (-δt)) / δt :=
      hhalf_lt.trans (by simpa using one_sub_exp_neg_div_antitone hδt_pos hδt_le1)
    have hray : orthLambdaMin (hessHEps c ε μ ν vStar) * ‖w‖ ^ 2 ≤
        ⟪w, (hessHEps c ε μ ν vStar).toEuclideanLin w⟫_ℝ :=
      orthLambdaMin_mul_norm_sq_le _ hw_orth
    have hinner_t : ⟪gradHEps c ε μ ν (vStar + t • w), t • w⟫_ℝ =
        t * ⟪gradHEps c ε μ ν (vStar + t • w), w⟫_ℝ := by
      rw [inner_smul_right]
    have hquad_t : ⟪t • w, (hessHEps c ε μ ν vStar).toEuclideanLin (t • w)⟫_ℝ =
        t ^ 2 * ⟪w, (hessHEps c ε μ ν vStar).toEuclideanLin w⟫_ℝ := by
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
    rw [hinner_t, hquad_t] at hlsc
    have hdiv_t : ((1 - Real.exp (-δt)) / δt) *
        (t * ⟪w, (hessHEps c ε μ ν vStar).toEuclideanLin w⟫_ℝ) ≤
        ⟪gradHEps c ε μ ν (vStar + t • w), w⟫_ℝ := by
      refine le_of_mul_le_mul_left ?_ ht_pos
      linarith
    have hH_pos : 0 < orthLambdaMin (hessHEps c ε μ ν vStar) :=
      orthLambdaMin_hessHEps_pos hJ2 c hε μ hν hc_aem vStar
    have hquad_nn : 0 ≤ ⟪w, (hessHEps c ε μ ν vStar).toEuclideanLin w⟫_ℝ :=
      (mul_nonneg hH_pos.le (sq_nonneg _)).trans hray
    have hprod_le : (1 / 2 : ℝ) * ((1 / 2 : ℝ) *
          (orthLambdaMin (hessHEps c ε μ ν vStar) * ‖w‖ ^ 2)) ≤
        ((1 - Real.exp (-δt)) / δt) *
          (t * ⟪w, (hessHEps c ε μ ν vStar).toEuclideanLin w⟫_ℝ) := by
      refine mul_le_mul hexp_bound ?_ (by positivity) (by linarith)
      exact mul_le_mul ht.1 hray (by positivity) ht_pos.le
    calc (1 / 4 : ℝ) * orthLambdaMin (hessHEps c ε μ ν vStar) * ‖w‖ ^ 2
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) *
            (orthLambdaMin (hessHEps c ε μ ν vStar) * ‖w‖ ^ 2)) := by ring
      _ ≤ ((1 - Real.exp (-δt)) / δt) *
            (t * ⟪w, (hessHEps c ε μ ν vStar).toEuclideanLin w⟫_ℝ) := hprod_le
      _ ≤ ⟪gradHEps c ε μ ν (vStar + t • w), w⟫_ℝ := hdiv_t
  have hφ_nonneg : 0 ≤ φ (1 / 2) := sub_nonneg.mpr (hvStar_min (Set.mem_univ _))
  let C := (1 / 4 : ℝ) * orthLambdaMin (hessHEps c ε μ ν vStar) * ‖w‖ ^ 2
  let ψ : ℝ → ℝ := fun t ↦ φ t - C * (t - 1 / 2)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (⟪gradHEps c ε μ ν (vStar + t • w), w⟫_ℝ - C) t :=
    fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ C * (s - 1 / 2)) C t :=
        (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul C).congr_deriv (by ring)
      exact (hφ_deriv t).sub hlin
  have hψ_mono : MonotoneOn ψ (Set.Icc (1 / 2 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1)
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
    rw [(hψ_deriv t).deriv]
    exact sub_nonneg.mpr (hφ_slope t (interior_subset ht))
  have h12 := hψ_mono (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have hφ1 : φ 1 = HEps c ε μ ν v - HEps c ε μ ν vStar := by simp [φ, w]
  dsimp only [ψ] at h12
  rw [hφ1] at h12
  have hC_eq :
      C * (1 - 1 / 2) = (1 / 8 : ℝ) * orthLambdaMin (hessHEps c ε μ ν vStar) * ‖w‖ ^ 2 := by
    dsimp only [C]; ring
  have hC0 : C * (1 / 2 - 1 / 2) = 0 := by ring
  linarith [hφ_nonneg, h12, hC_eq, hC0]

/-- Far-field radial lower bound on `H_ε(v) - H_ε(v*)`:
for `ε / √2 ≤ ‖v - v*‖` with `v ∈ vJOrth J`,
`(ε² / 16) * orthLambdaMin (∇² H_ε(v*)) ≤ H_ε(v) - H_ε(v*)`. -/
theorem HEps_sub_min_ge_far {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ2 : 2 ≤ J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    {v : EuclideanSpace ℝ (Fin J)} (hv_orth : v ∈ vJOrth J)
    (hv_ge : ε / Real.sqrt 2 ≤ ‖v - vStar‖) :
    (ε ^ 2 / 16) * orthLambdaMin (hessHEps c ε μ ν vStar) ≤
      HEps c ε μ ν v - HEps c ε μ ν vStar := by
  have hJ : 0 < J := by omega
  let w := v - vStar
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_pos : 0 < ε / Real.sqrt 2 := div_pos hε hsqrt2
  have hw_pos : 0 < ‖w‖ := hr_pos.trans_le hv_ge
  let s : ℝ := (ε / Real.sqrt 2) / ‖w‖
  have hs_pos : 0 < s := div_pos hr_pos hw_pos
  have hs_le1 : s ≤ 1 := (div_le_one hw_pos).mpr hv_ge
  let vs : EuclideanSpace ℝ (Fin J) := vStar + s • w
  have hvs_orth : vs ∈ vJOrth J :=
    (vJOrth J).add_mem hvStar_orth ((vJOrth J).smul_mem s ((vJOrth J).sub_mem hv_orth hvStar_orth))
  have hvs_norm : ‖vs - vStar‖ = ε / Real.sqrt 2 := by
    rw [show vs - vStar = s • w from by simp [vs], norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    dsimp only [s]
    field_simp [hw_pos.ne']
  have hnear := HEps_sub_min_ge_near hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min hvs_orth
    hvs_norm.le
  rw [hvs_norm, div_pow, Real.sq_sqrt (by norm_num)] at hnear
  have hnear' : (ε ^ 2 / 16) * orthLambdaMin (hessHEps c ε μ ν vStar) ≤
      HEps c ε μ ν vs - HEps c ε μ ν vStar := by linarith [hnear]
  have hconv : HEps c ε μ ν vs ≤ (1 - s) * HEps c ε μ ν vStar + s * HEps c ε μ ν v := by
    have hvs_eq : vs = (1 - s) • vStar + s • v := by dsimp only [vs, w]; module
    rw [hvs_eq]
    exact (convexOn_univ_HEps hJ c hε μ hν hc_int).2 (Set.mem_univ vStar) (Set.mem_univ v)
      (sub_nonneg.mpr hs_le1) hs_pos.le (by ring)
  have hmono : HEps c ε μ ν vs - HEps c ε μ ν vStar ≤
      s * (HEps c ε μ ν v - HEps c ε μ ν vStar) := by linarith
  have hmin_nn : 0 ≤ HEps c ε μ ν v - HEps c ε μ ν vStar :=
    sub_nonneg.mpr (hvStar_min (Set.mem_univ v))
  have hs_mul : s * (HEps c ε μ ν v - HEps c ε μ ν vStar) ≤
      HEps c ε μ ν v - HEps c ε μ ν vStar :=
    mul_le_of_le_one_left hmin_nn hs_le1
  exact hnear'.trans (hmono.trans hs_mul)

private lemma norm_gradHEps_le_inv_eps_mul_norm_sub {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar) (v : EuclideanSpace ℝ (Fin J)) :
    ‖gradHEps c ε μ ν v‖ ≤ ε⁻¹ * ‖v - vStar‖ := by
  have hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  set z := gradHEps c ε μ ν v
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; positivity
  let u : EuclideanSpace ℝ (Fin J) := ‖z‖⁻¹ • z
  have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have huz : ⟪u, z⟫_ℝ = ‖z‖ := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    have hzne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    field_simp [hzne]
  let w := v - vStar
  let g : ℝ → ℝ := fun t ↦ ⟪u, gradHEps c ε μ ν (vStar + t • w)⟫_ℝ - (ε⁻¹ * ‖w‖) * t
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (⟪u, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ - ε⁻¹ * ‖w‖) t :=
    fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ vStar + s • w) w t :=
        (((hasDerivAt_id t).smul_const w).const_add vStar).congr_deriv (by simp)
      have hd1 := (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_aem
        (vStar + t • w)).comp_hasDerivAt t hline
      have hd2 : HasDerivAt (fun s : ℝ ↦ ⟪u, gradHEps c ε μ ν (vStar + s • w)⟫_ℝ)
          ⟪u, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ t :=
        (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt t hd1
      have hlin : HasDerivAt (fun s : ℝ ↦ (ε⁻¹ * ‖w‖) * s) (ε⁻¹ * ‖w‖) t := by
        simpa using (hasDerivAt_id t).const_mul (ε⁻¹ * ‖w‖)
      exact hd2.sub hlin
  have hg_anti : AntitoneOn g (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
    rw [(hg_deriv t).deriv]
    have hpsd := hessHEps_posSemidef hJ c hε.le μ hν hc_aem (vStar + t • w)
    have heig := eigMax_hessHEps_le hJ c hε.le μ hν hc_aem (vStar + t • w)
    have hcs : ⟪u, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ ≤ ε⁻¹ * ‖w‖ := by
      calc ⟪u, (hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w⟫_ℝ
          ≤ ‖u‖ * ‖(hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ = ‖(hessHEps c ε μ ν (vStar + t • w)).toEuclideanLin w‖ := by rw [hu1, one_mul]
        _ ≤ eigMax (hessHEps c ε μ ν (vStar + t • w)) * ‖w‖ :=
            norm_mulVec_le_eigMax_mul hJ hpsd w
        _ ≤ ε⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right heig (norm_nonneg w)
    linarith
  have h10 := hg_anti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hg0 : g 0 = 0 := by simp [g, hgrad0]
  have hg1 : g 1 = ‖z‖ - ε⁻¹ * ‖w‖ := by simp [g, w, z, huz]
  linarith

private lemma kl_dims_and_aem {X : Type*} [MeasurableSpace X] {J : ℕ} {c : X → Fin J → ℝ}
    {ε : ℝ} {μ : Measure X} {ν : Fin J → ℝ} (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    (2 ≤ J ∧ 0 < J) ∧ ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
  ⟨⟨two_le_of_orthLambdaMin_pos hGpos, by have := two_le_of_orthLambdaMin_pos hGpos; omega⟩,
    fun j ↦ (hc_int j).aestronglyMeasurable⟩

private lemma cfc_sqrt_pinv_ne_vStar_kl {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar u : EuclideanSpace ℝ (Fin J)}
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) (hu_orth : u ∈ vJOrth J)
    (hu_ne : u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar) :
    (CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin u ≠ vStar := by
  intro heq
  apply hu_ne
  have h1 := congrArg (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin heq
  rwa [← toEuclideanLin_mul_apply_kl,
    cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse
      (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
      (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos,
    (projJ_mulVec_eq_self_iff hJ u).mpr hu_orth] at h1

/-- Global explicit upper bound for the KL functional `‖∇H̃_ε(u)‖² + ‖∇H̃_ε(u)‖² / H̃_ε(u)`
on `vJOrth J \ {u*}` (requiring only `0 < orthLambdaMin G_*`). -/
theorem kl_upper_bound {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    ∃ M > 0, ∀ u ∈ vJOrth J,
      u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar →
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ≤ M := by
  obtain ⟨⟨hJ2, hJ⟩, hc_aem⟩ := kl_dims_and_aem hc_int hGpos
  let G := gradCov c ε μ ν vStar
  let S := CFC.sqrt G.covariancePseudoInverse
  let lH := orthLambdaMin (hessHEps c ε μ ν vStar)
  have hlH_pos : 0 < lH := orthLambdaMin_hessHEps_pos hJ2 c hε μ hν hc_aem vStar
  have hGinv_nn : 0 ≤ eigMax G.covariancePseudoInverse :=
    eigMax_nonneg_of_posSemidef hJ (posSemidef_covariancePseudoInverse G)
  let M : ℝ := 4 * eigMax G.covariancePseudoInverse +
    (64 / ε ^ 2) * (eigMax G.covariancePseudoInverse / lH) + 1
  refine ⟨M, by positivity, fun u hu_orth hu_ne ↦ ?_⟩
  let v := S.toEuclideanLin u
  have hv_orth : v ∈ vJOrth J :=
    cfc_sqrt_pinv_toEuclideanLin_mem_vJOrth hJ c ε μ hν hν_sum hc_aem vStar u
  have hv_ne : v ≠ vStar :=
    cfc_sqrt_pinv_ne_vStar_kl hJ c ε μ hν hν_sum hc_aem hGpos hu_orth hu_ne
  have hgrad_sq1 : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 ≤ 4 * eigMax G.covariancePseudoInverse := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradHTilde_le hJ c ε μ hν hν_sum vStar u) 2
    rwa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      eigMax_cfc_sqrt_sq hJ (posSemidef_covariancePseudoInverse G)] at h1
  have hgrad_sq2 : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 ≤
      eigMax G.covariancePseudoInverse * ‖gradHEps c ε μ ν v‖ ^ 2 := by
    rw [gradHTilde_def]
    have hmul : ‖S.toEuclideanLin (gradHEps c ε μ ν v)‖ ≤ eigMax S * ‖gradHEps c ε μ ν v‖ :=
      norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G.covariancePseudoInverse) _
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rwa [mul_pow, eigMax_cfc_sqrt_sq hJ (posSemidef_covariancePseudoInverse G)] at h1
  have hratio_le : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ≤
      (64 / ε ^ 2) * (eigMax G.covariancePseudoInverse / lH) := by
    by_cases hv_near : ‖v - vStar‖ ≤ ε / Real.sqrt 2
    · have hH_lb := HEps_sub_min_ge_near hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min
        hv_orth hv_near
      have hv_pos : 0 < ‖v - vStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)
      have hH_pos : 0 < (1 / 8 : ℝ) * lH * ‖v - vStar‖ ^ 2 := by positivity
      have hgrad_lip := norm_gradHEps_le_inv_eps_mul_norm_sub c hε μ hν hν_sum hc_int hvStar_min v
      have hnum : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 ≤
          eigMax G.covariancePseudoInverse * (ε⁻¹ * ‖v - vStar‖) ^ 2 :=
        hgrad_sq2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hgrad_lip 2) hGinv_nn)
      have hdiv_le : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ≤
          (eigMax G.covariancePseudoInverse * (ε⁻¹ * ‖v - vStar‖) ^ 2) /
            ((1 / 8 : ℝ) * lH * ‖v - vStar‖ ^ 2) :=
        div_le_div₀ (by positivity) hnum hH_pos (by simpa [hTilde_def] using hH_lb)
      refine hdiv_le.trans ?_
      have hsimp : (eigMax G.covariancePseudoInverse * (ε⁻¹ * ‖v - vStar‖) ^ 2) /
          ((1 / 8 : ℝ) * lH * ‖v - vStar‖ ^ 2) =
          (8 / ε ^ 2) * (eigMax G.covariancePseudoInverse / lH) := by
        field_simp [hε.ne', hlH_pos.ne', hv_pos.ne']
      rw [hsimp]
      have hfac : 0 ≤ (1 / ε ^ 2) * (eigMax G.covariancePseudoInverse / lH) :=
        mul_nonneg (by positivity) (div_nonneg hGinv_nn hlH_pos.le)
      have h8_le_64 : (8 / ε ^ 2) * (eigMax G.covariancePseudoInverse / lH) ≤
          (64 / ε ^ 2) * (eigMax G.covariancePseudoInverse / lH) := by
        have hsub : (64 / ε ^ 2) * (eigMax G.covariancePseudoInverse / lH) -
            (8 / ε ^ 2) * (eigMax G.covariancePseudoInverse / lH) =
            56 * ((1 / ε ^ 2) * (eigMax G.covariancePseudoInverse / lH)) := by ring
        linarith
      exact h8_le_64
    · push Not at hv_near
      have hH_lb := HEps_sub_min_ge_far hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min
        hv_orth hv_near.le
      have hH_pos : 0 < (ε ^ 2 / 16) * lH := by positivity
      have hdiv_le : ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ≤
          (4 * eigMax G.covariancePseudoInverse) / ((ε ^ 2 / 16) * lH) :=
        div_le_div₀ (by positivity) hgrad_sq1 hH_pos (by simpa [hTilde_def] using hH_lb)
      refine hdiv_le.trans_eq ?_
      field_simp [hε.ne', hlH_pos.ne']
      ring
  linarith

private lemma one_sub_exp_neg_sqrt_two_gt :
    (1 / Real.sqrt 2 : ℝ) < 1 - Real.exp (-Real.sqrt 2) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hexp_gt : 2 + Real.sqrt 2 < Real.exp (Real.sqrt 2) := by
    have h4 := Real.sum_le_exp_of_nonneg hsqrt2_pos.le 4
    have hterm3 : 0 < (Real.sqrt 2) ^ 3 / 6 := by positivity
    have hsum4 : ∑ i ∈ Finset.range 4, (Real.sqrt 2) ^ i / ↑i.factorial =
        2 + Real.sqrt 2 + (Real.sqrt 2) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    linarith
  have hexp_pos : 0 < Real.exp (Real.sqrt 2) := Real.exp_pos _
  have hinv_lt : Real.exp (-Real.sqrt 2) < (2 + Real.sqrt 2)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_lt_inv₀ hexp_pos (by positivity)).mpr hexp_gt
  have hid : (2 + Real.sqrt 2)⁻¹ = 1 - 1 / Real.sqrt 2 := by
    have hmul : (2 + Real.sqrt 2) * (1 - 1 / Real.sqrt 2) = 1 := by
      field_simp [hsqrt2_pos.ne']
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact inv_eq_of_mul_eq_one_right hmul
  linarith

private lemma one_sub_exp_neg_sqrt_two_div_gt :
    (1 / 2 : ℝ) < (1 - Real.exp (-Real.sqrt 2)) / Real.sqrt 2 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 := one_sub_exp_neg_sqrt_two_gt
  calc (1 / 2 : ℝ) = (1 / Real.sqrt 2) / Real.sqrt 2 := by
        field_simp [hsqrt2_pos.ne']
        rw [Real.sq_sqrt (by norm_num)]
    _ < (1 - Real.exp (-Real.sqrt 2)) / Real.sqrt 2 := by gcongr

private lemma one_sub_exp_neg_sqrt_two_sq_gt :
    (1 / 2 : ℝ) < (1 - Real.exp (-Real.sqrt 2)) ^ 2 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 := one_sub_exp_neg_sqrt_two_gt
  have hpos1 : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 < (1 - Real.exp (-Real.sqrt 2)) ^ 2 :=
    pow_lt_pow_left₀ h1 hpos1.le (by norm_num)
  have hid : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- **Proposition `prop:KL` (`\eqref{eq:KL}` and `\eqref{eq:choicem}`)**:
under `0 < orthLambdaMin G_*` and `1 ≤ orthLambdaMin Γ_*`, there exists `M > m_ε` such that
`m_ε ≤ ‖∇H̃_ε(u)‖² + ‖∇H̃_ε(u)‖² / H̃_ε(u) ≤ M` for all `u ∈ ⟨v_J⟩ᗮ` with `u ≠ u*`, where
`m_ε = klLowerConst c ε μ ν vStar = ε * orthLambdaMin G_* * min 1 (ε / 4)`. -/
theorem kl_inequality_of_one_le_gamma {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_ge1 : 1 ≤ orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) :
    ∃ M : ℝ, klLowerConst c ε μ ν vStar < M ∧
      ∀ u ∈ vJOrth J, u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar →
        klLowerConst c ε μ ν vStar ≤
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
            ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ∧
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ≤ M := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let G := gradCov c ε μ ν vStar
  let H := hessHEps c ε μ ν vStar
  let S := CFC.sqrt G.covariancePseudoInverse
  let uStar := (CFC.sqrt G).toEuclideanLin vStar
  let m := klLowerConst c ε μ ν vStar
  obtain ⟨M₀, _, hM₀⟩ := kl_upper_bound c hε μ hν hν_sum hc_int hvStar_orth hvStar_min hGpos
  refine ⟨max M₀ (m + 1), lt_of_lt_of_le (lt_add_one m) (le_max_right _ _), fun u hu hu_ne ↦ ?_⟩
  refine ⟨?_, (hM₀ u hu hu_ne).trans (le_max_left _ _)⟩
  have hGH : G ≤ H := loewner_le_of_one_le_orthLambdaMin_gammaMatrix hJ2
    (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
    (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos
    (hessHEps_isHermitian c ε μ ν vStar) (hessHEps_mulVec_vJ hJ c ε μ hν hc_aem vStar) hΓ_ge1
  have hlmin_G_le_H : orthLambdaMin G ≤ orthLambdaMin H := by
    refine le_orthLambdaMin_of_forall_vJOrth hJ2 H fun w hw ↦ ?_
    refine (orthLambdaMin_mul_norm_sq_le G hw).trans ?_
    rw [Matrix.le_iff] at hGH
    have hquad := posSemidef_inner_nonneg_kl hGH w
    rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hquad
    linarith
  have hlmin_H_le : orthLambdaMin H ≤ (2 * ε)⁻¹ :=
    orthLambdaMin_hessHEps_le_inv_two_mul_eps hJ2 c hε μ hν hc_aem vStar
  have heps_G_le : ε * orthLambdaMin G ≤ 1 / 2 := by
    have h1 : orthLambdaMin G ≤ (2 * ε)⁻¹ := hlmin_G_le_H.trans hlmin_H_le
    calc ε * orthLambdaMin G ≤ ε * (2 * ε)⁻¹ := mul_le_mul_of_nonneg_left h1 hε.le
      _ = 1 / 2 := by field_simp [hε.ne']
  have hm_le_half : m ≤ 1 / 2 := calc
    m = (ε * orthLambdaMin G) * min 1 (ε / 4) := rfl
    _ ≤ (ε * orthLambdaMin G) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hε.le hGpos.le)
    _ ≤ 1 / 2 := by linarith
  have hm_le_eps : m ≤ ε ^ 2 * orthLambdaMin G / 4 := calc
    m = (ε * orthLambdaMin G) * min 1 (ε / 4) := rfl
    _ ≤ (ε * orthLambdaMin G) * (ε / 4) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hε.le hGpos.le)
    _ = ε ^ 2 * orthLambdaMin G / 4 := by ring
  have hlsc := localStrongConvexity_hTilde c hε μ hν hν_sum hc_int hvStar_orth hvStar_min hGpos
    hu_ne hu
  have hΓ_lb : ‖u - uStar‖ ^ 2 ≤
      ⟪u - uStar, (S * H * S).toEuclideanLin (u - uStar)⟫_ℝ := by
    have huStar_orth : uStar ∈ vJOrth J := by
      refine (projJ_mulVec_eq_self_iff hJ _).mp ?_
      rw [← toEuclideanLin_mul_apply_kl,
        projJ_mul_cfc_sqrt (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
          (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar)]
    have hdiff_orth : u - uStar ∈ vJOrth J := (vJOrth J).sub_mem hu huStar_orth
    have h1 := orthLambdaMin_mul_norm_sq_le (gammaMatrix G H) hdiff_orth
    have hsmul : 1 * ‖u - uStar‖ ^ 2 ≤ orthLambdaMin (gammaMatrix G H) * ‖u - uStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hΓ_ge1 (sq_nonneg _)
    simpa [gammaMatrix_def] using hsmul.trans h1
  let δ := (Real.sqrt 2 / ε) * eigMax S * ‖u - uStar‖
  have hS_pos : 0 < eigMax S := by
    have hsq := eigMax_cfc_sqrt_sq hJ (posSemidef_covariancePseudoInverse G)
    rw [eigMax_covariancePseudoInverse hJ2 (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
      (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos] at hsq
    have hsq_pos : 0 < (eigMax S) ^ 2 := hsq ▸ inv_pos.mpr hGpos
    exact lt_of_le_of_ne (eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef _))
      (fun h0 ↦ by rw [← h0] at hsq_pos; simp at hsq_pos)
  have hu_pos : 0 < ‖u - uStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
  have hδ_pos : 0 < δ := by positivity
  have hexp_num_pos : 0 < 1 - Real.exp (-δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ_pos))
  have hgrad_lb : ((1 - Real.exp (-δ)) / δ) * ‖u - uStar‖ ≤ ‖gradHTilde c ε μ ν vStar u‖ := by
    have h1 : ((1 - Real.exp (-δ)) / δ) * ‖u - uStar‖ ^ 2 ≤
        ⟪gradHTilde c ε μ ν vStar u, u - uStar⟫_ℝ :=
      (mul_le_mul_of_nonneg_left hΓ_lb (div_nonneg hexp_num_pos.le hδ_pos.le)).trans hlsc
    have hcs : ⟪gradHTilde c ε μ ν vStar u, u - uStar⟫_ℝ ≤
        ‖gradHTilde c ε μ ν vStar u‖ * ‖u - uStar‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    refine le_of_mul_le_mul_right ?_ hu_pos
    calc ((1 - Real.exp (-δ)) / δ * ‖u - uStar‖) * ‖u - uStar‖
        = ((1 - Real.exp (-δ)) / δ) * ‖u - uStar‖ ^ 2 := by ring
      _ ≤ ‖gradHTilde c ε μ ν vStar u‖ * ‖u - uStar‖ := h1.trans hcs
  have hH_pos : 0 < hTilde c ε μ ν vStar u := by
    have hv_orth : S.toEuclideanLin u ∈ vJOrth J :=
      cfc_sqrt_pinv_toEuclideanLin_mem_vJOrth hJ c ε μ hν hν_sum hc_aem vStar u
    have hv_ne : S.toEuclideanLin u ≠ vStar := by
      intro heq; apply hu_ne
      have h1 := congrArg (CFC.sqrt G).toEuclideanLin heq
      rw [← toEuclideanLin_mul_apply_kl,
        cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse
          (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
          (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos,
        (projJ_mulVec_eq_self_iff hJ u).mpr hu] at h1
      exact h1
    have hlH_pos := orthLambdaMin_hessHEps_pos hJ2 c hε μ hν hc_aem vStar
    by_cases hnear : ‖S.toEuclideanLin u - vStar‖ ≤ ε / Real.sqrt 2
    · have h1 := HEps_sub_min_ge_near hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min
        hv_orth hnear
      have hp : 0 < (1 / 8 : ℝ) * orthLambdaMin H * ‖S.toEuclideanLin u - vStar‖ ^ 2 :=
        mul_pos (mul_pos (by norm_num) hlH_pos)
          (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)))
      exact hp.trans_le (by simpa [hTilde_def] using h1)
    · push Not at hnear
      have h1 := HEps_sub_min_ge_far hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min
        hv_orth hnear.le
      have hp : 0 < (ε ^ 2 / 16) * orthLambdaMin H := by positivity
      exact hp.trans_le (by simpa [hTilde_def] using h1)
  by_cases hδ_le : δ ≤ Real.sqrt 2
  · have hconv_H : hTilde c ε μ ν vStar u ≤ ‖gradHTilde c ε μ ν vStar u‖ * ‖u - uStar‖ := by
      have hH_conv := convexOn_univ_HEps hJ c hε μ hν hc_int
      have hu1_eq : uStar + (1 : ℝ) • (u - uStar) = u := by simp
      have hline : HasDerivAt (fun t : ℝ ↦ hTilde c ε μ ν vStar (uStar + t • (u - uStar)))
          ⟪gradHTilde c ε μ ν vStar u, u - uStar⟫_ℝ 1 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ uStar + t • (u - uStar)) (u - uStar) 1 :=
          (((hasDerivAt_id (1 : ℝ)).smul_const (u - uStar)).const_add uStar).congr_deriv (by simp)
        have h1 := (hasGradientAt_hTilde c hε μ hν hν_sum hc_int vStar
          (uStar + (1 : ℝ) • (u - uStar))).hasFDerivAt.comp_hasDerivAt 1 hlin
        refine h1.congr_deriv ?_
        rw [hu1_eq, InnerProductSpace.toDual_apply_apply]
      have hconv_tilde : ConvexOn ℝ Set.univ (hTilde c ε μ ν vStar) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [hTilde_def, smul_eq_mul, map_add, map_smul]
        have h1 := hH_conv.2 (Set.mem_univ (S.toEuclideanLin x))
          (Set.mem_univ (S.toEuclideanLin y)) ha hb hab
        simp only [smul_eq_mul] at h1
        have hsum : a * HEps c ε μ ν vStar + b * HEps c ε μ ν vStar = HEps c ε μ ν vStar := by
          calc a * HEps c ε μ ν vStar + b * HEps c ε μ ν vStar
              = (a + b) * HEps c ε μ ν vStar := by ring
            _ = HEps c ε μ ν vStar := by rw [hab, one_mul]
        linarith
      have hphi_conv : ConvexOn ℝ Set.univ (fun t : ℝ ↦
          hTilde c ε μ ν vStar (uStar + t • (u - uStar))) := by
        refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
        have hpt : uStar + (a * s + b * t) • (u - uStar) =
            a • (uStar + s • (u - uStar)) + b • (uStar + t • (u - uStar)) := by
          calc uStar + (a * s + b * t) • (u - uStar)
              = (a + b) • uStar + (a * s + b * t) • (u - uStar) := by rw [hab, one_smul]
            _ = _ := by module
        simp only [smul_eq_mul]
        rw [hpt]
        simpa only [smul_eq_mul] using
          hconv_tilde.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      have hslope := hphi_conv.slope_le_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
        zero_lt_one hline
      rw [slope_def_field, sub_zero, div_one, zero_smul, add_zero, one_smul, add_sub_cancel,
        hTilde_at_uStar c ε μ hν hν_sum hc_aem hvStar_orth hGpos, sub_zero] at hslope
      exact hslope.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    have hfrac_ge : (1 - Real.exp (-Real.sqrt 2)) / Real.sqrt 2 ≤
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u := by
      have h1 : ‖gradHTilde c ε μ ν vStar u‖ / ‖u - uStar‖ ≤
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u := by
        rw [div_le_div_iff₀ hu_pos hH_pos]
        calc ‖gradHTilde c ε μ ν vStar u‖ * hTilde c ε μ ν vStar u
            ≤ ‖gradHTilde c ε μ ν vStar u‖ * (‖gradHTilde c ε μ ν vStar u‖ * ‖u - uStar‖) :=
              mul_le_mul_of_nonneg_left hconv_H (norm_nonneg _)
          _ = ‖gradHTilde c ε μ ν vStar u‖ ^ 2 * ‖u - uStar‖ := by ring
      have h2 : (1 - Real.exp (-δ)) / δ ≤ ‖gradHTilde c ε μ ν vStar u‖ / ‖u - uStar‖ :=
        (le_div_iff₀ hu_pos).mpr hgrad_lb
      have h3 := one_sub_exp_neg_div_antitone hδ_pos hδ_le
      exact h3.trans (h2.trans h1)
    have hnn : 0 ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 := sq_nonneg _
    have hlt := one_sub_exp_neg_sqrt_two_div_gt
    linarith [hm_le_half, hlt, hfrac_ge, hnn]
  · push Not at hδ_le
    have h1m : 1 - Real.exp (-Real.sqrt 2) ≤ 1 - Real.exp (-δ) := by
      have : Real.exp (-δ) ≤ Real.exp (-Real.sqrt 2) := Real.exp_le_exp.mpr (neg_le_neg hδ_le.le)
      linarith
    have h1m_pos : 0 < 1 - Real.exp (-Real.sqrt 2) := by
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      exact lt_trans (by positivity) one_sub_exp_neg_sqrt_two_gt
    have hgrad_far : (1 - Real.exp (-Real.sqrt 2)) * ε / (Real.sqrt 2 * eigMax S) ≤
        ‖gradHTilde c ε μ ν vStar u‖ := by
      have hid : ((1 - Real.exp (-δ)) / δ) * ‖u - uStar‖ =
          (1 - Real.exp (-δ)) * ε / (Real.sqrt 2 * eigMax S) := by
        dsimp only [δ]
        field_simp [hε.ne', hS_pos.ne', hu_pos.ne']
      calc (1 - Real.exp (-Real.sqrt 2)) * ε / (Real.sqrt 2 * eigMax S)
          ≤ (1 - Real.exp (-δ)) * ε / (Real.sqrt 2 * eigMax S) := by gcongr
        _ = ((1 - Real.exp (-δ)) / δ) * ‖u - uStar‖ := hid.symm
        _ ≤ ‖gradHTilde c ε μ ν vStar u‖ := hgrad_lb
    have hgrad_sq_far : (1 - Real.exp (-Real.sqrt 2)) ^ 2 * ε ^ 2 / (2 * (eigMax S) ^ 2) ≤
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 := by
      have hlhs_nn : 0 ≤ (1 - Real.exp (-Real.sqrt 2)) * ε / (Real.sqrt 2 * eigMax S) := by
        positivity
      have hsq := pow_le_pow_left₀ hlhs_nn hgrad_far 2
      have hid : ((1 - Real.exp (-Real.sqrt 2)) * ε / (Real.sqrt 2 * eigMax S)) ^ 2 =
          (1 - Real.exp (-Real.sqrt 2)) ^ 2 * ε ^ 2 / (2 * (eigMax S) ^ 2) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      rwa [hid] at hsq
    have hS_sq : (eigMax S) ^ 2 = (orthLambdaMin G)⁻¹ := by
      rw [eigMax_cfc_sqrt_sq hJ (posSemidef_covariancePseudoInverse G),
        eigMax_covariancePseudoInverse hJ2 (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
          (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos]
    rw [hS_sq] at hgrad_sq_far
    have hsimp : (1 - Real.exp (-Real.sqrt 2)) ^ 2 * ε ^ 2 / (2 * (orthLambdaMin G)⁻¹) =
        (1 - Real.exp (-Real.sqrt 2)) ^ 2 * ε ^ 2 * orthLambdaMin G / 2 := by
      field_simp [hGpos.ne']
    rw [hsimp] at hgrad_sq_far
    have hhalf_sq := one_sub_exp_neg_sqrt_two_sq_gt
    have hkl_le_sq : m ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 := by
      have h1 : ε ^ 2 * orthLambdaMin G / 4 <
          (1 - Real.exp (-Real.sqrt 2)) ^ 2 * ε ^ 2 * orthLambdaMin G / 2 := by
        have hpos : 0 < ε ^ 2 * orthLambdaMin G / 2 := by positivity
        nlinarith [hhalf_sq, hpos]
      exact hm_le_eps.trans (h1.le.trans hgrad_sq_far)
    have hratio_nn : 0 ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u :=
      div_nonneg (sq_nonneg _) hH_pos.le
    linarith

/-- **Proposition `prop:KL` under the repaired keystone condition**: if
`max(ν) ≤ (1 + ε) * orthLambdaMin (∇² H_ε(v*))` and `0 < orthLambdaMin G_*`, then `\eqref{eq:KL}`
holds with `m_ε = klLowerConst c ε μ ν vStar`. -/
theorem kl_inequality_at_minimizer {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hcond :
      let hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
      Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν ≤
        (1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar)) :
    ∃ M : ℝ, klLowerConst c ε μ ν vStar < M ∧
      ∀ u ∈ vJOrth J, u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar →
        klLowerConst c ε μ ν vStar ≤
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
            ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ∧
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ≤ M := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hgrad0 := gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  have hΓ_ge1 := one_le_orthLambdaMin_gammaMatrix_at_minimizer hJ2 c hε μ hν hν_sum hc_aem
    hgrad0 hGpos hcond
  exact kl_inequality_of_one_le_gamma c hε μ hν hν_sum hc_int hvStar_orth hvStar_min hGpos hΓ_ge1

/-- **Qualitative `prop:KL`**: assuming only `0 < orthLambdaMin G_*` (without
`1 ≤ orthLambdaMin Γ_*`), there exist constants `0 < m < M < +∞` satisfying `\eqref{eq:KL}` on
`vJOrth J \ {u*}`. -/
theorem kl_inequality_general {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    ∃ m M : ℝ, 0 < m ∧ m < M ∧
      ∀ u ∈ vJOrth J, u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar →
        m ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ∧
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u ≤ M := by
  obtain ⟨⟨hJ2, hJ⟩, hc_aem⟩ := kl_dims_and_aem hc_int hGpos
  let G := gradCov c ε μ ν vStar
  let S := CFC.sqrt G.covariancePseudoInverse
  let S₁ := CFC.sqrt G
  let H := hessHEps c ε μ ν vStar
  let lH := orthLambdaMin H
  have hlH_pos : 0 < lH := orthLambdaMin_hessHEps_pos hJ2 c hε μ hν hc_aem vStar
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  have hG_pos : 0 < eigMax G := lt_of_lt_of_le hGpos (orthLambdaMin_le_eigMax hJ2 G)
  have hS1_sq : (eigMax S₁) ^ 2 = eigMax G :=
    eigMax_cfc_sqrt_sq hJ (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
  have hS1_pos : 0 < eigMax S₁ := by
    have hnn := eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef G)
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    rw [← h0, zero_pow two_ne_zero] at hS1_sq
    exact hG_pos.ne' hS1_sq.symm
  let c₀ : ℝ := (1 - Real.exp (-1)) * lH
  have hc₀_pos : 0 < c₀ := mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) hlH_pos
  let m : ℝ := min (2 * ε * (c₀ ^ 2 / eigMax G)) (c₀ ^ 2 * ε ^ 2 / (2 * eigMax G))
  have hm_pos : 0 < m := by positivity
  obtain ⟨M₀, _, hM₀⟩ := kl_upper_bound c hε μ hν hν_sum hc_int hvStar_orth hvStar_min hGpos
  refine ⟨m, max M₀ (m + 1), hm_pos, lt_of_lt_of_le (lt_add_one m) (le_max_right _ _),
    fun u hu hu_ne ↦ ?_⟩
  refine ⟨?_, (hM₀ u hu hu_ne).trans (le_max_left _ _)⟩
  let v := S.toEuclideanLin u
  have hv_orth : v ∈ vJOrth J :=
    cfc_sqrt_pinv_toEuclideanLin_mem_vJOrth hJ c ε μ hν hν_sum hc_aem vStar u
  have hv_ne : v ≠ vStar :=
    cfc_sqrt_pinv_ne_vStar_kl hJ c ε μ hν hν_sum hc_aem hGpos hu hu_ne
  have hgrad_H : (eigMax S₁)⁻¹ * ‖gradHEps c ε μ ν v‖ ≤ ‖gradHTilde c ε μ ν vStar u‖ := by
    have hg_orth : gradHEps c ε μ ν v ∈ vJOrth J :=
      gradHEps_mem_vJOrth hJ c ε μ hν hν_sum hc_aem v
    have hrec : gradHEps c ε μ ν v = S₁.toEuclideanLin (gradHTilde c ε μ ν vStar u) := by
      rw [gradHTilde_def, ← toEuclideanLin_mul_apply_kl,
        cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse
          (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
          (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos,
        (projJ_mulVec_eq_self_iff hJ _).mpr hg_orth]
    have hnorm : ‖gradHEps c ε μ ν v‖ ≤ eigMax S₁ * ‖gradHTilde c ε μ ν vStar u‖ := by
      rw [hrec]
      exact norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G) _
    exact (inv_mul_le_iff₀ hS1_pos).mpr hnorm
  have hv_pos : 0 < ‖v - vStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)
  have hlsc := localStrongConvexity_HEps c hε μ hν hν_sum hc_int hgrad0 v
  have hdiff_orth : v - vStar ∈ vJOrth J := (vJOrth J).sub_mem hv_orth hvStar_orth
  have hH_ray := orthLambdaMin_mul_norm_sq_le H hdiff_orth
  let δ := (Real.sqrt 2 / ε) * ‖v - vStar‖
  have hδ_pos : 0 < δ := by positivity
  have hexp_pos : 0 < 1 - Real.exp (-δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ_pos))
  have hg_lb : ((1 - Real.exp (-δ)) / δ) * lH * ‖v - vStar‖ ≤ ‖gradHEps c ε μ ν v‖ := by
    have h1 : ((1 - Real.exp (-δ)) / δ) * (lH * ‖v - vStar‖ ^ 2) ≤
        ⟪gradHEps c ε μ ν v, v - vStar⟫_ℝ :=
      (mul_le_mul_of_nonneg_left hH_ray (div_nonneg hexp_pos.le hδ_pos.le)).trans hlsc
    have hcs : ⟪gradHEps c ε μ ν v, v - vStar⟫_ℝ ≤ ‖gradHEps c ε μ ν v‖ * ‖v - vStar‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    refine le_of_mul_le_mul_right ?_ hv_pos
    calc (((1 - Real.exp (-δ)) / δ) * lH * ‖v - vStar‖) * ‖v - vStar‖
        = ((1 - Real.exp (-δ)) / δ) * (lH * ‖v - vStar‖ ^ 2) := by ring
      _ ≤ ‖gradHEps c ε μ ν v‖ * ‖v - vStar‖ := h1.trans hcs
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hδ_le : δ ≤ 1
  · have h1m_ge : 1 - Real.exp (-1) ≤ (1 - Real.exp (-δ)) / δ := by
      simpa using one_sub_exp_neg_div_antitone hδ_pos hδ_le
    have hg_near : c₀ * ‖v - vStar‖ ≤ ‖gradHEps c ε μ ν v‖ := by
      have h1 : c₀ ≤ ((1 - Real.exp (-δ)) / δ) * lH := mul_le_mul_of_nonneg_right h1m_ge hlH_pos.le
      exact (mul_le_mul_of_nonneg_right h1 hv_pos.le).trans hg_lb
    have hgt_near : (eigMax S₁)⁻¹ * c₀ * ‖v - vStar‖ ≤ ‖gradHTilde c ε μ ν vStar u‖ := by
      calc (eigMax S₁)⁻¹ * c₀ * ‖v - vStar‖
          = (eigMax S₁)⁻¹ * (c₀ * ‖v - vStar‖) := by ring
        _ ≤ (eigMax S₁)⁻¹ * ‖gradHEps c ε μ ν v‖ :=
            mul_le_mul_of_nonneg_left hg_near (inv_nonneg.mpr hS1_pos.le)
        _ ≤ ‖gradHTilde c ε μ ν vStar u‖ := hgrad_H
    have hgt_sq : c₀ ^ 2 / eigMax G * ‖v - vStar‖ ^ 2 ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hgt_near 2
      have hid : ((eigMax S₁)⁻¹ * c₀ * ‖v - vStar‖) ^ 2 = c₀ ^ 2 / eigMax G * ‖v - vStar‖ ^ 2 := by
        rw [mul_pow, mul_pow, inv_pow, hS1_sq]; ring
      rwa [hid] at hsq
    have hH_ub := HEps_sub_min_le c hε μ hν hν_sum hc_int hvStar_min v
    have hv_near : ‖v - vStar‖ ≤ ε / Real.sqrt 2 := by
      have h1 : (Real.sqrt 2 / ε) * ‖v - vStar‖ ≤ 1 := hδ_le
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hε.le hsqrt2.le)
      have hid : (ε / Real.sqrt 2) * ((Real.sqrt 2 / ε) * ‖v - vStar‖) = ‖v - vStar‖ := by
        field_simp [hε.ne', hsqrt2.ne']
      linarith
    have hH_pos : 0 < hTilde c ε μ ν vStar u := by
      have h1 := HEps_sub_min_ge_near hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min hv_orth
        hv_near
      have hp : 0 < (1 / 8 : ℝ) * orthLambdaMin H * ‖v - vStar‖ ^ 2 := by positivity
      exact hp.trans_le (by simpa [hTilde_def] using h1)
    have hdiv_ub : 2 * ε * (c₀ ^ 2 / eigMax G) ≤
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u := by
      have h1 : (c₀ ^ 2 / eigMax G * ‖v - vStar‖ ^ 2) / ((2 * ε)⁻¹ * ‖v - vStar‖ ^ 2) ≤
          ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u :=
        div_le_div₀ (by positivity) hgt_sq hH_pos (by simpa [hTilde_def] using hH_ub)
      have hid : (c₀ ^ 2 / eigMax G * ‖v - vStar‖ ^ 2) / ((2 * ε)⁻¹ * ‖v - vStar‖ ^ 2) =
          2 * ε * (c₀ ^ 2 / eigMax G) := by
        field_simp [hε.ne', hG_pos.ne', hv_pos.ne']
      rwa [hid] at h1
    have hm1 : m ≤ 2 * ε * (c₀ ^ 2 / eigMax G) := min_le_left _ _
    have hnn : 0 ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 := sq_nonneg _
    linarith
  · push Not at hδ_le
    have h1m_ge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-δ) := by
      have : Real.exp (-δ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg hδ_le.le)
      linarith
    have hg_far : c₀ * (ε / Real.sqrt 2) ≤ ‖gradHEps c ε μ ν v‖ := by
      have hid : ((1 - Real.exp (-δ)) / δ) * lH * ‖v - vStar‖ =
          (1 - Real.exp (-δ)) * lH * (ε / Real.sqrt 2) := by
        dsimp only [δ]
        field_simp [hε.ne', hv_pos.ne', hsqrt2.ne']
      rw [hid] at hg_lb
      have h1 : c₀ * (ε / Real.sqrt 2) ≤ (1 - Real.exp (-δ)) * lH * (ε / Real.sqrt 2) := by
        dsimp only [c₀]; gcongr
      exact h1.trans hg_lb
    have hgt_far : (eigMax S₁)⁻¹ * c₀ * (ε / Real.sqrt 2) ≤ ‖gradHTilde c ε μ ν vStar u‖ := by
      calc (eigMax S₁)⁻¹ * c₀ * (ε / Real.sqrt 2)
          = (eigMax S₁)⁻¹ * (c₀ * (ε / Real.sqrt 2)) := by ring
        _ ≤ (eigMax S₁)⁻¹ * ‖gradHEps c ε μ ν v‖ :=
            mul_le_mul_of_nonneg_left hg_far (inv_nonneg.mpr hS1_pos.le)
        _ ≤ ‖gradHTilde c ε μ ν vStar u‖ := hgrad_H
    have hgt_sq : c₀ ^ 2 * ε ^ 2 / (2 * eigMax G) ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hgt_far 2
      have hid : ((eigMax S₁)⁻¹ * c₀ * (ε / Real.sqrt 2)) ^ 2 =
          c₀ ^ 2 * ε ^ 2 / (2 * eigMax G) := by
        rw [mul_pow, mul_pow, inv_pow, div_pow, Real.sq_sqrt (by norm_num), hS1_sq]; ring
      rwa [hid] at hsq
    have hv_far : ε / Real.sqrt 2 ≤ ‖v - vStar‖ := by
      have h1 : 1 ≤ (Real.sqrt 2 / ε) * ‖v - vStar‖ := hδ_le.le
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hε.le hsqrt2.le)
      have hid : (ε / Real.sqrt 2) * ((Real.sqrt 2 / ε) * ‖v - vStar‖) = ‖v - vStar‖ := by
        field_simp [hε.ne', hsqrt2.ne']
      linarith
    have hH_pos : 0 < hTilde c ε μ ν vStar u := by
      have h1 := HEps_sub_min_ge_far hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min
        hv_orth hv_far
      have hp : 0 < (ε ^ 2 / 16) * orthLambdaMin H := by positivity
      exact hp.trans_le (by simpa [hTilde_def] using h1)
    have hratio_nn : 0 ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u :=
      div_nonneg (sq_nonneg _) hH_pos.le
    have hm2 : m ≤ c₀ ^ 2 * ε ^ 2 / (2 * eigMax G) := min_le_right _ _
    linarith

end KLInequality

end Papers.arxiv_2107_05291
