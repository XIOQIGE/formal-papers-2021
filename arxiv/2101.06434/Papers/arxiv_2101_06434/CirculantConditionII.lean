module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.CirculantAliasing

/-!
# Projector Rayleigh Bound and Condition `(ii)` Lemmas 4.3–4.4

Formalization of Lemmas 4.3 and 4.4 (`\label{lemm:condition_on_s}`,
`\label{lemm:condition_on_s_p_invertible}`, Section 4.1, lines 789–849) of Bolten, Donatelli,
Ferrari, and Furci (`arXiv:2101.06434v2`), together with the universal Cauchy–Schwarz Rayleigh
bound on `1 - symbolProjector p θ` under standard Lean axioms.

## Main declarations

* `norm_sq_div_re_symbolGram_le_re_symbolProjector` and
  `re_dotProduct_one_sub_symbolProjector_le`: universal Cauchy–Schwarz upper bound on
  $\mathrm{Re}(q_0^H (I_d - \mathbf{s}(\theta)) q_0)$ under Condition `(i)`.
* `satisfiesSymbolConditionII_of_mulVec`: Condition `(ii)` from `p θ₀ *ᵥ q₀ = λ₁ • q₀`
  (`λ₁ ≠ 0`) and `p (θ₀ + π) *ᵥ q₀ = 0`.
* `satisfiesSymbolConditionII_of_eigenvectors` (`\label{lemm:condition_on_s}`, Lemma 4.3) and
  `satisfiesSymbolConditionII_of_isUnit` (`\label{lemm:condition_on_s_p_invertible}`, Lemma 4.4).
* `re_dotProduct_one_sub_symbolProjector_le_two_sub_two_cos`: quadratic chord bound
  $\mathrm{Re}(q_0^H (I_d - \mathbf{s}(\theta)) q_0) \le C_0 (2 - 2\cos(\theta - \theta_0))$
  for any trigonometric polynomial `p` satisfying Condition `(i)` and the eigenvector criteria.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 1. Universal Projector Rayleigh Bound and Lemmas 4.3–4.4 (`\label{lemm:condition_on_s}`) -/

section ProjectorRayleighAndConditionII

private lemma re_dotProduct_symbolGram {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ)
    (v : Fin d → ℂ) :
    RCLike.re (star v ⬝ᵥ (symbolGram p θ *ᵥ v)) =
      ‖WithLp.toLp 2 (p θ *ᵥ v)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ v)‖ ^ 2 := by
  have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (p θ *ᵥ v)
  have h2 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (p (θ + Real.pi) *ᵥ v)
  rw [hermitianNormSq_def, one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at h1 h2
  rw [symbolGram_def, add_mulVec, dotProduct_add, map_add, h1, h2]

private lemma norm_sq_symbolGram_pos {d : ℕ} {p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hp : SatisfiesSymbolConditionI p) (θ : ℝ) {v : Fin d → ℂ} (hv : v ≠ 0) :
    0 < ‖WithLp.toLp 2 (p θ *ᵥ v)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ v)‖ ^ 2 := by
  rw [← re_dotProduct_symbolGram]
  exact ((satisfiesSymbolConditionI_iff p).mp hp θ).re_dotProduct_pos hv

/-- **Universal Cauchy–Schwarz inequality for `symbolProjector`**: under Condition `(i)`, for any
vector `x : Fin d → ℂ` and any nonzero vector `u : Fin d → ℂ`,
`|xᴴ p(θ) u|² / (‖p(θ) u‖₂² + ‖p(θ + π) u‖₂²) ≤ Re (xᴴ s(θ) x)`. -/
theorem norm_sq_div_re_symbolGram_le_re_symbolProjector {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp : SatisfiesSymbolConditionI p) (θ : ℝ)
    (x u : Fin d → ℂ) (hu : u ≠ 0) :
    ‖star x ⬝ᵥ (p θ *ᵥ u)‖ ^ 2 /
      (‖WithLp.toLp 2 (p θ *ᵥ u)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u)‖ ^ 2) ≤
      RCLike.re (star x ⬝ᵥ (symbolProjector p θ *ᵥ x)) := by
  have hpθ := (satisfiesSymbolConditionI_iff p).mp hp θ
  have hG_det := (symbolGram p θ).isUnit_iff_isUnit_det.mp hpθ.isUnit
  set G := symbolGram p θ
  set S := CFC.sqrt G
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G hpθ.posSemidef.nonneg
  have hS_det := S.isUnit_iff_isUnit_det.mp hpθ.isStrictlyPositive.isUnit_cfcSqrt
  have hG_inv : G⁻¹ = S⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hS_sq, Matrix.mul_assoc, ← Matrix.mul_assoc S S⁻¹, mul_nonsing_inv S hS_det,
      Matrix.one_mul, mul_nonsing_inv S hS_det]
  let a : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (S⁻¹ *ᵥ ((p θ)ᴴ *ᵥ x))
  let b : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (S *ᵥ u)
  have hb_sq : ‖b‖ ^ 2 =
      ‖WithLp.toLp 2 (p θ *ᵥ u)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u)‖ ^ 2 := by
    have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (S *ᵥ u)
    rw [hermitianNormSq_def, one_mulVec, star_mulVec, hS_herm.eq, ← dotProduct_mulVec,
      mulVec_mulVec, hS_sq, re_dotProduct_symbolGram] at h1
    exact h1.symm
  have ha_sq : ‖a‖ ^ 2 = RCLike.re (star x ⬝ᵥ (symbolProjector p θ *ᵥ x)) := by
    have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (S⁻¹ *ᵥ ((p θ)ᴴ *ᵥ x))
    have hSinv_herm : (S⁻¹).IsHermitian := by
      rw [IsHermitian, conjTranspose_nonsing_inv, hS_herm.eq]
    rw [hermitianNormSq_def, one_mulVec, star_mulVec, star_mulVec, conjTranspose_conjTranspose,
      hSinv_herm.eq, ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc (p θ) S⁻¹ S⁻¹, ← hG_inv, mulVec_mulVec, ← symbolProjector_def] at h1
    exact h1.symm
  have hinner : ⟪a, b⟫_ℂ = star x ⬝ᵥ (p θ *ᵥ u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    dsimp only [a, b]
    have hSinv_herm : (S⁻¹).IsHermitian := by
      rw [IsHermitian, conjTranspose_nonsing_inv, hS_herm.eq]
    rw [star_mulVec, star_mulVec, conjTranspose_conjTranspose, hSinv_herm.eq, dotProduct_comm,
      ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul S hS_det, one_mulVec,
      dotProduct_mulVec]
  have hcs : ‖⟪a, b⟫_ℂ‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have h := @norm_inner_le_norm ℂ _ _ _ _ a b
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow ‖a‖ ‖b‖ 2)
  rw [hinner, ha_sq, hb_sq] at hcs
  exact (div_le_iff₀ (norm_sq_symbolGram_pos hp θ hu)).mpr hcs

/-- **Universal Rayleigh residual bound**: under Condition `(i)`, for any unit vector `q₀`
(`‖q₀‖₂ = 1`),
`Re (q₀ᴴ (I_d - s(θ)) q₀) ≤ (‖p(θ) q₀ - (q₀ᴴ p(θ) q₀) q₀‖₂² + ‖p(θ + π) q₀‖₂²) /
  (‖p(θ) q₀‖₂² + ‖p(θ + π) q₀‖₂²)`. -/
theorem re_dotProduct_one_sub_symbolProjector_le {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp : SatisfiesSymbolConditionI p) (θ : ℝ)
    {q₀ : Fin d → ℂ} (hq₀ : ‖WithLp.toLp 2 q₀‖ = 1) :
    RCLike.re (star q₀ ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ q₀)) ≤
      (‖WithLp.toLp 2 (p θ *ᵥ q₀ - (star q₀ ⬝ᵥ (p θ *ᵥ q₀)) • q₀)‖ ^ 2 +
        ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2) /
      (‖WithLp.toLp 2 (p θ *ᵥ q₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2) := by
  have hq_ne : q₀ ≠ 0 := fun h0 ↦ by
    rw [h0, WithLp.toLp_zero, norm_zero] at hq₀; norm_num at hq₀
  have hden_pos := norm_sq_symbolGram_pos hp θ hq_ne
  have hcs := norm_sq_div_re_symbolGram_le_re_symbolProjector hp θ q₀ q₀ hq_ne
  have hq_self : RCLike.re (star q₀ ⬝ᵥ q₀) = 1 := by
    have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) q₀
    rw [hermitianNormSq_def, one_mulVec, hq₀, one_pow] at h1; exact h1
  have hpyth : ‖WithLp.toLp 2 (p θ *ᵥ q₀ - (star q₀ ⬝ᵥ (p θ *ᵥ q₀)) • q₀)‖ ^ 2 =
      ‖WithLp.toLp 2 (p θ *ᵥ q₀)‖ ^ 2 - ‖star q₀ ⬝ᵥ (p θ *ᵥ q₀)‖ ^ 2 := by
    set v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (p θ *ᵥ q₀)
    set e : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 q₀
    have he1 : ‖e‖ = 1 := hq₀
    have hinner_eq : ⟪e, v⟫_ℂ = star q₀ ⬝ᵥ (p θ *ᵥ q₀) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hsub : WithLp.toLp 2 (p θ *ᵥ q₀ - (star q₀ ⬝ᵥ (p θ *ᵥ q₀)) • q₀) =
        v - ⟪e, v⟫_ℂ • e := by rw [hinner_eq]; rfl
    rw [hsub, @norm_sub_sq ℂ, norm_smul, he1, mul_one, hinner_eq]
    have hre : RCLike.re ⟪v, (star q₀ ⬝ᵥ (p θ *ᵥ q₀)) • e⟫_ℂ =
        ‖star q₀ ⬝ᵥ (p θ *ᵥ q₀)‖ ^ 2 := by
      have hconj : ⟪v, e⟫_ℂ = (starRingEnd ℂ) (star q₀ ⬝ᵥ (p θ *ᵥ q₀)) := by
        rw [← inner_conj_symm v e, hinner_eq]
      rw [inner_smul_right, hconj, Complex.mul_conj', ← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    change ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, (star q₀ ⬝ᵥ (p θ *ᵥ q₀)) • e⟫_ℂ +
      ‖star q₀ ⬝ᵥ (p θ *ᵥ q₀)‖ ^ 2 = _
    rw [hre]; ring
  rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hq_self, hpyth]
  have hdiv : (‖WithLp.toLp 2 (p θ *ᵥ q₀)‖ ^ 2 - ‖star q₀ ⬝ᵥ (p θ *ᵥ q₀)‖ ^ 2 +
        ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2) /
      (‖WithLp.toLp 2 (p θ *ᵥ q₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2) =
      1 - ‖star q₀ ⬝ᵥ (p θ *ᵥ q₀)‖ ^ 2 /
        (‖WithLp.toLp 2 (p θ *ᵥ q₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2) := by
    field_simp [hden_pos.ne']; ring
  rw [hdiv]
  linarith

/-- **General sufficient condition for Condition `(ii)`** (subsuming both Lemma 4.3 and Lemma 4.4
without needing any condition on `p(θ₀)ᴴ q₀` or invertibility of `p(θ₀)`!): if `p` satisfies
Condition `(i)`, `p θ₀ *ᵥ q₀ = μ₁ • q₀` (even `μ₁ = 0` is automatically ruled out by Condition `(i)`
when `q₀ ≠ 0` and `p (θ₀ + π) *ᵥ q₀ = 0`!), and `p (θ₀ + π) *ᵥ q₀ = 0`, then
`SatisfiesSymbolConditionII p θ₀ q₀`. -/
theorem satisfiesSymbolConditionII_of_mulVec {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp : SatisfiesSymbolConditionI p) {θ₀ : ℝ}
    {q₀ : Fin d → ℂ} (hp0 : ∃ c : ℂ, p θ₀ *ᵥ q₀ = c • q₀)
    (hppi : p (θ₀ + Real.pi) *ᵥ q₀ = 0) :
    SatisfiesSymbolConditionII p θ₀ q₀ := by
  rw [satisfiesSymbolConditionII_iff]
  by_cases hq0 : q₀ = 0
  · rw [hq0, mulVec_zero]
  · rcases hp0 with ⟨c, hc⟩
    have hn_pos : 0 < ‖WithLp.toLp 2 q₀‖ := norm_pos_iff.mpr (by simpa using hq0)
    let u : Fin d → ℂ := (‖WithLp.toLp 2 q₀‖ : ℂ)⁻¹ • q₀
    have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
      change ‖(‖WithLp.toLp 2 q₀‖ : ℂ)⁻¹ • WithLp.toLp 2 q₀‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
        inv_mul_cancel₀ hn_pos.ne']
    have hu_p0 : p θ₀ *ᵥ u = c • u := by
      dsimp only [u]; rw [mulVec_smul, hc, smul_comm]
    have hu_ppi : p (θ₀ + Real.pi) *ᵥ u = 0 := by
      dsimp only [u]; rw [mulVec_smul, hppi, smul_zero]
    have hu_self : star u ⬝ᵥ u = 1 := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) u
      rw [hermitianNormSq_def, one_mulVec, hu_norm, one_pow] at h1
      have him := (isHermitian_one (n := Fin d) (α := ℂ)).im_star_dotProduct_mulVec_self u
      rw [one_mulVec] at him
      exact Complex.ext h1 (by simpa using him)
    have hray := re_dotProduct_one_sub_symbolProjector_le hp θ₀ hu_norm
    rw [hu_p0, hu_ppi, dotProduct_smul, hu_self, smul_eq_mul, mul_one, sub_self,
      WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero, add_zero, zero_div] at hray
    have hpsd := posSemidef_one_sub_symbolProjector hp θ₀
    have hre0 : RCLike.re (star u ⬝ᵥ ((1 - symbolProjector p θ₀) *ᵥ u)) = 0 :=
      le_antisymm hray (hpsd.re_dotProduct_nonneg u)
    set S := CFC.sqrt (1 - symbolProjector p θ₀)
    have hS_herm : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    have hS_sq : S * S = 1 - symbolProjector p θ₀ :=
      CFC.sqrt_mul_sqrt_self _ hpsd.nonneg
    have hSu_sq : ‖WithLp.toLp 2 (S *ᵥ u)‖ ^ 2 = 0 := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (S *ᵥ u)
      rw [hermitianNormSq_def, one_mulVec, star_mulVec, hS_herm.eq, ← dotProduct_mulVec,
        mulVec_mulVec, hS_sq, hre0] at h1
      exact h1.symm
    have hSu0 : S *ᵥ u = 0 := by
      have h0 : WithLp.toLp 2 (S *ᵥ u) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hSu_sq)
      exact congrArg WithLp.ofLp h0
    have h1s_u : (1 - symbolProjector p θ₀) *ᵥ u = 0 := by
      rw [← hS_sq, ← mulVec_mulVec, hSu0, mulVec_zero]
    have h1s_q : (1 - symbolProjector p θ₀) *ᵥ q₀ = 0 := by
      have hq_u : q₀ = (‖WithLp.toLp 2 q₀‖ : ℂ) • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          one_smul]
      rw [hq_u, mulVec_smul, h1s_u, smul_zero]
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h1s_q
    exact h1s_q.symm

/-- **Lemma 4.3 (`\label{lemm:condition_on_s}`, lines 789–819)**: if `f` and `p` are trigonometric
polynomial symbols with `SatisfiesSingleZeroSymbol f θ₀ q₀` and `SatisfiesSymbolConditionI p`, and
`q₀` satisfies `(1) p θ₀ *ᵥ q₀ = μ₁ • q₀` (`μ₁ ≠ 0`), `(2) p (θ₀ + π) *ᵥ q₀ = 0`, and
`(3) (p θ₀)ᴴ *ᵥ q₀ = μ₂ • q₀` (`μ₂ ≠ 0`), then `SatisfiesSymbolConditionII p θ₀ q₀`. -/
theorem satisfiesSymbolConditionII_of_eigenvectors {d : ℕ}
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (_hf_trig : IsTrigPolySymbol f)
    (_hf : SatisfiesSingleZeroSymbol f θ₀ q₀) (_hp_trig : IsTrigPolySymbol p)
    (hp : SatisfiesSymbolConditionI p) {μ₁ μ₂ : ℂ} (_hμ₁ : μ₁ ≠ 0)
    (hp0 : p θ₀ *ᵥ q₀ = μ₁ • q₀) (hppi : p (θ₀ + Real.pi) *ᵥ q₀ = 0)
    (_hμ₂ : μ₂ ≠ 0) (_hp0H : (p θ₀)ᴴ *ᵥ q₀ = μ₂ • q₀) :
    SatisfiesSymbolConditionII p θ₀ q₀ :=
  satisfiesSymbolConditionII_of_mulVec hp ⟨μ₁, hp0⟩ hppi

/-- **Lemma 4.4 (`\label{lemm:condition_on_s_p_invertible}`, lines 821–849)**: if `f` and `p` are
trigonometric polynomial symbols with `SatisfiesSingleZeroSymbol f θ₀ q₀` and
`SatisfiesSymbolConditionI p`, `p θ₀ *ᵥ q₀ = μ₁ • q₀` (`μ₁ ≠ 0`), `p (θ₀ + π) *ᵥ q₀ = 0`, and
`IsUnit (p θ₀)` (`3 bis.`), then `SatisfiesSymbolConditionII p θ₀ q₀`. -/
theorem satisfiesSymbolConditionII_of_isUnit {d : ℕ}
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (_hf_trig : IsTrigPolySymbol f)
    (_hf : SatisfiesSingleZeroSymbol f θ₀ q₀) (_hp_trig : IsTrigPolySymbol p)
    (hp : SatisfiesSymbolConditionI p) {μ₁ : ℂ} (_hμ₁ : μ₁ ≠ 0)
    (hp0 : p θ₀ *ᵥ q₀ = μ₁ • q₀) (hppi : p (θ₀ + Real.pi) *ᵥ q₀ = 0)
    (_hp_unit : IsUnit (p θ₀)) :
    SatisfiesSymbolConditionII p θ₀ q₀ :=
  satisfiesSymbolConditionII_of_mulVec hp ⟨μ₁, hp0⟩ hppi

/-- **Universal trigonometric-polynomial Rayleigh bound**: for any `IsTrigPolySymbol p` satisfying
Condition `(i)`, `‖q₀‖₂ = 1`, `p θ₀ *ᵥ q₀ = μ₁ • q₀`, and `p (θ₀ + π) *ᵥ q₀ = 0`, there exists
`C₀ ≥ 0` such that for all `θ : ℝ`,
`Re (q₀ᴴ (I_d - s(θ)) q₀) ≤ C₀ * (2 - 2 * Real.cos (θ - θ₀))`. -/
theorem re_dotProduct_one_sub_symbolProjector_le_two_sub_two_cos {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp_trig : IsTrigPolySymbol p)
    (hp : SatisfiesSymbolConditionI p) {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (hq₀ : ‖WithLp.toLp 2 q₀‖ = 1) {μ₁ : ℂ} (hp0 : p θ₀ *ᵥ q₀ = μ₁ • q₀)
    (hppi : p (θ₀ + Real.pi) *ᵥ q₀ = 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ θ : ℝ,
      RCLike.re (star q₀ ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ q₀)) ≤
        C₀ * (2 - 2 * Real.cos (θ - θ₀)) := by
  have hd : 0 < d := by
    by_contra h0; push Not at h0
    have hd0 : d = 0 := Nat.le_zero.mp h0; subst hd0
    rw [Subsingleton.elim (WithLp.toLp 2 q₀) 0, norm_zero] at hq₀; norm_num at hq₀
  have : NeZero d := ⟨hd.ne'⟩
  rcases hp_trig.norm_sub_sq_le_two_sub_two_cos with ⟨L, hL_nn, hL_sq⟩
  have hgram_cont : Continuous (symbolGram p) := by
    have heq : symbolGram p = fun t ↦ (p t)ᴴ * p t + (p (t + Real.pi))ᴴ * p (t + Real.pi) :=
      funext fun t ↦ symbolGram_def p t
    rw [heq]
    exact (hp_trig.continuous.matrix_conjTranspose.matrix_mul hp_trig.continuous).add
      ((hp_trig.shift Real.pi).continuous.matrix_conjTranspose.matrix_mul
        (hp_trig.shift Real.pi).continuous)
  have hmin_cont : Continuous fun θ ↦ minHermitianEigenvalue (symbolGram p θ) :=
    continuous_minHermitianEigenvalue hgram_cont (isHermitian_symbolGram p)
  obtain ⟨θ_min, -, hθ_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
      hmin_cont.continuousOn
  set μ : ℝ := minHermitianEigenvalue (symbolGram p θ_min)
  have hμ_pos : 0 < μ := minHermitianEigenvalue_pos ((satisfiesSymbolConditionI_iff p).mp hp θ_min)
  have hμ_le : ∀ θ : ℝ,
      μ ≤ ‖WithLp.toLp 2 (p θ *ᵥ q₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2 :=
    fun θ ↦ by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let m : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ_red : ℝ := θ - (m : ℝ) * (2 * Real.pi)
      have hmem : θ_red ∈ Set.Icc 0 (2 * Real.pi) := by
        refine ⟨sub_nonneg.mpr ?_, sub_le_iff_le_add'.mpr ?_⟩
        · exact (le_div_iff₀ h2pi).mp (Int.floor_le _)
        · have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          linarith
      have hper : symbolGram p θ = symbolGram p θ_red := by
        have h1 : θ = θ_red + (m : ℝ) * (2 * Real.pi) := by dsimp only [θ_red]; ring
        have hper_gram : Function.Periodic (symbolGram p) (2 * Real.pi) := fun t ↦ by
          rw [symbolGram_def, symbolGram_def, hp_trig.periodic t,
            show t + 2 * Real.pi + Real.pi = t + Real.pi + 2 * Real.pi by ring,
            hp_trig.periodic (t + Real.pi)]
        rw [h1]; exact hper_gram.int_mul m θ_red
      calc μ ≤ minHermitianEigenvalue (symbolGram p θ_red) := hθ_min hmem
        _ = minHermitianEigenvalue (symbolGram p θ) := by rw [hper]
        _ = minHermitianEigenvalue (symbolGram p θ) * ‖WithLp.toLp 2 q₀‖ ^ 2 := by
              rw [hq₀, one_pow, mul_one]
        _ ≤ RCLike.re (star q₀ ⬝ᵥ (symbolGram p θ *ᵥ q₀)) :=
              minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct
                (isHermitian_symbolGram p θ) q₀
        _ = ‖WithLp.toLp 2 (p θ *ᵥ q₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2 :=
              re_dotProduct_symbolGram p θ q₀
  refine ⟨2 * L ^ 2 / μ, by positivity, fun θ ↦ ?_⟩
  have hproj_min : ‖WithLp.toLp 2 (p θ *ᵥ q₀ - (star q₀ ⬝ᵥ (p θ *ᵥ q₀)) • q₀)‖ ^ 2 ≤
      ‖WithLp.toLp 2 ((p θ - p θ₀) *ᵥ q₀)‖ ^ 2 := by
    set v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (p θ *ᵥ q₀)
    set e : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 q₀
    have he1 : ‖e‖ = 1 := hq₀
    have hinner_eq : ⟪e, v⟫_ℂ = star q₀ ⬝ᵥ (p θ *ᵥ q₀) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hdiff_eq : WithLp.toLp 2 ((p θ - p θ₀) *ᵥ q₀) =
        (v - ⟪e, v⟫_ℂ • e) + (⟪e, v⟫_ℂ - μ₁) • e := by
      ext i
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, sub_mulVec, hp0, v, e]
      ring
    have horth : ⟪v - ⟪e, v⟫_ℂ • e, (⟪e, v⟫_ℂ - μ₁) • e⟫_ℂ = 0 := by
      simp [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
        he1, inner_conj_symm]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (v - ⟪e, v⟫_ℂ • e) ((⟪e, v⟫_ℂ - μ₁) • e) horth
    have hrew : WithLp.toLp 2 (p θ *ᵥ q₀ - (star q₀ ⬝ᵥ (p θ *ᵥ q₀)) • q₀) =
        v - ⟪e, v⟫_ℂ • e := by rw [hinner_eq]; rfl
    rw [hdiff_eq, sq, sq, hpyth, hrew]
    linarith [mul_nonneg (norm_nonneg ((⟪e, v⟫_ℂ - μ₁) • e))
      (norm_nonneg ((⟪e, v⟫_ℂ - μ₁) • e))]
  have h1_bound : ‖WithLp.toLp 2 ((p θ - p θ₀) *ᵥ q₀)‖ ^ 2 ≤
      L ^ 2 * (2 - 2 * Real.cos (θ - θ₀)) := by
    have hmv := l2_opNorm_mulVec (p θ - p θ₀) (WithLp.toLp 2 q₀)
    rw [hq₀, mul_one] at hmv
    exact (pow_le_pow_left₀ (norm_nonneg _) hmv 2).trans (hL_sq θ θ₀)
  have h2_bound : ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2 ≤
      L ^ 2 * (2 - 2 * Real.cos (θ - θ₀)) := by
    have heq : p (θ + Real.pi) *ᵥ q₀ = (p (θ + Real.pi) - p (θ₀ + Real.pi)) *ᵥ q₀ := by
      rw [sub_mulVec, hppi, sub_zero]
    rw [heq]
    have hmv := l2_opNorm_mulVec (p (θ + Real.pi) - p (θ₀ + Real.pi)) (WithLp.toLp 2 q₀)
    rw [hq₀, mul_one] at hmv
    have hshift : θ + Real.pi - (θ₀ + Real.pi) = θ - θ₀ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) hmv 2).trans
      (hshift ▸ hL_sq (θ + Real.pi) (θ₀ + Real.pi))
  calc RCLike.re (star q₀ ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ q₀))
      ≤ (‖WithLp.toLp 2 (p θ *ᵥ q₀ - (star q₀ ⬝ᵥ (p θ *ᵥ q₀)) • q₀)‖ ^ 2 +
          ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2) /
        (‖WithLp.toLp 2 (p θ *ᵥ q₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2) :=
        re_dotProduct_one_sub_symbolProjector_le hp θ hq₀
    _ ≤ (2 * L ^ 2 * (2 - 2 * Real.cos (θ - θ₀))) /
        (‖WithLp.toLp 2 (p θ *ᵥ q₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ q₀)‖ ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ (hμ_pos.trans_le (hμ_le θ)).le
        linarith
    _ ≤ (2 * L ^ 2 * (2 - 2 * Real.cos (θ - θ₀))) / μ := by
        have hcos_nn : 0 ≤ 2 - 2 * Real.cos (θ - θ₀) := by
          linarith [Real.cos_le_one (θ - θ₀)]
        exact div_le_div_of_nonneg_left (by positivity) hμ_pos (hμ_le θ)
    _ = (2 * L ^ 2 / μ) * (2 - 2 * Real.cos (θ - θ₀)) := by ring

end ProjectorRayleighAndConditionII

end Papers.arxiv_2101_06434
