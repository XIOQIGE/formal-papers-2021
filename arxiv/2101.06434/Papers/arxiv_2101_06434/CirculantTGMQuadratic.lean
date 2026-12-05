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

public import Papers.arxiv_2101_06434.CirculantTGM

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.Instances.Matrix

/-!
# Block-Circulant TGM Optimality: Quadratic-Zero and Scalar Theorem 4.1 (`\label{th:tgmopt}`)

Continuation of `CirculantTGM.lean` establishing the quadratic-zero and scalar arbitrary-order
versions of Theorem 4.1 (`\label{th:tgmopt}`, Section 4.1, lines 503–774) of Bolten, Donatelli,
Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `re_dotProduct_one_sub_symbolProjector_le_of_conditionII`: global quadratic chord bound
  $\mathrm{Re}(q_0^H (I_d - \mathbf{s}(\theta)) q_0) \le C_0 (2 - 2\cos(\theta - \theta_0))$
  for any trigonometric polynomial projector symbol satisfying Conditions `(i)` and `(ii)`.
* `satisfiesApproxProperty_of_quadratic_zero` (Full Quadratic-Zero Theorem 4.1):
  level-independent TGM approximation property for any trigonometric polynomial symbols
  $\mathbf{f}, \mathbf{p}$ satisfying `\eqref{eqn:condition_on_f}` with a quadratic lower bound on
  $\lambda_{\min}(\mathbf{f}(\theta))$ and Conditions `(i)` and `(ii)`.
* `satisfiesApproxProperty_of_conditionIII_fin_one` (Scalar Arbitrary-Order Theorem 4.1):
  level-independent TGM approximation property in the scalar case (`d = 1`) for arbitrary zero
  order under `\eqref{eqn:condition_on_f}`, Condition `(i)`, and Condition `(iii)`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### Quadratic-Zero and Scalar Theorem 4.1 (`\label{th:tgmopt}`) -/

section QuadraticAndScalarTheoremFourOne

private lemma re_dotProduct_symbolGram_eq {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ)
    (v : Fin d → ℂ) :
    RCLike.re (star v ⬝ᵥ (symbolGram p θ *ᵥ v)) =
      ‖WithLp.toLp 2 (p θ *ᵥ v)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ v)‖ ^ 2 := by
  have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (p θ *ᵥ v)
  have h2 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (p (θ + Real.pi) *ᵥ v)
  rw [hermitianNormSq_def, one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at h1 h2
  rw [symbolGram_def, add_mulVec, dotProduct_add, map_add, h1, h2]

private lemma exists_preimage_of_conditionII {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp : SatisfiesSymbolConditionI p) {θ₀ : ℝ}
    {e : Fin d → ℂ} (he_norm : ‖WithLp.toLp 2 e‖ = 1) (he_ii : symbolProjector p θ₀ *ᵥ e = e) :
    ∃ u₀ : Fin d → ℂ, u₀ ≠ 0 ∧ p θ₀ *ᵥ u₀ = e ∧ p (θ₀ + Real.pi) *ᵥ u₀ = 0 := by
  let u₀ : Fin d → ℂ := (symbolGram p θ₀)⁻¹ *ᵥ ((p θ₀)ᴴ *ᵥ e)
  have hp0_u0 : p θ₀ *ᵥ u₀ = e := by
    dsimp only [u₀]
    rw [mulVec_mulVec, mulVec_mulVec, ← symbolProjector_def, he_ii]
  have hu0_ne : u₀ ≠ 0 := by
    intro h0
    rw [h0, mulVec_zero] at hp0_u0
    rw [← hp0_u0, WithLp.toLp_zero, norm_zero] at he_norm
    norm_num at he_norm
  have hppi_u0 : p (θ₀ + Real.pi) *ᵥ u₀ = 0 := by
    have hG_det := (symbolGram p θ₀).isUnit_iff_isUnit_det.mp
      ((satisfiesSymbolConditionI_iff p).mp hp θ₀).isUnit
    have hGu0 : symbolGram p θ₀ *ᵥ u₀ = (p θ₀)ᴴ *ᵥ e := by
      dsimp only [u₀]
      rw [mulVec_mulVec, mul_nonsing_inv _ hG_det, one_mulVec]
    have he_self : RCLike.re (star e ⬝ᵥ e) = 1 := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) e
      rw [hermitianNormSq_def, one_mulVec, he_norm, one_pow] at h1; exact h1
    have hlhs : RCLike.re (star u₀ ⬝ᵥ (symbolGram p θ₀ *ᵥ u₀)) = 1 := by
      rw [hGu0, dotProduct_mulVec, ← star_mulVec, hp0_u0, he_self]
    have hsum := re_dotProduct_symbolGram_eq p θ₀ u₀
    rw [hlhs, hp0_u0, he_norm, one_pow] at hsum
    have hnorm0 : ‖WithLp.toLp 2 (p (θ₀ + Real.pi) *ᵥ u₀)‖ ^ 2 = 0 := by linarith [hsum]
    have h0 : WithLp.toLp 2 (p (θ₀ + Real.pi) *ᵥ u₀) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact congrArg WithLp.ofLp h0
  exact ⟨u₀, hu0_ne, hp0_u0, hppi_u0⟩

private lemma exists_symbolGram_min_pos {d : ℕ} [NeZero d]
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp_trig : IsTrigPolySymbol p)
    (hp : SatisfiesSymbolConditionI p) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (θ : ℝ) (v : Fin d → ℂ),
      μ * ‖WithLp.toLp 2 v‖ ^ 2 ≤
        ‖WithLp.toLp 2 (p θ *ᵥ v)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ v)‖ ^ 2 := by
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
  have hμ_pos : 0 < μ :=
    minHermitianEigenvalue_pos ((satisfiesSymbolConditionI_iff p).mp hp θ_min)
  refine ⟨μ, hμ_pos, fun θ v ↦ ?_⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ_red : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have hmem : θ_red ∈ Set.Icc 0 (2 * Real.pi) := by
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ h2pi).mp (Int.floor_le _)),
      sub_le_iff_le_add'.mpr ?_⟩
    have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
    linarith [hlt]
  have hper : symbolGram p θ = symbolGram p θ_red := by
    have h1 : θ = θ_red + (m : ℝ) * (2 * Real.pi) := by dsimp only [θ_red]; ring
    have hper_gram : Function.Periodic (symbolGram p) (2 * Real.pi) := fun t ↦ by
      rw [symbolGram_def, symbolGram_def, hp_trig.periodic t,
        show t + 2 * Real.pi + Real.pi = t + Real.pi + 2 * Real.pi by ring,
        hp_trig.periodic (t + Real.pi)]
    rw [h1]; exact hper_gram.int_mul m θ_red
  calc μ * ‖WithLp.toLp 2 v‖ ^ 2
      ≤ minHermitianEigenvalue (symbolGram p θ_red) * ‖WithLp.toLp 2 v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hθ_min hmem) (sq_nonneg _)
    _ = minHermitianEigenvalue (symbolGram p θ) * ‖WithLp.toLp 2 v‖ ^ 2 := by rw [hper]
    _ ≤ RCLike.re (star v ⬝ᵥ (symbolGram p θ *ᵥ v)) :=
        minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct (isHermitian_symbolGram p θ) v
    _ = ‖WithLp.toLp 2 (p θ *ᵥ v)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ v)‖ ^ 2 :=
        re_dotProduct_symbolGram_eq p θ v

private lemma re_dotProduct_one_sub_symbolProjector_le_of_preimage {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp : SatisfiesSymbolConditionI p) (θ : ℝ)
    {e u₀ : Fin d → ℂ} (he_norm : ‖WithLp.toLp 2 e‖ = 1) (hu0_ne : u₀ ≠ 0) :
    RCLike.re (star e ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ e)) ≤
      (‖WithLp.toLp 2 (p θ *ᵥ u₀ - (star e ⬝ᵥ (p θ *ᵥ u₀)) • e)‖ ^ 2 +
        ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2) /
      (‖WithLp.toLp 2 (p θ *ᵥ u₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2) := by
  have hden_pos : 0 < ‖WithLp.toLp 2 (p θ *ᵥ u₀)‖ ^ 2 +
      ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2 := by
    rw [← re_dotProduct_symbolGram_eq]
    exact ((satisfiesSymbolConditionI_iff p).mp hp θ).re_dotProduct_pos hu0_ne
  have hcs := norm_sq_div_re_symbolGram_le_re_symbolProjector hp θ e u₀ hu0_ne
  have he_self : RCLike.re (star e ⬝ᵥ e) = 1 := by
    have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) e
    rw [hermitianNormSq_def, one_mulVec, he_norm, one_pow] at h1; exact h1
  have hpyth : ‖WithLp.toLp 2 (p θ *ᵥ u₀ - (star e ⬝ᵥ (p θ *ᵥ u₀)) • e)‖ ^ 2 =
      ‖WithLp.toLp 2 (p θ *ᵥ u₀)‖ ^ 2 - ‖star e ⬝ᵥ (p θ *ᵥ u₀)‖ ^ 2 := by
    set v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (p θ *ᵥ u₀)
    set eLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 e
    have hinner_eq : ⟪eLp, v⟫_ℂ = star e ⬝ᵥ (p θ *ᵥ u₀) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hsub : WithLp.toLp 2 (p θ *ᵥ u₀ - (star e ⬝ᵥ (p θ *ᵥ u₀)) • e) =
        v - ⟪eLp, v⟫_ℂ • eLp := by rw [hinner_eq]; rfl
    rw [hsub, @norm_sub_sq ℂ, norm_smul, he_norm, mul_one, hinner_eq]
    have hre : RCLike.re ⟪v, (star e ⬝ᵥ (p θ *ᵥ u₀)) • eLp⟫_ℂ =
        ‖star e ⬝ᵥ (p θ *ᵥ u₀)‖ ^ 2 := by
      have hconj : ⟪v, eLp⟫_ℂ = (starRingEnd ℂ) (star e ⬝ᵥ (p θ *ᵥ u₀)) := by
        rw [← inner_conj_symm v eLp, hinner_eq]
      rw [inner_smul_right, hconj, Complex.mul_conj', ← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    change ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, (star e ⬝ᵥ (p θ *ᵥ u₀)) • eLp⟫_ℂ +
      ‖star e ⬝ᵥ (p θ *ᵥ u₀)‖ ^ 2 = _
    rw [hre]; ring
  rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, he_self, hpyth]
  have hdiv : (‖WithLp.toLp 2 (p θ *ᵥ u₀)‖ ^ 2 - ‖star e ⬝ᵥ (p θ *ᵥ u₀)‖ ^ 2 +
        ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2) /
      (‖WithLp.toLp 2 (p θ *ᵥ u₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2) =
      1 - ‖star e ⬝ᵥ (p θ *ᵥ u₀)‖ ^ 2 /
        (‖WithLp.toLp 2 (p θ *ᵥ u₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2) := by
    field_simp [hden_pos.ne']; ring
  rw [hdiv]; linarith [hcs]

private lemma norm_proj_residual_le_norm_sub {d : ℕ} {v e : Fin d → ℂ}
    (he_norm : ‖WithLp.toLp 2 e‖ = 1) :
    ‖WithLp.toLp 2 (v - (star e ⬝ᵥ v) • e)‖ ^ 2 ≤ ‖WithLp.toLp 2 (v - e)‖ ^ 2 := by
  set vLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v
  set eLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 e
  have hinner_eq : ⟪eLp, vLp⟫_ℂ = star e ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hdiff_eq : WithLp.toLp 2 (v - e) =
      (vLp - ⟪eLp, vLp⟫_ℂ • eLp) + (⟪eLp, vLp⟫_ℂ - 1) • eLp := by
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, vLp, eLp]
    ring
  have horth : ⟪vLp - ⟪eLp, vLp⟫_ℂ • eLp, (⟪eLp, vLp⟫_ℂ - 1) • eLp⟫_ℂ = 0 := by
    have he_inner : ⟪eLp, eLp⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he_norm]; norm_num
    rw [inner_smul_right, inner_sub_left, inner_smul_left, he_inner, mul_one,
      inner_conj_symm, sub_self, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (vLp - ⟪eLp, vLp⟫_ℂ • eLp) ((⟪eLp, vLp⟫_ℂ - 1) • eLp) horth
  have hrew : WithLp.toLp 2 (v - (star e ⬝ᵥ v) • e) = vLp - ⟪eLp, vLp⟫_ℂ • eLp := by
    rw [hinner_eq]; rfl
  rw [hdiff_eq, sq, sq, hpyth, hrew]
  linarith [mul_nonneg (norm_nonneg ((⟪eLp, vLp⟫_ℂ - 1) • eLp))
    (norm_nonneg ((⟪eLp, vLp⟫_ℂ - 1) • eLp))]

/-- **Global quadratic chord bound from Condition `(ii)`**: for any trigonometric polynomial
projector symbol `p` satisfying Conditions `(i)` and `(ii)` at `(θ₀, q₀)`, the nonnegative Rayleigh
quotient `Re (q₀ᴴ (I_d - s(θ)) q₀)` obeys
`Re (q₀ᴴ (I_d - s(θ)) q₀) ≤ C₀ * (2 - 2 * cos (θ - θ₀))` globally on `ℝ`. -/
theorem re_dotProduct_one_sub_symbolProjector_le_of_conditionII {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (hp_trig : IsTrigPolySymbol p) (hp : SatisfiesSymbolConditionI p)
    (hii : SatisfiesSymbolConditionII p θ₀ q₀) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ θ : ℝ,
      RCLike.re (star q₀ ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ q₀)) ≤
        C₀ * (2 - 2 * Real.cos (θ - θ₀)) := by
  by_cases hq0 : q₀ = 0
  · refine ⟨0, le_refl 0, fun θ ↦ ?_⟩
    rw [hq0, star_zero, zero_dotProduct, map_zero, zero_mul]
  · have hd : 0 < d := by
      by_contra h0; push Not at h0
      have hd0 : d = 0 := Nat.le_zero.mp h0; subst hd0
      exact hq0 (Subsingleton.elim q₀ 0)
    have : NeZero d := ⟨hd.ne'⟩
    have hn_pos : 0 < ‖WithLp.toLp 2 q₀‖ := norm_pos_iff.mpr (by simpa using hq0)
    set n : ℝ := ‖WithLp.toLp 2 q₀‖
    let e : Fin d → ℂ := (n : ℂ)⁻¹ • q₀
    have he_norm : ‖WithLp.toLp 2 e‖ = 1 := by
      change ‖(n : ℂ)⁻¹ • WithLp.toLp 2 q₀‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
        inv_mul_cancel₀ hn_pos.ne']
    have he_ii : symbolProjector p θ₀ *ᵥ e = e := by
      dsimp only [e]; rw [mulVec_smul, (satisfiesSymbolConditionII_iff p θ₀ q₀).mp hii]
    obtain ⟨u₀, hu0_ne, hp0_u0, hppi_u0⟩ := exists_preimage_of_conditionII hp he_norm he_ii
    rcases hp_trig.norm_sub_sq_le_two_sub_two_cos with ⟨L, _hL_nn, hL_sq⟩
    obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_symbolGram_min_pos hp_trig hp
    have hu0_norm_pos : 0 < ‖WithLp.toLp 2 u₀‖ := norm_pos_iff.mpr (by simpa using hu0_ne)
    refine ⟨n ^ 2 * (2 * L ^ 2 / μ), by positivity, fun θ ↦ ?_⟩
    have hden_ge := hμ_le θ u₀
    have hden_pos : 0 < ‖WithLp.toLp 2 (p θ *ᵥ u₀)‖ ^ 2 +
        ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2 :=
      lt_of_lt_of_le (by positivity) hden_ge
    have h1_bound : ‖WithLp.toLp 2 (p θ *ᵥ u₀ - (star e ⬝ᵥ (p θ *ᵥ u₀)) • e)‖ ^ 2 ≤
        L ^ 2 * ‖WithLp.toLp 2 u₀‖ ^ 2 * (2 - 2 * Real.cos (θ - θ₀)) := by
      have hsub : p θ *ᵥ u₀ - e = (p θ - p θ₀) *ᵥ u₀ := by rw [sub_mulVec, hp0_u0]
      have hmv := l2_opNorm_mulVec (p θ - p θ₀) (WithLp.toLp 2 u₀)
      calc ‖WithLp.toLp 2 (p θ *ᵥ u₀ - (star e ⬝ᵥ (p θ *ᵥ u₀)) • e)‖ ^ 2
          ≤ ‖WithLp.toLp 2 (p θ *ᵥ u₀ - e)‖ ^ 2 := norm_proj_residual_le_norm_sub he_norm
        _ = ‖WithLp.toLp 2 ((p θ - p θ₀) *ᵥ u₀)‖ ^ 2 := by rw [hsub]
        _ ≤ (‖p θ - p θ₀‖ * ‖WithLp.toLp 2 u₀‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hmv 2
        _ = ‖p θ - p θ₀‖ ^ 2 * ‖WithLp.toLp 2 u₀‖ ^ 2 := by ring
        _ ≤ (L ^ 2 * (2 - 2 * Real.cos (θ - θ₀))) * ‖WithLp.toLp 2 u₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hL_sq θ θ₀) (sq_nonneg _)
        _ = L ^ 2 * ‖WithLp.toLp 2 u₀‖ ^ 2 * (2 - 2 * Real.cos (θ - θ₀)) := by ring
    have h2_bound : ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2 ≤
        L ^ 2 * ‖WithLp.toLp 2 u₀‖ ^ 2 * (2 - 2 * Real.cos (θ - θ₀)) := by
      have heq : p (θ + Real.pi) *ᵥ u₀ = (p (θ + Real.pi) - p (θ₀ + Real.pi)) *ᵥ u₀ := by
        rw [sub_mulVec, hppi_u0, sub_zero]
      have hmv := l2_opNorm_mulVec (p (θ + Real.pi) - p (θ₀ + Real.pi)) (WithLp.toLp 2 u₀)
      have hshift : θ + Real.pi - (θ₀ + Real.pi) = θ - θ₀ := by ring
      calc ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2
          = ‖WithLp.toLp 2 ((p (θ + Real.pi) - p (θ₀ + Real.pi)) *ᵥ u₀)‖ ^ 2 := by rw [heq]
        _ ≤ (‖p (θ + Real.pi) - p (θ₀ + Real.pi)‖ * ‖WithLp.toLp 2 u₀‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hmv 2
        _ = ‖p (θ + Real.pi) - p (θ₀ + Real.pi)‖ ^ 2 * ‖WithLp.toLp 2 u₀‖ ^ 2 := by ring
        _ ≤ (L ^ 2 * (2 - 2 * Real.cos (θ - θ₀))) * ‖WithLp.toLp 2 u₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hshift ▸ hL_sq (θ + Real.pi) (θ₀ + Real.pi)) (sq_nonneg _)
        _ = L ^ 2 * ‖WithLp.toLp 2 u₀‖ ^ 2 * (2 - 2 * Real.cos (θ - θ₀)) := by ring
    have hcos_nn : 0 ≤ 2 - 2 * Real.cos (θ - θ₀) := by linarith [Real.cos_le_one (θ - θ₀)]
    have he_bound : RCLike.re (star e ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ e)) ≤
        (2 * L ^ 2 / μ) * (2 - 2 * Real.cos (θ - θ₀)) :=
      calc RCLike.re (star e ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ e))
          ≤ (‖WithLp.toLp 2 (p θ *ᵥ u₀ - (star e ⬝ᵥ (p θ *ᵥ u₀)) • e)‖ ^ 2 +
              ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2) /
            (‖WithLp.toLp 2 (p θ *ᵥ u₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2) :=
            re_dotProduct_one_sub_symbolProjector_le_of_preimage hp θ he_norm hu0_ne
        _ ≤ (2 * L ^ 2 * ‖WithLp.toLp 2 u₀‖ ^ 2 * (2 - 2 * Real.cos (θ - θ₀))) /
            (‖WithLp.toLp 2 (p θ *ᵥ u₀)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ u₀)‖ ^ 2) :=
            div_le_div_of_nonneg_right (by linarith [h1_bound, h2_bound]) hden_pos.le
        _ ≤ (2 * L ^ 2 * ‖WithLp.toLp 2 u₀‖ ^ 2 * (2 - 2 * Real.cos (θ - θ₀))) /
            (μ * ‖WithLp.toLp 2 u₀‖ ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (2 * L ^ 2 / μ) * (2 - 2 * Real.cos (θ - θ₀)) := by
            field_simp [hμ_pos.ne', hu0_norm_pos.ne']
    have hq_eq : q₀ = (n : ℂ) • e := by
      dsimp only [e]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn_pos.ne'), one_smul]
    have hre_scale : RCLike.re (star q₀ ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ q₀)) =
        n ^ 2 * RCLike.re (star e ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ e)) := by
      rw [hq_eq, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow]
      change (((n ^ 2 : ℝ) : ℂ) * (star e ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ e))).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    rw [hre_scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left he_bound (sq_nonneg n)

/-- **Full Quadratic-Zero Theorem 4.1 (`satisfiesApproxProperty_of_quadratic_zero`)**: suppose `f`
and `p` are trigonometric polynomials satisfying `SatisfiesSingleZeroSymbol f θ₀ q₀` with a
quadratic lower bound `c₁ * (2 - 2 * cos (θ - θ₀)) ≤ minHermitianEigenvalue (f θ)` (`c₁ > 0`),
Condition `(i)` (`SatisfiesSymbolConditionI p`), and Condition `(ii)`
(`SatisfiesSymbolConditionII p θ₀ q₀`). Then there exists `γ > 0` independent of `k` such that
`SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ` holds for all
`k ≥ 1`. -/
theorem satisfiesApproxProperty_of_quadratic_zero {d : ℕ} [NeZero d]
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (hf_trig : IsTrigPolySymbol f) (hf : SatisfiesSingleZeroSymbol f θ₀ q₀)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hf_quad_lo : ∀ θ : ℝ, c₁ * (2 - 2 * Real.cos (θ - θ₀)) ≤ minHermitianEigenvalue (f θ))
    (hp_trig : IsTrigPolySymbol p) (hp : SatisfiesSymbolConditionI p)
    (hii : SatisfiesSymbolConditionII p θ₀ q₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, [NeZero k] →
      SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ := by
  rcases re_dotProduct_one_sub_symbolProjector_le_of_conditionII hp_trig hp hii with
    ⟨C₀, hC₀_nn, hC₀_bound⟩
  exact satisfiesApproxProperty_of_quadratic_zero_and_vec_bound hf_trig hf hc₁ hf_quad_lo
    hp_trig.continuous hp_trig.periodic hp hC₀_nn hC₀_bound

private lemma posDef_of_singleZero_dist {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {θ₀ : ℝ} {q₀ : Fin d → ℂ} (hf : SatisfiesSingleZeroSymbol f θ₀ q₀) {θ : ℝ}
    (hpos : 0 < |θ - θ₀|) (hlt : |θ - θ₀| < 2 * Real.pi) : (f θ).PosDef := by
  rw [satisfiesSingleZeroSymbol_iff] at hf
  refine hf.2.2.2.2.2.2 θ fun m hm ↦ ?_
  have hsub : θ - θ₀ = (m : ℝ) * (2 * Real.pi) := by linarith [hm]
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hpos hlt
  have hm_ne : m ≠ 0 := by
    intro hm0; rw [hm0, Int.cast_zero, abs_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast this
  nlinarith [Real.pi_pos, hm_ge1, hlt]

private lemma fin_one_eigenvalue_entry {A : Matrix (Fin 1) (Fin 1) ℂ} {w : Fin 1 → ℂ} {μ : ℝ}
    (hw_norm : ‖WithLp.toLp 2 w‖ = 1) (heig : A *ᵥ w = (μ : ℂ) • w) :
    A 0 0 = (μ : ℂ) := by
  have hw0_ne : w 0 ≠ 0 := by
    intro hw0
    have hw_zero : w = 0 := by funext i; fin_cases i; exact hw0
    rw [hw_zero, WithLp.toLp_zero, norm_zero] at hw_norm
    norm_num at hw_norm
  have h0 := congr_fun heig 0
  simp only [mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at h0
  exact mul_right_cancel₀ hw0_ne h0

private lemma symbolProjector_eq_one_at_zero_fin_one
    {f p : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {θ₀ : ℝ} {q₀ : Fin 1 → ℂ}
    (hf : SatisfiesSingleZeroSymbol f θ₀ q₀) (hp_cont : Continuous p)
    (hp : SatisfiesSymbolConditionI p) {w : ℝ → Fin 1 → ℂ} {μ : ℝ → ℝ} {c₃ : ℝ}
    (hw_ev : ∀ᶠ θ in 𝓝 θ₀, ‖WithLp.toLp 2 (w θ)‖ = 1 ∧
      symbolProjector p θ *ᵥ w θ = (μ θ : ℂ) • w θ)
    (hμ_lim : Tendsto (fun θ ↦ (1 - μ θ) / minHermitianEigenvalue (f θ)) (𝓝[≠] θ₀) (𝓝 c₃)) :
    symbolProjector p θ₀ = 1 := by
  have hf_raw := (satisfiesSingleZeroSymbol_iff f θ₀ q₀).mp hf
  have hmin_cont : Continuous fun θ ↦ minHermitianEigenvalue (f θ) :=
    continuous_minHermitianEigenvalue hf_raw.2.1 (fun θ ↦ (hf_raw.2.2.1 θ).isHermitian)
  have hmin0 : minHermitianEigenvalue (f θ₀) = 0 := by
    apply le_antisymm _ (minHermitianEigenvalue_nonneg (hf_raw.2.2.1 θ₀))
    have hray := minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct
      (hf_raw.2.2.1 θ₀).isHermitian q₀
    rw [hf_raw.2.2.2.1, one_pow, mul_one, hf_raw.2.2.2.2.1, dotProduct_zero, map_zero] at hray
    exact hray
  have hmin_pos_within : ∀ᶠ θ in 𝓝[≠] θ₀, 0 < minHermitianEigenvalue (f θ) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨2 * Real.pi, by positivity, fun θ hdist hne ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    exact minHermitianEigenvalue_pos
      (posDef_of_singleZero_dist hf (abs_pos.mpr (sub_ne_zero.mpr hne)) hdist)
  have hmin_lim0 : Tendsto (fun θ ↦ minHermitianEigenvalue (f θ)) (𝓝[≠] θ₀) (𝓝 0) := by
    rw [← hmin0]
    exact (hmin_cont.tendsto θ₀).mono_left nhdsWithin_le_nhds
  have h1subμ_lim : Tendsto (fun θ ↦ 1 - μ θ) (𝓝[≠] θ₀) (𝓝 0) := by
    have hprod := hμ_lim.mul hmin_lim0
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hmin_pos_within] with θ hpos
    exact div_mul_cancel₀ (1 - μ θ) hpos.ne'
  have hμ_lim1 : Tendsto (fun θ ↦ (μ θ : ℂ)) (𝓝[≠] θ₀) (𝓝 (1 : ℂ)) := by
    have hreal : Tendsto μ (𝓝[≠] θ₀) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h1subμ_lim
      rw [sub_zero] at h
      exact h.congr fun θ ↦ by ring
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp hreal
  have hs_lim : Tendsto (fun θ ↦ symbolProjector p θ 0 0) (𝓝[≠] θ₀)
      (𝓝 (symbolProjector p θ₀ 0 0)) :=
    (((continuous_apply 0).comp
      ((continuous_apply 0).comp (continuous_symbolProjector hp_cont hp))).tendsto θ₀).mono_left
      nhdsWithin_le_nhds
  have hs_lim1 : Tendsto (fun θ ↦ symbolProjector p θ 0 0) (𝓝[≠] θ₀) (𝓝 (1 : ℂ)) := by
    refine hμ_lim1.congr' ?_
    filter_upwards [hw_ev.filter_mono nhdsWithin_le_nhds] with θ hθ
    exact (fin_one_eigenvalue_entry hθ.1 hθ.2).symm
  have hs00 : symbolProjector p θ₀ 0 0 = 1 := tendsto_nhds_unique hs_lim hs_lim1
  ext i j; fin_cases i; fin_cases j
  simpa only [Fin.zero_eta, Matrix.one_apply_eq] using hs00

/-- **Scalar (`d = 1`) Arbitrary-Order Theorem 4.1
(`satisfiesApproxProperty_of_conditionIII_fin_one`)**: for scalar ($1 \times 1$) symbols `f` and
`p` satisfying `SatisfiesSingleZeroSymbol f θ₀ q₀`, continuity and $2\pi$-periodicity of `p`,
Condition `(i)` (`SatisfiesSymbolConditionI p`), and Condition `(iii)`
(`SatisfiesSymbolConditionIII f p θ₀ q₀`), there exists `γ > 0` independent of `k` such that
`SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ` holds for all
`k ≥ 1`, regardless of the order of the zero of `f` at `θ₀`. -/
theorem satisfiesApproxProperty_of_conditionIII_fin_one
    {f p : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {θ₀ : ℝ} {q₀ : Fin 1 → ℂ}
    (hf : SatisfiesSingleZeroSymbol f θ₀ q₀)
    (hp_cont : Continuous p) (hp_per : Function.Periodic p (2 * Real.pi))
    (hp : SatisfiesSymbolConditionI p)
    (hiii : SatisfiesSymbolConditionIII f p θ₀ q₀) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, [NeZero k] →
      SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ := by
  have hf_raw := (satisfiesSingleZeroSymbol_iff f θ₀ q₀).mp hf
  rw [satisfiesSymbolConditionIII_iff] at hiii
  rcases hiii with ⟨w, μ, c₃, hw_ev, _hw_lim, hμ_lim⟩
  have hs0_eq_one : symbolProjector p θ₀ = 1 :=
    symbolProjector_eq_one_at_zero_fin_one hf hp_cont hp hw_ev hμ_lim
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hw_ev
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hμ_lim 1 zero_lt_one))
  let δ : ℝ := min (Real.pi / 2) (min r₁ r₂ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_pi : δ ≤ Real.pi / 2 := min_le_left _ _
  have hmin_cont : Continuous fun θ ↦ minHermitianEigenvalue (f θ) :=
    continuous_minHermitianEigenvalue hf_raw.2.1 (fun θ ↦ (hf_raw.2.2.1 θ).isHermitian)
  let K_away : Set ℝ := Set.Icc (θ₀ + δ) (θ₀ + 2 * Real.pi - δ)
  have hK_ne : K_away.Nonempty := Set.nonempty_Icc.mpr (by linarith [hδ_pi, Real.pi_pos])
  obtain ⟨θ_away, hθ_away_mem, hθ_away_min⟩ :=
    isCompact_Icc.exists_isMinOn hK_ne hmin_cont.continuousOn
  have hθ_away_pd : (f θ_away).PosDef := by
    have hgt : 0 < θ_away - θ₀ := by linarith [hθ_away_mem.1, hδ_pos]
    exact posDef_of_singleZero_dist hf (by rw [abs_of_pos hgt]; exact hgt)
      (by rw [abs_of_pos hgt]; linarith [hθ_away_mem.2, hδ_pos])
  set μ_away : ℝ := minHermitianEigenvalue (f θ_away)
  have hμ_away_pos : 0 < μ_away := minHermitianEigenvalue_pos hθ_away_pd
  let c_near : ℝ := |c₃| + 1
  let c_far : ℝ := 1 / μ_away
  let c : ℝ := max c_near c_far
  have hc_pos : 0 < c := lt_max_of_lt_left (by positivity : 0 < c_near)
  refine ⟨2 * c, by positivity, fun k _ ↦
    satisfiesApproxProperty_of_loewner_bound hf_raw.2.1 hf_raw.2.2.1 hp_cont hp_per hp hc_pos
      (fun θ ↦ ?_) k⟩
  let m : ℤ := ⌊(θ - (θ₀ - Real.pi)) / (2 * Real.pi)⌋
  let θ_red : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hred_bounds : θ₀ - Real.pi ≤ θ_red ∧ θ_red ≤ θ₀ + Real.pi := by
    refine ⟨?_, ?_⟩
    · have h := (le_div_iff₀ h2pi_pos).mp (Int.floor_le ((θ - (θ₀ - Real.pi)) / (2 * Real.pi)))
      dsimp only [θ_red, m]; linarith [h]
    · have h := (div_lt_iff₀ h2pi_pos).mp
        (Int.lt_floor_add_one ((θ - (θ₀ - Real.pi)) / (2 * Real.pi)))
      dsimp only [θ_red, m]; linarith [h]
  have hf_per_eq : f θ = f θ_red := by
    have h1 : θ = θ_red + (m : ℝ) * (2 * Real.pi) := by dsimp only [θ_red]; ring
    rw [h1]; exact hf_raw.1.int_mul m θ_red
  have hs_per_eq : symbolProjector p θ = symbolProjector p θ_red := by
    have h1 : θ = θ_red + (m : ℝ) * (2 * Real.pi) := by dsimp only [θ_red]; ring
    have hs_per : Function.Periodic (symbolProjector p) (2 * Real.pi) := fun t ↦ by
      rw [symbolProjector_def, symbolProjector_def, hp_per t, symbolGram_def, symbolGram_def,
        hp_per t, show t + 2 * Real.pi + Real.pi = t + Real.pi + 2 * Real.pi by ring,
        hp_per (t + Real.pi)]
    rw [h1]; exact hs_per.int_mul m θ_red
  rw [hf_per_eq, hs_per_eq, Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hDiff_herm : (((c : ℝ) : ℂ) • f θ_red - (1 - symbolProjector p θ_red)).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (hf_raw.2.2.1 θ_red).isHermitian.eq,
      (posSemidef_one_sub_symbolProjector hp θ_red).isHermitian.eq]
  refine ⟨hDiff_herm, fun x ↦
    RCLike.nonneg_iff.mpr ⟨?_, hDiff_herm.im_star_dotProduct_mulVec_self x⟩⟩
  have hre_split : RCLike.re (star x ⬝ᵥ ((((c : ℝ) : ℂ) • f θ_red -
        (1 - symbolProjector p θ_red)) *ᵥ x)) =
      c * RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) -
        RCLike.re (star x ⬝ᵥ ((1 - symbolProjector p θ_red) *ᵥ x)) := by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, map_sub]
    change (((c : ℝ) : ℂ) * (star x ⬝ᵥ (f θ_red *ᵥ x))).re - _ = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  rw [hre_split, sub_nonneg]
  have hf_nn : 0 ≤ RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) :=
    (hf_raw.2.2.1 θ_red).re_dotProduct_nonneg x
  by_cases hθ0 : θ_red = θ₀
  · rw [hθ0, hs0_eq_one, sub_self, zero_mulVec, dotProduct_zero, map_zero]
    exact mul_nonneg hc_pos.le (by rwa [← hθ0])
  · by_cases hnear : |θ_red - θ₀| ≤ δ
    · have hδ_half : δ ≤ min r₁ r₂ / 2 := min_le_right _ _
      have hdist_lt_r1 : dist θ_red θ₀ < r₁ := by
        rw [Real.dist_eq]; linarith [hnear, hδ_half, min_le_left r₁ r₂, hr₁_pos]
      have hdist_lt_r2 : dist θ_red θ₀ < r₂ := by
        rw [Real.dist_eq]; linarith [hnear, hδ_half, min_le_right r₁ r₂, hr₂_pos]
      have hw_red := hr₁ hdist_lt_r1
      have hratio_dist := hr₂ hdist_lt_r2 hθ0
      rw [Real.dist_eq] at hratio_dist
      have hratio_le : (1 - μ θ_red) / minHermitianEigenvalue (f θ_red) ≤ c_near := by
        have hsub : (1 - μ θ_red) / minHermitianEigenvalue (f θ_red) - c₃ ≤ 1 :=
          (le_abs_self _).trans hratio_dist.le
        dsimp only [c_near]; linarith [hsub, le_abs_self c₃]
      have hmin_pos : 0 < minHermitianEigenvalue (f θ_red) :=
        minHermitianEigenvalue_pos (posDef_of_singleZero_dist hf
          (abs_pos.mpr (sub_ne_zero.mpr hθ0)) (by linarith [hnear, hδ_pi, Real.pi_pos]))
      have h1subμ_le : 1 - μ θ_red ≤ c_near * minHermitianEigenvalue (f θ_red) :=
        (div_le_iff₀ hmin_pos).mp hratio_le
      have hs_red : symbolProjector p θ_red 0 0 = (μ θ_red : ℂ) :=
        fin_one_eigenvalue_entry hw_red.1 hw_red.2
      have hM_x : RCLike.re (star x ⬝ᵥ ((1 - symbolProjector p θ_red) *ᵥ x)) =
          (1 - μ θ_red) * ‖WithLp.toLp 2 x‖ ^ 2 := by
        have hmul : (1 - symbolProjector p θ_red) *ᵥ x = ((1 - μ θ_red : ℝ) : ℂ) • x := by
          funext i; fin_cases i
          simp only [Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_one, Matrix.sub_apply,
            Matrix.one_apply_eq, hs_red, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
            Complex.ofReal_one]
        have hx_self : RCLike.re (star x ⬝ᵥ x) = ‖WithLp.toLp 2 x‖ ^ 2 := by
          have h1 := hermitianNormSq_one (I := Fin 1) (𝕜 := ℂ) x
          rw [hermitianNormSq_def, one_mulVec] at h1; exact h1
        rw [hmul, dotProduct_smul, smul_eq_mul]
        change (((1 - μ θ_red : ℝ) : ℂ) * (star x ⬝ᵥ x)).re = _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        change (1 - μ θ_red) * RCLike.re (star x ⬝ᵥ x) = _
        rw [hx_self]
      have hlow := minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct
        (hf_raw.2.2.1 θ_red).isHermitian x
      calc RCLike.re (star x ⬝ᵥ ((1 - symbolProjector p θ_red) *ᵥ x))
          = (1 - μ θ_red) * ‖WithLp.toLp 2 x‖ ^ 2 := hM_x
        _ ≤ (c_near * minHermitianEigenvalue (f θ_red)) * ‖WithLp.toLp 2 x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1subμ_le (sq_nonneg _)
        _ = c_near * (minHermitianEigenvalue (f θ_red) * ‖WithLp.toLp 2 x‖ ^ 2) := by ring
        _ ≤ c_near * RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
        _ ≤ c * RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) :=
            mul_le_mul_of_nonneg_right (le_max_left c_near c_far) hf_nn
    · push Not at hnear
      have hM_norm_le :
          RCLike.re (star x ⬝ᵥ ((1 - symbolProjector p θ_red) *ᵥ x)) ≤
            ‖WithLp.toLp 2 x‖ ^ 2 := by
        have h_s_nn := (posSemidef_symbolProjector hp θ_red).re_dotProduct_nonneg x
        have hx_self : RCLike.re (star x ⬝ᵥ x) = ‖WithLp.toLp 2 x‖ ^ 2 := by
          have h1 := hermitianNormSq_one (I := Fin 1) (𝕜 := ℂ) x
          rw [hermitianNormSq_def, one_mulVec] at h1; exact h1
        rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hx_self]
        linarith [h_s_nn]
      have hθ_far_min : μ_away ≤ minHermitianEigenvalue (f θ_red) := by
        rcases lt_or_gt_of_ne hθ0 with hlt | hgt
        · have hshift_mem : θ_red + 2 * Real.pi ∈ K_away := by
            have habs : θ₀ - θ_red > δ := by rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hnear
            exact ⟨by linarith [hred_bounds.1, hδ_pi], by linarith [habs]⟩
          have hper2 : f (θ_red + 2 * Real.pi) = f θ_red := hf_raw.1 θ_red
          have hmin_le : μ_away ≤ minHermitianEigenvalue (f (θ_red + 2 * Real.pi)) :=
            hθ_away_min hshift_mem
          rwa [hper2] at hmin_le
        · have hmem : θ_red ∈ K_away := by
            have habs : θ_red - θ₀ > δ := by rwa [abs_of_pos (sub_pos.mpr hgt)] at hnear
            exact ⟨by linarith [habs], by linarith [hred_bounds.2, hδ_pi]⟩
          exact hθ_away_min hmem
      have hlow : μ_away * ‖WithLp.toLp 2 x‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) :=
        (mul_le_mul_of_nonneg_right hθ_far_min (sq_nonneg _)).trans
          (minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct (hf_raw.2.2.1 θ_red).isHermitian x)
      have hstep : ‖WithLp.toLp 2 x‖ ^ 2 ≤ c_far * RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) := by
        dsimp only [c_far]; rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hμ_away_pos]
        linarith [hlow]
      exact hM_norm_le.trans (hstep.trans (mul_le_mul_of_nonneg_right (le_max_right c_near c_far)
        hf_nn))

end QuadraticAndScalarTheoremFourOne

end Papers.arxiv_2101_06434
