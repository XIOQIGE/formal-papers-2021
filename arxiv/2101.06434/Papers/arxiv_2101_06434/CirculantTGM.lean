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

public import Papers.arxiv_2101_06434.CirculantConditionII

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Block-Circulant TGM Optimality: Repaired Theorem 4.1 (`\label{th:tgmopt}`)

Formalization of the core repaired versions of Theorem 4.1 (`\label{th:tgmopt}`, Section 4.1,
lines 503–774) of Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard
Lean axioms. See `CirculantTGMQuadratic.lean` for the quadratic-zero and scalar arbitrary-order
corollaries, `CirculantTGMLemmas.lean` for the order-4 counterexample and Remark 4.4, and
`CirculantConditionIII.lean` for Lemma 4.5.

## Main declarations

* `satisfiesApproxProperty_of_loewner_bound` (Repaired Theorem 4.1A): level-independent TGM
  approximation property from the global symbol Loewner bound
  $I_d - \mathbf{s}(\theta) \le c \, \mathbf{f}(\theta)$.
* `satisfiesApproxProperty_of_quadratic_zero_and_vec_bound` (Repaired Theorem 4.1B):
  level-independent TGM approximation property from a quadratic lower bound on
  $\lambda_{\min}(\mathbf{f}(\theta))$ and a quadratic chord bound on
  $\mathrm{Re}(q_0^H (I_d - \mathbf{s}(\theta)) q_0)$ (valid even when `1` is a multiple
  eigenvalue of $\mathbf{s}(\theta_0)$).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 2. Repaired Theorem 4.1 (`\label{th:tgmopt}`) -/

section RepairedTheoremFourOne

/-- **Repaired Theorem 4.1A (`satisfiesApproxProperty_of_loewner_bound`)**: if `f` is continuous and
pointwise PSD, `p` is continuous, $2\pi$-periodic, and satisfies Condition `(i)`, and
`1 - symbolProjector p θ ≤ (c : ℂ) • f θ` holds for all `θ ∈ ℝ` with `c > 0`, then
`SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) (2 * c)` holds for
every `k ≥ 1`. -/
theorem satisfiesApproxProperty_of_loewner_bound {d : ℕ}
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hf_cont : Continuous f)
    (hf_psd : ∀ θ, (f θ).PosSemidef) (hp_cont : Continuous p)
    (hp_per : Function.Periodic p (2 * Real.pi)) (hp : SatisfiesSymbolConditionI p)
    {c : ℝ} (hc : 0 < c)
    (hloewner : ∀ θ : ℝ, 1 - symbolProjector p θ ≤ ((c : ℝ) : ℂ) • f θ) :
    ∀ k : ℕ, [NeZero k] →
      SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) (2 * c) := by
  have hdom : ∀ θ : ℝ,
      aliasingProjectorResidual p θ ≤ ((2 * c : ℝ) : ℂ) • aliasingBlockDiag f θ := fun θ ↦ by
    refine (aliasingProjectorResidual_le_two_smul_aliasingBlockDiag hp_per hp θ).trans ?_
    rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    have h0 := Matrix.le_iff.mp (hloewner θ)
    have hpi := Matrix.le_iff.mp (hloewner (θ + Real.pi))
    have hH : (((2 * c : ℝ) : ℂ) • aliasingBlockDiag f θ -
        (2 : ℂ) • aliasingBlockDiag (fun t ↦ 1 - symbolProjector p t) θ).IsHermitian := by
      have hc_star : star ((c : ℝ) : ℂ) = ((c : ℝ) : ℂ) := Complex.conj_ofReal c
      have h2c_star : star ((2 * c : ℝ) : ℂ) = ((2 * c : ℝ) : ℂ) := Complex.conj_ofReal (2 * c)
      ext ⟨b₁, α⟩ ⟨b₂, β⟩
      by_cases hb : b₁ = b₂
      · subst hb
        fin_cases b₁
        · have h := congr_fun (congr_fun h0.isHermitian.eq α) β
          simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
            aliasingBlockDiag_apply, Fin.zero_eta, ↓reduceIte, smul_eq_mul, star_sub, star_mul,
            star_ofNat, hc_star, h2c_star] at h ⊢
          push_cast at h ⊢
          linear_combination 2 * h
        · have h := congr_fun (congr_fun hpi.isHermitian.eq α) β
          simp only [conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
            aliasingBlockDiag_apply, Fin.mk_one, one_ne_zero, ↓reduceIte, smul_eq_mul, star_sub,
            star_mul, star_ofNat, hc_star, h2c_star] at h ⊢
          push_cast at h ⊢
          linear_combination 2 * h
      · simp [conjTranspose_apply, hb, Ne.symm hb]
    refine ⟨hH, fun w ↦ RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self w⟩⟩
    let w₀ : Fin d → ℂ := fun α ↦ w (0, α)
    let w₁ : Fin d → ℂ := fun α ↦ w (1, α)
    have hdecomp : star w ⬝ᵥ ((((2 * c : ℝ) : ℂ) • aliasingBlockDiag f θ -
          (2 : ℂ) • aliasingBlockDiag (fun t ↦ 1 - symbolProjector p t) θ) *ᵥ w) =
        (2 : ℂ) * (star w₀ ⬝ᵥ ((((c : ℝ) : ℂ) • f θ - (1 - symbolProjector p θ)) *ᵥ w₀)) +
        (2 : ℂ) * (star w₁ ⬝ᵥ ((((c : ℝ) : ℂ) • f (θ + Real.pi) -
          (1 - symbolProjector p (θ + Real.pi))) *ᵥ w₁)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum,
        Matrix.sub_apply, Matrix.smul_apply, aliasingBlockDiag_apply, smul_eq_mul, Pi.star_apply]
      congr 1 <;> refine Finset.sum_congr rfl fun α _ ↦ ?_
      · simp only [Fin.isValue, ↓reduceIte, zero_ne_one, mul_zero, sub_zero, zero_mul,
          Finset.sum_const_zero, add_zero, Finset.mul_sum, w₀]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        push_cast; ring
      · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, sub_zero, zero_mul,
          Finset.sum_const_zero, zero_add, Finset.mul_sum, w₁]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        push_cast; ring
    rw [hdecomp, map_add]
    have hnn0 := h0.re_dotProduct_nonneg w₀
    have hnn1 := hpi.re_dotProduct_nonneg w₁
    have hre2 : ∀ z : ℂ, RCLike.re ((2 : ℂ) * z) = 2 * RCLike.re z := fun z ↦ by
      change ((2 : ℂ) * z).re = 2 * z.re; simp
    rw [hre2, hre2]; linarith
  exact (satisfiesApproxProperty_circulantProjector_of_aliasing_away hf_cont hf_psd hp_cont hp
    (θ₀ := 0) (by positivity : 0 < 2 * c) (fun θ _ ↦ hdom θ)).2

private lemma hermitian_quad_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (x : Fin d → ℂ) :
    let B := hA.eigenvectorBasis
    let xLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
    ‖xLp‖ ^ 2 = ∑ i : Fin d, ‖B.repr xLp i‖ ^ 2 ∧
      RCLike.re (star x ⬝ᵥ (A *ᵥ x)) = ∑ i : Fin d, hA.eigenvalues i * ‖B.repr xLp i‖ ^ 2 := by
  intro B xLp
  have hnorm : ‖xLp‖ ^ 2 = ∑ i : Fin d, ‖B.repr xLp i‖ ^ 2 := by
    rw [← B.repr.norm_map xLp, EuclideanSpace.norm_sq_eq]
  have hrepr : ∀ i : Fin d, B.repr (WithLp.toLp 2 (A *ᵥ x)) i =
      (hA.eigenvalues i : ℂ) * B.repr xLp i := fun i ↦ by
    rw [B.repr_apply_apply, B.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, xLp]
    have hcomm : (A *ᵥ x) ⬝ᵥ star (B i).ofLp = x ⬝ᵥ star (Aᴴ *ᵥ (B i).ofLp) := by
      rw [dotProduct_comm, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec,
        dotProduct_comm]
    rw [hcomm, hA.eq, hA.mulVec_eigenvectorBasis i]
    change x ⬝ᵥ star (hA.eigenvalues i • (B i).ofLp) = _
    rw [star_smul, star_trivial, dotProduct_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_eq_mul]
    rfl
  refine ⟨hnorm, ?_⟩
  have hinner : star x ⬝ᵥ (A *ᵥ x) = ⟪xLp, WithLp.toLp 2 (A *ᵥ x)⟫_ℂ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, xLp]; exact dotProduct_comm _ _
  rw [hinner, ← B.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, hrepr, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

private lemma min_second_eigenvalue_pos_of_single_zero {d : ℕ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (hf : SatisfiesSingleZeroSymbol f θ₀ q₀) :
    ∃ μ₂ : ℝ, 0 < μ₂ ∧ ∀ w : Fin d → ℂ, star q₀ ⬝ᵥ w = 0 →
      μ₂ * ‖WithLp.toLp 2 w‖ ^ 2 ≤ RCLike.re (star w ⬝ᵥ (f θ₀ *ᵥ w)) := by
  have hd : 0 < d := hf.pos_dim
  have : NeZero d := ⟨hd.ne'⟩
  rw [satisfiesSingleZeroSymbol_iff] at hf
  have hpsd0 := hf.2.2.1 θ₀
  have hH0 := hpsd0.isHermitian
  let S_pos : Finset (Fin d) := Finset.univ.filter fun i ↦ 0 < hH0.eigenvalues i
  by_cases hS_empty : S_pos = ∅
  · refine ⟨1, zero_lt_one, fun w hw_orth ↦ ?_⟩
    have hall0 : ∀ i : Fin d, hH0.eigenvalues i = 0 := fun i ↦ by
      have hle : hH0.eigenvalues i ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hmem : i ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
        rw [hS_empty] at hmem; exact Finset.notMem_empty i hmem
      exact le_antisymm hle (hpsd0.eigenvalues_nonneg i)
    have hfw0 : f θ₀ *ᵥ w = 0 := by
      have hspec := hH0.spectral_theorem
      have hdiag0 : diagonal (RCLike.ofReal ∘ hH0.eigenvalues) =
          (0 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij, hall0]
      have hf0 : f θ₀ = 0 := by rw [hspec, hdiag0, map_zero]
      rw [hf0, zero_mulVec]
    rcases hf.2.2.2.2.2.1 w hfw0 with ⟨c, rfl⟩
    have hq_self : star q₀ ⬝ᵥ q₀ = 1 := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) q₀
      rw [hermitianNormSq_def, one_mulVec, hf.2.2.2.1, one_pow] at h1
      have him := (isHermitian_one (n := Fin d) (α := ℂ)).im_star_dotProduct_mulVec_self q₀
      rw [one_mulVec] at him
      exact Complex.ext h1 (by simpa using him)
    rw [dotProduct_smul, hq_self, smul_eq_mul, mul_one] at hw_orth
    rw [hw_orth, zero_smul, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
      mulVec_zero, dotProduct_zero, map_zero]
  · have hS_ne : S_pos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
    let μ₂ : ℝ := S_pos.inf' hS_ne hH0.eigenvalues
    have hμ₂_pos : 0 < μ₂ :=
      (Finset.lt_inf'_iff hS_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    refine ⟨μ₂, hμ₂_pos, fun w hw_orth ↦ ?_⟩
    let B := hH0.eigenvectorBasis
    let wLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
    obtain ⟨hnorm, hquad⟩ := hermitian_quad_eq_sum_eigenvalues hH0 w
    have hzero_coord : ∀ i : Fin d, i ∉ S_pos → B.repr wLp i = 0 := fun i hi ↦ by
      have heig0 : hH0.eigenvalues i = 0 := by
        have hle : hH0.eigenvalues i ≤ 0 := by
          by_contra hgt; push Not at hgt
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
        exact le_antisymm hle (hpsd0.eigenvalues_nonneg i)
      have hmul0 : f θ₀ *ᵥ (B i).ofLp = 0 := by
        rw [hH0.mulVec_eigenvectorBasis i, heig0, zero_smul]
      rcases hf.2.2.2.2.2.1 (B i).ofLp hmul0 with ⟨c, hc⟩
      rw [B.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hc,
        star_smul, smul_dotProduct, hw_orth, smul_zero]
    rw [hnorm, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ S_pos
    · exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ hi) (sq_nonneg _)
    · rw [hzero_coord i hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]

/-- **Repaired Theorem 4.1B (`satisfiesApproxProperty_of_quadratic_zero_and_vec_bound`)**: suppose
`f` is a trigonometric polynomial satisfying `SatisfiesSingleZeroSymbol f θ₀ q₀` with a quadratic
zero lower bound `c₁ * (2 - 2 * cos (θ - θ₀)) ≤ minHermitianEigenvalue (f θ)` (`c₁ > 0`), and `p`
is continuous, $2\pi$-periodic, satisfies Condition `(i)`, and obeys the quadratic Rayleigh bound
`Re (q₀ᴴ (I_d - s(θ)) q₀) ≤ C₀ * (2 - 2 * cos (θ - θ₀))`. Then there exists `γ > 0` independent of
`k` such that `SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ` holds
for all `k ≥ 1` (even when `1` is a multiple eigenvalue of `s(θ₀)`!). -/
theorem satisfiesApproxProperty_of_quadratic_zero_and_vec_bound {d : ℕ} [NeZero d]
    {f p : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (hf_trig : IsTrigPolySymbol f) (hf : SatisfiesSingleZeroSymbol f θ₀ q₀)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hf_quad : ∀ θ : ℝ, c₁ * (2 - 2 * Real.cos (θ - θ₀)) ≤ minHermitianEigenvalue (f θ))
    (hp_cont : Continuous p) (hp_per : Function.Periodic p (2 * Real.pi))
    (hp : SatisfiesSymbolConditionI p) {C₀ : ℝ} (_hC₀ : 0 ≤ C₀)
    (hp_vec : ∀ θ : ℝ,
      RCLike.re (star q₀ ⬝ᵥ ((1 - symbolProjector p θ) *ᵥ q₀)) ≤
        C₀ * (2 - 2 * Real.cos (θ - θ₀))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, [NeZero k] →
      SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ := by
  rcases hf_trig.norm_sub_sq_le_two_sub_two_cos with ⟨Lf, hLf_nn, hLf_sq⟩
  rcases min_second_eigenvalue_pos_of_single_zero hf with ⟨μ₂, hμ₂_pos, hμ₂_orth⟩
  rw [satisfiesSingleZeroSymbol_iff] at hf
  have hmin_cont : Continuous fun θ ↦ minHermitianEigenvalue (f θ) :=
    continuous_minHermitianEigenvalue hf.2.1 (fun θ ↦ (hf.2.2.1 θ).isHermitian)
  have hcos_pos_near : ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi / 2 ∧
      ∀ φ : ℝ, |φ| ≤ δ → Lf * Real.sqrt (2 - 2 * Real.cos φ) ≤ μ₂ / 2 := by
    let δ₀ : ℝ := min (Real.pi / 2) (μ₂ / (2 * (Lf + 1)))
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
    refine ⟨δ₀, hδ₀_pos, min_le_left _ _, fun φ hφ ↦ ?_⟩
    have hcos_le : 2 - 2 * Real.cos φ ≤ φ ^ 2 := by
      have hhalf : 2 - 2 * Real.cos φ = 4 * Real.sin (φ / 2) ^ 2 := by
        have h := Real.cos_two_mul (φ / 2)
        rw [show 2 * (φ / 2) = φ by ring] at h
        linarith [Real.sin_sq_add_cos_sq (φ / 2)]
      have hsin : |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
      have hsin_sq : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
        rw [← sq_abs, ← sq_abs (φ / 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      linarith
    have hsqrt_le : Real.sqrt (2 - 2 * Real.cos φ) ≤ |φ| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcos_le
    have hφ_bound : |φ| ≤ μ₂ / (2 * (Lf + 1)) := hφ.trans (min_le_right _ _)
    calc Lf * Real.sqrt (2 - 2 * Real.cos φ)
        ≤ Lf * |φ| := mul_le_mul_of_nonneg_left hsqrt_le hLf_nn
      _ ≤ (Lf + 1) * (μ₂ / (2 * (Lf + 1))) := by
          exact mul_le_mul (by linarith) hφ_bound (abs_nonneg _) (by positivity)
      _ = μ₂ / 2 := by field_simp [show Lf + 1 ≠ 0 by positivity]
  rcases hcos_pos_near with ⟨δ, hδ_pos, hδ_pi, hδ_small⟩
  let K_away : Set ℝ := Set.Icc (θ₀ + δ) (θ₀ + 2 * Real.pi - δ)
  have hK_ne : K_away.Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨θ_away, hθ_away_mem, hθ_away_min⟩ :=
    isCompact_Icc.exists_isMinOn hK_ne hmin_cont.continuousOn
  have hθ_away_pd : (f θ_away).PosDef := by
    refine hf.2.2.2.2.2.2 θ_away fun m hm ↦ ?_
    have h1 := hθ_away_mem.1; have h2 := hθ_away_mem.2
    rw [hm] at h1 h2
    have hpi_pos := Real.pi_pos
    have hm_gt0 : (0 : ℝ) < (m : ℝ) := by
      have : 0 < (m : ℝ) * (2 * Real.pi) := by linarith
      exact (mul_pos_iff_of_pos_right (by positivity)).mp this
    have hm_lt1 : (m : ℝ) < 1 := by
      have : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
      exact (mul_lt_mul_iff_left₀ (by positivity)).mp this
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Int.cast_pos.mp hm_gt0)
    linarith
  set μ_away : ℝ := minHermitianEigenvalue (f θ_away)
  have hμ_away_pos : 0 < μ_away := minHermitianEigenvalue_pos hθ_away_pd
  let c_near : ℝ := (2 * C₀ + 32 * Lf ^ 2 / μ₂ ^ 2) / c₁ + 8 / μ₂
  let c_far : ℝ := 1 / μ_away
  let c : ℝ := max c_near c_far
  have hc_near_pos : 0 < c_near := by positivity
  have hc_pos : 0 < c := lt_max_of_lt_left hc_near_pos
  refine ⟨2 * c, by positivity, fun k _ ↦
    satisfiesApproxProperty_of_loewner_bound hf.2.1 hf.2.2.1 hp_cont hp_per hp hc_pos
      (fun θ ↦ ?_) k⟩
  let m : ℤ := ⌊(θ - (θ₀ - Real.pi)) / (2 * Real.pi)⌋
  let θ_red : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hred_bounds : θ₀ - Real.pi ≤ θ_red ∧ θ_red ≤ θ₀ + Real.pi := by
    refine ⟨?_, ?_⟩
    · have h := (le_div_iff₀ h2pi_pos).mp (Int.floor_le ((θ - (θ₀ - Real.pi)) / (2 * Real.pi)))
      dsimp only [θ_red, m]; linarith
    · have h := (div_lt_iff₀ h2pi_pos).mp
        (Int.lt_floor_add_one ((θ - (θ₀ - Real.pi)) / (2 * Real.pi)))
      dsimp only [θ_red, m]; linarith
  have hf_per_eq : f θ = f θ_red := by
    have h1 : θ = θ_red + (m : ℝ) * (2 * Real.pi) := by dsimp only [θ_red]; ring
    rw [h1]; exact hf.1.int_mul m θ_red
  have hs_per_eq : symbolProjector p θ = symbolProjector p θ_red := by
    have h1 : θ = θ_red + (m : ℝ) * (2 * Real.pi) := by dsimp only [θ_red]; ring
    have hs_per : Function.Periodic (symbolProjector p) (2 * Real.pi) := fun t ↦ by
      rw [symbolProjector_def, symbolProjector_def, hp_per t, symbolGram_def, symbolGram_def,
        hp_per t, show t + 2 * Real.pi + Real.pi = t + Real.pi + 2 * Real.pi by ring,
        hp_per (t + Real.pi)]
    rw [h1]; exact hs_per.int_mul m θ_red
  rw [hf_per_eq, hs_per_eq]
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hDiff_herm : (((c : ℝ) : ℂ) • f θ_red - (1 - symbolProjector p θ_red)).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (hf.2.2.1 θ_red).isHermitian.eq, (posSemidef_one_sub_symbolProjector hp θ_red).isHermitian.eq]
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
  have hM_norm_le : ∀ v : Fin d → ℂ,
      RCLike.re (star v ⬝ᵥ ((1 - symbolProjector p θ_red) *ᵥ v)) ≤ ‖WithLp.toLp 2 v‖ ^ 2 :=
    fun v ↦ by
      have h_s_nn := (posSemidef_symbolProjector hp θ_red).re_dotProduct_nonneg v
      have hv_self : RCLike.re (star v ⬝ᵥ v) = ‖WithLp.toLp 2 v‖ ^ 2 := by
        have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) v
        rw [hermitianNormSq_def, one_mulVec] at h1; exact h1
      rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hv_self]
      linarith
  by_cases hnear : |θ_red - θ₀| ≤ δ
  · set α_c : ℂ := star q₀ ⬝ᵥ x
    let w : Fin d → ℂ := x - α_c • q₀
    have hq_norm : ‖WithLp.toLp 2 q₀‖ = 1 := hf.2.2.2.1
    have hq_self : star q₀ ⬝ᵥ q₀ = 1 := by
      have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) q₀
      rw [hermitianNormSq_def, one_mulVec, hq_norm, one_pow] at h1
      have him := (isHermitian_one (n := Fin d) (α := ℂ)).im_star_dotProduct_mulVec_self q₀
      rw [one_mulVec] at him
      exact Complex.ext h1 (by simpa using him)
    have hw_orth : star q₀ ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [dotProduct_sub, dotProduct_smul, hq_self, smul_eq_mul, mul_one, sub_self]
    have hx_decomp : x = α_c • q₀ + w := by dsimp only [w]; abel
    have hx_pyth : ‖WithLp.toLp 2 x‖ ^ 2 = ‖α_c‖ ^ 2 + ‖WithLp.toLp 2 w‖ ^ 2 := by
      let uLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (α_c • q₀)
      let wLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
      have horth : ⟪uLp, wLp⟫_ℂ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        change star (α_c • q₀) ⬝ᵥ w = 0
        rw [star_smul, smul_dotProduct, hw_orth, smul_zero]
      have hp_eq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero uLp wLp horth
      have hu_n : ‖uLp‖ = ‖α_c‖ := by
        change ‖α_c • WithLp.toLp 2 q₀‖ = ‖α_c‖
        rw [norm_smul, hq_norm, mul_one]
      have hx_uw : WithLp.toLp 2 x = uLp + wLp := by rw [hx_decomp]; rfl
      rw [hx_uw, sq, hp_eq, hu_n]; ring
    set Δ : ℝ := 2 - 2 * Real.cos (θ_red - θ₀)
    have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith [Real.cos_le_one (θ_red - θ₀)]
    have hpsd_1s := posSemidef_one_sub_symbolProjector hp θ_red
    set M := 1 - symbolProjector p θ_red
    have hM_para : ∀ u₁ u₂ : Fin d → ℂ,
        RCLike.re (star (u₁ + u₂) ⬝ᵥ (M *ᵥ (u₁ + u₂))) ≤
          2 * RCLike.re (star u₁ ⬝ᵥ (M *ᵥ u₁)) + 2 * RCLike.re (star u₂ ⬝ᵥ (M *ᵥ u₂)) :=
      fun u₁ u₂ ↦ by
        have hdiff_nn := hpsd_1s.re_dotProduct_nonneg (u₁ - u₂)
        have hexp : star (u₁ + u₂) ⬝ᵥ (M *ᵥ (u₁ + u₂)) + star (u₁ - u₂) ⬝ᵥ (M *ᵥ (u₁ - u₂)) =
            (2 : ℂ) * (star u₁ ⬝ᵥ (M *ᵥ u₁)) + (2 : ℂ) * (star u₂ ⬝ᵥ (M *ᵥ u₂)) := by
          simp only [star_add, star_sub, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub,
            add_dotProduct, sub_dotProduct]
          ring
        have hre := congrArg RCLike.re hexp
        have hre2 : ∀ z : ℂ, RCLike.re ((2 : ℂ) * z) = 2 * RCLike.re z := fun z ↦ by
          change ((2 : ℂ) * z).re = 2 * z.re; simp
        rw [map_add, map_add, hre2, hre2] at hre
        linarith
    have hM_q0 : RCLike.re (star (α_c • q₀) ⬝ᵥ (M *ᵥ (α_c • q₀))) ≤ C₀ * Δ * ‖α_c‖ ^ 2 := by
      have hscale : star (α_c • q₀) ⬝ᵥ (M *ᵥ (α_c • q₀)) =
          ((‖α_c‖ ^ 2 : ℝ) : ℂ) * (star q₀ ⬝ᵥ (M *ᵥ q₀)) := by
        rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, Complex.star_def, mul_comm ((starRingEnd ℂ) α_c) α_c, Complex.mul_conj',
          Complex.ofReal_pow]
      have hre_scale : RCLike.re (star (α_c • q₀) ⬝ᵥ (M *ᵥ (α_c • q₀))) =
          ‖α_c‖ ^ 2 * RCLike.re (star q₀ ⬝ᵥ (M *ᵥ q₀)) := by
        rw [hscale]
        change (((‖α_c‖ ^ 2 : ℝ) : ℂ) * (star q₀ ⬝ᵥ (M *ᵥ q₀))).re = _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rfl
      rw [hre_scale]
      have h := mul_le_mul_of_nonneg_left (hp_vec θ_red) (sq_nonneg ‖α_c‖)
      linarith
    have hRHS_bound : RCLike.re (star x ⬝ᵥ (M *ᵥ x)) ≤
        2 * C₀ * Δ * ‖α_c‖ ^ 2 + 2 * ‖WithLp.toLp 2 w‖ ^ 2 := by
      calc RCLike.re (star x ⬝ᵥ (M *ᵥ x))
          = RCLike.re (star (α_c • q₀ + w) ⬝ᵥ (M *ᵥ (α_c • q₀ + w))) := by rw [← hx_decomp]
        _ ≤ 2 * RCLike.re (star (α_c • q₀) ⬝ᵥ (M *ᵥ (α_c • q₀))) +
              2 * RCLike.re (star w ⬝ᵥ (M *ᵥ w)) := hM_para _ _
        _ ≤ 2 * (C₀ * Δ * ‖α_c‖ ^ 2) + 2 * ‖WithLp.toLp 2 w‖ ^ 2 := by
              linarith [hM_q0, hM_norm_le w]
        _ = 2 * C₀ * Δ * ‖α_c‖ ^ 2 + 2 * ‖WithLp.toLp 2 w‖ ^ 2 := by ring
    have hLHS_1 : c₁ * Δ * ‖α_c‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) := by
      calc c₁ * Δ * ‖α_c‖ ^ 2
          ≤ c₁ * Δ * (‖α_c‖ ^ 2 + ‖WithLp.toLp 2 w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖WithLp.toLp 2 w‖])
              (mul_nonneg hc₁.le hΔ_nn)
        _ = c₁ * Δ * ‖WithLp.toLp 2 x‖ ^ 2 := by rw [hx_pyth]
        _ ≤ minHermitianEigenvalue (f θ_red) * ‖WithLp.toLp 2 x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hf_quad θ_red) (sq_nonneg _)
        _ ≤ RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) :=
            minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct (hf.2.2.1 θ_red).isHermitian x
    have hdiff_norm : ‖f θ_red - f θ₀‖ ≤ Lf * Real.sqrt Δ := by
      have hsq := hLf_sq θ_red θ₀
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg Lf), Real.sqrt_sq hLf_nn])
    have hsmall : Lf * Real.sqrt Δ ≤ μ₂ / 2 := hδ_small (θ_red - θ₀) hnear
    have hF_expand : (μ₂ / 4) * ‖WithLp.toLp 2 w‖ ^ 2 -
        (4 * Lf ^ 2 / μ₂) * Δ * ‖α_c‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) := by
      set F := f θ_red
      have hF_H := (hf.2.2.1 θ_red).isHermitian
      have hF_qq_nn : 0 ≤ RCLike.re (star (α_c • q₀) ⬝ᵥ (F *ᵥ (α_c • q₀))) :=
        (hf.2.2.1 θ_red).re_dotProduct_nonneg (α_c • q₀)
      have hF_split : RCLike.re (star x ⬝ᵥ (F *ᵥ x)) =
          RCLike.re (star (α_c • q₀) ⬝ᵥ (F *ᵥ (α_c • q₀))) +
          2 * RCLike.re (star (α_c • q₀) ⬝ᵥ ((F - f θ₀) *ᵥ w)) +
          RCLike.re (star w ⬝ᵥ (f θ₀ *ᵥ w)) +
          RCLike.re (star w ⬝ᵥ ((F - f θ₀) *ᵥ w)) := by
        have hf0_qw : star (α_c • q₀) ⬝ᵥ (f θ₀ *ᵥ w) = 0 := by
          have hrev : star (star (f θ₀ *ᵥ w) ⬝ᵥ (α_c • q₀)) =
              star (α_c • q₀) ⬝ᵥ (f θ₀ *ᵥ w) := by
            rw [star_dotProduct, star_star]
          rw [← hrev, star_mulVec, (hf.2.2.1 θ₀).isHermitian.eq, ← dotProduct_mulVec,
            mulVec_smul, hf.2.2.2.2.1, smul_zero, dotProduct_zero, star_zero]
        have hsymm : RCLike.re (star w ⬝ᵥ (F *ᵥ (α_c • q₀))) =
            RCLike.re (star (α_c • q₀) ⬝ᵥ (F *ᵥ w)) := by
          have hconj : star (star (α_c • q₀) ⬝ᵥ (F *ᵥ w)) = star w ⬝ᵥ (F *ᵥ (α_c • q₀)) := by
            rw [star_dotProduct, star_star, star_mulVec, hF_H.eq, ← dotProduct_mulVec]
          rw [← hconj]; exact Complex.conj_re _
        have hbilin : star x ⬝ᵥ (F *ᵥ x) =
            star (α_c • q₀) ⬝ᵥ (F *ᵥ (α_c • q₀)) +
            star (α_c • q₀) ⬝ᵥ (F *ᵥ w) +
            star w ⬝ᵥ (F *ᵥ (α_c • q₀)) +
            star w ⬝ᵥ (F *ᵥ w) := by
          rw [hx_decomp, star_add, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
          abel
        have h1 : star (α_c • q₀) ⬝ᵥ (F *ᵥ w) = star (α_c • q₀) ⬝ᵥ ((F - f θ₀) *ᵥ w) := by
          rw [sub_mulVec, dotProduct_sub, hf0_qw, sub_zero]
        have h2 : star w ⬝ᵥ (F *ᵥ w) =
            star w ⬝ᵥ (f θ₀ *ᵥ w) + star w ⬝ᵥ ((F - f θ₀) *ᵥ w) := by
          rw [sub_mulVec, dotProduct_sub]; abel
        rw [hbilin, map_add, map_add, map_add, hsymm, h1, h2, map_add]
        ring
      have hcross : |RCLike.re (star (α_c • q₀) ⬝ᵥ ((F - f θ₀) *ᵥ w))| ≤
          (Lf * Real.sqrt Δ) * ‖α_c‖ * ‖WithLp.toLp 2 w‖ := by
        let uLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (α_c • q₀)
        let zLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 ((F - f θ₀) *ᵥ w)
        have hinner : star (α_c • q₀) ⬝ᵥ ((F - f θ₀) *ᵥ w) = ⟪uLp, zLp⟫_ℂ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        have hu_n : ‖uLp‖ = ‖α_c‖ := by
          change ‖α_c • WithLp.toLp 2 q₀‖ = ‖α_c‖
          rw [norm_smul, hq_norm, mul_one]
        have hz_le : ‖zLp‖ ≤ (Lf * Real.sqrt Δ) * ‖WithLp.toLp 2 w‖ :=
          (l2_opNorm_mulVec _ (WithLp.toLp 2 w)).trans
            (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _))
        calc |RCLike.re (star (α_c • q₀) ⬝ᵥ ((F - f θ₀) *ᵥ w))|
            ≤ ‖⟪uLp, zLp⟫_ℂ‖ := by rw [hinner]; exact Complex.abs_re_le_norm _
          _ ≤ ‖uLp‖ * ‖zLp‖ := @norm_inner_le_norm ℂ _ _ _ _ uLp zLp
          _ = ‖α_c‖ * ‖zLp‖ := by rw [hu_n]
          _ ≤ ‖α_c‖ * ((Lf * Real.sqrt Δ) * ‖WithLp.toLp 2 w‖) :=
              mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
          _ = (Lf * Real.sqrt Δ) * ‖α_c‖ * ‖WithLp.toLp 2 w‖ := by ring
      have hww_err : |RCLike.re (star w ⬝ᵥ ((F - f θ₀) *ᵥ w))| ≤
          (μ₂ / 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by
        let wLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 w
        let zLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 ((F - f θ₀) *ᵥ w)
        have hinner : star w ⬝ᵥ ((F - f θ₀) *ᵥ w) = ⟪wLp, zLp⟫_ℂ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        have hz_le : ‖zLp‖ ≤ (μ₂ / 2) * ‖wLp‖ :=
          (l2_opNorm_mulVec _ wLp).trans
            (mul_le_mul_of_nonneg_right (hdiff_norm.trans hsmall) (norm_nonneg _))
        calc |RCLike.re (star w ⬝ᵥ ((F - f θ₀) *ᵥ w))|
            ≤ ‖⟪wLp, zLp⟫_ℂ‖ := by rw [hinner]; exact Complex.abs_re_le_norm _
          _ ≤ ‖wLp‖ * ‖zLp‖ := @norm_inner_le_norm ℂ _ _ _ _ wLp zLp
          _ ≤ ‖wLp‖ * ((μ₂ / 2) * ‖wLp‖) :=
              mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
          _ = (μ₂ / 2) * ‖WithLp.toLp 2 w‖ ^ 2 := by ring
      have hcross_young : 2 * ((Lf * Real.sqrt Δ) * ‖α_c‖ * ‖WithLp.toLp 2 w‖) ≤
          (4 * Lf ^ 2 / μ₂) * Δ * ‖α_c‖ ^ 2 + (μ₂ / 4) * ‖WithLp.toLp 2 w‖ ^ 2 := by
        have hsq_nn : 0 ≤ (2 * Lf * Real.sqrt Δ * ‖α_c‖ - (μ₂ / 2) * ‖WithLp.toLp 2 w‖) ^ 2 :=
          sq_nonneg _
        have hdiv := div_nonneg hsq_nn (by positivity : (0 : ℝ) ≤ μ₂)
        have hexp : (2 * Lf * Real.sqrt Δ * ‖α_c‖ - (μ₂ / 2) * ‖WithLp.toLp 2 w‖) ^ 2 / μ₂ =
            (4 * Lf ^ 2 / μ₂) * (Real.sqrt Δ) ^ 2 * ‖α_c‖ ^ 2 +
            (μ₂ / 4) * ‖WithLp.toLp 2 w‖ ^ 2 -
            2 * ((Lf * Real.sqrt Δ) * ‖α_c‖ * ‖WithLp.toLp 2 w‖) := by
          field_simp [hμ₂_pos.ne']; ring
        rw [hexp, Real.sq_sqrt hΔ_nn] at hdiv
        linarith
      have hc1 := neg_abs_le (RCLike.re (star (α_c • q₀) ⬝ᵥ ((F - f θ₀) *ᵥ w)))
      have hc2 := neg_abs_le (RCLike.re (star w ⬝ᵥ ((F - f θ₀) *ᵥ w)))
      have hw0 := hμ₂_orth w hw_orth
      rw [hF_split]
      linarith
    have hf_nn : 0 ≤ RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) :=
      (hf.2.2.1 θ_red).re_dotProduct_nonneg x
    have hc_ge : c_near ≤ c := le_max_left c_near c_far
    have hcomb : 2 * C₀ * Δ * ‖α_c‖ ^ 2 + 2 * ‖WithLp.toLp 2 w‖ ^ 2 ≤
        c_near * RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) := by
      have hw1 := mul_le_mul_of_nonneg_left hLHS_1
        (by positivity : 0 ≤ (2 * C₀ + 32 * Lf ^ 2 / μ₂ ^ 2) / c₁)
      have hw2 := mul_le_mul_of_nonneg_left hF_expand (by positivity : 0 ≤ 8 / μ₂)
      have hsum_eq :
          ((2 * C₀ + 32 * Lf ^ 2 / μ₂ ^ 2) / c₁) * (c₁ * Δ * ‖α_c‖ ^ 2) +
            (8 / μ₂) * ((μ₂ / 4) * ‖WithLp.toLp 2 w‖ ^ 2 -
              (4 * Lf ^ 2 / μ₂) * Δ * ‖α_c‖ ^ 2) =
          2 * C₀ * Δ * ‖α_c‖ ^ 2 + 2 * ‖WithLp.toLp 2 w‖ ^ 2 := by
        field_simp [hc₁.ne', hμ₂_pos.ne']; ring
      have hcoeff : c_near * RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) =
          ((2 * C₀ + 32 * Lf ^ 2 / μ₂ ^ 2) / c₁) * RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) +
            (8 / μ₂) * RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) := by
        dsimp only [c_near]; ring
      linarith
    exact hRHS_bound.trans (hcomb.trans (mul_le_mul_of_nonneg_right hc_ge hf_nn))
  · push Not at hnear
    have hθ_far_min : μ_away ≤ minHermitianEigenvalue (f θ_red) := by
      rcases lt_or_gt_of_ne (fun heq : θ_red = θ₀ ↦ by
        rw [heq, sub_self, abs_zero] at hnear; linarith) with hlt | hgt
      · have hshift_mem : θ_red + 2 * Real.pi ∈ K_away := by
          have habs : θ₀ - θ_red > δ := by rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hnear
          exact ⟨by linarith [hred_bounds.1], by linarith⟩
        have hper2 : f (θ_red + 2 * Real.pi) = f θ_red := hf.1 θ_red
        simpa [hper2] using hθ_away_min hshift_mem
      · have hmem : θ_red ∈ K_away := by
          have habs : θ_red - θ₀ > δ := by rwa [abs_of_pos (sub_pos.mpr hgt)] at hnear
          exact ⟨by linarith, by linarith [hred_bounds.2]⟩
        exact hθ_away_min hmem
    have hf_nn : 0 ≤ RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) :=
      (hf.2.2.1 θ_red).re_dotProduct_nonneg x
    have hc_ge : c_far ≤ c := le_max_right c_near c_far
    have hlow : μ_away * ‖WithLp.toLp 2 x‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) :=
      (mul_le_mul_of_nonneg_right hθ_far_min (sq_nonneg _)).trans
        (minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct (hf.2.2.1 θ_red).isHermitian x)
    have hstep : ‖WithLp.toLp 2 x‖ ^ 2 ≤ c_far * RCLike.re (star x ⬝ᵥ (f θ_red *ᵥ x)) := by
      dsimp only [c_far]; rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hμ_away_pos]
      linarith
    exact (hM_norm_le x).trans (hstep.trans (mul_le_mul_of_nonneg_right hc_ge hf_nn))

end RepairedTheoremFourOne

end Papers.arxiv_2101_06434
