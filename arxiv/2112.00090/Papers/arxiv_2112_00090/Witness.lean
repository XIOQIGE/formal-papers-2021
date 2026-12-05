module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Máté Matolcsi, Mihály Weiner, "A rigidity
   property of complete systems of mutually unbiased bases", arXiv:2112.00090 (v1),
   https://arxiv.org/abs/2112.00090, DOI: https://doi.org/10.1142/S1230161221500128. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00090.Rigidity

/-!
# Intended-Domain Witness in Dimension `d = 2` (`n = 6`)

Constructs the canonical complete system of `d + 1 = 3` mutually unbiased bases in `ℂ^2`
(`n = 6` unit vectors) and verifies joint satisfiability and non-degeneracy of the paper's
hypotheses and main theorems on this intended-domain family, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2112_00090.witnessMUBVectors`: the 6 vectors of the computational, Hadamard
  (`X`), and `Y` orthonormal bases in `ℂ^2`.
- `Papers.arxiv_2112_00090.witnessMUBVectors_norm`,
  `Papers.arxiv_2112_00090.witnessMUBVectors_pair`,
  `Papers.arxiv_2112_00090.witnessMUBVectors_injective`: unit norm, the `{0, 1 / √2}`
  inner-product dichotomy, and distinctness.
- `Papers.arxiv_2112_00090.witnessMUB_complete`,
  `Papers.arxiv_2112_00090.witnessMUB_orthonormalBasis`,
  `Papers.arxiv_2112_00090.witnessMUB_graphIso`,
  `Papers.arxiv_2112_00090.witnessMUB_edgeCount_and_proj`,
  `Papers.arxiv_2112_00090.witness_traceRankEquality_rankOne`: concrete non-vacuity and
  non-degeneracy checks for the main rigidity theorems, the `|E| = 3` edge count, the rank-`3`
  Hilbert–Schmidt projection, and the spectral trace-rank equality characterization.

## Source correspondence

- `main.tex` (`arXiv:2112.00090v1`):
  - Intended-domain witness in `d = 2`, `n = 6` verifying joint satisfiability of the hypotheses
    of Section 2 (, ).

## Formalization Notes

None.
-/

public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2112_00090

private noncomputable def vec2 (x y : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun i ↦ if i = 0 then x else y

private lemma vec2_inner (x₁ y₁ x₂ y₂ : ℂ) :
    inner ℂ (vec2 x₁ y₁) (vec2 x₂ y₂) = x₂ * star x₁ + y₂ * star y₁ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rfl

private lemma vec2_norm_sq (x y : ℂ) :
    ‖vec2 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma vec2_norm_eq_one {x y : ℂ} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
    ‖vec2 x y‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq, h, Real.sqrt_one]

private noncomputable def invSqrt2C : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ)

private lemma star_invSqrt2C : star invSqrt2C = invSqrt2C := by
  simp [invSqrt2C]

private lemma invSqrt2C_mul_self : invSqrt2C * invSqrt2C = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [invSqrt2C, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]

private lemma norm_invSqrt2C : ‖invSqrt2C‖ = (Real.sqrt 2)⁻¹ := by
  rw [invSqrt2C, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_pm_half_I (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I)‖ = (Real.sqrt 2)⁻¹ := by
  have h1 : ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ)‖ = (2 : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h2 : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      ← Complex.normSq_eq_norm_sq]
    have hre : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
    have him : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    rw [Complex.normSq_apply, hre, him]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  rw [norm_mul, h1, h2]
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

/-- The canonical system of `n = 6` unit vectors in `ℂ^2` (`d = 2`) forming `d + 1 = 3`
mutually unbiased orthonormal bases (computational, Hadamard `X`, and `Y`). -/
noncomputable def witnessMUBVectors (j : Fin 6) : EuclideanSpace ℂ (Fin 2) :=
  if j.1 = 0 then vec2 1 0
  else if j.1 = 1 then vec2 0 1
  else if j.1 = 2 then vec2 invSqrt2C invSqrt2C
  else if j.1 = 3 then vec2 invSqrt2C (-invSqrt2C)
  else if j.1 = 4 then vec2 invSqrt2C (Complex.I * invSqrt2C)
  else vec2 invSqrt2C (-(Complex.I * invSqrt2C))

/-- Every vector in `witnessMUBVectors` has unit norm. -/
theorem witnessMUBVectors_norm (j : Fin 6) : ‖witnessMUBVectors j‖ = 1 := by
  fin_cases j <;>
    (simp only [witnessMUBVectors]; norm_num; apply vec2_norm_eq_one; simp [norm_invSqrt2C])
  all_goals ring

/-- Distinct vectors in `witnessMUBVectors` are either orthogonal (`|⟪b_j, b_k⟫| = 0`) or
unbiased (`|⟪b_j, b_k⟫| = 1 / √2`). -/
theorem witnessMUBVectors_pair (j k : Fin 6) (hjk : j ≠ k) :
    ‖inner ℂ (witnessMUBVectors j) (witnessMUBVectors k)‖ = 0 ∨
      ‖inner ℂ (witnessMUBVectors j) (witnessMUBVectors k)‖ = 1 / Real.sqrt 2 := by
  have hs1 : invSqrt2C * star invSqrt2C = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [star_invSqrt2C, invSqrt2C_mul_self]
  have h1pI : invSqrt2C * star invSqrt2C + (Complex.I * invSqrt2C) * star invSqrt2C =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (1 : ℂ) * Complex.I) := by
    calc
      invSqrt2C * star invSqrt2C + (Complex.I * invSqrt2C) * star invSqrt2C
        = (invSqrt2C * star invSqrt2C) * (1 + Complex.I) := by ring
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (1 : ℂ) * Complex.I) := by
            rw [hs1]; push_cast; ring
  have h1mI : invSqrt2C * star invSqrt2C + (-(Complex.I * invSqrt2C)) * star invSqrt2C =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) := by
    calc
      invSqrt2C * star invSqrt2C + (-(Complex.I * invSqrt2C)) * star invSqrt2C
        = (invSqrt2C * star invSqrt2C) * (1 - Complex.I) := by ring
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) := by
            rw [hs1]; push_cast; ring
  have hm1pI : invSqrt2C * star invSqrt2C + (Complex.I * invSqrt2C) * star (-invSqrt2C) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) := by
    calc
      invSqrt2C * star invSqrt2C + (Complex.I * invSqrt2C) * star (-invSqrt2C)
        = (invSqrt2C * star invSqrt2C) * (1 - Complex.I) := by simp only [star_neg]; ring
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) := by
            rw [hs1]; push_cast; ring
  have hm1mI : invSqrt2C * star invSqrt2C + (-(Complex.I * invSqrt2C)) * star (-invSqrt2C) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (1 : ℂ) * Complex.I) := by
    calc
      invSqrt2C * star invSqrt2C + (-(Complex.I * invSqrt2C)) * star (-invSqrt2C)
        = (invSqrt2C * star invSqrt2C) * (1 + Complex.I) := by simp only [star_neg]; ring
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (1 : ℂ) * Complex.I) := by
            rw [hs1]; push_cast; ring
  have h42 : invSqrt2C * star invSqrt2C + invSqrt2C * star (Complex.I * invSqrt2C) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) := by
    calc
      invSqrt2C * star invSqrt2C + invSqrt2C * star (Complex.I * invSqrt2C)
        = (invSqrt2C * star invSqrt2C) * (1 - Complex.I) := by
            simp only [star_mul, Complex.star_def, Complex.conj_I]; ring
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) := by
            rw [hs1]; push_cast; ring
  have h43 : invSqrt2C * star invSqrt2C + (-invSqrt2C) * star (Complex.I * invSqrt2C) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (1 : ℂ) * Complex.I) := by
    calc
      invSqrt2C * star invSqrt2C + (-invSqrt2C) * star (Complex.I * invSqrt2C)
        = (invSqrt2C * star invSqrt2C) * (1 + Complex.I) := by
            simp only [star_mul, Complex.star_def, Complex.conj_I]; ring
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (1 : ℂ) * Complex.I) := by
            rw [hs1]; push_cast; ring
  have h52 : invSqrt2C * star invSqrt2C + invSqrt2C * star (-(Complex.I * invSqrt2C)) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (1 : ℂ) * Complex.I) := by
    calc
      invSqrt2C * star invSqrt2C + invSqrt2C * star (-(Complex.I * invSqrt2C))
        = (invSqrt2C * star invSqrt2C) * (1 + Complex.I) := by
            simp only [star_neg, star_mul, Complex.star_def, Complex.conj_I]; ring
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (1 : ℂ) * Complex.I) := by
            rw [hs1]; push_cast; ring
  have h53 : invSqrt2C * star invSqrt2C + (-invSqrt2C) * star (-(Complex.I * invSqrt2C)) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) := by
    calc
      invSqrt2C * star invSqrt2C + (-invSqrt2C) * star (-(Complex.I * invSqrt2C))
        = (invSqrt2C * star invSqrt2C) * (1 - Complex.I) := by
            simp only [star_neg, star_mul, Complex.star_def, Complex.conj_I]; ring
      _ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) := by
            rw [hs1]; push_cast; ring
  have h45 : invSqrt2C * star invSqrt2C +
      (-(Complex.I * invSqrt2C)) * star (Complex.I * invSqrt2C) = 0 := by
    simp only [star_mul, Complex.star_def, Complex.conj_I, star_invSqrt2C]
    calc
      invSqrt2C * invSqrt2C + -(Complex.I * invSqrt2C) * (invSqrt2C * -Complex.I)
        = invSqrt2C * invSqrt2C * (1 + Complex.I ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  have h54 : invSqrt2C * star invSqrt2C +
      (Complex.I * invSqrt2C) * star (-(Complex.I * invSqrt2C)) = 0 := by
    simp only [star_neg, star_mul, Complex.star_def, Complex.conj_I, star_invSqrt2C]
    calc
      invSqrt2C * invSqrt2C + Complex.I * invSqrt2C * -(invSqrt2C * -Complex.I)
        = invSqrt2C * invSqrt2C * (1 + Complex.I ^ 2) := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  fin_cases j <;> fin_cases k
  all_goals
    try exact False.elim (hjk rfl)
  all_goals
    simp only [witnessMUBVectors]
    norm_num
    rw [vec2_inner]
  · left; simp
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · left; simp
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · left; simp
  · right; rw [h1pI]; exact norm_pm_half_I 1 1 (Or.inl rfl) (Or.inl rfl)
  · right; rw [h1mI]; exact norm_pm_half_I 1 (-1) (Or.inl rfl) (Or.inr rfl)
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · left; simp
  · right; rw [hm1pI]; exact norm_pm_half_I 1 (-1) (Or.inl rfl) (Or.inr rfl)
  · right; rw [hm1mI]; exact norm_pm_half_I 1 1 (Or.inl rfl) (Or.inl rfl)
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · right; rw [h42]; exact norm_pm_half_I 1 (-1) (Or.inl rfl) (Or.inr rfl)
  · right; rw [h43]; exact norm_pm_half_I 1 1 (Or.inl rfl) (Or.inl rfl)
  · left; rw [h45]
  · right; simp [norm_invSqrt2C]
  · right; simp [norm_invSqrt2C]
  · right; rw [h52]; exact norm_pm_half_I 1 1 (Or.inl rfl) (Or.inl rfl)
  · right; rw [h53]; exact norm_pm_half_I 1 (-1) (Or.inl rfl) (Or.inr rfl)
  · left; rw [h54]

private lemma witnessMUBVectors_pair_sq (j k : Fin 6) (hjk : j ≠ k) :
    ‖inner ℂ (witnessMUBVectors j) (witnessMUBVectors k)‖ ^ 2 = 0 ∨
      ‖inner ℂ (witnessMUBVectors j) (witnessMUBVectors k)‖ ^ 2 = (2 : ℝ)⁻¹ := by
  rcases witnessMUBVectors_pair j k hjk with h0 | hunb
  · left; simp [h0]
  · right; rw [hunb, one_div, inv_pow, Real.sq_sqrt (by norm_num)]

/-- The 6 witness vectors in `ℂ^2` are pairwise distinct. -/
theorem witnessMUBVectors_injective : Function.Injective witnessMUBVectors :=
  injective_of_unit_of_inner_sq_eq (le_refl 2) witnessMUBVectors witnessMUBVectors_norm
    witnessMUBVectors_pair_sq

/-- Non-vacuity witness for the main rigidity theorem (`d = 2`, `n = 6`): `witnessMUBVectors`
partitions into 3 mutually unbiased orthonormal bases of `ℂ^2`. -/
theorem witnessMUB_complete :
    ∃ σ : Fin 6 ≃ Fin 3 × Fin 2,
      IsCompleteMUB (fun a k ↦ witnessMUBVectors (σ.symm (a, k))) :=
  exists_completeMUB_of_ortho_or_unbiased (d := 2) (n := 6) rfl witnessMUBVectors
    witnessMUBVectors_norm witnessMUBVectors_pair

/-- Non-vacuity witness for the `OrthonormalBasis` rigidity theorem (`d = 2`, `n = 6`). -/
theorem witnessMUB_orthonormalBasis :
    ∃ (σ : Fin 6 ≃ Fin 3 × Fin 2)
      (E : Fin 3 → OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))),
      (∀ a k, E a k = witnessMUBVectors (σ.symm (a, k))) ∧
      Pairwise (fun a₁ a₂ ↦ ∀ j k : Fin 2, ‖inner ℂ (E a₁ j) (E a₂ k)‖ = 1 / Real.sqrt 2) :=
  exists_completeMUB_orthonormalBasis (d := 2) (n := 6) rfl witnessMUBVectors
    witnessMUBVectors_norm witnessMUBVectors_pair

/-- Non-vacuity witness for the orthogonality graph isomorphism to `SimpleGraph.disjointUnion`
of `3` copies of `K_2`. -/
noncomputable def witnessMUB_graphIso :
    orthogonalityGraph witnessMUBVectors ≃g
      SimpleGraph.disjointUnion (fun _ : Fin 3 ↦ SimpleGraph.completeGraph (Fin 2)) :=
  orthogonalityGraphIsoDisjointCompleteUnion (d := 2) (n := 6) rfl witnessMUBVectors
    witnessMUBVectors_norm witnessMUBVectors_pair_sq

/-- Non-vacuity witness for the edge-count and Hilbert–Schmidt projection characterization
(`|E| = 3` and `hsGramMatrix witnessMUBVectors` is a rank-`3` orthogonal projection). -/
theorem witnessMUB_edgeCount_and_proj :
    orthogonalityEdgeCount witnessMUBVectors = 3 ∧
      IsStarProjection (hsGramMatrix witnessMUBVectors) ∧
      (hsGramMatrix witnessMUBVectors).rank = 3 := by
  simpa using orthogonalityEdgeCount_eq_and_hsGramMatrix_proj (by decide : 0 < 2) rfl
    witnessMUBVectors witnessMUBVectors_norm witnessMUBVectors_pair

/-- Non-vacuity witness for the trace-rank equality characterization on a non-diagonal rank-`1`
orthogonal projection (`P ≠ 0`, `P ≠ 1`) in `M_2(ℂ)`. -/
theorem witness_traceRankEquality_rankOne :
    let v := witnessMUBVectors 2
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec v.ofLp (star v.ofLp)
    P.IsHermitian ∧
      IsStarProjection P ∧
      P ≠ 0 ∧
      P ≠ 1 ∧
      (Matrix.trace P).re ^ 2 = (P.rank : ℝ) * (Matrix.trace (P * P)).re := by
  let v := witnessMUBVectors 2
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec v.ofLp (star v.ofLp)
  have hunit : ‖v‖ = 1 := witnessMUBVectors_norm 2
  have hproj : IsStarProjection P := isStarProjection_vecMulVec_self hunit
  have hH : P.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hproj.isSelfAdjoint
  have hne0 : P ≠ 0 := by
    intro h0
    have htr := congr_arg Matrix.trace h0
    rw [trace_vecMulVec_self hunit, Matrix.trace_zero] at htr
    exact one_ne_zero htr
  have hne1 : P ≠ 1 := by
    intro h1
    have h01 := congr_fun (congr_fun h1 0) 1
    simp only [P, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply,
      show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at h01
    have hv0 : v 0 = invSqrt2C := by simp [v, witnessMUBVectors, vec2]
    have hv1 : v 1 = invSqrt2C := by simp [v, witnessMUBVectors, vec2]
    have hv0' : v.ofLp 0 = invSqrt2C := hv0
    have hv1' : v.ofLp 1 = invSqrt2C := hv1
    rw [hv0', hv1', star_invSqrt2C, invSqrt2C_mul_self] at h01
    norm_num at h01
  refine ⟨hH, hproj, hne0, hne1, ?_⟩
  exact (trace_re_sq_eq_rank_mul_trace_mul_self_iff hH).mpr ⟨1, P, hproj, (one_smul ℂ _).symm⟩

end Papers.arxiv_2112_00090
