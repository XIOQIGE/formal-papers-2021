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

public import Papers.arxiv_2101_06434.TwoGridDefs

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Damped Richardson Smoothing and Ruge–Stüben Two-Grid Convergence (`\label{teoconv}`)

Formalization of damped Richardson smoothing (`\label{sect:project_circ}`, line 349) and the
Ruge–Stüben Two-Grid Method convergence theorem (`\label{teoconv}`, Section 2.1) of Bolten,
Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `satisfiesPostSmoothing_one_sub_smul`, `satisfiesPreSmoothing_one_sub_smul`: damped Richardson
  iteration $I - \omega A$ satisfies both smoothing properties with constant $\omega (2 - \omega M)$
  for $\omega \in (0, 2 / M)$.
* `le_of_satisfiesPostSmoothing_of_satisfiesApproxProperty`,
  `exists_postSmoothing_gt_approx_surjective_fin_two`,
  `exists_counterexample_tgm_preSmoothing_fin_two`: parameter bound $\alpha_{\mathrm{post}} \le
  \gamma$ for non-surjective $P$ and counterexamples to the unguarded/unprojected claims.
* `hermitianOpNorm_tgmIterMatrix_le_of_preSmoothing`,
  `hermitianOpNorm_tgmIterMatrix_le_of_projectedPreSmoothing`,
  `hermitianOpNorm_tgmIterMatrix_le_of_adjointPostSmoothing`,
  `hermitianOpNorm_tgmIterMatrix_le_of_selfAdjoint`,
  `hermitianOpNorm_tgmIterMatrix_richardson_le`: sharp repaired TGM contraction bounds and `Fin 2`
  positive/negative benchmark witnesses.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`):
* `\label{sect:project_circ}` (line 349): `satisfiesPostSmoothing_one_sub_smul`,
  `satisfiesPreSmoothing_one_sub_smul`.
* `\label{teoconv}` (lines 181–201): `le_of_satisfiesPostSmoothing_of_satisfiesApproxProperty`,
  `exists_postSmoothing_gt_approx_surjective_fin_two`,
  `exists_counterexample_tgm_preSmoothing_fin_two`,
  `hermitianOpNorm_tgmIterMatrix_le_of_preSmoothing`,
  `hermitianOpNorm_tgmIterMatrix_le_of_projectedPreSmoothing`,
  `hermitianOpNorm_tgmIterMatrix_le_of_adjointPostSmoothing`,
  `hermitianOpNorm_tgmIterMatrix_le_of_selfAdjoint`,
  `hermitianOpNorm_tgmIterMatrix_richardson_le`.

## Formalization notes

* In `\label{teoconv}`, $\gamma \ge \alpha_{\mathrm{post}}$ uses $k < n$ (`¬ Surjective P.mulVec`,
  line 147); for $P = I_2$ ($k = n = 2$) and $V_{\mathrm{post}} = 0$, $\alpha_{\mathrm{post}} = 1 >
  1 / 2 = \gamma$ (`exists_postSmoothing_gt_approx_surjective_fin_two`).
* Unprojected pre-smoothing $(a)$ in `\label{teoconv}` yields contraction $\sqrt{1 -
  \alpha_{\mathrm{post}} / \gamma}$, whereas the two-sided factor $\sqrt{(1 -
  \alpha_{\mathrm{post}} / \gamma) / (1 + \alpha_{\mathrm{pre}} / \gamma)}$ requires
  coarse-projected pre-smoothing or $A$-adjoint post-smoothing
  (`exists_counterexample_tgm_preSmoothing_fin_two`).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2101_06434

open Matrix

section DiagonalHelpers
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

omit [DecidableEq I] in
private lemma re_star_dotProduct_self (x : I → 𝕜) :
    RCLike.re (star x ⬝ᵥ x) = ‖WithLp.toLp 2 x‖ ^ 2 := by
  have hinner : ⟪WithLp.toLp 2 x, WithLp.toLp 2 x⟫_𝕜 = star x ⬝ᵥ x := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, RCLike.star_def,
      mul_comm]
  simpa [RCLike.ofReal_pow] using congr_arg RCLike.re
    (hinner.symm.trans (inner_self_eq_norm_sq_to_K _))

private lemma hermitianNormSq_diagonal_ofReal (w : I → ℝ) (x : I → 𝕜) :
    hermitianNormSq (diagonal fun i ↦ RCLike.ofReal (w i)) x = ∑ i : I, w i * ‖x i‖ ^ 2 := by
  have hinner : ∀ y : I → 𝕜,
      ⟪WithLp.toLp 2 x, (diagonal fun i ↦ RCLike.ofReal (w i)).toEuclideanLin (WithLp.toLp 2 y)⟫_𝕜 =
        star x ⬝ᵥ ((diagonal fun i ↦ RCLike.ofReal (w i)) *ᵥ y) := fun y ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, dotProduct, Pi.star_apply,
      RCLike.star_def, mul_comm]
  have h := re_inner_toEuclideanLin_diagonal_apply_self w (WithLp.toLp 2 x)
  rw [← inner_conj_symm, RCLike.conj_re, hinner] at h
  simpa only [hermitianNormSq_def, WithLp.ofLp_toLp, mul_comm (‖x _‖ ^ 2)] using h

end DiagonalHelpers

section DampedRichardsonSmoothing
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma spectral_richardson_identities {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (ω : ℝ) (x : I → 𝕜) :
    let U : Matrix I I 𝕜 := hA.eigenvectorUnitary; let c : I → 𝕜 := Uᴴ *ᵥ x
    hermitianNormSq A x = ∑ i : I, hA.eigenvalues i * ‖c i‖ ^ 2 ∧
      hermitianNormSq (A ^ 2) x = ∑ i : I, hA.eigenvalues i ^ 2 * ‖c i‖ ^ 2 ∧
      hermitianNormSq A ((1 - ((ω : ℝ) : 𝕜) • A) *ᵥ x) =
        ∑ i : I, hA.eigenvalues i * (1 - ω * hA.eigenvalues i) ^ 2 * ‖c i‖ ^ 2 ∧
      hermitianNormSq (A ^ 2) ((1 - ((ω : ℝ) : 𝕜) • A) *ᵥ x) =
        ∑ i : I, hA.eigenvalues i ^ 2 * (1 - ω * hA.eigenvalues i) ^ 2 * ‖c i‖ ^ 2 := by
  intro U c
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hU_star_mul : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hspec : A = U * diagonal (fun i ↦ RCLike.ofReal (hA.eigenvalues i)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have hquad : ∀ y : I → 𝕜, hermitianNormSq A y = ∑ i : I, hA.eigenvalues i * ‖(Uᴴ *ᵥ y) i‖ ^ 2 ∧
      hermitianNormSq (A ^ 2) y = ∑ i : I, hA.eigenvalues i ^ 2 * ‖(Uᴴ *ᵥ y) i‖ ^ 2 := fun y ↦ by
    set d := Uᴴ *ᵥ y
    have hy : U *ᵥ d = y := by simp only [d, mulVec_mulVec, hU_mul, one_mulVec]
    have hAy : A *ᵥ y = U *ᵥ (diagonal (fun i ↦ RCLike.ofReal (hA.eigenvalues i)) *ᵥ d) := by
      conv_lhs => rw [hspec]
      simp only [d, mulVec_mulVec, Matrix.mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [hermitianNormSq_def, hAy]; conv_lhs => rw [← hy]
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU_star_mul, vecMul_one,
        ← hermitianNormSq_def, hermitianNormSq_diagonal_ofReal]
    · rw [hermitianNormSq_sq_of_isHermitian hA, ← re_star_dotProduct_self, hAy, star_mulVec,
        dotProduct_mulVec,
        vecMul_vecMul, hU_star_mul, vecMul_one]
      have hdsq : star (diagonal (fun i ↦ RCLike.ofReal (hA.eigenvalues i)) *ᵥ d) ⬝ᵥ
          (diagonal (fun i ↦ RCLike.ofReal (hA.eigenvalues i)) *ᵥ d) =
          star d ⬝ᵥ (diagonal (fun i ↦ RCLike.ofReal (hA.eigenvalues i ^ 2)) *ᵥ d) := by
        simp only [dotProduct, mulVec_diagonal, Pi.star_apply, star_mul', RCLike.star_def,
          RCLike.conj_ofReal, RCLike.ofReal_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdsq, ← hermitianNormSq_def, hermitianNormSq_diagonal_ofReal]
  have hVx : ∀ i : I, ‖(Uᴴ *ᵥ ((1 - ((ω : ℝ) : 𝕜) • A) *ᵥ x)) i‖ ^ 2 =
      (1 - ω * hA.eigenvalues i) ^ 2 * ‖c i‖ ^ 2 := fun i ↦ by
    have hAx : Uᴴ *ᵥ (A *ᵥ x) = fun j ↦ RCLike.ofReal (hA.eigenvalues j) * c j := by
      conv_lhs => rw [hspec]
      calc Uᴴ *ᵥ ((U * diagonal (fun j ↦ RCLike.ofReal (hA.eigenvalues j)) * Uᴴ) *ᵥ x)
          = (Uᴴ * U) *ᵥ (diagonal (fun j ↦ RCLike.ofReal (hA.eigenvalues j)) *ᵥ c) := by
              simp only [c, mulVec_mulVec, Matrix.mul_assoc]
        _ = fun j ↦ RCLike.ofReal (hA.eigenvalues j) * c j := by
              rw [hU_star_mul, one_mulVec]; ext j; simp [mulVec_diagonal]
    have hcoord : (Uᴴ *ᵥ ((1 - ((ω : ℝ) : 𝕜) • A) *ᵥ x)) i =
        RCLike.ofReal (1 - ω * hA.eigenvalues i) * c i := by
      rw [sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, hAx]
      simp only [c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_sub, RCLike.ofReal_one,
        RCLike.ofReal_mul]; ring
    rw [hcoord, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  exact ⟨(hquad x).1, (hquad x).2,
    (hquad _).1.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hVx i, mul_assoc]),
    (hquad _).2.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hVx i, mul_assoc])⟩

private lemma eigenvalues_pos_and_le_of_opNorm_le {A : Matrix I I 𝕜} (hA : A.PosDef) {M : ℝ}
    (hAM : ‖A‖ ≤ M) (i : I) :
    0 < hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i ≤ M :=
  ⟨hA.eigenvalues_pos i, (le_abs_self _).trans <|
    ((Real.norm_eq_abs _ ▸ norm_le_pi_norm hA.isHermitian.eigenvalues i).trans_eq
      hA.isHermitian.l2_opNorm_eq_norm_eigenvalues.symm).trans hAM⟩

/-- **Damped Richardson post-smoothing property** with constant `ω * (2 - ω * M)`. -/
theorem satisfiesPostSmoothing_one_sub_smul {A : Matrix I I 𝕜} (hA : A.PosDef) {M ω : ℝ}
    (hAM : ‖A‖ ≤ M) (hω0 : 0 < ω) (hωM : ω < 2 / M) :
    SatisfiesPostSmoothing A (1 - ((ω : ℝ) : 𝕜) • A) (ω * (2 - ω * M)) := by
  have hM_pos : 0 < M := lt_of_le_of_ne ((norm_nonneg A).trans hAM)
    (fun h0 ↦ by rw [← h0, div_zero] at hωM; linarith)
  let hH := hA.isHermitian
  refine ⟨mul_pos hω0 (sub_pos.mpr ((lt_div_iff₀ hM_pos).mp hωM)), fun x ↦ ?_⟩
  rcases spectral_richardson_identities hH ω x with ⟨h1, h2, h3, _⟩
  rw [h3, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eigenvalues_pos_and_le_of_opNorm_le hA hAM i with ⟨_, ht_le⟩
  set t : ℝ := hH.eigenvalues i
  have hcoef : t * (1 - ω * t) ^ 2 ≤ t - ω * (2 - ω * M) * t ^ 2 := by
    linarith [mul_nonneg (show 0 ≤ ω ^ 2 * t ^ 2 by positivity) (sub_nonneg.mpr ht_le)]
  linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖((hH.eigenvectorUnitary : Matrix I I 𝕜)ᴴ
    *ᵥ x) i‖)]

/-- **Damped Richardson pre-smoothing property** with the same constant `ω * (2 - ω * M)`. -/
theorem satisfiesPreSmoothing_one_sub_smul {A : Matrix I I 𝕜} (hA : A.PosDef) {M ω : ℝ}
    (hAM : ‖A‖ ≤ M) (hω0 : 0 < ω) (hωM : ω < 2 / M) :
    SatisfiesPreSmoothing A (1 - ((ω : ℝ) : 𝕜) • A) (ω * (2 - ω * M)) := by
  have hM_pos : 0 < M := lt_of_le_of_ne ((norm_nonneg A).trans hAM)
    (fun h0 ↦ by rw [← h0, div_zero] at hωM; linarith)
  set α : ℝ := ω * (2 - ω * M)
  have hα_pos : 0 < α := mul_pos hω0 (sub_pos.mpr ((lt_div_iff₀ hM_pos).mp hωM))
  let hH := hA.isHermitian
  refine ⟨hα_pos, fun x ↦ ?_⟩
  rcases spectral_richardson_identities hH ω x with ⟨h1, _, h3, h4⟩
  rw [h3, h1, h4, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases eigenvalues_pos_and_le_of_opNorm_le hA hAM i with ⟨ht_pos, ht_le⟩
  set t : ℝ := hH.eigenvalues i; set s : ℝ := 2 * ω * t - ω ^ 2 * t ^ 2
  have hs_eq : (1 - ω * t) ^ 2 = 1 - s := by ring
  have h1s_nonneg : 0 ≤ 1 - s := by rw [← hs_eq]; positivity
  have hαt_le_s : α * t ≤ s := by
    have hdiff : s - α * t = ω ^ 2 * t * (M - t) := by simp only [s, α]; ring
    linarith [mul_nonneg (mul_nonneg (sq_nonneg ω) ht_pos.le) (sub_nonneg.mpr ht_le)]
  have hprod_le_one : (1 - ω * t) ^ 2 * (1 + α * t) ≤ 1 := by
    calc (1 - ω * t) ^ 2 * (1 + α * t)
        = (1 - s) * (1 + α * t) := by rw [hs_eq]
      _ ≤ (1 - s) * (1 + s) := mul_le_mul_of_nonneg_left (by linarith) h1s_nonneg
      _ ≤ 1 := by nlinarith [sq_nonneg s]
  have hcoef : t * (1 - ω * t) ^ 2 ≤ t - α * (t ^ 2 * (1 - ω * t) ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hprod_le_one ht_pos.le]
  linarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖((hH.eigenvectorUnitary : Matrix I I 𝕜)ᴴ
    *ᵥ x) i‖)]
end DampedRichardsonSmoothing

/-! ### 4. Source Counterexamples and Three Sharp Repaired TGM Convergence Theorems -/

section ParameterBoundAndSharpness
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [RCLike 𝕜]

/-- **Unconditional comparison $\alpha_{\mathrm{post}} \le \gamma$** under non-surjective `P`. -/
theorem le_of_satisfiesPostSmoothing_of_satisfiesApproxProperty
    {A V_post : Matrix I I 𝕜} {P : Matrix I J 𝕜} {α_post γ : ℝ}
    (hA : A.PosDef) (hP : Function.Injective P.mulVec) (hPsurj : ¬ Function.Surjective P.mulVec)
    (hPost : SatisfiesPostSmoothing A V_post α_post)
    (hApprox : SatisfiesApproxProperty A P γ) : α_post ≤ γ := by
  classical
  have hex : ∃ u : I → 𝕜, ∀ y : J → 𝕜, P *ᵥ y ≠ u := by
    by_contra hall; push Not at hall; exact hPsurj hall
  rcases hex with ⟨u, hu⟩; set w : I → 𝕜 := amgErrorPropagation Pᴴ A P *ᵥ u
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    let y : J → 𝕜 := (amgCoarseMatrix Pᴴ A P)⁻¹ *ᵥ (Pᴴ *ᵥ (A *ᵥ u))
    have hdecomp : amgErrorPropagation Pᴴ A P *ᵥ u + P *ᵥ y = u := by
      simp only [y, amgErrorPropagation_def, sub_mulVec, one_mulVec, amgCoarseCorrection_def,
        mulVec_mulVec, Matrix.mul_assoc, sub_add_cancel]
    rw [show amgErrorPropagation Pᴴ A P *ᵥ u = 0 from hw0, zero_add] at hdecomp; exact hu y hdecomp
  have hAw_ne : A *ᵥ w ≠ 0 := fun h0 ↦ by
    have hpos := hermitianNormSq_pos_of_posDef hA hw_ne
    rw [hermitianNormSq_def, h0, dotProduct_zero, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hAsq_pos : 0 < hermitianNormSq (A ^ 2) w := by
    rw [hermitianNormSq_sq_of_isHermitian hA.isHermitian]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hAw_ne ((WithLp.toLp_eq_zero 2).mp h0))
  have h1 : α_post * hermitianNormSq (A ^ 2) w ≤ hermitianNormSq A w := by
    linarith [hPost.2 w, hermitianNormSq_nonneg_of_posSemidef hA.posSemidef (V_post *ᵥ w)]
  exact le_of_mul_le_mul_right
    (h1.trans (hermitianNormSq_amgErrorPropagation_le_mul_sq hA hP hApprox u)) hAsq_pos

/-- **Sharpness of `¬ Function.Surjective P.mulVec` for `α_post ≤ γ`** on `Fin 2` (`P = 1`). -/
theorem exists_postSmoothing_gt_approx_surjective_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := 1; let P : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let V : Matrix (Fin 2) (Fin 2) 𝕜 := 0
    A.PosDef ∧ Function.Injective P.mulVec ∧ SatisfiesPreSmoothing A V 1 ∧
      SatisfiesPostSmoothing A V 1 ∧ SatisfiesApproxProperty A P (1 / 2) ∧ (1 / 2 : ℝ) < 1 := by
  dsimp only
  refine ⟨PosDef.one, fun _ _ h ↦ by simpa only [one_mulVec] using h, ?_, ?_, ?_, by norm_num⟩
  · refine ⟨by norm_num, fun x ↦ ?_⟩
    simp only [zero_mulVec, hermitianNormSq_zero_right, mul_zero, sub_zero, hermitianNormSq_one]
    positivity
  · exact ⟨by norm_num, fun x ↦ by simp [one_pow]⟩
  · refine ⟨by norm_num, fun x ↦ ⟨x, ?_⟩⟩
    simp only [one_mulVec, sub_self, WithLp.toLp_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, hermitianNormSq_one]; positivity
end ParameterBoundAndSharpness

section PreSmoothingCounterexample
/-- **Explicit `Fin 2` → `Fin 1` complex counterexample to the two-sided bound in
`\label{teoconv}`**. -/
theorem exists_counterexample_tgm_preSmoothing_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 4]
    let P : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 2 else 1
    let u : Fin 2 → ℂ := ![16 / 5, -2 / 5]
    let V_pre : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ (25 / 1088 : ℂ) * u i * (A *ᵥ u) j
    let V_post : Matrix (Fin 2) (Fin 2) ℂ := 1 - ((1 / 100 : ℝ) : ℂ) • A
    let α_pre : ℝ := 10; let α_post : ℝ := 49 / 2500; let γ : ℝ := 2 / 5
    A.PosDef ∧ Function.Injective P.mulVec ∧ Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      A * V_pre = V_preᴴ * A ∧ SatisfiesPreSmoothing A V_pre α_pre ∧
      SatisfiesPostSmoothing A V_post α_post ∧ SatisfiesApproxProperty A P γ ∧
      Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) <
        hermitianOpNorm A (tgmIterMatrix A V_pre 1 V_post 1 P) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 4]
  set P : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 2 else 1
  set u : Fin 2 → ℂ := ![16 / 5, -2 / 5]
  set V_pre : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ (25 / 1088 : ℂ) * u i * (A *ᵥ u) j
  set V_post : Matrix (Fin 2) (Fin 2) ℂ := 1 - ((1 / 100 : ℝ) : ℂ) • A
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP : Function.Injective P.mulVec := fun y₁ y₂ h ↦ by
    ext j; fin_cases j; have h0 := congr_fun h 0
    simp only [P, mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, ↓reduceIte]
      at h0
    exact mul_left_cancel₀ two_ne_zero h0
  have hA_quad : ∀ x : Fin 2 → ℂ, hermitianNormSq A x = ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 := fun x ↦ by
    have hA_diag : A = diagonal fun i : Fin 2 ↦ RCLike.ofReal ((![1, 4] : Fin 2 → ℝ) i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [hA_diag, hermitianNormSq_diagonal_ofReal]; simp [Fin.sum_univ_two]
  have hAsq_quad : ∀ x : Fin 2 → ℂ,
      hermitianNormSq (A ^ 2) x = ‖x 0‖ ^ 2 + 16 * ‖x 1‖ ^ 2 := fun x ↦ by
    have hAsq_diag : A ^ 2 = diagonal fun i : Fin 2 ↦ RCLike.ofReal ((![1, 16] : Fin 2 → ℝ) i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq]; norm_num
    rw [hAsq_diag, hermitianNormSq_diagonal_ofReal]; simp [Fin.sum_univ_two]
  have hAu : A *ᵥ u = ![16 / 5, -8 / 5] := by
    ext i; fin_cases i <;> simp [A, u, mulVec_diagonal]; norm_num
  have hV_entries : V_pre = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (4 / 17 : ℂ) else -2 / 17)
      else (if j = 0 then -1 / 34 else 1 / 68) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V_pre, hAu, u] <;> norm_num
  have hSA : A * V_pre = V_preᴴ * A := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [A, hV_entries, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  have hPre : SatisfiesPreSmoothing A V_pre 10 := by
    refine ⟨by norm_num, fun x ↦ ?_⟩; set z : ℂ := (2 * x 0 - x 1) / 68
    have hVx0 : (V_pre *ᵥ x) 0 = 8 * z := by
      simp only [hV_entries, z, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        ↓reduceIte, Fin.one_eq_zero_iff]; norm_num; ring
    have hVx1 : (V_pre *ᵥ x) 1 = -z := by
      simp only [hV_entries, z, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        ↓reduceIte, Fin.one_eq_zero_iff]; norm_num; ring
    rw [hA_quad (V_pre *ᵥ x), hAsq_quad (V_pre *ᵥ x), hA_quad x, hVx0, hVx1]
    have htri : ‖2 * x 0 - x 1‖ ≤ 2 * ‖x 0‖ + ‖x 1‖ :=
      (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_ofNat])
    have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
    simp only [z, norm_mul, norm_div, Complex.norm_ofNat, norm_neg]
    nlinarith [sq_nonneg (‖x 0‖ - 8 * ‖x 1‖), sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  have hAM : ‖A‖ ≤ 4 := by
    dsimp only [A]; rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_; fin_cases i <;> norm_num
  have hPost : SatisfiesPostSmoothing A V_post (49 / 2500) := by
    convert satisfiesPostSmoothing_one_sub_smul hA hAM (ω := 1 / 100) (by norm_num) (by norm_num)
      using 1; norm_num
  have hApprox : SatisfiesApproxProperty A P (2 / 5) := by
    refine ⟨by norm_num, fun x ↦ ⟨fun _ ↦ (2 * x 0 + x 1) / 5, ?_⟩⟩
    rw [PiLp.norm_sq_eq_of_L2, hA_quad x]
    have hc0 : (x - P *ᵥ fun _ ↦ (2 * x 0 + x 1) / 5) 0 = (x 0 - 2 * x 1) / 5 := by
      simp only [P, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
        Matrix.of_apply, ↓reduceIte]; ring
    have hc1 : (x - P *ᵥ fun _ ↦ (2 * x 0 + x 1) / 5) 1 = -2 * (x 0 - 2 * x 1) / 5 := by
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [P, Pi.sub_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
        Matrix.of_apply, h10, ↓reduceIte]; ring
    simp only [Fin.sum_univ_two, Fin.isValue, hc0, hc1, norm_div, norm_mul, norm_neg,
      Complex.norm_ofNat]
    have htri : ‖x 0 - 2 * x 1‖ ≤ ‖x 0‖ + 2 * ‖x 1‖ :=
      (norm_sub_le _ _).trans_eq (by rw [norm_mul, Complex.norm_ofNat])
    have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖x 0‖ - 2 * ‖x 1‖)]
  refine ⟨hA, hP, by decide, hSA, hPre, hPost, hApprox, ?_⟩
  have hAc_inv : (amgCoarseMatrix Pᴴ A P)⁻¹ = Matrix.of fun _ _ ↦ (1 / 8 : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; apply Complex.ext <;>
      simp [amgCoarseMatrix_def, P, A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hVu : V_pre *ᵥ u = ![4 / 5, -1 / 10] := by
    ext i; fin_cases i <;> simp [hV_entries, u, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hEVu : amgErrorPropagation Pᴴ A P *ᵥ ![4 / 5, -1 / 10] = ![1 / 2, -1 / 4] := by
    ext i; fin_cases i <;> apply Complex.ext <;>
      simp [amgErrorPropagation_def, amgCoarseCorrection_def, hAc_inv, P, A, Matrix.mul_apply,
        mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  set T := tgmIterMatrix A V_pre 1 V_post 1 P
  have hTu : T *ᵥ u = ![99 / 200, -6 / 25] := by
    have hsplit : T *ᵥ u = V_post *ᵥ (amgErrorPropagation Pᴴ A P *ᵥ (V_pre *ᵥ u)) := by
      simp only [T, tgmIterMatrix_one_one, Matrix.mul_assoc, mulVec_mulVec]
    rw [hsplit, hVu, hEVu]
    ext i; fin_cases i <;> simp [V_post, A, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hTu_normSq : hermitianNormSq A (T *ᵥ u) = 19017 / 40000 := by rw [hTu, hA_quad]; norm_num
  have hu_normSq : hermitianNormSq A u = 272 / 25 := by
    rw [hA_quad u]; simp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num
  have hsq_bound : hermitianNormSq A (T *ᵥ u) ≤ hermitianOpNorm A T ^ 2 * hermitianNormSq A u := by
    have hp := pow_le_pow_left₀ (hermitianNorm_nonneg A (T *ᵥ u))
      (hermitianNorm_mulVec_le_hermitianOpNorm hA T u) 2
    rwa [sq_hermitianNorm_of_posSemidef hA.posSemidef, mul_pow,
      sq_hermitianNorm_of_posSemidef hA.posSemidef] at hp
  rw [hTu_normSq, hu_normSq] at hsq_bound
  have hrs_eq : ((1 : ℝ) - (49 / 2500) / (2 / 5)) / (1 + 10 / (2 / 5)) = 951 / 26000 := by norm_num
  rw [hrs_eq, ← Real.sqrt_sq (hermitianOpNorm_nonneg A T)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
end PreSmoothingCounterexample

section RepairedConvergenceTheorems
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

private lemma div_mul_hermitianNormSq_le_of_approx {A : Matrix I I 𝕜} (hA : A.PosDef)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) {α γ : ℝ} (hα : 0 ≤ α)
    (hApprox : SatisfiesApproxProperty A P γ) (u : I → 𝕜) :
    (α / γ) * hermitianNormSq A (amgErrorPropagation Pᴴ A P *ᵥ u) ≤
      α * hermitianNormSq (A ^ 2) (amgErrorPropagation Pᴴ A P *ᵥ u) := by
  have h1 := (div_le_iff₀' hApprox.1).mpr
    (hermitianNormSq_amgErrorPropagation_le_mul_sq hA hP hApprox u)
  have h2 := mul_le_mul_of_nonneg_left h1 hα
  rwa [← mul_div_assoc, ← div_mul_eq_mul_div] at h2

/-- Pre-smoothing `(a)` implies `hermitianOpNorm A V_pre ≤ 1`. -/
theorem hermitianOpNorm_le_one_of_satisfiesPreSmoothing {A V_pre : Matrix I I 𝕜} {α_pre : ℝ}
    (hA : A.PosDef) (hPre : SatisfiesPreSmoothing A V_pre α_pre) :
    hermitianOpNorm A V_pre ≤ 1 := by
  rw [← Real.sqrt_one, hermitianOpNorm_le_sqrt_iff hA V_pre zero_le_one]; intro x
  have h0 : 0 ≤ α_pre * hermitianNormSq (A ^ 2) (V_pre *ᵥ x) := by
    rw [hermitianNormSq_sq_of_isHermitian hA.isHermitian]; exact mul_nonneg hPre.1.le (sq_nonneg _)
  linarith [hPre.2 x]

/-- Post-smoothing `(b)` implies `hermitianOpNorm A V_post ≤ 1`. -/
theorem hermitianOpNorm_le_one_of_satisfiesPostSmoothing {A V_post : Matrix I I 𝕜} {α_post : ℝ}
    (hA : A.PosDef) (hPost : SatisfiesPostSmoothing A V_post α_post) :
    hermitianOpNorm A V_post ≤ 1 := by
  rw [← Real.sqrt_one, hermitianOpNorm_le_sqrt_iff hA V_post zero_le_one]; intro x
  have h0 : 0 ≤ α_post * hermitianNormSq (A ^ 2) x := by
    rw [hermitianNormSq_sq_of_isHermitian hA.isHermitian]; exact mul_nonneg hPost.1.le (sq_nonneg _)
  linarith [hPost.2 x]

/-- Core post-smoothed coarse-grid contraction bound:
`hermitianOpNorm A (V_post * amgErrorPropagation Pᴴ A P) ≤ Real.sqrt (1 - α_post / γ)`. -/
theorem hermitianOpNorm_mul_amgErrorPropagation_le {A V_post : Matrix I I 𝕜} {P : Matrix I J 𝕜}
    {α_post γ : ℝ} (hA : A.PosDef) (hP : Function.Injective P.mulVec)
    (hPsurj : ¬ Function.Surjective P.mulVec) (hPost : SatisfiesPostSmoothing A V_post α_post)
    (hApprox : SatisfiesApproxProperty A P γ) :
    hermitianOpNorm A (V_post * amgErrorPropagation Pᴴ A P) ≤ Real.sqrt (1 - α_post / γ) := by
  have hle := le_of_satisfiesPostSmoothing_of_satisfiesApproxProperty hA hP hPsurj hPost hApprox
  have hc_nonneg : 0 ≤ 1 - α_post / γ := sub_nonneg.mpr ((div_le_one hApprox.1).mpr hle)
  rw [hermitianOpNorm_le_sqrt_iff hA _ hc_nonneg]; intro u; rw [← mulVec_mulVec]
  have hdiv := div_mul_hermitianNormSq_le_of_approx hA hP hPost.1.le hApprox u
  calc hermitianNormSq A (V_post *ᵥ (amgErrorPropagation Pᴴ A P *ᵥ u))
      ≤ (1 - α_post / γ) * hermitianNormSq A (amgErrorPropagation Pᴴ A P *ᵥ u) := by
          linarith [hPost.2 (amgErrorPropagation Pᴴ A P *ᵥ u)]
    _ ≤ (1 - α_post / γ) * hermitianNormSq A u :=
          mul_le_mul_of_nonneg_left (amgErrorPropagation_energy_re_le hA hP u) hc_nonneg

/-- **Sharp Repaired Theorem 1 (exact original hypotheses `(a)`, `(b)`, `(c)` +
`¬ Surjective P.mulVec`)**:
`hermitianOpNorm A (tgmIterMatrix A V_pre 1 V_post 1 P) ≤ Real.sqrt (1 - α_post / γ) < 1`. -/
theorem hermitianOpNorm_tgmIterMatrix_le_of_preSmoothing
    {A V_pre V_post : Matrix I I 𝕜} {P : Matrix I J 𝕜} {α_pre α_post γ : ℝ}
    (hA : A.PosDef) (hP : Function.Injective P.mulVec) (hPsurj : ¬ Function.Surjective P.mulVec)
    (hPre : SatisfiesPreSmoothing A V_pre α_pre) (hPost : SatisfiesPostSmoothing A V_post α_post)
    (hApprox : SatisfiesApproxProperty A P γ) :
    hermitianOpNorm A (tgmIterMatrix A V_pre 1 V_post 1 P) ≤ Real.sqrt (1 - α_post / γ) ∧
      Real.sqrt (1 - α_post / γ) < 1 := by
  have hle := le_of_satisfiesPostSmoothing_of_satisfiesApproxProperty hA hP hPsurj hPost hApprox
  have hc_nonneg : 0 ≤ 1 - α_post / γ := sub_nonneg.mpr ((div_le_one hApprox.1).mpr hle)
  refine ⟨?_, ?_⟩
  · rw [tgmIterMatrix_one_one]
    exact (hermitianOpNorm_mul_le hA _ _).trans <|
      (mul_le_mul (hermitianOpNorm_mul_amgErrorPropagation_le hA hP hPsurj hPost hApprox)
        (hermitianOpNorm_le_one_of_satisfiesPreSmoothing hA hPre)
        (hermitianOpNorm_nonneg A V_pre) (Real.sqrt_nonneg _)).trans_eq (mul_one _)
  · conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hc_nonneg (by linarith [div_pos hPost.1 hApprox.1])

/-- **Sharp Repaired Theorem 2 (Ruge–Stüben coarse-projected pre-smoothing)**:
`hermitianOpNorm A (tgmIterMatrix A V_pre 1 V_post 1 P) ≤
Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) < 1`. -/
theorem hermitianOpNorm_tgmIterMatrix_le_of_projectedPreSmoothing
    {A V_pre V_post : Matrix I I 𝕜} {P : Matrix I J 𝕜} {α_pre α_post γ : ℝ}
    (hA : A.PosDef) (hP : Function.Injective P.mulVec) (hPsurj : ¬ Function.Surjective P.mulVec)
    (hPre : SatisfiesProjectedPreSmoothing A P V_pre α_pre)
    (hPost : SatisfiesPostSmoothing A V_post α_post) (hApprox : SatisfiesApproxProperty A P γ) :
    hermitianOpNorm A (tgmIterMatrix A V_pre 1 V_post 1 P) ≤
        Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) ∧
      Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) < 1 := by
  have hle := le_of_satisfiesPostSmoothing_of_satisfiesApproxProperty hA hP hPsurj hPost hApprox
  have hγ : 0 < γ := hApprox.1
  have hnum_nonneg : 0 ≤ 1 - α_post / γ := sub_nonneg.mpr ((div_le_one hγ).mpr hle)
  have hden_pos : 0 < 1 + α_pre / γ := by linarith [div_pos hPre.1 hγ]
  have hquot_nonneg : 0 ≤ (1 - α_post / γ) / (1 + α_pre / γ) := div_nonneg hnum_nonneg hden_pos.le
  refine ⟨?_, ?_⟩
  · rw [hermitianOpNorm_le_sqrt_iff hA _ hquot_nonneg]; intro x
    rw [tgmIterMatrix_one_one, ← mulVec_mulVec, ← mulVec_mulVec]
    have hdiv_pre := div_mul_hermitianNormSq_le_of_approx hA hP hPre.1.le hApprox (V_pre *ᵥ x)
    have hE_le : hermitianNormSq A (amgErrorPropagation Pᴴ A P *ᵥ (V_pre *ᵥ x)) ≤
        hermitianNormSq A (V_pre *ᵥ x) := amgErrorPropagation_energy_re_le hA hP (V_pre *ᵥ x)
    have hw_bound : hermitianNormSq A (amgErrorPropagation Pᴴ A P *ᵥ (V_pre *ᵥ x)) ≤
        hermitianNormSq A x / (1 + α_pre / γ) :=
      (le_div_iff₀' hden_pos).mpr (by linarith [hPre.2 x, hE_le])
    have hdiv_post := div_mul_hermitianNormSq_le_of_approx hA hP hPost.1.le hApprox (V_pre *ᵥ x)
    calc hermitianNormSq A (V_post *ᵥ (amgErrorPropagation Pᴴ A P *ᵥ (V_pre *ᵥ x)))
        ≤ (1 - α_post / γ) * hermitianNormSq A (amgErrorPropagation Pᴴ A P *ᵥ (V_pre *ᵥ x)) := by
            linarith [hPost.2 (amgErrorPropagation Pᴴ A P *ᵥ (V_pre *ᵥ x))]
      _ ≤ (1 - α_post / γ) * (hermitianNormSq A x / (1 + α_pre / γ)) :=
          mul_le_mul_of_nonneg_left hw_bound hnum_nonneg
      _ = (1 - α_post / γ) / (1 + α_pre / γ) * hermitianNormSq A x := by ring
  · conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hquot_nonneg
      ((div_lt_one hden_pos).mpr (by linarith [div_pos hPost.1 hγ, div_pos hPre.1 hγ]))

/-- **Sharp Repaired Theorem 3 (`A`-adjoint post-smoothing)**: when `A⁻¹ * V_preᴴ * A` satisfies
post-smoothing with `α_pre`, `hermitianOpNorm A (tgmIterMatrix A V_pre 1 V_post 1 P)` is at most
`Real.sqrt (1 - α_post / γ) * Real.sqrt (1 - α_pre / γ) ≤
Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) < 1`. -/
theorem hermitianOpNorm_tgmIterMatrix_le_of_adjointPostSmoothing
    {A V_pre V_post : Matrix I I 𝕜} {P : Matrix I J 𝕜} {α_pre α_post γ : ℝ}
    (hA : A.PosDef) (hP : Function.Injective P.mulVec) (hPsurj : ¬ Function.Surjective P.mulVec)
    (hPreAdj : SatisfiesPostSmoothing A (A⁻¹ * V_preᴴ * A) α_pre)
    (hPost : SatisfiesPostSmoothing A V_post α_post) (hApprox : SatisfiesApproxProperty A P γ) :
    hermitianOpNorm A (tgmIterMatrix A V_pre 1 V_post 1 P) ≤
        Real.sqrt (1 - α_post / γ) * Real.sqrt (1 - α_pre / γ) ∧
      Real.sqrt (1 - α_post / γ) * Real.sqrt (1 - α_pre / γ) ≤
        Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) ∧
      Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) < 1 := by
  set E := amgErrorPropagation Pᴴ A P
  have hAc := (posDef_amgCoarseMatrix hA hP).isUnit
  have hA_det := A.isUnit_iff_isUnit_det.mp hA.isUnit; have hγ : 0 < γ := hApprox.1
  have hle_post :=
    le_of_satisfiesPostSmoothing_of_satisfiesApproxProperty hA hP hPsurj hPost hApprox
  have hpost_nonneg : 0 ≤ 1 - α_post / γ := sub_nonneg.mpr ((div_le_one hγ).mpr hle_post)
  have hden_pos : 0 < 1 + α_pre / γ := by linarith [div_pos hPreAdj.1 hγ]
  have hquot_nonneg : 0 ≤ (1 - α_post / γ) / (1 + α_pre / γ) := div_nonneg hpost_nonneg hden_pos.le
  have hT_split : tgmIterMatrix A V_pre 1 V_post 1 P = (V_post * E) * (E * V_pre) := by
    rw [tgmIterMatrix_one_one, ← amgErrorPropagation_mul_self hAc]; simp only [E, Matrix.mul_assoc]
  have hAdj_EV : A⁻¹ * (E * V_pre)ᴴ * A = (A⁻¹ * V_preᴴ * A) * E := by
    rw [conjTranspose_mul]
    calc A⁻¹ * (V_preᴴ * Eᴴ) * A
        = A⁻¹ * V_preᴴ * (Eᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * V_preᴴ * (A * A⁻¹) * (A * E) := by
            rw [← mul_amgErrorPropagation_eq_conjTranspose_mul hA.isHermitian P,
              mul_nonsing_inv A hA_det, Matrix.mul_one]
      _ = (A⁻¹ * V_preᴴ * A) * ((A⁻¹ * A) * E) := by simp only [Matrix.mul_assoc]
      _ = (A⁻¹ * V_preᴴ * A) * E := by rw [nonsing_inv_mul A hA_det, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hT_split]
    calc hermitianOpNorm A ((V_post * E) * (E * V_pre))
        ≤ hermitianOpNorm A (V_post * E) * hermitianOpNorm A (E * V_pre) :=
          hermitianOpNorm_mul_le hA _ _
      _ = hermitianOpNorm A (V_post * E) * hermitianOpNorm A ((A⁻¹ * V_preᴴ * A) * E) := by
          rw [← hermitianOpNorm_inv_mul_conjTranspose_mul hA (E * V_pre), hAdj_EV]
      _ ≤ Real.sqrt (1 - α_post / γ) * Real.sqrt (1 - α_pre / γ) :=
          mul_le_mul (hermitianOpNorm_mul_amgErrorPropagation_le hA hP hPsurj hPost hApprox)
            (hermitianOpNorm_mul_amgErrorPropagation_le hA hP hPsurj hPreAdj hApprox)
            (hermitianOpNorm_nonneg A _) (Real.sqrt_nonneg _)
  · rw [← Real.sqrt_mul hpost_nonneg]; refine Real.sqrt_le_sqrt ?_
    have hinv_le : 1 - α_pre / γ ≤ 1 / (1 + α_pre / γ) :=
      (le_div_iff₀ hden_pos).mpr (by nlinarith [sq_nonneg (α_pre / γ)])
    exact (mul_le_mul_of_nonneg_left hinv_le hpost_nonneg).trans_eq (by ring)
  · conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hquot_nonneg
      ((div_lt_one hden_pos).mpr (by linarith [div_pos hPost.1 hγ, div_pos hPreAdj.1 hγ]))

/-- **`A`-self-adjoint specialization of Repaired Theorem 3** (`A * V_pre = V_preᴴ * A`). -/
theorem hermitianOpNorm_tgmIterMatrix_le_of_selfAdjoint
    {A V_pre V_post : Matrix I I 𝕜} {P : Matrix I J 𝕜} {α_pre α_post γ : ℝ}
    (hA : A.PosDef) (hP : Function.Injective P.mulVec) (hPsurj : ¬ Function.Surjective P.mulVec)
    (hSA : A * V_pre = V_preᴴ * A) (hPre : SatisfiesPostSmoothing A V_pre α_pre)
    (hPost : SatisfiesPostSmoothing A V_post α_post) (hApprox : SatisfiesApproxProperty A P γ) :
    hermitianOpNorm A (tgmIterMatrix A V_pre 1 V_post 1 P) ≤
        Real.sqrt (1 - α_post / γ) * Real.sqrt (1 - α_pre / γ) ∧
      hermitianOpNorm A (tgmIterMatrix A V_pre 1 V_post 1 P) ≤
        Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) ∧
      Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) < 1 := by
  have hAdj_eq : A⁻¹ * V_preᴴ * A = V_pre := by
    rw [Matrix.mul_assoc, ← hSA, ← Matrix.mul_assoc,
      nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.one_mul]
  rcases hermitianOpNorm_tgmIterMatrix_le_of_adjointPostSmoothing hA hP hPsurj (hAdj_eq.symm ▸ hPre)
    hPost hApprox with ⟨h1, h2, h3⟩
  exact ⟨h1, h1.trans h2, h3⟩

/-- **Damped Richardson TGM convergence corollary**. -/
theorem hermitianOpNorm_tgmIterMatrix_richardson_le
    {A : Matrix I I 𝕜} {P : Matrix I J 𝕜} {M ω_pre ω_post γ : ℝ}
    (hA : A.PosDef) (hAM : ‖A‖ ≤ M) (hω_pre0 : 0 < ω_pre) (hω_preM : ω_pre < 2 / M)
    (hω_post0 : 0 < ω_post) (hω_postM : ω_post < 2 / M)
    (hP : Function.Injective P.mulVec) (hPsurj : ¬ Function.Surjective P.mulVec)
    (hApprox : SatisfiesApproxProperty A P γ) :
    let α_pre := ω_pre * (2 - ω_pre * M); let α_post := ω_post * (2 - ω_post * M)
    hermitianOpNorm A
        (tgmIterMatrix A (1 - ((ω_pre : ℝ) : 𝕜) • A) 1 (1 - ((ω_post : ℝ) : 𝕜) • A) 1 P) ≤
      Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) ∧
      Real.sqrt ((1 - α_post / γ) / (1 + α_pre / γ)) < 1 := by
  dsimp only
  have hSA : A * (1 - ((ω_pre : ℝ) : 𝕜) • A) = (1 - ((ω_pre : ℝ) : 𝕜) • A)ᴴ * A := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, RCLike.star_def,
      RCLike.conj_ofReal, hA.isHermitian.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  rcases hermitianOpNorm_tgmIterMatrix_le_of_selfAdjoint hA hP hPsurj hSA
    (satisfiesPostSmoothing_one_sub_smul hA hAM hω_pre0 hω_preM)
    (satisfiesPostSmoothing_one_sub_smul hA hAM hω_post0 hω_postM) hApprox with ⟨_, h2, h3⟩
  exact ⟨h2, h3⟩
end RepairedConvergenceTheorems

/-! ### 5. Domain-Authentic `Fin 2` Positive and Negative Witnesses -/

section FinTwoWitnesses
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Nontrivial positive and negative witnesses on `Matrix (Fin 2) (Fin 2) 𝕜` for
`SatisfiesPreSmoothing`, `SatisfiesPostSmoothing`, `SatisfiesProjectedPreSmoothing`, and
`SatisfiesApproxProperty`. -/
theorem exists_smoothing_and_approx_witnesses_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let P : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let V_good : Matrix (Fin 2) (Fin 2) 𝕜 := 1 - ((1 / 2 : ℝ) : 𝕜) • A
    A.PosDef ∧ Function.Injective P.mulVec ∧
      SatisfiesPreSmoothing A V_good (3 / 4) ∧ ¬ SatisfiesPreSmoothing A 1 1 ∧
      SatisfiesPostSmoothing A V_good (3 / 4) ∧ ¬ SatisfiesPostSmoothing A 1 1 ∧
      SatisfiesProjectedPreSmoothing A P V_good (3 / 4) ∧
      ¬ SatisfiesProjectedPreSmoothing A P 1 1 ∧
      SatisfiesApproxProperty (diagonal ![1, 2]) P (1 / 2) ∧
      ¬ SatisfiesApproxProperty A P (1 / 2) := by
  dsimp only; set A : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  set P : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  set V_good : Matrix (Fin 2) (Fin 2) 𝕜 := 1 - ((1 / 2 : ℝ) : 𝕜) • A
  have hA : A.PosDef := PosDef.one
  have hA_norm : ‖A‖ ≤ 1 := by
    have h1 : A = diagonal fun _ : Fin 2 ↦ (1 : 𝕜) := by
      ext i j; by_cases h : i = j <;> simp [A, h]
    rw [h1, l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  have hP : Function.Injective P.mulVec := fun y₁ y₂ h ↦ by
    ext j; fin_cases j; simpa [P, mulVec, dotProduct] using congr_fun h 0
  have hPre_good : SatisfiesPreSmoothing A V_good (3 / 4) := by
    convert satisfiesPreSmoothing_one_sub_smul hA hA_norm (ω := 1 / 2) (by norm_num) (by norm_num)
      using 1; norm_num
  have hPost_good : SatisfiesPostSmoothing A V_good (3 / 4) := by
    convert satisfiesPostSmoothing_one_sub_smul hA hA_norm (ω := 1 / 2) (by norm_num) (by norm_num)
      using 1; norm_num
  have hProjPre_good : SatisfiesProjectedPreSmoothing A P V_good (3 / 4) := by
    refine ⟨by norm_num, fun x ↦ (hPre_good.2 x).trans ?_⟩
    have hE_le : hermitianNormSq (A ^ 2) (amgErrorPropagation Pᴴ A P *ᵥ (V_good *ᵥ x)) ≤
        hermitianNormSq (A ^ 2) (V_good *ᵥ x) := by
      rw [show A ^ 2 = A by simp [A]]
      exact amgErrorPropagation_energy_re_le hA hP (V_good *ᵥ x)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hE_le (by norm_num)) _
  let e₀ : Fin 2 → 𝕜 := ![1, 0]
  have he₀_norm : hermitianNormSq A e₀ = 1 := by
    simp [A, e₀, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hPre_bad : ¬ SatisfiesPreSmoothing A 1 1 := fun ⟨_, h⟩ ↦ by
    have h0 := h e₀; simp only [A, one_mulVec, one_pow, one_mul] at h0
    rw [show hermitianNormSq 1 e₀ = 1 from he₀_norm] at h0; linarith
  have hPost_bad : ¬ SatisfiesPostSmoothing A 1 1 := fun ⟨_, h⟩ ↦ by
    have h0 := h e₀; simp only [A, one_mulVec, one_pow, one_mul] at h0
    rw [show hermitianNormSq 1 e₀ = 1 from he₀_norm] at h0; linarith
  let e₁ : Fin 2 → 𝕜 := ![0, 1]
  have he₁_norm : hermitianNormSq A e₁ = 1 := by
    simp [A, e₁, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hProjPre_bad : ¬ SatisfiesProjectedPreSmoothing A P 1 1 := fun ⟨_, h⟩ ↦ by
    have h0 := h e₁
    have hPe₁ : Pᴴ *ᵥ (A *ᵥ e₁) = 0 := by
      ext j; fin_cases j; simp [P, A, e₁, mulVec, dotProduct, Fin.sum_univ_two]
    have hEe₁ : amgErrorPropagation Pᴴ A P *ᵥ e₁ = e₁ := by
      rw [amgErrorPropagation_def, sub_mulVec, one_mulVec, amgCoarseCorrection_def,
        ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hPe₁, mulVec_zero, mulVec_zero, sub_zero]
    simp only [one_mulVec, hEe₁, one_mul] at h0
    rw [show A ^ 2 = A by simp [A], he₁_norm] at h0; linarith
  have hApprox_good : SatisfiesApproxProperty (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) 𝕜) P
      (1 / 2) := by
    refine ⟨by norm_num, fun x ↦ ⟨fun _ ↦ x 0, ?_⟩⟩
    have hD : (diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) 𝕜) =
        diagonal fun i : Fin 2 ↦ RCLike.ofReal ((![1, 2] : Fin 2 → ℝ) i) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [RCLike.ofReal_ofNat]
    rw [hD, hermitianNormSq_diagonal_ofReal, PiLp.norm_sq_eq_of_L2]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [P, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply, mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, ↓reduceIte, h10, one_mul, zero_mul, sub_self, sub_zero,
      norm_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
  have hApprox_bad : ¬ SatisfiesApproxProperty A P (1 / 2) := fun ⟨_, h⟩ ↦ by
    rcases h e₁ with ⟨y, hy⟩; rw [he₁_norm, PiLp.norm_sq_eq_of_L2] at hy
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    have hc0 : (e₁ - P *ᵥ y) 0 = -y 0 := by simp [e₁, P, mulVec, dotProduct]
    have hc1 : (e₁ - P *ᵥ y) 1 = 1 := by simp [e₁, P, mulVec, dotProduct, h10]
    simp only [Fin.sum_univ_two, Fin.isValue, hc0, hc1, norm_neg, norm_one] at hy
    nlinarith [sq_nonneg ‖y 0‖]
  exact ⟨hA, hP, hPre_good, hPre_bad, hPost_good, hPost_bad, hProjPre_good, hProjPre_bad,
    hApprox_good, hApprox_bad⟩
end FinTwoWitnesses

end Papers.arxiv_2101_06434
