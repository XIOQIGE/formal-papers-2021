module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingcai Ding, Xiaoliang Song, Bo Yu, "An
   inexact proximal DC algorithm with sieving strategy for rank constrained least squares
   semidefinite programming", arXiv:2105.12389 (v1), https://arxiv.org/abs/2105.12389. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12389.PrimalSubproblem

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Dual Formulation, ABCD Block Updates, Low-Rank Complementarity, and Reliable Inexact Stopping

This module formalizes Sections 3.1–3.3 and Section 5.1 (PDCAe subproblem) of `arxiv-2105.12389`
on `Matrix.SymmFrobenius (Fin d)` and `EuclideanSpace ℝ (Fin p)`: (1) dual subproblem, Lagrangian
completion of squares, weak/strong duality, KKT characterization, and primal-dual recovery;
(2) ABCD `z`/`Y`-block updates, automatic KKT-1 satisfaction, and Nesterov extrapolation;
(3) polar spectral complementarity, $\mathrm{rank}(Y^j) + \mathrm{rank}(U^{(j)}) \le d$, and
factored `sdppLinearOp` evaluation; (4) `inexactTrialProj`, `inexactPerturbOp`, `inexactDelta`,
`abcdStopTol`, residual bounds, and the repaired line 440 Hilbert–Schmidt norm identity with
counterexample; and (5) the PDCAe extrapolated subproblem, closed-form PSD projection minimizer,
and counterexample to the literal unsquared proximal term in ``.

## Main declarations

All declarations reside in `Papers.arxiv_2105_12389`: `dualSubprobObj`, `primalFromDual`,
`dualResidual`, `weak_duality_subprob`, `isMinOn_dualSubprobObj_iff_kkt`,
`existsUnique_isMinOn_dualSubprobObj`, `primalFromDual_isMinOn_and_strong_duality`,
`isMinOn_dualSubprobObj_fst_iff`, `existsUnique_isMinOn_dualSubprobObj_fst`,
`isMinOn_dualSubprobObj_snd_iff`, `psdCone_proj_add_inv_smul_polar_proj_eq`,
`psdCone_proj_add_inv_smul_sub_eq_of_eq_proj`, `nesterovSeq`, `nesterovBeta`, `one_le_nesterovSeq`,
`strictMono_nesterovSeq`, `nesterovBeta_nonneg_and_lt_one`,
`primalFromDual_eq_neg_inv_smul_polar_proj`, `primalFromDual_mem_psdCone_of_eq_proj`,
`inner_primalFromDual_eq_zero_of_eq_proj`, `rank_add_rank_le_of_mem_psdCone_of_inner_eq_zero`,
`rank_add_rank_primalFromDual_le`, `sdppLinearOp_gramSymm_apply_ofLp`,
`map_eq_sub_polar_proj_of_eq_proj`, `map_dualShiftPhi`,
`map_adjoint_sub_eq_map_polar_proj_of_eq_proj`, `inexactTrialProj`, `inexactPerturbOp`,
`inexactDelta`, `abcdStopTol`, `inexactTrialProj_mem_and_isMinOn_inexactSubprobObj`,
`neg_two_div_smul_adjoint_sub_eq`, `inexactTrialProj_eq_proj_add_dualResidual`,
`inexactTrialProj_and_inexactDelta_of_dualResidual_eq_zero`, `norm_inexactTrialProj_sub_le`,
`norm_inexactDelta_le_opNorm`, `norm_inexactDelta_le_hilbertSchmidtNorm`,
`norm_inexactDelta_le_of_dualResidual_le_abcdStopTol`,
`norm_inexactDelta_lt_of_dualResidual_lt_abcdStopTol`, `hilbertSchmidtNorm_inexactPerturbOp`,
`exists_counterexample_line_440_hs_norm`, `pdcaeSubprobObj`, `isMinOn_pdcaeSubprobObj_psdCone_iff`,
`existsUnique_isMinOn_pdcaeSubprobObj_psdCone`, `exists_counterexample_eq_72_unsquared`.

## Source correspondence

- ``, ``, ``, line 318: `dualSubprobObj`, `primalFromDual`,
  `dualResidual`, `weak_duality_subprob`, `isMinOn_dualSubprobObj_iff_kkt`,
  `existsUnique_isMinOn_dualSubprobObj`, `primalFromDual_isMinOn_and_strong_duality`.
- ``, ``–``: `isMinOn_dualSubprobObj_fst_iff`,
  `existsUnique_isMinOn_dualSubprobObj_fst`, `isMinOn_dualSubprobObj_snd_iff`,
  `psdCone_proj_add_inv_smul_polar_proj_eq`, `psdCone_proj_add_inv_smul_sub_eq_of_eq_proj`,
  `nesterovSeq`, `nesterovBeta`, `one_le_nesterovSeq`, `strictMono_nesterovSeq`,
  `nesterovBeta_nonneg_and_lt_one`.
- ``, lines 346–373: `primalFromDual_eq_neg_inv_smul_polar_proj`,
  `primalFromDual_mem_psdCone_of_eq_proj`, `inner_primalFromDual_eq_zero_of_eq_proj`,
  `rank_add_rank_primalFromDual_le`, `sdppLinearOp_gramSymm_apply_ofLp`,
  `map_eq_sub_polar_proj_of_eq_proj`, `map_dualShiftPhi`,
  `map_adjoint_sub_eq_map_polar_proj_of_eq_proj`.
- ``, ``–``, line 440: `inexactTrialProj`,
  `inexactPerturbOp`, `inexactDelta`, `abcdStopTol`,
  `inexactTrialProj_mem_and_isMinOn_inexactSubprobObj`, `neg_two_div_smul_adjoint_sub_eq`,
  `inexactTrialProj_eq_proj_add_dualResidual`,
  `inexactTrialProj_and_inexactDelta_of_dualResidual_eq_zero`, `norm_inexactTrialProj_sub_le`,
  `norm_inexactDelta_le_opNorm`, `norm_inexactDelta_le_hilbertSchmidtNorm`,
  `norm_inexactDelta_le_of_dualResidual_le_abcdStopTol`,
  `norm_inexactDelta_lt_of_dualResidual_lt_abcdStopTol`, `hilbertSchmidtNorm_inexactPerturbOp`,
  `exists_counterexample_line_440_hs_norm`.
- ``, lines 857–863: `pdcaeSubprobObj`, `isMinOn_pdcaeSubprobObj_psdCone_iff`,
  `existsUnique_isMinOn_pdcaeSubprobObj_psdCone`, `exists_counterexample_eq_72_unsquared`.

## Formalization Notes

1. **Missing factor `2` on the cross term in the Hilbert–Schmidt norm identity** (`manuscript.tex`,
   line 440): expanding $\lVert \frac{2}{n}\mathcal{A}^*\mathcal{A} - (1 - \alpha)\mathcal{I}
   \rVert_{\mathrm{HS}}^2$ yields $-2\langle (1 - \alpha)\mathcal{A}\mathcal{A}^*,
   \frac{2}{n}\mathcal{I} \rangle$, whereas line 440 omits `2`. At $d = 1, p = 1, n = 2,
   \alpha = 1/2 > 0$ on a unit `sdppLinearOp`, the operator is $\frac{1}{2}\mathcal{I} \neq 0$
   with HS norm $1/2$, while the literal formula evaluates to $\sqrt{3/4} \neq 1/2$
   (`exists_counterexample_line_440_hs_norm`; repaired in `hilbertSchmidtNorm_inexactPerturbOp`).
2. **Typos in the PDCAe subproblem display ``** (`manuscript.tex`, lines 859–862):
   line 859 prints $\mathcal{S}_+^n$ (instead of $\mathcal{S}_+^d$), omits the adjoint `*` on the
   outer $\mathcal{A}$, and prints an unsquared proximal term $\frac{L}{2}\lVert U - \tilde{U}^k
   \rVert_F$ (instead of $\frac{L}{2}\lVert U - \tilde{U}^k \rVert_F^2$), whereas line 862 states
   the exact closed-form minimizer of the squared proximal objective `pdcaeSubprobObj`
   (`exists_counterexample_eq_72_unsquared`; repaired in `isMinOn_pdcaeSubprobObj_psdCone_iff`).
-/

public section

namespace Papers.arxiv_2105_12389

open Set
open scoped InnerProductSpace Matrix

/-! ### 1. Dual Subproblem, Weak and Strong Duality, and KKT Characterization -/
section DualDefs
variable {d p : ℕ}

/-- Smooth-plus-cone dual objective $\frac{n}{4}\lVert z \rVert^2 + \langle z, b \rangle +
\frac{1}{2\alpha}\lVert \mathcal{A}^*(z) - Y - \Phi \rVert_F^2$. -/
noncomputable def dualSubprobObj (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ : Matrix.SymmFrobenius (Fin d))
    (z : EuclideanSpace ℝ (Fin p)) (Y : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  ((n : ℝ) / 4) * ‖z‖ ^ 2 + inner ℝ z b + (1 / (2 * α)) * ‖A.adjoint z - Y - Φ‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2105_12389.dualSubprobObj`. -/
theorem dualSubprobObj_def (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ : Matrix.SymmFrobenius (Fin d))
    (z : EuclideanSpace ℝ (Fin p)) (Y : Matrix.SymmFrobenius (Fin d)) :
    dualSubprobObj n α A b Φ z Y = ((n : ℝ) / 4) * ‖z‖ ^ 2 + inner ℝ z b +
      (1 / (2 * α)) * ‖A.adjoint z - Y - Φ‖ ^ 2 := by rfl

/-- Primal recovery map $U = \alpha^{-1}(Y + \Phi - \mathcal{A}^*(z))$ from dual `(z, Y)`. -/
noncomputable def primalFromDual (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (Φ : Matrix.SymmFrobenius (Fin d)) (z : EuclideanSpace ℝ (Fin p))
    (Y : Matrix.SymmFrobenius (Fin d)) : Matrix.SymmFrobenius (Fin d) :=
  α⁻¹ • (Y + Φ - A.adjoint z)

/-- Definitional formula for `Papers.arxiv_2105_12389.primalFromDual`. -/
theorem primalFromDual_def (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (Φ : Matrix.SymmFrobenius (Fin d)) (z : EuclideanSpace ℝ (Fin p))
    (Y : Matrix.SymmFrobenius (Fin d)) :
    primalFromDual α A Φ z Y = α⁻¹ • (Y + Φ - A.adjoint z) := by rfl

/-- Dual KKT residual $\gamma = \frac{n}{2} z + b + \alpha^{-1}\mathcal{A}(\mathcal{A}^*(z) - Y -
\Phi)$. -/
noncomputable def dualResidual (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ : Matrix.SymmFrobenius (Fin d))
    (z : EuclideanSpace ℝ (Fin p)) (Y : Matrix.SymmFrobenius (Fin d)) : EuclideanSpace ℝ (Fin p) :=
  ((n : ℝ) / 2) • z + b + α⁻¹ • A (A.adjoint z - Y - Φ)

/-- Definitional formula for `Papers.arxiv_2105_12389.dualResidual`. -/
theorem dualResidual_def (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ : Matrix.SymmFrobenius (Fin d))
    (z : EuclideanSpace ℝ (Fin p)) (Y : Matrix.SymmFrobenius (Fin d)) :
    dualResidual n α A b Φ z Y = ((n : ℝ) / 2) • z + b + α⁻¹ • A (A.adjoint z - Y - Φ) := by rfl
end DualDefs

section DualTheory
private lemma mem_and_isMinOn_add_mul_norm_sub_sq_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : ProperCone ℝ E) {c₀ γ : ℝ} (hγ : 0 < γ) (X Y : E) :
    (Y ∈ K ∧ IsMinOn (fun Z ↦ c₀ + γ * ‖X - Z‖ ^ 2) (K : Set E) Y) ↔ Y = K.proj X := by
  set P := K.proj X
  have hpyth : ∀ Z ∈ K, ‖X - P‖ ^ 2 + ‖Z - P‖ ^ 2 ≤ ‖X - Z‖ ^ 2 := fun Z hZ ↦ by
    rw [show X - Z = (X - P) - (Z - P) by abel, norm_sub_sq_real (X - P) (Z - P)]
    linarith [ProperCone.inner_sub_proj_le_zero (z := X) hZ]
  refine ⟨fun ⟨hY, hmin⟩ ↦ ?_, fun hY ↦ ?_⟩
  · have hle : c₀ + γ * ‖X - Y‖ ^ 2 ≤ c₀ + γ * ‖X - P‖ ^ 2 := isMinOn_iff.mp hmin P (K.proj_mem X)
    have hsq : ‖X - Y‖ ^ 2 ≤ ‖X - P‖ ^ 2 := le_of_mul_le_mul_left (by linarith) hγ
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [hpyth Y hY, norm_nonneg (Y - P)]))
  · rw [hY]; refine ⟨K.proj_mem X, isMinOn_iff.mpr fun Z hZ ↦ ?_⟩
    linarith [mul_le_mul_of_nonneg_left
      (by linarith [hpyth Z hZ, sq_nonneg ‖Z - P‖] : ‖X - P‖ ^ 2 ≤ ‖X - Z‖ ^ 2) hγ.le]

private lemma psdCone_proj_add_inv_smul_sub_eq_iff {d : ℕ} {α : ℝ} (hα : 0 < α)
    {X Y : Matrix.SymmFrobenius (Fin d)} :
    (ProperCone.psdCone (Fin d)).proj (Y + α⁻¹ • (X - Y)) = Y ↔
      Y = (ProperCone.psdCone (Fin d)).proj X := by
  let K := ProperCone.psdCone (Fin d)
  rw [eq_comm, ProperCone.eq_proj_iff, ProperCone.eq_proj_iff, add_sub_cancel_left,
    inner_smul_left, RCLike.conj_to_real]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h0, hpol⟩ ↦ ⟨(mul_eq_zero.mp h0).resolve_left
    (inv_ne_zero hα.ne'), by simpa only [smul_inv_smul₀ hα.ne'] using K.polar.smul_mem hpol hα.le⟩,
    fun ⟨h0, hpol⟩ ↦ ⟨by rw [h0, mul_zero], K.polar.smul_mem hpol (inv_nonneg.mpr hα.le)⟩⟩

variable {d p n : ℕ} {c α : ℝ} {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {b : EuclideanSpace ℝ (Fin p)} {Φ W U0 : Matrix.SymmFrobenius (Fin d)}

/-- Exact second-order quadratic Taylor expansion of `dualSubprobObj` around `(z, Y)` (`α ≠ 0`). -/
theorem dualSubprobObj_add (n : ℕ) (hα : α ≠ 0)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b z dz : EuclideanSpace ℝ (Fin p)) (Φ Y dY : Matrix.SymmFrobenius (Fin d)) :
    dualSubprobObj n α A b Φ (z + dz) (Y + dY) =
      dualSubprobObj n α A b Φ z Y + inner ℝ (dualResidual n α A b Φ z Y) dz +
        inner ℝ (-α⁻¹ • (A.adjoint z - Y - Φ)) dY +
        ((n : ℝ) / 4) * ‖dz‖ ^ 2 + (1 / (2 * α)) * ‖A.adjoint dz - dY‖ ^ 2 := by
  rw [dualSubprobObj_def, dualSubprobObj_def, dualResidual_def]; set R := A.adjoint z - Y - Φ
  rw [show A.adjoint (z + dz) - (Y + dY) - Φ = R + (A.adjoint dz - dY) by
      dsimp only [R]; rw [map_add]; abel,
    norm_add_sq_real z dz, norm_add_sq_real R (A.adjoint dz - dY), inner_add_left,
    real_inner_comm b dz, inner_sub_right, ContinuousLinearMap.adjoint_inner_right A R dz]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]; field_simp [hα]; ring

private lemma dualResidual_eq_zero_of_forall_le (hn : 0 < n) (hα : 0 < α)
    {Y : Matrix.SymmFrobenius (Fin d)} {z : EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ z', dualSubprobObj n α A b Φ z Y ≤ dualSubprobObj n α A b Φ z' Y) :
    dualResidual n α A b Φ z Y = 0 := by
  set γ := dualResidual n α A b Φ z Y; by_contra hne
  have hγ_pos : 0 < ‖γ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let C : ℝ := ((n : ℝ) / 4) * ‖γ‖ ^ 2 + (1 / (2 * α)) * ‖A.adjoint γ‖ ^ 2
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  let t : ℝ := ‖γ‖ ^ 2 / (2 * C); have ht_pos : 0 < t := div_pos hγ_pos (by positivity)
  have hexp := dualSubprobObj_add n hα.ne' A b z (-(t • γ)) Φ Y 0
  rw [← sub_eq_add_neg, add_zero, inner_zero_right, add_zero, sub_zero, inner_neg_right,
    inner_smul_right, real_inner_self_eq_norm_sq, map_neg, map_smul, norm_neg, norm_neg,
    norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hexp
  have hquad : -t * ‖γ‖ ^ 2 + t ^ 2 * C = -(‖γ‖ ^ 4 / (4 * C)) := by
    dsimp only [t]; field_simp [hC_pos.ne']; ring
  have hpos4 : 0 < ‖γ‖ ^ 4 / (4 * C) := by positivity
  dsimp only [C] at hquad; linarith [hmin (z - t • γ), hexp, hquad]

/-- Exact Lagrangian completion-of-squares identity (`0 < n`, `0 < α`). -/
theorem exactSubprobObj_add_dualSubprobObj_sub (hn : 0 < n) (c : ℝ) (hα : 0 < α)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b z : EuclideanSpace ℝ (Fin p)) (W U0 U Y : Matrix.SymmFrobenius (Fin d)) :
    exactSubprobObj n c α A b W U0 U +
        dualSubprobObj n α A b (dualShiftPhi c α W U0) z Y - (α / 2) * ‖U0‖ ^ 2 =
      (1 / (n : ℝ)) * ‖A U - b - ((n : ℝ) / 2) • z‖ ^ 2 +
        (α / 2) * ‖U - primalFromDual α A (dualShiftPhi c α W U0) z Y‖ ^ 2 + inner ℝ U Y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set Φ' := dualShiftPhi c α W U0; set S := A.adjoint z - Y - Φ'
  have hU_sub : U - primalFromDual α A Φ' z Y = U + α⁻¹ • S := by
    rw [primalFromDual_def]; dsimp only [S]; module
  have hn1 : ‖A U - b - ((n : ℝ) / 2) • z‖ ^ 2 = ‖A U - b‖ ^ 2 -
      (n : ℝ) * inner ℝ U (A.adjoint z) + (n : ℝ) * inner ℝ z b + ((n : ℝ) ^ 2 / 4) * ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inner_sub_left, ContinuousLinearMap.adjoint_inner_right, real_inner_comm b z]; ring
  have hn2 : ‖U + α⁻¹ • S‖ ^ 2 = ‖U‖ ^ 2 + 2 * α⁻¹ * inner ℝ U S + α⁻¹ ^ 2 * ‖S‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hUS : inner ℝ U S = inner ℝ U (A.adjoint z) - inner ℝ U Y -
      inner ℝ U W + c * inner ℝ U (symmOne d) - α * inner ℝ U U0 := by
    dsimp only [S, Φ']; rw [dualShiftPhi_def]
    simp only [inner_sub_right, inner_add_right, inner_smul_right]; ring
  rw [exactSubprobObj_def, dcFirst_def, lssdpObj_def, dualSubprobObj_def, hU_sub, hn1, hn2,
    norm_sub_sq_real U U0, hUS]
  change (1 / (n : ℝ) * ‖A U - b‖ ^ 2 + c * inner ℝ U (symmOne d) - inner ℝ U W +
      α / 2 * (‖U‖ ^ 2 - 2 * inner ℝ U U0 + ‖U0‖ ^ 2)) +
      ((n : ℝ) / 4 * ‖z‖ ^ 2 + inner ℝ z b + 1 / (2 * α) * ‖S‖ ^ 2) - α / 2 * ‖U0‖ ^ 2 = _
  field_simp [hn0, hα.ne']; ring

/-- **Weak duality** between `exactSubprobObj` and `dualSubprobObj` (`0 < n`, `0 < α`). -/
theorem weak_duality_subprob (hn : 0 < n) (c : ℝ) (hα : 0 < α)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (W U0 : Matrix.SymmFrobenius (Fin d))
    {U Y : Matrix.SymmFrobenius (Fin d)} (hU : U ∈ ProperCone.psdCone (Fin d))
    (hY : Y ∈ ProperCone.psdCone (Fin d)) (z : EuclideanSpace ℝ (Fin p)) :
    (α / 2) * ‖U0‖ ^ 2 ≤ exactSubprobObj n c α A b W U0 U +
      dualSubprobObj n α A b (dualShiftPhi c α W U0) z Y := by
  have hid := exactSubprobObj_add_dualSubprobObj_sub hn c hα A b z W U0 U Y
  have h1 : 0 ≤ (1 / (n : ℝ)) * ‖A U - b - ((n : ℝ) / 2) • z‖ ^ 2 := by positivity
  have h2 : 0 ≤ (α / 2) * ‖U - primalFromDual α A (dualShiftPhi c α W U0) z Y‖ ^ 2 := by positivity
  linarith [ProperCone.inner_nonneg_of_mem_psdCone hU hY]

/-- **Dual KKT characterization** (`0 < n`, `0 < α`) on `Set.univ ×ˢ ProperCone.psdCone (Fin d)`. -/
theorem isMinOn_dualSubprobObj_iff_kkt (hn : 0 < n) (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin p)} {Y : Matrix.SymmFrobenius (Fin d)} :
    (Y ∈ ProperCone.psdCone (Fin d) ∧
        IsMinOn (fun q : EuclideanSpace ℝ (Fin p) × Matrix.SymmFrobenius (Fin d) ↦
            dualSubprobObj n α A b Φ q.1 q.2)
          (Set.univ ×ˢ (ProperCone.psdCone (Fin d) : Set _)) (z, Y)) ↔
      (ProperCone.psdCone (Fin d)).proj (Y + α⁻¹ • (A.adjoint z - Y - Φ)) = Y ∧
        dualResidual n α A b Φ z Y = 0 := by
  have hshift : A.adjoint z - Y - Φ = (A.adjoint z - Φ) - Y := by abel
  refine ⟨fun ⟨hY, hmin⟩ ↦ ⟨?_, dualResidual_eq_zero_of_forall_le hn hα fun z' ↦
    isMinOn_iff.mp hmin (z', Y) ⟨Set.mem_univ z', hY⟩⟩, fun ⟨hproj, hres⟩ ↦ ?_⟩
  · rw [hshift, psdCone_proj_add_inv_smul_sub_eq_iff hα]
    refine (mem_and_isMinOn_add_mul_norm_sub_sq_iff (ProperCone.psdCone (Fin d))
      (c₀ := ((n : ℝ) / 4) * ‖z‖ ^ 2 + inner ℝ z b) (γ := 1 / (2 * α)) (by positivity)
      (A.adjoint z - Φ) Y).mp ⟨hY, isMinOn_iff.mpr fun Z hZ ↦ ?_⟩
    have hZ_le : dualSubprobObj n α A b Φ z Y ≤ dualSubprobObj n α A b Φ z Z :=
      isMinOn_iff.mp hmin (z, Z) ⟨Set.mem_univ z, hZ⟩
    rwa [dualSubprobObj_def, dualSubprobObj_def, hshift,
      show A.adjoint z - Z - Φ = (A.adjoint z - Φ) - Z by abel] at hZ_le
  · have hY_eq := (psdCone_proj_add_inv_smul_sub_eq_iff hα).mp (hshift ▸ hproj)
    refine ⟨hY_eq ▸ (ProperCone.psdCone (Fin d)).proj_mem _, isMinOn_iff.mpr fun q ⟨_, hqY⟩ ↦ ?_⟩
    have hexp := dualSubprobObj_add n hα.ne' A b z (q.1 - z) Φ Y (q.2 - Y)
    rw [add_sub_cancel, add_sub_cancel, hres, inner_zero_left, add_zero] at hexp
    have hob := (ProperCone.eq_proj_iff_inner_le_zero.mp hproj.symm).2 q.2 hqY
    have hnn_in : 0 ≤ inner ℝ (-α⁻¹ • (A.adjoint z - Y - Φ)) (q.2 - Y) := by
      rw [add_sub_cancel_left] at hob; rw [neg_smul, inner_neg_left, neg_nonneg]; exact hob
    have hnn1 : 0 ≤ ((n : ℝ) / 4) * ‖q.1 - z‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 / (2 * α)) * ‖A.adjoint (q.1 - z) - (q.2 - Y)‖ ^ 2 := by positivity
    change dualSubprobObj n α A b Φ z Y ≤ dualSubprobObj n α A b Φ q.1 q.2; linarith

/-- **Existence and uniqueness of the dual subproblem minimizer** (`0 < n`, `0 < α`). -/
theorem existsUnique_isMinOn_dualSubprobObj (hn : 0 < n) (hα : 0 < α)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ : Matrix.SymmFrobenius (Fin d)) :
    ∃! q : EuclideanSpace ℝ (Fin p) × Matrix.SymmFrobenius (Fin d),
      q ∈ Set.univ ×ˢ (ProperCone.psdCone (Fin d) : Set _) ∧
        IsMinOn (fun r : EuclideanSpace ℝ (Fin p) × Matrix.SymmFrobenius (Fin d) ↦
            dualSubprobObj n α A b Φ r.1 r.2)
          (Set.univ ×ˢ (ProperCone.psdCone (Fin d) : Set _)) q := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨U, ⟨hU_mem, hU_min⟩, _⟩ := existsUnique_isMinOn_inexactSubprobObj_psdCone n 0 hα A b Φ 0 0
  obtain ⟨ζ, hζ_cone, hζ_eq⟩ := (isMinOn_inexactSubprobObj_psdCone_iff hα.le hU_mem).mp hU_min
  obtain ⟨_, hζ_pol, hζU0⟩ := mem_psdNormalCone_iff_polar.mp hζ_cone
  let z : EuclideanSpace ℝ (Fin p) := (2 / (n : ℝ)) • (A U - b); let Y := -ζ
  have hrel : A.adjoint z - Y - Φ = -(α • U) := by
    calc A.adjoint z - Y - Φ = dcFirstGrad n 0 A b U - Φ + ζ + α • (U - 0) - 0 - α • U := by
          dsimp only [z, Y]; rw [dcFirstGrad_def, zero_smul, add_zero, map_smul]; module
      _ = -(α • U) := by rw [hζ_eq, zero_sub]
  have hproj : (ProperCone.psdCone (Fin d)).proj (Y + α⁻¹ • (A.adjoint z - Y - Φ)) = Y := by
    symm; rw [ProperCone.eq_proj_iff, add_sub_cancel_left, hrel, smul_neg, inv_smul_smul₀ hα.ne']
    exact ⟨ProperCone.mem_polar_psdCone_iff.mp hζ_pol,
      by dsimp only [Y]; rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_comm, hζU0],
      ProperCone.mem_polar_psdCone_iff.mpr (by simpa using hU_mem)⟩
  have hres : dualResidual n α A b Φ z Y = 0 := by
    rw [dualResidual_def, hrel, map_neg, map_smul, smul_neg, inv_smul_smul₀ hα.ne']; dsimp only [z]
    rw [smul_smul, show ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 by field_simp [hn0], one_smul]; abel
  have hkkt := (isMinOn_dualSubprobObj_iff_kkt hn hα).mpr ⟨hproj, hres⟩
  refine ⟨(z, Y), ⟨⟨Set.mem_univ z, hkkt.1⟩, hkkt.2⟩, fun q ⟨⟨_, hqY⟩, hq_min⟩ ↦ ?_⟩
  have hle_q : dualSubprobObj n α A b Φ q.1 q.2 ≤ dualSubprobObj n α A b Φ z Y :=
    isMinOn_iff.mp hq_min (z, Y) ⟨Set.mem_univ z, hkkt.1⟩
  have hexp := dualSubprobObj_add n hα.ne' A b z (q.1 - z) Φ Y (q.2 - Y)
  rw [add_sub_cancel, add_sub_cancel, hres, inner_zero_left, add_zero] at hexp
  have hob := (ProperCone.eq_proj_iff_inner_le_zero.mp hproj.symm).2 q.2 hqY
  have hnn_in : 0 ≤ inner ℝ (-α⁻¹ • (A.adjoint z - Y - Φ)) (q.2 - Y) := by
    rw [add_sub_cancel_left] at hob; rw [neg_smul, inner_neg_left, neg_nonneg]; exact hob
  have hnn2 : 0 ≤ (1 / (2 * α)) * ‖A.adjoint (q.1 - z) - (q.2 - Y)‖ ^ 2 := by positivity
  have hdz0 := nonpos_of_mul_nonpos_right
    (by linarith : ((n : ℝ) / 4) * ‖q.1 - z‖ ^ 2 ≤ 0) (by positivity)
  have hq1 : q.1 = z := sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (q.1 - z)]))
  rw [hq1] at hle_q; rw [hq1, sub_self, norm_zero, map_zero, zero_sub, norm_neg] at hexp
  have hdY0 := nonpos_of_mul_nonpos_right
    (by linarith : (1 / (2 * α)) * ‖q.2 - Y‖ ^ 2 ≤ 0) (by positivity)
  exact Prod.ext hq1 (sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (q.2 - Y)])))

/-- **Strong duality and primal-dual recovery** (`0 < n`, `0 < α`) for `Φ = dualShiftPhi c α W U0`.
-/
theorem primalFromDual_isMinOn_and_strong_duality (hn : 0 < n) (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin p)} {Y : Matrix.SymmFrobenius (Fin d)}
    (hY : Y ∈ ProperCone.psdCone (Fin d))
    (hmin : IsMinOn (fun q : EuclideanSpace ℝ (Fin p) × Matrix.SymmFrobenius (Fin d) ↦
        dualSubprobObj n α A b (dualShiftPhi c α W U0) q.1 q.2)
      (Set.univ ×ˢ (ProperCone.psdCone (Fin d) : Set _)) (z, Y)) :
    let Φ' := dualShiftPhi c α W U0; let U := primalFromDual α A Φ' z Y
    U ∈ ProperCone.psdCone (Fin d) ∧
      IsMinOn (exactSubprobObj n c α A b W U0) (ProperCone.psdCone (Fin d)) U ∧
      exactSubprobObj n c α A b W U0 U + dualSubprobObj n α A b Φ' z Y = (α / 2) * ‖U0‖ ^ 2 := by
  intro Φ' U
  obtain ⟨hproj, hres⟩ := (isMinOn_dualSubprobObj_iff_kkt hn hα).mp ⟨hY, hmin⟩
  obtain ⟨_, h0_in, hpol⟩ := ProperCone.eq_proj_iff.mp hproj.symm
  have hnegU : α⁻¹ • (A.adjoint z - Y - Φ') = -U := by
    dsimp only [U]; rw [primalFromDual_def]; module
  rw [add_sub_cancel_left, hnegU] at h0_in hpol
  have hU_mem : U ∈ ProperCone.psdCone (Fin d) := by
    simpa only [neg_neg] using ProperCone.mem_polar_psdCone_iff.mp hpol
  have hUY0 : inner ℝ U Y = 0 := by rwa [inner_neg_left, neg_eq_zero] at h0_in
  have hAU : A U - b - ((n : ℝ) / 2) • z = 0 := by
    rw [show A U - b - ((n : ℝ) / 2) • z = -dualResidual n α A b Φ' z Y by
      rw [dualResidual_def, neg_eq_iff_eq_neg.mp hnegU.symm, map_neg, map_smul]; module, hres,
      neg_zero]
  have hid := exactSubprobObj_add_dualSubprobObj_sub hn c hα A b z W U0 U Y
  change exactSubprobObj n c α A b W U0 U + dualSubprobObj n α A b Φ' z Y - (α / 2) * ‖U0‖ ^ 2 =
    (1 / (n : ℝ)) * ‖A U - b - ((n : ℝ) / 2) • z‖ ^ 2 + (α / 2) * ‖U - U‖ ^ 2 +
      inner ℝ U Y at hid
  simp only [hAU, sub_self, norm_zero, hUY0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hid
  exact ⟨hU_mem, isMinOn_iff.mpr fun U' hU' ↦ by
    linarith [weak_duality_subprob hn c hα A b W U0 hU' hY z], by linarith⟩

/-! ### 2. ABCD Block Subproblems, Automatic KKT-1 Satisfaction, and Nesterov Sequence -/

/-- Characterization of the unconstrained ABCD `z`-block subproblem (`0 < n`, `0 < α`). -/
theorem isMinOn_dualSubprobObj_fst_iff (hn : 0 < n) (hα : 0 < α)
    {Ytilde : Matrix.SymmFrobenius (Fin d)} {z : EuclideanSpace ℝ (Fin p)} :
    IsMinOn (fun z' ↦ dualSubprobObj n α A b Φ z' Ytilde) Set.univ z ↔
      dualResidual n α A b Φ z Ytilde = 0 := by
  refine ⟨fun hmin ↦ dualResidual_eq_zero_of_forall_le hn hα
    fun z' ↦ isMinOn_iff.mp hmin z' (Set.mem_univ z'), fun hres ↦ isMinOn_iff.mpr fun z' _ ↦ ?_⟩
  have hexp := dualSubprobObj_add n hα.ne' A b z (z' - z) Φ Ytilde 0
  rw [add_sub_cancel, add_zero, hres, inner_zero_left, inner_zero_right, sub_zero] at hexp
  have hnn1 : 0 ≤ ((n : ℝ) / 4) * ‖z' - z‖ ^ 2 := by positivity
  have hnn2 : 0 ≤ (1 / (2 * α)) * ‖A.adjoint (z' - z)‖ ^ 2 := by positivity
  change dualSubprobObj n α A b Φ z Ytilde ≤ dualSubprobObj n α A b Φ z' Ytilde; linarith

/-- Unique solvability of the unconstrained ABCD `z`-block subproblem (`0 < n`, `0 < α`). -/
theorem existsUnique_isMinOn_dualSubprobObj_fst (hn : 0 < n) (hα : 0 < α)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ Ytilde : Matrix.SymmFrobenius (Fin d)) :
    ∃! z : EuclideanSpace ℝ (Fin p),
      IsMinOn (fun z' ↦ dualSubprobObj n α A b Φ z' Ytilde) Set.univ z := by
  let L := ((n : ℝ) / 2) • LinearMap.id + α⁻¹ • (A.comp A.adjoint).toLinearMap
  have hL_inj : Function.Injective L := fun z₁ z₂ hz ↦ by
    have hin : inner ℝ (L (z₁ - z₂)) (z₁ - z₂) =
        ((n : ℝ) / 2) * ‖z₁ - z₂‖ ^ 2 + α⁻¹ * ‖A.adjoint (z₁ - z₂)‖ ^ 2 := by
      dsimp only [L]; rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.id_apply, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
      change (n : ℝ) / 2 * inner ℝ (z₁ - z₂) (z₁ - z₂) +
        α⁻¹ * inner ℝ (A (A.adjoint (z₁ - z₂))) (z₁ - z₂) = _
      rw [← ContinuousLinearMap.adjoint_inner_right A, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    rw [map_sub, hz, sub_self, inner_zero_left] at hin
    have hnn : 0 ≤ α⁻¹ * ‖A.adjoint (z₁ - z₂)‖ ^ 2 := by positivity
    have hsq0 := nonpos_of_mul_nonpos_right
      (by linarith : ((n : ℝ) / 2) * ‖z₁ - z₂‖ ^ 2 ≤ 0) (by positivity)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (z₁ - z₂)]))
  have hres_eq : ∀ z, dualResidual n α A b Φ z Ytilde = L z - (α⁻¹ • A (Ytilde + Φ) - b) :=
    fun z ↦ by
      rw [dualResidual_def]; change ((n : ℝ) / 2) • z + b + α⁻¹ • A (A.adjoint z - Ytilde - Φ) =
        (((n : ℝ) / 2) • z + α⁻¹ • A (A.adjoint z)) - (α⁻¹ • A (Ytilde + Φ) - b)
      rw [show A (A.adjoint z - Ytilde - Φ) = A (A.adjoint z) - A (Ytilde + Φ) by
        rw [← map_sub]; congr 1; abel, smul_sub]; module
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hL_inj) (α⁻¹ • A (Ytilde + Φ) - b)
  refine ⟨z, (isMinOn_dualSubprobObj_fst_iff hn hα).mpr (by rw [hres_eq, hz, sub_self]),
    fun z' hz' ↦ hL_inj ?_⟩
  have hz'0 := (isMinOn_dualSubprobObj_fst_iff hn hα).mp hz'
  rw [hres_eq, sub_eq_zero] at hz'0; exact hz'0.trans hz.symm

/-- Closed-form solution of the ABCD `Y`-block subproblem (`0 < α`). -/
theorem isMinOn_dualSubprobObj_snd_iff (n : ℕ) (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin p)} {Y : Matrix.SymmFrobenius (Fin d)} :
    (Y ∈ ProperCone.psdCone (Fin d) ∧
        IsMinOn (dualSubprobObj n α A b Φ z) (ProperCone.psdCone (Fin d)) Y) ↔
      Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ) := by
  rw [show dualSubprobObj n α A b Φ z = fun Z ↦ (((n : ℝ) / 4) * ‖z‖ ^ 2 + inner ℝ z b) +
      (1 / (2 * α)) * ‖(A.adjoint z - Φ) - Z‖ ^ 2 by
    ext Z; rw [dualSubprobObj_def, show A.adjoint z - Z - Φ = (A.adjoint z - Φ) - Z by abel]]
  exact mem_and_isMinOn_add_mul_norm_sub_sq_iff (ProperCone.psdCone (Fin d))
    (by positivity : (0 : ℝ) < 1 / (2 * α)) (A.adjoint z - Φ) Y

/-- Polar-decomposition form of automatic KKT-1 satisfaction (`0 < α`). -/
theorem psdCone_proj_add_inv_smul_polar_proj_eq (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin p)} {Y : Matrix.SymmFrobenius (Fin d)}
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    (ProperCone.psdCone (Fin d)).proj ((ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ) +
      α⁻¹ • (ProperCone.psdCone (Fin d)).polar.proj (A.adjoint z - Φ)) = Y := by
  let K := ProperCone.psdCone (Fin d); set X := A.adjoint z - Φ
  rw [hY]; symm; rw [ProperCone.eq_proj_iff, add_sub_cancel_left]
  exact ⟨K.proj_mem X, by rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
    K.inner_proj_polar_proj X, mul_zero], K.polar.smul_mem (K.polar.proj_mem X)
      (inv_nonneg.mpr hα.le)⟩

/-- **Automatic satisfaction of the first KKT equation** at every ABCD iterate (`0 < α`). -/
theorem psdCone_proj_add_inv_smul_sub_eq_of_eq_proj (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin p)} {Y : Matrix.SymmFrobenius (Fin d)}
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    (ProperCone.psdCone (Fin d)).proj (Y + α⁻¹ • (A.adjoint z - Y - Φ)) = Y :=
  (show A.adjoint z - Y - Φ = (A.adjoint z - Φ) - Y by abel) ▸
    (psdCone_proj_add_inv_smul_sub_eq_iff hα).mpr hY
end DualTheory

section Nesterov
/-- Nesterov acceleration sequence $t_0 = 1$, $t_{j+1} = \frac{1 + \sqrt{1 + 4 t_j^2}}{2}$. -/
noncomputable def nesterovSeq : ℕ → ℝ
  | 0 => 1
  | j + 1 => (1 + Real.sqrt (1 + 4 * nesterovSeq j ^ 2)) / 2
@[simp, grind =] theorem nesterovSeq_zero : nesterovSeq 0 = 1 := by rfl
@[simp, grind =] theorem nesterovSeq_succ (j : ℕ) :
    nesterovSeq (j + 1) = (1 + Real.sqrt (1 + 4 * nesterovSeq j ^ 2)) / 2 := by rfl
/-- Nesterov extrapolation weight $\beta_j = \frac{t_j - 1}{t_{j+1}}$. -/
noncomputable def nesterovBeta (j : ℕ) : ℝ := (nesterovSeq j - 1) / nesterovSeq (j + 1)
/-- Definitional formula for `Papers.arxiv_2105_12389.nesterovBeta`. -/
theorem nesterovBeta_def (j : ℕ) :
    nesterovBeta j = (nesterovSeq j - 1) / nesterovSeq (j + 1) := by rfl
@[simp, grind =] theorem nesterovBeta_zero : nesterovBeta 0 = 0 := by simp [nesterovBeta_def]

/-- Every term of `nesterovSeq` is at least `1`. -/
theorem one_le_nesterovSeq (j : ℕ) : 1 ≤ nesterovSeq j := by
  induction j with
  | zero => exact le_rfl
  | succ k _ =>
    rw [nesterovSeq_succ]; linarith [Real.le_sqrt_of_sq_le
      (by linarith [sq_nonneg (nesterovSeq k)] : (1 : ℝ) ^ 2 ≤ 1 + 4 * nesterovSeq k ^ 2)]

/-- `nesterovSeq` is strictly increasing on `ℕ`. -/
theorem strictMono_nesterovSeq : StrictMono nesterovSeq :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [nesterovSeq_succ]; have hj := one_le_nesterovSeq j
    linarith [(Real.lt_sqrt (by linarith)).mpr
      (by nlinarith : (2 * nesterovSeq j - 1) ^ 2 < 1 + 4 * nesterovSeq j ^ 2)]

/-- Every Nesterov extrapolation weight `nesterovBeta j` lies in `[0, 1)`. -/
theorem nesterovBeta_nonneg_and_lt_one (j : ℕ) : 0 ≤ nesterovBeta j ∧ nesterovBeta j < 1 := by
  rw [nesterovBeta_def]
  have hpos : 0 < nesterovSeq (j + 1) := zero_lt_one.trans_le (one_le_nesterovSeq (j + 1))
  have hlt : nesterovSeq j < nesterovSeq (j + 1) := strictMono_nesterovSeq (Nat.lt_succ_self j)
  exact ⟨div_nonneg (sub_nonneg.mpr (one_le_nesterovSeq j)) hpos.le,
    (div_lt_one hpos).mpr (by linarith)⟩
end Nesterov

/-! ### 3. Low-Rank Spectral Complementarity and Factored Operator Evaluation -/
section LowRankAndFactoredEval
variable {d p : ℕ} {α : ℝ} {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {Φ Y : Matrix.SymmFrobenius (Fin d)} {z : EuclideanSpace ℝ (Fin p)}

/-- Polar-projection formula for `primalFromDual` when `Y = psdCone.proj (A.adjoint z - Φ)`. -/
theorem primalFromDual_eq_neg_inv_smul_polar_proj (α : ℝ)
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    primalFromDual α A Φ z Y = (-α⁻¹) • (ProperCone.psdCone (Fin d)).polar.proj (A.adjoint z - Φ) :=
  by
    set X := A.adjoint z - Φ; rw [primalFromDual_def, eq_sub_of_add_eq'
      ((ProperCone.psdCone (Fin d)).add_polar_proj_eq_self X), hY]; dsimp only [X]; module

/-- For `0 < α` and `Y = psdCone.proj (A.adjoint z - Φ)`, `primalFromDual α A Φ z Y ∈ psdCone`. -/
theorem primalFromDual_mem_psdCone_of_eq_proj (hα : 0 < α)
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    primalFromDual α A Φ z Y ∈ ProperCone.psdCone (Fin d) := by
  rw [primalFromDual_eq_neg_inv_smul_polar_proj α hY, neg_smul, ← smul_neg]
  exact (ProperCone.psdCone (Fin d)).smul_mem
    (ProperCone.mem_polar_psdCone_iff.mp ((ProperCone.psdCone (Fin d)).polar.proj_mem _))
    (inv_nonneg.mpr hα.le)

/-- Frobenius orthogonality `inner ℝ Y (primalFromDual α A Φ z Y) = 0`. -/
theorem inner_primalFromDual_eq_zero_of_eq_proj (α : ℝ)
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    inner ℝ Y (primalFromDual α A Φ z Y) = 0 := by
  rw [primalFromDual_eq_neg_inv_smul_polar_proj α hY, hY, inner_smul_right,
    (ProperCone.psdCone (Fin d)).inner_proj_polar_proj _, mul_zero]

/-- Orthogonal positive semidefinite matrices satisfy `Y.toMatrix.rank + U.toMatrix.rank ≤ d`. -/
theorem rank_add_rank_le_of_mem_psdCone_of_inner_eq_zero {U : Matrix.SymmFrobenius (Fin d)}
    (hY : Y ∈ ProperCone.psdCone (Fin d)) (hU : U ∈ ProperCone.psdCone (Fin d))
    (hYU : inner ℝ Y U = 0) : Y.toMatrix.rank + U.toMatrix.rank ≤ d := by
  have hmul := (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hY hU).mp hYU
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hsub : LinearMap.range U.toMatrix.toEuclideanLin ≤ LinearMap.ker Y.toMatrix.toEuclideanLin :=
    fun _ ⟨v, hv⟩ ↦ by
      rw [← hv, LinearMap.mem_ker]; apply (WithLp.ofLp_eq_zero 2).mp
      change Y.toMatrix.mulVec (U.toMatrix.mulVec v.ofLp) = 0
      rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  have hle := Submodule.finrank_mono hsub
  have hrn := (LinearMap.finrank_range_add_finrank_ker Y.toMatrix.toEuclideanLin).trans
    finrank_euclideanSpace_fin
  omega

/-- **Spectral rank complementarity** (`0 < α`) for `Y` and `primalFromDual α A Φ z Y`. -/
theorem rank_add_rank_primalFromDual_le (hα : 0 < α)
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    Y.toMatrix.rank + (primalFromDual α A Φ z Y).toMatrix.rank ≤ d :=
  rank_add_rank_le_of_mem_psdCone_of_inner_eq_zero (hY ▸ (ProperCone.psdCone (Fin d)).proj_mem _)
    (primalFromDual_mem_psdCone_of_eq_proj hα hY) (inner_primalFromDual_eq_zero_of_eq_proj α hY)

/-- **Factored rank-one operator evaluation** on `gramSymm V`. -/
theorem sdppLinearOp_gramSymm_apply_ofLp {k : ℕ}
    (τ : Fin p → EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin k) ℝ) (i : Fin p) :
    (sdppLinearOp τ (gramSymm V)).ofLp i = ‖Vᵀ.toEuclideanLin (τ i)‖ ^ 2 := by
  rw [sdppLinearOp_apply_ofLp, norm_transpose_toEuclideanLin_sq_eq_inner_gramSymm]

/-- Polar-complement linear decomposition of `A Y`. -/
theorem map_eq_sub_polar_proj_of_eq_proj
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    A Y = A (A.adjoint z) - A Φ - A ((ProperCone.psdCone (Fin d)).polar.proj (A.adjoint z - Φ)) :=
  by rw [hY, eq_sub_of_add_eq ((ProperCone.psdCone (Fin d)).add_polar_proj_eq_self _), map_sub,
    map_sub]

/-- Linear expansion `A (dualShiftPhi c α W U0) = A W - c • A (symmOne d) + α • A U0`. -/
theorem map_dualShiftPhi (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (W U0 : Matrix.SymmFrobenius (Fin d)) :
    A (dualShiftPhi c α W U0) = A W - c • A (symmOne d) + α • A U0 := by
  rw [dualShiftPhi_def, map_add, map_sub, map_smul, map_smul]

/-- Polar-projection reformulation `A (A.adjoint z - Y - Φ) = A (polar.proj (A.adjoint z - Φ))`. -/
theorem map_adjoint_sub_eq_map_polar_proj_of_eq_proj
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    A (A.adjoint z - Y - Φ) = A ((ProperCone.psdCone (Fin d)).polar.proj (A.adjoint z - Φ)) := by
  congr 1; rw [hY, show A.adjoint z - (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ) - Φ =
    (A.adjoint z - Φ) - (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ) by abel,
    eq_sub_of_add_eq' ((ProperCone.psdCone (Fin d)).add_polar_proj_eq_self _)]
end LowRankAndFactoredEval

/-! ### 4. Reliable Inexact Strategy, Error Bounds, and Line 440 HS-Norm Identity -/
section ReliableInexactDefs
variable {d p : ℕ}

/-- Trial projection $\tilde{U}^{(j)} = \Pi_{\mathcal{S}_+^d}((1 - \alpha) U^{(j)} -
\frac{2}{n}\mathcal{A}^*(\mathcal{A}(U^{(j)}) - b) + \Phi)$. -/
noncomputable def inexactTrialProj (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ U_j : Matrix.SymmFrobenius (Fin d)) :
    Matrix.SymmFrobenius (Fin d) :=
  (ProperCone.psdCone (Fin d)).proj ((1 - α) • U_j - (2 / (n : ℝ)) • A.adjoint (A U_j - b) + Φ)

/-- Definitional formula for `Papers.arxiv_2105_12389.inexactTrialProj`. -/
theorem inexactTrialProj_def (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ U_j : Matrix.SymmFrobenius (Fin d)) :
    inexactTrialProj n α A b Φ U_j = (ProperCone.psdCone (Fin d)).proj
      ((1 - α) • U_j - (2 / (n : ℝ)) • A.adjoint (A U_j - b) + Φ) := by rfl

/-- Linear perturbation operator $\frac{2}{n}\mathcal{A}^*\mathcal{A} + (\alpha - 1)\mathcal{I}$. -/
noncomputable def inexactPerturbOp (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    Matrix.SymmFrobenius (Fin d) →L[ℝ] Matrix.SymmFrobenius (Fin d) :=
  (2 / (n : ℝ)) • A.adjoint.comp A + (α - 1) • ContinuousLinearMap.id ℝ _

/-- Definitional formula for `Papers.arxiv_2105_12389.inexactPerturbOp`. -/
theorem inexactPerturbOp_def (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    inexactPerturbOp n α A =
      (2 / (n : ℝ)) • A.adjoint.comp A + (α - 1) • ContinuousLinearMap.id ℝ _ := by rfl

@[simp, grind =] theorem inexactPerturbOp_apply (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (H : Matrix.SymmFrobenius (Fin d)) :
    inexactPerturbOp n α A H = (2 / (n : ℝ)) • A.adjoint (A H) + (α - 1) • H := by rfl

/-- Primal subproblem perturbation $\Delta^{(j)}$ certified by `inexactTrialProj`. -/
noncomputable def inexactDelta (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ U_j : Matrix.SymmFrobenius (Fin d)) :
    Matrix.SymmFrobenius (Fin d) :=
  inexactPerturbOp n α A (inexactTrialProj n α A b Φ U_j - U_j)

/-- Definitional formula for `Papers.arxiv_2105_12389.inexactDelta`. -/
theorem inexactDelta_def (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (Φ U_j : Matrix.SymmFrobenius (Fin d)) :
    inexactDelta n α A b Φ U_j = inexactPerturbOp n α A (inexactTrialProj n α A b Φ U_j - U_j) := by
  rfl

/-- ABCD dual-residual stopping tolerance $\zeta_k$. -/
noncomputable def abcdStopTol (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)) (eps : ℝ) : ℝ :=
  ((n : ℝ) / 2) * (A.hilbertSchmidtNorm)⁻¹ * ((inexactPerturbOp n α A).hilbertSchmidtNorm)⁻¹ * eps

/-- Definitional formula for `Papers.arxiv_2105_12389.abcdStopTol`. -/
theorem abcdStopTol_def (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)) (eps : ℝ) :
    abcdStopTol n α A eps = ((n : ℝ) / 2) * (A.hilbertSchmidtNorm)⁻¹ *
      ((inexactPerturbOp n α A).hilbertSchmidtNorm)⁻¹ * eps := by rfl
end ReliableInexactDefs

section ReliableInexactTheory
variable {d p n : ℕ} {α : ℝ} {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {b : EuclideanSpace ℝ (Fin p)} {Φ Y : Matrix.SymmFrobenius (Fin d)}
  {z : EuclideanSpace ℝ (Fin p)}

/-- **Exact perturbed subproblem optimality certificate** (`0 ≤ α`) for `inexactTrialProj`. -/
theorem inexactTrialProj_mem_and_isMinOn_inexactSubprobObj (n : ℕ) (c : ℝ) (hα : 0 ≤ α)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (W U0 U_j : Matrix.SymmFrobenius (Fin d)) :
    let Φ' := dualShiftPhi c α W U0
    inexactTrialProj n α A b Φ' U_j ∈ ProperCone.psdCone (Fin d) ∧
      IsMinOn (inexactSubprobObj n c α A b W U0 (inexactDelta n α A b Φ' U_j))
        (ProperCone.psdCone (Fin d)) (inexactTrialProj n α A b Φ' U_j) := by
  intro Φ'; set V := inexactTrialProj n α A b Φ' U_j
  rw [isMinOn_inexactSubprobObj_iff_eq_psdCone_proj hα, show (1 - α) • V -
      (2 / (n : ℝ)) • A.adjoint (A V - b) + Φ' + inexactDelta n α A b Φ' U_j =
      (1 - α) • U_j - (2 / (n : ℝ)) • A.adjoint (A U_j - b) + Φ' by
    rw [inexactDelta_def, inexactPerturbOp_apply]
    change (1 - α) • V - (2 / (n : ℝ)) • A.adjoint (A V - b) + Φ' +
      ((2 / (n : ℝ)) • A.adjoint (A (V - U_j)) + (α - 1) • (V - U_j)) = _
    simp only [map_sub]; module]; rfl

/-- Adjoint residual identity (`0 < n`) for `U_j = primalFromDual α A Φ z Y`. -/
theorem neg_two_div_smul_adjoint_sub_eq (hn : 0 < n) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b z : EuclideanSpace ℝ (Fin p)) (Φ Y : Matrix.SymmFrobenius (Fin d)) :
    -(2 / (n : ℝ)) • A.adjoint (A (primalFromDual α A Φ z Y) - b) =
      A.adjoint ((2 / (n : ℝ)) • dualResidual n α A b Φ z Y - z) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← map_smul, neg_smul, show -((2 / (n : ℝ)) • (A (primalFromDual α A Φ z Y) - b)) =
      (2 / (n : ℝ)) • dualResidual n α A b Φ z Y - z by
    rw [primalFromDual_def, dualResidual_def, map_smul,
      show A (Y + Φ - A.adjoint z) = -A (A.adjoint z - Y - Φ) by rw [← map_neg]; congr 1; abel,
      smul_add, smul_add, smul_smul, show (2 / (n : ℝ)) * ((n : ℝ) / 2) = 1 by field_simp [hn0],
      one_smul]; module]

/-- Dual-residual reformulation of `inexactTrialProj` (`0 < n`, `0 < α`). -/
theorem inexactTrialProj_eq_proj_add_dualResidual (hn : 0 < n) (hα : 0 < α)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b z : EuclideanSpace ℝ (Fin p)) (Φ Y : Matrix.SymmFrobenius (Fin d)) :
    let U_j := primalFromDual α A Φ z Y
    inexactTrialProj n α A b Φ U_j = (ProperCone.psdCone (Fin d)).proj
      (U_j + (2 / (n : ℝ)) • A.adjoint (dualResidual n α A b Φ z Y) - Y) := by
  intro U_j; rw [inexactTrialProj_def]; congr 1
  have hadj := neg_two_div_smul_adjoint_sub_eq hn α A b z Φ Y
  have hαU : α • U_j = Y + Φ - A.adjoint z := by
    dsimp only [U_j]; rw [primalFromDual_def, smul_inv_smul₀ hα.ne']
  calc (1 - α) • U_j - (2 / (n : ℝ)) • A.adjoint (A U_j - b) + Φ
      = U_j - α • U_j + (-(2 / (n : ℝ)) • A.adjoint (A U_j - b)) + Φ := by module
    _ = U_j + (2 / (n : ℝ)) • A.adjoint (dualResidual n α A b Φ z Y) - Y := by
        rw [hαU, hadj, map_sub, map_smul]; abel

private lemma psdCone_proj_primalFromDual_sub_eq (hα : 0 < α)
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    (ProperCone.psdCone (Fin d)).proj (primalFromDual α A Φ z Y - Y) =
      primalFromDual α A Φ z Y := by
  symm; rw [ProperCone.eq_proj_iff, show primalFromDual α A Φ z Y - Y - primalFromDual α A Φ z Y =
    -Y by abel]
  exact ⟨primalFromDual_mem_psdCone_of_eq_proj hα hY,
    by rw [inner_neg_left, inner_primalFromDual_eq_zero_of_eq_proj α hY, neg_zero],
    by rw [ProperCone.mem_polar_psdCone_iff, neg_neg, hY]
       exact (ProperCone.psdCone (Fin d)).proj_mem _⟩

/-- Zero-residual exactness (`0 < n`, `0 < α`): `dualResidual = 0` gives `inexactTrialProj = U_j`
and `inexactDelta = 0`. -/
theorem inexactTrialProj_and_inexactDelta_of_dualResidual_eq_zero (hn : 0 < n) (hα : 0 < α)
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ))
    (hres : dualResidual n α A b Φ z Y = 0) :
    let U_j := primalFromDual α A Φ z Y
    inexactTrialProj n α A b Φ U_j = U_j ∧ inexactDelta n α A b Φ U_j = 0 := by
  intro U_j; have hproj : inexactTrialProj n α A b Φ U_j = U_j := by
    rw [inexactTrialProj_eq_proj_add_dualResidual hn hα A b z Φ Y, hres, map_zero, smul_zero,
      add_zero, psdCone_proj_primalFromDual_sub_eq hα hY]
  exact ⟨hproj, by rw [inexactDelta_def, hproj, sub_self, map_zero]⟩

/-- **Nonexpansive trial-projection bound** (`0 < n`, `0 < α`). -/
theorem norm_inexactTrialProj_sub_le (hn : 0 < n) (hα : 0 < α) (b : EuclideanSpace ℝ (Fin p))
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    let U_j := primalFromDual α A Φ z Y
    ‖inexactTrialProj n α A b Φ U_j - U_j‖ ≤
      (2 / (n : ℝ)) * ‖A.adjoint (dualResidual n α A b Φ z Y)‖ := by
  intro U_j; set K := ProperCone.psdCone (Fin d); set γ := dualResidual n α A b Φ z Y
  have hlip := K.lipschitzWith_one_proj.dist_le_mul
    (U_j + (2 / (n : ℝ)) • A.adjoint γ - Y) (U_j - Y)
  rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← inexactTrialProj_eq_proj_add_dualResidual hn hα A b z Φ Y,
    psdCone_proj_primalFromDual_sub_eq hα hY,
    show U_j + (2 / (n : ℝ)) • A.adjoint γ - Y - (U_j - Y) = (2 / (n : ℝ)) • A.adjoint γ by abel,
    norm_smul, Real.norm_of_nonneg (by positivity)] at hlip

private lemma opNorm_le_hilbertSchmidtNorm_finDim {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (T : H₁ →L[ℝ] H₂) :
    ‖T‖ ≤ T.hilbertSchmidtNorm :=
  let hb := (stdOrthonormalBasis ℝ H₁).toHilbertBasis
  T.norm_le_hilbertSchmidtNorm hb
    ((T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius hb) ▸ ENNReal.ofReal_ne_top)

/-- Operator-norm error bound on `inexactDelta` in terms of `dualResidual` (`0 < n`, `0 < α`). -/
theorem norm_inexactDelta_le_opNorm (hn : 0 < n) (hα : 0 < α) (b : EuclideanSpace ℝ (Fin p))
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    let U_j := primalFromDual α A Φ z Y
    ‖inexactDelta n α A b Φ U_j‖ ≤
      (2 / (n : ℝ)) * ‖A‖ * ‖inexactPerturbOp n α A‖ * ‖dualResidual n α A b Φ z Y‖ := by
  intro U_j; set γ := dualResidual n α A b Φ z Y
  refine (((inexactPerturbOp n α A).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_inexactTrialProj_sub_le hn hα b hY) (norm_nonneg _))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm γ)
    (by positivity)) (norm_nonneg _)).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]; ring

/-- **Hilbert–Schmidt perturbation error bound** (`0 < n`, `0 < α`). -/
theorem norm_inexactDelta_le_hilbertSchmidtNorm (hn : 0 < n) (hα : 0 < α)
    (b : EuclideanSpace ℝ (Fin p)) (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) :
    let U_j := primalFromDual α A Φ z Y
    ‖inexactDelta n α A b Φ U_j‖ ≤ (2 / (n : ℝ)) * A.hilbertSchmidtNorm *
      (inexactPerturbOp n α A).hilbertSchmidtNorm * ‖dualResidual n α A b Φ z Y‖ := by
  intro U_j; set γ := dualResidual n α A b Φ z Y
  have h1 := norm_inexactDelta_le_opNorm hn hα b hY
  rw [mul_assoc (2 / (n : ℝ))] at h1
  have hmul := mul_le_mul (opNorm_le_hilbertSchmidtNorm_finDim A)
    (opNorm_le_hilbertSchmidtNorm_finDim (inexactPerturbOp n α A)) (norm_nonneg _)
    A.hilbertSchmidtNorm_nonneg
  exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by positivity))
    (norm_nonneg γ)).trans_eq (by ring))

private lemma mul_abcdStopTol_cancel (hn : 0 < n) (hA : A ≠ 0) (hP : inexactPerturbOp n α A ≠ 0)
    (eps : ℝ) :
    0 < (2 / (n : ℝ)) * A.hilbertSchmidtNorm * (inexactPerturbOp n α A).hilbertSchmidtNorm ∧
      (2 / (n : ℝ)) * A.hilbertSchmidtNorm * (inexactPerturbOp n α A).hilbertSchmidtNorm *
        abcdStopTol n α A eps = eps := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hA_pos := (norm_pos_iff.mpr hA).trans_le (opNorm_le_hilbertSchmidtNorm_finDim A)
  have hP_pos := (norm_pos_iff.mpr hP).trans_le (opNorm_le_hilbertSchmidtNorm_finDim _)
  exact ⟨by positivity, by rw [abcdStopTol_def]; field_simp [hn0, hA_pos.ne', hP_pos.ne']⟩

/-- Non-strict stopping-tolerance guarantee: `‖dualResidual‖ ≤ abcdStopTol → ‖inexactDelta‖ ≤ eps`.
-/
theorem norm_inexactDelta_le_of_dualResidual_le_abcdStopTol (hn : 0 < n) (hα : 0 < α)
    (hA : A ≠ 0) (hP : inexactPerturbOp n α A ≠ 0)
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) {eps : ℝ}
    (hstop : ‖dualResidual n α A b Φ z Y‖ ≤ abcdStopTol n α A eps) :
    ‖inexactDelta n α A b Φ (primalFromDual α A Φ z Y)‖ ≤ eps :=
  let ⟨hc_pos, hc_eq⟩ := mul_abcdStopTol_cancel hn hA hP eps
  (norm_inexactDelta_le_hilbertSchmidtNorm hn hα b hY).trans
    ((mul_le_mul_of_nonneg_left hstop hc_pos.le).trans_eq hc_eq)

/-- Strict stopping-tolerance guarantee: `‖dualResidual‖ < abcdStopTol → ‖inexactDelta‖ < eps`. -/
theorem norm_inexactDelta_lt_of_dualResidual_lt_abcdStopTol (hn : 0 < n) (hα : 0 < α)
    (hA : A ≠ 0) (hP : inexactPerturbOp n α A ≠ 0)
    (hY : Y = (ProperCone.psdCone (Fin d)).proj (A.adjoint z - Φ)) {eps : ℝ}
    (hstop : ‖dualResidual n α A b Φ z Y‖ < abcdStopTol n α A eps) :
    ‖inexactDelta n α A b Φ (primalFromDual α A Φ z Y)‖ < eps :=
  let ⟨hc_pos, hc_eq⟩ := mul_abcdStopTol_cancel hn hA hP eps
  (norm_inexactDelta_le_hilbertSchmidtNorm hn hα b hY).trans_lt
    ((mul_lt_mul_of_pos_left hstop hc_pos).trans_eq hc_eq)

private lemma sq_hilbertSchmidtNorm_eq_sum_norm_sq {H₁ H₂ ι : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [Fintype ι]
    (T : H₁ →L[ℝ] H₂) (e : OrthonormalBasis ι ℝ H₁) :
    T.hilbertSchmidtNorm ^ 2 = ∑ i, ‖T (e i)‖ ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm e.toHilbertBasis,
    T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius e.toHilbertBasis,
    ENNReal.toReal_ofReal (sq_nonneg _), TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e]
  rfl

private lemma sq_hilbertSchmidtNorm_comp_adjoint_trace
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    (A.adjoint.comp A).hilbertSchmidtNorm ^ 2 =
        LinearMap.trace ℝ _ ((A.comp A.adjoint).comp (A.comp A.adjoint)).toLinearMap ∧
      (A.comp A.adjoint).hilbertSchmidtNorm ^ 2 =
        LinearMap.trace ℝ _ ((A.comp A.adjoint).comp (A.comp A.adjoint)).toLinearMap := by
  let eE := stdOrthonormalBasis ℝ (Matrix.SymmFrobenius (Fin d))
  let eF := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin p))
  have hE : LinearMap.trace ℝ _ ((A.adjoint.comp A).comp (A.adjoint.comp A)).toLinearMap =
      (A.adjoint.comp A).hilbertSchmidtNorm ^ 2 := by
    rw [sq_hilbertSchmidtNorm_eq_sum_norm_sq _ eE, LinearMap.trace_eq_sum_inner _ eE]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (eE i) (A.adjoint (A (A.adjoint (A (eE i))))) = _
    rw [ContinuousLinearMap.adjoint_inner_right A, ← ContinuousLinearMap.adjoint_inner_left A]; rfl
  have hF : LinearMap.trace ℝ _ ((A.comp A.adjoint).comp (A.comp A.adjoint)).toLinearMap =
      (A.comp A.adjoint).hilbertSchmidtNorm ^ 2 := by
    rw [sq_hilbertSchmidtNorm_eq_sum_norm_sq _ eF, LinearMap.trace_eq_sum_inner _ eF]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (eF j) (A (A.adjoint (A (A.adjoint (eF j))))) = _
    rw [← ContinuousLinearMap.adjoint_inner_left A, ContinuousLinearMap.adjoint_inner_right A]; rfl
  exact ⟨hE.symm.trans (LinearMap.trace_comp_comm' A.adjoint.toLinearMap
    ((A.comp A.adjoint).comp A).toLinearMap).symm, hF.symm⟩

/-- **Repaired dimension-reduced Hilbert–Schmidt norm identity** (repairing line 440 of
`manuscript.tex` by restoring the factor `2` on the trace cross term). -/
theorem hilbertSchmidtNorm_inexactPerturbOp (n : ℕ) (α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    (inexactPerturbOp n α A).hilbertSchmidtNorm =
      Real.sqrt (((2 / (n : ℝ)) • A.comp A.adjoint).hilbertSchmidtNorm ^ 2 +
        ((1 - α) •
          ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin d))).hilbertSchmidtNorm ^ 2 -
        2 * (1 - α) * (2 / (n : ℝ)) * LinearMap.trace ℝ _ (A.comp A.adjoint).toLinearMap) := by
  let eE := stdOrthonormalBasis ℝ (Matrix.SymmFrobenius (Fin d))
  let S := (2 / (n : ℝ)) • A.adjoint.comp A
  let T := (1 - α) • ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin d))
  have hP : inexactPerturbOp n α A = S - T := by
    ext1 U; change (2 / (n : ℝ)) • A.adjoint (A U) + (α - 1) • U =
      (2 / (n : ℝ)) • A.adjoint (A U) - (1 - α) • U; module
  have hS_sq : S.hilbertSchmidtNorm ^ 2 =
      ((2 / (n : ℝ)) • A.comp A.adjoint).hilbertSchmidtNorm ^ 2 := by
    dsimp only [S]; obtain ⟨h1, h2⟩ := sq_hilbertSchmidtNorm_comp_adjoint_trace A
    rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, ContinuousLinearMap.hilbertSchmidtNorm_smul,
      mul_pow, mul_pow, h1, h2]
  have hcross : ∑ i, inner ℝ (S (eE i)) (T (eE i)) =
      (1 - α) * (2 / (n : ℝ)) * LinearMap.trace ℝ _ (A.comp A.adjoint).toLinearMap := by
    have htrE : LinearMap.trace ℝ _ (A.adjoint.comp A).toLinearMap =
        ∑ i, inner ℝ (eE i) ((A.adjoint.comp A) (eE i)) := LinearMap.trace_eq_sum_inner _ eE
    have hcomm : LinearMap.trace ℝ _ (A.adjoint.comp A).toLinearMap =
        LinearMap.trace ℝ _ (A.comp A.adjoint).toLinearMap :=
      (LinearMap.trace_comp_comm' A.adjoint.toLinearMap A.toLinearMap).symm
    have hsum : ∑ i, inner ℝ (S (eE i)) (T (eE i)) =
        (1 - α) * (2 / (n : ℝ)) * ∑ i, inner ℝ (eE i) ((A.adjoint.comp A) (eE i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change inner ℝ ((2 / (n : ℝ)) • (A.adjoint.comp A) (eE i)) ((1 - α) • eE i) = _
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm _ (eE i)]; ring
    rw [hsum, ← htrE, hcomm]
  have hsq : (inexactPerturbOp n α A).hilbertSchmidtNorm ^ 2 =
      ((2 / (n : ℝ)) • A.comp A.adjoint).hilbertSchmidtNorm ^ 2 + T.hilbertSchmidtNorm ^ 2 -
        2 * (1 - α) * (2 / (n : ℝ)) * LinearMap.trace ℝ _ (A.comp A.adjoint).toLinearMap := by
    have hpt : ∀ i, ‖(S - T) (eE i)‖ ^ 2 =
        ‖S (eE i)‖ ^ 2 + ‖T (eE i)‖ ^ 2 - 2 * inner ℝ (S (eE i)) (T (eE i)) := fun i ↦ by
      change ‖S (eE i) - T (eE i)‖ ^ 2 = _; rw [norm_sub_sq_real]; ring
    rw [hP, sq_hilbertSchmidtNorm_eq_sum_norm_sq (S - T) eE]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← sq_hilbertSchmidtNorm_eq_sum_norm_sq S eE, ← sq_hilbertSchmidtNorm_eq_sum_norm_sq T eE,
      hS_sq, hcross]; ring
  rw [← hsq, Real.sqrt_sq (inexactPerturbOp n α A).hilbertSchmidtNorm_nonneg]

/-- **Counterexample to the literal Hilbert–Schmidt norm formula on line 440** (`d = 1`, `p = 1`,
`n = 2`, `α = 1 / 2 > 0`): `inexactPerturbOp 2 (1 / 2) A = (1 / 2) • id ≠ 0` has Hilbert–Schmidt
norm `1 / 2`, whereas the literal formula omitting the factor `2` evaluates to `√(3 / 4) ≠ 1 / 2`.
-/
theorem exists_counterexample_line_440_hs_norm :
    ∃ (n : ℕ) (α : ℝ) (A : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      0 < n ∧ 0 < α ∧ A ≠ 0 ∧ inexactPerturbOp n α A ≠ 0 ∧
      (inexactPerturbOp n α A).hilbertSchmidtNorm ≠
        Real.sqrt (((2 / (n : ℝ)) • A.comp A.adjoint).hilbertSchmidtNorm ^ 2 +
          ((1 - α) •
            ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 1))).hilbertSchmidtNorm ^ 2 -
          (1 - α) * (2 / (n : ℝ)) * LinearMap.trace ℝ _ (A.comp A.adjoint).toLinearMap) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set A := sdppLinearOp fun _ : Fin 1 ↦ e0
  have houter : Matrix.SymmFrobenius.outerSelf e0 = symmOne 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [e0]
  have hadj : ∀ z : EuclideanSpace ℝ (Fin 1), A.adjoint z = z.ofLp 0 • symmOne 1 := fun z ↦ by
    dsimp only [A]; rw [adjoint_sdppLinearOp_apply, Fin.sum_univ_one, houter]
  have happ : ∀ U : Matrix.SymmFrobenius (Fin 1), (A U).ofLp 0 = U.toMatrix 0 0 := fun U ↦ by
    dsimp only [A]; rw [sdppLinearOp_apply_ofLp, houter, inner_symmOne_left, Matrix.trace,
      Fin.sum_univ_one, Matrix.diag_apply]
  have hAAt : A.comp A.adjoint = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext z i; rw [Subsingleton.elim i 0, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, happ, hadj, map_smul, toMatrix_symmOne, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hAtA : A.adjoint.comp A = ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 1)) := by
    ext U i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, hadj, happ, map_smul, toMatrix_symmOne, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hAne : A ≠ 0 := fun h0 ↦ one_ne_zero <| by
    simpa only [happ, toMatrix_symmOne, Matrix.one_apply_eq] using
      (by rw [h0]; rfl : (A (symmOne 1)).ofLp 0 = 0)
  obtain ⟨hsqE, hsqF⟩ := sq_hilbertSchmidtNorm_comp_adjoint_trace A
  rw [hAtA] at hsqE; rw [hAAt, ContinuousLinearMap.id_comp] at hsqE hsqF
  have htr1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1)) LinearMap.id = 1 := by
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin, Nat.cast_one]
  have hidE : (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 1))).hilbertSchmidtNorm = 1 := by
    have hnn := (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 1))).hilbertSchmidtNorm_nonneg
    have hsq1 :
        (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 1))).hilbertSchmidtNorm ^ 2 = 1 :=
      hsqE.trans htr1
    nlinarith
  have hP : inexactPerturbOp 2 (1 / 2 : ℝ) A =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin 1)) := by
    rw [inexactPerturbOp_def, hAtA]; ext1 U
    change (2 / ((2 : ℕ) : ℝ)) • U + ((1 / 2 : ℝ) - 1) • U = (1 / 2 : ℝ) • U
    rw [← add_smul]; norm_num
  have hPne : inexactPerturbOp 2 (1 / 2 : ℝ) A ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun T : Matrix.SymmFrobenius (Fin 1) →L[ℝ] Matrix.SymmFrobenius (Fin 1) ↦
      (T (symmOne 1)).toMatrix 0 0) h0
    rw [hP] at h
    simp [toMatrix_symmOne] at h
  refine ⟨2, 1 / 2, A, by norm_num, by norm_num, hAne, hPne, ?_⟩
  rw [hP, hAAt, ContinuousLinearMap.hilbertSchmidtNorm_smul,
    ContinuousLinearMap.hilbertSchmidtNorm_smul, ContinuousLinearMap.hilbertSchmidtNorm_smul,
    hidE, mul_pow, hsqF]
  change |(1 / 2 : ℝ)| * 1 ≠ Real.sqrt (|(2 / ((2 : ℕ) : ℝ))| ^ 2 *
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1)) LinearMap.id +
    (|(1 - (1 / 2 : ℝ))| * 1) ^ 2 -
    (1 - (1 / 2 : ℝ)) * (2 / ((2 : ℕ) : ℝ)) *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 1)) LinearMap.id)
  rw [htr1]
  intro heq
  have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq
end ReliableInexactTheory

/-! ### 5. PDCAe Extrapolated Subproblem

In `manuscript.tex:859–862` (``), line 859 prints the feasible cone as
$\mathcal{S}_+^n$ (instead of $\mathcal{S}_+^d$), omits the adjoint `*` on the outer $\mathcal{A}$
in $\langle \frac{2}{n}\mathcal{A}^*(\mathcal{A}(\tilde{U}^k) - b), U \rangle$, and prints an
unsquared proximal term $\frac{L}{2}\lVert U - \tilde{U}^k \rVert_F$ (instead of
$\frac{L}{2}\lVert U - \tilde{U}^k \rVert_F^2$). Line 862 gives the exact closed-form PSD
projection minimizer of the squared proximal objective `pdcaeSubprobObj`
(`isMinOn_pdcaeSubprobObj_psdCone_iff`), whereas `exists_counterexample_eq_72_unsquared` shows
that this closed-form candidate fails to minimize the literal unsquared objective on
`ProperCone.psdCone (Fin 1)`. -/
section PDCAeSubproblem
variable {d p : ℕ}
/-- Majorized quadratic subproblem objective
$\langle \frac{2}{n}\mathcal{A}^*(\mathcal{A}(\tilde{U}) - b), U \rangle + c\langle U, I \rangle -
\langle U, W \rangle + \frac{L}{2}\lVert U - \tilde{U} \rVert_F^2$ of PDCAe. -/
noncomputable def pdcaeSubprobObj (n : ℕ) (c L : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (W Utilde U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  inner ℝ ((2 / (n : ℝ)) • A.adjoint (A Utilde - b)) U +
    c * inner ℝ U (symmOne d) - inner ℝ U W + (L / 2) * ‖U - Utilde‖ ^ 2
/-- Definitional formula for `Papers.arxiv_2105_12389.pdcaeSubprobObj`. -/
theorem pdcaeSubprobObj_def (n : ℕ) (c L : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (W Utilde U : Matrix.SymmFrobenius (Fin d)) :
    pdcaeSubprobObj n c L A b W Utilde U = inner ℝ ((2 / (n : ℝ)) • A.adjoint (A Utilde - b)) U +
      c * inner ℝ U (symmOne d) - inner ℝ U W + (L / 2) * ‖U - Utilde‖ ^ 2 := by rfl
/-- **Closed-form solution of the PDCAe subproblem** (`0 < L`) on `ProperCone.psdCone (Fin d)`. -/
theorem isMinOn_pdcaeSubprobObj_psdCone_iff {n : ℕ} {c L : ℝ} (hL : 0 < L)
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)} {W Utilde U : Matrix.SymmFrobenius (Fin d)} :
    (U ∈ ProperCone.psdCone (Fin d) ∧
        IsMinOn (pdcaeSubprobObj n c L A b W Utilde) (ProperCone.psdCone (Fin d)) U) ↔
      U = L⁻¹ • (ProperCone.psdCone (Fin d)).proj
        (L • Utilde + W - c • symmOne d - (2 / (n : ℝ)) • A.adjoint (A Utilde - b)) := by
  set Z := L • Utilde + W - c • symmOne d - (2 / (n : ℝ)) • A.adjoint (A Utilde - b)
  set G := (2 / (n : ℝ)) • A.adjoint (A Utilde - b) + c • symmOne d - W; set X := L⁻¹ • Z
  have hX : X = Utilde - L⁻¹ • G := by
    dsimp only [X, Z, G]; rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hL.ne']; module
  have hfun : pdcaeSubprobObj n c L A b W Utilde =
      fun V ↦ (inner ℝ G Utilde - (1 / (2 * L)) * ‖G‖ ^ 2) + (L / 2) * ‖X - V‖ ^ 2 := by
    ext V; have hnsq : ‖X - V‖ ^ 2 =
        ‖V - Utilde‖ ^ 2 + 2 * L⁻¹ * inner ℝ G (V - Utilde) + L⁻¹ ^ 2 * ‖G‖ ^ 2 := by
      rw [show X - V = -((V - Utilde) + L⁻¹ • G) by rw [hX]; abel, norm_neg, norm_add_sq_real,
        inner_smul_right, real_inner_comm (V - Utilde) G, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]; ring
    have hGV : inner ℝ G V = inner ℝ ((2 / (n : ℝ)) • A.adjoint (A Utilde - b)) V +
        c * inner ℝ V (symmOne d) - inner ℝ V W := by
      simp only [G, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm (symmOne d) V, real_inner_comm W V]
    rw [pdcaeSubprobObj_def, hnsq, inner_sub_right, hGV]; field_simp [hL.ne']; ring
  rw [hfun, ← ProperCone.proj_smul_of_nonneg (inv_nonneg.mpr hL.le) Z]
  exact mem_and_isMinOn_add_mul_norm_sub_sq_iff (ProperCone.psdCone (Fin d)) (half_pos hL) X U
/-- Unique solvability of the PDCAe subproblem on `ProperCone.psdCone (Fin d)` for `0 < L`. -/
theorem existsUnique_isMinOn_pdcaeSubprobObj_psdCone (n : ℕ) (c : ℝ) {L : ℝ} (hL : 0 < L)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (W Utilde : Matrix.SymmFrobenius (Fin d)) :
    ∃! U : Matrix.SymmFrobenius (Fin d), U ∈ ProperCone.psdCone (Fin d) ∧
      IsMinOn (pdcaeSubprobObj n c L A b W Utilde) (ProperCone.psdCone (Fin d)) U := by
  simp_rw [isMinOn_pdcaeSubprobObj_psdCone_iff hL]; exact existsUnique_eq

/-- **Counterexample to the literal unsquared proximal objective in ``**
(`manuscript.tex:859–862`, `d = 1`, `p = 1`, `n = 1`, `c = 1`, `L = 1`, `A = 0`, `b = 0`,
`Utilde = 0`, `W = 2 • symmOne 1`): the closed-form candidate `Ustar = symmOne 1` from line 862
attains `-1 / 2`, whereas `2 • symmOne 1 ∈ ProperCone.psdCone (Fin 1)` attains `-1 < -1 / 2`. -/
theorem exists_counterexample_eq_72_unsquared :
    ∃ (n : ℕ) (c L : ℝ)
      (A : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1)) (W Utilde : Matrix.SymmFrobenius (Fin 1)),
      0 < n ∧ 0 < c ∧ 0 < L ∧
      let Ustar := L⁻¹ • (ProperCone.psdCone (Fin 1)).proj
        (L • Utilde + W - c • symmOne 1 - (2 / (n : ℝ)) • A.adjoint (A Utilde - b))
      ¬ IsMinOn (fun U : Matrix.SymmFrobenius (Fin 1) ↦
          inner ℝ ((2 / (n : ℝ)) • A.adjoint (A Utilde - b)) U +
            c * inner ℝ U (symmOne 1) - inner ℝ U W + (L / 2) * ‖U - Utilde‖)
        (ProperCone.psdCone (Fin 1)) Ustar := by
  refine ⟨1, 1, 1, 0, 0, (2 : ℝ) • symmOne 1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  have hI_mem : symmOne 1 ∈ ProperCone.psdCone (Fin 1) := by
    rw [ProperCone.mem_psdCone_iff, toMatrix_symmOne]
    exact Matrix.PosSemidef.one
  have hI_in : inner ℝ (symmOne 1) (symmOne 1) = 1 := by
    rw [inner_symmOne_left, toMatrix_symmOne, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
  have hI_norm : ‖symmOne 1‖ = 1 := by
    have hsq : ‖symmOne 1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hI_in]
    nlinarith [norm_nonneg (symmOne 1)]
  have hproj : (ProperCone.psdCone (Fin 1)).proj (symmOne 1) = symmOne 1 := by
    symm
    rw [ProperCone.eq_proj_iff, sub_self, inner_zero_left]
    exact ⟨hI_mem, rfl, (ProperCone.psdCone (Fin 1)).polar.zero_mem⟩
  have hUstar : (1 : ℝ)⁻¹ • (ProperCone.psdCone (Fin 1)).proj
      ((1 : ℝ) • (0 : Matrix.SymmFrobenius (Fin 1)) + (2 : ℝ) • symmOne 1 -
        (1 : ℝ) • symmOne 1 -
        (2 / ((1 : ℕ) : ℝ)) •
          (0 : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)).adjoint
            ((0 : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 - 0)) =
      symmOne 1 := by
    have harg : (1 : ℝ) • (0 : Matrix.SymmFrobenius (Fin 1)) + (2 : ℝ) • symmOne 1 -
        (1 : ℝ) • symmOne 1 -
        (2 / ((1 : ℕ) : ℝ)) •
          (0 : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)).adjoint
            ((0 : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 - 0) =
        symmOne 1 := by
      simp only [smul_zero, zero_add, sub_zero, map_zero]
      rw [← sub_smul]; norm_num
    rw [harg, hproj]; norm_num
  rw [hUstar]
  intro hmin
  have hle := isMinOn_iff.mp hmin ((2 : ℝ) • symmOne 1)
    ((ProperCone.psdCone (Fin 1)).smul_mem hI_mem (by norm_num))
  simp only [sub_zero, map_zero, smul_zero, inner_zero_left, zero_add, one_mul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, hI_in, norm_smul, hI_norm] at hle
  norm_num at hle
end PDCAeSubproblem

end Papers.arxiv_2105_12389
