module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2111_08923.RiccatiIdentities

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Semidefinite Stein Criteria and DARE Hessian Positivity

Section 2.2 of Chiang and Fan (`arXiv:2111.08923v1`) under standard Lean axioms:

- Lemma 2.3: `lem2p2`, `lem2p2_i`, `lem2p2_ii` (repaired universal quantifier
  over `spectrum ℂ B`), and `lem2p2_ii_existential_counterexample`.
- Theorem 2.4 and Remark 2.5: positive definiteness of
  `R + Bᴴ * X * B` and nonsingularity of `1 + dareG B R * X` for every `X ∈ dareSuperSet A B R H`.
- Lemma 2.6: `lem2p5` (generalized-eigenspace condition) and `lem2p5_eigenspace`
  (ordinary-eigenspace refinement used in Theorem 3.3).
- Lemma 2.7: `lem2p6_i`, `lem2p6_ii`, and PBH row-block rank equivalences
  `ker_sub_smul_inf_ker_eq_bot_iff_rank_fromRows`.

## Main declarations

- `Papers.arxiv_2111_08923.lem2p2`, `Papers.arxiv_2111_08923.lem2p2_i`,
  `Papers.arxiv_2111_08923.lem2p2_ii`,
  `Papers.arxiv_2111_08923.lem2p2_ii_existential_counterexample`.
- `Papers.arxiv_2111_08923.thm2p3`, `Papers.arxiv_2111_08923.rem2p4`.
- `Papers.arxiv_2111_08923.lem2p5`, `Papers.arxiv_2111_08923.lem2p5_eigenspace`.
- `Papers.arxiv_2111_08923.ker_sub_smul_inf_ker_eq_bot_iff_rank_fromRows`,
  `Papers.arxiv_2111_08923.lem2p6_i`, `Papers.arxiv_2111_08923.lem2p6_ii`,
  `Papers.arxiv_2111_08923.lem2p6_i_rank`, `Papers.arxiv_2111_08923.lem2p6_ii_rank`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- `\label{lem2p2}` (`L360–374`): Lemma 2.3.
- `\label{thm2p3}`, `\label{rem2p4}` (`L378–408`): Theorem 2.4 and Remark 2.5.
- `\label{lem2p5}`, `\label{ass}` (`L412–454`): Lemma 2.6.
- `\label{lem2p6}` (`L459–502`): Lemma 2.7.

## Formalization notes

In Lemma 2.3(ii) (`\label{lem2p2}`, `L367`), `for some λ ∈ σ(B)` is repaired to quantify over all
`λ ∈ σ(B)` (`lem2p2_ii_existential_counterexample`; see `Papers/arxiv_2111_08923/README.md`).
-/

public section

open Filter Set
open scoped Topology Matrix ComplexOrder

namespace Papers.arxiv_2111_08923

section SteinCriteria

variable {n m : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **Lemma 2.3**: if `X₀ ≥ 0` satisfies `hermitianSteinMap B X₀ ≥ Q ≥ 0` and
`ker Q ⊆ ker (B - A)`, then `spectralRadiusReal B ≤ max 1 (spectralRadiusReal A)`. -/
theorem lem2p2 {A B X₀ Q : Matrix n n ℂ} (hX₀ : X₀.PosSemidef) (hQ : Q.PosSemidef)
    (hstein : (Matrix.hermitianSteinMap B X₀ - Q).PosSemidef)
    (hker : ∀ v : n → ℂ, Q *ᵥ v = 0 → (B - A) *ᵥ v = 0) :
    spectralRadiusReal B ≤ max 1 (spectralRadiusReal A) := by
  classical
  by_cases hne : Nonempty n
  · rw [spectralRadiusReal_le_iff]
    intro lam hlam
    rcases Matrix.forall_mem_spectrum_norm_le_of_posSemidef_hermitianSteinMap_sub
        hX₀ hstein hQ hker lam hlam with h1 | ⟨μ, hμ, hle⟩
    · exact h1.trans (le_max_left 1 _)
    · exact (hle.trans (norm_le_spectralRadiusReal hμ)).trans (le_max_right 1 _)
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have hB0 : B = 0 := Subsingleton.elim B 0
    rw [hB0, spectralRadiusReal_zero]
    exact le_max_of_le_left zero_le_one

omit [DecidableEq n] in
/-- **Lemma 2.3(i)**: under the hypotheses of Lemma 2.3,
`spectralRadiusReal A ≤ 1` implies `spectralRadiusReal B ≤ 1`. -/
theorem lem2p2_i {A B X₀ Q : Matrix n n ℂ} (hX₀ : X₀.PosSemidef) (hQ : Q.PosSemidef)
    (hstein : (Matrix.hermitianSteinMap B X₀ - Q).PosSemidef)
    (hker : ∀ v : n → ℂ, Q *ᵥ v = 0 → (B - A) *ᵥ v = 0)
    (hA : spectralRadiusReal A ≤ 1) :
    spectralRadiusReal B ≤ 1 :=
  (lem2p2 hX₀ hQ hstein hker).trans (max_le le_rfl hA)

/-- **Lemma 2.3(ii)** (`\label{lem2p2}`, repaired universal quantification over `σ(B)`): under the
hypotheses of Lemma 2.3 on a nonempty index type, if `spectralRadiusReal A < 1` or
`ker Q.mulVecLin` is disjoint from `maxGenEigenspace B.mulVecLin lam` for every
`lam ∈ spectrum ℂ B`, then `spectralRadiusReal B < 1`. -/
theorem lem2p2_ii [Nonempty n] {A B X₀ Q : Matrix n n ℂ} (hX₀ : X₀.PosSemidef)
    (hQ : Q.PosSemidef) (hstein : (Matrix.hermitianSteinMap B X₀ - Q).PosSemidef)
    (hker : ∀ v : n → ℂ, Q *ᵥ v = 0 → (B - A) *ᵥ v = 0)
    (h : spectralRadiusReal A < 1 ∨
      ∀ lam ∈ spectrum ℂ B,
        Disjoint (LinearMap.ker Q.mulVecLin) (Module.End.maxGenEigenspace B.mulVecLin lam)) :
    spectralRadiusReal B < 1 := by
  rw [spectralRadiusReal_lt_one_iff_isComplexSchurStable]
  exact Matrix.isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_of_disjoint
    hX₀ hstein hQ hker (h.imp_left spectralRadiusReal_lt_one_iff_isComplexSchurStable.mp)

/-- Counterexample to the existential quantifier wording `"for some λ ∈ σ(B)"` in Lemma 2.3(ii)
(`MaxSolDARE_1022_arxiv.tex` line 367): `A = B = diagonal ![0, 1]` and `Q = X₀ = diagonal ![1, 0]`
satisfy `X₀ ≥ 0`, `Q ≥ 0`, `S_B(X₀) = Q ≥ Q`, `ker Q ⊆ ker (B - A)`, and `0 ∈ σ(B)` with
`ker Q ∩ E₀(B) = {0}`, yet `spectralRadiusReal B = 1` is not strictly less than `1`. -/
theorem lem2p2_ii_existential_counterexample :
    ∃ A B X₀ Q : Matrix (Fin 2) (Fin 2) ℂ,
      X₀.PosSemidef ∧ Q.PosSemidef ∧
      (Matrix.hermitianSteinMap B X₀ - Q).PosSemidef ∧
      (∀ v : Fin 2 → ℂ, Q *ᵥ v = 0 → (B - A) *ᵥ v = 0) ∧
      (∃ lam ∈ spectrum ℂ B,
        Disjoint (LinearMap.ker Q.mulVecLin) (Module.End.maxGenEigenspace B.mulVecLin lam)) ∧
      ¬ spectralRadiusReal B < 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  have hQ_psd : Q.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> simp
  have hstein_eq : Matrix.hermitianSteinMap B Q - Q = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Q, Matrix.hermitianSteinMap_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_conjTranspose]
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ B := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
    ext i; fin_cases i <;> simp [B, Matrix.mulVec_diagonal]
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ B := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![0, 1], fun h ↦ one_ne_zero (congrFun h 1), ?_⟩
    ext i; fin_cases i <;> simp [B, Matrix.mulVec_diagonal]
  have hdisj : Disjoint (LinearMap.ker Q.mulVecLin)
      (Module.End.maxGenEigenspace B.mulVecLin 0) := by
    rw [disjoint_iff_inf_le]
    rintro v ⟨hQv, hBv⟩
    have hv0 : v 0 = 0 := by
      have h := congrFun (show Q *ᵥ v = 0 from hQv) 0
      simpa [Q, Matrix.mulVec_diagonal] using h
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace B.mulVecLin 0 v).mp hBv
    have hpow : ∀ r : ℕ, (((B.mulVecLin - (0 : ℂ) • 1) ^ r) v) 1 = v 1 := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih =>
        have happ : (((B.mulVecLin - (0 : ℂ) • 1) ^ (r + 1)) v) 1 =
            (B *ᵥ (((B.mulVecLin - (0 : ℂ) • 1) ^ r) v)) 1 := by
          rw [pow_succ']; simp
        rw [happ, Matrix.mulVec_diagonal]
        simpa [B] using ih
    have hv1 : v 1 = 0 := by
      have h1 := hpow k
      rw [hk] at h1
      exact h1.symm
    ext i; fin_cases i <;> assumption
  refine ⟨B, B, Q, Q, hQ_psd, hQ_psd, hstein_eq ▸ Matrix.PosSemidef.zero,
    fun _ _ ↦ by simp, ⟨0, h0_mem, hdisj⟩, ?_⟩
  intro hlt
  have hle := norm_le_spectralRadiusReal h1_mem
  rw [norm_one] at hle
  linarith

private lemma exists_unit_circle_notMem_spectrum (M : Matrix n n ℂ) :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ lam ∉ spectrum ℂ M := by
  let f : ℝ → ℂ := fun t ↦ ((t : ℂ) + Complex.I) / ((t : ℂ) - Complex.I)
  have hdenom_ne : ∀ t : ℝ, (t : ℂ) - Complex.I ≠ 0 := fun t h ↦ by
    have him := congr_arg Complex.im h
    simp at him
  have hf_norm : ∀ t : ℝ, ‖f t‖ = 1 := fun t ↦ by
    dsimp [f]
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hdenom_ne t))]
    have hconj : star ((t : ℂ) - Complex.I) = (t : ℂ) + Complex.I :=
      Complex.ext (by simp) (by simp)
    rw [← hconj, norm_star]
  have hf_inj : Function.Injective f := fun t₁ t₂ heq ↦ by
    dsimp [f] at heq
    rw [div_eq_div_iff (hdenom_ne t₁) (hdenom_ne t₂)] at heq
    have hlin : ((t₁ : ℂ) - (t₂ : ℂ)) * (-2 * Complex.I) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hlin with hsub | h2i
    · exact Complex.ofReal_injective (sub_eq_zero.mp hsub)
    · exfalso
      have := congr_arg Complex.im h2i
      norm_num at this
  have hpre_fin : (f ⁻¹' spectrum ℂ M).Finite := (finite_spectrum M).preimage hf_inj.injOn
  obtain ⟨t, ht⟩ := hpre_fin.exists_notMem
  exact ⟨f t, hf_norm t, ht⟩

/-- **Theorem 2.4**: for every `X ∈ dareSuperSet A B R H` (under `R > 0` and
`H ≥ 0`), `R + Bᴴ * X * B` is positive definite and `darePairK A B R Xhat X` is positive
semidefinite for every `Xhat : Matrix n n ℂ`. -/
theorem thm2p3 [Fintype m] [DecidableEq m] {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H X : Matrix n n ℂ} (hR : R.PosDef) (hH : H.PosSemidef)
    (hX : X ∈ dareSuperSet A B R H) :
    (R + Bᴴ * X * B).PosDef ∧ ∀ Xhat : Matrix n n ℂ, (darePairK A B R Xhat X).PosSemidef := by
  obtain ⟨hX_dom, hX_super⟩ := mem_dareSuperSet_iff.mp hX
  obtain ⟨hX_her, hS_unit⟩ := inDareDom_iff.mp hX_dom
  let S : Matrix m m ℂ := R + Bᴴ * X * B
  have hS_her : S.IsHermitian :=
    hR.isHermitian.add (Matrix.isHermitian_conjTranspose_mul_mul B hX_her)
  have hS_psd : S.PosSemidef := by
    let T : Matrix n n ℂ := dareClosedLoop A B R X
    let G : Matrix n n ℂ := dareG B R
    have hquad := dareOp_sub_eq_closedLoop_quad A H hR hX_dom
    let W : Matrix n n ℂ := X - Tᴴ * (X + X * G * X) * T
    have hW_eq : W = (X - dareOp A B R H X) + H := by
      dsimp [W, T, G]; rw [← hquad]; abel
    have hW_psd : W.PosSemidef := hW_eq ▸ hX_super.add hH
    obtain ⟨lam, hlam_norm, hlam_not⟩ := exists_unit_circle_notMem_spectrum T
    have hres_unit : IsUnit (lam • (1 : Matrix n n ℂ) - T) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact spectrum.notMem_iff.mp hlam_not
    let M : Matrix n n ℂ := lam • (1 : Matrix n n ℂ) - T
    have hM_inv : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hres_unit)
    have hstar_lam : star lam * lam = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]
      norm_num
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS_her fun x₁ ↦ ?_
    let x₂ : n → ℂ := M⁻¹ *ᵥ (B *ᵥ x₁)
    have hBT : B *ᵥ x₁ + T *ᵥ x₂ = lam • x₂ := by
      have hMx₂ : M *ᵥ x₂ = B *ᵥ x₁ := by
        dsimp [x₂]; rw [Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
      have hexp : lam • x₂ - T *ᵥ x₂ = B *ᵥ x₁ := by
        simpa [M, Matrix.sub_mulVec, Matrix.smul_mulVec] using hMx₂
      exact (eq_add_of_sub_eq hexp).symm
    let y : n → ℂ := X *ᵥ (T *ᵥ x₂)
    let z : m → ℂ := R *ᵥ x₁ - Bᴴ *ᵥ y
    have hz_nn : 0 ≤ (star z ⬝ᵥ (R⁻¹ *ᵥ z)).re := hR.inv.posSemidef.re_dotProduct_nonneg z
    have hw_nn : 0 ≤ (star x₂ ⬝ᵥ (W *ᵥ x₂)).re := hW_psd.re_dotProduct_nonneg x₂
    have hR_left : R⁻¹ * R = 1 :=
      Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
    have hR_right : R * R⁻¹ = 1 :=
      Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
    have hz_exp : star z ⬝ᵥ (R⁻¹ *ᵥ z) =
        star x₁ ⬝ᵥ (R *ᵥ x₁) - star x₁ ⬝ᵥ (Bᴴ *ᵥ y) - star y ⬝ᵥ (B *ᵥ x₁) +
          star x₂ ⬝ᵥ ((Tᴴ * X * G * X * T) *ᵥ x₂) := by
      have hRinv_z : R⁻¹ *ᵥ z = x₁ - R⁻¹ *ᵥ (Bᴴ *ᵥ y) := by
        dsimp [z]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hR_left, Matrix.one_mulVec]
      have h1 : star (R *ᵥ x₁) ⬝ᵥ x₁ = star x₁ ⬝ᵥ (R *ᵥ x₁) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star x₁) Rᴴ x₁, hR.isHermitian.eq]
      have h2 : star (R *ᵥ x₁) ⬝ᵥ (R⁻¹ *ᵥ (Bᴴ *ᵥ y)) = star x₁ ⬝ᵥ (Bᴴ *ᵥ y) := by
        rw [Matrix.star_mulVec, hR.isHermitian.eq, ← Matrix.dotProduct_mulVec (star x₁) R _,
          Matrix.mulVec_mulVec, hR_right, Matrix.one_mulVec]
      have h3 : star (Bᴴ *ᵥ y) ⬝ᵥ x₁ = star y ⬝ᵥ (B *ᵥ x₁) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          ← Matrix.dotProduct_mulVec (star y) B x₁]
      have h4 : star (Bᴴ *ᵥ y) ⬝ᵥ (R⁻¹ *ᵥ (Bᴴ *ᵥ y)) =
          star x₂ ⬝ᵥ ((Tᴴ * X * G * X * T) *ᵥ x₂) := by
        dsimp [y, G]
        rw [dareG_def, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.star_mulVec, hX_her.eq, Matrix.star_mulVec]
        simp only [Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      calc star z ⬝ᵥ (R⁻¹ *ᵥ z)
          = (star (R *ᵥ x₁) - star (Bᴴ *ᵥ y)) ⬝ᵥ (x₁ - R⁻¹ *ᵥ (Bᴴ *ᵥ y)) := by
              rw [hRinv_z]; dsimp [z]; rw [star_sub]
        _ = star x₁ ⬝ᵥ (R *ᵥ x₁) - star x₁ ⬝ᵥ (Bᴴ *ᵥ y) - star y ⬝ᵥ (B *ᵥ x₁) +
              star x₂ ⬝ᵥ ((Tᴴ * X * G * X * T) *ᵥ x₂) := by
              simp only [sub_dotProduct, dotProduct_sub, h1, h2, h3, h4]; ring
    have hw_exp : star x₂ ⬝ᵥ (W *ᵥ x₂) =
        star x₂ ⬝ᵥ (X *ᵥ x₂) - star (T *ᵥ x₂) ⬝ᵥ y -
          star x₂ ⬝ᵥ ((Tᴴ * X * G * X * T) *ᵥ x₂) := by
      dsimp [W, y]
      have hTX : star x₂ ⬝ᵥ ((Tᴴ * X * T) *ᵥ x₂) = star (T *ᵥ x₂) ⬝ᵥ (X *ᵥ (T *ᵥ x₂)) := by
        calc star x₂ ⬝ᵥ ((Tᴴ * X * T) *ᵥ x₂)
            = star x₂ ⬝ᵥ (Tᴴ *ᵥ (X *ᵥ (T *ᵥ x₂))) := by
                rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (star x₂ ᵥ* Tᴴ) ⬝ᵥ (X *ᵥ (T *ᵥ x₂)) := Matrix.dotProduct_mulVec _ _ _
          _ = star (T *ᵥ x₂) ⬝ᵥ (X *ᵥ (T *ᵥ x₂)) := by rw [← Matrix.star_mulVec T x₂]
      have hsplit : Tᴴ * (X + X * G * X) * T = Tᴴ * X * T + Tᴴ * X * G * X * T := by
        rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      rw [hsplit, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, hTX]
      ring
    have hsum_eq :
        star z ⬝ᵥ (R⁻¹ *ᵥ z) + star x₂ ⬝ᵥ (W *ᵥ x₂) = star x₁ ⬝ᵥ (S *ᵥ x₁) := by
      have hlam_quad : star (B *ᵥ x₁ + T *ᵥ x₂) ⬝ᵥ (X *ᵥ (B *ᵥ x₁ + T *ᵥ x₂)) =
          star x₂ ⬝ᵥ (X *ᵥ x₂) := by
        rw [hBT, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, hstar_lam, one_mul]
      have hBT_exp : star (B *ᵥ x₁ + T *ᵥ x₂) ⬝ᵥ (X *ᵥ (B *ᵥ x₁ + T *ᵥ x₂)) =
          star x₁ ⬝ᵥ ((Bᴴ * X * B) *ᵥ x₁) + star x₁ ⬝ᵥ (Bᴴ *ᵥ y) +
            star y ⬝ᵥ (B *ᵥ x₁) + star (T *ᵥ x₂) ⬝ᵥ y := by
        dsimp [y]
        have hc1 : star (B *ᵥ x₁) ⬝ᵥ (X *ᵥ (B *ᵥ x₁)) =
            star x₁ ⬝ᵥ ((Bᴴ * X * B) *ᵥ x₁) := by
          calc star (B *ᵥ x₁) ⬝ᵥ (X *ᵥ (B *ᵥ x₁))
              = (star x₁ ᵥ* Bᴴ) ⬝ᵥ (X *ᵥ (B *ᵥ x₁)) := by rw [Matrix.star_mulVec]
            _ = star x₁ ⬝ᵥ (Bᴴ *ᵥ (X *ᵥ (B *ᵥ x₁))) := (Matrix.dotProduct_mulVec _ _ _).symm
            _ = star x₁ ⬝ᵥ ((Bᴴ * X * B) *ᵥ x₁) := by
                  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        have hc2 : star (B *ᵥ x₁) ⬝ᵥ (X *ᵥ (T *ᵥ x₂)) =
            star x₁ ⬝ᵥ (Bᴴ *ᵥ (X *ᵥ (T *ᵥ x₂))) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star x₁) Bᴴ _]
        have hc3 : star (T *ᵥ x₂) ⬝ᵥ (X *ᵥ (B *ᵥ x₁)) =
            star (X *ᵥ (T *ᵥ x₂)) ⬝ᵥ (B *ᵥ x₁) := by
          calc star (T *ᵥ x₂) ⬝ᵥ (X *ᵥ (B *ᵥ x₁))
              = (star (T *ᵥ x₂) ᵥ* X) ⬝ᵥ (B *ᵥ x₁) := Matrix.dotProduct_mulVec _ _ _
            _ = (star (T *ᵥ x₂) ᵥ* Xᴴ) ⬝ᵥ (B *ᵥ x₁) := by rw [hX_her.eq]
            _ = star (X *ᵥ (T *ᵥ x₂)) ⬝ᵥ (B *ᵥ x₁) := by
                  rw [← Matrix.star_mulVec X (T *ᵥ x₂)]
        rw [Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hc1, hc2, hc3]
        ring
      have hS_app : star x₁ ⬝ᵥ (S *ᵥ x₁) =
          star x₁ ⬝ᵥ (R *ᵥ x₁) + star x₁ ⬝ᵥ ((Bᴴ * X * B) *ᵥ x₁) := by
        dsimp [S]; rw [Matrix.add_mulVec, dotProduct_add]
      rw [hz_exp, hw_exp, hS_app]
      linear_combination hBT_exp - hlam_quad
    have hre_nn : 0 ≤ (star x₁ ⬝ᵥ (S *ᵥ x₁)).re := by
      have hre := congr_arg Complex.re hsum_eq
      rw [Complex.add_re] at hre
      linarith
    have him_zero : (star x₁ ⬝ᵥ (S *ᵥ x₁)).im = 0 := by
      have hself : star (star x₁ ⬝ᵥ (S *ᵥ x₁)) = star x₁ ⬝ᵥ (S *ᵥ x₁) := by
        conv_lhs =>
          rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec,
            ← Matrix.dotProduct_mulVec (star x₁) Sᴴ x₁, hS_her.eq]
      exact Complex.conj_eq_iff_im.mp hself
    exact Complex.nonneg_iff.mpr ⟨hre_nn, him_zero.symm⟩
  have hS_pd : S.PosDef := by
    rw [hS_psd.posDef_iff_mulVec_injective]
    intro u₁ u₂ heq
    have hS_left : S⁻¹ * S = 1 :=
      Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
    calc u₁ = (S⁻¹ * S) *ᵥ u₁ := by rw [hS_left, Matrix.one_mulVec]
      _ = S⁻¹ *ᵥ (S *ᵥ u₁) := (Matrix.mulVec_mulVec u₁ S⁻¹ S).symm
      _ = S⁻¹ *ᵥ (S *ᵥ u₂) := by rw [heq]
      _ = (S⁻¹ * S) *ᵥ u₂ := Matrix.mulVec_mulVec u₂ S⁻¹ S
      _ = u₂ := by rw [hS_left, Matrix.one_mulVec]
  exact ⟨hS_pd, fun Xhat ↦ posSemidef_darePairK A B Xhat hS_pd.posSemidef⟩

/-- **Remark 2.5**: for every `X ∈ dareSuperSet A B R H` (under `R > 0`), both
`1 + R⁻¹ * Bᴴ * X * B` and `1 + dareG B R * X` are nonsingular. -/
theorem rem2p4 [Fintype m] [DecidableEq m] {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {R : Matrix m m ℂ} {H X : Matrix n n ℂ} (hR : R.PosDef) (hX : X ∈ dareSuperSet A B R H) :
    IsUnit (1 + R⁻¹ * Bᴴ * X * B) ∧ IsUnit (1 + dareG B R * X) := by
  have hunit : IsUnit (R + Bᴴ * X * B) := (inDareDom_iff.mp (mem_dareSuperSet_iff.mp hX).1).2
  exact ⟨(isUnit_add_conj_iff_isUnit_one_add_inv_mul hR.isUnit).mp hunit,
    (isUnit_add_conj_iff_isUnit_one_add_dareG_mul hR.isUnit).mp hunit⟩

/-- **Lemma 2.6**: if `spectralRadiusReal A ≤ 1`, `Q₁ ≥ 0`, `X₀` is Hermitian,
`hermitianSteinMap A X₀ ≥ (X₀ * A)ᴴ * Q₁ * (X₀ * A)`, and `E_{star lam}(Aᴴ) ∩ ker Q₁ = ⊥` for all
unit-circle eigenvalues `lam ∈ spectrum ℂ A`, then `X₀` is positive semidefinite. -/
theorem lem2p5 {A Q₁ X₀ : Matrix n n ℂ} (hA : spectralRadiusReal A ≤ 1)
    (hQ₁ : Q₁.PosSemidef) (hX₀ : X₀.IsHermitian)
    (hstein : (Matrix.hermitianSteinMap A X₀ - (X₀ * A)ᴴ * Q₁ * (X₀ * A)).PosSemidef)
    (hunit : ∀ lam ∈ spectrum ℂ A, ‖lam‖ = 1 →
      Module.End.maxGenEigenspace Aᴴ.mulVecLin (star lam) ⊓ LinearMap.ker Q₁.mulVecLin = ⊥) :
    X₀.PosSemidef :=
  Matrix.posSemidef_of_hermitianSteinMap_ge_conj_gram
    (fun _ hlam ↦ (norm_le_spectralRadiusReal hlam).trans hA) hQ₁ hX₀ hstein hunit

private lemma sub_smul_end_pow_mulVec (A : Matrix n n ℂ) (lam : ℂ) (k : ℕ) (w : n → ℂ) :
    (((A.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) ^ k) w) = ((A - lam • 1) ^ k) *ᵥ w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have happ : (((A.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) ^ (k + 1)) w) =
        (A.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ)))
          (((A.mulVecLin - lam • (1 : Module.End ℂ (n → ℂ))) ^ k) w) := by rw [pow_succ']; rfl
    rw [happ, ih, pow_succ', Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rfl

private lemma mem_spectrum_of_maxGenEigenspace_ne_zero {A : Matrix n n ℂ} {lam : ℂ} {w : n → ℂ}
    (hw : w ∈ Module.End.maxGenEigenspace A.mulVecLin lam) (hw0 : w ≠ 0) :
    lam ∈ spectrum ℂ A := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A.mulVecLin lam w).mp hw
  have hMw : ((A - lam • 1) ^ k) *ᵥ w = 0 := (sub_smul_end_pow_mulVec A lam k w).symm.trans hk
  by_contra hnot
  rw [spectrum.mem_iff, not_not] at hnot
  have hunit_sub : IsUnit (A - lam • 1) := by
    rw [show A - lam • 1 = -(algebraMap ℂ (Matrix n n ℂ) lam - A) by
      rw [Algebra.algebraMap_eq_smul_one]; abel]
    exact hnot.neg
  obtain ⟨u, hu⟩ := hunit_sub.pow k
  have hinv : (↑u⁻¹ : Matrix n n ℂ) * ((A - lam • 1) ^ k) = 1 := hu ▸ Units.inv_mul u
  exact hw0 (by
    calc w = ((↑u⁻¹ : Matrix n n ℂ) * ((A - lam • 1) ^ k)) *ᵥ w := by rw [hinv, Matrix.one_mulVec]
      _ = (↑u⁻¹ : Matrix n n ℂ) *ᵥ (((A - lam • 1) ^ k) *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMw, Matrix.mulVec_zero])

/-- Ordinary-eigenspace refinement of Lemma 2.6: the unit-circle hypothesis only
needs `ker (Aᴴ - star lam • 1) ∩ ker Q₁ = ⊥` (rather than the full generalized eigenspace), as
used in the uniqueness proof of Theorem 3.3. -/
theorem lem2p5_eigenspace {A Q₁ X₀ : Matrix n n ℂ} (hA : spectralRadiusReal A ≤ 1)
    (hQ₁ : Q₁.PosSemidef) (hX₀ : X₀.IsHermitian)
    (hstein : (Matrix.hermitianSteinMap A X₀ - (X₀ * A)ᴴ * Q₁ * (X₀ * A)).PosSemidef)
    (hunit : ∀ lam ∈ spectrum ℂ A, ‖lam‖ = 1 →
      LinearMap.ker (Aᴴ - star lam • 1).mulVecLin ⊓ LinearMap.ker Q₁.mulVecLin = ⊥) :
    X₀.PosSemidef := by
  have hspec : ∀ lam ∈ spectrum ℂ A, ‖lam‖ ≤ 1 :=
    fun _ hlam ↦ (norm_le_spectralRadiusReal hlam).trans hA
  have hmulVec_zero_of_psd : ∀ {M : Matrix n n ℂ} {v : n → ℂ},
      M.PosSemidef → (star v ⬝ᵥ (M *ᵥ v)).re = 0 → M *ᵥ v = 0 := by
    intro M v hM hre
    have hnn := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)
    exact hM.dotProduct_mulVec_zero_iff.mp (Complex.ext hre hnn.2.symm)
  have hstep : ∀ {lam : ℂ}, ‖lam‖ = 1 → ∀ (r : ℕ) (w : n → ℂ),
      ((A.mulVecLin - lam • 1) ^ r) w = 0 → X₀ *ᵥ w = 0 := by
    intro lam hlam_norm r
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam_norm
    have hstar_mul : star lam * lam = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm]
      norm_num
    induction r with
    | zero => intro w hw; rw [pow_zero] at hw; change w = 0 at hw; simp [hw]
    | succ r ih =>
      intro w hw
      by_cases hw0 : w = 0
      · simp [hw0]
      have hlam_spec : lam ∈ spectrum ℂ A :=
        mem_spectrum_of_maxGenEigenspace_ne_zero
          ((Module.End.mem_maxGenEigenspace A.mulVecLin lam w).mpr ⟨r + 1, hw⟩) hw0
      let u : n → ℂ := A *ᵥ w - lam • w
      have hu_gen : ((A.mulVecLin - lam • 1) ^ r) u = 0 := by
        rw [pow_succ] at hw; simpa [u, LinearMap.sub_apply] using hw
      have hXu : X₀ *ᵥ u = 0 := ih u hu_gen
      have hAw : A *ᵥ w = lam • w + u := by simp [u]
      have hXAw : (X₀ * A) *ᵥ w = lam • (X₀ *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_add, Matrix.mulVec_smul, hXu, add_zero]
      have north : star u ⬝ᵥ (X₀ *ᵥ w) = 0 := by
        rw [show star u ⬝ᵥ (X₀ *ᵥ w) = star (X₀ *ᵥ u) ⬝ᵥ w by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star u) X₀ᴴ w, hX₀.eq],
          hXu, star_zero, zero_dotProduct]
      have hquad_eq : star (A *ᵥ w) ⬝ᵥ (X₀ *ᵥ (A *ᵥ w)) = star w ⬝ᵥ (X₀ *ᵥ w) := by
        rw [hAw, Matrix.mulVec_add, Matrix.mulVec_smul, hXu, add_zero, star_add, star_smul,
          add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, north]
        simp only [smul_eq_mul, mul_zero, add_zero]
        rw [← mul_assoc, hstar_mul, one_mul]
      have hstein_quad : star w ⬝ᵥ (Matrix.hermitianSteinMap A X₀ *ᵥ w) = 0 := by
        rw [← Matrix.star_dotProduct_hermitianSteinMap_mulVec, hquad_eq, sub_self]
      let G₁ : Matrix n n ℂ := (X₀ * A)ᴴ * Q₁ * (X₀ * A)
      let W₁ : Matrix n n ℂ := Matrix.hermitianSteinMap A X₀ - G₁
      have hG₁_psd : G₁.PosSemidef := hQ₁.conjTranspose_mul_mul_same (X₀ * A)
      have hsum_re : 0 = (star w ⬝ᵥ (G₁ *ᵥ w)).re + (star w ⬝ᵥ (W₁ *ᵥ w)).re := by
        have h0 : (star w ⬝ᵥ (Matrix.hermitianSteinMap A X₀ *ᵥ w)).re = 0 := by
          rw [hstein_quad, Complex.zero_re]
        have hdec : Matrix.hermitianSteinMap A X₀ = G₁ + W₁ := by dsimp [W₁]; abel
        rw [← h0, hdec, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      have hg_nn : 0 ≤ (star w ⬝ᵥ (G₁ *ᵥ w)).re := hG₁_psd.re_dotProduct_nonneg w
      have hw_nn : 0 ≤ (star w ⬝ᵥ (W₁ *ᵥ w)).re := hstein.re_dotProduct_nonneg w
      have hWw : W₁ *ᵥ w = 0 := hmulVec_zero_of_psd hstein (by linarith)
      have hQ1_XAw : Q₁ *ᵥ ((X₀ * A) *ᵥ w) = 0 := by
        have hG_eq : star w ⬝ᵥ (G₁ *ᵥ w) =
            star ((X₀ * A) *ᵥ w) ⬝ᵥ (Q₁ *ᵥ ((X₀ * A) *ᵥ w)) := by
          dsimp [G₁]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.star_mulVec, Matrix.dotProduct_mulVec]
        exact hmulVec_zero_of_psd hQ₁ (by rw [← hG_eq]; linarith)
      have hQ1_Xw : Q₁ *ᵥ (X₀ *ᵥ w) = 0 := by
        rw [hXAw, Matrix.mulVec_smul, smul_eq_zero] at hQ1_XAw
        exact hQ1_XAw.resolve_left hlam_ne
      have hAh_Xw : Aᴴ *ᵥ (X₀ *ᵥ w) = star lam • (X₀ *ᵥ w) := by
        have hexp :
            X₀ *ᵥ w - Aᴴ *ᵥ ((X₀ * A) *ᵥ w) - (X₀ * A)ᴴ *ᵥ (Q₁ *ᵥ ((X₀ * A) *ᵥ w)) = 0 := by
          have hw0' : (Matrix.hermitianSteinMap A X₀ - (X₀ * A)ᴴ * Q₁ * (X₀ * A)) *ᵥ w = 0 := hWw
          rw [Matrix.sub_mulVec, Matrix.hermitianSteinMap_apply, Matrix.sub_mulVec] at hw0'
          have h1 : (Aᴴ * X₀ * A) *ᵥ w = Aᴴ *ᵥ ((X₀ * A) *ᵥ w) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          have h2 : ((X₀ * A)ᴴ * Q₁ * (X₀ * A)) *ᵥ w =
              (X₀ * A)ᴴ *ᵥ (Q₁ *ᵥ ((X₀ * A) *ᵥ w)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rwa [h1, h2] at hw0'
        rw [hQ1_XAw, Matrix.mulVec_zero, sub_zero, hXAw, Matrix.mulVec_smul, sub_eq_zero] at hexp
        calc Aᴴ *ᵥ (X₀ *ᵥ w)
            = (star lam * lam) • (Aᴴ *ᵥ (X₀ *ᵥ w)) := by rw [hstar_mul, one_smul]
          _ = star lam • (lam • (Aᴴ *ᵥ (X₀ *ᵥ w))) := (smul_smul _ _ _).symm
          _ = star lam • (X₀ *ᵥ w) := by rw [← hexp]
      have hXw_mem :
          X₀ *ᵥ w ∈ LinearMap.ker (Aᴴ - star lam • 1).mulVecLin ⊓
            LinearMap.ker Q₁.mulVecLin :=
        ⟨LinearMap.mem_ker.mpr (by
            rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
              Matrix.one_mulVec, hAh_Xw, sub_self]),
          LinearMap.mem_ker.mpr hQ1_Xw⟩
      rw [hunit lam hlam_spec hlam_norm, Submodule.mem_bot] at hXw_mem
      exact hXw_mem
  let P₁ : Submodule ℂ (n → ℂ) := LinearMap.ker X₀.mulVecLin
  let P₂ : Submodule ℂ (n → ℂ) :=
    ⨆ (lam : ℂ) (_ : ‖lam‖ < 1), Module.End.maxGenEigenspace A.mulVecLin lam
  have hsup_top : P₁ ⊔ P₂ = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top A.mulVecLin]
    refine iSup_le fun μ v hv ↦ ?_
    by_cases hnorm1 : ‖μ‖ = 1
    · obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A.mulVecLin μ v).mp hv
      exact Submodule.mem_sup_left (by simpa [P₁, LinearMap.mem_ker] using hstep hnorm1 k v hk)
    · by_cases hv0 : v = 0
      · simp [hv0]
      · have hlt : ‖μ‖ < 1 :=
          lt_of_le_of_ne (hspec μ (mem_spectrum_of_maxGenEigenspace_ne_zero hv hv0)) hnorm1
        exact Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hlt hv))
  have hSA_psd : (Matrix.hermitianSteinMap A X₀).PosSemidef := by
    have hadd : Matrix.hermitianSteinMap A X₀ =
        (X₀ * A)ᴴ * Q₁ * (X₀ * A) +
          (Matrix.hermitianSteinMap A X₀ - (X₀ * A)ᴴ * Q₁ * (X₀ * A)) := by abel
    exact hadd ▸ (hQ₁.conjTranspose_mul_mul_same (X₀ * A)).add hstein
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hX₀ fun x ↦ ?_
  have hx_sup : x ∈ P₁ ⊔ P₂ := hsup_top ▸ Submodule.mem_top
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx_sup
  have hXx₁ : X₀ *ᵥ x₁ = 0 := by simpa [P₁, LinearMap.mem_ker] using hx₁
  have hquad_red : star (x₁ + x₂) ⬝ᵥ (X₀ *ᵥ (x₁ + x₂)) = star x₂ ⬝ᵥ (X₀ *ᵥ x₂) := by
    have hcross : star x₁ ⬝ᵥ (X₀ *ᵥ x₂) = 0 := by
      rw [show star x₁ ⬝ᵥ (X₀ *ᵥ x₂) = star (X₀ *ᵥ x₁) ⬝ᵥ x₂ by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec (star x₁) X₀ᴴ x₂, hX₀.eq],
        hXx₁, star_zero, zero_dotProduct]
    rw [Matrix.mulVec_add, hXx₁, zero_add, star_add, add_dotProduct, hcross, zero_add]
  rw [hquad_red]
  let γ : ℝ := (A.spectralRadiusInOpenUnitDisk + 1) / 2
  have hγ_gt : A.spectralRadiusInOpenUnitDisk < γ := by
    dsimp [γ]; linarith [Matrix.spectralRadiusInOpenUnitDisk_lt_one A]
  have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith [Matrix.spectralRadiusInOpenUnitDisk_nonneg A]
  have hγ1 : γ < 1 := by dsimp [γ]; linarith [Matrix.spectralRadiusInOpenUnitDisk_lt_one A]
  obtain ⟨C, _, hpow_le⟩ := Matrix.exists_pow_mulVec_bound_on_stable_genEigenspace hx₂ hγ_gt
  have hx₂_lim : Tendsto (fun N : ℕ ↦ (A ^ N) *ᵥ x₂) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow_le
      (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul C)
  have hre_nn : 0 ≤ (star x₂ ⬝ᵥ (X₀ *ᵥ x₂)).re := by
    have hcont_quad : Continuous (fun y : n → ℂ ↦ star y ⬝ᵥ (X₀ *ᵥ y)) := by fun_prop
    have hquad_zero :
        Tendsto (fun N : ℕ ↦ star ((A ^ N) *ᵥ x₂) ⬝ᵥ (X₀ *ᵥ ((A ^ N) *ᵥ x₂))) atTop (𝓝 0) := by
      have h0 : star (0 : n → ℂ) ⬝ᵥ (X₀ *ᵥ 0) = 0 := by simp
      have hcomp := (hcont_quad.tendsto 0).comp hx₂_lim
      rwa [h0] at hcomp
    have htail :
        Tendsto
          (fun N : ℕ ↦ (star x₂ ⬝ᵥ (X₀ *ᵥ x₂) -
            star ((A ^ N) *ᵥ x₂) ⬝ᵥ (X₀ *ᵥ ((A ^ N) *ᵥ x₂))).re)
          atTop (𝓝 (star x₂ ⬝ᵥ (X₀ *ᵥ x₂)).re) := by
      have hdiff := (tendsto_const_nhds (x := star x₂ ⬝ᵥ (X₀ *ᵥ x₂))).sub hquad_zero
      rw [sub_zero] at hdiff
      exact (Complex.continuous_re.tendsto _).comp hdiff
    refine ge_of_tendsto' htail fun N ↦ ?_
    rw [← Matrix.sum_star_dotProduct_hermitianSteinMap_pow_mulVec A X₀ x₂ N, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ ↦ hSA_psd.re_dotProduct_nonneg ((A ^ k) *ᵥ x₂)
  have him_zero : (star x₂ ⬝ᵥ (X₀ *ᵥ x₂)).im = 0 := by
    have hself : star (star x₂ ⬝ᵥ (X₀ *ᵥ x₂)) = star x₂ ⬝ᵥ (X₀ *ᵥ x₂) := by
      conv_lhs =>
        rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec,
          ← Matrix.dotProduct_mulVec (star x₂) X₀ᴴ x₂, hX₀.eq]
    exact Complex.conj_eq_iff_im.mp hself
  exact Complex.nonneg_iff.mpr ⟨hre_nn, him_zero.symm⟩

/-- Equivalence between the kernel intersection `ker (A - lam • 1) ⊓ ker Bᴴ = ⊥` and full column
rank `(fromRows Bᴴ (A - lam • 1)).rank = Fintype.card n`. -/
theorem ker_sub_smul_inf_ker_eq_bot_iff_rank_fromRows [Finite m]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) (lam : ℂ) :
    LinearMap.ker (A - lam • 1).mulVecLin ⊓ LinearMap.ker Bᴴ.mulVecLin = ⊥ ↔
      (Matrix.fromRows Bᴴ (A - lam • 1)).rank = Fintype.card n := by
  cases nonempty_fintype m
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  constructor
  · intro hbot v₁ v₂ heq
    have hzero : Matrix.fromRows Bᴴ (A - lam • 1) *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, heq, sub_self]
    rw [Matrix.fromRows_mulVec] at hzero
    have hB : Bᴴ *ᵥ (v₁ - v₂) = 0 := by ext i; simpa using congrFun hzero (Sum.inl i)
    have hA : (A - lam • 1) *ᵥ (v₁ - v₂) = 0 := by ext j; simpa using congrFun hzero (Sum.inr j)
    have hmem : v₁ - v₂ ∈ LinearMap.ker (A - lam • 1).mulVecLin ⊓ LinearMap.ker Bᴴ.mulVecLin :=
      ⟨LinearMap.mem_ker.mpr hA, LinearMap.mem_ker.mpr hB⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  · intro hinj
    rw [eq_bot_iff]
    rintro v ⟨hAv, hBv⟩
    change v = 0
    refine hinj ?_
    rw [Matrix.mulVec_zero, Matrix.fromRows_mulVec]
    ext (i | j)
    · exact congrFun (show Bᴴ *ᵥ v = 0 from hBv) i
    · exact congrFun (show (A - lam • 1) *ᵥ v = 0 from hAv) j

/-- **Lemma 2.7(i)**: if `X₀ ≥ 0` satisfies `hermitianSteinMap A X₀ ≥ B * Bᴴ`
and `ker (A - lam • 1) ⊓ ker Bᴴ = ⊥` for all `lam ∈ spectrum ℂ A` with `1 ≤ ‖lam‖`, then
`spectralRadiusReal A < 1` (on a nonempty index type). -/
theorem lem2p6_i [Nonempty n] [Fintype m] {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {X₀ : Matrix n n ℂ} (hX₀ : X₀.PosSemidef)
    (hstein : (Matrix.hermitianSteinMap A X₀ - B * Bᴴ).PosSemidef)
    (hobs : ∀ lam ∈ spectrum ℂ A, 1 ≤ ‖lam‖ →
      LinearMap.ker (A - lam • 1).mulVecLin ⊓ LinearMap.ker Bᴴ.mulVecLin = ⊥) :
    spectralRadiusReal A < 1 := by
  rw [spectralRadiusReal_lt_one_iff_isComplexSchurStable]
  exact Matrix.isComplexSchurStable_of_posSemidef_hermitianSteinMap_sub_gram hX₀ hstein hobs

/-- **Lemma 2.7(i)** (`\label{lem2p6}`, PBH rank form). -/
theorem lem2p6_i_rank [Nonempty n] [Fintype m] {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {X₀ : Matrix n n ℂ} (hX₀ : X₀.PosSemidef)
    (hstein : (Matrix.hermitianSteinMap A X₀ - B * Bᴴ).PosSemidef)
    (hrank : ∀ lam ∈ spectrum ℂ A, 1 ≤ ‖lam‖ →
      (Matrix.fromRows Bᴴ (A - lam • 1)).rank = Fintype.card n) :
    spectralRadiusReal A < 1 :=
  lem2p6_i hX₀ hstein fun lam hlam hge ↦
    (ker_sub_smul_inf_ker_eq_bot_iff_rank_fromRows A B lam).mpr (hrank lam hlam hge)

/-- **Lemma 2.7(ii)**: if `X₀ ≥ 0` satisfies `hermitianSteinMap A X₀ ≥ B * Bᴴ`
and `ker (A - lam • 1) ⊓ ker Bᴴ = ⊥` for all `lam ∈ spectrum ℂ A`, then `X₀ > 0`. -/
theorem lem2p6_ii [Fintype m] {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {X₀ : Matrix n n ℂ} (hX₀ : X₀.PosSemidef)
    (hstein : (Matrix.hermitianSteinMap A X₀ - B * Bᴴ).PosSemidef)
    (hobs : ∀ lam ∈ spectrum ℂ A,
      LinearMap.ker (A - lam • 1).mulVecLin ⊓ LinearMap.ker Bᴴ.mulVecLin = ⊥) :
    X₀.PosDef :=
  Matrix.posDef_of_posSemidef_hermitianSteinMap_sub_gram hX₀ hstein hobs

/-- **Lemma 2.7(ii)** (`\label{lem2p6}`, PBH rank form). -/
theorem lem2p6_ii_rank [Fintype m] {A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {X₀ : Matrix n n ℂ} (hX₀ : X₀.PosSemidef)
    (hstein : (Matrix.hermitianSteinMap A X₀ - B * Bᴴ).PosSemidef)
    (hrank : ∀ lam ∈ spectrum ℂ A,
      (Matrix.fromRows Bᴴ (A - lam • 1)).rank = Fintype.card n) :
    X₀.PosDef :=
  lem2p6_ii hX₀ hstein fun lam hlam ↦
    (ker_sub_smul_inf_ker_eq_bot_iff_rank_fromRows A B lam).mpr (hrank lam hlam)

end SteinCriteria

end Papers.arxiv_2111_08923
