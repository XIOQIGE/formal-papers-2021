module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Geth and James Foster,
   "Improving Optimal Power Flow Relaxations Using 3-Cycle Second-Order Cone Constraints",
   arXiv:2104.06695v1 (UnbalancedSDPSOC.tex), https://arxiv.org/abs/2104.06695.
   Original paper copyright (c) 2021 Frederik Geth and James Foster, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2104_06695.Defs

import Papers.arxiv_2104_06695.KVLAndCompletingSquare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# 9-SOC Rank-1 and Positive Semidefiniteness Certification (`arXiv:2104.06695v1`)

Formalizes Section 6 (Conclusions) of Geth and Foster (`arXiv:2104.06695v1`,
`UnbalancedSDPSOC.tex`) under standard Lean axioms inside `namespace Papers.arxiv_2104_06695`:

1. **9-SOC Rank-1 & PSD Certification** (Section 6, Conclusions, lines 658–660):
   - Under the OPF model's standing diagonal-nonnegativity (`∀ i, 0 ≤ (M i i).re`) and nonzero
     matrix (`M ≠ 0`) conditions, a $3 \times 3$ Hermitian matrix `M` is positive semidefinite of
     rank 1 iff it satisfies all 9 second-order cone (SOC) constraints in equality (the 3
     principal-minor SOCs plus the 6 Kim–Kojima SOCs at `r = 1, θ ∈ {0, π / 2}`), in which case
     `M = voltageOuter3 U` and all three complex 3-cycle KVL identities hold (using the repaired
     permuted KVL equations documented in `README.md` under `## Formalization Notes`).
   - Sharpness witnesses (`neg_voltageOuter3_nine_soc_eq_not_posSemidef` and
     `zero_nine_soc_eq_rank_zero`) show that dropping `0 ≤ (M i i).re` admits `-voltageOuter3 U`
     and dropping `M ≠ 0` admits `0` (with rank 0).
   - Non-degenerate witness (`voltageOuter3_nondegenerate_witness`) on a genuine non-real complex
     3-bus voltage vector.
2. **Insufficiency of 9 SOC Inequalities for PSD** (Section 6, Conclusions, line 661):
   - Explicit Hermitian matrix `M` with strictly positive diagonal entries that satisfies all 3
     principal-minor SOC inequalities, all 6 linear Frobenius inequalities, and all 6 Kim–Kojima
     SOC inequalities at `r = 1, θ ∈ {0, π / 2}`, yet is not positive semidefinite
     (`exists_nine_soc_not_posSemidef`).

## Main declarations

- `Papers.arxiv_2104_06695.exists_voltageOuter3_of_nine_soc_eq`
- `Papers.arxiv_2104_06695.rank_voltageOuter3_eq_one`
- `Papers.arxiv_2104_06695.posSemidef_and_rank_one_of_nine_soc_eq`
- `Papers.arxiv_2104_06695.posSemidef_and_rank_one_iff_nine_soc_eq`
- `Papers.arxiv_2104_06695.neg_voltageOuter3_nine_soc_eq_not_posSemidef`
- `Papers.arxiv_2104_06695.zero_nine_soc_eq_rank_zero`
- `Papers.arxiv_2104_06695.voltageOuter3_nondegenerate_witness`
- `Papers.arxiv_2104_06695.exists_nine_soc_not_posSemidef`
-/

public section

namespace Papers.arxiv_2104_06695

open Matrix
open scoped Matrix ComplexConjugate ComplexOrder

section RankOneCertification

private lemma herm_entry_conj {M : Matrix (Fin 3) (Fin 3) ℂ} (hH : M.IsHermitian)
    (i j : Fin 3) : M j i = star (M i j) := by
  simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm

private lemma herm_diag_eq_ofReal {M : Matrix (Fin 3) (Fin 3) ℂ} (hH : M.IsHermitian)
    (i : Fin 3) : M i i = ((M i i).re : ℂ) := by
  have h := congrArg Complex.im (herm_entry_conj hH i i)
  simp only [RCLike.star_def, Complex.conj_im] at h
  exact Complex.ext rfl (by simp; linarith)

private lemma normSq_eq_mul_of_pmSocEq {M : Matrix (Fin 3) (Fin 3) ℂ}
    {i j : Fin 3} (h : (M i j).re ^ 2 + (M i j).im ^ 2 = (M i i).re * (M j j).re) :
    M i j * star (M i j) = (((M i i).re * (M j j).re : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_apply, ← sq, ← sq, h]

private lemma entry_eq_zero_of_diag_zero {M : Matrix (Fin 3) (Fin 3) ℂ}
    {i j : Fin 3} (hpm : (M i j).re ^ 2 + (M i j).im ^ 2 = (M i i).re * (M j j).re)
    (hz : (M i i).re = 0 ∨ (M j j).re = 0) : M i j = 0 := by
  have h0 : (M i j).re ^ 2 + (M i j).im ^ 2 = 0 := by
    rcases hz with h1 | h2
    · rw [h1, zero_mul] at hpm; exact hpm
    · rw [h2, mul_zero] at hpm; exact hpm
  have hre : (M i j).re = 0 := by nlinarith [sq_nonneg (M i j).re, sq_nonneg (M i j).im]
  have him : (M i j).im = 0 := by nlinarith [sq_nonneg (M i j).re, sq_nonneg (M i j).im]
  exact Complex.ext hre him

private lemma exists_outer_of_diag_pos_and_kvl {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : M.IsHermitian)
    (hpm01 : pmSoc01Eq M) (hpm02 : pmSoc02Eq M) (hpm12 : pmSoc12Eq M)
    (hkvl0 : kvl3ComplexPivot0 M)
    (hd0 : 0 ≤ (M 0 0).re) (hd1 : 0 ≤ (M 1 1).re) (hd2 : 0 ≤ (M 2 2).re) :
    ∃ U : Fin 3 → ℂ, M = voltageOuter3 U := by
  have hdiag : ∀ i : Fin 3, M i i = ((M i i).re : ℂ) := herm_diag_eq_ofReal hH
  have hconj : ∀ i j : Fin 3, M j i = star (M i j) := herm_entry_conj hH
  by_cases h0 : (M 0 0).re = 0
  · have hm01 : M 0 1 = 0 := entry_eq_zero_of_diag_zero hpm01 (Or.inl h0)
    have hm02 : M 0 2 = 0 := entry_eq_zero_of_diag_zero hpm02 (Or.inl h0)
    have hm10 : M 1 0 = 0 := by rw [hconj 0 1, hm01, star_zero]
    have hm20 : M 2 0 = 0 := by rw [hconj 0 2, hm02, star_zero]
    by_cases h1 : (M 1 1).re = 0
    · have hm12 : M 1 2 = 0 := entry_eq_zero_of_diag_zero hpm12 (Or.inl h1)
      have hm21 : M 2 1 = 0 := by rw [hconj 1 2, hm12, star_zero]
      let U : Fin 3 → ℂ := ![0, 0, (Real.sqrt (M 2 2).re : ℂ)]
      refine ⟨U, ?_⟩
      ext i j
      rw [voltageOuter3_apply]
      fin_cases i <;> fin_cases j
      · change M 0 0 = 0 * star (0 : ℂ); rw [hdiag 0, h0]; simp
      · simp [U, hm01]
      · simp [U, hm02]
      · simp [U, hm10]
      · change M 1 1 = 0 * star (0 : ℂ); rw [hdiag 1, h1]; simp
      · simp [U, hm12]
      · simp [U, hm20]
      · simp [U, hm21]
      · change M 2 2 = (Real.sqrt (M 2 2).re : ℂ) * star (Real.sqrt (M 2 2).re : ℂ)
        rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hd2, ← hdiag 2]
    · have h1pos : 0 < (M 1 1).re := lt_of_le_of_ne hd1 (Ne.symm h1)
      set r1 : ℝ := Real.sqrt (M 1 1).re
      have hr1_ne : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr h1pos)
      have hr1_sq : (r1 : ℂ) * (r1 : ℂ) = ((M 1 1).re : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd1]
      have h1c : ((M 1 1).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
      let U : Fin 3 → ℂ := ![0, (r1 : ℂ), star (M 1 2) / (r1 : ℂ)]
      refine ⟨U, ?_⟩
      ext i j
      rw [voltageOuter3_apply]
      fin_cases i <;> fin_cases j
      · change M 0 0 = 0 * star (0 : ℂ); rw [hdiag 0, h0]; simp
      · simp [U, hm01]
      · simp [U, hm02]
      · simp [U, hm10]
      · change M 1 1 = (r1 : ℂ) * star (r1 : ℂ)
        rw [hdiag 1, RCLike.star_def, Complex.conj_ofReal, hr1_sq]
      · change M 1 2 = (r1 : ℂ) * star (star (M 1 2) / (r1 : ℂ))
        rw [star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal]
        field_simp [hr1_ne]
      · simp [U, hm20]
      · change M 2 1 = (star (M 1 2) / (r1 : ℂ)) * star (r1 : ℂ)
        rw [hconj 1 2, RCLike.star_def, Complex.conj_ofReal]
        field_simp [hr1_ne]
      · change M 2 2 = (star (M 1 2) / (r1 : ℂ)) * star (star (M 1 2) / (r1 : ℂ))
        rw [hdiag 2, star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal,
          div_mul_div_comm, ← RCLike.star_def, mul_comm (star (M 1 2)) (M 1 2),
          normSq_eq_mul_of_pmSocEq hpm12, hr1_sq]
        push_cast
        field_simp [h1c]
  · have h0pos : 0 < (M 0 0).re := lt_of_le_of_ne hd0 (Ne.symm h0)
    set r0 : ℝ := Real.sqrt (M 0 0).re
    have hr0_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr h0pos)
    have hr0_sq : (r0 : ℂ) * (r0 : ℂ) = ((M 0 0).re : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd0]
    have h0c : ((M 0 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    let U : Fin 3 → ℂ := ![(r0 : ℂ), star (M 0 1) / (r0 : ℂ), star (M 0 2) / (r0 : ℂ)]
    refine ⟨U, ?_⟩
    ext i j
    rw [voltageOuter3_apply]
    fin_cases i <;> fin_cases j
    · change M 0 0 = (r0 : ℂ) * star (r0 : ℂ)
      rw [hdiag 0, RCLike.star_def, Complex.conj_ofReal, hr0_sq]
    · change M 0 1 = (r0 : ℂ) * star (star (M 0 1) / (r0 : ℂ))
      rw [star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal]
      field_simp [hr0_ne]
    · change M 0 2 = (r0 : ℂ) * star (star (M 0 2) / (r0 : ℂ))
      rw [star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal]
      field_simp [hr0_ne]
    · change M 1 0 = (star (M 0 1) / (r0 : ℂ)) * star (r0 : ℂ)
      rw [hconj 0 1, RCLike.star_def, Complex.conj_ofReal]
      field_simp [hr0_ne]
    · change M 1 1 = (star (M 0 1) / (r0 : ℂ)) * star (star (M 0 1) / (r0 : ℂ))
      rw [hdiag 1, star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal,
        div_mul_div_comm, ← RCLike.star_def, mul_comm (star (M 0 1)) (M 0 1),
        normSq_eq_mul_of_pmSocEq hpm01, hr0_sq]
      push_cast
      field_simp [h0c]
    · change M 1 2 = (star (M 0 1) / (r0 : ℂ)) * star (star (M 0 2) / (r0 : ℂ))
      rw [star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal, div_mul_div_comm, hr0_sq,
        ← RCLike.star_def]
      rw [kvl3ComplexPivot0_def] at hkvl0
      rw [hkvl0]
      field_simp [h0c]
    · change M 2 0 = (star (M 0 2) / (r0 : ℂ)) * star (r0 : ℂ)
      rw [hconj 0 2, RCLike.star_def, Complex.conj_ofReal]
      field_simp [hr0_ne]
    · change M 2 1 = (star (M 0 2) / (r0 : ℂ)) * star (star (M 0 1) / (r0 : ℂ))
      rw [hconj 1 2, star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal, div_mul_div_comm,
        hr0_sq, ← RCLike.star_def]
      rw [kvl3ComplexPivot0_def] at hkvl0
      have hstar : star (M 0 2) * M 0 1 = ((M 0 0).re : ℂ) * star (M 1 2) := by
        have hs := congrArg star hkvl0
        rw [star_mul', star_mul', star_star, mul_comm (M 0 1) (star (M 0 2)),
          Complex.star_def, Complex.conj_ofReal] at hs
        exact hs
      rw [hstar]
      field_simp [h0c]
    · change M 2 2 = (star (M 0 2) / (r0 : ℂ)) * star (star (M 0 2) / (r0 : ℂ))
      rw [hdiag 2, star_div₀, star_star, RCLike.star_def, Complex.conj_ofReal,
        div_mul_div_comm, ← RCLike.star_def, mul_comm (star (M 0 2)) (M 0 2),
        normSq_eq_mul_of_pmSocEq hpm02, hr0_sq]
      push_cast
      field_simp [h0c]

/-- If a $3 \times 3$ Hermitian matrix `M` has nonnegative diagonal entries and satisfies all 9 SOC
constraints in equality (3 PM SOCs plus 6 Kim–Kojima SOCs at `r = 1, θ ∈ {0, π / 2}`), then `M`
is a rank-$\le 1$ outer product `M = voltageOuter3 U`. -/
theorem exists_voltageOuter3_of_nine_soc_eq {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : M.IsHermitian) (hdiag : ∀ i : Fin 3, 0 ≤ (M i i).re)
    (hpm01 : pmSoc01Eq M) (hpm02 : pmSoc02Eq M) (hpm12 : pmSoc12Eq M)
    (hk0_0 : kimSocPivot0Eq M 1 0) (hk0_pi : kimSocPivot0Eq M 1 (Real.pi / 2))
    (hk1_0 : kimSocPivot1Eq M 1 0) (hk1_pi : kimSocPivot1Eq M 1 (Real.pi / 2))
    (hk2_0 : kimSocPivot2Eq M 1 0) (hk2_pi : kimSocPivot2Eq M 1 (Real.pi / 2)) :
    ∃ U : Fin 3 → ℂ, M = voltageOuter3 U := by
  have ⟨hkvl0, _, _⟩ :=
    (kvl3_iff_kimSocEq_of_pmSocEq hpm01 hpm02 hpm12).mpr
      ⟨hk0_0, hk0_pi, hk1_0, hk1_pi, hk2_0, hk2_pi⟩
  exact exists_outer_of_diag_pos_and_kvl hH hpm01 hpm02 hpm12 hkvl0
    (hdiag 0) (hdiag 1) (hdiag 2)

/-- The matrix rank of any nonzero outer product `voltageOuter3 U` is `1`. -/
theorem rank_voltageOuter3_eq_one {U : Fin 3 → ℂ} (hU : U ≠ 0) :
    (voltageOuter3 U).rank = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, U k ≠ 0 := by
    by_contra! hall
    exact hU (funext hall)
  have hrange : LinearMap.range (voltageOuter3 U).mulVecLin = Submodule.span ℂ {U} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hmv : (voltageOuter3 U).mulVecLin v = (star U ⬝ᵥ v) • U := by
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, voltageOuter3_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.star_apply]
        ring
      rw [hmv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton U))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single k ((star (U k))⁻¹), ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply,
        Matrix.col_apply, voltageOuter3_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      have hsk : star (U k) ≠ 0 := star_ne_zero.mpr hk
      rw [mul_assoc, mul_inv_cancel₀ hsk, mul_one]
  rw [Matrix.rank, hrange, finrank_span_singleton hU]

/-- For any nonzero $3 \times 3$ Hermitian matrix `M` with nonnegative diagonal entries, equality in
all 9 SOCs (3 PM SOCs + 6 Kim–Kojima SOCs at `r = 1, θ ∈ {0, π / 2}`) certifies `M.PosSemidef`,
`M.rank = 1`, and all three complex 3-cycle KVL identities. -/
theorem posSemidef_and_rank_one_of_nine_soc_eq {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : M.IsHermitian) (hdiag : ∀ i : Fin 3, 0 ≤ (M i i).re) (hne : M ≠ 0)
    (hpm01 : pmSoc01Eq M) (hpm02 : pmSoc02Eq M) (hpm12 : pmSoc12Eq M)
    (hk0_0 : kimSocPivot0Eq M 1 0) (hk0_pi : kimSocPivot0Eq M 1 (Real.pi / 2))
    (hk1_0 : kimSocPivot1Eq M 1 0) (hk1_pi : kimSocPivot1Eq M 1 (Real.pi / 2))
    (hk2_0 : kimSocPivot2Eq M 1 0) (hk2_pi : kimSocPivot2Eq M 1 (Real.pi / 2)) :
    M.PosSemidef ∧ M.rank = 1 ∧
      kvl3ComplexPivot0 M ∧ kvl3ComplexPivot1 M ∧ kvl3ComplexPivot2 M := by
  obtain ⟨U, rfl⟩ := exists_voltageOuter3_of_nine_soc_eq hH hdiag hpm01 hpm02 hpm12
    hk0_0 hk0_pi hk1_0 hk1_pi hk2_0 hk2_pi
  have hU : U ≠ 0 := by
    intro h0
    apply hne
    ext i j
    simp [voltageOuter3_apply, h0]
  have ⟨hk0, hk1, hk2⟩ := kvl3_of_voltageOuter3 U
  exact ⟨Matrix.posSemidef_vecMulVec_self_star U, rank_voltageOuter3_eq_one hU, hk0, hk1, hk2⟩

/-- Complete characterization of $3 \times 3$ rank-1 PSD matrices by the 9 SOC equalities:
for any nonzero Hermitian matrix `M` with nonnegative diagonal entries, `M.PosSemidef ∧ M.rank = 1`
holds if and only if all 3 PM SOC equalities and all 6 Kim–Kojima SOC equalities at
`r = 1, θ ∈ {0, π / 2}` hold. -/
theorem posSemidef_and_rank_one_iff_nine_soc_eq {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : M.IsHermitian) (hdiag : ∀ i : Fin 3, 0 ≤ (M i i).re) (hne : M ≠ 0) :
    (M.PosSemidef ∧ M.rank = 1) ↔
      (pmSoc01Eq M ∧ pmSoc02Eq M ∧ pmSoc12Eq M ∧
        kimSocPivot0Eq M 1 0 ∧ kimSocPivot0Eq M 1 (Real.pi / 2) ∧
        kimSocPivot1Eq M 1 0 ∧ kimSocPivot1Eq M 1 (Real.pi / 2) ∧
        kimSocPivot2Eq M 1 0 ∧ kimSocPivot2Eq M 1 (Real.pi / 2)) := by
  constructor
  · rintro ⟨hpsd, hr⟩
    have hpm := pmSocEq_of_posSemidef_rank_le_one hpsd hr.le
    have hk0 := kimSocEq_of_posSemidef_rank_le_one hpsd hr.le 1 0
    have hkpi := kimSocEq_of_posSemidef_rank_le_one hpsd hr.le 1 (Real.pi / 2)
    exact ⟨hpm.1, hpm.2.1, hpm.2.2, hk0.1, hkpi.1, hk0.2.1, hkpi.2.1, hk0.2.2, hkpi.2.2⟩
  · rintro ⟨hpm01, hpm02, hpm12, hk0_0, hk0_pi, hk1_0, hk1_pi, hk2_0, hk2_pi⟩
    have hcert := posSemidef_and_rank_one_of_nine_soc_eq hH hdiag hne hpm01 hpm02 hpm12
      hk0_0 hk0_pi hk1_0 hk1_pi hk2_0 hk2_pi
    exact ⟨hcert.1, hcert.2.1⟩

/-- Sharpness of the diagonal nonnegativity assumption in `posSemidef_and_rank_one_of_nine_soc_eq`:
the negated rank-1 outer product `-voltageOuter3 ![1, 1, 1]` satisfies all 9 quadratic SOC
equalities yet fails `PosSemidef`. -/
theorem neg_voltageOuter3_nine_soc_eq_not_posSemidef :
    let M : Matrix (Fin 3) (Fin 3) ℂ := -voltageOuter3 ![1, 1, 1]
    M.IsHermitian ∧ M.rank = 1 ∧
      pmSoc01Eq M ∧ pmSoc02Eq M ∧ pmSoc12Eq M ∧
      kimSocPivot0Eq M 1 0 ∧ kimSocPivot0Eq M 1 (Real.pi / 2) ∧
      kimSocPivot1Eq M 1 0 ∧ kimSocPivot1Eq M 1 (Real.pi / 2) ∧
      kimSocPivot2Eq M 1 0 ∧ kimSocPivot2Eq M 1 (Real.pi / 2) ∧
      ¬ M.PosSemidef := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.neg
  · have hrank1 : (voltageOuter3 ![1, 1, 1]).rank = 1 := by
      refine rank_voltageOuter3_eq_one ?_
      intro h0
      have h1 : (![1, 1, 1] : Fin 3 → ℂ) 0 = 0 := congrFun h0 0
      simp at h1
    have hrng : LinearMap.range M.mulVecLin =
        LinearMap.range (voltageOuter3 ![1, 1, 1]).mulVecLin := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨-v, by simp [M, Matrix.mulVec_neg]⟩
      · rintro ⟨v, rfl⟩
        exact ⟨-v, by simp [M, Matrix.mulVec_neg]⟩
    rw [Matrix.rank, hrng]
    exact hrank1
  · simp [pmSoc01Eq_def, M, voltageOuter3_apply]
  · simp [pmSoc02Eq_def, M, voltageOuter3_apply]
  · simp [pmSoc12Eq_def, M, voltageOuter3_apply]
  · simp [kimSocPivot0Eq_def, frobFormPivot0_def, M, voltageOuter3_apply]
    norm_num
  · simp [kimSocPivot0Eq_def, frobFormPivot0_def, M, voltageOuter3_apply]
  · simp [kimSocPivot1Eq_def, frobFormPivot1_def, M, voltageOuter3_apply]
    norm_num
  · simp [kimSocPivot1Eq_def, frobFormPivot1_def, M, voltageOuter3_apply]
  · simp [kimSocPivot2Eq_def, frobFormPivot2_def, M, voltageOuter3_apply]
    norm_num
  · simp [kimSocPivot2Eq_def, frobFormPivot2_def, M, voltageOuter3_apply]
  · intro hpsd
    have hdiag := (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
    simp [M, voltageOuter3_apply] at hdiag
    linarith

/-- Sharpness of the nonzero assumption in `posSemidef_and_rank_one_of_nine_soc_eq`:
the zero matrix satisfies `PosSemidef` and all 9 SOC equalities, yet has `rank = 0 ≠ 1`. -/
theorem zero_nine_soc_eq_rank_zero :
    let M : Matrix (Fin 3) (Fin 3) ℂ := 0
    M.PosSemidef ∧
      pmSoc01Eq M ∧ pmSoc02Eq M ∧ pmSoc12Eq M ∧
      kimSocPivot0Eq M 1 0 ∧ kimSocPivot0Eq M 1 (Real.pi / 2) ∧
      kimSocPivot1Eq M 1 0 ∧ kimSocPivot1Eq M 1 (Real.pi / 2) ∧
      kimSocPivot2Eq M 1 0 ∧ kimSocPivot2Eq M 1 (Real.pi / 2) ∧
      M.rank = 0 := by
  intro M
  refine ⟨Matrix.PosSemidef.zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pmSoc01Eq_def, M]
  · simp [pmSoc02Eq_def, M]
  · simp [pmSoc12Eq_def, M]
  · simp [kimSocPivot0Eq_def, frobFormPivot0_def, M]
  · simp [kimSocPivot0Eq_def, frobFormPivot0_def, M]
  · simp [kimSocPivot1Eq_def, frobFormPivot1_def, M]
  · simp [kimSocPivot1Eq_def, frobFormPivot1_def, M]
  · simp [kimSocPivot2Eq_def, frobFormPivot2_def, M]
  · simp [kimSocPivot2Eq_def, frobFormPivot2_def, M]
  · simp [M]

/-- Non-degenerate complex intended-domain witness verifying that all hypotheses and conclusions of
the 3-cycle relaxation, rotated-SOC memberships, KVL identities, and 9-SOC certification hold
simultaneously on a genuine non-real complex 3-bus voltage matrix. -/
theorem voltageOuter3_nondegenerate_witness :
    let U : Fin 3 → ℂ := ![1, Complex.I, 1 + Complex.I]
    let M := voltageOuter3 U
    M.PosSemidef ∧ M.rank = 1 ∧ (∀ i, 0 < (M i i).re) ∧
      pmSoc01Eq M ∧ pmSoc02Eq M ∧ pmSoc12Eq M ∧
      kimSocPivot0Eq M 1 0 ∧ kimSocPivot0Eq M 1 (Real.pi / 2) ∧
      kimSocPivot1Eq M 1 0 ∧ kimSocPivot1Eq M 1 (Real.pi / 2) ∧
      kimSocPivot2Eq M 1 0 ∧ kimSocPivot2Eq M 1 (Real.pi / 2) ∧
      kvl3ComplexPivot0 M ∧ kvl3ComplexPivot1 M ∧ kvl3ComplexPivot2 M := by
  intro U M
  have hpsd : M.PosSemidef := Matrix.posSemidef_vecMulVec_self_star U
  have hU : U ≠ 0 := by
    intro h0
    have h1 : U 0 = 0 := congrFun h0 0
    simp [U] at h1
  have hrk : M.rank = 1 := rank_voltageOuter3_eq_one hU
  have hdiag : ∀ i, 0 < (M i i).re := by
    intro i
    fin_cases i <;> simp [M, U, voltageOuter3_apply]
  have hpm := pmSocEq_of_voltageOuter3 U
  have hk0 := kimSocEq_of_voltageOuter3 U 1 0
  have hkpi := kimSocEq_of_voltageOuter3 U 1 (Real.pi / 2)
  have hkvl := kvl3_of_voltageOuter3 U
  exact ⟨hpsd, hrk, hdiag, hpm.1, hpm.2.1, hpm.2.2, hk0.1, hkpi.1, hk0.2.1, hkpi.2.1,
    hk0.2.2, hkpi.2.2, hkvl.1, hkvl.2.1, hkvl.2.2⟩

/-- There exists a $3 \times 3$ Hermitian matrix `M` with strictly positive diagonal entries that
satisfies all 3 PM SOC inequalities, all 6 linear Frobenius inequalities, and all 6 Kim–Kojima SOC
inequalities at `r = 1, θ ∈ {0, π / 2}`, yet is not positive semidefinite. -/
theorem exists_nine_soc_not_posSemidef :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
      M.IsHermitian ∧ (∀ i, 0 < (M i i).re) ∧
        pmSoc01 M ∧ pmSoc02 M ∧ pmSoc12 M ∧
        (0 ≤ frobFormPivot0 M 1 0 ∧ 0 ≤ frobFormPivot0 M 1 (Real.pi / 2)) ∧
        (0 ≤ frobFormPivot1 M 1 0 ∧ 0 ≤ frobFormPivot1 M 1 (Real.pi / 2)) ∧
        (0 ≤ frobFormPivot2 M 1 0 ∧ 0 ≤ frobFormPivot2 M 1 (Real.pi / 2)) ∧
        kimSocPivot0 M 1 0 ∧ kimSocPivot0 M 1 (Real.pi / 2) ∧
        kimSocPivot1 M 1 0 ∧ kimSocPivot1 M 1 (Real.pi / 2) ∧
        kimSocPivot2 M 1 0 ∧ kimSocPivot2 M 1 (Real.pi / 2) ∧
        ¬ M.PosSemidef := by
  let c : ℝ := 3 / 8
  let w : ℂ := ⟨c, c⟩
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    if i = j then (1 : ℂ)
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then w
    else star w
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, w, Matrix.conjTranspose_apply]
  · intro i
    fin_cases i <;> simp [M]
  · simp [pmSoc01_def, M, w, c]; norm_num
  · simp [pmSoc02_def, M, w, c]; norm_num
  · simp [pmSoc12_def, M, w, c]; norm_num
  · simp [frobFormPivot0_def, M, w, c]; norm_num
  · simp [frobFormPivot0_def, M, w, c]; norm_num
  · simp [frobFormPivot1_def, M, w, c]; norm_num
  · simp [frobFormPivot1_def, M, w, c]; norm_num
  · simp [frobFormPivot2_def, M, w, c]; norm_num
  · simp [frobFormPivot2_def, M, w, c]; norm_num
  · simp [kimSocPivot0_def, frobFormPivot0_def, M, w, c]; norm_num
  · simp [kimSocPivot0_def, frobFormPivot0_def, M, w, c]; norm_num
  · simp [kimSocPivot1_def, frobFormPivot1_def, M, w, c]; norm_num
  · simp [kimSocPivot1_def, frobFormPivot1_def, M, w, c]; norm_num
  · simp [kimSocPivot2_def, frobFormPivot2_def, M, w, c]; norm_num
  · simp [kimSocPivot2_def, frobFormPivot2_def, M, w, c]; norm_num
  · intro hpsd
    let x : Fin 3 → ℂ := ![8, ⟨-4, 7⟩, ⟨-4, -7⟩]
    have hnn : 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
      (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg x)).1
    have hval : (star x ⬝ᵥ (M *ᵥ x)).re = -(19 : ℝ) / 4 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply, x, M, w, c,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, RCLike.star_def,
        Complex.conj_re, Complex.conj_im]
    linarith

end RankOneCertification

end Papers.arxiv_2104_06695
