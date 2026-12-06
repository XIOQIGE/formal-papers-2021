module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Geth, James Foster, "Improving
   Optimal Power Flow Relaxations Using 3-Cycle Second-Order Cone Constraints",
   arXiv:2104.06695v1, https://arxiv.org/abs/2104.06695. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_06695.Defs

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Lifted 3-Cycle KVL and Completing-the-Square Identities (`arXiv:2104.06695v1`)

Formalizes Section 4.1 and Section 4.2 of Geth and Foster (`arXiv:2104.06695v1`,
`UnbalancedSDPSOC.tex`) under standard Lean axioms inside `namespace Papers.arxiv_2104_06695`:

1. **Lifted 3-cycle Kirchhoff's Voltage Law (KVL)** (Section 4.1):
   - Equivalence of the three complex type-2 minor KVL identities (`kvl3ComplexPivot2`,
     `kvl3ComplexPivot0`, `kvl3ComplexPivot1`) with their real and imaginary component systems.
   - Verification that every rank-1 outer product `voltageOuter3 U` satisfies all three complex
     3-cycle KVL identities and all three $2 \times 2$ principal-minor (PM) SOC equalities.
2. **Rank-$\le 1$ PSD forward implications** (Section 4.2):
   - Factorization `M = voltageOuter3 U` for every $3 \times 3$ complex PSD matrix with
     `M.rank ≤ 1`, implying all three PM SOC equalities, all three complex KVL identities, and
     all three Kim–Kojima 3-cycle SOC equalities for arbitrary `(r, θ)`.
3. **Completing-the-square algebraic identities** (Section 4.2):
   - Evaluation of `kimSocPivot2Eq` at `r = 1, θ ∈ {0, π / 2}` and unconditional algebraic
     completing-the-square identities (`completing_square_pivot2_re`,
     `completing_square_pivot2_im`, `completing_square_pivot0_re`,
     `completing_square_pivot0_im`, `completing_square_pivot1_re`, `completing_square_pivot1_im`)
     relating the PM SOC residuals, 3-cycle KVL residuals, and Kim–Kojima SOC residuals across all
     three pivots.
   - Equivalence of the 6 Kim–Kojima SOC equalities at `r = 1, θ ∈ {0, π / 2}` with the three
     complex 3-cycle KVL identities whenever all three $2 \times 2$ PM SOC equalities are active.
4. **Insufficiency witnesses without active PM SOCs** (Section 4.2):
   - Concrete $3 \times 3$ Hermitian matrix with positive diagonals satisfying all 6 Kim–Kojima
     SOC equalities at `r = 1, θ ∈ {0, π / 2}` while violating `kvl3RePivot2` and `M.rank = 1`.
   - Concrete rank-2 PSD matrix `voltageOuter3 ![1, 0, 0] + voltageOuter3 ![0, 1, 0]` satisfying
     the pivot-2 Kim–Kojima SOC equalities at `r = 1, θ ∈ {0, π / 2}` while failing `M.rank = 1`
     and `pmSoc01Eq`.
-/

public section

namespace Papers.arxiv_2104_06695

open scoped Matrix ComplexConjugate ComplexOrder

section KVL

/-- Equivalence of complex pivot-2 KVL with its real and imaginary parts. -/
theorem kvl3ComplexPivot2_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3ComplexPivot2 M ↔ kvl3RePivot2 M ∧ kvl3ImPivot2 M := by
  rw [kvl3ComplexPivot2_def, kvl3RePivot2_def, kvl3ImPivot2_def, Complex.ext_iff]
  simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Equivalence of complex pivot-0 KVL with its real and imaginary parts. -/
theorem kvl3ComplexPivot0_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3ComplexPivot0 M ↔ kvl3RePivot0 M ∧ kvl3ImPivot0 M := by
  rw [kvl3ComplexPivot0_def, kvl3RePivot0_def, kvl3ImPivot0_def, Complex.ext_iff]
  simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Equivalence of complex pivot-1 KVL with its real and imaginary parts. -/
theorem kvl3ComplexPivot1_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kvl3ComplexPivot1 M ↔ kvl3RePivot1 M ∧ kvl3ImPivot1 M := by
  rw [kvl3ComplexPivot1_def, kvl3RePivot1_def, kvl3ImPivot1_def, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Every rank-1 lifted voltage matrix `voltageOuter3 U` satisfies all three complex 3-cycle KVL
identities. -/
theorem kvl3_of_voltageOuter3 (U : Fin 3 → ℂ) :
    kvl3ComplexPivot0 (voltageOuter3 U) ∧
      kvl3ComplexPivot1 (voltageOuter3 U) ∧
      kvl3ComplexPivot2 (voltageOuter3 U) := by
  have hdiag : ∀ i : Fin 3, (((voltageOuter3 U i i).re : ℝ) : ℂ) = U i * star (U i) := by
    intro i
    apply Complex.ext
    · simp [RCLike.star_def]
    · simp [voltageOuter3_apply, RCLike.star_def, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [kvl3ComplexPivot0_def, hdiag 0]
    simp only [voltageOuter3_apply, star_mul', star_star]
    ring
  · rw [kvl3ComplexPivot1_def, hdiag 1]
    simp only [voltageOuter3_apply]
    ring
  · rw [kvl3ComplexPivot2_def, hdiag 2]
    simp only [voltageOuter3_apply, star_mul', star_star]
    ring

/-- Every rank-1 lifted voltage matrix `voltageOuter3 U` satisfies all three principal-minor SOC
equalities. -/
theorem pmSocEq_of_voltageOuter3 (U : Fin 3 → ℂ) :
    pmSoc01Eq (voltageOuter3 U) ∧
      pmSoc02Eq (voltageOuter3 U) ∧
      pmSoc12Eq (voltageOuter3 U) := by
  have hpair : ∀ i j : Fin 3,
      (voltageOuter3 U i j).re ^ 2 + (voltageOuter3 U i j).im ^ 2 =
        (voltageOuter3 U i i).re * (voltageOuter3 U j j).re := by
    intro i j
    simp only [voltageOuter3_apply, RCLike.star_def,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  exact ⟨hpair 0 1, hpair 0 2, hpair 1 2⟩

end KVL

section RankOneForward

private lemma herm_diag_eq_ofReal {M : Matrix (Fin 3) (Fin 3) ℂ} (hH : M.IsHermitian)
    (i : Fin 3) : M i i = ((M i i).re : ℂ) := by
  have h := congrArg Complex.im (congrFun (congrFun hH.eq i) i)
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h
  exact Complex.ext rfl (by simp; linarith)

/-- Every $3 \times 3$ complex positive semidefinite matrix of rank at most one factors as an outer
product `M = voltageOuter3 U` for some vector `U : Fin 3 → ℂ`. -/
theorem exists_voltageOuter3_of_posSemidef_rank_le_one {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.PosSemidef) (hr : M.rank ≤ 1) :
    ∃ U : Fin 3 → ℂ, M = voltageOuter3 U := by
  by_cases hzero : M = 0
  · refine ⟨0, ?_⟩
    ext i j
    simp [hzero, voltageOuter3_apply]
  · obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j : Fin 3, M i j ≠ 0 := by
      by_contra! hall
      exact hzero (Matrix.ext hall)
    let w : Fin 3 → ℂ := fun i ↦ M i j₀
    have hw_ne : w ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 i₀)
    have hw_mem : w ∈ LinearMap.range M.mulVecLin := by
      refine ⟨Pi.single j₀ 1, ?_⟩
      ext i
      simp [w, Matrix.mulVec_single]
    have hspan_le : Submodule.span ℂ {w} ≤ LinearMap.range M.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem)
    have hfin_span : Module.finrank ℂ (Submodule.span ℂ {w}) = 1 :=
      finrank_span_singleton hw_ne
    have hfin_eq :
        Module.finrank ℂ (Submodule.span ℂ {w}) =
          Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
      have hle : Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ 1 := hr
      have hge : 1 ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
        rw [← hfin_span]
        exact Submodule.finrank_mono hspan_le
      omega
    have hrange_eq : Submodule.span ℂ {w} = LinearMap.range M.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hspan_le hfin_eq
    have hcol : ∀ i j : Fin 3, M i j = w i * (M i₀ j / w i₀) := by
      intro i j
      have hmem : (fun r ↦ M r j) ∈ Submodule.span ℂ {w} := by
        rw [hrange_eq]
        refine ⟨Pi.single j 1, ?_⟩
        ext r
        simp [Matrix.mulVec_single]
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
      have ht0 : t * w i₀ = M i₀ j := by
        simpa [smul_eq_mul] using congrFun ht i₀
      have hteq : t = M i₀ j / w i₀ := eq_div_of_mul_eq hij₀ ht0
      have hti : t * w i = M i j := by
        simpa [smul_eq_mul] using congrFun ht i
      rw [← hti, hteq, mul_comm]
    have hnsq_pos : 0 < Complex.normSq (w i₀) := Complex.normSq_pos.mpr hij₀
    have hdiag_nonneg : 0 ≤ (M i₀ i₀).re := (RCLike.nonneg_iff.mp (hM.diag_nonneg (i := i₀))).1
    let α : ℝ := (M i₀ i₀).re / Complex.normSq (w i₀)
    have hα_nonneg : 0 ≤ α := div_nonneg hdiag_nonneg hnsq_pos.le
    let r : ℝ := Real.sqrt α
    let U : Fin 3 → ℂ := fun i ↦ (r : ℂ) * w i
    refine ⟨U, ?_⟩
    ext i j
    have hstar_diag : star (M i₀ i₀) = M i₀ i₀ := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hM.isHermitian.eq i₀) i₀
    have hdiag_real : M i₀ i₀ = ((M i₀ i₀).re : ℂ) :=
      herm_diag_eq_ofReal hM.isHermitian i₀
    have hsym : M i₀ j = star (M j i₀) := by
      simpa [Matrix.conjTranspose_apply] using
        (congrFun (congrFun hM.isHermitian.eq i₀) j).symm
    have hmj : M j i₀ = w j * (M i₀ i₀ / w i₀) := hcol j i₀
    have hnsq_ne : (Complex.normSq (w i₀) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnsq_pos.ne'
    have hw_mul : w i₀ * star (w i₀) = ((Complex.normSq (w i₀) : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj]
    have hr_sq : (r : ℂ) * (r : ℂ) = (α : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hα_nonneg]
    calc
      M i j = w i * (M i₀ j / w i₀) := hcol i j
      _ = w i * (star (M j i₀) / w i₀) := by rw [hsym]
      _ = w i * (star (w j * (M i₀ i₀ / w i₀)) / w i₀) := by rw [hmj]
      _ = (M i₀ i₀ / (w i₀ * star (w i₀))) * (w i * star (w j)) := by
        rw [star_mul', star_div₀, hstar_diag]
        field_simp [hij₀, star_ne_zero.mpr hij₀]
      _ = (α : ℂ) * (w i * star (w j)) := by
        rw [hw_mul, hdiag_real]
        simp only [α, Complex.ofReal_div]
      _ = U i * star (U j) := by
        simp only [U, star_mul', RCLike.star_def, Complex.conj_ofReal]
        rw [← hr_sq]
        ring
      _ = voltageOuter3 U i j := rfl

/-- Every $3 \times 3$ complex PSD matrix of rank at most one satisfies all three principal-minor
SOC equalities. -/
theorem pmSocEq_of_posSemidef_rank_le_one {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.PosSemidef) (hr : M.rank ≤ 1) :
    pmSoc01Eq M ∧ pmSoc02Eq M ∧ pmSoc12Eq M := by
  obtain ⟨U, rfl⟩ := exists_voltageOuter3_of_posSemidef_rank_le_one hM hr
  exact pmSocEq_of_voltageOuter3 U

/-- Every $3 \times 3$ complex PSD matrix of rank at most one satisfies all three complex 3-cycle
KVL identities. -/
theorem kvl3_of_posSemidef_rank_le_one {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.PosSemidef) (hr : M.rank ≤ 1) :
    kvl3ComplexPivot0 M ∧ kvl3ComplexPivot1 M ∧ kvl3ComplexPivot2 M := by
  obtain ⟨U, rfl⟩ := exists_voltageOuter3_of_posSemidef_rank_le_one hM hr
  exact kvl3_of_voltageOuter3 U

/-- Every rank-1 outer product `voltageOuter3 U` satisfies all three Kim–Kojima SOC equalities for
arbitrary parameters `(r, θ)`. -/
theorem kimSocEq_of_voltageOuter3 (U : Fin 3 → ℂ) (r θ : ℝ) :
    kimSocPivot0Eq (voltageOuter3 U) r θ ∧
      kimSocPivot1Eq (voltageOuter3 U) r θ ∧
      kimSocPivot2Eq (voltageOuter3 U) r θ := by
  have hcs := Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_, ?_⟩
  · rw [kimSocPivot0Eq_def, frobFormPivot0_def]
    simp only [voltageOuter3_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    linear_combination
      ((U 0).re ^ 2 + (U 0).im ^ 2) * r ^ 2 * ((U 2).re ^ 2 + (U 2).im ^ 2) * hcs
  · rw [kimSocPivot1Eq_def, frobFormPivot1_def]
    simp only [voltageOuter3_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    linear_combination
      ((U 1).re ^ 2 + (U 1).im ^ 2) * r ^ 2 * ((U 2).re ^ 2 + (U 2).im ^ 2) * hcs
  · rw [kimSocPivot2Eq_def, frobFormPivot2_def]
    simp only [voltageOuter3_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    linear_combination
      ((U 2).re ^ 2 + (U 2).im ^ 2) * r ^ 2 * ((U 1).re ^ 2 + (U 1).im ^ 2) * hcs

/-- Every $3 \times 3$ complex PSD matrix of rank at most one satisfies all three Kim–Kojima SOC
equalities for arbitrary parameters `(r, θ)`. -/
theorem kimSocEq_of_posSemidef_rank_le_one {M : Matrix (Fin 3) (Fin 3) ℂ}
    (hM : M.PosSemidef) (hr : M.rank ≤ 1) (r θ : ℝ) :
    kimSocPivot0Eq M r θ ∧ kimSocPivot1Eq M r θ ∧ kimSocPivot2Eq M r θ := by
  obtain ⟨U, rfl⟩ := exists_voltageOuter3_of_posSemidef_rank_le_one hM hr
  exact kimSocEq_of_voltageOuter3 U r θ

end RankOneForward

section CompletingTheSquare

/-- Evaluation of `kimSocPivot2Eq` at `r = 1` and `θ = 0`. -/
theorem kimSocPivot2Eq_zero_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kimSocPivot2Eq M 1 0 ↔
      ((M 0 2).re + (M 1 2).re) ^ 2 + ((M 0 2).im + (M 1 2).im) ^ 2 =
        (M 2 2).re * ((M 0 0).re + (M 1 1).re + 2 * (M 0 1).re) := by
  simp [kimSocPivot2Eq_def, frobFormPivot2_def]

/-- Evaluation of `kimSocPivot2Eq` at `r = 1` and `θ = π / 2`. -/
theorem kimSocPivot2Eq_pi_div_two_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    kimSocPivot2Eq M 1 (Real.pi / 2) ↔
      ((M 0 2).re + (M 1 2).im) ^ 2 + ((M 0 2).im - (M 1 2).re) ^ 2 =
        (M 2 2).re * ((M 0 0).re + (M 1 1).re - 2 * (M 0 1).im) := by
  simp only [kimSocPivot2Eq_def, frobFormPivot2_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  constructor <;> intro h <;> linarith

/-- Unconditional completing-the-square algebraic identity for pivot 2 at `r = 1` and `θ = 0`. -/
theorem completing_square_pivot2_re (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (((M 0 2).re + (M 1 2).re) ^ 2 + ((M 0 2).im + (M 1 2).im) ^ 2 -
        (M 2 2).re * ((M 0 0).re + (M 1 1).re + 2 * (M 0 1).re)) =
      ((M 0 2).re ^ 2 + (M 0 2).im ^ 2 - (M 0 0).re * (M 2 2).re) +
        ((M 1 2).re ^ 2 + (M 1 2).im ^ 2 - (M 1 1).re * (M 2 2).re) +
        2 * ((M 0 2).re * (M 1 2).re + (M 0 2).im * (M 1 2).im - (M 2 2).re * (M 0 1).re) := by
  ring

/-- Unconditional completing-the-square algebraic identity for pivot 2 at `r = 1` and
`θ = π / 2`. -/
theorem completing_square_pivot2_im (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (((M 0 2).re + (M 1 2).im) ^ 2 + ((M 0 2).im - (M 1 2).re) ^ 2 -
        (M 2 2).re * ((M 0 0).re + (M 1 1).re - 2 * (M 0 1).im)) =
      ((M 0 2).re ^ 2 + (M 0 2).im ^ 2 - (M 0 0).re * (M 2 2).re) +
        ((M 1 2).re ^ 2 + (M 1 2).im ^ 2 - (M 1 1).re * (M 2 2).re) +
        2 * ((M 0 2).re * (M 1 2).im - (M 0 2).im * (M 1 2).re + (M 2 2).re * (M 0 1).im) := by
  ring

/-- Unconditional completing-the-square algebraic identity for pivot 0 at `r = 1` and `θ = 0`. -/
theorem completing_square_pivot0_re (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (((M 0 1).re + (M 0 2).re) ^ 2 + ((M 0 1).im + (M 0 2).im) ^ 2 -
        (M 0 0).re * ((M 1 1).re + (M 2 2).re + 2 * (M 1 2).re)) =
      ((M 0 1).re ^ 2 + (M 0 1).im ^ 2 - (M 0 0).re * (M 1 1).re) +
        ((M 0 2).re ^ 2 + (M 0 2).im ^ 2 - (M 0 0).re * (M 2 2).re) +
        2 * ((M 0 1).re * (M 0 2).re + (M 0 1).im * (M 0 2).im - (M 0 0).re * (M 1 2).re) := by
  ring

/-- Unconditional completing-the-square algebraic identity for pivot 0 at `r = 1` and
`θ = π / 2`. -/
theorem completing_square_pivot0_im (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (((M 0 1).re - (M 0 2).im) ^ 2 + ((M 0 1).im + (M 0 2).re) ^ 2 -
        (M 0 0).re * ((M 1 1).re + (M 2 2).re - 2 * (M 1 2).im)) =
      ((M 0 1).re ^ 2 + (M 0 1).im ^ 2 - (M 0 0).re * (M 1 1).re) +
        ((M 0 2).re ^ 2 + (M 0 2).im ^ 2 - (M 0 0).re * (M 2 2).re) -
        2 * ((M 0 1).re * (M 0 2).im - (M 0 1).im * (M 0 2).re - (M 0 0).re * (M 1 2).im) := by
  ring

/-- Unconditional completing-the-square algebraic identity for pivot 1 at `r = 1` and `θ = 0`. -/
theorem completing_square_pivot1_re (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (((M 0 1).re + (M 1 2).re) ^ 2 + ((M 0 1).im - (M 1 2).im) ^ 2 -
        (M 1 1).re * ((M 0 0).re + (M 2 2).re + 2 * (M 0 2).re)) =
      ((M 0 1).re ^ 2 + (M 0 1).im ^ 2 - (M 0 0).re * (M 1 1).re) +
        ((M 1 2).re ^ 2 + (M 1 2).im ^ 2 - (M 1 1).re * (M 2 2).re) +
        2 * ((M 0 1).re * (M 1 2).re - (M 0 1).im * (M 1 2).im - (M 1 1).re * (M 0 2).re) := by
  ring

/-- Unconditional completing-the-square algebraic identity for pivot 1 at `r = 1` and
`θ = π / 2`. -/
theorem completing_square_pivot1_im (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (((M 0 1).re - (M 1 2).im) ^ 2 + ((M 0 1).im - (M 1 2).re) ^ 2 -
        (M 1 1).re * ((M 0 0).re + (M 2 2).re - 2 * (M 0 2).im)) =
      ((M 0 1).re ^ 2 + (M 0 1).im ^ 2 - (M 0 0).re * (M 1 1).re) +
        ((M 1 2).re ^ 2 + (M 1 2).im ^ 2 - (M 1 1).re * (M 2 2).re) -
        2 * ((M 0 1).re * (M 1 2).im + (M 0 1).im * (M 1 2).re - (M 1 1).re * (M 0 2).im) := by
  ring

/-- Given active principal-minor SOC equalities `pmSoc02Eq M` and `pmSoc12Eq M`, the pivot-2
Kim–Kojima SOC equalities at `r = 1, θ ∈ {0, π / 2}` are equivalent to `kvl3ComplexPivot2 M`. -/
theorem kvl3Pivot2_iff_kimSocPivot2Eq_of_pmSocEq {M : Matrix (Fin 3) (Fin 3) ℂ}
    (h02 : pmSoc02Eq M) (h12 : pmSoc12Eq M) :
    kvl3ComplexPivot2 M ↔ kimSocPivot2Eq M 1 0 ∧ kimSocPivot2Eq M 1 (Real.pi / 2) := by
  rw [kvl3ComplexPivot2_iff, kimSocPivot2Eq_zero_iff, kimSocPivot2Eq_pi_div_two_iff,
    kvl3RePivot2_def, kvl3ImPivot2_def]
  rw [pmSoc02Eq_def] at h02
  rw [pmSoc12Eq_def] at h12
  have hre := completing_square_pivot2_re M
  have him := completing_square_pivot2_im M
  constructor
  · rintro ⟨hr, hi⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hr, hi⟩
    exact ⟨by linarith, by linarith⟩

/-- Given all three active principal-minor SOC equalities, the 6 Kim–Kojima SOC equalities at
`r = 1, θ ∈ {0, π / 2}` are equivalent to all three complex 3-cycle KVL identities. -/
theorem kvl3_iff_kimSocEq_of_pmSocEq {M : Matrix (Fin 3) (Fin 3) ℂ}
    (h01 : pmSoc01Eq M) (h02 : pmSoc02Eq M) (h12 : pmSoc12Eq M) :
    (kvl3ComplexPivot0 M ∧ kvl3ComplexPivot1 M ∧ kvl3ComplexPivot2 M) ↔
      (kimSocPivot0Eq M 1 0 ∧ kimSocPivot0Eq M 1 (Real.pi / 2) ∧
        kimSocPivot1Eq M 1 0 ∧ kimSocPivot1Eq M 1 (Real.pi / 2) ∧
        kimSocPivot2Eq M 1 0 ∧ kimSocPivot2Eq M 1 (Real.pi / 2)) := by
  have hp2 := kvl3Pivot2_iff_kimSocPivot2Eq_of_pmSocEq h02 h12
  rw [pmSoc01Eq_def] at h01
  rw [pmSoc02Eq_def] at h02
  rw [pmSoc12Eq_def] at h12
  have hp0 : kvl3ComplexPivot0 M ↔ kimSocPivot0Eq M 1 0 ∧ kimSocPivot0Eq M 1 (Real.pi / 2) := by
    rw [kvl3ComplexPivot0_iff, kvl3RePivot0_def, kvl3ImPivot0_def,
      kimSocPivot0Eq_def, kimSocPivot0Eq_def, frobFormPivot0_def, frobFormPivot0_def]
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hre := completing_square_pivot0_re M
    have him := completing_square_pivot0_im M
    constructor
    · rintro ⟨hr, hi⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hr, hi⟩; exact ⟨by linarith, by linarith⟩
  have hp1 : kvl3ComplexPivot1 M ↔ kimSocPivot1Eq M 1 0 ∧ kimSocPivot1Eq M 1 (Real.pi / 2) := by
    rw [kvl3ComplexPivot1_iff, kvl3RePivot1_def, kvl3ImPivot1_def,
      kimSocPivot1Eq_def, kimSocPivot1Eq_def, frobFormPivot1_def, frobFormPivot1_def]
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hre := completing_square_pivot1_re M
    have him := completing_square_pivot1_im M
    constructor
    · rintro ⟨hr, hi⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hr, hi⟩; exact ⟨by linarith, by linarith⟩
  tauto

end CompletingTheSquare

section InsufficiencyWitnesses

/-- There exists a $3 \times 3$ Hermitian matrix `M` with positive diagonal entries satisfying all 6
Kim–Kojima SOC equalities at `r = 1, θ ∈ {0, π / 2}`, yet violating `kvl3RePivot2` and having
`M.rank ≠ 1` because the $2 \times 2$ principal-minor SOCs are inactive. -/
theorem exists_kimSocEq_not_kvl3_not_rank_one :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
      M.IsHermitian ∧ (∀ i, 0 < (M i i).re) ∧
        kimSocPivot0Eq M 1 0 ∧ kimSocPivot0Eq M 1 (Real.pi / 2) ∧
        kimSocPivot1Eq M 1 0 ∧ kimSocPivot1Eq M 1 (Real.pi / 2) ∧
        kimSocPivot2Eq M 1 0 ∧ kimSocPivot2Eq M 1 (Real.pi / 2) ∧
        ¬ kvl3RePivot2 M ∧ M.rank ≠ 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    if i = j then (1 : ℂ)
    else if i = 0 ∧ j = 1 then (-1 + Complex.I)
    else if i = 1 ∧ j = 0 then (-1 - Complex.I)
    else 0
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose_apply, sub_eq_add_neg]
  · intro i
    fin_cases i <;> simp [M]
  · simp [kimSocPivot0Eq_def, frobFormPivot0_def, M]
  · simp [kimSocPivot0Eq_def, frobFormPivot0_def, M]
  · simp [kimSocPivot1Eq_def, frobFormPivot1_def, M]
  · simp [kimSocPivot1Eq_def, frobFormPivot1_def, M]
  · simp [kimSocPivot2Eq_def, frobFormPivot2_def, M]; norm_num
  · simp [kimSocPivot2Eq_def, frobFormPivot2_def, M]; norm_num
  · simp [kvl3RePivot2_def, M]
  · intro hrank
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp [M]
      norm_num [Complex.ext_iff]
    have hlin : LinearMap.range M.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top]
      exact Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det M |>.mpr
        (isUnit_iff_ne_zero.mpr hdet))
    have hfull : M.rank = 3 := by
      rw [Matrix.rank, hlin, finrank_top, Module.finrank_fin_fun]
    omega

/-- Even when `M.PosSemidef` holds, active pivot-2 Kim–Kojima SOC equalities
`kimSocPivot2Eq M 1 0 ∧ kimSocPivot2Eq M 1 (Real.pi / 2)` alone do not force `M.rank = 1` or
`pmSoc01Eq M`. -/
theorem exists_posSemidef_pivot2_kimSocEq_not_kvl3 :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ,
      M.PosSemidef ∧
        kimSocPivot2Eq M 1 0 ∧ kimSocPivot2Eq M 1 (Real.pi / 2) ∧
        M.rank ≠ 1 ∧ ¬ pmSoc01Eq M := by
  let M : Matrix (Fin 3) (Fin 3) ℂ :=
    voltageOuter3 ![1, 0, 0] + voltageOuter3 ![0, 1, 0]
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Matrix.posSemidef_vecMulVec_self_star _).add
      (Matrix.posSemidef_vecMulVec_self_star _)
  · simp [kimSocPivot2Eq_def, frobFormPivot2_def, M, voltageOuter3_apply]
  · simp [kimSocPivot2Eq_def, frobFormPivot2_def, M, voltageOuter3_apply]
  · intro hrank
    let v₀ : Fin 3 → ℂ := M.mulVecLin (Pi.single 0 1)
    let v₁ : Fin 3 → ℂ := M.mulVecLin (Pi.single 1 1)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h00 : v₀ 0 = 0 := congrFun h0 0
      simp [v₀, M, Matrix.mulVec_single, voltageOuter3_apply] at h00
    have hspan_le : Submodule.span ℂ {v₀} ≤ LinearMap.range M.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Pi.single 0 1, rfl⟩)
    have hfin_eq :
        Module.finrank ℂ (Submodule.span ℂ {v₀}) =
          Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
      rw [finrank_span_singleton hv₀_ne]
      exact hrank.symm
    have hrange_eq : Submodule.span ℂ {v₀} = LinearMap.range M.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hspan_le hfin_eq
    have hv₁_mem : v₁ ∈ Submodule.span ℂ {v₀} := by
      rw [hrange_eq]
      exact ⟨Pi.single 1 1, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₁_mem
    have hc0 : c * v₀ 0 = v₁ 0 := by
      simpa [smul_eq_mul] using congrFun hc 0
    have hc1 : c * v₀ 1 = v₁ 1 := by
      simpa [smul_eq_mul] using congrFun hc 1
    simp [v₀, v₁, M, Matrix.mulVec_single, voltageOuter3_apply] at hc0 hc1
  · simp [pmSoc01Eq_def, M, voltageOuter3_apply]

end InsufficiencyWitnesses

end Papers.arxiv_2104_06695
