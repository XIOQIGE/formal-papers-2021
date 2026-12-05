module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Kaicher, "Low-rank decomposition
   for quantum simulations with complex basis functions", arXiv:2109.09404 (v1),
   https://arxiv.org/abs/2109.09404. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09404.Defs
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral Decomposition of the Flattened Interaction Tensor

This module formalizes the real orthogonal diagonalization of the flattened two-body interaction
tensor, the vanishing of symmetric–antisymmetric cross terms under eight-fold symmetry, a
transpose-adapted orthogonal diagonalization whose reshaped slices have pure parity (either
symmetric or skew-symmetric), and the complex unitary diagonalization of the resulting symmetric
and antisymmetric slices.

## Main declarations

- `Papers.arxiv_2109_09404.exists_orthogonal_diag_of_isSymm`
- `Papers.arxiv_2109_09404.flattenTensor_orthogonal_diag`
- `Papers.arxiv_2109_09404.eq_sum_unflattenSlice_of_diag`
- `Papers.arxiv_2109_09404.normalOrderedTwoBodyOp_eq_sum_unflattenSlice`
- `Papers.arxiv_2109_09404.cross_term_sum_eq_zero`
- `Papers.arxiv_2109_09404.eq_sum_symPart_add_skewPart`
- `Papers.arxiv_2109_09404.exists_transposeAdapted_orthogonal_diag`
- `Papers.arxiv_2109_09404.eq_sum_partition_of_pure_parity`
- `Papers.arxiv_2109_09404.normalOrderedTwoBodyOp_eq_sym_add_skew`
- `Papers.arxiv_2109_09404.exists_unitary_diag_of_isSymm`
- `Papers.arxiv_2109_09404.exists_unitary_diag_of_skew`

## Source correspondence

- `kaicher_JMP_submission_1.tex` (`arXiv:2109.09404v1`):
  - Repaired Eq. `\eqref{p1079}`: `exists_orthogonal_diag_of_isSymm`,
    `flattenTensor_orthogonal_diag`.
  - Eqs. `\eqref{p1080}`, `\eqref{p1082}`, `\eqref{p1083}`: `eq_sum_unflattenSlice_of_diag`,
    `normalOrderedTwoBodyOp_eq_sum_unflattenSlice`.
  - Eq. `\eqref{p1086}` and cross-term cancellation: `cross_term_sum_eq_zero`,
    `eq_sum_symPart_add_skewPart`.
  - Repaired transpose-adapted diagonalization and Eqs. `\eqref{p1087}`–`\eqref{p1088}`:
    `exists_transposeAdapted_orthogonal_diag`, `eq_sum_partition_of_pure_parity`,
    `normalOrderedTwoBodyOp_eq_sym_add_skew`.
  - Eqs. `\eqref{p1089}`–`\eqref{p1090}`: `exists_unitary_diag_of_isSymm`,
    `exists_unitary_diag_of_skew`.

## Formalization Notes

- Source Eq. `\eqref{p1079}` asserts that the diagonal matrix $\Sigma^{[h]}$ has non-negative
  real entries; real symmetry of `flattenTensor h` yields real eigenvalues without guaranteed
  non-negativity, so `exists_orthogonal_diag_of_isSymm` and `flattenTensor_orthogonal_diag` state
  `σ : _ → ℝ` without a non-negativity constraint.
- The literal construction of Eq. `\eqref{p1079}` via arbitrary spectral diagonalization does not
  guarantee pure-parity slices $O_L^{[h]}$; `exists_transposeAdapted_orthogonal_diag` supplies a
  transpose-adapted orthogonal eigenbasis so that every slice has pure parity and `L_S`, `L_A`
  form a disjoint partition of `Finset.univ`.
-/

public section

namespace Papers.arxiv_2109_09404

open scoped BigOperators Matrix

section TensorSymmetry

private lemma flattenTensor_isSymm {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) :
    (flattenTensor h).IsSymm := by
  obtain ⟨h1, h2, _⟩ := (isEightfoldSymmetric_iff h).mp hh
  ext ⟨q, r⟩ ⟨p, s⟩
  simp only [Matrix.transpose_apply, flattenTensor_apply]
  rw [h1 p q r s, h2 q p r s, neg_neg]

private lemma flattenTensor_swap_transpose {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h)
    (p s q r : Fin N) :
    flattenTensor h (p, s) (q, r) = flattenTensor h (s, p) (r, q) := by
  obtain ⟨_, _, h3⟩ := (isEightfoldSymmetric_iff h).mp hh
  simp only [flattenTensor_apply]
  exact h3 p q r s

end TensorSymmetry

section OrthogonalDiagonalization

/-- A real symmetric matrix is orthogonally diagonalizable over `ℝ` with real eigenvalues. -/
theorem exists_orthogonal_diag_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) :
    ∃ (O : Matrix.orthogonalGroup n ℝ) (σ : n → ℝ),
      M = (O : Matrix n n ℝ) * Matrix.diagonal σ * (O : Matrix n n ℝ)ᵀ := by
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let U := hH.eigenvectorUnitary
  have hU_orth : (U : Matrix n n ℝ) * (U : Matrix n n ℝ)ᵀ = 1 := by
    have hmul := U.prop.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmul
  let O : Matrix.orthogonalGroup n ℝ :=
    ⟨(U : Matrix n n ℝ), (Matrix.mem_orthogonalGroup_iff n ℝ).mpr hU_orth⟩
  refine ⟨O, hH.eigenvalues, ?_⟩
  have hspec := hH.spectral_theorem
  simpa [O, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec

/-- The flattened matrix `flattenTensor h` of an eight-fold symmetric interaction tensor is
orthogonally diagonalizable over `ℝ`. -/
theorem flattenTensor_orthogonal_diag {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) :
    ∃ (O : Matrix.orthogonalGroup (Fin N × Fin N) ℝ) (σ : Fin N × Fin N → ℝ),
      flattenTensor h = (O : Matrix _ _ ℝ) * Matrix.diagonal σ * (O : Matrix _ _ ℝ)ᵀ :=
  exists_orthogonal_diag_of_isSymm (flattenTensor_isSymm hh)

end OrthogonalDiagonalization

section SliceExpansion

/-- Entrywise expansion of `h` in terms of an orthogonal diagonalization `O * diagonal σ * Oᵀ`
of `flattenTensor h` and the reshaped slices `unflattenSlice O L`. -/
theorem eq_sum_unflattenSlice_of_diag {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    {O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} {σ : Fin N × Fin N → ℝ}
    (hdiag : flattenTensor h = O * Matrix.diagonal σ * Oᵀ) (p q r s : Fin N) :
    h p q r s =
      ∑ L : Fin N × Fin N, σ L * unflattenSlice O L p s * unflattenSlice O L q r := by
  have hEntry := congrFun (congrFun hdiag (p, s)) (q, r)
  rw [flattenTensor_apply] at hEntry
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    unflattenSlice_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hEntry ⊢
  rw [hEntry]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  ring

/-- Expression of the normal-ordered two-body operator in terms of the reshaped slices
`unflattenSlice O L` associated with a diagonalization of `flattenTensor h`. -/
theorem normalOrderedTwoBodyOp_eq_sum_unflattenSlice {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] (c : Fin N → A)
    {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    {O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} {σ : Fin N × Fin N → ℝ}
    (hdiag : flattenTensor h = O * Matrix.diagonal σ * Oᵀ) :
    normalOrderedTwoBodyOp c (fun p q r s ↦ (h p q r s : ℂ)) =
      (1 / 2 : ℂ) • ∑ L : Fin N × Fin N, (σ L : ℂ) •
        ((∑ p : Fin N, ∑ s : Fin N, (unflattenSlice O L p s : ℂ) • (star (c p) * c s)) *
          (∑ q : Fin N, ∑ r : Fin N, (unflattenSlice O L q r : ℂ) • (star (c q) * c r))) := by
  rw [normalOrderedTwoBodyOp_def]
  congr 1
  have hRHS :
      (∑ L : Fin N × Fin N, (σ L : ℂ) •
        ((∑ p : Fin N, ∑ s : Fin N, (unflattenSlice O L p s : ℂ) • (star (c p) * c s)) *
          (∑ q : Fin N, ∑ r : Fin N, (unflattenSlice O L q r : ℂ) • (star (c q) * c r)))) =
      ∑ L : Fin N × Fin N, ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, ∑ s : Fin N,
        ((σ L : ℂ) * (unflattenSlice O L p s : ℂ) * (unflattenSlice O L q r : ℂ)) •
          (star (c p) * c s * star (c q) * c r) := by
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_mul_smul_comm, smul_smul]
    simp only [mul_assoc]
  rw [hRHS]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [eq_sum_unflattenSlice_of_diag hdiag p q r s]
  push_cast
  rw [Finset.sum_smul]

end SliceExpansion

section CrossTermCancellation

/-- The symmetric–antisymmetric cross terms in the slice expansion of an eight-fold symmetric
interaction tensor sum to zero. -/
theorem cross_term_sum_eq_zero {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h)
    {O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} {σ : Fin N × Fin N → ℝ}
    (hdiag : flattenTensor h = O * Matrix.diagonal σ * Oᵀ) (p q r s : Fin N) :
    ∑ L : Fin N × Fin N, σ L *
      (symPart (unflattenSlice O L) p s * skewPart (unflattenSlice O L) q r +
        skewPart (unflattenSlice O L) p s * symPart (unflattenSlice O L) q r) = 0 := by
  have h1 := eq_sum_unflattenSlice_of_diag hdiag p q r s
  have h2 := eq_sum_unflattenSlice_of_diag hdiag s r q p
  have heq : h p q r s = h s r q p := by
    simpa [flattenTensor_apply] using flattenTensor_swap_transpose hh p s q r
  have hsub :
      ∑ L : Fin N × Fin N,
        (σ L * unflattenSlice O L p s * unflattenSlice O L q r -
          σ L * unflattenSlice O L s p * unflattenSlice O L r q) = 0 := by
    rw [Finset.sum_sub_distrib, ← h1, ← h2, heq, sub_self]
  have hterm : ∀ L : Fin N × Fin N,
      σ L * unflattenSlice O L p s * unflattenSlice O L q r -
        σ L * unflattenSlice O L s p * unflattenSlice O L r q =
      2 * (σ L * (symPart (unflattenSlice O L) p s * skewPart (unflattenSlice O L) q r +
        skewPart (unflattenSlice O L) p s * symPart (unflattenSlice O L) q r)) := by
    intro L
    simp only [symPart_apply, skewPart_apply]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hsub
  exact (mul_eq_zero.mp hsub).resolve_left (by norm_num)

/-- Decomposition of an eight-fold symmetric tensor `h` into symmetric-slice and skew-slice
contributions (with vanishing cross terms). -/
theorem eq_sum_symPart_add_skewPart {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h)
    {O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} {σ : Fin N × Fin N → ℝ}
    (hdiag : flattenTensor h = O * Matrix.diagonal σ * Oᵀ) (p q r s : Fin N) :
    h p q r s =
      ∑ L : Fin N × Fin N,
        σ L * symPart (unflattenSlice O L) p s * symPart (unflattenSlice O L) q r +
      ∑ L : Fin N × Fin N,
        σ L * skewPart (unflattenSlice O L) p s * skewPart (unflattenSlice O L) q r := by
  have hmain := eq_sum_unflattenSlice_of_diag hdiag p q r s
  have hcross := cross_term_sum_eq_zero hh hdiag p q r s
  have hsplit : ∀ L : Fin N × Fin N,
      σ L * unflattenSlice O L p s * unflattenSlice O L q r =
        σ L * symPart (unflattenSlice O L) p s * symPart (unflattenSlice O L) q r +
          σ L * skewPart (unflattenSlice O L) p s * skewPart (unflattenSlice O L) q r +
          σ L * (symPart (unflattenSlice O L) p s * skewPart (unflattenSlice O L) q r +
            skewPart (unflattenSlice O L) p s * symPart (unflattenSlice O L) q r) := by
    intro L
    have hps : unflattenSlice O L p s =
        symPart (unflattenSlice O L) p s + skewPart (unflattenSlice O L) p s := by
      have := congrFun (congrFun (symPart_add_skewPart (unflattenSlice O L)) p) s
      simpa using this.symm
    have hqr : unflattenSlice O L q r =
        symPart (unflattenSlice O L) q r + skewPart (unflattenSlice O L) q r := by
      have := congrFun (congrFun (symPart_add_skewPart (unflattenSlice O L)) q) r
      simpa using this.symm
    rw [hps, hqr]
    ring
  rw [hmain]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hcross, add_zero]

end CrossTermCancellation

section TransposeAdaptedDiagonalization

private noncomputable def transposeOp (N : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin N) where
  toFun x := WithLp.toLp 2 (fun ps : Fin N × Fin N ↦ x ps.swap)
  map_add' x y := by ext ps; rfl
  map_smul' r x := by ext ps; rfl

private lemma transposeOp_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin N))
    (ps : Fin N × Fin N) :
    transposeOp N x ps = x ps.swap :=
  rfl

private lemma transposeOp_involutive {N : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin N)) :
    transposeOp N (transposeOp N x) = x := by
  ext ps
  simp [transposeOp_apply]

private lemma transposeOp_isSymmetric (N : ℕ) : (transposeOp N).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, transposeOp_apply]
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) (fun ps ↦ y ps * x ps.swap)]
  refine Finset.sum_congr rfl fun ps _ ↦ ?_
  simp [Equiv.prodComm_apply]

private noncomputable def symSub (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N × Fin N)) :=
  LinearMap.ker (transposeOp N - LinearMap.id)

private noncomputable def skewSub (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N × Fin N)) :=
  LinearMap.ker (transposeOp N + LinearMap.id)

private lemma mem_symSub_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N × Fin N)} :
    x ∈ symSub N ↔ transposeOp N x = x := by
  simp [symSub, LinearMap.mem_ker, sub_eq_zero]

private lemma mem_skewSub_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N × Fin N)} :
    x ∈ skewSub N ↔ transposeOp N x = -x := by
  simp [skewSub, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]

private lemma inner_eq_zero_of_symSub_skewSub {N : ℕ}
    {x y : EuclideanSpace ℝ (Fin N × Fin N)} (hx : x ∈ symSub N) (hy : y ∈ skewSub N) :
    @inner ℝ _ _ x y = 0 := by
  have hx' : transposeOp N x = x := mem_symSub_iff.mp hx
  have hy' : transposeOp N y = -y := mem_skewSub_iff.mp hy
  have hsym := transposeOp_isSymmetric N x y
  rw [hx', hy', inner_neg_right] at hsym
  linarith

private lemma symSub_sup_skewSub_eq_top (N : ℕ) : symSub N ⊔ skewSub N = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  let xS : EuclideanSpace ℝ (Fin N × Fin N) := (1 / 2 : ℝ) • (x + transposeOp N x)
  let xA : EuclideanSpace ℝ (Fin N × Fin N) := (1 / 2 : ℝ) • (x - transposeOp N x)
  have hxS : xS ∈ symSub N := by
    rw [mem_symSub_iff]
    simp only [xS, map_smul, map_add, transposeOp_involutive, add_comm]
  have hxA : xA ∈ skewSub N := by
    rw [mem_skewSub_iff]
    ext ps
    simp only [xA, transposeOp_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
      smul_eq_mul]
    have hinv := congrArg (fun v : EuclideanSpace ℝ (Fin N × Fin N) ↦ v ps)
      (transposeOp_involutive x)
    simp only [transposeOp_apply] at hinv
    linarith [hinv]
  have hsum : xS + xA = x := by
    ext ps
    simp only [xS, xA, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [← hsum]
  exact Submodule.add_mem_sup hxS hxA

private lemma symSub_inf_skewSub_eq_bot (N : ℕ) : symSub N ⊓ skewSub N = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x ⟨hxS, hxA⟩
  have hx1 : transposeOp N x = x := mem_symSub_iff.mp hxS
  have hx2 : transposeOp N x = -x := mem_skewSub_iff.mp hxA
  have hx0 : x + x = 0 := by
    calc
      x + x = x + transposeOp N x := by rw [hx1]
      _ = x + -x := by rw [hx2]
      _ = 0 := add_neg_cancel x
  ext ps
  have hps := congrArg (fun v : EuclideanSpace ℝ (Fin N × Fin N) ↦ v ps) hx0
  simp only [PiLp.add_apply, PiLp.zero_apply] at hps
  change x ps = (0 : EuclideanSpace ℝ (Fin N × Fin N)) ps
  rw [PiLp.zero_apply]
  linarith

private lemma finrank_symSub_add_skewSub (N : ℕ) :
    Module.finrank ℝ (symSub N) + Module.finrank ℝ (skewSub N) =
      Fintype.card (Fin N × Fin N) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (symSub N) (skewSub N)
  rw [symSub_sup_skewSub_eq_top, symSub_inf_skewSub_eq_bot, finrank_top, finrank_bot,
    add_zero, finrank_euclideanSpace] at h
  exact h.symm

private lemma toEuclideanLin_comm_transposeOp {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h)
    (x : EuclideanSpace ℝ (Fin N × Fin N)) :
    (flattenTensor h).toEuclideanLin (transposeOp N x) =
      transposeOp N ((flattenTensor h).toEuclideanLin x) := by
  ext ⟨p, s⟩
  simp only [Matrix.toLpLin_apply, transposeOp_apply, Prod.swap_prod_mk, Matrix.mulVec,
    dotProduct]
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))
    (fun qr ↦ flattenTensor h (p, s) qr * x qr.swap)]
  refine Finset.sum_congr rfl fun ⟨q, r⟩ _ ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [flattenTensor_swap_transpose hh s p q r]

private lemma toEuclideanLin_mem_symSub {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h)
    ⦃x : EuclideanSpace ℝ (Fin N × Fin N)⦄ (hx : x ∈ symSub N) :
    (flattenTensor h).toEuclideanLin x ∈ symSub N := by
  rw [mem_symSub_iff] at hx ⊢
  rw [← toEuclideanLin_comm_transposeOp hh, hx]

private lemma toEuclideanLin_mem_skewSub {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h)
    ⦃x : EuclideanSpace ℝ (Fin N × Fin N)⦄ (hx : x ∈ skewSub N) :
    (flattenTensor h).toEuclideanLin x ∈ skewSub N := by
  rw [mem_skewSub_iff] at hx ⊢
  rw [← toEuclideanLin_comm_transposeOp hh, hx, map_neg]

/-- Transpose-adapted orthogonal diagonalization of `flattenTensor h`: there exists a real
orthogonal eigenbasis of `flattenTensor h` whose reshaped columns `unflattenSlice O L` each have
pure parity (`skewPart = 0` or `symPart = 0`), partitioning `Fin N × Fin N` into disjoint index
sets `L_S` and `L_A`. -/
theorem exists_transposeAdapted_orthogonal_diag {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ} (hh : IsEightfoldSymmetric h) :
    ∃ (O : Matrix.orthogonalGroup (Fin N × Fin N) ℝ) (σ : Fin N × Fin N → ℝ),
      flattenTensor h = (O : Matrix _ _ ℝ) * Matrix.diagonal σ * (O : Matrix _ _ ℝ)ᵀ ∧
        (∀ L, skewPart (unflattenSlice (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) L) = 0 ∨
          symPart (unflattenSlice (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) L) = 0) ∧
        Disjoint
          (@Finset.filter _ (fun L ↦
            symPart (unflattenSlice (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) L) ≠ 0)
            (Classical.decPred _) Finset.univ)
          (@Finset.filter _ (fun L ↦
            skewPart (unflattenSlice (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) L) ≠ 0)
            (Classical.decPred _) Finset.univ) ∧
        (@Finset.filter _ (fun L ↦
            symPart (unflattenSlice (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) L) ≠ 0)
            (Classical.decPred _) Finset.univ) ∪
          (@Finset.filter _ (fun L ↦
            skewPart (unflattenSlice (O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) L) ≠ 0)
            (Classical.decPred _) Finset.univ) =
            Finset.univ := by
  classical
  let T := (flattenTensor h).toEuclideanLin
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr
      (flattenTensor_isSymm hh))
  have hInvS : ∀ ⦃v⦄, v ∈ symSub N → T v ∈ symSub N := toEuclideanLin_mem_symSub hh
  have hInvA : ∀ ⦃v⦄, v ∈ skewSub N → T v ∈ skewSub N := toEuclideanLin_mem_skewSub hh
  let TS := T.restrict hInvS
  let TA := T.restrict hInvA
  have hTS_symm : TS.IsSymmetric := hT_symm.restrict_invariant hInvS
  have hTA_symm : TA.IsSymmetric := hT_symm.restrict_invariant hInvA
  let bS := hTS_symm.eigenvectorBasis (rfl : Module.finrank ℝ (symSub N) = _)
  let evS := hTS_symm.eigenvalues (rfl : Module.finrank ℝ (symSub N) = _)
  let bA := hTA_symm.eigenvectorBasis (rfl : Module.finrank ℝ (skewSub N) = _)
  let evA := hTA_symm.eigenvalues (rfl : Module.finrank ℝ (skewSub N) = _)
  have hcard : Fintype.card (Fin (Module.finrank ℝ (symSub N)) ⊕
      Fin (Module.finrank ℝ (skewSub N))) = Fintype.card (Fin N × Fin N) := by
    simp [finrank_symSub_add_skewSub]
  let e := Fintype.equivOfCardEq hcard
  let vec : Fin (Module.finrank ℝ (symSub N)) ⊕ Fin (Module.finrank ℝ (skewSub N)) →
      EuclideanSpace ℝ (Fin N × Fin N) :=
    Sum.elim (fun i ↦ (bS i : EuclideanSpace ℝ (Fin N × Fin N)))
      (fun j ↦ (bA j : EuclideanSpace ℝ (Fin N × Fin N)))
  let val : Fin (Module.finrank ℝ (symSub N)) ⊕ Fin (Module.finrank ℝ (skewSub N)) → ℝ :=
    Sum.elim evS evA
  let col : Fin N × Fin N → EuclideanSpace ℝ (Fin N × Fin N) := vec ∘ e.symm
  let σ : Fin N × Fin N → ℝ := val ∘ e.symm
  let O₀ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ := Matrix.of fun x L ↦ col L x
  have hvec_inner : ∀ u v, @inner ℝ _ _ (vec u) (vec v) = if u = v then 1 else 0 := by
    intro u v
    rcases u with i | j <;> rcases v with i' | j'
    · simp only [vec, Sum.elim_inl, Sum.inl.injEq]
      exact orthonormal_iff_ite.mp bS.orthonormal i i'
    · simp only [vec, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, ↓reduceIte]
      exact inner_eq_zero_of_symSub_skewSub (bS i).2 (bA j').2
    · simp only [vec, Sum.elim_inr, Sum.elim_inl, Sum.inr_ne_inl, ↓reduceIte]
      rw [real_inner_comm]
      exact inner_eq_zero_of_symSub_skewSub (bS i').2 (bA j).2
    · simp only [vec, Sum.elim_inr, Sum.inr.injEq]
      exact orthonormal_iff_ite.mp bA.orthonormal j j'
  have hOtO : O₀ᵀ * O₀ = 1 := by
    ext L₁ L₂
    have hdot : (O₀ᵀ * O₀) L₁ L₂ = @inner ℝ _ _ (col L₁) (col L₂) := by
      simp only [O₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hdot]
    simp only [col, Function.comp_apply, hvec_inner, e.symm.apply_eq_iff_eq, Matrix.one_apply]
  have hO₀_mem : O₀ ∈ Matrix.orthogonalGroup (Fin N × Fin N) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N × Fin N) ℝ).mpr hOtO
  have hOOt : O₀ * O₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin N × Fin N) ℝ).mp hO₀_mem
  have hT_col : ∀ L, T (col L) = σ L • col L := by
    intro L
    simp only [col, σ, Function.comp_apply]
    rcases hu : e.symm L with i | j
    · simp only [vec, val, Sum.elim_inl]
      have hsub := hTS_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ (symSub N) = _) i
      have hval := congrArg (Subtype.val : symSub N → EuclideanSpace ℝ (Fin N × Fin N)) hsub
      simpa only [TS, LinearMap.restrict_apply, SetLike.val_smul, bS, evS,
        RCLike.ofReal_real_eq_id, id_eq] using hval
    · simp only [vec, val, Sum.elim_inr]
      have hsub := hTA_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ (skewSub N) = _) j
      have hval := congrArg (Subtype.val : skewSub N → EuclideanSpace ℝ (Fin N × Fin N)) hsub
      simpa only [TA, LinearMap.restrict_apply, SetLike.val_smul, bA, evA,
        RCLike.ofReal_real_eq_id, id_eq] using hval
  have hmul : flattenTensor h * O₀ = O₀ * Matrix.diagonal σ := by
    ext x L
    have hx := congrFun (congrArg WithLp.ofLp (hT_col L)) x
    simp only [T, O₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    rw [hx, mul_comm]
  have hdiag : flattenTensor h = O₀ * Matrix.diagonal σ * O₀ᵀ := by
    calc
      flattenTensor h = flattenTensor h * (O₀ * O₀ᵀ) := by rw [hOOt, Matrix.mul_one]
      _ = (flattenTensor h * O₀) * O₀ᵀ := by rw [Matrix.mul_assoc]
      _ = O₀ * Matrix.diagonal σ * O₀ᵀ := by rw [hmul]
  have hpure : ∀ L, skewPart (unflattenSlice O₀ L) = 0 ∨ symPart (unflattenSlice O₀ L) = 0 := by
    intro L
    rcases hu : e.symm L with i | j
    · left
      have hmem : col L ∈ symSub N := by
        simp [col, hu, vec]
      have hsym := mem_symSub_iff.mp hmem
      ext p s
      have hps := congrFun (congrArg WithLp.ofLp hsym) (p, s)
      simp only [transposeOp_apply, Prod.swap_prod_mk] at hps
      simp only [skewPart_apply, unflattenSlice_apply, O₀, Matrix.of_apply, Matrix.zero_apply]
      rw [hps]
      ring
    · right
      have hmem : col L ∈ skewSub N := by
        simp [col, hu, vec]
      have hskew := mem_skewSub_iff.mp hmem
      ext p s
      have hps := congrFun (congrArg WithLp.ofLp hskew) (p, s)
      simp only [transposeOp_apply, Prod.swap_prod_mk, PiLp.neg_apply] at hps
      simp only [symPart_apply, unflattenSlice_apply, O₀, Matrix.of_apply, Matrix.zero_apply]
      rw [hps]
      ring
  let O : Matrix.orthogonalGroup (Fin N × Fin N) ℝ := ⟨O₀, hO₀_mem⟩
  refine ⟨O, σ, hdiag, hpure, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro L hLS hLA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hLS hLA
    rcases hpure L with hsk | hsy
    · exact hLA hsk
    · exact hLS hsy
  · ext L
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_contra! hboth
    have hslice : unflattenSlice O₀ L = 0 := by
      rw [← symPart_add_skewPart (unflattenSlice O₀ L), hboth.1, hboth.2, add_zero]
    have hcol : (O₀ᵀ * O₀) L L = 1 := by rw [hOtO, Matrix.one_apply_eq]
    have hzero : (O₀ᵀ * O₀) L L = 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun ⟨p, s⟩ _ ↦ ?_
      have hps := congrFun (congrFun hslice p) s
      simp only [unflattenSlice_apply, Matrix.zero_apply] at hps
      simp [hps]
    linarith

/-- Partitioned slice expansion of `h` over pure-parity index sets `L_S` (symmetric slices) and
`L_A` (skew-symmetric slices). -/
theorem eq_sum_partition_of_pure_parity {N : ℕ}
    {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    {O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} {σ : Fin N × Fin N → ℝ}
    {L_S L_A : Finset (Fin N × Fin N)}
    (hdiag : flattenTensor h = O * Matrix.diagonal σ * Oᵀ)
    (hS : ∀ L ∈ L_S, skewPart (unflattenSlice O L) = 0)
    (hA : ∀ L ∈ L_A, symPart (unflattenSlice O L) = 0)
    (hdisj : Disjoint L_S L_A)
    (hunion : L_S ∪ L_A = Finset.univ)
    (p q r s : Fin N) :
    h p q r s =
      ∑ L ∈ L_S, σ L * symPart (unflattenSlice O L) p s * symPart (unflattenSlice O L) q r +
        ∑ L ∈ L_A,
          σ L * skewPart (unflattenSlice O L) p s * skewPart (unflattenSlice O L) q r := by
  rw [eq_sum_unflattenSlice_of_diag hdiag p q r s, ← hunion, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hEq : unflattenSlice O L = symPart (unflattenSlice O L) := by
      conv_lhs => rw [← symPart_add_skewPart (unflattenSlice O L), hS L hL, add_zero]
    conv_lhs => rw [hEq]
  · refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hEq : unflattenSlice O L = skewPart (unflattenSlice O L) := by
      conv_lhs => rw [← symPart_add_skewPart (unflattenSlice O L), hA L hL, zero_add]
    conv_lhs => rw [hEq]

/-- Operator-level split of `normalOrderedTwoBodyOp` over the symmetric index set `L_S` and
antisymmetric index set `L_A`. -/
theorem normalOrderedTwoBodyOp_eq_sym_add_skew {N : ℕ} {A : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] (c : Fin N → A)
    {h : Fin N → Fin N → Fin N → Fin N → ℝ}
    {O : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ} {σ : Fin N × Fin N → ℝ}
    {L_S L_A : Finset (Fin N × Fin N)}
    (hdiag : flattenTensor h = O * Matrix.diagonal σ * Oᵀ)
    (hS : ∀ L ∈ L_S, skewPart (unflattenSlice O L) = 0)
    (hA : ∀ L ∈ L_A, symPart (unflattenSlice O L) = 0)
    (hdisj : Disjoint L_S L_A)
    (hunion : L_S ∪ L_A = Finset.univ) :
    normalOrderedTwoBodyOp c (fun p q r s ↦ (h p q r s : ℂ)) =
      (1 / 2 : ℂ) • ∑ L ∈ L_S, (σ L : ℂ) •
        ((∑ p : Fin N, ∑ s : Fin N,
            (symPart (unflattenSlice O L) p s : ℂ) • (star (c p) * c s)) *
          (∑ q : Fin N, ∑ r : Fin N,
            (symPart (unflattenSlice O L) q r : ℂ) • (star (c q) * c r))) +
      (1 / 2 : ℂ) • ∑ L ∈ L_A, (σ L : ℂ) •
        ((∑ p : Fin N, ∑ s : Fin N,
            (skewPart (unflattenSlice O L) p s : ℂ) • (star (c p) * c s)) *
          (∑ q : Fin N, ∑ r : Fin N,
            (skewPart (unflattenSlice O L) q r : ℂ) • (star (c q) * c r))) := by
  rw [normalOrderedTwoBodyOp_eq_sum_unflattenSlice c hdiag, ← hunion, Finset.sum_union hdisj,
    smul_add]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hEq : unflattenSlice O L = symPart (unflattenSlice O L) := by
      conv_lhs => rw [← symPart_add_skewPart (unflattenSlice O L), hS L hL, add_zero]
    conv_lhs => rw [hEq]
  · congr 1
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hEq : unflattenSlice O L = skewPart (unflattenSlice O L) := by
      conv_lhs => rw [← symPart_add_skewPart (unflattenSlice O L), hA L hL, zero_add]
    conv_lhs => rw [hEq]

end TransposeAdaptedDiagonalization

section ComplexUnitaryDiagonalization

/-- A real symmetric matrix embedded into `ℂ` admits a unitary diagonalization with real
eigenvalues. -/
theorem exists_unitary_diag_of_isSymm {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm) :
    ∃ (U : Matrix.unitaryGroup (Fin N) ℂ) (d : Fin N → ℝ),
      S.map Complex.ofReal =
        (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun a ↦ (d a : ℂ)) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  have hH : (S.map Complex.ofReal).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr hS).map Complex.ofReal fun r ↦ by simp
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_⟩
  have hspec := hH.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    using hspec

/-- A real skew-symmetric matrix embedded into `ℂ` admits a unitary diagonalization with purely
imaginary eigenvalues `-(Complex.I * (d a : ℂ))`. -/
theorem exists_unitary_diag_of_skew {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = -A) :
    ∃ (U : Matrix.unitaryGroup (Fin N) ℂ) (d : Fin N → ℝ),
      A.map Complex.ofReal =
        (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun a ↦ -(Complex.I * (d a : ℂ))) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
  let H : Matrix (Fin N) (Fin N) ℂ := Complex.I • A.map Complex.ofReal
  have hH : H.IsHermitian := by
    ext p q
    simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have hqp : A q p = -A p q := by
      have := congrFun (congrFun hA p) q
      simpa [Matrix.transpose_apply] using this
    rw [hqp]
    simp only [Complex.ofReal_neg]
    ring
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_⟩
  have hspec := hH.spectral_theorem
  have hspec' :
      H = (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun a ↦ (hH.eigenvalues a : ℂ)) *
        (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hspec
  have hmulI := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (-Complex.I) • M) hspec'
  have hL : (-Complex.I) • H = A.map Complex.ofReal := by
    simp [H, smul_smul, Complex.I_mul_I]
  have hR :
      (-Complex.I) • ((hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun a ↦ (hH.eigenvalues a : ℂ)) *
        (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
      (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun a ↦ -(Complex.I * (hH.eigenvalues a : ℂ))) *
        (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 1
    congr 1
    ext p q
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hL, hR] at hmulI
  exact hmulI

end ComplexUnitaryDiagonalization

end Papers.arxiv_2109_09404
