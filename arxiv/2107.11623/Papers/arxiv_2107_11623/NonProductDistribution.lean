/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Goud Boddu, Rahul Jain, Han-Hsuan
   Lin, "On relating one-way classical and quantum communication complexities",
   arXiv:2107.11623, https://arxiv.org/abs/2107.11623, DOI:
   https://doi.org/10.22331/q-2023-05-22-1010. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11623.Preliminaries
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2: Non-Product Distribution Relation via Classical Shadows and Column Sparsity

This module formalizes Section 4 and Theorem 2 of
Boddu, Jain, and Lin (`arXiv:2107.11623`):

For any partial Boolean function `f : X × Y → {0, 1, ⊥}`, any (possibly non-product) distribution
`μ` supported on `f⁻¹(0) ∪ f⁻¹(1)`, and any `ε, η > 0` with `ε/η + η < 0.5`:
$$\sfR^{1,\mu}_{3\eta}(f) = O\left(\frac{\sfcs(f)}{\eta^3} \sfQ^{1,\mu}_\varepsilon(f)\right),$$
proved with an explicit universal constant (`C = 1000`, in fact `≤ 500`) valid uniformly over
all finite input spaces `X, Y`, partial Boolean functions `f`, distributions `μ`, and parameters
`ε, η` (including the edge cases `Q^{1,μ}_ε(f) = 0` and `CS(f) = 0`).

The proof follows Section 4 step by step:
1. Canonical purification of Alice's `a`-qubit states (`2a` qubits) and explicit two-outcome
   Naimark dilation into projective measurements (`2a + 1` qubits).
2. Subspace truncation `Ẽ^y_b = Proj(span {E^y_b |ψ^x⟩ : x ∈ S^y_b})` satisfying `Ẽ^y_b ≤ E^y_b`,
   exact trace equality on `x ∈ S^y_b`, and `‖Ẽ^y_b‖_F² = rank(Ẽ^y_b) ≤ |S^y_b|`.
3. Selecting `b_y` minimizing `|S^y_b|`, so `‖Ẽ^y_{b_y}‖_F² ≤ CS(f)`.
4. Classical shadow estimation (`fact11_classical_shadow`) of `Tr(Ẽ^y_{b_y} |ψ^x⟩⟨ψ^x|)` within
   additive error `η` and failure probability `η` using `T = O(CS(f) log(1/η) / η²)` copies.
5. Markov's inequality (`fact9_markov_inequality`) + thresholding at `0.5` yielding intermediate
   classical error `≤ 2η`.
6. JRS rejection-sampling compression (`fact8_jrs_message_compression`) compressing the shadow to
   `T (2a + 1) + ⌈log₂ max(1, ln(1/η))⌉ = O(CS(f) Q^{1,μ}_ε(f) / η³)` bits with total error `≤ 3η`.

All results are proved from first principles under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_11623

open Matrix Finset Cslib Cslib.Quantum Cslib.Probability
open PaperLib.Quantum PaperLib.Communication
open scoped MatrixOrder ComplexOrder Kronecker Cslib.Probability.PMF

/-! ### Step 1: Canonical Purification and Projective Two-Outcome Naimark Reduction -/

section PurificationNaimark

/-- Canonical purification of a density matrix `ρ` on `ℂ^ι` as a unit vector in `ℂ^(ι × ι)`. -/
private theorem exists_canonical_purification {ι : Type*} [Fintype ι]
    (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) :
    ∃ ψ : EuclideanSpace ℂ (ι × ι), ‖ψ‖ = 1 ∧
      partialTraceRight (pureState ψ) = ρ := by
  classical
  let hH := hρ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev := hH.eigenvalues
  let ψ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p : ι × ι ↦
    (Real.sqrt (ev p.2) : ℂ) * U p.1 p.2
  have hnorm_sq : ‖ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner (i : ι) :
        ∑ j : ι, ‖(Real.sqrt (ev j) : ℂ) * U i j‖ ^ 2 =
          ∑ j : ι, ev j * ‖U i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hρ.posSemidef.eigenvalues_nonneg j)]
    simp_rw [ψ, hinner]
    rw [Finset.sum_comm]
    have hcol (j : ι) : ∑ i : ι, ev j * ‖U i j‖ ^ 2 = ev j := by
      rw [← Finset.mul_sum]
      have hcol1 : ∑ i : ι, ‖U i j‖ ^ 2 = 1 := by
        have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
        have hj := congrArg Complex.re (congrFun (congrFun hUU j) j)
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.re_sum,
          Complex.one_re] at hj
        rw [← hj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      rw [hcol1, mul_one]
    simp_rw [hcol]
    have ht := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at ht
    exact Complex.ofReal_injective (by simpa [ev] using ht.symm)
  have hnorm : ‖ψ‖ = 1 := by
    have hnn := norm_nonneg ψ
    nlinarith [sq_nonneg (‖ψ‖ - 1)]
  refine ⟨ψ, hnorm, ?_⟩
  ext i₁ i₂
  simp only [partialTraceRight_apply, pureState_apply, ψ, star_mul]
  have hterm (j : ι) :
      (Real.sqrt (ev j) : ℂ) * U i₁ j * (star (U i₂ j) * star (Real.sqrt (ev j) : ℂ)) =
        U i₁ j * (ev j : ℂ) * star (U i₂ j) := by
    have hconj : star (Real.sqrt (ev j) : ℂ) = (Real.sqrt (ev j) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hconj]
    have hsq : (Real.sqrt (ev j) : ℂ) * (Real.sqrt (ev j) : ℂ) = (ev j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.posSemidef.eigenvalues_nonneg j)]
    calc
      _ = ((Real.sqrt (ev j) : ℂ) * (Real.sqrt (ev j) : ℂ)) * (U i₁ j * star (U i₂ j)) := by ring
      _ = (ev j : ℂ) * (U i₁ j * star (U i₂ j)) := by rw [hsq]
      _ = _ := by ring
  simp_rw [hterm]
  have hspec := congrFun (congrFun hH.spectral_theorem i₁) i₂
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_apply] at hspec
  simp only [Matrix.mul_diagonal, conjTranspose_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal] at hspec
  exact hspec.symm

/-- Every `a`-qubit unassisted `QuantumOneWay X Y Bool` protocol can be transformed into a
`(2 * a + 1)`-qubit pure-state, projective-measurement protocol with identical output probabilities
on every `(x, y)`. -/
private theorem to_pure_projective_protocol {X Y : Type*} (P : QuantumOneWay X Y Bool) :
    let n := 2 * P.msgQubits + 1
    ∃ (φ : X → EuclideanSpace ℂ (BitString n))
      (E : Y → POVM Bool (BitString n)),
      (∀ x, ‖φ x‖ = 1) ∧
      (∀ y b, (E y).effect b * (E y).effect b = (E y).effect b) ∧
      (∀ x y b, (E y).densityProb (pureState (φ x)) b =
        (P.bob y).densityProb (P.alice x) b) := by
  classical
  intro n
  -- Step A: Canonical purification of `P.alice x` on `BitString a × BitString a`.
  choose ψ hψ_norm hψ_pt using fun x ↦ exists_canonical_purification (P.alice x) (P.alice_density x)
  -- Step B: Extend each `P.bob y` to `BitString a × BitString a` via `E_b ⊗ 1`, then apply
  -- explicit two-outcome Naimark dilation on `(BitString a × BitString a) × Bool`.
  let bobExt (y : Y) : POVM Bool (BitString P.msgQubits × BitString P.msgQubits) :=
    { effect := fun b ↦
        (P.bob y).effect b ⊗ₖ (1 : Matrix (BitString P.msgQubits) (BitString P.msgQubits) ℂ)
      posSemidef := fun b ↦ ((P.bob y).posSemidef b).kronecker PosSemidef.one
      sum_effect := by
        rw [Fintype.sum_bool, ← add_kronecker, ← Fintype.sum_bool, (P.bob y).sum_effect,
          one_kronecker_one] }
  choose U hU_mem hU_eq using fun y ↦ PaperLib.Quantum.naimark_two_outcome_projective (bobExt y)
  -- Equivalence `(BitString a × BitString a) × Bool ≃ BitString (2 * a + 1)`.
  let eIdx : (BitString P.msgQubits × BitString P.msgQubits) × Bool ≃ BitString n :=
    Fintype.equivOfCardEq (by
      simp only [n, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [pow_add, pow_one, two_mul, pow_add])
  -- Pure state `φ x` is `|ψ x⟩ ⊗ |false⟩` reindexed along `eIdx`.
  let φ0 (x : X) : EuclideanSpace ℂ ((BitString P.msgQubits × BitString P.msgQubits) × Bool) :=
    WithLp.toLp 2 fun p ↦ if p.2 = false then (ψ x).ofLp p.1 else 0
  let φ (x : X) : EuclideanSpace ℂ (BitString n) :=
    WithLp.toLp 2 fun k ↦ (φ0 x).ofLp (eIdx.symm k)
  -- Projective POVM `E y` has effects `U_yᴴ (I ⊗ |b⟩⟨b|) U_y` reindexed along `eIdx`.
  let proj0 (b : Bool) : Matrix ((BitString P.msgQubits × BitString P.msgQubits) × Bool)
      ((BitString P.msgQubits × BitString P.msgQubits) × Bool) ℂ :=
    (1 : Matrix (BitString P.msgQubits × BitString P.msgQubits)
      (BitString P.msgQubits × BitString P.msgQubits) ℂ) ⊗ₖ Matrix.single b b (1 : ℂ)
  let E0 (y : Y) : POVM Bool ((BitString P.msgQubits × BitString P.msgQubits) × Bool) :=
    { effect := fun b ↦ (U y)ᴴ * proj0 b * U y
      posSemidef := fun b ↦ by
        have hp : (proj0 b).PosSemidef := PosSemidef.one.kronecker (by
          have h1 : Matrix.single b b (1 : ℂ) = (Matrix.single b b 1)ᴴ * Matrix.single b b 1 := by
            rw [conjTranspose_single, star_one, single_mul_single_same, one_mul]
          rw [h1]; exact posSemidef_conjTranspose_mul_self _)
        exact hp.conjTranspose_mul_mul_same (U y)
      sum_effect := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hsum : ∑ b : Bool, proj0 b = 1 := by
          ext ⟨p₁, b₁⟩ ⟨p₂, b₂⟩
          cases b₁ <;> cases b₂ <;>
            simp [proj0, kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply]
        rw [hsum, Matrix.mul_one]
        exact (mem_unitaryGroup_iff').mp (hU_mem y) }
  let E (y : Y) : POVM Bool (BitString n) := (E0 y).reindex eIdx
  refine ⟨φ, E, ?_, ?_, ?_⟩
  · intro x
    have hnorm0 : ‖φ0 x‖ = 1 := by
      have hsq : ‖φ0 x‖ ^ 2 = ‖ψ x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [φ0, Fintype.sum_bool, ite_true, Bool.true_eq_false, ite_false,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [hψ_norm x, one_pow] at hsq
      have hnn := norm_nonneg (φ0 x)
      nlinarith [sq_nonneg (‖φ0 x‖ - 1)]
    have hsq : ‖φ x‖ ^ 2 = ‖φ0 x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact eIdx.symm.sum_comp (fun p ↦ ‖(φ0 x).ofLp p‖ ^ 2)
    rw [hnorm0, one_pow] at hsq
    have hnn := norm_nonneg (φ x)
    nlinarith [sq_nonneg (‖φ x‖ - 1)]
  · intro y b
    have hUU : U y * (U y)ᴴ = 1 := (mem_unitaryGroup_iff).mp (hU_mem y)
    have hp2 : proj0 b * proj0 b = proj0 b := by
      simp only [proj0, ← mul_kronecker_mul, single_mul_single_same, mul_one]
    have hE0_sq : (E0 y).effect b * (E0 y).effect b = (E0 y).effect b := by
      simp only [E0, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U y) (U y)ᴴ, hUU, Matrix.one_mul, ← Matrix.mul_assoc (proj0 b),
        hp2]
    have hsub_mul (A B : Matrix ((BitString P.msgQubits × BitString P.msgQubits) × Bool)
        ((BitString P.msgQubits × BitString P.msgQubits) × Bool) ℂ) :
        A.submatrix eIdx.symm eIdx.symm * B.submatrix eIdx.symm eIdx.symm =
          (A * B).submatrix eIdx.symm eIdx.symm :=
      Matrix.submatrix_mul_equiv A B eIdx.symm eIdx.symm eIdx.symm
    change ((E0 y).effect b).submatrix eIdx.symm eIdx.symm *
      ((E0 y).effect b).submatrix eIdx.symm eIdx.symm =
      ((E0 y).effect b).submatrix eIdx.symm eIdx.symm
    rw [hsub_mul, hE0_sq]
  · intro x y b
    have hpure0 : pureState (φ0 x) = pureState (ψ x) ⊗ₖ Matrix.single false false (1 : ℂ) := by
      ext ⟨p₁, b₁⟩ ⟨p₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simp [pureState_apply, φ0, kroneckerMap_apply]
    have hpure_re : pureState (φ x) = (pureState (φ0 x)).submatrix eIdx.symm eIdx.symm := by
      ext k₁ k₂; simp [pureState_apply, φ]
    have htr1 : ((E y).effect b * pureState (φ x)).trace =
        ((E0 y).effect b * pureState (φ0 x)).trace := by
      rw [hpure_re]
      change (((E0 y).effect b).submatrix eIdx.symm eIdx.symm *
        (pureState (φ0 x)).submatrix eIdx.symm eIdx.symm).trace = _
      rw [Matrix.submatrix_mul_equiv ((E0 y).effect b) (pureState (φ0 x))
        eIdx.symm eIdx.symm eIdx.symm]
      simpa only [Matrix.trace, Matrix.diag_apply, submatrix_apply] using
        eIdx.symm.sum_comp (fun p ↦ ((E0 y).effect b * pureState (φ0 x)) p p)
    have htr2 : ((E0 y).effect b * pureState (φ0 x)).trace =
        ((bobExt y).effect b * pureState (ψ x)).trace := by
      rw [hpure0, show (E0 y).effect b = (U y)ᴴ * proj0 b * U y from rfl]
      have hcyc : ((U y)ᴴ * proj0 b * U y *
          (pureState (ψ x) ⊗ₖ Matrix.single false false (1 : ℂ))).trace =
          (proj0 b * (U y * (pureState (ψ x) ⊗ₖ Matrix.single false false (1 : ℂ)) *
            (U y)ᴴ)).trace := by
        rw [Matrix.mul_assoc ((U y)ᴴ), Matrix.mul_assoc ((U y)ᴴ), trace_mul_comm (U y)ᴴ]
        simp only [Matrix.mul_assoc]
      rw [hcyc]
      exact hU_eq y (pureState (ψ x)) b
    have htr3 : ((bobExt y).effect b * pureState (ψ x)).trace =
        ((P.bob y).effect b * P.alice x).trace := by
      rw [← hψ_pt x]
      simp only [bobExt, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
        Matrix.one_apply, partialTraceRight_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [Finset.sum_eq_single p₂]
      · simp
      · intro q₂ _ hq₂; simp [Ne.symm hq₂]
      · intro h; exact absurd (mem_univ _) h
    simp only [POVM.densityProb, htr1, htr2, htr3]

end PurificationNaimark

/-! ### Step 2: Subspace-Truncated Projectors `Ẽ^y_b` -/

section SubspaceTruncation

/-- Given an orthogonal projector `E` on `ℂ^ι` and a finite family of vectors `φ : S → ℂ^ι`, the
orthogonal projector `Ẽ` onto `span { E φ_x | x ∈ S }` satisfies:
1. `Ẽ` is Hermitian and idempotent (`Ẽ² = Ẽ`),
2. `Ẽ ≤ E`,
3. `Tr(|φ_x⟩⟨φ_x| Ẽ) = Tr(|φ_x⟩⟨φ_x| E)` for every `x ∈ S`,
4. `‖Ẽ‖_F² ≤ |S|`. -/
private theorem exists_truncated_projector {ι X : Type*} [Fintype ι]
    (E : Matrix ι ι ℂ) (hE_herm : E.IsHermitian) (hE_proj : E * E = E)
    (φ : X → EuclideanSpace ℂ ι) (S : Finset X) :
    ∃ Et : Matrix ι ι ℂ,
      Et.IsHermitian ∧
      Et * Et = Et ∧
      Et ≤ E ∧
      (∀ x ∈ S, (Et * pureState (φ x)).trace.re = (E * pureState (φ x)).trace.re) ∧
      frobeniusNormSq Et ≤ (S.card : ℝ) := by
  classical
  -- Subspace `W = span { E.toEuclideanLin (φ x) | x ∈ S }`.
  let v : X → EuclideanSpace ℂ ι := fun x ↦ E.toEuclideanLin (φ x)
  let W : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (v '' (S : Set X))
  let Et : Matrix ι ι ℂ := hilbertProjector W
  -- Helper: matrix-vector action of `Et` agrees with `W.starProjection`.
  have hEt_lin : Et.toEuclideanLin = W.starProjection.toLinearMap := by
    exact Matrix.toLin_toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis
      (EuclideanSpace.basisFun ι ℂ).toBasis _
  have hEt_apply (w : EuclideanSpace ℂ ι) :
      Et.toEuclideanLin w = W.starProjection w :=
    LinearMap.congr_fun hEt_lin w
  have hmul_lin (A B : Matrix ι ι ℂ) :
      (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
    apply LinearMap.ext; intro w; ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  -- 1. Hermiticity of `Et` (from self-adjointness of `starProjection`).
  have hEt_herm : Et.IsHermitian := by
    rw [Matrix.IsHermitian]
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hEt_lin]
    apply LinearMap.ext; intro w
    apply ext_inner_left ℂ
    intro u
    rw [LinearMap.adjoint_inner_right]
    exact W.inner_starProjection_left_eq_right u w
  -- 2. Idempotence `Et * Et = Et`.
  have hEt_proj : Et * Et = Et := by
    apply Matrix.toEuclideanLin.injective
    rw [hmul_lin, hEt_lin]
    apply LinearMap.ext; intro w
    change W.starProjection (W.starProjection w) = W.starProjection w
    exact Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem w)
  -- Helper: `E * Et = Et` because `W ≤ range(E.toEuclideanLin)`.
  have hE_Et : E * Et = Et := by
    apply Matrix.toEuclideanLin.injective
    rw [hmul_lin]
    apply LinearMap.ext; intro w
    change E.toEuclideanLin (Et.toEuclideanLin w) = Et.toEuclideanLin w
    rw [hEt_apply]
    have hmem : W.starProjection w ∈ W := W.starProjection_apply_mem w
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb])
      (fun c a _ ha ↦ by rw [map_smul, ha]) hmem
    rintro _ ⟨x, -, rfl⟩
    change E.toEuclideanLin (E.toEuclideanLin (φ x)) = E.toEuclideanLin (φ x)
    rw [← LinearMap.comp_apply, ← hmul_lin, hE_proj]
  have hEt_E : Et * E = Et := by
    have h := congrArg Matrix.conjTranspose hE_Et
    rwa [conjTranspose_mul, hE_herm.eq, hEt_herm.eq] at h
  -- 3. `Et ≤ E` because `E - Et` is Hermitian and `(E - Et)² = E - Et`.
  have hEt_le_E : Et ≤ E := by
    rw [Matrix.le_iff]
    have hsub_sq : (E - Et) * (E - Et) = E - Et := by
      rw [sub_mul, mul_sub, mul_sub, hE_proj, hE_Et, hEt_E, hEt_proj]
      abel
    have hsub_h : (E - Et).IsHermitian := hE_herm.sub hEt_herm
    have h1 : (E - Et)ᴴ * (E - Et) = E - Et := by rw [hsub_h.eq, hsub_sq]
    rw [← h1]
    exact posSemidef_conjTranspose_mul_self _
  -- 4. Exact trace equality on `x ∈ S`.
  have htrace_eq : ∀ x ∈ S, (Et * pureState (φ x)).trace.re = (E * pureState (φ x)).trace.re := by
    intro x hx
    have hmem : E.toEuclideanLin (φ x) ∈ W :=
      Submodule.subset_span ⟨x, hx, rfl⟩
    have hfix : Et.toEuclideanLin (E.toEuclideanLin (φ x)) = E.toEuclideanLin (φ x) := by
      rw [hEt_apply]
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    have hEt_eq : (Et * pureState (φ x)).trace = (E * pureState (φ x)).trace := by
      have h2 (M : Matrix ι ι ℂ) : (M * pureState (φ x)).trace =
          star (φ x).ofLp ⬝ᵥ (M *ᵥ (φ x).ofLp) := by
        have hp : pureState (φ x) = Matrix.vecMulVec (φ x).ofLp (star (φ x).ofLp) := by
          ext i j; simp [pureState_apply, Matrix.vecMulVec_apply]
        rw [hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
      rw [h2 Et, h2 E]
      have hE_star : star (E *ᵥ (φ x).ofLp) ⬝ᵥ (Et *ᵥ (E *ᵥ (φ x).ofLp)) =
          star (φ x).ofLp ⬝ᵥ (Et *ᵥ (φ x).ofLp) := by
        rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hE_herm.eq, ← dotProduct_mulVec,
          hE_Et, mulVec_mulVec, hEt_E]
      have hE_self : star (E *ᵥ (φ x).ofLp) ⬝ᵥ (E *ᵥ (φ x).ofLp) =
          star (φ x).ofLp ⬝ᵥ (E *ᵥ (φ x).ofLp) := by
        rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hE_herm.eq, ← dotProduct_mulVec,
          hE_proj]
      rw [← hE_star, ← hE_self]
      have hfix' : Et *ᵥ (E *ᵥ (φ x).ofLp) = E *ᵥ (φ x).ofLp := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hfix
      rw [hfix']
    rw [hEt_eq]
  -- 5. Rank / Frobenius bound `‖Et‖_F² = rank(Et) = finrank W ≤ |S|`.
  have hfrob : frobeniusNormSq Et ≤ (S.card : ℝ) := by
    rw [show frobeniusNormSq Et = (Et.rank : ℝ) from
      PaperLib.Quantum.frobeniusNormSq_eq_rank_of_isProjection hEt_herm hEt_proj]
    have hrank_le : Et.rank ≤ S.card := by
      have hrange : LinearMap.range Et.toEuclideanLin ≤ W := by
        rintro _ ⟨w, rfl⟩
        rw [hEt_apply]
        exact W.starProjection_apply_mem w
      have hrk_eq : Et.rank = Module.finrank ℂ (LinearMap.range Et.toEuclideanLin) := by
        let eLp := WithLp.linearEquiv 2 ℂ (ι → ℂ)
        have hcomp : Et.toEuclideanLin =
          (eLp.symm.toLinearMap.comp Et.mulVecLin).comp eLp.toLinearMap := by
          ext w i; rfl
        rw [Matrix.rank, hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range eLp),
          LinearMap.range_comp]
        exact (LinearEquiv.finrank_map_eq eLp.symm _).symm
      rw [hrk_eq]
      calc
        Module.finrank ℂ (LinearMap.range Et.toEuclideanLin)
            ≤ Module.finrank ℂ W := Submodule.finrank_mono hrange
        _ ≤ (v '' (S : Set X)).toFinset.card := finrank_span_le_card _
        _ ≤ S.card := by
          rw [Set.toFinset_image, show (S : Set X).toFinset = S by ext x; simp]
          exact Finset.card_image_le
    exact_mod_cast hrank_le
  exact ⟨Et, hEt_herm, hEt_proj, hEt_le_E, htrace_eq, hfrob⟩

end SubspaceTruncation

/-! ### Step 3: Theorem 2 (Non-Product Distribution Column-Sparsity Bound) -/

section Theorem2

/-- **Theorem 2**: Non-product distribution bound with explicit universal
constant `C = 1000` (valid for ALL finite `X, Y`, partial Boolean functions `f`, distributions `μ`
supported on `f⁻¹(0) ∪ f⁻¹(1)`, and `ε, η > 0` with `ε/η + η < 1/2`):
$$\sfR^{1,\mu}_{3\eta}(f) \le
  1000 \cdot \frac{\sfcs(f)}{\eta^3} \cdot \sfQ^{1,\mu}_\varepsilon(f).$$ -/
public theorem theorem2_nonproduct_explicit {X Y : Type*} [Fintype X]
    [Fintype Y] (f : X → Y → Option Bool) (μ : PMF (X × Y))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hcond : ε / η + η < 1 / 2)
    (hsupp : ∀ q ∈ μ.support, (f q.1 q.2).isSome) :
    ∀ a : ℕ, Q1_dist ε f μ ≤ (a : ℕ∞) →
      R1_dist (3 * η) f μ ≤
        (Nat.ceil (1000 * ((columnSparsity f : ℝ) / η ^ 3) * (a : ℝ)) : ℕ∞) := by
  classical
  intro a hQa
  have hη_lt : η < 1 / 2 := by
    have : 0 < ε / η := div_pos hε hη
    linarith
  have hη1 : η < 1 := by linarith
  -- Edge case 1: `a = 0` (`Q^{1,μ}_ε(f) = 0`). Alice sends `0` bits and Bob simulates the unique
  -- 0-qubit density matrix `[1]` locally!
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨PQ, hPQ_err, hPQ_cost⟩ :=
      PaperLib.Communication.exists_quantumOneWay_of_distComplexity_le hQa
    have hq0 : PQ.msgQubits = 0 := Nat.eq_zero_of_le_zero hPQ_cost
    -- Since `BitString 0` is a subsingleton, `PQ.alice x = 1` for every `x`!
    have halice_const (x₁ x₂ : X) : PQ.alice x₁ = PQ.alice x₂ := by
      have : Subsingleton (BitString PQ.msgQubits) := by rw [hq0]; infer_instance
      ext b₁ b₂
      have hb1 : b₁ = b₂ := Subsingleton.elim b₁ b₂
      subst hb1
      have htr1 : (PQ.alice x₁).trace = 1 := (PQ.alice_density x₁).trace_eq_one
      have htr2 : (PQ.alice x₂).trace = 1 := (PQ.alice_density x₂).trace_eq_one
      rw [Matrix.trace,
        Fintype.sum_eq_single b₁ (fun b hb ↦ absurd (Subsingleton.elim b b₁) hb),
        Matrix.diag_apply] at htr1 htr2
      exact htr1.trans htr2.symm
    obtain ⟨x₀⟩ : Nonempty X := ⟨(μ.support_nonempty.choose).1⟩
    let PC : PublicCoinOneWay X Y Bool :=
      PublicCoinOneWay.ofPublicPrivate 0 (PMF.pure ()) (fun _ _ ↦ PMF.pure (fun _ ↦ false))
        (fun _ y _ ↦ PQ.outputPMF x₀ y)
    have hPC_err : PC.distError f μ ≤ 3 * η := by
      have hsame : PC.distError f μ = PQ.distError f μ := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        congr 1
        rw [PublicCoinOneWay.pointError_eq_one_sub_outputPMF,
          PublicCoinOneWay.outputPMF_ofPublicPrivate]
        cases hf : f q.1 q.2 with
        | none => exact (PQ.pointError_none hf).symm
        | some z =>
          simp only [PMF.pure_bind]
          rw [PQ.pointError_some hf, PQ.outputPMF_eq_of_alice_eq (halice_const x₀ q.1) q.2,
            PQ.outputPMF_apply_toReal]
      rw [hsame]
      have hε_le : ε ≤ 3 * η := by
        have h1 : ε < (1 / 2) * η := by
          have := (div_lt_iff₀ hη).mp (show ε / η < 1 / 2 by linarith)
          linarith
        linarith
      exact hPQ_err.trans hε_le
    have hR0 : R1_dist (3 * η) f μ ≤ PC.commCost := enat_iInf_subtype_le hPC_err
    exact hR0.trans ((PublicCoinOneWay.commCost_ofPublicPrivate_le _ _ _ _).trans (by simp))
  -- Edge case 2: `columnSparsity f = 0`. For every `y`, `f(·, y)` takes at most one value, so Bob
  -- outputs it with `0` bits and `0` error!
  by_cases hcs0 : columnSparsity f = 0
  · let bobDet : Y → Bool := fun y ↦
      if (Finset.univ.filter fun x : X ↦ f x y = some false).card = 0 then true else false
    let P0 : DetOneWay X Y Bool := ⟨0, fun _ _ ↦ false, fun y _ ↦ bobDet y⟩
    have hP0_err : PublicCoinOneWay.distError (PMF.pure P0) f μ = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hqm : q ∈ μ.support
      · rw [PublicCoinOneWay.pointError_eq_one_sub_outputPMF]
        have hs := hsupp q hqm
        cases hf : f q.1 q.2 with
        | none => simp [hf] at hs
        | some b =>
          have hbob_eq : bobDet q.2 = b := by
            have hmin : min (Finset.univ.filter fun x : X ↦ f x q.2 = some false).card
                (Finset.univ.filter fun x : X ↦ f x q.2 = some true).card = 0 :=
              Nat.eq_zero_of_le_zero (hcs0 ▸ Finset.le_sup (f := fun y : Y ↦
                min (Finset.univ.filter fun x : X ↦ f x y = some false).card
                    (Finset.univ.filter fun x : X ↦ f x y = some true).card) (mem_univ q.2))
            cases b
            · have hpos : 0 < (Finset.univ.filter fun x : X ↦ f x q.2 = some false).card :=
                Finset.card_pos.mpr ⟨q.1, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
              simp only [bobDet, Nat.ne_of_gt hpos, ite_false]
            · have hpos : 0 < (Finset.univ.filter fun x : X ↦ f x q.2 = some true).card :=
                Finset.card_pos.mpr ⟨q.1, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
              have h0 : (Finset.univ.filter fun x : X ↦ f x q.2 = some false).card = 0 := by
                rcases min_eq_iff.mp hmin with ⟨h, _⟩ | ⟨h, _⟩
                · exact h
                · omega
              simp only [bobDet, h0, ite_true]
          rw [PublicCoinOneWay.outputPMF_pure]
          simp [P0, hbob_eq]
      · simp [(μ.apply_eq_zero_iff q).mpr hqm]
    have hR0 : R1_dist (3 * η) f μ ≤ PublicCoinOneWay.commCost (PMF.pure P0) :=
      enat_iInf_subtype_le (by rw [hP0_err]; positivity)
    exact hR0.trans (by rw [PublicCoinOneWay.commCost_pure]; exact zero_le)
  -- Main case: `a ≥ 1` and `CS(f) ≥ 1`.
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
  have hcs1 : 1 ≤ columnSparsity f := Nat.one_le_iff_ne_zero.mpr hcs0
  obtain ⟨PQ, hPQ_err, hPQ_cost⟩ :=
    PaperLib.Communication.exists_quantumOneWay_of_distComplexity_le hQa
  -- Step 1: Convert `PQ` into a `(2 * PQ.msgQubits + 1)`-qubit pure-state projective protocol.
  set n := 2 * PQ.msgQubits + 1
  obtain ⟨φ, E, hφ_norm, hE_proj, hE_eq⟩ := to_pure_projective_protocol PQ
  -- Step 2: For each `y`, choose `b_y` minimizing `|S^y_b|` and construct truncated projector
  -- `Ẽ^y_{b_y}`.
  let S_of (y : Y) (b : Bool) : Finset X := Finset.univ.filter fun x : X ↦ f x y = some b
  let b_y (y : Y) : Bool := if (S_of y false).card ≤ (S_of y true).card then false else true
  have hS_le (y : Y) : (S_of y (b_y y)).card ≤ columnSparsity f := by
    have hmin : (S_of y (b_y y)).card = min (S_of y false).card (S_of y true).card := by
      dsimp only [b_y]; split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (le_of_not_ge h)).symm
    rw [hmin]
    exact Finset.le_sup (f :=
      fun y' : Y ↦ min (S_of y' false).card (S_of y' true).card) (mem_univ y)
  choose Et hEt_herm hEt_proj hEt_le hEt_eq hEt_frob using fun y ↦
    exists_truncated_projector ((E y).effect (b_y y)) ((E y).posSemidef (b_y y)).isHermitian
      (hE_proj y (b_y y)) φ (S_of y (b_y y))
  -- Step 3: Classical shadow of `pureState (φ x)` with `K = shadowBlocks η`, `M = shadowBlockSize
  -- CS η`.
  set K_val : ℝ := (columnSparsity f : ℝ)
  have hK_pos : 0 < K_val := Nat.cast_pos.mpr hcs1
  set nBlocks := shadowBlocks η
  set nBlkSz := shadowBlockSize K_val η
  set T := nBlocks * nBlkSz
  let eShadow : (Fin nBlocks × Fin nBlkSz → StabState n) ≃ (Fin T → StabState n) :=
    Equiv.arrowCongr (finProdFinEquiv) (Equiv.refl _)
  let S_x (x : X) : PMF (Fin T → StabState n) :=
    PMF.pi fun _ : Fin T ↦ randomStabMeasurement (pureState (φ x))
      (isDensityMatrix_pureState (hφ_norm x))
  -- Shadow domination: `S_x s ≤ 2^(T * n) * uniform(s)` for every `x` and `s`!
  have : Nonempty (StabState n) := Fintype.card_pos_iff.mp (by
    rw [card_stabState]; have := lagrangianCount_pos n; positivity)
  let σU : PMF (Fin T → StabState n) := PMF.uniformOfFintype (Fin T → StabState n)
  have hshadow_dom : ∀ x ∈ (μ.map Prod.fst).support, ∀ s : Fin T → StabState n,
      (S_x x s).toReal ≤ (2 : ℝ) ^ (T * n) * (σU s).toReal := by
    intro x _ s
    have hsingle (t : StabState n) :
        (randomStabMeasurement (pureState (φ x)) (isDensityMatrix_pureState (hφ_norm x)) t).toReal ≤
          (2 : ℝ) ^ n * (PMF.uniformOfFintype (StabState n) t).toReal := by
      rw [PaperLib.Quantum.randomStabMeasurement_apply, PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
      have htr_le1 : (stabProjector t * pureState (φ x)).trace.re ≤ 1 := by
        have h1 := Matrix.PosSemidef.trace_mul_nonneg
          (Matrix.le_iff.mp
            (PaperLib.Quantum.isDensityMatrix_le_one (isDensityMatrix_pureState (hφ_norm x))))
          (stabProjector_isDensityMatrix t).posSemidef
        rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_mul_comm] at h1
        have hre := (Complex.nonneg_iff.mp h1).1
        rw [Complex.sub_re, (stabProjector_isDensityMatrix t).trace_eq_one, Complex.one_re] at hre
        linarith
      have hcoef_nn : 0 ≤ (2 : ℝ) ^ n * (Fintype.card (StabState n) : ℝ)⁻¹ := by positivity
      calc
        _ ≤ (2 : ℝ) ^ n * (Fintype.card (StabState n) : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left htr_le1 hcoef_nn
        _ = _ := by rw [mul_one]
    have hprod_le :
        (∏ i : Fin T, (randomStabMeasurement (pureState (φ x))
            (isDensityMatrix_pureState (hφ_norm x)) (s i)).toReal) ≤
        (∏ i : Fin T, ((2 : ℝ) ^ n * (PMF.uniformOfFintype (StabState n) (s i)).toReal)) := by
      have hgen (t : Finset (Fin T)) :
          (∏ i ∈ t, (randomStabMeasurement (pureState (φ x))
              (isDensityMatrix_pureState (hφ_norm x)) (s i)).toReal) ≤
          (∏ i ∈ t, ((2 : ℝ) ^ n * (PMF.uniformOfFintype (StabState n) (s i)).toReal)) := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hsingle (s a)) ih
            (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (by positivity)
      exact hgen Finset.univ
    have hLHS : (S_x x s).toReal = ∏ i : Fin T, (randomStabMeasurement (pureState (φ x))
        (isDensityMatrix_pureState (hφ_norm x)) (s i)).toReal := by
      simp only [S_x, PMF.pi_apply, ENNReal.toReal_prod]
    have hRHS : (∏ i : Fin T, ((2 : ℝ) ^ n * (PMF.uniformOfFintype (StabState n) (s i)).toReal)) =
        (2 : ℝ) ^ (T * n) * (σU s).toReal := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
        mul_comm n T]
      congr 1
      simp only [σU, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, Finset.prod_const,
        Finset.card_univ, inv_pow, Nat.cast_pow]
    rw [hLHS, ← hRHS]
    exact hprod_le
  -- Step 4: JRS compression of `S_x` into `T * n + jrsExtraBits η` bits!
  set m := jrsExtraBits η
  set N := 2 ^ (T * n + m)
  obtain ⟨alice, dec, hsim⟩ :=
    jrs_rejection_sampling_simulation S_x σU (μ.map Prod.fst).support (T * n) hη hshadow_dom
  -- Bob's decision rule: estimate `Tr(Ẽ^y_{b_y} |φ^x⟩⟨φ^x|)` via `shadowEstimator`;
  -- if `< 1/2`, output `!b_y`, else `b_y`.
  let bobDec : (Fin N → (Fin T → StabState n)) → Y → BitString (T * n + m) → PMF Bool :=
    fun r y msg ↦
      let est := shadowEstimator K_val η η (Et y) (eShadow.symm (dec r msg))
      PMF.pure (if est < 1 / 2 then !(b_y y) else b_y y)
  let PC : PublicCoinOneWay X Y Bool :=
    PublicCoinOneWay.ofPublicPrivate (T * n + m) (PMF.pi (fun _ : Fin N ↦ σU)) alice bobDec
  -- Step 5: Error analysis (`≤ 3η`) using Markov's inequality + classical shadow guarantee!
  have hPC_err : PC.distError f μ ≤ 3 * η := by
    let goodPairs : Set (X × Y) := {q | PQ.pointError f q.1 q.2 ≤ ε / η}
    have hmarkov : (μ.toOuterMeasure goodPairsᶜ).toReal ≤ η := by
      have hmk := fact9_markov_inequality μ (fun q ↦ PQ.pointError f q.1 q.2)
        (fun q ↦ PQ.pointError_nonneg f q.1 q.2) (div_pos hε hη)
      have hsub : goodPairsᶜ ⊆ {q : X × Y | ε / η ≤ PQ.pointError f q.1 q.2} := by
        intro q hq
        simp only [goodPairs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hq ⊢
        exact hq.le
      have hne_top : μ.toOuterMeasure {q : X × Y | ε / η ≤ PQ.pointError f q.1 q.2} ≠ ⊤ := by
        rw [PMF.toOuterMeasure_apply_fintype]
        exact ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ by
          simp only [Set.indicator_apply]
          split_ifs
          · exact (PMF.apply_ne_top _ _).lt_top
          · exact ENNReal.zero_lt_top)
      have hmono := ENNReal.toReal_mono hne_top (μ.toOuterMeasure.mono hsub)
      refine (hmono.trans hmk).trans ?_
      rw [div_le_iff₀ (div_pos hε hη)]
      have hmul : η * (ε / η) = ε := mul_div_cancel₀ ε hη.ne'
      rw [hmul]
      exact hPQ_err
    -- For every `(x, y) ∈ goodPairs ∩ μ.support`, if `s` is a good shadow sample (`|est - tr| ≤
    -- η`),
    -- then Bob outputs the exact answer `f x y`!
    have hgood_exact (q : X × Y) (hqm : q ∈ μ.support) (hqg : q ∈ goodPairs)
        (s : Fin T → StabState n)
        (hs : |shadowEstimator K_val η η (Et q.2) (eShadow.symm s) -
            (Et q.2 * pureState (φ q.1)).trace.re| ≤ η) :
        (if shadowEstimator K_val η η (Et q.2) (eShadow.symm s) < 1 / 2
          then !(b_y q.2) else b_y q.2) = (f q.1 q.2).getD false := by
      have hsome := hsupp q hqm
      cases hf : f q.1 q.2 with
      | none => simp [hf] at hsome
      | some b =>
        simp only [Option.getD_some]
        have herr_q : 1 - (PQ.bob q.2).densityProb (PQ.alice q.1) b ≤ ε / η := by
          rw [← PQ.pointError_some hf]
          exact hqg
        by_cases hbb : b = b_y q.2
        · subst hbb
          have hxS : q.1 ∈ S_of q.2 (b_y q.2) := mem_filter.mpr ⟨mem_univ _, hf⟩
          have htr : (Et q.2 * pureState (φ q.1)).trace.re =
              (PQ.bob q.2).densityProb (PQ.alice q.1) (b_y q.2) := by
            rw [hEt_eq q.2 q.1 hxS]
            exact hE_eq q.1 q.2 (b_y q.2)
          have hge : 1 / 2 < shadowEstimator K_val η η (Et q.2) (eShadow.symm s) := by
            rw [htr, abs_le] at hs
            linarith
          simp only [not_lt.mpr hge.le, ite_false]
        · have hb_eq : b = !(b_y q.2) := by cases b <;> cases hby : b_y q.2 <;> simp_all
          have htr_le : (Et q.2 * pureState (φ q.1)).trace.re ≤
              ((E q.2).effect (b_y q.2) * pureState (φ q.1)).trace.re := by
            have h1 := Matrix.PosSemidef.trace_mul_nonneg (Matrix.le_iff.mp (hEt_le q.2))
              (isDensityMatrix_pureState (hφ_norm q.1)).posSemidef
            rw [Matrix.sub_mul, trace_sub] at h1
            have hre := (Complex.nonneg_iff.mp h1).1
            rw [Complex.sub_re] at hre
            linarith
          have hsum_prob :
              ((E q.2).effect (b_y q.2) * pureState (φ q.1)).trace.re +
              ((E q.2).effect b * pureState (φ q.1)).trace.re = 1 := by
            have hs1 := (E q.2).sum_densityProb (pureState (φ q.1))
            rw [(isDensityMatrix_pureState (hφ_norm q.1)).trace_eq_one, Complex.one_re,
              Fintype.sum_bool] at hs1
            cases hby : b_y q.2
            · rw [hby] at hb_eq; subst hb_eq; simpa [POVM.densityProb, add_comm] using hs1
            · rw [hby] at hb_eq; subst hb_eq; simpa [POVM.densityProb] using hs1
          have htr_upper : (Et q.2 * pureState (φ q.1)).trace.re ≤ ε / η := by
            have hEb : ((E q.2).effect b * pureState (φ q.1)).trace.re =
                (PQ.bob q.2).densityProb (PQ.alice q.1) b := hE_eq q.1 q.2 b
            linarith
          have hlt : shadowEstimator K_val η η (Et q.2) (eShadow.symm s) < 1 / 2 := by
            rw [abs_le] at hs
            linarith
          simp only [hlt, ite_true, hb_eq]
    -- Bound pointwise error on `(x, y) ∈ goodPairs ∩ μ.support` by `2η`!
    have hpt_good (q : X × Y) (hqm : q ∈ μ.support) (hqg : q ∈ goodPairs) :
        PC.pointError f q.1 q.2 ≤ 2 * η := by
      have hsome := hsupp q hqm
      cases hf : f q.1 q.2 with
      | none => simp [hf] at hsome
      | some b =>
        rw [PublicCoinOneWay.pointError_eq_one_sub_outputPMF, hf,
          PublicCoinOneWay.outputPMF_ofPublicPrivate]
        dsimp only
        set sim := (PMF.pi (fun _ : Fin N ↦ σU)).bind fun r ↦ (alice r q.1).map (dec r)
        let pred (s : Fin T → StabState n) : Bool :=
          if shadowEstimator K_val η η (Et q.2) (eShadow.symm s) < 1 / 2
            then !(b_y q.2) else b_y q.2
        have hout : ((PMF.pi (fun _ : Fin N ↦ σU)).bind fun r ↦
            (alice r q.1).bind fun msg ↦ bobDec r q.2 msg) b = (sim.map pred) b := by
          simp only [sim, bobDec, pred, PMF.map_bind, PMF.map_comp, Function.comp_def]
          rfl
        rw [hout]
        have hmap_eq (p : PMF (Fin T → StabState n)) :
            ((p.map pred) b).toReal = (p.toOuterMeasure {s | pred s = b}).toReal := by
          rw [PMF.map_apply, tsum_fintype, PMF.toOuterMeasure_apply_fintype]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          by_cases h : pred s = b
          · simp [h]
          · simp [h, Ne.symm h]
        rw [hmap_eq sim]
        -- TV bound between `S_x q.1` and `sim`:
        have htv : |(S_x q.1 |>.toOuterMeasure {s | pred s = b}).toReal -
            (sim.toOuterMeasure {s | pred s = b}).toReal| ≤ η := by
          have hxq1 : q.1 ∈ (μ.map Prod.fst).support :=
            (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hqm, rfl⟩
          have hdist := hsim q.1 hxq1
          let sc (s : Fin T → StabState n) : ℝ := (if pred s = b then (1 : ℝ) else 0) - 1 / 2
          have hsc : ∀ s, |sc s| ≤ 1 / 2 := fun s ↦ by dsimp only [sc]; split_ifs <;> norm_num
          have h := Cslib.Probability.PMF.abs_sum_mul_sub_le (S_x q.1) sim sc hsc
          have hmeas (p : PMF (Fin T → StabState n)) :
              (p.toOuterMeasure {s | pred s = b}).toReal =
                ∑ s, (p s).toReal * (if pred s = b then (1 : ℝ) else 0) := by
            rw [PMF.toOuterMeasure_apply_fintype,
              ENNReal.toReal_sum (fun _ _ ↦ by
                simp only [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top])]
            refine Finset.sum_congr rfl fun s _ ↦ by
              simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
          have heq1 : ∑ s, (S_x q.1 s).toReal * sc s =
              (S_x q.1 |>.toOuterMeasure {s | pred s = b}).toReal - 1 / 2 := by
            rw [hmeas]; simp only [sc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
              Cslib.Probability.PMF.sum_toReal, one_mul]
          have heq2 : ∑ s, (sim s).toReal * sc s =
              (sim.toOuterMeasure {s | pred s = b}).toReal - 1 / 2 := by
            rw [hmeas]; simp only [sc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
              Cslib.Probability.PMF.sum_toReal, one_mul]
          rw [heq1, heq2] at h
          have hcancel :
              ((S_x q.1 |>.toOuterMeasure {s | pred s = b}).toReal - 1 / 2) -
              ((sim.toOuterMeasure {s | pred s = b}).toReal - 1 / 2) =
              (S_x q.1 |>.toOuterMeasure {s | pred s = b}).toReal -
              (sim.toOuterMeasure {s | pred s = b}).toReal := by ring
          rw [hcancel] at h
          linarith
        -- Shadow guarantee for `S_x q.1`: `Pr[pred s = b] ≥ 1 - η`!
        have hshadow_good : 1 - η ≤ (S_x q.1 |>.toOuterMeasure {s | pred s = b}).toReal := by
          have hcs := fact11_classical_shadow (a := K_val) hη hη (pureState (φ q.1))
            (isDensityMatrix_pureState (hφ_norm q.1)) (Et q.2) (hEt_herm q.2)
            ((hEt_frob q.2).trans (Nat.cast_le.mpr (hS_le q.2)))
          have hmapS : (PMF.pi (fun _ : Fin nBlocks × Fin nBlkSz ↦
              randomStabMeasurement (pureState (φ q.1))
                (isDensityMatrix_pureState (hφ_norm q.1)))).map
              eShadow = S_x q.1 := by
            ext s
            simp only [S_x, PMF.map_apply, PMF.pi_apply, tsum_fintype]
            rw [Finset.sum_eq_single (eShadow.symm s)]
            · simp only [Equiv.apply_symm_apply, ite_true]
              exact finProdFinEquiv.prod_comp (fun i ↦
                randomStabMeasurement (pureState (φ q.1))
                  (isDensityMatrix_pureState (hφ_norm q.1)) (s i))
            · intro f' _ hne
              have hne' : s ≠ eShadow f' := fun heq ↦ hne ((eShadow.eq_symm_apply).mpr heq.symm)
              simp only [hne', ite_false]
            · intro h; exact absurd (mem_univ _) h
          have hsub :
              {s : Fin nBlocks × Fin nBlkSz → StabState n |
                |shadowEstimator K_val η η (Et q.2) s - (Et q.2 * pureState (φ q.1)).trace.re| ≤
                  η} ⊆
              eShadow ⁻¹' {s : Fin T → StabState n | pred s = b} := by
            intro s hs
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, pred] at hs ⊢
            have h1 := hgood_exact q hqm hqg (eShadow s) (by
              simpa only [Equiv.symm_apply_apply] using hs)
            simpa only [hf, Option.getD_some, Equiv.symm_apply_apply] using h1
          have hne_top_S : (S_x q.1).toOuterMeasure {s : Fin T → StabState n | pred s = b} ≠ ⊤ := by
            rw [PMF.toOuterMeasure_apply_fintype]
            exact ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ by
              simp only [Set.indicator_apply]
              split_ifs
              · exact (PMF.apply_ne_top _ _).lt_top
              · exact ENNReal.zero_lt_top)
          have hle_m : ((PMF.pi (fun _ : Fin nBlocks × Fin nBlkSz ↦
              randomStabMeasurement (pureState (φ q.1))
                (isDensityMatrix_pureState (hφ_norm q.1)))).toOuterMeasure
              {s | |shadowEstimator K_val η η (Et q.2) s -
                (Et q.2 * pureState (φ q.1)).trace.re| ≤ η}).toReal ≤
              ((S_x q.1).toOuterMeasure {s : Fin T → StabState n | pred s = b}).toReal := by
            rw [← hmapS, PMF.toOuterMeasure_map_apply]
            exact ENNReal.toReal_mono
              (by rw [← PMF.toOuterMeasure_map_apply, hmapS]; exact hne_top_S)
              ((PMF.pi (fun _ : Fin nBlocks × Fin nBlkSz ↦
                randomStabMeasurement (pureState (φ q.1))
                  (isDensityMatrix_pureState (hφ_norm q.1)))).toOuterMeasure.mono hsub)
          exact hcs.trans hle_m
        linarith [(le_abs_self _).trans htv]
    -- Combine good pairs (`≤ 2η`) and bad pairs (`≤ 1`, prob `≤ η`) to get total error `≤ 3η`!
    calc
      PC.distError f μ
          = ∑ q ∈ Finset.univ.filter (fun q ↦ q ∈ goodPairs),
            (μ q).toReal * PC.pointError f q.1 q.2 +
            ∑ q ∈ Finset.univ.filter (fun q ↦ q ∉ goodPairs),
              (μ q).toReal * PC.pointError f q.1 q.2 :=
        PC.distError_filter_split f μ (fun q ↦ q ∈ goodPairs)
      _ ≤ ∑ q ∈ Finset.univ.filter (fun q ↦ q ∈ goodPairs), (μ q).toReal * (2 * η) +
          ∑ q ∈ Finset.univ.filter (fun q ↦ q ∉ goodPairs), (μ q).toReal * 1 := by
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun q hq ↦ ?_
          by_cases hqm : q ∈ μ.support
          · exact mul_le_mul_of_nonneg_left
              (hpt_good q hqm (mem_filter.mp hq).2) ENNReal.toReal_nonneg
          · simp [(μ.apply_eq_zero_iff q).mpr hqm]
        · refine Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_left (PC.pointError_le_one f q.1 q.2) ENNReal.toReal_nonneg
      _ ≤ 2 * η + η := by
        have h1 : ∑ q ∈ Finset.univ.filter (fun q ↦ q ∈ goodPairs), (μ q).toReal * (2 * η) ≤
          2 * η := by
          rw [← Finset.sum_mul]
          calc
            (∑ q ∈ Finset.univ.filter (fun q ↦ q ∈ goodPairs), (μ q).toReal) * (2 * η)
                ≤ (∑ q : X × Y, (μ q).toReal) * (2 * η) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg) (by positivity)
            _ = 2 * η := by rw [Cslib.Probability.PMF.sum_toReal, one_mul]
        have h2 : ∑ q ∈ Finset.univ.filter (fun q ↦ q ∉ goodPairs), (μ q).toReal * 1 ≤ η := by
          simp_rw [mul_one]
          have heq : ∑ q ∈ Finset.univ.filter (fun q ↦ q ∉ goodPairs), (μ q).toReal =
              (μ.toOuterMeasure goodPairsᶜ).toReal := by
            rw [PMF.toOuterMeasure_apply_fintype,
              ENNReal.toReal_sum (fun _ _ ↦ by
                simp only [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top]),
              Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [Set.indicator_apply, Set.mem_compl_iff]
            split_ifs <;> simp
          rw [heq]
          exact hmarkov
        linarith
      _ = 3 * η := by ring
  -- Step 6: Bound communication cost `T * n + m ≤ 1000 * (CS(f) / η^3) * a`!
  have hcost_bound :
      T * n + m ≤ Nat.ceil (1000 * (K_val / η ^ 3) * (a : ℝ)) := by
    have hreal : ((T * n + m : ℕ) : ℝ) ≤ 1000 * (K_val / η ^ 3) * (a : ℝ) := by
      have hlog_le_inv : Real.log (1 / η) ≤ 1 / η := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hη)
        linarith
      have hK_ub : (nBlocks : ℝ) ≤ 10 / η := by
        have h1 : (nBlocks : ℝ) ≤ 8 * Real.log (1 / η) + 2 :=
          PaperLib.Quantum.shadowBlocks_le hη hη1.le
        have h2 : (1 : ℝ) ≤ 1 / η := (one_le_div hη).mpr hη1.le
        rw [show 10 / η = 10 * (1 / η) by ring]; linarith
      have hM_ub : (nBlkSz : ℝ) ≤ 14 * K_val / η ^ 2 := by
        have h1 : (nBlkSz : ℝ) ≤ 12 * K_val / η ^ 2 + 2 :=
          PaperLib.Quantum.shadowBlockSize_le hK_pos.le hη
        have h2 : 2 ≤ 2 * K_val / η ^ 2 := by
          have hK1 : (1 : ℝ) ≤ K_val := by dsimp only [K_val]; exact_mod_cast hcs1
          have hη2 : η ^ 2 ≤ 1 := by nlinarith
          rw [le_div_iff₀ (sq_pos_of_pos hη)]
          nlinarith
        rw [show 14 * K_val / η ^ 2 = 12 * K_val / η ^ 2 + 2 * K_val / η ^ 2 by ring]; linarith
      have hn_ub : (n : ℝ) ≤ 3 * (a : ℝ) := by
        have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have hq : (PQ.msgQubits : ℝ) ≤ (a : ℝ) := by exact_mod_cast hPQ_cost
        dsimp only [n]
        push_cast; linarith
      have hm_ub : (m : ℝ) ≤ 2 / η := by
        have hmax_pos : (0 : ℝ) < max 1 (Real.log (1 / η)) :=
          lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hm_ceil : (m : ℝ) ≤ Real.logb 2 (max 1 (Real.log (1 / η))) + 1 := by
          have hnn : 0 ≤ Real.logb 2 (max 1 (Real.log (1 / η))) :=
            Real.logb_nonneg (by norm_num) (le_max_left _ _)
          exact (Nat.ceil_lt_add_one hnn).le
        have hmax_le : max 1 (Real.log (1 / η)) ≤ 1 / η :=
          max_le ((one_le_div hη).mpr hη1.le) hlog_le_inv
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hlb_le : Real.logb 2 (max 1 (Real.log (1 / η))) ≤ 2 * (1 / η) - 2 := by
          rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
          have h1 := Real.log_le_sub_one_of_pos hmax_pos
          have h2 : 0 ≤ Real.log (max 1 (Real.log (1 / η))) := Real.log_nonneg (le_max_left _ _)
          nlinarith
        have h1 : (1 : ℝ) ≤ 1 / η := (one_le_div hη).mpr hη1.le
        rw [show 2 / η = 2 * (1 / η) by ring]; linarith
      have hTn : (T : ℝ) * (n : ℝ) ≤ 420 * (K_val / η ^ 3) * (a : ℝ) := by
        have hT_ub : (T : ℝ) ≤ 140 * (K_val / η ^ 3) := by
          dsimp only [T]
          push_cast
          calc
            (nBlocks : ℝ) * (nBlkSz : ℝ) ≤ (10 / η) * (14 * K_val / η ^ 2) :=
              mul_le_mul hK_ub hM_ub (Nat.cast_nonneg _) (by positivity)
            _ = 140 * (K_val / η ^ 3) := by ring
        calc
          (T : ℝ) * (n : ℝ) ≤ (140 * (K_val / η ^ 3)) * (3 * (a : ℝ)) :=
            mul_le_mul hT_ub hn_ub (Nat.cast_nonneg _) (by positivity)
          _ = 420 * (K_val / η ^ 3) * (a : ℝ) := by ring
      have hm_le_rhs : (m : ℝ) ≤ 2 * (K_val / η ^ 3) * (a : ℝ) := by
        have hK1 : (1 : ℝ) ≤ K_val := by dsimp only [K_val]; exact_mod_cast hcs1
        have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        have hinv : 1 / η ≤ K_val / η ^ 3 * (a : ℝ) := by
          have hη2 : η ^ 2 ≤ 1 := by nlinarith
          have h1 : 1 / η ≤ 1 / η ^ 3 := by
            rw [div_le_div_iff₀ hη (pow_pos hη 3)]
            nlinarith
          have h2 : 1 / η ^ 3 ≤ K_val / η ^ 3 * (a : ℝ) := by
            have h3 : (1 : ℝ) ≤ K_val * (a : ℝ) := by nlinarith
            have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / η ^ 3 by positivity)
            rw [show 1 / η ^ 3 * (K_val * (a : ℝ)) = K_val / η ^ 3 * (a : ℝ) by ring] at h4
            linarith
          linarith
        have h2a : 2 * (K_val / η ^ 3 * (a : ℝ)) = 2 * (K_val / η ^ 3) * (a : ℝ) := by ring
        have hm2 : (m : ℝ) ≤ 2 * (1 / η) := by
          rw [show (2 : ℝ) * (1 / η) = 2 / η by ring]; exact hm_ub
        linarith
      push_cast
      linarith
    exact_mod_cast (Nat.le_ceil _).trans' hreal
  have hR : R1_dist (3 * η) f μ ≤ PC.commCost := enat_iInf_subtype_le hPC_err
  have hC1 : PC.commCost ≤ ((T * n + m : ℕ) : ℕ∞) :=
    PublicCoinOneWay.commCost_ofPublicPrivate_le _ _ _ _
  exact hR.trans (hC1.trans (by exact_mod_cast hcost_bound))

/-- **Theorem 2**: Direct alias for `theorem2_nonproduct_explicit` with the
same explicit universal constant `C = 1000` (establishing the paper's `O(·)` bound uniformly over
all finite partial Boolean functions `f`, distributions `μ` on `f⁻¹(0) ∪ f⁻¹(1)`, and `ε, η > 0`
with `ε/η + η < 0.5`):
`R^{1,μ}_{3η}(f) ≤ ⌈1000 · (CS(f) / η³) · Q^{1,μ}_ε(f)⌉`. -/
public theorem theorem2_nonproduct {X Y : Type*} [Fintype X]
    [Fintype Y] (f : X → Y → Option Bool) (μ : PMF (X × Y))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hcond : ε / η + η < 1 / 2)
    (hsupp : ∀ q ∈ μ.support, (f q.1 q.2).isSome) :
    ∀ a : ℕ, Q1_dist ε f μ ≤ (a : ℕ∞) →
      R1_dist (3 * η) f μ ≤
        (Nat.ceil (1000 * ((columnSparsity f : ℝ) / η ^ 3) * (a : ℝ)) : ℕ∞) :=
  theorem2_nonproduct_explicit f μ hε hη hcond hsupp

/-- Non-degenerate joint-hypothesis non-vacuity witness for Theorem 2 (`f = EQ` on `Bool × Bool`,
column sparsity `1`, uniform distribution, `ε = 1/32`, `η = 1/4`). -/
public theorem theorem2_nonvacuous :
    let f : Bool → Bool → Option Bool := fun x y ↦ some (decide (x = y))
    let μ : PMF (Bool × Bool) := PMF.uniformOfFintype (Bool × Bool)
    (0 : ℝ) < (1 / 32 : ℝ) ∧
    (0 : ℝ) < (1 / 4 : ℝ) ∧
    (1 / 32 : ℝ) / (1 / 4 : ℝ) + (1 / 4 : ℝ) < 1 / 2 ∧
    columnSparsity f = 1 ∧
    (∀ q ∈ μ.support, (f q.1 q.2).isSome) ∧
    (∀ a : ℕ, Q1_dist (1 / 32 : ℝ) f μ ≤ (a : ℕ∞) →
      R1_dist (3 * (1 / 4 : ℝ)) f μ ≤
        (Nat.ceil (1000 * ((columnSparsity f : ℝ) / (1 / 4 : ℝ) ^ 3) * (a : ℝ)) : ℕ∞)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by decide, fun _ _ ↦ rfl, ?_⟩
  exact theorem2_nonproduct_explicit _ _ (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ rfl)

end Theorem2

end Papers.arxiv_2107_11623
