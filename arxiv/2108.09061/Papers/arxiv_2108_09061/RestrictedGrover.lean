module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Mukherjee, "A Grover search-based
   algorithm for the list coloring problem", arXiv:2108.09061, https://arxiv.org/abs/2108.09061,
   DOI: https://doi.org/10.1109/TQE.2022.3151137. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Papers.arxiv_2108_09061.MultiControl

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gram-Schmidt State Preparation and Restricted Grover Search (Proposition 1)

This module formalizes Sections 2 and 3.2 of Sayan Mukherjee's *"A Grover search-based algorithm
for the list coloring problem"* (`arXiv:2108.09061`), building on `Cslib.Quantum.Circuit`,
`Cslib.Quantum.searchAngle`, and the BBHT randomized-iteration bounds from
`CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch`, as well as Mathlib's
`InnerProductSpace.gramSchmidtOrthonormalBasis`.

## Main definitions

* `Papers.arxiv_2108_09061.uniformSuperposition`: the uniform superposition
  `|χ_S⟩ = |S|^{-1/2} ∑_{x ∈ S} |x⟩` supported on a subset `S ⊆ {0, 1}^n`.
* `Papers.arxiv_2108_09061.initUnitary`: the Gram-Schmidt initialization unitary `A : Gate n`
  mapping `|0⟩_n` to `uniformSuperposition S` (Section 3.2).
* `Papers.arxiv_2108_09061.IsPhaseOracleOn`: specification of an `(n + a + 1)`-qubit phase
  oracle marking `S' ⊆ S` on `|x⟩_n ⊗ |0⟩_a ⊗ |−⟩`.
* `Papers.arxiv_2108_09061.diffusionCircuit` and `restrictedGroverCircuit`: the concrete
  `(n + a + 1)`-qubit restricted Grover search circuit using `r` oracle queries and phase-kickback
  diffusion `A (-D) A†`.
* `Papers.arxiv_2108_09061.printedUvExample` and `correctedUvExample`: the `j_v = 2`,
  `L_v = {1, 2, 3}` initialization matrix from Section 3.2 and its sign-corrected unitary version.

## Main results

* `gramSchmidtRawBasis_span_eq_top` and `eval_initUnitary_ketZero`: verification of the Section 3.2
  Gram-Schmidt state preparation procedure.
* `printedUvExample_not_mem_unitaryGroup` and `correctedUvExample_mem_unitaryGroup`: verification
  of the sign discrepancy in the Section 3.2 printed matrix and unitarity of the sign-corrected
  matrix.
* `restrictedGroverCircuit_run`: exact amplitude formula after `r` restricted Grover iterations.
* `restrictedGrover_measureProb_marked`, `restrictedGrover_measureProb_each_marked`,
  `restrictedGrover_measureProb_each_unmarked`, `restrictedGrover_measureProb_outside_eq_zero`:
  exact outcome probabilities and zero support outside `S`.
* `prop_subspaceGrover`: Proposition 1 (`prop:subspaceGrover`) with explicit query bound
  `r ≤ (π/4) √(|S|/|S'|) ≤ (π/4) √(2^n/|S'|)`, high success probability
  `≥ max(|S'|/|S|, 1 - |S'|/|S|) ≥ 1/2`, and zero probability outside `S`.
* `prop_subspaceGrover_unknown_count`: unknown-count BBHT randomized-iteration bound
  (`main.tex:132`).
* `fig1_groverExample_prob_one`: exact unit success probability for the `n = 3`, `|S'| = 2`
  example in Figure 1 (`fig:groverExample`).
-/

public section

namespace Papers.arxiv_2108_09061

open Cslib.Quantum Finset Matrix Real InnerProductSpace

/-! ### Uniform superpositions and Gram-Schmidt initialization (Section 3.2) -/

/-- The all-zero bit string on `n` qubits. -/
@[expose] def zeroBits (n : ℕ) : Fin n → Bool := Function.const (Fin n) false

@[simp]
theorem zeroBits_apply (n : ℕ) (i : Fin n) : zeroBits n i = false := rfl

/-- The uniform superposition `|χ_S⟩ = |S|^{-1/2} ∑_{x ∈ S} |x⟩` over a subset `S ⊆ {0, 1}^n`. -/
noncomputable def uniformSuperposition {n : ℕ} (S : Finset (Fin n → Bool)) : Qubits n :=
  (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) • ∑ x ∈ S, ket x

theorem uniformSuperposition_apply {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    (uniformSuperposition S).ofLp x =
      if x ∈ S then (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [uniformSuperposition, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
    Finset.sum_apply, ket_apply, smul_eq_mul]
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h
      exact absurd hx h
  · have hsum : (∑ y ∈ S, (if x = y then (1 : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have hne : x ≠ y := fun h => hx (h ▸ hy)
        simp [hne]
    simp [hx, hsum]

theorem norm_uniformSuperposition {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty) :
    ‖uniformSuperposition S‖ = 1 := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsq : ‖uniformSuperposition S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [uniformSuperposition_apply]
    have hterm (x : Fin n → Bool) :
        ‖if x ∈ S then (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 =
          if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      by_cases hx : x ∈ S
      · simp [hx, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]
      · simp [hx]
    simp_rw [hterm]
    rw [← Finset.sum_filter, show (Finset.univ.filter fun x => x ∈ S) = S by ext x; simp,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (uniformSuperposition S)]

/-- Auxiliary enumeration of `{0, 1}^n` placing a chosen element `x₀` at index `0`. -/
private noncomputable def enumWithFirst {n : ℕ} (x₀ : Fin n → Bool) :
    Fin (Fintype.card (Fin n → Bool)) ≃ (Fin n → Bool) :=
  let e := Fintype.equivFin (Fin n → Bool)
  (Equiv.swap (0 : Fin (Fintype.card (Fin n → Bool))) (e x₀)).trans e.symm

private theorem enumWithFirst_zero {n : ℕ} (x₀ : Fin n → Bool) :
    enumWithFirst x₀ ⟨0, Fintype.card_pos⟩ = x₀ := by
  simp [enumWithFirst]

/-- The Section 3.2 replacement family `B' = {χ_S} ∪ (B \ {|x₀⟩})` ordered with `χ_S` first. -/
noncomputable def gramSchmidtRawBasis {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    Fin (Fintype.card (Fin n → Bool)) → Qubits n :=
  fun k => if k.val = 0 then uniformSuperposition S else ket (enumWithFirst hS.choose k)

/-- **Span preservation (Section 3.2, `main.tex:193`)**: replacing `|x₀⟩` (`x₀ ∈ S`) by the
uniform superposition `χ_S` preserves the full span `⊤` of the standard basis. -/
theorem gramSchmidtRawBasis_span_eq_top {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    Submodule.span ℂ (Set.range (gramSchmidtRawBasis S hS)) = ⊤ := by
  rw [eq_top_iff]
  intro ψ _
  rw [← sum_smul_ket ψ]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  set e := enumWithFirst hS.choose
  by_cases hx : x = hS.choose
  · subst hx
    have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hsqrt_ne : ((Real.sqrt S.card : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hket0 : ket hS.choose =
        ((Real.sqrt S.card : ℝ) : ℂ) • uniformSuperposition S -
          ∑ y ∈ S.erase hS.choose, ket y := by
      rw [uniformSuperposition, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hsqrt_ne, one_smul,
        ← Finset.add_sum_erase S (fun y => ket y) hS.choose_spec, add_sub_cancel_right]
    rw [hket0]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.sum_mem _ fun y hy => ?_)
    · refine Submodule.subset_span ⟨⟨0, Fintype.card_pos⟩, ?_⟩
      simp [gramSchmidtRawBasis]
    · have hy_ne : y ≠ hS.choose := (Finset.mem_erase.mp hy).1
      have hne0 : (e.symm y).val ≠ 0 := by
        intro h0
        have heq : e.symm y = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
        have := congrArg e heq
        rw [Equiv.apply_symm_apply] at this
        exact hy_ne (this.trans (enumWithFirst_zero hS.choose))
      refine Submodule.subset_span ⟨e.symm y, ?_⟩
      simp [gramSchmidtRawBasis, hne0, e]
  · have hne0 : (e.symm x).val ≠ 0 := by
      intro h0
      have heq : e.symm x = ⟨0, Fintype.card_pos⟩ := Fin.ext h0
      have := congrArg e heq
      rw [Equiv.apply_symm_apply] at this
      exact hx (this.trans (enumWithFirst_zero hS.choose))
    refine Submodule.subset_span ⟨e.symm x, ?_⟩
    simp [gramSchmidtRawBasis, hne0, e]

/-- The orthonormal basis `B''` obtained by applying Mathlib's `gramSchmidtOrthonormalBasis`
to the Section 3.2 family `gramSchmidtRawBasis S hS`, reindexed by `{0, 1}^n` with `|0⟩_n`
mapped to `χ_S`. -/
noncomputable def initOrthonormalBasis {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    OrthonormalBasis (Fin n → Bool) ℂ (Qubits n) :=
  let hdim : Module.finrank ℂ (Qubits n) = Fintype.card (Fin (Fintype.card (Fin n → Bool))) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  (gramSchmidtOrthonormalBasis (𝕜 := ℂ) hdim (gramSchmidtRawBasis S hS)).reindex
    (enumWithFirst (zeroBits n))

theorem initOrthonormalBasis_zeroBits {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    initOrthonormalBasis S hS (zeroBits n) = uniformSuperposition S := by
  have h0 : (enumWithFirst (zeroBits n)).symm (zeroBits n) = ⟨0, Fintype.card_pos⟩ := by
    rw [Equiv.symm_apply_eq]
    exact (enumWithFirst_zero (zeroBits n)).symm
  have hgs0 : gramSchmidt ℂ (gramSchmidtRawBasis S hS) ⟨0, Fintype.card_pos⟩ =
      uniformSuperposition S := by
    rw [gramSchmidt_def]
    have h0eq : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin n → Bool))) = 0 := rfl
    rw [h0eq]
    have hsum0 :
        ∑ i ∈ Finset.Iio (0 : Fin (Fintype.card (Fin n → Bool))),
          (ℂ ∙ gramSchmidt ℂ (gramSchmidtRawBasis S hS) i).starProjection
            (gramSchmidtRawBasis S hS 0) = 0 :=
      Finset.sum_eq_zero fun i hi => absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
    rw [hsum0, sub_zero]
    simp [gramSchmidtRawBasis]
  have hnormed0 : gramSchmidtNormed ℂ (gramSchmidtRawBasis S hS) ⟨0, Fintype.card_pos⟩ =
      uniformSuperposition S := by
    rw [gramSchmidtNormed, hgs0, norm_uniformSuperposition hS]
    simp
  have hne0 : gramSchmidtNormed ℂ (gramSchmidtRawBasis S hS) ⟨0, Fintype.card_pos⟩ ≠ 0 := by
    rw [hnormed0]
    intro hzero
    have hnorm := norm_uniformSuperposition hS
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  simp only [initOrthonormalBasis, OrthonormalBasis.coe_reindex, Function.comp_apply, h0]
  rw [gramSchmidtOrthonormalBasis_apply _ hne0, hnormed0]

/-- **Gram-Schmidt initialization unitary `U` (Section 3.2, `main.tex:193`)**: the unitary matrix
whose columns are the orthonormal basis vectors `initOrthonormalBasis S hS`. -/
noncomputable def initUnitary {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) : Gate n :=
  let B := initOrthonormalBasis S hS
  ⟨Matrix.of fun y x => (B x).ofLp y, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner :
        (∑ y : Fin n → Bool,
            star (Matrix.of (fun y x => (B x).ofLp y) y a) *
              Matrix.of (fun y x => (B x).ofLp y) y b) =
          @inner ℂ (Qubits n) _ (B a) (B b) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, Matrix.of_apply, mul_comm]
    have hsum :
        (∑ y : Fin n → Bool,
            (star (Matrix.of fun y x => (B x).ofLp y)) a y *
              Matrix.of (fun y x => (B x).ofLp y) y b) =
          @inner ℂ (Qubits n) _ (B a) (B b) := by
      simpa only [Matrix.star_apply] using hinner
    rw [hsum]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, B.orthonormal.1 a, one_pow,
        RCLike.ofReal_one]
    · simp only [hab, ↓reduceIte, B.orthonormal.2 hab]⟩

/-- The `0`-column of `initUnitary S hS` is the uniform superposition `uniformSuperposition S`. -/
theorem initUnitary_col_zero {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (y : Fin n → Bool) :
    (initUnitary S hS : Matrix _ _ ℂ) y (zeroBits n) = (uniformSuperposition S).ofLp y := by
  change (initOrthonormalBasis S hS (zeroBits n)).ofLp y = _
  rw [initOrthonormalBasis_zeroBits]

/-- **State preparation correctness (Section 3.2, `main.tex:191`)**: `initUnitary S hS` maps
`|0⟩_n` to `uniformSuperposition S`. -/
theorem eval_initUnitary_ketZero {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    unitaryEquiv (initUnitary S hS) (ket (zeroBits n)) = uniformSuperposition S := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (zeroBits n)]
  · simp [initUnitary_col_zero]
  · intro x _ hx
    simp [hx]
  · simp

/-- Predicate asserting that a unitary `A : Gate n` prepares `uniformSuperposition S` from
`|0⟩_n`. -/
@[expose] def PreparesUniformOn {n : ℕ} (S : Finset (Fin n → Bool)) (A : Gate n) : Prop :=
  unitaryEquiv A (ket (zeroBits n)) = uniformSuperposition S

theorem preparesUniformOn_initUnitary {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    PreparesUniformOn S (initUnitary S hS) :=
  eval_initUnitary_ketZero S hS

theorem PreparesUniformOn.matrix_col_zero {n : ℕ} {S : Finset (Fin n → Bool)} {A : Gate n}
    (hA : PreparesUniformOn S A) (y : Fin n → Bool) :
    (A : Matrix _ _ ℂ) y (zeroBits n) = (uniformSuperposition S).ofLp y := by
  have h := congrArg (fun ψ : Qubits n => ψ.ofLp y) hA
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (zeroBits n)] at h
  · simpa using h
  · intro x _ hx
    simp [hx]
  · simp

/-! ### Section 3.2 worked example (`j_v = 2`, `L_v = {1, 2, 3}`, `main.tex:196-202`) -/

/-- The `4 × 4` matrix `U_v` printed in Section 3.2 (`main.tex:201`), where the fourth basis
vector has `+1/√2` instead of `-1/√2` in its last entry. -/
noncomputable def printedUvExample : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 1 => 1
    | 1, 0 => ((Real.sqrt 3)⁻¹ : ℝ)
    | 1, 2 => ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ)
    | 2, 0 => ((Real.sqrt 3)⁻¹ : ℝ)
    | 2, 2 => ((-(Real.sqrt 6)⁻¹ : ℝ) : ℂ)
    | 2, 3 => ((Real.sqrt 2)⁻¹ : ℝ)
    | 3, 0 => ((Real.sqrt 3)⁻¹ : ℝ)
    | 3, 2 => ((-(Real.sqrt 6)⁻¹ : ℝ) : ℂ)
    | 3, 3 => ((Real.sqrt 2)⁻¹ : ℝ)
    | _, _ => 0

/-- **Discrepancy witness (`main.tex:198-201`)**: the printed matrix `printedUvExample` is not
unitary because its columns `0` and `3` have inner product `2 / √6 ≠ 0`. -/
theorem printedUvExample_not_mem_unitaryGroup : printedUvExample ∉ unitaryGroup (Fin 4) ℂ := by
  intro hU
  have h1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h03 := congrFun (congrFun h1 0) 3
  rw [Matrix.mul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 3)] at h03
  rw [Fin.sum_univ_four] at h03
  simp only [Matrix.star_apply, printedUvExample, Matrix.of_apply, star_zero, mul_zero,
    zero_add, RCLike.star_def, Complex.conj_ofReal] at h03
  have hreal : ((Real.sqrt 3)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 3)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = 0 := by
    exact_mod_cast h03
  have hpos : (0 : ℝ) < (Real.sqrt 3)⁻¹ * (Real.sqrt 2)⁻¹ := by positivity
  linarith

/-- Sign-corrected `4 × 4` Gram-Schmidt matrix for `L_v = {1, 2, 3}` (flipping the `(3, 3)` entry
to `-1 / √2`). -/
noncomputable def correctedUvExample : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c =>
    match r, c with
    | 0, 1 => 1
    | 1, 0 => ((Real.sqrt 3)⁻¹ : ℝ)
    | 1, 2 => ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ)
    | 2, 0 => ((Real.sqrt 3)⁻¹ : ℝ)
    | 2, 2 => ((-(Real.sqrt 6)⁻¹ : ℝ) : ℂ)
    | 2, 3 => ((Real.sqrt 2)⁻¹ : ℝ)
    | 3, 0 => ((Real.sqrt 3)⁻¹ : ℝ)
    | 3, 2 => ((-(Real.sqrt 6)⁻¹ : ℝ) : ℂ)
    | 3, 3 => ((-(Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    | _, _ => 0

/-- The sign-corrected Section 3.2 matrix is unitary and maps `|0⟩` to
`(0, 1/√3, 1/√3, 1/√3)`. -/
theorem correctedUvExample_mem_unitaryGroup : correctedUvExample ∈ unitaryGroup (Fin 4) ℂ := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c =>
    match r.val, c.val with
    | 0, 1 => 1
    | 1, 0 => (Real.sqrt 3)⁻¹
    | 1, 2 => Real.sqrt 2 / Real.sqrt 3
    | 2, 0 => (Real.sqrt 3)⁻¹
    | 2, 2 => -(Real.sqrt 6)⁻¹
    | 2, 3 => (Real.sqrt 2)⁻¹
    | 3, 0 => (Real.sqrt 3)⁻¹
    | 3, 2 => -(Real.sqrt 6)⁻¹
    | 3, 3 => -(Real.sqrt 2)⁻¹
    | _, _ => 0
  have hmap : correctedUvExample = M.map Complex.ofRealHom := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [correctedUvExample, M]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    rw [← h23]
    linear_combination Real.sqrt 2 * h3
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2s : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3s : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6s : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h00 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ + (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ +
      (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 := by
    field_simp [h3ne]
    nlinarith [h3s]
  have h02 : (Real.sqrt 3)⁻¹ * (Real.sqrt 2 / Real.sqrt 3) +
      -((Real.sqrt 3)⁻¹ * (Real.sqrt 6)⁻¹) + -((Real.sqrt 3)⁻¹ * (Real.sqrt 6)⁻¹) = 0 := by
    field_simp [h3ne, h6ne]
    nlinarith [h2, h3, h23, h36]
  have h20 : Real.sqrt 2 / Real.sqrt 3 * (Real.sqrt 3)⁻¹ +
      -((Real.sqrt 6)⁻¹ * (Real.sqrt 3)⁻¹) + -((Real.sqrt 6)⁻¹ * (Real.sqrt 3)⁻¹) = 0 := by
    field_simp [h3ne, h6ne]
    nlinarith [h2, h3, h23, h36]
  have h22 : Real.sqrt 2 / Real.sqrt 3 * (Real.sqrt 2 / Real.sqrt 3) +
      (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ + (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 := by
    field_simp [h3ne, h6ne]
    nlinarith [h2s, h3s, h6s]
  have h33 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    field_simp [h2ne]
    nlinarith [h2s]
  have hM : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [M, h00, h02, h20, h22, h33]
  rw [Matrix.mem_unitaryGroup_iff', hmap]
  have hstar : star (M.map Complex.ofRealHom) = Mᵀ.map Complex.ofRealHom := by
    ext i j
    simp [Matrix.star_apply]
  rw [hstar, ← Matrix.map_mul, hM, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]

theorem correctedUvExample_mulVec_zero (i : Fin 4) :
    (correctedUvExample *ᵥ Pi.single 0 1) i =
      if i = 0 then 0 else (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (0 : Fin 4)]
  · fin_cases i <;> simp [correctedUvExample]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-! ### Restricted Grover search circuit and exact amplitude evolution (Proposition 1) -/

/-- Specification of an `(n + a + 1)`-qubit phase oracle `O` marking `S'` on the search subspace
`S`, leaving the `a` ancillas in `|0⟩_a` and the phase qubit in `|−⟩`. -/
@[expose] def IsPhaseOracleOn {n a : ℕ} (S S' : Finset (Fin n → Bool))
    (O : Circuit (n + a + 1)) : Prop :=
  ∀ x ∈ S, Circuit.eval O (ketMinusState x (zeroBits a)) =
    (if x ∈ S' then (-1 : ℂ) else 1) • ketMinusState x (zeroBits a)

/-- The diffusion circuit `A · (multi-anticontrolled NOT) · A†` implementing `-A D A†` on the
`|−⟩` phase-kickback slice (`main.tex:161, 321`). -/
noncomputable def diffusionCircuit (n a : ℕ) (A : Gate n) : Circuit (n + a + 1) :=
  [PlacedGate.mk n (star A) (searchEmb n a),
   (CtrlPattern.allZero n).placedGate (searchPhaseEmb n a),
   PlacedGate.mk n A (searchEmb n a)]

/-- One restricted Grover iteration `O` followed by diffusion `A (-D) A†`. -/
noncomputable def groverStepCircuit {n a : ℕ} (A : Gate n) (O : Circuit (n + a + 1)) :
    Circuit (n + a + 1) :=
  O ++ diffusionCircuit n a A

/-- **The restricted Grover search circuit on `n + a + 1` qubits** making `r` oracle queries:
initialize `A ⊗ I_a ⊗ (ZH)`, then apply `r` iterations of `groverStepCircuit A O`. -/
noncomputable def restrictedGroverCircuit {n a : ℕ} (A : Gate n) (O : Circuit (n + a + 1))
    (r : ℕ) : Circuit (n + a + 1) :=
  [PlacedGate.mk n A (searchEmb n a)] ++ phaseInitCircuit n a ++
    (List.replicate r (groverStepCircuit A O)).flatten

theorem restrictedGroverCircuit_zero {n a : ℕ} (A : Gate n) (O : Circuit (n + a + 1)) :
    restrictedGroverCircuit A O 0 =
      [PlacedGate.mk n A (searchEmb n a)] ++ phaseInitCircuit n a := by
  simp [restrictedGroverCircuit]

theorem restrictedGroverCircuit_succ {n a : ℕ} (A : Gate n) (O : Circuit (n + a + 1)) (r : ℕ) :
    restrictedGroverCircuit A O (r + 1) =
      restrictedGroverCircuit A O r ++ groverStepCircuit A O := by
  simp only [restrictedGroverCircuit, List.replicate_succ', List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

/-- Action of the initialization layer `[A[search]] ++ phaseInitCircuit n a` on `|0⟩`. -/
theorem eval_restrictedGrover_init {n a : ℕ} {S : Finset (Fin n → Bool)} {A : Gate n}
    (hA : PreparesUniformOn S A) :
    Circuit.eval ([PlacedGate.mk n A (searchEmb n a)] ++ phaseInitCircuit n a)
      (ket (zeroBits (n + a + 1))) =
      ∑ x : Fin n → Bool,
        (if x ∈ S then (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) else 0) •
          ketMinusState x (zeroBits a) := by
  have hzero : zeroBits (n + a + 1) = regBits (zeroBits n) (zeroBits a) false := by
    rw [← regBits_of_split (zeroBits (n + a + 1))]
    rfl
  have hcomm :
      Circuit.eval ([PlacedGate.mk n A (searchEmb n a)] ++ phaseInitCircuit n a)
        (ket (regBits (zeroBits n) (zeroBits a) false)) =
      (PlacedGate.mk n A (searchEmb n a)).eval
        (Circuit.eval (phaseInitCircuit n a) (ket (regBits (zeroBits n) (zeroBits a) false))) := by
    rw [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    have hket0 :
        (PlacedGate.mk n A (searchEmb n a)).eval (ket (regBits (zeroBits n) (zeroBits a) false)) =
          ∑ x' : Fin n → Bool,
            (A : Matrix _ _ ℂ) x' (zeroBits n) • ket (regBits x' (zeroBits a) false) := by
      ext w
      rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
      have hinv := regBits_of_split w
      have hiff :
          (∀ j, (¬∃ i : Fin n, searchEmb n a i = j) →
              w j = regBits (zeroBits n) (zeroBits a) false j) ↔
            w ∘ ancillaEmb n a = zeroBits a ∧ w (phaseWire n a) = false := by
        constructor
        · intro h
          refine ⟨funext fun j => ?_, ?_⟩
          · have hne : ¬∃ i : Fin n, searchEmb n a i = ancillaEmb n a j := by
              rintro ⟨i, hi⟩
              have hv := congrArg Fin.val hi
              simp only [searchEmb_val, ancillaEmb_val] at hv
              omega
            simpa using h (ancillaEmb n a j) hne
          · have hne : ¬∃ i : Fin n, searchEmb n a i = phaseWire n a := by
              rintro ⟨i, hi⟩
              have hv := congrArg Fin.val hi
              simp only [searchEmb_val, phaseWire_val] at hv
              omega
            simpa using h (phaseWire n a) hne
        · rintro ⟨hy, hb⟩ j hj
          have hge : ¬ (j.val < n) := fun hlt =>
            hj ⟨⟨j.val, hlt⟩, Fin.ext (by simp [searchEmb_val])⟩
          rw [← hinv, hy, hb]
          by_cases hlt : j.val < n + a
          · have hj' : j = ancillaEmb n a ⟨j.val - n, by omega⟩ :=
              Fin.ext (by simp [ancillaEmb_val]; omega)
            rw [hj', regBits_ancillaEmb, regBits_ancillaEmb]
          · have hj' : j = phaseWire n a :=
              Fin.ext (by have := j.isLt; simp only [phaseWire_val]; omega)
            rw [hj', regBits_phaseWire, regBits_phaseWire]
      set M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := A.1
      rw [if_congr hiff rfl rfl, regBits_comp_searchEmb]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
        smul_eq_mul]
      rw [← hinv]
      simp only [regBits_comp_searchEmb, regBits_comp_ancillaEmb, regBits_phaseWire, regBits_eq_iff]
      by_cases h : w ∘ ancillaEmb n a = zeroBits a ∧ w (phaseWire n a) = false
      · simp only [h, and_true, ↓reduceIte, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (w ∘ searchEmb n a)]
        · simp
        · intro x' _ hne
          simp [Ne.symm hne]
        · simp
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun x' _ => ?_
        exact mul_eq_zero_of_right _ (ite_eq_right fun h' => h'.2)
    rw [hket0, map_sum, eval_phaseInitCircuit_ket, eval_place_search_ketMinusState]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [map_smul, eval_phaseInitCircuit_ket]
  rw [hzero, hcomm, eval_phaseInitCircuit_ket, eval_place_search_ketMinusState]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hA.matrix_col_zero, uniformSuperposition_apply]

/-- **Action of `diffusionCircuit n a A` on the `|−⟩` slice**: it acts as
`I - 2 |χ_S⟩⟨χ_S| = -(2 |χ_S⟩⟨χ_S| - I)`. -/
theorem eval_diffusionCircuit_sum {n a : ℕ} {S : Finset (Fin n → Bool)}
    {A : Gate n} (hA : PreparesUniformOn S A) (c : (Fin n → Bool) → ℂ) :
    Circuit.eval (diffusionCircuit n a A) (∑ x : Fin n → Bool, c x • ketMinusState x (zeroBits a)) =
      ∑ x : Fin n → Bool,
        (c x - 2 * (if x ∈ S then (S.card : ℂ)⁻¹ * ∑ z ∈ S, c z else 0)) •
          ketMinusState x (zeroBits a) := by
  have hsq : (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) * (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) =
      (S.card : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  set M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := A.1
  have hunit : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp A.2
  rw [diffusionCircuit, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  -- Step 1: apply `A†` on the search register.
  have hstep1 :
      (PlacedGate.mk n (star A) (searchEmb n a)).eval
        (∑ x : Fin n → Bool, c x • ketMinusState x (zeroBits a)) =
      ∑ w : Fin n → Bool,
        (∑ x : Fin n → Bool, (star M) w x * c x) •
          ketMinusState w (zeroBits a) := by
    simp only [map_sum, map_smul, eval_place_search_ketMinusState, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]
    rfl
  rw [hstep1]
  -- Step 2: apply multi-anticontrolled NOT on `searchPhaseEmb n a`.
  have hstep2 :
      ((CtrlPattern.allZero n).placedGate (searchPhaseEmb n a)).eval
        (∑ w : Fin n → Bool,
          (∑ x : Fin n → Bool, (star M) w x * c x) •
            ketMinusState w (zeroBits a)) =
      ∑ w : Fin n → Bool,
        ((if w = zeroBits n then (-1 : ℂ) else 1) *
          ∑ x : Fin n → Bool, (star M) w x * c x) •
          ketMinusState w (zeroBits a) := by
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [eval_placedGate_ctrlPattern_ketMinusState _ _ (searchPhaseEmb_last n a)]
    have hmatch :
        ((CtrlPattern.allZero n).matchesBits fun i =>
            regBits w (zeroBits a) false (searchPhaseEmb n a i.castSucc)) = true ↔
          w = zeroBits n := by
      simp only [searchPhaseEmb_castSucc, regBits_searchEmb]
      exact CtrlPattern.matchesBits_allZero_iff w
    rw [if_congr hmatch rfl rfl, smul_smul, mul_comm]
  rw [hstep2]
  -- Step 3: apply `A` on the search register and simplify via `A * A† = 1`.
  simp only [map_sum, map_smul, eval_place_search_ketMinusState, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  -- Rewrite `(if w = zeroBits n then -1 else 1)` as `1 - 2 * (if w = zeroBits n then 1 else 0)`.
  have hsplit (w : Fin n → Bool) :
      ((if w = zeroBits n then (-1 : ℂ) else 1) *
          ∑ x : Fin n → Bool, (star M) w x * c x) * (A : Matrix _ _ ℂ) y w =
      (M y w * ∑ x : Fin n → Bool, (star M) w x * c x) -
        2 * (if w = zeroBits n then
          M y w * ∑ x : Fin n → Bool, (star M) w x * c x
        else 0) := by
    change ((if w = zeroBits n then (-1 : ℂ) else 1) *
        ∑ x : Fin n → Bool, (star M) w x * c x) * M y w = _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun w _ => hsplit w, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  · -- First term: `∑ w, A_{y, w} * (∑ x, (A†)_{w, x} * c x) = c y`.
    rw [Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _, Finset.sum_comm]
    have hmul (x : Fin n → Bool) :
        ∑ w : Fin n → Bool, M y w * ((star M) w x * c x) =
          (if y = x then 1 else 0) * c x := by
      have h1 :
          ∑ w : Fin n → Bool, M y w * ((star M) w x * c x) =
            (∑ w : Fin n → Bool, M y w * (star M) w x) * c x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [h1]
      have hent := congrFun (congrFun hunit y) x
      rw [Matrix.mul_apply, Matrix.one_apply] at hent
      rw [hent]
    rw [Finset.sum_congr rfl fun x _ => hmul x]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ y) h
  · -- Second term: `w = zeroBits n` projection onto `uniformSuperposition S`.
    rw [Finset.sum_eq_single (zeroBits n)]
    · have hM0 (z : Fin n → Bool) : M z (zeroBits n) = (uniformSuperposition S).ofLp z :=
        hA.matrix_col_zero z
      simp only [↓reduceIte, hM0, uniformSuperposition_apply]
      have hrow :
          ∑ x : Fin n → Bool, (star M) (zeroBits n) x * c x =
            (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) * ∑ x ∈ S, c x := by
        have hfilt : (Finset.univ.filter fun x => x ∈ S) = S := by ext x; simp
        rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.star_apply, hM0 x, uniformSuperposition_apply]
        by_cases hx : x ∈ S
        · simp [hx, RCLike.star_def, Complex.conj_ofReal]
        · simp [hx]
      rw [hrow]
      by_cases hy : y ∈ S
      · simp only [hy, ↓reduceIte]
        linear_combination 2 * (∑ x ∈ S, c x) * hsq
      · simp [hy]
    · intro w _ hw
      exact ite_eq_right fun h => absurd h hw
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **Exact amplitude evolution of restricted Grover search** (`main.tex:154-166`): after `r`
queries, every marked state `x ∈ S'` has amplitude `(-1)^r sin((2r + 1) θ) / √|S'|`, every
unmarked state `x ∈ S \ S'` has amplitude `(-1)^r cos((2r + 1) θ) / √(|S| - |S'|)`, and every
state `x ∉ S` has amplitude `0`, where `θ = searchAngle |S| |S'| = arcsin(√(|S'| / |S|))`. -/
theorem restrictedGroverCircuit_run {n a : ℕ} {S S' : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (hsub : S' ⊆ S) {A : Gate n} (hA : PreparesUniformOn S A)
    {O : Circuit (n + a + 1)} (hO : IsPhaseOracleOn S S' O) (r : ℕ) :
    Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1)) =
      ∑ x : Fin n → Bool,
        ((-1 : ℂ) ^ r *
          if x ∈ S then
            ((if x ∈ S' then
                Real.sin ((2 * r + 1) * searchAngle S.card S'.card) / Real.sqrt S'.card
              else
                Real.cos ((2 * r + 1) * searchAngle S.card S'.card) /
                  Real.sqrt (S.card - S'.card) : ℝ) : ℂ)
          else 0) • ketMinusState x (zeroBits a) := by
  set N := S.card
  set t := S'.card
  have hN : 0 < N := hS.card_pos
  have htN : t ≤ N := Finset.card_le_card hsub
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htN' : (t : ℝ) ≤ N := Nat.cast_le.mpr htN
  set θ := searchAngle N t
  set sN := Real.sqrt N
  set st := Real.sqrt t
  set su := Real.sqrt (N - t)
  have hsN : 0 < sN := Real.sqrt_pos.mpr hN0
  have hsN2 : sN ^ 2 = N := Real.sq_sqrt hN0.le
  have hst2 : st ^ 2 = t := Real.sq_sqrt (Nat.cast_nonneg t)
  have hsu2 : su ^ 2 = N - t := Real.sq_sqrt (by linarith)
  have hs : Real.sin θ = st / sN := by
    rw [sin_searchAngle htN, Real.sqrt_div' _ hN0.le]
  have hc : Real.cos θ = su / sN := by
    have hsub' : (1 : ℝ) - t / N = (N - t) / N := by field_simp
    rw [cos_searchAngle, hsub', Real.sqrt_div' _ hN0.le]
  have hmarked : ∀ x ∈ S', st ≠ 0 := fun x hx =>
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩ : 0 < t))).ne'
  have hunmarked : ∀ x ∈ S, x ∉ S' → su ≠ 0 := fun x hx hx' => by
    have hlt : t < N := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => hx' (heq ▸ hx)⟩)
    exact (Real.sqrt_pos.mpr (sub_pos.mpr (Nat.cast_lt.mpr hlt))).ne'
  induction r with
  | zero =>
    rw [Circuit.run, restrictedGroverCircuit_zero, eval_restrictedGrover_init hA]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    by_cases hx : x ∈ S
    · by_cases hx' : x ∈ S'
      · simp only [pow_zero, one_mul, hx, hx', ↓reduceIte, Nat.cast_zero, mul_zero, zero_add,
          hs, div_div_cancel_left₀ (hmarked x hx'), sN]
        rfl
      · simp only [pow_zero, one_mul, hx, hx', ↓reduceIte, Nat.cast_zero, mul_zero, zero_add,
          hc, div_div_cancel_left₀ (hunmarked x hx hx'), sN]
        rfl
    · simp [hx]
  | succ r ih =>
    rw [Circuit.run, restrictedGroverCircuit_succ, Circuit.eval_append]
    change Circuit.eval (groverStepCircuit A O)
      (Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1))) = _
    rw [ih, groverStepCircuit, Circuit.eval_append]
    set Sval := Real.sin ((2 * r + 1) * θ) with hSval
    set Cval := Real.cos ((2 * r + 1) * θ) with hCval
    -- Apply the oracle `O` to the sum.
    have hOstep :
        Circuit.eval O
          (∑ x : Fin n → Bool,
            ((-1 : ℂ) ^ r *
              if x ∈ S then
                ((if x ∈ S' then Sval / st else Cval / su : ℝ) : ℂ)
              else 0) • ketMinusState x (zeroBits a)) =
        ∑ x : Fin n → Bool,
          ((-1 : ℂ) ^ r *
            if x ∈ S then
              ((if x ∈ S' then -(Sval / st) else Cval / su : ℝ) : ℂ)
            else 0) • ketMinusState x (zeroBits a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S
      · rw [map_smul, hO x hx, smul_smul]
        congr 1
        by_cases hx' : x ∈ S' <;> simp [hx, hx']
      · simp [hx]
    rw [hOstep, eval_diffusionCircuit_sum hA]
    -- Compute the sum over `S` after the oracle.
    have hmul {q a : ℝ} (hq : q ^ 2 = a) (y : ℝ) : a * (y / q) = q * y := by
      rcases eq_or_ne q 0 with rfl | h
      · simp [← hq]
      · rw [← hq, sq, ← mul_div_assoc, mul_assoc, mul_div_cancel_left₀ _ h]
    have hta : (t : ℝ) * (Sval / st) = st * Sval := hmul hst2 Sval
    have hub : ((N : ℝ) - t) * (Cval / su) = su * Cval := hmul hsu2 Cval
    have hsum :
        (∑ z ∈ S,
          (-1 : ℂ) ^ r *
            if z ∈ S then ((if z ∈ S' then -(Sval / st) else Cval / su : ℝ) : ℂ) else 0) =
          (-1 : ℂ) ^ r * ((-(st * Sval) + su * Cval : ℝ) : ℂ) := by
      have hterm : ∀ z ∈ S,
          (-1 : ℂ) ^ r *
            (if z ∈ S then ((if z ∈ S' then -(Sval / st) else Cval / su : ℝ) : ℂ) else 0) =
            (-1 : ℂ) ^ r *
              (if z ∈ S' then ((-(Sval / st) : ℝ) : ℂ) else ((Cval / su : ℝ) : ℂ)) := by
        intro z hz
        by_cases hz' : z ∈ S' <;> simp [hz, hz']
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have hcardT : (S.filter fun z => z ∈ S').card = t := by
        have : S.filter (fun z => z ∈ S') = S' := by
          ext z
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h => hsub h
        rw [this]
      have hcardF : (S.filter fun z => z ∉ S').card = N - t := by
        have : S.filter (fun z => z ∉ S') = S \ S' := by ext z; simp [Finset.mem_sdiff]
        rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      rw [hcardT, hcardF, nsmul_eq_mul, nsmul_eq_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, Nat.cast_sub htN, mul_neg, hta, hub]
    have harg : (2 * ((r + 1 : ℕ) : ℝ) + 1) * θ = (2 * r + 1) * θ + 2 * θ := by
      push_cast; ring
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, hsum, pow_succ]
      by_cases hx' : x ∈ S'
      · simp only [hx', ↓reduceIte]
        have hst0 := hmarked x hx'
        have hrel : sN ^ 2 = st ^ 2 + su ^ 2 := by rw [hsN2, hst2, hsu2]; ring
        have hreal :
            -(Sval / st) - 2 * ((N : ℝ)⁻¹ * (-(st * Sval) + su * Cval)) =
              -(Real.sin ((2 * ((r + 1 : ℕ) : ℝ) + 1) * θ) / st) := by
          rw [harg, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, hs, hc, ← hSval, ← hCval]
          field_simp [hsN.ne', hst0]
          rw [← hsN2]
          linear_combination -(2 * Sval * sN ^ 2) * hrel
        have hC := congrArg (Complex.ofReal : ℝ → ℂ) hreal
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv,
          Complex.ofReal_ofNat, Complex.ofReal_natCast] at hC
        rw [Complex.ofReal_neg]
        linear_combination (-1 : ℂ) ^ r * hC
      · simp only [hx', ↓reduceIte]
        have hsu0 := hunmarked x hx hx'
        have hreal :
            Cval / su - 2 * ((N : ℝ)⁻¹ * (-(st * Sval) + su * Cval)) =
              -(Real.cos ((2 * ((r + 1 : ℕ) : ℝ) + 1) * θ) / su) := by
          rw [harg, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul, hs, hc, ← hSval, ← hCval]
          field_simp [hsN.ne', hsu0]
          rw [← hsN2]
          ring
        have hC := congrArg (Complex.ofReal : ℝ → ℂ) hreal
        simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv,
          Complex.ofReal_ofNat, Complex.ofReal_natCast] at hC
        linear_combination (-1 : ℂ) ^ r * hC
    · simp [hx]

/-- **Exact marked measurement probability**: measuring the search register after `r` restricted
Grover iterations returns a marked state in `S'` with probability
`sin²((2r + 1) · searchAngle |S| |S'|)`. -/
theorem restrictedGrover_measureProb_marked {n a : ℕ} {S S' : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (hsub : S' ⊆ S) {A : Gate n} (hA : PreparesUniformOn S A)
    {O : Circuit (n + a + 1)} (hO : IsPhaseOracleOn S S' O) (r : ℕ) :
    measureProb (Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1)))
        (searchOutcomeSet S') =
      Real.sin ((2 * r + 1) * searchAngle S.card S'.card) ^ 2 := by
  rw [restrictedGroverCircuit_run hS hsub hA hO r,
    measureProb_searchOutcomeSet_sum_ketMinusState]
  have hterm : ∀ x ∈ S',
      ‖(-1 : ℂ) ^ r *
        if x ∈ S then
          ((if x ∈ S' then
              Real.sin ((2 * r + 1) * searchAngle S.card S'.card) / Real.sqrt S'.card
            else
              Real.cos ((2 * r + 1) * searchAngle S.card S'.card) /
                Real.sqrt (S.card - S'.card) : ℝ) : ℂ)
        else 0‖ ^ 2 =
        (Real.sin ((2 * r + 1) * searchAngle S.card S'.card) / Real.sqrt S'.card) ^ 2 := by
    intro x hx'
    have hx : x ∈ S := hsub hx'
    simp only [hx, hx', ↓reduceIte, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos S'.card with h0 | hpos
  · simp [h0, searchAngle_zero]
  · have hpos' : (0 : ℝ) < S'.card := Nat.cast_pos.mpr hpos
    rw [div_pow, Real.sq_sqrt hpos'.le]
    field_simp [hpos'.ne']

/-- **Exact probability of measuring a single marked state `x ∈ S'`**. -/
theorem restrictedGrover_measureProb_each_marked {n a : ℕ} {S S' : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (hsub : S' ⊆ S) {A : Gate n} (hA : PreparesUniformOn S A)
    {O : Circuit (n + a + 1)} (hO : IsPhaseOracleOn S S' O) (r : ℕ)
    {x : Fin n → Bool} (hx' : x ∈ S') :
    measureProb (Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1)))
        (searchOutcomeSet {x}) =
      Real.sin ((2 * r + 1) * searchAngle S.card S'.card) ^ 2 / S'.card := by
  have hx : x ∈ S := hsub hx'
  have hpos : (0 : ℝ) < S'.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx'⟩)
  rw [restrictedGroverCircuit_run hS hsub hA hO r,
    measureProb_searchOutcomeSet_sum_ketMinusState, Finset.sum_singleton]
  simp only [hx, hx', ↓reduceIte, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hpos.le]

/-- **Exact probability of measuring a single unmarked state `x ∈ S \ S'`**. -/
theorem restrictedGrover_measureProb_each_unmarked {n a : ℕ} {S S' : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (hsub : S' ⊆ S) {A : Gate n} (hA : PreparesUniformOn S A)
    {O : Circuit (n + a + 1)} (hO : IsPhaseOracleOn S S' O) (r : ℕ)
    {x : Fin n → Bool} (hx : x ∈ S) (hx' : x ∉ S') :
    measureProb (Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1)))
        (searchOutcomeSet {x}) =
      Real.cos ((2 * r + 1) * searchAngle S.card S'.card) ^ 2 / (S.card - S'.card) := by
  have hlt : S'.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun heq => hx' (heq ▸ hx)⟩)
  have hpos : (0 : ℝ) < (S.card : ℝ) - S'.card := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  rw [restrictedGroverCircuit_run hS hsub hA hO r,
    measureProb_searchOutcomeSet_sum_ketMinusState, Finset.sum_singleton]
  simp only [hx, hx', ↓reduceIte, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hpos.le]

/-- **Zero support outside `S` (`main.tex:90, 163`)**: states outside `S` are never measured. -/
theorem restrictedGrover_measureProb_outside_eq_zero {n a : ℕ} {S S' : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (hsub : S' ⊆ S) {A : Gate n} (hA : PreparesUniformOn S A)
    {O : Circuit (n + a + 1)} (hO : IsPhaseOracleOn S S' O) (r : ℕ)
    {T : Finset (Fin n → Bool)} (hdisj : Disjoint T S) :
    measureProb (Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1)))
        (searchOutcomeSet T) = 0 := by
  rw [restrictedGroverCircuit_run hS hsub hA hO r,
    measureProb_searchOutcomeSet_sum_ketMinusState]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hnot : x ∉ S := Finset.disjoint_left.mp hdisj hx
  simp [hnot]

/-- Elementary trigonometric lower bound for optimal Grover iteration count
`r = ⌊π / (4θ)⌋₊`: for `0 < t ≤ N`, `r ≤ (π/4) √(N/t)` and
`sin²((2r + 1)θ) ≥ max(t/N, 1 - t/N) ≥ 1/2`. -/
theorem grover_optimal_iter_bounds {N t : ℕ} (ht : 0 < t) (htN : t ≤ N) :
    let θ := searchAngle N t
    let r := ⌊Real.pi / (4 * θ)⌋₊
    (r : ℝ) ≤ Real.pi / 4 * Real.sqrt (N / t) ∧
      max ((t : ℝ) / N) (1 - (t : ℝ) / N) ≤ Real.sin ((2 * r + 1) * θ) ^ 2 ∧
      (1 / 2 : ℝ) ≤ Real.sin ((2 * r + 1) * θ) ^ 2 := by
  intro θ r
  have hN : 0 < N := lt_of_lt_of_le ht htN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hs : Real.sin θ = Real.sqrt (t / N) := sin_searchAngle htN
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (div_pos ht0 hN0))
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hr_le : (r : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hr_lt : Real.pi / (4 * θ) < r + 1 := Nat.lt_floor_add_one _
  have hquery : (r : ℝ) ≤ Real.pi / 4 * Real.sqrt (N / t) := by
    calc
      (r : ℝ) ≤ Real.pi / (4 * θ) := hr_le
      _ ≤ Real.pi / (4 * Real.sin θ) := by
        gcongr
        rw [hs]
        positivity
      _ = Real.pi / 4 * Real.sqrt (N / t) := by
        rw [hs, Real.sqrt_div ht0.le, Real.sqrt_div hN0.le]
        have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
        have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
        field_simp [hst, hsN]
  have hmax : max ((t : ℝ) / N) (1 - (t : ℝ) / N) ≤ Real.sin ((2 * r + 1) * θ) ^ 2 := by
    by_cases hhalf : 2 * t ≤ N
    · have hle_half : (t : ℝ) / N ≤ 1 - (t : ℝ) / N := by
        have h2t : (2 : ℝ) * t ≤ N := by exact_mod_cast hhalf
        rw [le_sub_iff_add_le, ← two_mul, mul_div_assoc', div_le_one hN0]
        linarith
      rw [max_eq_right hle_half]
      set y := (2 * (r : ℝ) + 1) * θ
      have hy1 : y ≤ Real.pi / 2 + θ := by
        nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * θ)).mp hr_le]
      have hy2 : Real.pi / 2 - θ < y := by
        nlinarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * θ)).mp hr_lt]
      have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
        rw [← Real.sin_pi_div_two_sub]
        have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi (by linarith)
        have h2 : -Real.sin θ ≤ Real.sin (Real.pi / 2 - y) := by
          rw [← Real.sin_neg]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        nlinarith
      rw [hs, Real.sq_sqrt (div_nonneg ht0.le hN0.le)] at hcos
      nlinarith [Real.sin_sq_add_cos_sq y]
    · -- `N < 2 * t`, so `θ > π / 4`, hence `π / (4θ) < 1`, so `r = 0` and `sin² θ = t / N`.
      have hgt_half : (1 : ℝ) - (t : ℝ) / N ≤ (t : ℝ) / N := by
        have h2t : (N : ℝ) < 2 * t := by exact_mod_cast (show N < 2 * t by omega)
        rw [sub_le_iff_le_add, ← two_mul, mul_div_assoc', one_le_div hN0]
        linarith
      rw [max_eq_left hgt_half]
      have hθ_gt : Real.pi / 4 < θ := by
        have hsin_gt : Real.sin (Real.pi / 4) < Real.sin θ := by
          rw [Real.sin_pi_div_four, hs]
          have hsq_lt : (Real.sqrt 2 / 2) ^ 2 < (t : ℝ) / N := by
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            have h2t : (N : ℝ) < 2 * t := by exact_mod_cast (show N < 2 * t by omega)
            rw [lt_div_iff₀ hN0]
            linarith
          have h1 : Real.sqrt ((Real.sqrt 2 / 2) ^ 2) < Real.sqrt ((t : ℝ) / N) :=
            Real.sqrt_lt_sqrt (by positivity) hsq_lt
          rwa [Real.sqrt_sq (by positivity)] at h1
        by_contra hle
        push Not at hle
        exact (not_lt_of_ge (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith) hle)) hsin_gt
      have hlt1 : Real.pi / (4 * θ) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hr0 : r = 0 := Nat.floor_eq_zero.mpr hlt1
      simp only [hr0, Nat.cast_zero, mul_zero, zero_add, one_mul, hs,
        Real.sq_sqrt (div_nonneg ht0.le hN0.le), le_rfl]
  refine ⟨hquery, hmax, ?_⟩
  have hhalf_le : (1 / 2 : ℝ) ≤ max ((t : ℝ) / N) (1 - (t : ℝ) / N) := by
    rcases le_total ((t : ℝ) / N) (1 / 2) with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans h (le_max_left _ _)
  exact le_trans hhalf_le hmax

/-- **Proposition 1 (`prop:subspaceGrover`, Restricted Grover search, `main.tex:88-91`)**:
Given a nonempty search subspace `S ⊆ {0, 1}^n`, a nonempty marked subset `S' ⊆ S`, and an
`(n + a + 1)`-qubit oracle `O` using `a` ancillas that marks `S'` on `S`, there exists an
`(n + a + 1)`-qubit circuit `restrictedGroverCircuit (initUnitary S hS) O r` making `r` queries
such that:
1. `r ≤ (π / 4) √(|S| / |S'|) ≤ (π / 4) √(2^n / |S'|)`;
2. measuring the search register returns a marked state in `S'` with probability
   `≥ max(|S'| / |S|, 1 - |S'| / |S|) ≥ 1 / 2`;
3. states outside `S` are never measured (probability `0`). -/
theorem prop_subspaceGrover {n a : ℕ} {S S' : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (hS' : S'.Nonempty) (hsub : S' ⊆ S)
    {O : Circuit (n + a + 1)} (hO : IsPhaseOracleOn S S' O) :
    let A := initUnitary S hS
    let r := ⌊Real.pi / (4 * searchAngle S.card S'.card)⌋₊
    let ψ := Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1))
    (r : ℝ) ≤ Real.pi / 4 * Real.sqrt (S.card / S'.card) ∧
      (r : ℝ) ≤ Real.pi / 4 * Real.sqrt ((2 ^ n : ℝ) / S'.card) ∧
      max ((S'.card : ℝ) / S.card) (1 - (S'.card : ℝ) / S.card) ≤
        measureProb ψ (searchOutcomeSet S') ∧
      (1 / 2 : ℝ) ≤ measureProb ψ (searchOutcomeSet S') ∧
      measureProb ψ (searchOutcomeSet Sᶜ) = 0 := by
  intro A r ψ
  have hA : PreparesUniformOn S A := preparesUniformOn_initUnitary S hS
  have ht : 0 < S'.card := hS'.card_pos
  have htN : S'.card ≤ S.card := Finset.card_le_card hsub
  obtain ⟨hq, hmax, hhalf⟩ := grover_optimal_iter_bounds ht htN
  have hprob : measureProb ψ (searchOutcomeSet S') =
      Real.sin ((2 * r + 1) * searchAngle S.card S'.card) ^ 2 :=
    restrictedGrover_measureProb_marked hS hsub hA hO r
  have hcard_le : (S.card : ℝ) ≤ (2 ^ n : ℝ) := by
    have h1 : S.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ S
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hq2 : (r : ℝ) ≤ Real.pi / 4 * Real.sqrt ((2 ^ n : ℝ) / S'.card) := by
    refine le_trans hq ?_
    gcongr
  have hzero : measureProb ψ (searchOutcomeSet Sᶜ) = 0 :=
    restrictedGrover_measureProb_outside_eq_zero hS hsub hA hO r disjoint_compl_left
  exact ⟨hq, hq2, hprob ▸ hmax, hprob ▸ hhalf, hzero⟩

/-- **Unknown-count BBHT companion (`main.tex:132`)**: without knowing `|S'|`, sampling `r`
uniformly from `{0, …, M - 1}` with `c² |S| ≤ M²` (`c ≥ 1`) achieves average marked-state
measurement probability at least `1/2 - 1/(4c)` using at most `M - 1` queries, while still
never measuring states outside `S`. -/
theorem prop_subspaceGrover_unknown_count {n a : ℕ} {S S' : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (hS' : S'.Nonempty) (hsub : S' ⊆ S)
    {A : Gate n} (hA : PreparesUniformOn S A)
    {O : Circuit (n + a + 1)} (hO : IsPhaseOracleOn S S' O)
    {c : ℝ} (hc : 1 ≤ c) {M : ℕ} (hM : c ^ 2 * S.card ≤ (M : ℝ) ^ 2) :
    0 < M ∧
      1 / 2 - 1 / (4 * c) ≤
        (∑ r ∈ Finset.range M,
          measureProb (Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1)))
            (searchOutcomeSet S')) / M ∧
      ∀ r ∈ Finset.range M,
        measureProb (Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1)))
          (searchOutcomeSet Sᶜ) = 0 := by
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hMpos : 0 < M := by
    by_contra h0
    have hMeq : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hMeq, Nat.cast_zero, zero_pow two_ne_zero] at hM
    nlinarith [sq_pos_of_pos (show (0 : ℝ) < c by linarith)]
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hprob (r : ℕ) :
      measureProb (Circuit.run (restrictedGroverCircuit A O r) (zeroBits (n + a + 1)))
          (searchOutcomeSet S') =
        Real.sin ((2 * r + 1) * searchAngle S.card S'.card) ^ 2 :=
    restrictedGrover_measureProb_marked hS hsub hA hO r
  refine ⟨hMpos, ?_, fun r _ =>
    restrictedGrover_measureProb_outside_eq_zero hS hsub hA hO r disjoint_compl_left⟩
  simp_rw [hprob]
  rcases eq_or_lt_of_le (Finset.card_le_card hsub) with heq | hlt
  · -- `|S'| = |S|`: every iteration succeeds with probability `1`.
    have hangle : searchAngle S.card S'.card = Real.pi / 2 := by
      rw [heq]
      exact searchAngle_self hS.card_pos
    have hterm : ∀ r ∈ Finset.range M,
        Real.sin ((2 * (r : ℝ) + 1) * searchAngle S.card S'.card) ^ 2 = 1 := by
      intro r _
      rw [hangle, show (2 * (r : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + r * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_pow, ← pow_mul, mul_comm r 2, pow_mul,
        neg_one_sq, one_pow, one_mul, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      div_self hM0.ne']
    have hc_pos : (0 : ℝ) < 4 * c := by linarith
    have : 0 ≤ 1 / (4 * c) := by positivity
    linarith
  · -- `1 ≤ |S'| < |S|`: directly apply `Cslib.Quantum.le_sum_sin_sq` and
    -- `Cslib.Quantum.le_mul_sin_two_mul_searchAngle`!
    have hcsin : c ≤ (M : ℝ) * Real.sin (2 * searchAngle S.card S'.card) :=
      le_mul_sin_two_mul_searchAngle (N := S.card) hS'.card_pos hlt (by linarith) hM
    have hsin_pos : 0 < Real.sin (2 * searchAngle S.card S'.card) := by
      by_contra hle
      push Not at hle
      have hmul_le : (M : ℝ) * Real.sin (2 * searchAngle S.card S'.card) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hM0.le hle
      linarith
    have hsum_le := le_sum_sin_sq (searchAngle S.card S'.card) M hsin_pos
    rw [le_div_iff₀ hM0]
    have hinv : 1 / (4 * Real.sin (2 * searchAngle S.card S'.card)) ≤ M / (4 * c) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hsub_le : (1 / 2 - 1 / (4 * c)) * M = (M : ℝ) / 2 - M / (4 * c) := by ring
    linarith

/-! ### Unrestricted Grover specialization and Figure 1 example (`main.tex:112-152`) -/

/-- **Figure 1 (`fig:groverExample`, `main.tex:134-152`)**: for `n = 3`, full search space
`S = {0, 1}^3`, and `S' = {|010⟩, |011⟩}` (`|S| = 8`, `|S'| = 2`), a single Grover iteration
(`r = 1`) measures a marked state with certainty (`probability = 1`). -/
theorem fig1_groverExample_prob_one {a : ℕ} {O : Circuit (3 + a + 1)}
    (hO : IsPhaseOracleOn (Finset.univ : Finset (Fin 3 → Bool))
      ({![false, true, false], ![false, true, true]} : Finset (Fin 3 → Bool)) O) :
    let S : Finset (Fin 3 → Bool) := Finset.univ
    let S' : Finset (Fin 3 → Bool) := {![false, true, false], ![false, true, true]}
    measureProb
      (Circuit.run (restrictedGroverCircuit (initUnitary S Finset.univ_nonempty) O 1)
        (zeroBits (3 + a + 1)))
      (searchOutcomeSet S') = 1 := by
  intro S S'
  have hS : S.Nonempty := Finset.univ_nonempty
  have hsub : S' ⊆ S := Finset.subset_univ _
  rw [restrictedGrover_measureProb_marked hS hsub (preparesUniformOn_initUnitary S hS) hO 1]
  have hcardS : S.card = 8 := by decide
  have hcardS' : S'.card = 2 := by decide
  rw [hcardS, hcardS']
  have hθ : searchAngle 8 2 = Real.pi / 6 := by
    rw [searchAngle]
    have hval : Real.sqrt ((2 : ℕ) / (8 : ℕ) : ℝ) = 1 / 2 := by
      rw [show ((2 : ℕ) / (8 : ℕ) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hval, ← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [hθ, show (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 by norm_num; ring,
    Real.sin_pi_div_two, one_pow]

end Papers.arxiv_2108_09061
