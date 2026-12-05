module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Cole, Steve Kirkland, "Clusters in
   Markov chains via singular vectors of Laplacian matrices", arXiv:2108.12658 (arXiv:2108.12658v1),
   https://arxiv.org/abs/2108.12658, DOI: https://doi.org/10.1016/j.laa.2022.11.015. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12658.ClusteringGuarantees

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Small Coupling-Diagonal Counterexample (`ex:smalldiag` & Appendix A)

Formalizes the complete spectral, singular-vector, and coupling-matrix analysis of Example
`ex:smalldiag` (Section 2.4) and Appendix A (`sec:smalldiag`) of Sam Cole and Steve Kirkland,
*"Clusters in Markov chains via singular vectors of Laplacian matrices"* (`arXiv:2108.12658v1`),
under standard Lean axioms:

1. **Parametric transition matrix (`smallDiagMatrix`)**: the `n × n` (`4 ≤ n`) transition matrix
   with first row `(1 - ε, ε, 0, …, 0)`, second row `(0, 1 - δ, δ/(n - 2), …, δ/(n - 2))`, and
   remaining `n - 2` rows `(x, y, 0, …, 1 - x - y, …, 0)`, proved row-stochastic and irreducible.
2. **Exact Laplacian Gram matrix and equitable quotient (`smallDiagQuotientMatrix`)**: exact
   block entries of `(1 - T) * (1 - T)ᵀ`, equitable partition into `{0}`, `{1}`, and
   `{2, …, n - 1}`, explicit factorization `X * (X ^ 2 - C b * X + C c)` of the `3 × 3` quotient
   characteristic polynomial, and full characteristic polynomial factorization
   `M.charpoly * (X - C ((x + y) ^ 2)) ^ (n - 3)` via `Matrix.shiftedBlockEquitableMatrix`.
3. **Exact left singular vector, linear-system sign/prefactor analysis, and prefactor
   cancellation**: derivation of the `2 × 2` linear system for `(1, -a, -b, …, -b)ᵀ`, exact
   eigenvector scaling `pref = ε / (-det Sub)`, concrete `n = 5` disproof of the unscaled vector
   `u_raw`, and invariance of the `(2, 2)` coupling entry `smallDiagCouplingMu` under positive
   rescaling of `(a, b)`.
4. **Concrete `n = 5` counterexample (`smallDiag_counterexample_fin_five`)**: explicit rational
   parameters (`x = 1/5`, `y = 3/10`, `ε = 1/100`, `δ = 1/10000`) for which `T` is row-stochastic
   and irreducible, `σ = σ_{5 - 2}(1 - T) > 0` has unit singular vectors splitting `{0}` from
   `{1, 2, 3, 4}`, the `(1, 1)` coupling entry exceeds `1 - √5 * σ`, and the `(2, 2)` coupling
   entry is strictly smaller than `1 - √5 * σ`.

## Main declarations

- `smallDiagMatrix`, `smallDiagMatrix_mem_rowStochastic`, `smallDiagMatrix_isIrreducible`
- `smallDiagLaplacianGram_apply`, `smallDiagPartition`, `smallDiagQuotientMatrix`
- `isEquitablePartition_smallDiagLaplacianGram`, `charpoly_smallDiagQuotientMatrix`,
  `charpoly_smallDiagLaplacianGram`
- `smallDiagUnscaledA`, `smallDiagUnscaledB`, `smallDiagSubSystem`, `smallDiagLeftSingVec`
- `smallDiagSubSystem_mulVec_of_quotient_eigenvector`, `smallDiagLeftSingVec_eigenvector`
- `not_smallDiagUnscaled_leftSingVec_fin_five`, `smallDiagCouplingMu`,
  `smallDiag_couplingEntry_snd_eq_mu`
- `smallDiag_counterexample_fin_five`

## Source correspondence

- `paper.tex` (`arXiv:2108.12658v1`):
  - Section 2.4, Example `\label{ex:smalldiag}` (L582–596).
  - Appendix A, Section `\label{sec:smalldiag}` (L1403–1461).

## Formalization Notes

In Appendix A (L1431), the right-hand side of the `2 × 2` subsystem for `[a, b]ᵀ` is written as
`ε [-δ, y - x]ᵀ` rather than `ε [δ, x - y]ᵀ = -ε [-δ, y - x]ᵀ`, and the determinant of that
`2 × 2` matrix at `σ_{n - 1}^2` is negative; the two sign omissions cancel in the positive-ray
direction `[A₀, B₀]ᵀ` (L1436–1437), while the unscaled vector `[1, -A₀, -B₀ 1]ᵀ` (L589–592,
L1440–1442) omits the positive scalar `ε / (-det Sub)` on coordinates `1, …, n - 1`
(`not_smallDiagUnscaled_leftSingVec_fin_five`). Because that positive scalar cancels identically
in the `(2, 2)` coupling entry (`smallDiag_couplingEntry_snd_eq_mu`), the formula for `μ`
(L1458–1459) and the main inequality `μ < 1 - √n σ_{n - 1}` of Example `ex:smalldiag` hold as
stated (`smallDiag_counterexample_fin_five`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_12658

open Polynomial
open scoped Matrix Polynomial InnerProductSpace

/-! ### 1. Transition Matrix `smallDiagMatrix`, Stochasticity, and Irreducibility -/

section TransitionMatrix

/-- Parametric `n × n` transition matrix with row `0` equal to `(1 - ε, ε, 0, …, 0)`, row `1`
equal to `(0, 1 - δ, δ/(n - 2), …, δ/(n - 2))`, and row `i` (`2 ≤ i`) having `x` in column `0`, `y`
in column `1`, `1 - x - y` on the diagonal, and `0` elsewhere. -/
noncomputable def smallDiagMatrix (n : ℕ) (ε δ x y : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then 1 - ε else if j.1 = 1 then ε else 0
    else if i.1 = 1 then
      if j.1 = 0 then 0 else if j.1 = 1 then 1 - δ else δ / ((n : ℝ) - 2)
    else
      if j.1 = 0 then x else if j.1 = 1 then y else if i = j then 1 - x - y else 0

/-- Definitional unfolding of `smallDiagMatrix`. -/
theorem smallDiagMatrix_def (n : ℕ) (ε δ x y : ℝ) :
    smallDiagMatrix n ε δ x y =
      Matrix.of fun i j ↦
        if i.1 = 0 then
          if j.1 = 0 then 1 - ε else if j.1 = 1 then ε else 0
        else if i.1 = 1 then
          if j.1 = 0 then 0 else if j.1 = 1 then 1 - δ else δ / ((n : ℝ) - 2)
        else
          if j.1 = 0 then x else if j.1 = 1 then y else if i = j then 1 - x - y else 0 := by
  unfold smallDiagMatrix; rfl

@[simp, grind =]
theorem smallDiagMatrix_apply (n : ℕ) (ε δ x y : ℝ) (i j : Fin n) :
    smallDiagMatrix n ε δ x y i j =
      if i.1 = 0 then
        if j.1 = 0 then 1 - ε else if j.1 = 1 then ε else 0
      else if i.1 = 1 then
        if j.1 = 0 then 0 else if j.1 = 1 then 1 - δ else δ / ((n : ℝ) - 2)
      else
        if j.1 = 0 then x else if j.1 = 1 then y else if i = j then 1 - x - y else 0 := by
  unfold smallDiagMatrix; rfl

private lemma filter_two_le_eq_erase {n : ℕ} (hn : 4 ≤ n) :
    Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.1) =
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
  ext ⟨jv, hjv⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
    ne_eq, Fin.mk.injEq]
  omega

private lemma sum_fin_split_two {n : ℕ} (hn : 4 ≤ n) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.1), f j := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₁ ≠ j₀ := by simp [j₀, j₁, Fin.ext_iff]
  have h0 : j₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j₀
  have h1 : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
  rw [filter_two_le_eq_erase hn, ← Finset.add_sum_erase _ _ h0,
    ← Finset.add_sum_erase _ _ h1, add_assoc]

private lemma card_filter_two_le {n : ℕ} (hn : 4 ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.1)).card = n - 2 := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₁ ≠ j₀ := by simp [j₀, j₁, Fin.ext_iff]
  rw [filter_two_le_eq_erase hn,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩),
    Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  omega

/-- Every row of `smallDiagMatrix n ε δ x y` sums to `1` whenever `4 ≤ n`. -/
theorem sum_row_smallDiagMatrix {n : ℕ} (hn : 4 ≤ n) (ε δ x y : ℝ) (i : Fin n) :
    ∑ j : Fin n, smallDiagMatrix n ε δ x y i j = 1 := by
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [sum_fin_split_two hn]
  by_cases hi0 : i.1 = 0
  · have htail :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.1),
          smallDiagMatrix n ε δ x y i j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
      simp [smallDiagMatrix_apply, hi0, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
    rw [htail]
    simp [smallDiagMatrix_apply, hi0]
  · by_cases hi1 : i.1 = 1
    · have htail :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.1),
            smallDiagMatrix n ε δ x y i j = δ := by
        have hconst :
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.1),
              smallDiagMatrix n ε δ x y i j =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.1),
              (δ / ((n : ℝ) - 2)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
          simp [smallDiagMatrix_apply, hi1, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
        rw [hconst, Finset.sum_const, card_filter_two_le hn, nsmul_eq_mul, hn2_cast,
          mul_div_cancel₀ _ hn2_pos.ne']
      rw [htail]
      simp [smallDiagMatrix_apply, hi1]
    · have himem : i ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
      have htail :
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.1),
            smallDiagMatrix n ε δ x y i j = 1 - x - y := by
        rw [Finset.sum_eq_single i]
        · simp [smallDiagMatrix_apply, hi0, hi1]
        · intro j hj hji
          have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
          simp [smallDiagMatrix_apply, hi0, hi1, show j.1 ≠ 0 by omega,
            show j.1 ≠ 1 by omega, hji.symm]
        · intro hnot; exact absurd himem hnot
      rw [htail]
      simp only [smallDiagMatrix_apply, hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      ring

/-- For `4 ≤ n`, `0 ≤ ε ≤ 1`, `0 ≤ δ ≤ 1`, `0 ≤ x`, `0 ≤ y`, and `x + y ≤ 1`,
`smallDiagMatrix n ε δ x y` is row-stochastic. -/
theorem smallDiagMatrix_mem_rowStochastic {n : ℕ} (hn : 4 ≤ n)
    {ε δ x y : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    smallDiagMatrix n ε δ x y ∈ Matrix.rowStochastic ℝ (Fin n) := by
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, sum_row_smallDiagMatrix hn ε δ x y⟩
  rw [smallDiagMatrix_apply]
  split_ifs
  all_goals first | linarith | exact div_nonneg hδ₀ hn2_pos.le

/-- For `4 ≤ n`, `0 < ε ≤ 1`, `0 < δ ≤ 1`, `0 < x`, `0 ≤ y`, and `x + y ≤ 1`,
`smallDiagMatrix n ε δ x y` is irreducible. -/
theorem smallDiagMatrix_isIrreducible {n : ℕ} (hn : 4 ≤ n)
    {ε δ x y : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hx : 0 < x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    (smallDiagMatrix n ε δ x y).IsIrreducible := by
  let T := smallDiagMatrix n ε δ x y
  have hstoch := smallDiagMatrix_mem_rowStochastic hn hε₀.le hε₁ hδ₀.le hδ₁ hx.le hy hxy
  have hnonneg : ∀ i j, 0 ≤ T i j := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hstoch
  have _ : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hnonneg]
  intro i j
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have h01 : T.supportDigraph.Adj v0 v1 := by
    change 0 < T v0 v1; simp [T, v0, v1, hε₀]
  have h1k : ∀ k : Fin n, 2 ≤ k.1 → T.supportDigraph.Adj v1 k := fun k hk ↦ by
    change 0 < T v1 k
    simp [T, v1, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, div_pos hδ₀ hn2_pos]
  have hk0 : ∀ k : Fin n, 2 ≤ k.1 → T.supportDigraph.Adj k v0 := fun k hk ↦ by
    change 0 < T k v0
    simp [T, v0, show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, hx]
  have h_to0 : Relation.ReflTransGen T.supportDigraph.Adj i v0 := by
    by_cases hi0 : i.1 = 0
    · have : i = v0 := Fin.ext hi0
      subst this; exact .refl
    · by_cases hi1 : i.1 = 1
      · have : i = v1 := Fin.ext hi1
        subst this
        exact (Relation.ReflTransGen.single (h1k v2 le_rfl)).tail (hk0 v2 le_rfl)
      · exact Relation.ReflTransGen.single (hk0 i (by omega))
  have h_from0 : Relation.ReflTransGen T.supportDigraph.Adj v0 j := by
    by_cases hj0 : j.1 = 0
    · have : j = v0 := Fin.ext hj0
      subst this; exact .refl
    · by_cases hj1 : j.1 = 1
      · have : j = v1 := Fin.ext hj1
        subst this; exact Relation.ReflTransGen.single h01
      · exact (Relation.ReflTransGen.single h01).tail (h1k j (by omega))
  exact h_to0.trans h_from0

end TransitionMatrix

/-! ### 2. Exact Laplacian Gram Matrix, Equitable Quotient, and Characteristic Polynomials -/

section LaplacianGramAndCharpoly

private lemma one_sub_smallDiagMatrix_apply {n : ℕ} (ε δ x y : ℝ) (i j : Fin n) :
    ((1 - smallDiagMatrix n ε δ x y : Matrix (Fin n) (Fin n) ℝ)) i j =
      if i.1 = 0 then
        if j.1 = 0 then ε else if j.1 = 1 then -ε else 0
      else if i.1 = 1 then
        if j.1 = 0 then 0 else if j.1 = 1 then δ else -(δ / ((n : ℝ) - 2))
      else
        if j.1 = 0 then -x else if j.1 = 1 then -y else if i = j then x + y else 0 := by
  rw [Matrix.sub_apply, Matrix.one_apply, smallDiagMatrix_apply]
  by_cases hi0 : i.1 = 0
  · by_cases hj0 : j.1 = 0
    · simp [hj0, Fin.ext (hi0.trans hj0.symm)]
    · by_cases hj1 : j.1 = 1 <;> simp [hi0, hj0, hj1, show i ≠ j from fun h ↦ hj0 (h ▸ hi0)]
  · by_cases hi1 : i.1 = 1
    · by_cases hj0 : j.1 = 0
      · simp [hi1, hj0, show i ≠ j from fun h ↦ hi0 (h ▸ hj0)]
      · by_cases hj1 : j.1 = 1
        · simp [hj1, Fin.ext (hi1.trans hj1.symm)]
        · simp [hi1, hj0, hj1, show i ≠ j from fun h ↦ hj1 (h ▸ hi1)]
    · by_cases hj0 : j.1 = 0
      · simp [hi0, hi1, hj0, show i ≠ j from fun h ↦ hi0 (h ▸ hj0)]
      · by_cases hj1 : j.1 = 1
        · simp [hi0, hi1, hj1, show i ≠ j from fun h ↦ hi1 (h ▸ hj1)]
        · by_cases hij : i = j
          · subst hij; simp only [hj0, hj1, ↓reduceIte]; ring
          · simp [hi0, hi1, hj0, hj1, hij]

/-- Exact block formula for `(1 - T) * (1 - T)ᵀ`, where `T = smallDiagMatrix n ε δ x y` and
`4 ≤ n`. -/
theorem smallDiagLaplacianGram_apply {n : ℕ} (hn : 4 ≤ n) (ε δ x y : ℝ) (i j : Fin n) :
    (((1 - smallDiagMatrix n ε δ x y) * (1 - smallDiagMatrix n ε δ x y)ᵀ :
        Matrix (Fin n) (Fin n) ℝ)) i j =
      if i.1 = 0 then
        if j.1 = 0 then 2 * ε ^ 2 else if j.1 = 1 then -ε * δ else ε * (y - x)
      else if i.1 = 1 then
        if j.1 = 0 then -ε * δ
        else if j.1 = 1 then δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2))
        else -(δ / ((n : ℝ) - 2)) * (x + ((n : ℝ) - 1) * y)
      else
        if j.1 = 0 then ε * (y - x)
        else if j.1 = 1 then -(δ / ((n : ℝ) - 2)) * (x + ((n : ℝ) - 1) * y)
        else (if i = j then (x + y) ^ 2 else 0) + (x ^ 2 + y ^ 2) := by
  set L : Matrix (Fin n) (Fin n) ℝ := 1 - smallDiagMatrix n ε δ x y
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hL0 : ∀ r : Fin n, L r ⟨0, by omega⟩ = if r.1 = 0 then ε else if r.1 = 1 then 0 else -x :=
    fun r ↦ by simp only [L, one_sub_smallDiagMatrix_apply, ↓reduceIte]
  have hL1 : ∀ r : Fin n, L r ⟨1, by omega⟩ = if r.1 = 0 then -ε else if r.1 = 1 then δ else -y :=
    fun r ↦ by
      simp only [L, one_sub_smallDiagMatrix_apply, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
  have hLk : ∀ (r k : Fin n), 2 ≤ k.1 →
      L r k =
        if r.1 = 0 then 0
        else if r.1 = 1 then -(δ / ((n : ℝ) - 2))
        else if r = k then x + y else 0 := fun r k hk ↦ by
    simp only [L, one_sub_smallDiagMatrix_apply, show k.1 ≠ 0 by omega,
      show k.1 ≠ 1 by omega, ↓reduceIte]
  change (L * Lᵀ) i j = _
  rw [Matrix.mul_apply, sum_fin_split_two hn]
  set F := Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.1)
  simp only [Matrix.transpose_apply, hL0, hL1]
  by_cases hi0 : i.1 = 0
  · have htail : ∑ k ∈ F, L i k * L j k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hLk i k (Finset.mem_filter.mp hk).2]; simp [hi0]
    rw [htail, add_zero]
    simp only [hi0, ↓reduceIte]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte]; ring
    · by_cases hj1 : j.1 = 1
      · simp only [hj1, Nat.one_ne_zero, ↓reduceIte]; ring
      · simp only [hj0, hj1, ↓reduceIte]; ring
  · by_cases hi1 : i.1 = 1
    · simp only [hi1, Nat.one_ne_zero, ↓reduceIte]
      by_cases hj0 : j.1 = 0
      · have htail : ∑ k ∈ F, L i k * L j k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hLk j k (Finset.mem_filter.mp hk).2]; simp [hj0]
        rw [htail]; simp only [hj0, ↓reduceIte]; ring
      · by_cases hj1 : j.1 = 1
        · have htail : ∑ k ∈ F, L i k * L j k = ((n : ℝ) - 2) * (-(δ / ((n : ℝ) - 2))) ^ 2 := by
            have hconst : ∑ k ∈ F, L i k * L j k = ∑ _k ∈ F, (-(δ / ((n : ℝ) - 2))) ^ 2 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk2 := (Finset.mem_filter.mp hk).2
              rw [hLk i k hk2, hLk j k hk2]
              simp [hi1, hj1, sq]
            rw [hconst, Finset.sum_const, card_filter_two_le hn, nsmul_eq_mul, hn2_cast]
          rw [htail]; simp only [hj1, Nat.one_ne_zero, ↓reduceIte]
          field_simp [hn2_ne]; ring
        · have hjmem : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
          have htail : ∑ k ∈ F, L i k * L j k = -(δ / ((n : ℝ) - 2)) * (x + y) := by
            rw [Finset.sum_eq_single j]
            · rw [hLk i j (by omega), hLk j j (by omega)]; simp [hi1, hj0, hj1]
            · intro k hk hkj
              rw [hLk j k (Finset.mem_filter.mp hk).2]; simp [hj0, hj1, hkj.symm]
            · intro hnot; exact absurd hjmem hnot
          rw [htail]; simp only [hj0, hj1, ↓reduceIte]
          field_simp [hn2_ne]; ring
    · have himem : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
      have htail : ∑ k ∈ F, L i k * L j k = (x + y) * L j i := by
        rw [Finset.sum_eq_single i]
        · rw [hLk i i (by omega)]; simp [hi0, hi1]
        · intro k hk hki
          rw [hLk i k (Finset.mem_filter.mp hk).2]; simp [hi0, hi1, hki.symm]
        · intro hnot; exact absurd himem hnot
      rw [htail, hLk j i (by omega)]
      simp only [hi0, hi1, ↓reduceIte]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]; ring
      · by_cases hj1 : j.1 = 1
        · simp only [hj1, Nat.one_ne_zero, ↓reduceIte]; field_simp [hn2_ne]; ring
        · by_cases hij : i = j
          · subst hij; simp only [hi0, hi1, ↓reduceIte]; ring
          · simp only [hj0, hj1, Ne.symm hij, hij, ↓reduceIte]; ring

/-- Three-cell partition `π : Fin n → Fin 3` mapping `0 ↦ 0`, `1 ↦ 1`, and `{2, …, n - 1} ↦ 2`. -/
def smallDiagPartition (n : ℕ) (i : Fin n) : Fin 3 :=
  if i.1 = 0 then 0 else if i.1 = 1 then 1 else 2

/-- Definitional unfolding of `smallDiagPartition`. -/
theorem smallDiagPartition_def (n : ℕ) (i : Fin n) :
    smallDiagPartition n i = if i.1 = 0 then 0 else if i.1 = 1 then 1 else 2 := by
  unfold smallDiagPartition; rfl

@[simp, grind =]
theorem smallDiagPartition_apply (n : ℕ) (i : Fin n) :
    smallDiagPartition n i = if i.1 = 0 then 0 else if i.1 = 1 then 1 else 2 := by
  unfold smallDiagPartition; rfl

/-- The `3 × 3` equitable quotient matrix `M` of `(1 - T) * (1 - T)ᵀ` along
`smallDiagPartition n`. -/
noncomputable def smallDiagQuotientMatrix (n : ℕ) (ε δ x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * ε ^ 2, -ε * δ, ε * (y - x) * ((n : ℝ) - 2);
     -ε * δ, δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)), -δ * (x + ((n : ℝ) - 1) * y);
     ε * (y - x), -(δ / ((n : ℝ) - 2)) * (x + ((n : ℝ) - 1) * y),
       (x + y) ^ 2 + (x ^ 2 + y ^ 2) * ((n : ℝ) - 2)]

/-- Definitional unfolding of `smallDiagQuotientMatrix`. -/
theorem smallDiagQuotientMatrix_def (n : ℕ) (ε δ x y : ℝ) :
    smallDiagQuotientMatrix n ε δ x y =
      !![2 * ε ^ 2, -ε * δ, ε * (y - x) * ((n : ℝ) - 2);
         -ε * δ, δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)), -δ * (x + ((n : ℝ) - 1) * y);
         ε * (y - x), -(δ / ((n : ℝ) - 2)) * (x + ((n : ℝ) - 1) * y),
           (x + y) ^ 2 + (x ^ 2 + y ^ 2) * ((n : ℝ) - 2)] := by
  unfold smallDiagQuotientMatrix; rfl

private def smallDiagSigmaEquiv {n : ℕ} (hn : 4 ≤ n) :
    Fin n ≃ Σ c : Fin 3, Fin (![1, 1, n - 2] c) where
  toFun i :=
    if i.1 = 0 then ⟨0, ⟨0, by simp⟩⟩
    else if i.1 = 1 then ⟨1, ⟨0, by simp⟩⟩
    else ⟨2, ⟨i.1 - 2, by dsimp; omega⟩⟩
  invFun u :=
    match u with
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, k⟩ => ⟨k.1 + 2, by have := k.2; dsimp at this; omega⟩
  left_inv i := by
    by_cases h0 : i.1 = 0
    · simp [h0, Fin.ext_iff]
    · by_cases h1 : i.1 = 1
      · simp [h1, Fin.ext_iff]
      · simp only [h0, h1, ↓reduceIte, Fin.ext_iff]; omega
  right_inv := by
    rintro ⟨⟨c, hc⟩, ⟨kv, hkv⟩⟩
    rcases c with _ | _ | _ | c
    · have hkv0 : kv = 0 := by change kv < 1 at hkv; omega
      subst hkv0; rfl
    · have hkv0 : kv = 0 := by change kv < 1 at hkv; omega
      subst hkv0; rfl
    · dsimp only
      have h0 : ¬ kv + 2 = 0 := by omega
      have h1 : ¬ kv + 2 = 1 := by omega
      simp only [h0, h1, ↓reduceIte, Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff]
      omega
    · omega

private lemma fst_smallDiagSigmaEquiv {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (smallDiagSigmaEquiv hn i).1 = smallDiagPartition n i := by
  simp only [smallDiagSigmaEquiv, smallDiagPartition_apply, Equiv.coe_fn_mk]
  split_ifs <;> rfl

private noncomputable def smallDiagShiftedD (n : ℕ) (ε δ x y : ℝ) : Fin 3 → ℝ :=
  ![2 * ε ^ 2, δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)), (x + y) ^ 2 + (x ^ 2 + y ^ 2)]

private noncomputable def smallDiagShiftedC (n : ℕ) (ε δ x y : ℝ) : Fin 3 → ℝ :=
  ![2 * ε ^ 2, δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)), x ^ 2 + y ^ 2]

private noncomputable def smallDiagShiftedB (n : ℕ) (ε δ x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -ε * δ, ε * (y - x);
     -ε * δ, 0, -(δ / ((n : ℝ) - 2)) * (x + ((n : ℝ) - 1) * y);
     ε * (y - x), -(δ / ((n : ℝ) - 2)) * (x + ((n : ℝ) - 1) * y), 0]

private lemma reindex_smallDiagLaplacianGram_eq_shifted {n : ℕ} (hn : 4 ≤ n) (ε δ x y : ℝ) :
    let T := smallDiagMatrix n ε δ x y
    ((1 - T) * (1 - T)ᵀ).reindex (smallDiagSigmaEquiv hn) (smallDiagSigmaEquiv hn) =
      Matrix.shiftedBlockEquitableMatrix ![1, 1, n - 2]
        (smallDiagShiftedD n ε δ x y) (smallDiagShiftedC n ε δ x y)
        (smallDiagShiftedB n ε δ x y) := by
  intro T
  ext ⟨⟨cu, hcu⟩, ⟨ku, hku⟩⟩ ⟨⟨cv, hcv⟩, ⟨kv, hkv⟩⟩
  rcases cu with _ | _ | _ | cu <;> rcases cv with _ | _ | _ | cv
  all_goals try omega
  all_goals
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply]
  · rw [smallDiagLaplacianGram_apply hn]
    have hku0 : ku = 0 := by change ku < 1 at hku; omega
    have hkv0 : kv = 0 := by change kv < 1 at hkv; omega
    subst hku0 hkv0; rfl
  · rw [smallDiagLaplacianGram_apply hn]; rfl
  · split_ifs with h1 h2
    · exfalso; have hc := congrArg (fun z ↦ z.1.1) h1; dsimp at hc; omega
    · exfalso; have hc := congrArg Fin.val h2; dsimp at hc; omega
    · rw [smallDiagLaplacianGram_apply hn]
      simp [smallDiagSigmaEquiv, smallDiagShiftedB, show ¬ kv + 2 = 1 by omega]
  · rw [smallDiagLaplacianGram_apply hn]; rfl
  · rw [smallDiagLaplacianGram_apply hn]
    have hku0 : ku = 0 := by change ku < 1 at hku; omega
    have hkv0 : kv = 0 := by change kv < 1 at hkv; omega
    subst hku0 hkv0; rfl
  · split_ifs with h1 h2
    · exfalso; have hc := congrArg (fun z ↦ z.1.1) h1; dsimp at hc; omega
    · exfalso; have hc := congrArg Fin.val h2; dsimp at hc; omega
    · rw [smallDiagLaplacianGram_apply hn]
      simp [smallDiagSigmaEquiv, smallDiagShiftedB, show ¬ kv + 2 = 1 by omega]
  · split_ifs with h1 h2
    · exfalso; have hc := congrArg (fun z ↦ z.1.1) h1; dsimp at hc; omega
    · exfalso; have hc := congrArg Fin.val h2; dsimp at hc; omega
    · rw [smallDiagLaplacianGram_apply hn]
      simp [smallDiagSigmaEquiv, smallDiagShiftedB, show ¬ ku + 2 = 1 by omega]
  · split_ifs with h1 h2
    · exfalso; have hc := congrArg (fun z ↦ z.1.1) h1; dsimp at hc; omega
    · exfalso; have hc := congrArg Fin.val h2; dsimp at hc; omega
    · rw [smallDiagLaplacianGram_apply hn]
      simp [smallDiagSigmaEquiv, smallDiagShiftedB, show ¬ ku + 2 = 1 by omega]
  · by_cases hkk : ku = kv
    · subst hkk
      rw [smallDiagLaplacianGram_apply hn]
      simp [smallDiagSigmaEquiv, smallDiagShiftedD, show ¬ ku + 2 = 1 by omega]
    · split_ifs with h1 h2
      · exact absurd (congrArg (fun z ↦ z.2.1) h1) hkk
      · rw [smallDiagLaplacianGram_apply hn]
        simp [smallDiagSigmaEquiv, smallDiagShiftedC, show ¬ ku + 2 = 1 by omega,
          show ¬ kv + 2 = 1 by omega, Fin.ext_iff, hkk]
      · exact absurd rfl h2

private lemma shiftedQuotient_eq_smallDiagQuotientMatrix {n : ℕ} (hn : 4 ≤ n) (ε δ x y : ℝ) :
    Matrix.shiftedBlockEquitableQuotient ![1, 1, n - 2]
      (smallDiagShiftedD n ε δ x y) (smallDiagShiftedC n ε δ x y)
      (smallDiagShiftedB n ε δ x y) =
    smallDiagQuotientMatrix n ε δ x y := by
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hn3_cast : ((n - 2 - 1 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [show n - 2 - 1 = n - 3 by omega, Nat.cast_sub (by omega), Nat.cast_ofNat]
  ext a b
  fin_cases a <;> fin_cases b
  · simp [smallDiagQuotientMatrix, smallDiagShiftedD]
  · simp [smallDiagQuotientMatrix, smallDiagShiftedB]
  · simp [smallDiagQuotientMatrix, smallDiagShiftedB, hn2_cast]; ring
  · simp [smallDiagQuotientMatrix, smallDiagShiftedB]
  · simp [smallDiagQuotientMatrix, smallDiagShiftedD]
  · simp [smallDiagQuotientMatrix, smallDiagShiftedB, hn2_cast]; field_simp [hn2_ne]
  · simp [smallDiagQuotientMatrix, smallDiagShiftedB]
  · simp [smallDiagQuotientMatrix, smallDiagShiftedB]
  · simp [smallDiagQuotientMatrix, smallDiagShiftedD, smallDiagShiftedC, hn3_cast]; ring

/-- `smallDiagPartition n` is an equitable partition of `(1 - T) * (1 - T)ᵀ` with quotient matrix
`smallDiagQuotientMatrix n ε δ x y` whenever `4 ≤ n`. -/
theorem isEquitablePartition_smallDiagLaplacianGram {n : ℕ} (hn : 4 ≤ n) (ε δ x y : ℝ) :
    let T := smallDiagMatrix n ε δ x y
    Matrix.IsEquitablePartition (smallDiagPartition n) (smallDiagQuotientMatrix n ε δ x y)
      ((1 - T) * (1 - T)ᵀ) := by
  intro T i b
  have heq := reindex_smallDiagLaplacianGram_eq_shifted hn ε δ x y
  have hequit := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix ![1, 1, n - 2]
    (smallDiagShiftedD n ε δ x y) (smallDiagShiftedC n ε δ x y) (smallDiagShiftedB n ε δ x y)
    (smallDiagSigmaEquiv hn i) b
  rw [shiftedQuotient_eq_smallDiagQuotientMatrix hn, ← heq, fst_smallDiagSigmaEquiv hn i] at hequit
  rw [← hequit]
  refine Finset.sum_bij (fun j _ ↦ smallDiagSigmaEquiv hn j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [fst_smallDiagSigmaEquiv hn, hj]
  · intro j₁ _ j₂ _ h
    exact (smallDiagSigmaEquiv hn).injective h
  · intro u hu
    refine ⟨(smallDiagSigmaEquiv hn).symm u, ?_, (smallDiagSigmaEquiv hn).apply_symm_apply u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [← fst_smallDiagSigmaEquiv hn, Equiv.apply_symm_apply, hu]
  · intro j _
    simp [Matrix.reindex_apply, T]

private lemma charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      X ^ 3 - C (M 0 0 + M 1 1 + M 2 2) * X ^ 2 +
        C (M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
            M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1) * X -
        C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, zero_sub]
  simp only [map_add, map_sub, map_mul]
  ring

/-- Characteristic polynomial factorization of `smallDiagQuotientMatrix`: for `4 ≤ n`,
`M.charpoly = X * (X ^ 2 - C b * X + C c)`. -/
theorem charpoly_smallDiagQuotientMatrix {n : ℕ} (hn : 4 ≤ n) (ε δ x y : ℝ) :
    let b : ℝ :=
      ((n : ℝ) - 1) * (x ^ 2 + y ^ 2) + 2 * x * y + 2 * ε ^ 2 +
        δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2))
    let c : ℝ :=
      ε ^ 2 * (n : ℝ) * (x + y) ^ 2 +
        δ ^ 2 * ((n : ℝ) * ε ^ 2 / ((n : ℝ) - 2) + (n : ℝ) * x ^ 2)
    (smallDiagQuotientMatrix n ε δ x y).charpoly = X * (X ^ 2 - C b * X + C c) := by
  intro b c
  let M := smallDiagQuotientMatrix n ε δ x y
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have htr : M 0 0 + M 1 1 + M 2 2 = b := by
    simp only [M, smallDiagQuotientMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, b]
    ring
  have hquad :
      M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 -
        M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1 = c := by
    simp only [M, smallDiagQuotientMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, c]
    field_simp [hn2_ne]; ring
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [M, smallDiagQuotientMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ]
    field_simp [hn2_ne]; ring
  rw [charpoly_fin_three M, htr, hquad, hdet, map_zero, sub_zero]
  ring

/-- Full characteristic polynomial factorization of `(1 - T) * (1 - T)ᵀ`: for `4 ≤ n`,
`((1 - T) * (1 - T)ᵀ).charpoly = M.charpoly * (X - C ((x + y) ^ 2)) ^ (n - 3)`. -/
theorem charpoly_smallDiagLaplacianGram {n : ℕ} (hn : 4 ≤ n) (ε δ x y : ℝ) :
    let T := smallDiagMatrix n ε δ x y
    ((1 - T) * (1 - T)ᵀ).charpoly =
      (smallDiagQuotientMatrix n ε δ x y).charpoly * (X - C ((x + y) ^ 2)) ^ (n - 3) := by
  intro T
  have hp : ∀ c : Fin 3, 1 ≤ (![1, 1, n - 2] : Fin 3 → ℕ) c := by
    rintro ⟨c, hc⟩
    rcases c with _ | _ | _ | c
    · simp only [Matrix.cons_val_zero']; omega
    · simp only [Matrix.cons_val_succ', Matrix.cons_val_zero']; omega
    · simp only [Matrix.cons_val_succ', Matrix.cons_val_zero']; omega
    · omega
  rw [← Matrix.charpoly_reindex (smallDiagSigmaEquiv hn) ((1 - T) * (1 - T)ᵀ),
    reindex_smallDiagLaplacianGram_eq_shifted hn,
    Matrix.charpoly_shiftedBlockEquitableMatrix ![1, 1, n - 2] hp,
    shiftedQuotient_eq_smallDiagQuotientMatrix hn, Fin.prod_univ_three]
  have hsub : n - 2 - 1 = n - 3 := by omega
  have hd2 : smallDiagShiftedD n ε δ x y 2 - smallDiagShiftedC n ε δ x y 2 = (x + y) ^ 2 := by
    simp only [smallDiagShiftedD, smallDiagShiftedC, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero]
    ring
  have hp2 : (![1, 1, n - 2] : Fin 3 → ℕ) 2 = n - 2 := rfl
  simp [hsub, hd2, hp2]

end LaplacianGramAndCharpoly

/-! ### 3. Exact Left Singular Vector, Subsystem Sign/Prefactor Analysis, and Coupling Entry `μ` -/

section LeftSingularVecAndCouplingMu

/-- First unscaled singular-vector component `δ * (n * x * (x + y) - s)`. -/
noncomputable def smallDiagUnscaledA (n : ℕ) (δ x y s : ℝ) : ℝ :=
  δ * ((n : ℝ) * x * (x + y) - s)

/-- Definitional unfolding of `smallDiagUnscaledA`. -/
theorem smallDiagUnscaledA_def (n : ℕ) (δ x y s : ℝ) :
    smallDiagUnscaledA n δ x y s = δ * ((n : ℝ) * x * (x + y) - s) := by
  unfold smallDiagUnscaledA; rfl

/-- Second unscaled singular-vector component
`δ ^ 2 * ((x + (n - 1) * y) / (n - 2)) + (y - x) * (s - δ ^ 2 * ((n - 1) / (n - 2)))`. -/
noncomputable def smallDiagUnscaledB (n : ℕ) (δ x y s : ℝ) : ℝ :=
  δ ^ 2 * ((x + ((n : ℝ) - 1) * y) / ((n : ℝ) - 2)) +
    (y - x) * (s - δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)))

/-- Definitional unfolding of `smallDiagUnscaledB`. -/
theorem smallDiagUnscaledB_def (n : ℕ) (δ x y s : ℝ) :
    smallDiagUnscaledB n δ x y s =
      δ ^ 2 * ((x + ((n : ℝ) - 1) * y) / ((n : ℝ) - 2)) +
        (y - x) * (s - δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2))) := by
  unfold smallDiagUnscaledB; rfl

/-- The `2 × 2` linear-system coefficient matrix governing `[a, b]ᵀ` for quotient eigenvectors
`[1, -a, -b]ᵀ`. -/
noncomputable def smallDiagSubSystem (n : ℕ) (δ x y s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s - δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)), δ * (x + ((n : ℝ) - 1) * y);
     (δ / ((n : ℝ) - 2)) * (x + ((n : ℝ) - 1) * y),
       s - (((n : ℝ) - 1) * (x ^ 2 + y ^ 2) + 2 * x * y)]

/-- Definitional unfolding of `smallDiagSubSystem`. -/
theorem smallDiagSubSystem_def (n : ℕ) (δ x y s : ℝ) :
    smallDiagSubSystem n δ x y s =
      !![s - δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)), δ * (x + ((n : ℝ) - 1) * y);
         (δ / ((n : ℝ) - 2)) * (x + ((n : ℝ) - 1) * y),
           s - (((n : ℝ) - 1) * (x ^ 2 + y ^ 2) + 2 * x * y)] := by
  unfold smallDiagSubSystem; rfl

/-- Candidate left singular vector `u = (1, -a, -b, …, -b)ᵀ` on `Fin n`. -/
def smallDiagLeftSingVec (n : ℕ) (a b : ℝ) (i : Fin n) : ℝ :=
  if i.1 = 0 then 1 else if i.1 = 1 then -a else -b

/-- Definitional unfolding of `smallDiagLeftSingVec`. -/
theorem smallDiagLeftSingVec_def (n : ℕ) (a b : ℝ) (i : Fin n) :
    smallDiagLeftSingVec n a b i = if i.1 = 0 then 1 else if i.1 = 1 then -a else -b := by
  unfold smallDiagLeftSingVec; rfl

@[simp, grind =]
theorem smallDiagLeftSingVec_apply (n : ℕ) (a b : ℝ) (i : Fin n) :
    smallDiagLeftSingVec n a b i = if i.1 = 0 then 1 else if i.1 = 1 then -a else -b := by
  unfold smallDiagLeftSingVec; rfl

private lemma smallDiagLeftSingVec_eq_comp (n : ℕ) (a b : ℝ) :
    smallDiagLeftSingVec n a b = (![1, -a, -b] : Fin 3 → ℝ) ∘ smallDiagPartition n := by
  ext i
  dsimp [smallDiagLeftSingVec, smallDiagPartition]
  split_ifs <;> rfl

/-- Exact `2 × 2` subsystem satisfied by any quotient eigenvector `![1, -a, -b]` of
`smallDiagQuotientMatrix`: `smallDiagSubSystem n δ x y s *ᵥ ![a, b] = ε • ![δ, x - y]`
(`= -ε • ![-δ, y - x]`). -/
theorem smallDiagSubSystem_mulVec_of_quotient_eigenvector {n : ℕ} {ε δ x y s a b : ℝ}
    (heig : smallDiagQuotientMatrix n ε δ x y *ᵥ ![1, -a, -b] = s • ![1, -a, -b]) :
    smallDiagSubSystem n δ x y s *ᵥ ![a, b] = ε • ![δ, x - y] := by
  have h1 := congrFun heig 1
  have h2 := congrFun heig 2
  simp only [smallDiagQuotientMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    Pi.smul_apply, smul_eq_mul] at h1 h2
  ext ⟨k, hk⟩
  rcases k with _ | _ | k
  · simp only [smallDiagSubSystem, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul]
    linarith
  · simp only [smallDiagSubSystem, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_succ', Matrix.cons_val_zero', Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    have h22 : (x + y) ^ 2 + (x ^ 2 + y ^ 2) * ((n : ℝ) - 2) =
        ((n : ℝ) - 1) * (x ^ 2 + y ^ 2) + 2 * x * y := by ring
    rw [h22] at h2
    linarith
  · omega

/-- Exact eigenvector construction for `smallDiagQuotientMatrix` and `(1 - T) * (1 - T)ᵀ`:
when `4 ≤ n`, `s` is a root of `s ^ 2 - b_quad * s + c_quad = 0`, and
`(smallDiagSubSystem n δ x y s).det ≠ 0`, setting `pref = ε / (-(smallDiagSubSystem n δ x y s).det)`
and `a = pref * smallDiagUnscaledA n δ x y s`, `b = pref * smallDiagUnscaledB n δ x y s` solves the
`2 × 2` subsystem and yields an exact `s`-eigenvector of both `smallDiagQuotientMatrix` and
`(1 - T) * (1 - T)ᵀ`. -/
theorem smallDiagLeftSingVec_eigenvector {n : ℕ} (hn : 4 ≤ n) {ε δ x y s : ℝ}
    (hs :
      s ^ 2 -
          (((n : ℝ) - 1) * (x ^ 2 + y ^ 2) + 2 * x * y + 2 * ε ^ 2 +
              δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2))) *
            s +
          (ε ^ 2 * (n : ℝ) * (x + y) ^ 2 +
            δ ^ 2 * ((n : ℝ) * ε ^ 2 / ((n : ℝ) - 2) + (n : ℝ) * x ^ 2)) =
        0)
    (hdet : (smallDiagSubSystem n δ x y s).det ≠ 0) :
    let pref : ℝ := ε / (-(smallDiagSubSystem n δ x y s).det)
    let a : ℝ := pref * smallDiagUnscaledA n δ x y s
    let b : ℝ := pref * smallDiagUnscaledB n δ x y s
    let T := smallDiagMatrix n ε δ x y
    smallDiagSubSystem n δ x y s *ᵥ ![a, b] = ε • ![δ, x - y] ∧
      smallDiagQuotientMatrix n ε δ x y *ᵥ ![1, -a, -b] = s • ![1, -a, -b] ∧
      ((1 - T) * (1 - T)ᵀ) *ᵥ smallDiagLeftSingVec n a b =
        s • smallDiagLeftSingVec n a b := by
  intro pref a b T
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  set D : ℝ := -(smallDiagSubSystem n δ x y s).det
  have hD_ne : D ≠ 0 := neg_ne_zero.mpr hdet
  have hD_eq :
      D =
        -((s - δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2))) *
            (s - (((n : ℝ) - 1) * (x ^ 2 + y ^ 2) + 2 * x * y)) -
          δ ^ 2 * (x + ((n : ℝ) - 1) * y) ^ 2 / ((n : ℝ) - 2)) := by
    simp only [D, Matrix.det_fin_two, smallDiagSubSystem, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hn2_ne]
  have ha_D : a = ε * smallDiagUnscaledA n δ x y s / D := by
    change (ε / D) * smallDiagUnscaledA n δ x y s = _
    rw [div_mul_eq_mul_div]
  have hb_D : b = ε * smallDiagUnscaledB n δ x y s / D := by
    change (ε / D) * smallDiagUnscaledB n δ x y s = _
    rw [div_mul_eq_mul_div]
  have hsub0_eq : (smallDiagSubSystem n δ x y s *ᵥ ![a, b]) 0 = (ε • ![δ, x - y]) 0 := by
    simp only [smallDiagSubSystem, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    rw [ha_D, hb_D, smallDiagUnscaledA_def, smallDiagUnscaledB_def]
    field_simp [hD_ne, hn2_ne]
    rw [hD_eq]; field_simp [hn2_ne]; ring
  have hsub1_eq : (smallDiagSubSystem n δ x y s *ᵥ ![a, b]) 1 = (ε • ![δ, x - y]) 1 := by
    simp only [smallDiagSubSystem, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
    rw [ha_D, hb_D, smallDiagUnscaledA_def, smallDiagUnscaledB_def]
    field_simp [hD_ne, hn2_ne]
    rw [hD_eq]; field_simp [hn2_ne]; ring
  have hsub : smallDiagSubSystem n δ x y s *ᵥ ![a, b] = ε • ![δ, x - y] := by
    ext ⟨k, hk⟩
    rcases k with _ | _ | k
    · exact hsub0_eq
    · exact hsub1_eq
    · omega
  have hquot : smallDiagQuotientMatrix n ε δ x y *ᵥ ![1, -a, -b] = s • ![1, -a, -b] := by
    have hsub0 := hsub0_eq
    have hsub1 := hsub1_eq
    simp only [smallDiagSubSystem, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      smul_eq_mul] at hsub0 hsub1
    ext k
    fin_cases k
    · simp only [smallDiagQuotientMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Matrix.cons_val_succ, Pi.smul_apply, smul_eq_mul]
      rw [ha_D, hb_D, smallDiagUnscaledA_def, smallDiagUnscaledB_def]
      suffices h0 :
          ((2 * ε ^ 2 * 1 + -ε * δ * -(ε * (δ * ((n : ℝ) * x * (x + y) - s)) / D) +
              ε * (y - x) * ((n : ℝ) - 2) *
                -(ε * (δ ^ 2 * ((x + ((n : ℝ) - 1) * y) / ((n : ℝ) - 2)) +
                  (y - x) * (s - δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)))) / D)) - s * 1) * D =
            0 by
        have := (mul_eq_zero.mp h0).resolve_right hD_ne
        linarith
      calc
        ((2 * ε ^ 2 * 1 + -ε * δ * -(ε * (δ * ((n : ℝ) * x * (x + y) - s)) / D) +
            ε * (y - x) * ((n : ℝ) - 2) *
              -(ε * (δ ^ 2 * ((x + ((n : ℝ) - 1) * y) / ((n : ℝ) - 2)) +
                (y - x) * (s - δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)))) / D)) - s * 1) * D
            = (2 * ε ^ 2 - s) * D +
                ε ^ 2 * δ ^ 2 * ((n : ℝ) * x * (x + y) - s) -
                ε ^ 2 * (y - x) * ((n : ℝ) - 2) *
                  (δ ^ 2 * ((x + ((n : ℝ) - 1) * y) / ((n : ℝ) - 2)) +
                    (y - x) * (s - δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)))) := by
              field_simp [hD_ne]; ring
        _ = s *
              (s ^ 2 -
                (((n : ℝ) - 1) * (x ^ 2 + y ^ 2) + 2 * x * y + 2 * ε ^ 2 +
                    δ ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2))) *
                  s +
                (ε ^ 2 * (n : ℝ) * (x + y) ^ 2 +
                  δ ^ 2 * ((n : ℝ) * ε ^ 2 / ((n : ℝ) - 2) + (n : ℝ) * x ^ 2))) := by
              rw [hD_eq]; field_simp [hn2_ne]; ring
        _ = 0 := by rw [hs, mul_zero]
    · simp only [smallDiagQuotientMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_succ', Matrix.cons_val_zero',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Pi.smul_apply, smul_eq_mul]
      linarith
    · simp only [smallDiagQuotientMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_succ', Matrix.cons_val_zero',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Pi.smul_apply, smul_eq_mul]
      have h22 : (x + y) ^ 2 + (x ^ 2 + y ^ 2) * ((n : ℝ) - 2) =
          ((n : ℝ) - 1) * (x ^ 2 + y ^ 2) + 2 * x * y := by ring
      rw [h22]; linarith
  have hlift :
      ((1 - T) * (1 - T)ᵀ) *ᵥ smallDiagLeftSingVec n a b =
        s • smallDiagLeftSingVec n a b := by
    rw [smallDiagLeftSingVec_eq_comp,
      (isEquitablePartition_smallDiagLaplacianGram hn ε δ x y).mulVec_comp, hquot]
    rfl
  exact ⟨hsub, hquot, hlift⟩

/-- Closed-form `(2, 2)` coupling-matrix entry `μ` for `smallDiagMatrix`. -/
noncomputable def smallDiagCouplingMu (n : ℕ) (δ x y s : ℝ) : ℝ :=
  1 - x * ((n : ℝ) - 2) * smallDiagUnscaledB n δ x y s /
    (smallDiagUnscaledA n δ x y s + ((n : ℝ) - 2) * smallDiagUnscaledB n δ x y s)

/-- Definitional unfolding of `smallDiagCouplingMu`. -/
theorem smallDiagCouplingMu_def (n : ℕ) (δ x y s : ℝ) :
    smallDiagCouplingMu n δ x y s =
      1 - x * ((n : ℝ) - 2) * smallDiagUnscaledB n δ x y s /
        (smallDiagUnscaledA n δ x y s + ((n : ℝ) - 2) * smallDiagUnscaledB n δ x y s) := by
  unfold smallDiagCouplingMu; rfl

/-- Prefactor cancellation in the `(2, 2)` coupling entry: for `4 ≤ n` and any positive prefactor
`0 < pref` with `0 < A₀` and `0 < B₀`, the scaled vector
`u = smallDiagLeftSingVec n (pref * A₀) (pref * B₀)` has positive-sign set `S₁ = {0}` and
negative-sign set `S₂ = Finset.univ.erase 0`, and its `(2, 2)` coupling entry equals
`smallDiagCouplingMu n δ x y s`, independent of `pref`. -/
theorem smallDiag_couplingEntry_snd_eq_mu {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (ε δ x y s : ℝ) {pref : ℝ} (hpref : 0 < pref)
    (hA₀ : 0 < smallDiagUnscaledA n δ x y s)
    (hB₀ : 0 < smallDiagUnscaledB n δ x y s) :
    let A₀ := smallDiagUnscaledA n δ x y s
    let B₀ := smallDiagUnscaledB n δ x y s
    let u := smallDiagLeftSingVec n (pref * A₀) (pref * B₀)
    let S₁ : Finset (Fin n) := {0}
    let S₂ : Finset (Fin n) := Finset.univ.erase 0
    let T := smallDiagMatrix n ε δ x y
    (Finset.univ.filter (fun i : Fin n ↦ 0 < u i) = S₁) ∧
      (Finset.univ.filter (fun i : Fin n ↦ u i < 0) = S₂) ∧
      singularSignWeight S₁ S₂ u = (fun i ↦ |u i|) ∧
      couplingEntry (singularSignPartition S₁ S₂) (fun i ↦ |u i|) T
          (Sum.inl 1) (Sum.inl 1) =
        smallDiagCouplingMu n δ x y s := by
  intro A₀ B₀ u S₁ S₂ T
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hn2_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hu0 : u 0 = 1 := by simp [u]
  have hu_neg : ∀ i : Fin n, i ≠ 0 → u i < 0 := fun i hi ↦ by
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    by_cases hi1 : i.1 = 1
    · rw [show u i = -(pref * A₀) by simp [u, smallDiagLeftSingVec_apply, hi1]]
      exact neg_lt_zero.mpr (mul_pos hpref hA₀)
    · rw [show u i = -(pref * B₀) by simp [u, smallDiagLeftSingVec_apply, hi0, hi1]]
      exact neg_lt_zero.mpr (mul_pos hpref hB₀)
  have hS₁_eq : Finset.univ.filter (fun i : Fin n ↦ 0 < u i) = S₁ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, Finset.mem_singleton]
    exact ⟨fun hi ↦ by by_contra hne; linarith [hu_neg i hne], fun h ↦ by subst h; linarith [hu0]⟩
  have hS₂_eq : Finset.univ.filter (fun i : Fin n ↦ u i < 0) = S₂ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂, Finset.mem_erase, and_true]
    exact ⟨fun hi h0 ↦ by subst h0; linarith [hu0], hu_neg i⟩
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext i; by_cases h : i = 0 <;> simp [S₁, S₂, h]
  have hw_eq : singularSignWeight S₁ S₂ u = fun i ↦ |u i| := by
    ext i; simp [singularSignWeight_apply, hunion]
  refine ⟨hS₁_eq, hS₂_eq, hw_eq, ?_⟩
  have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂]
  have hf1 :
      Finset.univ.filter (fun r : Fin n ↦ singularSignPartition S₁ S₂ r = Sum.inl 1) = S₂ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hr ↦ ?_, singularSignPartition_of_mem_right hdisj⟩
    have hmem : r ∈ S₁ ∪ S₂ := by rw [hunion]; exact Finset.mem_univ r
    by_cases h1 : r ∈ S₁
    · rw [singularSignPartition_of_mem_left h1] at hr; cases hr
    · exact (Finset.mem_union.mp hmem).resolve_left h1
  rw [couplingEntry_apply, hf1]
  have habs_S₂ : ∀ r ∈ S₂, |u r| = -u r := fun r hr ↦
    abs_of_neg (hu_neg r (Finset.mem_erase.mp hr).1)
  have hrow_S₂ : ∀ r : Fin n, ∑ s' ∈ S₂, T r s' = 1 - T r 0 := fun r ↦ by
    have h0 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun s' ↦ T r s')
      (Finset.mem_univ (0 : Fin n))
    rw [sum_row_smallDiagMatrix hn ε δ x y r] at h0
    dsimp [S₂]; linarith
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj₁_S₂ : j₁ ∈ S₂ := by simp [S₂, j₁, Fin.ext_iff]
  have herase_S₂ : S₂.erase j₁ = Finset.univ.filter (fun r : Fin n ↦ 2 ≤ r.1) := by
    have h0_eq : (0 : Fin n) = ⟨0, by omega⟩ := Fin.ext (Fin.val_zero n)
    rw [filter_two_le_eq_erase hn, ← h0_eq]
  have hden : ∑ r ∈ S₂, |u r| = pref * (A₀ + ((n : ℝ) - 2) * B₀) := by
    rw [Finset.sum_congr rfl fun r hr ↦ habs_S₂ r hr,
      ← Finset.add_sum_erase _ _ hj₁_S₂, herase_S₂]
    have htail :
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ r.1), (-u r) =
          ((n : ℝ) - 2) * (pref * B₀) := by
      have hconst :
          ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ r.1), (-u r) =
            ∑ _r ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ r.1), (pref * B₀) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr2 : 2 ≤ r.1 := (Finset.mem_filter.mp hr).2
        simp [u, show r.1 ≠ 0 by omega, show r.1 ≠ 1 by omega]
      rw [hconst, Finset.sum_const, card_filter_two_le hn, nsmul_eq_mul, hn2_cast]
    rw [htail]
    simp only [u, smallDiagLeftSingVec_apply, j₁, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, neg_neg]
    ring
  have hnum :
      ∑ r ∈ S₂, ∑ s' ∈ S₂, |u r| * T r s' =
        pref * (A₀ + ((n : ℝ) - 2) * B₀ * (1 - x)) := by
    have h1 : ∑ r ∈ S₂, ∑ s' ∈ S₂, |u r| * T r s' = ∑ r ∈ S₂, (-u r) * (1 - T r 0) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [← Finset.mul_sum, habs_S₂ r hr, hrow_S₂ r]
    rw [h1, ← Finset.add_sum_erase _ _ hj₁_S₂, herase_S₂]
    have htail :
        ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ r.1), (-u r) * (1 - T r 0) =
          ((n : ℝ) - 2) * ((pref * B₀) * (1 - x)) := by
      have hconst :
          ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ r.1), (-u r) * (1 - T r 0) =
            ∑ _r ∈ Finset.univ.filter (fun r : Fin n ↦ 2 ≤ r.1), (pref * B₀) * (1 - x) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr2 : 2 ≤ r.1 := (Finset.mem_filter.mp hr).2
        simp [u, T, smallDiagMatrix_apply, show r.1 ≠ 0 by omega, show r.1 ≠ 1 by omega]
      rw [hconst, Finset.sum_const, card_filter_two_le hn, nsmul_eq_mul, hn2_cast]
    rw [htail]
    simp only [u, T, smallDiagLeftSingVec_apply, smallDiagMatrix_apply, j₁, Fin.val_zero,
      show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, neg_neg, sub_zero, mul_one]
    ring
  have hden_pos : 0 < A₀ + ((n : ℝ) - 2) * B₀ := by positivity
  rw [hnum, hden, mul_div_mul_left _ _ hpref.ne', smallDiagCouplingMu_def]
  field_simp [hden_pos.ne']
  ring

end LeftSingularVecAndCouplingMu

/-! ### 4. Concrete `n = 5` Spectral Analysis, Unscaled Disproof, and Main Counterexample -/

section ConcreteFinFive

private noncomputable abbrev eps5 : ℝ := 1 / 100
private noncomputable abbrev delta5 : ℝ := 1 / 10000
private noncomputable abbrev x5 : ℝ := 1 / 5
private noncomputable abbrev y5 : ℝ := 3 / 10

private noncomputable abbrev quadB5 : ℝ :=
  ((5 : ℝ) - 1) * (x5 ^ 2 + y5 ^ 2) + 2 * x5 * y5 + 2 * eps5 ^ 2 +
    delta5 ^ 2 * (((5 : ℝ) - 1) / ((5 : ℝ) - 2))

private noncomputable abbrev quadC5 : ℝ :=
  eps5 ^ 2 * (5 : ℝ) * (x5 + y5) ^ 2 +
    delta5 ^ 2 * ((5 : ℝ) * eps5 ^ 2 / ((5 : ℝ) - 2) + (5 : ℝ) * x5 ^ 2)

private noncomputable def eigS1 : ℝ :=
  (quadB5 - Real.sqrt (quadB5 ^ 2 - 4 * quadC5)) / 2

private noncomputable def eigS2 : ℝ :=
  (quadB5 + Real.sqrt (quadB5 ^ 2 - 4 * quadC5)) / 2

private lemma disc5_pos : 0 < quadB5 ^ 2 - 4 * quadC5 := by
  dsimp [quadB5, quadC5, eps5, delta5, x5, y5]; norm_num

private lemma eigS1_bounds : 195 / 1000000 < eigS1 ∧ eigS1 < 196 / 1000000 := by
  constructor
  · rw [eigS1, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hlt : Real.sqrt (quadB5 ^ 2 - 4 * quadC5) < quadB5 - 2 * (195 / 1000000) := by
      rw [Real.sqrt_lt' (by dsimp [quadB5, eps5, delta5, x5, y5]; norm_num)]
      dsimp [quadB5, quadC5, eps5, delta5, x5, y5]; norm_num
    linarith
  · rw [eigS1, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hlt : quadB5 - 2 * (196 / 1000000) < Real.sqrt (quadB5 ^ 2 - 4 * quadC5) := by
      rw [Real.lt_sqrt (by dsimp [quadB5, eps5, delta5, x5, y5]; norm_num)]
      dsimp [quadB5, quadC5, eps5, delta5, x5, y5]; norm_num
    linarith

private lemma eigS2_gt : 16 / 25 + 4 / 1000000 < eigS2 := by
  have hsum : eigS1 + eigS2 = quadB5 := by dsimp [eigS1, eigS2]; ring
  have hsum_gt : 16 / 25 + 200 / 1000000 < eigS1 + eigS2 := by
    rw [hsum]; dsimp [quadB5, eps5, delta5, x5, y5]; norm_num
  have hconst : (16 : ℝ) / 25 + 4 / 1000000 = 16 / 25 + 200 / 1000000 - 196 / 1000000 := by
    norm_num
  linarith [eigS1_bounds.2]

private lemma eigS1_quad : eigS1 ^ 2 - quadB5 * eigS1 + quadC5 = 0 := by
  dsimp [eigS1]
  have hsq := Real.sq_sqrt disc5_pos.le
  linear_combination (1 / 4 : ℝ) * hsq

private lemma eigS2_quad : eigS2 ^ 2 - quadB5 * eigS2 + quadC5 = 0 := by
  dsimp [eigS2]
  have hsq := Real.sq_sqrt disc5_pos.le
  linear_combination (1 / 4 : ℝ) * hsq

private lemma subSystem5_det_eigS1_neg :
    (smallDiagSubSystem 5 delta5 x5 y5 eigS1).det < 0 := by
  rw [Matrix.det_fin_two]
  simp only [smallDiagSubSystem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    delta5, x5, y5]
  nlinarith [eigS1_bounds.1, eigS1_bounds.2]

private lemma subSystem5_det_eigS2_pos :
    0 < (smallDiagSubSystem 5 delta5 x5 y5 eigS2).det := by
  rw [Matrix.det_fin_two]
  simp only [smallDiagSubSystem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    delta5, x5, y5]
  nlinarith [eigS2_gt]

private noncomputable def gram5Explicit : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then 2 * eps5 ^ 2 else if j.1 = 1 then -eps5 * delta5 else eps5 * (y5 - x5)
    else if i.1 = 1 then
      if j.1 = 0 then -eps5 * delta5
      else if j.1 = 1 then delta5 ^ 2 * (((5 : ℝ) - 1) / ((5 : ℝ) - 2))
      else -(delta5 / ((5 : ℝ) - 2)) * (x5 + ((5 : ℝ) - 1) * y5)
    else
      if j.1 = 0 then eps5 * (y5 - x5)
      else if j.1 = 1 then -(delta5 / ((5 : ℝ) - 2)) * (x5 + ((5 : ℝ) - 1) * y5)
      else (if i = j then (x5 + y5) ^ 2 else 0) + (x5 ^ 2 + y5 ^ 2)

private lemma gram5_eq :
    (1 - smallDiagMatrix 5 eps5 delta5 x5 y5) *
        (1 - smallDiagMatrix 5 eps5 delta5 x5 y5)ᵀ =
      gram5Explicit := by
  ext i j
  exact smallDiagLaplacianGram_apply (by decide : 4 ≤ 5) eps5 delta5 x5 y5 i j

private lemma inner_eq_zero_of_isSymm_eigenvector {m : Type*} [Fintype m] [DecidableEq m]
    {G : Matrix m m ℝ} (hG : G.IsSymm) {u w : EuclideanSpace ℝ m} {μ₁ μ₂ : ℝ}
    (hu : G.toEuclideanLin u = μ₁ • u) (hw : G.toEuclideanLin w = μ₂ • w) (hne : μ₁ ≠ μ₂) :
    ⟪u, w⟫_ℝ = 0 := by
  have hGH : G.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hG
  have hadj : G.toEuclideanLin.adjoint = G.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hGH.eq]
  have h1 : ⟪G.toEuclideanLin u, w⟫_ℝ = μ₁ * ⟪u, w⟫_ℝ := by
    rw [hu, inner_smul_left, RCLike.conj_to_real]
  have h2 : ⟪G.toEuclideanLin u, w⟫_ℝ = μ₂ * ⟪u, w⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, hadj, hw, inner_smul_right]
  exact (mul_eq_zero.mp (show (μ₁ - μ₂) * ⟪u, w⟫_ℝ = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)

private noncomputable def normalizeVec5 (v : Fin 5 → ℝ) : EuclideanSpace ℝ (Fin 5) :=
  ‖WithLp.toLp 2 v‖⁻¹ • WithLp.toLp 2 v

private lemma norm_normalizeVec5 {v : Fin 5 → ℝ} (hv : ∃ i, v i ≠ 0) :
    ‖normalizeVec5 v‖ = 1 := by
  obtain ⟨i, hi⟩ := hv
  have hne : WithLp.toLp 2 v ≠ 0 := fun h ↦ hi (by simpa using congrFun (congrArg WithLp.ofLp h) i)
  rw [normalizeVec5, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

private lemma toEuclideanLin_normalizeVec5 (G : Matrix (Fin 5) (Fin 5) ℝ) {v : Fin 5 → ℝ} {μ : ℝ}
    (hv : G *ᵥ v = μ • v) :
    G.toEuclideanLin (normalizeVec5 v) = μ • normalizeVec5 v := by
  rw [normalizeVec5, map_smul, smul_comm]
  congr 1
  change Matrix.toLpLin 2 2 G (WithLp.toLp 2 v) = μ • WithLp.toLp 2 v
  rw [Matrix.toLpLin_apply, hv, WithLp.toLp_smul]

private lemma singularValues_three_sq_fin_five :
    let T := smallDiagMatrix 5 eps5 delta5 x5 y5
    (((1 - T).toEuclideanLin).singularValues 3) ^ 2 = eigS1 := by
  intro T
  let G : Matrix (Fin 5) (Fin 5) ℝ := (1 - T) * (1 - T)ᵀ
  have hG_symm : G.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  let pref1 : ℝ := eps5 / (-(smallDiagSubSystem 5 delta5 x5 y5 eigS1).det)
  let u1 : Fin 5 → ℝ := smallDiagLeftSingVec 5
    (pref1 * smallDiagUnscaledA 5 delta5 x5 y5 eigS1)
    (pref1 * smallDiagUnscaledB 5 delta5 x5 y5 eigS1)
  have hu1_eig : G *ᵥ u1 = eigS1 • u1 :=
    (smallDiagLeftSingVec_eigenvector (by decide : 4 ≤ 5) eigS1_quad
      subSystem5_det_eigS1_neg.ne).2.2
  let pref2 : ℝ := eps5 / (-(smallDiagSubSystem 5 delta5 x5 y5 eigS2).det)
  let u2 : Fin 5 → ℝ := smallDiagLeftSingVec 5
    (pref2 * smallDiagUnscaledA 5 delta5 x5 y5 eigS2)
    (pref2 * smallDiagUnscaledB 5 delta5 x5 y5 eigS2)
  have hu2_eig : G *ᵥ u2 = eigS2 • u2 :=
    (smallDiagLeftSingVec_eigenvector (by decide : 4 ≤ 5) eigS2_quad
      subSystem5_det_eigS2_pos.ne').2.2
  let z1 : Fin 5 → ℝ := ![0, 0, 1, -1, 0]
  let z2 : Fin 5 → ℝ := ![0, 0, 1, 1, -2]
  have hz1_eig : G *ᵥ z1 = (1 / 4 : ℝ) • z1 := by
    change ((1 - T) * (1 - T)ᵀ) *ᵥ z1 = (1 / 4 : ℝ) • z1
    rw [gram5_eq]
    ext i
    fin_cases i <;>
      simp [gram5Explicit, z1, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        eps5, delta5, x5, y5] <;>
      norm_num
  have hz2_eig : G *ᵥ z2 = (1 / 4 : ℝ) • z2 := by
    change ((1 - T) * (1 - T)ᵀ) *ᵥ z2 = (1 / 4 : ℝ) • z2
    rw [gram5_eq]
    ext i
    fin_cases i <;>
      simp [gram5Explicit, z2, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
        eps5, delta5, x5, y5] <;>
      norm_num
  let w0 : Fin 5 → ℝ := ![3 * x5 * delta5, 3 * (x5 + y5) * eps5, eps5 * delta5,
    eps5 * delta5, eps5 * delta5]
  have hw0_ker : (1 - T)ᵀ *ᵥ w0 = 0 := by
    ext j
    fin_cases j <;>
      simp [T, w0, Matrix.mulVec, dotProduct, Fin.sum_univ_five, smallDiagMatrix_apply,
        eps5, delta5, x5, y5] <;>
      norm_num
  have hw0_eig : G *ᵥ w0 = (0 : ℝ) • w0 := by
    change ((1 - T) * (1 - T)ᵀ) *ᵥ w0 = (0 : ℝ) • w0
    rw [← Matrix.mulVec_mulVec, hw0_ker, Matrix.mulVec_zero, zero_smul]
  let e : Fin 5 → EuclideanSpace ℝ (Fin 5) :=
    ![normalizeVec5 u2, normalizeVec5 z1, normalizeVec5 z2, normalizeVec5 u1, normalizeVec5 w0]
  let μ : Fin 5 → ℝ := ![eigS2, 1 / 4, 1 / 4, eigS1, 0]
  have he_eig : ∀ i : Fin 5, G.toEuclideanLin (e i) = (μ i) • e i := fun i ↦ by
    fin_cases i
    · exact toEuclideanLin_normalizeVec5 G hu2_eig
    · exact toEuclideanLin_normalizeVec5 G hz1_eig
    · exact toEuclideanLin_normalizeVec5 G hz2_eig
    · exact toEuclideanLin_normalizeVec5 G hu1_eig
    · exact toEuclideanLin_normalizeVec5 G hw0_eig
  have he_norm : ∀ i : Fin 5, ‖e i‖ = 1 := fun i ↦ by
    fin_cases i
    · exact norm_normalizeVec5 ⟨0, by simp [u2]⟩
    · exact norm_normalizeVec5 ⟨2, by simp [z1]⟩
    · exact norm_normalizeVec5 ⟨2, by simp [z2]⟩
    · exact norm_normalizeVec5 ⟨0, by simp [u1]⟩
    · exact norm_normalizeVec5 ⟨0, by dsimp [w0, x5, delta5]; norm_num⟩
  have hμ_ord : 0 < eigS1 ∧ eigS1 < 1 / 4 ∧ 1 / 4 < eigS2 :=
    ⟨by linarith [eigS1_bounds.1], by linarith [eigS1_bounds.2], by linarith [eigS2_gt]⟩
  have hz12_orth : ⟪normalizeVec5 z1, normalizeVec5 z2⟫_ℝ = 0 := by
    simp only [normalizeVec5, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [z1, z2, dotProduct, Fin.sum_univ_five]
  have horth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, he_norm i, one_pow]
    · simp only [hij, ↓reduceIte]
      by_cases hμ_ne : μ i ≠ μ j
      · exact inner_eq_zero_of_isSymm_eigenvector hG_symm (he_eig i) (he_eig j) hμ_ne
      · push Not at hμ_ne
        fin_cases i <;> fin_cases j
        all_goals try exact absurd rfl hij
        all_goals try (dsimp [μ] at hμ_ne; linarith [hμ_ord.1, hμ_ord.2.1, hμ_ord.2.2])
        · dsimp [e]; exact hz12_orth
        · dsimp [e]; rw [real_inner_comm]; exact hz12_orth
  have hcard : Fintype.card (Fin 5) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let b_lin := basisOfOrthonormalOfCardEqFinrank horth hcard
  have horth' : Orthonormal ℝ b_lin := by rwa [coe_basisOfOrthonormalOfCardEqFinrank]
  let b_orth : OrthonormalBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
    b_lin.toOrthonormalBasis horth'
  have hb_coe : ∀ i : Fin 5, b_orth i = e i := fun i ↦ by
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have hμ_anti : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_le_mk] at hij <;> try omega
    all_goals dsimp [μ]; linarith [hμ_ord.1, hμ_ord.2.1, hμ_ord.2.2]
  let A : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) := (1 - T)ᵀ.toEuclideanLin
  have hadjA : A.adjoint = (1 - T).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; simp
  have hadj_comp : ∀ i : Fin 5, (A.adjoint ∘ₗ A) (b_orth i) = (μ i : ℝ) • b_orth i := fun i ↦ by
    rw [hb_coe i, LinearMap.comp_apply, hadjA, ← Matrix.mul_toEuclideanLin_apply]
    exact he_eig i
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis A b_orth hμ_anti
    hadj_comp (3 : Fin 5)
  have hsv_eq : ((1 - T).toEuclideanLin).singularValues = A.singularValues := by
    rw [← hadjA, LinearMap.singularValues_adjoint]
  rwa [hsv_eq]

/-- Concrete `n = 5` disproof of the unscaled singular-vector formula: for `x = 1/5`, `y = 3/10`,
`ε = 1/100`, `δ = 1/10000` (`0 < δ < ε < x < y` and `x + y < 1`), let
`σ = ((1 - T).toEuclideanLin).singularValues 3` and `s = σ ^ 2`. Then:
1. the unscaled vector `u_raw = (1, -A₀, -B₀, -B₀, -B₀)ᵀ` does **not** satisfy
   `((1 - T) * (1 - T)ᵀ) *ᵥ u_raw = s • u_raw`; and
2. any solution `v` of the sign-flipped linear system
   `smallDiagSubSystem 5 δ x y s *ᵥ v = ε • ![-δ, y - x]` has strictly negative coordinates
   `v 0 < 0` and `v 1 < 0` (opposite in sign to `[A₀, B₀]ᵀ`). -/
theorem not_smallDiagUnscaled_leftSingVec_fin_five :
    let ε : ℝ := 1 / 100
    let δ : ℝ := 1 / 10000
    let x : ℝ := 1 / 5
    let y : ℝ := 3 / 10
    let T := smallDiagMatrix 5 ε δ x y
    let σ := ((1 - T).toEuclideanLin).singularValues 3
    let s := σ ^ 2
    let A₀ := smallDiagUnscaledA 5 δ x y s
    let B₀ := smallDiagUnscaledB 5 δ x y s
    let u_raw := smallDiagLeftSingVec 5 A₀ B₀
    (0 < δ ∧ δ < ε ∧ ε < x ∧ x < y ∧ x + y < 1) ∧
      0 < A₀ ∧ 0 < B₀ ∧
      ((1 - T) * (1 - T)ᵀ) *ᵥ u_raw ≠ s • u_raw ∧
      ∀ v : Fin 2 → ℝ,
        smallDiagSubSystem 5 δ x y s *ᵥ v = ε • ![-δ, y - x] → v 0 < 0 ∧ v 1 < 0 := by
  intro ε δ x y T σ s A₀ B₀ u_raw
  have hs_eq : s = eigS1 := singularValues_three_sq_fin_five
  have hL : 195 / 1000000 < s := hs_eq ▸ eigS1_bounds.1
  have hU : s < 196 / 1000000 := hs_eq ▸ eigS1_bounds.2
  have hparams : 0 < δ ∧ δ < ε ∧ ε < x ∧ x < y ∧ x + y < 1 := by
    dsimp [ε, δ, x, y]; norm_num
  have hA₀_pos : 0 < A₀ := by dsimp [A₀, smallDiagUnscaledA, δ, x, y]; linarith
  have hB₀_pos : 0 < B₀ := by dsimp [B₀, smallDiagUnscaledB, δ, x, y]; linarith
  refine ⟨hparams, hA₀_pos, hB₀_pos, ?_, ?_⟩
  · intro heig
    have hG_eq : (1 - T) * (1 - T)ᵀ = gram5Explicit := gram5_eq
    rw [hG_eq] at heig
    have h0 := congrFun heig 0
    simp only [gram5Explicit, u_raw, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.of_apply,
      smallDiagLeftSingVec_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide] at h0
    dsimp [A₀, B₀, smallDiagUnscaledA, smallDiagUnscaledB, ε, δ, x, y, eps5, delta5, x5, y5] at h0
    linarith
  · intro v hv
    have hdet_neg : (smallDiagSubSystem 5 δ x y s).det < 0 := by
      rw [hs_eq]; exact subSystem5_det_eigS1_neg
    let pref : ℝ := ε / (-(smallDiagSubSystem 5 δ x y s).det)
    have hpref_pos : 0 < pref := div_pos (by dsimp [ε]; norm_num) (neg_pos.mpr hdet_neg)
    have hpos_sol : smallDiagSubSystem 5 δ x y s *ᵥ ![pref * A₀, pref * B₀] = ε • ![δ, x - y] := by
      have hquad : s ^ 2 - quadB5 * s + quadC5 = 0 := by rw [hs_eq]; exact eigS1_quad
      exact (smallDiagLeftSingVec_eigenvector (by decide : 4 ≤ 5) hquad hdet_neg.ne).1
    have hsum_zero :
        smallDiagSubSystem 5 δ x y s *ᵥ (v + ![pref * A₀, pref * B₀]) = 0 := by
      rw [Matrix.mulVec_add, hv, hpos_sol]
      ext k; fin_cases k <;> simp
      ring
    have hv_eq : v + ![pref * A₀, pref * B₀] = 0 := by
      have hmul := congrArg ((smallDiagSubSystem 5 δ x y s).adjugate *ᵥ ·) hsum_zero
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      ext k
      have hk := congrFun hmul k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left hdet_neg.ne
    have hv0 := congrFun hv_eq 0
    have hv1 := congrFun hv_eq 1
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hv0 hv1
    exact ⟨by linarith [mul_pos hpref_pos hA₀_pos], by linarith [mul_pos hpref_pos hB₀_pos]⟩

/-- For `n = 5` and concrete rational parameters `x = 1/5`, `y = 3/10`, `ε = 1/100`, `δ = 1/10000`
(`0 < δ < ε < x < y` and `x + y < 1`), `T = smallDiagMatrix 5 ε δ x y` is row-stochastic and
irreducible, `σ = ((1 - T).toEuclideanLin).singularValues 3 > 0` admits unit left and right
singular vectors `u_unit, v_unit : Fin 5 → ℝ` with `u_unit ᵥ* (1 - T) = σ • v_unit`,
`0 < u_unit 0`, and `u_unit i < 0` for all `i ≠ 0`, and while the `(1, 1)` coupling entry satisfies
`1 - √5 * σ ≤ W_{|u|}(T)_{1, 1}`, the `(2, 2)` coupling entry satisfies
`W_{|u|}(T)_{2, 2} < 1 - √5 * σ`. -/
theorem smallDiag_counterexample_fin_five :
    let ε : ℝ := 1 / 100
    let δ : ℝ := 1 / 10000
    let x : ℝ := 1 / 5
    let y : ℝ := 3 / 10
    let T := smallDiagMatrix 5 ε δ x y
    let σ := ((1 - T).toEuclideanLin).singularValues 3
    let S₁ : Finset (Fin 5) := {0}
    let S₂ : Finset (Fin 5) := Finset.univ.erase 0
    T ∈ Matrix.rowStochastic ℝ (Fin 5) ∧
      T.IsIrreducible ∧
      0 < σ ∧
      ∃ u_unit v_unit : Fin 5 → ℝ,
        ∑ i, u_unit i ^ 2 = 1 ∧
        ∑ j, v_unit j ^ 2 = 1 ∧
        u_unit ᵥ* (1 - T) = σ • v_unit ∧
        0 < u_unit 0 ∧
        (∀ i : Fin 5, i ≠ 0 → u_unit i < 0) ∧
        1 - Real.sqrt 5 * σ ≤
          couplingEntry (singularSignPartition S₁ S₂) (singularSignWeight S₁ S₂ u_unit) T
            (Sum.inl 0) (Sum.inl 0) ∧
        couplingEntry (singularSignPartition S₁ S₂) (singularSignWeight S₁ S₂ u_unit) T
            (Sum.inl 1) (Sum.inl 1) <
          1 - Real.sqrt 5 * σ := by
  intro ε δ x y T σ S₁ S₂
  have hstoch : T ∈ Matrix.rowStochastic ℝ (Fin 5) :=
    smallDiagMatrix_mem_rowStochastic (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hirr : T.IsIrreducible :=
    smallDiagMatrix_isIrreducible (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs_eq : σ ^ 2 = eigS1 := singularValues_three_sq_fin_five
  have hL : 195 / 1000000 < σ ^ 2 := hs_eq ▸ eigS1_bounds.1
  have hU : σ ^ 2 < 196 / 1000000 := hs_eq ▸ eigS1_bounds.2
  have hσ_nonneg : 0 ≤ σ := LinearMap.singularValues_nonneg _ 3
  have hσ_pos : 0 < σ := by
    rcases eq_or_lt_of_le hσ_nonneg with h0 | hpos
    · exfalso; rw [← h0] at hL; norm_num at hL
    · exact hpos
  let s := σ ^ 2
  let A₀ := smallDiagUnscaledA 5 δ x y s
  let B₀ := smallDiagUnscaledB 5 δ x y s
  have hA₀_bounds : 49 / 1000000 < A₀ ∧ A₀ < 50 / 1000000 := by
    dsimp [A₀, smallDiagUnscaledA, δ, x, y, s]; constructor <;> linarith
  have hB₀_bounds : 19 / 1000000 < B₀ ∧ B₀ < 20 / 1000000 := by
    dsimp [B₀, smallDiagUnscaledB, δ, x, y, s]; constructor <;> linarith
  have hdet_neg : (smallDiagSubSystem 5 δ x y s).det < 0 := by
    change (smallDiagSubSystem 5 delta5 x5 y5 (σ ^ 2)).det < 0
    rw [hs_eq]; exact subSystem5_det_eigS1_neg
  let pref : ℝ := ε / (-(smallDiagSubSystem 5 δ x y s).det)
  have hpref_pos : 0 < pref := div_pos (by dsimp [ε]; norm_num) (neg_pos.mpr hdet_neg)
  let u_unnorm : Fin 5 → ℝ := smallDiagLeftSingVec 5 (pref * A₀) (pref * B₀)
  have hu_eig : ((1 - T) * (1 - T)ᵀ) *ᵥ u_unnorm = s • u_unnorm := by
    have hquad : s ^ 2 - quadB5 * s + quadC5 = 0 := by dsimp [s]; rw [hs_eq]; exact eigS1_quad
    exact (smallDiagLeftSingVec_eigenvector (by decide : 4 ≤ 5) hquad hdet_neg.ne).2.2
  have hu_norm_sq_pos : 0 < ∑ i : Fin 5, u_unnorm i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ 0, by simp [u_unnorm]⟩
  let c_norm : ℝ := (Real.sqrt (∑ i : Fin 5, u_unnorm i ^ 2))⁻¹
  have hc_pos : 0 < c_norm := inv_pos.mpr (Real.sqrt_pos.mpr hu_norm_sq_pos)
  let u_unit : Fin 5 → ℝ := c_norm • u_unnorm
  let v_unit : Fin 5 → ℝ := σ⁻¹ • (u_unit ᵥ* (1 - T))
  have hu_unit_norm : ∑ i : Fin 5, u_unit i ^ 2 = 1 := by
    simp only [u_unit, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    dsimp [c_norm]
    rw [inv_pow, Real.sq_sqrt hu_norm_sq_pos.le, inv_mul_cancel₀ hu_norm_sq_pos.ne']
  have hu_Gram : ((1 - T) * (1 - T)ᵀ) *ᵥ u_unit = s • u_unit := by
    change ((1 - T) * (1 - T)ᵀ) *ᵥ (c_norm • u_unnorm) = s • (c_norm • u_unnorm)
    rw [Matrix.mulVec_smul, hu_eig, smul_comm]
  have hv_unit_norm : ∑ j : Fin 5, v_unit j ^ 2 = 1 := by
    have hdot : ∑ j : Fin 5, ((u_unit ᵥ* (1 - T)) j) ^ 2 = s := by
      calc
        ∑ j : Fin 5, ((u_unit ᵥ* (1 - T)) j) ^ 2
            = (u_unit ᵥ* (1 - T)) ⬝ᵥ ((1 - T)ᵀ *ᵥ u_unit) := by
              rw [Matrix.mulVec_transpose]; simp [dotProduct, sq]
        _ = u_unit ⬝ᵥ (((1 - T) * (1 - T)ᵀ) *ᵥ u_unit) := by
              rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = s * ∑ i : Fin 5, u_unit i ^ 2 := by
              rw [hu_Gram]
              simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = s := by rw [hu_unit_norm, mul_one]
    simp only [v_unit, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hdot]
    dsimp [s]
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
  have huv_eq : u_unit ᵥ* (1 - T) = σ • v_unit := by
    dsimp [v_unit]; rw [smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
  have hu0_pos : 0 < u_unit 0 := by simp [u_unit, u_unnorm, hc_pos]
  have hA₀_pos : 0 < A₀ := by linarith [hA₀_bounds.1]
  have hB₀_pos : 0 < B₀ := by linarith [hB₀_bounds.1]
  have hui_neg : ∀ i : Fin 5, i ≠ 0 → u_unit i < 0 := fun i hi ↦ by
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    by_cases hi1 : i.1 = 1
    · rw [show u_unit i = -(c_norm * (pref * A₀)) by
        simp [u_unit, u_unnorm, smallDiagLeftSingVec_apply, hi1]]
      exact neg_lt_zero.mpr (mul_pos hc_pos (mul_pos hpref_pos hA₀_pos))
    · rw [show u_unit i = -(c_norm * (pref * B₀)) by
        simp [u_unit, u_unnorm, smallDiagLeftSingVec_apply, hi0, hi1]]
      exact neg_lt_zero.mpr (mul_pos hc_pos (mul_pos hpref_pos hB₀_pos))
  have hsqrt5_σ : Real.sqrt 5 * σ < 1 / 20 := by
    have hsq_lt : (Real.sqrt 5 * σ) ^ 2 < (1 / 20 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; linarith
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq_lt
  have hsqrt5_σ_gt : 1 / 100 < Real.sqrt 5 * σ := by
    have hsq_gt : (1 / 100 : ℝ) ^ 2 < (Real.sqrt 5 * σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; linarith
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq_gt
  have hdiag0 :
      1 - Real.sqrt 5 * σ ≤
        couplingEntry (singularSignPartition S₁ S₂) (singularSignWeight S₁ S₂ u_unit) T
          (Sum.inl 0) (Sum.inl 0) := by
    have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂]
    have hS₁_ne : S₁.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
    have hS₂_ne : S₂.Nonempty := ⟨1, by simp [S₂]⟩
    have hu₁_S₁ : ∀ i ∈ S₁, 0 < u_unit i := fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]; exact hu0_pos
    have hu₂_S₂ : ∀ i ∈ S₂, u_unit i < 0 := fun i hi ↦ hui_neg i (Finset.mem_erase.mp hi).1
    rw [(small_sing_couplingMatrix_blocks hstoch hdisj hS₁_ne hS₂_ne hu₁_S₁ hu₂_S₂).2.1]
    simp only [S₁, Finset.sum_singleton, mul_div_cancel_left₀ _ hu0_pos.ne', T,
      smallDiagMatrix_apply, Fin.val_zero, ↓reduceIte]
    dsimp [ε]; linarith
  have hdiag1 :
      couplingEntry (singularSignPartition S₁ S₂) (singularSignWeight S₁ S₂ u_unit) T
          (Sum.inl 1) (Sum.inl 1) <
        1 - Real.sqrt 5 * σ := by
    have hscale_w :
        couplingEntry (singularSignPartition S₁ S₂) (singularSignWeight S₁ S₂ u_unit) T
            (Sum.inl 1) (Sum.inl 1) =
          couplingEntry (singularSignPartition S₁ S₂) (fun i ↦ |u_unnorm i|) T
            (Sum.inl 1) (Sum.inl 1) := by
      have hunion : S₁ ∪ S₂ = Finset.univ := by
        ext i; by_cases h : i = 0 <;> simp [S₁, S₂, h]
      have hw : singularSignWeight S₁ S₂ u_unit = fun i ↦ c_norm * |u_unnorm i| := by
        ext i; simp [singularSignWeight_apply, hunion, u_unit, abs_mul, abs_of_pos hc_pos]
      rw [hw, couplingEntry_apply, couplingEntry_apply]
      have hnum_scale :
          (∑ r ∈ Finset.univ.filter (fun r ↦ singularSignPartition S₁ S₂ r = Sum.inl 1),
            ∑ s' ∈ Finset.univ.filter (fun s' ↦ singularSignPartition S₁ S₂ s' = Sum.inl 1),
              c_norm * |u_unnorm r| * T r s') =
          c_norm *
            ∑ r ∈ Finset.univ.filter (fun r ↦ singularSignPartition S₁ S₂ r = Sum.inl 1),
              ∑ s' ∈ Finset.univ.filter (fun s' ↦ singularSignPartition S₁ S₂ s' = Sum.inl 1),
                |u_unnorm r| * T r s' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hnum_scale, ← Finset.mul_sum, mul_div_mul_left _ _ hc_pos.ne']
    have hmu_eq := (smallDiag_couplingEntry_snd_eq_mu (by decide : 4 ≤ 5) ε δ x y s hpref_pos
      (by linarith [hA₀_bounds.1]) (by linarith [hB₀_bounds.1])).2.2.2
    rw [hscale_w, hmu_eq, smallDiagCouplingMu_def]
    change 1 - x * ((5 : ℝ) - 2) * B₀ / (A₀ + ((5 : ℝ) - 2) * B₀) < 1 - Real.sqrt 5 * σ
    have hden_pos : 0 < A₀ + ((5 : ℝ) - 2) * B₀ := by linarith [hA₀_bounds.1, hB₀_bounds.1]
    have hfrac_gt : 1 / 12 < x * ((5 : ℝ) - 2) * B₀ / (A₀ + ((5 : ℝ) - 2) * B₀) := by
      rw [lt_div_iff₀ hden_pos]; dsimp [x]; linarith [hA₀_bounds.2, hB₀_bounds.1]
    linarith
  exact ⟨hstoch, hirr, hσ_pos, u_unit, v_unit, hu_unit_norm, hv_unit_norm, huv_eq, hu0_pos,
    hui_neg, hdiag0, hdiag1⟩

end ConcreteFinFive

end Papers.arxiv_2108_12658
