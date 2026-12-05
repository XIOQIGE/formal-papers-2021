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

public import Papers.arxiv_2101_06434.TwoGridConvergence
public import Papers.arxiv_2101_06434.CuttingProjector

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Matrix-Valued Trigonometric Symbols and Projector Conditions `(i)`–`(iii)`

Formalization of the matrix-valued trigonometric symbol framework, condition
`\eqref{eqn:condition_on_f}`, projector symbol conditions `(i)`–`(iii)` (`\eqref{eqn:def_s}`),
and Remark 4.2 from Section 4.1 (lines 421–495 and 775–779) of Bolten, Donatelli, Ferrari, and
Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `IsTrigPolySymbol`: matrix-valued trigonometric polynomials
  $\mathbf{f}(\theta) = \sum_{k \in S} e^{ik\theta} c_k$, with continuity, $2\pi$-periodicity,
  global chord-Lipschitz bound $\|\mathbf{f}(\theta_1) - \mathbf{f}(\theta_2)\|_2^2 \le L^2
  (2 - 2\cos(\theta_1 - \theta_2))$, and closure under ring operations, adjoint, shift, and
  `coarseSymbol`.
* `minHermitianEigenvalue`, `maxHermitianEigenvalue`: extremal eigenvalues of Hermitian matrices on
  `Fin d` with Rayleigh quotient inequalities and continuity.
* `SatisfiesSingleZeroSymbol`: condition `\eqref{eqn:condition_on_f}` for PSD symbols with a unique
  simple zero mod $2\pi$ along unit eigenvector $q_0$, plus Remark 4.2
  (`posDef_blockCirculant_iff_grid_avoid`).
* `symbolGram`, `SatisfiesSymbolConditionI`, `symbolProjector`, `SatisfiesSymbolConditionII`,
  `SatisfiesSymbolConditionIII`: projector Gram matrix, $\mathbf{s}(\theta)$ in `\eqref{eqn:def_s}`,
  and conditions `(i)`–`(iii)`.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), Section 4.1:
* Lines 422–495 (`\eqref{eqn:condition_on_f}`, `\eqref{eqn:def_s}`, `(i)`–`(iii)`):
  `IsTrigPolySymbol`, `SatisfiesSingleZeroSymbol`, `symbolGram`, `SatisfiesSymbolConditionI`,
  `symbolProjector`, `SatisfiesSymbolConditionII`, `SatisfiesSymbolConditionIII`.
* Lines 775–779 (Remark 4.2): `posDef_blockCirculant_iff_grid_avoid`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 1. Matrix-Valued Trigonometric Polynomials and Global Chord-Lipschitz Bounds -/

section TrigPolySymbols

/-- A matrix-valued function `f : ℝ → Matrix (Fin d) (Fin d) ℂ` is a trigonometric polynomial if it
is a finite Fourier sum $\sum_{k \in S} e^{ik\theta} c_k$. -/
def IsTrigPolySymbol {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (S : Finset ℤ) (c : ℤ → Matrix (Fin d) (Fin d) ℂ),
    ∀ θ : ℝ, f θ = ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • c k

/-- Definitional unfolding of `IsTrigPolySymbol`. -/
theorem isTrigPolySymbol_def {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    IsTrigPolySymbol f = ∃ (S : Finset ℤ) (c : ℤ → Matrix (Fin d) (Fin d) ℂ),
      ∀ θ : ℝ, f θ = ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • c k := by
  rfl

/-- Characterization of `IsTrigPolySymbol`. -/
@[simp] theorem isTrigPolySymbol_iff {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    IsTrigPolySymbol f ↔ ∃ (S : Finset ℤ) (c : ℤ → Matrix (Fin d) (Fin d) ℂ),
      ∀ θ : ℝ, f θ = ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • c k := Iff.rfl

/-- Constant matrix functions are trigonometric polynomials. -/
theorem IsTrigPolySymbol.const {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    IsTrigPolySymbol (fun _ ↦ M) :=
  ⟨{0}, fun _ ↦ M, fun θ ↦ by simp⟩

/-- Every matrix-valued trigonometric polynomial is continuous on `ℝ`. -/
theorem IsTrigPolySymbol.continuous {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) : Continuous f := by
  rcases hf with ⟨S, c, hfc⟩
  rw [show f = fun θ : ℝ ↦ ∑ k ∈ S, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • c k from
    funext hfc]
  exact continuous_finsetSum S fun k _ ↦
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).smul continuous_const

/-- Every matrix-valued trigonometric polynomial is $2\pi$-periodic. -/
theorem IsTrigPolySymbol.periodic {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) : Function.Periodic f (2 * Real.pi) := by
  rcases hf with ⟨S, c, hfc⟩
  intro θ
  rw [hfc (θ + 2 * Real.pi), hfc θ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : Complex.exp (Complex.I * (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    rw [show Complex.I * (k : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (k : ℂ) * (θ : ℂ) + (k : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Sum of two matrix-valued trigonometric polynomials is a trigonometric polynomial. -/
theorem IsTrigPolySymbol.add {d : ℕ} {f g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) (hg : IsTrigPolySymbol g) :
    IsTrigPolySymbol (fun θ ↦ f θ + g θ) := by
  rcases hf with ⟨Sf, cf, hfc⟩; rcases hg with ⟨Sg, cg, hgc⟩
  let := Classical.decEq ℤ
  refine ⟨Sf ∪ Sg, fun k ↦ (if k ∈ Sf then cf k else 0) + (if k ∈ Sg then cg k else 0),
    fun θ ↦ ?_⟩
  simp only [smul_add, Finset.sum_add_distrib]
  rw [hfc θ, hgc θ]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · intro k _ hk; simp [hk]
  · rw [← Finset.sum_subset Finset.subset_union_right]
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · intro k _ hk; simp [hk]

/-- Scalar multiple of a trigonometric polynomial is a trigonometric polynomial. -/
theorem IsTrigPolySymbol.smul {d : ℕ} (a : ℂ) {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) : IsTrigPolySymbol (fun θ ↦ a • f θ) := by
  rcases hf with ⟨S, c, hfc⟩
  refine ⟨S, fun k ↦ a • c k, fun θ ↦ ?_⟩
  dsimp only
  rw [hfc θ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _

/-- Negation of a trigonometric polynomial is a trigonometric polynomial. -/
theorem IsTrigPolySymbol.neg {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) : IsTrigPolySymbol (fun θ ↦ -f θ) := by
  simpa using hf.smul (-1 : ℂ)

/-- Difference of two trigonometric polynomials is a trigonometric polynomial. -/
theorem IsTrigPolySymbol.sub {d : ℕ} {f g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) (hg : IsTrigPolySymbol g) :
    IsTrigPolySymbol (fun θ ↦ f θ - g θ) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise conjugate transpose of a trigonometric polynomial is a trigonometric polynomial. -/
theorem IsTrigPolySymbol.conjTranspose {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) : IsTrigPolySymbol (fun θ ↦ (f θ)ᴴ) := by
  rcases hf with ⟨S, c, hfc⟩
  refine ⟨S.map ⟨Neg.neg, neg_injective⟩, fun k ↦ (c (-k))ᴴ, fun θ ↦ ?_⟩
  dsimp only
  rw [hfc θ, conjTranspose_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, neg_neg, conjTranspose_smul]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [mul_assoc]

/-- Phase shift `θ ↦ f (θ + α)` preserves `IsTrigPolySymbol`. -/
theorem IsTrigPolySymbol.shift {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) (α : ℝ) : IsTrigPolySymbol (fun θ ↦ f (θ + α)) := by
  rcases hf with ⟨S, c, hfc⟩
  refine ⟨S, fun k ↦ Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) • c k, fun θ ↦ ?_⟩
  dsimp only
  rw [hfc (θ + α)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Pointwise matrix product of two trigonometric polynomials is a trigonometric polynomial. -/
theorem IsTrigPolySymbol.mul {d : ℕ} {f g : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) (hg : IsTrigPolySymbol g) :
    IsTrigPolySymbol (fun θ ↦ f θ * g θ) := by
  rcases hf with ⟨Sf, cf, hfc⟩; rcases hg with ⟨Sg, cg, hgc⟩
  let P := Sf ×ˢ Sg
  let S := P.image fun p : ℤ × ℤ ↦ p.1 + p.2
  refine ⟨S, fun m ↦ ∑ p ∈ P with p.1 + p.2 = m, cf p.1 * cg p.2, fun θ ↦ ?_⟩
  dsimp only
  rw [hfc θ, hgc θ, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hterm : ∀ p : ℤ × ℤ,
      (Complex.exp (Complex.I * (p.1 : ℂ) * (θ : ℂ)) • cf p.1) *
        (Complex.exp (Complex.I * (p.2 : ℂ) * (θ : ℂ)) • cg p.2) =
      Complex.exp (Complex.I * ((p.1 + p.2 : ℤ) : ℂ) * (θ : ℂ)) • (cf p.1 * cg p.2) := fun p ↦ by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := S) (g := fun p : ℤ × ℤ ↦ p.1 + p.2)
    (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]

/-- `coarseSymbol f p` preserves `IsTrigPolySymbol`: odd half-harmonics cancel between `θ / 2` and
`θ / 2 + π`, while even half-harmonics `2 * m` map to integer harmonics `m`. -/
theorem IsTrigPolySymbol.coarseSymbol {d : ℕ} {f p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) (hp : IsTrigPolySymbol p) :
    IsTrigPolySymbol (coarseSymbol f p) := by
  have hg : IsTrigPolySymbol (fun θ ↦ (p θ)ᴴ * f θ * p θ) := (hp.conjTranspose.mul hf).mul hp
  rcases hg with ⟨S, c, hgc⟩
  let S' := S.image (· / 2)
  refine ⟨S', fun m ↦ if 2 * m ∈ S then c (2 * m) else 0, fun θ ↦ ?_⟩
  have h0 := hgc (θ / 2)
  have hpi := hgc (θ / 2 + Real.pi)
  dsimp only at h0 hpi ⊢
  rw [coarseSymbol_def, h0, hpi, ← Finset.sum_add_distrib, Finset.smul_sum]
  have hpair : ∀ k ∈ S,
      (2⁻¹ : ℂ) • (Complex.exp (Complex.I * (k : ℂ) * ((θ / 2 : ℝ) : ℂ)) • c k +
        Complex.exp (Complex.I * (k : ℂ) * ((θ / 2 + Real.pi : ℝ) : ℂ)) • c k) =
      if Even k then Complex.exp (Complex.I * ((k / 2 : ℤ) : ℂ) * (θ : ℂ)) • c k else 0 := by
    intro k _
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have heven : Even (m + m) := ⟨m, rfl⟩
      have hdiv : (m + m) / 2 = m := by omega
      have hexp1 : Complex.exp (Complex.I * ((m + m : ℤ) : ℂ) * ((θ / 2 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
        congr 1; push_cast; ring
      have hexp2 : Complex.exp (Complex.I * ((m + m : ℤ) : ℂ) * ((θ / 2 + Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
        rw [show Complex.I * ((m + m : ℤ) : ℂ) * ((θ / 2 + Real.pi : ℝ) : ℂ) =
            Complex.I * (m : ℂ) * (θ : ℂ) + (m : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only [heven, ↓reduceIte, hdiv, hexp1, hexp2, ← add_smul, smul_smul]
      congr 1; ring
    · have hnot : ¬ Even (2 * m + 1) := Int.not_even_iff_odd.mpr ⟨m, rfl⟩
      have hexp : Complex.exp (Complex.I * ((2 * m + 1 : ℤ) : ℂ) * ((θ / 2 + Real.pi : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * ((2 * m + 1 : ℤ) : ℂ) * ((θ / 2 : ℝ) : ℂ)) := by
        rw [show Complex.I * ((2 * m + 1 : ℤ) : ℂ) * ((θ / 2 + Real.pi : ℝ) : ℂ) =
            Complex.I * ((2 * m + 1 : ℤ) : ℂ) * ((θ / 2 : ℝ) : ℂ) +
              (m : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_pi_mul_I, mul_neg, mul_one]
      simp only [hnot, ↓reduceIte, hexp, neg_smul, add_neg_cancel, smul_zero]
  rw [Finset.sum_congr rfl hpair]
  symm
  have hite : ∀ m : ℤ,
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) • (if 2 * m ∈ S then c (2 * m) else 0) =
      if 2 * m ∈ S then Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) • c (2 * m) else 0 :=
    fun m ↦ by split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_filter (p := fun m ↦ 2 * m ∈ S),
    ← Finset.sum_filter (p := Even)]
  refine Finset.sum_bij (fun m _ ↦ 2 * m) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, ⟨m, by ring⟩⟩
  · intro m₁ _ m₂ _ h; omega
  · intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨m, rfl⟩
    have hkS := (Finset.mem_filter.mp hk).1
    refine ⟨m, Finset.mem_filter.mpr ⟨?_, by simpa [two_mul] using hkS⟩, by ring⟩
    exact Finset.mem_image.mpr ⟨m + m, hkS, by omega⟩
  · intro m _
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]

private lemma norm_exp_I_mul_sub_one_sq (φ : ℝ) :
    ‖Complex.exp (Complex.I * (φ : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos φ := by
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) - 1 =
      ((Real.cos φ - 1 : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
  rw [hexp, Complex.sq_norm, Complex.normSq_add_mul_I]
  linarith [Real.cos_sq_add_sin_sq φ]

private lemma norm_zpow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ k : ℤ, ‖z ^ k - 1‖ ≤ (k.natAbs : ℝ) * ‖z - 1‖ := by
  have hnat : ∀ n : ℕ, ‖z ^ n - 1‖ ≤ (n : ℝ) * ‖z - 1‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
        have hdecomp : z ^ (m + 1) - 1 = z * (z ^ m - 1) + (z - 1) := by ring
        calc ‖z ^ (m + 1) - 1‖
            ≤ ‖z * (z ^ m - 1)‖ + ‖z - 1‖ := by rw [hdecomp]; exact norm_add_le _ _
          _ = ‖z ^ m - 1‖ + ‖z - 1‖ := by rw [norm_mul, hz, one_mul]
          _ ≤ (m : ℝ) * ‖z - 1‖ + ‖z - 1‖ := by linarith
          _ = ((m + 1 : ℕ) : ℝ) * ‖z - 1‖ := by push_cast; ring
  intro k
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · rw [_root_.zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have hzn : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hne : z ^ n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzn; norm_num at hzn
    have hinv : (z ^ n)⁻¹ - 1 = -(z ^ n)⁻¹ * (z ^ n - 1) := by field_simp [hne]; ring
    rw [hinv, norm_mul, norm_neg, norm_inv, hzn, inv_one, one_mul]
    exact hnat n

/-- **Global chord-Lipschitz inequality for trigonometric polynomial symbols**: for every
`IsTrigPolySymbol f`, there exists `L ≥ 0` such that for all `θ₁ θ₂ : ℝ`,
`‖f θ₁ - f θ₂‖ ^ 2 ≤ L ^ 2 * (2 - 2 * Real.cos (θ₁ - θ₂))`. -/
theorem IsTrigPolySymbol.norm_sub_sq_le_two_sub_two_cos {d : ℕ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℂ} (hf : IsTrigPolySymbol f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ θ₁ θ₂ : ℝ,
      ‖f θ₁ - f θ₂‖ ^ 2 ≤ L ^ 2 * (2 - 2 * Real.cos (θ₁ - θ₂)) := by
  rcases hf with ⟨S, c, hfc⟩
  let L : ℝ := ∑ k ∈ S, (k.natAbs : ℝ) * ‖c k‖
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨L, hL_nn, fun θ₁ θ₂ ↦ ?_⟩
  let z : ℂ := Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ))
  have hz : ‖z‖ = 1 := by
    dsimp only [z]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I (θ₁ - θ₂)
  have hle : ‖f θ₁ - f θ₂‖ ≤ L * ‖z - 1‖ := by
    rw [hfc θ₁, hfc θ₂, ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ S, (Complex.exp (Complex.I * (k : ℂ) * (θ₁ : ℂ)) • c k -
            Complex.exp (Complex.I * (k : ℂ) * (θ₂ : ℂ)) • c k)‖
        ≤ ∑ k ∈ S, ‖Complex.exp (Complex.I * (k : ℂ) * (θ₁ : ℂ)) • c k -
            Complex.exp (Complex.I * (k : ℂ) * (θ₂ : ℂ)) • c k‖ := norm_sum_le S _
      _ ≤ ∑ k ∈ S, ((k.natAbs : ℝ) * ‖c k‖) * ‖z - 1‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← sub_smul, norm_smul]
          have hexp_diff : Complex.exp (Complex.I * (k : ℂ) * (θ₁ : ℂ)) -
              Complex.exp (Complex.I * (k : ℂ) * (θ₂ : ℂ)) =
              Complex.exp (Complex.I * (k : ℂ) * (θ₂ : ℂ)) * (z ^ k - 1) := by
            have hzk : z ^ k = Complex.exp (Complex.I * (k : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ)) := by
              dsimp only [z]; rw [← Complex.exp_int_mul]; congr 1; ring
            rw [hzk, mul_sub, mul_one, ← Complex.exp_add]
            congr 2; push_cast; ring
          have hnorm1 : ‖Complex.exp (Complex.I * (k : ℂ) * (θ₂ : ℂ))‖ = 1 := by
            rw [show Complex.I * (k : ℂ) * (θ₂ : ℂ) = ((k * θ₂ : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hexp_diff, norm_mul, hnorm1, one_mul]
          have hstep := mul_le_mul_of_nonneg_right (norm_zpow_sub_one_le hz k) (norm_nonneg (c k))
          linarith
      _ = L * ‖z - 1‖ := by rw [← Finset.sum_mul]
  calc ‖f θ₁ - f θ₂‖ ^ 2 ≤ (L * ‖z - 1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = L ^ 2 * ‖z - 1‖ ^ 2 := by ring
    _ = L ^ 2 * (2 - 2 * Real.cos (θ₁ - θ₂)) := by rw [norm_exp_I_mul_sub_one_sq]

/-- Global Euclidean Lipschitz continuity of any trigonometric polynomial symbol. -/
theorem IsTrigPolySymbol.lipschitz {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hf : IsTrigPolySymbol f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ θ₁ θ₂ : ℝ, ‖f θ₁ - f θ₂‖ ≤ L * |θ₁ - θ₂| := by
  rcases hf.norm_sub_sq_le_two_sub_two_cos with ⟨L, hL, hsq⟩
  refine ⟨L, hL, fun θ₁ θ₂ ↦ ?_⟩
  have hcos : 2 - 2 * Real.cos (θ₁ - θ₂) ≤ (θ₁ - θ₂) ^ 2 := by
    have hhalf : 2 - 2 * Real.cos (θ₁ - θ₂) = 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at h
      linarith [Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)]
    have hsin : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| :=
      Real.abs_sin_le_abs
    have hsin_sq : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
      rw [← sq_abs, ← sq_abs ((θ₁ - θ₂) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  have hprod : ‖f θ₁ - f θ₂‖ ^ 2 ≤ (L * |θ₁ - θ₂|) ^ 2 := by
    calc ‖f θ₁ - f θ₂‖ ^ 2 ≤ L ^ 2 * (2 - 2 * Real.cos (θ₁ - θ₂)) := hsq θ₁ θ₂
      _ ≤ L ^ 2 * (θ₁ - θ₂) ^ 2 := mul_le_mul_of_nonneg_left hcos (sq_nonneg L)
      _ = (L * |θ₁ - θ₂|) ^ 2 := by rw [mul_pow, sq_abs]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hprod

end TrigPolySymbols

/-! ### 2. Extremal Hermitian Eigenvalues, Single-Zero Symbols, and Conditions `(i)`–`(iii)` -/

section SymbolConditions

/-- Minimal real eigenvalue of `A : Matrix (Fin d) (Fin d) ℂ` when `A` is Hermitian (and `0`
otherwise). -/
noncomputable def minHermitianEigenvalue {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  @dite ℝ A.IsHermitian (Classical.propDecidable _)
    (fun hA ↦ Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues) (fun _ ↦ 0)

/-- Maximal real eigenvalue of `A : Matrix (Fin d) (Fin d) ℂ` when `A` is Hermitian (and `0`
otherwise). -/
noncomputable def maxHermitianEigenvalue {d : ℕ} [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  @dite ℝ A.IsHermitian (Classical.propDecidable _)
    (fun hA ↦ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues) (fun _ ↦ 0)

/-- Formula for `minHermitianEigenvalue` on Hermitian matrices. -/
theorem minHermitianEigenvalue_of_isHermitian {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    minHermitianEigenvalue A = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues := by
  unfold minHermitianEigenvalue
  simp only [hA, ↓reduceDIte]

/-- Formula for `maxHermitianEigenvalue` on Hermitian matrices. -/
theorem maxHermitianEigenvalue_of_isHermitian {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    maxHermitianEigenvalue A = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
  unfold maxHermitianEigenvalue
  simp only [hA, ↓reduceDIte]

/-- `minHermitianEigenvalue A ≤ hA.eigenvalues i` for every index `i : Fin d`. -/
theorem minHermitianEigenvalue_le_eigenvalues {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (i : Fin d) :
    minHermitianEigenvalue A ≤ hA.eigenvalues i := by
  rw [minHermitianEigenvalue_of_isHermitian hA]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- `hA.eigenvalues i ≤ maxHermitianEigenvalue A` for every index `i : Fin d`. -/
theorem eigenvalues_le_maxHermitianEigenvalue {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (i : Fin d) :
    hA.eigenvalues i ≤ maxHermitianEigenvalue A := by
  rw [maxHermitianEigenvalue_of_isHermitian hA]
  exact Finset.le_sup' _ (Finset.mem_univ i)

/-- Attainment of `minHermitianEigenvalue A` on a unit eigenvector. -/
theorem exists_unit_eigenvector_minHermitianEigenvalue {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ∃ v : Fin d → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧
      A *ᵥ v = (minHermitianEigenvalue A : ℂ) • v ∧
      RCLike.re (star v ⬝ᵥ (A *ᵥ v)) = minHermitianEigenvalue A := by
  rw [minHermitianEigenvalue_of_isHermitian hA]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  refine ⟨(hA.eigenvectorBasis i).ofLp, ?_, ?_, ?_⟩
  · rw [WithLp.toLp_ofLp]; exact hA.eigenvectorBasis.orthonormal.1 i
  · rw [hi]; exact hA.mulVec_eigenvectorBasis i
  · rw [hi, ← hA.eigenvalues_eq i]

/-- Attainment of `maxHermitianEigenvalue A` on a unit eigenvector. -/
theorem exists_unit_eigenvector_maxHermitianEigenvalue {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ∃ v : Fin d → ℂ, ‖WithLp.toLp 2 v‖ = 1 ∧
      A *ᵥ v = (maxHermitianEigenvalue A : ℂ) • v ∧
      RCLike.re (star v ⬝ᵥ (A *ᵥ v)) = maxHermitianEigenvalue A := by
  rw [maxHermitianEigenvalue_of_isHermitian hA]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  refine ⟨(hA.eigenvectorBasis i).ofLp, ?_, ?_, ?_⟩
  · rw [WithLp.toLp_ofLp]; exact hA.eigenvectorBasis.orthonormal.1 i
  · rw [hi]; exact hA.mulVec_eigenvectorBasis i
  · rw [hi, ← hA.eigenvalues_eq i]

private lemma hermitian_quad_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (x : Fin d → ℂ) :
    let B := hA.eigenvectorBasis
    let xLp : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
    ‖xLp‖ ^ 2 = ∑ i : Fin d, ‖B.repr xLp i‖ ^ 2 ∧
      RCLike.re (star x ⬝ᵥ (A *ᵥ x)) = ∑ i : Fin d, hA.eigenvalues i * ‖B.repr xLp i‖ ^ 2 := by
  intro B xLp
  have hnorm : ‖xLp‖ ^ 2 = ∑ i : Fin d, ‖B.repr xLp i‖ ^ 2 := by
    rw [← B.repr.norm_map xLp, EuclideanSpace.norm_sq_eq]
  have hrepr : ∀ i : Fin d, B.repr (WithLp.toLp 2 (A *ᵥ x)) i =
      (hA.eigenvalues i : ℂ) * B.repr xLp i := fun i ↦ by
    rw [B.repr_apply_apply, B.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, xLp]
    have hcomm : (A *ᵥ x) ⬝ᵥ star (B i).ofLp = x ⬝ᵥ star (Aᴴ *ᵥ (B i).ofLp) := by
      rw [dotProduct_comm, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec,
        dotProduct_comm]
    rw [hcomm, hA.eq, hA.mulVec_eigenvectorBasis i]
    change x ⬝ᵥ star (hA.eigenvalues i • (B i).ofLp) = _
    rw [star_smul, star_trivial, dotProduct_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_eq_mul]
    rfl
  refine ⟨hnorm, ?_⟩
  have hinner : star x ⬝ᵥ (A *ᵥ x) = ⟪xLp, WithLp.toLp 2 (A *ᵥ x)⟫_ℂ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, xLp]; exact dotProduct_comm _ _
  rw [hinner, ← B.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, hrepr, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

/-- Lower Rayleigh quotient inequality `minHermitianEigenvalue A * ‖x‖₂² ≤ Re (xᴴ A x)`. -/
theorem minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (x : Fin d → ℂ) :
    minHermitianEigenvalue A * ‖WithLp.toLp 2 x‖ ^ 2 ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := by
  obtain ⟨hnorm, hquad⟩ := hermitian_quad_eq_sum_eigenvalues hA x
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (minHermitianEigenvalue_le_eigenvalues hA i) (sq_nonneg _)

/-- Upper Rayleigh quotient inequality `Re (xᴴ A x) ≤ maxHermitianEigenvalue A * ‖x‖₂²`. -/
theorem re_dotProduct_le_maxHermitianEigenvalue_mul_norm_sq {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (x : Fin d → ℂ) :
    RCLike.re (star x ⬝ᵥ (A *ᵥ x)) ≤ maxHermitianEigenvalue A * ‖WithLp.toLp 2 x‖ ^ 2 := by
  obtain ⟨hnorm, hquad⟩ := hermitian_quad_eq_sum_eigenvalues hA x
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_maxHermitianEigenvalue hA i) (sq_nonneg _)

/-- Strict positivity of `minHermitianEigenvalue A` when `A` is positive definite. -/
theorem minHermitianEigenvalue_pos {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) : 0 < minHermitianEigenvalue A := by
  rw [minHermitianEigenvalue_of_isHermitian hA.isHermitian, Finset.lt_inf'_iff]
  intro i _; exact hA.eigenvalues_pos i

/-- Nonnegativity of `minHermitianEigenvalue A` when `A` is positive semidefinite. -/
theorem minHermitianEigenvalue_nonneg {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : 0 ≤ minHermitianEigenvalue A := by
  rw [minHermitianEigenvalue_of_isHermitian hA.isHermitian, Finset.le_inf'_iff]
  intro i _; exact hA.eigenvalues_nonneg i

/-- For positive semidefinite `A`, `maxHermitianEigenvalue A = ‖A‖`. -/
theorem maxHermitianEigenvalue_eq_norm_of_posSemidef {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) :
    maxHermitianEigenvalue A = ‖A‖ := by
  rw [maxHermitianEigenvalue_of_isHermitian hA.isHermitian,
    hA.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro i _
    exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm hA.isHermitian.eigenvalues i)
  · have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues :=
      (hA.eigenvalues_nonneg 0).trans (Finset.le_sup' _ (Finset.mem_univ 0))
    refine (pi_norm_le_iff_of_nonneg hsup_nn).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
    exact Finset.le_sup' _ (Finset.mem_univ i)

/-- Continuity of `θ ↦ minHermitianEigenvalue (f θ)` for a continuous Hermitian family `f`. -/
theorem continuous_minHermitianEigenvalue {Q : Type*} [TopologicalSpace Q] {d : ℕ} [NeZero d]
    {f : Q → Matrix (Fin d) (Fin d) ℂ} (hf : Continuous f) (hH : ∀ θ, (f θ).IsHermitian) :
    Continuous fun θ ↦ minHermitianEigenvalue (f θ) := by
  have hne0 : (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).Nonempty := by
    rw [Fintype.card_fin]; exact Finset.univ_nonempty
  have heq : (fun θ ↦ minHermitianEigenvalue (f θ)) =
      fun θ ↦ Finset.univ.inf' hne0 (hH θ).eigenvalues₀ := by
    funext θ; rw [minHermitianEigenvalue_of_isHermitian (hH θ)]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    have hdef : (hH θ).eigenvalues = fun i ↦ (hH θ).eigenvalues₀ (e.symm i) := rfl
    rw [hdef]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro j _
      obtain ⟨i, rfl⟩ := e.symm.surjective j
      exact Finset.inf'_le _ (Finset.mem_univ i)
    · rw [Finset.le_inf'_iff]; intro i _
      exact Finset.inf'_le _ (Finset.mem_univ _)
  rw [heq]
  exact Continuous.finset_inf'_apply _ fun j _ ↦
    (continuous_apply j).comp (continuous_hermitian_eigenvalues₀ hf hH)

/-- Continuity of `θ ↦ maxHermitianEigenvalue (f θ)` for a continuous Hermitian family `f`. -/
theorem continuous_maxHermitianEigenvalue {Q : Type*} [TopologicalSpace Q] {d : ℕ} [NeZero d]
    {f : Q → Matrix (Fin d) (Fin d) ℂ} (hf : Continuous f) (hH : ∀ θ, (f θ).IsHermitian) :
    Continuous fun θ ↦ maxHermitianEigenvalue (f θ) := by
  have hne0 : (Finset.univ : Finset (Fin (Fintype.card (Fin d)))).Nonempty := by
    rw [Fintype.card_fin]; exact Finset.univ_nonempty
  have heq : (fun θ ↦ maxHermitianEigenvalue (f θ)) =
      fun θ ↦ Finset.univ.sup' hne0 (hH θ).eigenvalues₀ := by
    funext θ; rw [maxHermitianEigenvalue_of_isHermitian (hH θ)]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    have hdef : (hH θ).eigenvalues = fun i ↦ (hH θ).eigenvalues₀ (e.symm i) := rfl
    rw [hdef]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _
      exact Finset.le_sup' (hH θ).eigenvalues₀ (Finset.mem_univ (e.symm i))
    · rw [Finset.sup'_le_iff]; intro j _
      obtain ⟨i, rfl⟩ := e.symm.surjective j
      exact Finset.le_sup' (fun k ↦ (hH θ).eigenvalues₀ (e.symm k)) (Finset.mem_univ i)
  rw [heq]
  exact Continuous.finset_sup'_apply hne0 fun j _ ↦
    (continuous_apply j).comp (continuous_hermitian_eigenvalues₀ hf hH)

/-- **Single-zero symbol condition `\eqref{eqn:condition_on_f}`**: `f` is a $2\pi$-periodic,
continuous, pointwise positive-semidefinite symbol with unit nullvector `q₀` at `θ₀`, simple
one-dimensional kernel at `θ₀`, and strict positive definiteness at all `θ ∉ θ₀ + 2πℤ`. -/
def SatisfiesSingleZeroSymbol {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ₀ : ℝ)
    (q₀ : Fin d → ℂ) : Prop :=
  Function.Periodic f (2 * Real.pi) ∧
  Continuous f ∧
  (∀ θ : ℝ, (f θ).PosSemidef) ∧
  ‖WithLp.toLp 2 q₀‖ = 1 ∧
  f θ₀ *ᵥ q₀ = 0 ∧
  (∀ v : Fin d → ℂ, f θ₀ *ᵥ v = 0 → ∃ c : ℂ, v = c • q₀) ∧
  (∀ θ : ℝ, (∀ m : ℤ, θ ≠ θ₀ + (m : ℝ) * (2 * Real.pi)) → (f θ).PosDef)

/-- Definitional unfolding of `SatisfiesSingleZeroSymbol`. -/
theorem satisfiesSingleZeroSymbol_def {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ₀ : ℝ)
    (q₀ : Fin d → ℂ) :
    SatisfiesSingleZeroSymbol f θ₀ q₀ =
      (Function.Periodic f (2 * Real.pi) ∧ Continuous f ∧ (∀ θ : ℝ, (f θ).PosSemidef) ∧
        ‖WithLp.toLp 2 q₀‖ = 1 ∧ f θ₀ *ᵥ q₀ = 0 ∧
        (∀ v : Fin d → ℂ, f θ₀ *ᵥ v = 0 → ∃ c : ℂ, v = c • q₀) ∧
        (∀ θ : ℝ, (∀ m : ℤ, θ ≠ θ₀ + (m : ℝ) * (2 * Real.pi)) → (f θ).PosDef)) := by
  rfl

/-- Characterization of `SatisfiesSingleZeroSymbol`. -/
@[simp] theorem satisfiesSingleZeroSymbol_iff {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ₀ : ℝ)
    (q₀ : Fin d → ℂ) :
    SatisfiesSingleZeroSymbol f θ₀ q₀ ↔
      Function.Periodic f (2 * Real.pi) ∧ Continuous f ∧ (∀ θ : ℝ, (f θ).PosSemidef) ∧
        ‖WithLp.toLp 2 q₀‖ = 1 ∧ f θ₀ *ᵥ q₀ = 0 ∧
        (∀ v : Fin d → ℂ, f θ₀ *ᵥ v = 0 → ∃ c : ℂ, v = c • q₀) ∧
        (∀ θ : ℝ, (∀ m : ℤ, θ ≠ θ₀ + (m : ℝ) * (2 * Real.pi)) → (f θ).PosDef) := Iff.rfl

/-- Any symbol satisfying `SatisfiesSingleZeroSymbol f θ₀ q₀` has positive block size `0 < d`. -/
theorem SatisfiesSingleZeroSymbol.pos_dim {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {θ₀ : ℝ} {q₀ : Fin d → ℂ} (hf : SatisfiesSingleZeroSymbol f θ₀ q₀) : 0 < d := by
  by_contra hd; push Not at hd
  have hd0 : d = 0 := Nat.le_zero.mp hd
  subst hd0
  have h1 := hf.2.2.2.1
  rw [Subsingleton.elim (WithLp.toLp 2 q₀) 0, norm_zero] at h1
  norm_num at h1

/-- **Remark 4.2 (lines 775–779)**: for `f` satisfying `\eqref{eqn:condition_on_f}` at `θ₀` and
`n ≥ 1`, `blockCirculant n f` is strictly positive definite if and only if no Fourier grid point
$\theta_i^{(n)}$ coincides with $\theta_0 \pmod{2\pi}$. -/
theorem posDef_blockCirculant_iff_grid_avoid {n d : ℕ} [NeZero n]
    {f : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (hf : SatisfiesSingleZeroSymbol f θ₀ q₀) :
    (blockCirculant n f).PosDef ↔
      ∀ (i : Fin n) (m : ℤ), fourierGridPoint n i ≠ θ₀ + (m : ℝ) * (2 * Real.pi) := by
  rw [posDef_blockCirculant_iff]
  refine ⟨fun hpd i m hgrid ↦ ?_, fun havoid i ↦ hf.2.2.2.2.2.2 _ (havoid i)⟩
  have hper : f (fourierGridPoint n i) = f θ₀ := by
    rw [hgrid]; exact hf.1.int_mul m θ₀
  have hpd0 : (f θ₀).PosDef := hper ▸ hpd i
  have hq_ne : q₀ ≠ 0 := fun h0 ↦ by
    have h1 := hf.2.2.2.1; rw [h0, WithLp.toLp_zero, norm_zero] at h1; norm_num at h1
  have hpos := hpd0.re_dotProduct_pos hq_ne
  rw [hf.2.2.2.2.1, dotProduct_zero, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Projector Gram matrix $\mathbf{p}(\theta)^H \mathbf{p}(\theta) +
\mathbf{p}(\theta + \pi)^H \mathbf{p}(\theta + \pi)$ in condition `(i)`. -/
noncomputable def symbolGram {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (p θ)ᴴ * p θ + (p (θ + Real.pi))ᴴ * p (θ + Real.pi)

/-- Unfolded definition of `symbolGram`. -/
theorem symbolGram_def {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    symbolGram p θ = (p θ)ᴴ * p θ + (p (θ + Real.pi))ᴴ * p (θ + Real.pi) := by
  rfl

/-- `symbolGram p` is Hermitian at every `θ`. -/
theorem isHermitian_symbolGram {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    (symbolGram p θ).IsHermitian :=
  (posSemidef_conjTranspose_mul_self (p θ)).isHermitian.add
    (posSemidef_conjTranspose_mul_self (p (θ + Real.pi))).isHermitian

/-- `symbolGram p` is positive semidefinite at every `θ`. -/
theorem posSemidef_symbolGram {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    (symbolGram p θ).PosSemidef :=
  (posSemidef_conjTranspose_mul_self (p θ)).add
    (posSemidef_conjTranspose_mul_self (p (θ + Real.pi)))

/-- Half-period invariance `symbolGram p (θ + π) = symbolGram p θ` when `p` is $2\pi$-periodic. -/
theorem symbolGram_add_pi {d : ℕ} {p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hp : Function.Periodic p (2 * Real.pi)) (θ : ℝ) :
    symbolGram p (θ + Real.pi) = symbolGram p θ := by
  rw [symbolGram_def, symbolGram_def, show θ + Real.pi + Real.pi = θ + 2 * Real.pi by ring,
    hp θ, add_comm]

/-- **Projector Condition `(i)` (line 476)**: $\mathbf{p}(\theta)^H \mathbf{p}(\theta) +
\mathbf{p}(\theta + \pi)^H \mathbf{p}(\theta + \pi) > 0$ for all $\theta \in \mathbb{R}$. -/
def SatisfiesSymbolConditionI {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ θ : ℝ, (symbolGram p θ).PosDef

/-- Characterization of `SatisfiesSymbolConditionI`. -/
@[simp] theorem satisfiesSymbolConditionI_iff {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) :
    SatisfiesSymbolConditionI p ↔ ∀ θ : ℝ, (symbolGram p θ).PosDef := Iff.rfl

/-- Under `SatisfiesSymbolConditionI p`, `circulantProjector k p` has injective `mulVec` for every
`k ≥ 1`. -/
theorem SatisfiesSymbolConditionI.injective_circulantProjector {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} (hp : SatisfiesSymbolConditionI p) (k : ℕ) [NeZero k] :
    Function.Injective (circulantProjector k p).mulVec :=
  (injective_circulantProjector_mulVec_iff k p).mpr fun _ ↦ hp _

/-- Projector symbol $\mathbf{s}(\theta) = \mathbf{p}(\theta)
\big(\mathbf{p}(\theta)^H \mathbf{p}(\theta) +
\mathbf{p}(\theta + \pi)^H \mathbf{p}(\theta + \pi)\big)^{-1} \mathbf{p}(\theta)^H$
from `\eqref{eqn:def_s}`. -/
noncomputable def symbolProjector {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  p θ * (symbolGram p θ)⁻¹ * (p θ)ᴴ

/-- Unfolded definition of `symbolProjector`. -/
theorem symbolProjector_def {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    symbolProjector p θ = p θ * (symbolGram p θ)⁻¹ * (p θ)ᴴ := by
  rfl

/-- `symbolProjector p θ` is Hermitian whenever `symbolGram p θ` is Hermitian (hence for all
`θ`). -/
theorem isHermitian_symbolProjector {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    (symbolProjector p θ).IsHermitian := by
  rw [IsHermitian, symbolProjector_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, (isHermitian_symbolGram p θ).eq,
    Matrix.mul_assoc]

/-- Under Condition `(i)`, `symbolProjector p θ` is positive semidefinite for all `θ`. -/
theorem posSemidef_symbolProjector {d : ℕ} {p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hp : SatisfiesSymbolConditionI p) (θ : ℝ) :
    (symbolProjector p θ).PosSemidef := by
  have hinv : ((symbolGram p θ)⁻¹).PosSemidef := (hp θ).inv.posSemidef
  simpa only [symbolProjector_def, conjTranspose_conjTranspose, Matrix.mul_assoc] using
    hinv.conjTranspose_mul_mul_same (p θ)ᴴ

/-- Continuity of `symbolProjector p` when `p` is continuous and satisfies Condition `(i)`. -/
theorem continuous_symbolProjector {d : ℕ} {p : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hp_cont : Continuous p) (hp : SatisfiesSymbolConditionI p) :
    Continuous (symbolProjector p) := by
  have hgram_cont : Continuous (symbolGram p) :=
    (hp_cont.matrix_conjTranspose.matrix_mul hp_cont).add
      ((hp_cont.comp (continuous_id.add continuous_const)).matrix_conjTranspose.matrix_mul
        (hp_cont.comp (continuous_id.add continuous_const)))
  have hinv_cont : Continuous fun θ ↦ (symbolGram p θ)⁻¹ := by
    rw [continuous_iff_continuousAt]; intro θ
    have hdet : (symbolGram p θ).det ≠ 0 :=
      (isUnit_iff_ne_zero.mp ((symbolGram p θ).isUnit_iff_isUnit_det.mp (hp θ).isUnit))
    exact hgram_cont.continuousAt.matrix_inv hdet
  exact (hp_cont.matrix_mul hinv_cont).matrix_mul hp_cont.matrix_conjTranspose

/-- **Projector Condition `(ii)` (line 485)**: $\mathbf{s}(\theta_0) q_0 = q_0$. -/
def SatisfiesSymbolConditionII {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ₀ : ℝ)
    (q₀ : Fin d → ℂ) : Prop :=
  symbolProjector p θ₀ *ᵥ q₀ = q₀

/-- Characterization of `SatisfiesSymbolConditionII`. -/
@[simp] theorem satisfiesSymbolConditionII_iff {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ₀ : ℝ)
    (q₀ : Fin d → ℂ) :
    SatisfiesSymbolConditionII p θ₀ q₀ ↔ symbolProjector p θ₀ *ᵥ q₀ = q₀ := Iff.rfl

/-- Any real eigenvalue `μ` of a Hermitian matrix `A` attained on a unit vector `w` satisfies
`μ ≤ maxHermitianEigenvalue A`. -/
theorem eigenvalue_le_maxHermitianEigenvalue_of_mulVec {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) {w : Fin d → ℂ} {μ : ℝ}
    (hw : ‖WithLp.toLp 2 w‖ = 1) (heig : A *ᵥ w = (μ : ℂ) • w) :
    μ ≤ maxHermitianEigenvalue A := by
  have hray := re_dotProduct_le_maxHermitianEigenvalue_mul_norm_sq hA w
  rw [hw, one_pow, mul_one, heig, dotProduct_smul, smul_eq_mul] at hray
  have hw_self : RCLike.re (star w ⬝ᵥ w) = 1 := by
    have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) w
    rw [hermitianNormSq_def, one_mulVec, hw, one_pow] at h1
    exact h1
  have hmul : RCLike.re ((μ : ℂ) * (star w ⬝ᵥ w)) = μ := by
    change (((μ : ℂ) * (star w ⬝ᵥ w)).re) = μ
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change μ * RCLike.re (star w ⬝ᵥ w) = μ
    rw [hw_self, mul_one]
  rwa [hmul] at hray

/-- **Projector Condition `(iii)` (`file.tex` line 489, lines 699–775)**: existence of a
unit-eigenvector branch `(w, μ)` of `symbolProjector p θ` converging to the nullvector `q₀` of
`f θ₀` (`w θ → q₀` as `θ → θ₀`, with `symbolProjector p θ *ᵥ w θ = (μ θ : ℂ) • w θ` near `θ₀`)
whose associated eigenvalue satisfies
$\lim_{\theta \to \theta_0} \lambda_{\min}(\mathbf{f}(\theta))^{-1} (1 - \mu(\theta)) = c$. -/
def SatisfiesSymbolConditionIII {d : ℕ} [NeZero d] (f p : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (θ₀ : ℝ) (q₀ : Fin d → ℂ) : Prop :=
  ∃ (w : ℝ → Fin d → ℂ) (μ : ℝ → ℝ) (c : ℝ),
    (∀ᶠ θ in 𝓝 θ₀, ‖WithLp.toLp 2 (w θ)‖ = 1 ∧
      symbolProjector p θ *ᵥ w θ = (μ θ : ℂ) • w θ) ∧
    Tendsto w (𝓝 θ₀) (𝓝 q₀) ∧
    Tendsto (fun θ ↦ (1 - μ θ) / minHermitianEigenvalue (f θ)) (𝓝[≠] θ₀) (𝓝 c)

/-- Characterization of `SatisfiesSymbolConditionIII`. -/
theorem satisfiesSymbolConditionIII_iff {d : ℕ} [NeZero d]
    (f p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ₀ : ℝ) (q₀ : Fin d → ℂ) :
    SatisfiesSymbolConditionIII f p θ₀ q₀ ↔
      ∃ (w : ℝ → Fin d → ℂ) (μ : ℝ → ℝ) (c : ℝ),
        (∀ᶠ θ in 𝓝 θ₀, ‖WithLp.toLp 2 (w θ)‖ = 1 ∧
          symbolProjector p θ *ᵥ w θ = (μ θ : ℂ) • w θ) ∧
        Tendsto w (𝓝 θ₀) (𝓝 q₀) ∧
        Tendsto (fun θ ↦ (1 - μ θ) / minHermitianEigenvalue (f θ)) (𝓝[≠] θ₀) (𝓝 c) := Iff.rfl

end SymbolConditions

end Papers.arxiv_2101_06434
