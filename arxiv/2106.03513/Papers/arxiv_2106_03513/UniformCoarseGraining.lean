module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Dilation of
   stochastic matrices by coarse graining", arXiv:2106.03513 (v1),
   https://arxiv.org/abs/2106.03513. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03513.Defs

/-!
# Uniform Coarse Graining and Dilation of Stochastic Matrices

Formalization of uniform coarse graining of finite probability spaces, Shannon entropy decrease
under proper coarse graining, the uniform right-inverse section `Y`, coarse-grained stochastic
matrices `T = X S Y`, and the characterization of stochastic matrices admitting a dilation by
uniform coarse graining.

## Main declarations

- `Papers.arxiv_2106_03513.coarseChar`,
  `Papers.arxiv_2106_03513.blockCard`,
  `Papers.arxiv_2106_03513.IsProperCoarseGraining`: partition characteristic functions, block
  cardinalities, and proper coarse graining.
- `Papers.arxiv_2106_03513.coarseProjMatrix`,
  `Papers.arxiv_2106_03513.coarseProjMap`,
  `Papers.arxiv_2106_03513.surjective_coarseProjMap_iff`: the left-stochastic coarse-graining
  projection matrix `X` and its bundled affine simplex map.
- `Papers.arxiv_2106_03513.simplexEntropy_coarseProj_le`,
  `Papers.arxiv_2106_03513.simplexEntropy_coarseProj_eq_iff`,
  `Papers.arxiv_2106_03513.simplexEntropy_coarseProj_lt_iff`,
  `Papers.arxiv_2106_03513.simplexEntropy_coarseProj_lt_of_interior`,
  `Papers.arxiv_2106_03513.counterexample_prop_PS`: Shannon entropy monotonicity under coarse
  graining, exact equality and strict-decrease criteria, the repaired interior strict-decrease
  theorem, and the boundary counterexample to the unrestricted claim.
- `Papers.arxiv_2106_03513.uniformSectionMatrix`,
  `Papers.arxiv_2106_03513.uniformSectionMap`,
  `Papers.arxiv_2106_03513.coarseProjMatrix_mul_uniformSectionMatrix`,
  `Papers.arxiv_2106_03513.uniformSection_mul_coarseProj_idempotent`,
  `Papers.arxiv_2106_03513.coarseGrainedMatrix`,
  `Papers.arxiv_2106_03513.isLeftStochastic_coarseGrainedMatrix`,
  `Papers.arxiv_2106_03513.isFixedPoint_coarseGrained_of_mem_range`,
  `Papers.arxiv_2106_03513.rationalFixedPoint_of_isBiStochastic`: the uniform right-inverse
  section `Y`, idempotence of `Y * X`, coarse-grained matrix `T = X S Y`, and induced rational
  interior fixed points.
- `Papers.arxiv_2106_03513.IsRationalVec`,
  `Papers.arxiv_2106_03513.IsUniformCoarseGrainingDilation`,
  `Papers.arxiv_2106_03513.exists_uniformCoarseGrainingDilation_iff`,
  `Papers.arxiv_2106_03513.counterexample_theorem_T1`: necessary and sufficient characterization
  of stochastic matrices admitting a uniform coarse-graining dilation (requiring an interior
  rational fixed point) and the boundary counterexample without strict positivity.
- `Papers.arxiv_2106_03513.figGRMap`: 6-state to 3-state coarse-graining example.

## Source correspondence

In `DSM_6.tex` (`arXiv:2106.03513v1`):
- Section `\label{sec:CG}`, Eqs. `\ref{defpart}`–`\ref{charf2}`: `coarseChar`, `blockCard`,
  `sum_blockCard_eq_card`, `sum_coarseChar_block_eq`, `IsProperCoarseGraining`.
- Eqs. `\ref{mapX}`–`\ref{Xpi}`: `coarseProjMatrix`, `isLeftStochastic_coarseProjMatrix`,
  `coarseProjMap`, `coarseProjMap_apply`, `coarseProjMap_eq_map`, `surjective_coarseProjMap_iff`.
- Proposition `\label{PS}`, Eqs. `\ref{entdec}`–`\ref{dec2}`: `simplexEntropy_coarseProj_le`,
  `simplexEntropy_coarseProj_eq_iff`, `simplexEntropy_coarseProj_lt_iff`,
  `simplexEntropy_coarseProj_lt_of_interior`, `counterexample_prop_PS`.
- Figure `\label{FIGGR}`: `figGRMap`, `surjective_figGRMap`, `isProperCoarseGraining_figGRMap`,
  `blockCard_figGRMap`, `coarseProjMatrix_mul_uniformSectionMatrix_figGRMap`.
- Eqs. `\ref{defY}`–`\ref{Yp}`: `uniformSectionMatrix`, `isLeftStochastic_uniformSectionMatrix`,
  `uniformSectionMap`, `coarseProjMatrix_mul_uniformSectionMatrix`,
  `coarseProjMap_uniformSectionMap`, `uniformSectionMap_apply`,
  `uniformSection_mul_coarseProj_idempotent`, `coarseGrainedMatrix`,
  `isLeftStochastic_coarseGrainedMatrix`, `isFixedPoint_coarseGrained_of_mem_range`,
  `rationalFixedPoint_of_isBiStochastic`.
- Section `\label{sec:DCG}`, Theorem `\label{T1}`, Eqs. `\ref{XSY}`–`\ref{Snumu6}`:
  `IsRationalVec`, `IsUniformCoarseGrainingDilation`, `exists_uniformCoarseGrainingDilation_iff`,
  `counterexample_theorem_T1`.

## Formalization Notes

1. **Proposition `\label{PS}` (`DSM_6.tex`, `arXiv:2106.03513v1`, lines 272–301)**: The source
   states `H(X \pi) < H(\pi)` for all `\pi \in \Delta(d)` under proper coarse graining. This fails
   whenever `\pi` is injective on its support (for instance at Dirac point masses, and even at
   distributions whose coarse-grained image `X \pi` lies in the open interior of `\Delta(N)`).
   The sharp condition is non-injectivity of the partition map on `{ν | 0 < p.weights ν}`
   (`simplexEntropy_coarseProj_lt_iff`), which holds automatically on `interiorSimplex δ`
   (`simplexEntropy_coarseProj_lt_of_interior`); `counterexample_prop_PS` exhibits both
   counterexamples.
2. **Theorem `\label{T1}` (`DSM_6.tex`, `arXiv:2106.03513v1`, lines 411–454)**: The source claims
   every left-stochastic matrix `T` with a rational fixed point `p \in \Delta(N)` admits a
   uniform coarse-graining dilation, asserting in the proof (line 416) that `p_n = d_n / d` with
   `d_n > 0`. When `p` lies on the boundary of `\Delta(N)`, some `d_n` vanish and no dilation need
   exist. The sharp characterization requires `p \in interiorSimplex ι`
   (`exists_uniformCoarseGrainingDilation_iff`), and `counterexample_theorem_T1` disproves the
   unrestricted statement on a 2-by-2 stochastic matrix whose unique fixed point is `(1, 0)`.
-/

@[expose] public section

open Convexity Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2106_03513

/-! ### 1. Partitions and characteristic functions -/

section Partitions

variable {δ ι : Type*}

/-- Characteristic function `\chi^{(n)}_\nu` of the partition block `\pi^{-1}(\{n\})`, equal to
`1` if `\pi \nu = n` and `0` otherwise. -/
def coarseChar [DecidableEq ι] (π : δ → ι) (n : ι) (ν : δ) : ℝ :=
  if π ν = n then 1 else 0

/-- Definitional unfolding of `coarseChar`. -/
lemma coarseChar_def [DecidableEq ι] (π : δ → ι) (n : ι) (ν : δ) :
    coarseChar π n ν = if π ν = n then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `coarseChar`. -/
@[simp, grind =]
lemma coarseChar_apply [DecidableEq ι] (π : δ → ι) (n : ι) (ν : δ) :
    coarseChar π n ν = if π ν = n then 1 else 0 :=
  rfl

/-- Every value of `coarseChar` is nonnegative. -/
lemma coarseChar_nonneg [DecidableEq ι] (π : δ → ι) (n : ι) (ν : δ) :
    0 ≤ coarseChar π n ν := by
  rw [coarseChar_apply]
  split_ifs <;> norm_num

/-- Partition of unity: for every microstate `\nu`, `\sum_n \chi^{(n)}_\nu = 1`. -/
lemma sum_coarseChar_eq_one [Fintype ι] [DecidableEq ι] (π : δ → ι) (ν : δ) :
    ∑ n, coarseChar π n ν = 1 := by
  simp [coarseChar_apply]

/-- Cardinality `d_n = |\mathcal{D}_n|` of the `n`-th coarse-graining block `\pi^{-1}(\{n\})`. -/
def blockCard [Fintype δ] [DecidableEq ι] (π : δ → ι) (n : ι) : ℕ :=
  #(Finset.univ.filter fun ν ↦ π ν = n)

/-- Definitional unfolding of `blockCard`. -/
lemma blockCard_def [Fintype δ] [DecidableEq ι] (π : δ → ι) (n : ι) :
    blockCard π n = #(Finset.univ.filter fun ν ↦ π ν = n) :=
  rfl

/-- Positivity of `blockCard π n` is equivalent to nonemptiness of the fiber `\pi^{-1}(\{n\})`. -/
@[simp, grind =]
lemma blockCard_pos_iff [Fintype δ] [DecidableEq ι] (π : δ → ι) (n : ι) :
    0 < blockCard π n ↔ ∃ ν, π ν = n := by
  rw [blockCard_def, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Vanishing of `blockCard π n` is equivalent to emptiness of the fiber `\pi^{-1}(\{n\})`. -/
@[simp, grind =]
lemma blockCard_eq_zero_iff [Fintype δ] [DecidableEq ι] (π : δ → ι) (n : ι) :
    blockCard π n = 0 ↔ ∀ ν, π ν ≠ n := by
  rw [blockCard_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Sum of block cardinalities equals the total number of microstates:
`\sum_n d_n = |\mathcal{D}|`. -/
lemma sum_blockCard_eq_card [Fintype δ] [Fintype ι] [DecidableEq ι] (π : δ → ι) :
    ∑ n, blockCard π n = Fintype.card δ := by
  simpa [blockCard_def] using
    (Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      (fun ν _ ↦ Finset.mem_univ (π ν))).symm

/-- Sum of characteristic values over a block equals its cardinality:
`\sum_\nu \chi^{(n)}_\nu = d_n`. -/
lemma sum_coarseChar_block_eq [Fintype δ] [DecidableEq ι] (π : δ → ι) (n : ι) :
    ∑ ν, coarseChar π n ν = (blockCard π n : ℝ) := by
  rw [blockCard_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [coarseChar_apply]
  split_ifs <;> simp

/-- When `\pi` is surjective, every coarse-grained block is nonempty (`0 < d_n`). -/
lemma blockCard_pos_of_surjective [Fintype δ] [DecidableEq ι] {π : δ → ι}
    (hπ : Function.Surjective π) (n : ι) :
    0 < blockCard π n :=
  (blockCard_pos_iff π n).2 (hπ n)

/-- A partition map `\pi : \delta \to \iota` is a proper coarse graining if at least one block
contains more than one microstate (`\exists n, 1 < d_n`). -/
def IsProperCoarseGraining [Fintype δ] [DecidableEq ι] (π : δ → ι) : Prop :=
  ∃ n, 1 < blockCard π n

/-- Definitional unfolding of `IsProperCoarseGraining`. -/
lemma isProperCoarseGraining_def [Fintype δ] [DecidableEq ι] (π : δ → ι) :
    IsProperCoarseGraining π ↔ ∃ n, 1 < blockCard π n :=
  Iff.rfl

/-- `IsProperCoarseGraining π` holds if and only if `\pi` is not injective. -/
@[simp, grind =]
lemma isProperCoarseGraining_iff_exists_ne [Fintype δ] [DecidableEq ι] (π : δ → ι) :
    IsProperCoarseGraining π ↔ ∃ ν₁ ν₂, ν₁ ≠ ν₂ ∧ π ν₁ = π ν₂ := by
  rw [isProperCoarseGraining_def]
  simp only [blockCard_def, Finset.one_lt_card, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨n, ν₁, h₁, ν₂, h₂, hne⟩ ↦ ⟨ν₁, ν₂, hne, h₁.trans h₂.symm⟩,
    fun ⟨ν₁, ν₂, hne, heq⟩ ↦ ⟨π ν₁, ν₁, rfl, ν₂, heq.symm, hne⟩⟩

end Partitions

/-! ### 2. Coarse-graining operator `X` -/

section CoarseProjection

variable {δ ι : Type*}

/-- Coarse-graining projection matrix `X` with entries `X_{n \nu} = \chi^{(n)}_\nu`. -/
def coarseProjMatrix [DecidableEq ι] (π : δ → ι) : Matrix ι δ ℝ :=
  Matrix.of fun n ν ↦ coarseChar π n ν

/-- Definitional unfolding of `coarseProjMatrix`. -/
lemma coarseProjMatrix_def [DecidableEq ι] (π : δ → ι) :
    coarseProjMatrix π = Matrix.of fun n ν ↦ coarseChar π n ν :=
  rfl

/-- Entrywise evaluation of `coarseProjMatrix`. -/
@[simp, grind =]
lemma coarseProjMatrix_apply [DecidableEq ι] (π : δ → ι) (n : ι) (ν : δ) :
    coarseProjMatrix π n ν = coarseChar π n ν :=
  rfl

/-- The coarse-graining projection matrix `coarseProjMatrix π` is left-stochastic. -/
lemma isLeftStochastic_coarseProjMatrix [Fintype ι] [DecidableEq ι] (π : δ → ι) :
    IsLeftStochastic (coarseProjMatrix π) := by
  rw [isLeftStochastic_iff]
  exact ⟨fun n ν ↦ coarseChar_nonneg π n ν, fun ν ↦ sum_coarseChar_eq_one π ν⟩

/-- Bundled affine map `X : StdSimplex ℝ δ → StdSimplex ℝ ι` induced by `coarseProjMatrix π`. -/
noncomputable def coarseProjMap [Fintype δ] [Fintype ι] [DecidableEq ι] (π : δ → ι) :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ δ) (StdSimplex ℝ ι) :=
  toAffineMap (coarseProjMatrix π) (isLeftStochastic_coarseProjMatrix π)

/-- Definitional unfolding of `coarseProjMap`. -/
lemma coarseProjMap_def [Fintype δ] [Fintype ι] [DecidableEq ι] (π : δ → ι) :
    coarseProjMap π = toAffineMap (coarseProjMatrix π) (isLeftStochastic_coarseProjMatrix π) :=
  rfl

/-- Coordinate formula `(X p)_n = \sum_{\nu : \pi(\nu) = n} p_\nu` for `coarseProjMap`. -/
@[simp, grind =]
lemma coarseProjMap_apply [Fintype δ] [Fintype ι] [DecidableEq ι] (π : δ → ι)
    (p : StdSimplex ℝ δ) (n : ι) :
    (coarseProjMap π p).weights n = ∑ ν with π ν = n, p.weights ν := by
  rw [coarseProjMap_def, coe_toAffineMap, applyStochastic_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [coarseProjMatrix_apply, coarseChar_apply]
  split_ifs <;> simp

/-- Compatibility of `coarseProjMap` with `StdSimplex.map`. -/
lemma coarseProjMap_eq_map [Fintype δ] [Fintype ι] [DecidableEq ι] (π : δ → ι)
    (p : StdSimplex ℝ δ) :
    coarseProjMap π p = StdSimplex.map π p := by
  ext n
  rw [coarseProjMap_apply, StdSimplex.weights_map, Finsupp.mapDomain,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ν _ ↦ by simp [Finsupp.single_apply]

/-- `coarseProjMap π` is surjective onto `StdSimplex ℝ ι` if and only if `\pi : \delta \to \iota`
is surjective. -/
theorem surjective_coarseProjMap_iff [Fintype δ] [Fintype ι] [DecidableEq ι] (π : δ → ι) :
    Function.Surjective (coarseProjMap π) ↔ Function.Surjective π := by
  refine ⟨fun hsurj n ↦ ?_, fun hπ q ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hsurj (StdSimplex.single n)
    have h1 : (coarseProjMap π p).weights n = 1 := by simp [hp]
    rw [coarseProjMap_apply] at h1
    by_contra hnone
    push Not at hnone
    have hempty : (Finset.univ.filter fun ν : δ ↦ π ν = n) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun ν _ ↦ hnone ν
    rw [hempty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  · have hmem : q ∈ Set.range (StdSimplex.map (R := ℝ) π) :=
      (StdSimplex.mem_range_map_iff π q).2 fun n hn ↦ False.elim (hn (hπ n))
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, (coarseProjMap_eq_map π p).trans hp⟩

end CoarseProjection

/-! ### 3. Shannon entropy under coarse graining and Erratum 1 -/

section EntropyUnderCoarseGraining

variable {δ ι : Type*}

private lemma simplexToPMF_coarseProjMap [Fintype δ] [Fintype ι] [DecidableEq ι]
    (π : δ → ι) (p : StdSimplex ℝ δ) :
    simplexToPMF (coarseProjMap π p) = (simplexToPMF p).map π := by
  ext n
  rw [simplexToPMF_apply, coarseProjMap_apply,
    ENNReal.ofReal_sum_of_nonneg (fun ν _ ↦ p.weights_nonneg ν),
    PMF.map_apply, tsum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases h : π ν = n
  · subst h; simp [simplexToPMF_apply]
  · simp [h, Ne.symm h]

/-- Coarse graining never increases Shannon entropy: `H(X p) \le H(p)`. -/
theorem simplexEntropy_coarseProj_le [Fintype δ] [Fintype ι] [DecidableEq ι]
    (π : δ → ι) (p : StdSimplex ℝ δ) :
    simplexEntropy (coarseProjMap π p) ≤ simplexEntropy p := by
  rw [simplexEntropy_def, simplexEntropy_def, simplexToPMF_coarseProjMap]
  exact InformationTheory.pmfShannonEntropyReal_map_le (simplexToPMF p) π

/-- Shannon entropy is preserved by coarse graining (`H(X p) = H(p)`) if and only if `\pi` is
injective on the support `{\nu \mid 0 < p_\nu}`. -/
theorem simplexEntropy_coarseProj_eq_iff [Fintype δ] [Fintype ι] [DecidableEq ι]
    (π : δ → ι) (p : StdSimplex ℝ δ) :
    simplexEntropy (coarseProjMap π p) = simplexEntropy p ↔
      Set.InjOn π {ν | 0 < p.weights ν} := by
  rw [simplexEntropy_def, simplexEntropy_def, simplexToPMF_coarseProjMap,
    InformationTheory.pmfShannonEntropyReal_map_eq_iff]
  have hsupp : (simplexToPMF p).support = {ν | 0 < p.weights ν} := by
    ext ν
    rw [PMF.mem_support_iff, simplexToPMF_apply, Set.mem_ofPred_eq, ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
  rw [hsupp]

/-- Exact necessary and sufficient condition for strict Shannon entropy decrease under coarse
graining: `H(X p) < H(p)` if and only if some coarse-grained block contains two distinct
microstates `\nu_1 \ne \nu_2` with strictly positive probabilities. -/
theorem simplexEntropy_coarseProj_lt_iff [Fintype δ] [Fintype ι] [DecidableEq ι]
    (π : δ → ι) (p : StdSimplex ℝ δ) :
    simplexEntropy (coarseProjMap π p) < simplexEntropy p ↔
      ∃ n ν₁ ν₂, ν₁ ≠ ν₂ ∧ π ν₁ = n ∧ π ν₂ = n ∧ 0 < p.weights ν₁ ∧ 0 < p.weights ν₂ := by
  rw [lt_iff_le_and_ne, and_iff_right (simplexEntropy_coarseProj_le π p), ne_eq,
    simplexEntropy_coarseProj_eq_iff]
  simp only [Set.InjOn, Set.mem_ofPred_eq, not_forall, exists_prop]
  refine ⟨fun ⟨ν₁, h₁, ν₂, h₂, heq, hne⟩ ↦ ⟨π ν₁, ν₁, ν₂, hne, rfl, heq.symm, h₁, h₂⟩,
    fun ⟨_, ν₁, ν₂, hne, hπ₁, hπ₂, h₁, h₂⟩ ↦ ⟨ν₁, h₁, ν₂, h₂, hπ₁.trans hπ₂.symm, hne⟩⟩

/-- Repaired Proposition 1: for any distribution `p` in the open interior `interiorSimplex δ`
(`p_\nu > 0` for all `\nu`), every proper coarse graining strictly decreases Shannon entropy. -/
theorem simplexEntropy_coarseProj_lt_of_interior [Fintype δ] [Fintype ι] [DecidableEq ι]
    {π : δ → ι} (hπ : IsProperCoarseGraining π) {p : StdSimplex ℝ δ}
    (hp : p ∈ interiorSimplex δ) :
    simplexEntropy (coarseProjMap π p) < simplexEntropy p := by
  rw [simplexEntropy_coarseProj_lt_iff]
  obtain ⟨ν₁, ν₂, hne, heq⟩ := (isProperCoarseGraining_iff_exists_ne π).1 hπ
  exact ⟨π ν₁, ν₁, ν₂, hne, rfl, heq.symm, hp ν₁, hp ν₂⟩

/-- Erratum 1 disproof: proper coarse graining need not strictly decrease Shannon entropy on all of
`StdSimplex ℝ δ`, even when the coarse-grained distribution lies in `interiorSimplex ι`. For the
map `Fin 3 → Fin 2` sending `0, 1 ↦ 0` and `2 ↦ 1`, both the Dirac point mass `p₁ = single 0` and
the distribution `p₂ = (1/2, 0, 1/2)` (whose image `(1/2, 1/2)` lies in `interiorSimplex (Fin 2)`)
satisfy `H(X p) = H(p)`. -/
theorem counterexample_prop_PS :
    ∃ (π : Fin 3 → Fin 2) (p₁ p₂ : StdSimplex ℝ (Fin 3)),
      IsProperCoarseGraining π ∧
      (∃ ν : Fin 3, p₁ = StdSimplex.single ν) ∧
      coarseProjMap π p₂ ∈ interiorSimplex (Fin 2) ∧
      simplexEntropy (coarseProjMap π p₁) = simplexEntropy p₁ ∧
      simplexEntropy (coarseProjMap π p₂) = simplexEntropy p₂ := by
  let π : Fin 3 → Fin 2 := fun i ↦ if i = 2 then 1 else 0
  let p₁ : StdSimplex ℝ (Fin 3) := StdSimplex.single 0
  have hhalf_nn : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  have hhalf_sum : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  let p₂ : StdSimplex ℝ (Fin 3) := StdSimplex.duple 0 2 hhalf_nn hhalf_nn hhalf_sum
  refine ⟨π, p₁, p₂, ?_, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · exact (isProperCoarseGraining_iff_exists_ne π).2 ⟨0, 1, by decide, by decide⟩
  · intro i
    have himg :
        coarseProjMap π p₂ = StdSimplex.duple (0 : Fin 2) 1 hhalf_nn hhalf_nn hhalf_sum := by
      rw [coarseProjMap_eq_map, StdSimplex.map_duple]
      rfl
    rw [himg]
    fin_cases i <;> simp
  · have himg : coarseProjMap π p₁ = StdSimplex.single (0 : Fin 2) := by
      rw [coarseProjMap_eq_map, StdSimplex.map_single]
      rfl
    rw [himg, simplexEntropy_single, simplexEntropy_single]
  · rw [simplexEntropy_coarseProj_eq_iff]
    intro ν₁ h₁ ν₂ h₂ heq
    have hne1 : ∀ ν : Fin 3, 0 < p₂.weights ν → ν = 0 ∨ ν = 2 := fun ν hν ↦ by
      fin_cases ν
      · exact Or.inl rfl
      · simp [p₂] at hν
      · exact Or.inr rfl
    rcases hne1 ν₁ h₁ with rfl | rfl <;> rcases hne1 ν₂ h₂ with rfl | rfl
    · rfl
    · exact False.elim (by simp [π] at heq)
    · exact False.elim (by simp [π] at heq)
    · rfl

end EntropyUnderCoarseGraining

/-! ### 4. Uniform right inverse `Y` and coarse-grained matrix `T = X S Y` -/

section UniformSectionAndCoarseMatrix

variable {δ ι : Type*}

/-- Predicate asserting that every coordinate of `x : ι → ℝ` is a rational number. -/
def IsRationalVec {ι : Type*} (x : ι → ℝ) : Prop :=
  ∀ n, ∃ q : ℚ, x n = q

/-- Definitional unfolding of `IsRationalVec`. -/
lemma isRationalVec_def {ι : Type*} (x : ι → ℝ) :
    IsRationalVec x ↔ ∀ n, ∃ q : ℚ, x n = q :=
  Iff.rfl

/-- Unfolding characterization of `IsRationalVec`. -/
@[simp, grind =]
lemma isRationalVec_iff {ι : Type*} (x : ι → ℝ) :
    IsRationalVec x ↔ ∀ n, ∃ q : ℚ, x n = q :=
  Iff.rfl

/-- Uniform right-inverse section matrix `Y` with entries `Y_{\nu n} = d_n^{-1} \chi^{(n)}_\nu`.
-/
noncomputable def uniformSectionMatrix [Fintype δ] [DecidableEq ι] (π : δ → ι) : Matrix δ ι ℝ :=
  Matrix.of fun ν n ↦ (blockCard π n : ℝ)⁻¹ * coarseChar π n ν

/-- Definitional unfolding of `uniformSectionMatrix`. -/
lemma uniformSectionMatrix_def [Fintype δ] [DecidableEq ι] (π : δ → ι) :
    uniformSectionMatrix π = Matrix.of fun ν n ↦ (blockCard π n : ℝ)⁻¹ * coarseChar π n ν :=
  rfl

/-- Entrywise evaluation of `uniformSectionMatrix`. -/
@[simp, grind =]
lemma uniformSectionMatrix_apply [Fintype δ] [DecidableEq ι] (π : δ → ι) (ν : δ) (n : ι) :
    uniformSectionMatrix π ν n = (blockCard π n : ℝ)⁻¹ * coarseChar π n ν :=
  rfl

/-- When `\pi` is surjective, `uniformSectionMatrix π` is left-stochastic. -/
lemma isLeftStochastic_uniformSectionMatrix [Fintype δ] [DecidableEq ι] {π : δ → ι}
    (hπ : Function.Surjective π) :
    IsLeftStochastic (uniformSectionMatrix π) := by
  rw [isLeftStochastic_iff]
  refine ⟨fun ν n ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (coarseChar_nonneg π n ν),
    fun n ↦ ?_⟩
  simp only [uniformSectionMatrix_apply, ← Finset.mul_sum, sum_coarseChar_block_eq]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (blockCard_pos_of_surjective hπ n).ne')

/-- Bundled affine map `Y : StdSimplex ℝ ι → StdSimplex ℝ δ` lifting each coarse probability `p_n`
uniformly to `p_n / d_n` across the block `\pi^{-1}(\{n\})`. -/
noncomputable def uniformSectionMap [Fintype δ] [Fintype ι] [DecidableEq ι] {π : δ → ι}
    (hπ : Function.Surjective π) :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι) (StdSimplex ℝ δ) :=
  toAffineMap (uniformSectionMatrix π) (isLeftStochastic_uniformSectionMatrix hπ)

/-- Definitional unfolding of `uniformSectionMap`. -/
lemma uniformSectionMap_def [Fintype δ] [Fintype ι] [DecidableEq ι] {π : δ → ι}
    (hπ : Function.Surjective π) :
    uniformSectionMap hπ =
      toAffineMap (uniformSectionMatrix π) (isLeftStochastic_uniformSectionMatrix hπ) :=
  rfl

/-- Coordinate evaluation `(Y p)_\nu = p_{\pi(\nu)} / d_{\pi(\nu)}` for `uniformSectionMap`. -/
@[simp, grind =]
lemma uniformSectionMap_apply [Fintype δ] [Fintype ι] [DecidableEq ι] {π : δ → ι}
    (hπ : Function.Surjective π) (p : StdSimplex ℝ ι) (ν : δ) :
    (uniformSectionMap hπ p).weights ν = (blockCard π (π ν) : ℝ)⁻¹ * p.weights (π ν) := by
  rw [uniformSectionMap_def, coe_toAffineMap, applyStochastic_apply]
  simp only [uniformSectionMatrix_apply, coarseChar_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Coordinate evaluation `(Y p)_\nu = p_n / d_n` when `\pi \nu = n`. -/
lemma uniformSectionMap_apply_of_eq [Fintype δ] [Fintype ι] [DecidableEq ι] {π : δ → ι}
    (hπ : Function.Surjective π) (p : StdSimplex ℝ ι) {ν : δ} {n : ι} (hν : π ν = n) :
    (uniformSectionMap hπ p).weights ν = (blockCard π n : ℝ)⁻¹ * p.weights n := by
  rw [uniformSectionMap_apply, hν]

/-- Right-inverse matrix identity `X * Y = 1` when `\pi` is surjective. -/
theorem coarseProjMatrix_mul_uniformSectionMatrix [Fintype δ] [DecidableEq ι] {π : δ → ι}
    (hπ : Function.Surjective π) :
    coarseProjMatrix π * uniformSectionMatrix π = 1 := by
  ext n m
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte]
    have hterm : ∀ ν : δ,
        coarseProjMatrix π n ν * uniformSectionMatrix π ν n =
          (blockCard π n : ℝ)⁻¹ * coarseChar π n ν := fun ν ↦ by
      rw [coarseProjMatrix_apply, uniformSectionMatrix_apply, coarseChar_apply]
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, sum_coarseChar_block_eq]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (blockCard_pos_of_surjective hπ n).ne')
  · rw [ite_eq_right hnm]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [coarseProjMatrix_apply, uniformSectionMatrix_apply, coarseChar_apply, coarseChar_apply]
    by_cases hν : π ν = n
    · simp [hν, hnm]
    · simp [hν]

/-- Right-inverse simplex map identity `X (Y p) = p` when `\pi` is surjective. -/
@[simp]
theorem coarseProjMap_uniformSectionMap [Fintype δ] [Fintype ι] [DecidableEq ι] {π : δ → ι}
    (hπ : Function.Surjective π) (p : StdSimplex ℝ ι) :
    coarseProjMap π (uniformSectionMap hπ p) = p := by
  ext n
  rw [coarseProjMap_def, uniformSectionMap_def, coe_toAffineMap, coe_toAffineMap,
    coe_weights_applyStochastic, coe_weights_applyStochastic, Matrix.mulVec_mulVec,
    coarseProjMatrix_mul_uniformSectionMatrix hπ, Matrix.one_mulVec]

/-- Entrywise formula for the block-averaging matrix `Y * X`. -/
lemma uniformSection_mul_coarseProj_apply [Fintype δ] [Fintype ι] [DecidableEq ι] (π : δ → ι)
    (ν₁ ν₂ : δ) :
    (uniformSectionMatrix π * coarseProjMatrix π) ν₁ ν₂ =
      if π ν₁ = π ν₂ then (blockCard π (π ν₁) : ℝ)⁻¹ else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [uniformSectionMatrix_apply, coarseProjMatrix_apply, coarseChar_apply]
  by_cases h : π ν₁ = π ν₂
  · rw [ite_eq_left h]
    have hsum :
        (∑ n : ι,
          (blockCard π n : ℝ)⁻¹ * (if π ν₁ = n then 1 else 0) *
            (if π ν₂ = n then 1 else 0)) =
          ∑ n : ι, if π ν₁ = n then (blockCard π n : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [← h]
        split_ifs <;> simp
    rw [hsum]
    simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases h1 : π ν₁ = n
    · have h2 : π ν₂ ≠ n := fun h2 ↦ h (h1.trans h2.symm)
      simp [h1, h2]
    · simp [h1]

/-- Idempotence of the block-averaging matrix: `(Y * X)^2 = Y * X`. -/
theorem uniformSection_mul_coarseProj_idempotent [Fintype δ] [Fintype ι] [DecidableEq ι]
    [DecidableEq δ] (π : δ → ι) :
    (uniformSectionMatrix π * coarseProjMatrix π) ^ 2 =
      uniformSectionMatrix π * coarseProjMatrix π := by
  rw [sq]
  ext ν₁ ν₂
  rw [Matrix.mul_apply, uniformSection_mul_coarseProj_apply]
  simp_rw [uniformSection_mul_coarseProj_apply]
  by_cases h : π ν₁ = π ν₂
  · rw [ite_eq_left h]
    have hterm : ∀ ν : δ,
        (if π ν₁ = π ν then (blockCard π (π ν₁) : ℝ)⁻¹ else 0) *
            (if π ν = π ν₂ then (blockCard π (π ν) : ℝ)⁻¹ else 0) =
          if π ν = π ν₁ then
            (blockCard π (π ν₁) : ℝ)⁻¹ * (blockCard π (π ν₁) : ℝ)⁻¹
          else 0 :=
      fun ν ↦ by
        by_cases hν : π ν = π ν₁
        · rw [ite_eq_left hν.symm, ite_eq_left (hν.trans h), ite_eq_left hν, hν]
        · rw [ite_eq_right (Ne.symm hν), ite_eq_right hν, zero_mul]
    simp_rw [hterm, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, ← blockCard_def]
    have hpos : 0 < blockCard π (π ν₁) := (blockCard_pos_iff π (π ν₁)).2 ⟨ν₁, rfl⟩
    have hne : (blockCard π (π ν₁) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    by_cases h1 : π ν₁ = π ν
    · have h2 : π ν ≠ π ν₂ := fun h2 ↦ h (h1.trans h2)
      simp [h1, h2]
    · simp [h1]

/-- Uniformly coarse-grained matrix `T = X * S * Y` associated with a matrix `S` on `\delta`
and partition map `\pi : \delta \to \iota`. -/
noncomputable def coarseGrainedMatrix [Fintype δ] [DecidableEq ι] (π : δ → ι)
    (S : Matrix δ δ ℝ) : Matrix ι ι ℝ :=
  coarseProjMatrix π * S * uniformSectionMatrix π

/-- Definitional unfolding of `coarseGrainedMatrix`. -/
lemma coarseGrainedMatrix_def [Fintype δ] [DecidableEq ι] (π : δ → ι) (S : Matrix δ δ ℝ) :
    coarseGrainedMatrix π S = coarseProjMatrix π * S * uniformSectionMatrix π :=
  rfl

/-- Component formula `T_{nm} = \sum_{\nu,\mu} \chi^{(n)}_\nu \chi^{(m)}_\mu d_m^{-1} S_{\nu\mu}`
for `coarseGrainedMatrix`. -/
lemma coarseGrainedMatrix_apply [Fintype δ] [DecidableEq ι] (π : δ → ι) (S : Matrix δ δ ℝ)
    (n m : ι) :
    coarseGrainedMatrix π S n m =
      ∑ ν, ∑ μ, coarseChar π n ν * coarseChar π m μ * (blockCard π m : ℝ)⁻¹ * S ν μ := by
  rw [coarseGrainedMatrix_def, Matrix.mul_apply]
  have hmul : ∀ r s, (coarseProjMatrix π * S) r s = ∑ ν, coarseProjMatrix π r ν * S ν s :=
    fun r s ↦ Matrix.mul_apply (M := coarseProjMatrix π) (N := S) (i := r) (k := s)
  simp_rw [hmul, coarseProjMatrix_apply, uniformSectionMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Block-filtered component formula for `coarseGrainedMatrix`. -/
lemma coarseGrainedMatrix_apply_sum_filter [Fintype δ] [DecidableEq ι] (π : δ → ι)
    (S : Matrix δ δ ℝ) (n m : ι) :
    coarseGrainedMatrix π S n m =
      ∑ ν with π ν = n, ∑ μ with π μ = m, (blockCard π m : ℝ)⁻¹ * S ν μ := by
  rw [coarseGrainedMatrix_apply]
  have hinner : ∀ ν : δ,
      (∑ μ, coarseChar π n ν * coarseChar π m μ * (blockCard π m : ℝ)⁻¹ * S ν μ) =
        if π ν = n then ∑ μ with π μ = m, (blockCard π m : ℝ)⁻¹ * S ν μ else 0 := fun ν ↦ by
    by_cases hν : π ν = n
    · rw [ite_eq_left hν, Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [coarseChar_apply, coarseChar_apply, ite_eq_left hν]
      split_ifs <;> simp
    · rw [ite_eq_right hν]
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      rw [coarseChar_apply, ite_eq_right hν]
      simp
  rw [Finset.sum_congr rfl fun ν _ ↦ hinner ν, ← Finset.sum_filter]

/-- If `S` is left-stochastic and `\pi` is surjective, then `coarseGrainedMatrix π S` is
left-stochastic. -/
theorem isLeftStochastic_coarseGrainedMatrix [Fintype δ] [Fintype ι] [DecidableEq ι]
    {π : δ → ι} (hπ : Function.Surjective π) {S : Matrix δ δ ℝ} (hS : IsLeftStochastic S) :
    IsLeftStochastic (coarseGrainedMatrix π S) := by
  rw [coarseGrainedMatrix_def]
  exact ((isLeftStochastic_coarseProjMatrix π).mul hS).mul
    (isLeftStochastic_uniformSectionMatrix hπ)

/-- If `S` fixes a distribution `q = Y p` in the range of `uniformSectionMap hπ`, then `p` is a
fixed point of `coarseGrainedMatrix π S`. -/
theorem isFixedPoint_coarseGrained_of_mem_range [Fintype δ] [Fintype ι] [DecidableEq ι]
    {π : δ → ι} (hπ : Function.Surjective π) {S : Matrix δ δ ℝ} {q : StdSimplex ℝ δ}
    (hqS : IsFixedPoint S q) {p : StdSimplex ℝ ι} (hqp : q = uniformSectionMap hπ p) :
    IsFixedPoint (coarseGrainedMatrix π S) p := by
  rw [isFixedPoint_iff, coarseGrainedMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hYp : uniformSectionMatrix π *ᵥ p.weights = q.weights := by
    rw [hqp, uniformSectionMap_def, coe_toAffineMap, coe_weights_applyStochastic]
  rw [hYp]
  rw [isFixedPoint_iff] at hqS
  rw [hqS]
  have hXq : coarseProjMatrix π *ᵥ q.weights = (coarseProjMap π q).weights := by
    rw [coarseProjMap_def, coe_toAffineMap, coe_weights_applyStochastic]
  rw [hXq, hqp, coarseProjMap_uniformSectionMap]

/-- Every bi-stochastic matrix `S` on `\delta` induces a strictly positive rational fixed point
`p_n = d_n / |\delta|` of `coarseGrainedMatrix π S` whenever `\pi : \delta \to \iota` is
surjective. -/
theorem rationalFixedPoint_of_isBiStochastic [Fintype δ] [Nonempty δ] [Fintype ι] [DecidableEq ι]
    {π : δ → ι} (hπ : Function.Surjective π) {S : Matrix δ δ ℝ} (hS : IsBiStochastic S) :
    ∃ p : StdSimplex ℝ ι,
      p ∈ interiorSimplex ι ∧
      IsFixedPoint (coarseGrainedMatrix π S) p ∧
      IsRationalVec p.weights := by
  have hd_pos : (0 : ℝ) < Fintype.card δ := Nat.cast_pos.mpr Fintype.card_pos
  let p : StdSimplex ℝ ι :=
    { weights := Finsupp.equivFunOnFinite.symm
        (fun n ↦ (blockCard π n : ℝ) / (Fintype.card δ : ℝ))
      nonneg := fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div,
          ← Nat.cast_sum, sum_blockCard_eq_card]
        exact div_self hd_pos.ne' }
  have hp_int : p ∈ interiorSimplex ι := fun n ↦
    div_pos (Nat.cast_pos.mpr (blockCard_pos_of_surjective hπ n)) hd_pos
  have hp_rat : ∀ n, ∃ q : ℚ, p.weights n = q := fun n ↦
    ⟨(blockCard π n : ℚ) / (Fintype.card δ : ℚ), by simp [p]⟩
  have hYp_bary : uniformSectionMap hπ p = barycenterSimplex δ := by
    ext ν
    rw [uniformSectionMap_apply, barycenterSimplex_apply]
    change (blockCard π (π ν) : ℝ)⁻¹ * ((blockCard π (π ν) : ℝ) / (Fintype.card δ : ℝ)) =
      (Fintype.card δ : ℝ)⁻¹
    have hdn_ne : (blockCard π (π ν) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (blockCard_pos_of_surjective hπ (π ν)).ne'
    rw [← mul_div_assoc, inv_mul_cancel₀ hdn_ne, one_div]
  have hbary_fix : IsFixedPoint S (barycenterSimplex δ) :=
    isFixedPoint_barycenterSimplex_of_isBiStochastic hS
  exact ⟨p, hp_int, isFixedPoint_coarseGrained_of_mem_range hπ hbary_fix hYp_bary.symm, hp_rat⟩

end UniformSectionAndCoarseMatrix

/-! ### 5. Characterization of dilations by uniform coarse graining and Erratum 2 -/

section UniformDilationTheorem

/-- A square matrix `T : Matrix ι ι ℝ` admits a dilation by uniform coarse graining if there
exist a finite type `\delta`, a surjective map `\pi : \delta \to \iota`, and a bi-stochastic
matrix `S : Matrix \delta \delta ℝ` such that `T = coarseGrainedMatrix π S`. -/
def IsUniformCoarseGrainingDilation {ι : Type*} [DecidableEq ι] (T : Matrix ι ι ℝ) : Prop :=
  ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (π : δ → ι),
    Function.Surjective π ∧ ∃ S : Matrix δ δ ℝ, IsBiStochastic S ∧ T = coarseGrainedMatrix π S

/-- Definitional unfolding of `IsUniformCoarseGrainingDilation`. -/
lemma isUniformCoarseGrainingDilation_def {ι : Type*} [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsUniformCoarseGrainingDilation T ↔
      ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (π : δ → ι),
        Function.Surjective π ∧
          ∃ S : Matrix δ δ ℝ, IsBiStochastic S ∧ T = coarseGrainedMatrix π S :=
  Iff.rfl

/-- Unfolding characterization of `IsUniformCoarseGrainingDilation`. -/
lemma isUniformCoarseGrainingDilation_iff {ι : Type*} [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsUniformCoarseGrainingDilation T ↔
      ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (π : δ → ι),
        Function.Surjective π ∧
          ∃ S : Matrix δ δ ℝ, IsBiStochastic S ∧ T = coarseGrainedMatrix π S :=
  Iff.rfl

private lemma exists_nat_weights_of_interior_rational {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : StdSimplex ℝ ι} (hp_int : p ∈ interiorSimplex ι) (hp_rat : IsRationalVec p.weights) :
    ∃ (d : ι → ℕ) (D : ℕ), (∀ n, 0 < d n) ∧ 0 < D ∧ ∑ n, d n = D ∧
      ∀ n, p.weights n = (d n : ℝ) / (D : ℝ) := by
  classical
  choose q hq using hp_rat
  have hq_pos : ∀ n, 0 < q n := fun n ↦ by
    rw [← Rat.cast_pos (K := ℝ), ← hq n]
    exact hp_int n
  let a : ι → ℕ := fun n ↦ (q n).num.natAbs
  let b : ι → ℕ := fun n ↦ (q n).den
  have ha_pos : ∀ n, 0 < a n := fun n ↦ Int.natAbs_pos.mpr (Rat.num_pos.mpr (hq_pos n)).ne'
  have hb_pos : ∀ n, 0 < b n := fun n ↦ (q n).den_nz.bot_lt
  have hp_ab : ∀ n, p.weights n = (a n : ℝ) / (b n : ℝ) := fun n ↦ by
    rw [hq n, Rat.cast_def]
    have hnum : ((q n).num : ℝ) = (a n : ℝ) := by
      have hnonneg : 0 ≤ (q n).num := (Rat.num_pos.mpr (hq_pos n)).le
      dsimp [a]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnonneg]
    rw [hnum]
  let B : ℕ := ∏ m : ι, b m
  have hB_pos : 0 < B := Finset.prod_pos fun m _ ↦ hb_pos m
  let d : ι → ℕ := fun n ↦ a n * ∏ m ∈ Finset.univ.erase n, b m
  have hd_pos : ∀ n, 0 < d n := fun n ↦
    mul_pos (ha_pos n) (Finset.prod_pos fun m _ ↦ hb_pos m)
  have hp_dB : ∀ n, p.weights n = (d n : ℝ) / (B : ℝ) := fun n ↦ by
    have hB_eq : B = b n * ∏ m ∈ Finset.univ.erase n, b m :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ n)).symm
    have herase_ne : (∏ m ∈ Finset.univ.erase n, (b m : ℝ)) ≠ 0 := by
      rw [← Nat.cast_prod]
      exact Nat.cast_ne_zero.mpr (Finset.prod_pos fun m _ ↦ hb_pos m).ne'
    rw [hp_ab n, hB_eq]
    push_cast [d]
    rw [mul_div_mul_right _ _ herase_ne]
  let D : ℕ := ∑ n, d n
  have hD_pos : 0 < D := by
    obtain ⟨n₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hd_pos n₀)
      (Finset.single_le_sum (fun m _ ↦ Nat.zero_le (d m)) (Finset.mem_univ n₀))
  have hDB : D = B := by
    have hDB_real : (D : ℝ) = (B : ℝ) := by
      have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
      have hd_eq : ∀ n, (d n : ℝ) = p.weights n * (B : ℝ) := fun n ↦ by
        rw [hp_dB n, div_mul_cancel₀ _ hB_ne]
      rw [Nat.cast_sum]
      simp_rw [hd_eq, ← Finset.sum_mul, p.total_of_fintype, one_mul]
    exact Nat.cast_injective hDB_real
  exact ⟨d, D, hd_pos, hD_pos, rfl, fun n ↦ by rw [hDB, hp_dB n]⟩

private lemma blockCard_sigma_fst {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (n : ι) :
    blockCard (Sigma.fst : (Σ m : ι, Fin (d m)) → ι) n = d n := by
  rw [blockCard_def]
  let e : {ν : Σ m : ι, Fin (d m) // ν.1 = n} ≃ Fin (d n) :=
    { toFun := fun ⟨⟨m, k⟩, hm⟩ ↦ hm ▸ k
      invFun := fun k ↦ ⟨⟨n, k⟩, rfl⟩
      left_inv := fun ⟨⟨m, k⟩, hm⟩ ↦ by dsimp at hm; subst hm; rfl
      right_inv := fun k ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

private lemma exists_uniformCoarseGrainingDilation_of_type {ι : Type} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {T : Matrix ι ι ℝ} (hT : IsLeftStochastic T) {p : StdSimplex ℝ ι}
    (hp_int : p ∈ interiorSimplex ι) (hp_fix : IsFixedPoint T p)
    (hp_rat : IsRationalVec p.weights) :
    IsUniformCoarseGrainingDilation T := by
  obtain ⟨d, D, hd_pos, hD_pos, _, hp_eq⟩ :=
    exists_nat_weights_of_interior_rational hp_int hp_rat
  let δ : Type := Σ n : ι, Fin (d n)
  let π : δ → ι := Sigma.fst
  have hπ : Function.Surjective π := fun n ↦ ⟨⟨n, ⟨0, hd_pos n⟩⟩, rfl⟩
  have hcard : ∀ n, blockCard π n = d n := blockCard_sigma_fst d
  let S : Matrix δ δ ℝ := uniformSectionMatrix π * T * coarseProjMatrix π
  have hT_eq : T = coarseGrainedMatrix π S := by
    rw [coarseGrainedMatrix_def]
    simp only [S, Matrix.mul_assoc]
    rw [coarseProjMatrix_mul_uniformSectionMatrix hπ, Matrix.mul_one, ← Matrix.mul_assoc,
      coarseProjMatrix_mul_uniformSectionMatrix hπ, Matrix.one_mul]
  have hS_left : IsLeftStochastic S :=
    ((isLeftStochastic_uniformSectionMatrix hπ).mul hT).mul
      (isLeftStochastic_coarseProjMatrix π)
  have hS_entry : ∀ ν μ : δ,
      S ν μ = (blockCard π (π ν) : ℝ)⁻¹ * T (π ν) (π μ) := fun ν μ ↦ by
    change ((uniformSectionMatrix π * T) * coarseProjMatrix π) ν μ = _
    rw [Matrix.mul_apply]
    have hmul : ∀ m : ι, (uniformSectionMatrix π * T) ν m =
        ∑ n : ι, uniformSectionMatrix π ν n * T n m :=
      fun m ↦ Matrix.mul_apply (M := uniformSectionMatrix π) (N := T) (i := ν) (k := m)
    simp_rw [hmul, uniformSectionMatrix_apply, coarseProjMatrix_apply, coarseChar_apply]
    have hinner : ∀ m : ι,
        (∑ n : ι, (blockCard π n : ℝ)⁻¹ * (if π ν = n then 1 else 0) * T n m) =
          (blockCard π (π ν) : ℝ)⁻¹ * T (π ν) m := fun m ↦ by
      have hsum :
          (∑ n : ι, (blockCard π n : ℝ)⁻¹ * (if π ν = n then 1 else 0) * T n m) =
            ∑ n : ι, if π ν = n then (blockCard π n : ℝ)⁻¹ * T n m else 0 :=
        Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
      rw [hsum]
      simp
    simp_rw [hinner]
    have houter :
        (∑ m : ι, (blockCard π (π ν) : ℝ)⁻¹ * T (π ν) m * (if π μ = m then 1 else 0)) =
          ∑ m : ι, if π μ = m then (blockCard π (π ν) : ℝ)⁻¹ * T (π ν) m else 0 :=
      Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
    rw [houter]
    simp
  have hS_right : IsRightStochastic S := by
    rw [isRightStochastic_iff]
    refine ⟨fun ν μ ↦ hS_left.nonneg ν μ, fun ν ↦ ?_⟩
    simp_rw [hS_entry]
    rw [Fintype.sum_sigma]
    have hinner : ∀ m : ι,
        (∑ _k : Fin (d m), (blockCard π (π ν) : ℝ)⁻¹ * T (π ν) m) =
          (blockCard π (π ν) : ℝ)⁻¹ * (T (π ν) m * (d m : ℝ)) := fun m ↦ by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun m _ ↦ hinner m, ← Finset.mul_sum]
    have hfix_row : ∑ m : ι, T (π ν) m * (d m : ℝ) = (d (π ν) : ℝ) := by
      have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have hfp := (isFixedPoint_iff_forall T p).1 hp_fix (π ν)
      simp_rw [hp_eq] at hfp
      have hmul : (∑ x : ι, T (π ν) x * ((d x : ℝ) / (D : ℝ))) * (D : ℝ) =
          (d (π ν) : ℝ) / (D : ℝ) * (D : ℝ) :=
        congrArg (· * (D : ℝ)) hfp
      rw [Finset.sum_mul, div_mul_cancel₀ _ hD_ne] at hmul
      refine Eq.trans (Finset.sum_congr rfl fun m _ ↦ ?_) hmul
      rw [mul_assoc, div_mul_cancel₀ _ hD_ne]
    rw [hfix_row, hcard (π ν)]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hd_pos (π ν)).ne')
  exact ⟨δ, inferInstance, inferInstance, π, hπ, S, ⟨hS_left, hS_right⟩, hT_eq⟩

/-- Repaired Theorem 1: a square matrix `T : Matrix ι ι ℝ` admits a dilation by uniform coarse
graining if and only if `T` is left-stochastic and possesses a strictly positive rational fixed
point `p ∈ interiorSimplex ι`. -/
theorem exists_uniformCoarseGrainingDilation_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsUniformCoarseGrainingDilation T ↔
      IsLeftStochastic T ∧
        ∃ p : StdSimplex ℝ ι,
          p ∈ interiorSimplex ι ∧ IsFixedPoint T p ∧ IsRationalVec p.weights := by
  refine ⟨fun h ↦ ?_, fun ⟨hT, p, hp_int, hp_fix, hp_rat⟩ ↦ ?_⟩
  · obtain ⟨δ, _, _, π, hπ, S, hS, rfl⟩ := h
    obtain ⟨d₀, _⟩ := hπ (Classical.arbitrary ι)
    have hne : Nonempty δ := ⟨d₀⟩
    exact ⟨isLeftStochastic_coarseGrainedMatrix hπ hS.left,
      rationalFixedPoint_of_isBiStochastic hπ hS⟩
  · let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let T' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ :=
      T.submatrix e.symm e.symm
    have hT' : IsLeftStochastic T' := by
      rw [isLeftStochastic_iff]
      refine ⟨fun i j ↦ hT.nonneg (e.symm i) (e.symm j), fun j ↦ ?_⟩
      simpa [T'] using
        (Equiv.sum_comp e.symm (fun n ↦ T n (e.symm j))).trans (hT.sum_col (e.symm j))
    let p' : StdSimplex ℝ (Fin (Fintype.card ι)) := StdSimplex.map e p
    have hp'_weight : ∀ k, p'.weights k = p.weights (e.symm k) := fun k ↦ by
      rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp),
        Finsupp.coe_finsetSum, Finset.sum_apply]
      have hterm : ∀ n : ι,
          Finsupp.single (e n) (p.weights n) k =
            if e.symm k = n then p.weights n else 0 := fun n ↦ by
        rw [Finsupp.single_apply]
        by_cases hkn : e.symm k = n
        · have hnk : e n = k := e.eq_symm_apply.1 hkn.symm
          simp [hkn, hnk]
        · have hnk : e n ≠ k := fun h ↦ hkn (e.eq_symm_apply.2 h).symm
          simp [hkn, hnk]
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
      simp
    have hp'_int : p' ∈ interiorSimplex (Fin (Fintype.card ι)) := fun k ↦ by
      rw [hp'_weight k]
      exact hp_int (e.symm k)
    have hp'_fix : IsFixedPoint T' p' := by
      rw [isFixedPoint_iff_forall]
      intro i
      simp_rw [T', Matrix.submatrix_apply, hp'_weight]
      exact (Equiv.sum_comp e.symm (fun n ↦ T (e.symm i) n * p.weights n)).trans
        ((isFixedPoint_iff_forall T p).1 hp_fix (e.symm i))
    have hp'_rat : IsRationalVec p'.weights := fun k ↦ by
      rw [hp'_weight k]
      exact hp_rat (e.symm k)
    obtain ⟨δ, _, _, π', hπ', S, hS, hT'_eq⟩ :=
      exists_uniformCoarseGrainingDilation_of_type hT' hp'_int hp'_fix hp'_rat
    let π : δ → ι := e.symm ∘ π'
    have hπ : Function.Surjective π := e.symm.surjective.comp hπ'
    refine ⟨δ, inferInstance, inferInstance, π, hπ, S, hS, ?_⟩
    ext a b
    have hchar : ∀ (i : Fin (Fintype.card ι)) (ν : δ),
        coarseChar π (e.symm i) ν = coarseChar π' i ν := fun i ν ↦ by
      rw [coarseChar_apply, coarseChar_apply]
      by_cases h : π' ν = i
      · have h' : π ν = e.symm i := by simp [π, h]
        simp [h, h']
      · have h' : π ν ≠ e.symm i := fun h1 ↦ h (e.symm.injective h1)
        simp [h, h']
    have hcard : ∀ i : Fin (Fintype.card ι),
        blockCard π (e.symm i) = blockCard π' i := fun i ↦ by
      rw [blockCard_def, blockCard_def]
      congr 1
      ext ν
      simp [π, e.symm.apply_eq_iff_eq]
    have hab : coarseGrainedMatrix π S (e.symm (e a)) (e.symm (e b)) =
        coarseGrainedMatrix π' S (e a) (e b) := by
      rw [coarseGrainedMatrix_apply, coarseGrainedMatrix_apply]
      refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [hchar (e a) ν, hchar (e b) μ, hcard (e b)]
    have hTab : coarseGrainedMatrix π' S (e a) (e b) = T a b := by
      have h := congrArg (fun M : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ ↦
        M (e a) (e b)) hT'_eq.symm
      simpa [T'] using h
    simpa using (hab.trans hTab).symm

/-- Erratum 2 disproof: the 2-by-2 left-stochastic matrix `T` with first row `(1, 1)` and second
row `(0, 0)` fixes the rational boundary distribution `p = (1, 0)`, yet admits no dilation by
uniform coarse graining because every uniform coarse-graining dilation requires a strictly
positive fixed point. -/
theorem counterexample_theorem_T1 :
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let p : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
    IsLeftStochastic T ∧
      IsFixedPoint T p ∧
      IsRationalVec p.weights ∧
      ¬ IsUniformCoarseGrainingDilation T := by
  intro T p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isLeftStochastic_iff]
    refine ⟨fun i _ ↦ by fin_cases i <;> norm_num [T], fun j ↦ ?_⟩
    simp [T]
  · rw [isFixedPoint_iff_forall]
    intro i
    fin_cases i <;> simp [T, p]
  · intro i
    fin_cases i
    · exact ⟨1, by simp [p]⟩
    · exact ⟨0, by simp [p]⟩
  · intro hdil
    obtain ⟨_, q, hq_int, hq_fix, _⟩ := (exists_uniformCoarseGrainingDilation_iff T).1 hdil
    have hq1_pos : 0 < q.weights 1 := hq_int 1
    have hq1_zero : q.weights 1 = 0 := by
      have h := (isFixedPoint_iff_forall T q).1 hq_fix 1
      simp [T] at h
      exact h.symm
    linarith

end UniformDilationTheorem

/-! ### 6. Figure 1: 6-state coarse-graining example -/

section FigureOneExample

/-- Coarse-graining partition map `Fin 6 → Fin 3` from Figure 1, grouping `{0, 1, 2} ↦ 0`,
`{3, 4} ↦ 1`, and `{5} ↦ 2`. -/
def figGRMap (i : Fin 6) : Fin 3 :=
  if i.val < 3 then 0 else if i.val < 5 then 1 else 2

/-- Definitional unfolding of `figGRMap`. -/
lemma figGRMap_def (i : Fin 6) :
    figGRMap i = if i.val < 3 then 0 else if i.val < 5 then 1 else 2 :=
  rfl

/-- Pointwise evaluation of `figGRMap`. -/
@[simp, grind =]
lemma figGRMap_apply (i : Fin 6) :
    figGRMap i = if i.val < 3 then 0 else if i.val < 5 then 1 else 2 :=
  rfl

/-- `figGRMap` is surjective onto `Fin 3`. -/
lemma surjective_figGRMap : Function.Surjective figGRMap := by
  intro n
  fin_cases n
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨5, rfl⟩

/-- `figGRMap` is a proper coarse graining. -/
lemma isProperCoarseGraining_figGRMap : IsProperCoarseGraining figGRMap :=
  (isProperCoarseGraining_iff_exists_ne figGRMap).2 ⟨0, 1, by decide, by decide⟩

/-- Block cardinalities of `figGRMap` are `(3, 2, 1)`. -/
lemma blockCard_figGRMap :
    blockCard figGRMap 0 = 3 ∧ blockCard figGRMap 1 = 2 ∧ blockCard figGRMap 2 = 1 := by
  decide

/-- Right-inverse matrix identity `X * Y = 1` for `figGRMap`. -/
theorem coarseProjMatrix_mul_uniformSectionMatrix_figGRMap :
    coarseProjMatrix figGRMap * uniformSectionMatrix figGRMap = 1 :=
  coarseProjMatrix_mul_uniformSectionMatrix surjective_figGRMap

end FigureOneExample

end Papers.arxiv_2106_03513

end
