module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04844.LocalCohomology
public import Papers.arxiv_2112_04844.GirthThreeVanishing
public import Papers.arxiv_2112_04844.Section3Critical
import Papers.arxiv_2112_04844.Section2Critical

/-!
# The $a_0$-Invariants and Depth of Powers When $\mathrm{girth}(\Delta) = 3$

Formalizes Introduction Proposition (1)–(2) and all results of Section 3 of Chu–Lu
(`arXiv:2112.04844`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2112.04844».exists_triangle_of_egirth_eq_three`,
  `Papers.«arxiv-2112.04844».exists_minimalNonFace_triple_of_egirth_eq_three`,
  `Papers.«arxiv-2112.04844».exists_degree_three_minimal_generator_of_egirth_eq_three`,
  `Papers.«arxiv-2112.04844».not_exists_eq_edgeIdeal_of_egirth_eq_three`: triangle witnesses,
  cubic minimal generators, and non-edge-ideal property for `Δ.egirth = 3`.
* `Papers.«arxiv-2112.04844».lt_maxGeneratorDeg_of_isZeroCriticalExponent_oneDim`,
  `Papers.«arxiv-2112.04844».coord_le_sub_one_of_isZeroCriticalExponent_oneDim_pow`,
  `Papers.«arxiv-2112.04844».monomial_mem_oneDim_pow_iff_induce`: coordinate bounds on
  critical exponents and induced-subgraph power membership.
* `Papers.«arxiv-2112.04844».aZeroInvariant_oneDim_pow_le_three_mul_sub_one`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff_embedding`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_oneDim_sq_eq_five_iff`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_top_fin_four_sq`: upper bound `3n - 1`, `K_4`
  characterization for `n ≥ 3`, sharp `n = 2` (`K_5`) counterpart, and `K_4` vanishing at `n = 2`.
* `Papers.«arxiv-2112.04844».aZeroInvariant_graphG1_pow`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_graphEk_pow`,
  `Papers.«arxiv-2112.04844».graphFk_one_iso_graphG1`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_induce_pow_ge`: vanishing for `\mathbb{G}_1`,
  `\mathbb{E}_k`, and `\mathbb{F}_1`, isomorphism corollaries, and induced-subgraph restriction.
* `Papers.«arxiv-2112.04844».aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff_embedding`,
  `Papers.«arxiv-2112.04844».three_mul_sub_three_le_aZeroInvariant_of_embedding_G6_or_G7`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_oneDim_pow_eq_three_mul_sub_three`,
  `Papers.«arxiv-2112.04844».add_one_le_aZeroInvariant_pow_of_ne_bot`: `3n - 2`
  characterization, `3n - 3` lower bound and sharp repaired equality, and `n + 1` lower bound.

## Source correspondence

`main.tex` (`arXiv:2112.04844`, lines 305–322 and 634–795):
* Remark 3.1 (`\label{degree}`, lines 634–639): `exists_triangle_of_egirth_eq_three`,
  `exists_minimalNonFace_triple_of_egirth_eq_three`,
  `exists_degree_three_minimal_generator_of_egirth_eq_three`,
  `not_exists_eq_edgeIdeal_of_egirth_eq_three`,
  `lt_maxGeneratorDeg_of_isZeroCriticalExponent_oneDim`,
  `coord_le_sub_one_of_isZeroCriticalExponent_oneDim_pow`,
  `monomial_mem_oneDim_pow_iff_induce`.
* Introduction Proposition (1) (line 310) & Proposition 3.2 (`\label{3.1}`, lines 641–660):
  `le_cliqueNum_iff_nonempty_embedding_top`,
  `aZeroInvariant_oneDim_pow_le_three_mul_sub_one`,
  `aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff`,
  `aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff_embedding`,
  `idealOfVars_depth_oneDim_pow_eq_zero_of_four_le_cliqueNum`,
  `idealOfVars_depth_oneDim_pow_eq_zero_of_embedding_K4`,
  `aZeroInvariant_oneDim_sq_eq_five_iff`, `aZeroInvariant_oneDim_sq_eq_five_iff_embedding`,
  `idealOfVars_depth_oneDim_sq_eq_zero_of_five_le_cliqueNum`,
  `idealOfVars_depth_oneDim_sq_eq_zero_of_embedding_K5`, `aZeroInvariant_top_fin_four_sq`,
  `zero_lt_idealOfVars_depth_top_fin_four_sq`.
* Example 3.3 (`\label{G_1}`, lines 664–674): `aZeroInvariant_graphG1_pow`,
  `zero_lt_idealOfVars_depth_graphG1_pow`, `aZeroInvariant_pow_eq_bot_of_iso_graphG1`,
  `zero_lt_idealOfVars_depth_pow_of_iso_graphG1`.
* Example 3.4 (`\label{G_2}`, lines 676–681): `aZeroInvariant_graphEk_pow`,
  `zero_lt_idealOfVars_depth_graphEk_pow`, `aZeroInvariant_pow_eq_bot_of_iso_graphEk`,
  `zero_lt_idealOfVars_depth_pow_of_iso_graphEk`.
* Notation 3.5 (`\label{F_k}`, lines 684–686): `graphFk_one_iso_graphG1`,
  `aZeroInvariant_graphFk_one_pow`, `zero_lt_idealOfVars_depth_graphFk_one_pow`.
* Remark 3.6 (`\label{part}`, lines 688–689): `isZeroCriticalExponent_induce_of_subset`,
  `aZeroInvariant_induce_pow_ge`, `idealOfVars_depth_induce_pow_eq_zero`.
* Introduction Proposition (2) (line 312) & Theorem 3.7 (`\label{3n-2}`, lines 693–722):
  `aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff`,
  `aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff_embedding`,
  `idealOfVars_depth_oneDim_pow_eq_zero_of_three_mul_sub_two`.
* Proposition 3.8 (`\label{3n-3}`, lines 725–788):
  `three_mul_sub_three_le_aZeroInvariant_of_embedding_G6_or_G7`,
  `idealOfVars_depth_oneDim_pow_eq_zero_of_embedding_G6_or_G7`,
  `aZeroInvariant_oneDim_pow_eq_three_mul_sub_three`.
* Closing Remark 3.9 (lines 792–795): `add_one_le_aZeroInvariant_pow_of_ne_bot`,
  `add_one_le_aZeroInvariant_pow_of_depth_eq_zero`.

## Formalization notes

Proposition 3.2(2) and Introduction Proposition (1)–(2) in `arXiv:2112.04844` omit the condition
`n ≥ 3` (at `n = 2`, `K_4` has `a_0(S/I_{K_4}^2) = -\infty`, whereas `a_0(S/I_\Delta^2) = 5` holds
iff `5 ≤ cliqueNum Δ`, and `graphK4PlusPendant` contains `K_4` yet has `a_0(S/I_\Delta^2) = 4`).
Proposition 3.8 in `arXiv:2112.04844` omits the hypothesis that `Δ` avoids `K_4`, `\mathbb{G}'_1`,
and `\mathbb{F}_k` (`2 ≤ k ≤ n - 1`). Both unconditional lower bounds and sharp repaired equalities
are proved here; explicit counterexamples are recorded in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2112_04844

open CategoryTheory MvPolynomial SimpleGraph

section RemarkAndCliques

private lemma deg_add_g3 {V : Type*} (a b : V →₀ ℕ) :
    (a + b).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) + b.sum (fun _ c ↦ c) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma sum_cast_eq_g3 {V : Type*} (a : V →₀ ℕ) :
    (a.sum fun _ k ↦ (k : ℤ)) = ((a.sum fun _ k ↦ k : ℕ) : ℤ) := by
  simp [Finsupp.sum, Nat.cast_sum]

private lemma three_le_cliqueNum_of_egirth_eq_three {V : Type*} [Finite V] {Δ : SimpleGraph V}
    (hgirth : Δ.egirth = 3) : 3 ≤ Δ.cliqueNum := by
  have hnot_cf : ¬ Δ.CliqueFree 3 := fun hcf ↦ by
    have h4 := four_le_egirth_of_cliqueFree_three hcf
    rw [hgirth] at h4
    exact absurd (ENat.natCast_le_natCast.mp h4) (by decide)
  rw [CliqueFree] at hnot_cf; push Not at hnot_cf
  obtain ⟨s, hs⟩ := hnot_cf
  exact hs.2 ▸ hs.1.card_le_cliqueNum

private lemma mapDomain_comapDomain_subtype_eq_g3 {V : Type*} {W : Set V} {a : V →₀ ℕ}
    (haW : (a.support : Set V) ⊆ W) :
    (a.comapDomain (Subtype.val : W → V) Subtype.val_injective.injOn).mapDomain Subtype.val =
      a := Finsupp.ext fun v ↦ by
  by_cases hv : v ∈ W
  · rw [show v = (⟨v, hv⟩ : W).1 from rfl,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.comapDomain_apply]
  · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hv (haW h))]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hv)

/-- Equivalence between `k ≤ Δ.cliqueNum` and the existence of an induced embedding of the
complete graph `K_k` into `Δ`. -/
theorem le_cliqueNum_iff_nonempty_embedding_top {V : Type*} [Finite V] {Δ : SimpleGraph V}
    {k : ℕ} : k ≤ Δ.cliqueNum ↔ Nonempty ((⊤ : SimpleGraph (Fin k)) ↪g Δ) := by
  classical
  constructor
  · intro hkl
    obtain ⟨S, hS⟩ := Δ.exists_isNClique_cliqueNum
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hS.2.symm ▸ hkl)
    let e : T ≃ Fin k := T.equivFinOfCardEq hTcard
    refine ⟨⟨⟨fun i ↦ (e.symm i).1, Subtype.val_injective.comp e.symm.injective⟩, ?_⟩⟩
    intro i j
    simp only [top_adj]
    refine ⟨fun hadj hij ↦ hadj.ne (congrArg (fun a : Fin k ↦ (e.symm a).1) hij),
      fun hij ↦ ?_⟩
    exact hS.1 (hTS (e.symm i).2) (hTS (e.symm j).2)
      (Subtype.val_injective.ne (e.symm.injective.ne hij))
  · rintro ⟨f⟩
    let S : Finset V := Finset.univ.image f
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    have hScl : Δ.IsClique (S : Set V) := by
      intro x hx y hy hxy
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact f.map_rel_iff.mpr (by simpa [top_adj] using fun h ↦ hxy (congrArg f h))
    exact hScard ▸ hScl.card_le_cliqueNum

/-- A simple graph with extended girth `3` contains a triangle. -/
theorem exists_triangle_of_egirth_eq_three {V : Type*} {Δ : SimpleGraph V}
    (hgirth : Δ.egirth = 3) :
    ∃ u v w : V, Δ.Adj u v ∧ Δ.Adj v w ∧ Δ.Adj u w := by
  classical
  have hnot_cf : ¬ Δ.CliqueFree 3 := fun hcf ↦ by
    have h4 := four_le_egirth_of_cliqueFree_three hcf
    rw [hgirth] at h4
    exact absurd (ENat.natCast_le_natCast.mp h4) (by decide)
  rw [CliqueFree] at hnot_cf; push Not at hnot_cf
  obtain ⟨s, hs⟩ := hnot_cf
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hs
  exact ⟨u, v, w, huv, hvw, huw⟩

/-- A simple graph with extended girth `3` admits a `3`-element minimal non-face in
`Δ.oneDimLowerSet`. -/
theorem exists_minimalNonFace_triple_of_egirth_eq_three {V : Type*} [DecidableEq V]
    {Δ : SimpleGraph V} (hgirth : Δ.egirth = 3) :
    ∃ u v w : V, Δ.Adj u v ∧ Δ.Adj v w ∧ Δ.Adj u w ∧
      Δ.oneDimLowerSet.IsMinimalNonFace ({u, v, w} : Finset V) := by
  obtain ⟨u, v, w, huv, hvw, huw⟩ := exists_triangle_of_egirth_eq_three hgirth
  exact ⟨u, v, w, huv, hvw, huw,
    isMinimalNonFace_oneDimLowerSet_iff.mpr (Or.inr ⟨u, v, w, huv, hvw, huw, rfl⟩)⟩

/-- When `Δ.egirth = 3`, `Δ.oneDimComplex.stanleyReisnerIdeal K` possesses a minimal monomial
generator `X u * X v * X w` of degree `3`. -/
theorem exists_degree_three_minimal_generator_of_egirth_eq_three {V K : Type*} [Field K]
    {Δ : SimpleGraph V} (hgirth : Δ.egirth = 3) :
    ∃ u v w : V, Δ.Adj u v ∧ Δ.Adj v w ∧ Δ.Adj u w ∧
      Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 ∈
        MvPolynomial.minimalMonomialExponents (Δ.oneDimComplex.stanleyReisnerIdeal K) ∧
      (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1).sum (fun _ c ↦ c) = 3 ∧
      MvPolynomial.X u * MvPolynomial.X v * MvPolynomial.X w =
        MvPolynomial.monomial
          (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1) (1 : K) := by
  obtain ⟨u, v, w, huv, hvw, huw⟩ := exists_triangle_of_egirth_eq_three hgirth
  refine ⟨u, v, w, huv, hvw, huw,
    mem_minimalMonomialExponents_oneDim_iff.mpr (Or.inr ⟨u, v, w, huv, hvw, huw, rfl⟩),
    by simp [deg_add_g3, Finsupp.sum_single_index], ?_⟩
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

/-- When `Δ.egirth = 3`, `Δ.oneDimComplex.stanleyReisnerIdeal K` cannot equal the edge ideal of
any simple graph on `V`. -/
theorem not_exists_eq_edgeIdeal_of_egirth_eq_three {V K : Type*} [Field K]
    {Δ : SimpleGraph V} (hgirth : Δ.egirth = 3) :
    ¬ ∃ G : SimpleGraph V, Δ.oneDimComplex.stanleyReisnerIdeal K = G.edgeIdeal K := by
  rintro ⟨G, hEq⟩
  obtain ⟨u, v, w, _, _, _, hmin, hdeg, _⟩ :=
    exists_degree_three_minimal_generator_of_egirth_eq_three (K := K) hgirth
  let B : Set (V →₀ ℕ) :=
    {β | ∃ x y : V, G.Adj x y ∧ β = Finsupp.single x 1 + Finsupp.single y 1}
  have hspan : G.edgeIdeal K =
      Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : K)) '' B) := by
    rw [G.edgeIdeal_def K]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, B]
    constructor
    · rintro ⟨x, y, hadj, rfl⟩
      refine ⟨Finsupp.single x 1 + Finsupp.single y 1, ⟨x, y, hadj, rfl⟩, ?_⟩
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    · rintro ⟨_, ⟨x, y, hadj, rfl⟩, rfl⟩
      refine ⟨x, y, hadj, ?_⟩
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hEq] at hmin
  obtain ⟨x, y, _, hm_eq⟩ := IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan hmin
  have hdeg2 : (Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1 : V →₀ ℕ).sum
      (fun _ c ↦ c) = 2 := by
    rw [hm_eq]; simp [deg_add_g3, Finsupp.sum_single_index]
  omega

/-- Coordinate bound on a `0`-th critical exponent of
`(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` in terms of `MvPolynomial.maxGeneratorDeg`. -/
theorem lt_maxGeneratorDeg_of_isZeroCriticalExponent_oneDim {V K : Type*} [Finite V] [Field K]
    {Δ : SimpleGraph V} {n : ℕ} {a : V →₀ ℕ}
    (ha : MvPolynomial.IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a)
    (v : V) :
    a v < MvPolynomial.maxGeneratorDeg ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) v :=
  MvPolynomial.lt_maxGeneratorDeg_of_isZeroCriticalExponent
    ((isMonomialIdeal_oneDim Δ).pow n) ha v

/-- Every coordinate of a `0`-th critical exponent of
`(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` is at most `n - 1`. -/
theorem coord_le_sub_one_of_isZeroCriticalExponent_oneDim_pow {V K : Type*} [Field K]
    {Δ : SimpleGraph V} {n : ℕ} {a : V →₀ ℕ}
    (ha : MvPolynomial.IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a)
    (v : V) : a v ≤ n - 1 :=
  Nat.le_sub_one_of_lt
    (lt_of_isZeroCriticalExponent_pow_of_isSquarefreeMonomialIdeal
      (isSquarefreeMonomialIdeal_oneDim Δ) ha v)

/-- Monomial membership in `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` for exponents supported
in `W` reduces to membership in the `n`-th power of the induced subcomplex's ideal. -/
theorem monomial_mem_oneDim_pow_iff_induce {V K : Type*} [Field K] {Δ : SimpleGraph V}
    {W : Set V} {a : V →₀ ℕ} (haW : (a.support : Set V) ⊆ W) (n : ℕ) :
    MvPolynomial.monomial a (1 : K) ∈ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n ↔
      MvPolynomial.monomial
          (a.comapDomain (Subtype.val : W → V) Subtype.val_injective.injOn) (1 : K) ∈
        ((Δ.induce W).oneDimComplex.stanleyReisnerIdeal K) ^ n := by
  rw [← comap_rename_subtype_stanleyReisnerIdeal_oneDimComplex_pow K Δ W n,
    Ideal.mem_comap, MvPolynomial.rename_monomial, mapDomain_comapDomain_subtype_eq_g3 haW]

end RemarkAndCliques

section Proposition32

/-- Universal upper bound `a_0(S / I_Δ^n) ≤ 3n - 1` for every simple graph `Δ` and `n : ℕ`. -/
theorem aZeroInvariant_oneDim_pow_le_three_mul_sub_one {V K : Type*} [Fintype V] [Field K]
    (Δ : SimpleGraph V) (n : ℕ) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) ≤
      ((3 * n - 1 : ℤ) : WithBot ℤ) := by
  refine aZeroInvariant_le_of_forall ((isMonomialIdeal_oneDim Δ).pow n) (3 * n - 1) fun a ha ↦ ?_
  have hna :=
    ((MvPolynomial.isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim Δ).pow n)).mp ha).1
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hna (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  have hle := sum_le_three_mul_sub_one_of_isZeroCriticalExponent ha
  rw [sum_cast_eq_g3]
  omega

/-- For `3 ≤ n`, `a_0(S / I_Δ^n) = 3n - 1` if and only if `4 ≤ Δ.cliqueNum`. -/
theorem aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff {V K : Type*} [Fintype V] [Field K]
    {Δ : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((3 * n - 1 : ℤ) : WithBot ℤ) ↔
      4 ≤ Δ.cliqueNum := by
  rw [aZeroInvariant_eq_coe_iff ((isMonomialIdeal_oneDim Δ).pow n) (3 * n - 1)]
  constructor
  · rintro ⟨⟨a, ha, hdeg⟩, _⟩
    rw [sum_cast_eq_g3] at hdeg
    exact four_le_cliqueNum_of_isZeroCriticalExponent_three_mul_sub_one ha (by omega)
  · intro hcl
    obtain ⟨a, ha, hdeg⟩ :=
      exists_isZeroCriticalExponent_three_mul_sub_one_of_four_le_cliqueNum (K := K) hcl hn
    refine ⟨⟨a, ha, ?_⟩, fun b hb ↦ ?_⟩
    · rw [sum_cast_eq_g3]; omega
    · have hle := sum_le_three_mul_sub_one_of_isZeroCriticalExponent hb
      rw [sum_cast_eq_g3]; omega

/-- For `3 ≤ n`, `a_0(S / I_Δ^n) = 3n - 1` if and only if `Δ` contains an induced `K_4`. -/
theorem aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff_embedding {V K : Type*} [Fintype V]
    [Field K] {Δ : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((3 * n - 1 : ℤ) : WithBot ℤ) ↔
      Nonempty ((⊤ : SimpleGraph (Fin 4)) ↪g Δ) :=
  (aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff (K := K) hn).trans
    le_cliqueNum_iff_nonempty_embedding_top

/-- When `4 ≤ Δ.cliqueNum` and `3 ≤ n`, the quotient `S / I_Δ^n` has depth `0`. -/
theorem idealOfVars_depth_oneDim_pow_eq_zero_of_four_le_cliqueNum {V K : Type*} [Finite V]
    [Field K] {Δ : SimpleGraph V} (hcl : 4 ≤ Δ.cliqueNum) {n : ℕ} (hn : 3 ≤ n) :
    (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)) = 0 := by
  have : Fintype V := Fintype.ofFinite V
  rw [← aZeroInvariant_ne_bot_iff_depth_eq_zero ((isMonomialIdeal_oneDim Δ).pow n),
    (aZeroInvariant_oneDim_pow_eq_three_mul_sub_one_iff (K := K) hn).mpr hcl]
  exact WithBot.coe_ne_bot

/-- When `Δ` contains an induced `K_4` and `3 ≤ n`, the quotient `S / I_Δ^n` has depth `0`. -/
theorem idealOfVars_depth_oneDim_pow_eq_zero_of_embedding_K4 {V K : Type*} [Finite V] [Field K]
    {Δ : SimpleGraph V} (hemb : Nonempty ((⊤ : SimpleGraph (Fin 4)) ↪g Δ)) {n : ℕ}
    (hn : 3 ≤ n) :
    (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)) = 0 :=
  idealOfVars_depth_oneDim_pow_eq_zero_of_four_le_cliqueNum
    (le_cliqueNum_iff_nonempty_embedding_top.mpr hemb) hn

/-- Sharp `n = 2` characterization: `a_0(S / I_Δ^2) = 5` if and only if `5 ≤ Δ.cliqueNum`. -/
theorem aZeroInvariant_oneDim_sq_eq_five_iff {V K : Type*} [Fintype V] [Field K]
    (Δ : SimpleGraph V) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = (5 : WithBot ℤ) ↔
      5 ≤ Δ.cliqueNum := by
  rw [show (5 : WithBot ℤ) = ((5 : ℤ) : WithBot ℤ) from rfl,
    aZeroInvariant_eq_coe_iff ((isMonomialIdeal_oneDim Δ).pow 2) 5]
  constructor
  · rintro ⟨⟨a, ha, hdeg⟩, _⟩
    rw [sum_cast_eq_g3] at hdeg
    exact five_le_cliqueNum_of_isZeroCriticalExponent_five ha (by omega)
  · intro hcl
    obtain ⟨a, ha, hdeg⟩ := exists_isZeroCriticalExponent_five_of_five_le_cliqueNum (K := K) hcl
    refine ⟨⟨a, ha, ?_⟩, fun b hb ↦ ?_⟩
    · rw [sum_cast_eq_g3]; omega
    · have hle := sum_le_three_mul_sub_one_of_isZeroCriticalExponent hb
      rw [sum_cast_eq_g3]; omega

/-- Sharp `n = 2` characterization: `a_0(S / I_Δ^2) = 5` if and only if `Δ` contains an induced
`K_5`. -/
theorem aZeroInvariant_oneDim_sq_eq_five_iff_embedding {V K : Type*} [Fintype V] [Field K]
    (Δ : SimpleGraph V) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) = (5 : WithBot ℤ) ↔
      Nonempty ((⊤ : SimpleGraph (Fin 5)) ↪g Δ) :=
  (aZeroInvariant_oneDim_sq_eq_five_iff (K := K) Δ).trans
    le_cliqueNum_iff_nonempty_embedding_top

/-- When `5 ≤ Δ.cliqueNum`, the quotient `S / I_Δ^2` has depth `0`. -/
theorem idealOfVars_depth_oneDim_sq_eq_zero_of_five_le_cliqueNum {V K : Type*} [Finite V]
    [Field K] {Δ : SimpleGraph V} (hcl : 5 ≤ Δ.cliqueNum) :
    (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2)) = 0 := by
  have : Fintype V := Fintype.ofFinite V
  rw [← aZeroInvariant_ne_bot_iff_depth_eq_zero ((isMonomialIdeal_oneDim Δ).pow 2),
    (aZeroInvariant_oneDim_sq_eq_five_iff (K := K) Δ).mpr hcl]
  exact WithBot.coe_ne_bot

/-- When `Δ` contains an induced `K_5`, the quotient `S / I_Δ^2` has depth `0`. -/
theorem idealOfVars_depth_oneDim_sq_eq_zero_of_embedding_K5 {V K : Type*} [Finite V] [Field K]
    {Δ : SimpleGraph V} (hemb : Nonempty ((⊤ : SimpleGraph (Fin 5)) ↪g Δ)) :
    (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2)) = 0 :=
  idealOfVars_depth_oneDim_sq_eq_zero_of_five_le_cliqueNum
    (le_cliqueNum_iff_nonempty_embedding_top.mpr hemb)

end Proposition32

section ConcreteVanishingAndRestriction

/-- On `K_4 = ⊤` over `Fin 4` at `n = 2`, `a_0(S / I_{K_4}^2) = -∞`. -/
theorem aZeroInvariant_top_fin_four_sq (K : Type*) [Field K] :
    aZeroInvariant K (((⊤ : SimpleGraph (Fin 4)).oneDimComplex.stanleyReisnerIdeal K) ^ 2) = ⊥ :=
  (aZeroInvariant_eq_bot_iff ((isMonomialIdeal_oneDim (⊤ : SimpleGraph (Fin 4))).pow 2)).mpr
    not_isZeroCriticalExponent_top_fin_four_sq

/-- On `K_4 = ⊤` over `Fin 4` at `n = 2`, the quotient `S / I_{K_4}^2` has positive depth. -/
theorem zero_lt_idealOfVars_depth_top_fin_four_sq (K : Type*) [Field K] :
    (0 : ℕ∞) < (MvPolynomial.idealOfVars (Fin 4) K).depth
      (ModuleCat.of (MvPolynomial (Fin 4) K)
        (MvPolynomial (Fin 4) K ⧸
          (((⊤ : SimpleGraph (Fin 4)).oneDimComplex.stanleyReisnerIdeal K) ^ 2))) :=
  (aZeroInvariant_eq_bot_iff_zero_lt_depth
    ((isMonomialIdeal_oneDim (⊤ : SimpleGraph (Fin 4))).pow 2)).mp
    (aZeroInvariant_top_fin_four_sq K)

/-- For the paw graph `graphG1` and every `n : ℕ`, `a_0(S / I_{G_1}^n) = -∞`. -/
theorem aZeroInvariant_graphG1_pow (K : Type*) [Field K] (n : ℕ) :
    aZeroInvariant K ((graphG1.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ :=
  (aZeroInvariant_eq_bot_iff ((isMonomialIdeal_oneDim graphG1).pow n)).mpr
    (not_isZeroCriticalExponent_graphG1_pow n)

/-- For the paw graph `graphG1` and every `n : ℕ`, `S / I_{G_1}^n` has positive depth. -/
theorem zero_lt_idealOfVars_depth_graphG1_pow (K : Type*) [Field K] (n : ℕ) :
    (0 : ℕ∞) < (MvPolynomial.idealOfVars (Fin 4) K).depth
      (ModuleCat.of (MvPolynomial (Fin 4) K)
        (MvPolynomial (Fin 4) K ⧸ (graphG1.oneDimComplex.stanleyReisnerIdeal K) ^ n)) :=
  (aZeroInvariant_eq_bot_iff_zero_lt_depth ((isMonomialIdeal_oneDim graphG1).pow n)).mp
    (aZeroInvariant_graphG1_pow K n)

/-- Any graph isomorphic to `graphG1` satisfies `a_0(S / I_Δ^n) = -∞` for all `n : ℕ`. -/
theorem aZeroInvariant_pow_eq_bot_of_iso_graphG1 {V K : Type*} [Fintype V] [Field K]
    {Δ : SimpleGraph V} (e : graphG1 ≃g Δ) (n : ℕ) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ :=
  (aZeroInvariant_eq_bot_iff ((isMonomialIdeal_oneDim Δ).pow n)).mpr
    (not_isZeroCriticalExponent_of_iso_graphG1 e.symm n)

/-- Any graph isomorphic to `graphG1` yields a quotient `S / I_Δ^n` of positive depth for all
`n : ℕ`. -/
theorem zero_lt_idealOfVars_depth_pow_of_iso_graphG1 {V K : Type*} [Finite V] [Field K]
    {Δ : SimpleGraph V} (e : graphG1 ≃g Δ) (n : ℕ) :
    (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)) := by
  have : Fintype V := Fintype.ofFinite V
  exact (aZeroInvariant_eq_bot_iff_zero_lt_depth ((isMonomialIdeal_oneDim Δ).pow n)).mp
    (aZeroInvariant_pow_eq_bot_of_iso_graphG1 e n)

/-- For `graphEk k` and every `k, n : ℕ`, `a_0(S / I_{E_k}^n) = -∞`. -/
theorem aZeroInvariant_graphEk_pow (K : Type*) [Field K] (k n : ℕ) :
    aZeroInvariant K (((graphEk k).oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ :=
  (aZeroInvariant_eq_bot_iff ((isMonomialIdeal_oneDim (graphEk k)).pow n)).mpr
    (not_isZeroCriticalExponent_graphEk_pow k n)

/-- For `graphEk k` and every `k, n : ℕ`, `S / I_{E_k}^n` has positive depth. -/
theorem zero_lt_idealOfVars_depth_graphEk_pow (K : Type*) [Field K] (k n : ℕ) :
    (0 : ℕ∞) < (MvPolynomial.idealOfVars (Fin (k + 2)) K).depth
      (ModuleCat.of (MvPolynomial (Fin (k + 2)) K)
        (MvPolynomial (Fin (k + 2)) K ⧸ ((graphEk k).oneDimComplex.stanleyReisnerIdeal K) ^ n)) :=
  (aZeroInvariant_eq_bot_iff_zero_lt_depth ((isMonomialIdeal_oneDim (graphEk k)).pow n)).mp
    (aZeroInvariant_graphEk_pow K k n)

/-- Any graph isomorphic to `graphEk k` satisfies `a_0(S / I_Δ^n) = -∞` for all `n : ℕ`. -/
theorem aZeroInvariant_pow_eq_bot_of_iso_graphEk {V K : Type*} [Fintype V] [Field K]
    {Δ : SimpleGraph V} {k : ℕ} (e : graphEk k ≃g Δ) (n : ℕ) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ :=
  (aZeroInvariant_eq_bot_iff ((isMonomialIdeal_oneDim Δ).pow n)).mpr
    (not_isZeroCriticalExponent_of_iso_graphEk e.symm n)

/-- Any graph isomorphic to `graphEk k` yields a quotient `S / I_Δ^n` of positive depth for all
`n : ℕ`. -/
theorem zero_lt_idealOfVars_depth_pow_of_iso_graphEk {V K : Type*} [Finite V] [Field K]
    {Δ : SimpleGraph V} {k : ℕ} (e : graphEk k ≃g Δ) (n : ℕ) :
    (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)) := by
  have : Fintype V := Fintype.ofFinite V
  exact (aZeroInvariant_eq_bot_iff_zero_lt_depth ((isMonomialIdeal_oneDim Δ).pow n)).mp
    (aZeroInvariant_pow_eq_bot_of_iso_graphEk e n)

/-- Graph isomorphism between `graphFk 1` and `graphG1`. -/
theorem graphFk_one_iso_graphG1 : Nonempty (graphFk 1 ≃g graphG1) :=
  ⟨graphFkOneIsoG1⟩

/-- For `graphFk 1` and every `n : ℕ`, `a_0(S / I_{F_1}^n) = -∞`. -/
theorem aZeroInvariant_graphFk_one_pow (K : Type*) [Field K] (n : ℕ) :
    aZeroInvariant K (((graphFk 1).oneDimComplex.stanleyReisnerIdeal K) ^ n) = ⊥ :=
  aZeroInvariant_pow_eq_bot_of_iso_graphG1 graphFkOneIsoG1.symm n

/-- For `graphFk 1` and every `n : ℕ`, `S / I_{F_1}^n` has positive depth. -/
theorem zero_lt_idealOfVars_depth_graphFk_one_pow (K : Type*) [Field K] (n : ℕ) :
    (0 : ℕ∞) < (MvPolynomial.idealOfVars (Fin 4) K).depth
      (ModuleCat.of (MvPolynomial (Fin 4) K)
        (MvPolynomial (Fin 4) K ⧸ ((graphFk 1).oneDimComplex.stanleyReisnerIdeal K) ^ n)) :=
  zero_lt_idealOfVars_depth_pow_of_iso_graphG1 graphFkOneIsoG1.symm n

/-- Restriction of a `0`-th critical exponent of `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n`
supported in `W` to the induced subgraph `Δ.induce W`. -/
theorem isZeroCriticalExponent_induce_of_subset {V K : Type*} [Field K] {Δ : SimpleGraph V}
    {W : Set V} {n : ℕ} {a : V →₀ ℕ}
    (ha : MvPolynomial.IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a)
    (haW : (a.support : Set V) ⊆ W) :
    MvPolynomial.IsZeroCriticalExponent (((Δ.induce W).oneDimComplex.stanleyReisnerIdeal K) ^ n)
      (a.comapDomain (Subtype.val : W → V) Subtype.val_injective.injOn) := by
  have h := MvPolynomial.isZeroCriticalExponent_comap_rename_subtype
    ((isMonomialIdeal_oneDim Δ).pow n) ha haW
  rwa [comap_rename_subtype_stanleyReisnerIdeal_oneDimComplex_pow K Δ W n] at h

/-- Any `0`-th critical exponent of `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` supported in `W`
has degree at most `a_0(K[x_w : w ∈ W] / I_{Δ[W]}^n)`. -/
theorem aZeroInvariant_induce_pow_ge {V K : Type*} [Field K] {Δ : SimpleGraph V}
    {W : Set V} [Fintype W] {n : ℕ} {a : V →₀ ℕ}
    (ha : MvPolynomial.IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a)
    (haW : (a.support : Set V) ⊆ W) :
    ((a.sum (fun _ k ↦ k) : ℤ) : WithBot ℤ) ≤
      aZeroInvariant K (((Δ.induce W).oneDimComplex.stanleyReisnerIdeal K) ^ n) := by
  have h := aZeroInvariant_comap_rename_subtype_ge ((isMonomialIdeal_oneDim Δ).pow n) ha haW
  rwa [comap_rename_subtype_stanleyReisnerIdeal_oneDimComplex_pow K Δ W n] at h

/-- If `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` admits a `0`-th critical exponent supported
in `W`, then the induced-subgraph quotient has depth `0`. -/
theorem idealOfVars_depth_induce_pow_eq_zero {V K : Type*} [Field K]
    {Δ : SimpleGraph V} {W : Set V} [Finite W] {n : ℕ} {a : V →₀ ℕ}
    (ha : MvPolynomial.IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a)
    (haW : (a.support : Set V) ⊆ W) :
    (MvPolynomial.idealOfVars W K).depth
      (ModuleCat.of (MvPolynomial W K)
        (MvPolynomial W K ⧸ ((Δ.induce W).oneDimComplex.stanleyReisnerIdeal K) ^ n)) = 0 := by
  have : Fintype W := Fintype.ofFinite W
  rw [← aZeroInvariant_ne_bot_iff_depth_eq_zero ((isMonomialIdeal_oneDim (Δ.induce W)).pow n)]
  exact ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe _) (aZeroInvariant_induce_pow_ge ha haW))

end ConcreteVanishingAndRestriction

section Theorem37AndProposition38AndClosing

/-- For `Δ.egirth = 3` and `3 ≤ n`, `a_0(S / I_Δ^n) = 3n - 2` if and only if `Δ.cliqueNum = 3`
and `Δ` contains an induced copy of `graphG1Prime` or `graphFk k` for some `2 ≤ k ≤ n - 1`. -/
theorem aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff {V K : Type*} [Fintype V] [Field K]
    {Δ : SimpleGraph V} (hgirth : Δ.egirth = 3) {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((3 * n - 2 : ℤ) : WithBot ℤ) ↔
      Δ.cliqueNum = 3 ∧
        (Nonempty (graphG1Prime ↪g Δ) ∨
          ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 1 ∧ Nonempty (graphFk k ↪g Δ)) := by
  rw [aZeroInvariant_eq_coe_iff ((isMonomialIdeal_oneDim Δ).pow n) (3 * n - 2),
    ← exists_isZeroCriticalExponent_three_mul_sub_two_iff (K := K) hgirth hn]
  constructor
  · rintro ⟨⟨a, ha, hdeg⟩, hmax⟩
    rw [sum_cast_eq_g3] at hdeg
    refine ⟨⟨a, ha, by omega⟩, fun b hb ↦ ?_⟩
    have hb' := hmax b hb
    rw [sum_cast_eq_g3] at hb'
    omega
  · rintro ⟨⟨a, ha, hdeg⟩, hmax⟩
    refine ⟨⟨a, ha, ?_⟩, fun b hb ↦ ?_⟩
    · rw [sum_cast_eq_g3]; omega
    · have hb' := hmax b hb
      rw [sum_cast_eq_g3]; omega

/-- For `3 ≤ n`, `a_0(S / I_Δ^n) = 3n - 2` if and only if `Δ` contains an induced copy of
`graphG1Prime` or `graphFk k` (`2 ≤ k ≤ n - 1`) and avoids `K_4`. -/
theorem aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff_embedding {V K : Type*} [Fintype V]
    [Field K] {Δ : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
        ((3 * n - 2 : ℤ) : WithBot ℤ) ↔
      (Nonempty (graphG1Prime ↪g Δ) ∨
          ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 1 ∧ Nonempty (graphFk k ↪g Δ)) ∧
        ¬ Nonempty ((⊤ : SimpleGraph (Fin 4)) ↪g Δ) := by
  by_cases hgirth : Δ.egirth = 3
  · rw [aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff (K := K) hgirth hn,
      ← le_cliqueNum_iff_nonempty_embedding_top]
    have h3 : 3 ≤ Δ.cliqueNum := three_le_cliqueNum_of_egirth_eq_three hgirth
    constructor
    · rintro ⟨hcl, hemb⟩
      exact ⟨hemb, by omega⟩
    · rintro ⟨hemb, hnot⟩
      exact ⟨by omega, hemb⟩
  · have h4 : 4 ≤ Δ.egirth := by
      have h3 : ((3 : ℕ) : ℕ∞) ≤ Δ.egirth := SimpleGraph.three_le_egirth
      rcases h : Δ.egirth with _ | m
      · exact le_top
      · rw [h] at hgirth h3
        change ((3 : ℕ) : ℕ∞) ≤ (m : ℕ∞) at h3
        have hm3 : 3 ≤ m := ENat.natCast_le_natCast.mp h3
        have hmne : m ≠ 3 := fun hm ↦ hgirth (by rw [hm]; rfl)
        exact ENat.natCast_le_natCast.mpr (show 4 ≤ m by omega)
    constructor
    · intro hval
      rw [aZeroInvariant_eq_coe_iff ((isMonomialIdeal_oneDim Δ).pow n) (3 * n - 2)] at hval
      obtain ⟨⟨a, ha, hadeg⟩, _⟩ := hval
      rw [stanleyReisnerIdeal_oneDimComplex_eq_edgeIdeal_compl_of_four_le_egirth K h4] at ha
      have hle := sum_le_two_mul_of_isZeroCriticalExponent_edgeIdeal_pow
        (indepNum_compl_le_two_of_four_le_egirth h4) ha
      rw [sum_cast_eq_g3] at hadeg
      omega
    · rintro ⟨hG1p | ⟨k, hk2, _, ⟨e⟩⟩, _⟩
      · obtain ⟨e⟩ := hG1p
        exact absurd (egirth_eq_three_of_triangle
          (e.map_rel_iff.mpr (show graphG1Prime.Adj 0 1 by decide))
          (e.map_rel_iff.mpr (show graphG1Prime.Adj 1 2 by decide))
          (e.map_rel_iff.mpr (show graphG1Prime.Adj 2 0 by decide))) hgirth
      · let v0 : Fin (k + 3) := ⟨0, by omega⟩
        let vk : Fin (k + 3) := ⟨k, by omega⟩
        let vk1 : Fin (k + 3) := ⟨k + 1, by omega⟩
        have h0k : (graphFk k).Adj v0 vk := Or.inl ⟨by dsimp [v0]; omega, le_rfl⟩
        have hkk1 : (graphFk k).Adj vk vk1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hk10 : (graphFk k).Adj vk1 v0 :=
          Or.inr (Or.inl ⟨by dsimp [v0]; omega, by dsimp [vk1]; omega⟩)
        exact absurd (egirth_eq_three_of_triangle
          (e.map_rel_iff.mpr h0k) (e.map_rel_iff.mpr hkk1) (e.map_rel_iff.mpr hk10)) hgirth

/-- For `Δ.egirth = 3` and `3 ≤ n`, if `Δ.cliqueNum = 3` and `Δ` contains an induced copy of
`graphG1Prime` or `graphFk k` (`2 ≤ k ≤ n - 1`), then `S / I_Δ^n` has depth `0`. -/
theorem idealOfVars_depth_oneDim_pow_eq_zero_of_three_mul_sub_two {V K : Type*} [Finite V]
    [Field K] {Δ : SimpleGraph V} (hgirth : Δ.egirth = 3) {n : ℕ} (hn : 3 ≤ n)
    (hcl : Δ.cliqueNum = 3)
    (hemb : Nonempty (graphG1Prime ↪g Δ) ∨
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 1 ∧ Nonempty (graphFk k ↪g Δ)) :
    (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)) = 0 := by
  have : Fintype V := Fintype.ofFinite V
  rw [← aZeroInvariant_ne_bot_iff_depth_eq_zero ((isMonomialIdeal_oneDim Δ).pow n),
    (aZeroInvariant_oneDim_pow_eq_three_mul_sub_two_iff (K := K) hgirth hn).mpr ⟨hcl, hemb⟩]
  exact WithBot.coe_ne_bot

/-- Unconditional lower bound `3n - 3 ≤ a_0(S / I_Δ^n)` for `3 ≤ n` whenever `Δ` contains an
induced copy of `graphG6` or `graphG7`. -/
theorem three_mul_sub_three_le_aZeroInvariant_of_embedding_G6_or_G7 {V K : Type*} [Fintype V]
    [Field K] {Δ : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (hemb : Nonempty (graphG6 ↪g Δ) ∨ Nonempty (graphG7 ↪g Δ)) :
    ((3 * n - 3 : ℤ) : WithBot ℤ) ≤
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) := by
  obtain ⟨a, ha, hdeg⟩ :=
    exists_isZeroCriticalExponent_three_mul_sub_three_of_embedding_G6_or_G7 (K := K) hn hemb
  have hge := aZeroInvariant_ge_of_isZeroCriticalExponent ((isMonomialIdeal_oneDim Δ).pow n) ha
  rw [sum_cast_eq_g3] at hge
  rwa [show ((a.sum (fun _ c ↦ c) : ℕ) : ℤ) = 3 * n - 3 by omega] at hge

/-- For `3 ≤ n`, an induced copy of `graphG6` or `graphG7` in `Δ` forces
`depth (S / I_Δ^n) = 0`. -/
theorem idealOfVars_depth_oneDim_pow_eq_zero_of_embedding_G6_or_G7 {V K : Type*} [Finite V]
    [Field K] {Δ : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (hemb : Nonempty (graphG6 ↪g Δ) ∨ Nonempty (graphG7 ↪g Δ)) :
    (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)) = 0 := by
  have : Fintype V := Fintype.ofFinite V
  rw [← aZeroInvariant_ne_bot_iff_depth_eq_zero ((isMonomialIdeal_oneDim Δ).pow n)]
  exact ne_of_gt
    (lt_of_lt_of_le (WithBot.bot_lt_coe _)
      (three_mul_sub_three_le_aZeroInvariant_of_embedding_G6_or_G7 (K := K) hn hemb))

/-- Sharp repaired equality for `3n - 3`: for `3 ≤ n`, if `Δ.cliqueNum ≤ 3`, `Δ` contains an
induced copy of `graphG6` or `graphG7`, and `Δ` avoids `graphG1Prime` and `graphFk k` for all
`2 ≤ k ≤ n - 1`, then `a_0(S / I_Δ^n) = 3n - 3`. -/
theorem aZeroInvariant_oneDim_pow_eq_three_mul_sub_three {V K : Type*} [Fintype V] [Field K]
    {Δ : SimpleGraph V} (hcl : Δ.cliqueNum ≤ 3) {n : ℕ} (hn : 3 ≤ n)
    (hemb : Nonempty (graphG6 ↪g Δ) ∨ Nonempty (graphG7 ↪g Δ))
    (hnoG1p : ¬ Nonempty (graphG1Prime ↪g Δ))
    (hnoFk : ∀ k : ℕ, 2 ≤ k → k ≤ n - 1 → ¬ Nonempty (graphFk k ↪g Δ)) :
    aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) =
      ((3 * n - 3 : ℤ) : WithBot ℤ) := by
  refine le_antisymm ?_
    (three_mul_sub_three_le_aZeroInvariant_of_embedding_G6_or_G7 (K := K) hn hemb)
  refine aZeroInvariant_le_of_forall ((isMonomialIdeal_oneDim Δ).pow n) (3 * n - 3) fun a ha ↦ ?_
  rw [sum_cast_eq_g3]
  have hle := sum_le_three_mul_sub_one_of_isZeroCriticalExponent ha
  by_contra hgt
  have hcases : a.sum (fun _ c ↦ c) = 3 * n - 1 ∨ a.sum (fun _ c ↦ c) = 3 * n - 2 := by omega
  rcases hcases with heq | heq
  · have h4 := four_le_cliqueNum_of_isZeroCriticalExponent_three_mul_sub_one ha heq
    omega
  · rcases exists_embedding_G1Prime_or_Fk_of_isZeroCriticalExponent_three_mul_sub_two
        hcl hn ha heq with hG1p | ⟨k, hk2, hkn, hFk⟩
    · exact hnoG1p hG1p
    · exact hnoFk k hk2 hkn hFk

/-- For any graph `Δ` on a nonempty finite vertex set and `2 ≤ n`, `a_0(S / I_Δ^n) ≠ -∞` implies
`n + 1 ≤ a_0(S / I_Δ^n)`. -/
theorem add_one_le_aZeroInvariant_pow_of_ne_bot {V K : Type*} [Fintype V] [Nonempty V] [Field K]
    (Δ : SimpleGraph V) {n : ℕ} (hn : 2 ≤ n)
    (hne : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) ≠ ⊥) :
    ((n + 1 : ℤ) : WithBot ℤ) ≤
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) :=
  add_one_le_aZeroInvariant_pow Δ hn hne

/-- For any graph `Δ` on a nonempty finite vertex set and `2 ≤ n`, `depth (S / I_Δ^n) = 0` implies
`n + 1 ≤ a_0(S / I_Δ^n)`. -/
theorem add_one_le_aZeroInvariant_pow_of_depth_eq_zero {V K : Type*} [Fintype V] [Nonempty V]
    [Field K] (Δ : SimpleGraph V) {n : ℕ} (hn : 2 ≤ n)
    (hdepth : (MvPolynomial.idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        (MvPolynomial V K ⧸ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n)) = 0) :
    ((n + 1 : ℤ) : WithBot ℤ) ≤
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) :=
  add_one_le_aZeroInvariant_pow Δ hn
    ((aZeroInvariant_ne_bot_iff_depth_eq_zero ((isMonomialIdeal_oneDim Δ).pow n)).mpr hdepth)

end Theorem37AndProposition38AndClosing

end Papers.arxiv_2112_04844
