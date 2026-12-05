module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "On
   unit-regular elements in various monoids of transformations", arXiv:2102.10282,
   https://arxiv.org/abs/2102.10282. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10282.PartitionTransformation

/-!
# Regular and Unit-Regular Elements in Partition Submonoids

This module formalizes under standard Lean axioms the regularity and unit-regularity
characterizations for the partition-transformation submonoids $\Sigma(X, \mathcal{P})$
(`sigmaMonoid`), $\Gamma(X, \mathcal{P})$ (`gammaMonoid`), and $T_{E^*}(X)$ (`doubleEquivMonoid`)
over arbitrary universe-polymorphic indexed partitions `(hP : IndexedPartition P)`:

1. **Submonoid $\Sigma(X, \mathcal{P})$**:
   - The character monoid homomorphism
     `sigmaCharSurjectiveHom hP : sigmaMonoid hP →* surjectiveMonoid I`.
   - Characterization of von Neumann regular elements in $\Sigma(X, \mathcal{P})$ via regularity of
     $\chi^{(f)}$ in $\Gamma(I)$ (`isVonNeumannRegularElem_sigmaMonoid_iff`) and via bijectivity of
     $\chi^{(f)}$ (`isVonNeumannRegularElem_sigmaMonoid_iff_bijective_charMap`).
   - Bijectivity of $\chi^{(f)}$ for unit-regular elements of $\Sigma(X, \mathcal{P})$
     (`charMap_mem_permMonoid_of_isUnitRegularElem_sigmaMonoid`,
     `bijective_charMap_of_isUnitRegularElem_sigmaMonoid`).
   - Unconditional characterization of unit-regular elements in $\Sigma(X, \mathcal{P})$ via
     injectivity of $\chi^{(f)}$, block-cardinality preservation, and blockwise semi-balance
     (`isUnitRegularElem_sigmaMonoid_iff`, `isUnitRegularElem_sigmaMonoid_iff'`).
2. **Submonoid $\Gamma(X, \mathcal{P})$**:
   - Characterization of von Neumann regular elements in $\Gamma(X, \mathcal{P})$ via injective
     induced block maps over $\mathrm{im}(\chi^{(f)})$
     (`isVonNeumannRegularElem_gammaMonoid_iff`), and coincidence of regularity with
     unit-regularity when $X$ is finite
     (`isUnitRegularElem_gammaMonoid_iff_isVonNeumannRegularElem_of_finite`).
   - Unconditional forward necessity for unit-regular elements in $\Gamma(X, \mathcal{P})$
     (`isUnitRegularElem_gammaMonoid_imp`), sharp fiberwise characterization for arbitrary
     partitions (`isUnitRegularElem_gammaMonoid_iff`), two-condition equivalences under
     `[Finite I]`, `[Finite X]`, and `hP.setoid.IsUniform`
     (`isUnitRegularElem_gammaMonoid_iff_of_finite_index`,
     `isUnitRegularElem_gammaMonoid_iff_of_finite`,
     `isUnitRegularElem_gammaMonoid_iff_of_isUniform`), and an explicit infinite non-uniform
     counterexample to the unamended converse
     (`exists_not_isUnitRegularElem_gammaMonoid_of_charMap_cond`).
3. **Submonoid $T_{E^*}(X)$**:
   - The character monoid homomorphism
     `doubleEquivCharInjectiveHom hP : doubleEquivMonoid hP →* injectiveMonoid I` and
     characterizations of von Neumann regular elements in $T_{E^*}(X)$ via surjectivity and
     bijectivity of $\chi^{(f)}$
     (`isVonNeumannRegularElem_doubleEquivMonoid_iff_surjective_charMap`,
     `isVonNeumannRegularElem_doubleEquivMonoid_iff_bijective_charMap`,
     `isVonNeumannRegularElem_doubleEquivMonoid_iff`).
   - Unconditional characterization of unit-regular elements in $T_{E^*}(X)$ via surjectivity of
     $\chi^{(f)}$, block-cardinality preservation, and blockwise semi-balance
     (`isUnitRegularElem_doubleEquivMonoid_iff`, `isUnitRegularElem_doubleEquivMonoid_iff'`).

## Main declarations

- `Papers.arxiv_2102_10282.sigmaCharSurjectiveHom`,
  `Papers.arxiv_2102_10282.isVonNeumannRegularElem_sigmaMonoid_iff`,
  `Papers.arxiv_2102_10282.isVonNeumannRegularElem_sigmaMonoid_iff_bijective_charMap`,
  `Papers.arxiv_2102_10282.bijective_charMap_of_isUnitRegularElem_sigmaMonoid`,
  `Papers.arxiv_2102_10282.charMap_mem_permMonoid_of_isUnitRegularElem_sigmaMonoid`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_sigmaMonoid_iff`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_sigmaMonoid_iff'`.
- `Papers.arxiv_2102_10282.isVonNeumannRegularElem_gammaMonoid_iff`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_gammaMonoid_iff_isVonNeumannRegularElem_of_finite`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_gammaMonoid_imp`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_gammaMonoid_iff`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_gammaMonoid_iff_of_finite_index`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_gammaMonoid_iff_of_finite`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_gammaMonoid_iff_of_isUniform`,
  `Papers.arxiv_2102_10282.exists_not_isUnitRegularElem_gammaMonoid_of_charMap_cond`,
  `Papers.arxiv_2102_10282.not_char_unit_reg_gamma_unrestricted`.
- `Papers.arxiv_2102_10282.doubleEquivCharInjectiveHom`,
  `Papers.arxiv_2102_10282.isVonNeumannRegularElem_doubleEquivMonoid_iff`,
  `Papers.arxiv_2102_10282.isVonNeumannRegularElem_doubleEquivMonoid_iff_surjective_charMap`,
  `Papers.arxiv_2102_10282.isVonNeumannRegularElem_doubleEquivMonoid_iff_bijective_charMap`,
  `Papers.arxiv_2102_10282.bijective_charMap_of_isUnitRegularElem_doubleEquivMonoid`,
  `Papers.arxiv_2102_10282.charMap_mem_permMonoid_of_isUnitRegularElem_doubleEquivMonoid`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_doubleEquivMonoid_iff`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_doubleEquivMonoid_iff'`.

## Source correspondence

From `main.tex` (`arXiv:2102.10282`):
- Section 1, Introduction (line 91), and Section 5 (lines 569, 585):
  - Regular elements in $\Gamma(X, \mathcal{P})$ (`\cite[Theorem 5.5]{shubh-c21}`):
    `isVonNeumannRegularElem_gammaMonoid_iff`.
  - Coincidence $\mathrm{reg}(\Gamma(X, \mathcal{P})) = \mathrm{ureg}(\Gamma(X, \mathcal{P}))$ for
    finite $X$ (`\cite[Proposition 5.8]{shubh-c21}`, line 569):
    `isUnitRegularElem_gammaMonoid_iff_isVonNeumannRegularElem_of_finite`.
  - Regular elements in $T_{E^*}(X)$ (`\cite[Theorem 3.1]{ldeng-s10}`, line 91):
    `isVonNeumannRegularElem_doubleEquivMonoid_iff_surjective_charMap`,
    `isVonNeumannRegularElem_doubleEquivMonoid_iff_bijective_charMap`,
    `isVonNeumannRegularElem_doubleEquivMonoid_iff`.
- Section 5, Unit-regular elements in $\Sigma(X, \mathcal{P})$, $\Gamma(X, \mathcal{P})$, and
  $T_{E^*}(X)$:
  - Proposition 5.1 (``, lines 483–504):
    `sigmaCharSurjectiveHom`, `isVonNeumannRegularElem_sigmaMonoid_iff`,
    `isVonNeumannRegularElem_sigmaMonoid_iff_bijective_charMap`.
  - Corollary 5.2 (``, lines 509–515):
    `charMap_mem_permMonoid_of_isUnitRegularElem_sigmaMonoid`,
    `bijective_charMap_of_isUnitRegularElem_sigmaMonoid`.
  - Proposition 5.4 (lines 533–559):
    `isUnitRegularElem_sigmaMonoid_iff`, `isUnitRegularElem_sigmaMonoid_iff'`.
  - Proposition 5.5 (lines 571–590):
    `isUnitRegularElem_gammaMonoid_imp`, `isUnitRegularElem_gammaMonoid_iff`,
    `isUnitRegularElem_gammaMonoid_iff_of_finite_index`,
    `isUnitRegularElem_gammaMonoid_iff_of_finite`,
    `isUnitRegularElem_gammaMonoid_iff_of_isUniform`,
    `exists_not_isUnitRegularElem_gammaMonoid_of_charMap_cond`,
    `not_char_unit_reg_gamma_unrestricted`.
  - Proposition 5.6 (lines 599–625):
    `isUnitRegularElem_doubleEquivMonoid_iff`, `isUnitRegularElem_doubleEquivMonoid_iff'`.

## Formalization notes

In `main.tex` (`arXiv:2102.10282`), Section 5, Proposition 5.5
(lines 571–590), the converse proof at line 589 invokes Theorem 4.4 (``)
to deduce $f \in \mathrm{ureg}(T(X, \mathcal{P}))$ from $\chi^{(f)} \in \mathrm{ureg}(T(I))$ and
the existence of an injective block map $f_i : X_i \to X_j$ for each $j \in I\chi^{(f)}$. Note
that in Propositions 5.4 and 5.6, $\chi^{(f)}$ is bijective on $I$, so both
$I \setminus T_{\chi^{(f)}}$ and $I \setminus I\chi^{(f)}$ are empty and those equivalences hold
unconditionally for all $X$, $I$, and $\mathcal{P}$. In Proposition 5.5, however, $\chi^{(f)}$
need not be bijective: the forward direction holds unconditionally
(`isUnitRegularElem_gammaMonoid_imp`), as does the two-condition equivalence when $I$ is finite
(`isUnitRegularElem_gammaMonoid_iff_of_finite_index`), $X$ is finite
(`isUnitRegularElem_gammaMonoid_iff_of_finite`), or $\mathcal{P}$ is uniform
(`isUnitRegularElem_gammaMonoid_iff_of_isUniform`), whereas for infinite index sets with varying
block cardinalities `exists_not_isUnitRegularElem_gammaMonoid_of_charMap_cond` exhibits an element
$f \in \Gamma(X, \mathcal{P})$ on a countable nonempty set satisfying both conditions (i) and (ii)
of Proposition 5.5 with $f \notin \mathrm{ureg}(\Gamma(X, \mathcal{P}))$. Theorem
`isUnitRegularElem_gammaMonoid_iff` establishes the exact fiberwise condition for arbitrary
partitions.
-/

@[expose] public section

namespace Papers.arxiv_2102_10282

universe u v

/-! ### 1. Bijective-Character Bridge for Partition Unit-Regularity -/

section BijectiveCharBridge

private lemma isUnitRegularElem_partitionMonoid_iff_of_bijective_charMap
    {X : Type u} {I : Type v} {P : I → Set X} (hP : IndexedPartition P)
    {f : partitionMonoid hP} (hbij : Function.Bijective (charMap hP f.1).unop) :
    Monoid.IsUnitRegularElem f ↔
      ∀ i : I,
        Cardinal.mk (P i) = Cardinal.mk (P ((charMap hP f.1).unop i)) ∧
          Function.collapseCard (blockMap hP f.2 i) =
            Function.deficitCard (blockMap hP f.2 i) := by
  refine ⟨fun hf i ↦ ?_, fun hcond ↦ ?_⟩
  · obtain ⟨T, hT, hblocks, _⟩ := (isUnitRegularElem_partitionMonoid_iff hP).mp hf
    obtain ⟨i', hi'eq, hi'T⟩ := (Setoid.isTransversal_iff_existsUnique_rel.mp hT i).exists
    have hi : i' = i := hbij.1 hi'eq
    have hb := hblocks i (hi ▸ hi'T)
    exact ⟨hb.1, hb.2.2⟩
  · refine (isUnitRegularElem_partitionMonoid_iff hP).mpr
      ⟨Set.univ, ?_, fun i _ ↦ ⟨(hcond i).1, ?_, (hcond i).2⟩, fun k ↦ ?_⟩
    · exact Setoid.isTransversal_iff_existsUnique_rel.mpr fun m ↦
        ⟨m, ⟨rfl, Set.mem_univ m⟩, fun i ⟨him, _⟩ ↦ hbij.1 him⟩
    · refine Set.Subset.antisymm (fun y hy ↦ ?_) ?_
      · exact ⟨image_block_subset_charMap hP f.2 i hy, let ⟨x, _, hxy⟩ := hy; ⟨x, hxy⟩⟩
      · rintro y ⟨hyP, x, rfl⟩
        have hxP : f.1.unop x ∈ P ((charMap hP f.1).unop (hP.index x)) :=
          image_block_subset_charMap hP f.2 (hP.index x) ⟨x, hP.mem_index x, rfl⟩
        have hchar : (charMap hP f.1).unop (hP.index x) = (charMap hP f.1).unop i :=
          hP.eq_of_mem hxP hyP
        have hidx : hP.index x = i := hbij.1 hchar
        exact ⟨x, hP.mem_iff_index_eq.mpr hidx, rfl⟩
    · have hempty :
          {j : I | j ∉ (Set.univ : Set I) ∧ Cardinal.mk (P j) = Cardinal.mk (P k)} =
            {j : I | j ∉ Set.range (charHom hP f).unop ∧
              Cardinal.mk (P j) = Cardinal.mk (P k)} := by
        ext j
        exact ⟨fun ⟨hj, _⟩ ↦ (hj (Set.mem_univ j)).elim,
          fun ⟨hj, _⟩ ↦ (hj (hbij.2 j)).elim⟩
      rw [hempty]

end BijectiveCharBridge

/-! ### 2. Regular and Unit-Regular Elements in $\Sigma(X, \mathcal{P})$ -/

section SigmaMonoid

/-- The character monoid homomorphism $\chi : \Sigma(X, \mathcal{P}) \to \Gamma(I)$ sending each
$f \in \Sigma(X, \mathcal{P})$ to its surjective character self-map $\chi^{(f)} \in \Gamma(I)$. -/
def sigmaCharSurjectiveHom {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) : sigmaMonoid hP →* surjectiveMonoid I where
  toFun f :=
    ⟨charMap hP f.1,
      (mem_sigmaMonoid_iff_surjective_charMap hP
        (sigmaMonoid_le_partitionMonoid hP f.2)).mp f.2⟩
  map_one' := Subtype.ext (charMap_one hP)
  map_mul' f g := Subtype.ext
    (charMap_mul hP (sigmaMonoid_le_partitionMonoid hP f.2)
      (sigmaMonoid_le_partitionMonoid hP g.2))

/-- Definitional unfolding of `sigmaCharSurjectiveHom`. -/
lemma sigmaCharSurjectiveHom_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : sigmaMonoid hP) :
    sigmaCharSurjectiveHom hP f =
      ⟨charMap hP f.1,
        (mem_sigmaMonoid_iff_surjective_charMap hP
          (sigmaMonoid_le_partitionMonoid hP f.2)).mp f.2⟩ := rfl

/-- Underlying transformation of `sigmaCharSurjectiveHom hP f` in `Semigroup.EndRight I`. -/
@[simp, grind =]
theorem sigmaCharSurjectiveHom_coe_apply {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : sigmaMonoid hP) :
    (sigmaCharSurjectiveHom hP f : Semigroup.EndRight I) = charMap hP f.1 := rfl

/-- An element $f \in \Sigma(X, \mathcal{P})$ is von Neumann regular in $\Sigma(X, \mathcal{P})$ if
and only if its character $\chi^{(f)}$ is von Neumann regular in $\Gamma(I)$. -/
theorem isVonNeumannRegularElem_sigmaMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : sigmaMonoid hP} :
    IsVonNeumannRegularElem f ↔ IsVonNeumannRegularElem (sigmaCharSurjectiveHom hP f) := by
  classical
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨sigmaCharSurjectiveHom hP g, ?_⟩, fun hreg ↦ ?_⟩
  · change sigmaCharSurjectiveHom hP f * sigmaCharSurjectiveHom hP g *
        sigmaCharSurjectiveHom hP f = sigmaCharSurjectiveHom hP f
    rw [← map_mul, ← map_mul, hg.eq]
  · have hfP : f.1 ∈ partitionMonoid hP := sigmaMonoid_le_partitionMonoid hP f.2
    have hbij : Function.Bijective (charMap hP f.1).unop :=
      isVonNeumannRegularElem_surjectiveMonoid_iff_bijective.mp hreg
    let e : I ≃ I := Equiv.ofBijective (charMap hP f.1).unop hbij
    let gFun : X → X := fun y ↦
      if hy : y ∈ Set.range f.1.unop then Classical.choose hy
      else hP.some (e.symm (hP.index y))
    have hgFun_index : ∀ y : X, hP.index (gFun y) = e.symm (hP.index y) := fun y ↦ by
      by_cases hy : y ∈ Set.range f.1.unop
      · have hspec : f.1.unop (Classical.choose hy) = y := Classical.choose_spec hy
        have hchar : e (hP.index (Classical.choose hy)) = hP.index y := by
          change (charMap hP f.1).unop (hP.index (Classical.choose hy)) = hP.index y
          rw [charMap_apply_of_mem hP hfP (hP.mem_index (Classical.choose hy)), hspec]
        simp only [gFun, hy, ↓reduceDIte]
        exact e.eq_symm_apply.mpr hchar
      · simp only [gFun, hy, ↓reduceDIte, hP.index_some]
    let g : Semigroup.EndRight X := Semigroup.EndRight.of X gFun
    have hgP : g ∈ partitionMonoid hP :=
      (mem_partitionMonoid_iff_setoid_rel hP).mpr fun x y hxy ↦ by
        change hP.index (gFun x) = hP.index (gFun y)
        rw [hgFun_index, hgFun_index]
        exact congrArg e.symm hxy
    have hgSigma : g ∈ sigmaMonoid hP := by
      refine (mem_sigmaMonoid_iff_surjective_charMap hP hgP).mpr fun i ↦ ⟨e i, ?_⟩
      change hP.index (gFun (hP.some (e i))) = i
      rw [hgFun_index, hP.index_some, e.symm_apply_apply]
    refine ⟨⟨g, hgSigma⟩, Subtype.ext (Semigroup.EndRight.ext fun x ↦ ?_)⟩
    have hy : f.1.unop x ∈ Set.range f.1.unop := ⟨x, rfl⟩
    change f.1.unop (gFun (f.1.unop x)) = f.1.unop x
    simp only [gFun, hy, ↓reduceDIte]
    exact Classical.choose_spec hy

/-- An element $f \in \Sigma(X, \mathcal{P})$ is von Neumann regular in $\Sigma(X, \mathcal{P})$ if
and only if its character $\chi^{(f)}$ is bijective on $I$. -/
theorem isVonNeumannRegularElem_sigmaMonoid_iff_bijective_charMap {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : sigmaMonoid hP} :
    IsVonNeumannRegularElem f ↔ Function.Bijective (charMap hP f.1).unop :=
  (isVonNeumannRegularElem_sigmaMonoid_iff hP).trans
    isVonNeumannRegularElem_surjectiveMonoid_iff_bijective

/-- Every unit-regular element $f \in \Sigma(X, \mathcal{P})$ has bijective character $\chi^{(f)}$
on $I$. -/
theorem bijective_charMap_of_isUnitRegularElem_sigmaMonoid {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : sigmaMonoid hP}
    (hf : Monoid.IsUnitRegularElem f) :
    Function.Bijective (charMap hP f.1).unop :=
  (isVonNeumannRegularElem_sigmaMonoid_iff_bijective_charMap hP).mp hf.isVonNeumannRegularElem

/-- If $f \in \Sigma(X, \mathcal{P})$ is unit-regular in $\Sigma(X, \mathcal{P})$, then its
character $\chi^{(f)}$ belongs to the symmetric group $S(I)$ (`permMonoid I`). -/
theorem charMap_mem_permMonoid_of_isUnitRegularElem_sigmaMonoid {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : sigmaMonoid hP}
    (hf : Monoid.IsUnitRegularElem f) :
    charMap hP f.1 ∈ permMonoid I :=
  mem_permMonoid_iff.mpr (bijective_charMap_of_isUnitRegularElem_sigmaMonoid hP hf)

/-- Unconditional characterization of unit-regular elements in $\Sigma(X, \mathcal{P})$: an element
$f \in \Sigma(X, \mathcal{P})$ is unit-regular if and only if $\chi^{(f)} \in \Omega(I)$ and for
every $i \in I$, $|P_i| = |P_{\chi^{(f)}(i)}|$ and $\mathrm{c}(f_i) = \mathrm{d}(f_i)$. -/
theorem isUnitRegularElem_sigmaMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : sigmaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      charMap hP f.1 ∈ injectiveMonoid I ∧
        ∀ i : I,
          Cardinal.mk (P i) = Cardinal.mk (P ((charMap hP f.1).unop i)) ∧
            Function.collapseCard (blockMap hP (sigmaMonoid_le_partitionMonoid hP f.2) i) =
              Function.deficitCard (blockMap hP (sigmaMonoid_le_partitionMonoid hP f.2) i) := by
  have hfP : f.1 ∈ partitionMonoid hP := sigmaMonoid_le_partitionMonoid hP f.2
  have hsurj : Function.Surjective (charMap hP f.1).unop :=
    (mem_sigmaMonoid_iff_surjective_charMap hP hfP).mp f.2
  refine ⟨fun hf ↦ ?_, fun ⟨hinj, hcond⟩ ↦ ?_⟩
  · have hbij : Function.Bijective (charMap hP f.1).unop :=
      bijective_charMap_of_isUnitRegularElem_sigmaMonoid hP hf
    have hf_part : Monoid.IsUnitRegularElem (⟨f.1, hfP⟩ : partitionMonoid hP) :=
      (isUnitRegularElem_iff_in_partitionMonoid hP (partitionPermMonoid_le_sigmaMonoid hP)
        (sigmaMonoid_le_partitionMonoid hP)).mp hf
    exact ⟨hbij.1,
      (isUnitRegularElem_partitionMonoid_iff_of_bijective_charMap hP hbij).mp hf_part⟩
  · have hbij : Function.Bijective (charMap hP f.1).unop := ⟨hinj, hsurj⟩
    have hf_part : Monoid.IsUnitRegularElem (⟨f.1, hfP⟩ : partitionMonoid hP) :=
      (isUnitRegularElem_partitionMonoid_iff_of_bijective_charMap hP hbij).mpr hcond
    exact (isUnitRegularElem_iff_in_partitionMonoid hP (partitionPermMonoid_le_sigmaMonoid hP)
      (sigmaMonoid_le_partitionMonoid hP)).mpr hf_part

/-- Two-index phrasing of the unit-regularity characterization in $\Sigma(X, \mathcal{P})$:
$f \in \Sigma(X, \mathcal{P})$ is unit-regular if and only if $\chi^{(f)} \in \Omega(I)$,
$|P_i| = |P_j|$ whenever $\chi^{(f)}(i) = j$, and $\mathrm{c}(f_i) = \mathrm{d}(f_i)$ for every
$i \in I$. -/
theorem isUnitRegularElem_sigmaMonoid_iff' {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : sigmaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      charMap hP f.1 ∈ injectiveMonoid I ∧
        (∀ i j : I, (charMap hP f.1).unop i = j → Cardinal.mk (P i) = Cardinal.mk (P j)) ∧
          ∀ i : I,
            Function.collapseCard (blockMap hP (sigmaMonoid_le_partitionMonoid hP f.2) i) =
              Function.deficitCard (blockMap hP (sigmaMonoid_le_partitionMonoid hP f.2) i) := by
  rw [isUnitRegularElem_sigmaMonoid_iff hP]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun i _ hij ↦ hij ▸ (h i).1, fun i ↦ (h i).2⟩,
    fun ⟨hcard, hcol⟩ i ↦ ⟨hcard i _ rfl, hcol i⟩⟩

end SigmaMonoid

/-! ### 3. Regular and Unit-Regular Elements in $\Gamma(X, \mathcal{P})$ -/

section GammaMonoid

private lemma gamma_block_cond_iff_injective {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : gammaMonoid hP} {i : I} :
    (Cardinal.mk (P i) = Cardinal.mk (P ((charMap hP f.1).unop i)) ∧
      f.1.unop '' (P i) = P ((charMap hP f.1).unop i) ∩ Set.range f.1.unop ∧
        Function.collapseCard (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) =
          Function.deficitCard (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i)) ↔
      Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) := by
  have hfP : f.1 ∈ partitionMonoid hP := gammaMonoid_le_partitionMonoid hP f.2
  have hsurj : Function.Surjective (blockMap hP hfP i) :=
    (mem_gammaMonoid_iff_forall_surjective_blockMap hP hfP).mp f.2 i
  have hdef : Function.deficitCard (blockMap hP hfP i) = 0 :=
    surjective_iff_deficitCard_eq_zero.mp hsurj
  refine ⟨fun ⟨_, _, hcol⟩ ↦ injective_iff_collapseCard_eq_zero.mpr (hcol.trans hdef),
    fun hinj ↦ ?_⟩
  have himg_eq : f.1.unop '' (P i) = P ((charMap hP f.1).unop i) :=
    (surjective_blockMap_iff hP hfP).mp hsurj
  refine ⟨Cardinal.mk_congr (Equiv.ofBijective (blockMap hP hfP i) ⟨hinj, hsurj⟩), ?_,
    (injective_iff_collapseCard_eq_zero.mp hinj).trans hdef.symm⟩
  rw [himg_eq]
  refine Set.Subset.antisymm (fun y hy ↦ ⟨hy, ?_⟩) Set.inter_subset_left
  obtain ⟨x, _, rfl⟩ := himg_eq.symm ▸ hy
  exact ⟨x, rfl⟩

private lemma gamma_range_cond_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : gammaMonoid hP} :
    (∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
      Cardinal.mk (P i) = Cardinal.mk (P j) ∧
        f.1.unop '' (P i) = P j ∩ Set.range f.1.unop ∧
          Function.collapseCard (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) =
            Function.deficitCard (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i)) ↔
      ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
        (charMap hP f.1).unop i = j ∧
          Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) := by
  have hfP : f.1 ∈ partitionMonoid hP := gammaMonoid_le_partitionMonoid hP f.2
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨i, hcard, himg, hcol⟩ := h j hj
    obtain ⟨k, rfl⟩ := hj
    have hsome_img : f.1.unop (hP.some k) ∈ f.1.unop '' (P i) :=
      himg.symm ▸ ⟨image_block_subset_charMap hP hfP k ⟨hP.some k, hP.some_mem k, rfl⟩,
        hP.some k, rfl⟩
    have hij : (charMap hP f.1).unop i = (charMap hP f.1).unop k :=
      hP.eq_of_mem (image_block_subset_charMap hP hfP i hsome_img)
        (image_block_subset_charMap hP hfP k ⟨hP.some k, hP.some_mem k, rfl⟩)
    refine ⟨i, hij, (gamma_block_cond_iff_injective hP).mp ⟨?_, ?_, hcol⟩⟩
    · rwa [hij]
    · rwa [hij]
  · obtain ⟨i, hij, hinj⟩ := h j hj
    obtain ⟨hcard, himg, hcol⟩ := (gamma_block_cond_iff_injective hP).mpr hinj
    refine ⟨i, ?_, ?_, hcol⟩
    · rwa [hij] at hcard
    · rwa [hij] at himg

/-- An element $f \in \Gamma(X, \mathcal{P})$ is von Neumann regular in $\Gamma(X, \mathcal{P})$ if
and only if for every $j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with
$\chi^{(f)}(i) = j$ such that the induced block map $f_i : P_i \to P_j$ is injective. -/
theorem isVonNeumannRegularElem_gammaMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : gammaMonoid hP} :
    IsVonNeumannRegularElem f ↔
      ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
        (charMap hP f.1).unop i = j ∧
          Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) := by
  classical
  have hfP : f.1 ∈ partitionMonoid hP := gammaMonoid_le_partitionMonoid hP f.2
  have hf_surj : ∀ m : I, Function.Surjective (blockMap hP hfP m) :=
    (mem_gammaMonoid_iff_forall_surjective_blockMap hP hfP).mp f.2
  refine ⟨fun ⟨g, hg⟩ j ⟨k, hk⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · have hgP : g.1 ∈ partitionMonoid hP := gammaMonoid_le_partitionMonoid hP g.2
    have hg_surj : ∀ m : I, Function.Surjective (blockMap hP hgP m) :=
      (mem_gammaMonoid_iff_forall_surjective_blockMap hP hgP).mp g.2
    have hfgf : ∀ x : X, f.1.unop (g.1.unop (f.1.unop x)) = f.1.unop x := fun x ↦
      congrArg (fun m : gammaMonoid hP ↦ m.1.unop x) hg.eq
    have himg_k : f.1.unop '' (P k) = P j :=
      hk ▸ (surjective_blockMap_iff hP hfP).mp (hf_surj k)
    have hfg_on_Pj : ∀ {y : X}, y ∈ P j → f.1.unop (g.1.unop y) = y := fun {y} hy ↦ by
      obtain ⟨z, _, rfl⟩ := himg_k.symm ▸ hy
      exact hfgf z
    let i : I := (charMap hP g.1).unop j
    have himg_g : g.1.unop '' (P j) = P i :=
      (surjective_blockMap_iff hP hgP).mp (hg_surj j)
    have hgy₀_mem : g.1.unop (hP.some j) ∈ P i :=
      himg_g ▸ ⟨hP.some j, hP.some_mem j, rfl⟩
    have hchar_i : (charMap hP f.1).unop i = j := by
      rw [charMap_apply_of_mem hP hfP hgy₀_mem, hfg_on_Pj (hP.some_mem j), hP.index_some]
    refine ⟨i, hchar_i, (injective_blockMap_iff hP hfP).mpr fun x₁ hx₁ x₂ hx₂ heq ↦ ?_⟩
    obtain ⟨y₁, hy₁, rfl⟩ := himg_g.symm ▸ hx₁
    obtain ⟨y₂, hy₂, rfl⟩ := himg_g.symm ▸ hx₂
    have hy_eq : y₁ = y₂ :=
      (hfg_on_Pj hy₁).symm.trans (heq.trans (hfg_on_Pj hy₂))
    exact congrArg g.1.unop hy_eq
  · let R : Set I := Set.range (charMap hP f.1).unop
    let ψ : I → I := fun j ↦
      if hj : j ∈ R then Classical.choose (hcond j hj) else j
    let gBlock : ∀ j : I, P j ≃ P (ψ j) := fun j ↦
      if hj : j ∈ R then
        let i : I := Classical.choose (hcond j hj)
        have hspec := Classical.choose_spec (hcond j hj)
        have hψ : ψ j = i := dite_eq_left hj
        let e_i : P i ≃ P ((charMap hP f.1).unop i) :=
          Equiv.ofBijective (blockMap hP hfP i) ⟨hspec.2, hf_surj i⟩
        let castDom : P (ψ j) ≃ P i :=
          { toFun := fun x ↦ ⟨x.1, hψ ▸ x.2⟩
            invFun := fun x ↦ ⟨x.1, hψ.symm ▸ x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let castCod : P ((charMap hP f.1).unop i) ≃ P j :=
          { toFun := fun y ↦ ⟨y.1, hspec.1 ▸ y.2⟩
            invFun := fun y ↦ ⟨y.1, hspec.1.symm ▸ y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        (castDom.trans (e_i.trans castCod)).symm
      else
        have hψ : ψ j = j := dite_eq_right hj
        { toFun := fun ⟨y, hy⟩ ↦ ⟨y, by rwa [hψ]⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨y, by rwa [← hψ]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    let gFun : X → X := fun x ↦ (gBlock (hP.index x) ⟨x, hP.mem_index x⟩).1
    have hgFun_apply : ∀ {j : I} (x : P j), gFun x.1 = (gBlock j x).1 := by
      intro j ⟨x, hx⟩
      have hj : hP.index x = j := hP.mem_iff_index_eq.mp hx
      subst hj
      rfl
    have hgFun_img : ∀ j : I, gFun '' (P j) = P (ψ j) := fun j ↦ by
      refine Set.ext fun z ↦ ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        rw [hgFun_apply ⟨x, hx⟩]
        exact (gBlock j ⟨x, hx⟩).2
      · let x : P j := (gBlock j).symm ⟨z, hz⟩
        refine ⟨x.1, x.2, ?_⟩
        rw [hgFun_apply x]
        exact congrArg Subtype.val ((gBlock j).apply_symm_apply ⟨z, hz⟩)
    let g : Semigroup.EndRight X := Semigroup.EndRight.of X gFun
    have hgP : g ∈ partitionMonoid hP := fun j ↦ ⟨ψ j, (hgFun_img j).le⟩
    have hgGamma : g ∈ gammaMonoid hP := ⟨hgP, fun j ↦ ⟨ψ j, hgFun_img j⟩⟩
    refine ⟨⟨g, hgGamma⟩, Subtype.ext (Semigroup.EndRight.ext fun z ↦ ?_)⟩
    let j : I := (charMap hP f.1).unop (hP.index z)
    have hjR : j ∈ R := ⟨hP.index z, rfl⟩
    have hfz_mem : f.1.unop z ∈ P j :=
      image_block_subset_charMap hP hfP (hP.index z) ⟨z, hP.mem_index z, rfl⟩
    change f.1.unop (gFun (f.1.unop z)) = f.1.unop z
    rw [hgFun_apply ⟨f.1.unop z, hfz_mem⟩]
    let i : I := Classical.choose (hcond j hjR)
    have hspec := Classical.choose_spec (hcond j hjR)
    let e_i : P i ≃ P ((charMap hP f.1).unop i) :=
      Equiv.ofBijective (blockMap hP hfP i) ⟨hspec.2, hf_surj i⟩
    have hgBlock_on :
        (gBlock j ⟨f.1.unop z, hfz_mem⟩).1 =
          (e_i.symm ⟨f.1.unop z, hspec.1.symm ▸ hfz_mem⟩).1 := by
      dsimp only [gBlock]
      rw [dite_eq_left hjR]
      rfl
    rw [hgBlock_on]
    exact congrArg Subtype.val (e_i.apply_symm_apply ⟨f.1.unop z, hspec.1.symm ▸ hfz_mem⟩)

/-- Forward necessity for unit-regular elements in $\Gamma(X, \mathcal{P})$: if
$f \in \Gamma(X, \mathcal{P})$ is unit-regular, then $\chi^{(f)}$ is unit-regular in $T(I)$ and
for every $j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with $\chi^{(f)}(i) = j$ and
$f_i : P_i \to P_j$ injective. -/
theorem isUnitRegularElem_gammaMonoid_imp {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : gammaMonoid hP} (hf : Monoid.IsUnitRegularElem f) :
    Monoid.IsUnitRegularElem (charMap hP f.1) ∧
      ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
        (charMap hP f.1).unop i = j ∧
          Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) := by
  have hf_part :
      Monoid.IsUnitRegularElem
        (Submonoid.inclusion (gammaMonoid_le_partitionMonoid hP) f) :=
    (isUnitRegularElem_iff_in_partitionMonoid hP (partitionPermMonoid_le_gammaMonoid hP)
      (gammaMonoid_le_partitionMonoid hP)).mp hf
  exact ⟨isUnitRegularElem_charHom hP hf_part,
    (isVonNeumannRegularElem_gammaMonoid_iff hP).mp hf.isVonNeumannRegularElem⟩

/-- Sharp general characterization of unit-regular elements in $\Gamma(X, \mathcal{P})$ for
arbitrary $X$, $I$, and $\mathcal{P}$: an element $f \in \Gamma(X, \mathcal{P})$ is unit-regular
if and only if there exists a transversal $T \subseteq I$ of $\ker(\chi^{(f)})$ such that $f_i$
is injective for every $i \in T$ and the complements $I \setminus T$ and
$I \setminus \mathrm{im}(\chi^{(f)})$ have equal cardinality on every block-size fiber. -/
theorem isUnitRegularElem_gammaMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : gammaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      ∃ T : Set I,
        (Setoid.ker (charMap hP f.1).unop).IsTransversal T ∧
          (∀ i ∈ T,
            Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i)) ∧
          ∀ k : I,
            Cardinal.mk {j : I | j ∉ T ∧ Cardinal.mk (P j) = Cardinal.mk (P k)} =
              Cardinal.mk {j : I | j ∉ Set.range (charMap hP f.1).unop ∧
                Cardinal.mk (P j) = Cardinal.mk (P k)} := by
  rw [isUnitRegularElem_iff_in_partitionMonoid hP (partitionPermMonoid_le_gammaMonoid hP)
    (gammaMonoid_le_partitionMonoid hP), isUnitRegularElem_partitionMonoid_iff hP]
  refine exists_congr fun T ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact forall₂_congr fun i _ ↦ gamma_block_cond_iff_injective hP

/-- When the index type $I$ is finite, an element $f \in \Gamma(X, \mathcal{P})$ is unit-regular if
and only if $\chi^{(f)}$ is unit-regular in $T(I)$ and for every $j \in \mathrm{im}(\chi^{(f)})$
there exists $i \in I$ with $\chi^{(f)}(i) = j$ and $f_i : P_i \to P_j$ injective. -/
theorem isUnitRegularElem_gammaMonoid_iff_of_finite_index {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) [Finite I] {f : gammaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      Monoid.IsUnitRegularElem (charMap hP f.1) ∧
        ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
          (charMap hP f.1).unop i = j ∧
            Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) := by
  rw [isUnitRegularElem_iff_in_partitionMonoid hP (partitionPermMonoid_le_gammaMonoid hP)
    (gammaMonoid_le_partitionMonoid hP), isUnitRegularElem_partitionMonoid_iff_of_finite_index hP]
  exact and_congr_right fun _ ↦ gamma_range_cond_iff hP

/-- When the underlying set $X$ is finite, an element $f \in \Gamma(X, \mathcal{P})$ is
unit-regular if and only if $\chi^{(f)}$ is unit-regular in $T(I)$ and for every
$j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with $\chi^{(f)}(i) = j$ and
$f_i : P_i \to P_j$ injective. -/
theorem isUnitRegularElem_gammaMonoid_iff_of_finite {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) [Finite X] {f : gammaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      Monoid.IsUnitRegularElem (charMap hP f.1) ∧
        ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
          (charMap hP f.1).unop i = j ∧
            Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) := by
  let : Finite I := Finite.of_injective hP.some (Function.LeftInverse.injective hP.index_some)
  exact isUnitRegularElem_gammaMonoid_iff_of_finite_index hP

/-- When the underlying set $X$ is finite, an element $f \in \Gamma(X, \mathcal{P})$ is
unit-regular in $\Gamma(X, \mathcal{P})$ if and only if $f$ is von Neumann regular in
$\Gamma(X, \mathcal{P})$. -/
theorem isUnitRegularElem_gammaMonoid_iff_isVonNeumannRegularElem_of_finite
    {X : Type u} {I : Type v} {P : I → Set X} (hP : IndexedPartition P) [Finite X]
    {f : gammaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔ IsVonNeumannRegularElem f := by
  let : Finite I := Finite.of_injective hP.some (Function.LeftInverse.injective hP.index_some)
  rw [isUnitRegularElem_gammaMonoid_iff_of_finite hP, isVonNeumannRegularElem_gammaMonoid_iff hP]
  exact ⟨And.right, fun h ↦ ⟨isUnitRegular_endRight_iff_finite.mpr ‹Finite I› (charMap hP f.1), h⟩⟩

/-- When the partition $\mathcal{P}$ is uniform (all blocks have equal cardinality), an element
$f \in \Gamma(X, \mathcal{P})$ is unit-regular if and only if $\chi^{(f)}$ is unit-regular in
$T(I)$ and for every $j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with
$\chi^{(f)}(i) = j$ and $f_i : P_i \to P_j$ injective. -/
theorem isUnitRegularElem_gammaMonoid_iff_of_isUniform {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) (hunif : hP.setoid.IsUniform)
    {f : gammaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      Monoid.IsUnitRegularElem (charMap hP f.1) ∧
        ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
          (charMap hP f.1).unop i = j ∧
            Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) := by
  rw [isUnitRegularElem_iff_in_partitionMonoid hP (partitionPermMonoid_le_gammaMonoid hP)
    (gammaMonoid_le_partitionMonoid hP),
    isUnitRegularElem_partitionMonoid_iff_of_isUniform hP hunif]
  exact and_congr_right fun _ ↦ gamma_range_cond_iff hP

/-- Explicit counterexample showing that on an infinite index set with non-uniform block sizes
($X = \mathbb{N} \oplus (\mathbb{N} \times \mathrm{Bool})$ partitioned into singleton blocks and
two-element blocks), an element $f \in \Gamma(X, \mathcal{P})$ can satisfy both
$\chi^{(f)} \in \mathrm{ureg}(T(I))$ and the existence of an injective block map over every
$j \in \mathrm{im}(\chi^{(f)})$ while failing to be unit-regular in $\Gamma(X, \mathcal{P})$. -/
theorem exists_not_isUnitRegularElem_gammaMonoid_of_charMap_cond :
    ∃ (X I : Type) (P : I → Set X) (hP : IndexedPartition P) (f : gammaMonoid hP),
      Nonempty X ∧
        Monoid.IsUnitRegularElem (charMap hP f.1) ∧
        (∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
          (charMap hP f.1).unop i = j ∧
            Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i)) ∧
        ¬ Monoid.IsUnitRegularElem f := by
  let X : Type := ℕ ⊕ (ℕ × Bool)
  let I : Type := ℕ ⊕ ℕ
  let idx : X → I := Sum.elim Sum.inl (fun p ↦ Sum.inr p.1)
  let sm : I → X := Sum.elim Sum.inl (fun n ↦ Sum.inr (n, false))
  let P : I → Set X := fun i ↦ {x : X | idx x = i}
  let hP : IndexedPartition P :=
    ⟨fun hx₁ hx₂ ↦ hx₁.symm.trans hx₂, sm, fun i ↦ by cases i <;> rfl, idx, fun _ ↦ rfl⟩
  let fn : X → X := fun
    | Sum.inl 0 => Sum.inl 0
    | Sum.inl (n + 1) => Sum.inl n
    | Sum.inr (n, b) => Sum.inr (n + 1, b)
  have hfn_img : ∀ i : I, ∃ j : I, fn '' (P i) = P j := by
    rintro ((_ | n) | n)
    · refine ⟨Sum.inl 0, Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
      · rintro ⟨k | p, hx, rfl⟩
        · have hk : k = 0 := Sum.inl.inj hx; subst hk; rfl
        · cases hx
      · rcases y with k | p
        · have hk : k = 0 := Sum.inl.inj hy; subst hk; exact ⟨Sum.inl 0, rfl, rfl⟩
        · cases hy
    · refine ⟨Sum.inl n, Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
      · rintro ⟨k | p, hx, rfl⟩
        · have hk : k = n + 1 := Sum.inl.inj hx; subst hk; rfl
        · cases hx
      · rcases y with k | p
        · have hk : k = n := Sum.inl.inj hy; rw [hk]; exact ⟨Sum.inl (n + 1), rfl, rfl⟩
        · cases hy
    · refine ⟨Sum.inr (n + 1), Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
      · rintro ⟨k | ⟨k, b⟩, hx, rfl⟩
        · cases hx
        · have hk : k = n := Sum.inr.inj hx; rw [hk]; rfl
      · rcases y with k | ⟨k, b⟩
        · cases hy
        · have hk : k = n + 1 := Sum.inr.inj hy; rw [hk]; exact ⟨Sum.inr (n, b), rfl, rfl⟩
  have hfn_part : Semigroup.EndRight.of X fn ∈ partitionMonoid hP := fun i ↦
    let ⟨j, hj⟩ := hfn_img i; ⟨j, hj.le⟩
  let f : gammaMonoid hP := ⟨Semigroup.EndRight.of X fn, hfn_part, hfn_img⟩
  let χf : I → I := (charMap hP f.1).unop
  have hrange_χ : Set.range χf = {Sum.inr 0}ᶜ := by
    ext j
    refine ⟨fun ⟨i, hi⟩ hj ↦ ?_, fun hj ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hj; subst hj
      rcases i with (_ | n) | n <;> cases hi
    · rcases j with m | (_ | m)
      · exact ⟨Sum.inl (m + 1), rfl⟩
      · exact (hj rfl).elim
      · exact ⟨Sum.inr m, rfl⟩
  let T₀ : Set I := {Sum.inl 0}ᶜ
  have hT₀ : (Setoid.ker χf).IsTransversal T₀ := by
    rw [Setoid.isTransversal_iff_existsUnique_rel]
    rintro ((_ | m) | m)
    · refine ⟨Sum.inl 1, ⟨rfl, fun h ↦ by cases h⟩, ?_⟩
      rintro ((_ | (_ | n)) | n) ⟨hrel, hmem⟩
      · exact (hmem rfl).elim
      · rfl
      · cases hrel
      · cases hrel
    · refine ⟨Sum.inl (m + 1), ⟨rfl, fun h ↦ by cases h⟩, ?_⟩
      rintro ((_ | n) | n) ⟨hrel, hmem⟩
      · exact (hmem rfl).elim
      · exact congrArg Sum.inl (congrArg Nat.succ (Sum.inl.inj hrel))
      · cases hrel
    · refine ⟨Sum.inr m, ⟨rfl, fun h ↦ by cases h⟩, ?_⟩
      rintro ((_ | n) | n) ⟨hrel, _⟩
      · cases hrel
      · cases hrel
      · exact congrArg Sum.inr (Nat.succ.inj (Sum.inr.inj hrel))
  have hchar_ureg : Monoid.IsUnitRegularElem (charMap hP f.1) := by
    rw [isUnitRegularElem_endRight_iff_isSemiBalanced, isSemiBalanced_iff]
    change Function.collapseCard χf = Function.deficitCard χf
    rw [Function.collapseCard_eq_cardinal_compl hT₀, Function.deficitCard_def, hrange_χ,
      compl_compl, compl_compl, Cardinal.mk_singleton, Cardinal.mk_singleton]
  have hblock_inj : ∀ i : I,
      Function.Injective (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i) := by
    intro i
    refine (injective_blockMap_iff hP hfn_part).mpr fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
    rcases i with m | m
    · rcases x₁ with k₁ | p₁
      · rcases x₂ with k₂ | p₂
        · exact congrArg Sum.inl ((Sum.inl.inj hx₁).trans (Sum.inl.inj hx₂).symm)
        · cases hx₂
      · cases hx₁
    · rcases x₁ with k₁ | ⟨k₁, b₁⟩
      · cases hx₁
      · rcases x₂ with k₂ | ⟨k₂, b₂⟩
        · cases hx₂
        · have hk₁ : k₁ = m := Sum.inr.inj hx₁
          have hk₂ : k₂ = m := Sum.inr.inj hx₂
          subst hk₁ hk₂
          have hb : b₁ = b₂ := (Prod.mk.inj (Sum.inr.inj heq)).2
          subst hb
          rfl
  have hPinl_equiv : ∀ m : ℕ, P (Sum.inl m) ≃ Unit := fun m ↦
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨Sum.inl m, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with k | p
        · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj hx).symm)
        · cases hx
      right_inv := fun _ ↦ rfl }
  have hPinr_equiv : ∀ m : ℕ, P (Sum.inr m) ≃ Bool := fun m ↦
    { toFun := fun x ↦ Sum.elim (fun _ ↦ false) Prod.snd x.1
      invFun := fun b ↦ ⟨Sum.inr (m, b), rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with k | ⟨k, b⟩
        · cases hx
        · have hk : k = m := Sum.inr.inj hx
          exact Subtype.ext (congrArg (fun n ↦ Sum.inr (n, b)) hk.symm)
      right_inv := fun _ ↦ rfl }
  refine ⟨X, I, P, hP, f, ⟨Sum.inl 0⟩, hchar_ureg, fun j ⟨i, hi⟩ ↦ ⟨i, hi, hblock_inj i⟩,
    fun hf_ureg ↦ ?_⟩
  obtain ⟨T, hT, _, hfiber⟩ := (isUnitRegularElem_gammaMonoid_iff hP).mp hf_ureg
  have hT_inr : ∀ n : ℕ, Sum.inr n ∈ T := fun n ↦ by
    obtain ⟨i, hi_eq, hiT⟩ :=
      (Setoid.isTransversal_iff_existsUnique_rel.mp hT (Sum.inr n)).exists
    have hi_eq' : χf i = χf (Sum.inr n) := hi_eq
    have hinr : i = Sum.inr n := by
      rcases i with (_ | m) | m
      · cases hi_eq'
      · cases hi_eq'
      · exact congrArg Sum.inr (Nat.succ.inj (Sum.inr.inj hi_eq'))
    exact hinr ▸ hiT
  have hcard_ne : ∀ m : ℕ, Cardinal.mk (P (Sum.inl m)) ≠ Cardinal.mk (P (Sum.inr 0)) := by
    intro m heq
    obtain ⟨e⟩ := Cardinal.eq.mp heq
    let eBU : Bool ≃ Unit := (hPinr_equiv 0).symm.trans (e.symm.trans (hPinl_equiv m))
    exact Bool.false_ne_true (eBU.injective (Subsingleton.elim _ _))
  have hemptyL :
      IsEmpty ↑{j : I | j ∉ T ∧ Cardinal.mk (P j) = Cardinal.mk (P (Sum.inr 0))} := by
    refine ⟨fun ⟨j, hjT, hjc⟩ ↦ ?_⟩
    rcases j with m | m
    · exact hcard_ne m hjc
    · exact hjT (hT_inr m)
  have hzeroL :
      Cardinal.mk {j : I | j ∉ T ∧ Cardinal.mk (P j) = Cardinal.mk (P (Sum.inr 0))} = 0 :=
    Cardinal.mk_eq_zero _
  have hneR :
      Cardinal.mk {j : I | j ∉ Set.range (charMap hP f.1).unop ∧
        Cardinal.mk (P j) = Cardinal.mk (P (Sum.inr 0))} ≠ 0 := by
    rw [Cardinal.mk_ne_zero_iff]
    refine ⟨⟨Sum.inr 0, fun hmem ↦ ?_, rfl⟩⟩
    have hmem' : Sum.inr 0 ∈ Set.range χf := hmem
    rw [hrange_χ] at hmem'
    exact hmem' rfl
  exact hneR ((hfiber (Sum.inr 0)).symm.trans hzeroL)

/-- Universal refutation of the unrestricted two-condition characterization of unit-regularity in
$\Gamma(X, \mathcal{P})$ (Proposition 5.5 of `arXiv:2102.10282`) under all standing hypotheses
(`Nonempty X` and `IndexedPartition P`). -/
theorem not_char_unit_reg_gamma_unrestricted :
    ¬ (∀ {X I : Type} {P : I → Set X} (hP : IndexedPartition P) [Nonempty X]
        (f : gammaMonoid hP),
        Monoid.IsUnitRegularElem f ↔
          Monoid.IsUnitRegularElem (charMap hP f.1) ∧
            ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
              (charMap hP f.1).unop i = j ∧
                Function.Injective
                  (blockMap hP (gammaMonoid_le_partitionMonoid hP f.2) i)) := by
  intro h
  obtain ⟨X, I, P, hP, f, hne, hchar, hblocks, hnot⟩ :=
    exists_not_isUnitRegularElem_gammaMonoid_of_charMap_cond
  have : Nonempty X := hne
  exact hnot ((h hP f).mpr ⟨hchar, hblocks⟩)

end GammaMonoid

/-! ### 4. Regular and Unit-Regular Elements in $T_{E^*}(X)$ -/

section DoubleEquivMonoid

/-- The character monoid homomorphism $\chi : T_{E^*}(X) \to \Omega(I)$ sending each
$f \in T_{E^*}(X)$ to its injective character self-map $\chi^{(f)} \in \Omega(I)$. -/
def doubleEquivCharInjectiveHom {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) : doubleEquivMonoid hP →* injectiveMonoid I where
  toFun f :=
    ⟨charMap hP f.1,
      (mem_doubleEquivMonoid_iff_injective_charMap hP
        (doubleEquivMonoid_le_partitionMonoid hP f.2)).mp f.2⟩
  map_one' := Subtype.ext (charMap_one hP)
  map_mul' f g := Subtype.ext
    (charMap_mul hP (doubleEquivMonoid_le_partitionMonoid hP f.2)
      (doubleEquivMonoid_le_partitionMonoid hP g.2))

/-- Definitional unfolding of `doubleEquivCharInjectiveHom`. -/
lemma doubleEquivCharInjectiveHom_def {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : doubleEquivMonoid hP) :
    doubleEquivCharInjectiveHom hP f =
      ⟨charMap hP f.1,
        (mem_doubleEquivMonoid_iff_injective_charMap hP
          (doubleEquivMonoid_le_partitionMonoid hP f.2)).mp f.2⟩ := rfl

/-- Underlying transformation of `doubleEquivCharInjectiveHom hP f` in `Semigroup.EndRight I`. -/
@[simp, grind =]
theorem doubleEquivCharInjectiveHom_coe_apply {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : doubleEquivMonoid hP) :
    (doubleEquivCharInjectiveHom hP f : Semigroup.EndRight I) = charMap hP f.1 := rfl

/-- An element $f \in T_{E^*}(X)$ is von Neumann regular in $T_{E^*}(X)$ if and only if its
character $\chi^{(f)}$ belongs to $\Gamma(I)$ (`surjectiveMonoid I`). -/
theorem isVonNeumannRegularElem_doubleEquivMonoid_iff_surjective_charMap
    {X : Type u} {I : Type v} {P : I → Set X} (hP : IndexedPartition P)
    {f : doubleEquivMonoid hP} :
    IsVonNeumannRegularElem f ↔ charMap hP f.1 ∈ surjectiveMonoid I := by
  have hfP : f.1 ∈ partitionMonoid hP := doubleEquivMonoid_le_partitionMonoid hP f.2
  let e := doubleEquivMonoidMulEquiv hP
  have hequiv : IsVonNeumannRegularElem f ↔ IsVonNeumannRegularElem (e f) :=
    ⟨fun ⟨g, hg⟩ ↦ ⟨e g, by
        change e f * e g * e f = e f
        rw [← map_mul, ← map_mul, hg.eq]⟩,
      fun ⟨g, hg⟩ ↦ ⟨e.symm g, by
        change f * e.symm g * f = f
        apply e.injective
        rw [map_mul, map_mul, e.apply_symm_apply]
        exact hg.eq⟩⟩
  rw [hequiv, Semigroup.isVonNeumannRegularElem_doubleEquivPreserving_iff,
    mem_surjectiveMonoid_iff, ← mem_sigmaMonoid_iff_surjective_charMap hP hfP,
    mem_sigmaMonoid_iff]
  refine ⟨fun h ↦ ⟨hfP, fun i ↦ ?_⟩, fun ⟨_, hmeet⟩ A hA ↦ ?_⟩
  · have hPi_class : P i ∈ hP.setoid.classes := by
      refine ⟨hP.some i, Set.ext fun x ↦ ?_⟩
      change x ∈ P i ↔ hP.index x = hP.index (hP.some i)
      rw [hP.index_some, hP.mem_iff_index_eq]
    obtain ⟨y, hyPi, hyR⟩ := h (P i) hPi_class
    exact ⟨y, hyR, hyPi⟩
  · rcases hA with ⟨a, rfl⟩
    obtain ⟨y, hyR, hyPa⟩ := hmeet (hP.index a)
    exact ⟨y, hP.mem_iff_index_eq.mp hyPa, hyR⟩

/-- An element $f \in T_{E^*}(X)$ is von Neumann regular in $T_{E^*}(X)$ if and only if its
character $\chi^{(f)}$ is bijective on $I$. -/
theorem isVonNeumannRegularElem_doubleEquivMonoid_iff_bijective_charMap
    {X : Type u} {I : Type v} {P : I → Set X} (hP : IndexedPartition P)
    {f : doubleEquivMonoid hP} :
    IsVonNeumannRegularElem f ↔ Function.Bijective (charMap hP f.1).unop := by
  have hinj : Function.Injective (charMap hP f.1).unop :=
    (mem_doubleEquivMonoid_iff_injective_charMap hP
      (doubleEquivMonoid_le_partitionMonoid hP f.2)).mp f.2
  rw [isVonNeumannRegularElem_doubleEquivMonoid_iff_surjective_charMap hP,
    mem_surjectiveMonoid_iff]
  exact ⟨fun hsurj ↦ ⟨hinj, hsurj⟩, And.right⟩

/-- An element $f \in T_{E^*}(X)$ is von Neumann regular in $T_{E^*}(X)$ if and only if its
character $\chi^{(f)}$ is von Neumann regular in $\Omega(I)$. -/
theorem isVonNeumannRegularElem_doubleEquivMonoid_iff
    {X : Type u} {I : Type v} {P : I → Set X} (hP : IndexedPartition P)
    {f : doubleEquivMonoid hP} :
    IsVonNeumannRegularElem f ↔ IsVonNeumannRegularElem (doubleEquivCharInjectiveHom hP f) :=
  (isVonNeumannRegularElem_doubleEquivMonoid_iff_bijective_charMap hP).trans
    (isVonNeumannRegularElem_injectiveMonoid_iff_bijective
      (f := doubleEquivCharInjectiveHom hP f)).symm

/-- Every unit-regular element $f \in T_{E^*}(X)$ has bijective character $\chi^{(f)}$ on $I$. -/
theorem bijective_charMap_of_isUnitRegularElem_doubleEquivMonoid {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : doubleEquivMonoid hP}
    (hf : Monoid.IsUnitRegularElem f) :
    Function.Bijective (charMap hP f.1).unop :=
  (isVonNeumannRegularElem_doubleEquivMonoid_iff_bijective_charMap hP).mp hf.isVonNeumannRegularElem

/-- If $f \in T_{E^*}(X)$ is unit-regular in $T_{E^*}(X)$, then its character $\chi^{(f)}$ belongs
to the symmetric group $S(I)$ (`permMonoid I`). -/
theorem charMap_mem_permMonoid_of_isUnitRegularElem_doubleEquivMonoid {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : doubleEquivMonoid hP}
    (hf : Monoid.IsUnitRegularElem f) :
    charMap hP f.1 ∈ permMonoid I :=
  mem_permMonoid_iff.mpr (bijective_charMap_of_isUnitRegularElem_doubleEquivMonoid hP hf)

/-- Unconditional characterization of unit-regular elements in $T_{E^*}(X)$: an element
$f \in T_{E^*}(X)$ is unit-regular if and only if $\chi^{(f)} \in \Gamma(I)$ and for every
$i \in I$, $|P_i| = |P_{\chi^{(f)}(i)}|$ and $\mathrm{c}(f_i) = \mathrm{d}(f_i)$. -/
theorem isUnitRegularElem_doubleEquivMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : doubleEquivMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      charMap hP f.1 ∈ surjectiveMonoid I ∧
        ∀ i : I,
          Cardinal.mk (P i) = Cardinal.mk (P ((charMap hP f.1).unop i)) ∧
            Function.collapseCard
              (blockMap hP (doubleEquivMonoid_le_partitionMonoid hP f.2) i) =
              Function.deficitCard
                (blockMap hP (doubleEquivMonoid_le_partitionMonoid hP f.2) i) := by
  have hfP : f.1 ∈ partitionMonoid hP := doubleEquivMonoid_le_partitionMonoid hP f.2
  have hinj : Function.Injective (charMap hP f.1).unop :=
    (mem_doubleEquivMonoid_iff_injective_charMap hP hfP).mp f.2
  refine ⟨fun hf ↦ ?_, fun ⟨hsurj, hcond⟩ ↦ ?_⟩
  · have hbij : Function.Bijective (charMap hP f.1).unop :=
      bijective_charMap_of_isUnitRegularElem_doubleEquivMonoid hP hf
    have hf_part : Monoid.IsUnitRegularElem (⟨f.1, hfP⟩ : partitionMonoid hP) :=
      (isUnitRegularElem_iff_in_partitionMonoid hP (partitionPermMonoid_le_doubleEquivMonoid hP)
        (doubleEquivMonoid_le_partitionMonoid hP)).mp hf
    exact ⟨hbij.2,
      (isUnitRegularElem_partitionMonoid_iff_of_bijective_charMap hP hbij).mp hf_part⟩
  · have hbij : Function.Bijective (charMap hP f.1).unop := ⟨hinj, hsurj⟩
    have hf_part : Monoid.IsUnitRegularElem (⟨f.1, hfP⟩ : partitionMonoid hP) :=
      (isUnitRegularElem_partitionMonoid_iff_of_bijective_charMap hP hbij).mpr hcond
    exact (isUnitRegularElem_iff_in_partitionMonoid hP (partitionPermMonoid_le_doubleEquivMonoid hP)
      (doubleEquivMonoid_le_partitionMonoid hP)).mpr hf_part

/-- Two-index phrasing of the unit-regularity characterization in $T_{E^*}(X)$:
$f \in T_{E^*}(X)$ is unit-regular if and only if $\chi^{(f)} \in \Gamma(I)$,
$|P_i| = |P_j|$ whenever $\chi^{(f)}(i) = j$, and $\mathrm{c}(f_i) = \mathrm{d}(f_i)$ for every
$i \in I$. -/
theorem isUnitRegularElem_doubleEquivMonoid_iff' {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : doubleEquivMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      charMap hP f.1 ∈ surjectiveMonoid I ∧
        (∀ i j : I, (charMap hP f.1).unop i = j → Cardinal.mk (P i) = Cardinal.mk (P j)) ∧
          ∀ i : I,
            Function.collapseCard
              (blockMap hP (doubleEquivMonoid_le_partitionMonoid hP f.2) i) =
              Function.deficitCard
                (blockMap hP (doubleEquivMonoid_le_partitionMonoid hP f.2) i) := by
  rw [isUnitRegularElem_doubleEquivMonoid_iff hP]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun i _ hij ↦ hij ▸ (h i).1, fun i ↦ (h i).2⟩,
    fun ⟨hcard, hcol⟩ i ↦ ⟨hcard i _ rfl, hcol i⟩⟩

end DoubleEquivMonoid

end Papers.arxiv_2102_10282
