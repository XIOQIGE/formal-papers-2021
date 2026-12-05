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

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Regular and Unit-Regular Elements in the Block-Injective Submonoid and Partition Benchmarks

This module formalizes under standard Lean axioms the regularity and unit-regularity theory of
the block-injective partition-preserving transformation submonoid $\Omega(X, \mathcal{P})$
(`omegaMonoid`), together with non-degenerate infinite and finite non-uniform partition benchmarks:

1. **Blockwise API and unit group for $\Omega(X, \mathcal{P})$**:
   - Subtype-level block injectivity (`injective_blockMap_of_omegaMonoid`), equivalence of block
     bijectivity and block surjectivity (`bijective_blockMap_iff_surjective_of_omegaMonoid`), and
     identification of the units of $\Omega(X, \mathcal{P})$ with $S(X, \mathcal{P})$
     (`isUnit_omegaMonoid_iff_mem_partitionPermMonoid`).
2. **Regular elements in $\Omega(X, \mathcal{P})$**:
   - Unconditional characterizations of von Neumann regular elements in $\Omega(X, \mathcal{P})$
     over arbitrary types $X$, $I$ and partitions $\mathcal{P}$ via surjectivity of an induced
     block map onto each range block (`isVonNeumannRegularElem_omegaMonoid_iff`) and via exact
     block-image equality (`isVonNeumannRegularElem_omegaMonoid_iff_exists_block_image_eq`), as
     well as global regularity of $\Omega(X, \mathcal{P})$ for uniform partitions into finite
     blocks (`isRegular_omegaMonoid_of_isUniform_finite_blocks`).
3. **Unit-regular elements in $\Omega(X, \mathcal{P})$**:
   - Unconditional forward necessity (`isUnitRegularElem_omegaMonoid_imp`).
   - Sharp general characterization (`isUnitRegularElem_omegaMonoid_iff`) for arbitrary $X$, $I$,
     and $\mathcal{P}$ via a kernel transversal $T \subseteq I$ of $\chi^{(f)}$ with surjective
     block maps on $T$ and equal block-size fiber cardinalities between $I \setminus T$ and
     $I \setminus \mathrm{im}(\chi^{(f)})$.
   - Exact two-condition equivalences under `[Finite I]`
     (`isUnitRegularElem_omegaMonoid_iff_of_finite_index`), `[Finite X]`
     (`isUnitRegularElem_omegaMonoid_iff_of_finite`), and `hP.setoid.IsUniform`
     (`isUnitRegularElem_omegaMonoid_iff_of_isUniform`), together with an explicit infinite
     non-uniform counterexample (`exists_not_isUnitRegularElem_omegaMonoid_of_charMap_cond`).
4. **Non-degenerate intended-domain benchmarks**:
   - An explicit non-bijective, non-idempotent unit-regular element in
     $\Omega(X, \mathcal{P}) \cap \Gamma(X, \mathcal{P}) \subseteq T(X, \mathcal{P})$ on
     $X = \mathbb{N} \oplus (\mathbb{N} \times \mathrm{Bool})$ partitioned into infinitely many
     singleton and two-element blocks (`exists_infinite_nonUniform_unitRegular_benchmark`).
   - Concrete evaluation of `(unitInnerInverses f).ncard` on `Fin 5`
     (`ncard_unitInnerInverses_fin5_benchmark`) and explicit transformations on `Fin 5` partitioned
     into $\{0, 1\}$, $\{2, 3\}$, $\{4\}$ separating `partitionMonoid`, `sigmaMonoid`,
     `gammaMonoid`, `doubleEquivMonoid`, and `omegaMonoid`
     (`fin5_partition_submonoids_separation`).

## Main declarations

- `Papers.arxiv_2102_10282.injective_blockMap_of_omegaMonoid`,
  `Papers.arxiv_2102_10282.bijective_blockMap_iff_surjective_of_omegaMonoid`,
  `Papers.arxiv_2102_10282.isUnit_omegaMonoid_iff_mem_partitionPermMonoid`.
- `Papers.arxiv_2102_10282.isVonNeumannRegularElem_omegaMonoid_iff`,
  `Papers.arxiv_2102_10282.isVonNeumannRegularElem_omegaMonoid_iff_exists_block_image_eq`,
  `Papers.arxiv_2102_10282.isRegular_omegaMonoid_of_isUniform_finite_blocks`.
- `Papers.arxiv_2102_10282.isUnitRegularElem_omegaMonoid_imp`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_omegaMonoid_iff`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_omegaMonoid_iff_of_finite_index`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_omegaMonoid_iff_of_finite`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_omegaMonoid_iff_of_isUniform`,
  `Papers.arxiv_2102_10282.exists_not_isUnitRegularElem_omegaMonoid_of_charMap_cond`,
  `Papers.arxiv_2102_10282.not_char_unit_reg_TXP_unrestricted`,
  `Papers.arxiv_2102_10282.not_char_unit_reg_omega_unrestricted`.
- `Papers.arxiv_2102_10282.standing_hypotheses_nonvacuous`,
  `Papers.arxiv_2102_10282.exists_infinite_nonUniform_unitRegular_benchmark`,
  `Papers.arxiv_2102_10282.ncard_unitInnerInverses_fin5_benchmark`,
  `Papers.arxiv_2102_10282.fin5_partition_submonoids_separation`.

## Source correspondence

From `main.tex` (`arXiv:2102.10282`):
- Sections 1–2, Standing hypotheses:
  `standing_hypotheses_nonvacuous`.
- Section 4, Theorem 4.4 (``, lines 401–412):
  `not_char_unit_reg_TXP_unrestricted`.
- Section 6, The Submonoid $\Omega(X, \mathcal{P})$:
  - Remark 6.1 (``, lines 638–640):
    `injective_blockMap_of_omegaMonoid`,
    `bijective_blockMap_iff_surjective_of_omegaMonoid`,
    `isUnit_omegaMonoid_iff_mem_partitionPermMonoid` (building on
    `mem_omegaMonoid_iff_forall_injective_blockMap` in `PartitionTransformation.lean`).
  - Theorem 6.2 (``, lines 645–670):
    `isVonNeumannRegularElem_omegaMonoid_iff`,
    `isVonNeumannRegularElem_omegaMonoid_iff_exists_block_image_eq`,
    `isRegular_omegaMonoid_of_isUniform_finite_blocks`.
  - Proposition 6.3 (lines 680–699):
    `isUnitRegularElem_omegaMonoid_imp`,
    `isUnitRegularElem_omegaMonoid_iff`,
    `isUnitRegularElem_omegaMonoid_iff_of_finite_index`,
    `isUnitRegularElem_omegaMonoid_iff_of_finite`,
    `isUnitRegularElem_omegaMonoid_iff_of_isUniform`,
    `exists_not_isUnitRegularElem_omegaMonoid_of_charMap_cond`,
    `not_char_unit_reg_omega_unrestricted`.

## Formalization notes

In `main.tex` (`arXiv:2102.10282`), Section 6, Proposition 6.3
(lines 680–699), the forward implication holds unconditionally
(`isUnitRegularElem_omegaMonoid_imp`), and the stated equivalence holds whenever the index set $I$
is finite (`isUnitRegularElem_omegaMonoid_iff_of_finite_index`), $X$ is finite
(`isUnitRegularElem_omegaMonoid_iff_of_finite`), or $\mathcal{P}$ is uniform
(`isUnitRegularElem_omegaMonoid_iff_of_isUniform`). For an infinite index set $I$ with blocks of
varying cardinalities, the converse proof at line 698 invokes Theorem 4.4
(``), which requires matching block-cardinality fibers between
$I \setminus T_{\chi^{(f)}}$ and $I \setminus I\chi^{(f)}$. Theorem
`exists_not_isUnitRegularElem_omegaMonoid_of_charMap_cond` exhibits an element
$f \in \Omega(X, \mathcal{P})$ on $X = \mathbb{N} \oplus (\mathbb{N} \times \mathrm{Bool})$ whose
character $\chi^{(f)}$ is unit-regular in $T(I)$ and which is regular in $\Omega(X, \mathcal{P})$
(satisfying conditions (i) and (ii) of Proposition 6.3), yet is not unit-regular in
$\Omega(X, \mathcal{P})$; `isUnitRegularElem_omegaMonoid_iff` establishes the sharp fiberwise
criterion for arbitrary partitions.
-/

@[expose] public section

namespace Papers.arxiv_2102_10282

universe u v

/-! ### 1. Blockwise API and Unit Group for $\Omega(X, \mathcal{P})$ -/

section BlockwiseOmegaAPI

/-- Every element $f \in \Omega(X, \mathcal{P})$ induces an injective block map
$f_i : P_i \to P_{\chi^{(f)}(i)}$ on each block $P_i$. -/
theorem injective_blockMap_of_omegaMonoid {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) (f : omegaMonoid hP) (i : I) :
    Function.Injective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) :=
  (mem_omegaMonoid_iff_forall_injective_blockMap hP
    (omegaMonoid_le_partitionMonoid hP f.2)).mp f.2 i

/-- For $f \in \Omega(X, \mathcal{P})$, an induced block map $f_i \in B(f, I)$ is bijective if and
only if it is surjective. -/
theorem bijective_blockMap_iff_surjective_of_omegaMonoid {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) (f : omegaMonoid hP) {i : I} :
    Function.Bijective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) ↔
      Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨injective_blockMap_of_omegaMonoid hP f i, h⟩⟩

/-- An element $f \in \Omega(X, \mathcal{P})$ is a unit of `omegaMonoid hP` if and only if its
underlying transformation belongs to $S(X, \mathcal{P})$. -/
theorem isUnit_omegaMonoid_iff_mem_partitionPermMonoid {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : omegaMonoid hP} :
    IsUnit f ↔ f.1 ∈ partitionPermMonoid hP := by
  refine ⟨fun hf ↦ ?_, fun hperm ↦ ?_⟩
  · rw [partitionPermMonoid_def, Submonoid.mem_map]
    exact ⟨Submonoid.inclusion (omegaMonoid_le_partitionMonoid hP) f,
      (IsUnit.mem_submonoid_iff _).mpr
        (hf.map (Submonoid.inclusion (omegaMonoid_le_partitionMonoid hP))),
      rfl⟩
  · rw [partitionPermMonoid_def, Submonoid.mem_map] at hperm
    obtain ⟨g, hg, hgf⟩ := hperm
    obtain ⟨u, rfl⟩ := (IsUnit.mem_submonoid_iff g).mp hg
    have hu_mem : (u : partitionMonoid hP).1 ∈ omegaMonoid hP :=
      partitionPermMonoid_le_omegaMonoid hP (by
        rw [partitionPermMonoid_def, Submonoid.mem_map]
        exact ⟨(u : partitionMonoid hP), (IsUnit.mem_submonoid_iff _).mpr u.isUnit, rfl⟩)
    have hinv_mem : (↑u⁻¹ : partitionMonoid hP).1 ∈ omegaMonoid hP :=
      partitionPermMonoid_le_omegaMonoid hP (by
        rw [partitionPermMonoid_def, Submonoid.mem_map]
        exact ⟨(↑u⁻¹ : partitionMonoid hP), (IsUnit.mem_submonoid_iff _).mpr u⁻¹.isUnit, rfl⟩)
    have hf_eq : (⟨(u : partitionMonoid hP).1, hu_mem⟩ : omegaMonoid hP) = f :=
      Subtype.ext hgf
    rw [← hf_eq]
    refine ⟨⟨⟨(u : partitionMonoid hP).1, hu_mem⟩, ⟨(↑u⁻¹ : partitionMonoid hP).1, hinv_mem⟩,
      Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · exact congrArg (Subtype.val : partitionMonoid hP → Semigroup.EndRight X) u.val_inv
    · exact congrArg (Subtype.val : partitionMonoid hP → Semigroup.EndRight X) u.inv_val

end BlockwiseOmegaAPI

/-! ### 2. Regular Elements in $\Omega(X, \mathcal{P})$ -/

section RegularOmegaMonoid

private lemma exists_surjective_blockMap_iff_exists_image_eq {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : Semigroup.EndRight X}
    (hf : f ∈ partitionMonoid hP) {j : I} :
    (∃ i : I, (charMap hP f).unop i = j ∧ Function.Surjective (blockMap hP hf i)) ↔
      ∃ i : I, f.unop '' (P i) = P j := by
  refine ⟨fun ⟨i, hij, hsurj⟩ ↦ ⟨i, hij ▸ (surjective_blockMap_iff hP hf).mp hsurj⟩,
    fun ⟨i, himg⟩ ↦ ?_⟩
  have hij : (charMap hP f).unop i = j := (charMap_apply_eq_iff hP hf).mpr himg.le
  exact ⟨i, hij, (surjective_blockMap_iff hP hf).mpr (hij.symm ▸ himg)⟩

/-- An element $f \in \Omega(X, \mathcal{P})$ is von Neumann regular in `omegaMonoid hP` if and
only if for every $j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with $\chi^{(f)}(i) = j$
such that the induced block map $f_i : P_i \to P_{\chi^{(f)}(i)}$ is surjective. -/
theorem isVonNeumannRegularElem_omegaMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : omegaMonoid hP} :
    IsVonNeumannRegularElem f ↔
      ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
        (charMap hP f.1).unop i = j ∧
          Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) := by
  classical
  have hfP : f.1 ∈ partitionMonoid hP := omegaMonoid_le_partitionMonoid hP f.2
  let χf : I → I := (charMap hP f.1).unop
  refine ⟨fun ⟨g, hg⟩ j ⟨k, hk⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · have hgP : g.1 ∈ partitionMonoid hP := omegaMonoid_le_partitionMonoid hP g.2
    have hfgf : ∀ x : X, f.1.unop (g.1.unop (f.1.unop x)) = f.1.unop x := fun x ↦
      congrArg (fun m : omegaMonoid hP ↦ m.1.unop x) hg.eq
    let l : I := (charMap hP g.1).unop j
    have hfk_sub_fl : f.1.unop '' (P k) ⊆ f.1.unop '' (P l) := by
      rintro _ ⟨x, hxPk, rfl⟩
      have hfx_Pj : f.1.unop x ∈ P j :=
        hk ▸ image_block_subset_charMap hP hfP k ⟨x, hxPk, rfl⟩
      have hgfx_Pl : g.1.unop (f.1.unop x) ∈ P l :=
        image_block_subset_charMap hP hgP j ⟨f.1.unop x, hfx_Pj, rfl⟩
      exact ⟨g.1.unop (f.1.unop x), hgfx_Pl, hfgf x⟩
    have hfk_Pj : f.1.unop (hP.some k) ∈ P j :=
      hk ▸ image_block_subset_charMap hP hfP k ⟨hP.some k, hP.some_mem k, rfl⟩
    have hfk_fl : f.1.unop (hP.some k) ∈ f.1.unop '' (P l) :=
      hfk_sub_fl ⟨hP.some k, hP.some_mem k, rfl⟩
    have hχfl : χf l = j :=
      hP.eq_of_mem (image_block_subset_charMap hP hfP l hfk_fl) hfk_Pj
    refine ⟨l, hχfl, fun y ↦ ?_⟩
    by_contra hy_not
    have hyPj : y.1 ∈ P j := hχfl ▸ y.2
    let z : P l := blockMap hP hgP j ⟨y.1, hyPj⟩
    let w : P (χf l) := blockMap hP hfP l z
    have hy_ne_w : (⟨y.1, hyPj⟩ : P j) ≠ ⟨w.1, hχfl ▸ w.2⟩ := fun heq ↦ by
      apply hy_not
      refine ⟨z, Subtype.ext ?_⟩
      exact (congrArg Subtype.val heq).symm
    have hgj_inj : Function.Injective (blockMap hP hgP j) :=
      injective_blockMap_of_omegaMonoid hP g j
    have hfl_inj : Function.Injective (blockMap hP hfP l) :=
      injective_blockMap_of_omegaMonoid hP f l
    have hneq :
        blockMap hP hfP l (blockMap hP hgP j ⟨w.1, hχfl ▸ w.2⟩) ≠
          blockMap hP hfP l (blockMap hP hgP j ⟨y.1, hyPj⟩) :=
      fun heq ↦ hy_ne_w (hgj_inj (hfl_inj heq.symm))
    apply hneq
    apply Subtype.ext
    change f.1.unop (g.1.unop (f.1.unop z.1)) = f.1.unop z.1
    exact hfgf z.1
  · let R : Set I := Set.range χf
    let sec : R → I := fun j ↦ Classical.choose (hcond j.1 j.2)
    have hsec_char : ∀ j : R, χf (sec j) = j.1 := fun j ↦
      (Classical.choose_spec (hcond j.1 j.2)).1
    have hsec_bij : ∀ j : R, Function.Bijective (blockMap hP hfP (sec j)) := fun j ↦
      (bijective_blockMap_iff_surjective_of_omegaMonoid hP f).mpr
        (Classical.choose_spec (hcond j.1 j.2)).2
    let hInv : ∀ j : R, P j.1 ≃ P (sec j) := fun j ↦
      let castP : P j.1 ≃ P (χf (sec j)) :=
        { toFun := fun y ↦ ⟨y.1, (hsec_char j).symm ▸ y.2⟩
          invFun := fun y ↦ ⟨y.1, (hsec_char j) ▸ y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      castP.trans (Equiv.ofBijective (blockMap hP hfP (sec j)) (hsec_bij j)).symm
    let gFun : X → X := fun x ↦
      if hj : hP.index x ∈ R then
        (hInv ⟨hP.index x, hj⟩ ⟨x, hP.mem_index x⟩).1
      else x
    have hgFun_on : ∀ {j : I} (hj : j ∈ R) (x : P j),
        gFun x.1 = (hInv ⟨j, hj⟩ x).1 := by
      intro j hj ⟨x, hx⟩
      have hidx : hP.index x = j := hP.mem_iff_index_eq.mp hx
      subst hidx
      simp only [gFun, hj, ↓reduceDIte]
    have hgFun_off : ∀ {j : I} (hj : j ∉ R) (x : P j), gFun x.1 = x.1 := by
      intro j hj ⟨x, hx⟩
      have hidx : hP.index x = j := hP.mem_iff_index_eq.mp hx
      subst hidx
      simp only [gFun, hj, ↓reduceDIte]
    have hgP : Semigroup.EndRight.of X gFun ∈ partitionMonoid hP := by
      rw [mem_partitionMonoid_iff]
      intro j
      by_cases hj : j ∈ R
      · refine ⟨sec ⟨j, hj⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        change gFun x ∈ P (sec ⟨j, hj⟩)
        rw [hgFun_on hj ⟨x, hx⟩]
        exact (hInv ⟨j, hj⟩ ⟨x, hx⟩).2
      · refine ⟨j, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        change gFun x ∈ P j
        rw [hgFun_off hj ⟨x, hx⟩]
        exact hx
    have hgOmega : Semigroup.EndRight.of X gFun ∈ omegaMonoid hP := by
      rw [mem_omegaMonoid_iff_forall_injective_blockMap hP hgP]
      intro j
      rw [injective_blockMap_iff hP hgP]
      intro x₁ hx₁ x₂ hx₂ heq
      change gFun x₁ = gFun x₂ at heq
      by_cases hj : j ∈ R
      · rw [hgFun_on hj ⟨x₁, hx₁⟩, hgFun_on hj ⟨x₂, hx₂⟩] at heq
        exact congrArg Subtype.val ((hInv ⟨j, hj⟩).injective (Subtype.ext heq))
      · rwa [hgFun_off hj ⟨x₁, hx₁⟩, hgFun_off hj ⟨x₂, hx₂⟩] at heq
    refine ⟨⟨Semigroup.EndRight.of X gFun, hgOmega⟩,
      Subtype.ext (Semigroup.EndRight.ext fun z ↦ ?_)⟩
    change f.1.unop (gFun (f.1.unop z)) = f.1.unop z
    let j : I := χf (hP.index z)
    have hjR : j ∈ R := ⟨hP.index z, rfl⟩
    have hfz_Pj : f.1.unop z ∈ P j :=
      image_block_subset_charMap hP hfP (hP.index z) ⟨z, hP.mem_index z, rfl⟩
    rw [hgFun_on hjR ⟨f.1.unop z, hfz_Pj⟩]
    let e_j := Equiv.ofBijective (blockMap hP hfP (sec ⟨j, hjR⟩)) (hsec_bij ⟨j, hjR⟩)
    have hsec_eq : j = (charMap hP f.1).unop (sec ⟨j, hjR⟩) := (hsec_char ⟨j, hjR⟩).symm
    exact congrArg Subtype.val (e_j.apply_symm_apply ⟨f.1.unop z, hsec_eq ▸ hfz_Pj⟩)

/-- Image-equality formulation of regularity in $\Omega(X, \mathcal{P})$: an element
$f \in \Omega(X, \mathcal{P})$ is von Neumann regular in `omegaMonoid hP` if and only if every
range block $P_j$ ($j \in \mathrm{im}(\chi^{(f)})$) equals $f(P_i)$ for some $i \in I$. -/
theorem isVonNeumannRegularElem_omegaMonoid_iff_exists_block_image_eq {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) {f : omegaMonoid hP} :
    IsVonNeumannRegularElem f ↔
      ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I, f.1.unop '' (P i) = P j := by
  rw [isVonNeumannRegularElem_omegaMonoid_iff hP]
  exact forall₂_congr fun j _ ↦
    exists_surjective_blockMap_iff_exists_image_eq hP (omegaMonoid_le_partitionMonoid hP f.2)

/-- Whenever the partition $\mathcal{P}$ is uniform and every block $P_i$ is finite, the
block-injective submonoid $\Omega(X, \mathcal{P})$ is globally regular (even when $I$ and $X$ are
infinite). -/
theorem isRegular_omegaMonoid_of_isUniform_finite_blocks {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) (hunif : hP.setoid.IsUniform)
    (hfin : ∀ i : I, Finite (P i)) :
    Semigroup.IsRegular (omegaMonoid hP) := by
  intro f
  rw [isVonNeumannRegularElem_omegaMonoid_iff hP]
  rintro j ⟨i, rfl⟩
  refine ⟨i, rfl, ?_⟩
  have hmem_classes : ∀ m : I, P m ∈ hP.setoid.classes := fun m ↦ by
    refine ⟨hP.some m, Set.ext fun x ↦ ?_⟩
    change x ∈ P m ↔ hP.index x = hP.index (hP.some m)
    rw [hP.index_some, hP.mem_iff_index_eq]
  have hcard : Cardinal.mk (P i) = Cardinal.mk (P ((charMap hP f.1).unop i)) :=
    Setoid.isUniform_iff_cardinal_eq.mp hunif
      (hmem_classes i) (hmem_classes ((charMap hP f.1).unop i))
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let : Finite (P i) := hfin i
  let : Finite (P ((charMap hP f.1).unop i)) := hfin ((charMap hP f.1).unop i)
  have hinj :
      Function.Injective ((blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i).comp e.symm) :=
    (injective_blockMap_of_omegaMonoid hP f i).comp e.symm.injective
  have hsurj :
      Function.Surjective ((blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i).comp e.symm) :=
    (Finite.injective_iff_bijective.mp hinj).2
  exact fun y ↦ let ⟨z, hz⟩ := hsurj y; ⟨e.symm z, hz⟩

end RegularOmegaMonoid

/-! ### 3. Unit-Regular Elements in $\Omega(X, \mathcal{P})$ -/

section UnitRegularOmegaMonoid

private lemma surjective_blockMap_iff_partition_block_cond {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) (f : omegaMonoid hP) (i : I) :
    Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) ↔
      Cardinal.mk (P i) = Cardinal.mk (P ((charMap hP f.1).unop i)) ∧
        f.1.unop '' (P i) = P ((charMap hP f.1).unop i) ∩ Set.range f.1.unop ∧
          Function.collapseCard (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) =
            Function.deficitCard (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) := by
  have hfP : f.1 ∈ partitionMonoid hP := omegaMonoid_le_partitionMonoid hP f.2
  have hinj : Function.Injective (blockMap hP hfP i) := injective_blockMap_of_omegaMonoid hP f i
  have hcol0 : Function.collapseCard (blockMap hP hfP i) = 0 :=
    injective_iff_collapseCard_eq_zero.mp hinj
  refine ⟨fun hsurj ↦ ?_, fun ⟨_, _, hcol⟩ ↦ ?_⟩
  · have hbij : Function.Bijective (blockMap hP hfP i) := ⟨hinj, hsurj⟩
    have himg : f.1.unop '' (P i) = P ((charMap hP f.1).unop i) :=
      (surjective_blockMap_iff hP hfP).mp hsurj
    refine ⟨Cardinal.mk_congr (Equiv.ofBijective (blockMap hP hfP i) hbij), ?_, ?_⟩
    · refine Set.Subset.antisymm (fun y hy ↦ ⟨himg ▸ hy, let ⟨x, _, hxy⟩ := hy; ⟨x, hxy⟩⟩) ?_
      exact fun y ⟨hyP, _⟩ ↦ himg.symm ▸ hyP
    · rw [hcol0, surjective_iff_deficitCard_eq_zero.mp hsurj]
  · exact surjective_iff_deficitCard_eq_zero.mpr (hcol.symm.trans hcol0)

private lemma exists_omega_range_cond_iff_partition_range_cond {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) (f : omegaMonoid hP)
    {j : I} (hj : j ∈ Set.range (charMap hP f.1).unop) :
    (∃ i : I, (charMap hP f.1).unop i = j ∧
      Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i)) ↔
    (∃ i : I,
      Cardinal.mk (P i) = Cardinal.mk (P j) ∧
        f.1.unop '' (P i) = P j ∩ Set.range f.1.unop ∧
          Function.collapseCard (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) =
            Function.deficitCard (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i)) := by
  have hfP : f.1 ∈ partitionMonoid hP := omegaMonoid_le_partitionMonoid hP f.2
  refine ⟨fun ⟨i, hij, hsurj⟩ ↦ ?_, fun ⟨i, _, himg, hcol⟩ ↦ ?_⟩
  · obtain ⟨hcard, himg, hcol⟩ :=
      (surjective_blockMap_iff_partition_block_cond hP f i).mp hsurj
    rw [hij] at hcard himg
    exact ⟨i, hcard, himg, hcol⟩
  · obtain ⟨k, rfl⟩ := hj
    have hyP : f.1.unop (hP.some k) ∈ P ((charMap hP f.1).unop k) :=
      image_block_subset_charMap hP hfP k ⟨hP.some k, hP.some_mem k, rfl⟩
    have hyImg : f.1.unop (hP.some k) ∈ f.1.unop '' (P i) :=
      himg.symm ▸ ⟨hyP, hP.some k, rfl⟩
    have hij : (charMap hP f.1).unop i = (charMap hP f.1).unop k :=
      hP.eq_of_mem (image_block_subset_charMap hP hfP i hyImg) hyP
    have hinj : Function.Injective (blockMap hP hfP i) := injective_blockMap_of_omegaMonoid hP f i
    have hsurj : Function.Surjective (blockMap hP hfP i) :=
      surjective_iff_deficitCard_eq_zero.mpr
        (hcol.symm.trans (injective_iff_collapseCard_eq_zero.mp hinj))
    exact ⟨i, hij, hsurj⟩

/-- Sharp general characterization of unit-regular elements in $\Omega(X, \mathcal{P})$ for
arbitrary $X$, $I$, and $\mathcal{P}$: an element $f \in \Omega(X, \mathcal{P})$ is unit-regular
if and only if there exists a transversal $T \subseteq I$ of $\ker(\chi^{(f)})$ such that the
induced block map $f_i$ is surjective for every $i \in T$ and the complements $I \setminus T$ and
$I \setminus \mathrm{im}(\chi^{(f)})$ have equal cardinality on every block-size fiber. -/
theorem isUnitRegularElem_omegaMonoid_iff {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : omegaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      ∃ T : Set I,
        (Setoid.ker (charMap hP f.1).unop).IsTransversal T ∧
          (∀ i ∈ T,
            Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i)) ∧
          ∀ k : I,
            Cardinal.mk {j : I | j ∉ T ∧ Cardinal.mk (P j) = Cardinal.mk (P k)} =
              Cardinal.mk {j : I | j ∉ Set.range (charMap hP f.1).unop ∧
                Cardinal.mk (P j) = Cardinal.mk (P k)} := by
  rw [isUnitRegularElem_iff_in_partitionMonoid hP
    (partitionPermMonoid_le_omegaMonoid hP) (omegaMonoid_le_partitionMonoid hP),
    isUnitRegularElem_partitionMonoid_iff hP]
  exact exists_congr fun T ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun i _ ↦ (surjective_blockMap_iff_partition_block_cond hP f i).symm

/-- Forward necessity for unit-regular elements in $\Omega(X, \mathcal{P})$: if $f$ is
unit-regular in `omegaMonoid hP`, then $\chi^{(f)}$ is unit-regular in $T(I)$ and for every
$j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with $\chi^{(f)}(i) = j$ and $f_i$
surjective. -/
theorem isUnitRegularElem_omegaMonoid_imp {X : Type u} {I : Type v} {P : I → Set X}
    (hP : IndexedPartition P) {f : omegaMonoid hP} (hf : Monoid.IsUnitRegularElem f) :
    Monoid.IsUnitRegularElem (charMap hP f.1) ∧
      ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
        (charMap hP f.1).unop i = j ∧
          Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) := by
  have hf_part :
      Monoid.IsUnitRegularElem (Submonoid.inclusion (omegaMonoid_le_partitionMonoid hP) f) :=
    (isUnitRegularElem_iff_in_partitionMonoid hP
      (partitionPermMonoid_le_omegaMonoid hP) (omegaMonoid_le_partitionMonoid hP)).mp hf
  obtain ⟨hchar, hcond⟩ := isUnitRegularElem_partitionMonoid_imp hP hf_part
  exact ⟨hchar, fun j hj ↦
    (exists_omega_range_cond_iff_partition_range_cond hP f hj).mpr (hcond j hj)⟩

/-- When the index type $I$ is finite, an element $f \in \Omega(X, \mathcal{P})$ is unit-regular
if and only if $\chi^{(f)}$ is unit-regular in $T(I)$ and for every $j \in \mathrm{im}(\chi^{(f)})$
there exists $i \in I$ with $\chi^{(f)}(i) = j$ and $f_i$ surjective. -/
theorem isUnitRegularElem_omegaMonoid_iff_of_finite_index {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) [Finite I] {f : omegaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      Monoid.IsUnitRegularElem (charMap hP f.1) ∧
        ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
          (charMap hP f.1).unop i = j ∧
            Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) := by
  rw [isUnitRegularElem_iff_in_partitionMonoid hP
    (partitionPermMonoid_le_omegaMonoid hP) (omegaMonoid_le_partitionMonoid hP),
    isUnitRegularElem_partitionMonoid_iff_of_finite_index hP]
  exact and_congr_right fun _ ↦ forall₂_congr fun j hj ↦
    (exists_omega_range_cond_iff_partition_range_cond hP f hj).symm

/-- When the underlying type $X$ is finite, an element $f \in \Omega(X, \mathcal{P})$ is
unit-regular if and only if $\chi^{(f)}$ is unit-regular in $T(I)$ and for every
$j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with $\chi^{(f)}(i) = j$ and $f_i$
surjective. -/
theorem isUnitRegularElem_omegaMonoid_iff_of_finite {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) [Finite X] {f : omegaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      Monoid.IsUnitRegularElem (charMap hP f.1) ∧
        ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
          (charMap hP f.1).unop i = j ∧
            Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) := by
  let : Finite I := Finite.of_injective hP.some (Function.LeftInverse.injective hP.index_some)
  exact isUnitRegularElem_omegaMonoid_iff_of_finite_index hP

/-- When the partition $\mathcal{P}$ is uniform, an element $f \in \Omega(X, \mathcal{P})$ is
unit-regular if and only if $\chi^{(f)}$ is unit-regular in $T(I)$ and for every
$j \in \mathrm{im}(\chi^{(f)})$ there exists $i \in I$ with $\chi^{(f)}(i) = j$ and $f_i$
surjective. -/
theorem isUnitRegularElem_omegaMonoid_iff_of_isUniform {X : Type u} {I : Type v}
    {P : I → Set X} (hP : IndexedPartition P) (hunif : hP.setoid.IsUniform)
    {f : omegaMonoid hP} :
    Monoid.IsUnitRegularElem f ↔
      Monoid.IsUnitRegularElem (charMap hP f.1) ∧
        ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
          (charMap hP f.1).unop i = j ∧
            Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) := by
  rw [isUnitRegularElem_iff_in_partitionMonoid hP
    (partitionPermMonoid_le_omegaMonoid hP) (omegaMonoid_le_partitionMonoid hP),
    isUnitRegularElem_partitionMonoid_iff_of_isUniform hP hunif]
  exact and_congr_right fun _ ↦ forall₂_congr fun j hj ↦
    (exists_omega_range_cond_iff_partition_range_cond hP f hj).symm

/-- Explicit counterexample on $X = \mathbb{N} \oplus (\mathbb{N} \times \mathrm{Bool})$
($I = \mathbb{N} \oplus \mathbb{N}$, infinitely many singleton blocks and infinitely many
two-element blocks) exhibiting an element $f \in \Omega(X, \mathcal{P})$ whose block maps are all
bijective, whose character $\chi^{(f)}$ is unit-regular in $T(I)$, and which is von Neumann
regular in `omegaMonoid hP` (so both conditions of the two-condition criterion hold), yet $f$ is
not unit-regular in `omegaMonoid hP`. -/
theorem exists_not_isUnitRegularElem_omegaMonoid_of_charMap_cond :
    ∃ (X I : Type) (P : I → Set X) (hP : IndexedPartition P) (f : omegaMonoid hP),
      Nonempty X ∧
        (∀ i : I, Function.Bijective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i)) ∧
        Monoid.IsUnitRegularElem (charMap hP f.1) ∧
        IsVonNeumannRegularElem f ∧
        (∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
          (charMap hP f.1).unop i = j ∧
            Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i)) ∧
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
  have hfn_part : Semigroup.EndRight.of X fn ∈ partitionMonoid hP := by
    rw [mem_partitionMonoid_iff]
    rintro ((_ | n) | n)
    · refine ⟨Sum.inl 0, ?_⟩
      rintro _ ⟨k | p, hx, rfl⟩
      · have hk : k = 0 := Sum.inl.inj hx; subst hk; rfl
      · cases hx
    · refine ⟨Sum.inl n, ?_⟩
      rintro _ ⟨k | p, hx, rfl⟩
      · have hk : k = n + 1 := Sum.inl.inj hx; subst hk; rfl
      · cases hx
    · refine ⟨Sum.inr (n + 1), ?_⟩
      rintro _ ⟨k | ⟨k, b⟩, hx, rfl⟩
      · cases hx
      · have hk : k = n := Sum.inr.inj hx; subst hk; rfl
  have hfn_bij_block :
      ∀ i : I, Function.Bijective (blockMap hP hfn_part i) := by
    rintro ((_ | n) | n)
    · refine ⟨(injective_blockMap_iff hP hfn_part).mpr fun x₁ hx₁ x₂ hx₂ _ ↦ ?_,
        (surjective_blockMap_iff hP hfn_part).mpr (Set.ext fun y ↦ ⟨?_, ?_⟩)⟩
      · rcases x₁ with k₁ | p₁ <;> rcases x₂ with k₂ | p₂
        · exact congrArg Sum.inl ((Sum.inl.inj hx₁).trans (Sum.inl.inj hx₂).symm)
        · cases hx₂
        · cases hx₁
        · cases hx₁
      · exact fun hy ↦ image_block_subset_charMap hP hfn_part (Sum.inl 0) hy
      · intro hy
        rcases y with k | p
        · have hk : k = 0 := Sum.inl.inj hy; subst hk; exact ⟨Sum.inl 0, rfl, rfl⟩
        · cases hy
    · refine ⟨(injective_blockMap_iff hP hfn_part).mpr fun x₁ hx₁ x₂ hx₂ _ ↦ ?_,
        (surjective_blockMap_iff hP hfn_part).mpr (Set.ext fun y ↦ ⟨?_, ?_⟩)⟩
      · rcases x₁ with k₁ | p₁ <;> rcases x₂ with k₂ | p₂
        · exact congrArg Sum.inl ((Sum.inl.inj hx₁).trans (Sum.inl.inj hx₂).symm)
        · cases hx₂
        · cases hx₁
        · cases hx₁
      · exact fun hy ↦ image_block_subset_charMap hP hfn_part (Sum.inl (n + 1)) hy
      · intro hy
        rcases y with k | p
        · have hk : k = n := Sum.inl.inj hy
          rw [hk]
          exact ⟨Sum.inl (n + 1), rfl, rfl⟩
        · cases hy
    · refine ⟨(injective_blockMap_iff hP hfn_part).mpr fun x₁ hx₁ x₂ hx₂ heq ↦ ?_,
        (surjective_blockMap_iff hP hfn_part).mpr (Set.ext fun y ↦ ⟨?_, ?_⟩)⟩
      · rcases x₁ with k₁ | ⟨k₁, b₁⟩ <;> rcases x₂ with k₂ | ⟨k₂, b₂⟩
        · cases hx₁
        · cases hx₁
        · cases hx₂
        · have hk₁ : k₁ = n := Sum.inr.inj hx₁
          have hk₂ : k₂ = n := Sum.inr.inj hx₂
          subst hk₁ hk₂
          have hb : b₁ = b₂ := (Prod.mk.inj (Sum.inr.inj heq)).2
          rw [hb]
      · exact fun hy ↦ image_block_subset_charMap hP hfn_part (Sum.inr n) hy
      · intro hy
        rcases y with k | ⟨k, b⟩
        · cases hy
        · have hk : k = n + 1 := Sum.inr.inj hy
          rw [hk]
          exact ⟨Sum.inr (n, b), rfl, rfl⟩
  have hfn_omega : Semigroup.EndRight.of X fn ∈ omegaMonoid hP :=
    (mem_omegaMonoid_iff_forall_injective_blockMap hP hfn_part).mpr
      fun i ↦ (hfn_bij_block i).1
  let f : omegaMonoid hP := ⟨Semigroup.EndRight.of X fn, hfn_omega⟩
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
  have hsurj_cond : ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
      (charMap hP f.1).unop i = j ∧
        Function.Surjective (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i) :=
    fun _ ⟨i, hi⟩ ↦ ⟨i, hi, (hfn_bij_block i).2⟩
  have hf_reg : IsVonNeumannRegularElem f :=
    (isVonNeumannRegularElem_omegaMonoid_iff hP).mpr hsurj_cond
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
  refine ⟨X, I, P, hP, f, ⟨Sum.inl 0⟩, hfn_bij_block, hchar_ureg, hf_reg, hsurj_cond, ?_⟩
  intro hf_ureg
  obtain ⟨T, hT, _, hfiber⟩ := (isUnitRegularElem_omegaMonoid_iff hP).mp hf_ureg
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
$T(X, \mathcal{P})$ (Theorem 4.4 of `arXiv:2102.10282`, `main.tex:401–412`) under all standing
hypotheses (`Nonempty X` and `IndexedPartition P`). -/
theorem not_char_unit_reg_TXP_unrestricted :
    ¬ (∀ {X I : Type} {P : I → Set X} (hP : IndexedPartition P) [Nonempty X]
        (f : partitionMonoid hP),
        Monoid.IsUnitRegularElem f ↔
          Monoid.IsUnitRegularElem (charHom hP f) ∧
            ∀ j ∈ Set.range (charHom hP f).unop, ∃ i : I,
              Cardinal.mk (P i) = Cardinal.mk (P j) ∧
                f.1.unop '' (P i) = P j ∩ Set.range f.1.unop ∧
                  Function.collapseCard (blockMap hP f.2 i) =
                    Function.deficitCard (blockMap hP f.2 i)) := by
  intro h
  obtain ⟨X, I, P, hP, f, hne, hchar, hblocks, hnot⟩ :=
    exists_not_isUnitRegularElem_partitionMonoid_of_charHom_cond
  have : Nonempty X := hne
  exact hnot ((h hP f).mpr ⟨hchar, hblocks⟩)

/-- Universal refutation of the unrestricted two-condition characterization of unit-regularity in
$\Omega(X, \mathcal{P})$ (Proposition 6.3 of `arXiv:2102.10282`) under all standing hypotheses
(`Nonempty X` and `IndexedPartition P`). -/
theorem not_char_unit_reg_omega_unrestricted :
    ¬ (∀ {X I : Type} {P : I → Set X} (hP : IndexedPartition P) [Nonempty X]
        (f : omegaMonoid hP),
        Monoid.IsUnitRegularElem f ↔
          Monoid.IsUnitRegularElem (charMap hP f.1) ∧
            ∀ j ∈ Set.range (charMap hP f.1).unop, ∃ i : I,
              (charMap hP f.1).unop i = j ∧
                Function.Surjective
                  (blockMap hP (omegaMonoid_le_partitionMonoid hP f.2) i)) := by
  intro h
  obtain ⟨X, I, P, hP, f, hne, _, hchar, _, hblocks, hnot⟩ :=
    exists_not_isUnitRegularElem_omegaMonoid_of_charMap_cond
  have : Nonempty X := hne
  exact hnot ((h hP f).mpr ⟨hchar, hblocks⟩)

end UnitRegularOmegaMonoid

/-! ### 4. Non-Degenerate Infinite and Finite Non-Uniform Partition Benchmarks -/

section Benchmarks

/-- Joint satisfiability and separation witness on an infinite non-uniform partition
($X = \mathbb{N} \oplus (\mathbb{N} \times \mathrm{Bool})$, $I = \mathbb{N} \oplus \mathbb{N}$,
partitioned into infinitely many singleton blocks and infinitely many two-element blocks): there
exists an element $f \in T(X, \mathcal{P})$ that is neither a unit ($f \notin S(X, \mathcal{P})$)
nor idempotent, is unit-regular in $T(X, \mathcal{P})$, and belongs simultaneously to
$\Omega(X, \mathcal{P})$ and $\Gamma(X, \mathcal{P})$. -/
theorem exists_infinite_nonUniform_unitRegular_benchmark :
    ∃ (X I : Type) (P : I → Set X) (hP : IndexedPartition P) (f : partitionMonoid hP),
      Infinite I ∧
        ¬ hP.setoid.IsUniform ∧
        f.1 ∉ partitionPermMonoid hP ∧
        ¬ IsIdempotentElem f ∧
        Monoid.IsUnitRegularElem f ∧
        f.1 ∈ omegaMonoid hP ∧
        f.1 ∈ gammaMonoid hP := by
  let X : Type := ℕ ⊕ (ℕ × Bool)
  let I : Type := ℕ ⊕ ℕ
  let idx : X → I := Sum.elim Sum.inl (fun p ↦ Sum.inr p.1)
  let sm : I → X := Sum.elim Sum.inl (fun n ↦ Sum.inr (n, false))
  let P : I → Set X := fun i ↦ {x : X | idx x = i}
  let hP : IndexedPartition P :=
    ⟨fun hx₁ hx₂ ↦ hx₁.symm.trans hx₂, sm, fun i ↦ by cases i <;> rfl, idx, fun _ ↦ rfl⟩
  let χ : I → I := fun
    | Sum.inl n => Sum.inl n
    | Sum.inr 0 => Sum.inr 1
    | Sum.inr 1 => Sum.inr 2
    | Sum.inr 2 => Sum.inr 1
    | Sum.inr (n + 3) => Sum.inr (n + 3)
  let fn : X → X := fun
    | Sum.inl n => Sum.inl n
    | Sum.inr (0, b) => Sum.inr (1, b)
    | Sum.inr (1, b) => Sum.inr (2, b)
    | Sum.inr (2, b) => Sum.inr (1, b)
    | Sum.inr (n + 3, b) => Sum.inr (n + 3, b)
  let gn : X → X := fun
    | Sum.inl n => Sum.inl n
    | Sum.inr (0, b) => Sum.inr (0, b)
    | Sum.inr (1, b) => Sum.inr (2, b)
    | Sum.inr (2, b) => Sum.inr (1, b)
    | Sum.inr (n + 3, b) => Sum.inr (n + 3, b)
  let ψ : I → I := fun
    | Sum.inl n => Sum.inl n
    | Sum.inr 0 => Sum.inr 0
    | Sum.inr 1 => Sum.inr 2
    | Sum.inr 2 => Sum.inr 1
    | Sum.inr (n + 3) => Sum.inr (n + 3)
  have hfn_idx : ∀ x : X, idx (fn x) = χ (idx x) := by
    rintro (n | ⟨_ | _ | _ | n, b⟩) <;> rfl
  have hgn_idx : ∀ x : X, idx (gn x) = ψ (idx x) := by
    rintro (n | ⟨_ | _ | _ | n, b⟩) <;> rfl
  have hgn_inv : ∀ x : X, gn (gn x) = x := by
    rintro (n | ⟨_ | _ | _ | n, b⟩) <;> rfl
  have hfgf : ∀ x : X, fn (gn (fn x)) = fn x := by
    rintro (n | ⟨_ | _ | _ | n, b⟩) <;> rfl
  have hfn_part : Semigroup.EndRight.of X fn ∈ partitionMonoid hP :=
    (mem_partitionMonoid_iff_setoid_rel hP).mpr fun x y hxy ↦ by
      change idx (fn x) = idx (fn y)
      rw [hfn_idx, hfn_idx]
      exact congrArg χ hxy
  have hgn_part : Semigroup.EndRight.of X gn ∈ partitionMonoid hP :=
    (mem_partitionMonoid_iff_setoid_rel hP).mpr fun x y hxy ↦ by
      change idx (gn x) = idx (gn y)
      rw [hgn_idx, hgn_idx]
      exact congrArg ψ hxy
  let f : partitionMonoid hP := ⟨Semigroup.EndRight.of X fn, hfn_part⟩
  let g : partitionMonoid hP := ⟨Semigroup.EndRight.of X gn, hgn_part⟩
  have hinfI : Infinite I := Infinite.of_injective Sum.inl Sum.inl_injective
  have hnot_unif : ¬ hP.setoid.IsUniform := by
    intro hunif
    have hmem_classes : ∀ m : I, P m ∈ hP.setoid.classes := fun m ↦ by
      refine ⟨hP.some m, Set.ext fun x ↦ ?_⟩
      change x ∈ P m ↔ hP.index x = hP.index (hP.some m)
      rw [hP.index_some, hP.mem_iff_index_eq]
    have hcard : Cardinal.mk (P (Sum.inl 0)) = Cardinal.mk (P (Sum.inr 0)) :=
      Setoid.isUniform_iff_cardinal_eq.mp hunif
        (hmem_classes (Sum.inl 0)) (hmem_classes (Sum.inr 0))
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    let eInl : Unit ≃ P (Sum.inl 0) :=
      { toFun := fun _ ↦ ⟨Sum.inl 0, rfl⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with k | p
          · exact Subtype.ext (congrArg Sum.inl (Sum.inl.inj hx).symm)
          · cases hx }
    let eInr : P (Sum.inr 0) ≃ Bool :=
      { toFun := fun x ↦ Sum.elim (fun _ ↦ false) Prod.snd x.1
        invFun := fun b ↦ ⟨Sum.inr (0, b), rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with k | ⟨k, b⟩
          · cases hx
          · exact Subtype.ext (congrArg (fun n ↦ Sum.inr (n, b)) (Sum.inr.inj hx).symm)
        right_inv := fun _ ↦ rfl }
    let eBU : Bool ≃ Unit := eInr.symm.trans (e.symm.trans eInl.symm)
    exact Bool.false_ne_true (eBU.injective (Subsingleton.elim _ _))
  have hnot_perm : f.1 ∉ partitionPermMonoid hP := by
    intro hperm
    have hbij := ((mem_partitionPermMonoid_iff hP).mp hperm).2
    have heq : f.1.unop (Sum.inr (0, false)) = f.1.unop (Sum.inr (2, false)) := rfl
    exact absurd (hbij.1 heq) (by decide)
  have hnot_idem : ¬ IsIdempotentElem f := by
    intro hidem
    have heq :=
      congrArg (fun m : partitionMonoid hP ↦ m.1.unop (Sum.inr (0, false))) hidem
    change fn (fn (Sum.inr (0, false))) = fn (Sum.inr (0, false)) at heq
    cases heq
  have hureg : Monoid.IsUnitRegularElem f := by
    let u : (partitionMonoid hP)ˣ :=
      { val := g
        inv := g
        val_inv := Subtype.ext (Semigroup.EndRight.ext hgn_inv)
        inv_val := Subtype.ext (Semigroup.EndRight.ext hgn_inv) }
    exact ⟨u, Subtype.ext (Semigroup.EndRight.ext hfgf)⟩
  have homega : f.1 ∈ omegaMonoid hP := by
    refine ⟨hfn_part, fun x y hne hrel heq ↦ hne ?_⟩
    rcases x with n₁ | ⟨_ | _ | _ | n₁, b₁⟩ <;> rcases y with n₂ | ⟨_ | _ | _ | n₂, b₂⟩ <;>
      cases hrel
    · exact congrArg Sum.inl (Sum.inl.inj heq)
    · exact congrArg (fun b ↦ Sum.inr (0, b)) (Prod.mk.inj (Sum.inr.inj heq)).2
    · exact congrArg (fun b ↦ Sum.inr (1, b)) (Prod.mk.inj (Sum.inr.inj heq)).2
    · exact congrArg (fun b ↦ Sum.inr (2, b)) (Prod.mk.inj (Sum.inr.inj heq)).2
    · exact congrArg (fun b ↦ Sum.inr (n₁ + 3, b)) (Prod.mk.inj (Sum.inr.inj heq)).2
  have hgamma : f.1 ∈ gammaMonoid hP := by
    refine ⟨hfn_part, fun i ↦ ⟨χ i, Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩⟩
    · rintro ⟨x, hx, rfl⟩
      change idx (fn x) = χ i
      rw [hfn_idx]
      exact congrArg χ hx
    · rcases i with n | (_ | _ | _ | n)
      · rcases y with k | p
        · have hk : k = n := Sum.inl.inj hy
          rw [hk]
          exact ⟨Sum.inl n, rfl, rfl⟩
        · cases hy
      · rcases y with k | ⟨k, b⟩
        · cases hy
        · have hk : k = 1 := Sum.inr.inj hy
          rw [hk]
          exact ⟨Sum.inr (0, b), rfl, rfl⟩
      · rcases y with k | ⟨k, b⟩
        · cases hy
        · have hk : k = 2 := Sum.inr.inj hy
          rw [hk]
          exact ⟨Sum.inr (1, b), rfl, rfl⟩
      · rcases y with k | ⟨k, b⟩
        · cases hy
        · have hk : k = 1 := Sum.inr.inj hy
          rw [hk]
          exact ⟨Sum.inr (2, b), rfl, rfl⟩
      · rcases y with k | ⟨k, b⟩
        · cases hy
        · have hk : k = n + 3 := Sum.inr.inj hy
          rw [hk]
          exact ⟨Sum.inr (n + 3, b), rfl, rfl⟩
  exact ⟨X, I, P, hP, f, hinfI, hnot_unif, hnot_perm, hnot_idem, hureg, homega, hgamma⟩

/-- Non-vacuity witness for the standing hypotheses of `arXiv:2102.10282`: there exist a nonempty
set $X$, an infinite index set $I$, a non-uniform indexed partition
$\mathcal{P} = \{P_i\}_{i \in I}$ with nonempty blocks, and a non-unit, non-idempotent
unit-regular transformation
$f \in \Omega(X, \mathcal{P}) \cap \Gamma(X, \mathcal{P}) \subseteq T(X, \mathcal{P})$. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (X I : Type) (P : I → Set X) (hP : IndexedPartition P) (f : partitionMonoid hP),
      Nonempty X ∧ (∀ i : I, (P i).Nonempty) ∧
        Infinite I ∧ ¬ hP.setoid.IsUniform ∧
        f.1 ∉ partitionPermMonoid hP ∧ ¬ IsIdempotentElem f ∧
        Monoid.IsUnitRegularElem f ∧ f.1 ∈ omegaMonoid hP ∧ f.1 ∈ gammaMonoid hP := by
  obtain ⟨X, I, P, hP, f, hinfI, hnunif, hnperm, hnidem, hureg, homega, hgamma⟩ :=
    exists_infinite_nonUniform_unitRegular_benchmark
  obtain ⟨i₀⟩ := @Infinite.nonempty I hinfI
  exact ⟨X, I, P, hP, f, ⟨hP.some i₀⟩, fun i ↦ ⟨hP.some i, hP.some_mem i⟩, hinfI, hnunif,
    hnperm, hnidem, hureg, homega, hgamma⟩

private abbrev fin5Idx : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2

private abbrev fin5Some : Fin 3 → Fin 5
  | 0 => 0
  | 1 => 2
  | 2 => 4

private abbrev fin5Block (i : Fin 3) : Set (Fin 5) :=
  {x : Fin 5 | fin5Idx x = i}

private abbrev fin5Partition : IndexedPartition fin5Block :=
  ⟨fun hx₁ hx₂ ↦ hx₁.symm.trans hx₂, fin5Some, fun i ↦ by fin_cases i <;> rfl, fin5Idx,
    fun _ ↦ rfl⟩

/-- Concrete benchmark on `Fin 5` partitioned into the non-uniform blocks $\{0, 1\}$, $\{2, 3\}$,
and $\{4\}$ ($I = \mathrm{Fin}\,3$), verifying `ncard_unitInnerInverses_endRight` on an explicit
non-bijective partition-preserving transformation $f \in T(\mathrm{Fin}\,5, \mathcal{P})$ with
$|\mathrm{im}(f)^c| = 2$ and $|U(f)| = 2! \cdot (2 \cdot 2 \cdot 1) = 8$. -/
theorem ncard_unitInnerInverses_fin5_benchmark :
    ∃ (P : Fin 3 → Set (Fin 5)) (hP : IndexedPartition P) (f : Semigroup.EndRight (Fin 5)),
      P 0 = {0, 1} ∧ P 1 = {2, 3} ∧ P 2 = {4} ∧
        f ∈ partitionMonoid hP ∧
        ¬ Function.Bijective f.unop ∧
        (Set.range f.unop)ᶜ.ncard = 2 ∧
        (unitInnerInverses f).ncard = 8 := by
  let fn : Fin 5 → Fin 5
    | 0 => 0
    | 1 => 0
    | 2 => 2
    | 3 => 3
    | 4 => 2
  let f : Semigroup.EndRight (Fin 5) := MulOpposite.op fn
  have hP0 : fin5Block 0 = {0, 1} := by
    ext x; fin_cases x <;> decide
  have hP1 : fin5Block 1 = {2, 3} := by
    ext x; fin_cases x <;> decide
  have hP2 : fin5Block 2 = {4} := by
    ext x; fin_cases x <;> decide
  have hf_part : f ∈ partitionMonoid fin5Partition := by
    rw [mem_partitionMonoid_iff_setoid_rel]
    intro x y hxy
    change fin5Idx x = fin5Idx y at hxy
    change fin5Idx (fn x) = fin5Idx (fn y)
    fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  have hf_not_bij : ¬ Function.Bijective f.unop := by
    intro hbij
    have heq : f.unop 0 = f.unop 1 := rfl
    exact absurd (hbij.1 heq) (by decide)
  have hrange : Set.range f.unop = ({0, 2, 3} : Set (Fin 5)) := by
    ext y
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ?_⟩
    · change fn x = y at hx
      fin_cases x <;> subst hx <;> decide
    · fin_cases y
      · exact ⟨0, rfl⟩
      · exact absurd hy (by decide)
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact absurd hy (by decide)
  have hcompl : (Set.range f.unop)ᶜ = ({1, 4} : Set (Fin 5)) := by
    rw [hrange]
    ext y; fin_cases y <;> decide
  have hcompl_card : (Set.range f.unop)ᶜ.ncard = 2 := by
    rw [hcompl, Set.ncard_pair (by decide)]
  have hfib0 : f.unop ⁻¹' {0} = ({0, 1} : Set (Fin 5)) := by
    ext x
    change fn x = 0 ↔ x ∈ ({0, 1} : Set (Fin 5))
    fin_cases x <;> decide
  have hfib2 : f.unop ⁻¹' {2} = ({2, 4} : Set (Fin 5)) := by
    ext x
    change fn x = 2 ↔ x ∈ ({2, 4} : Set (Fin 5))
    fin_cases x <;> decide
  have hfib3 : f.unop ⁻¹' {3} = ({3} : Set (Fin 5)) := by
    ext x
    change fn x = 3 ↔ x ∈ ({3} : Set (Fin 5))
    fin_cases x <;> decide
  have hprod : (∏ᶠ y ∈ Set.range f.unop, (f.unop ⁻¹' {y}).ncard) = 4 := by
    rw [hrange, finprod_mem_insert _ (by decide) (Set.toFinite _),
      finprod_mem_insert _ (by decide) (Set.toFinite _), finprod_mem_singleton,
      hfib0, hfib2, hfib3, Set.ncard_pair (by decide), Set.ncard_pair (by decide),
      Set.ncard_singleton]
    rfl
  refine ⟨fin5Block, fin5Partition, f, hP0, hP1, hP2, hf_part, hf_not_bij, hcompl_card, ?_⟩
  rw [ncard_unitInnerInverses_endRight, hcompl_card, hprod]
  rfl

/-- Concrete separation benchmark on `Fin 5` partitioned into the non-uniform blocks $\{0, 1\}$,
$\{2, 3\}$, and $\{4\}$ ($I = \mathrm{Fin}\,3$), exhibiting explicit partition-preserving
transformations separating `partitionMonoid`, `sigmaMonoid` (which coincides with
`doubleEquivMonoid` on any finite index set), `gammaMonoid`, `omegaMonoid`, and
`partitionPermMonoid`. -/
theorem fin5_partition_submonoids_separation :
    ∃ (P : Fin 3 → Set (Fin 5)) (hP : IndexedPartition P)
      (f_part f_sig f_gam f_omg f_gam_omg : Semigroup.EndRight (Fin 5)),
      P 0 = {0, 1} ∧ P 1 = {2, 3} ∧ P 2 = {4} ∧
        sigmaMonoid hP = doubleEquivMonoid hP ∧
        (f_part ∈ partitionMonoid hP ∧ f_part ∉ sigmaMonoid hP ∧
          f_part ∉ gammaMonoid hP ∧ f_part ∉ omegaMonoid hP) ∧
        (f_sig ∈ sigmaMonoid hP ∧ f_sig ∈ doubleEquivMonoid hP ∧
          f_sig ∉ gammaMonoid hP ∧ f_sig ∉ omegaMonoid hP) ∧
        (f_gam ∈ gammaMonoid hP ∧ f_gam ∉ sigmaMonoid hP ∧
          f_gam ∉ doubleEquivMonoid hP ∧ f_gam ∉ omegaMonoid hP) ∧
        (f_omg ∈ omegaMonoid hP ∧ f_omg ∉ sigmaMonoid hP ∧
          f_omg ∉ doubleEquivMonoid hP ∧ f_omg ∉ gammaMonoid hP) ∧
        (f_gam_omg ∈ gammaMonoid hP ∧ f_gam_omg ∈ omegaMonoid hP ∧
          f_gam_omg ∉ partitionPermMonoid hP) := by
  have hP0 : fin5Block 0 = {0, 1} := by ext x; fin_cases x <;> decide
  have hP1 : fin5Block 1 = {2, 3} := by ext x; fin_cases x <;> decide
  have hP2 : fin5Block 2 = {4} := by ext x; fin_cases x <;> decide
  have hsig_eq_dbl : sigmaMonoid fin5Partition = doubleEquivMonoid fin5Partition := by
    ext g
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · have hgP : g ∈ partitionMonoid fin5Partition :=
        sigmaMonoid_le_partitionMonoid fin5Partition hg
      have hsurj := (mem_sigmaMonoid_iff_surjective_charMap fin5Partition hgP).mp hg
      exact (mem_doubleEquivMonoid_iff_injective_charMap fin5Partition hgP).mpr
        (Finite.surjective_iff_bijective.mp hsurj).1
    · have hgP : g ∈ partitionMonoid fin5Partition :=
        doubleEquivMonoid_le_partitionMonoid fin5Partition hg
      have hinj := (mem_doubleEquivMonoid_iff_injective_charMap fin5Partition hgP).mp hg
      exact (mem_sigmaMonoid_iff_surjective_charMap fin5Partition hgP).mpr
        (Finite.injective_iff_bijective.mp hinj).2
  let fn_part : Fin 5 → Fin 5 := fun _ ↦ 0
  let fn_sig : Fin 5 → Fin 5 := fun
    | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4
  let fn_gam : Fin 5 → Fin 5 := fun _ ↦ 4
  let fn_omg : Fin 5 → Fin 5 := fun
    | 0 => 2 | 1 => 3 | 2 => 2 | 3 => 3 | 4 => 0
  let fn_gam_omg : Fin 5 → Fin 5 := fun
    | 0 => 2 | 1 => 3 | 2 => 2 | 3 => 3 | 4 => 4
  let f_part : Semigroup.EndRight (Fin 5) := MulOpposite.op fn_part
  let f_sig : Semigroup.EndRight (Fin 5) := MulOpposite.op fn_sig
  let f_gam : Semigroup.EndRight (Fin 5) := MulOpposite.op fn_gam
  let f_omg : Semigroup.EndRight (Fin 5) := MulOpposite.op fn_omg
  let f_gam_omg : Semigroup.EndRight (Fin 5) := MulOpposite.op fn_gam_omg
  have hf_part_mem : f_part ∈ partitionMonoid fin5Partition :=
    (mem_partitionMonoid_iff_setoid_rel fin5Partition).mpr fun _ _ _ ↦ rfl
  have hf_sig_mem : f_sig ∈ partitionMonoid fin5Partition := by
    rw [mem_partitionMonoid_iff_setoid_rel]
    intro x y hxy
    change fin5Idx x = fin5Idx y at hxy
    change fin5Idx (fn_sig x) = fin5Idx (fn_sig y)
    fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  have hf_gam_mem : f_gam ∈ partitionMonoid fin5Partition :=
    (mem_partitionMonoid_iff_setoid_rel fin5Partition).mpr fun _ _ _ ↦ rfl
  have hf_omg_mem : f_omg ∈ partitionMonoid fin5Partition := by
    rw [mem_partitionMonoid_iff_setoid_rel]
    intro x y hxy
    change fin5Idx x = fin5Idx y at hxy
    change fin5Idx (fn_omg x) = fin5Idx (fn_omg y)
    fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  have hf_gam_omg_mem : f_gam_omg ∈ partitionMonoid fin5Partition := by
    rw [mem_partitionMonoid_iff_setoid_rel]
    intro x y hxy
    change fin5Idx x = fin5Idx y at hxy
    change fin5Idx (fn_gam_omg x) = fin5Idx (fn_gam_omg y)
    fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  refine ⟨fin5Block, fin5Partition, f_part, f_sig, f_gam, f_omg, f_gam_omg,
    hP0, hP1, hP2, hsig_eq_dbl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hf_part_mem, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨y, ⟨x, hx⟩, hy⟩ := h.2 1
      change fn_part x = y at hx
      change fin5Idx y = 1 at hy
      subst hx
      fin_cases x <;> exact absurd hy (by decide)
    · obtain ⟨j, hj⟩ := h.2 0
      fin_cases j
      · have h1 : (1 : Fin 5) ∈ f_part.unop '' fin5Block 0 :=
          hj.symm ▸ (by decide : (1 : Fin 5) ∈ fin5Block 0)
        obtain ⟨x, _, hx⟩ := h1
        change fn_part x = 1 at hx
        fin_cases x <;> cases hx
      · have h0 : (0 : Fin 5) ∈ fin5Block 1 := hj ▸ ⟨0, by decide, rfl⟩
        exact absurd h0 (by decide)
      · have h0 : (0 : Fin 5) ∈ fin5Block 2 := hj ▸ ⟨0, by decide, rfl⟩
        exact absurd h0 (by decide)
    · exact h.2 (by decide : (0 : Fin 5) ≠ 1) rfl rfl
  · have hsig : f_sig ∈ sigmaMonoid fin5Partition := by
      refine ⟨hf_sig_mem, fun i ↦ ?_⟩
      fin_cases i
      · exact ⟨0, ⟨0, rfl⟩, rfl⟩
      · exact ⟨2, ⟨2, rfl⟩, rfl⟩
      · exact ⟨4, ⟨4, rfl⟩, rfl⟩
    refine ⟨hsig, hsig_eq_dbl ▸ hsig, fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨j, hj⟩ := h.2 0
      fin_cases j
      · have h1 : (1 : Fin 5) ∈ f_sig.unop '' fin5Block 0 :=
          hj.symm ▸ (by decide : (1 : Fin 5) ∈ fin5Block 0)
        obtain ⟨x, _, hx⟩ := h1
        change fn_sig x = 1 at hx
        fin_cases x <;> cases hx
      · have h0 : (0 : Fin 5) ∈ fin5Block 1 := hj ▸ ⟨0, by decide, rfl⟩
        exact absurd h0 (by decide)
      · have h0 : (0 : Fin 5) ∈ fin5Block 2 := hj ▸ ⟨0, by decide, rfl⟩
        exact absurd h0 (by decide)
    · exact h.2 (by decide : (0 : Fin 5) ≠ 1) rfl rfl
  · have hgam : f_gam ∈ gammaMonoid fin5Partition := by
      refine ⟨hf_gam_mem, fun i ↦ ⟨2, Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩⟩
      · rintro ⟨_, _, rfl⟩; rfl
      · fin_cases y <;> try exact absurd hy (by decide)
        exact ⟨fin5Some i, fin5Partition.some_mem i, rfl⟩
    have hnsig : f_gam ∉ sigmaMonoid fin5Partition := fun h ↦ by
      obtain ⟨y, ⟨x, hx⟩, hy⟩ := h.2 0
      change fn_gam x = y at hx
      change fin5Idx y = 0 at hy
      subst hx
      fin_cases x <;> exact absurd hy (by decide)
    exact ⟨hgam, hnsig, hsig_eq_dbl ▸ hnsig,
      fun h ↦ h.2 (by decide : (0 : Fin 5) ≠ 1) rfl rfl⟩
  · have homg : f_omg ∈ omegaMonoid fin5Partition := by
      refine ⟨hf_omg_mem, fun x y hne hrel heq ↦ ?_⟩
      change fin5Idx x = fin5Idx y at hrel
      change fn_omg x = fn_omg y at heq
      fin_cases x <;> fin_cases y <;> revert hne hrel heq <;> decide
    have hnsig : f_omg ∉ sigmaMonoid fin5Partition := fun h ↦ by
      obtain ⟨y, ⟨x, hx⟩, hy⟩ := h.2 2
      change fn_omg x = y at hx
      change fin5Idx y = 2 at hy
      subst hx
      fin_cases x <;> exact absurd hy (by decide)
    refine ⟨homg, hnsig, hsig_eq_dbl ▸ hnsig, fun h ↦ ?_⟩
    obtain ⟨j, hj⟩ := h.2 2
    fin_cases j
    · have h1 : (1 : Fin 5) ∈ f_omg.unop '' fin5Block 2 :=
        hj.symm ▸ (by decide : (1 : Fin 5) ∈ fin5Block 0)
      obtain ⟨x, hx, hfx⟩ := h1
      change fin5Idx x = 2 at hx
      change fn_omg x = 1 at hfx
      fin_cases x <;> revert hx hfx <;> decide
    · have h0 : (0 : Fin 5) ∈ fin5Block 1 := hj ▸ ⟨4, by decide, rfl⟩
      exact absurd h0 (by decide)
    · have h0 : (0 : Fin 5) ∈ fin5Block 2 := hj ▸ ⟨4, by decide, rfl⟩
      exact absurd h0 (by decide)
  · refine ⟨⟨hf_gam_omg_mem, fun i ↦ ?_⟩, ⟨hf_gam_omg_mem, fun x y hne hrel heq ↦ ?_⟩,
      fun hperm ↦ ?_⟩
    · fin_cases i
      · refine ⟨1, Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
        · rintro ⟨x, hx, rfl⟩
          change fin5Idx x = 0 at hx
          change fin5Idx (fn_gam_omg x) = 1
          fin_cases x <;> revert hx <;> decide
        · fin_cases y <;> try exact absurd hy (by decide)
          · exact ⟨0, rfl, rfl⟩
          · exact ⟨1, rfl, rfl⟩
      · refine ⟨1, Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
        · rintro ⟨x, hx, rfl⟩
          change fin5Idx x = 1 at hx
          change fin5Idx (fn_gam_omg x) = 1
          fin_cases x <;> revert hx <;> decide
        · fin_cases y <;> try exact absurd hy (by decide)
          · exact ⟨2, rfl, rfl⟩
          · exact ⟨3, rfl, rfl⟩
      · refine ⟨2, Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩⟩
        · rintro ⟨x, hx, rfl⟩
          change fin5Idx x = 2 at hx
          change fin5Idx (fn_gam_omg x) = 2
          fin_cases x <;> revert hx <;> decide
        · fin_cases y <;> try exact absurd hy (by decide)
          exact ⟨4, rfl, rfl⟩
    · change fin5Idx x = fin5Idx y at hrel
      change fn_gam_omg x = fn_gam_omg y at heq
      fin_cases x <;> fin_cases y <;> revert hne hrel heq <;> decide
    · have hbij := ((mem_partitionPermMonoid_iff fin5Partition).mp hperm).2
      have heq : f_gam_omg.unop 0 = f_gam_omg.unop 2 := rfl
      exact absurd (hbij.1 heq) (by decide)

end Benchmarks

end Papers.arxiv_2102_10282
