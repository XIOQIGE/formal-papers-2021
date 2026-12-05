/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soon-Mo Jung, "Extension of isometries in
   real Hilbert spaces", arXiv:2112.13563 (v1), https://arxiv.org/abs/2112.13563. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13563.SecondOrderExt

/-!
# Whole-Space Isometric Extensions and Hilbert-Space Orthogonal Decomposition

This module formalizes Sections 8 and 10 of Soon-Mo Jung, *"Extension of isometries in real
Hilbert spaces"* (`arXiv:2112.13563v1`).

We construct the extension intervals $\tilde{J}$ (`tildeInterval`, `tildeIntervalSet`) and the
orthogonal series extension $G_2$ (`wholeSpaceExt`), prove summability of its defining series on
all of $M_a$ together with inner-product preservation, $d_a$-isometry, and linearity on
$\mathrm{GS}^2(\tilde{J}, p) - p$, formalize the repaired completeness lemmas (Lemmas 8.1 and 8.2)
and the repaired main whole-space extension theorem (Theorem 8.3) along with its global
$\Lambda = \mathbb{N}$ corollary, establish the Hilbert-space orthogonal decomposition and
orthonormal basis partition of Section 10, and certify simultaneous non-vacuity of all hypotheses on
an infinite-dimensional witness in `MaSpace geomHalfWeight geomHalfWeight_pos`.

## Main declarations

* `Papers.arxiv_2112_13563.tildeInterval`, `Papers.arxiv_2112_13563.tildeIntervalSet`,
  `Papers.arxiv_2112_13563.indexSet_tildeIntervalSet`,
  `Papers.arxiv_2112_13563.indexSet_genSpanTwo_tildeIntervalSet`,
  `Papers.arxiv_2112_13563.genSpanTwo_tildeIntervalSet_eq_univ`:
  the extension cylinder/interval $\tilde{J}$ and its index-set and whole-space characterizations.
* `Papers.arxiv_2112_13563.wholeSpaceExt`,
  `Papers.arxiv_2112_13563.hasSum_translated_wholeSpaceExt`,
  `Papers.arxiv_2112_13563.inner_translated_wholeSpaceExt_eq`,
  `Papers.arxiv_2112_13563.isDaIsometryOn_wholeSpaceExt`,
  `Papers.arxiv_2112_13563.wholeSpaceExt_translated_isLinearMap`,
  `Papers.arxiv_2112_13563.wholeSpaceExtLinearIsometry`,
  `Papers.arxiv_2112_13563.wholeSpaceExtRangeSubmodule`:
  orthogonal series extension $G_2$, unconditional series convergence, linear isometry structure,
  and closed Hilbert range subspace.
* `Papers.arxiv_2112_13563.orthonormal_extTwo_translated_basisVec`,
  `Papers.arxiv_2112_13563.orthogonal_span_extTwo_translated_basisVec_eq_bot`,
  `Papers.arxiv_2112_13563.extTwoImageHilbertBasis`,
  `Papers.arxiv_2112_13563.orthogonal_span_e'_eq_bot_in_wholeSpaceExtRange`,
  `Papers.arxiv_2112_13563.wholeSpaceExtRangeHilbertBasis`:
  repaired completeness of the image orthonormal family in $\mathrm{GS}^2(E_2, q) - q$ and
  completeness of $\{a_i^{-1} e'_i\}_{i \in \Lambda}$ in $G_2(\mathrm{GS}^2(\tilde{J}, p)) - q$.
* `Papers.arxiv_2112_13563.wholeSpaceExt_extension_thm`,
  `Papers.arxiv_2112_13563.wholeSpaceExt_univ_extension_thm`:
  repaired whole-space extension theorem and global $\Lambda = \mathbb{N}$ corollary.
* `Papers.arxiv_2112_13563.genSpanTwoSubmodule_le_wholeSpaceExtRangeSubmodule`,
  `Papers.arxiv_2112_13563.wholeSpaceExtRangeSubmodule_eq_sup_orthogonal_inf`,
  `Papers.arxiv_2112_13563.wholeSpaceExtOrthogonalComplementHilbertBasis`,
  `Papers.arxiv_2112_13563.combined_orthonormal_hilbertBasis_wholeSpaceExtRange`:
  Section 10 Hilbert-space orthogonal decomposition and orthonormal family partition.
* `Papers.arxiv_2112_13563.witnessSet`,
  `Papers.arxiv_2112_13563.wholeSpaceExt_witness_joint_nonvacuity`:
  concrete infinite-dimensional joint non-vacuity witness under `geomHalfWeight`.

## Source correspondence

* `main.tex` (`arXiv:2112.13563v1`, Sections 8 and 10):
  - `def:3.5` and `eq:2021-10-21-1`: `tildeInterval`, `tildeIntervalSet`, `wholeSpaceExt`,
    `wholeSpaceExt_eq_tsum_indexSet_tildeIntervalSet`
  - `lem:8.1` (repaired): `orthonormal_extTwo_translated_basisVec`,
    `eq_zero_of_orthogonal_extTwo_translated_basisVec`,
    `orthogonal_span_extTwo_translated_basisVec_eq_bot`, `extTwoImageHilbertBasis`
  - Unnumbered lemma (`lines 3157–3214`): `indexSet_genSpanTwo_tildeIntervalSet`
  - `lem:8.2`: `wholeSpaceExt_basisVec_mem_rangeSubmodule`,
    `eq_zero_of_orthogonal_e'_mem_rangeSubmodule`,
    `orthogonal_span_e'_eq_bot_in_wholeSpaceExtRange`, `wholeSpaceExtRangeHilbertBasis`
  - `thm:3.17` (repaired): `wholeSpaceExt_extension_thm`, `wholeSpaceExt_univ_extension_thm`
  - `sec:10`: `isClosed_wholeSpaceExtRange`, `completeSpace_wholeSpaceExtRangeSubmodule`,
    `genSpanTwoSubmodule_le_wholeSpaceExtRangeSubmodule`,
    `wholeSpaceExtRangeSubmodule_eq_sup_orthogonal_inf`,
    `inv_smul_e'_mem_orthogonal_inf_wholeSpaceExtRange`,
    `wholeSpaceExtOrthogonalComplementHilbertBasis`,
    `combined_orthonormal_hilbertBasis_wholeSpaceExtRange`

## Formalization Notes

* Lemma 8.1 (`lem:8.1`) and Theorem 8.3 (`thm:3.17`) rely on Theorem 6.2 (`thm:3.7`) to expand
  points of $\mathrm{GS}^2(E_1, p)$ in $\{e_i\}_{i \in \Lambda(\mathrm{GS}^2(E_1, p))}$. Both
  results hold once `IsCoordProd (genSpanTwo E₁ p)` is assumed (see
  `README.md#formalization-notes`). Without `IsCoordProd (genSpanTwo E₁ p)`, completeness
  in Lemma 8.1 and the extension properties in Theorem 8.3 fail on the bounded diagonal set
  $\{0, e_0 + e_1\}$.
-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2112_13563

variable {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}

/-! ### Section 1: The extension interval $\tilde{J}$ and its index set -/

section TildeInterval

/-- The basic cylinder or basic interval $\tilde{J} = \prod_{i=0}^\infty \tilde{J}_i$ with
$\tilde{J}_i = [0, 1]$ for $i \in \Lambda$ and $\tilde{J}_i = \{p_i\}$ for $i \notin \Lambda$. -/
def tildeInterval (Λ : Set ℕ) (p : MaSpace a ha) (hp : p ∈ unitCube a ha) :
    BasicInterval :=
  BasicInterval.ofCoordSet Λ p ((mem_unitCube_iff p).mp hp)

/-- Unfolding lemma for `tildeInterval`. -/
theorem tildeInterval_def (Λ : Set ℕ) (p : MaSpace a ha) (hp : p ∈ unitCube a ha) :
    tildeInterval Λ p hp = BasicInterval.ofCoordSet Λ p ((mem_unitCube_iff p).mp hp) :=
  rfl

/-- Set realization $\tilde{J} \subseteq M_a$ of `tildeInterval Λ p hp`. -/
def tildeIntervalSet (Λ : Set ℕ) (p : MaSpace a ha) (hp : p ∈ unitCube a ha) :
    Set (MaSpace a ha) :=
  (tildeInterval Λ p hp).toSet

/-- Unfolding lemma for `tildeIntervalSet`. -/
theorem tildeIntervalSet_def (Λ : Set ℕ) (p : MaSpace a ha) (hp : p ∈ unitCube a ha) :
    tildeIntervalSet Λ p hp = (tildeInterval Λ p hp).toSet :=
  rfl

/-- `tildeIntervalSet Λ p hp` is a translated basic cylinder or basic interval. -/
theorem isTranslatedBasic_tildeIntervalSet (Λ : Set ℕ) (p : MaSpace a ha)
    (hp : p ∈ unitCube a ha) : IsTranslatedBasic (tildeIntervalSet Λ p hp) := by
  refine ⟨tildeInterval Λ p hp, 0, ?_⟩
  ext x
  simp [tildeIntervalSet, translation_apply]

/-- The base point `p` belongs to `tildeIntervalSet Λ p hp`. -/
theorem mem_tildeIntervalSet_self (Λ : Set ℕ) (p : MaSpace a ha) (hp : p ∈ unitCube a ha) :
    p ∈ tildeIntervalSet Λ p hp :=
  BasicInterval.mem_toSet_ofCoordSet_self Λ p hp

/-- Coordinate characterization of `tildeIntervalSet Λ p hp`. -/
theorem mem_tildeIntervalSet_iff (Λ : Set ℕ) (p : MaSpace a ha) (hp : p ∈ unitCube a ha)
    (x : MaSpace a ha) :
    x ∈ tildeIntervalSet Λ p hp ↔
      (∀ i, i ∉ Λ → x i = p i) ∧ (∀ i ∈ Λ, x i ∈ Set.Icc (0 : ℝ) 1) := by
  rw [tildeIntervalSet_def, tildeInterval_def, BasicInterval.toSet_ofCoordSet]
  rfl

/-- Index set of `tildeIntervalSet Λ p hp` equals `Λ` under square-summable weights. -/
theorem indexSet_tildeIntervalSet (hsum : Summable fun i ↦ a i ^ 2) (Λ : Set ℕ)
    (p : MaSpace a ha) (hp : p ∈ unitCube a ha) :
    indexSet (tildeIntervalSet Λ p hp) = Λ :=
  BasicInterval.indexSet_toSet_ofCoordSet hsum Λ p ((mem_unitCube_iff p).mp hp)

private lemma indexSet_tildeIntervalSet_uncond (Λ : Set ℕ) (p : MaSpace a ha)
    (hp : p ∈ unitCube a ha) : indexSet (tildeIntervalSet Λ p hp) = Λ := by
  refine Set.Subset.antisymm ?_ fun i hi ↦ ?_
  · intro i hi
    by_contra hiΛ
    have hi₄ : i ∈ (tildeInterval Λ p hp).Λ₄ := hiΛ
    exact (tildeInterval Λ p hp).indexSet_toSet_subset hi hi₄
  · have hi₄ : i ∉ (tildeInterval Λ p hp).Λ₄ := by
      rw [tildeInterval_def]
      exact fun h ↦ h hi
    obtain ⟨β, hβ, hmem⟩ := BasicInterval.exists_add_smul_basisVec_mem_toSet_of_notMem
      (mem_tildeIntervalSet_self Λ p hp) hi₄
    exact (mem_indexSet_iff _ _).mpr ⟨p, mem_tildeIntervalSet_self Λ p hp, β, hβ, hmem⟩

/-- The index set of $\mathrm{GS}^2(\tilde{J}, p)$ equals $\Lambda$. -/
theorem indexSet_genSpanTwo_tildeIntervalSet (Λ : Set ℕ) (p : MaSpace a ha)
    (hp : p ∈ unitCube a ha) :
    indexSet (genSpanTwo (tildeIntervalSet Λ p hp) p) = Λ := by
  rw [indexSet_genSpanTwo_of_isTranslatedBasic (isTranslatedBasic_tildeIntervalSet Λ p hp)
      (mem_tildeIntervalSet_self Λ p hp)]
  exact indexSet_tildeIntervalSet_uncond Λ p hp

/-- When `Λ = Set.univ`, the second-order span of `tildeIntervalSet Set.univ p hp` is all of
`MaSpace a ha`. -/
theorem genSpanTwo_tildeIntervalSet_eq_univ (p : MaSpace a ha) (hp : p ∈ unitCube a ha) :
    genSpanTwo (tildeIntervalSet Set.univ p hp) p = Set.univ := by
  rw [← indexSet_genSpanTwo_eq_univ_iff (mem_tildeIntervalSet_self Set.univ p hp)]
  exact indexSet_genSpanTwo_tildeIntervalSet Set.univ p hp

/-- Coordinate characterization of `genSpanTwo (tildeIntervalSet Λ p hp) p`. -/
theorem mem_genSpanTwo_tildeIntervalSet_iff (Λ : Set ℕ) (p : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (u : MaSpace a ha) :
    u ∈ genSpanTwo (tildeIntervalSet Λ p hp) p ↔ ∀ i, i ∉ Λ → u i = p i := by
  rw [genSpanTwo_eq_genSpan_of_isTranslatedBasic (isTranslatedBasic_tildeIntervalSet Λ p hp)
      (mem_tildeIntervalSet_self Λ p hp),
    genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic
      (isTranslatedBasic_tildeIntervalSet Λ p hp) (mem_tildeIntervalSet_self Λ p hp),
    indexSet_tildeIntervalSet_uncond Λ p hp]
  rfl

end TildeInterval

/-! ### Section 2: The orthogonal series extension $G_2$ and its linear isometry structure -/

section WholeSpaceDef

/-- The whole-space orthogonal series extension $G_2(u) = q + \sum_{i \in \Lambda}
\langle u - p, a_i^{-1} e_i \rangle_a\, a_i^{-1} e'_i$. -/
def wholeSpaceExt (Λ : Set ℕ) (p q : MaSpace a ha) (e' : ℕ → MaSpace a ha)
    (u : MaSpace a ha) : MaSpace a ha :=
  q + ∑' i : ℕ, @ite _ (i ∈ Λ) (Classical.propDecidable _)
    (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0

/-- Unfolding lemma for `wholeSpaceExt`. -/
theorem wholeSpaceExt_def (Λ : Set ℕ) (p q : MaSpace a ha) (e' : ℕ → MaSpace a ha)
    (u : MaSpace a ha) :
    wholeSpaceExt Λ p q e' u =
      q + ∑' i : ℕ, @ite _ (i ∈ Λ) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0 :=
  rfl

private lemma translated_sub_eq_sub (g : MaSpace a ha → MaSpace a ha) (p q u : MaSpace a ha) :
    (translation (-q) ∘ g ∘ translation p) (u - p) = g u - q := by
  simp only [Function.comp_apply, translation_apply, sub_add_cancel]
  exact (sub_eq_add_neg (g u) q).symm

private lemma translated_add_eq_sub (g : MaSpace a ha → MaSpace a ha) (p q x : MaSpace a ha) :
    (translation (-q) ∘ g ∘ translation p) x = g (p + x) - q := by
  simp only [Function.comp_apply, translation_apply]
  rw [add_comm x p, sub_eq_add_neg]

/-- Summability of the defining series of `wholeSpaceExt` for every `u : MaSpace a ha` whenever
`{(a i.1)⁻¹ • e' i.1}_{i : Λ}` is orthonormal. -/
theorem summable_translated_wholeSpaceExt (Λ : Set ℕ) (p : MaSpace a ha)
    {e' : ℕ → MaSpace a ha} (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (u : MaSpace a ha) :
    Summable fun i : ℕ ↦ @ite _ (i ∈ Λ) (Classical.propDecidable _)
      (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0 := by
  classical
  have hcoord : Summable fun i : ℕ ↦ ‖⟪u - p, orthonormalBasisVec a ha i⟫_ℝ‖ ^ 2 := by
    have h0 := (orthonormal_orthonormalBasisVec (a := a) (ha := ha)).inner_products_summable
      (u - p)
    refine h0.congr fun i ↦ ?_
    rw [real_inner_comm]
  have hsub_lp : Memℓp (fun i : Λ ↦ ⟪u - p, orthonormalBasisVec a ha i.1⟫_ℝ) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hcoord.comp_injective Subtype.coe_injective
  let fLp : lp (fun _ : Λ ↦ ℝ) 2 := ⟨fun i : Λ ↦ ⟪u - p, orthonormalBasisVec a ha i.1⟫_ℝ, hsub_lp⟩
  have hfam : Summable fun i : Λ ↦
      (LinearIsometry.toSpanSingleton ℝ (MaSpace a ha) (he'_orth.1 i)) (fLp i) :=
    he'_orth.orthogonalFamily.summable_of_lp fLp
  have hsub_sum : Summable fun i : Λ ↦
      ⟪u - p, orthonormalBasisVec a ha i.1⟫_ℝ • ((a i.1)⁻¹ • e' i.1) :=
    hfam.congr fun _ ↦ rfl
  have hind : Summable (Λ.indicator fun i : ℕ ↦
      ⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) :=
    (summable_subtype_iff_indicator (s := Λ)).mp hsub_sum
  refine hind.congr fun i ↦ ?_
  by_cases hi : i ∈ Λ <;> simp [hi]

/-- `HasSum` version of `summable_translated_wholeSpaceExt` evaluated at
`(translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (u - p)`. -/
theorem hasSum_translated_wholeSpaceExt (Λ : Set ℕ) (p q : MaSpace a ha)
    {e' : ℕ → MaSpace a ha} (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (u : MaSpace a ha) :
    HasSum (fun i : ℕ ↦ @ite _ (i ∈ Λ) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0)
      ((translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (u - p)) := by
  rw [translated_sub_eq_sub, wholeSpaceExt_def, add_sub_cancel_left]
  exact (summable_translated_wholeSpaceExt Λ p he'_orth u).hasSum

/-- Series representation of `(T_{-q} ∘ G_2 ∘ T_p)(u - p)`. -/
theorem translated_wholeSpaceExt_eq_tsum (Λ : Set ℕ) (p q : MaSpace a ha)
    (e' : ℕ → MaSpace a ha) (u : MaSpace a ha) :
    (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (u - p) =
      ∑' i : ℕ, @ite _ (i ∈ Λ) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0 := by
  rw [translated_sub_eq_sub, wholeSpaceExt_def, add_sub_cancel_left]

/-- Shifted orthogonal series formula for `(T_{-q} ∘ G_2 ∘ T_p)(u - p)` indexed by
`indexSet (tildeIntervalSet Λ p hp)`. -/
theorem translated_wholeSpaceExt_eq_tsum_indexSet (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha) (u : MaSpace a ha) :
    (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (u - p) =
      ∑' i : ℕ, @ite _ (i ∈ indexSet (tildeIntervalSet Λ p hp)) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0 := by
  rw [translated_wholeSpaceExt_eq_tsum, indexSet_tildeIntervalSet_uncond Λ p hp]

/-- Unshifted orthogonal series formula for `wholeSpaceExt Λ p q e' u` indexed by
`indexSet (tildeIntervalSet Λ p hp)`. -/
theorem wholeSpaceExt_eq_tsum_indexSet_tildeIntervalSet (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha) (u : MaSpace a ha) :
    wholeSpaceExt Λ p q e' u =
      q + ∑' i : ℕ, @ite _ (i ∈ indexSet (tildeIntervalSet Λ p hp)) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0 := by
  rw [wholeSpaceExt_def, indexSet_tildeIntervalSet_uncond Λ p hp]

/-- At the base point `p`, `wholeSpaceExt Λ p q e' p = q`. -/
@[simp]
theorem wholeSpaceExt_self (Λ : Set ℕ) (p q : MaSpace a ha) (e' : ℕ → MaSpace a ha) :
    wholeSpaceExt Λ p q e' p = q := by
  simp [wholeSpaceExt]

/-- Evaluation of `wholeSpaceExt` at `p + orthonormalBasisVec a ha i` for `i ∈ Λ`. -/
theorem wholeSpaceExt_add_orthonormalBasisVec (Λ : Set ℕ) (p q : MaSpace a ha)
    (e' : ℕ → MaSpace a ha) {i : ℕ} (hi : i ∈ Λ) :
    wholeSpaceExt Λ p q e' (p + orthonormalBasisVec a ha i) = q + (a i)⁻¹ • e' i := by
  classical
  rw [wholeSpaceExt_def, add_sub_cancel_left]
  have hterm :
      (fun j : ℕ ↦ @ite _ (j ∈ Λ) (Classical.propDecidable _)
        (⟪orthonormalBasisVec a ha i, orthonormalBasisVec a ha j⟫_ℝ • ((a j)⁻¹ • e' j)) 0) =
        fun j : ℕ ↦ if j = i then (a i)⁻¹ • e' i else 0 := by
    ext j
    have horth := orthonormal_iff_ite.mp (orthonormal_orthonormalBasisVec (a := a) (ha := ha)) i j
    by_cases hji : j = i
    · subst hji; simp only [hi, ite_true]; rw [horth]; simp only [ite_true, one_smul]
    · have hij : i ≠ j := Ne.symm hji
      split_ifs with hj
      · simp [horth, hij]
      · rfl
  rw [hterm, tsum_ite_eq]

/-- Evaluation of `wholeSpaceExt` at `p + basisVec a ha i` for `i ∈ Λ`. -/
theorem wholeSpaceExt_add_basisVec (Λ : Set ℕ) (p q : MaSpace a ha)
    (e' : ℕ → MaSpace a ha) {i : ℕ} (hi : i ∈ Λ) :
    wholeSpaceExt Λ p q e' (p + basisVec a ha i) = q + e' i := by
  classical
  rw [wholeSpaceExt_def, add_sub_cancel_left]
  have hterm :
      (fun j : ℕ ↦ @ite _ (j ∈ Λ) (Classical.propDecidable _)
        (⟪basisVec a ha i, orthonormalBasisVec a ha j⟫_ℝ • ((a j)⁻¹ • e' j)) 0) =
        fun j : ℕ ↦ if j = i then e' i else 0 := by
    ext j
    have horth := orthonormal_iff_ite.mp (orthonormal_orthonormalBasisVec (a := a) (ha := ha)) i j
    rw [basisVec_eq_smul_orthonormalBasisVec i, real_inner_smul_left, horth]
    by_cases hji : j = i
    · subst hji; simp [hi, smul_smul, mul_inv_cancel₀ (ha j).ne']
    · have hij : i ≠ j := Ne.symm hji
      split_ifs <;> simp
  rw [hterm, tsum_ite_eq]

/-- Inner-product preservation for `T_{-q} ∘ G_2 ∘ T_p` on
$\mathrm{GS}^2(\tilde{J}, p) - p$ (valid for every `u ∈ genSpanTwo (tildeIntervalSet Λ p hp) p`
and every `v : MaSpace a ha`). -/
theorem inner_translated_wholeSpaceExt_eq {Λ : Set ℕ} {p : MaSpace a ha} (q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    {u : MaSpace a ha}
    (hu : u ∈ genSpanTwo (tildeIntervalSet Λ p hp) p) (v : MaSpace a ha) :
    ⟪(translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (u - p),
      (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (v - p)⟫_ℝ =
      ⟪u - p, v - p⟫_ℝ := by
  classical
  let U := (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (u - p)
  let V := (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (v - p)
  have hU := hasSum_translated_wholeSpaceExt Λ p q he'_orth u
  have hV := hasSum_translated_wholeSpaceExt Λ p q he'_orth v
  have hUV : HasSum (fun i : ℕ ↦ ⟪@ite _ (i ∈ Λ) (Classical.propDecidable _)
      (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0, V⟫_ℝ) ⟪U, V⟫_ℝ := by
    simpa only [innerSL_apply_apply, real_inner_comm V _] using (innerSL ℝ V).hasSum hU
  have hterm : ∀ i : ℕ, ⟪@ite _ (i ∈ Λ) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0, V⟫_ℝ =
      @ite _ (i ∈ Λ) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ * ⟪v - p, orthonormalBasisVec a ha i⟫_ℝ) 0 := by
    intro i
    by_cases hi : i ∈ Λ
    · simp only [hi, ite_true]
      let gᵢ := ⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)
      have hiV : HasSum (fun j : ℕ ↦ ⟪gᵢ, @ite _ (j ∈ Λ) (Classical.propDecidable _)
            (⟪v - p, orthonormalBasisVec a ha j⟫_ℝ • ((a j)⁻¹ • e' j)) 0⟫_ℝ) ⟪gᵢ, V⟫_ℝ :=
        (innerSL ℝ gᵢ).hasSum hV
      have hjterm : (fun j : ℕ ↦ ⟪gᵢ, @ite _ (j ∈ Λ) (Classical.propDecidable _)
            (⟪v - p, orthonormalBasisVec a ha j⟫_ℝ • ((a j)⁻¹ • e' j)) 0⟫_ℝ) =
          fun j : ℕ ↦ if j = i then
            ⟪u - p, orthonormalBasisVec a ha i⟫_ℝ * ⟪v - p, orthonormalBasisVec a ha i⟫_ℝ
          else 0 := by
        ext j
        by_cases hj : j ∈ Λ
        · have h_orth : ⟪(a i)⁻¹ • e' i, (a j)⁻¹ • e' j⟫_ℝ = if i = j then (1 : ℝ) else 0 := by
            simpa [Subtype.ext_iff] using (orthonormal_iff_ite.mp he'_orth) ⟨i, hi⟩ ⟨j, hj⟩
          simp only [hj, ite_true, gᵢ]
          rw [real_inner_smul_left, real_inner_smul_right, h_orth]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Ne.symm hji]
        · by_cases hji : j = i
          · subst hji; exact False.elim (hj hi)
          · simp [hj, hji]
      rw [hjterm] at hiV
      exact hiV.unique (hasSum_ite_eq i _)
    · simp [hi]
  have hUV' : HasSum (fun i : ℕ ↦
      ⟪u - p, orthonormalBasisVec a ha i⟫_ℝ * ⟪v - p, orthonormalBasisVec a ha i⟫_ℝ) ⟪U, V⟫_ℝ := by
    refine hUV.congr_fun fun i ↦ ?_
    rw [hterm i]
    by_cases hi : i ∈ Λ
    · simp [hi]
    · have hui : u i = p i := (mem_genSpanTwo_tildeIntervalSet_iff Λ p hp u).mp hu i hi
      simp [hi, inner_orthonormalBasisVec_right, WeightedLp.sub_apply, hui]
  have hsrc : HasSum (fun i : ℕ ↦
      ⟪u - p, orthonormalBasisVec a ha i⟫_ℝ * ⟪v - p, orthonormalBasisVec a ha i⟫_ℝ)
      ⟪u - p, v - p⟫_ℝ := by
    have h0 := (WeightedLp.hilbertBasis ℝ a ha).hasSum_inner_mul_inner (u - p) (v - p)
    refine h0.congr_fun fun i ↦ ?_
    have hbi : (WeightedLp.hilbertBasis ℝ a ha) i = orthonormalBasisVec a ha i :=
      WeightedLp.coe_hilbertBasis ℝ a ha i
    rw [hbi, real_inner_comm (v - p) _]
  exact hUV'.unique hsrc

/-- `wholeSpaceExt Λ p q e'` is a $d_a$-isometry on $\mathrm{GS}^2(\tilde{J}, p)$. -/
theorem isDaIsometryOn_wholeSpaceExt {Λ : Set ℕ} {p : MaSpace a ha} (q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    IsDaIsometryOn (genSpanTwo (tildeIntervalSet Λ p hp) p) (wholeSpaceExt Λ p q e') := by
  intro u hu v hv
  rw [dist_eq_norm, dist_eq_norm]
  have hsubG : wholeSpaceExt Λ p q e' u - wholeSpaceExt Λ p q e' v =
      (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (u - p) -
        (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (v - p) := by
    rw [translated_sub_eq_sub, translated_sub_eq_sub]; abel
  have hsubX : u - v = (u - p) - (v - p) := by abel
  have hsq : ‖wholeSpaceExt Λ p q e' u - wholeSpaceExt Λ p q e' v‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [hsubG, hsubX, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right,
      inner_translated_wholeSpaceExt_eq q hp he'_orth hu u,
      inner_translated_wholeSpaceExt_eq q hp he'_orth hu v,
      inner_translated_wholeSpaceExt_eq q hp he'_orth hv u,
      inner_translated_wholeSpaceExt_eq q hp he'_orth hv v]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Global additivity of `T_{-q} ∘ G_2 ∘ T_p` on all of `MaSpace a ha`. -/
theorem wholeSpaceExt_translated_add (Λ : Set ℕ) (p q : MaSpace a ha) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) (x y : MaSpace a ha) :
    (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (x + y) =
      (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) x +
        (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) y := by
  classical
  have hx := summable_translated_wholeSpaceExt Λ p he'_orth (p + x)
  have hy := summable_translated_wholeSpaceExt Λ p he'_orth (p + y)
  simp only [translated_add_eq_sub, wholeSpaceExt_def, add_sub_cancel_left] at hx hy ⊢
  rw [← hx.tsum_add hy]
  refine tsum_congr fun i ↦ ?_
  split_ifs <;> simp [inner_add_left, add_smul]

/-- Global scalar homogeneity of `T_{-q} ∘ G_2 ∘ T_p` on all of `MaSpace a ha`. -/
theorem wholeSpaceExt_translated_smul (Λ : Set ℕ) (p q : MaSpace a ha) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) (c : ℝ) (x : MaSpace a ha) :
    (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (c • x) =
      c • (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) x := by
  classical
  have hx := summable_translated_wholeSpaceExt Λ p he'_orth (p + x)
  simp only [translated_add_eq_sub, wholeSpaceExt_def, add_sub_cancel_left] at hx ⊢
  rw [← hx.tsum_const_smul c]
  refine tsum_congr fun i ↦ ?_
  split_ifs <;> simp [real_inner_smul_left, mul_smul]

/-- Global linearity of `T_{-q} ∘ G_2 ∘ T_p` on `MaSpace a ha`. -/
theorem wholeSpaceExt_translated_linear (Λ : Set ℕ) (p q : MaSpace a ha) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) (α β : ℝ) (x y : MaSpace a ha) :
    (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) (α • x + β • y) =
      α • (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) x +
        β • (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) y := by
  rw [wholeSpaceExt_translated_add Λ p q he'_orth,
    wholeSpaceExt_translated_smul Λ p q he'_orth,
    wholeSpaceExt_translated_smul Λ p q he'_orth]

/-- Bundled `IsLinearMap ℝ` predicate for `T_{-q} ∘ G_2 ∘ T_p` on
`genSpanTwoSubmodule (tildeIntervalSet Λ p hp) p (mem_tildeIntervalSet_self Λ p hp)`. -/
theorem wholeSpaceExt_translated_isLinearMap (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    IsLinearMap ℝ
      (fun x : genSpanTwoSubmodule (tildeIntervalSet Λ p hp) p
          (mem_tildeIntervalSet_self Λ p hp) ↦
        (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) x.1) where
  map_add x y := wholeSpaceExt_translated_add Λ p q he'_orth x.1 y.1
  map_smul c x := wholeSpaceExt_translated_smul Λ p q he'_orth c x.1

/-- The shifted extension `T_{-q} ∘ G_2 ∘ T_p` as a bundled `LinearIsometry` from
`genSpanTwoSubmodule (tildeIntervalSet Λ p hp) p (mem_tildeIntervalSet_self Λ p hp)` into
`MaSpace a ha`. -/
def wholeSpaceExtLinearIsometry (Λ : Set ℕ) (p q : MaSpace a ha) (hp : p ∈ unitCube a ha)
    (e' : ℕ → MaSpace a ha) (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    genSpanTwoSubmodule (tildeIntervalSet Λ p hp) p (mem_tildeIntervalSet_self Λ p hp) →ₗᵢ[ℝ]
      MaSpace a ha where
  toFun x := wholeSpaceExt Λ p q e' (p + x.1) - q
  map_add' x y := by
    rw [Submodule.coe_add, ← translated_add_eq_sub, ← translated_add_eq_sub,
      ← translated_add_eq_sub]
    exact wholeSpaceExt_translated_add Λ p q he'_orth x.1 y.1
  map_smul' c x := by
    rw [Submodule.coe_smul, RingHom.id_apply, ← translated_add_eq_sub, ← translated_add_eq_sub]
    exact wholeSpaceExt_translated_smul Λ p q he'_orth c x.1
  norm_map' x := by
    have hx := (mem_genSpanTwoSubmodule_iff _ _ _ x.1).mp x.2
    have hdist := (isDaIsometryOn_iff _ _).mp (isDaIsometryOn_wholeSpaceExt q hp he'_orth)
      (p + x.1) hx p (mem_genSpanTwo_self (mem_tildeIntervalSet_self Λ p hp))
    simpa [wholeSpaceExt_self, dist_eq_norm] using hdist

/-- Evaluation of `wholeSpaceExtLinearIsometry`. -/
theorem wholeSpaceExtLinearIsometry_apply (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (x : genSpanTwoSubmodule (tildeIntervalSet Λ p hp) p (mem_tildeIntervalSet_self Λ p hp)) :
    wholeSpaceExtLinearIsometry Λ p q hp e' he'_orth x = wholeSpaceExt Λ p q e' (p + x.1) - q :=
  rfl

/-- Relating `wholeSpaceExtLinearIsometry` to `T_{-q} ∘ G_2 ∘ T_p`. -/
theorem wholeSpaceExtLinearIsometry_eq_translated (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (x : genSpanTwoSubmodule (tildeIntervalSet Λ p hp) p (mem_tildeIntervalSet_self Λ p hp)) :
    wholeSpaceExtLinearIsometry Λ p q hp e' he'_orth x =
      (translation (-q) ∘ wholeSpaceExt Λ p q e' ∘ translation p) x.1 :=
  (translated_add_eq_sub (wholeSpaceExt Λ p q e') p q x.1).symm

/-- Evaluating `wholeSpaceExtLinearIsometry` on `u - p`. -/
theorem wholeSpaceExtLinearIsometry_apply_sub (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    {u : MaSpace a ha} (hu : u ∈ genSpanTwo (tildeIntervalSet Λ p hp) p) :
    wholeSpaceExtLinearIsometry Λ p q hp e' he'_orth
        ⟨u - p, (mem_genSpanTwo_iff_sub_mem _ _ _ u).mp hu⟩ =
      wholeSpaceExt Λ p q e' u - q := by
  have hsub : p + (u - p) = u := by abel
  rw [wholeSpaceExtLinearIsometry_apply, hsub]

/-- The closed Hilbert range subspace $G_2(\mathrm{GS}^2(\tilde{J}, p)) - q$ inside `MaSpace a ha`.
-/
def wholeSpaceExtRangeSubmodule (Λ : Set ℕ) (p q : MaSpace a ha) (hp : p ∈ unitCube a ha)
    (e' : ℕ → MaSpace a ha) (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    Submodule ℝ (MaSpace a ha) :=
  LinearMap.range (wholeSpaceExtLinearIsometry Λ p q hp e' he'_orth).toLinearMap

/-- Set characterization of `wholeSpaceExtRangeSubmodule` as
$\{y - q \mid y \in G_2(\mathrm{GS}^2(\tilde{J}, p))\}$. -/
theorem coe_wholeSpaceExtRangeSubmodule (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    (wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth : Set (MaSpace a ha)) =
      {z : MaSpace a ha | ∃ y ∈ wholeSpaceExt Λ p q e' ''
        genSpanTwo (tildeIntervalSet Λ p hp) p, y - q = z} := by
  ext z
  simp only [wholeSpaceExtRangeSubmodule, SetLike.mem_coe, LinearMap.mem_range,
    LinearIsometry.coe_toLinearMap, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨p + x.1, (mem_genSpanTwoSubmodule_iff _ _ _ x.1).mp x.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨⟨u - p, (mem_genSpanTwo_iff_sub_mem _ _ _ u).mp hu⟩,
      wholeSpaceExtLinearIsometry_apply_sub Λ p q hp e' he'_orth hu⟩

/-- Closedness of $G_2(\mathrm{GS}^2(\tilde{J}, p)) - q$ in `MaSpace a ha`. -/
theorem isClosed_wholeSpaceExtRange (Λ : Set ℕ) (p q : MaSpace a ha) (hp : p ∈ unitCube a ha)
    (e' : ℕ → MaSpace a ha) (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    IsClosed (wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth : Set (MaSpace a ha)) := by
  let _ := completeSpace_genSpanTwoSubmodule (mem_tildeIntervalSet_self Λ p hp)
  have hrange : (wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth : Set (MaSpace a ha)) =
      Set.range (wholeSpaceExtLinearIsometry Λ p q hp e' he'_orth) := by
    ext z; simp [wholeSpaceExtRangeSubmodule]
  rw [hrange]
  exact (wholeSpaceExtLinearIsometry Λ p q hp e' he'_orth).isometry.isUniformInducing
    |>.isComplete_range.isClosed

/-- Completeness of `wholeSpaceExtRangeSubmodule` as a real Hilbert space. -/
theorem completeSpace_wholeSpaceExtRangeSubmodule (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    CompleteSpace (wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth) :=
  (isClosed_wholeSpaceExtRange Λ p q hp e' he'_orth).completeSpace_coe

end WholeSpaceDef

/-! ### Section 3: Completeness of the image and range orthonormal families -/

section CompletenessLemmas

private lemma mem_genSpanTwoSubmodule_basisVec {E : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E) {i : ℕ} (hi : i ∈ indexSet (genSpanTwo E p)) :
    basisVec a ha i ∈ genSpanTwoSubmodule E p hp := by
  rw [mem_genSpanTwoSubmodule_iff]
  simpa only [one_smul] using
    add_smul_basisVec_mem_genSpanTwo_of_mem_genSpanTwo hp hi (mem_genSpanTwo_self hp) 1

private lemma mem_genSpanTwoSubmodule_orthonormalBasisVec {E : Set (MaSpace a ha)}
    {p : MaSpace a ha} (hp : p ∈ E) {i : ℕ} (hi : i ∈ indexSet (genSpanTwo E p)) :
    orthonormalBasisVec a ha i ∈ genSpanTwoSubmodule E p hp := by
  rw [orthonormalBasisVec_eq_smul]
  exact (genSpanTwoSubmodule E p hp).smul_mem (a i)⁻¹ (mem_genSpanTwoSubmodule_basisVec hp hi)

/-- Unconditional membership: for any surjective $d_a$-isometry $f : E_1 \to E_2$ and
$i \in \Lambda(\mathrm{GS}^2(E_1, p))$,
$a_i^{-1} (T_{-f(p)} \circ F_2 \circ T_p)(e_i) \in \mathrm{GS}^2(E_2, f(p)) - f(p)$. -/
theorem extTwo_translated_basisVec_mem_genSpanTwoSubmodule {E₁ E₂ : Set (MaSpace a ha)}
    {p : MaSpace a ha} (hp : p ∈ E₁) {f : MaSpace a ha → MaSpace a ha}
    (hf : IsDaIsometry E₁ E₂ f) (hsurj : Set.SurjOn f E₁ E₂) {i : ℕ}
    (hi : i ∈ indexSet (genSpanTwo E₁ p)) :
    (a i)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i) ∈
      genSpanTwoSubmodule E₂ (f p) (hf.1 hp) := by
  have himg : extTwo E₁ p f (p + basisVec a ha i) ∈ genSpanTwo E₂ (f p) := by
    rw [genSpanTwo_image_eq hp hf hsurj]
    exact ⟨p + basisVec a ha i, (mem_genSpanTwoSubmodule_iff _ _ _ _).mp
      (mem_genSpanTwoSubmodule_basisVec hp hi), rfl⟩
  have hsub : (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i) ∈
      genSpanTwoSubmodule E₂ (f p) (hf.1 hp) := by
    rw [translated_add_eq_sub, mem_genSpanTwoSubmodule_iff]; simpa using himg
  exact (genSpanTwoSubmodule E₂ (f p) (hf.1 hp)).smul_mem (a i)⁻¹ hsub

/-- Unconditional orthonormality of
$\{ a_i^{-1} (T_{-f(p)} \circ F_2 \circ T_p)(e_i) \}_{i \in \Lambda(\mathrm{GS}^2(E_1, p))}$
in `MaSpace a ha`. -/
theorem orthonormal_extTwo_translated_basisVec {E₁ : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E₁) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E₁ f) :
    Orthonormal ℝ (fun i : indexSet (genSpanTwo E₁ p) ↦
      (a i.1)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i.1)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have hi_mem := (mem_genSpanTwoSubmodule_iff _ _ _ _).mp
    (mem_genSpanTwoSubmodule_basisVec hp i.2)
  have hj_mem := (mem_genSpanTwoSubmodule_iff _ _ _ _).mp
    (mem_genSpanTwoSubmodule_basisVec hp j.2)
  have hinner :
      ⟪(translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i.1),
        (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha j.1)⟫_ℝ =
        ⟪basisVec a ha i.1, basisVec a ha j.1⟫_ℝ := by
    simpa only [add_sub_cancel_left] using inner_translated_extTwo_eq hp hf hi_mem hj_mem
  rw [real_inner_smul_left, real_inner_smul_right, hinner, ← real_inner_smul_right,
    ← real_inner_smul_left, ← orthonormalBasisVec_eq_smul, ← orthonormalBasisVec_eq_smul]
  have h0 := (orthonormal_iff_ite.mp (orthonormal_orthonormalBasisVec (a := a) (ha := ha))) i.1 j.1
  simpa [Subtype.ext_iff] using h0

/-- Orthonormality of the image basis vectors viewed inside `genSpanTwoSubmodule E₂ (f p)`. -/
theorem orthonormal_extTwo_translated_basisVec_in_submodule {E₁ E₂ : Set (MaSpace a ha)}
    {p : MaSpace a ha} (hp : p ∈ E₁) {f : MaSpace a ha → MaSpace a ha}
    (hf : IsDaIsometry E₁ E₂ f) (hsurj : Set.SurjOn f E₁ E₂) :
    Orthonormal ℝ (fun i : indexSet (genSpanTwo E₁ p) ↦
      (⟨(a i.1)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i.1),
        extTwo_translated_basisVec_mem_genSpanTwoSubmodule hp hf hsurj i.2⟩ :
        genSpanTwoSubmodule E₂ (f p) (hf.1 hp))) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [Submodule.coe_inner]
  exact (orthonormal_iff_ite.mp (orthonormal_extTwo_translated_basisVec hp hf.2)) i j

/-- Orthogonality-implies-zero completeness for the image basis vectors: under
`IsCoordProd (genSpanTwo E₁ p)`, any `y ∈ genSpanTwo E₂ (f p)` whose shift `y - f p` is
orthogonal to all image basis vectors satisfies `y - f p = 0`. -/
theorem eq_zero_of_orthogonal_extTwo_translated_basisVec {E₁ E₂ : Set (MaSpace a ha)}
    {p : MaSpace a ha} (hp : p ∈ E₁) {f : MaSpace a ha → MaSpace a ha}
    (hf : IsDaIsometry E₁ E₂ f) (hsurj : Set.SurjOn f E₁ E₂)
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) {y : MaSpace a ha}
    (hy : y ∈ genSpanTwo E₂ (f p))
    (horth : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      ⟪y - f p, (a i)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p)
        (basisVec a ha i)⟫_ℝ = 0) :
    y - f p = 0 := by
  have hy_img : y ∈ (extTwo E₁ p f) '' genSpanTwo E₁ p := by
    rwa [← genSpanTwo_image_eq hp hf hsurj]
  obtain ⟨x, hx, rfl⟩ := hy_img
  let L := extTwoLinearIsometry E₁ p hp f hf.2
  have hx_sub : x - p ∈ genSpanTwoSubmodule E₁ p hp :=
    (mem_genSpanTwo_iff_sub_mem E₁ p hp x).mp hx
  have hx_coord_zero : ∀ i : ℕ, x i = p i := by
    intro i
    by_cases hi : i ∈ indexSet (genSpanTwo E₁ p)
    · have hbasis := mem_genSpanTwoSubmodule_basisVec hp hi
      have hb_mem := mem_genSpanTwoSubmodule_orthonormalBasisVec hp hi
      have hL_x := extTwoLinearIsometry_apply_sub E₁ p hp f hf.2 hx
      have hL_b : L ⟨orthonormalBasisVec a ha i, hb_mem⟩ =
          (a i)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i) := by
        have hcoe : (⟨orthonormalBasisVec a ha i, hb_mem⟩ : genSpanTwoSubmodule E₁ p hp) =
            (a i)⁻¹ • ⟨basisVec a ha i, hbasis⟩ := Subtype.ext (orthonormalBasisVec_eq_smul i)
        rw [hcoe, L.map_smul, extTwoLinearIsometry_eq_translated]
      have hinner : ⟪x - p, orthonormalBasisVec a ha i⟫_ℝ = 0 := by
        calc ⟪x - p, orthonormalBasisVec a ha i⟫_ℝ
            = ⟪L ⟨x - p, hx_sub⟩, L ⟨orthonormalBasisVec a ha i, hb_mem⟩⟫_ℝ :=
              (L.inner_map_map ⟨x - p, hx_sub⟩ ⟨orthonormalBasisVec a ha i, hb_mem⟩).symm
          _ = ⟪extTwo E₁ p f x - f p, (a i)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘
                translation p) (basisVec a ha i)⟫_ℝ := by rw [hL_x, hL_b]
          _ = 0 := horth i hi
      rw [inner_orthonormalBasisVec_right, WeightedLp.sub_apply] at hinner
      exact sub_eq_zero.mp ((mul_eq_zero.mp hinner).resolve_left (ha i).ne')
    · rw [genSpanTwo_eq_forall_coord_of_isCoordProd hp hCoord] at hx; exact hx i hi
  rw [WeightedLp.ext hx_coord_zero, extTwo_self hp hf.2, sub_self]

/-- Completeness of the image orthonormal family: under `IsCoordProd (genSpanTwo E₁ p)`, the
orthogonal complement of the span of
$\{ a_i^{-1} (T_{-f(p)} \circ F_2 \circ T_p)(e_i) \}_{i \in \Lambda(\mathrm{GS}^2(E_1, p))}$
inside `genSpanTwoSubmodule E₂ (f p) (hf.1 hp)` is `⊥`. -/
theorem orthogonal_span_extTwo_translated_basisVec_eq_bot {E₁ E₂ : Set (MaSpace a ha)}
    {p : MaSpace a ha} (hp : p ∈ E₁) {f : MaSpace a ha → MaSpace a ha}
    (hf : IsDaIsometry E₁ E₂ f) (hsurj : Set.SurjOn f E₁ E₂)
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    (Submodule.span ℝ (Set.range (fun i : indexSet (genSpanTwo E₁ p) ↦
      (⟨(a i.1)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i.1),
        extTwo_translated_basisVec_mem_genSpanTwoSubmodule hp hf hsurj i.2⟩ :
        genSpanTwoSubmodule E₂ (f p) (hf.1 hp)))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hz_mem : f p + z.1 ∈ genSpanTwo E₂ (f p) :=
    (mem_genSpanTwoSubmodule_iff E₂ (f p) (hf.1 hp) z.1).mp z.2
  have hz_orth : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      ⟪(f p + z.1) - f p,
        (a i)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i)⟫_ℝ =
        0 := fun i hi ↦ by
    have hmem_span :
        (⟨(a i)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i),
          extTwo_translated_basisVec_mem_genSpanTwoSubmodule hp hf hsurj hi⟩ :
          genSpanTwoSubmodule E₂ (f p) (hf.1 hp)) ∈
          Submodule.span ℝ (Set.range (fun j : indexSet (genSpanTwo E₁ p) ↦
            (⟨(a j.1)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p)
                (basisVec a ha j.1),
              extTwo_translated_basisVec_mem_genSpanTwoSubmodule hp hf hsurj j.2⟩ :
              genSpanTwoSubmodule E₂ (f p) (hf.1 hp)))) :=
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hzero := (Submodule.mem_orthogonal' _ z).mp hz _ hmem_span
    rw [Submodule.coe_inner] at hzero
    simpa [add_sub_cancel_left] using hzero
  have hz0 := eq_zero_of_orthogonal_extTwo_translated_basisVec hp hf hsurj hCoord hz_mem hz_orth
  rw [add_sub_cancel_left] at hz0
  exact Subtype.ext hz0

/-- Bundled `HilbertBasis` on `genSpanTwoSubmodule E₂ (f p) (hf.1 hp)` formed by
$\{ a_i^{-1} (T_{-f(p)} \circ F_2 \circ T_p)(e_i) \}_{i \in \Lambda(\mathrm{GS}^2(E_1, p))}$
under `IsCoordProd (genSpanTwo E₁ p)`. -/
def extTwoImageHilbertBasis {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    HilbertBasis (indexSet (genSpanTwo E₁ p)) ℝ (genSpanTwoSubmodule E₂ (f p) (hf.1 hp)) :=
  let _ := completeSpace_genSpanTwoSubmodule (hf.1 hp)
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_extTwo_translated_basisVec_in_submodule hp hf hsurj)
    (orthogonal_span_extTwo_translated_basisVec_eq_bot hp hf hsurj hCoord)

/-- Evaluation of `extTwoImageHilbertBasis`. -/
@[simp]
theorem coe_extTwoImageHilbertBasis {E₁ E₂ : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E₁) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) (hCoord : IsCoordProd (genSpanTwo E₁ p))
    (i : indexSet (genSpanTwo E₁ p)) :
    ((extTwoImageHilbertBasis hp hf hsurj hCoord i :
      genSpanTwoSubmodule E₂ (f p) (hf.1 hp)) : MaSpace a ha) =
      (a i.1)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i.1) := by
  let _ := completeSpace_genSpanTwoSubmodule (hf.1 hp)
  exact congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (orthonormal_extTwo_translated_basisVec_in_submodule hp hf hsurj)
    (orthogonal_span_extTwo_translated_basisVec_eq_bot hp hf hsurj hCoord)) i)

/-- For `i ∈ Λ`, `(a i)⁻¹ • e' i` belongs to `wholeSpaceExtRangeSubmodule`. -/
theorem wholeSpaceExt_basisVec_mem_rangeSubmodule (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) {i : ℕ} (hi : i ∈ Λ) :
    (a i)⁻¹ • e' i ∈ wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth := by
  have hi_idx : i ∈ indexSet (genSpanTwo (tildeIntervalSet Λ p hp) p) := by
    rwa [indexSet_genSpanTwo_tildeIntervalSet]
  refine ⟨⟨orthonormalBasisVec a ha i, mem_genSpanTwoSubmodule_orthonormalBasisVec
    (mem_tildeIntervalSet_self Λ p hp) hi_idx⟩, ?_⟩
  change wholeSpaceExt Λ p q e' (p + orthonormalBasisVec a ha i) - q = (a i)⁻¹ • e' i
  rw [wholeSpaceExt_add_orthonormalBasisVec Λ p q e' hi, add_sub_cancel_left]

/-- Orthonormality of `{(a i.1)⁻¹ • e' i.1}_{i : Λ}` inside `wholeSpaceExtRangeSubmodule`. -/
theorem orthonormal_inv_smul_e'_in_rangeSubmodule (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    Orthonormal ℝ (fun i : Λ ↦
      (⟨(a i.1)⁻¹ • e' i.1,
        wholeSpaceExt_basisVec_mem_rangeSubmodule Λ p q hp e' he'_orth i.2⟩ :
        wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j; rw [Submodule.coe_inner]; exact (orthonormal_iff_ite.mp he'_orth) i j

/-- Orthogonality-implies-zero completeness for `wholeSpaceExtRangeSubmodule`: any
`z ∈ wholeSpaceExtRangeSubmodule` orthogonal to `(a i)⁻¹ • e' i` for all `i ∈ Λ` satisfies
`z = 0`. -/
theorem eq_zero_of_orthogonal_e'_mem_rangeSubmodule (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) {z : MaSpace a ha}
    (hz : z ∈ wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth)
    (horth : ∀ i ∈ Λ, ⟪z, (a i)⁻¹ • e' i⟫_ℝ = 0) : z = 0 := by
  obtain ⟨x, rfl⟩ := hz
  let L := wholeSpaceExtLinearIsometry Λ p q hp e' he'_orth
  have hx_mem := (mem_genSpanTwoSubmodule_iff _ _ _ x.1).mp x.2
  have hx_zero : ∀ i : ℕ, x.1 i = 0 := by
    intro i
    by_cases hi : i ∈ Λ
    · have hi_idx : i ∈ indexSet (genSpanTwo (tildeIntervalSet Λ p hp) p) := by
        rwa [indexSet_genSpanTwo_tildeIntervalSet]
      have hb_mem := mem_genSpanTwoSubmodule_orthonormalBasisVec
        (mem_tildeIntervalSet_self Λ p hp) hi_idx
      have hL_b : L ⟨orthonormalBasisVec a ha i, hb_mem⟩ = (a i)⁻¹ • e' i := by
        change wholeSpaceExt Λ p q e' (p + orthonormalBasisVec a ha i) - q = (a i)⁻¹ • e' i
        rw [wholeSpaceExt_add_orthonormalBasisVec Λ p q e' hi, add_sub_cancel_left]
      have hinner : ⟪x.1, orthonormalBasisVec a ha i⟫_ℝ = 0 := by
        calc ⟪x.1, orthonormalBasisVec a ha i⟫_ℝ
            = ⟪L x, L ⟨orthonormalBasisVec a ha i, hb_mem⟩⟫_ℝ :=
              (L.inner_map_map x ⟨orthonormalBasisVec a ha i, hb_mem⟩).symm
          _ = ⟪L x, (a i)⁻¹ • e' i⟫_ℝ := by rw [hL_b]
          _ = 0 := horth i hi
      rw [inner_orthonormalBasisVec_right] at hinner
      exact (mul_eq_zero.mp hinner).resolve_left (ha i).ne'
    · have hcoord := (mem_genSpanTwo_tildeIntervalSet_iff Λ p hp (p + x.1)).mp hx_mem i hi
      rw [WeightedLp.add_apply] at hcoord; linarith
  have hx0 : x = 0 := Subtype.ext (WeightedLp.ext hx_zero)
  change L x = 0
  rw [hx0, L.map_zero]

/-- The orthogonal complement of `span ℝ (Set.range ...)` inside `wholeSpaceExtRangeSubmodule`
is `⊥`. -/
theorem orthogonal_span_e'_eq_bot_in_wholeSpaceExtRange (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    (Submodule.span ℝ (Set.range (fun i : Λ ↦
      (⟨(a i.1)⁻¹ • e' i.1,
        wholeSpaceExt_basisVec_mem_rangeSubmodule Λ p q hp e' he'_orth i.2⟩ :
        wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  refine Subtype.ext (eq_zero_of_orthogonal_e'_mem_rangeSubmodule Λ p q hp e' he'_orth z.2
    fun i hi ↦ ?_)
  have hmem_span :
      (⟨(a i)⁻¹ • e' i, wholeSpaceExt_basisVec_mem_rangeSubmodule Λ p q hp e' he'_orth hi⟩ :
        wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth) ∈
        Submodule.span ℝ (Set.range (fun j : Λ ↦
          (⟨(a j.1)⁻¹ • e' j.1,
            wholeSpaceExt_basisVec_mem_rangeSubmodule Λ p q hp e' he'_orth j.2⟩ :
            wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth))) :=
    Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hzero := (Submodule.mem_orthogonal' _ z).mp hz _ hmem_span
  rwa [Submodule.coe_inner] at hzero

/-- Bundled `HilbertBasis` on `wholeSpaceExtRangeSubmodule` formed by
$\{a_i^{-1} e'_i\}_{i \in \Lambda}$. -/
def wholeSpaceExtRangeHilbertBasis (Λ : Set ℕ) (p q : MaSpace a ha) (hp : p ∈ unitCube a ha)
    (e' : ℕ → MaSpace a ha) (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) :
    HilbertBasis Λ ℝ (wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth) :=
  let _ := completeSpace_wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_inv_smul_e'_in_rangeSubmodule Λ p q hp e' he'_orth)
    (orthogonal_span_e'_eq_bot_in_wholeSpaceExtRange Λ p q hp e' he'_orth)

/-- Evaluation of `wholeSpaceExtRangeHilbertBasis`. -/
@[simp]
theorem coe_wholeSpaceExtRangeHilbertBasis (Λ : Set ℕ) (p q : MaSpace a ha)
    (hp : p ∈ unitCube a ha) (e' : ℕ → MaSpace a ha)
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1)) (i : Λ) :
    ((wholeSpaceExtRangeHilbertBasis Λ p q hp e' he'_orth i :
      wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth) : MaSpace a ha) =
      (a i.1)⁻¹ • e' i.1 := by
  let _ := completeSpace_wholeSpaceExtRangeSubmodule Λ p q hp e' he'_orth
  exact congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (orthonormal_inv_smul_e'_in_rangeSubmodule Λ p q hp e' he'_orth)
    (orthogonal_span_e'_eq_bot_in_wholeSpaceExtRange Λ p q hp e' he'_orth)) i)

end CompletenessLemmas

/-! ### Section 4: Repaired whole-space extension theorem (`thm:3.17`) -/

section MainTheorem

/-- Under `IsCoordProd (genSpanTwo E₁ p)`, the auxiliary interval
`hatInterval = tildeIntervalSet (indexSet (genSpanTwo E₁ p)) p (hE₁ hp)` satisfies
`genSpan hatInterval p = genSpanTwo hatInterval p = genSpanTwo E₁ p`. -/
theorem genSpanTwo_eq_genSpan_hatInterval (hsum : Summable fun i ↦ a i ^ 2)
    {E₁ : Set (MaSpace a ha)} (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    let Jhat := tildeIntervalSet (indexSet (genSpanTwo E₁ p)) p (hE₁ hp)
    genSpan Jhat p = genSpanTwo E₁ p ∧ genSpanTwo Jhat p = genSpanTwo E₁ p := by
  intro Jhat
  have hJhat_basic := isTranslatedBasic_tildeIntervalSet (indexSet (genSpanTwo E₁ p)) p (hE₁ hp)
  have hp_Jhat := mem_tildeIntervalSet_self (indexSet (genSpanTwo E₁ p)) p (hE₁ hp)
  have hidx := indexSet_tildeIntervalSet hsum (indexSet (genSpanTwo E₁ p)) p (hE₁ hp)
  have hgen : genSpan Jhat p = genSpanTwo E₁ p := by
    rw [genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic hJhat_basic hp_Jhat, hidx,
      ← genSpanTwo_eq_forall_coord_of_isCoordProd hp hCoord]
  exact ⟨hgen, by rw [genSpanTwo_eq_genSpan_of_isTranslatedBasic hJhat_basic hp_Jhat, hgen]⟩

/-- Under `IsCoordProd (genSpanTwo E₁ p)` and `indexSet (genSpanTwo E₁ p) ⊆ Λ`, one has
`genSpanTwo E₁ p ⊆ genSpanTwo (tildeIntervalSet Λ p (hE₁ hp)) p`. -/
theorem genSpanTwo_subset_tildeInterval_genSpanTwo (hsum : Summable fun i ↦ a i ^ 2)
    {E₁ : Set (MaSpace a ha)} (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {Λ : Set ℕ} (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ)
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    genSpanTwo E₁ p ⊆ genSpanTwo (tildeIntervalSet Λ p (hE₁ hp)) p := by
  have hhat := (genSpanTwo_eq_genSpan_hatInterval hsum hE₁ hp hCoord).1
  intro u hu
  rw [mem_genSpanTwo_tildeIntervalSet_iff]
  intro i hi
  have hu_hat : u ∈ genSpan (tildeIntervalSet (indexSet (genSpanTwo E₁ p)) p (hE₁ hp)) p := by
    simpa [hhat] using hu
  rw [genSpan_eq_setOf_forall_coord_eq_of_isTranslatedBasic
      (isTranslatedBasic_tildeIntervalSet _ p (hE₁ hp))
      (mem_tildeIntervalSet_self _ p (hE₁ hp)),
    indexSet_tildeIntervalSet hsum] at hu_hat
  exact hu_hat i fun hmem ↦ hi (hΛ hmem)

/-- Under `IsCoordProd (genSpanTwo E₁ p)`, `(T_{-f(p)} ∘ F_2 ∘ T_p)(u - p)` admits the
orthonormal basis series expansion along `indexSet (genSpanTwo E₁ p)` for all
`u ∈ genSpanTwo E₁ p`. -/
theorem hasSum_translated_extTwo_of_isCoordProd {E₁ : Set (MaSpace a ha)} {p : MaSpace a ha}
    (hp : p ∈ E₁) {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E₁ f)
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) {u : MaSpace a ha} (hu : u ∈ genSpanTwo E₁ p) :
    HasSum (fun i : ℕ ↦ @ite _ (i ∈ indexSet (genSpanTwo E₁ p)) (Classical.propDecidable _)
        (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ •
          ((a i)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))) 0)
      ((translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (u - p)) := by
  classical
  let S := genSpanTwoSubmodule E₁ p hp
  have huS : u - p ∈ S := (mem_genSpanTwo_iff_sub_mem E₁ p hp u).mp hu
  let g : ℕ → S := fun i ↦ if hi : i ∈ indexSet (genSpanTwo E₁ p) then
    ⟪u - p, orthonormalBasisVec a ha i⟫_ℝ •
      ((a i)⁻¹ • ⟨basisVec a ha i, mem_genSpanTwoSubmodule_basisVec hp hi⟩) else 0
  have hhas_base : HasSum (fun i : ℕ ↦ @ite _ (i ∈ indexSet (genSpanTwo E₁ p))
      (Classical.propDecidable _)
      (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) 0) (u - p) := by
    have hcoord_zero : ∀ i, i ∉ indexSet (genSpanTwo E₁ p) → u i = p i := by
      rw [genSpanTwo_eq_forall_coord_of_isCoordProd hp hCoord] at hu; exact hu
    refine (hasSum_orthonormalBasisVec (u - p)).congr_fun fun i ↦ ?_
    split_ifs with hi
    · rfl
    · rw [inner_orthonormalBasisVec_right, WeightedLp.sub_apply, hcoord_zero i hi, sub_self,
        mul_zero, zero_smul]
  have hg_sum : HasSum g ⟨u - p, huS⟩ := by
    change Tendsto (fun s : Finset ℕ ↦ ∑ i ∈ s, g i) atTop (nhds ⟨u - p, huS⟩)
    rw [tendsto_subtype_rng]
    have hcoe_sum : (fun s : Finset ℕ ↦ ((∑ i ∈ s, g i : S) : MaSpace a ha)) =
        fun s : Finset ℕ ↦ ∑ i ∈ s, @ite _ (i ∈ indexSet (genSpanTwo E₁ p))
          (Classical.propDecidable _)
          (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • orthonormalBasisVec a ha i) 0 := by
      funext s; rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g]; split_ifs
      · rw [Submodule.coe_smul, Submodule.coe_smul, orthonormalBasisVec_eq_smul]
      · rfl
    rw [hcoe_sum]; exact hhas_base
  let L := extTwoLinearIsometry E₁ p hp f hf
  have hmap : HasSum (fun i : ℕ ↦ L (g i)) (L ⟨u - p, huS⟩) :=
    hg_sum.map L.toLinearMap.toAddMonoidHom L.continuous
  have hL_target : L ⟨u - p, huS⟩ =
      (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (u - p) := by
    rw [extTwoLinearIsometry_apply_sub E₁ p hp f hf hu, translated_sub_eq_sub]
  have hL_term : (fun i : ℕ ↦ L (g i)) = fun i : ℕ ↦ @ite _ (i ∈ indexSet (genSpanTwo E₁ p))
      (Classical.propDecidable _) (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ •
        (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))) 0 := by
    funext i; dsimp only [g]; split_ifs
    · rw [L.map_smul, L.map_smul]; dsimp only [L]; rw [extTwoLinearIsometry_apply,
        translated_add_eq_sub]
    · exact L.map_zero
  rwa [hL_target, hL_term] at hmap

/-- Repaired whole-space extension theorem: under `IsCoordProd (genSpanTwo E₁ p)`,
`wholeSpaceExt Λ p (f p) e'` is a $d_a$-isometry on $\mathrm{GS}^2(\tilde{J}, p)$, its shifted
counterpart is linear on `genSpanTwoSubmodule (tildeIntervalSet Λ p (hE₁ hp)) p ...`,
$\mathrm{GS}^2(E_1, p) \subseteq \mathrm{GS}^2(\tilde{J}, p)$, and `wholeSpaceExt` extends
both `extTwo E₁ p f` on $\mathrm{GS}^2(E_1, p)$ and `f` on $E_1$. -/
theorem wholeSpaceExt_extension_thm (hsum : Summable fun i ↦ a i ^ 2)
    {E₁ : Set (MaSpace a ha)} (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E₁ f) {Λ : Set ℕ}
    (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    IsDaIsometryOn (genSpanTwo (tildeIntervalSet Λ p (hE₁ hp)) p)
        (wholeSpaceExt Λ p (f p) e') ∧
      IsLinearMap ℝ
        (fun x : genSpanTwoSubmodule (tildeIntervalSet Λ p (hE₁ hp)) p
            (mem_tildeIntervalSet_self Λ p (hE₁ hp)) ↦
          (translation (-f p) ∘ wholeSpaceExt Λ p (f p) e' ∘ translation p) x.1) ∧
      genSpanTwo E₁ p ⊆ genSpanTwo (tildeIntervalSet Λ p (hE₁ hp)) p ∧
      Set.EqOn (wholeSpaceExt Λ p (f p) e') (extTwo E₁ p f) (genSpanTwo E₁ p) ∧
      Set.EqOn (wholeSpaceExt Λ p (f p) e') f E₁ := by
  classical
  have hEq_extTwo : Set.EqOn (wholeSpaceExt Λ p (f p) e') (extTwo E₁ p f) (genSpanTwo E₁ p) := by
    intro u hu
    have hF2 := hasSum_translated_extTwo_of_isCoordProd hp hf hCoord hu
    have hG2 := hasSum_translated_wholeSpaceExt Λ p (f p) he'_orth u
    have hterm_eq : (fun i : ℕ ↦ @ite _ (i ∈ indexSet (genSpanTwo E₁ p))
        (Classical.propDecidable _) (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ •
          (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))) 0) =
        fun i : ℕ ↦ @ite _ (i ∈ Λ) (Classical.propDecidable _)
          (⟪u - p, orthonormalBasisVec a ha i⟫_ℝ • ((a i)⁻¹ • e' i)) 0 := by
      funext i
      by_cases hi₁ : i ∈ indexSet (genSpanTwo E₁ p)
      · simp only [hi₁, ite_true, hΛ hi₁, he'_eq i hi₁]
      · have hui : u i = p i := by
          rw [genSpanTwo_eq_forall_coord_of_isCoordProd hp hCoord] at hu; exact hu i hi₁
        have hzero : ⟪u - p, orthonormalBasisVec a ha i⟫_ℝ = 0 := by
          rw [inner_orthonormalBasisVec_right, WeightedLp.sub_apply, hui, sub_self, mul_zero]
        split_ifs <;> simp [hzero]
    rw [hterm_eq] at hF2
    have heq_shift := hG2.unique hF2
    rw [translated_sub_eq_sub, translated_sub_eq_sub] at heq_shift
    exact sub_left_inj.mp heq_shift
  exact ⟨isDaIsometryOn_wholeSpaceExt (f p) (hE₁ hp) he'_orth,
    wholeSpaceExt_translated_isLinearMap Λ p (f p) (hE₁ hp) he'_orth,
    genSpanTwo_subset_tildeInterval_genSpanTwo hsum hE₁ hp hΛ hCoord, hEq_extTwo,
    fun x hx ↦ by rw [hEq_extTwo (subset_genSpanTwo hp hx), extTwo_apply_of_mem hp hf hx]⟩

/-- Global linearity of `T_{-q} ∘ G_2 ∘ T_p` on all of `MaSpace a ha` when `Λ = Set.univ`. -/
theorem wholeSpaceExt_univ_translated_isLinearMap (p q : MaSpace a ha) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : (Set.univ : Set ℕ) ↦ (a i.1)⁻¹ • e' i.1)) :
    IsLinearMap ℝ
      (fun x : MaSpace a ha ↦
        (translation (-q) ∘ wholeSpaceExt Set.univ p q e' ∘ translation p) x) where
  map_add x y := wholeSpaceExt_translated_add Set.univ p q he'_orth x y
  map_smul c x := wholeSpaceExt_translated_smul Set.univ p q he'_orth c x

/-- Global whole-space extension corollary (`Λ = Set.univ`): `wholeSpaceExt Set.univ p (f p) e'`
is a global isometry on `MaSpace a ha` extending `extTwo E₁ p f` on $\mathrm{GS}^2(E_1, p)$ and
`f` on $E_1$. -/
theorem wholeSpaceExt_univ_extension_thm (hsum : Summable fun i ↦ a i ^ 2)
    {E₁ : Set (MaSpace a ha)} (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometryOn E₁ f) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : (Set.univ : Set ℕ) ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    (∀ u v : MaSpace a ha,
        dist (wholeSpaceExt Set.univ p (f p) e' u) (wholeSpaceExt Set.univ p (f p) e' v) =
          dist u v) ∧
      Set.EqOn (wholeSpaceExt Set.univ p (f p) e') (extTwo E₁ p f) (genSpanTwo E₁ p) ∧
      Set.EqOn (wholeSpaceExt Set.univ p (f p) e') f E₁ := by
  have hmain := wholeSpaceExt_extension_thm hsum hE₁ hp hf (Set.subset_univ _) he'_orth he'_eq
    hCoord
  have hiso : IsDaIsometryOn Set.univ (wholeSpaceExt Set.univ p (f p) e') := by
    rw [← genSpanTwo_tildeIntervalSet_eq_univ p (hE₁ hp)]; exact hmain.1
  exact ⟨fun u v ↦ (isDaIsometryOn_iff _ _).mp hiso u (Set.mem_univ _) v (Set.mem_univ _),
    hmain.2.2.2.1, hmain.2.2.2.2⟩

end MainTheorem

/-! ### Section 5: Orthogonal decomposition and orthonormal family partition -/

section OrthogonalDecomposition

/-- Inclusion $\mathrm{GS}^2(E_2, q) - q \subseteq G_2(\mathrm{GS}^2(\tilde{J}, p)) - q$ of closed
Hilbert subspaces. -/
theorem genSpanTwoSubmodule_le_wholeSpaceExtRangeSubmodule (hsum : Summable fun i ↦ a i ^ 2)
    {E₁ E₂ : Set (MaSpace a ha)} (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) {Λ : Set ℕ} (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ)
    {e' : ℕ → MaSpace a ha} (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    genSpanTwoSubmodule E₂ (f p) (hf.1 hp) ≤
      wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth := by
  have hmain := wholeSpaceExt_extension_thm hsum hE₁ hp hf.2 hΛ he'_orth he'_eq hCoord
  intro z hz
  have hz_img : f p + z ∈ (extTwo E₁ p f) '' genSpanTwo E₁ p := by
    rw [← genSpanTwo_image_eq hp hf hsurj]
    exact (mem_genSpanTwoSubmodule_iff E₂ (f p) (hf.1 hp) z).mp hz
  obtain ⟨u, hu, hu_eq⟩ := hz_img
  have hu_tilde : u ∈ genSpanTwo (tildeIntervalSet Λ p (hE₁ hp)) p := hmain.2.2.1 hu
  refine ⟨⟨u - p, (mem_genSpanTwo_iff_sub_mem _ _ _ u).mp hu_tilde⟩, ?_⟩
  change wholeSpaceExtLinearIsometry Λ p (f p) (hE₁ hp) e' he'_orth
      ⟨u - p, (mem_genSpanTwo_iff_sub_mem _ _ _ u).mp hu_tilde⟩ = z
  rw [wholeSpaceExtLinearIsometry_apply_sub Λ p (f p) (hE₁ hp) e' he'_orth hu_tilde,
    hmain.2.2.2.1 hu, hu_eq]
  abel

/-- Orthogonal decomposition of $G_2(\mathrm{GS}^2(\tilde{J}, p)) - q$ as the orthogonal direct
sum of $\mathrm{GS}^2(E_2, q) - q$ and its orthogonal complement inside the range. -/
theorem wholeSpaceExtRangeSubmodule_eq_sup_orthogonal_inf (hsum : Summable fun i ↦ a i ^ 2)
    {E₁ E₂ : Set (MaSpace a ha)} (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) {Λ : Set ℕ} (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ)
    {e' : ℕ → MaSpace a ha} (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    let K₁ := genSpanTwoSubmodule E₂ (f p) (hf.1 hp)
    let K₂ := wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth
    K₁ ⊔ (K₁ᗮ ⊓ K₂) = K₂ ∧ Disjoint K₁ (K₁ᗮ ⊓ K₂) := by
  intro K₁ K₂
  have hle : K₁ ≤ K₂ :=
    genSpanTwoSubmodule_le_wholeSpaceExtRangeSubmodule hsum hE₁ hp hf hsurj hΛ he'_orth he'_eq
      hCoord
  let _ := completeSpace_genSpanTwoSubmodule (hf.1 hp)
  exact ⟨Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle,
    K₁.orthogonal_disjoint.mono_right inf_le_left⟩

/-- For $i \in \Lambda \setminus \Lambda(\mathrm{GS}^2(E_1, p))$, the vector $a_i^{-1} e'_i$
belongs to $(\mathrm{GS}^2(E_2, q) - q)^\perp \cap (G_2(\mathrm{GS}^2(\tilde{J}, p)) - q)$. -/
theorem inv_smul_e'_mem_orthogonal_inf_wholeSpaceExtRange {E₁ E₂ : Set (MaSpace a ha)}
    (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) {Λ : Set ℕ} (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ)
    {e' : ℕ → MaSpace a ha} (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) {i : ℕ}
    (hi : i ∈ Λ \ indexSet (genSpanTwo E₁ p)) :
    (a i)⁻¹ • e' i ∈
      (genSpanTwoSubmodule E₂ (f p) (hf.1 hp))ᗮ ⊓
        wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth := by
  refine ⟨?_, wholeSpaceExt_basisVec_mem_rangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth hi.1⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro z hz
  let K₁ := genSpanTwoSubmodule E₂ (f p) (hf.1 hp)
  let b := extTwoImageHilbertBasis hp hf hsurj hCoord
  have hhas_M : HasSum (fun j : indexSet (genSpanTwo E₁ p) ↦
      b.repr ⟨z, hz⟩ j • (b j : MaSpace a ha)) z := by
    have h := (b.hasSum_repr ⟨z, hz⟩).map K₁.subtypeL.toLinearMap.toAddMonoidHom
      K₁.subtypeL.continuous
    exact h.congr_fun fun _ ↦ rfl
  have hhas_inner : HasSum (fun j : indexSet (genSpanTwo E₁ p) ↦
      ⟪(a i)⁻¹ • e' i, b.repr ⟨z, hz⟩ j • (b j : MaSpace a ha)⟫_ℝ)
      ⟪(a i)⁻¹ • e' i, z⟫_ℝ :=
    (innerSL ℝ ((a i)⁻¹ • e' i)).hasSum hhas_M
  have hzero : (fun j : indexSet (genSpanTwo E₁ p) ↦
      ⟪(a i)⁻¹ • e' i, b.repr ⟨z, hz⟩ j • (b j : MaSpace a ha)⟫_ℝ) = fun _ ↦ 0 := by
    funext j
    have hbj : (b j : MaSpace a ha) = (a j.1)⁻¹ • e' j.1 := by
      rw [coe_extTwoImageHilbertBasis, he'_eq j.1 j.2]
    have hne : (⟨i, hi.1⟩ : Λ) ≠ ⟨j.1, hΛ j.2⟩ := fun heq ↦ by
      have hij : i = j.1 := congrArg Subtype.val heq
      exact hi.2 (hij ▸ j.2)
    rw [real_inner_smul_right, hbj, he'_orth.inner_eq_zero hne, mul_zero]
  rw [hzero] at hhas_inner
  rw [real_inner_comm]
  exact hhas_inner.unique hasSum_zero

/-- Orthonormality of $\{a_i^{-1} e'_i\}_{i \in \Lambda \setminus \Lambda(\mathrm{GS}^2(E_1, p))}$
inside the orthogonal complement $(\mathrm{GS}^2(E_2, q) - q)^\perp \cap K_2$. -/
theorem orthonormal_inv_smul_e'_diff {E₁ E₂ : Set (MaSpace a ha)} (hE₁ : E₁ ⊆ unitCube a ha)
    {p : MaSpace a ha} (hp : p ∈ E₁) {f : MaSpace a ha → MaSpace a ha}
    (hf : IsDaIsometry E₁ E₂ f) (hsurj : Set.SurjOn f E₁ E₂) {Λ : Set ℕ}
    (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ) {e' : ℕ → MaSpace a ha}
    (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    Orthonormal ℝ (fun i : ↑(Λ \ indexSet (genSpanTwo E₁ p)) ↦
      (⟨(a i.1)⁻¹ • e' i.1, inv_smul_e'_mem_orthogonal_inf_wholeSpaceExtRange hE₁ hp hf hsurj hΛ
        he'_orth he'_eq hCoord i.2⟩ :
        ↥((genSpanTwoSubmodule E₂ (f p) (hf.1 hp))ᗮ ⊓
          wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth))) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [Submodule.coe_inner]
  have h0 := (orthonormal_iff_ite.mp he'_orth) ⟨i.1, i.2.1⟩ ⟨j.1, j.2.1⟩
  simpa [Subtype.ext_iff] using h0

/-- Completeness of $\{a_i^{-1} e'_i\}_{i \in \Lambda \setminus \Lambda(\mathrm{GS}^2(E_1, p))}$
inside $(\mathrm{GS}^2(E_2, q) - q)^\perp \cap (G_2(\mathrm{GS}^2(\tilde{J}, p)) - q)$. -/
theorem orthogonal_span_inv_smul_e'_diff_eq_bot {E₁ E₂ : Set (MaSpace a ha)}
    (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) {Λ : Set ℕ} (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ)
    {e' : ℕ → MaSpace a ha} (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    (Submodule.span ℝ (Set.range (fun i : ↑(Λ \ indexSet (genSpanTwo E₁ p)) ↦
      (⟨(a i.1)⁻¹ • e' i.1, inv_smul_e'_mem_orthogonal_inf_wholeSpaceExtRange hE₁ hp hf hsurj hΛ
        he'_orth he'_eq hCoord i.2⟩ :
        ↥((genSpanTwoSubmodule E₂ (f p) (hf.1 hp))ᗮ ⊓
          wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth)))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  refine Subtype.ext (eq_zero_of_orthogonal_e'_mem_rangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth
    z.2.2 fun i hi ↦ ?_)
  by_cases hi₁ : i ∈ indexSet (genSpanTwo E₁ p)
  · have he_mem : (a i)⁻¹ • e' i ∈ genSpanTwoSubmodule E₂ (f p) (hf.1 hp) := by
      rw [he'_eq i hi₁]
      exact extTwo_translated_basisVec_mem_genSpanTwoSubmodule hp hf hsurj hi₁
    exact (Submodule.mem_orthogonal' _ z.1).mp z.2.1 _ he_mem
  · have hmem_span :
        (⟨(a i)⁻¹ • e' i, inv_smul_e'_mem_orthogonal_inf_wholeSpaceExtRange hE₁ hp hf hsurj hΛ
          he'_orth he'_eq hCoord ⟨hi, hi₁⟩⟩ :
          ↥((genSpanTwoSubmodule E₂ (f p) (hf.1 hp))ᗮ ⊓
            wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth)) ∈
          Submodule.span ℝ (Set.range (fun j : ↑(Λ \ indexSet (genSpanTwo E₁ p)) ↦
            (⟨(a j.1)⁻¹ • e' j.1, inv_smul_e'_mem_orthogonal_inf_wholeSpaceExtRange hE₁ hp hf
              hsurj hΛ he'_orth he'_eq hCoord j.2⟩ :
              ↥((genSpanTwoSubmodule E₂ (f p) (hf.1 hp))ᗮ ⊓
                wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth)))) :=
      Submodule.subset_span ⟨⟨i, ⟨hi, hi₁⟩⟩, rfl⟩
    have hzero := (Submodule.mem_orthogonal' _ z).mp hz _ hmem_span
    rwa [Submodule.coe_inner] at hzero

/-- Bundled `HilbertBasis` on
$(\mathrm{GS}^2(E_2, q) - q)^\perp \cap (G_2(\mathrm{GS}^2(\tilde{J}, p)) - q)$ formed by
$\{a_i^{-1} e'_i\}_{i \in \Lambda \setminus \Lambda(\mathrm{GS}^2(E_1, p))}$. -/
def wholeSpaceExtOrthogonalComplementHilbertBasis {E₁ E₂ : Set (MaSpace a ha)}
    (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} (hf : IsDaIsometry E₁ E₂ f)
    (hsurj : Set.SurjOn f E₁ E₂) {Λ : Set ℕ} (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ)
    {e' : ℕ → MaSpace a ha} (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    (hCoord : IsCoordProd (genSpanTwo E₁ p)) :
    HilbertBasis ↑(Λ \ indexSet (genSpanTwo E₁ p)) ℝ
      ↥((genSpanTwoSubmodule E₂ (f p) (hf.1 hp))ᗮ ⊓
        wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth) :=
  let _ : CompleteSpace ↥((genSpanTwoSubmodule E₂ (f p) (hf.1 hp))ᗮ ⊓
      wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth) :=
    ((genSpanTwoSubmodule E₂ (f p) (hf.1 hp)).isClosed_orthogonal.inter
      (isClosed_wholeSpaceExtRange Λ p (f p) (hE₁ hp) e' he'_orth)).completeSpace_coe
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_inv_smul_e'_diff hE₁ hp hf hsurj hΛ he'_orth he'_eq hCoord)
    (orthogonal_span_inv_smul_e'_diff_eq_bot hE₁ hp hf hsurj hΛ he'_orth he'_eq hCoord)

/-- Partition identity $\Lambda(\mathrm{GS}^2(E_1, p)) \cup (\Lambda \setminus
\Lambda(\mathrm{GS}^2(E_1, p))) = \Lambda$ for $\Lambda(\mathrm{GS}^2(E_1, p)) \subseteq \Lambda$.
-/
theorem partition_indexSet_eq {E₁ : Set (MaSpace a ha)} {p : MaSpace a ha} {Λ : Set ℕ}
    (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ) :
    indexSet (genSpanTwo E₁ p) ∪ (Λ \ indexSet (genSpanTwo E₁ p)) = Λ :=
  Set.union_sdiff_cancel hΛ

/-- Piecewise combined family of orthonormal basis vectors on
$\Lambda(\mathrm{GS}^2(E_1, p)) \cup (\Lambda \setminus \Lambda(\mathrm{GS}^2(E_1, p)))$:
$a_i^{-1} (T_{-f(p)} \circ F_2 \circ T_p)(e_i)$ on $\Lambda(\mathrm{GS}^2(E_1, p))$ and
$a_i^{-1} e'_i$ on $\Lambda \setminus \Lambda(\mathrm{GS}^2(E_1, p))$. -/
def combinedBasisVec (E₁ : Set (MaSpace a ha)) (p : MaSpace a ha)
    (f : MaSpace a ha → MaSpace a ha) (e' : ℕ → MaSpace a ha) (i : ℕ) : MaSpace a ha :=
  @ite _ (i ∈ indexSet (genSpanTwo E₁ p)) (Classical.propDecidable _)
    ((a i)⁻¹ • (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    ((a i)⁻¹ • e' i)

/-- Membership of `combinedBasisVec` in `wholeSpaceExtRangeSubmodule` for every
`i ∈ indexSet (genSpanTwo E₁ p) ∪ (Λ \ indexSet (genSpanTwo E₁ p))`. -/
theorem combinedBasisVec_mem_rangeSubmodule {E₁ : Set (MaSpace a ha)}
    (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} {Λ : Set ℕ} (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ)
    {e' : ℕ → MaSpace a ha} (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i))
    {i : ℕ} (hi : i ∈ indexSet (genSpanTwo E₁ p) ∪ (Λ \ indexSet (genSpanTwo E₁ p))) :
    combinedBasisVec E₁ p f e' i ∈
      wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth := by
  have hiΛ : i ∈ Λ := (partition_indexSet_eq hΛ).subset hi
  have hmem := wholeSpaceExt_basisVec_mem_rangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth hiΛ
  dsimp only [combinedBasisVec]
  split_ifs with hi₁
  · rwa [← he'_eq i hi₁]
  · exact hmem

/-- The combined orthonormal family over
$\Lambda(\mathrm{GS}^2(E_1, p)) \cup (\Lambda \setminus \Lambda(\mathrm{GS}^2(E_1, p)))$ agrees
with $\{a_i^{-1} e'_i\}_{i \in \Lambda}$, lies in `wholeSpaceExtRangeSubmodule`, is orthonormal,
and has trivial orthogonal complement in `wholeSpaceExtRangeSubmodule`. -/
theorem combined_orthonormal_hilbertBasis_wholeSpaceExtRange {E₁ : Set (MaSpace a ha)}
    (hE₁ : E₁ ⊆ unitCube a ha) {p : MaSpace a ha} (hp : p ∈ E₁)
    {f : MaSpace a ha → MaSpace a ha} {Λ : Set ℕ} (hΛ : indexSet (genSpanTwo E₁ p) ⊆ Λ)
    {e' : ℕ → MaSpace a ha} (he'_orth : Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1))
    (he'_eq : ∀ i ∈ indexSet (genSpanTwo E₁ p),
      e' i = (translation (-f p) ∘ extTwo E₁ p f ∘ translation p) (basisVec a ha i)) :
    (∀ i ∈ indexSet (genSpanTwo E₁ p) ∪ (Λ \ indexSet (genSpanTwo E₁ p)),
        combinedBasisVec E₁ p f e' i = (a i)⁻¹ • e' i) ∧
      Orthonormal ℝ (fun i : ↑(indexSet (genSpanTwo E₁ p) ∪ (Λ \ indexSet (genSpanTwo E₁ p))) ↦
        (⟨combinedBasisVec E₁ p f e' i.1, combinedBasisVec_mem_rangeSubmodule hE₁ hp hΛ he'_orth
          he'_eq i.2⟩ : wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth)) ∧
      (Submodule.span ℝ (Set.range (fun
          i : ↑(indexSet (genSpanTwo E₁ p) ∪ (Λ \ indexSet (genSpanTwo E₁ p))) ↦
        (⟨combinedBasisVec E₁ p f e' i.1, combinedBasisVec_mem_rangeSubmodule hE₁ hp hΛ he'_orth
          he'_eq i.2⟩ : wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth))))ᗮ = ⊥ := by
  classical
  have hagree : ∀ i, combinedBasisVec E₁ p f e' i = (a i)⁻¹ • e' i := by
    intro i
    dsimp only [combinedBasisVec]
    split_ifs with hi₁
    · rw [he'_eq i hi₁]
    · rfl
  refine ⟨fun i _ ↦ hagree i, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    rw [Submodule.coe_inner]
    simp only [hagree]
    have hiΛ : i.1 ∈ Λ := (partition_indexSet_eq hΛ).subset i.2
    have hjΛ : j.1 ∈ Λ := (partition_indexSet_eq hΛ).subset j.2
    have h0 := (orthonormal_iff_ite.mp he'_orth) ⟨i.1, hiΛ⟩ ⟨j.1, hjΛ⟩
    simpa [Subtype.ext_iff] using h0
  · rw [Submodule.eq_bot_iff]
    intro z hz
    refine Subtype.ext (eq_zero_of_orthogonal_e'_mem_rangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth
      z.2 fun i hiΛ ↦ ?_)
    have hiU : i ∈ indexSet (genSpanTwo E₁ p) ∪ (Λ \ indexSet (genSpanTwo E₁ p)) := by
      rwa [partition_indexSet_eq hΛ]
    have hmem_span :
        (⟨combinedBasisVec E₁ p f e' i, combinedBasisVec_mem_rangeSubmodule hE₁ hp hΛ he'_orth
          he'_eq hiU⟩ : wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth) ∈
          Submodule.span ℝ (Set.range (fun
              j : ↑(indexSet (genSpanTwo E₁ p) ∪ (Λ \ indexSet (genSpanTwo E₁ p))) ↦
            (⟨combinedBasisVec E₁ p f e' j.1, combinedBasisVec_mem_rangeSubmodule hE₁ hp hΛ
              he'_orth he'_eq j.2⟩ :
              wholeSpaceExtRangeSubmodule Λ p (f p) (hE₁ hp) e' he'_orth))) :=
      Submodule.subset_span ⟨⟨i, hiU⟩, rfl⟩
    have hzero := (Submodule.mem_orthogonal' _ z).mp hz _ hmem_span
    rw [Submodule.coe_inner] at hzero
    simpa [hagree] using hzero

end OrthogonalDecomposition

/-! ### Section 6: Concrete infinite-dimensional joint non-vacuity witness -/

section JointNonVacuityWitness

/-- Infinite-dimensional bounded witness set
`{x ∈ unitCube geomHalfWeight geomHalfWeight_pos | x 0 = 0}` certifying simultaneous
satisfiability of all hypotheses in `wholeSpaceExt_extension_thm` and
`wholeSpaceExt_univ_extension_thm`. -/
def witnessSet : Set (MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) :=
  {x | x ∈ unitCube WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos ∧ x 0 = 0}

/-- `0` belongs to `witnessSet`. -/
theorem zero_mem_witnessSet :
    (0 : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) ∈ witnessSet :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- `witnessSet` is contained in `unitCube`. -/
theorem witnessSet_subset_unitCube :
    witnessSet ⊆ unitCube WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos :=
  fun _ hx ↦ hx.1

/-- For `i ≠ 0`, `basisVec geomHalfWeight geomHalfWeight_pos i ∈ witnessSet`. -/
theorem basisVec_mem_witnessSet {i : ℕ} (hi : i ≠ 0) :
    basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i ∈ witnessSet :=
  ⟨fun j ↦ by rw [basisVec_apply]; split_ifs <;> norm_num, by simp [basisVec_apply, hi.symm]⟩

/-- `witnessSet` contains at least two distinct points. -/
theorem nontrivial_witnessSet : witnessSet.Nontrivial := by
  refine ⟨0, zero_mem_witnessSet,
    basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos 1,
    basisVec_mem_witnessSet one_ne_zero, fun h ↦ ?_⟩
  have h1 := congrArg
    (fun x : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos ↦ x 1) h
  simp [WeightedLp.zero_apply, basisVec_apply] at h1

/-- Exact characterization `genSpanTwo witnessSet 0 = {x | x 0 = 0}`. -/
theorem genSpanTwo_witnessSet_eq :
    genSpanTwo witnessSet 0 =
      {x : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos | x 0 = 0} := by
  let K : Set (MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) := {x | x 0 = 0}
  have hK_closed : IsClosed K :=
    isClosed_singleton.preimage ((continuous_apply 0).comp continuous_coe_maSpace)
  have hGS_sub : genSpan witnessSet 0 ⊆ K := by
    intro u hu
    obtain ⟨m, xRep, α, hxRep, hlim⟩ := (mem_genSpan_iff _ _ _).mp hu
    have hseq : ∀ N : ℕ,
        (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - 0)) ∈ K := fun N ↦ by
      change (∑ i : Fin (m + 1), ∑ j ∈ Finset.range N, α i j • (xRep i j - 0)) 0 = 0
      rw [WeightedLp.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [WeightedLp.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [WeightedLp.smul_apply, WeightedLp.sub_apply, WeightedLp.zero_apply, sub_zero,
        (hxRep i j).2, smul_zero]
    exact hK_closed.mem_of_tendsto (by simpa only [sub_zero] using hlim)
      (Eventually.of_forall hseq)
  refine Set.Subset.antisymm ?_ fun u hu ↦ genSpan_subset_genSpanTwo zero_mem_witnessSet ?_
  · rw [genSpanTwo_eq_closure zero_mem_witnessSet]; exact closure_minimal hGS_sub hK_closed
  · rw [mem_genSpan_iff]
    refine ⟨0, fun _ j ↦ if j = 0 then 0 else
        basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos j,
      fun _ j ↦ u j, fun _ j ↦ ?_, ?_⟩
    · dsimp only; split_ifs with hj
      · exact zero_mem_witnessSet
      · exact basisVec_mem_witnessSet hj
    · have hterm : (fun N : ℕ ↦ ∑ _ : Fin 1, ∑ j ∈ Finset.range N, u j • ((if j = 0 then 0 else
          basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos j) - 0)) =
          fun N : ℕ ↦ ∑ j ∈ Finset.range N,
            u j • basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos j := by
        funext N; rw [Fin.sum_univ_one]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · subst hj; have hu0 : u 0 = 0 := hu; simp [hu0]
        · simp
      rw [hterm, sub_zero]; exact (hasSum_basisVec u).tendsto_sum_nat

/-- `indexSet (genSpanTwo witnessSet 0) = {i : ℕ | i ≠ 0}` (infinite coordinate support). -/
theorem indexSet_genSpanTwo_witnessSet :
    indexSet (genSpanTwo witnessSet 0) = {i : ℕ | i ≠ 0} := by
  ext i
  rw [mem_indexSet_iff]
  constructor
  · rintro ⟨x, hx, α, hα, hx'⟩ hi0
    subst hi0
    rw [genSpanTwo_witnessSet_eq] at hx hx'
    have hx0 : x 0 = 0 := hx
    have hx'0 : (x + α • basisVec WeightedLp.geomHalfWeight
        WeightedLp.geomHalfWeight_pos 0) 0 = 0 := hx'
    simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, hx0, zero_add,
      ite_true, smul_eq_mul, mul_one] at hx'0
    exact hα hx'0
  · intro hi0
    refine ⟨0, mem_genSpanTwo_self zero_mem_witnessSet, 1, one_ne_zero, ?_⟩
    rw [genSpanTwo_witnessSet_eq]
    change (0 + (1 : ℝ) • basisVec WeightedLp.geomHalfWeight
      WeightedLp.geomHalfWeight_pos i) 0 = 0
    rw [WeightedLp.add_apply, WeightedLp.zero_apply, WeightedLp.smul_apply, basisVec_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi0, smul_zero, add_zero]

/-- `(indexSet (genSpanTwo witnessSet 0))ᶜ` is nonempty (`0` lies in the complement). -/
theorem indexSet_compl_nonempty_witnessSet :
    (indexSet (genSpanTwo witnessSet 0))ᶜ.Nonempty :=
  ⟨0, by simp [indexSet_genSpanTwo_witnessSet]⟩

/-- `genSpanTwo witnessSet 0` satisfies `IsCoordProd`. -/
theorem isCoordProd_genSpanTwo_witnessSet : IsCoordProd (genSpanTwo witnessSet 0) := by
  intro x hx y hy i
  rw [genSpanTwo_witnessSet_eq] at hx hy ⊢
  have hx0 : x 0 = 0 := hx
  have hy0 : y 0 = 0 := hy
  change (x + (y i - x i) • basisVec WeightedLp.geomHalfWeight
    WeightedLp.geomHalfWeight_pos i) 0 = 0
  by_cases hi : i = 0
  · subst hi; simp [hx0, hy0]
  · simp [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply, hx0, Ne.symm hi]

/-- On `Λ = Set.univ`, `p = 0`, `q = 0`, and `e' = basisVec _ _`, `wholeSpaceExt` equals `id`. -/
theorem wholeSpaceExt_witness_eq_id :
    wholeSpaceExt Set.univ
      (0 : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) 0
      (basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) = id := by
  funext u
  rw [wholeSpaceExt_def, id_eq, zero_add, sub_zero]
  have hterm : (fun i : ℕ ↦ @ite _ (i ∈ (Set.univ : Set ℕ)) (Classical.propDecidable _)
      (⟪u, orthonormalBasisVec WeightedLp.geomHalfWeight
        WeightedLp.geomHalfWeight_pos i⟫_ℝ • ((WeightedLp.geomHalfWeight i)⁻¹ •
          basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i)) 0) =
      fun i : ℕ ↦ ⟪u, orthonormalBasisVec WeightedLp.geomHalfWeight
        WeightedLp.geomHalfWeight_pos i⟫_ℝ • orthonormalBasisVec WeightedLp.geomHalfWeight
          WeightedLp.geomHalfWeight_pos i := by
    ext i; simp [orthonormalBasisVec_eq_smul]
  rw [hterm]; exact (hasSum_orthonormalBasisVec u).tsum_eq

/-- Simultaneous joint non-vacuity certificate for `wholeSpaceExt_extension_thm` and
`wholeSpaceExt_univ_extension_thm` on the infinite-dimensional bounded set `witnessSet`,
with `p = 0`, `f = id`, `Λ = Set.univ`, and `e' = basisVec _ _`. -/
theorem wholeSpaceExt_witness_joint_nonvacuity :
    Summable (fun i ↦ WeightedLp.geomHalfWeight i ^ 2) ∧
      witnessSet ⊆ unitCube WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos ∧
      (0 : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) ∈ witnessSet ∧
      IsDaIsometryOn witnessSet (id : MaSpace WeightedLp.geomHalfWeight
        WeightedLp.geomHalfWeight_pos →
        MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) ∧
      indexSet (genSpanTwo witnessSet 0) ⊆ (Set.univ : Set ℕ) ∧
      Orthonormal ℝ (fun i : (Set.univ : Set ℕ) ↦ (WeightedLp.geomHalfWeight i.1)⁻¹ •
        basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i.1) ∧
      (∀ i ∈ indexSet (genSpanTwo witnessSet 0),
        basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i =
          (translation (-(id (0 : MaSpace WeightedLp.geomHalfWeight
              WeightedLp.geomHalfWeight_pos))) ∘
            extTwo witnessSet 0 id ∘ translation 0)
            (basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i)) ∧
      IsCoordProd (genSpanTwo witnessSet 0) ∧
      witnessSet.Nontrivial ∧
      (indexSet (genSpanTwo witnessSet 0))ᶜ.Nonempty ∧
      wholeSpaceExt Set.univ
        (0 : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) 0
        (basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) = id := by
  have hiso : IsDaIsometryOn witnessSet (id : MaSpace WeightedLp.geomHalfWeight
      WeightedLp.geomHalfWeight_pos →
      MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) := fun _ _ _ _ ↦ rfl
  have horth : Orthonormal ℝ (fun i : (Set.univ : Set ℕ) ↦ (WeightedLp.geomHalfWeight i.1)⁻¹ •
      basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i.1) := by
    have hEq : (fun i : (Set.univ : Set ℕ) ↦ (WeightedLp.geomHalfWeight i.1)⁻¹ •
          basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i.1) =
        fun i ↦ orthonormalBasisVec WeightedLp.geomHalfWeight
          WeightedLp.geomHalfWeight_pos i.1 :=
      funext fun i ↦ (orthonormalBasisVec_eq_smul i.1).symm
    rw [hEq]
    exact (orthonormal_orthonormalBasisVec (a := WeightedLp.geomHalfWeight)
      (ha := WeightedLp.geomHalfWeight_pos)).comp Subtype.val Subtype.coe_injective
  refine ⟨WeightedLp.summable_geomHalfWeight_sq, witnessSet_subset_unitCube, zero_mem_witnessSet,
    hiso, Set.subset_univ _, horth, ?_, isCoordProd_genSpanTwo_witnessSet, nontrivial_witnessSet,
    indexSet_compl_nonempty_witnessSet, wholeSpaceExt_witness_eq_id⟩
  intro i hi
  rw [indexSet_genSpanTwo_witnessSet] at hi
  rw [translated_add_eq_sub, zero_add, id_eq, sub_zero,
    extTwo_apply_of_mem zero_mem_witnessSet hiso (basisVec_mem_witnessSet hi), id_eq]

end JointNonVacuityWitness

end Papers.arxiv_2112_13563
