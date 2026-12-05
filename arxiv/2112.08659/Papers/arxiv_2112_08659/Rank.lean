module

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2112_08659.Defs

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Ranks of Concatenated Propelinear Codes and Distension Additivity

This module formalizes the rank theory and distension additivity of $q$-ary Mollard codes $S_\tau$
under standard Lean axioms for Ivan Mogilnykh, *"q-ary propelinear perfect codes from the regular
subgroups of the GA(r,q) and their ranks"*, `arXiv:2112.08659v1` (2021; CC0 1.0 public-domain
dedication):

1. **Coset linear-dependency correspondence**: syndrome characterization of linear combinations of
   coset representatives $x_a \in C_a$ in `hammingComp F r`
   (`sum_smul_cosetRep_mem_hammingComp_iff_sum_eq_zero`), coset leaders $y_a = e_0 - e_a$ in
   `affineComp F r` (`sum_smul_cosetLeader_mem_affineComp_iff_sum_eq_zero`), and the equivalence
   between $\sum_a \alpha_a x_a \in C$ and $\sum_a \alpha_a y_{\tau(a)} \in \tau(D)$ when
   $\tau(0) = 0$ (`sum_smul_cosetRep_mem_hammingComp_iff`,
   `sum_finset_smul_cosetRep_mem_hammingComp_iff`).
2. **Zero-sum hyperplane basis, canonical complement, and explicit basis $B \cup B' \cup B''$ of
   $\langle S_\tau \rangle$**: the zero-sum supercode `zeroSumSubmodule F r`, linear independence
   and spanning of $\{y_{\tau(a)} : a \ne 0\}$ (`linearIndependent_cosetLeader_comp_perm`,
   `span_cosetLeader_comp_perm_eq_zeroSumSubmodule`), the canonical complement
   `affineCompComplement τ` of $D \cap \tau(D)$ inside $D$, the three vector sets `mollardSetB`,
   `mollardSetB'`, `mollardSetB''` and combined family `mollardBasisFamily`, their linear
   independence (`linearIndependent_mollardBasisFamily`, `linearIndepOn_mollardBasisUnion`),
   exact cardinality identity (`ncard_mollardBasisUnion`), spanning equality
   (`mollardBasisUnion_subset_mollardCode`, `mollardCode_subset_span_mollardBasisUnion`,
   `span_mollardBasisUnion_eq_codeSpan`), bundled basis `mollardCodeBasis`, and the rank theorem
   $\mathrm{rank}(S_\tau) = \frac{q^{r+1}-1}{q-1} - r - 1 + \mathrm{distension}(\tau)$
   (`codeRank_mollardCode`, `codeRank_mollardFinCode`).
3. **Permutation iteration $\tau_1 \mid \tau_2$ (`iterPerm`)**: coordinate-splitting equivalences
   `vecSplitEquiv` and `vecSplitLinearEquiv`, and the iterated permutation `iterPerm` with block
   evaluation on `Fin.append` (`iterPerm_append`), inversion (`iterPerm_symm`), zero preservation
   (`iterPerm_zero`), identity (`iterPerm_refl_refl`), and block coordinate projections
   (`iterPerm_castAdd`, `iterPerm_natAdd`).
4. **Intrinsic dual characterization and additivity of distension**: the linear functional
   evaluation submodule `linearEvalSubmodule F r`, Euclidean dual decomposition
   $D^\perp = F \cdot \mathbf{1} \oplus \mathrm{Hom}_F(F^r, F)$ (`euclideanDual_affineComp_eq`),
   intrinsic formula $\mathrm{distension}(\tau) = \dim_F(L + (L \circ \tau)) - r$ and upper bound
   $\mathrm{distension}(\tau) \le r$ (`distension_eq_finrank_linearEval_sup_sub`, `distension_le`),
   invariance under linear equivalences and coordinate reindexing
   (`distension_permCongr_linearEquiv`, `distension_congr`), and exact additivity
   $\mathrm{distension}(\tau_1 \mid \tau_2) =
   \mathrm{distension}(\tau_1) + \mathrm{distension}(\tau_2)$ (`distension_iterPerm`).

## Main declarations

* `Papers.arxiv_2112_08659.sum_smul_cosetRep_mem_hammingComp_iff_sum_eq_zero`,
  `Papers.arxiv_2112_08659.sum_smul_cosetLeader_mem_affineComp_iff_sum_eq_zero`,
  `Papers.arxiv_2112_08659.sum_smul_cosetRep_mem_hammingComp_iff`,
  `Papers.arxiv_2112_08659.sum_finset_smul_cosetRep_mem_hammingComp_iff`.
* `Papers.arxiv_2112_08659.zeroSumSubmodule`,
  `Papers.arxiv_2112_08659.linearIndependent_cosetLeader_comp_perm`,
  `Papers.arxiv_2112_08659.span_cosetLeader_comp_perm_eq_zeroSumSubmodule`,
  `Papers.arxiv_2112_08659.affineCompComplement`,
  `Papers.arxiv_2112_08659.finrank_affineCompComplement`.
* `Papers.arxiv_2112_08659.mollardSetB`, `Papers.arxiv_2112_08659.mollardSetB'`,
  `Papers.arxiv_2112_08659.mollardSetB''`, `Papers.arxiv_2112_08659.mollardBasisFamily`,
  `Papers.arxiv_2112_08659.linearIndependent_mollardBasisFamily`,
  `Papers.arxiv_2112_08659.linearIndepOn_mollardBasisUnion`,
  `Papers.arxiv_2112_08659.ncard_mollardBasisUnion`,
  `Papers.arxiv_2112_08659.mollardBasisUnion_subset_mollardCode`,
  `Papers.arxiv_2112_08659.mollardCode_subset_span_mollardBasisUnion`,
  `Papers.arxiv_2112_08659.span_mollardBasisUnion_eq_codeSpan`,
  `Papers.arxiv_2112_08659.mollardCodeBasis`, `Papers.arxiv_2112_08659.codeRank_mollardCode`,
  `Papers.arxiv_2112_08659.codeRank_mollardFinCode`.
* `Papers.arxiv_2112_08659.vecSplitEquiv`, `Papers.arxiv_2112_08659.vecSplitLinearEquiv`,
  `Papers.arxiv_2112_08659.iterPerm`, `Papers.arxiv_2112_08659.iterPerm_append`,
  `Papers.arxiv_2112_08659.linearEvalMap`, `Papers.arxiv_2112_08659.linearEvalSubmodule`,
  `Papers.arxiv_2112_08659.euclideanDual_affineComp_eq`,
  `Papers.arxiv_2112_08659.distension_eq_finrank_linearEval_sup_sub`,
  `Papers.arxiv_2112_08659.distension_le`,
  `Papers.arxiv_2112_08659.distension_permCongr_linearEquiv`,
  `Papers.arxiv_2112_08659.distension_congr`, `Papers.arxiv_2112_08659.distension_iterPerm`.

## Source correspondence

* `main.tex` (Section 4, lines 217–251):
  `sum_smul_cosetRep_mem_hammingComp_iff_sum_eq_zero`,
  `sum_smul_cosetLeader_mem_affineComp_iff_sum_eq_zero`,
  `sum_smul_cosetRep_mem_hammingComp_iff`.
* `main.tex` (Section 4, lines 253–341): `mollardSetB`,
  `mollardSetB'`, `mollardSetB''`, `mollardBasisFamily`, `ncard_mollardBasisUnion`,
  `linearIndependent_mollardBasisFamily` and `linearIndepOn_mollardBasisUnion` (, ),
  `span_cosetLeader_comp_perm_eq_zeroSumSubmodule`,
  `mollardBasisUnion_subset_mollardCode`, `mollardCode_subset_span_mollardBasisUnion`, and
  `span_mollardBasisUnion_eq_codeSpan` (), `codeRank_mollardCode`
  and `codeRank_mollardFinCode`.
* `main.tex` (Section 5, lines 345–350, 388–394): `vecSplitEquiv`,
  `iterPerm`, `iterPerm_append`, `distension_eq_finrank_linearEval_sup_sub`,
  `distension_iterPerm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08659

open Finset Function Matrix

/-! ### 1. Linear dependencies in coset spaces -/

section CosetDependencies

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

/-- A linear combination $\sum_{a \in F^r} \alpha_a x_a$ of coset representatives
`rep a ∈ hammingCoset F r a` lies in `hammingComp F r` if and only if
$\sum_{a \in F^r} \alpha_a a = 0$. -/
theorem sum_smul_cosetRep_mem_hammingComp_iff_sum_eq_zero
    {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a) (α : (Fin r → F) → F) :
    (∑ a : Fin r → F, α a • rep a) ∈ hammingComp F r ↔ ∑ a : Fin r → F, α a • a = 0 := by
  rw [← checkedBy_hammingParityCheck, Matrix.mem_checkedBy_iff]
  have hmul : hammingParityCheck F r *ᵥ ∑ a : Fin r → F, α a • rep a =
      ∑ a : Fin r → F, α a • a := by
    change (hammingParityCheck F r).mulVecLin (∑ a : Fin r → F, α a • rep a) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [map_smul, Matrix.mulVecLin_apply, mem_hammingCoset_iff.mp (hrep a)]
  rw [hmul]

/-- A linear combination $\sum_{a \in F^r} \alpha_a y_a$ of coset leaders `cosetLeader F r a` lies
in `affineComp F r` if and only if $\sum_{a \in F^r} \alpha_a a = 0$. -/
theorem sum_smul_cosetLeader_mem_affineComp_iff_sum_eq_zero (α : (Fin r → F) → F) :
    (∑ a : Fin r → F, α a • cosetLeader F r a) ∈ affineComp F r ↔
      ∑ a : Fin r → F, α a • a = 0 := by
  rw [affineComp_def, Matrix.mem_checkedBy_iff]
  have hmul : affineParityCheck F r *ᵥ ∑ a : Fin r → F, α a • cosetLeader F r a =
      -Sum.elim (fun _ : Unit ↦ (0 : F)) (∑ a : Fin r → F, α a • a) := by
    change (affineParityCheck F r).mulVecLin (∑ a : Fin r → F, α a • cosetLeader F r a) = _
    rw [map_sum]
    ext (_ | i) <;> simp [mulVec_affineParityCheck_cosetLeader, Finset.sum_apply]
  rw [hmul, neg_eq_zero]
  refine ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (Sum.inr i), fun h ↦ ?_⟩
  ext (_ | i); · rfl
  simpa using congrFun h i

/-- For any permutation `τ : Equiv.Perm (Fin r → F)` fixing `0` and any coset representatives
`rep a ∈ hammingCoset F r a`, a linear combination $\sum_{a \in F^r} \alpha_a x_a$ lies in
`hammingComp F r` if and only if $\sum_{a \in F^r} \alpha_a y_{\tau(a)}$ lies in
`permAffineComp τ`. -/
theorem sum_smul_cosetRep_mem_hammingComp_iff {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0)
    {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a) (α : (Fin r → F) → F) :
    (∑ a : Fin r → F, α a • rep a) ∈ hammingComp F r ↔
      (∑ a : Fin r → F, α a • cosetLeader F r (τ a)) ∈ permAffineComp τ := by
  have hperm : ∑ a : Fin r → F, α a • cosetLeader F r (τ a) =
      permWordEquiv F τ (∑ a : Fin r → F, α a • cosetLeader F r a) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, permWordEquiv_cosetLeader hτ]
  rw [hperm, permWordEquiv_mem_permAffineComp_iff,
    sum_smul_cosetRep_mem_hammingComp_iff_sum_eq_zero hrep,
    sum_smul_cosetLeader_mem_affineComp_iff_sum_eq_zero]

private lemma sum_finset_smul_eq_sum_univ [DecidableEq (Fin r → F)]
    {M : Type*} [AddCommMonoid M] [Module F M]
    (s : Finset (Fin r → F)) (α : (Fin r → F) → F) (f : (Fin r → F) → M) :
    (∑ a ∈ s, α a • f a) = ∑ a : Fin r → F, (if a ∈ s then α a else 0) • f a := by
  rw [← Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ by simp [ha]]
  exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]

/-- Finset-indexed specialization of `sum_smul_cosetRep_mem_hammingComp_iff` over any subset
`s : Finset (Fin r → F)`. -/
theorem sum_finset_smul_cosetRep_mem_hammingComp_iff {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0)
    {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a)
    (s : Finset (Fin r → F)) (α : (Fin r → F) → F) :
    (∑ a ∈ s, α a • rep a) ∈ hammingComp F r ↔
      (∑ a ∈ s, α a • cosetLeader F r (τ a)) ∈ permAffineComp τ := by
  classical
  rw [sum_finset_smul_eq_sum_univ s α rep,
    sum_finset_smul_eq_sum_univ s α (fun a ↦ cosetLeader F r (τ a))]
  exact sum_smul_cosetRep_mem_hammingComp_iff hτ hrep _

private lemma sum_subtype_ne_zero_smul [DecidableEq (Fin r → F)]
    {M : Type*} [AddCommMonoid M] [Module F M]
    (α : {a : Fin r → F // a ≠ 0} → F) (f : (Fin r → F) → M) :
    (∑ a : {a : Fin r → F // a ≠ 0}, α a • f a.1) =
      ∑ b : Fin r → F, (if hb : b ≠ 0 then α ⟨b, hb⟩ else 0) • f b := by
  let α' : (Fin r → F) → F := fun b ↦ if hb : b ≠ 0 then α ⟨b, hb⟩ else 0
  have h1 : ∑ b : Fin r → F, α' b • f b =
      ∑ b ∈ Finset.univ.filter (fun b : Fin r → F ↦ b ≠ 0), α' b • f b :=
    (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ by
      have hb0 : b = 0 := by simpa using hb
      simp [α', hb0]).symm
  rw [h1, Finset.sum_subtype (p := fun x : Fin r → F ↦ x ≠ 0) _ (by simp) (fun b ↦ α' b • f b)]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [α', a.2]

end CosetDependencies

/-! ### 2. Zero-sum hyperplane basis, canonical complement, and explicit basis of `mollardCode` -/

section ZeroSumAndComplement

/-- The zero-sum hyperplane $\{y \in F^{F^r} : \sum_{b \in F^r} y_b = 0\}$ checked by the all-ones
parity check. -/
def zeroSumSubmodule (F : Type*) [CommRing F] [Fintype F] (r : ℕ) :
    Submodule F ((Fin r → F) → F) where
  carrier := {y | ∑ b : Fin r → F, y b = 0}
  add_mem' {x y} hx hy := by
    change ∑ b : Fin r → F, (x b + y b) = 0; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by change ∑ b : Fin r → F, c * x b = 0; rw [← Finset.mul_sum, hx, mul_zero]

theorem zeroSumSubmodule_def (F : Type*) [CommRing F] [Fintype F] (r : ℕ) :
    (zeroSumSubmodule F r : Set ((Fin r → F) → F)) = {y | ∑ b : Fin r → F, y b = 0} := by rfl

@[simp, grind =] theorem mem_zeroSumSubmodule_iff {F : Type*} [CommRing F] [Fintype F] {r : ℕ}
    {y : (Fin r → F) → F} :
    y ∈ zeroSumSubmodule F r ↔ ∑ b : Fin r → F, y b = 0 := by rfl

private lemma sum_finset_smul_cosetLeader_comp_perm_apply_ne_zero {F : Type*} [Field F] {r : ℕ}
    {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0) {s : Finset {a : Fin r → F // a ≠ 0}}
    (α : {a : Fin r → F // a ≠ 0} → F) {b : {a : Fin r → F // a ≠ 0}} (hb : b ∈ s) :
    (∑ a ∈ s, α a • cosetLeader F r (τ a.1)) (τ b.1) = -α b := by
  classical
  have hτb : τ b.1 ≠ 0 := fun h ↦ b.2 (τ.injective (h.trans hτ.symm))
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp [cosetLeader_apply, hτb]
  · intro a _ hab
    have hne : τ b.1 ≠ τ a.1 := fun h ↦ hab (Subtype.ext (τ.injective h)).symm
    simp [cosetLeader_apply, hτb, hne]
  · intro hb'; exact absurd hb hb'

/-- When `τ 0 = 0`, the permuted coset leaders `{cosetLeader F r (τ a) | a ≠ 0}` are linearly
independent over `F`. -/
theorem linearIndependent_cosetLeader_comp_perm {F : Type*} [Field F] {r : ℕ}
    {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0) :
    LinearIndependent F (fun a : {a : Fin r → F // a ≠ 0} ↦ cosetLeader F r (τ a.1)) := by
  rw [linearIndependent_iff']
  intro s α hsum b hb
  have hb' := congrFun hsum (τ b.1)
  rw [sum_finset_smul_cosetLeader_comp_perm_apply_ne_zero hτ α hb, Pi.zero_apply, neg_eq_zero]
    at hb'
  exact hb'

section FieldFintype

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

/-- Every codeword of `affineComp F r` lies in `zeroSumSubmodule F r`. -/
theorem affineComp_le_zeroSumSubmodule : affineComp F r ≤ zeroSumSubmodule F r :=
  fun _ hy ↦ (mem_affineComp_iff.mp hy).1

/-- Every codeword of `permAffineComp τ` lies in `zeroSumSubmodule F r`. -/
theorem permAffineComp_le_zeroSumSubmodule (τ : Equiv.Perm (Fin r → F)) :
    permAffineComp τ ≤ zeroSumSubmodule F r := by
  intro z hz
  rw [mem_zeroSumSubmodule_iff, ← Equiv.sum_comp τ z]
  have hz' := (mem_affineComp_iff.mp (mem_permAffineComp_iff.mp hz)).1
  simpa only [permWordEquiv_symm_apply] using hz'

private lemma eq_sum_smul_cosetLeader_comp_perm_of_mem_zeroSumSubmodule
    [DecidableEq (Fin r → F)] {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0)
    {y : (Fin r → F) → F} (hy : y ∈ zeroSumSubmodule F r) :
    y = ∑ a : {a : Fin r → F // a ≠ 0}, (-y (τ a.1)) • cosetLeader F r (τ a.1) := by
  let w : (Fin r → F) → F :=
    ∑ a : {a : Fin r → F // a ≠ 0}, (-y (τ a.1)) • cosetLeader F r (τ a.1)
  have hw_sum : ∑ x : Fin r → F, w x = 0 := mem_zeroSumSubmodule_iff.mp <|
    sum_mem fun a _ ↦ Submodule.smul_mem _ _ (mem_zeroSumSubmodule_iff.mpr
      (sum_cosetLeader F r (τ a.1)))
  have hw_ne : ∀ x : Fin r → F, x ≠ 0 → w x = y x := fun x hx ↦ by
    have hsymm : τ.symm x ≠ 0 := fun h ↦ hx (by rw [← τ.apply_symm_apply x, h, hτ])
    let b : {a : Fin r → F // a ≠ 0} := ⟨τ.symm x, hsymm⟩
    rw [show x = τ b.1 from (τ.apply_symm_apply x).symm]
    dsimp only [w]
    rw [sum_finset_smul_cosetLeader_comp_perm_apply_ne_zero hτ _ (Finset.mem_univ b), neg_neg]
  symm; ext x
  rcases ne_or_eq x 0 with hx | rfl
  · exact hw_ne x hx
  · have hsplit_w : w 0 + ∑ x ∈ Finset.univ.erase 0, w x = 0 := by
      rwa [Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have hsplit_y : y 0 + ∑ x ∈ Finset.univ.erase 0, y x = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ 0)]; exact mem_zeroSumSubmodule_iff.mp hy
    have herase : ∑ x ∈ Finset.univ.erase 0, w x = ∑ x ∈ Finset.univ.erase 0, y x :=
      Finset.sum_congr rfl fun x hx ↦ hw_ne x (Finset.ne_of_mem_erase hx)
    rw [herase] at hsplit_w
    exact add_right_cancel (hsplit_w.trans hsplit_y.symm)

/-- When `τ 0 = 0`, the permuted coset leaders `{cosetLeader F r (τ a) | a ≠ 0}` span the zero-sum
hyperplane `zeroSumSubmodule F r`. -/
theorem span_cosetLeader_comp_perm_eq_zeroSumSubmodule {τ : Equiv.Perm (Fin r → F)}
    (hτ : τ 0 = 0) :
    Submodule.span F (Set.range fun a : {a : Fin r → F // a ≠ 0} ↦ cosetLeader F r (τ a.1)) =
      zeroSumSubmodule F r := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun y hy ↦ ?_
  · rintro _ ⟨a, rfl⟩; exact mem_zeroSumSubmodule_iff.mpr (sum_cosetLeader F r (τ a.1))
  · classical
    rw [eq_sum_smul_cosetLeader_comp_perm_of_mem_zeroSumSubmodule hτ hy]
    exact sum_mem fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Canonical complementary submodule `W ≤ affineComp F r` satisfying
`Disjoint W (permAffineComp τ)` and `(affineComp F r ⊓ permAffineComp τ) ⊔ W = affineComp F r`. -/
noncomputable def affineCompComplement (τ : Equiv.Perm (Fin r → F)) :
    Submodule F ((Fin r → F) → F) :=
  ((Submodule.exists_isCompl
    ((affineComp F r ⊓ permAffineComp τ).comap (affineComp F r).subtype)).choose).map
    (affineComp F r).subtype

/-- `affineCompComplement τ` is a subcode of `affineComp F r`. -/
theorem affineCompComplement_le (τ : Equiv.Perm (Fin r → F)) :
    affineCompComplement τ ≤ affineComp F r :=
  Submodule.map_subtype_le _ _

/-- `affineCompComplement τ` is disjoint from `permAffineComp τ`. -/
theorem disjoint_affineCompComplement_permAffineComp (τ : Equiv.Perm (Fin r → F)) :
    Disjoint (affineCompComplement τ) (permAffineComp τ) := by
  rw [Submodule.disjoint_def]
  intro y hyW hyτ
  have hCompl := (Submodule.exists_isCompl
    ((affineComp F r ⊓ permAffineComp τ).comap (affineComp F r).subtype)).choose_spec
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hyW
  simp [Submodule.disjoint_def.mp hCompl.disjoint u ⟨u.2, hyτ⟩ hu]

/-- `affineComp F r ⊓ permAffineComp τ` and `affineCompComplement τ` span `affineComp F r`. -/
theorem inf_sup_affineCompComplement (τ : Equiv.Perm (Fin r → F)) :
    (affineComp F r ⊓ permAffineComp τ) ⊔ affineCompComplement τ = affineComp F r := by
  refine le_antisymm (sup_le inf_le_left (affineCompComplement_le τ)) fun y hy ↦ ?_
  have hCompl := (Submodule.exists_isCompl
    ((affineComp F r ⊓ permAffineComp τ).comap (affineComp F r).subtype)).choose_spec
  have htop : (⟨y, hy⟩ : affineComp F r) ∈
      ((affineComp F r ⊓ permAffineComp τ).comap (affineComp F r).subtype) ⊔
        (Submodule.exists_isCompl
          ((affineComp F r ⊓ permAffineComp τ).comap (affineComp F r).subtype)).choose := by
    rw [hCompl.sup_eq_top]; trivial
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp htop
  rw [show y = u.1 + w.1 by simpa using (congrArg Subtype.val huw).symm]
  exact Submodule.add_mem_sup hu (Submodule.mem_map_of_mem hw)

/-- Any submodule `W ≤ affineComp F r` disjoint from `permAffineComp τ` with
`(affineComp F r ⊓ permAffineComp τ) ⊔ W = affineComp F r` has dimension `distension τ`. -/
theorem finrank_eq_distension_of_complement {τ : Equiv.Perm (Fin r → F)}
    {W : Submodule F ((Fin r → F) → F)} (hW_disj : Disjoint W (permAffineComp τ))
    (hW_sup : (affineComp F r ⊓ permAffineComp τ) ⊔ W = affineComp F r) :
    Module.finrank F W = distension τ := by
  have hdisj' : Disjoint (affineComp F r ⊓ permAffineComp τ) W :=
    Disjoint.mono_left inf_le_right hW_disj.symm
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (affineComp F r ⊓ permAffineComp τ) W
  rw [hW_sup, hdisj'.eq_bot, finrank_bot, add_zero] at hsum
  rw [distension_def, hsum, Nat.add_sub_cancel_left]

/-- The canonical complement `affineCompComplement τ` has dimension `distension τ`. -/
@[simp] theorem finrank_affineCompComplement (τ : Equiv.Perm (Fin r → F)) :
    Module.finrank F (affineCompComplement τ) = distension τ :=
  finrank_eq_distension_of_complement (disjoint_affineCompComplement_permAffineComp τ)
    (inf_sup_affineCompComplement τ)

end FieldFintype

end ZeroSumAndComplement

section MollardBasisAndRank

section BasisSets

variable {F : Type*} [Field F] {r : ℕ} {ιC ιW : Type*}

/-- The coset-pair generator set
$B = \{(x_a \mid y_{\tau(a)}) : a \in F^r \setminus \{0\}\}$ for `mollardCode τ`. -/
def mollardSetB (τ : Equiv.Perm (Fin r → F))
    (rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)) :
    Set (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) :=
  {w | ∃ a : Fin r → F, a ≠ 0 ∧ w = wordConcat (rep a) (cosetLeader F r (τ a))}

theorem mollardSetB_def (τ : Equiv.Perm (Fin r → F))
    (rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)) :
    mollardSetB τ rep =
      {w | ∃ a : Fin r → F, a ≠ 0 ∧ w = wordConcat (rep a) (cosetLeader F r (τ a))} := by rfl

@[simp, grind =] theorem mem_mollardSetB_iff {τ : Equiv.Perm (Fin r → F)}
    {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    {w : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F} :
    w ∈ mollardSetB τ rep ↔
      ∃ a : Fin r → F, a ≠ 0 ∧ w = wordConcat (rep a) (cosetLeader F r (τ a)) := by rfl

/-- The left-codeword generator set $B' = \{(z_i \mid 0) : i \in \iota_C\}$. -/
def mollardSetB' (z : ιC → (Projectivization F (Fin r → F) → F)) :
    Set (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) :=
  {w | ∃ i : ιC, w = wordConcat (z i) 0}

theorem mollardSetB'_def (z : ιC → (Projectivization F (Fin r → F) → F)) :
    mollardSetB' z = {w | ∃ i : ιC, w = wordConcat (z i) 0} := by rfl

@[simp, grind =] theorem mem_mollardSetB'_iff {z : ιC → (Projectivization F (Fin r → F) → F)}
    {w : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F} :
    w ∈ mollardSetB' z ↔ ∃ i : ιC, w = wordConcat (z i) 0 := by rfl

/-- The right-complement generator set $B'' = \{(0 \mid v_j) : j \in \iota_W\}$. -/
def mollardSetB'' (v : ιW → ((Fin r → F) → F)) :
    Set (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) :=
  {w | ∃ j : ιW, w = wordConcat 0 (v j)}

theorem mollardSetB''_def (v : ιW → ((Fin r → F) → F)) :
    mollardSetB'' v = {w | ∃ j : ιW, w = wordConcat 0 (v j)} := by rfl

@[simp, grind =] theorem mem_mollardSetB''_iff {v : ιW → ((Fin r → F) → F)}
    {w : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F} :
    w ∈ mollardSetB'' v ↔ ∃ j : ιW, w = wordConcat 0 (v j) := by rfl

/-- Combined indexed basis family on `{a : Fin r → F // a ≠ 0} ⊕ ιC ⊕ ιW` parametrizing
`mollardSetB τ rep ∪ mollardSetB' z ∪ mollardSetB'' v`. -/
noncomputable def mollardBasisFamily (τ : Equiv.Perm (Fin r → F))
    (rep : (Fin r → F) → (Projectivization F (Fin r → F) → F))
    (z : ιC → (Projectivization F (Fin r → F) → F))
    (v : ιW → ((Fin r → F) → F)) :
    ({a : Fin r → F // a ≠ 0} ⊕ ιC ⊕ ιW) →
      (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F)
  | Sum.inl a => wordConcat (rep a.1) (cosetLeader F r (τ a.1))
  | Sum.inr (Sum.inl i) => wordConcat (z i) 0
  | Sum.inr (Sum.inr j) => wordConcat 0 (v j)

@[simp, grind =] theorem mollardBasisFamily_inl (τ : Equiv.Perm (Fin r → F))
    (rep : (Fin r → F) → (Projectivization F (Fin r → F) → F))
    (z : ιC → (Projectivization F (Fin r → F) → F)) (v : ιW → ((Fin r → F) → F))
    (a : {a : Fin r → F // a ≠ 0}) :
    mollardBasisFamily τ rep z v (Sum.inl a) = wordConcat (rep a.1) (cosetLeader F r (τ a.1)) := by
  rfl

@[simp, grind =] theorem mollardBasisFamily_inr_inl (τ : Equiv.Perm (Fin r → F))
    (rep : (Fin r → F) → (Projectivization F (Fin r → F) → F))
    (z : ιC → (Projectivization F (Fin r → F) → F)) (v : ιW → ((Fin r → F) → F)) (i : ιC) :
    mollardBasisFamily τ rep z v (Sum.inr (Sum.inl i)) = wordConcat (z i) 0 := by rfl

@[simp, grind =] theorem mollardBasisFamily_inr_inr (τ : Equiv.Perm (Fin r → F))
    (rep : (Fin r → F) → (Projectivization F (Fin r → F) → F))
    (z : ιC → (Projectivization F (Fin r → F) → F)) (v : ιW → ((Fin r → F) → F)) (j : ιW) :
    mollardBasisFamily τ rep z v (Sum.inr (Sum.inr j)) = wordConcat 0 (v j) := by rfl

/-- The range of `mollardBasisFamily τ rep z v` equals
`mollardSetB τ rep ∪ mollardSetB' z ∪ mollardSetB'' v`. -/
theorem range_mollardBasisFamily (τ : Equiv.Perm (Fin r → F))
    (rep : (Fin r → F) → (Projectivization F (Fin r → F) → F))
    (z : ιC → (Projectivization F (Fin r → F) → F)) (v : ιW → ((Fin r → F) → F)) :
    Set.range (mollardBasisFamily τ rep z v) =
      mollardSetB τ rep ∪ mollardSetB' z ∪ mollardSetB'' v := by
  ext w
  simp only [Set.mem_range, Set.mem_union, mem_mollardSetB_iff, mem_mollardSetB'_iff,
    mem_mollardSetB''_iff]
  exact ⟨by rintro ⟨a | i | j, rfl⟩; exacts [Or.inl (Or.inl ⟨a.1, a.2, rfl⟩),
      Or.inl (Or.inr ⟨i, rfl⟩), Or.inr ⟨j, rfl⟩],
    by rintro ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩); exacts [⟨Sum.inl ⟨a, ha⟩, rfl⟩,
      ⟨Sum.inr (Sum.inl i), rfl⟩, ⟨Sum.inr (Sum.inr j), rfl⟩]⟩

end BasisSets

private lemma funLeft_inl_wordConcat {R ι κ α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
    (x : ι → α) (y : κ → α) : LinearMap.funLeft R α Sum.inl (wordConcat x y) = x := by
  ext i; simp

private lemma funLeft_inr_wordConcat {R ι κ α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
    (x : ι → α) (y : κ → α) : LinearMap.funLeft R α Sum.inr (wordConcat x y) = y := by
  ext j; simp

private lemma wordConcat_left_mem_span_mollardSetB' {F : Type*} [Field F] [Finite F] {r : ℕ}
    {ιC : Type*} (bC : Module.Basis ιC F (hammingComp F r))
    {c : Projectivization F (Fin r → F) → F} (hc : c ∈ hammingComp F r) :
    wordConcat c 0 ∈
      Submodule.span F (mollardSetB' fun i ↦ (bC i : Projectivization F (Fin r → F) → F)) := by
  have : Finite ιC := Module.Finite.finite_basis bC
  let _ : Fintype ιC := Fintype.ofFinite ιC
  have hc_eq : c = ∑ i : ιC, bC.repr ⟨c, hc⟩ i • (bC i : Projectivization F (Fin r → F) → F) := by
    have h := (congrArg (hammingComp F r).subtype (bC.sum_repr ⟨c, hc⟩)).symm
    rw [map_sum] at h; simpa only [map_smul, Submodule.coe_subtype] using h
  have hconcat : wordConcat c (0 : (Fin r → F) → F) =
      ∑ i : ιC, bC.repr ⟨c, hc⟩ i •
        wordConcat (bC i : Projectivization F (Fin r → F) → F) 0 := by
    conv_lhs => rw [hc_eq]
    ext (_ | _) <;> simp [Finset.sum_apply]
  rw [hconcat]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma wordConcat_right_mem_span_mollardSetB'' {F : Type*} [Field F] [Finite F] {r : ℕ}
    {ιW : Type*} {W : Submodule F ((Fin r → F) → F)} (bW : Module.Basis ιW F W)
    {w : (Fin r → F) → F} (hw : w ∈ W) :
    wordConcat (0 : Projectivization F (Fin r → F) → F) w ∈
      Submodule.span F (mollardSetB'' fun j ↦ (bW j : (Fin r → F) → F)) := by
  have : Finite ιW := Module.Finite.finite_basis bW
  let _ : Fintype ιW := Fintype.ofFinite ιW
  have hw_eq : w = ∑ j : ιW, bW.repr ⟨w, hw⟩ j • (bW j : (Fin r → F) → F) := by
    have h := (congrArg W.subtype (bW.sum_repr ⟨w, hw⟩)).symm
    rw [map_sum] at h; simpa only [map_smul, Submodule.coe_subtype] using h
  have hconcat : wordConcat (0 : Projectivization F (Fin r → F) → F) w =
      ∑ j : ιW, bW.repr ⟨w, hw⟩ j • wordConcat 0 (bW j : (Fin r → F) → F) := by
    conv_lhs => rw [hw_eq]
    ext (_ | _) <;> simp [Finset.sum_apply]
  rw [hconcat]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Arithmetic summation identity
$(q^r - 1) + (\frac{q^r - 1}{q - 1} - r) + l = \frac{q^{r + 1} - 1}{q - 1} - r - 1 + l$
for `2 ≤ q`. -/
theorem mollardBasisCard_add_eq {q : ℕ} (hq : 2 ≤ q) (r l : ℕ) :
    (q ^ r - 1) + ((q ^ r - 1) / (q - 1) - r) + l =
      (q ^ (r + 1) - 1) / (q - 1) - r - 1 + l := by
  have h1 : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
  have h2 : r ≤ (q ^ r - 1) / (q - 1) := le_geomLength hq r
  have h3 := geomLength_add_pow hq r
  omega

section FieldFintype

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

private lemma card_subtype_ne_zero [DecidableEq (Fin r → F)] :
    Fintype.card {a : Fin r → F // a ≠ 0} = Fintype.card F ^ r - 1 := by
  rw [Fintype.card_of_subtype (Finset.univ.erase (0 : Fin r → F)) (fun a ↦ by simp),
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- Given coset representatives `rep a ∈ hammingCoset F r a`, a basis `bC` of `hammingComp F r`,
and a basis `bW` of any submodule `W` disjoint from `permAffineComp τ`, the combined family
`mollardBasisFamily` is linearly independent over `F` when `τ 0 = 0`. -/
theorem linearIndependent_mollardBasisFamily {ιC ιW : Type*} {τ : Equiv.Perm (Fin r → F)}
    (hτ : τ 0 = 0) {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a)
    (bC : Module.Basis ιC F (hammingComp F r)) {W : Submodule F ((Fin r → F) → F)}
    (hW_disj : Disjoint W (permAffineComp τ)) (bW : Module.Basis ιW F W) :
    LinearIndependent F (mollardBasisFamily τ rep
      (fun i ↦ (bC i : Projectivization F (Fin r → F) → F))
      (fun j ↦ (bW j : (Fin r → F) → F))) := by
  set f := mollardBasisFamily τ rep
    (fun i ↦ (bC i : Projectivization F (Fin r → F) → F))
    (fun j ↦ (bW j : (Fin r → F) → F))
  let pL : (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) →ₗ[F]
      (Projectivization F (Fin r → F) → F) := LinearMap.funLeft F F Sum.inl
  let pR : (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) →ₗ[F]
      ((Fin r → F) → F) := LinearMap.funLeft F F Sum.inr
  have hli_B : LinearIndependent F (f ∘ Sum.inl) := by
    have hcomp : pR ∘ (f ∘ Sum.inl) = fun a ↦ cosetLeader F r (τ a.1) :=
      funext fun a ↦ funLeft_inr_wordConcat _ _
    exact LinearIndependent.of_comp pR (hcomp.symm ▸ linearIndependent_cosetLeader_comp_perm hτ)
  have hli_B' : LinearIndependent F ((f ∘ Sum.inr) ∘ Sum.inl) := by
    have hcomp : pL ∘ ((f ∘ Sum.inr) ∘ Sum.inl) = (hammingComp F r).subtype ∘ bC :=
      funext fun i ↦ funLeft_inl_wordConcat _ _
    exact LinearIndependent.of_comp pL (hcomp.symm ▸
      bC.linearIndependent.map' (hammingComp F r).subtype (hammingComp F r).ker_subtype)
  have hli_B'' : LinearIndependent F ((f ∘ Sum.inr) ∘ Sum.inr) := by
    have hcomp : pR ∘ ((f ∘ Sum.inr) ∘ Sum.inr) = W.subtype ∘ bW :=
      funext fun j ↦ funLeft_inr_wordConcat _ _
    exact LinearIndependent.of_comp pR
      (hcomp.symm ▸ bW.linearIndependent.map' W.subtype W.ker_subtype)
  have hdisj_CW : Disjoint
      (Submodule.span F (Set.range ((f ∘ Sum.inr) ∘ Sum.inl)))
      (Submodule.span F (Set.range ((f ∘ Sum.inr) ∘ Sum.inr))) := by
    have hkerR : Submodule.span F (Set.range ((f ∘ Sum.inr) ∘ Sum.inl)) ≤ LinearMap.ker pR := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact funLeft_inr_wordConcat _ _
    have hkerL : Submodule.span F (Set.range ((f ∘ Sum.inr) ∘ Sum.inr)) ≤ LinearMap.ker pL := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact funLeft_inl_wordConcat _ _
    rw [Submodule.disjoint_def]; intro w hw₁ hw₂
    ext (p | x); exacts [congrFun (hkerL hw₂) p, congrFun (hkerR hw₁) x]
  have hspan_CW : Submodule.span F (Set.range (f ∘ Sum.inr)) ≤
      (hammingComp F r).comap pL ⊓ W.comap pR := by
    rw [Submodule.span_le]; rintro _ ⟨i | j, rfl⟩
    · exact ⟨by simp [pL, f, funLeft_inl_wordConcat], by simp [pR, f, funLeft_inr_wordConcat]⟩
    · exact ⟨by simp [pL, f, funLeft_inl_wordConcat], by simp [pR, f, funLeft_inr_wordConcat]⟩
  have hdisj_B : Disjoint
      (Submodule.span F (Set.range (f ∘ Sum.inl)))
      (Submodule.span F (Set.range (f ∘ Sum.inr))) := by
    rw [Submodule.disjoint_def]; intro w hwB hwCW
    obtain ⟨hwL, hwR⟩ := hspan_CW hwCW
    classical
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hwB
    have hpL_eq : pL (∑ a : {a : Fin r → F // a ≠ 0}, α a • (f ∘ Sum.inl) a) =
        ∑ a : {a : Fin r → F // a ≠ 0}, α a • rep a.1 := by
      ext p; simp [pL, f, Finset.sum_apply]
    have hpR_eq : pR (∑ a : {a : Fin r → F // a ≠ 0}, α a • (f ∘ Sum.inl) a) =
        ∑ a : {a : Fin r → F // a ≠ 0}, α a • cosetLeader F r (τ a.1) := by
      ext x; simp [pR, f, Finset.sum_apply]
    change pL _ ∈ hammingComp F r at hwL; change pR _ ∈ W at hwR
    rw [hpL_eq, sum_subtype_ne_zero_smul α rep] at hwL; rw [hpR_eq] at hwR
    have hy_mem :
        (∑ a : {a : Fin r → F // a ≠ 0}, α a • cosetLeader F r (τ a.1)) ∈ permAffineComp τ := by
      rw [sum_subtype_ne_zero_smul α (fun b ↦ cosetLeader F r (τ b))]
      exact (sum_smul_cosetRep_mem_hammingComp_iff hτ hrep _).mp hwL
    have hy_zero : ∑ a : {a : Fin r → F // a ≠ 0}, α a • cosetLeader F r (τ a.1) = 0 :=
      Submodule.disjoint_def.mp hW_disj _ hwR hy_mem
    have hα : ∀ a : {a : Fin r → F // a ≠ 0}, α a = 0 := fun b ↦ by
      have hb := congrFun hy_zero (τ b.1)
      rw [sum_finset_smul_cosetLeader_comp_perm_apply_ne_zero hτ α (Finset.mem_univ b),
        Pi.zero_apply, neg_eq_zero] at hb
      exact hb
    simp [hα]
  exact linearIndependent_sum.mpr ⟨hli_B, linearIndependent_sum.mpr ⟨hli_B', hli_B'', hdisj_CW⟩,
    hdisj_B⟩

/-- The union `B ∪ B' ∪ B''` is linearly independent over `F` when `τ 0 = 0`. -/
theorem linearIndepOn_mollardBasisUnion {ιC ιW : Type*} {τ : Equiv.Perm (Fin r → F)}
    (hτ : τ 0 = 0) {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a)
    (bC : Module.Basis ιC F (hammingComp F r)) {W : Submodule F ((Fin r → F) → F)}
    (hW_disj : Disjoint W (permAffineComp τ)) (bW : Module.Basis ιW F W) :
    LinearIndepOn F id
      (mollardSetB τ rep ∪
        mollardSetB' (fun i ↦ (bC i : Projectivization F (Fin r → F) → F)) ∪
        mollardSetB'' (fun j ↦ (bW j : (Fin r → F) → F))) := by
  rw [← range_mollardBasisFamily]
  exact (linearIndependent_mollardBasisFamily hτ hrep bC hW_disj bW).linearIndepOn_id

/-- Exact cardinality formula for `B ∪ B' ∪ B''`:
$|B \cup B' \cup B''| = \frac{q^{r + 1} - 1}{q - 1} - r - 1 + \mathrm{distension}(\tau)$. -/
theorem ncard_mollardBasisUnion {ιC ιW : Type*} {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0)
    {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a)
    (bC : Module.Basis ιC F (hammingComp F r)) {W : Submodule F ((Fin r → F) → F)}
    (hW_disj : Disjoint W (permAffineComp τ))
    (hW_sup : (affineComp F r ⊓ permAffineComp τ) ⊔ W = affineComp F r)
    (bW : Module.Basis ιW F W) :
    (mollardSetB τ rep ∪
      mollardSetB' (fun i ↦ (bC i : Projectivization F (Fin r → F) → F)) ∪
      mollardSetB'' (fun j ↦ (bW j : (Fin r → F) → F))).ncard =
        (Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1) - r - 1 + distension τ := by
  have : Finite ιC := Module.Finite.finite_basis bC
  have : Finite ιW := Module.Finite.finite_basis bW
  classical
  have hinj := (linearIndependent_mollardBasisFamily hτ hrep bC hW_disj bW).injective
  rw [← range_mollardBasisFamily, Set.ncard_range_of_injective hinj, Nat.card_sum, Nat.card_sum,
    Nat.card_eq_fintype_card, card_subtype_ne_zero, ← Module.finrank_eq_nat_card_basis bC,
    finrank_hammingComp, ← Module.finrank_eq_nat_card_basis bW,
    finrank_eq_distension_of_complement hW_disj hW_sup, ← add_assoc,
    mollardBasisCard_add_eq Fintype.one_lt_card]

/-- Every vector in `B ∪ B' ∪ B''` belongs to `mollardCode τ` when `τ 0 = 0` and
`W ≤ affineComp F r`. -/
theorem mollardBasisUnion_subset_mollardCode {ιC ιW : Type*} {τ : Equiv.Perm (Fin r → F)}
    (hτ : τ 0 = 0) {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a)
    (bC : Module.Basis ιC F (hammingComp F r)) {W : Submodule F ((Fin r → F) → F)}
    (hW_le : W ≤ affineComp F r) (bW : Module.Basis ιW F W) :
    mollardSetB τ rep ∪
      mollardSetB' (fun i ↦ (bC i : Projectivization F (Fin r → F) → F)) ∪
      mollardSetB'' (fun j ↦ (bW j : (Fin r → F) → F)) ⊆ mollardCode τ := by
  rintro w ((⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩)
  · rw [wordConcat_mem_mollardCode_iff, mem_hammingCoset_iff.mp (hrep a)]
    exact cosetLeader_mem_affineCoset F r (τ a)
  · have hmem : (bC i : Projectivization F (Fin r → F) → F) ∈
        (hammingParityCheck F r).checkedBy :=
      (checkedBy_hammingParityCheck F r).symm ▸ (bC i).2
    rw [wordConcat_mem_mollardCode_iff, Matrix.mem_checkedBy_iff.mp hmem, hτ, affineCoset_zero]
    exact (affineComp F r).zero_mem
  · rw [wordConcat_mem_mollardCode_iff, Matrix.mulVec_zero, hτ, affineCoset_zero]
    exact hW_le (bW j).2

/-- Every codeword of `mollardCode τ` lies in the `F`-linear span of `B ∪ B' ∪ B''` when
`τ 0 = 0` and `(affineComp F r ⊓ permAffineComp τ) ⊔ W = affineComp F r`. -/
theorem mollardCode_subset_span_mollardBasisUnion {ιC ιW : Type*} {τ : Equiv.Perm (Fin r → F)}
    (hτ : τ 0 = 0) {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a)
    (bC : Module.Basis ιC F (hammingComp F r)) {W : Submodule F ((Fin r → F) → F)}
    (hW_sup : (affineComp F r ⊓ permAffineComp τ) ⊔ W = affineComp F r)
    (bW : Module.Basis ιW F W) :
    mollardCode τ ⊆
      (Submodule.span F
        (mollardSetB τ rep ∪
          mollardSetB' (fun i ↦ (bC i : Projectivization F (Fin r → F) → F)) ∪
          mollardSetB'' (fun j ↦ (bW j : (Fin r → F) → F))) : Set _) := by
  classical
  set U := mollardSetB τ rep ∪
    mollardSetB' (fun i ↦ (bC i : Projectivization F (Fin r → F) → F)) ∪
    mollardSetB'' (fun j ↦ (bW j : (Fin r → F) → F))
  have hB_le : Submodule.span F (mollardSetB τ rep) ≤ Submodule.span F U :=
    Submodule.span_mono (Set.subset_union_left.trans Set.subset_union_left)
  have hB'_le : Submodule.span F
      (mollardSetB' fun i ↦ (bC i : Projectivization F (Fin r → F) → F)) ≤ Submodule.span F U :=
    Submodule.span_mono (Set.subset_union_right.trans Set.subset_union_left)
  have hB''_le : Submodule.span F
      (mollardSetB'' fun j ↦ (bW j : (Fin r → F) → F)) ≤ Submodule.span F U :=
    Submodule.span_mono Set.subset_union_right
  have h0_inf : ∀ u ∈ affineComp F r ⊓ permAffineComp τ,
      wordConcat (0 : Projectivization F (Fin r → F) → F) u ∈ Submodule.span F U := by
    intro u ⟨huD, huτ⟩
    let α : {a : Fin r → F // a ≠ 0} → F := fun a ↦ -u (τ a.1)
    have hu_sum : u = ∑ a : {a : Fin r → F // a ≠ 0}, α a • cosetLeader F r (τ a.1) :=
      eq_sum_smul_cosetLeader_comp_perm_of_mem_zeroSumSubmodule hτ
        (affineComp_le_zeroSumSubmodule huD)
    let x₀ : Projectivization F (Fin r → F) → F := ∑ a : {a : Fin r → F // a ≠ 0}, α a • rep a.1
    have hwB : wordConcat x₀ u ∈ Submodule.span F U := by
      have hconcat : wordConcat x₀ u =
          ∑ a : {a : Fin r → F // a ≠ 0}, α a •
            wordConcat (rep a.1) (cosetLeader F r (τ a.1)) := by
        rw [hu_sum]; ext (_ | _) <;> simp [x₀, Finset.sum_apply]
      rw [hconcat]
      exact hB_le (sum_mem fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.1, a.2, rfl⟩))
    have hx₀ : x₀ ∈ hammingComp F r := by
      have huτ' : (∑ a : {a : Fin r → F // a ≠ 0}, α a • cosetLeader F r (τ a.1)) ∈
          permAffineComp τ := hu_sum ▸ huτ
      rw [sum_subtype_ne_zero_smul α (fun b ↦ cosetLeader F r (τ b))] at huτ'
      change (∑ a : {a : Fin r → F // a ≠ 0}, α a • rep a.1) ∈ hammingComp F r
      rw [sum_subtype_ne_zero_smul α rep]
      exact (sum_smul_cosetRep_mem_hammingComp_iff hτ hrep _).mpr huτ'
    rw [show wordConcat (0 : Projectivization F (Fin r → F) → F) u =
        wordConcat x₀ u - wordConcat x₀ 0 by rw [← wordConcat_sub, sub_self, sub_zero]]
    exact (Submodule.span F U).sub_mem hwB (hB'_le (wordConcat_left_mem_span_mollardSetB' bC hx₀))
  have hCD : ∀ {c : Projectivization F (Fin r → F) → F} {d : (Fin r → F) → F},
      c ∈ hammingComp F r → d ∈ affineComp F r → wordConcat c d ∈ Submodule.span F U := by
    intro c d hc hd; rw [← hW_sup] at hd
    obtain ⟨u, hu, w', hw', rfl⟩ := Submodule.mem_sup.mp hd
    rw [show wordConcat c (u + w') = wordConcat c 0 + (wordConcat 0 u + wordConcat 0 w') by
      rw [← wordConcat_add, ← wordConcat_add, zero_add, add_zero, zero_add]]
    exact add_mem (hB'_le (wordConcat_left_mem_span_mollardSetB' bC hc))
      (add_mem (h0_inf u hu) (hB''_le (wordConcat_right_mem_span_mollardSetB'' bW hw')))
  intro w hw
  obtain ⟨a, ha⟩ := mem_mollardCode_iff.mp hw
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_codeConcat_iff.mp ha
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [hammingCoset_zero] at hx; rw [hτ, affineCoset_zero] at hy
    exact hCD hx hy
  · rw [show wordConcat x y = wordConcat (rep a) (cosetLeader F r (τ a)) +
        wordConcat (x - rep a) (y - cosetLeader F r (τ a)) by
      rw [← wordConcat_add, add_sub_cancel, add_sub_cancel]]
    exact add_mem (hB_le (Submodule.subset_span ⟨a, ha0, rfl⟩))
      (hCD (sub_mem_hammingComp_of_mem_hammingCoset hx (hrep a))
        (sub_mem_affineComp_of_mem_affineCoset hy (cosetLeader_mem_affineCoset F r (τ a))))

/-- The `F`-linear span of `B ∪ B' ∪ B''` equals `codeSpan F (mollardCode τ)`. -/
theorem span_mollardBasisUnion_eq_codeSpan {ιC ιW : Type*} {τ : Equiv.Perm (Fin r → F)}
    (hτ : τ 0 = 0) {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a)
    (bC : Module.Basis ιC F (hammingComp F r)) {W : Submodule F ((Fin r → F) → F)}
    (hW_le : W ≤ affineComp F r)
    (hW_sup : (affineComp F r ⊓ permAffineComp τ) ⊔ W = affineComp F r)
    (bW : Module.Basis ιW F W) :
    Submodule.span F
      (mollardSetB τ rep ∪
        mollardSetB' (fun i ↦ (bC i : Projectivization F (Fin r → F) → F)) ∪
        mollardSetB'' (fun j ↦ (bW j : (Fin r → F) → F))) =
      codeSpan F (mollardCode τ) := by
  rw [codeSpan_def]
  exact le_antisymm
    (Submodule.span_mono (mollardBasisUnion_subset_mollardCode hτ hrep bC hW_le bW))
    (Submodule.span_le.mpr (mollardCode_subset_span_mollardBasisUnion hτ hrep bC hW_sup bW))

/-- Explicit `Module.Basis` of `codeSpan F (mollardCode τ)` indexed by
`{a : Fin r → F // a ≠ 0} ⊕ ιC ⊕ ιW` constructed from `B ∪ B' ∪ B''`. -/
noncomputable def mollardCodeBasis {ιC ιW : Type*} {τ : Equiv.Perm (Fin r → F)}
    (hτ : τ 0 = 0) {rep : (Fin r → F) → (Projectivization F (Fin r → F) → F)}
    (hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a)
    (bC : Module.Basis ιC F (hammingComp F r)) {W : Submodule F ((Fin r → F) → F)}
    (hW_le : W ≤ affineComp F r) (hW_disj : Disjoint W (permAffineComp τ))
    (hW_sup : (affineComp F r ⊓ permAffineComp τ) ⊔ W = affineComp F r)
    (bW : Module.Basis ιW F W) :
    Module.Basis ({a : Fin r → F // a ≠ 0} ⊕ ιC ⊕ ιW) F (codeSpan F (mollardCode τ)) :=
  (Module.Basis.span (linearIndependent_mollardBasisFamily hτ hrep bC hW_disj bW)).map
    (LinearEquiv.ofEq _ _
      ((range_mollardBasisFamily τ rep _ _).symm ▸
        span_mollardBasisUnion_eq_codeSpan hτ hrep bC hW_le hW_sup bW))

/-- For every permutation `τ : Equiv.Perm (Fin r → F)` fixing `0`, the rank of `mollardCode τ`
equals $\frac{q^{r + 1} - 1}{q - 1} - r - 1 + \mathrm{distension}(\tau)$. -/
theorem codeRank_mollardCode {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0) :
    codeRank F (mollardCode τ) =
      (Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1) - r - 1 + distension τ := by
  let rep : (Fin r → F) → (Projectivization F (Fin r → F) → F) :=
    fun a ↦ (hammingCoset_nonempty F r a).choose
  have hrep : ∀ a : Fin r → F, rep a ∈ hammingCoset F r a :=
    fun a ↦ (hammingCoset_nonempty F r a).choose_spec
  let B := mollardCodeBasis hτ hrep (Module.finBasis F (hammingComp F r))
    (affineCompComplement_le τ) (disjoint_affineCompComplement_permAffineComp τ)
    (inf_sup_affineCompComplement τ) (Module.finBasis F (affineCompComplement τ))
  classical
  rw [codeRank_def, ← codeSpan_def, Module.finrank_eq_card_basis B, Fintype.card_sum,
    Fintype.card_sum, card_subtype_ne_zero, Fintype.card_fin, Fintype.card_fin,
    finrank_hammingComp, finrank_affineCompComplement, ← add_assoc,
    mollardBasisCard_add_eq Fintype.one_lt_card]

/-- Standard `Fin`-coordinate specialization of `codeRank_mollardCode`: for `τ 0 = 0`,
`codeRank F (mollardFinCode τ) = (|F| ^ (r + 1) - 1) / (|F| - 1) - r - 1 + distension τ`. -/
theorem codeRank_mollardFinCode {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0) :
    codeRank F (mollardFinCode τ) =
      (Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1) - r - 1 + distension τ := by
  rw [codeRank_mollardFinCode_eq, codeRank_mollardCode hτ]

end FieldFintype

end MollardBasisAndRank

/-! ### 3. Vector splitting and permutation iteration `τ₁ | τ₂` (`iterPerm`) -/

section IterPerm

/-- Equivalence splitting `Fin (r₁ + r₂) → F` into left `Fin r₁ → F` and right `Fin r₂ → F`
blocks, with inverse `(a, b) ↦ Fin.append a b`. -/
def vecSplitEquiv (F : Type*) (r₁ r₂ : ℕ) :
    (Fin (r₁ + r₂) → F) ≃ ((Fin r₁ → F) × (Fin r₂ → F)) where
  toFun v := (fun i ↦ v (Fin.castAdd r₂ i), fun j ↦ v (Fin.natAdd r₁ j))
  invFun p := Fin.append p.1 p.2
  left_inv v := funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
  right_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

@[simp, grind =] theorem vecSplitEquiv_apply_fst (F : Type*) (r₁ r₂ : ℕ)
    (v : Fin (r₁ + r₂) → F) (i : Fin r₁) :
    (vecSplitEquiv F r₁ r₂ v).1 i = v (Fin.castAdd r₂ i) := by rfl

@[simp, grind =] theorem vecSplitEquiv_apply_snd (F : Type*) (r₁ r₂ : ℕ)
    (v : Fin (r₁ + r₂) → F) (j : Fin r₂) :
    (vecSplitEquiv F r₁ r₂ v).2 j = v (Fin.natAdd r₁ j) := by rfl

@[simp, grind =] theorem vecSplitEquiv_symm_apply (F : Type*) (r₁ r₂ : ℕ)
    (a : Fin r₁ → F) (b : Fin r₂ → F) :
    (vecSplitEquiv F r₁ r₂).symm (a, b) = Fin.append a b := by rfl

/-- Applying `vecSplitEquiv` to `Fin.append a b` recovers `(a, b)`. -/
theorem vecSplitEquiv_append (F : Type*) (r₁ r₂ : ℕ) (a : Fin r₁ → F) (b : Fin r₂ → F) :
    vecSplitEquiv F r₁ r₂ (Fin.append a b) = (a, b) :=
  (vecSplitEquiv F r₁ r₂).apply_symm_apply (a, b)

/-- `F`-linear equivalence splitting `Fin (r₁ + r₂) → F` into `(Fin r₁ → F) × (Fin r₂ → F)`. -/
def vecSplitLinearEquiv (F : Type*) [Semiring F] (r₁ r₂ : ℕ) :
    (Fin (r₁ + r₂) → F) ≃ₗ[F] ((Fin r₁ → F) × (Fin r₂ → F)) where
  toEquiv := vecSplitEquiv F r₁ r₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem vecSplitLinearEquiv_toEquiv (F : Type*) [Semiring F] (r₁ r₂ : ℕ) :
    (vecSplitLinearEquiv F r₁ r₂).toEquiv = vecSplitEquiv F r₁ r₂ := by rfl

@[simp] theorem vecSplitLinearEquiv_symm_apply (F : Type*) [Semiring F] (r₁ r₂ : ℕ)
    (a : Fin r₁ → F) (b : Fin r₂ → F) :
    (vecSplitLinearEquiv F r₁ r₂).symm (a, b) = Fin.append a b := by rfl

/-- Appending two zero tuples produces the zero tuple on `Fin (r₁ + r₂)`. -/
@[simp] theorem append_zero_zero {F : Type*} [Zero F] (r₁ r₂ : ℕ) :
    Fin.append (0 : Fin r₁ → F) (0 : Fin r₂ → F) = 0 :=
  funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Iteration $\tau_1 \mid \tau_2$ of permutations `τ₁ : Equiv.Perm (Fin r₁ → F)` and
`τ₂ : Equiv.Perm (Fin r₂ → F)`, acting blockwise via
$(\tau_1 \mid \tau_2)\binom{a}{b} = \binom{\tau_1(a)}{\tau_2(b)}$. -/
def iterPerm {F : Type*} {r₁ r₂ : ℕ} (τ₁ : Equiv.Perm (Fin r₁ → F))
    (τ₂ : Equiv.Perm (Fin r₂ → F)) : Equiv.Perm (Fin (r₁ + r₂) → F) :=
  (vecSplitEquiv F r₁ r₂).trans ((Equiv.prodCongr τ₁ τ₂).trans (vecSplitEquiv F r₁ r₂).symm)

theorem iterPerm_def {F : Type*} {r₁ r₂ : ℕ} (τ₁ : Equiv.Perm (Fin r₁ → F))
    (τ₂ : Equiv.Perm (Fin r₂ → F)) :
    iterPerm τ₁ τ₂ = (vecSplitEquiv F r₁ r₂).trans
      ((Equiv.prodCongr τ₁ τ₂).trans (vecSplitEquiv F r₁ r₂).symm) := by rfl

/-- Block evaluation $(\tau_1 \mid \tau_2)\binom{a}{b} = \binom{\tau_1(a)}{\tau_2(b)}$ on
concatenated vectors `Fin.append a b`. -/
@[simp, grind =] theorem iterPerm_append {F : Type*} {r₁ r₂ : ℕ}
    (τ₁ : Equiv.Perm (Fin r₁ → F)) (τ₂ : Equiv.Perm (Fin r₂ → F))
    (a : Fin r₁ → F) (b : Fin r₂ → F) :
    iterPerm τ₁ τ₂ (Fin.append a b) = Fin.append (τ₁ a) (τ₂ b) := by
  simp [iterPerm_def, vecSplitEquiv_append]

/-- Left-block projection of `iterPerm τ₁ τ₂ v` at `Fin.castAdd r₂ i`. -/
theorem iterPerm_castAdd {F : Type*} {r₁ r₂ : ℕ} (τ₁ : Equiv.Perm (Fin r₁ → F))
    (τ₂ : Equiv.Perm (Fin r₂ → F)) (v : Fin (r₁ + r₂) → F) (i : Fin r₁) :
    iterPerm τ₁ τ₂ v (Fin.castAdd r₂ i) = τ₁ (fun i' ↦ v (Fin.castAdd r₂ i')) i := by
  change Fin.append (τ₁ _) (τ₂ _) (Fin.castAdd r₂ i) = _; simp

/-- Right-block projection of `iterPerm τ₁ τ₂ v` at `Fin.natAdd r₁ j`. -/
theorem iterPerm_natAdd {F : Type*} {r₁ r₂ : ℕ} (τ₁ : Equiv.Perm (Fin r₁ → F))
    (τ₂ : Equiv.Perm (Fin r₂ → F)) (v : Fin (r₁ + r₂) → F) (j : Fin r₂) :
    iterPerm τ₁ τ₂ v (Fin.natAdd r₁ j) = τ₂ (fun j' ↦ v (Fin.natAdd r₁ j')) j := by
  change Fin.append (τ₁ _) (τ₂ _) (Fin.natAdd r₁ j) = _; simp

/-- Inverse of `iterPerm τ₁ τ₂` equals `iterPerm τ₁.symm τ₂.symm`. -/
@[simp] theorem iterPerm_symm {F : Type*} {r₁ r₂ : ℕ}
    (τ₁ : Equiv.Perm (Fin r₁ → F)) (τ₂ : Equiv.Perm (Fin r₂ → F)) :
    (iterPerm τ₁ τ₂).symm = iterPerm τ₁.symm τ₂.symm := by
  refine Equiv.ext fun v ↦ ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (vecSplitEquiv F r₁ r₂).symm.surjective v
  rw [vecSplitEquiv_symm_apply, Equiv.symm_apply_eq, iterPerm_append, iterPerm_append,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- If `τ₁ 0 = 0` and `τ₂ 0 = 0`, then `iterPerm τ₁ τ₂ 0 = 0`. -/
@[simp] theorem iterPerm_zero {F : Type*} [Zero F] {r₁ r₂ : ℕ}
    {τ₁ : Equiv.Perm (Fin r₁ → F)} {τ₂ : Equiv.Perm (Fin r₂ → F)}
    (hτ₁ : τ₁ 0 = 0) (hτ₂ : τ₂ 0 = 0) :
    iterPerm τ₁ τ₂ 0 = 0 := by
  rw [← append_zero_zero r₁ r₂, iterPerm_append, hτ₁, hτ₂, append_zero_zero]

/-- Iterating identity permutations yields the identity permutation on `Fin (r₁ + r₂) → F`. -/
@[simp] theorem iterPerm_refl_refl (F : Type*) (r₁ r₂ : ℕ) :
    iterPerm (Equiv.refl (Fin r₁ → F)) (Equiv.refl (Fin r₂ → F)) =
      Equiv.refl (Fin (r₁ + r₂) → F) := by
  ext v i; obtain ⟨⟨a, b⟩, rfl⟩ := (vecSplitEquiv F r₁ r₂).symm.surjective v; simp

/-- `iterPerm` commutes with permutation composition. -/
theorem iterPerm_trans {F : Type*} {r₁ r₂ : ℕ}
    (τ₁ σ₁ : Equiv.Perm (Fin r₁ → F)) (τ₂ σ₂ : Equiv.Perm (Fin r₂ → F)) :
    (iterPerm τ₁ τ₂).trans (iterPerm σ₁ σ₂) = iterPerm (τ₁.trans σ₁) (τ₂.trans σ₂) := by
  ext v i; obtain ⟨⟨a, b⟩, rfl⟩ := (vecSplitEquiv F r₁ r₂).symm.surjective v; simp

end IterPerm

/-! ### 4. Intrinsic dual characterization and additivity of distension -/

section DistensionAdditivity

/-- Linear embedding sending each linear functional `φ : Module.Dual F (Fin r → F)` to its
evaluation function `fun x ↦ φ x` in `(Fin r → F) → F`. -/
def linearEvalMap (F : Type*) [CommSemiring F] (r : ℕ) :
    Module.Dual F (Fin r → F) →ₗ[F] ((Fin r → F) → F) where
  toFun φ x := φ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem linearEvalMap_def (F : Type*) [CommSemiring F] (r : ℕ) :
    linearEvalMap F r =
      { toFun := fun φ x ↦ φ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl

@[simp, grind =] theorem linearEvalMap_apply (F : Type*) [CommSemiring F] (r : ℕ)
    (φ : Module.Dual F (Fin r → F)) (x : Fin r → F) :
    linearEvalMap F r φ x = φ x := by rfl

/-- `linearEvalMap F r` is injective over any commutative semiring `F`. -/
theorem linearEvalMap_injective (F : Type*) [CommSemiring F] (r : ℕ) :
    Function.Injective (linearEvalMap F r) :=
  fun _ _ h ↦ LinearMap.ext (congrFun h)

/-- The submodule of `(Fin r → F) → F` consisting of `F`-linear functionals on `Fin r → F`. -/
def linearEvalSubmodule (F : Type*) [CommSemiring F] (r : ℕ) :
    Submodule F ((Fin r → F) → F) :=
  LinearMap.range (linearEvalMap F r)

theorem linearEvalSubmodule_def (F : Type*) [CommSemiring F] (r : ℕ) :
    linearEvalSubmodule F r = LinearMap.range (linearEvalMap F r) := by rfl

@[simp, grind =] theorem mem_linearEvalSubmodule_iff {F : Type*} [CommSemiring F] {r : ℕ}
    {f : (Fin r → F) → F} :
    f ∈ linearEvalSubmodule F r ↔ ∃ φ : Module.Dual F (Fin r → F), ∀ x, φ x = f x := by
  rw [linearEvalSubmodule_def, LinearMap.mem_range]; exact exists_congr fun _ ↦ funext_iff

/-- Every coordinate projection `fun x ↦ x i` belongs to `linearEvalSubmodule F r`. -/
theorem proj_mem_linearEvalSubmodule (F : Type*) [CommSemiring F] {r : ℕ} (i : Fin r) :
    (fun x : Fin r → F ↦ x i) ∈ linearEvalSubmodule F r :=
  ⟨LinearMap.proj i, rfl⟩

/-- Every function in `linearEvalSubmodule F r` vanishes at `0 : Fin r → F`. -/
theorem apply_zero_of_mem_linearEvalSubmodule {F : Type*} [CommSemiring F] {r : ℕ}
    {f : (Fin r → F) → F} (hf : f ∈ linearEvalSubmodule F r) : f 0 = 0 := by
  obtain ⟨φ, hφ⟩ := mem_linearEvalSubmodule_iff.mp hf; rw [← hφ 0, map_zero]

/-- `linearEvalSubmodule F r` is spanned by the `r` coordinate projections `fun x ↦ x i`. -/
theorem linearEvalSubmodule_eq_span_proj (F : Type*) [CommSemiring F] (r : ℕ) :
    linearEvalSubmodule F r =
      Submodule.span F (Set.range fun (i : Fin r) (x : Fin r → F) ↦ x i) := by
  refine le_antisymm ?_
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact proj_mem_linearEvalSubmodule F i))
  rintro f ⟨φ, rfl⟩
  have hφ_eq : linearEvalMap F r φ =
      ∑ i : Fin r, φ (Pi.single i 1) • (fun x : Fin r → F ↦ x i) := by
    ext x
    have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : F) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [linearEvalMap_apply, hx, map_sum]
    simp [Finset.sum_apply, mul_comm]
  rw [hφ_eq]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Over any field `F`, `linearEvalSubmodule F r` has dimension `r`. -/
@[simp] theorem finrank_linearEvalSubmodule (F : Type*) [Field F] (r : ℕ) :
    Module.finrank F (linearEvalSubmodule F r) = r := by
  rw [linearEvalSubmodule_def,
    ← (LinearEquiv.ofInjective (linearEvalMap F r) (linearEvalMap_injective F r)).finrank_eq,
    Subspace.dual_finrank_eq, Module.finrank_fin_fun]

private def vanishAtZeroSubmodule (F : Type*) [CommSemiring F] (r : ℕ) :
    Submodule F ((Fin r → F) → F) :=
  LinearMap.ker (LinearMap.proj (0 : Fin r → F))

private lemma mem_vanishAtZeroSubmodule_iff {F : Type*} [CommSemiring F] {r : ℕ}
    {f : (Fin r → F) → F} : f ∈ vanishAtZeroSubmodule F r ↔ f 0 = 0 := Iff.rfl

private lemma linearEvalSubmodule_le_vanishAtZeroSubmodule (F : Type*) [CommSemiring F] (r : ℕ) :
    linearEvalSubmodule F r ≤ vanishAtZeroSubmodule F r :=
  fun _ hf ↦ apply_zero_of_mem_linearEvalSubmodule hf

private lemma disjoint_span_one_vanishAtZeroSubmodule (F : Type*) [Field F] (r : ℕ) :
    Disjoint (Submodule.span F {(1 : (Fin r → F) → F)}) (vanishAtZeroSubmodule F r) := by
  rw [Submodule.disjoint_def]; intro f hf1 hf0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf1
  have hc : c = 0 := by simpa [mem_vanishAtZeroSubmodule_iff] using hf0
  simp [hc]

/-- The constant-function line `Submodule.span F {1}` and `linearEvalSubmodule F r` are disjoint
over any field `F`. -/
theorem disjoint_span_one_linearEvalSubmodule (F : Type*) [Field F] (r : ℕ) :
    Disjoint (Submodule.span F {(1 : (Fin r → F) → F)}) (linearEvalSubmodule F r) :=
  Disjoint.mono_right (linearEvalSubmodule_le_vanishAtZeroSubmodule F r)
    (disjoint_span_one_vanishAtZeroSubmodule F r)

private def addSplitLinearMap (F : Type*) [Semiring F] (r₁ r₂ : ℕ) :
    (((Fin r₁ → F) → F) × ((Fin r₂ → F) → F)) →ₗ[F] ((Fin (r₁ + r₂) → F) → F) where
  toFun fg v := fg.1 (fun i ↦ v (Fin.castAdd r₂ i)) + fg.2 (fun j ↦ v (Fin.natAdd r₁ j))
  map_add' _ _ := by ext v; simp [add_add_add_comm]
  map_smul' _ _ := by ext v; simp [mul_add]

private lemma addSplitLinearMap_append {F : Type*} [Semiring F] {r₁ r₂ : ℕ}
    (f : (Fin r₁ → F) → F) (g : (Fin r₂ → F) → F) (a : Fin r₁ → F) (b : Fin r₂ → F) :
    addSplitLinearMap F r₁ r₂ (f, g) (Fin.append a b) = f a + g b := by
  simp [addSplitLinearMap]

private lemma addSplitLinearMap_eq_zero_of_vanish {F : Type*} [Semiring F] {r₁ r₂ : ℕ}
    {f : (Fin r₁ → F) → F} {g : (Fin r₂ → F) → F} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfg : addSplitLinearMap F r₁ r₂ (f, g) = 0) : f = 0 ∧ g = 0 :=
  ⟨funext fun a ↦ by simpa [addSplitLinearMap_append, hg0] using congrFun hfg (Fin.append a 0),
    funext fun b ↦ by simpa [addSplitLinearMap_append, hf0] using congrFun hfg (Fin.append 0 b)⟩

private lemma map_prod_linearEvalSubmodule_addSplit (F : Type*) [CommSemiring F] (r₁ r₂ : ℕ) :
    ((linearEvalSubmodule F r₁).prod (linearEvalSubmodule F r₂)).map (addSplitLinearMap F r₁ r₂) =
      linearEvalSubmodule F (r₁ + r₂) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨f, g⟩, ⟨⟨φ₁, rfl⟩, ⟨φ₂, rfl⟩⟩, rfl⟩
    exact ⟨φ₁.comp (LinearMap.funLeft F F (Fin.castAdd r₂)) +
      φ₂.comp (LinearMap.funLeft F F (Fin.natAdd r₁)), rfl⟩
  · rintro _ ⟨φ, rfl⟩
    let φ₁ : Module.Dual F (Fin r₁ → F) :=
      φ.comp ((vecSplitLinearEquiv F r₁ r₂).symm.toLinearMap.comp
        (LinearMap.inl F (Fin r₁ → F) (Fin r₂ → F)))
    let φ₂ : Module.Dual F (Fin r₂ → F) :=
      φ.comp ((vecSplitLinearEquiv F r₁ r₂).symm.toLinearMap.comp
        (LinearMap.inr F (Fin r₁ → F) (Fin r₂ → F)))
    refine ⟨(linearEvalMap F r₁ φ₁, linearEvalMap F r₂ φ₂), ⟨⟨φ₁, rfl⟩, ⟨φ₂, rfl⟩⟩, ?_⟩
    ext v; obtain ⟨⟨a, b⟩, rfl⟩ := (vecSplitEquiv F r₁ r₂).symm.surjective v
    rw [vecSplitEquiv_symm_apply, addSplitLinearMap_append]
    have hsplit : Fin.append a b = Fin.append a 0 + Fin.append 0 b :=
      funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
    change φ₁ a + φ₂ b = φ (Fin.append a b); rw [hsplit, map_add]; rfl

/-- The Euclidean dual of `affineComp F r` decomposes as the direct sum of `Submodule.span F {1}`
and `linearEvalSubmodule F r`. -/
theorem euclideanDual_affineComp_eq (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Submodule.euclideanDual (affineComp F r) =
      Submodule.span F {(1 : (Fin r → F) → F)} ⊔ linearEvalSubmodule F r := by
  have hgen : Submodule.euclideanDual (affineComp F r) = (affineParityCheck F r).generatedBy := by
    rw [affineComp_def, Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Submodule.euclideanDual_euclideanDual]
  rw [hgen, Matrix.generatedBy_eq_span_rows, linearEvalSubmodule_eq_span_proj,
    ← Submodule.span_union]
  congr 1; ext f
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨(_ | i), rfl⟩; exacts [Or.inl (by ext a; simp [Matrix.row]),
      Or.inr ⟨i, by ext a; simp [Matrix.row]⟩],
    by rintro (rfl | ⟨i, rfl⟩); exacts [⟨Sum.inl (), by ext a; simp [Matrix.row]⟩,
      ⟨Sum.inr i, by ext a; simp [Matrix.row]⟩]⟩

section FieldFintype

variable {F : Type*} [Field F] [Fintype F]

private lemma euclideanDual_permAffineComp_eq {r : ℕ} (τ : Equiv.Perm (Fin r → F)) :
    Submodule.euclideanDual (permAffineComp τ) =
      (Submodule.euclideanDual (affineComp F r)).map
        (LinearEquiv.funCongrLeft F F τ.symm).toLinearMap := by
  ext z
  rw [Submodule.mem_euclideanDual, Submodule.mem_map_equiv, LinearEquiv.funCongrLeft_symm,
    Equiv.symm_symm, Submodule.mem_euclideanDual]
  refine ⟨fun hz x hx ↦ ?_, fun hz y hy ↦ ?_⟩
  · have hdot : permWordEquiv F τ x ⬝ᵥ z = x ⬝ᵥ LinearEquiv.funCongrLeft F F τ z := by
      simp only [dotProduct, permWordEquiv_apply]
      exact (Equiv.sum_comp τ fun a ↦ x (τ.symm a) * z a).symm.trans
        (Finset.sum_congr rfl fun a _ ↦ by simp)
    rw [← hdot]; exact hz _ (permWordEquiv_mem_permAffineComp_iff.mpr hx)
  · have hdot : y ⬝ᵥ z = (permWordEquiv F τ).symm y ⬝ᵥ LinearEquiv.funCongrLeft F F τ z := by
      simp only [dotProduct, permWordEquiv_symm_apply]
      exact (Equiv.sum_comp τ fun a ↦ y a * z a).symm
    rw [hdot]; exact hz _ (mem_permAffineComp_iff.mp hy)

/-- Intrinsic linear-functional formula for distension when `τ 0 = 0`:
$\mathrm{distension}(\tau) = \dim_F(L + (L \circ \tau)) - r$, where
`L = linearEvalSubmodule F r`. -/
theorem distension_eq_finrank_linearEval_sup_sub {r : ℕ} {τ : Equiv.Perm (Fin r → F)}
    (hτ : τ 0 = 0) :
    distension τ =
      Module.finrank F
        ↥(linearEvalSubmodule F r ⊔
          (linearEvalSubmodule F r).map (LinearEquiv.funCongrLeft F F τ).toLinearMap) - r := by
  let Dp := Submodule.euclideanDual (affineComp F r)
  set e := LinearEquiv.funCongrLeft F F τ
  have h1 := Submodule.finrank_add_finrank_euclideanDual (affineComp F r)
  have h2 := Submodule.finrank_add_finrank_euclideanDual (affineComp F r ⊓ permAffineComp τ)
  rw [Submodule.euclideanDual_inf] at h2
  have hmono : Module.finrank F ↥(affineComp F r ⊓ permAffineComp τ) ≤
      Module.finrank F (affineComp F r) := Submodule.finrank_mono inf_le_left
  have hdist_dual : distension τ =
      Module.finrank F ↥(Dp ⊔ Submodule.euclideanDual (permAffineComp τ)) - (r + 1) := by
    have hDp := finrank_euclideanDual_affineComp F r
    dsimp only [Dp]; rw [distension_def]; omega
  have hfinrank_symm :
      Module.finrank F ↥(Dp ⊔ Submodule.euclideanDual (permAffineComp τ)) =
        Module.finrank F ↥(Dp ⊔ Dp.map e.toLinearMap) := by
    rw [euclideanDual_permAffineComp_eq, ← LinearEquiv.finrank_map_eq e]
    have hcomp : e.toLinearMap.comp (LinearEquiv.funCongrLeft F F τ.symm).toLinearMap =
        LinearMap.id := by ext f a; simp [e]
    rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, sup_comm]
  set S₁ := Submodule.span F {(1 : (Fin r → F) → F)}
  set L := linearEvalSubmodule F r ⊔ (linearEvalSubmodule F r).map e.toLinearMap
  have hS₁_map : S₁.map e.toLinearMap = S₁ := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  have hsup_eq : Dp ⊔ Dp.map e.toLinearMap = S₁ ⊔ L := by
    change Dp ⊔ Dp.map e.toLinearMap =
      S₁ ⊔ (linearEvalSubmodule F r ⊔ (linearEvalSubmodule F r).map e.toLinearMap)
    rw [show Dp = S₁ ⊔ linearEvalSubmodule F r from euclideanDual_affineComp_eq F r,
      Submodule.map_sup, hS₁_map]
    exact le_antisymm
      (sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right))
        (sup_le le_sup_left (le_sup_right.trans le_sup_right)))
      (sup_le (le_sup_left.trans le_sup_left)
        (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)))
  have hL_van : L ≤ vanishAtZeroSubmodule F r := by
    refine sup_le (linearEvalSubmodule_le_vanishAtZeroSubmodule F r) ?_
    rintro _ ⟨f, hf, rfl⟩; change f (τ 0) = 0
    rw [hτ]; exact apply_zero_of_mem_linearEvalSubmodule hf
  have hdisj : Disjoint S₁ L :=
    Disjoint.mono_right hL_van (disjoint_span_one_vanishAtZeroSubmodule F r)
  have hone_ne : (1 : (Fin r → F) → F) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hfinrank_sup : Module.finrank F ↥(S₁ ⊔ L) = 1 + Module.finrank F L := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ L
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hone_ne] at h; exact h
  rw [hdist_dual, hfinrank_symm, hsup_eq, hfinrank_sup]; omega

/-- For any permutation `τ : Equiv.Perm (Fin r → F)` fixing `0`, `distension τ ≤ r`. -/
theorem distension_le {r : ℕ} {τ : Equiv.Perm (Fin r → F)} (hτ : τ 0 = 0) :
    distension τ ≤ r := by
  rw [distension_eq_finrank_linearEval_sup_sub hτ]
  have hle := Submodule.finrank_add_le_finrank_add_finrank (linearEvalSubmodule F r)
    ((linearEvalSubmodule F r).map (LinearEquiv.funCongrLeft F F τ).toLinearMap)
  rw [LinearEquiv.finrank_map_eq, finrank_linearEvalSubmodule] at hle
  omega

/-- Conjugating `τ` by any `F`-linear equivalence `φ : (Fin r₁ → F) ≃ₗ[F] (Fin r₂ → F)` preserves
`distension`. -/
theorem distension_permCongr_linearEquiv {r₁ r₂ : ℕ} (φ : (Fin r₁ → F) ≃ₗ[F] (Fin r₂ → F))
    (τ : Equiv.Perm (Fin r₁ → F)) :
    distension (φ.toEquiv.permCongr τ) = distension τ := by
  let e := φ.toEquiv
  let Wφ : ((Fin r₁ → F) → F) ≃ₗ[F] ((Fin r₂ → F) → F) := LinearEquiv.funCongrLeft F F e.symm
  have hmapD : (affineComp F r₁).map Wφ.toLinearMap = affineComp F r₂ := by
    ext y; rw [Submodule.mem_map_equiv, mem_affineComp_iff, mem_affineComp_iff]
    have hsum1 : ∑ a : Fin r₁ → F, (Wφ.symm y) a = ∑ b : Fin r₂ → F, y b := Equiv.sum_comp e y
    have hsum2 : φ (∑ a : Fin r₁ → F, (Wφ.symm y) a • a) = ∑ b : Fin r₂ → F, y b • b := by
      rw [map_sum]; simp only [map_smul]; exact Equiv.sum_comp e (fun b ↦ y b • b)
    rw [hsum1, ← φ.map_eq_zero_iff, hsum2]
  have hmapτ : (permAffineComp τ).map Wφ.toLinearMap = permAffineComp (e.permCongr τ) := by
    rw [permAffineComp_def, permAffineComp_def, ← hmapD, ← Submodule.map_comp,
      ← Submodule.map_comp]
    congr 1; ext f b
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, permWordEquiv_apply,
      Wφ, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    congr 1; refine e.injective ?_; rw [e.apply_symm_apply, Equiv.eq_symm_apply]; simp
  have hmap_inf :
      (affineComp F r₁ ⊓ permAffineComp τ).map Wφ.toLinearMap =
        affineComp F r₂ ⊓ permAffineComp (φ.toEquiv.permCongr τ) := by
    rw [Submodule.map_inf _ Wφ.injective, hmapD, hmapτ]
  rw [distension_def, distension_def, ← hmap_inf, ← hmapD,
    LinearEquiv.finrank_map_eq Wφ, LinearEquiv.finrank_map_eq Wφ]

/-- Reindexing coordinates of `Fin r₁ → F` along `e : Fin r₁ ≃ Fin r₂` preserves `distension`. -/
theorem distension_congr {r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂) (τ : Equiv.Perm (Fin r₁ → F)) :
    distension ((Equiv.arrowCongr e (Equiv.refl F)).permCongr τ) = distension τ :=
  distension_permCongr_linearEquiv (LinearEquiv.funCongrLeft F F e.symm) τ

/-- Distension is additive under permutation iteration: if `τ₁ 0 = 0` and `τ₂ 0 = 0`, then
`distension (iterPerm τ₁ τ₂) = distension τ₁ + distension τ₂`. -/
theorem distension_iterPerm {r₁ r₂ : ℕ} {τ₁ : Equiv.Perm (Fin r₁ → F)}
    {τ₂ : Equiv.Perm (Fin r₂ → F)} (hτ₁ : τ₁ 0 = 0) (hτ₂ : τ₂ 0 = 0) :
    distension (iterPerm τ₁ τ₂) = distension τ₁ + distension τ₂ := by
  set E₁ := linearEvalSubmodule F r₁
  set E₂ := linearEvalSubmodule F r₂
  set E := linearEvalSubmodule F (r₁ + r₂)
  set e₁ := (LinearEquiv.funCongrLeft F F τ₁).toLinearMap
  set e₂ := (LinearEquiv.funCongrLeft F F τ₂).toLinearMap
  set e := (LinearEquiv.funCongrLeft F F (iterPerm τ₁ τ₂)).toLinearMap
  set L₁ := E₁ ⊔ E₁.map e₁
  set L₂ := E₂ ⊔ E₂.map e₂
  set L := E ⊔ E.map e
  set Φ := addSplitLinearMap F r₁ r₂
  have hintertwine : e.comp Φ = Φ.comp (e₁.prodMap e₂) := by
    refine LinearMap.ext fun ⟨f, g⟩ ↦ funext fun v ↦ ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := (vecSplitEquiv F r₁ r₂).symm.surjective v
    rw [vecSplitEquiv_symm_apply]
    change Φ (f, g) (iterPerm τ₁ τ₂ (Fin.append a b)) = Φ (f ∘ τ₁, g ∘ τ₂) (Fin.append a b)
    rw [iterPerm_append, addSplitLinearMap_append, addSplitLinearMap_append]; rfl
  have hprod_sup : L₁.prod L₂ = (E₁.prod E₂) ⊔ (E₁.prod E₂).map (e₁.prodMap e₂) := by
    ext ⟨f, g⟩
    simp only [L₁, L₂, Submodule.mem_prod, Submodule.mem_sup, Prod.ext_iff, Submodule.mem_map,
      LinearMap.prodMap_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨f₁, hf₁, f₂, ⟨f₂', hf₂', rfl⟩, rfl⟩, ⟨g₁, hg₁, g₂, ⟨g₂', hg₂', rfl⟩, rfl⟩⟩
      exact ⟨(f₁, g₁), ⟨hf₁, hg₁⟩, (e₁ f₂', e₂ g₂'), ⟨(f₂', g₂'), ⟨hf₂', hg₂'⟩, rfl, rfl⟩,
        rfl, rfl⟩
    · rintro ⟨⟨f₁, g₁⟩, ⟨hf₁, hg₁⟩, ⟨f₂, g₂⟩, ⟨⟨f₂', g₂'⟩, ⟨hf₂', hg₂'⟩, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨⟨f₁, hf₁, e₁ f₂', ⟨f₂', hf₂', rfl⟩, rfl⟩,
        ⟨g₁, hg₁, e₂ g₂', ⟨g₂', hg₂', rfl⟩, rfl⟩⟩
  have hmap_L : (L₁.prod L₂).map Φ = L := by
    rw [hprod_sup, Submodule.map_sup, ← Submodule.map_comp, ← hintertwine, Submodule.map_comp,
      map_prod_linearEvalSubmodule_addSplit]
  have hL₁_van : L₁ ≤ vanishAtZeroSubmodule F r₁ := by
    refine sup_le (linearEvalSubmodule_le_vanishAtZeroSubmodule F r₁) ?_
    rintro _ ⟨f, hf, rfl⟩; change f (τ₁ 0) = 0
    rw [hτ₁]; exact apply_zero_of_mem_linearEvalSubmodule hf
  have hL₂_van : L₂ ≤ vanishAtZeroSubmodule F r₂ := by
    refine sup_le (linearEvalSubmodule_le_vanishAtZeroSubmodule F r₂) ?_
    rintro _ ⟨g, hg, rfl⟩; change g (τ₂ 0) = 0
    rw [hτ₂]; exact apply_zero_of_mem_linearEvalSubmodule hg
  have hker_disj : Disjoint (L₁.prod L₂) (LinearMap.ker Φ) := by
    rw [Submodule.disjoint_def]; rintro ⟨f, g⟩ ⟨hf, hg⟩ hker
    obtain ⟨rfl, rfl⟩ := addSplitLinearMap_eq_zero_of_vanish (hL₁_van hf) (hL₂_van hg) hker; rfl
  let ψ : ↥(L₁.prod L₂) →ₗ[F] ↥L :=
    { toFun := fun x ↦ ⟨Φ x.1, by rw [← hmap_L]; exact Submodule.mem_map_of_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add Φ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul Φ c x.1) }
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · have hsub : Φ (x - y).1 = 0 := by
        rw [Submodule.coe_sub, map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
      exact sub_eq_zero.mp (Subtype.ext
        (Submodule.disjoint_def.mp hker_disj (x - y).1 (x - y).2 hsub))
    · obtain ⟨u, hu, huz⟩ := Submodule.mem_map.mp (by rw [hmap_L]; exact z.2)
      exact ⟨⟨u, hu⟩, Subtype.ext huz⟩
  have hdim_L : Module.finrank F ↥L = Module.finrank F ↥L₁ + Module.finrank F ↥L₂ := by
    rw [← (LinearEquiv.ofBijective ψ hψ_bij).finrank_eq, LinearEquiv.finrank_eq
      (Submodule.prodEquiv L₁ L₂), Module.finrank_prod]
  have hr₁_le : r₁ ≤ Module.finrank F ↥L₁ :=
    (finrank_linearEvalSubmodule F r₁).symm.trans_le (Submodule.finrank_mono le_sup_left)
  have hr₂_le : r₂ ≤ Module.finrank F ↥L₂ :=
    (finrank_linearEvalSubmodule F r₂).symm.trans_le (Submodule.finrank_mono le_sup_left)
  rw [distension_eq_finrank_linearEval_sup_sub (iterPerm_zero hτ₁ hτ₂),
    distension_eq_finrank_linearEval_sup_sub hτ₁,
    distension_eq_finrank_linearEval_sup_sub hτ₂]
  change Module.finrank F ↥L - (r₁ + r₂) =
    (Module.finrank F ↥L₁ - r₁) + (Module.finrank F ↥L₂ - r₂)
  rw [hdim_L]; omega

end FieldFintype

end DistensionAdditivity

end Papers.arxiv_2112_08659
