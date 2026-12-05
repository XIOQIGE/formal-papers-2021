module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Sidon sets for linear
   forms", arXiv:2101.01034 (v3), https://arxiv.org/abs/2101.01034 (DOI:
   https://doi.org/10.1016/j.jnt.2021.08.005). Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import PaperLib.Combinatorics.Additive.LinearFormSidon.Basic
public import PaperLib.Combinatorics.Additive.LinearFormSidon.Extension
public import Mathlib.Combinatorics.Additive.SubsetSum

/-!
# Linear Forms, Property $N$, Contractions, and Sidon Sets

This module develops the Section 1 foundations for $\varphi$-Sidon sets of linear forms
$\varphi(x_1, \dots, x_h) = \sum_{i=1}^h c_i x_i$ in Melvyn B. Nathanson, *Sidon sets for linear
forms* (`arXiv:2101.01034v3`, `main.tex`), working over the
canonical shared carriers in `PaperLib.Combinatorics.LinearFormSidon.Basic` and
`PaperLib.Combinatorics.LinearFormSidon.Extension` (`Finset.HasPropertyN`,
`Finset.linearFormEval`, `Finset.linearFormLinearMap`, `Set.linearFormImage`,
`Finset.linearFormImage`, `Finset.contractCoeff`, `Set.linearFormContractImage`,
`Set.linearFormTranslate`, `Set.IsLinearFormSidon`) and `Set.IsAddSidonOfOrder`. All
paper-specific theorems and recalls live strictly in `namespace Papers.«arxiv-2101.01034»` under
standard Lean axioms.

## Convention on `Set.IsLinearFormSidon` and `A.Nonempty`

The paper defines a $\varphi$-Sidon set to be a nonempty subset $A$ on which $\varphi$ is injective
on $A^h$, whereas the canonical library predicate `Set.IsLinearFormSidon c A` records injectivity
of `Finset.linearFormEval c` on `A^ι` without baking `A.Nonempty` into the predicate (so
`Set.IsLinearFormSidon c ∅` holds vacuously). Accordingly, the constant-one classification splits
into `isLinearFormSidon_const_one_iff_subsingleton` (without `A.Nonempty`) and
`isLinearFormSidon_const_one_iff_singleton` (with `A.Nonempty` explicitly paired).

## Main declarations

* Property $N$ characterizations and functoriality: `hasPropertyN_zero`, `hasPropertyN_one_iff`,
  `hasPropertyN_sum_ne_zero`, `hasPropertyN_apply_ne_zero`, `hasPropertyN_injective`,
  `hasPropertyN_iff_injective_sum`, `hasPropertyN_iff_card_subsetSum`, `hasPropertyN_comp_emb`,
  `hasPropertyN_smul_iff`.
* Linear-form images, contractions, scaling, and semilinear transfer: `linearFormEval_smul_left`,
  `linearFormImage_eq_sum_smul`, `linearFormContractImage_empty_set`,
  `isLinearFormSidon_singleton`, `isLinearFormSidon_contract`, `isLinearFormSidon_smul_iff`,
  `isLinearFormSidon_smul_set_iff`, `isLinearFormSidon_semilinearMap_iff`,
  `isLinearFormSidon_map_iff`, `isLinearFormSidon_int_iff_rat`.
* Property-$N$ obstruction: `hasPropertyN_of_isLinearFormSidon`,
  `not_isLinearFormSidon_of_not_hasPropertyN`.
* Benchmarks, classical $B_h$-set contrast, and non-vacuity witnesses:
  `hasPropertyN_two_pow_nat`, `hasPropertyN_two_pow`, `not_hasPropertyN_const_one`,
  `isLinearFormSidon_const_one_iff_subsingleton`, `isLinearFormSidon_const_one_iff_singleton`,
  `linearFormImage_const_one_two`, `linearFormImage_coe_const_one_two`,
  `linearFormImage_const_one_eq`, `linearFormImage_coe_const_one_eq`,
  `isAddSidonOfOrder_of_isLinearFormSidon_const_one`,
  `exists_isAddSidonOfOrder_not_isLinearFormSidon_const_one`,
  `exists_isLinearFormSidon_two_pow_int`.

## Source correspondence

Section 1 (`LinearPerturb:section:forms`, `main.tex`, lines 180–432):
* Linear forms, dilates, and images $\varphi(A)$ (lines 182–205): `linearFormImage_eq_sum_smul`,
  `linearFormContractImage_empty_set`.
* $\varphi$-Sidon sets (lines 210–225): `isLinearFormSidon_singleton`,
  `isLinearFormSidon_int_iff_rat`, `exists_isLinearFormSidon_two_pow_int`.
* Property $N$ and obstruction (lines 236–293): `hasPropertyN_sum_ne_zero`,
  `hasPropertyN_apply_ne_zero`, `hasPropertyN_of_isLinearFormSidon`,
  `not_isLinearFormSidon_of_not_hasPropertyN`.
* Examples and classical $B_h$-set contrast (lines 295–316): `hasPropertyN_two_pow_nat`,
  `hasPropertyN_two_pow`, `not_hasPropertyN_const_one`,
  `isLinearFormSidon_const_one_iff_subsingleton`, `isLinearFormSidon_const_one_iff_singleton`,
  `linearFormImage_const_one_two`, `linearFormImage_const_one_eq`,
  `isAddSidonOfOrder_of_isLinearFormSidon_const_one`,
  `exists_isAddSidonOfOrder_not_isLinearFormSidon_const_one`.
* Distinct subset-sums characterization and scaling invariance (lines 322–329, 1095–1108):
  `hasPropertyN_injective`, `hasPropertyN_iff_injective_sum`, `hasPropertyN_iff_card_subsetSum`,
  `hasPropertyN_smul_iff`, `isLinearFormSidon_smul_iff`, `isLinearFormSidon_smul_set_iff`.
* Contractions $\varphi_J$ and $\varphi_J$-Sidon sets (lines 395–432):
  `isLinearFormSidon_contract`.

## Notes on edge cases

* In `main.tex:205` (and line 714), the prose remarks
  $\varphi(\emptyset) = \{0\}$, whereas the set comprehension used in the contraction arguments
  gives `Set.linearFormContractImage c ∅ A = {0}` for all `A` and
  `Set.linearFormContractImage c J ∅ = ∅` whenever `J.Nonempty`
  (`linearFormContractImage_empty_set`).
* `isLinearFormSidon_contract` holds for every `J : Finset ι` (vacuously for `J = ∅`), and
  `hasPropertyN_zero` records the vacuous `h = 0` case.
-/

public section

namespace Papers.arxiv_2101_01034

open PaperLib
open scoped Pointwise

/-! ### 1. Property $N$ -/

section PropertyN

/-- Every `0`-ary linear form vacuously satisfies property $N$. -/
theorem hasPropertyN_zero {R : Type*} [Semiring R] (c : Fin 0 → R) : Finset.HasPropertyN c := by
  intro I₁ I₂ _ hne
  rw [Finset.eq_empty_of_isEmpty I₁, Finset.eq_empty_of_isEmpty I₂] at hne
  simp at hne

/-- A `1`-ary linear form `c : Fin 1 → R` has property $N$ if and only if `c 0 ≠ 0`. -/
theorem hasPropertyN_one_iff {R : Type*} [Semiring R] {c : Fin 1 → R} :
    Finset.HasPropertyN c ↔ c 0 ≠ 0 := by
  refine ⟨fun hc ↦ hc.coeff_ne_zero 0, fun hc0 I₁ I₂ hdisj hne ↦ ?_⟩
  have hsub : ∀ I : Finset (Fin 1), I = ∅ ∨ I = {0} := fun I ↦ by
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact Or.inl rfl
    · refine Or.inr (Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun j _ ↦ Subsingleton.elim j 0⟩)
      simpa [Subsingleton.elim i 0] using hi
  rcases hsub I₁ with rfl | rfl <;> rcases hsub I₂ with rfl | rfl
  · simp at hne
  · simpa using hc0.symm
  · simpa using hc0
  · simp at hdisj

/-- Under property $N$, every nonempty finite subset of coefficients has nonzero sum. -/
theorem hasPropertyN_sum_ne_zero {ι R : Type*} [Semiring R] {c : ι → R}
    (hc : Finset.HasPropertyN c) {I : Finset ι} (hI : I.Nonempty) : ∑ i ∈ I, c i ≠ 0 :=
  (Finset.hasPropertyN_iff_disjoint_nonempty_and_ne_zero.mp hc).2 hI

/-- Under property $N$, every individual coefficient `c i` is nonzero. -/
theorem hasPropertyN_apply_ne_zero {ι R : Type*} [Semiring R] {c : ι → R}
    (hc : Finset.HasPropertyN c) (i : ι) : c i ≠ 0 :=
  hc.coeff_ne_zero i

/-- Under property $N$, the coefficients `c : ι → R` are pairwise distinct. -/
theorem hasPropertyN_injective {ι R : Type*} [Semiring R] {c : ι → R}
    (hc : Finset.HasPropertyN c) : Function.Injective c := by
  intro i j hij
  by_contra hne
  have hdisj : Disjoint ({i} : Finset ι) {j} := Finset.disjoint_singleton.mpr hne
  exact hc hdisj (Or.inl (Finset.singleton_nonempty i)) (by simpa using hij)

/-- In any additively cancellative semiring, `c` has property $N$ if and only if the subset-sum
map `I ↦ ∑ i ∈ I, c i` is injective on `Finset ι`. -/
theorem hasPropertyN_iff_injective_sum {ι R : Type*} [Semiring R] [IsCancelAdd R] {c : ι → R} :
    Finset.HasPropertyN c ↔ Function.Injective (fun I : Finset ι ↦ ∑ i ∈ I, c i) := by
  classical
  refine ⟨fun hc I₁ I₂ hsum ↦ ?_, fun hinj I₁ I₂ hdisj hne hsum ↦ ?_⟩
  · have hsplit₁ : (∑ i ∈ I₁ \ I₂, c i) + ∑ i ∈ I₁ ∩ I₂, c i = ∑ i ∈ I₁, c i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I₁ I₂), Finset.sdiff_union_inter]
    have hsplit₂ : (∑ i ∈ I₂ \ I₁, c i) + ∑ i ∈ I₁ ∩ I₂, c i = ∑ i ∈ I₂, c i := by
      rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter I₂ I₁),
        Finset.sdiff_union_inter]
    have hsdiff : ∑ i ∈ I₁ \ I₂, c i = ∑ i ∈ I₂ \ I₁, c i :=
      add_right_cancel (hsplit₁.trans (hsum.trans hsplit₂.symm))
    by_contra hne
    have hsne : (I₁ \ I₂).Nonempty ∨ (I₂ \ I₁).Nonempty := by
      by_contra hboth
      simp only [not_or, Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]
        at hboth
      exact hne (Finset.Subset.antisymm hboth.1 hboth.2)
    exact hc disjoint_sdiff_sdiff hsne hsdiff
  · have heq := hinj hsum
    subst heq
    rw [Finset.disjoint_self_iff_empty] at hdisj
    simp [hdisj] at hne

/-- In any additively cancellative semiring, `c : Fin h → R` has property $N$ if and only if `c`
is injective and `(Finset.univ.image c).subsetSum` has full cardinality `2 ^ h`. -/
theorem hasPropertyN_iff_card_subsetSum {R : Type*} [Semiring R] [IsCancelAdd R] [DecidableEq R]
    {h : ℕ} {c : Fin h → R} :
    Finset.HasPropertyN c ↔
      Function.Injective c ∧ (Finset.univ.image c).subsetSum.card = 2 ^ h := by
  have himg_eq : ∀ hc : Function.Injective c,
      (Finset.univ.image c).subsetSum =
        (Finset.univ : Finset (Finset (Fin h))).image (fun I ↦ ∑ i ∈ I, c i) := by
    intro hc
    ext s
    simp only [Finset.mem_subsetSum_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, hB, rfl⟩
      let I : Finset (Fin h) := Finset.univ.filter fun i ↦ c i ∈ B
      refine ⟨I, ?_⟩
      have hBI : B = I.image c := by
        ext x
        simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp (hB hx); ⟨i, hi.symm ▸ hx, hi⟩,
          fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
      rw [hBI, Finset.sum_image (fun i _ j _ hij ↦ hc hij)]
    · rintro ⟨I, rfl⟩
      refine ⟨I.image c, Finset.image_mono _ (Finset.subset_univ I), ?_⟩
      rw [Finset.sum_image (fun i _ j _ hij ↦ hc hij)]
  refine ⟨fun hc ↦ ⟨hasPropertyN_injective hc, ?_⟩, fun ⟨hc, hcard⟩ ↦ ?_⟩
  · rw [himg_eq (hasPropertyN_injective hc),
      Finset.card_image_of_injective _ (hasPropertyN_iff_injective_sum.mp hc), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  · rw [himg_eq hc] at hcard
    have hcard_univ : (Finset.univ : Finset (Finset (Fin h))).card = 2 ^ h := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hinj_on : ((Finset.univ : Finset (Finset (Fin h))) : Set (Finset (Fin h))).InjOn
        (fun I ↦ ∑ i ∈ I, c i) :=
      Finset.card_image_iff.mp (hcard.trans hcard_univ.symm)
    exact hasPropertyN_iff_injective_sum.mpr fun I₁ I₂ hI ↦ hinj_on (by simp) (by simp) hI

/-- Restricting a coefficient family with property $N$ along an embedding `e : ι ↪ κ` preserves
property $N$. -/
theorem hasPropertyN_comp_emb {ι κ R : Type*} [Semiring R] {c : κ → R}
    (hc : Finset.HasPropertyN c) (e : ι ↪ κ) : Finset.HasPropertyN (c ∘ e) := by
  intro I₁ I₂ hdisj hne hsum
  have hsum' : ∑ k ∈ I₁.map e, c k = ∑ k ∈ I₂.map e, c k := by
    simpa [Finset.sum_map] using hsum
  have hdisj_map : Disjoint (I₁.map e) (I₂.map e) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_map.mp hx2
    exact Finset.disjoint_left.mp hdisj hi₁ (e.injective heq ▸ hi₂)
  exact hc hdisj_map (hne.elim (fun h1 ↦ Or.inl h1.map) (fun h2 ↦ Or.inr h2.map)) hsum'

/-- Over a field, multiplying all coefficients of a linear form by a nonzero scalar preserves
property $N$. -/
theorem hasPropertyN_smul_iff {ι F : Type*} [Field F] {c : ι → F} {r : F} (hr : r ≠ 0) :
    Finset.HasPropertyN (fun i ↦ r * c i) ↔ Finset.HasPropertyN c := by
  simp only [Finset.hasPropertyN_iff, ← Finset.mul_sum, ne_eq, mul_eq_mul_left_iff, hr, or_false]

end PropertyN

/-! ### 2. Linear-Form Images, Scaling, Transfer, and Obstruction -/

section Sidon

/-- Scaling the coefficient vector of a linear form on the left by `r` scales its evaluation by
`r`. -/
theorem linearFormEval_smul_left {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V]
    [Module R V] (r : R) (c : ι → R) (x : ι → V) :
    Finset.linearFormEval (fun i ↦ r * c i) x = r • Finset.linearFormEval c x := by
  simp only [Finset.linearFormEval_def, mul_smul, Finset.smul_sum]

/-- Pointwise sum-of-dilates formula `Set.linearFormImage c A = ∑ i : ι, c i • A`. -/
theorem linearFormImage_eq_sum_smul {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V]
    [Module R V] (c : ι → R) (A : Set V) :
    Set.linearFormImage c A = ∑ i : ι, c i • A :=
  Set.linearFormImage_eq_sum_smul c A

/-- Any nonempty contraction image of the empty set is empty. -/
theorem linearFormContractImage_empty_set {ι R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (c : ι → R) {J : Finset ι} (hJ : J.Nonempty) :
    Set.linearFormContractImage c J (∅ : Set V) = ∅ := by
  ext v
  simp only [Set.mem_linearFormContractImage_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro x hx _
  obtain ⟨j, hj⟩ := hJ
  exact hx ⟨j, hj⟩

/-- Every singleton `{a}` is a `φ`-Sidon set for every linear form `c`. -/
theorem isLinearFormSidon_singleton {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V]
    [Module R V] (c : ι → R) (a : V) : Set.IsLinearFormSidon c ({a} : Set V) :=
  Set.isLinearFormSidon_singleton c a

/-- Every `φ`-Sidon set `A` is also Sidon for every contraction `Finset.contractCoeff c J`. -/
theorem isLinearFormSidon_contract {ι R V : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V]
    [Module R V] {c : ι → R} {A : Set V} (hA : Set.IsLinearFormSidon c A) (J : Finset ι) :
    Set.IsLinearFormSidon (Finset.contractCoeff c J) A :=
  hA.contract J

/-- Over a field, scaling all coefficients of a linear form by a nonzero scalar `r` preserves
`Set.IsLinearFormSidon`. -/
theorem isLinearFormSidon_smul_iff {ι F V : Type*} [Fintype ι] [Field F] [AddCommMonoid V]
    [Module F V] {c : ι → F} {A : Set V} {r : F} (hr : r ≠ 0) :
    Set.IsLinearFormSidon (fun i ↦ r * c i) A ↔ Set.IsLinearFormSidon c A := by
  simp only [Set.isLinearFormSidon_iff, linearFormEval_smul_left]
  refine forall₂_congr fun a b ↦ forall₂_congr fun _ _ ↦ imp_congr_left ?_
  exact ⟨fun heq ↦ by simpa [hr] using congrArg (r⁻¹ • ·) heq, fun heq ↦ heq ▸ rfl⟩

/-- Over a field, dilating `A : Set V` by a nonzero scalar `r` preserves
`Set.IsLinearFormSidon`. -/
theorem isLinearFormSidon_smul_set_iff {ι F V : Type*} [Fintype ι] [Field F] [AddCommMonoid V]
    [Module F V] {c : ι → F} {A : Set V} {r : F} (hr : r ≠ 0) :
    Set.IsLinearFormSidon c (r • A) ↔ Set.IsLinearFormSidon c A :=
  Set.isLinearFormSidon_units_smul_iff (Units.mk0 r hr)

/-- Transfer of `Set.IsLinearFormSidon` along an injective semilinear map `f : V →ₛₗ[σ] W`. -/
theorem isLinearFormSidon_semilinearMap_iff {ι R S V W : Type*} [Fintype ι] [Semiring R]
    [Semiring S] [AddCommMonoid V] [AddCommMonoid W] [Module R V] [Module S W] {σ : R →+* S}
    (f : V →ₛₗ[σ] W) (hf : Function.Injective f) {c : ι → R} {A : Set V} :
    Set.IsLinearFormSidon (σ ∘ c) (f '' A) ↔ Set.IsLinearFormSidon c A := by
  have hmap : ∀ x : ι → V,
      Finset.linearFormEval (σ ∘ c) (f ∘ x) = f (Finset.linearFormEval c x) := fun x ↦ by
    simp [Finset.linearFormEval_def, map_sum, map_smulₛₗ]
  rw [Set.isLinearFormSidon_iff, Set.isLinearFormSidon_iff]
  refine ⟨fun hinj a b ha hb hab ↦ ?_, fun hinj a b ha hb hab ↦ ?_⟩
  · have heval : Finset.linearFormEval (σ ∘ c) (f ∘ a) =
        Finset.linearFormEval (σ ∘ c) (f ∘ b) := by
      rw [hmap a, hmap b, hab]
    have hfa := hinj (fun i ↦ Set.mem_image_of_mem f (ha i))
      (fun i ↦ Set.mem_image_of_mem f (hb i)) heval
    exact funext fun i ↦ hf (congrFun hfa i)
  · choose a' ha' ha_eq using ha
    choose b' hb' hb_eq using hb
    have hfa : a = f ∘ a' := funext fun i ↦ (ha_eq i).symm
    have hfb : b = f ∘ b' := funext fun i ↦ (hb_eq i).symm
    have heval : f (Finset.linearFormEval c a') = f (Finset.linearFormEval c b') := by
      rw [← hmap a', ← hmap b', ← hfa, ← hfb, hab]
    have hab' := hinj ha' hb' (hf heval)
    rw [hfa, hfb, hab']

/-- Transfer of `Set.IsLinearFormSidon` along an injective `R`-linear map `f : V →ₗ[R] W`. -/
theorem isLinearFormSidon_map_iff {ι R V W : Type*} [Fintype ι] [Semiring R] [AddCommMonoid V]
    [AddCommMonoid W] [Module R V] [Module R W] (f : V →ₗ[R] W) (hf : Function.Injective f)
    {c : ι → R} {A : Set V} :
    Set.IsLinearFormSidon c (f '' A) ↔ Set.IsLinearFormSidon c A :=
  PaperLib.LinearMap.isLinearFormSidon_image_iff hf

/-- A set of integers `A : Set ℤ` is `φ`-Sidon over `ℤ` if and only if its rational image
`Int.cast '' A` is `φ`-Sidon over `ℚ`. -/
theorem isLinearFormSidon_int_iff_rat {h : ℕ} {c : Fin h → ℤ} {A : Set ℤ} :
    Set.IsLinearFormSidon (fun i ↦ (c i : ℚ)) ((Int.cast : ℤ → ℚ) '' A) ↔
      Set.IsLinearFormSidon c A := by
  let f : ℤ →ₛₗ[Int.castRingHom ℚ] ℚ :=
    { toFun := Int.cast
      map_add' := Int.cast_add
      map_smul' := fun r x ↦ by simp }
  exact isLinearFormSidon_semilinearMap_iff f Int.cast_injective

/-- Property-$N$ obstruction: if `A` is a `φ`-Sidon set with at least two elements
(`A.Nontrivial`), then the coefficient family `c` satisfies `Finset.HasPropertyN`. -/
theorem hasPropertyN_of_isLinearFormSidon {ι R V : Type*} [Fintype ι] [Semiring R]
    [AddCommMonoid V] [Module R V] {c : ι → R} {A : Set V}
    (hA : Set.IsLinearFormSidon c A) (hAn : A.Nontrivial) : Finset.HasPropertyN c := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := hAn
  intro I₁ I₂ hdisj hne hsum
  let a : ι → V := fun i ↦ if i ∈ I₁ then u else if i ∈ I₂ then v else u
  let a' : ι → V := fun i ↦ if i ∈ I₁ then v else if i ∈ I₂ then u else u
  have haA : ∀ i, a i ∈ A := fun i ↦ by
    by_cases h1 : i ∈ I₁
    · simp [a, h1, hu]
    · by_cases h2 : i ∈ I₂ <;> simp [a, h1, h2, hu, hv]
  have ha'A : ∀ i, a' i ∈ A := fun i ↦ by
    by_cases h1 : i ∈ I₁
    · simp [a', h1, hv]
    · by_cases h2 : i ∈ I₂ <;> simp [a', h1, hu]
  have heval : Finset.linearFormEval c a = Finset.linearFormEval c a' := by
    let I₃ : Finset ι := (I₁ ∪ I₂)ᶜ
    have hsplit : ∀ f : ι → V,
        ∑ i : ι, c i • f i =
          (∑ i ∈ I₁, c i • f i) + (∑ i ∈ I₂, c i • f i) + ∑ i ∈ I₃, c i • f i := by
      intro f
      rw [← Finset.sum_union hdisj, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hsum_piece : ∀ (I : Finset ι) (f : ι → V) (w : V),
        (∀ i ∈ I, f i = w) → ∑ i ∈ I, c i • f i = (∑ i ∈ I, c i) • w := by
      intro I f w hfw
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hfw i hi]
    have h1a : ∑ i ∈ I₁, c i • a i = (∑ i ∈ I₁, c i) • u :=
      hsum_piece I₁ a u fun i hi ↦ by simp [a, hi]
    have h2a : ∑ i ∈ I₂, c i • a i = (∑ i ∈ I₂, c i) • v :=
      hsum_piece I₂ a v fun i hi ↦ by simp [a, hi, Finset.disjoint_right.mp hdisj hi]
    have h3a : ∑ i ∈ I₃, c i • a i = (∑ i ∈ I₃, c i) • u :=
      hsum_piece I₃ a u fun i hi ↦ by
        simp only [I₃, Finset.mem_compl, Finset.mem_union, not_or] at hi
        simp [a, hi.1, hi.2]
    have h1a' : ∑ i ∈ I₁, c i • a' i = (∑ i ∈ I₁, c i) • v :=
      hsum_piece I₁ a' v fun i hi ↦ by simp [a', hi]
    have h2a' : ∑ i ∈ I₂, c i • a' i = (∑ i ∈ I₂, c i) • u :=
      hsum_piece I₂ a' u fun i hi ↦ by simp [a', Finset.disjoint_right.mp hdisj hi]
    have h3a' : ∑ i ∈ I₃, c i • a' i = (∑ i ∈ I₃, c i) • u :=
      hsum_piece I₃ a' u fun i hi ↦ by
        simp only [I₃, Finset.mem_compl, Finset.mem_union, not_or] at hi
        simp [a', hi.1]
    simp only [Finset.linearFormEval_def]
    rw [hsplit a, hsplit a', h1a, h2a, h3a, h1a', h2a', h3a', hsum,
      add_comm ((∑ i ∈ I₂, c i) • u)]
  have ha_eq := hA haA ha'A heval
  rcases hne with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hi_eq := congrFun ha_eq i
    simp only [a, a', hi, ↓reduceIte] at hi_eq
    exact huv hi_eq
  · have hi1 : i ∉ I₁ := Finset.disjoint_right.mp hdisj hi
    have hi_eq := congrFun ha_eq i
    simp only [a, a', hi1, hi, ↓reduceIte] at hi_eq
    exact huv hi_eq.symm

/-- Contrapositive of `hasPropertyN_of_isLinearFormSidon`: if `c` fails property $N$, then no set
with at least two elements can be `φ`-Sidon. -/
theorem not_isLinearFormSidon_of_not_hasPropertyN {ι R V : Type*} [Fintype ι] [Semiring R]
    [AddCommMonoid V] [Module R V] {c : ι → R} {A : Set V}
    (hc : ¬ Finset.HasPropertyN c) (hAn : A.Nontrivial) : ¬ Set.IsLinearFormSidon c A :=
  fun hA ↦ hc (hasPropertyN_of_isLinearFormSidon hA hAn)

end Sidon

/-! ### 3. Benchmark Examples, Classical $B_h$-Set Contrast, and Witnesses -/

section Benchmarks

/-- In `ℕ`, the dyadic coefficient tuple `fun i : Fin h ↦ 2 ^ (i : ℕ)` has property $N$ for every
`h : ℕ`. -/
theorem hasPropertyN_two_pow_nat (h : ℕ) :
    Finset.HasPropertyN (fun i : Fin h ↦ 2 ^ (i : ℕ)) := by
  intro I₁ I₂ hdisj hne hsum
  have hsumZ : ∑ i ∈ I₁, (2 : ℤ) ^ (i : ℕ) = ∑ i ∈ I₂, (2 : ℤ) ^ (i : ℕ) := by
    exact_mod_cast hsum
  exact Finset.hasPropertyN_two_pow hdisj hne hsumZ

/-- In any characteristic-zero semiring `R`, the dyadic coefficient tuple
`fun i : Fin h ↦ (2 : R) ^ (i : ℕ)` has property $N$. -/
theorem hasPropertyN_two_pow {R : Type*} [Semiring R] [CharZero R] (h : ℕ) :
    Finset.HasPropertyN (fun i : Fin h ↦ (2 : R) ^ (i : ℕ)) := by
  intro I₁ I₂ hdisj hne hsum
  have hcast : ∀ I : Finset (Fin h),
      ∑ i ∈ I, (2 : R) ^ (i : ℕ) = ((∑ i ∈ I, 2 ^ (i : ℕ) : ℕ) : R) := fun I ↦ by
    simp
  rw [hcast I₁, hcast I₂] at hsum
  exact hasPropertyN_two_pow_nat h hdisj hne (Nat.cast_injective hsum)

/-- For `h ≥ 2`, the all-ones form `fun _ : Fin h ↦ (1 : R)` fails property $N$. -/
theorem not_hasPropertyN_const_one {R : Type*} [Semiring R] {h : ℕ} (hh : 2 ≤ h) :
    ¬ Finset.HasPropertyN (fun _ : Fin h ↦ (1 : R)) := by
  intro hc
  let i₀ : Fin h := ⟨0, by omega⟩
  let i₁ : Fin h := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  exact hc (Finset.disjoint_singleton.mpr hne) (Or.inl (Finset.singleton_nonempty i₀)) (by simp)

/-- For `h ≥ 2`, a set `A : Set V` satisfies `Set.IsLinearFormSidon (fun _ : Fin h ↦ 1) A` if and
only if `A` is a subsingleton (empty or a singleton). -/
theorem isLinearFormSidon_const_one_iff_subsingleton {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] {h : ℕ} (hh : 2 ≤ h) {A : Set V} :
    Set.IsLinearFormSidon (fun _ : Fin h ↦ (1 : R)) A ↔ A.Subsingleton := by
  refine ⟨fun hA a ha b hb ↦ ?_, fun hsub ↦ PaperLib.Set.Subsingleton.isLinearFormSidon hsub _⟩
  by_contra hab
  exact not_hasPropertyN_const_one hh
    (hasPropertyN_of_isLinearFormSidon hA ⟨a, ha, b, hb, hab⟩)

/-- For `h ≥ 2`, the nonempty `(x₁ + ⋯ + x_h)`-Sidon sets are precisely the singletons. -/
theorem isLinearFormSidon_const_one_iff_singleton {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] {h : ℕ} (hh : 2 ≤ h) {A : Set V} :
    (A.Nonempty ∧ Set.IsLinearFormSidon (fun _ : Fin h ↦ (1 : R)) A) ↔ ∃ a : V, A = {a} := by
  rw [isLinearFormSidon_const_one_iff_subsingleton hh]
  refine ⟨fun ⟨⟨a, ha⟩, hsub⟩ ↦ ⟨a, hsub.eq_singleton_of_mem ha⟩, ?_⟩
  rintro ⟨a, rfl⟩
  exact ⟨Set.singleton_nonempty a, Set.subsingleton_singleton⟩

/-- For `h = 2`, the image of `x₁ + x₂` on `A : Set V` is the sumset `A + A`. -/
theorem linearFormImage_const_one_two {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (A : Set V) : Set.linearFormImage (fun _ : Fin 2 ↦ (1 : R)) A = A + A := by
  ext v
  simp only [Set.mem_linearFormImage_iff, Finset.linearFormEval_def, one_smul, Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a 0, ha 0, a 1, ha 1, by simp [Fin.sum_univ_two]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨![x, y], fun i ↦ ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i <;> assumption

/-- Finset version of `linearFormImage_const_one_two`. -/
theorem linearFormImage_coe_const_one_two {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [DecidableEq V] (A : Finset V) :
    Set.linearFormImage (fun _ : Fin 2 ↦ (1 : R)) (A : Set V) = ((A + A : Finset V) : Set V) := by
  rw [linearFormImage_const_one_two, Finset.coe_add]

/-- For every `h : ℕ`, the image of `x₁ + ⋯ + x_h` on `A : Set V` is the `h`-fold sumset
`h • A`. -/
theorem linearFormImage_const_one_eq {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (h : ℕ) (A : Set V) : Set.linearFormImage (fun _ : Fin h ↦ (1 : R)) A = h • A := by
  rw [Set.linearFormImage_eq_sum_smul]
  simp only [one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Finset version of `linearFormImage_const_one_eq`. -/
theorem linearFormImage_coe_const_one_eq {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [DecidableEq V] (h : ℕ) (A : Finset V) :
    Set.linearFormImage (fun _ : Fin h ↦ (1 : R)) (A : Set V) = ((h • A : Finset V) : Set V) := by
  rw [linearFormImage_const_one_eq, Finset.coe_nsmul]

/-- Every `(x₁ + ⋯ + x_h)`-Sidon set is a classical `B_h`-set (`Set.IsAddSidonOfOrder A h 1`). -/
theorem isAddSidonOfOrder_of_isLinearFormSidon_const_one {R V : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] {h : ℕ} {A : Set V}
    (hA : Set.IsLinearFormSidon (fun _ : Fin h ↦ (1 : R)) A) :
    Set.IsAddSidonOfOrder A h 1 := by
  match h with
  | 0 => exact Set.isAddSidonOfOrder_zero le_rfl
  | 1 => exact Set.isAddSidonOfOrder_one le_rfl
  | h + 2 =>
    have hsub : A.Subsingleton :=
      (isLinearFormSidon_const_one_iff_subsingleton (R := R) (by omega)).mp hA
    exact hsub.isAddSidonOfOrder le_rfl

private lemma multiset_sum_eq_count_one {s : Multiset ℤ} (hs : ∀ a ∈ s, a = 0 ∨ a = 1) :
    s.sum = (s.count 1 : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a = 0 ∨ a = 1 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, b = 0 ∨ b = 1 := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rcases ha with rfl | rfl
    · simp [ih hs', Multiset.count_cons_of_ne (by decide : (1 : ℤ) ≠ 0)]
    · simp [ih hs', add_comm]

private lemma multiset_card_eq_count_zero_add_one {s : Multiset ℤ}
    (hs : ∀ a ∈ s, a = 0 ∨ a = 1) :
    Multiset.card s = s.count 0 + s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a = 0 ∨ a = 1 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, b = 0 ∨ b = 1 := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rcases ha with rfl | rfl
    · simp [ih hs', Multiset.count_cons_of_ne (by decide : (1 : ℤ) ≠ 0)]; omega
    · simp [ih hs', Multiset.count_cons_of_ne (by decide : (0 : ℤ) ≠ 1)]; omega

/-- Classical $B_h$-set vs $\varphi$-Sidon separation: for every `h ≥ 2`, the `2`-element integer
set `{0, 1}` is a classical $B_h$-set (`Set.IsAddSidonOfOrder _ h 1`), yet fails to be a
`(x₁ + ⋯ + x_h)`-Sidon set. -/
theorem exists_isAddSidonOfOrder_not_isLinearFormSidon_const_one {h : ℕ} (hh : 2 ≤ h) :
    ∃ A : Finset ℤ, 2 ≤ A.card ∧ Set.IsAddSidonOfOrder (A : Set ℤ) h 1 ∧
      ¬ Set.IsLinearFormSidon (fun _ : Fin h ↦ (1 : ℤ)) (A : Set ℤ) := by
  refine ⟨{0, 1}, by decide, ?_, ?_⟩
  · intro p F hF
    refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    have hmem₁ : ∀ a ∈ (m₁ : Multiset ℤ), a = 0 ∨ a = 1 := fun a ha ↦ by
      simpa using (hF m₁ hm₁).1 a ha
    have hmem₂ : ∀ a ∈ (m₂ : Multiset ℤ), a = 0 ∨ a = 1 := fun a ha ↦ by
      simpa using (hF m₂ hm₂).1 a ha
    have hc1 : (m₁ : Multiset ℤ).count 1 = (m₂ : Multiset ℤ).count 1 := by
      have h1 : ((m₁ : Multiset ℤ).count 1 : ℤ) = ((m₂ : Multiset ℤ).count 1 : ℤ) := by
        rw [← multiset_sum_eq_count_one hmem₁, ← multiset_sum_eq_count_one hmem₂,
          (hF m₁ hm₁).2, (hF m₂ hm₂).2]
      exact Int.ofNat.inj h1
    have hcard : Multiset.card (m₁ : Multiset ℤ) = Multiset.card (m₂ : Multiset ℤ) := by
      simp [Sym.card_coe]
    have hc0 : (m₁ : Multiset ℤ).count 0 = (m₂ : Multiset ℤ).count 0 := by
      have hk₁ := multiset_card_eq_count_zero_add_one hmem₁
      have hk₂ := multiset_card_eq_count_zero_add_one hmem₂
      omega
    ext x
    by_cases hx0 : x = 0
    · subst hx0; exact hc0
    · by_cases hx1 : x = 1
      · subst hx1; exact hc1
      · have hzero₁ : x ∉ (m₁ : Multiset ℤ) := fun hx ↦ (hmem₁ x hx).elim hx0 hx1
        have hzero₂ : x ∉ (m₂ : Multiset ℤ) := fun hx ↦ (hmem₂ x hx).elim hx0 hx1
        rw [Multiset.count_eq_zero.mpr hzero₁, Multiset.count_eq_zero.mpr hzero₂]
  · intro hsid
    have hsub := (isLinearFormSidon_const_one_iff_subsingleton hh).mp hsid
    have h01 : (0 : ℤ) = 1 := hsub (by simp) (by simp)
    omega

/-- Non-vacuity witness: `{0, 1, 9} ⊆ ℤ` is a `3`-element `(x₁ + 2x₂ + 4x₃)`-Sidon set. -/
theorem exists_isLinearFormSidon_two_pow_int :
    ∃ A : Finset ℤ, A.card = 3 ∧
      Set.IsLinearFormSidon (fun i : Fin 3 ↦ (2 : ℤ) ^ (i : ℕ)) (A : Set ℤ) := by
  refine ⟨{0, 1, 9}, by decide, ?_⟩
  intro x y hx hy heq
  have hx0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 9 := by simpa using hx 0
  have hx1 : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 9 := by simpa using hx 1
  have hx2 : x 2 = 0 ∨ x 2 = 1 ∨ x 2 = 9 := by simpa using hx 2
  have hy0 : y 0 = 0 ∨ y 0 = 1 ∨ y 0 = 9 := by simpa using hy 0
  have hy1 : y 1 = 0 ∨ y 1 = 1 ∨ y 1 = 9 := by simpa using hy 1
  have hy2 : y 2 = 0 ∨ y 2 = 1 ∨ y 2 = 9 := by simpa using hy 2
  have hsum : x 0 + 2 * x 1 + 4 * x 2 = y 0 + 2 * y 1 + 4 * y 2 := by
    simpa [Finset.linearFormEval_def, Fin.sum_univ_three, zsmul_eq_mul, add_assoc] using heq
  have h2 : x 2 = y 2 := by omega
  have h1 : x 1 = y 1 := by omega
  have h0 : x 0 = y 0 := by omega
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end Benchmarks

end Papers.arxiv_2101_01034
