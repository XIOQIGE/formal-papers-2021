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

public import Papers.arxiv_2101_01034.Basic

import Mathlib.Tactic.TFAE

/-!
# Contractions of Linear Forms and Existence of Infinite $\varphi$-Sidon Sets

This module formalizes Section 3 (`\label{LinearPerturb:section:contractions}`,
`main.tex`, lines 425–619) of Melvyn B. Nathanson,
*Sidon sets for linear forms* (`arXiv:2101.01034`), working over the canonical shared carriers in
`PaperLib.Combinatorics.LinearFormSidon.Basic` and
`PaperLib.Combinatorics.LinearFormSidon.Extension` (`Finset.linearFormEval`,
`Finset.HasPropertyN`, `Finset.contractCoeff`, `Set.linearFormImage`,
`Set.linearFormContractImage`, `Set.linearFormTranslate`, `Set.IsLinearFormSidon`). All
paper-specific theorems and recalls live strictly in `namespace Papers.«arxiv-2101.01034»` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.01034».linearFormTranslate_empty`,
  `Papers.«arxiv-2101.01034».linearFormTranslate_univ`,
  `Papers.«arxiv-2101.01034».linearFormImage_insert`,
  `Papers.«arxiv-2101.01034».pairwise_disjoint_linearFormTranslate_of_isLinearFormSidon`,
  `Papers.«arxiv-2101.01034».isLinearFormSidon_insert_of_pairwise_disjoint`,
  `Papers.«arxiv-2101.01034».isLinearFormSidon_insert_iff`,
  `Papers.«arxiv-2101.01034».isLinearFormSidon_insert_iff_of_isLinearFormSidon`:
  endpoint evaluations, union decomposition
  `Set.linearFormImage c (insert b A) = ⋃ J, Set.linearFormTranslate c J A b`, and the
  equivalence between `Set.IsLinearFormSidon c (insert b A)` and pairwise disjointness of the
  slice translates `Set.linearFormTranslate c J A b`.
* `Papers.«arxiv-2101.01034».infinite_pairwise_disjoint_linearFormTranslate`,
  `Papers.«arxiv-2101.01034».exists_pairwise_disjoint_linearFormTranslate`:
  given `Finset.HasPropertyN c`, infinite `X : Set V`, and finite `B : Set V`, infinitely many
  vectors `b ∈ X \ B` yield pairwise disjoint slice translates `Set.linearFormTranslate c J B b`.
* `Papers.«arxiv-2101.01034».exists_linearFormSidon_tfae`,
  `Papers.«arxiv-2101.01034».exists_infinite_linearFormSidon_iff_hasPropertyN`,
  `Papers.«arxiv-2101.01034».exists_infinite_linearFormSidon_of_hasPropertyN`:
  three-way equivalence among existence of an infinite `φ`-Sidon subset `A ⊆ X`, existence of a
  `φ`-Sidon subset `A ⊆ X` with `2 ≤ A.encard`, and `Finset.HasPropertyN c`.
* `Papers.«arxiv-2101.01034».exists_infinite_linearFormSidon_fin2_rat`:
  non-1D intended-domain non-vacuity witness constructing an infinite `(x₁ + 2x₂ + 4x₃)`-Sidon
  subset of `{(n, n^2) : n ∈ ℕ} ⊆ Fin 2 → ℚ`.

## Source correspondence

Section 3 (`\label{LinearPerturb:section:contractions}`, `main.tex`):
* Slice-translate endpoints (`main.tex:430–431`): `linearFormTranslate_empty`,
  `linearFormTranslate_univ`.
* Lemma 1 (`\label{LinearPerturb:lemma:disjointSidon}`, `main.tex:435–449`):
  `linearFormImage_insert` (eq. (7)),
  `pairwise_disjoint_linearFormTranslate_of_isLinearFormSidon`,
  `isLinearFormSidon_insert_of_pairwise_disjoint`, `isLinearFormSidon_insert_iff`,
  `isLinearFormSidon_insert_iff_of_isLinearFormSidon`.
* Lemma 2 (`\label{LinearPerturb:lemma:disjointPhi-0}`, `main.tex:521–529`):
  `infinite_pairwise_disjoint_linearFormTranslate`, `exists_pairwise_disjoint_linearFormTranslate`.
* Theorem 1 (`\label{LinearPerturb:theorem:exist-V}`, `main.tex:583–597`):
  `exists_linearFormSidon_tfae`, `exists_infinite_linearFormSidon_iff_hasPropertyN`,
  `exists_infinite_linearFormSidon_of_hasPropertyN`.
* Non-1D witness: `exists_infinite_linearFormSidon_fin2_rat`.

## Formalization notes

* `main.tex:570` has a proof typo in
  `\label{LinearPerturb:lemma:disjointPhi-0}`: the sums inside the formula for `x` are indexed over
  $I_1, I_2$ instead of $J_1, J_2$ (copied from line 562). Our proof of
  `infinite_pairwise_disjoint_linearFormTranslate` uses the correct contraction slices over
  $J_1, J_2$.
* In `\label{LinearPerturb:theorem:exist-V}` (`main.tex:583–597`), the hypotheses that the
  ambient vector space $V$ is infinite and that every coefficient $c_i$ is nonzero follow from
  `X.Infinite` (`X : Set V`) and `Finset.HasPropertyN c` (`hc.coeff_ne_zero`). Both redundant
  hypotheses are omitted from `exists_linearFormSidon_tfae`,
  `exists_infinite_linearFormSidon_iff_hasPropertyN`, and
  `exists_infinite_linearFormSidon_of_hasPropertyN`.
* Similarly, `\label{LinearPerturb:lemma:disjointPhi-0}` (`main.tex:525`) assumes $B \subseteq X$,
  which is unused in the finiteness/avoidance argument and is omitted from
  `infinite_pairwise_disjoint_linearFormTranslate` and
  `exists_pairwise_disjoint_linearFormTranslate`, and `b ∉ A` (`main.tex:437`) is omitted from
  `linearFormImage_insert` and `isLinearFormSidon_insert_of_pairwise_disjoint`.
-/

public section

namespace Papers.arxiv_2101_01034

open PaperLib

/-! ### 1. Slice Decomposition and Sidon Extension Criterion -/

section SliceExtension

section SemiringMonoid

variable {ι R V : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [AddCommMonoid V] [Module R V]

/-- For `J = ∅`, `Set.linearFormTranslate c ∅ A b` collapses to `{(∑ j : ι, c j) • b}`. -/
theorem linearFormTranslate_empty (c : ι → R) (A : Set V) (b : V) :
    Set.linearFormTranslate c (∅ : Finset ι) A b = {(∑ j : ι, c j) • b} :=
  Set.linearFormTranslate_empty c A b

/-- For `J = Finset.univ`, `Set.linearFormTranslate c Finset.univ A b` equals
`Set.linearFormImage c A`. -/
theorem linearFormTranslate_univ (c : ι → R) (A : Set V) (b : V) :
    Set.linearFormTranslate c (Finset.univ : Finset ι) A b = Set.linearFormImage c A :=
  Set.linearFormTranslate_univ c A b

/-- The `φ`-image of `insert b A` decomposes as the union of the slice translates
`Set.linearFormTranslate c J A b` over all index subsets `J : Finset ι`. -/
theorem linearFormImage_insert (c : ι → R) (A : Set V) (b : V) :
    Set.linearFormImage c (insert b A) = ⋃ J : Finset ι, Set.linearFormTranslate c J A b :=
  Set.linearFormImage_insert_eq_iUnion c A b

/-- If `insert b A` is `φ`-Sidon and `b ∉ A`, then the slice translates
`Set.linearFormTranslate c J A b` are pairwise disjoint as `J` varies over `Finset ι`. -/
theorem pairwise_disjoint_linearFormTranslate_of_isLinearFormSidon {c : ι → R} {A : Set V} {b : V}
    (hb : b ∉ A) (hsid : Set.IsLinearFormSidon c (insert b A)) :
    Pairwise (Function.onFun Disjoint fun J : Finset ι ↦ Set.linearFormTranslate c J A b) :=
  Set.IsLinearFormSidon.pairwise_disjoint_linearFormTranslate hb hsid

end SemiringMonoid

section SemiringCancel

variable {ι R V : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
  [AddCommMonoid V] [IsCancelAdd V] [Module R V]

/-- If `A` is `φ`-Sidon and the slice translates `Set.linearFormTranslate c J A b` are pairwise
disjoint, then `insert b A` is `φ`-Sidon. -/
theorem isLinearFormSidon_insert_of_pairwise_disjoint {c : ι → R} {A : Set V} {b : V}
    (hA : Set.IsLinearFormSidon c A)
    (hdisj : Pairwise
      (Function.onFun Disjoint fun J : Finset ι ↦ Set.linearFormTranslate c J A b)) :
    Set.IsLinearFormSidon c (insert b A) :=
  Set.isLinearFormSidon_insert_of_pairwise_disjoint hA hdisj

/-- For `b ∉ A`, `insert b A` is `φ`-Sidon if and only if `A` is `φ`-Sidon and the slice translates
`Set.linearFormTranslate c J A b` are pairwise disjoint across `J : Finset ι`. -/
theorem isLinearFormSidon_insert_iff {c : ι → R} {A : Set V} {b : V} (hb : b ∉ A) :
    Set.IsLinearFormSidon c (insert b A) ↔
      Set.IsLinearFormSidon c A ∧
        Pairwise (Function.onFun Disjoint fun J : Finset ι ↦ Set.linearFormTranslate c J A b) :=
  Set.isLinearFormSidon_insert_iff hb

/-- For `b ∉ A` and a `φ`-Sidon set `A`, `insert b A` is `φ`-Sidon if and only if the slice
translates `Set.linearFormTranslate c J A b` are pairwise disjoint across `J : Finset ι`. -/
theorem isLinearFormSidon_insert_iff_of_isLinearFormSidon {c : ι → R} {A : Set V} {b : V}
    (hb : b ∉ A) (hA : Set.IsLinearFormSidon c A) :
    Set.IsLinearFormSidon c (insert b A) ↔
      Pairwise (Function.onFun Disjoint fun J : Finset ι ↦ Set.linearFormTranslate c J A b) :=
  ⟨pairwise_disjoint_linearFormTranslate_of_isLinearFormSidon hb,
    isLinearFormSidon_insert_of_pairwise_disjoint hA⟩

end SemiringCancel

end SliceExtension

/-! ### 2. Avoidance Lemma and Existence of Infinite $\varphi$-Sidon Sets -/

section Existence

private lemma linearFormContractImage_finite {ι R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (c : ι → R) (J : Finset ι) {B : Set V} (hB : B.Finite) :
    (Set.linearFormContractImage c J B).Finite := by
  let S : Finset V := hB.toFinset
  let f : (J → S) → V := fun x ↦ Finset.linearFormEval (Finset.contractCoeff c J) fun j ↦ x j
  refine (Set.finite_range f).subset ?_
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Set.mem_linearFormContractImage_iff.mp hv
  exact ⟨fun j ↦ ⟨x j, hB.mem_toFinset.mpr (hx j)⟩, rfl⟩

section Field

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Given a linear form `c` with property $N$, an infinite set `X : Set V`, and a finite set
`B : Set V`, infinitely many vectors `b ∈ X` satisfy `b ∉ B` and make the slice translates
`Set.linearFormTranslate c J B b` pairwise disjoint across `J : Finset (Fin h)`. -/
theorem infinite_pairwise_disjoint_linearFormTranslate {h : ℕ} {c : Fin h → F}
    (hc : Finset.HasPropertyN c) {X B : Set V} (hX : X.Infinite) (hB : B.Finite) :
    {b ∈ X | b ∉ B ∧
      Pairwise
        (Function.onFun Disjoint fun J : Finset (Fin h) ↦
          Set.linearFormTranslate c J B b)}.Infinite := by
  let bad : Set V :=
    ⋃ (J₁ : Finset (Fin h)) (J₂ : Finset (Fin h)) (_ : J₁ ≠ J₂),
      (fun p : V × V ↦ (∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j)⁻¹ • (p.1 - p.2)) ''
        (Set.linearFormContractImage c J₁ B ×ˢ Set.linearFormContractImage c J₂ B)
  have hbad : bad.Finite :=
    Set.finite_iUnion fun J₁ ↦ Set.finite_iUnion fun J₂ ↦ Set.finite_iUnion fun _ ↦
      ((linearFormContractImage_finite c J₁ hB).prod
        (linearFormContractImage_finite c J₂ hB)).image _
  refine (hX.sdiff (hB.union hbad)).mono ?_
  intro b ⟨hbX, hb_not⟩
  have hbB : b ∉ B := fun hmem ↦ hb_not (Or.inl hmem)
  have hb_bad : b ∉ bad := fun hmem ↦ hb_not (Or.inr hmem)
  refine ⟨hbX, hbB, fun J₁ J₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_⟩
  dsimp only at hw₁ hw₂
  rw [Set.linearFormTranslate_def, Set.mem_image] at hw₁ hw₂
  obtain ⟨v₁, hv₁, rfl⟩ := hw₁
  obtain ⟨v₂, hv₂, hEq⟩ := hw₂
  have hd : ∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j ≠ 0 := hc.sum_compl_sub_ne_zero hne
  have hdiff : v₁ - v₂ = (∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j) • b := by
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ v₂, hEq])
  have hb_eq : (∑ j ∈ J₂ᶜ, c j - ∑ j ∈ J₁ᶜ, c j)⁻¹ • (v₁ - v₂) = b := by
    rw [hdiff, smul_smul, inv_mul_cancel₀ hd, one_smul]
  exact hb_bad (Set.mem_iUnion.mpr ⟨J₁, Set.mem_iUnion.mpr ⟨J₂, Set.mem_iUnion.mpr
    ⟨hne, ⟨(v₁, v₂), ⟨hv₁, hv₂⟩, hb_eq⟩⟩⟩⟩)

/-- Existential form of `infinite_pairwise_disjoint_linearFormTranslate`: there exists `b ∈ X`
outside `B` such that the slice translates `Set.linearFormTranslate c J B b` are pairwise
disjoint. -/
theorem exists_pairwise_disjoint_linearFormTranslate {h : ℕ} {c : Fin h → F}
    (hc : Finset.HasPropertyN c) {X B : Set V} (hX : X.Infinite) (hB : B.Finite) :
    ∃ b ∈ X, b ∉ B ∧
      Pairwise
        (Function.onFun Disjoint fun J : Finset (Fin h) ↦ Set.linearFormTranslate c J B b) := by
  obtain ⟨b, hbX, hbB, hdisj⟩ :=
    (infinite_pairwise_disjoint_linearFormTranslate hc hX hB).nonempty
  exact ⟨b, hbX, hbB, hdisj⟩

private noncomputable def sidonChain {h : ℕ} {c : Fin h → F} (hc : Finset.HasPropertyN c)
    {X : Set V} (hX : X.Infinite) :
    (n : ℕ) →
      {B : Finset V // (B : Set V) ⊆ X ∧ B.card = n + 1 ∧ Set.IsLinearFormSidon c (B : Set V)}
  | 0 =>
    ⟨{hX.nonempty.some}, by
      simp [Set.singleton_subset_iff.mpr hX.nonempty.some_mem]⟩
  | n + 1 => by
    classical
    let prev := sidonChain hc hX n
    have hprevX : (prev.1 : Set V) ⊆ X := prev.2.1
    have hprev_card : prev.1.card = n + 1 := prev.2.2.1
    have hprev_sid : Set.IsLinearFormSidon c (prev.1 : Set V) := prev.2.2.2
    have hnext := exists_pairwise_disjoint_linearFormTranslate hc hX prev.1.finite_toSet
    let b : V := hnext.choose
    have hbX : b ∈ X := hnext.choose_spec.1
    have hbB : b ∉ (prev.1 : Set V) := hnext.choose_spec.2.1
    have hdisj := hnext.choose_spec.2.2
    refine ⟨insert b prev.1, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hbX hprevX
    · rw [Finset.card_insert_of_notMem (Finset.mem_coe.not.mp hbB), hprev_card]
    · rw [Finset.coe_insert]
      exact isLinearFormSidon_insert_of_pairwise_disjoint hprev_sid hdisj

private lemma sidonChain_mono {h : ℕ} {c : Fin h → F} (hc : Finset.HasPropertyN c)
    {X : Set V} (hX : X.Infinite) {m n : ℕ} (hmn : m ≤ n) :
    (sidonChain hc hX m).1 ⊆ (sidonChain hc hX n).1 := by
  classical
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact Finset.Subset.rfl
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hmn with hle | rfl
    · refine (ih hle).trans ?_
      intro x hx
      dsimp only [sidonChain]
      exact Finset.mem_insert_of_mem hx
    · exact Finset.Subset.rfl

/-- **Characterization of infinite `φ`-Sidon subsets**: for a linear form `c : Fin h → F` and an
infinite subset `X : Set V` of an `F`-vector space, the existence of an infinite `φ`-Sidon subset
of `X`, the existence of a `φ`-Sidon subset of `X` of `encard` at least `2`, and property $N$ for
`c` are equivalent. -/
theorem exists_linearFormSidon_tfae {h : ℕ} (c : Fin h → F) {X : Set V} (hX : X.Infinite) :
    [ ∃ A ⊆ X, A.Infinite ∧ Set.IsLinearFormSidon c A,
      ∃ A ⊆ X, 2 ≤ A.encard ∧ Set.IsLinearFormSidon c A,
      Finset.HasPropertyN c ].TFAE := by
  classical
  tfae_have 1 → 2 := by
    rintro ⟨A, hAX, hAinf, hAsid⟩
    exact ⟨A, hAX, hAinf.encard_eq ▸ le_top, hAsid⟩
  tfae_have 2 → 3 := by
    rintro ⟨A, -, hAcard, hAsid⟩
    have hAnt : A.Nontrivial :=
      Set.one_lt_encard_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hAcard)
    exact hasPropertyN_of_isLinearFormSidon hAsid hAnt
  tfae_have 3 → 1 := by
    intro hc
    let A : Set V := ⋃ n : ℕ, ((sidonChain hc hX n).1 : Set V)
    refine ⟨A, Set.iUnion_subset fun n ↦ (sidonChain hc hX n).2.1, ?_, ?_⟩
    · by_contra hfin
      rw [Set.not_infinite] at hfin
      let F : Finset V := hfin.toFinset
      have hsub : (sidonChain hc hX F.card).1 ⊆ F := fun x hx ↦
        hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨F.card, hx⟩)
      have hcard := Finset.card_le_card hsub
      rw [(sidonChain hc hX F.card).2.2.1] at hcard
      omega
    · intro u v hu hv huv
      choose nu hnu using fun i ↦ Set.mem_iUnion.mp (hu i)
      choose nv hnv using fun i ↦ Set.mem_iUnion.mp (hv i)
      let N : ℕ := (Finset.univ.sup nu) ⊔ (Finset.univ.sup nv)
      have huN : ∀ i, u i ∈ ((sidonChain hc hX N).1 : Set V) := fun i ↦
        sidonChain_mono hc hX (le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_left) (hnu i)
      have hvN : ∀ i, v i ∈ ((sidonChain hc hX N).1 : Set V) := fun i ↦
        sidonChain_mono hc hX (le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_right) (hnv i)
      exact (sidonChain hc hX N).2.2.2 huN hvN huv
  tfae_finish

/-- An infinite subset `X : Set V` contains an infinite `φ`-Sidon set for `c : Fin h → F` if
and only if `c` has property $N$. -/
theorem exists_infinite_linearFormSidon_iff_hasPropertyN {h : ℕ} (c : Fin h → F) {X : Set V}
    (hX : X.Infinite) :
    (∃ A ⊆ X, A.Infinite ∧ Set.IsLinearFormSidon c A) ↔ Finset.HasPropertyN c :=
  (exists_linearFormSidon_tfae c hX).out 1 3

/-- Every linear form `c : Fin h → F` with property $N$ admits an infinite `φ`-Sidon set inside
any infinite subset `X : Set V`. -/
theorem exists_infinite_linearFormSidon_of_hasPropertyN {h : ℕ} {c : Fin h → F}
    (hc : Finset.HasPropertyN c) {X : Set V} (hX : X.Infinite) :
    ∃ A ⊆ X, A.Infinite ∧ Set.IsLinearFormSidon c A :=
  (exists_infinite_linearFormSidon_iff_hasPropertyN c hX).mpr hc

end Field

section Witness

/-- Non-1D intended-domain non-vacuity witness: on `V = Fin 2 → ℚ`, the infinite parabolic set
`X = Set.range fun n : ℕ ↦ ![(n : ℚ), (n : ℚ) ^ 2]` and the dyadic linear form
`c = fun i : Fin 3 ↦ (2 : ℚ) ^ (i : ℕ)` satisfy `X.Infinite`, `Finset.HasPropertyN c`, and admit
an infinite `φ`-Sidon subset `A ⊆ X`. -/
theorem exists_infinite_linearFormSidon_fin2_rat :
    let X : Set (Fin 2 → ℚ) := Set.range fun n : ℕ ↦ ![(n : ℚ), (n : ℚ) ^ 2]
    let c : Fin 3 → ℚ := fun i : Fin 3 ↦ (2 : ℚ) ^ (i : ℕ)
    X.Infinite ∧ Finset.HasPropertyN c ∧ ∃ A ⊆ X, A.Infinite ∧ Set.IsLinearFormSidon c A := by
  intro X c
  have hX : X.Infinite := by
    refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have h0 := congrFun hmn 0
    simpa using h0
  have hc : Finset.HasPropertyN c := hasPropertyN_two_pow 3
  exact ⟨hX, hc, exists_infinite_linearFormSidon_of_hasPropertyN hc hX⟩

end Witness

end Existence

end Papers.arxiv_2101_01034
