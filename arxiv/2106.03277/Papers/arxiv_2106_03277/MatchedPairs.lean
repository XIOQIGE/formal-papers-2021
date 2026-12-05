module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh and Sergei Silvestrov,
   "Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras and bialgebras", arXiv:2106.03277
   (v1), https://arxiv.org/abs/2106.03277. Original paper copyright © 2021 Ismail Laraiedh
   and Sergei Silvestrov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.HomAlgebra.MatchedPair

/-!
# Bimodules, Representations, Semidirect Products, Duals, and Matched Pairs

Lean 4 formalization of Section 2 (Part 2: Definitions 2.9, 2.14, 2.38; Propositions 2.10, 2.15,
2.39; Theorems 2.11, 2.16, 2.41, 2.43; and Examples 2.40, 2.42) of Ismail Laraiedh and Sergei
Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras and bialgebras*
(`arXiv:2106.03277v1`, `main.tex`, lines 355–501 and 855–971).

General characteristic-free predicates, semidirect product equivalences, regular representations,
dual representation theorems, and matched-pair / bicrossed-product equivalences are provided by
`PaperLib.Algebra.HomAlgebra.Representation` and `PaperLib.Algebra.HomAlgebra.MatchedPair`.
This module specializes and complements them with:
- split Hom-pair inclusion/projection and ideal properties for semidirect and bicrossed products;
- characteristic-zero / invertible-`2` scalar forms matching `main.tex`;
- repaired dual semidirect product (`homSemidirectAlpha α (Module.Dual.transpose β)`) and sharp
  dual regular representation equivalence at `α = LinearMap.id`;
- explicit compiling counterexamples over any nontrivial commutative ring `R` (and over any
  characteristic-zero field `K`, hence in particular over any algebraically closed field of
  characteristic `0` as in `main.tex`), together with sharp repairs for all statement
  discrepancies in the source.

## Main declarations

- Imported foundations (`LinearMap.*`):
  - `LinearMap.IsHomAssocBimodule`, `LinearMap.homSemidirectCommMul`,
    `LinearMap.homSemidirectAlpha`, `LinearMap.IsHomAssocBimodule.isCommHomAssociative_semidirect`,
    `LinearMap.isCommHomAssociative_homSemidirectCommMul_iff`.
  - `LinearMap.IsHomAssocMatchedPair`, `LinearMap.homBicrossedCommMul`,
    `LinearMap.IsHomAssocMatchedPair.isCommHomAssociative_bicrossed`,
    `LinearMap.isCommHomAssociative_homBicrossedCommMul_iff`.
  - `LinearMap.IsHomLieRep`, `LinearMap.homSemidirectLieBr`,
    `LinearMap.IsHomLieRep.isHomLieBracket_semidirect`,
    `LinearMap.isHomLieBracket_homSemidirectLieBr_iff`.
  - `LinearMap.IsHomLieMatchedPair`, `LinearMap.homBicrossedLieBr`,
    `LinearMap.IsHomLieMatchedPair.isHomLieBracket_bicrossed`,
    `LinearMap.isHomLieBracket_homBicrossedLieBr_iff`.
  - `LinearMap.IsTransposedHomPoissonRep`,
    `LinearMap.IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect`,
    `LinearMap.isTransposedHomPoisson_homSemidirect_iff`.
  - `LinearMap.leftAction`,
    `LinearMap.IsTransposedHomPoisson.isTransposedHomPoissonRep_regular`.
  - `LinearMap.dualNegTrans`, `LinearMap.IsTransposedHomPoissonRep.dual`,
    `LinearMap.isTransposedHomPoissonRep_dual_iff`.
  - `LinearMap.IsTransposedHomPoissonMatchedPair`,
    `LinearMap.isTransposedHomPoisson_homBicrossed_iff`,
    `LinearMap.IsTransposedHomPoissonMatchedPair.isTransposedHomPoisson_bicrossed`.
- Section 2 (Part 2) specializations, split embeddings, errata witnesses, and repairs
  (`Papers.arxiv_2106_03277.*`):
  - `Papers.arxiv_2106_03277.isCommHomAssociative_semidirect_of_bimodule`,
    `Papers.arxiv_2106_03277.isCommHomAssociative_semidirect_iff`,
    `Papers.arxiv_2106_03277.isHomLieBracket_semidirect_of_rep`,
    `Papers.arxiv_2106_03277.isHomLieBracket_semidirect_iff`,
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_semidirect_of_rep`,
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_semidirect_iff`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_iff_smul_two`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_iff_invOf_two`,
    `Papers.arxiv_2106_03277.homSemidirect_isHomPairHom_inl`,
    `Papers.arxiv_2106_03277.homSemidirect_isHomPairHom_fst`,
    `Papers.arxiv_2106_03277.homSemidirect_isHomIdeal_ker_fst`,
    `Papers.arxiv_2106_03277.homSemidirect_isHomSubalgebra_range_inl`.
  - `Papers.arxiv_2106_03277.isCommHomAssociative_bicrossed`,
    `Papers.arxiv_2106_03277.isCommHomAssociative_bicrossed_iff`,
    `Papers.arxiv_2106_03277.isHomLieBracket_bicrossed`,
    `Papers.arxiv_2106_03277.isHomLieBracket_bicrossed_iff`,
    `Papers.arxiv_2106_03277.homBicrossed_isHomPairHom_inl`,
    `Papers.arxiv_2106_03277.homBicrossed_isHomPairHom_inr`,
    `Papers.arxiv_2106_03277.homBicrossed_sup_range_eq_top`,
    `Papers.arxiv_2106_03277.homBicrossed_disjoint_range`.
  - `Papers.arxiv_2106_03277.prodPairMul`, `Papers.arxiv_2106_03277.prodPairAction`,
    `Papers.arxiv_2106_03277.crossActionFst`, `Papers.arxiv_2106_03277.crossActionSnd`,
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_prodPair`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonMatchedPair_cross`,
    `Papers.arxiv_2106_03277.IsPrintedHomAssocMatchedPair`,
    `Papers.arxiv_2106_03277.thm2_11_printed_misprint_counterexample`.
  - `Papers.arxiv_2106_03277.ex2_40_regular_counterexample`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_regular_iff`.
  - `Papers.arxiv_2106_03277.IsTransposedHomPoissonRep.dual_rep`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_rep_iff`,
    `Papers.arxiv_2106_03277.IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect_dual`,
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_semidirect_dual_iff`,
    `Papers.arxiv_2106_03277.IsPrintedDualCompat`, `Papers.arxiv_2106_03277.dualNilAlpha`,
    `Papers.arxiv_2106_03277.thm241S`, `Papers.arxiv_2106_03277.thm241Rho`,
    `Papers.arxiv_2106_03277.thm241Beta`,
    `Papers.arxiv_2106_03277.thm2_41_printed_counterexample`.
  - `Papers.arxiv_2106_03277.ex2_42_regular_counterexample`,
    `Papers.arxiv_2106_03277.ex2_42_dual_regular_counterexample`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_regular_id_iff`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_regular_id_charZero_iff`.
  - `Papers.arxiv_2106_03277.isTransposedHomPoisson_bicrossed`,
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_bicrossed_iff`,
    `Papers.arxiv_2106_03277.IsPrintedTransposedHomPoissonMatchedPair`,
    `Papers.arxiv_2106_03277.thm2_43_missing_rep_counterexample`,
    `Papers.arxiv_2106_03277.thm2_43_printed_index_typos_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2106.03277v1`):
  - Def 2.9 (`lines 363–371`, `\eqref{Cond1}`–`\eqref{Cond2}`): `LinearMap.IsHomAssocBimodule`.
  - Prop 2.10 (``, `lines 372–395`): `LinearMap.homSemidirectCommMul`,
    `Papers.arxiv_2106_03277.isCommHomAssociative_semidirect_of_bimodule`,
    `Papers.arxiv_2106_03277.isCommHomAssociative_semidirect_iff`,
    `LinearMap.IsHomAssocBimodule.isCommHomAssociative_semidirect`,
    `LinearMap.isCommHomAssociative_homSemidirectCommMul_iff`,
    `Papers.arxiv_2106_03277.homSemidirect_isHomPairHom_inl`.
  - Thm 2.11 (``, `lines 396–435`): `LinearMap.IsHomAssocMatchedPair`,
    `LinearMap.homBicrossedCommMul`,
    `Papers.arxiv_2106_03277.isCommHomAssociative_bicrossed`,
    `Papers.arxiv_2106_03277.isCommHomAssociative_bicrossed_iff`,
    `LinearMap.IsHomAssocMatchedPair.isCommHomAssociative_bicrossed`,
    `LinearMap.isCommHomAssociative_homBicrossedCommMul_iff`,
    `Papers.arxiv_2106_03277.thm2_11_printed_misprint_counterexample`.
  - Def 2.14 (`lines 455–460`, `\eqref{repLie1}`–`\eqref{repLie3}`): `LinearMap.IsHomLieRep`.
  - Prop 2.15 (``, `lines 462–473`): `LinearMap.homSemidirectLieBr`,
    `Papers.arxiv_2106_03277.isHomLieBracket_semidirect_of_rep`,
    `Papers.arxiv_2106_03277.isHomLieBracket_semidirect_iff`,
    `LinearMap.IsHomLieRep.isHomLieBracket_semidirect`,
    `LinearMap.isHomLieBracket_homSemidirectLieBr_iff`.
  - Thm 2.16 (``, `lines 475–500`): `LinearMap.IsHomLieMatchedPair`,
    `LinearMap.homBicrossedLieBr`,
    `Papers.arxiv_2106_03277.isHomLieBracket_bicrossed`,
    `Papers.arxiv_2106_03277.isHomLieBracket_bicrossed_iff`,
    `LinearMap.IsHomLieMatchedPair.isHomLieBracket_bicrossed`,
    `LinearMap.isHomLieBracket_homBicrossedLieBr_iff`.
  - Def 2.38 (`lines 855–862`, `\eqref{ismail.1}`–`\eqref{ismail.0}`):
    `LinearMap.IsTransposedHomPoissonRep`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_iff_smul_two`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_iff_invOf_two`.
  - Prop 2.39 (``, `lines 863–890`):
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_semidirect_of_rep`,
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_semidirect_iff`,
    `LinearMap.IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect`,
    `LinearMap.isTransposedHomPoisson_homSemidirect_iff`,
    `Papers.arxiv_2106_03277.homSemidirect_isHomPairHom_inl`,
    `Papers.arxiv_2106_03277.homSemidirect_isHomPairHom_fst`,
    `Papers.arxiv_2106_03277.homSemidirect_isHomIdeal_ker_fst`.
  - Ex 2.40 (`lines 892–895`): `Papers.arxiv_2106_03277.ex2_40_regular_counterexample`,
    `LinearMap.IsTransposedHomPoisson.isTransposedHomPoissonRep_regular`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_regular_iff`.
  - Thm 2.41 (`lines 896–932`): `LinearMap.IsTransposedHomPoissonRep.dual`,
    `LinearMap.isTransposedHomPoissonRep_dual_iff`,
    `Papers.arxiv_2106_03277.IsTransposedHomPoissonRep.dual_rep`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_rep_iff`,
    `Papers.arxiv_2106_03277.IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect_dual`,
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_semidirect_dual_iff`,
    `Papers.arxiv_2106_03277.thm2_41_printed_counterexample`.
  - Ex 2.42 (`lines 933–935`): `Papers.arxiv_2106_03277.ex2_42_regular_counterexample`,
    `Papers.arxiv_2106_03277.ex2_42_dual_regular_counterexample`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_regular_id_iff`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_regular_id_charZero_iff`.
  - Thm 2.43 (`lines 936–971`): `LinearMap.IsTransposedHomPoissonMatchedPair`,
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_bicrossed`,
    `Papers.arxiv_2106_03277.isTransposedHomPoisson_bicrossed_iff`,
    `LinearMap.IsTransposedHomPoissonMatchedPair.isTransposedHomPoisson_bicrossed`,
    `LinearMap.isTransposedHomPoisson_homBicrossed_iff`,
    `Papers.arxiv_2106_03277.homBicrossed_isHomPairHom_inl`,
    `Papers.arxiv_2106_03277.homBicrossed_isHomPairHom_inr`,
    `Papers.arxiv_2106_03277.thm2_43_missing_rep_counterexample`,
    `Papers.arxiv_2106_03277.thm2_43_printed_index_typos_counterexample`.

## Formalization Notes

1. **Thm 2.11 (``, `lines 401, 405`)**: `\eqref{comm1}` prints `\beta(x)`
   and `\eqref{comm3}` prints `\alpha(a)` where `\beta(a)` and `\alpha(x)` are required (not
   even well-typed unless `A = B`, and false even when `A = B`:
   `Papers.arxiv_2106_03277.thm2_11_printed_misprint_counterexample`).
2. **Ex 2.40 (`lines 892–895`)**: the regular representation `(S_\cdot, ad, \alpha, A)` requires
   multiplicativity of both `\mu` and `\{\cdot, \cdot\}` with respect to `\alpha`
   (`Papers.arxiv_2106_03277.ex2_40_regular_counterexample`,
   `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_regular_iff`).
3. **Thm 2.41 (`lines 896–932`)**: `\eqref{isma1l.2}`–`\eqref{isma1ll.1}` omit the dual
   Hom-associative and Hom-Lie compatibility laws, misplace `\beta` and signs, and line 911
   prints `\alpha^*` instead of `\alpha` in the semidirect twist
   (`Papers.arxiv_2106_03277.thm2_41_printed_counterexample`,
   `Papers.arxiv_2106_03277.IsTransposedHomPoissonRep.dual_rep`,
   `Papers.arxiv_2106_03277.IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect_dual`).
4. **Ex 2.42 (`lines 933–935`)**: the regular representation requires multiplicativity, and the
   dual regular representation fails even for `\alpha = \mathrm{id}` unless
   `(3 : \mathbb{N}) \cdot z \cdot \{x, y\} = 0` and `(3 : \mathbb{N}) \cdot \{x \cdot y, z\} = 0`
   (`Papers.arxiv_2106_03277.ex2_42_dual_regular_counterexample`,
   `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_dual_regular_id_iff`).
5. **Thm 2.43 (`lines 936–971`)**: line 938 omits the transposed Hom-Poisson representation
   compatibility conditions for `(s_A, \rho_A)` and `(s_B, \rho_B)`, `\eqref{101}` prints
   `\rho_B` for `\rho_A`, `\eqref{103}` prints `\rho_A(s_A(x)a)\alpha(a)` and
   `\{\alpha(y), s_B(a)y\}_A`, and line 961 writes `l_A, r_A, l_B, r_B` for `s_A, s_B`
   (`Papers.arxiv_2106_03277.thm2_43_missing_rep_counterexample`,
   `Papers.arxiv_2106_03277.thm2_43_printed_index_typos_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03277

open LinearMap

/-! ### 1. Semidirect Products, Scalar Forms, and Split Embeddings -/

section SemidirectSplit
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Semidirect product construction turning `A × V` into a commutative Hom-associative algebra
from a bimodule `(s, β)` of `(μ, α)`. -/
theorem isCommHomAssociative_semidirect_of_bimodule {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hμ : IsCommHomAssociative μ α) (hs : IsHomAssocBimodule μ α s β) :
    IsCommHomAssociative (homSemidirectCommMul μ s) (homSemidirectAlpha α β) :=
  hs.isCommHomAssociative_semidirect hμ

/-- Equivalence between commutative Hom-associative bimodule structures `(s, β)` over `(μ, α)`
and commutative Hom-associative semidirect products on `A × V` under equivariance of `s`. -/
theorem isCommHomAssociative_semidirect_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hμ : IsCommHomAssociative μ α) (heq : ∀ x : A, β ∘ₗ s x = s (α x) ∘ₗ β) :
    IsCommHomAssociative (homSemidirectCommMul μ s) (homSemidirectAlpha α β) ↔
      IsHomAssocBimodule μ α s β :=
  LinearMap.isCommHomAssociative_homSemidirectCommMul_iff hμ heq

/-- Semidirect product construction turning `A × V` into a Hom-Lie algebra from a representation
`(ρ, β)` of `(br, α)`. -/
theorem isHomLieBracket_semidirect_of_rep {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hbr : IsHomLieBracket br α) (hρ : IsHomLieRep br α ρ β) :
    IsHomLieBracket (homSemidirectLieBr br ρ) (homSemidirectAlpha α β) :=
  hρ.isHomLieBracket_semidirect hbr

/-- Equivalence between Hom-Lie representations `(ρ, β)` of `(br, α)` and Hom-Lie semidirect
products on `A × V` under equivariance of `ρ`. -/
theorem isHomLieBracket_semidirect_iff {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hbr : IsHomLieBracket br α) (heq : ∀ x : A, β ∘ₗ ρ x = ρ (α x) ∘ₗ β) :
    IsHomLieBracket (homSemidirectLieBr br ρ) (homSemidirectAlpha α β) ↔
      IsHomLieRep br α ρ β :=
  LinearMap.isHomLieBracket_homSemidirectLieBr_iff hbr heq

/-- Semidirect product construction turning `A × V` into a transposed Hom-Poisson algebra from a
representation `(s, ρ, β)` of `(μ, br, α)`. -/
theorem isTransposedHomPoisson_semidirect_of_rep {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsTransposedHomPoisson μ br α) (hrep : IsTransposedHomPoissonRep μ br α s ρ β) :
    IsTransposedHomPoisson (homSemidirectCommMul μ s) (homSemidirectLieBr br ρ)
      (homSemidirectAlpha α β) :=
  hrep.isTransposedHomPoisson_semidirect h

/-- Equivalence between transposed Hom-Poisson representations `(s, ρ, β)` of `(μ, br, α)` and
transposed Hom-Poisson semidirect products on `A × V` under equivariance of `s` and `ρ`. -/
theorem isTransposedHomPoisson_semidirect_iff {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsTransposedHomPoisson μ br α) (heqs : ∀ x : A, β ∘ₗ s x = s (α x) ∘ₗ β)
    (heqρ : ∀ x : A, β ∘ₗ ρ x = ρ (α x) ∘ₗ β) :
    IsTransposedHomPoisson (homSemidirectCommMul μ s) (homSemidirectLieBr br ρ)
      (homSemidirectAlpha α β) ↔ IsTransposedHomPoissonRep μ br α s ρ β :=
  LinearMap.isTransposedHomPoisson_homSemidirect_iff h heqs heqρ

/-- Characterization of `LinearMap.IsTransposedHomPoissonRep` using `R`-scalar multiplication
by `2`. -/
theorem isTransposedHomPoissonRep_iff_smul_two {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsTransposedHomPoissonRep μ br α s ρ β ↔
      IsHomAssocBimodule μ α s β ∧ IsHomLieRep br α ρ β ∧
        (∀ x y : A, (2 : R) • (s (br x y) ∘ₗ β) = ρ (α x) ∘ₗ s y - ρ (α y) ∘ₗ s x) ∧
        (∀ x y : A, (2 : R) • (s (α x) ∘ₗ ρ y) = ρ (μ x y) ∘ₗ β + ρ (α y) ∘ₗ s x) := by
  simp only [isTransposedHomPoissonRep_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun _ _ ↦ by
      rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul])
    (forall₂_congr fun _ _ ↦ by
      rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul])

/-- Characterization of `LinearMap.IsTransposedHomPoissonRep` when `2` is invertible in `R`
(in particular over any characteristic-zero field). -/
theorem isTransposedHomPoissonRep_iff_invOf_two [Invertible (2 : R)]
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsTransposedHomPoissonRep μ br α s ρ β ↔
      IsHomAssocBimodule μ α s β ∧ IsHomLieRep br α ρ β ∧
        (∀ x y : A, s (br x y) ∘ₗ β = ⅟(2 : R) • (ρ (α x) ∘ₗ s y - ρ (α y) ∘ₗ s x)) ∧
        (∀ x y : A, s (α x) ∘ₗ ρ y = ⅟(2 : R) • (ρ (μ x y) ∘ₗ β + ρ (α y) ∘ₗ s x)) := by
  rw [isTransposedHomPoissonRep_iff_smul_two]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun _ _ ↦ ⟨fun h ↦ by rw [← h, invOf_smul_smul],
      fun h ↦ by rw [h, smul_invOf_smul]⟩)
    (forall₂_congr fun _ _ ↦ ⟨fun h ↦ by rw [← h, invOf_smul_smul],
      fun h ↦ by rw [h, smul_invOf_smul]⟩)

/-- Canonical inclusion `LinearMap.inl R A V` is a Hom-pair morphism into the semidirect product
on `A × V`. -/
theorem homSemidirect_isHomPairHom_inl (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsHomPairHom μ br α (homSemidirectCommMul μ s) (homSemidirectLieBr br ρ)
      (homSemidirectAlpha α β) (LinearMap.inl R A V) := by
  refine ⟨?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext x <;> simp
  · ext <;> simp
  · ext <;> simp

/-- Canonical projection `LinearMap.fst R A V` is a Hom-pair morphism from the semidirect product
on `A × V` onto `A`. -/
theorem homSemidirect_isHomPairHom_fst (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsHomPairHom (homSemidirectCommMul μ s) (homSemidirectLieBr br ρ)
      (homSemidirectAlpha α β) μ br α (LinearMap.fst R A V) := by
  refine ⟨?_, fun p₁ p₂ ↦ ?_, fun p₁ p₂ ↦ ?_⟩
  · ext p <;> simp
  · simp
  · simp

/-- The submodule `{0} × V = LinearMap.ker (LinearMap.fst R A V)` is a Hom-ideal of the
semidirect product on `A × V`. -/
theorem homSemidirect_isHomIdeal_ker_fst (μ br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    Submodule.IsHomIdeal (homSemidirectCommMul μ s) (homSemidirectLieBr br ρ)
      (homSemidirectAlpha α β) (LinearMap.ker (LinearMap.fst R A V)) :=
  (homSemidirect_isHomPairHom_fst μ br α s ρ β).isHomIdeal_ker

/-- The range `A × {0} = LinearMap.range (LinearMap.inl R A V)` is a Hom-subalgebra of the
semidirect product on `A × V`. -/
theorem homSemidirect_isHomSubalgebra_range_inl (μ br : A →ₗ[R] A →ₗ[R] A)
    (α : Module.End R A) (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    Submodule.IsHomSubalgebra (homSemidirectCommMul μ s) (homSemidirectLieBr br ρ)
      (homSemidirectAlpha α β) (LinearMap.range (LinearMap.inl R A V)) := by
  have h := homSemidirect_isHomPairHom_inl μ br α s ρ β
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨α x, h.map_alpha x⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨μ x y, h.map_mul x y⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨br x y, h.map_br x y⟩

end SemidirectSplit

/-! ### 2. Bicrossed Products, Subalgebras, Cross Constructions, and Theorem 2.11 Erratum -/

section BicrossedSubalgebras
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Bicrossed product construction turning `A × B` into a commutative Hom-associative algebra
from a matched pair `(sA, sB)` of commutative Hom-associative algebras `(μA, α)` and `(μB, β)`. -/
theorem isCommHomAssociative_bicrossed {μA : A →ₗ[R] A →ₗ[R] A} {μB : B →ₗ[R] B →ₗ[R] B}
    {α : Module.End R A} {β : Module.End R B}
    {sA : A →ₗ[R] Module.End R B} {sB : B →ₗ[R] Module.End R A}
    (hA : IsCommHomAssociative μA α) (hB : IsCommHomAssociative μB β)
    (hm : IsHomAssocMatchedPair μA μB α β sA sB) :
    IsCommHomAssociative (homBicrossedCommMul μA μB sA sB) (homSemidirectAlpha α β) :=
  hm.isCommHomAssociative_bicrossed hA hB

/-- Equivalence between matched pairs `(sA, sB)` of commutative Hom-associative algebras and
commutative Hom-associative bicrossed products on `A × B` under equivariance of `sA` and `sB`. -/
theorem isCommHomAssociative_bicrossed_iff {μA : A →ₗ[R] A →ₗ[R] A}
    {μB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {sA : A →ₗ[R] Module.End R B} {sB : B →ₗ[R] Module.End R A}
    (hA : IsCommHomAssociative μA α) (hB : IsCommHomAssociative μB β)
    (heqA : ∀ x : A, β ∘ₗ sA x = sA (α x) ∘ₗ β)
    (heqB : ∀ a : B, α ∘ₗ sB a = sB (β a) ∘ₗ α) :
    IsCommHomAssociative (homBicrossedCommMul μA μB sA sB) (homSemidirectAlpha α β) ↔
      IsHomAssocMatchedPair μA μB α β sA sB :=
  LinearMap.isCommHomAssociative_homBicrossedCommMul_iff hA hB heqA heqB

/-- Bicrossed product construction turning `A × B` into a Hom-Lie algebra from a matched pair
`(ρA, ρB)` of Hom-Lie algebras `(brA, α)` and `(brB, β)`. -/
theorem isHomLieBracket_bicrossed {brA : A →ₗ[R] A →ₗ[R] A} {brB : B →ₗ[R] B →ₗ[R] B}
    {α : Module.End R A} {β : Module.End R B}
    {ρA : A →ₗ[R] Module.End R B} {ρB : B →ₗ[R] Module.End R A}
    (hA : IsHomLieBracket brA α) (hB : IsHomLieBracket brB β)
    (hm : IsHomLieMatchedPair brA brB α β ρA ρB) :
    IsHomLieBracket (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) :=
  hm.isHomLieBracket_bicrossed hA hB

/-- Equivalence between matched pairs `(ρA, ρB)` of Hom-Lie algebras and Hom-Lie bicrossed
products on `A × B` under equivariance of `ρA` and `ρB`. -/
theorem isHomLieBracket_bicrossed_iff {brA : A →ₗ[R] A →ₗ[R] A}
    {brB : B →ₗ[R] B →ₗ[R] B} {α : Module.End R A} {β : Module.End R B}
    {ρA : A →ₗ[R] Module.End R B} {ρB : B →ₗ[R] Module.End R A}
    (hA : IsHomLieBracket brA α) (hB : IsHomLieBracket brB β)
    (heqA : ∀ x : A, β ∘ₗ ρA x = ρA (α x) ∘ₗ β)
    (heqB : ∀ a : B, α ∘ₗ ρB a = ρB (β a) ∘ₗ α) :
    IsHomLieBracket (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) ↔
      IsHomLieMatchedPair brA brB α β ρA ρB :=
  LinearMap.isHomLieBracket_homBicrossedLieBr_iff hA hB heqA heqB

/-- Canonical inclusion `LinearMap.inl R A B` is a Hom-pair morphism from `(μA, brA, α)` into
the bicrossed product on `A × B`. -/
theorem homBicrossed_isHomPairHom_inl (μA brA : A →ₗ[R] A →ₗ[R] A) (μB brB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B)
    (sA ρA : A →ₗ[R] Module.End R B) (sB ρB : B →ₗ[R] Module.End R A) :
    IsHomPairHom μA brA α (homBicrossedCommMul μA μB sA sB)
      (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) (LinearMap.inl R A B) := by
  refine ⟨?_, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext <;> simp

/-- Canonical inclusion `LinearMap.inr R A B` is a Hom-pair morphism from `(μB, brB, β)` into
the bicrossed product on `A × B`. -/
theorem homBicrossed_isHomPairHom_inr (μA brA : A →ₗ[R] A →ₗ[R] A) (μB brB : B →ₗ[R] B →ₗ[R] B)
    (α : Module.End R A) (β : Module.End R B)
    (sA ρA : A →ₗ[R] Module.End R B) (sB ρB : B →ₗ[R] Module.End R A) :
    IsHomPairHom μB brB β (homBicrossedCommMul μA μB sA sB)
      (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) (LinearMap.inr R A B) := by
  refine ⟨?_, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> ext <;> simp

/-- The embedded subalgebras `A × {0}` and `{0} × B` span `A × B`. -/
theorem homBicrossed_sup_range_eq_top :
    LinearMap.range (LinearMap.inl R A B) ⊔ LinearMap.range (LinearMap.inr R A B) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, a⟩ _
  rw [show (x, a) = LinearMap.inl R A B x + LinearMap.inr R A B a from by ext <;> simp]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨a, rfl⟩

/-- The embedded subalgebras `A × {0}` and `{0} × B` intersect trivially in `A × B`. -/
theorem homBicrossed_disjoint_range :
    Disjoint (LinearMap.range (LinearMap.inl R A B)) (LinearMap.range (LinearMap.inr R A B)) := by
  rw [Submodule.disjoint_def]
  rintro ⟨x, a⟩ ⟨x', hx⟩ ⟨a', ha⟩
  simp only [LinearMap.inl_apply, Prod.mk.injEq] at hx
  simp only [LinearMap.inr_apply, Prod.mk.injEq] at ha
  ext
  · exact ha.1.symm
  · exact hx.2.symm

end BicrossedSubalgebras

section ProductAndCross
variable {R A₁ A₂ B₁ B₂ : Type*} [CommRing R]
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]

/-- Componentwise bilinear product `((x₁, x₂), (y₁, y₂)) ↦ (μ₁ x₁ y₁, μ₂ x₂ y₂)` on `A₁ × A₂`. -/
def prodPairMul (μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    (A₁ × A₂) →ₗ[R] (A₁ × A₂) →ₗ[R] (A₁ × A₂) :=
  LinearMap.mk₂ R (fun p q ↦ (μ₁ p.1 q.1, μ₂ p.2 q.2))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)

theorem prodPairMul_def (μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂)
    (p q : A₁ × A₂) : prodPairMul μ₁ μ₂ p q = (μ₁ p.1 q.1, μ₂ p.2 q.2) := rfl

@[simp, grind =] theorem prodPairMul_apply (μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (p q : A₁ × A₂) :
    prodPairMul μ₁ μ₂ p q = (μ₁ p.1 q.1, μ₂ p.2 q.2) := rfl

/-- Cross-factor action `(b₁, b₂) ↦ (a₁, a₂) ↦ (f b₂ a₁, 0)` lifting `B₂ →ₗ[R] End R A₁`
to `(B₁ × B₂) →ₗ[R] End R (A₁ × A₂)`. -/
def crossActionFst (f : B₂ →ₗ[R] Module.End R A₁) :
    (B₁ × B₂) →ₗ[R] Module.End R (A₁ × A₂) :=
  LinearMap.mk₂ R (fun b a ↦ (f b.2 a.1, (0 : A₂)))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)

theorem crossActionFst_def (f : B₂ →ₗ[R] Module.End R A₁) (b : B₁ × B₂) (a : A₁ × A₂) :
    crossActionFst f b a = (f b.2 a.1, (0 : A₂)) := rfl

@[simp, grind =] theorem crossActionFst_apply (f : B₂ →ₗ[R] Module.End R A₁)
    (b : B₁ × B₂) (a : A₁ × A₂) :
    crossActionFst f b a = (f b.2 a.1, (0 : A₂)) := rfl

/-- Cross-factor action `(a₁, a₂) ↦ (b₁, b₂) ↦ (0, g a₁ b₂)` lifting `A₁ →ₗ[R] End R B₂`
to `(A₁ × A₂) →ₗ[R] End R (B₁ × B₂)`. -/
def crossActionSnd (g : A₁ →ₗ[R] Module.End R B₂) :
    (A₁ × A₂) →ₗ[R] Module.End R (B₁ × B₂) :=
  LinearMap.mk₂ R (fun a b ↦ ((0 : B₁), g a.1 b.2))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)

theorem crossActionSnd_def (g : A₁ →ₗ[R] Module.End R B₂) (a : A₁ × A₂) (b : B₁ × B₂) :
    crossActionSnd g a b = ((0 : B₁), g a.1 b.2) := rfl

@[simp, grind =] theorem crossActionSnd_apply (g : A₁ →ₗ[R] Module.End R B₂)
    (a : A₁ × A₂) (b : B₁ × B₂) :
    crossActionSnd g a b = ((0 : B₁), g a.1 b.2) := rfl

/-- Componentwise action `((a₁, a₂), (b₁, b₂)) ↦ (f₁ a₁ b₁, f₂ a₂ b₂)` on `B₁ × B₂`. -/
def prodPairAction (f₁ : A₁ →ₗ[R] Module.End R B₁) (f₂ : A₂ →ₗ[R] Module.End R B₂) :
    (A₁ × A₂) →ₗ[R] Module.End R (B₁ × B₂) :=
  LinearMap.mk₂ R (fun a b ↦ (f₁ a.1 b.1, f₂ a.2 b.2))
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)

theorem prodPairAction_def (f₁ : A₁ →ₗ[R] Module.End R B₁) (f₂ : A₂ →ₗ[R] Module.End R B₂)
    (a : A₁ × A₂) (b : B₁ × B₂) :
    prodPairAction f₁ f₂ a b = (f₁ a.1 b.1, f₂ a.2 b.2) := rfl

@[simp, grind =] theorem prodPairAction_apply (f₁ : A₁ →ₗ[R] Module.End R B₁)
    (f₂ : A₂ →ₗ[R] Module.End R B₂) (a : A₁ × A₂) (b : B₁ × B₂) :
    prodPairAction f₁ f₂ a b = (f₁ a.1 b.1, f₂ a.2 b.2) := rfl

private lemma isCommHomAssociative_prodPair {μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {α₁ : Module.End R A₁} {μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsCommHomAssociative μ₁ α₁) (h₂ : IsCommHomAssociative μ₂ α₂) :
    IsCommHomAssociative (prodPairMul μ₁ μ₂) (homSemidirectAlpha α₁ α₂) :=
  ⟨fun p q ↦ by ext <;> simp [h₁.comm, h₂.comm],
    fun p q r ↦ by ext <;> simp [h₁.assoc, h₂.assoc]⟩

private lemma isHomLieBracket_prodPair {br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {α₁ : Module.End R A₁} {br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsHomLieBracket br₁ α₁) (h₂ : IsHomLieBracket br₂ α₂) :
    IsHomLieBracket (prodPairMul br₁ br₂) (homSemidirectAlpha α₁ α₂) :=
  ⟨fun p q ↦ by
      ext
      · simp only [prodPairMul_apply, Prod.fst_neg]; exact h₁.skew p.1 q.1
      · simp only [prodPairMul_apply, Prod.snd_neg]; exact h₂.skew p.2 q.2,
    fun p q r ↦ by
      ext
      · simp only [cyclicSum_apply, prodPairMul_apply, homSemidirectAlpha_apply, Prod.fst_add,
          Prod.fst_zero]
        exact h₁.jacobi p.1 q.1 r.1
      · simp only [cyclicSum_apply, prodPairMul_apply, homSemidirectAlpha_apply, Prod.snd_add,
          Prod.snd_zero]
        exact h₂.jacobi p.2 q.2 r.2⟩

/-- Product of two transposed Hom-Poisson algebras is transposed Hom-Poisson. -/
theorem isTransposedHomPoisson_prodPair {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {α₁ : Module.End R A₁} {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsTransposedHomPoisson μ₁ br₁ α₁) (h₂ : IsTransposedHomPoisson μ₂ br₂ α₂) :
    IsTransposedHomPoisson (prodPairMul μ₁ μ₂) (prodPairMul br₁ br₂)
      (homSemidirectAlpha α₁ α₂) :=
  ⟨isCommHomAssociative_prodPair h₁.1 h₂.1, isHomLieBracket_prodPair h₁.2.1 h₂.2.1,
    fun p q r ↦ by
      ext
      · simp only [prodPairMul_apply, homSemidirectAlpha_apply, Prod.smul_fst, Prod.fst_add]
        exact h₁.transposedHomLeibniz p.1 q.1 r.1
      · simp only [prodPairMul_apply, homSemidirectAlpha_apply, Prod.smul_snd, Prod.snd_add]
        exact h₂.transposedHomLeibniz p.2 q.2 r.2⟩

private lemma isHomAssocMatchedPair_prodPair
    {μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    {ν₁ : B₁ →ₗ[R] B₁ →ₗ[R] B₁} {ν₂ : B₂ →ₗ[R] B₂ →ₗ[R] B₂}
    {α₁ : Module.End R A₁} {α₂ : Module.End R A₂}
    {β₁ : Module.End R B₁} {β₂ : Module.End R B₂}
    {s₁ : A₁ →ₗ[R] Module.End R B₁} {s₂ : A₂ →ₗ[R] Module.End R B₂}
    {t₁ : B₁ →ₗ[R] Module.End R A₁} {t₂ : B₂ →ₗ[R] Module.End R A₂}
    (hm₁ : IsHomAssocMatchedPair μ₁ ν₁ α₁ β₁ s₁ t₁)
    (hm₂ : IsHomAssocMatchedPair μ₂ ν₂ α₂ β₂ s₂ t₂) :
    IsHomAssocMatchedPair (prodPairMul μ₁ μ₂) (prodPairMul ν₁ ν₂)
      (homSemidirectAlpha α₁ α₂) (homSemidirectAlpha β₁ β₂)
      (prodPairAction s₁ s₂) (prodPairAction t₁ t₂) := by
  refine ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a ↦ ?_⟩,
      fun x a b ↦ ?_, fun x a b ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_⟩
  · ext b <;> simp [hm₁.1.map_mul, hm₂.1.map_mul]
  · ext b <;> simp [hm₁.1.beta_apply, hm₂.1.beta_apply]
  · ext x <;> simp [hm₁.2.1.map_mul, hm₂.2.1.map_mul]
  · ext x <;> simp [hm₁.2.1.beta_apply, hm₂.2.1.beta_apply]
  · ext <;> simp [hm₁.2.2.1 x.1 a.1 b.1, hm₂.2.2.1 x.2 a.2 b.2]
  · ext <;> simp [hm₁.2.2.2.1 x.1 a.1 b.1, hm₂.2.2.2.1 x.2 a.2 b.2]
  · ext <;> simp [hm₁.2.2.2.2.1 x.1 y.1 a.1, hm₂.2.2.2.2.1 x.2 y.2 a.2]
  · ext <;> simp [hm₁.2.2.2.2.2 x.1 y.1 a.1, hm₂.2.2.2.2.2 x.2 y.2 a.2]

private lemma isHomAssocMatchedPair_cross {μ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {μ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {ν₁ : B₁ →ₗ[R] B₁ →ₗ[R] B₁} {ν₂ : B₂ →ₗ[R] B₂ →ₗ[R] B₂}
    {α₁ : Module.End R A₁} {α₂ : Module.End R A₂}
    {β₁ : Module.End R B₁} {β₂ : Module.End R B₂}
    {s₁₂ : A₁ →ₗ[R] Module.End R B₂} {s₂₁ : B₂ →ₗ[R] Module.End R A₁}
    (hm : IsHomAssocMatchedPair μ₁ ν₂ α₁ β₂ s₁₂ s₂₁) :
    IsHomAssocMatchedPair (prodPairMul μ₁ μ₂) (prodPairMul ν₁ ν₂)
      (homSemidirectAlpha α₁ α₂) (homSemidirectAlpha β₁ β₂)
      (crossActionSnd s₁₂) (crossActionFst s₂₁) := by
  refine ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a ↦ ?_⟩,
      fun x a b ↦ ?_, fun x a b ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_⟩
  · ext b <;> simp [hm.1.map_mul]
  · ext b <;> simp [hm.1.beta_apply]
  · ext x <;> simp [hm.2.1.map_mul]
  · ext x <;> simp [hm.2.1.beta_apply]
  · ext <;> simp [hm.2.2.1 x.1 a.2 b.2]
  · ext <;> simp [hm.2.2.2.1 x.1 a.2 b.2]
  · ext <;> simp [hm.2.2.2.2.1 x.1 y.1 a.2]
  · ext <;> simp [hm.2.2.2.2.2 x.1 y.1 a.2]

private lemma isHomLieMatchedPair_cross {br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {nbr₁ : B₁ →ₗ[R] B₁ →ₗ[R] B₁} {nbr₂ : B₂ →ₗ[R] B₂ →ₗ[R] B₂}
    {α₁ : Module.End R A₁} {α₂ : Module.End R A₂}
    {β₁ : Module.End R B₁} {β₂ : Module.End R B₂}
    {ρ₁₂ : A₁ →ₗ[R] Module.End R B₂} {ρ₂₁ : B₂ →ₗ[R] Module.End R A₁}
    (hm : IsHomLieMatchedPair br₁ nbr₂ α₁ β₂ ρ₁₂ ρ₂₁) :
    IsHomLieMatchedPair (prodPairMul br₁ br₂) (prodPairMul nbr₁ nbr₂)
      (homSemidirectAlpha α₁ α₂) (homSemidirectAlpha β₁ β₂)
      (crossActionSnd ρ₁₂) (crossActionFst ρ₂₁) := by
  refine ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a ↦ ?_⟩,
      fun x y a ↦ ?_, fun x a b ↦ ?_⟩
  · ext b <;> simp [hm.1.map_br]
  · ext b <;> simp [hm.1.beta_apply]
  · ext x <;> simp [hm.2.1.map_br]
  · ext x <;> simp [hm.2.1.beta_apply]
  · ext <;> simp [hm.2.2.1 x.1 y.1 a.2]
  · ext <;> simp [hm.2.2.2 x.1 a.2 b.2]

private lemma isTransposedHomPoissonRep_cross_snd {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {α₁ : Module.End R A₁} {α₂ : Module.End R A₂}
    {β₁ : Module.End R B₁} {β₂ : Module.End R B₂}
    {s₁₂ ρ₁₂ : A₁ →ₗ[R] Module.End R B₂}
    (h : IsTransposedHomPoissonRep μ₁ br₁ α₁ s₁₂ ρ₁₂ β₂)
    (μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) :
    IsTransposedHomPoissonRep (prodPairMul μ₁ μ₂) (prodPairMul br₁ br₂)
      (homSemidirectAlpha α₁ α₂) (crossActionSnd (B₁ := B₁) s₁₂)
      (crossActionSnd (B₁ := B₁) ρ₁₂) (homSemidirectAlpha β₁ β₂) := by
  refine ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x ↦ ?_⟩,
      fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext b <;> simp [h.1.map_mul]
  · ext b <;> simp [h.1.beta_apply]
  · ext b <;> simp [h.2.1.map_br]
  · ext b <;> simp [h.2.1.beta_apply]
  · ext b <;> simp [h.two_nsmul_br_apply]
  · ext b <;> simp [h.two_nsmul_mul_apply]

private lemma isTransposedHomPoissonRep_cross_fst {μ₂ br₂ : B₂ →ₗ[R] B₂ →ₗ[R] B₂}
    {α₁ : Module.End R A₁} {α₂ : Module.End R A₂}
    {β₁ : Module.End R B₁} {β₂ : Module.End R B₂}
    {s₂₁ ρ₂₁ : B₂ →ₗ[R] Module.End R A₁}
    (h : IsTransposedHomPoissonRep μ₂ br₂ β₂ s₂₁ ρ₂₁ α₁)
    (μ₁ br₁ : B₁ →ₗ[R] B₁ →ₗ[R] B₁) :
    IsTransposedHomPoissonRep (prodPairMul μ₁ μ₂) (prodPairMul br₁ br₂)
      (homSemidirectAlpha β₁ β₂) (crossActionFst (A₂ := A₂) s₂₁)
      (crossActionFst (A₂ := A₂) ρ₂₁) (homSemidirectAlpha α₁ α₂) := by
  refine ⟨⟨fun a b ↦ ?_, fun a ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a ↦ ?_⟩,
      fun a b ↦ ?_, fun a b ↦ ?_⟩
  · ext x <;> simp [h.1.map_mul]
  · ext x <;> simp [h.1.beta_apply]
  · ext x <;> simp [h.2.1.map_br]
  · ext x <;> simp [h.2.1.beta_apply]
  · ext x <;> simp [h.two_nsmul_br_apply]
  · ext x <;> simp [h.two_nsmul_mul_apply]

/-- Lifting a transposed Hom-Poisson matched pair between `A₁` and `B₂` across product algebras
`A₁ × A₂` and `B₁ × B₂` via `crossActionSnd` and `crossActionFst`. -/
theorem isTransposedHomPoissonMatchedPair_cross
    {μ₁ br₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {μ₂ br₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    {ν₁ nbr₁ : B₁ →ₗ[R] B₁ →ₗ[R] B₁} {ν₂ nbr₂ : B₂ →ₗ[R] B₂ →ₗ[R] B₂}
    {α₁ : Module.End R A₁} {α₂ : Module.End R A₂}
    {β₁ : Module.End R B₁} {β₂ : Module.End R B₂}
    {s₁₂ ρ₁₂ : A₁ →ₗ[R] Module.End R B₂} {s₂₁ ρ₂₁ : B₂ →ₗ[R] Module.End R A₁}
    (hm : IsTransposedHomPoissonMatchedPair μ₁ br₁ ν₂ nbr₂ α₁ β₂ s₁₂ ρ₁₂ s₂₁ ρ₂₁) :
    IsTransposedHomPoissonMatchedPair (prodPairMul μ₁ μ₂) (prodPairMul br₁ br₂)
      (prodPairMul ν₁ ν₂) (prodPairMul nbr₁ nbr₂)
      (homSemidirectAlpha α₁ α₂) (homSemidirectAlpha β₁ β₂)
      (crossActionSnd s₁₂) (crossActionSnd ρ₁₂)
      (crossActionFst s₂₁) (crossActionFst ρ₂₁) := by
  refine ⟨isTransposedHomPoissonRep_cross_snd hm.1 μ₂ br₂,
    isTransposedHomPoissonRep_cross_fst hm.2.1 ν₁ nbr₁,
    isHomAssocMatchedPair_cross hm.2.2.1, isHomLieMatchedPair_cross hm.2.2.2.1,
    fun x a b ↦ ?_, fun x a b ↦ ?_, fun x y a ↦ ?_, fun x y a ↦ ?_⟩
  · ext <;> simp [hm.2.2.2.2.1 x.1 a.2 b.2]
  · ext <;> simp [hm.2.2.2.2.2.1 x.1 a.2 b.2]
  · ext <;> simp [hm.2.2.2.2.2.2.1 x.1 y.1 a.2]
  · ext <;> simp [hm.2.2.2.2.2.2.2 x.1 y.1 a.2]

end ProductAndCross

section Thm211Erratum
/-- Literal printed matched-pair equations from `main.tex` lines 400–408 when `A = B`,
preserving the misprints `β x` in `\eqref{comm1}` and `α a` in `\eqref{comm3}`. -/
def IsPrintedHomAssocMatchedPair {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (μA μB : A →ₗ[R] A →ₗ[R] A) (α β : Module.End R A)
    (sA sB : A →ₗ[R] Module.End R A) : Prop :=
  IsHomAssocBimodule μA α sA β ∧ IsHomAssocBimodule μB β sB α ∧
    (∀ x a b, sA (α x) (μB a b) = μB (β a) (sA x b) + sA (sB b x) (β x)) ∧
    (∀ x a b, μB (sA x a) (β b) + sA (sB a x) (β b) = μB (β a) (sA x b) + sA (sB b x) (β a)) ∧
    (∀ x y a, sB (β a) (μA x y) = μA (α x) (sB a y) + sB (sA y a) (α a)) ∧
    (∀ x y a, μA (sB a x) (α y) + sB (sA x a) (α y) = μA (α x) (sB a y) + sB (sA y a) (α x))

theorem isPrintedHomAssocMatchedPair_def {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (μA μB : A →ₗ[R] A →ₗ[R] A) (α β : Module.End R A)
    (sA sB : A →ₗ[R] Module.End R A) :
    IsPrintedHomAssocMatchedPair μA μB α β sA sB =
      (IsHomAssocBimodule μA α sA β ∧ IsHomAssocBimodule μB β sB α ∧
        (∀ x a b, sA (α x) (μB a b) = μB (β a) (sA x b) + sA (sB b x) (β x)) ∧
        (∀ x a b,
          μB (sA x a) (β b) + sA (sB a x) (β b) = μB (β a) (sA x b) + sA (sB b x) (β a)) ∧
        (∀ x y a, sB (β a) (μA x y) = μA (α x) (sB a y) + sB (sA y a) (α a)) ∧
        (∀ x y a,
          μA (sB a x) (α y) + sB (sA x a) (α y) = μA (α x) (sB a y) + sB (sA y a) (α x))) := rfl

@[simp, grind =] theorem isPrintedHomAssocMatchedPair_iff {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] {μA μB : A →ₗ[R] A →ₗ[R] A} {α β : Module.End R A}
    {sA sB : A →ₗ[R] Module.End R A} :
    IsPrintedHomAssocMatchedPair μA μB α β sA sB ↔
      IsHomAssocBimodule μA α sA β ∧ IsHomAssocBimodule μB β sB α ∧
        (∀ x a b, sA (α x) (μB a b) = μB (β a) (sA x b) + sA (sB b x) (β x)) ∧
        (∀ x a b,
          μB (sA x a) (β b) + sA (sB a x) (β b) = μB (β a) (sA x b) + sA (sB b x) (β a)) ∧
        (∀ x y a, sB (β a) (μA x y) = μA (α x) (sB a y) + sB (sA y a) (α a)) ∧
        (∀ x y a,
          μA (sB a x) (α y) + sB (sA x a) (α y) = μA (α x) (sB a y) + sB (sA y a) (α x)) :=
  Iff.rfl

/-- **Theorem 2.11 (``) erratum counterexample on `A = B`**:
over any nontrivial commutative ring `R` (in particular over any algebraically closed field of
characteristic `0`), on `(Fin 3 → R) × (Fin 3 → R)` the direct product of `matchedWitness` and
its swapped matched pair gives a valid `LinearMap.IsHomAssocMatchedPair` whose bicrossed product
is commutative Hom-associative, yet both literal misprints `\eqref{comm1}` (`β x`) and
`\eqref{comm3}` (`α a`) fail. -/
theorem thm2_11_printed_misprint_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    let μ := prodPairMul (repWitnessMul R) (repWitnessMul R)
    let α := homSemidirectAlpha (repWitnessAlpha R) (repWitnessAlpha R)
    let sA := prodPairAction (matchedWitnessSA R) (matchedWitnessSB R)
    let sB := prodPairAction (matchedWitnessSB R) (matchedWitnessSA R)
    IsCommHomAssociative μ α ∧
      IsHomAssocMatchedPair μ μ α α sA sB ∧
      IsCommHomAssociative (homBicrossedCommMul μ μ sA sB) (homSemidirectAlpha α α) ∧
      (∃ x a b, sA (α x) (μ a b) ≠ μ (α a) (sA x b) + sA (sB b x) (α x)) ∧
      (∃ x y a, sB (α a) (μ x y) ≠ μ (α x) (sB a y) + sB (sA y a) (α a)) ∧
      ¬ IsPrintedHomAssocMatchedPair μ μ α α sA sB := by
  have hm0 := (isHomPreLiePoissonMatchedPair_witness R).1.2.2.1
  have hmSwap : IsHomAssocMatchedPair (repWitnessMul R) (repWitnessMul R) (repWitnessAlpha R)
      (repWitnessAlpha R) (matchedWitnessSB R) (matchedWitnessSA R) :=
    ⟨hm0.2.1, hm0.1, fun x a b ↦ hm0.2.2.2.2.1 a b x, fun x a b ↦ hm0.2.2.2.2.2 a b x,
      fun x y a ↦ hm0.2.2.1 a x y, fun x y a ↦ hm0.2.2.2.1 a x y⟩
  have hrep := (isHomPreLiePoisson_repWitness R).1.1
  have hprod := isCommHomAssociative_prodPair hrep hrep
  have hm := isHomAssocMatchedPair_prodPair hm0 hmSwap
  let e₀ : Fin 3 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → R := fun i ↦ if i = 1 then 1 else 0
  refine ⟨hprod, hm, hm.isCommHomAssociative_bicrossed hprod hprod,
    ⟨(e₀, 0), (e₁, 0), (e₀, 0), fun h ↦ ?_⟩,
    ⟨(0, e₁), (0, e₀), (0, e₀), fun h ↦ ?_⟩, fun hp ↦ ?_⟩
  · have hv := congrFun (congrArg Prod.fst h) 1; simp [e₀, e₁] at hv
  · have hv := congrFun (congrArg Prod.snd h) 1; simp [e₀, e₁] at hv
  · have hv := congrFun (congrArg Prod.fst (hp.2.2.1 (e₀, 0) (e₁, 0) (e₀, 0))) 1
    simp [e₀, e₁] at hv

end Thm211Erratum

/-! ### 3. Regular Representation: Example 2.40 Erratum & Sharp Repair -/

section Ex240Regular
/-- **Example 2.40 counterexample**: over any nontrivial commutative ring `R` (in particular over
any algebraically closed field of characteristic `0`),
`(nonMultPreLieMul R, commBracket (nonMultPreLieAst R), nonMultPreLieAlpha R)` is a transposed
Hom-Poisson algebra, yet both operations fail multiplicativity and its regular action fails
`LinearMap.IsTransposedHomPoissonRep`. -/
theorem ex2_40_regular_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    IsTransposedHomPoisson (nonMultPreLieMul R) (commBracket (nonMultPreLieAst R))
        (nonMultPreLieAlpha R) ∧
      ¬ IsMultiplicativeHomAlg (nonMultPreLieMul R) (nonMultPreLieAlpha R) ∧
      ¬ IsMultiplicativeHomAlg (commBracket (nonMultPreLieAst R)) (nonMultPreLieAlpha R) ∧
      ¬ IsTransposedHomPoissonRep (nonMultPreLieMul R) (commBracket (nonMultPreLieAst R))
        (nonMultPreLieAlpha R) (leftAction (nonMultPreLieMul R))
        (leftAction (commBracket (nonMultPreLieAst R))) (nonMultPreLieAlpha R) := by
  have htp := (isHomPreLiePoisson_nonMultPreLie R).isTransposedHomPoisson_commBracket
  have hnm := nonMultPreLie_not_multiplicative R
  have hna := (nonMultPreLie_not_isHomAssocBimodule_regular R).2
  refine ⟨htp, hnm.1, fun hbr ↦ ?_, fun hrep ↦ hna hrep.isHomAssocBimodule⟩
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → R := fun i ↦ if i = 1 then 1 else 0
  have hv := congrFun (hbr e₀ e₁) 1
  simp [commBracket_apply, e₀, e₁] at hv

/-- **Repaired Example 2.40**: for any transposed Hom-Poisson algebra `(μ, br, α)`, the regular
action `(leftAction μ, leftAction br, α)` is a transposed Hom-Poisson representation if and only
if both `μ` and `br` are multiplicative with respect to `α`. -/
theorem isTransposedHomPoissonRep_regular_iff {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsTransposedHomPoisson μ br α) :
    IsTransposedHomPoissonRep μ br α (leftAction μ) (leftAction br) α ↔
      IsMultiplicativeHomAlg μ α ∧ IsMultiplicativeHomAlg br α :=
  ⟨fun hr ↦ ⟨fun x y ↦ hr.isHomAssocBimodule.beta_apply x y,
      fun x y ↦ hr.isHomLieRep.beta_apply x y⟩,
    fun ⟨hμ, hbr⟩ ↦ h.isTransposedHomPoissonRep_regular hμ hbr⟩

end Ex240Regular

/-! ### 4. Dual Representations, Semidirect Product, and Theorem 2.41 / Example 2.42 -/

section Thm241AndEx242
/-- Dual representation construction on `Module.Dual R V` under the six dual compatibility
identities, with associative action `Module.Dual.transpose ∘ₗ s = -dualNegTrans s` and Hom-Lie
action `dualNegTrans ρ`. -/
theorem IsTransposedHomPoissonRep.dual_rep
    {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (hs_eq : ∀ x : A, β ∘ₗ s (α x) = s x ∘ₗ β)
    (hρ_eq : ∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β)
    (hs_alg : ∀ x y : A, β ∘ₗ s (μ x y) = s y ∘ₗ s (α x))
    (hρ_alg : ∀ x y : A, -(β ∘ₗ ρ (br x y)) = ρ y ∘ₗ ρ (α x) - ρ x ∘ₗ ρ (α y))
    (htp₁ : ∀ x y : A, (2 : ℕ) • (β ∘ₗ s (br x y)) = s x ∘ₗ ρ (α y) - s y ∘ₗ ρ (α x))
    (htp₂ : ∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = β ∘ₗ ρ (μ x y) + s x ∘ₗ ρ (α y)) :
    IsTransposedHomPoissonRep μ br α (Module.Dual.transpose ∘ₗ s) (dualNegTrans ρ)
      (Module.Dual.transpose β) := by
  have heq : (Module.Dual.transpose ∘ₗ s : A →ₗ[R] Module.End R (Module.Dual R V)) =
      -dualNegTrans s := by
    ext x u v
    exact (neg_dualNegTrans_apply_apply s x u v).symm
  rw [heq]
  exact LinearMap.IsTransposedHomPoissonRep.dual hs_eq hρ_eq hs_alg hρ_alg htp₁ htp₂

/-- Equivalence characterizing when `(Module.Dual.transpose ∘ₗ s, dualNegTrans ρ, transpose β)`
is a transposed Hom-Poisson representation on `Module.Dual K V` over a field `K`. -/
theorem isTransposedHomPoissonRep_dual_rep_iff {K A V : Type*} [Field K] [AddCommGroup A]
    [Module K A] [AddCommGroup V] [Module K V]
    {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {s ρ : A →ₗ[K] Module.End K V} {β : Module.End K V} :
    IsTransposedHomPoissonRep μ br α (Module.Dual.transpose ∘ₗ s) (dualNegTrans ρ)
        (Module.Dual.transpose β) ↔
      (∀ x : A, β ∘ₗ s (α x) = s x ∘ₗ β) ∧
        (∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β) ∧
        (∀ x y : A, β ∘ₗ s (μ x y) = s y ∘ₗ s (α x)) ∧
        (∀ x y : A, -(β ∘ₗ ρ (br x y)) = ρ y ∘ₗ ρ (α x) - ρ x ∘ₗ ρ (α y)) ∧
        (∀ x y : A, (2 : ℕ) • (β ∘ₗ s (br x y)) = s x ∘ₗ ρ (α y) - s y ∘ₗ ρ (α x)) ∧
        (∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = β ∘ₗ ρ (μ x y) + s x ∘ₗ ρ (α y)) := by
  have heq : (Module.Dual.transpose ∘ₗ s : A →ₗ[K] Module.End K (Module.Dual K V)) =
      -dualNegTrans s := by
    ext x u v
    exact (neg_dualNegTrans_apply_apply s x u v).symm
  rw [heq]
  exact LinearMap.isTransposedHomPoissonRep_dual_iff

section DualSemidirect
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- **Repaired Theorem 2.41 (dual semidirect product)**: under the six sharp dual compatibility
identities, `(A × Module.Dual R V)` carries a transposed Hom-Poisson algebra structure with
actions `(Module.Dual.transpose ∘ₗ s, dualNegTrans ρ)` — where `(Module.Dual.transpose ∘ₗ s) x u v =
u (s x v) = (-dualNegTrans s) x u v` — and twist `homSemidirectAlpha α (transpose β)` (repairing
the printed `α^*` on `main.tex` line 911). -/
theorem IsTransposedHomPoissonRep.isTransposedHomPoisson_semidirect_dual
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V}
    (h : IsTransposedHomPoisson μ br α)
    (hs_eq : ∀ x : A, β ∘ₗ s (α x) = s x ∘ₗ β)
    (hρ_eq : ∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β)
    (hs_alg : ∀ x y : A, β ∘ₗ s (μ x y) = s y ∘ₗ s (α x))
    (hρ_alg : ∀ x y : A, -(β ∘ₗ ρ (br x y)) = ρ y ∘ₗ ρ (α x) - ρ x ∘ₗ ρ (α y))
    (htp₁ : ∀ x y : A, (2 : ℕ) • (β ∘ₗ s (br x y)) = s x ∘ₗ ρ (α y) - s y ∘ₗ ρ (α x))
    (htp₂ : ∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = β ∘ₗ ρ (μ x y) + s x ∘ₗ ρ (α y)) :
    IsTransposedHomPoisson
      (homSemidirectCommMul μ (Module.Dual.transpose ∘ₗ s))
      (homSemidirectLieBr br (dualNegTrans ρ))
      (homSemidirectAlpha α (Module.Dual.transpose β)) := by
  have hdual := IsTransposedHomPoissonRep.dual hs_eq hρ_eq hs_alg hρ_alg htp₁ htp₂
  have hrep : IsTransposedHomPoissonRep μ br α (Module.Dual.transpose ∘ₗ s) (dualNegTrans ρ)
      (Module.Dual.transpose β) := by
    convert hdual using 3
    refine LinearMap.ext fun x ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    exact (neg_dualNegTrans_apply_apply s x u v).symm
  exact hrep.isTransposedHomPoisson_semidirect h

end DualSemidirect

/-- Dual semidirect product equivalence over a field `K` under dual equivariance. -/
theorem isTransposedHomPoisson_semidirect_dual_iff {K A V : Type*} [Field K] [AddCommGroup A]
    [Module K A] [AddCommGroup V] [Module K V]
    {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {s ρ : A →ₗ[K] Module.End K V} {β : Module.End K V}
    (h : IsTransposedHomPoisson μ br α)
    (hs_eq : ∀ x : A, β ∘ₗ s (α x) = s x ∘ₗ β)
    (hρ_eq : ∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β) :
    IsTransposedHomPoisson
        (homSemidirectCommMul μ (Module.Dual.transpose ∘ₗ s))
        (homSemidirectLieBr br (dualNegTrans ρ))
        (homSemidirectAlpha α (Module.Dual.transpose β)) ↔
      (∀ x y : A, β ∘ₗ s (μ x y) = s y ∘ₗ s (α x)) ∧
        (∀ x y : A, -(β ∘ₗ ρ (br x y)) = ρ y ∘ₗ ρ (α x) - ρ x ∘ₗ ρ (α y)) ∧
        (∀ x y : A, (2 : ℕ) • (β ∘ₗ s (br x y)) = s x ∘ₗ ρ (α y) - s y ∘ₗ ρ (α x)) ∧
        (∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = β ∘ₗ ρ (μ x y) + s x ∘ₗ ρ (α y)) := by
  have heqs : ∀ x : A, Module.Dual.transpose β ∘ₗ (Module.Dual.transpose ∘ₗ s) x =
      (Module.Dual.transpose ∘ₗ s) (α x) ∘ₗ Module.Dual.transpose β := fun x ↦ by
    ext u v
    simp only [LinearMap.comp_apply, Module.Dual.transpose_apply]
    exact (congrArg u (LinearMap.congr_fun (hs_eq x) v)).symm
  have heqρ : ∀ x : A, Module.Dual.transpose β ∘ₗ dualNegTrans ρ x =
      dualNegTrans ρ (α x) ∘ₗ Module.Dual.transpose β := fun x ↦ by
    ext u v
    simp only [LinearMap.comp_apply, Module.Dual.transpose_apply, dualNegTrans_apply_apply]
    exact congrArg (-u) (LinearMap.congr_fun (hρ_eq x) v).symm
  rw [isTransposedHomPoisson_homSemidirect_iff h heqs heqρ]
  constructor
  · intro hrep
    rcases (isTransposedHomPoissonRep_dual_iff (s := s) (ρ := ρ) (β := β)).mp (by
      convert hrep using 3
      refine LinearMap.ext fun x ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
      exact neg_dualNegTrans_apply_apply s x u v) with ⟨_, _, h3, h4, h5, h6⟩
    exact ⟨h3, h4, h5, h6⟩
  · rintro ⟨h3, h4, h5, h6⟩
    have hdual := IsTransposedHomPoissonRep.dual hs_eq hρ_eq h3 h4 h5 h6
    convert hdual using 3
    refine LinearMap.ext fun x ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    exact (neg_dualNegTrans_apply_apply s x u v).symm

/-- Literal four printed conditions `\eqref{isma1l.2}`–`\eqref{isma1ll.1}` from `main.tex`
lines 906–908. -/
def IsPrintedDualCompat {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (μ br : A →ₗ[R] A →ₗ[R] A)
    (α : Module.End R A) (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) : Prop :=
  (∀ x y : A, (2 : ℕ) • (s (br x y) ∘ₗ β) = s y ∘ₗ ρ (α x) - s x ∘ₗ ρ (α y)) ∧
    (∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = ρ (μ x y) ∘ₗ β + s x ∘ₗ ρ (α y)) ∧
    (∀ x : A, β ∘ₗ s x = s x ∘ₗ β) ∧
    (∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β)

theorem isPrintedDualCompat_def {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] (μ br : A →ₗ[R] A →ₗ[R] A)
    (α : Module.End R A) (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V) :
    IsPrintedDualCompat μ br α s ρ β =
      ((∀ x y : A, (2 : ℕ) • (s (br x y) ∘ₗ β) = s y ∘ₗ ρ (α x) - s x ∘ₗ ρ (α y)) ∧
        (∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = ρ (μ x y) ∘ₗ β + s x ∘ₗ ρ (α y)) ∧
        (∀ x : A, β ∘ₗ s x = s x ∘ₗ β) ∧
        (∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β)) := rfl

@[simp, grind =] theorem isPrintedDualCompat_iff {R A V : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup V] [Module R V] {μ br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} :
    IsPrintedDualCompat μ br α s ρ β ↔
      (∀ x y : A, (2 : ℕ) • (s (br x y) ∘ₗ β) = s y ∘ₗ ρ (α x) - s x ∘ₗ ρ (α y)) ∧
        (∀ x y : A, (2 : ℕ) • (ρ y ∘ₗ s (α x)) = ρ (μ x y) ∘ₗ β + s x ∘ₗ ρ (α y)) ∧
        (∀ x : A, β ∘ₗ s x = s x ∘ₗ β) ∧
        (∀ x : A, β ∘ₗ ρ (α x) = ρ x ∘ₗ β) := Iff.rfl

section Thm241Witness
variable (R : Type*) [CommRing R]

/-- Projection `(x₀, x₁) ↦ (x₀, 0)` on `Fin 2 → R`. -/
def dualNilAlpha : Module.End R (Fin 2 → R) where
  toFun x i := match i with | 0 => x 0 | 1 => 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

theorem dualNilAlpha_def (x : Fin 2 → R) :
    dualNilAlpha R x = fun i ↦ match i with | 0 => x 0 | 1 => 0 := rfl

@[simp, grind =] theorem dualNilAlpha_apply (x : Fin 2 → R) (i : Fin 2) :
    dualNilAlpha R x i = match i with | 0 => x 0 | 1 => 0 := rfl

/-- Associative action `(x, y) ↦ (v₀, v₁, v₂, v₃) ↦ (y₀ v₁ + y₁ v₀, 0, 0, 0)` on `Fin 4 → R`. -/
def thm241S : ((Fin 2 → R) × (Fin 2 → R)) →ₗ[R] Module.End R (Fin 4 → R) :=
  LinearMap.mk₂ R
    (fun a v i ↦ match i with | 0 => a.2 0 * v 1 + a.2 1 * v 0 | 1 => 0 | 2 => 0 | 3 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

theorem thm241S_def (a : (Fin 2 → R) × (Fin 2 → R)) (v : Fin 4 → R) :
    thm241S R a v = fun i ↦ match i with
      | 0 => a.2 0 * v 1 + a.2 1 * v 0 | 1 => 0 | 2 => 0 | 3 => 0 := rfl

@[simp, grind =] theorem thm241S_apply (a : (Fin 2 → R) × (Fin 2 → R)) (v : Fin 4 → R) (i : Fin 4) :
    thm241S R a v i = match i with
      | 0 => a.2 0 * v 1 + a.2 1 * v 0 | 1 => 0 | 2 => 0 | 3 => 0 := rfl

/-- Hom-Lie action `(x, y) ↦ (v₀, v₁, v₂, v₃) ↦ (0, 0, 0, x₀ v₃)` on `Fin 4 → R`. -/
def thm241Rho : ((Fin 2 → R) × (Fin 2 → R)) →ₗ[R] Module.End R (Fin 4 → R) :=
  LinearMap.mk₂ R
    (fun a v i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => a.1 0 * v 3)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

theorem thm241Rho_def (a : (Fin 2 → R) × (Fin 2 → R)) (v : Fin 4 → R) :
    thm241Rho R a v = fun i ↦ match i with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => a.1 0 * v 3 := rfl

@[simp, grind =] theorem thm241Rho_apply (a : (Fin 2 → R) × (Fin 2 → R)) (v : Fin 4 → R)
    (i : Fin 4) : thm241Rho R a v i = match i with
      | 0 => 0 | 1 => 0 | 2 => 0 | 3 => a.1 0 * v 3 := rfl

/-- Twisting projection `(v₀, v₁, v₂, v₃) ↦ (0, 0, v₂, 0)` on `Fin 4 → R`. -/
def thm241Beta : Module.End R (Fin 4 → R) where
  toFun v i := match i with | 0 => 0 | 1 => 0 | 2 => v 2 | 3 => 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

theorem thm241Beta_def (v : Fin 4 → R) :
    thm241Beta R v = fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => v 2 | 3 => 0 := rfl

@[simp, grind =] theorem thm241Beta_apply (v : Fin 4 → R) (i : Fin 4) :
    thm241Beta R v i = match i with | 0 => 0 | 1 => 0 | 2 => v 2 | 3 => 0 := rfl
end Thm241Witness

/-- **Theorem 2.41 counterexample**: over any nontrivial commutative ring `R` (in particular
over any algebraically closed field of characteristic `0`), there exists a finite-rank transposed
Hom-Poisson algebra `(A, μ, br, α)` and a representation `(s, ρ, β, V)` — with all six maps
`μ, br, α, s, ρ, β` nonzero — satisfying all four printed conditions
`\eqref{isma1l.2}`–`\eqref{isma1ll.1}` (`IsPrintedDualCompat`), yet
`(Module.Dual.transpose ∘ₗ s, dualNegTrans ρ, transpose β)` (i.e. `(-s*, ρ*, β*)`) fails
`IsTransposedHomPoissonRep`. -/
theorem thm2_41_printed_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    let μ := prodPairMul (dualNumMul R) (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R))
    let br := prodPairMul (dualNumBracket R) (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R))
    let α := homSemidirectAlpha (-LinearMap.id : Module.End R (Fin 2 → R)) (dualNilAlpha R)
    let s := thm241S R
    let ρ := thm241Rho R
    let β := thm241Beta R
    μ ≠ 0 ∧ br ≠ 0 ∧ α ≠ 0 ∧ s ≠ 0 ∧ ρ ≠ 0 ∧ β ≠ 0 ∧
      IsTransposedHomPoisson μ br α ∧
      IsTransposedHomPoissonRep μ br α s ρ β ∧
      IsPrintedDualCompat μ br α s ρ β ∧
      ¬ IsTransposedHomPoissonRep μ br α (Module.Dual.transpose ∘ₗ s) (dualNegTrans ρ)
        (Module.Dual.transpose β) := by
  have htp0 : IsTransposedHomPoisson (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) 0
      (dualNilAlpha R) :=
    ⟨⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩, ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
      fun _ _ _ ↦ by simp⟩
  have htp := isTransposedHomPoisson_prodPair (isTransposedHomPoisson_dualNum R) htp0
  have hrep : IsTransposedHomPoissonRep
      (prodPairMul (dualNumMul R) (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)))
      (prodPairMul (dualNumBracket R) (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)))
      (homSemidirectAlpha (-LinearMap.id : Module.End R (Fin 2 → R)) (dualNilAlpha R))
      (thm241S R) (thm241Rho R) (thm241Beta R) := by
    refine ⟨⟨fun a b ↦ ?_, fun a ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a ↦ ?_⟩,
        fun a b ↦ ?_, fun a b ↦ ?_⟩ <;> ext v i <;> fin_cases i <;>
      first | (simp; done) | (simp; ring)
  have hprt : IsPrintedDualCompat
      (prodPairMul (dualNumMul R) (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)))
      (prodPairMul (dualNumBracket R) (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)))
      (homSemidirectAlpha (-LinearMap.id : Module.End R (Fin 2 → R)) (dualNilAlpha R))
      (thm241S R) (thm241Rho R) (thm241Beta R) := by
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩ <;>
      ext v i <;> fin_cases i <;> simp
  let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → R := fun i ↦ if i = 1 then 1 else 0
  let v₁ : Fin 4 → R := fun i ↦ if i = 1 then 1 else 0
  let v₂ : Fin 4 → R := fun i ↦ if i = 2 then 1 else 0
  let v₃ : Fin 4 → R := fun i ↦ if i = 3 then 1 else 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
      htp, hrep, hprt, fun hdual ↦ ?_⟩
  · have hv := congrFun (congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (e₀, 0))
      (e₀, 0))) 0
    simp [e₀] at hv
  · have hv := congrFun (congrArg Prod.fst (LinearMap.congr_fun (LinearMap.congr_fun h (e₀, 0))
      (e₁, 0))) 1
    simp [e₀, e₁] at hv
  · have hv := congrFun (congrArg Prod.fst (LinearMap.congr_fun h (e₀, 0))) 0
    simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h (0, e₀)) v₁) 0
    simp [e₀, v₁] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h (e₀, 0)) v₃) 3
    simp [e₀, v₃] at hv
  · have hv := congrFun (LinearMap.congr_fun h v₂) 2
    simp [v₂] at hv
  · let u : Module.Dual R (Fin 4 → R) := LinearMap.proj 0
    have hmul := LinearMap.congr_fun (hdual.isHomAssocBimodule.map_mul (0, e₀) (0, e₁) u) v₁
    simp only [prodPairMul_apply, LinearMap.zero_apply, map_zero,
      homSemidirectAlpha_apply, LinearMap.comp_apply, Module.Dual.transpose_apply,
      u, e₀, e₁, v₁] at hmul
    simp at hmul

/-- **Example 2.42 counterexample (a)**: the regular representation fails without multiplicativity.
-/
theorem ex2_42_regular_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    IsTransposedHomPoisson (nonMultPreLieMul R) (commBracket (nonMultPreLieAst R))
        (nonMultPreLieAlpha R) ∧
      ¬ IsTransposedHomPoissonRep (nonMultPreLieMul R) (commBracket (nonMultPreLieAst R))
        (nonMultPreLieAlpha R) (leftAction (nonMultPreLieMul R))
        (leftAction (commBracket (nonMultPreLieAst R))) (nonMultPreLieAlpha R) :=
  ⟨(ex2_40_regular_counterexample R).1, (ex2_40_regular_counterexample R).2.2.2⟩

/-- **Example 2.42 counterexample (b)**: over any characteristic-zero field `K` (in particular any
algebraically closed field of characteristic `0`), `(dualNumMul K, dualNumBracket K, LinearMap.id)`
is a multiplicative transposed Hom-Poisson algebra whose regular representation is a
representation, yet its dual regular representation fails `IsTransposedHomPoissonRep`. -/
theorem ex2_42_dual_regular_counterexample (K : Type*) [Field K] [CharZero K] :
    IsTransposedHomPoisson (dualNumMul K) (dualNumBracket K) LinearMap.id ∧
      IsMultiplicativeHomAlg (dualNumMul K) LinearMap.id ∧
      IsMultiplicativeHomAlg (dualNumBracket K) LinearMap.id ∧
      IsTransposedHomPoissonRep (dualNumMul K) (dualNumBracket K) LinearMap.id
        (leftAction (dualNumMul K)) (leftAction (dualNumBracket K)) LinearMap.id ∧
      ¬ IsTransposedHomPoissonRep (dualNumMul K) (dualNumBracket K) LinearMap.id
        (Module.Dual.transpose ∘ₗ leftAction (dualNumMul K))
        (dualNegTrans (leftAction (dualNumBracket K)))
        (Module.Dual.transpose (LinearMap.id : Module.End K (Fin 2 → K))) := by
  have hμ : IsCommHomAssociative (dualNumMul K) LinearMap.id :=
    ⟨fun x y ↦ by ext i; fin_cases i <;> simp <;> ring,
      fun x y z ↦ by ext i; fin_cases i <;> simp <;> ring⟩
  have hD : IsHomDerivation (dualNumMul K) LinearMap.id (dualNumDeriv K) :=
    ⟨rfl, fun x y ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)⟩
  have htp : IsTransposedHomPoisson (dualNumMul K) (dualNumBracket K) LinearMap.id := by
    rw [dualNumBracket_def]; exact hμ.isTransposedHomPoisson_homWronskianBracket hD
  refine ⟨htp, isMultiplicativeHomAlg_id _, isMultiplicativeHomAlg_id _,
    dualNum_regular_isTransposedHomPoissonRep K, fun hbad ↦ ?_⟩
  apply dualNum_regular_dual_not_isTransposedHomPoissonRep K three_ne_zero
  convert hbad using 3
  refine LinearMap.ext fun x ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  exact neg_dualNegTrans_apply_apply (leftAction (dualNumMul K)) x u v

/-- **Repaired Example 2.42 (untwisted `α = id` dual regular representation)**: when `2` is
invertible in a field `K`, the dual of the regular representation of a transposed Poisson algebra
`(μ, br, LinearMap.id)` is a representation if and only if
`(3 : ℕ) • μ z (br x y) = 0 ∧ (3 : ℕ) • br (μ x y) z = 0` for all `x, y, z : A`. -/
theorem isTransposedHomPoissonRep_dual_regular_id_iff {K A : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup A] [Module K A] {μ br : A →ₗ[K] A →ₗ[K] A}
    (h : IsTransposedHomPoisson μ br LinearMap.id) :
    IsTransposedHomPoissonRep μ br LinearMap.id
        (Module.Dual.transpose ∘ₗ leftAction μ) (dualNegTrans (leftAction br))
        (Module.Dual.transpose (LinearMap.id : Module.End K A)) ↔
      ∀ x y z : A, (3 : ℕ) • μ z (br x y) = 0 ∧ (3 : ℕ) • br (μ x y) z = 0 := by
  constructor
  · intro hrep
    rcases (isTransposedHomPoissonRep_dual_iff (μ := μ) (br := br) (α := LinearMap.id)
        (s := leftAction μ) (ρ := leftAction br) (β := LinearMap.id)).mp (by
      convert hrep using 3
      refine LinearMap.ext fun x ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
      exact neg_dualNegTrans_apply_apply (leftAction μ) x u v) with ⟨_, _, _, _, h5, h6⟩
    have hm3 : ∀ a b c : A, (3 : ℕ) • μ c (br a b) = 0 := fun a b c ↦ by
      have e5 := LinearMap.congr_fun (h5 a b) c
      simp only [LinearMap.id_comp, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, leftAction_apply] at e5
      have hcyc := h.cyclic_mul_apply a b c
      simp only [LinearMap.id_apply] at hcyc
      rw [show (3 : ℕ) • μ c (br a b) = (2 : ℕ) • μ (br a b) c + μ c (br a b) by
        rw [h.1.comm c (br a b), show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul], e5]
      calc μ a (br b c) - μ b (br a c) + μ c (br a b)
          = μ a (br b c) + μ b (br c a) + μ c (br a b) := by
            rw [h.2.1.skew a c, map_neg]; abel
        _ = 0 := hcyc
    intro x y z
    have e6 := LinearMap.congr_fun (h6 x y) z
    simp only [LinearMap.id_comp, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.comp_apply, leftAction_apply] at e6
    have htl := h.transposedHomLeibniz y z x
    simp only [LinearMap.id_apply] at htl
    have hb3 : (3 : ℕ) • br (μ x y) z = 0 := by
      have hsub : (3 : ℕ) • br (μ x y) z - (3 : ℕ) • μ x (br y z) = 0 := by
        calc (3 : ℕ) • br (μ x y) z - (3 : ℕ) • μ x (br y z)
            = ((br (μ x y) z + μ x (br y z)) - (2 : ℕ) • br y (μ x z)) +
                (2 : ℕ) • (br (μ x y) z + br y (μ x z) - (2 : ℕ) • μ x (br y z)) := by
              rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]
              simp only [two_nsmul, smul_add, smul_sub]; abel
          _ = 0 := by rw [← e6, sub_self, zero_add, ← htl, sub_self, smul_zero]
      rw [hm3 y z x, sub_zero] at hsub
      exact hsub
    exact ⟨hm3 x y z, hb3⟩
  · intro h0
    have hdual := IsTransposedHomPoissonRep.dual (μ := μ) (br := br) (α := LinearMap.id)
        (s := leftAction μ) (ρ := leftAction br) (β := LinearMap.id)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    · convert hdual using 3
      refine LinearMap.ext fun x ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
      exact (neg_dualNegTrans_apply_apply (leftAction μ) x u v).symm
    · ext z
      simp only [LinearMap.id_comp, LinearMap.id_apply, LinearMap.comp_apply, leftAction_apply]
      rw [h.1.comm x y]
      simpa [LinearMap.id_apply] using h.1.assoc y x z
    · ext z
      simp only [LinearMap.id_comp, LinearMap.id_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply]
      have hj := h.2.1.jacobi_leibniz x y z
      simp only [LinearMap.id_apply] at hj
      rw [hj]; abel
    · ext z
      simp only [LinearMap.id_comp, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply]
      have hcyc := h.cyclic_mul_apply x y z
      simp only [LinearMap.id_apply] at hcyc
      have hm3 := (h0 x y z).1
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul] at hm3
      have h2m : (2 : ℕ) • μ (br x y) z = -μ z (br x y) := by
        rw [h.1.comm (br x y) z]; exact eq_neg_of_add_eq_zero_left hm3
      rw [h2m, h.2.1.skew x z, map_neg, sub_neg_eq_add]
      exact (eq_neg_of_add_eq_zero_right (by rw [← hcyc]; abel)).symm
    · ext z
      simp only [LinearMap.id_comp, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.add_apply, leftAction_apply]
      have htl := h.transposedHomLeibniz y z x
      simp only [LinearMap.id_apply] at htl
      have hb3 := (h0 x y z).2
      have hm3 := (h0 y z x).1
      have h2br : (2 : ℕ) • br y (μ x z) =
          (4 : ℕ) • μ x (br y z) - (2 : ℕ) • br (μ x y) z := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, mul_nsmul, htl, smul_add]; abel
      rw [h2br, ← sub_eq_zero]
      calc (4 : ℕ) • μ x (br y z) - (2 : ℕ) • br (μ x y) z - (br (μ x y) z + μ x (br y z))
          = (3 : ℕ) • μ x (br y z) - (3 : ℕ) • br (μ x y) z := by
            rw [show (4 : ℕ) = 1 + 3 from rfl, add_nsmul, one_nsmul,
              show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
            simp only [two_nsmul]; abel
        _ = 0 := by rw [hm3, hb3, sub_self]

/-- **Repaired Example 2.42 in characteristic `0`**: over any field `K` of characteristic `0`,
the dual of the regular representation of an untwisted transposed Poisson algebra `(μ, br, id)`
is a representation if and only if `(μ, br, id)` is also an ordinary Poisson algebra (i.e.,
`μ z (br x y) = 0` and `br (μ x y) z = 0` identically). -/
theorem isTransposedHomPoissonRep_dual_regular_id_charZero_iff {K A : Type*} [Field K] [CharZero K]
    [AddCommGroup A] [Module K A] {μ br : A →ₗ[K] A →ₗ[K] A}
    (h : IsTransposedHomPoisson μ br LinearMap.id) :
    IsTransposedHomPoissonRep μ br LinearMap.id
        (Module.Dual.transpose ∘ₗ leftAction μ) (dualNegTrans (leftAction br))
        (Module.Dual.transpose (LinearMap.id : Module.End K A)) ↔
      ∀ x y z : A, μ z (br x y) = 0 ∧ br (μ x y) z = 0 := by
  have hi2 : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [isTransposedHomPoissonRep_dual_regular_id_iff h]
  refine forall₃_congr fun x y z ↦ and_congr ?_ ?_
  · exact ⟨fun hn ↦ by
        have h3 : (3 : K) • μ z (br x y) = 0 := by
          rw [← Nat.cast_ofNat (n := 3) (R := K), Nat.cast_smul_eq_nsmul]; exact hn
        exact (smul_eq_zero.mp h3).resolve_left three_ne_zero,
      fun hz ↦ by rw [hz, smul_zero]⟩
  · exact ⟨fun hn ↦ by
        have h3 : (3 : K) • br (μ x y) z = 0 := by
          rw [← Nat.cast_ofNat (n := 3) (R := K), Nat.cast_smul_eq_nsmul]; exact hn
        exact (smul_eq_zero.mp h3).resolve_left three_ne_zero,
      fun hz ↦ by rw [hz, smul_zero]⟩

end Thm241AndEx242

/-! ### 5. Matched Pairs of Transposed Hom-Poisson Algebras and Theorem 2.43 Errata -/

section Thm243Errata
/-- Bicrossed product construction turning `A × B` into a transposed Hom-Poisson algebra from a
matched pair `(sA, ρA, sB, ρB)` of transposed Hom-Poisson algebras `(μA, brA, α)` and
`(μB, brB, β)`. -/
theorem isTransposedHomPoisson_bicrossed {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {μA brA : A →ₗ[R] A →ₗ[R] A} {μB brB : B →ₗ[R] B →ₗ[R] B}
    {α : Module.End R A} {β : Module.End R B}
    {sA ρA : A →ₗ[R] Module.End R B} {sB ρB : B →ₗ[R] Module.End R A}
    (hA : IsTransposedHomPoisson μA brA α) (hB : IsTransposedHomPoisson μB brB β)
    (hm : IsTransposedHomPoissonMatchedPair μA brA μB brB α β sA ρA sB ρB) :
    IsTransposedHomPoisson (homBicrossedCommMul μA μB sA sB)
      (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) :=
  hm.isTransposedHomPoisson_bicrossed hA hB

/-- Equivalence between matched pairs `(sA, ρA, sB, ρB)` of transposed Hom-Poisson algebras and
transposed Hom-Poisson bicrossed products on `A × B` under equivariance of `sA`, `ρA`, `sB`, and
`ρB`. -/
theorem isTransposedHomPoisson_bicrossed_iff {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {μA brA : A →ₗ[R] A →ₗ[R] A} {μB brB : B →ₗ[R] B →ₗ[R] B}
    {α : Module.End R A} {β : Module.End R B}
    {sA ρA : A →ₗ[R] Module.End R B} {sB ρB : B →ₗ[R] Module.End R A}
    (hA : IsTransposedHomPoisson μA brA α) (hB : IsTransposedHomPoisson μB brB β)
    (heqsA : ∀ x : A, β ∘ₗ sA x = sA (α x) ∘ₗ β)
    (heqρA : ∀ x : A, β ∘ₗ ρA x = ρA (α x) ∘ₗ β)
    (heqsB : ∀ a : B, α ∘ₗ sB a = sB (β a) ∘ₗ α)
    (heqρB : ∀ a : B, α ∘ₗ ρB a = ρB (β a) ∘ₗ α) :
    IsTransposedHomPoisson (homBicrossedCommMul μA μB sA sB)
        (homBicrossedLieBr brA brB ρA ρB) (homSemidirectAlpha α β) ↔
      IsTransposedHomPoissonMatchedPair μA brA μB brB α β sA ρA sB ρB :=
  LinearMap.isTransposedHomPoisson_homBicrossed_iff hA hB heqsA heqρA heqsB heqρB

/-- Literal printed matched-pair conditions from Theorem 2.43 (`main.tex` lines 937–957) when
`A = B`: omits `IsTransposedHomPoissonRep` on each factor and preserves the printed typos in
`\eqref{101}` (`ρB (sB a x) (β b)`) and `\eqref{103}` (`ρA (sA x a) (α a)` and
`brA (α y) (sB a y)`). -/
def IsPrintedTransposedHomPoissonMatchedPair {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (μA brA μB brB : A →ₗ[R] A →ₗ[R] A) (α β : Module.End R A)
    (sA ρA sB ρB : A →ₗ[R] Module.End R A) : Prop :=
  IsHomAssocMatchedPair μA μB α β sA sB ∧ IsHomLieMatchedPair brA brB α β ρA ρB ∧
    (∀ x a b, (2 : ℕ) • sA (α x) (brB a b) =
      ρB (sB a x) (β b) + brB (sA x a) (β b) - ρA (sB b x) (β a) + brB (β a) (sA x b)) ∧
    (∀ x a b, (2 : ℕ) • μB (β a) (ρA x b) - (2 : ℕ) • sA (ρB b x) (β a) =
      brB (sA x a) (β b) + ρA (sB a x) (β b) + ρA (α x) (μB a b)) ∧
    (∀ x y a, (2 : ℕ) • sB (β a) (brA x y) =
      ρA (sA x a) (α a) + brA (sB a x) (α y) - ρB (sA y a) (α x) + brA (α y) (sB a y)) ∧
    (∀ x y a, (2 : ℕ) • μA (α x) (ρB a y) - (2 : ℕ) • sB (ρA y a) (α x) =
      brA (sB a x) (α y) + ρB (sA x a) (α y) + ρB (β a) (μA x y))

theorem isPrintedTransposedHomPoissonMatchedPair_def {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (μA brA μB brB : A →ₗ[R] A →ₗ[R] A) (α β : Module.End R A)
    (sA ρA sB ρB : A →ₗ[R] Module.End R A) :
    IsPrintedTransposedHomPoissonMatchedPair μA brA μB brB α β sA ρA sB ρB =
      (IsHomAssocMatchedPair μA μB α β sA sB ∧ IsHomLieMatchedPair brA brB α β ρA ρB ∧
        (∀ x a b, (2 : ℕ) • sA (α x) (brB a b) =
          ρB (sB a x) (β b) + brB (sA x a) (β b) - ρA (sB b x) (β a) + brB (β a) (sA x b)) ∧
        (∀ x a b, (2 : ℕ) • μB (β a) (ρA x b) - (2 : ℕ) • sA (ρB b x) (β a) =
          brB (sA x a) (β b) + ρA (sB a x) (β b) + ρA (α x) (μB a b)) ∧
        (∀ x y a, (2 : ℕ) • sB (β a) (brA x y) =
          ρA (sA x a) (α a) + brA (sB a x) (α y) - ρB (sA y a) (α x) + brA (α y) (sB a y)) ∧
        (∀ x y a, (2 : ℕ) • μA (α x) (ρB a y) - (2 : ℕ) • sB (ρA y a) (α x) =
          brA (sB a x) (α y) + ρB (sA x a) (α y) + ρB (β a) (μA x y))) := rfl

@[simp, grind =] theorem isPrintedTransposedHomPoissonMatchedPair_iff {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] {μA brA μB brB : A →ₗ[R] A →ₗ[R] A} {α β : Module.End R A}
    {sA ρA sB ρB : A →ₗ[R] Module.End R A} :
    IsPrintedTransposedHomPoissonMatchedPair μA brA μB brB α β sA ρA sB ρB ↔
      IsHomAssocMatchedPair μA μB α β sA sB ∧ IsHomLieMatchedPair brA brB α β ρA ρB ∧
        (∀ x a b, (2 : ℕ) • sA (α x) (brB a b) =
          ρB (sB a x) (β b) + brB (sA x a) (β b) - ρA (sB b x) (β a) + brB (β a) (sA x b)) ∧
        (∀ x a b, (2 : ℕ) • μB (β a) (ρA x b) - (2 : ℕ) • sA (ρB b x) (β a) =
          brB (sA x a) (β b) + ρA (sB a x) (β b) + ρA (α x) (μB a b)) ∧
        (∀ x y a, (2 : ℕ) • sB (β a) (brA x y) =
          ρA (sA x a) (α a) + brA (sB a x) (α y) - ρB (sA y a) (α x) + brA (α y) (sB a y)) ∧
        (∀ x y a, (2 : ℕ) • μA (α x) (ρB a y) - (2 : ℕ) • sB (ρA y a) (α x) =
          brA (sB a x) (α y) + ρB (sA x a) (α y) + ρB (β a) (μA x y)) := Iff.rfl

/-- **Theorem 2.43 counterexample (missing representation hypotheses)**: over any nontrivial
commutative ring `R` (in particular over any algebraically closed field of characteristic `0`),
`(dualNumMul R, dualNumBracket R, id)` and `(0, 0, id)` on `Fin 2 → R` satisfy
`IsPrintedTransposedHomPoissonMatchedPair` (and all four repaired equations), yet the bicrossed
product fails `IsTransposedHomPoisson` because `(0, leftAction (dualNumBracket R), id)` is not a
transposed Hom-Poisson representation. -/
theorem thm2_43_missing_rep_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    IsTransposedHomPoisson (dualNumMul R) (dualNumBracket R) LinearMap.id ∧
      IsTransposedHomPoisson (0 : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) 0
        LinearMap.id ∧
      IsPrintedTransposedHomPoissonMatchedPair (dualNumMul R) (dualNumBracket R) 0 0
        LinearMap.id LinearMap.id 0 (leftAction (dualNumBracket R)) 0 0 ∧
      ¬ IsTransposedHomPoisson (homBicrossedCommMul (dualNumMul R) 0 0 0)
        (homBicrossedLieBr (dualNumBracket R) 0 (leftAction (dualNumBracket R)) 0)
        (homSemidirectAlpha (LinearMap.id : Module.End R (Fin 2 → R)) LinearMap.id) := by
  have h := thpMatchedNeg_not_isTransposedHomPoissonRep R
  refine ⟨h.1, h.2.1, ⟨h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
    h.2.2.2.2.2.2.2⟩

/-- **Theorem 2.43 counterexample (printed index typos in `\eqref{101}` and `\eqref{103}`)**:
over any nontrivial commutative ring `R` (in particular over any algebraically closed field of
characteristic `0`), on `A = B = (Fin 3 → R) × (Fin 3 → R)` the cross-lifted
`isTransposedHomPoissonMatchedPair_witness` gives a valid
`LinearMap.IsTransposedHomPoissonMatchedPair` whose bicrossed product is transposed Hom-Poisson,
yet both literal `\eqref{101}` (`ρB` for `ρA`) and literal `\eqref{103}`
(`ρA (sA x a) (α a)` and `brA (α y) (sB a y)`) fail. -/
theorem thm2_43_printed_index_typos_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    let μ := prodPairMul (repWitnessMul R) (repWitnessMul R)
    let br := prodPairMul (commBracket (repWitnessAst R)) (commBracket (repWitnessAst R))
    let α := homSemidirectAlpha (repWitnessAlpha R) (repWitnessAlpha R)
    let sA := crossActionSnd (B₁ := Fin 3 → R) (matchedWitnessSA R)
    let ρA := crossActionSnd (B₁ := Fin 3 → R) (matchedWitnessLA R - 0)
    let sB := crossActionFst (A₂ := Fin 3 → R) (matchedWitnessSB R)
    let ρB := crossActionFst (A₂ := Fin 3 → R) (matchedWitnessLB R - 0)
    IsTransposedHomPoisson μ br α ∧
      IsTransposedHomPoissonMatchedPair μ br μ br α α sA ρA sB ρB ∧
      IsTransposedHomPoisson (homBicrossedCommMul μ μ sA sB)
        (homBicrossedLieBr br br ρA ρB) (homSemidirectAlpha α α) ∧
      (∃ x a b, (2 : ℕ) • sA (α x) (br a b) ≠
        ρB (sB a x) (α b) + br (sA x a) (α b) - ρA (sB b x) (α a) + br (α a) (sA x b)) ∧
      (∃ x y a, (2 : ℕ) • sB (α a) (br x y) ≠
        ρA (sA x a) (α a) + br (sB a x) (α y) - ρB (sA y a) (α x) + br (α y) (sB a y)) ∧
      ¬ IsPrintedTransposedHomPoissonMatchedPair μ br μ br α α sA ρA sB ρB := by
  have hm0 := isTransposedHomPoissonMatchedPair_witness R
  have htp0 := (isHomPreLiePoisson_repWitness R).1.isTransposedHomPoisson_commBracket
  have htp := isTransposedHomPoisson_prodPair htp0 htp0
  have hm := isTransposedHomPoissonMatchedPair_cross
    (A₂ := Fin 3 → R) (B₁ := Fin 3 → R) (μ₂ := repWitnessMul R)
    (br₂ := commBracket (repWitnessAst R)) (ν₁ := repWitnessMul R)
    (nbr₁ := commBracket (repWitnessAst R))
    (α₂ := repWitnessAlpha R) (β₁ := repWitnessAlpha R) hm0
  let e₀ : Fin 3 → R := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → R := fun i ↦ if i = 1 then 1 else 0
  refine ⟨htp, hm, hm.isTransposedHomPoisson_bicrossed htp htp,
    ⟨(e₀, 0), (0, e₀), (0, e₁), fun h ↦ ?_⟩,
    ⟨(e₀, 0), (e₁, 0), (0, e₀), fun h ↦ ?_⟩, fun hp ↦ ?_⟩
  · have hv : (2 : R) = 1 := by
      have h2 := congrFun (congrArg Prod.snd h) 2; simpa [commBracket_apply, e₀, e₁] using h2
    exact one_ne_zero (add_left_cancel (a := (1 : R)) (by
      rw [add_zero, one_add_one_eq_two]; exact hv))
  · have hv : (2 : R) = 1 := by
      have h2 := congrFun (congrArg Prod.fst h) 2; simpa [commBracket_apply, e₀, e₁] using h2
    exact one_ne_zero (add_left_cancel (a := (1 : R)) (by
      rw [add_zero, one_add_one_eq_two]; exact hv))
  · have hv : (2 : R) = 1 := by
      have h2 := congrFun (congrArg Prod.snd (hp.2.2.1 (e₀, 0) (0, e₀) (0, e₁))) 2
      simpa [commBracket_apply, e₀, e₁] using h2
    exact one_ne_zero (add_left_cancel (a := (1 : R)) (by
      rw [add_zero, one_add_one_eq_two]; exact hv))

end Thm243Errata

end Papers.arxiv_2106_03277
