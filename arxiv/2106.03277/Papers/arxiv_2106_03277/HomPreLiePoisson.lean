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
# Hom-Pre-Lie Poisson Algebras, Bimodules, Twisting, and Matched Pairs (arXiv:2106.03277 Section 4)

Formalization of Section 4 (``, lines 1124–1674) of Ismail Laraiedh and Sergei
Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras and bialgebras*
(`arXiv:2106.03277v1`), building on `PaperLib.Algebra.HomAlgebra.MatchedPair` and specializing
Section 4 results to the paper's ground-field setting (using `[Field K]`, plus `[CharZero K]` where
characteristic zero is actually required), together with compiling counterexamples and sharp
repairs for the Section 4 statement discrepancies.

## Main declarations

- Imported from `PaperLib.Algebra.HomAlgebra`:
  `LinearMap.IsHomPreLie`, `LinearMap.IsHomPreLie.isHomLieBracket_commBracket`,
  `LinearMap.IsHomPreLieBimodule`, `LinearMap.IsHomPreLieBimodule.isHomPreLie_semidirect`,
  `LinearMap.IsHomPreLieBimodule.isHomLieRep_sub`, `LinearMap.IsHomPreLieMatchedPair`,
  `LinearMap.IsHomPreLieMatchedPair.isHomPreLie_bicrossed`,
  `LinearMap.IsHomPreLieMatchedPair.isHomLieMatchedPair_sub`, `LinearMap.IsHomPreLiePoisson`,
  `LinearMap.IsHomPairHom`, `LinearMap.IsHomPreLiePoisson.yauTwist_of_id`,
  `LinearMap.IsHomPairHom.yauTwist`, `LinearMap.IsHomPreLiePoisson.twist_morphism`,
  `LinearMap.IsHomPreLiePoisson.derivedType1`, `LinearMap.IsHomPreLiePoisson.derivedType2`,
  `LinearMap.IsHomPreLiePoisson.homTensor`,
  `LinearMap.IsHomPreLiePoisson.isTransposedHomPoisson_commBracket`,
  `LinearMap.IsHomPreLiePoissonBimodule`,
  `LinearMap.IsHomPreLiePoissonBimodule.isHomPreLiePoisson_semidirect`,
  `LinearMap.IsHomPreLiePoisson.isHomPreLiePoissonBimodule_regular`,
  `LinearMap.IsHomPairHom.isHomPreLiePoissonBimodule_pullback`,
  `LinearMap.IsHomPreLiePoissonBimodule.isTransposedHomPoissonRep_sub`,
  `LinearMap.IsHomPreLiePoissonBimodule.twist`, `LinearMap.IsHomPreLiePoissonBimodule.twist_pow`,
  `LinearMap.IsHomPreLiePoissonMatchedPair`, `LinearMap.isHomPreLiePoisson_homBicrossed_iff`,
  `LinearMap.IsHomPreLiePoissonMatchedPair.isTransposedHomPoissonMatchedPair_sub`.
- New Section 4 specializations, examples, counterexamples, and repairs
  (`Papers.arxiv_2106_03277`):
  - `Papers.arxiv_2106_03277.homLieBracket_commBracket`,
    `Papers.arxiv_2106_03277.isHomPreLie_semidirect_of_bimodule`,
    `Papers.arxiv_2106_03277.isHomLieRep_sub_of_bimodule`,
    `Papers.arxiv_2106_03277.isHomPreLieMatchedPair_bicrossed`,
    `Papers.arxiv_2106_03277.isHomLieMatchedPair_sub_of_homPreLieMatchedPair`.
  - `Papers.arxiv_2106_03277.thm46CounterL`, `Papers.arxiv_2106_03277.thm46CounterR`,
    `Papers.arxiv_2106_03277.thm46Counter_isHomPreLieMatchedPair`,
    `Papers.arxiv_2106_03277.thm46Counter_printed_lie11_fails`.
  - `Papers.arxiv_2106_03277.ex49Mul`, `Papers.arxiv_2106_03277.ex49Ast`,
    `Papers.arxiv_2106_03277.ex49Alpha`, `Papers.arxiv_2106_03277.isHomPreLiePoisson_ex49_iff`,
    `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_ex49_of_ne_zero`,
    `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_ex49_one`.
  - `Papers.arxiv_2106_03277.isHomPairHom_iff_tensorProduct_diagrams`,
    `Papers.arxiv_2106_03277.yauTwist_homPreLiePoisson`,
    `Papers.arxiv_2106_03277.yauTwist_isMultiplicative`,
    `Papers.arxiv_2106_03277.yauTwist_homPairHom`,
    `Papers.arxiv_2106_03277.twist_morphism_homPreLiePoisson`,
    `Papers.arxiv_2106_03277.derivedType1_homPreLiePoisson`,
    `Papers.arxiv_2106_03277.derivedType2_homPreLiePoisson`,
    `Papers.arxiv_2106_03277.homTensor_homPreLiePoisson`,
    `Papers.arxiv_2106_03277.subadjacent_transposedHomPoisson`,
    `Papers.arxiv_2106_03277.subadjacent_diagram_commutes`.
  - `Papers.arxiv_2106_03277.isHomPreLiePoisson_semidirect_of_bimodule`,
    `Papers.arxiv_2106_03277.isHomPreLiePoissonBimodule_regular_iff`,
    `Papers.arxiv_2106_03277.not_isHomPreLiePoissonBimodule_regular_nonMultPreLie`,
    `Papers.arxiv_2106_03277.not_isHomPreLiePoissonBimodule_pullback_nonMultPreLie`,
    `Papers.arxiv_2106_03277.isHomPreLiePoissonBimodule_regular_repaired`,
    `Papers.arxiv_2106_03277.isHomPreLiePoissonBimodule_pullback_repaired`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_sub_of_bimodule`,
    `Papers.arxiv_2106_03277.twist_homPreLiePoissonBimodule`.
  - `Papers.arxiv_2106_03277.cor422Alpha`, `Papers.arxiv_2106_03277.cor422Mul`,
    `Papers.arxiv_2106_03277.isHomPreLiePoisson_cor422`,
    `Papers.arxiv_2106_03277.isHomPreLiePoissonBimodule_cor422_regular`,
    `Papers.arxiv_2106_03277.not_isHomPreLiePoissonBimodule_cor422_p0_q1`,
    `Papers.arxiv_2106_03277.twist_pow_homPreLiePoissonBimodule`.
  - `Papers.arxiv_2106_03277.isHomPreLiePoisson_bicrossed_iff`,
    `Papers.arxiv_2106_03277.isHomPreLiePoisson_bicrossed`,
    `isTransposedHomPoissonMatchedPair_sub_of_homPreLiePoissonMatchedPair`,
    `Papers.arxiv_2106_03277.matchedWitness_printed_eq_matched_pre_fails`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.03277v1`, lines 1124–1674):
- Def 4.1 (lines 1128–1136): `LinearMap.IsHomPreLie`.
- Lem 4.2 (``, lines 1137–1164): `LinearMap.IsHomPreLie.isHomLieBracket_commBracket`,
  `Papers.arxiv_2106_03277.homLieBracket_commBracket`.
- Def 4.3 (lines 1166–1175): `LinearMap.IsHomPreLieBimodule`.
- Prop 4.4 (``, lines 1176–1186):
  `LinearMap.IsHomPreLieBimodule.isHomPreLie_semidirect`,
  `Papers.arxiv_2106_03277.isHomPreLie_semidirect_of_bimodule`.
- Prop 4.5 (``, lines 1188–1212): `LinearMap.IsHomPreLieBimodule.isHomLieRep_sub`,
  `Papers.arxiv_2106_03277.isHomLieRep_sub_of_bimodule`.
- Thm 4.6 (lines 1213–1252): `LinearMap.IsHomPreLieMatchedPair`,
  `LinearMap.IsHomPreLieMatchedPair.isHomPreLie_bicrossed`,
  `Papers.arxiv_2106_03277.isHomPreLieMatchedPair_bicrossed`,
  `Papers.arxiv_2106_03277.thm46Counter_printed_lie11_fails`.
- Prop 4.7 (``, lines 1253–1263):
  `LinearMap.IsHomPreLieMatchedPair.isHomLieMatchedPair_sub`,
  `Papers.arxiv_2106_03277.isHomLieMatchedPair_sub_of_homPreLieMatchedPair`.
- Def 4.8 (``, lines 1266–1275): `LinearMap.IsHomPreLiePoisson`.
- Ex 4.9 (lines 1276–1280):
  `Papers.arxiv_2106_03277.ex49Mul`, `Papers.arxiv_2106_03277.ex49Ast`,
  `Papers.arxiv_2106_03277.ex49Alpha`,
  `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_ex49_one`,
  `Papers.arxiv_2106_03277.isHomPreLiePoisson_ex49_iff`.
- Def 4.10 (lines 1281–1305): `LinearMap.IsHomPairHom`,
  `Papers.arxiv_2106_03277.isHomPairHom_iff_tensorProduct_diagrams`.
- Thm 4.11 (``, lines 1306–1339): `LinearMap.IsHomPreLiePoisson.yauTwist_of_id`,
  `LinearMap.IsHomPairHom.yauTwist`, `Papers.arxiv_2106_03277.yauTwist_homPreLiePoisson`,
  `Papers.arxiv_2106_03277.yauTwist_homPairHom`.
- Prop 4.12 (``, lines 1340–1346): `LinearMap.IsHomPreLiePoisson.twist_morphism`,
  `Papers.arxiv_2106_03277.twist_morphism_homPreLiePoisson`.
- Cor 4.13 (lines 1347–1364): `LinearMap.IsHomPreLiePoisson.derivedType1`,
  `LinearMap.IsHomPreLiePoisson.derivedType2`,
  `Papers.arxiv_2106_03277.derivedType1_homPreLiePoisson`,
  `Papers.arxiv_2106_03277.derivedType2_homPreLiePoisson`.
- Prop 4.14 (lines 1365–1375): `LinearMap.IsHomPreLiePoisson.homTensor`,
  `Papers.arxiv_2106_03277.homTensor_homPreLiePoisson`.
- Thm 4.15 (lines 1376–1405): `LinearMap.IsHomPreLiePoisson.isTransposedHomPoisson_commBracket`,
  `Papers.arxiv_2106_03277.subadjacent_transposedHomPoisson`.
- Def 4.16 (``, lines 1408–1422): `LinearMap.IsHomPreLiePoissonBimodule`.
- Prop 4.17 (lines 1423–1465):
  `LinearMap.IsHomPreLiePoissonBimodule.isHomPreLiePoisson_semidirect`,
  `Papers.arxiv_2106_03277.isHomPreLiePoisson_semidirect_of_bimodule`.
- Ex 4.18 (lines 1467–1472):
  `Papers.arxiv_2106_03277.not_isHomPreLiePoissonBimodule_regular_nonMultPreLie`,
  `Papers.arxiv_2106_03277.isHomPreLiePoissonBimodule_regular_iff`,
  `Papers.arxiv_2106_03277.isHomPreLiePoissonBimodule_regular_repaired`.
- Prop 4.19 (lines 1473–1514):
  `Papers.arxiv_2106_03277.not_isHomPreLiePoissonBimodule_pullback_nonMultPreLie`,
  `Papers.arxiv_2106_03277.isHomPreLiePoissonBimodule_pullback_repaired`.
- Cor 4.20 (``, lines 1515–1527):
  `LinearMap.IsHomPreLiePoissonBimodule.isTransposedHomPoissonRep_sub`,
  `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_sub_of_bimodule`.
- Thm 4.21 (``, lines 1528–1590): `LinearMap.IsHomPreLiePoissonBimodule.twist`,
  `Papers.arxiv_2106_03277.twist_homPreLiePoissonBimodule`.
- Cor 4.22 (lines 1591–1597): `Papers.arxiv_2106_03277.cor422Alpha`,
  `Papers.arxiv_2106_03277.cor422Mul`,
  `Papers.arxiv_2106_03277.not_isHomPreLiePoissonBimodule_cor422_p0_q1`,
  `Papers.arxiv_2106_03277.twist_pow_homPreLiePoissonBimodule`.
- Thm 4.23 (lines 1598–1657): `LinearMap.IsHomPreLiePoissonMatchedPair`,
  `LinearMap.isHomPreLiePoisson_homBicrossed_iff`,
  `Papers.arxiv_2106_03277.isHomPreLiePoisson_bicrossed_iff`,
  `Papers.arxiv_2106_03277.isHomPreLiePoisson_bicrossed`,
  `Papers.arxiv_2106_03277.matchedWitness_printed_eq_matched_pre_fails`.
- Cor 4.24 (lines 1659–1674):
  `LinearMap.IsHomPreLiePoissonMatchedPair.isTransposedHomPoissonMatchedPair_sub`,
  `Papers.arxiv_2106_03277.isTransposedHomPoissonMatchedPair_sub_of_homPreLiePoissonMatchedPair`.

## Formalization Notes

Five statement discrepancies in Section 4 of `main.tex`
(`arXiv:2106.03277v1`) are documented with compiling Lean counterexamples and sharp repaired
statements:
1. **Ex 4.9 (lines 1276–1280)**: With `e₁ · e₁ = a e₂`, `e₁ * e₁ = e₁`, `e₁ * e₂ = e₂`, and
   `α = 2 id`, compatibility `(x · y) * α(z) = α(x) · (y * z)` evaluates on `(e₁, e₁, e₁)` to
   `0 = 2 a e₂`, so over `CharZero K` the structure is Hom-pre-Lie Poisson if and only if `a = 0`.
2. **Ex 4.18 & Prop 4.19 (lines 1467–1514)**: Regular and pullback actions satisfy the five mixed
   compatibility axioms, but equivariance `β ∘ s(x) = s(α(x)) ∘ β` (and likewise for `l_*`, `r_*`)
   requires multiplicativity of the target algebra (`IsMultiplicativeHomAlg`). For a Hom-pre-Lie
   Poisson algebra, the regular action is a bimodule if and only if both `·` and `*` are
   multiplicative.
3. **Cor 4.22 (lines 1591–1597)**: Applying the bimodule twist theorem with independent exponents
   `α^p` and `β^q` requires `β^q ∘ s(x) = s(α^p(x)) ∘ β^q`, which can fail when `p ≠ q` even for
   the regular bimodule of a multiplicative Hom-pre-Lie Poisson algebra (`p = 0, q = 1` on the
   Yau-twisted dual-number algebra with `α(x₀, x₁) = (x₀, 2 x₁)`). The statement holds for matching
   powers `p = q`.
4. **Thm 4.6 `\eqref{Lie11}` & `\eqref{Lie13}` (lines 1223 & 1233)**: Equation `\eqref{Lie11}`
   prints `r_{*_A}(r_{*_B}(b)x)\beta(a)` instead of `r_{*_A}(l_{*_B}(b)x)\beta(a)`, and
   `\eqref{Lie13}` prints `\{x, y\}_B` and `r_{*_A}(y)xa` instead of `\{x, y\}_A` and
   `l_{*_A}(y)a`.
5. **Thm 4.23 `\eqref{eq_matched_pre_5}` & `\eqref{eq_matched_pre_10}` (lines 1624 & 1644–1645)**:
   Equation `\eqref{eq_matched_pre_10}` prints `(\rho_B(a)x) \cdot_A \alpha(x)` and
   `-\alpha(x) \ast_A (l_{*_B}(a)y)` instead of `(\rho_B(a)x) \cdot_A \alpha(y)` and
   `-\alpha(x) \ast_A (s_B(a)y)`, and `\eqref{eq_matched_pre_5}` symmetrically prints
   `l_{*_A}(x)b` instead of `s_A(x)b`.
-/

@[expose] public section

open LinearMap
open scoped TensorProduct

namespace Papers.arxiv_2106_03277

/-! ### 1. Hom-Pre-Lie Algebras, Bimodules, and Matched Pairs -/

section HomPreLieSection
variable {K : Type*} [Field K] {A B V : Type*}
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V]

/-- The commutator bracket of a Hom-pre-Lie algebra over `K` defines a sub-adjacent Hom-Lie
algebra. -/
theorem homLieBracket_commBracket {ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (h : IsHomPreLie ast α) : IsHomLieBracket (commBracket ast) α :=
  h.isHomLieBracket_commBracket

/-- The semidirect product on `A × V` associated to a Hom-pre-Lie bimodule is a Hom-pre-Lie
algebra. -/
theorem isHomPreLie_semidirect_of_bimodule {ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {l r : A →ₗ[K] Module.End K V} {β : Module.End K V}
    (hast : IsHomPreLie ast α) (hbim : IsHomPreLieBimodule ast α l r β) :
    IsHomPreLie (homSemidirectPreLie ast l r) (homSemidirectAlpha α β) :=
  hbim.isHomPreLie_semidirect hast

/-- A Hom-pre-Lie bimodule `(l, r, β)` induces a Hom-Lie representation `(l - r, β)` of the
sub-adjacent Hom-Lie algebra. -/
theorem isHomLieRep_sub_of_bimodule {ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {l r : A →ₗ[K] Module.End K V} {β : Module.End K V}
    (hbim : IsHomPreLieBimodule ast α l r β) :
    IsHomLieRep (commBracket ast) α (l - r) β :=
  hbim.isHomLieRep_sub

/-- The bicrossed product on `A × B` associated to a Hom-pre-Lie matched pair is a Hom-pre-Lie
algebra. -/
theorem isHomPreLieMatchedPair_bicrossed {astA : A →ₗ[K] A →ₗ[K] A}
    {astB : B →ₗ[K] B →ₗ[K] B} {α : Module.End K A} {β : Module.End K B}
    {lA rA : A →ₗ[K] Module.End K B} {lB rB : B →ₗ[K] Module.End K A}
    (hA : IsHomPreLie astA α) (hB : IsHomPreLie astB β)
    (hm : IsHomPreLieMatchedPair astA astB α β lA rA lB rB) :
    IsHomPreLie (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β) :=
  hm.isHomPreLie_bicrossed hA hB

/-- A Hom-pre-Lie matched pair descends to a matched pair of the sub-adjacent Hom-Lie algebras. -/
theorem isHomLieMatchedPair_sub_of_homPreLieMatchedPair {astA : A →ₗ[K] A →ₗ[K] A}
    {astB : B →ₗ[K] B →ₗ[K] B} {α : Module.End K A} {β : Module.End K B}
    {lA rA : A →ₗ[K] Module.End K B} {lB rB : B →ₗ[K] Module.End K A}
    (hm : IsHomPreLieMatchedPair astA astB α β lA rA lB rB) :
    IsHomLieMatchedPair (commBracket astA) (commBracket astB) α β (lA - rA) (lB - rB) :=
  hm.isHomLieMatchedPair_sub

end HomPreLieSection

section Thm46TypoWitness
variable {R : Type*} [CommRing R]

/-- Left action `(a, x) ↦ (a₀ x₁, 0)` on `Fin 2 → R` witnessing the printed right-action typo in
the first Hom-pre-Lie matched-pair equation. -/
def thm46CounterL : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun a x i ↦ match i with | 0 => a 0 * x 1 | 1 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

/-- Definitional expansion of `Papers.arxiv_2106_03277.thm46CounterL`. -/
theorem thm46CounterL_def (a x : Fin 2 → R) :
    (thm46CounterL : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R)) a x =
      fun i ↦ match i with | 0 => a 0 * x 1 | 1 => 0 := rfl

/-- Coordinate evaluation of `Papers.arxiv_2106_03277.thm46CounterL`. -/
@[simp, grind =] theorem thm46CounterL_apply (a x : Fin 2 → R) (i : Fin 2) :
    (thm46CounterL : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R)) a x i =
      match i with | 0 => a 0 * x 1 | 1 => 0 := rfl

/-- Right action `(x, a) ↦ (0, x₀ a₀)` on `Fin 2 → R` witnessing the printed right-action typo in
the first Hom-pre-Lie matched-pair equation. -/
def thm46CounterR : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x a i ↦ match i with | 0 => 0 | 1 => x 0 * a 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm])

/-- Definitional expansion of `Papers.arxiv_2106_03277.thm46CounterR`. -/
theorem thm46CounterR_def (x a : Fin 2 → R) :
    (thm46CounterR : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R)) x a =
      fun i ↦ match i with | 0 => 0 | 1 => x 0 * a 0 := rfl

/-- Coordinate evaluation of `Papers.arxiv_2106_03277.thm46CounterR`. -/
@[simp, grind =] theorem thm46CounterR_apply (x a : Fin 2 → R) (i : Fin 2) :
    (thm46CounterR : (Fin 2 → R) →ₗ[R] Module.End R (Fin 2 → R)) x a i =
      match i with | 0 => 0 | 1 => x 0 * a 0 := rfl

/-- `(0, thm46CounterR, thm46CounterL, 0)` forms a Hom-pre-Lie matched pair on `Fin 2 → K` with
zero products and identity twisting maps. -/
theorem thm46Counter_isHomPreLieMatchedPair {K : Type*} [Field K] :
    IsHomPreLieMatchedPair
      (0 : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K)) 0 LinearMap.id LinearMap.id
      0 thm46CounterR thm46CounterL 0 := by
  refine ⟨⟨fun _ _ ↦ by ext v i; fin_cases i <;> simp,
      fun _ _ ↦ by ext v i; fin_cases i <;> simp, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨fun _ _ ↦ by ext v i; fin_cases i <;> simp,
      fun _ _ ↦ by ext v i; fin_cases i <;> simp, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun x a b ↦ ?_, fun _ _ _ ↦ by ext i; fin_cases i <;> simp,
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp, fun _ _ _ ↦ by ext i; fin_cases i <;> simp⟩
  ext i; fin_cases i
  · simp
  · simp [commBracket_apply]; ring

/-- In `thm46Counter_isHomPreLieMatchedPair`, replacing `lB b x` by `rB b x` in the first
matched-pair compatibility equation fails on `e₁, e₀, e₀`. -/
theorem thm46Counter_printed_lie11_fails {K : Type*} [Field K] :
    ∃ x a b : Fin 2 → K,
      thm46CounterR (R := K) x
          (commBracket (0 : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K)) a b) ≠
        thm46CounterR (R := K) ((0 : (Fin 2 → K) →ₗ[K] Module.End K (Fin 2 → K)) b x) a -
          thm46CounterR (R := K) (thm46CounterL a x) b := by
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  refine ⟨e₁, e₀, e₀, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  simp [e₀, e₁] at h1

end Thm46TypoWitness

/-! ### 2. Hom-Pre-Lie Poisson Algebras and Two-Dimensional Counterexample / Repair -/

section Ex49Section
variable {R : Type*} [CommRing R]

/-- Two-dimensional commutative Hom-associative multiplication `(x₀, x₁) · (y₀, y₁) = (0, a x₀ y₀)`
on `Fin 2 → R`. -/
def ex49Mul (a : R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  LinearMap.mk₂ R (fun x y i ↦ match i with | 0 => 0 | 1 => a * (x 0 * y 0))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

/-- Definitional expansion of `Papers.arxiv_2106_03277.ex49Mul`. -/
theorem ex49Mul_def (a : R) (x y : Fin 2 → R) :
    ex49Mul a x y = fun i ↦ match i with | 0 => 0 | 1 => a * (x 0 * y 0) := rfl

/-- Coordinate evaluation of `Papers.arxiv_2106_03277.ex49Mul`. -/
@[simp, grind =] theorem ex49Mul_apply (a : R) (x y : Fin 2 → R) (i : Fin 2) :
    ex49Mul a x y i = match i with | 0 => 0 | 1 => a * (x 0 * y 0) := rfl

/-- Two-dimensional Hom-pre-Lie multiplication `(x₀, x₁) * (y₀, y₁) = (x₀ y₀, x₀ y₁)` on
`Fin 2 → R`. -/
def ex49Ast : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) := nonMultPreLieAst R

/-- Definitional expansion of `Papers.arxiv_2106_03277.ex49Ast`. -/
theorem ex49Ast_def : (ex49Ast : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) =
    nonMultPreLieAst R := rfl

/-- Coordinate evaluation of `Papers.arxiv_2106_03277.ex49Ast`. -/
@[simp, grind =] theorem ex49Ast_apply (x y : Fin 2 → R) (i : Fin 2) :
    (ex49Ast : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) x y i =
      match i with | 0 => x 0 * y 0 | 1 => x 0 * y 1 := rfl

/-- Twisting endomorphism `x ↦ 2 x` on `Fin 2 → R`. -/
def ex49Alpha : Module.End R (Fin 2 → R) where
  toFun x i := 2 * x i
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp [mul_left_comm]

/-- Definitional expansion of `Papers.arxiv_2106_03277.ex49Alpha`. -/
theorem ex49Alpha_def (x : Fin 2 → R) :
    (ex49Alpha : Module.End R (Fin 2 → R)) x = fun i ↦ 2 * x i := rfl

/-- Coordinate evaluation of `Papers.arxiv_2106_03277.ex49Alpha`. -/
@[simp, grind =] theorem ex49Alpha_apply (x : Fin 2 → R) (i : Fin 2) :
    (ex49Alpha : Module.End R (Fin 2 → R)) x i = 2 * x i := rfl

/-- `(ex49Mul a, ex49Alpha)` is commutative Hom-associative for every `a : R`. -/
theorem isCommHomAssociative_ex49Mul (a : R) :
    IsCommHomAssociative (ex49Mul a) ex49Alpha := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;> ext i <;> fin_cases i <;>
    first | (simp; done) | (simp; ring)

/-- `(ex49Ast, ex49Alpha)` is a Hom-pre-Lie algebra on `Fin 2 → R`. -/
theorem isHomPreLie_ex49Ast :
    IsHomPreLie (ex49Ast : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) ex49Alpha := by
  intro x y z; ext i; fin_cases i <;> simp [homAssociator_apply] <;> ring

/-- The second Hom-pre-Lie Poisson compatibility identity holds unconditionally for
`(ex49Mul a, ex49Ast, ex49Alpha)`. -/
theorem ex49_second_compat (a : R) (x y z : Fin 2 → R) :
    ex49Mul a (ex49Ast x y) (ex49Alpha z) - ex49Mul a (ex49Ast y x) (ex49Alpha z) =
      ex49Ast (ex49Alpha x) (ex49Mul a y z) - ex49Ast (ex49Alpha y) (ex49Mul a x z) := by
  ext i; fin_cases i <;> first | (simp; done) | (simp; ring)

/-- Over any commutative ring `R`, `(ex49Mul a, ex49Ast, ex49Alpha)` is a Hom-pre-Lie Poisson
algebra if and only if `2 * a = 0`. -/
theorem isHomPreLiePoisson_ex49_iff_two_mul_eq_zero (a : R) :
    IsHomPreLiePoisson (ex49Mul a) ex49Ast ex49Alpha ↔ (2 : R) * a = 0 := by
  refine ⟨fun ⟨_, _, h1, _⟩ ↦ ?_, fun h2a ↦ ?_⟩
  · let e₀ : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
    have h0 := congrFun (h1 e₀ e₀ e₀) 1
    simp [e₀] at h0
    simpa [mul_comm] using h0.symm
  · refine ⟨isCommHomAssociative_ex49Mul a, isHomPreLie_ex49Ast, fun x y z ↦ ?_,
        ex49_second_compat a⟩
    ext i; fin_cases i
    · simp
    · simp only [ex49Ast_apply, ex49Mul_apply, ex49Alpha_apply, zero_mul]
      calc 0 = ((2 : R) * a) * (x 0 * (y 0 * z 0)) := by rw [h2a, zero_mul]
        _ = a * (2 * x 0 * (y 0 * z 0)) := by ring

end Ex49Section

section Ex49Field
variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, `(ex49Mul a, ex49Ast, ex49Alpha)` is a Hom-pre-Lie
Poisson algebra if and only if `a = 0`. -/
theorem isHomPreLiePoisson_ex49_iff (a : K) :
    IsHomPreLiePoisson (ex49Mul a) ex49Ast ex49Alpha ↔ a = 0 := by
  rw [isHomPreLiePoisson_ex49_iff_two_mul_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (by norm_num), fun ha ↦ Or.inr ha⟩

/-- Counterexample for any `a ≠ 0` over `K`: `(ex49Mul a, ex49Ast, ex49Alpha)` fails
`IsHomPreLiePoisson`. -/
theorem not_isHomPreLiePoisson_ex49_of_ne_zero {a : K} (ha : a ≠ 0) :
    ¬ IsHomPreLiePoisson (ex49Mul a) ex49Ast ex49Alpha :=
  fun h ↦ ha ((isHomPreLiePoisson_ex49_iff a).mp h)

/-- Explicit counterexample at `a = 1` over `K`: `(ex49Mul 1, ex49Ast, ex49Alpha)` is not a
Hom-pre-Lie Poisson algebra. -/
theorem not_isHomPreLiePoisson_ex49_one :
    ¬ IsHomPreLiePoisson (ex49Mul (1 : K)) ex49Ast ex49Alpha :=
  not_isHomPreLiePoisson_ex49_of_ne_zero one_ne_zero

end Ex49Field

/-! ### 3. Morphisms, Yau Twists, Derived Algebras, Tensor Products, and Sub-Adjacency -/

section ConstructionsAndTwists
variable {K : Type*} [Field K]
  {A A' A₁ A₂ : Type*} [AddCommGroup A] [Module K A] [AddCommGroup A'] [Module K A']
  [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]

/-- Tensor-product commutative-diagram characterization of Hom-pre-Lie Poisson (and Hom-pair)
morphisms (`main.tex` Definition 4.10, inline `\xymatrix` squares at lines 1291–1303): a linear
map `f : A →ₗ[K] A'` is a morphism `(A, μ, ast, α) → (A', μ', ast', α')` if and only if the
three squares `f ∘ lift μ = lift μ' ∘ (f ⊗ f)`, `f ∘ lift ast = lift ast' ∘ (f ⊗ f)`, and
`f ∘ α = α' ∘ f` commute. -/
theorem isHomPairHom_iff_tensorProduct_diagrams {μ ast : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} {μ' ast' : A' →ₗ[K] A' →ₗ[K] A'} {α' : Module.End K A'}
    {f : A →ₗ[K] A'} :
    IsHomPairHom μ ast α μ' ast' α' f ↔
      f ∘ₗ TensorProduct.lift μ = TensorProduct.lift μ' ∘ₗ TensorProduct.map f f ∧
        f ∘ₗ TensorProduct.lift ast = TensorProduct.lift ast' ∘ₗ TensorProduct.map f f ∧
        f ∘ₗ α = α' ∘ₗ f := by
  rw [isHomPairHom_iff]
  refine ⟨fun ⟨hα, hμ, hast⟩ ↦ ⟨TensorProduct.ext' fun x y ↦ ?_,
      TensorProduct.ext' fun x y ↦ ?_, hα⟩,
    fun ⟨hμ, hast, hα⟩ ↦ ⟨hα, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul, hμ x y]
  · simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul, hast x y]
  · have hxy := DFunLike.congr_fun hμ (x ⊗ₜ[K] y)
    simpa only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul] using hxy
  · have hxy := DFunLike.congr_fun hast (x ⊗ₜ[K] y)
    simpa only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul] using hxy

/-- The Yau twist of an untwisted algebra by a morphism `α` is multiplicative in both operations.
-/
theorem yauTwist_isMultiplicative {μ ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (hα : IsHomPairHom μ ast LinearMap.id μ ast LinearMap.id α) :
    IsMultiplicativeHomAlg (yauTwist μ α) α ∧ IsMultiplicativeHomAlg (yauTwist ast α) α :=
  ⟨fun x y ↦ by simp only [yauTwist_apply, hα.map_mul],
   fun x y ↦ by simp only [yauTwist_apply, hα.map_br]⟩

/-- Yau twist of a pre-Lie Poisson algebra `(μ, ast, LinearMap.id)` by a morphism `α`. -/
theorem yauTwist_homPreLiePoisson {μ ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (h : IsHomPreLiePoisson μ ast LinearMap.id)
    (hα : IsHomPairHom μ ast LinearMap.id μ ast LinearMap.id α) :
    IsHomPreLiePoisson (yauTwist μ α) (yauTwist ast α) α :=
  h.yauTwist_of_id hα

/-- Functoriality of the Yau twist under a morphism `f` satisfying `f ∘ α = α' ∘ f`. -/
theorem yauTwist_homPairHom {μ ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {μ' ast' : A' →ₗ[K] A' →ₗ[K] A'} {α' : Module.End K A'} {f : A →ₗ[K] A'}
    (hf : IsHomPairHom μ ast LinearMap.id μ' ast' LinearMap.id f)
    (hcomm : f ∘ₗ α = α' ∘ₗ f) :
    IsHomPairHom (yauTwist μ α) (yauTwist ast α) α
      (yauTwist μ' α') (yauTwist ast' α') α' f :=
  hf.yauTwist hcomm

/-- Twisting a Hom-pre-Lie Poisson algebra `(μ, ast, α)` by an endomorphism `α'` yields a
Hom-pre-Lie Poisson algebra `(yauTwist μ α', yauTwist ast α', α ∘ₗ α')`. -/
theorem twist_morphism_homPreLiePoisson {μ ast : A →ₗ[K] A →ₗ[K] A} {α α' : Module.End K A}
    (h : IsHomPreLiePoisson μ ast α) (hα' : IsHomPairHom μ ast α μ ast α α') :
    IsHomPreLiePoisson (yauTwist μ α') (yauTwist ast α') (α ∘ₗ α') :=
  h.twist_morphism hα'

/-- The `n`th derived Hom-pre-Lie Poisson algebra of type 1 attached to a multiplicative
Hom-pre-Lie Poisson algebra (valid for all `n : ℕ`, in particular `n ≥ 1`), and it remains
multiplicative. -/
theorem derivedType1_homPreLiePoisson {μ ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (h : IsHomPreLiePoisson μ ast α) (hμ : IsMultiplicativeHomAlg μ α)
    (hast : IsMultiplicativeHomAlg ast α) (n : ℕ) :
    IsHomPreLiePoisson (yauTwist μ (α ^ n)) (yauTwist ast (α ^ n)) (α ^ (n + 1)) ∧
      IsMultiplicativeHomAlg (yauTwist μ (α ^ n)) (α ^ (n + 1)) ∧
      IsMultiplicativeHomAlg (yauTwist ast (α ^ n)) (α ^ (n + 1)) := by
  have halg : IsHomPreLiePoisson (yauTwist μ (α ^ n)) (yauTwist ast (α ^ n)) (α ^ (n + 1)) :=
    h.derivedType1 hμ hast n
  have hpow : ∀ (f : A →ₗ[K] A →ₗ[K] A), IsMultiplicativeHomAlg f α →
      ∀ m : ℕ, ∀ x y : A, (α ^ m) (f x y) = f ((α ^ m) x) ((α ^ m) y) := by
    intro f hf m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro x y
      rw [pow_succ', mul_apply_eq_comp, ih x y, hf]
      rfl
  refine ⟨halg, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [yauTwist_apply]
    have hl : (α ^ (n + 1)) ((α ^ n) (μ x y)) = (α ^ n) ((α ^ (n + 1)) (μ x y)) := by
      change ((α ^ (n + 1)) * (α ^ n)) (μ x y) = ((α ^ n) * (α ^ (n + 1))) (μ x y)
      rw [← pow_add, ← pow_add, add_comm]
    rw [hl, hpow μ hμ (n + 1) x y]
  · simp only [yauTwist_apply]
    have hl : (α ^ (n + 1)) ((α ^ n) (ast x y)) = (α ^ n) ((α ^ (n + 1)) (ast x y)) := by
      change ((α ^ (n + 1)) * (α ^ n)) (ast x y) = ((α ^ n) * (α ^ (n + 1))) (ast x y)
      rw [← pow_add, ← pow_add, add_comm]
    rw [hl, hpow ast hast (n + 1) x y]

/-- The `n`th derived Hom-pre-Lie Poisson algebra of type 2 attached to a multiplicative
Hom-pre-Lie Poisson algebra (valid for all `n : ℕ`, in particular `n ≥ 1`), and it remains
multiplicative. -/
theorem derivedType2_homPreLiePoisson {μ ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (h : IsHomPreLiePoisson μ ast α) (hμ : IsMultiplicativeHomAlg μ α)
    (hast : IsMultiplicativeHomAlg ast α) (n : ℕ) :
    IsHomPreLiePoisson (yauTwist μ (α ^ (2 ^ n - 1))) (yauTwist ast (α ^ (2 ^ n - 1)))
        (α ^ (2 ^ n)) ∧
      IsMultiplicativeHomAlg (yauTwist μ (α ^ (2 ^ n - 1))) (α ^ (2 ^ n)) ∧
      IsMultiplicativeHomAlg (yauTwist ast (α ^ (2 ^ n - 1))) (α ^ (2 ^ n)) := by
  have hs : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  have h1 := derivedType1_homPreLiePoisson h hμ hast (2 ^ n - 1)
  rwa [hs] at h1

/-- Tensor product of two Hom-pre-Lie Poisson algebras over `K`. -/
theorem homTensor_homPreLiePoisson {μ₁ ast₁ : A₁ →ₗ[K] A₁ →ₗ[K] A₁} {α₁ : Module.End K A₁}
    {μ₂ ast₂ : A₂ →ₗ[K] A₂ →ₗ[K] A₂} {α₂ : Module.End K A₂}
    (h₁ : IsHomPreLiePoisson μ₁ ast₁ α₁) (h₂ : IsHomPreLiePoisson μ₂ ast₂ α₂) :
    IsHomPreLiePoisson (homTensorMul μ₁ μ₂) (homTensorBracket μ₁ ast₁ μ₂ ast₂)
      (homTensorAlpha α₁ α₂) :=
  h₁.homTensor h₂

/-- Sub-adjacent transposed Hom-Poisson algebra `(μ, commBracket ast, α)` of a Hom-pre-Lie
Poisson algebra over `K`. -/
theorem subadjacent_transposedHomPoisson {μ ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (h : IsHomPreLiePoisson μ ast α) :
    IsTransposedHomPoisson μ (commBracket ast) α :=
  h.isTransposedHomPoisson_commBracket

/-- Commutative square (`main.tex` lines 1401–1404) relating compatible Hom-commutative associative
and Hom-pre-Lie algebras via the commutator bracket `x * y - y * x`: passing to the sub-adjacent
Hom-Lie algebra commutes with imposing the Hom-pre-Lie Poisson / transposed Hom-Poisson
compatibility laws. -/
theorem subadjacent_diagram_commutes {μ ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (hμ : IsCommHomAssociative μ α) (hast : IsHomPreLie ast α)
    (hc₁ : ∀ x y z : A, ast (μ x y) (α z) = μ (α x) (ast y z))
    (hc₂ : ∀ x y z : A, μ (ast x y) (α z) - μ (ast y x) (α z) =
      ast (α x) (μ y z) - ast (α y) (μ x z)) :
    (IsHomPreLiePoisson μ ast α ∧ IsTransposedHomPoisson μ (commBracket ast) α) ∧
      (IsCommHomAssociative μ α ∧ IsHomLieBracket (commBracket ast) α ∧
        IsTransposedHomLeibniz μ (commBracket ast) α) := by
  have hplp : IsHomPreLiePoisson μ ast α := ⟨hμ, hast, hc₁, hc₂⟩
  have htp : IsTransposedHomPoisson μ (commBracket ast) α :=
    hplp.isTransposedHomPoisson_commBracket
  exact ⟨⟨hplp, htp⟩, ⟨htp.isCommHomAssociative, htp.isHomLieBracket, htp.transposedHomLeibniz⟩⟩

end ConstructionsAndTwists

/-! ### 4. Bimodules, Regular & Pullback Errata, Sub-Adjacency, and Twisting -/

section BimoduleSection
variable {K : Type*} [Field K]
  {A A' V : Type*} [AddCommGroup A] [Module K A] [AddCommGroup A'] [Module K A']
  [AddCommGroup V] [Module K V]

/-- Semidirect product of a Hom-pre-Lie Poisson algebra with a bimodule `(s, l, r, β)`. -/
theorem isHomPreLiePoisson_semidirect_of_bimodule {μ ast : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} {s l r : A →ₗ[K] Module.End K V} {β : Module.End K V}
    (h : IsHomPreLiePoisson μ ast α) (hbim : IsHomPreLiePoissonBimodule μ ast α s l r β) :
    IsHomPreLiePoisson (homSemidirectCommMul μ s) (homSemidirectPreLie ast l r)
      (homSemidirectAlpha α β) :=
  hbim.isHomPreLiePoisson_semidirect h

/-- Sharp characterization of the regular bimodule: for any Hom-pre-Lie Poisson algebra
`(μ, ast, α)`, `(leftAction μ, leftAction ast, rightAction ast, α)` is a bimodule if and only if
both `μ` and `ast` are multiplicative with respect to `α`. -/
theorem isHomPreLiePoissonBimodule_regular_iff {μ ast : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} (h : IsHomPreLiePoisson μ ast α) :
    IsHomPreLiePoissonBimodule μ ast α (leftAction μ) (leftAction ast) (rightAction ast) α ↔
      IsMultiplicativeHomAlg μ α ∧ IsMultiplicativeHomAlg ast α := by
  refine ⟨fun hbim ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
      fun ⟨hμ, hast⟩ ↦ h.isHomPreLiePoissonBimodule_regular hμ hast⟩
  · exact hbim.isHomAssocBimodule.beta_apply x y
  · exact hbim.isHomPreLieBimodule.beta_left_apply x y

/-- Repaired regular bimodule theorem under explicit multiplicativity of `(μ, ast, α)`. -/
theorem isHomPreLiePoissonBimodule_regular_repaired {μ ast : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} (h : IsHomPreLiePoisson μ ast α)
    (hμ : IsMultiplicativeHomAlg μ α) (hast : IsMultiplicativeHomAlg ast α) :
    IsHomPreLiePoissonBimodule μ ast α (leftAction μ) (leftAction ast) (rightAction ast) α :=
  h.isHomPreLiePoissonBimodule_regular hμ hast

/-- Repaired morphism pullback bimodule theorem under explicit multiplicativity of the codomain. -/
theorem isHomPreLiePoissonBimodule_pullback_repaired {μ ast : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} {μ' ast' : A' →ₗ[K] A' →ₗ[K] A'} {α' : Module.End K A'}
    {f : A →ₗ[K] A'} (hf : IsHomPairHom μ ast α μ' ast' α' f)
    (h : IsHomPreLiePoisson μ' ast' α')
    (hμ' : IsMultiplicativeHomAlg μ' α') (hast' : IsMultiplicativeHomAlg ast' α') :
    IsHomPreLiePoissonBimodule μ ast α (leftAction μ' ∘ₗ f) (leftAction ast' ∘ₗ f)
      (rightAction ast' ∘ₗ f) α' :=
  hf.isHomPreLiePoissonBimodule_pullback h hμ' hast'

/-- Counterexample to the unguarded regular bimodule claim: `(nonMultPreLieMul K,
nonMultPreLieAst K, nonMultPreLieAlpha K)` is Hom-pre-Lie Poisson over `K`, yet its regular
action fails `IsHomPreLiePoissonBimodule`. -/
theorem not_isHomPreLiePoissonBimodule_regular_nonMultPreLie :
    IsHomPreLiePoisson (nonMultPreLieMul K) (nonMultPreLieAst K) (nonMultPreLieAlpha K) ∧
      ¬ IsHomPreLiePoissonBimodule (nonMultPreLieMul K) (nonMultPreLieAst K)
        (nonMultPreLieAlpha K) (leftAction (nonMultPreLieMul K))
        (leftAction (nonMultPreLieAst K)) (rightAction (nonMultPreLieAst K))
        (nonMultPreLieAlpha K) := by
  refine ⟨isHomPreLiePoisson_nonMultPreLie K, fun hbim ↦ ?_⟩
  exact (nonMultPreLie_not_isHomAssocBimodule_regular K).2 hbim.isHomAssocBimodule

/-- Counterexample to the unguarded pullback bimodule claim: `LinearMap.id` is a Hom-pre-Lie
Poisson morphism on the non-multiplicative algebra `(nonMultPreLieMul K, nonMultPreLieAst K,
nonMultPreLieAlpha K)`, yet the pullback action along `LinearMap.id` fails
`IsHomPreLiePoissonBimodule`. -/
theorem not_isHomPreLiePoissonBimodule_pullback_nonMultPreLie :
    IsHomPairHom (nonMultPreLieMul K) (nonMultPreLieAst K) (nonMultPreLieAlpha K)
        (nonMultPreLieMul K) (nonMultPreLieAst K) (nonMultPreLieAlpha K)
        (LinearMap.id : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) ∧
      ¬ IsHomPreLiePoissonBimodule (nonMultPreLieMul K) (nonMultPreLieAst K)
        (nonMultPreLieAlpha K) (leftAction (nonMultPreLieMul K) ∘ₗ LinearMap.id)
        (leftAction (nonMultPreLieAst K) ∘ₗ LinearMap.id)
        (rightAction (nonMultPreLieAst K) ∘ₗ LinearMap.id) (nonMultPreLieAlpha K) := by
  refine ⟨isHomPairHom_id _ _ _, fun hbim ↦ ?_⟩
  rw [LinearMap.comp_id, LinearMap.comp_id, LinearMap.comp_id] at hbim
  exact not_isHomPreLiePoissonBimodule_regular_nonMultPreLie.2 hbim

/-- Sub-adjacent transposed Hom-Poisson representation `(s, l - r, β)` attached to a
Hom-pre-Lie Poisson bimodule `(s, l, r, β)`. -/
theorem isTransposedHomPoissonRep_sub_of_bimodule {μ ast : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} {s l r : A →ₗ[K] Module.End K V} {β : Module.End K V}
    (h : IsHomPreLiePoisson μ ast α) (hbim : IsHomPreLiePoissonBimodule μ ast α s l r β) :
    IsTransposedHomPoissonRep μ (commBracket ast) α s (l - r) β :=
  hbim.isTransposedHomPoissonRep_sub h.1.isSymmMul

/-- Twisting a Hom-pre-Lie Poisson bimodule `(s, l, r, β)` by a commuting endomorphism `α'` of
`(μ, ast, α)` and a compatible endomorphism `β'` of `V`. -/
theorem twist_homPreLiePoissonBimodule {μ ast : A →ₗ[K] A →ₗ[K] A} {α α' : Module.End K A}
    {s l r : A →ₗ[K] Module.End K V} {β β' : Module.End K V}
    (hbim : IsHomPreLiePoissonBimodule μ ast α s l r β)
    (hα' : IsHomPairHom μ ast α μ ast α α') (hβ' : β' ∘ₗ β = β ∘ₗ β')
    (hs' : ∀ x : A, β' ∘ₗ s x = s (α' x) ∘ₗ β')
    (hl' : ∀ x : A, β' ∘ₗ l x = l (α' x) ∘ₗ β')
    (hr' : ∀ x : A, β' ∘ₗ r x = r (α' x) ∘ₗ β') :
    IsHomPreLiePoissonBimodule (yauTwist μ α') (yauTwist ast α') (α ∘ₗ α')
      (twistAction s α' β') (twistAction l α' β') (twistAction r α' β') (β ∘ₗ β') :=
  hbim.twist hα' hβ' hs' hl' hr'

/-- Repaired power-twist bimodule theorem for matching exponents `p = q`. -/
theorem twist_pow_homPreLiePoissonBimodule {μ ast : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {s l r : A →ₗ[K] Module.End K V} {β : Module.End K V}
    (hbim : IsHomPreLiePoissonBimodule μ ast α s l r β)
    (hμ : IsMultiplicativeHomAlg μ α) (hast : IsMultiplicativeHomAlg ast α) (p : ℕ) :
    IsHomPreLiePoissonBimodule (yauTwist μ (α ^ p)) (yauTwist ast (α ^ p)) (α ^ (p + 1))
      (twistAction s (α ^ p) (β ^ p)) (twistAction l (α ^ p) (β ^ p))
      (twistAction r (α ^ p) (β ^ p)) (β ^ (p + 1)) :=
  hbim.twist_pow hμ hast p

end BimoduleSection

section Cor422Witness
variable {R : Type*} [CommRing R]

/-- Twisting map `(x₀, x₁) ↦ (x₀, 2 x₁)` on `Fin 2 → R`. -/
def cor422Alpha : Module.End R (Fin 2 → R) where
  toFun x i := match i with | 0 => x 0 | 1 => 2 * x 1
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]

/-- Definitional expansion of `Papers.arxiv_2106_03277.cor422Alpha`. -/
theorem cor422Alpha_def (x : Fin 2 → R) :
    (cor422Alpha : Module.End R (Fin 2 → R)) x =
      fun i ↦ match i with | 0 => x 0 | 1 => 2 * x 1 := rfl

/-- Coordinate evaluation of `Papers.arxiv_2106_03277.cor422Alpha`. -/
@[simp, grind =] theorem cor422Alpha_apply (x : Fin 2 → R) (i : Fin 2) :
    (cor422Alpha : Module.End R (Fin 2 → R)) x i =
      match i with | 0 => x 0 | 1 => 2 * x 1 := rfl

/-- Yau twist `yauTwist (dualNumMul R) cor422Alpha` on `Fin 2 → R`: a multiplicative commutative
Hom-associative algebra with non-idempotent twist `(x₀, x₁) ↦ (x₀, 2 x₁)`. -/
def cor422Mul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
  yauTwist (dualNumMul R) cor422Alpha

/-- Definitional expansion of `Papers.arxiv_2106_03277.cor422Mul`. -/
theorem cor422Mul_def :
    (cor422Mul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) =
      yauTwist (dualNumMul R) cor422Alpha := rfl

/-- Coordinate evaluation of `Papers.arxiv_2106_03277.cor422Mul`. -/
@[simp, grind =] theorem cor422Mul_apply (x y : Fin 2 → R) (i : Fin 2) :
    (cor422Mul : (Fin 2 → R) →ₗ[R] (Fin 2 → R) →ₗ[R] (Fin 2 → R)) x y i =
      match i with | 0 => x 0 * y 0 | 1 => 2 * (x 0 * y 1 + x 1 * y 0) := by
  fin_cases i <;> simp [cor422Mul]

end Cor422Witness

section Cor422Counterexample
variable {K : Type*} [Field K]

/-- `(cor422Mul, 0, cor422Alpha)` is a multiplicative Hom-pre-Lie Poisson algebra over `K`. -/
theorem isHomPreLiePoisson_cor422 :
    IsHomPreLiePoisson (cor422Mul : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K))
        0 cor422Alpha ∧
      IsMultiplicativeHomAlg (cor422Mul : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K))
        cor422Alpha ∧
      IsMultiplicativeHomAlg (0 : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K))
        cor422Alpha := by
  refine ⟨⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun _ _ _ ↦ rfl,
      fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩, fun x y ↦ ?_, fun _ _ ↦ by simp⟩
  · ext i; fin_cases i <;> simp only [cor422Mul_apply] <;> ring
  · ext i; fin_cases i <;> simp only [cor422Mul_apply, cor422Alpha_apply] <;> ring
  · ext i; fin_cases i <;>
      first | (simp only [cor422Mul_apply, cor422Alpha_apply]; done)
            | (simp only [cor422Mul_apply, cor422Alpha_apply]; ring)

/-- `(leftAction cor422Mul, 0, 0, cor422Alpha)` is a genuine regular Hom-pre-Lie Poisson bimodule
of `(cor422Mul, 0, cor422Alpha)` over `K`. -/
theorem isHomPreLiePoissonBimodule_cor422_regular :
    IsHomPreLiePoissonBimodule (cor422Mul : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K))
      0 cor422Alpha (leftAction cor422Mul) 0 0 cor422Alpha :=
  isHomPreLiePoisson_cor422.1.isHomPreLiePoissonBimodule_regular
    isHomPreLiePoisson_cor422.2.1 isHomPreLiePoisson_cor422.2.2

/-- Counterexample for mismatched exponents (`p = 0, q = 1`): twisting `(cor422Mul, 0, cor422Alpha)`
by `α^0 = LinearMap.id` and its regular bimodule by `α^1 = cor422Alpha` fails
`IsHomPreLiePoissonBimodule` over `CharZero K` (under both `(α^0, α^1)` and `(α^1, α^1)` action
twists). -/
theorem not_isHomPreLiePoissonBimodule_cor422_p0_q1 [CharZero K] :
    ¬ IsHomPreLiePoissonBimodule
        (yauTwist (cor422Mul : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K))
          (cor422Alpha ^ 0))
        (yauTwist 0 (cor422Alpha ^ 0)) (cor422Alpha ^ (0 + 1))
        (twistAction (leftAction cor422Mul) (cor422Alpha ^ 0) (cor422Alpha ^ 1))
        0 0 (cor422Alpha ^ (1 + 1)) ∧
      ¬ IsHomPreLiePoissonBimodule
        (yauTwist (cor422Mul : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K))
          (cor422Alpha ^ 0))
        (yauTwist 0 (cor422Alpha ^ 0)) (cor422Alpha ^ (0 + 1))
        (twistAction (leftAction cor422Mul) (cor422Alpha ^ 1) (cor422Alpha ^ 1))
        0 0 (cor422Alpha ^ (1 + 1)) := by
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  refine ⟨fun hbim ↦ ?_, fun hbim ↦ ?_⟩
  · have h := congrFun (hbim.isHomAssocBimodule.beta_apply e₁ e₀) 1
    simp only [pow_succ, pow_zero, Module.End.one_eq_id, mul_apply_eq_comp,
      LinearMap.id_apply, twistAction_apply, leftAction_apply, cor422Alpha_apply,
      cor422Mul_apply, e₀, e₁] at h
    norm_num at h
  · have h := congrFun (hbim.isHomAssocBimodule.beta_apply e₁ e₀) 1
    simp only [pow_succ, pow_zero, Module.End.one_eq_id, mul_apply_eq_comp,
      twistAction_apply, leftAction_apply, cor422Mul_apply, e₀, e₁] at h
    norm_num at h

end Cor422Counterexample

/-! ### 5. Hom-Pre-Lie Poisson Matched Pairs and Sub-Adjacent Reduction -/

section MatchedPairSection
variable {K : Type*} [Field K]
  {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

/-- Characterization of Hom-pre-Lie Poisson matched pairs via the bicrossed product on `A × B`.
-/
theorem isHomPreLiePoisson_bicrossed_iff {μA astA : A →ₗ[K] A →ₗ[K] A}
    {μB astB : B →ₗ[K] B →ₗ[K] B} {α : Module.End K A} {β : Module.End K B}
    {sA lA rA : A →ₗ[K] Module.End K B} {sB lB rB : B →ₗ[K] Module.End K A}
    (hA : IsHomPreLiePoisson μA astA α) (hB : IsHomPreLiePoisson μB astB β)
    (heqsA : ∀ x : A, β ∘ₗ sA x = sA (α x) ∘ₗ β)
    (heqlA : ∀ x : A, β ∘ₗ lA x = lA (α x) ∘ₗ β)
    (heqrA : ∀ x : A, β ∘ₗ rA x = rA (α x) ∘ₗ β)
    (heqsB : ∀ a : B, α ∘ₗ sB a = sB (β a) ∘ₗ α)
    (heqlB : ∀ a : B, α ∘ₗ lB a = lB (β a) ∘ₗ α)
    (heqrB : ∀ a : B, α ∘ₗ rB a = rB (β a) ∘ₗ α) :
    IsHomPreLiePoisson (homBicrossedCommMul μA μB sA sB)
        (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β) ↔
      IsHomPreLiePoissonMatchedPair μA astA μB astB α β sA lA rA sB lB rB :=
  isHomPreLiePoisson_homBicrossed_iff hA hB heqsA heqlA heqrA heqsB heqlB heqrB

/-- Bicrossed product construction for a Hom-pre-Lie Poisson matched pair over `K`. -/
theorem isHomPreLiePoisson_bicrossed {μA astA : A →ₗ[K] A →ₗ[K] A}
    {μB astB : B →ₗ[K] B →ₗ[K] B} {α : Module.End K A} {β : Module.End K B}
    {sA lA rA : A →ₗ[K] Module.End K B} {sB lB rB : B →ₗ[K] Module.End K A}
    (hA : IsHomPreLiePoisson μA astA α) (hB : IsHomPreLiePoisson μB astB β)
    (hm : IsHomPreLiePoissonMatchedPair μA astA μB astB α β sA lA rA sB lB rB) :
    IsHomPreLiePoisson (homBicrossedCommMul μA μB sA sB)
      (homBicrossedPreLie astA astB lA rA lB rB) (homSemidirectAlpha α β) :=
  hm.isHomPreLiePoisson_bicrossed hA hB

/-- Sub-adjacent transposed Hom-Poisson matched pair associated to a Hom-pre-Lie Poisson matched
pair over `K`. -/
theorem isTransposedHomPoissonMatchedPair_sub_of_homPreLiePoissonMatchedPair
    {μA astA : A →ₗ[K] A →ₗ[K] A} {μB astB : B →ₗ[K] B →ₗ[K] B}
    {α : Module.End K A} {β : Module.End K B}
    {sA lA rA : A →ₗ[K] Module.End K B} {sB lB rB : B →ₗ[K] Module.End K A}
    (hA : IsHomPreLiePoisson μA astA α) (hB : IsHomPreLiePoisson μB astB β)
    (hm : IsHomPreLiePoissonMatchedPair μA astA μB astB α β sA lA rA sB lB rB) :
    IsTransposedHomPoissonMatchedPair μA (commBracket astA) μB (commBracket astB)
      α β sA (lA - rA) sB (lB - rB) :=
  hm.isTransposedHomPoissonMatchedPair_sub hA.1.isSymmMul hB.1.isSymmMul

/-- Counterexample showing why the printed typos `α(x)` and `l_{*_B}(a) y` in the tenth matched-pair
compatibility identity (and symmetrically `l_{*_A}(x) b` in the fifth) fail on the concrete
Hom-pre-Lie Poisson matched pair `isHomPreLiePoissonMatchedPair_witness K`. -/
theorem matchedWitness_printed_eq_matched_pre_fails [CharZero K] :
    IsHomPreLiePoissonMatchedPair (repWitnessMul K) (repWitnessAst K)
        (repWitnessMul K) (repWitnessAst K) (repWitnessAlpha K) (repWitnessAlpha K)
        (matchedWitnessSA K) (matchedWitnessLA K) 0
        (matchedWitnessSB K) (matchedWitnessLB K) 0 ∧
      (∃ (x y a : Fin 3 → K),
        repWitnessMul K ((matchedWitnessLB K - 0) a x) (repWitnessAlpha K x) -
            matchedWitnessSB K ((matchedWitnessLA K - 0) x a) (repWitnessAlpha K y) ≠
          matchedWitnessLB K (repWitnessAlpha K a) (repWitnessMul K x y) -
            repWitnessAst K (repWitnessAlpha K x) (matchedWitnessSB K a y) -
            (0 : (Fin 3 → K) →ₗ[K] Module.End K (Fin 3 → K))
              (matchedWitnessSA K y a) (repWitnessAlpha K x)) ∧
      (∃ (x y a : Fin 3 → K),
        repWitnessMul K ((matchedWitnessLB K - 0) a x) (repWitnessAlpha K y) -
            matchedWitnessSB K ((matchedWitnessLA K - 0) x a) (repWitnessAlpha K y) ≠
          matchedWitnessLB K (repWitnessAlpha K a) (repWitnessMul K x y) -
            repWitnessAst K (repWitnessAlpha K x) (matchedWitnessLB K a y) -
            (0 : (Fin 3 → K) →ₗ[K] Module.End K (Fin 3 → K))
              (matchedWitnessSA K y a) (repWitnessAlpha K x)) ∧
      (∃ (x a b : Fin 3 → K),
        repWitnessMul K ((matchedWitnessLA K - 0) x a) (repWitnessAlpha K b) -
            matchedWitnessSA K ((matchedWitnessLB K - 0) a x) (repWitnessAlpha K b) ≠
          matchedWitnessLA K (repWitnessAlpha K x) (repWitnessMul K a b) -
            repWitnessAst K (repWitnessAlpha K a) (matchedWitnessLA K x b) -
            (0 : (Fin 3 → K) →ₗ[K] Module.End K (Fin 3 → K))
              (matchedWitnessSB K b x) (repWitnessAlpha K a)) := by
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → K := fun i ↦ if i = 1 then 1 else 0
  refine ⟨(isHomPreLiePoissonMatchedPair_witness K).1, ⟨e₁, e₀, e₀, fun h ↦ ?_⟩,
      ⟨e₀, e₁, e₀, fun h ↦ ?_⟩, ⟨e₀, e₀, e₁, fun h ↦ ?_⟩⟩
  · have h2 := congrFun h 2
    simp [e₀, e₁] at h2
  · have h2 := congrFun h 2
    simp [e₀, e₁] at h2
  · have h2 := congrFun h 2
    simp [e₀, e₁] at h2

end MatchedPairSection

end Papers.arxiv_2106_03277
