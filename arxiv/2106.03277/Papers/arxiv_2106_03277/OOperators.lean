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

public import PaperLib.Algebra.HomAlgebra.OOperator
public import Papers.arxiv_2106_03277.MatchedPairs

/-!
# $\mathcal{O}$-Operators and Rota--Baxter Operators on Transposed Hom-Poisson Algebras

Formalization of Section 5 ($\mathcal{O}$-operators and Rota--Baxter operators) of
Ismail Laraiedh and Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras
and bialgebras* (`arXiv:2106.03277v1`), built over `PaperLib.Algebra.HomAlgebra.OOperator`.

## Main declarations

- **Core $\mathcal{O}$-operator and Rota--Baxter API (`PaperLib.Algebra.HomAlgebra.OOperator`)**:
  `LinearMap.IsHomAssocOOperator`, `LinearMap.homAssocOOperatorMul`,
  `LinearMap.IsHomAssocOOperator.isCommHomAssociative`,
  `LinearMap.IsHomAssocOOperator.isHomAlgHom`, `LinearMap.IsHomLieOOperator`,
  `LinearMap.IsHomLieRotaBaxter`, `LinearMap.homLieOOperatorMul`,
  `LinearMap.IsHomLieOOperator.isHomPreLie`,
  `LinearMap.IsHomLieOOperator.isHomAlgHom_commBracket`,
  `LinearMap.IsTransposedHomPoissonOOperator`, `LinearMap.IsTransposedHomPoissonRotaBaxter`,
  `LinearMap.IsTransposedHomPoissonOOperator.isTransposedHomPoisson`,
  `LinearMap.IsTransposedHomPoissonOOperator.isHomPairHom`,
  `LinearMap.IsHomPairHom.isHomSubalgebra_range`,
  `LinearMap.IsTransposedHomPoissonOOperator.isHomSubalgebra_range`,
  `LinearMap.IsTransposedHomPoissonOOperator.isTransposedHomPoisson_range`,
  `LinearMap.IsHomLieOOperator.ker_invariant`, `LinearMap.rangeOOpPreLie`,
  `LinearMap.IsHomLieOOperator.isHomPreLie_rangeOOpPreLie`,
  `LinearMap.IsTransposedHomPoissonOOperator.isHomPairHom_rangeRestrict`,
  `LinearMap.IsTransposedHomPoissonOOperator.isHomPairHom_rangeRestrict_commBracket`,
  `LinearMap.IsTransposedHomPoissonRotaBaxter.isTransposedHomPoisson`,
  `LinearMap.IsTransposedHomPoissonRotaBaxter.isHomPairHom`,
  `LinearMap.not_isHomAssocOOperator_id`.
- **Section 5.1--5.3 ($\mathcal{O}$-operators, Rota--Baxter regular representations, and
  multiplicativity)**:
  `Papers.arxiv_2106_03277.homAssocOOperator_structure`,
  `Papers.arxiv_2106_03277.homLieOOperator_structure`,
  `Papers.arxiv_2106_03277.isHomLieRep_regular_iff_isMultiplicativeHomAlg`,
  `Papers.arxiv_2106_03277.homLieRotaBaxter_structure`,
  `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_regular_iff` (from `MatchedPairs`),
  `Papers.arxiv_2106_03277.nonMult_not_regular_rep`,
  `Papers.arxiv_2106_03277.lem5_2_non_bimodule_counterexample`,
  `Papers.arxiv_2106_03277.lem5_6_printed_alpha_counterexample`.
- **Theorem 5.10 (repaired structure, defect characterization, and `truncPolyK`
  counterexamples)**:
  `Papers.arxiv_2106_03277.homPreLiePoissonOOpDefect₁`,
  `Papers.arxiv_2106_03277.homPreLiePoissonOOpDefect₂`,
  `Papers.arxiv_2106_03277.homPreLiePoissonOOpDefect₁_eq`,
  `Papers.arxiv_2106_03277.homPreLiePoissonOOpDefect₂_eq_sub_defect₁`,
  `Papers.arxiv_2106_03277.isHomPreLiePoisson_oOperator_iff`,
  `Papers.arxiv_2106_03277.isHomPreLiePoisson_oOperator_iff_defect₁`,
  `Papers.arxiv_2106_03277.transposedHomPoissonOOperator_repaired`,
  `Papers.arxiv_2106_03277.truncPolyKMul`, `Papers.arxiv_2106_03277.truncPolyKBr`,
  `Papers.arxiv_2106_03277.truncPolyKAlpha`, `Papers.arxiv_2106_03277.truncPolyKRB`,
  `Papers.arxiv_2106_03277.truncPolyKRBEquiv`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_truncPolyK`,
  `Papers.arxiv_2106_03277.isTransposedHomPoissonRotaBaxter_truncPolyK`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_truncPolyK_induced`,
  `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_truncPolyK_induced`,
  `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_truncPolyK_range`,
  `Papers.arxiv_2106_03277.truncPolyK_nontrivial`.
- **Corollary 5.11 (invertible $\mathcal{O}$-operators: counterexamples, Hom-Lie correspondence,
  and compatibility defect criterion)**:
  `Papers.arxiv_2106_03277.invOOpCommMul`, `Papers.arxiv_2106_03277.invOOpPreLie`,
  `Papers.arxiv_2106_03277.invOOpCommMul_eq_of_isHomAssocOOperator`,
  `Papers.arxiv_2106_03277.isHomPreLiePoisson_baseField`,
  `Papers.arxiv_2106_03277.not_exists_invertible_oOperator_baseField`,
  `Papers.arxiv_2106_03277.not_isTransposedHomPoissonOOperator_id`,
  `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_invOOpPreLie_truncPolyK`,
  `Papers.arxiv_2106_03277.isHomLieOOperator_commBracket_id`,
  `Papers.arxiv_2106_03277.isHomLieRep_commBracket_leftAction_iff`,
  `Papers.arxiv_2106_03277.isHomPreLie_invOOpPreLie`,
  `Papers.arxiv_2106_03277.isMultiplicativeHomAlg_invOOpPreLie`,
  `Papers.arxiv_2106_03277.commBracket_invOOpPreLie`,
  `exists_multiplicative_homPreLie_iff_exists_invertible_homLieOOperator`,
  `Papers.arxiv_2106_03277.isHomPreLiePoisson_invOOpPreLie_iff`.
- **Example 5.12 (repaired Rota--Baxter construction and counterexample)**:
  `Papers.arxiv_2106_03277.homAssocOOperatorMul_leftAction_apply`,
  `Papers.arxiv_2106_03277.commBracket_homLieOOperatorMul_leftAction_apply`,
  `Papers.arxiv_2106_03277.transposedHomPoissonRotaBaxter_repaired`,
  `Papers.arxiv_2106_03277.isHomPreLiePoisson_rotaBaxter_iff`.

## Source correspondence

- `main.tex` (``, lines 1676--1815,
  `arXiv:2106.03277v1`):
  - Definition 5.1, Lemma 5.2 (``), Corollary 5.3:
    `LinearMap.IsHomAssocOOperator`, `LinearMap.homAssocOOperatorMul`,
    `LinearMap.IsHomAssocOOperator.isCommHomAssociative`,
    `LinearMap.IsHomAssocOOperator.isHomAlgHom`,
    `Papers.arxiv_2106_03277.homAssocOOperator_structure`,
    `Papers.arxiv_2106_03277.lem5_2_non_bimodule_counterexample`.
  - Definition 5.4, Example 5.5, Lemma 5.6 (``), Corollary 5.7:
    `LinearMap.IsHomLieOOperator`, `LinearMap.IsHomLieRotaBaxter`,
    `LinearMap.homLieOOperatorMul`, `LinearMap.IsHomLieOOperator.isHomPreLie`,
    `LinearMap.IsHomLieOOperator.isHomAlgHom_commBracket`,
    `Papers.arxiv_2106_03277.homLieOOperator_structure`,
    `Papers.arxiv_2106_03277.isHomLieRep_regular_iff_isMultiplicativeHomAlg`,
    `Papers.arxiv_2106_03277.homLieRotaBaxter_structure`,
    `Papers.arxiv_2106_03277.lem5_6_printed_alpha_counterexample`.
  - Definition 5.8, Example 5.9: `LinearMap.IsTransposedHomPoissonOOperator`,
    `LinearMap.IsTransposedHomPoissonRotaBaxter`,
    `Papers.arxiv_2106_03277.isTransposedHomPoissonRep_regular_iff`,
    `Papers.arxiv_2106_03277.nonMult_not_regular_rep`.
  - Theorem 5.10 (lines 1750--1797):
    `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_truncPolyK_induced`,
    `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_truncPolyK_range`,
    `Papers.arxiv_2106_03277.transposedHomPoissonOOperator_repaired`,
    `Papers.arxiv_2106_03277.isHomPreLiePoisson_oOperator_iff`.
  - Corollary 5.11 (lines 1798--1808):
    `Papers.arxiv_2106_03277.not_exists_invertible_oOperator_baseField`,
    `Papers.arxiv_2106_03277.not_isTransposedHomPoissonOOperator_id`,
    `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_invOOpPreLie_truncPolyK`,
    `exists_multiplicative_homPreLie_iff_exists_invertible_homLieOOperator`,
    `Papers.arxiv_2106_03277.isHomPreLiePoisson_invOOpPreLie_iff`.
  - Example 5.12 (lines 1810--1815):
    `Papers.arxiv_2106_03277.not_isHomPreLiePoisson_truncPolyK_induced`,
    `Papers.arxiv_2106_03277.transposedHomPoissonRotaBaxter_repaired`,
    `Papers.arxiv_2106_03277.isHomPreLiePoisson_rotaBaxter_iff`.

## Formalization Notes

Discrepancies in `arXiv:2106.03277v1` Section 5 formalized with counterexamples and repairs:
1. **Lemma 5.2 (``)**: lines 1690--1696 assume a bimodule
   `(l, r, \beta, V)` while defining `u \diamond v = s(T(u))v + s(T(v))u` for an unconstrained map
   `s` where a bimodule `(s, \beta, V)` is needed; `lem5_2_non_bimodule_counterexample` exhibits a
   3-dimensional associative $\mathcal{O}$-operator with an unconstrained `s` where
   `(V, \diamond, \beta)` fails Hom-associativity.
2. **Examples 5.5, 5.9, and 5.12 (regular representation multiplicativity)**: the regular actions
   `(ad, \alpha)` and `(S_\cdot, ad, \alpha)` are Hom-Lie / transposed Hom-Poisson
   representations if and only if the underlying operations are multiplicative
   (`IsMultiplicativeHomAlg`), which is omitted from the statements; `nonMult_not_regular_rep`
   exhibits a non-multiplicative witness where the regular action fails equivariance.
3. **Lemma 5.6 (``) and Theorem 5.10 (twist map and sign)**: Lemma 5.6
   (lines 1731--1737) writes `(V, \ast, \alpha)` and Theorem 5.10 writes
   `(V, \diamond, \ast, \alpha)` where the twist map on `V` is `\beta` rather than `\alpha`
   (`lem5_6_printed_alpha_counterexample` exhibits a 3-dimensional Hom-Lie
   $\mathcal{O}$-operator where `(V, \ast, \beta)` is Hom-pre-Lie while `(V, \ast, \alpha)` fails
   `IsHomPreLie`); Theorem 5.10 line 1786 also prints `+` before the final term
   `\rho(T(\beta(v)))s(T(w))u` instead of `-`.
4. **Theorem 5.10, Corollary 5.11, and Example 5.12 (Hom-pre-Lie Poisson compatibility &
   invertibility)**:
   - Under the hypotheses of Theorem 5.10 and Example 5.12, `(V, \diamond, [\cdot,\cdot]_C, \beta)`
     is a transposed Hom-Poisson algebra with morphism `T`, `T(V)` is a transposed Hom-Poisson
     subalgebra carrying a well-defined Hom-pre-Lie operation `\ast'`, and `T` is a surjective
     Hom-pre-Lie morphism onto `(T(V), \ast', \alpha|_{T(V)})`; however,
     `(V, \diamond, \ast, \beta)` and `(T(V), \diamond', \ast', \alpha|_{T(V)})` generally fail
     `IsHomPreLiePoisson` (even for the invertible Rota--Baxter operator `truncPolyKRB K` on
     `Fin 3 \to K` over any characteristic-zero field `K`). Exact compatibility holds iff
     `homPreLiePoissonOOpDefect₁ = 0 ∧ homPreLiePoissonOOpDefect₂ = 0`.
   - Both directions of Corollary 5.11 fail as stated: `(K, \cdot, 0, \mathrm{id})` is a pre-Lie
     Poisson algebra admitting no invertible $\mathcal{O}$-operator over any `K`-vector space `V`
     (`not_exists_invertible_oOperator_baseField`), `id` is never an associative
     $\mathcal{O}$-operator on a nontrivial unital commutative algebra
     (`LinearMap.not_isHomAssocOOperator_id`), and the constructive formula
     `x \ast' y = T(\rho(x)T^{-1}(y))` generally fails `IsHomPreLiePoisson`
     (`not_isHomPreLiePoisson_invOOpPreLie_truncPolyK`). The valid equivalence holds on the Hom-Lie
     side (`exists_multiplicative_homPreLie_iff_exists_invertible_homLieOOperator`), together with
     the compatibility defect criterion `isHomPreLiePoisson_invOOpPreLie_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03277

open LinearMap

/-! ### 1. Associative, Hom-Lie, and Transposed Hom-Poisson O-Operators (Def 5.1--Ex 5.9) -/

section OOperatorsAndRegularReps
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Induced commutative Hom-associative structure `(homAssocOOperatorMul s T, β)` and morphism
property of an associative $\mathcal{O}$-operator `T : V →ₗ[R] A`. -/
theorem homAssocOOperator_structure {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hμ : IsCommHomAssociative μ α) (hs : IsHomAssocBimodule μ α s β)
    (hT : IsHomAssocOOperator μ α s β T) :
    IsCommHomAssociative (homAssocOOperatorMul s T) β ∧
      IsHomAlgHom (homAssocOOperatorMul s T) β μ α T :=
  ⟨hT.isCommHomAssociative hμ hs, hT.isHomAlgHom⟩

/-- Induced Hom-pre-Lie structure `(homLieOOperatorMul ρ T, β)` on `V` (with twist `β`) and
sub-adjacent Hom-Lie morphism property of a Hom-Lie $\mathcal{O}$-operator `T : V →ₗ[R] A`. -/
theorem homLieOOperator_structure {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hρ : IsHomLieRep br α ρ β) (hT : IsHomLieOOperator br α ρ β T) :
    IsHomPreLie (homLieOOperatorMul ρ T) β ∧
      IsHomAlgHom (commBracket (homLieOOperatorMul ρ T)) β br α T :=
  ⟨hT.isHomPreLie hρ, hT.isHomAlgHom_commBracket⟩

/-- The adjoint action `(leftAction br, α)` of a Hom-Lie algebra `(br, α)` is a Hom-Lie
representation if and only if `(br, α)` is multiplicative. -/
theorem isHomLieRep_regular_iff_isMultiplicativeHomAlg {br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (hbr : IsHomLieBracket br α) :
    IsHomLieRep br α (leftAction br) α ↔ IsMultiplicativeHomAlg br α :=
  ⟨fun h x y ↦ by simpa only [leftAction_apply] using h.beta_apply x y,
    fun hm ↦ hbr.isHomLieRep_regular hm⟩

/-- A Rota--Baxter operator `RB` on a multiplicative Hom-Lie algebra `(br, α)` uses the regular
representation `(leftAction br, α)` and induces a Hom-pre-Lie structure on `A` with Hom-Lie
morphism `RB` from the commutator bracket. -/
theorem homLieRotaBaxter_structure {br : A →ₗ[R] A →ₗ[R] A} {α RB : Module.End R A}
    (hbr : IsHomLieBracket br α) (hm : IsMultiplicativeHomAlg br α)
    (hRB : IsHomLieRotaBaxter br α RB) :
    IsHomLieRep br α (leftAction br) α ∧
      IsHomPreLie (homLieOOperatorMul (leftAction br) RB) α ∧
      IsHomAlgHom (commBracket (homLieOOperatorMul (leftAction br) RB)) α br α RB :=
  ⟨hbr.isHomLieRep_regular hm, hRB.isHomPreLie hbr hm, hRB.isHomAlgHom_commBracket⟩

end OOperatorsAndRegularReps

section NonMultWitness

/-- **Non-multiplicative regular representation counterexample**: over any characteristic-zero
field `K`, `(nonMultPreLieMul K, dualNumBracket K, nonMultPreLieAlpha K)` is a nontrivial
transposed Hom-Poisson algebra whose regular actions fail `IsHomLieRep` and
`IsTransposedHomPoissonRep`. -/
theorem nonMult_not_regular_rep {K : Type*} [Field K] [CharZero K] :
    IsTransposedHomPoisson (nonMultPreLieMul K) (dualNumBracket K) (nonMultPreLieAlpha K) ∧
      ¬ IsHomLieRep (dualNumBracket K) (nonMultPreLieAlpha K)
        (leftAction (dualNumBracket K)) (nonMultPreLieAlpha K) ∧
      ¬ IsTransposedHomPoissonRep (nonMultPreLieMul K) (dualNumBracket K) (nonMultPreLieAlpha K)
        (leftAction (nonMultPreLieMul K)) (leftAction (dualNumBracket K))
        (nonMultPreLieAlpha K) ∧
      nonMultPreLieMul K ≠ 0 ∧ dualNumBracket K ≠ 0 ∧ nonMultPreLieAlpha K ≠ 0 := by
  have hTP : IsTransposedHomPoisson (nonMultPreLieMul K) (dualNumBracket K)
      (nonMultPreLieAlpha K) := by
    refine ⟨(isHomPreLiePoisson_nonMultPreLie K).1, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩,
        fun x y z ↦ ?_⟩
    · ext i; fin_cases i <;> simp [dualNumBracket_apply]; ring
    · ext i; fin_cases i <;> simp [cyclicSum_apply, dualNumBracket_apply]
    · ext i; fin_cases i <;> simp [dualNumBracket_apply]
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  have hnLie : ¬ IsHomLieRep (dualNumBracket K) (nonMultPreLieAlpha K)
      (leftAction (dualNumBracket K)) (nonMultPreLieAlpha K) := by
    intro hrep
    have h1 := congrFun (hrep.beta_apply e₀ e₁) 1
    simp [dualNumBracket_apply, e₀, e₁] at h1
  refine ⟨hTP, hnLie, fun hrep ↦ hnLie hrep.isHomLieRep, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₀) 1
    simp [e₀] at h1
  · have h1 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₁) 1
    simp [dualNumBracket_apply, e₀, e₁] at h1
  · have h1 := congrFun (LinearMap.congr_fun h e₁) 1
    simp [e₁] at h1

private def lem52Mul (K : Type*) [Field K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x y i ↦ match i with | 0 => 0 | 1 => 2 * x 0 * y 0 | 2 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

@[simp] private theorem lem52Mul_apply (K : Type*) [Field K] (x y : Fin 3 → K) (i : Fin 3) :
    lem52Mul K x y i = match i with | 0 => 0 | 1 => 2 * x 0 * y 0 | 2 => 0 := rfl

private def lem52Act (K : Type*) [Field K] :
    (Fin 3 → K) →ₗ[K] Module.End K (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x v i ↦ match i with | 0 => 0 | 1 => x 0 * v 0 | 2 => x 0 * v 2 + x 1 * v 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

@[simp] private theorem lem52Act_apply (K : Type*) [Field K] (x v : Fin 3 → K) (i : Fin 3) :
    lem52Act K x v i = match i with
      | 0 => 0 | 1 => x 0 * v 0 | 2 => x 0 * v 2 + x 1 * v 1 := rfl

private def lem52Op (K : Type*) [Field K] : (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun v i := match i with | 0 => v 0 | 1 => v 1 | 2 => 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

@[simp] private theorem lem52Op_apply (K : Type*) [Field K] (v : Fin 3 → K) (i : Fin 3) :
    lem52Op K v i = match i with | 0 => v 0 | 1 => v 1 | 2 => 0 := rfl

/-- **Non-bimodule associative $\mathcal{O}$-operator counterexample**: over any
characteristic-zero field `K`, there exist a commutative Hom-associative algebra
`(μ, LinearMap.id)` on `Fin 3 → K`, a genuine Hom-associative bimodule `s₀`, an unconstrained
bilinear action `s` failing `IsHomAssocBimodule`, and an operator `T` satisfying
`IsHomAssocOOperator μ LinearMap.id s LinearMap.id T` whose induced multiplication
`homAssocOOperatorMul s T` fails `IsCommHomAssociative`. -/
theorem lem5_2_non_bimodule_counterexample {K : Type*} [Field K] [CharZero K] :
    ∃ (μ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K))
      (s₀ s : (Fin 3 → K) →ₗ[K] Module.End K (Fin 3 → K))
      (T : (Fin 3 → K) →ₗ[K] (Fin 3 → K)),
      IsCommHomAssociative μ LinearMap.id ∧
        IsHomAssocBimodule μ LinearMap.id s₀ LinearMap.id ∧
        IsHomAssocOOperator μ LinearMap.id s LinearMap.id T ∧
        ¬ IsHomAssocBimodule μ LinearMap.id s LinearMap.id ∧
        ¬ IsCommHomAssociative (homAssocOOperatorMul s T) LinearMap.id := by
  have hμ : IsCommHomAssociative (lem52Mul K) LinearMap.id := by
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;>
      ext i <;> fin_cases i <;> first | (simp; done) | (simp; ring)
  have hs₀ : IsHomAssocBimodule (lem52Mul K) LinearMap.id (leftAction (lem52Mul K))
      LinearMap.id := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩ <;> ext v i <;> fin_cases i <;> simp
  have hT : IsHomAssocOOperator (lem52Mul K) LinearMap.id (lem52Act K) LinearMap.id
      (lem52Op K) := by
    refine ⟨rfl, fun u v ↦ ?_⟩
    ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → K := fun i ↦ if i = 1 then 1 else 0
  have hns : ¬ IsHomAssocBimodule (lem52Mul K) LinearMap.id (lem52Act K) LinearMap.id := by
    intro hs
    have h2 := congrFun (hs.map_mul e₀ e₀ e₁) 2
    simp [e₀, e₁] at h2
  have hncomm : ¬ IsCommHomAssociative (homAssocOOperatorMul (lem52Act K) (lem52Op K))
      LinearMap.id := by
    intro hc
    have h2 := congrFun (hc.assoc e₁ e₁ e₀) 2
    simp [homAssocOOperatorMul_apply, e₀, e₁] at h2
  exact ⟨lem52Mul K, leftAction (lem52Mul K), lem52Act K, lem52Op K, hμ, hs₀, hT, hns, hncomm⟩

private def lem56Br (K : Type*) [Field K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x y i ↦ match i with | 0 => 0 | 1 => x 1 * y 2 - x 2 * y 1 | 2 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

@[simp] private theorem lem56Br_apply (K : Type*) [Field K] (x y : Fin 3 → K) (i : Fin 3) :
    lem56Br K x y i = match i with | 0 => 0 | 1 => x 1 * y 2 - x 2 * y 1 | 2 => 0 := rfl

private def lem56Alpha (K : Type*) [Field K] : Module.End K (Fin 3 → K) where
  toFun x i := match i with | 0 => 2 * x 0 | 1 => x 1 | 2 => x 2
  map_add' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  map_smul' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)

@[simp] private theorem lem56Alpha_apply (K : Type*) [Field K] (x : Fin 3 → K) (i : Fin 3) :
    lem56Alpha K x i = match i with | 0 => 2 * x 0 | 1 => x 1 | 2 => x 2 := rfl

private def lem56Op (K : Type*) [Field K] : (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun v i := match i with | 0 => 0 | 1 => 0 | 2 => v 0 + v 1
  map_add' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  map_smul' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)

@[simp] private theorem lem56Op_apply (K : Type*) [Field K] (v : Fin 3 → K) (i : Fin 3) :
    lem56Op K v i = match i with | 0 => 0 | 1 => 0 | 2 => v 0 + v 1 := rfl

private def lem56Rho (K : Type*) [Field K] :
    (Fin 3 → K) →ₗ[K] Module.End K (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x v i ↦ match i with
      | 0 => x 2 * (v 0 - v 1)
      | 1 => -(x 2 * (v 0 - v 1))
      | 2 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

@[simp] private theorem lem56Rho_apply (K : Type*) [Field K] (x v : Fin 3 → K) (i : Fin 3) :
    lem56Rho K x v i = match i with
      | 0 => x 2 * (v 0 - v 1)
      | 1 => -(x 2 * (v 0 - v 1))
      | 2 => 0 := rfl

/-- **Twisting-map Hom-Lie $\mathcal{O}$-operator counterexample**: over any
characteristic-zero field `K`, there exist a nontrivial Hom-Lie algebra `(br, α)` on
`Fin 3 → K`, a Hom-Lie representation `(ρ, β)` with `β ≠ α`, and a nonzero Hom-Lie
$\mathcal{O}$-operator `T` such that `(homLieOOperatorMul ρ T, β)` satisfies `IsHomPreLie`
whereas `(homLieOOperatorMul ρ T, α)` fails `IsHomPreLie`. -/
theorem lem5_6_printed_alpha_counterexample {K : Type*} [Field K] [CharZero K] :
    ∃ (br : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K))
      (α β : Module.End K (Fin 3 → K))
      (ρ : (Fin 3 → K) →ₗ[K] Module.End K (Fin 3 → K))
      (T : (Fin 3 → K) →ₗ[K] (Fin 3 → K)),
      br ≠ 0 ∧ T ≠ 0 ∧ β ≠ α ∧
        IsHomLieBracket br α ∧
        IsHomLieRep br α ρ β ∧
        IsHomLieOOperator br α ρ β T ∧
        IsHomPreLie (homLieOOperatorMul ρ T) β ∧
        ¬ IsHomPreLie (homLieOOperatorMul ρ T) α := by
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → K := fun i ↦ if i = 1 then 1 else 0
  let e₂ : Fin 3 → K := fun i ↦ if i = 2 then 1 else 0
  have hbr0 : lem56Br K ≠ 0 := fun h ↦ by
    have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₁) e₂) 1
    simp [e₁, e₂] at hv
  have hT0 : lem56Op K ≠ 0 := fun h ↦ by
    have hv := congrFun (LinearMap.congr_fun h e₀) 2
    simp [e₀] at hv
  have hβα : (LinearMap.id : Module.End K (Fin 3 → K)) ≠ lem56Alpha K := fun h ↦ by
    have hv := congrFun (LinearMap.congr_fun h e₀) 0
    simp only [LinearMap.id_apply, lem56Alpha_apply, e₀, Fin.isValue, ↓reduceIte, mul_one] at hv
    exact one_ne_zero (add_left_cancel (a := (1 : K)) (by
      rw [add_zero, one_add_one_eq_two]; exact hv.symm))
  have hLie : IsHomLieBracket (lem56Br K) (lem56Alpha K) := by
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;>
      ext i <;> fin_cases i <;>
        first | (simp [cyclicSum_apply]; done) | (simp [cyclicSum_apply]; ring)
  have hρ : IsHomLieRep (lem56Br K) (lem56Alpha K) (lem56Rho K) LinearMap.id := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩ <;>
      ext v i <;> fin_cases i <;> first | (simp; done) | (simp; ring)
  have hT : IsHomLieOOperator (lem56Br K) (lem56Alpha K) (lem56Rho K) LinearMap.id
      (lem56Op K) := by
    refine ⟨?_, fun u v ↦ ?_⟩
    · ext v i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
  have hnPL : ¬ IsHomPreLie (homLieOOperatorMul (lem56Rho K) (lem56Op K)) (lem56Alpha K) := by
    intro hPL
    have hv := congrFun (hPL e₀ e₁ e₀) 0
    simp only [homAssociator_apply, homLieOOperatorMul_apply, Pi.sub_apply, lem56Rho_apply,
      lem56Op_apply, lem56Alpha_apply, e₀, e₁, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero] at hv
    have hsub := sub_eq_zero.mpr hv.symm
    have h20 : (2 : K) = 0 := by
      convert hsub using 1
      ring
    exact two_ne_zero h20
  exact ⟨lem56Br K, lem56Alpha K, LinearMap.id, lem56Rho K, lem56Op K,
    hbr0, hT0, hβα, hLie, hρ, hT, hT.isHomPreLie hρ, hnPL⟩

end NonMultWitness

/-! ### 2. Defect Characterization, Repaired Theorem 5.10, and `truncPolyK` Witness -/

section DefectsAndRepairedThm510
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- First Hom-pre-Lie Poisson compatibility defect
`(u ◇ v) * β w - β u ◇ (v * w)` for the operations `◇ = homAssocOOperatorMul s T` and
`* = homLieOOperatorMul ρ T` induced on `V`. -/
def homPreLiePoissonOOpDefect₁ (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V)
    (T : V →ₗ[R] A) (u v w : V) : V :=
  homLieOOperatorMul ρ T (homAssocOOperatorMul s T u v) (β w) -
    homAssocOOperatorMul s T (β u) (homLieOOperatorMul ρ T v w)

theorem homPreLiePoissonOOpDefect₁_def (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V)
    (T : V →ₗ[R] A) (u v w : V) :
    homPreLiePoissonOOpDefect₁ s ρ β T u v w =
      homLieOOperatorMul ρ T (homAssocOOperatorMul s T u v) (β w) -
        homAssocOOperatorMul s T (β u) (homLieOOperatorMul ρ T v w) := rfl

@[simp, grind =] theorem homPreLiePoissonOOpDefect₁_apply (s ρ : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (T : V →ₗ[R] A) (u v w : V) :
    homPreLiePoissonOOpDefect₁ s ρ β T u v w =
      ρ (T (s (T u) v + s (T v) u)) (β w) -
        (s (T (β u)) (ρ (T v) w) + s (T (ρ (T v) w)) (β u)) := rfl

/-- Second Hom-pre-Lie Poisson compatibility defect
`((u * v) ◇ β w - (v * u) ◇ β w) - (β u * (v ◇ w) - β v * (u ◇ w))` for the operations
`◇ = homAssocOOperatorMul s T` and `* = homLieOOperatorMul ρ T` induced on `V`. -/
def homPreLiePoissonOOpDefect₂ (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V)
    (T : V →ₗ[R] A) (u v w : V) : V :=
  (homAssocOOperatorMul s T (homLieOOperatorMul ρ T u v) (β w) -
      homAssocOOperatorMul s T (homLieOOperatorMul ρ T v u) (β w)) -
    (homLieOOperatorMul ρ T (β u) (homAssocOOperatorMul s T v w) -
      homLieOOperatorMul ρ T (β v) (homAssocOOperatorMul s T u w))

theorem homPreLiePoissonOOpDefect₂_def (s ρ : A →ₗ[R] Module.End R V) (β : Module.End R V)
    (T : V →ₗ[R] A) (u v w : V) :
    homPreLiePoissonOOpDefect₂ s ρ β T u v w =
      (homAssocOOperatorMul s T (homLieOOperatorMul ρ T u v) (β w) -
          homAssocOOperatorMul s T (homLieOOperatorMul ρ T v u) (β w)) -
        (homLieOOperatorMul ρ T (β u) (homAssocOOperatorMul s T v w) -
          homLieOOperatorMul ρ T (β v) (homAssocOOperatorMul s T u w)) := rfl

@[simp, grind =] theorem homPreLiePoissonOOpDefect₂_apply (s ρ : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (T : V →ₗ[R] A) (u v w : V) :
    homPreLiePoissonOOpDefect₂ s ρ β T u v w =
      (s (T (ρ (T u) v)) (β w) + s (T (β w)) (ρ (T u) v) -
          (s (T (ρ (T v) u)) (β w) + s (T (β w)) (ρ (T v) u))) -
        (ρ (T (β u)) (s (T v) w + s (T w) v) -
          ρ (T (β v)) (s (T u) w + s (T w) u)) := rfl

/-- Expanded representation-theoretic formula for `homPreLiePoissonOOpDefect₁` attached to a
transposed Hom-Poisson $\mathcal{O}$-operator `T` and representation `(s, ρ, β)`. -/
theorem homPreLiePoissonOOpDefect₁_eq {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T)
    (hrep : IsTransposedHomPoissonRep μ br α s ρ β) (u v w : V) :
    homPreLiePoissonOOpDefect₁ s ρ β T u v w =
      s (α (T u)) (ρ (T v) w) - ρ (α (T v)) (s (T u) w) - s (T (ρ (T v) w)) (β u) := by
  simp only [homPreLiePoissonOOpDefect₁_apply, ← hT.mul_apply u v, ← hT.alpha_apply u]
  have h2 := hrep.two_nsmul_mul_apply (T u) (T v) w
  rw [two_nsmul] at h2
  have hsub : ρ (μ (T u) (T v)) (β w) - s (α (T u)) (ρ (T v) w) =
      s (α (T u)) (ρ (T v) w) - ρ (α (T v)) (s (T u) w) := by
    calc ρ (μ (T u) (T v)) (β w) - s (α (T u)) (ρ (T v) w)
        = (ρ (μ (T u) (T v)) (β w) + ρ (α (T v)) (s (T u) w)) -
            s (α (T u)) (ρ (T v) w) - ρ (α (T v)) (s (T u) w) := by abel
      _ = _ := by rw [← h2]; abel
  calc ρ (μ (T u) (T v)) (β w) - (s (α (T u)) (ρ (T v) w) + s (T (ρ (T v) w)) (β u))
      = (ρ (μ (T u) (T v)) (β w) - s (α (T u)) (ρ (T v) w)) - s (T (ρ (T v) w)) (β u) := by abel
    _ = _ := by rw [hsub]

/-- Relation between the two compatibility defects induced by the transposed Hom-Leibniz identity
on `(V, ◇, [·,·]_C, β)`. -/
theorem homPreLiePoissonOOpDefect₂_eq_sub_defect₁ {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T)
    (h : IsTransposedHomPoisson μ br α) (hrep : IsTransposedHomPoissonRep μ br α s ρ β)
    (u v w : V) :
    homPreLiePoissonOOpDefect₂ s ρ β T u v w =
      homPreLiePoissonOOpDefect₁ s ρ β T w u v - homPreLiePoissonOOpDefect₁ s ρ β T w v u := by
  have hTP := hT.isTransposedHomPoisson h hrep
  have htl := hTP.transposedHomLeibniz u v w
  simp only [commBracket_apply, map_sub, two_nsmul] at htl
  have hrel : homPreLiePoissonOOpDefect₂ s ρ β T u v w -
      (homPreLiePoissonOOpDefect₁ s ρ β T w u v -
        homPreLiePoissonOOpDefect₁ s ρ β T w v u) = 0 := by
    simp only [homPreLiePoissonOOpDefect₂_def, homPreLiePoissonOOpDefect₁_def]
    rw [hTP.1.comm (homLieOOperatorMul ρ T u v) (β w),
      hTP.1.comm (homLieOOperatorMul ρ T v u) (β w),
      hTP.1.comm v w, hTP.1.comm u w]
    calc _ = (homAssocOOperatorMul s T (β w) (homLieOOperatorMul ρ T u v) +
            homAssocOOperatorMul s T (β w) (homLieOOperatorMul ρ T u v) -
            (homAssocOOperatorMul s T (β w) (homLieOOperatorMul ρ T v u) +
              homAssocOOperatorMul s T (β w) (homLieOOperatorMul ρ T v u))) -
          ((homLieOOperatorMul ρ T (homAssocOOperatorMul s T w u) (β v) -
              homLieOOperatorMul ρ T (β v) (homAssocOOperatorMul s T w u)) +
            (homLieOOperatorMul ρ T (β u) (homAssocOOperatorMul s T w v) -
              homLieOOperatorMul ρ T (homAssocOOperatorMul s T w v) (β u))) := by abel
      _ = 0 := by rw [← htl]; abel
  exact sub_eq_zero.mp hrel

/-- Characterization of when the induced pair `(homAssocOOperatorMul s T, homLieOOperatorMul ρ T,
β)` on `V` is a Hom-pre-Lie Poisson algebra in terms of the two compatibility defects. -/
theorem isHomPreLiePoisson_oOperator_iff {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T)
    (h : IsTransposedHomPoisson μ br α) (hrep : IsTransposedHomPoissonRep μ br α s ρ β) :
    IsHomPreLiePoisson (homAssocOOperatorMul s T) (homLieOOperatorMul ρ T) β ↔
      homPreLiePoissonOOpDefect₁ s ρ β T = 0 ∧ homPreLiePoissonOOpDefect₂ s ρ β T = 0 := by
  refine ⟨fun hp ↦ ⟨funext fun u ↦ funext fun v ↦ funext fun w ↦ ?_,
      funext fun u ↦ funext fun v ↦ funext fun w ↦ ?_⟩, fun ⟨hd₁, hd₂⟩ ↦ ?_⟩
  · simp only [homPreLiePoissonOOpDefect₁_def, Pi.zero_apply, sub_eq_zero]
    exact hp.2.2.1 u v w
  · simp only [homPreLiePoissonOOpDefect₂_def, Pi.zero_apply, sub_eq_zero]
    exact hp.2.2.2 u v w
  · refine ⟨hT.isHomAssocOOperator.isCommHomAssociative h.isCommHomAssociative
        hrep.isHomAssocBimodule,
      hT.isHomLieOOperator.isHomPreLie hrep.isHomLieRep,
      fun u v w ↦ sub_eq_zero.mp (congrFun (congrFun (congrFun hd₁ u) v) w),
      fun u v w ↦ sub_eq_zero.mp (congrFun (congrFun (congrFun hd₂ u) v) w)⟩

/-- Because the commutator bracket already satisfies the transposed Hom-Leibniz identity, vanishing
of the first compatibility defect alone is necessary and sufficient for
`(homAssocOOperatorMul s T, homLieOOperatorMul ρ T, β)` to be a Hom-pre-Lie Poisson algebra. -/
theorem isHomPreLiePoisson_oOperator_iff_defect₁ {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T)
    (h : IsTransposedHomPoisson μ br α) (hrep : IsTransposedHomPoissonRep μ br α s ρ β) :
    IsHomPreLiePoisson (homAssocOOperatorMul s T) (homLieOOperatorMul ρ T) β ↔
      homPreLiePoissonOOpDefect₁ s ρ β T = 0 := by
  rw [isHomPreLiePoisson_oOperator_iff hT h hrep]
  refine ⟨fun hd ↦ hd.1, fun hd₁ ↦ ⟨hd₁, funext fun u ↦ funext fun v ↦ funext fun w ↦ ?_⟩⟩
  rw [homPreLiePoissonOOpDefect₂_eq_sub_defect₁ hT h hrep u v w, hd₁]
  simp

/-- Repaired conclusion of the transposed Hom-Poisson $\mathcal{O}$-operator theorem: induced
transposed Hom-Poisson structure on `V` (with twist `β`), transposed Hom-Poisson morphism `T`,
Hom-subalgebra structure and restricted transposed Hom-Poisson structure on `LinearMap.range T`,
well-defined induced Hom-pre-Lie product `rangeOOpPreLie` on `LinearMap.range T` whose commutator
equals `rangeBr`, Hom-pair morphisms from `V` onto `LinearMap.range T`, and two-sided Hom-ideal
invariance of `LinearMap.ker T`. -/
theorem transposedHomPoissonOOperator_repaired {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V →ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T)
    (h : IsTransposedHomPoisson μ br α) (hrep : IsTransposedHomPoissonRep μ br α s ρ β) :
    IsTransposedHomPoisson (homAssocOOperatorMul s T)
        (commBracket (homLieOOperatorMul ρ T)) β ∧
      IsHomPairHom (homAssocOOperatorMul s T) (commBracket (homLieOOperatorMul ρ T)) β μ br α T ∧
      Submodule.IsHomSubalgebra μ br α (LinearMap.range T) ∧
      IsTransposedHomPoisson (rangeMul μ hT.isHomSubalgebra_range)
        (rangeBr br hT.isHomSubalgebra_range) (rangeAlpha α hT.isHomSubalgebra_range) ∧
      IsHomPreLie (rangeOOpPreLie hT.isHomLieOOperator) (rangeAlpha α hT.isHomSubalgebra_range) ∧
      commBracket (rangeOOpPreLie hT.isHomLieOOperator) = rangeBr br hT.isHomSubalgebra_range ∧
      IsHomPairHom (homAssocOOperatorMul s T) (homLieOOperatorMul ρ T) β
        (rangeMul μ hT.isHomSubalgebra_range) (rangeOOpPreLie hT.isHomLieOOperator)
        (rangeAlpha α hT.isHomSubalgebra_range) T.rangeRestrict ∧
      IsHomPairHom (homAssocOOperatorMul s T) (commBracket (homLieOOperatorMul ρ T)) β
        (rangeMul μ hT.isHomSubalgebra_range) (rangeBr br hT.isHomSubalgebra_range)
        (rangeAlpha α hT.isHomSubalgebra_range) T.rangeRestrict ∧
      Submodule.IsHomIdeal (homAssocOOperatorMul s T)
        (commBracket (homLieOOperatorMul ρ T)) β (LinearMap.ker T) ∧
      (∀ u w : V, T w = 0 →
        T (homLieOOperatorMul ρ T u w) = 0 ∧ T (homLieOOperatorMul ρ T w u) = 0) :=
  ⟨hT.isTransposedHomPoisson h hrep,
    hT.isHomPairHom,
    hT.isHomSubalgebra_range,
    hT.isTransposedHomPoisson_range h,
    hT.isHomLieOOperator.isHomPreLie_rangeOOpPreLie hrep.isHomLieRep hT.isHomSubalgebra_range,
    hT.isHomLieOOperator.commBracket_rangeOOpPreLie hT.isHomSubalgebra_range,
    hT.isHomPairHom_rangeRestrict,
    hT.isHomPairHom_rangeRestrict_commBracket,
    hT.isHomIdeal_ker,
    fun u w hw ↦ ⟨hT.isHomLieOOperator.ker_invariant hw, by
      simp only [homLieOOperatorMul_apply, hw, map_zero, LinearMap.zero_apply]⟩⟩

end DefectsAndRepairedThm510

section PullbackHomPreLiePoisson
variable {R A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂]

/-- Pulling back a Hom-pre-Lie Poisson structure along an injective Hom-pair morphism. -/
theorem isHomPreLiePoisson_of_injective
    {μ₁ ast₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {μ₂ ast₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂} {f : A₁ →ₗ[R] A₂}
    (hf : IsHomPairHom μ₁ ast₁ α₁ μ₂ ast₂ α₂ f) (hinj : Function.Injective f)
    (h₂ : IsHomPreLiePoisson μ₂ ast₂ α₂) : IsHomPreLiePoisson μ₁ ast₁ α₁ := by
  refine ⟨⟨fun x y ↦ hinj ?_, fun x y z ↦ hinj ?_⟩, fun x y z ↦ hinj ?_,
      fun x y z ↦ hinj ?_, fun x y z ↦ hinj ?_⟩
  · simp only [hf.map_mul, h₂.1.comm (f x) (f y)]
  · simp only [hf.map_mul, hf.map_alpha, h₂.1.assoc (f x) (f y) (f z)]
  · simp only [homAssociator_apply, map_sub, hf.map_br, hf.map_alpha]
    exact h₂.2.1 (f x) (f y) (f z)
  · simp only [hf.map_br, hf.map_mul, hf.map_alpha, h₂.2.2.1 (f x) (f y) (f z)]
  · simp only [map_sub, hf.map_mul, hf.map_br, hf.map_alpha]
    exact h₂.2.2.2 (f x) (f y) (f z)

end PullbackHomPreLiePoisson

section TruncPolyK
variable (K : Type*) [Field K]

/-- Truncated polynomial multiplication `eᵢ · eⱼ = e_{i+j+1}` on `Fin 3 → K`. -/
def truncPolyKMul : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x y i ↦ match i with
      | 0 => 0
      | 1 => x 0 * y 0
      | 2 => x 0 * y 1 + x 1 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem truncPolyKMul_def (x y : Fin 3 → K) :
    truncPolyKMul K x y = fun i ↦ match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => x 0 * y 1 + x 1 * y 0 := rfl
@[simp, grind =] theorem truncPolyKMul_apply (x y : Fin 3 → K) (i : Fin 3) :
    truncPolyKMul K x y i = match i with
      | 0 => 0 | 1 => x 0 * y 0 | 2 => x 0 * y 1 + x 1 * y 0 := rfl

/-- Truncated polynomial Wronskian bracket `[eᵢ, eⱼ] = (j - i) e_{i+j+1}` on `Fin 3 → K`. -/
def truncPolyKBr : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K
    (fun x y i ↦ match i with | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))

theorem truncPolyKBr_def (x y : Fin 3 → K) :
    truncPolyKBr K x y = fun i ↦ match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0 := rfl
@[simp, grind =] theorem truncPolyKBr_apply (x y : Fin 3 → K) (i : Fin 3) :
    truncPolyKBr K x y i = match i with
      | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 - x 1 * y 0 := rfl

/-- Twisting automorphism `α(eᵢ) = 2^(i+1) • eᵢ` on `Fin 3 → K`. -/
def truncPolyKAlpha : Module.End K (Fin 3 → K) where
  toFun x i := match i with | 0 => 2 * x 0 | 1 => 4 * x 1 | 2 => 8 * x 2
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

theorem truncPolyKAlpha_def (x : Fin 3 → K) :
    truncPolyKAlpha K x = fun i ↦ match i with
      | 0 => 2 * x 0 | 1 => 4 * x 1 | 2 => 8 * x 2 := rfl
@[simp, grind =] theorem truncPolyKAlpha_apply (x : Fin 3 → K) (i : Fin 3) :
    truncPolyKAlpha K x i = match i with
      | 0 => 2 * x 0 | 1 => 4 * x 1 | 2 => 8 * x 2 := rfl

/-- Weight-zero Rota--Baxter operator `RB(eᵢ) = (1 / (i + 1)) • eᵢ` on `Fin 3 → K`. -/
def truncPolyKRB : Module.End K (Fin 3 → K) where
  toFun x i := match i with | 0 => x 0 | 1 => (1 / 2 : K) * x 1 | 2 => (1 / 3 : K) * x 2
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

theorem truncPolyKRB_def (x : Fin 3 → K) :
    truncPolyKRB K x = fun i ↦ match i with
      | 0 => x 0 | 1 => (1 / 2 : K) * x 1 | 2 => (1 / 3 : K) * x 2 := rfl
@[simp, grind =] theorem truncPolyKRB_apply (x : Fin 3 → K) (i : Fin 3) :
    truncPolyKRB K x i = match i with
      | 0 => x 0 | 1 => (1 / 2 : K) * x 1 | 2 => (1 / 3 : K) * x 2 := rfl

/-- Linear equivalence bundling `truncPolyKRB K` and its explicit inverse
`(x₀, x₁, x₂) ↦ (x₀, 2 x₁, 3 x₂)` when `2 ≠ 0` and `3 ≠ 0` in `K`. -/
def truncPolyKRBEquiv [CharZero K] : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) where
  toLinearMap := truncPolyKRB K
  invFun x i := match i with | 0 => x 0 | 1 => 2 * x 1 | 2 => 3 * x 2
  left_inv x := by
    ext i; fin_cases i
    · simp
    · change (2 : K) * ((1 / 2 : K) * x 1) = x 1
      have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp [h2]
    · change (3 : K) * ((1 / 3 : K) * x 2) = x 2
      have h3 : (3 : K) ≠ 0 := three_ne_zero; field_simp [h3]
  right_inv x := by
    ext i; fin_cases i
    · simp
    · change (1 / 2 : K) * (2 * x 1) = x 1
      have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp [h2]
    · change (1 / 3 : K) * (3 * x 2) = x 2
      have h3 : (3 : K) ≠ 0 := three_ne_zero; field_simp [h3]

theorem truncPolyKRBEquiv_def [CharZero K] :
    (truncPolyKRBEquiv K).toLinearMap = truncPolyKRB K := rfl
@[simp, grind =] theorem truncPolyKRBEquiv_apply [CharZero K] (x : Fin 3 → K) (i : Fin 3) :
    truncPolyKRBEquiv K x i = truncPolyKRB K x i := rfl
@[simp, grind =] theorem truncPolyKRBEquiv_symm_apply [CharZero K] (x : Fin 3 → K) (i : Fin 3) :
    (truncPolyKRBEquiv K).symm x i = match i with
      | 0 => x 0 | 1 => 2 * x 1 | 2 => 3 * x 2 := rfl

/-- `(truncPolyKMul K, truncPolyKBr K, truncPolyKAlpha K)` is a multiplicative transposed
Hom-Poisson algebra on `Fin 3 → K`. -/
theorem isTransposedHomPoisson_truncPolyK :
    IsTransposedHomPoisson (truncPolyKMul K) (truncPolyKBr K) (truncPolyKAlpha K) ∧
      IsMultiplicativeHomAlg (truncPolyKMul K) (truncPolyKAlpha K) ∧
      IsMultiplicativeHomAlg (truncPolyKBr K) (truncPolyKAlpha K) := by
  refine ⟨⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩,
      fun x y z ↦ ?_⟩, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
    ext i <;> fin_cases i <;> first | (simp; done) | (simp; ring)

/-- Over any characteristic-zero field `K`, `truncPolyKRB K` is an invertible Rota--Baxter
operator on `(truncPolyKMul K, truncPolyKBr K, truncPolyKAlpha K)`. -/
theorem isTransposedHomPoissonRotaBaxter_truncPolyK [CharZero K] :
    IsTransposedHomPoissonRotaBaxter (truncPolyKMul K) (truncPolyKBr K) (truncPolyKAlpha K)
      (truncPolyKRB K) ∧
      Function.Bijective (truncPolyKRB K) ∧
      LinearMap.range (truncPolyKRB K) = ⊤ := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  have hRB : IsTransposedHomPoissonRotaBaxter (truncPolyKMul K) (truncPolyKBr K)
      (truncPolyKAlpha K) (truncPolyKRB K) := by
    refine ⟨⟨?_, fun x y ↦ ?_⟩, ⟨?_, fun x y ↦ ?_⟩⟩
    · ext x i; fin_cases i <;> first | (simp; done) | (simp; ring)
    · ext i; fin_cases i
      · simp [leftAction_apply]
      · simp only [leftAction_apply, Pi.add_apply, truncPolyKMul_apply, truncPolyKRB_apply]
        field_simp [h2]; ring
      · simp only [leftAction_apply, Pi.add_apply, truncPolyKMul_apply, truncPolyKRB_apply]
        field_simp [h2, h3]; ring
    · ext x i; fin_cases i <;> first | (simp; done) | (simp; ring)
    · ext i; fin_cases i
      · simp [leftAction_apply]
      · simp [leftAction_apply]
      · simp only [leftAction_apply, Pi.sub_apply, truncPolyKBr_apply, truncPolyKRB_apply]
        field_simp [h2, h3]; ring
  exact ⟨hRB, (truncPolyKRBEquiv K).bijective,
    LinearMap.range_eq_top.mpr (truncPolyKRBEquiv K).surjective⟩

/-- `truncPolyKRB K` induces a transposed Hom-Poisson structure on `Fin 3 → K`. -/
theorem isTransposedHomPoisson_truncPolyK_induced [CharZero K] :
    IsTransposedHomPoisson (homAssocOOperatorMul (leftAction (truncPolyKMul K)) (truncPolyKRB K))
      (commBracket (homLieOOperatorMul (leftAction (truncPolyKBr K)) (truncPolyKRB K)))
      (truncPolyKAlpha K) :=
  (isTransposedHomPoissonRotaBaxter_truncPolyK K).1.isTransposedHomPoisson
    (isTransposedHomPoisson_truncPolyK K).1
    (isTransposedHomPoisson_truncPolyK K).2.1
    (isTransposedHomPoisson_truncPolyK K).2.2

/-- **Hom-pre-Lie Poisson obstruction witness**: over any characteristic-zero field `K`, although
`truncPolyKRB K` is an invertible transposed Hom-Poisson Rota--Baxter operator, the induced pair
`(homAssocOOperatorMul (leftAction (truncPolyKMul K)) (truncPolyKRB K),
homLieOOperatorMul (leftAction (truncPolyKBr K)) (truncPolyKRB K), truncPolyKAlpha K)` explicitly
fails `IsHomPreLiePoisson`. -/
theorem not_isHomPreLiePoisson_truncPolyK_induced [CharZero K] :
    ¬ IsHomPreLiePoisson (homAssocOOperatorMul (leftAction (truncPolyKMul K)) (truncPolyKRB K))
      (homLieOOperatorMul (leftAction (truncPolyKBr K)) (truncPolyKRB K)) (truncPolyKAlpha K) := by
  intro h
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  have hc := congrFun (h.2.2.1 e₀ e₀ e₀) 2
  simp only [homAssocOOperatorMul_apply, homLieOOperatorMul_apply, leftAction_apply,
    Pi.add_apply, truncPolyKAlpha_apply, truncPolyKRB_apply, truncPolyKBr_apply,
    truncPolyKMul_apply, e₀, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero,
    mul_one, zero_mul] at hc
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h20 : (2 : K) = 0 := by
    have hmul := congrArg (· * (-1 : K)) hc
    field_simp [h2] at hmul
    calc (2 : K) = -(0 - (1 + 1)) := by ring
      _ = -0 := hmul
      _ = 0 := neg_zero
  exact h2 h20

/-- **Range obstruction witness**: the induced structure `(rangeMul, rangeOOpPreLie, rangeAlpha)`
on `LinearMap.range (truncPolyKRB K)` also fails `IsHomPreLiePoisson`. -/
theorem not_isHomPreLiePoisson_truncPolyK_range [CharZero K] :
    ¬ IsHomPreLiePoisson
      (rangeMul (truncPolyKMul K)
        (isTransposedHomPoissonRotaBaxter_truncPolyK K).1.isHomSubalgebra_range)
      (rangeOOpPreLie
        (isTransposedHomPoissonRotaBaxter_truncPolyK K).1.isHomLieOOperator)
      (rangeAlpha (truncPolyKAlpha K)
        (isTransposedHomPoissonRotaBaxter_truncPolyK K).1.isHomSubalgebra_range) := by
  intro hRange
  have hPair :=
    (isTransposedHomPoissonRotaBaxter_truncPolyK
      K).1.isTransposedHomPoissonOOperator.isHomPairHom_rangeRestrict
  have hinj : Function.Injective (truncPolyKRB K).rangeRestrict := by
    intro u v huv
    apply (truncPolyKRBEquiv K).injective
    exact congrArg Subtype.val huv
  exact not_isHomPreLiePoisson_truncPolyK_induced K
    (isHomPreLiePoisson_of_injective hPair hinj hRange)

/-- Nontriviality of the `truncPolyK` witness over any characteristic-zero field `K`. -/
theorem truncPolyK_nontrivial [CharZero K] :
    truncPolyKMul K ≠ 0 ∧ truncPolyKBr K ≠ 0 ∧ truncPolyKAlpha K ≠ LinearMap.id ∧
      truncPolyKRB K ≠ 0 ∧ truncPolyKRB K ≠ LinearMap.id ∧
      commBracket (homLieOOperatorMul (leftAction (truncPolyKBr K)) (truncPolyKRB K)) ≠ 0 := by
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → K := fun i ↦ if i = 1 then 1 else 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₀) 1
    simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₁) 2
    simp [e₀, e₁] at hv
  · have hv := congrFun (LinearMap.congr_fun h e₀) 0
    simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun h e₀) 0; simp [e₀] at hv
  · have hv := congrFun (LinearMap.congr_fun h e₁) 1
    simp only [truncPolyKRB_apply, LinearMap.id_apply, e₁, Fin.isValue, ↓reduceIte, mul_one] at hv
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have h21 : (1 : K) = 2 := by
      have hmul := congrArg (· * 2) hv
      field_simp [h2] at hmul
      exact hmul
    exact one_ne_zero (add_left_cancel (a := (1 : K)) (by
      rw [add_zero, one_add_one_eq_two]; exact h21.symm))
  · have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h e₀) e₁) 2
    simp only [commBracket_apply, homLieOOperatorMul_apply, leftAction_apply, LinearMap.zero_apply,
      Pi.zero_apply, Pi.sub_apply, truncPolyKRB_apply, truncPolyKBr_apply, e₀, e₁, Fin.isValue,
      ↓reduceIte, zero_ne_one, Fin.reduceEq, mul_zero, sub_zero, mul_one] at hv
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have h3 : (3 : K) = 0 := by
      have hmul := congrArg (· * 2) hv
      field_simp [h2] at hmul
      calc (3 : K) = 2 - (0 * 2 - 1) := by ring
        _ = 0 * 2 := hmul
        _ = 0 := zero_mul 2
    exact three_ne_zero h3

end TruncPolyK

/-! ### 3. Invertible O-Operators: Counterexamples and Repaired Hom-Lie Correspondence -/

section InvOOperators
variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Transported commutative product `x ·' y = T (s x (T.symm y) + s y (T.symm x))` attached to an
action `s` and a linear equivalence `T : V ≃ₗ[R] A`. -/
def invOOpCommMul (s : A →ₗ[R] Module.End R V) (T : V ≃ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ T (s x (T.symm y) + s y (T.symm x)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, ← smul_add])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, ← smul_add])

theorem invOOpCommMul_def (s : A →ₗ[R] Module.End R V) (T : V ≃ₗ[R] A) (x y : A) :
    invOOpCommMul s T x y = T (s x (T.symm y) + s y (T.symm x)) := rfl

@[simp, grind =] theorem invOOpCommMul_apply (s : A →ₗ[R] Module.End R V) (T : V ≃ₗ[R] A)
    (x y : A) : invOOpCommMul s T x y = T (s x (T.symm y) + s y (T.symm x)) := rfl

/-- Transported Hom-pre-Lie product `x *' y = T (ρ x (T.symm y))` attached to an action `ρ` and a
linear equivalence `T : V ≃ₗ[R] A`. -/
def invOOpPreLie (ρ : A →ₗ[R] Module.End R V) (T : V ≃ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ T (ρ x (T.symm y)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

theorem invOOpPreLie_def (ρ : A →ₗ[R] Module.End R V) (T : V ≃ₗ[R] A) (x y : A) :
    invOOpPreLie ρ T x y = T (ρ x (T.symm y)) := rfl

@[simp, grind =] theorem invOOpPreLie_apply (ρ : A →ₗ[R] Module.End R V) (T : V ≃ₗ[R] A)
    (x y : A) : invOOpPreLie ρ T x y = T (ρ x (T.symm y)) := rfl

/-- When `T : V ≃ₗ[R] A` is an associative $\mathcal{O}$-operator on `(μ, α)` with respect to
`(s, β)`, `invOOpCommMul s T` recovers `μ`. -/
theorem invOOpCommMul_eq_of_isHomAssocOOperator {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V ≃ₗ[R] A}
    (hT : IsHomAssocOOperator μ α s β T.toLinearMap) : invOOpCommMul s T = μ := by
  ext x y
  have hm := hT.mul_apply (T.symm x) (T.symm y)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hm
  exact hm.symm

end InvOOperators

section Cor511Counterexamples

/-- `(K, LinearMap.mul K K, 0, LinearMap.id)` is a pre-Lie Poisson (hence Hom-pre-Lie Poisson)
algebra whose sub-adjacent transposed Hom-Poisson algebra is `(K, LinearMap.mul K K, 0,
LinearMap.id)`. -/
theorem isHomPreLiePoisson_baseField (K : Type*) [Field K] :
    IsHomPreLiePoisson (LinearMap.mul K K) (0 : K →ₗ[K] K →ₗ[K] K) LinearMap.id ∧
      commBracket (0 : K →ₗ[K] K →ₗ[K] K) = 0 :=
  ⟨⟨⟨fun x y ↦ mul_comm x y, fun x y z ↦ mul_assoc x y z⟩,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
    by ext; simp⟩

/-- **Non-invertibility obstruction (`⇒`)**: over any characteristic-zero field `K`,
`(K, LinearMap.mul K K, 0, LinearMap.id)` is the sub-adjacent transposed Hom-Poisson
algebra of a pre-Lie Poisson algebra, yet for EVERY `K`-vector space `V`, EVERY representation
`(s, ρ, β, V)`, and EVERY linear equivalence `T : V ≃ₗ[K] K`, `T.toLinearMap` fails
`IsTransposedHomPoissonOOperator`. -/
theorem not_exists_invertible_oOperator_baseField
    {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V]
    {s ρ : K →ₗ[K] Module.End K V} {β : Module.End K V} (T : V ≃ₗ[K] K)
    (hrep : IsTransposedHomPoissonRep (LinearMap.mul K K) 0 LinearMap.id s ρ β) :
    ¬ IsTransposedHomPoissonOOperator (LinearMap.mul K K) 0 LinearMap.id s ρ β T.toLinearMap := by
  intro hT
  let v₀ : V := T.symm (1 : K)
  have hv₀ : T v₀ = 1 := T.apply_symm_apply 1
  have hβ : β v₀ = v₀ := T.injective (by
    simpa [LinearMap.id_apply] using (hT.isHomAssocOOperator.alpha_apply v₀).symm)
  have hm := hT.isHomAssocOOperator.mul_apply v₀ v₀
  simp only [LinearMap.mul_apply', LinearEquiv.coe_coe, hv₀, mul_one, map_add] at hm
  set c : K := T (s 1 v₀)
  have h2c : (2 : K) * c = 1 := by
    rw [two_mul]
    exact hm.symm
  have hdecomp : s 1 v₀ = c • v₀ := T.injective (by
    simp only [map_smul, smul_eq_mul, hv₀, mul_one, c])
  have hhs := hrep.isHomAssocBimodule.map_mul 1 1 v₀
  simp only [hβ, LinearMap.id_apply, hdecomp, map_smul] at hhs
  have hcc : c * c = c := by
    have hThs := congrArg T hhs
    simp only [LinearMap.mul_apply', mul_one, map_smul, smul_eq_mul, hv₀] at hThs
    exact hThs.symm
  have h12 : (1 : K) = 2 := calc
    (1 : K) = (2 * c) * (2 * c) := by rw [h2c, mul_one]
    _ = 4 * (c * c) := by ring
    _ = 2 * (2 * c) := by rw [hcc]; ring
    _ = 2 := by rw [h2c, mul_one]
  exact one_ne_zero (add_left_cancel (a := (1 : K)) (by
    rw [add_zero, one_add_one_eq_two]; exact h12.symm))

/-- On any nontrivial commutative ring `R`, `LinearMap.id` is never a transposed Hom-Poisson
$\mathcal{O}$-operator for `(LinearMap.mul R R, br, LinearMap.id)` with respect to `(leftAction
(LinearMap.mul R R), ρ, LinearMap.id)`. -/
theorem not_isTransposedHomPoissonOOperator_id (R : Type*) [CommRing R] [Nontrivial R]
    (br : R →ₗ[R] R →ₗ[R] R) (ρ : R →ₗ[R] Module.End R R) :
    ¬ IsTransposedHomPoissonOOperator (LinearMap.mul R R) br LinearMap.id
      (leftAction (LinearMap.mul R R)) ρ LinearMap.id LinearMap.id :=
  fun h ↦ LinearMap.not_isHomAssocOOperator_id R h.isHomAssocOOperator

/-- **Constructive-formula obstruction (`⇐`)**: over any characteristic-zero field `K`, the
formula `x *' y = T (ρ x (T.symm y))` applied to `truncPolyK K` and the invertible Rota--Baxter
operator `truncPolyKRBEquiv K` fails `IsHomPreLiePoisson`. -/
theorem not_isHomPreLiePoisson_invOOpPreLie_truncPolyK
    {K : Type*} [Field K] [CharZero K] :
    ¬ IsHomPreLiePoisson (truncPolyKMul K)
      (invOOpPreLie (leftAction (truncPolyKBr K)) (truncPolyKRBEquiv K)) (truncPolyKAlpha K) := by
  intro h
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  have hc := congrFun (h.2.2.1 e₀ e₀ e₀) 2
  simp only [invOOpPreLie_apply, leftAction_apply, truncPolyKMul_apply, truncPolyKAlpha_apply,
    truncPolyKRBEquiv_apply, truncPolyKRBEquiv_symm_apply, truncPolyKRB_apply, truncPolyKBr_apply,
    e₀, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero, mul_one, zero_sub] at hc
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  have h20 : (2 : K) = 0 := by
    have hmul := congrArg (· * (-3 : K)) hc
    field_simp [h3] at hmul
    calc (2 : K) = -(3 * 0) := hmul
      _ = 0 := by ring
  exact two_ne_zero h20

end Cor511Counterexamples

section RepairedHomLieAndCompatibility
universe u
variable {R : Type*} {A : Type u} {V : Type*}
  [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- `LinearMap.id` is always a Hom-Lie $\mathcal{O}$-operator on `(commBracket ast, α)` with
respect to `(leftAction ast, α)`. -/
theorem isHomLieOOperator_commBracket_id (ast : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomLieOOperator (commBracket ast) α (leftAction ast) α LinearMap.id :=
  ⟨rfl, fun x y ↦ by simp only [commBracket_apply, LinearMap.id_apply, leftAction_apply]⟩

/-- `(leftAction ast, α)` is a Hom-Lie representation of `(commBracket ast, α)` if and only if
`(ast, α)` is a multiplicative Hom-pre-Lie algebra. -/
theorem isHomLieRep_commBracket_leftAction_iff (ast : A →ₗ[R] A →ₗ[R] A)
    (α : Module.End R A) :
    IsHomLieRep (commBracket ast) α (leftAction ast) α ↔
      IsHomPreLie ast α ∧ IsMultiplicativeHomAlg ast α := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩,
      fun ⟨hPL, hm⟩ ↦ ⟨fun x y ↦ ?_, fun x ↦ ?_⟩⟩
  · have hz := LinearMap.congr_fun (h1 x y) z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply, commBracket_apply,
      map_sub] at hz
    simp only [homAssociator_apply]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hz]; abel)
  · simpa only [LinearMap.comp_apply, leftAction_apply] using LinearMap.congr_fun (h2 x) y
  · ext z
    have hp := hPL x y z
    simp only [homAssociator_apply] at hp
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply, commBracket_apply,
      map_sub]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hp]; abel)
  · ext z; simp only [LinearMap.comp_apply, leftAction_apply, hm x z]

/-- An invertible Hom-Lie $\mathcal{O}$-operator `T : V ≃ₗ[R] A` induces a Hom-pre-Lie algebra
`(invOOpPreLie ρ T, α)` on `A`. -/
theorem isHomPreLie_invOOpPreLie {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V ≃ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T.toLinearMap) (hρ : IsHomLieRep br α ρ β) :
    IsHomPreLie (invOOpPreLie ρ T) α := by
  have hPL := hT.isHomPreLie hρ
  have hα : ∀ u : V, α (T u) = T (β u) := fun u ↦ hT.alpha_apply u
  have hTα : ∀ x : A, T (β (T.symm x)) = α x := fun x ↦ by
    rw [← hα (T.symm x), T.apply_symm_apply]
  have hTβ : ∀ x : A, T.symm (α x) = β (T.symm x) := fun x ↦ T.injective (by
    rw [T.apply_symm_apply, hTα])
  intro x y z
  have hp := congrArg T (hPL (T.symm x) (T.symm y) (T.symm z))
  simp only [homAssociator_apply, homLieOOperatorMul_apply, LinearEquiv.coe_coe,
    T.apply_symm_apply, map_sub] at hp
  simpa only [homAssociator_apply, invOOpPreLie_apply, T.symm_apply_apply, hTβ, hTα] using hp

/-- The Hom-pre-Lie product `invOOpPreLie ρ T` induced by an invertible Hom-Lie
$\mathcal{O}$-operator is multiplicative with respect to `α`. -/
theorem isMultiplicativeHomAlg_invOOpPreLie {br : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V ≃ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T.toLinearMap) (hρ : IsHomLieRep br α ρ β) :
    IsMultiplicativeHomAlg (invOOpPreLie ρ T) α := by
  have hα : ∀ u : V, α (T u) = T (β u) := fun u ↦ hT.alpha_apply u
  have hTβ : ∀ y : A, T.symm (α y) = β (T.symm y) := fun y ↦ T.injective (by
    rw [T.apply_symm_apply, ← hα (T.symm y), T.apply_symm_apply])
  intro x y
  simp only [invOOpPreLie_apply, hTβ, hα, hρ.beta_apply]

/-- The commutator bracket of `invOOpPreLie ρ T` coincides with `br` whenever `T : V ≃ₗ[R] A` is
an invertible Hom-Lie $\mathcal{O}$-operator. -/
theorem commBracket_invOOpPreLie {br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V ≃ₗ[R] A}
    (hT : IsHomLieOOperator br α ρ β T.toLinearMap) :
    commBracket (invOOpPreLie ρ T) = br := by
  ext x y
  have hb := hT.br_apply (T.symm x) (T.symm y)
  simp only [LinearEquiv.coe_coe, T.apply_symm_apply, map_sub] at hb
  simp only [commBracket_apply, invOOpPreLie_apply, hb]

/-- **Repaired Hom-Lie correspondence**: a Hom-Lie algebra `(br, α)` on `A` admits a compatible
multiplicative Hom-pre-Lie structure `(ast, α)` if and only if `(br, α)` admits an invertible
Hom-Lie $\mathcal{O}$-operator `T : V ≃ₗ[R] A` associated to some Hom-Lie representation
`(ρ, β, V)`. -/
theorem exists_multiplicative_homPreLie_iff_exists_invertible_homLieOOperator
    (br : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    (∃ ast : A →ₗ[R] A →ₗ[R] A,
        IsHomPreLie ast α ∧ IsMultiplicativeHomAlg ast α ∧ commBracket ast = br) ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module R V) (ρ : A →ₗ[R] Module.End R V)
        (β : Module.End R V) (T : V ≃ₗ[R] A),
        IsHomLieRep br α ρ β ∧ IsHomLieOOperator br α ρ β T.toLinearMap := by
  constructor
  · rintro ⟨ast, hPL, hm, rfl⟩
    refine ⟨A, inferInstance, inferInstance, leftAction ast, α, LinearEquiv.refl R A,
      (isHomLieRep_commBracket_leftAction_iff ast α).mpr ⟨hPL, hm⟩,
      isHomLieOOperator_commBracket_id ast α⟩
  · rintro ⟨V, _, _, ρ, β, T, hρ, hT⟩
    exact ⟨invOOpPreLie ρ T, isHomPreLie_invOOpPreLie hT hρ,
      isMultiplicativeHomAlg_invOOpPreLie hT hρ, commBracket_invOOpPreLie hT⟩

/-- **Compatibility defect criterion**: for an invertible transposed Hom-Poisson
$\mathcal{O}$-operator `T : V ≃ₗ[R] A`, the induced structure `(μ, invOOpPreLie ρ T, α)` on `A`
is a Hom-pre-Lie Poisson algebra (with sub-adjacent transposed Hom-Poisson algebra `(μ, br, α)`) if
and only if `homPreLiePoissonOOpDefect₁ s ρ β T.toLinearMap = 0`. -/
theorem isHomPreLiePoisson_invOOpPreLie_iff {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {s ρ : A →ₗ[R] Module.End R V} {β : Module.End R V} {T : V ≃ₗ[R] A}
    (hT : IsTransposedHomPoissonOOperator μ br α s ρ β T.toLinearMap)
    (h : IsTransposedHomPoisson μ br α) (hrep : IsTransposedHomPoissonRep μ br α s ρ β) :
    IsHomPreLiePoisson μ (invOOpPreLie ρ T) α ↔
      homPreLiePoissonOOpDefect₁ s ρ β T.toLinearMap = 0 := by
  have hPair : IsHomPairHom (homAssocOOperatorMul s T.toLinearMap)
      (homLieOOperatorMul ρ T.toLinearMap) β μ (invOOpPreLie ρ T) α T.toLinearMap := by
    refine ⟨hT.equivariant.symm, fun u v ↦ ?_, fun u v ↦ ?_⟩
    · exact (hT.mul_apply u v).symm
    · simp only [homLieOOperatorMul_apply, invOOpPreLie_apply, LinearEquiv.coe_coe,
        T.symm_apply_apply]
  have hPairInv : IsHomPairHom μ (invOOpPreLie ρ T) α (homAssocOOperatorMul s T.toLinearMap)
      (homLieOOperatorMul ρ T.toLinearMap) β T.symm.toLinearMap := by
    refine ⟨?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · ext x; apply T.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, T.apply_symm_apply]
      have hα := hT.alpha_apply (T.symm x)
      simp only [LinearEquiv.coe_coe, T.apply_symm_apply] at hα
      exact hα
    · apply T.injective
      have hm := hT.mul_apply (T.symm x) (T.symm y)
      simp only [LinearEquiv.coe_coe, T.apply_symm_apply] at hm
      simpa only [LinearEquiv.coe_coe, T.apply_symm_apply, homAssocOOperatorMul_apply] using hm
    · apply T.injective
      simp only [LinearEquiv.coe_coe, T.apply_symm_apply, invOOpPreLie_apply,
        homLieOOperatorMul_apply]
  rw [← isHomPreLiePoisson_oOperator_iff_defect₁ hT h hrep]
  exact ⟨fun hp ↦ isHomPreLiePoisson_of_injective hPair T.injective hp,
    fun hp ↦ isHomPreLiePoisson_of_injective hPairInv T.symm.injective hp⟩

end RepairedHomLieAndCompatibility

/-! ### 4. Rota--Baxter Specialization (Repaired Example 5.12) -/

section RepairedExample512
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- When `μ` is symmetric, `homAssocOOperatorMul (leftAction μ) RB x y = μ (RB x) y + μ x (RB y)`.
-/
theorem homAssocOOperatorMul_leftAction_apply {μ : A →ₗ[R] A →ₗ[R] A} (hμ : IsSymmMul μ)
    (RB : Module.End R A) (x y : A) :
    homAssocOOperatorMul (leftAction μ) RB x y = μ (RB x) y + μ x (RB y) := by
  simp only [homAssocOOperatorMul_apply, leftAction_apply, hμ (RB y) x]

/-- When `br` is skew-symmetric, `commBracket (homLieOOperatorMul (leftAction br) RB) x y =
br (RB x) y + br x (RB y)`. -/
theorem commBracket_homLieOOperatorMul_leftAction_apply {br : A →ₗ[R] A →ₗ[R] A}
    (hbr : IsSkewMul br) (RB : Module.End R A) (x y : A) :
    commBracket (homLieOOperatorMul (leftAction br) RB) x y = br (RB x) y + br x (RB y) := by
  simp only [commBracket_apply, homLieOOperatorMul_apply, leftAction_apply, hbr (RB y) x,
    sub_neg_eq_add]

/-- Repaired Rota--Baxter construction: under multiplicativity of `(μ, α)` and `(br, α)`, a
Rota--Baxter operator `RB` on a transposed Hom-Poisson algebra `(μ, br, α)` induces a transposed
Hom-Poisson structure `(homAssocOOperatorMul (leftAction μ) RB, commBracket (homLieOOperatorMul
(leftAction br) RB), α)` on `A` such that `RB` is a transposed Hom-Poisson morphism into
`(μ, br, α)`. -/
theorem transposedHomPoissonRotaBaxter_repaired {μ br : A →ₗ[R] A →ₗ[R] A}
    {α RB : Module.End R A} (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB)
    (h : IsTransposedHomPoisson μ br α)
    (hμ : IsMultiplicativeHomAlg μ α) (hbr : IsMultiplicativeHomAlg br α) :
    IsTransposedHomPoisson (homAssocOOperatorMul (leftAction μ) RB)
        (commBracket (homLieOOperatorMul (leftAction br) RB)) α ∧
      IsHomPairHom (homAssocOOperatorMul (leftAction μ) RB)
        (commBracket (homLieOOperatorMul (leftAction br) RB)) α μ br α RB :=
  ⟨hRB.isTransposedHomPoisson h hμ hbr, hRB.isHomPairHom⟩

/-- Defect characterization for when a Rota--Baxter operator `RB` on a multiplicative transposed
Hom-Poisson algebra `(μ, br, α)` induces a Hom-pre-Lie Poisson algebra. -/
theorem isHomPreLiePoisson_rotaBaxter_iff {μ br : A →ₗ[R] A →ₗ[R] A}
    {α RB : Module.End R A} (hRB : IsTransposedHomPoissonRotaBaxter μ br α RB)
    (h : IsTransposedHomPoisson μ br α)
    (hμ : IsMultiplicativeHomAlg μ α) (hbr : IsMultiplicativeHomAlg br α) :
    IsHomPreLiePoisson (homAssocOOperatorMul (leftAction μ) RB)
        (homLieOOperatorMul (leftAction br) RB) α ↔
      homPreLiePoissonOOpDefect₁ (leftAction μ) (leftAction br) α RB = 0 :=
  isHomPreLiePoisson_oOperator_iff_defect₁ hRB.isTransposedHomPoissonOOperator h
    (h.isTransposedHomPoissonRep_regular hμ hbr)

end RepairedExample512

end Papers.arxiv_2106_03277
