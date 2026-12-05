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

public import PaperLib.Algebra.HomAlgebra.TransposedPoisson

/-!
# Transposed Hom-Poisson Algebras: Foundations, Constructions, Yau Twists, and Incompatibility

Formalization of Section 2 (Part 1: Foundations, Constructions, Yau Twists, and Incompatibility) of
Ismail Laraiedh and Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras and
bialgebras*, `arXiv:2106.03277v1`, building on `PaperLib.Algebra.HomAlgebra.TransposedPoisson`.

## Main declarations

- Paper-level interfaces over a field `K` of characteristic `0`:
  `Papers.arxiv_2106_03277.isHomIntertwiner_iff_apply`,
  `Papers.arxiv_2106_03277.isMultiplicativeHomAlg_iff_isHomAlgHom`,
  `Papers.arxiv_2106_03277.isHomAssociative_iff_homAssociator`,
  `Papers.arxiv_2106_03277.isCommHomAssociative_iff_comm_homAssociator`,
  `Papers.arxiv_2106_03277.isHomDerivation_iff_apply`,
  `Papers.arxiv_2106_03277.isHomLieBracket_iff_alt`,
  `Papers.arxiv_2106_03277.isHomPoisson_iff_left`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_iff_half`,
  `Papers.arxiv_2106_03277.isHomIdeal_isHomSubalgebra`,
  `Papers.arxiv_2106_03277.isHomLieBracket_commDerivBracket`,
  `Papers.arxiv_2106_03277.isHomPoisson_commDerivBracket`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_homTensor`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_homWronskianBracket`,
  `Papers.arxiv_2106_03277.cyclic_mul_apply_of_isTransposedHomPoisson`,
  `Papers.arxiv_2106_03277.isHomPoisson_and_isTransposedHomPoisson_of_mul_zero`,
  `Papers.arxiv_2106_03277.isHomPoisson_and_isTransposedHomPoisson_of_br_zero`,
  `Papers.arxiv_2106_03277.isHomPoisson_and_isTransposedHomPoisson_iff`,
  `Papers.arxiv_2106_03277.yauTwist_of_transposedPoisson`,
  `Papers.arxiv_2106_03277.yauTwist_isHomPairHom`,
  `Papers.arxiv_2106_03277.not_isRigid_of_yauTwist`,
  `Papers.arxiv_2106_03277.nonRigid_witness_2d`.
- Two- and three-dimensional commutative Hom-associative examples:
  `Papers.arxiv_2106_03277.ex26Mul₁`, `Papers.arxiv_2106_03277.ex26Mul₁_def`,
  `Papers.arxiv_2106_03277.ex26Alpha₁`, `Papers.arxiv_2106_03277.ex26Alpha₁_def`,
  `Papers.arxiv_2106_03277.ex26Mul₂`, `Papers.arxiv_2106_03277.ex26Mul₂_def`,
  `Papers.arxiv_2106_03277.ex26Alpha₂`, `Papers.arxiv_2106_03277.ex26Alpha₂_def`,
  `Papers.arxiv_2106_03277.ex27Mul₁`, `Papers.arxiv_2106_03277.ex27Mul₁_def`,
  `Papers.arxiv_2106_03277.ex27Alpha₁`, `Papers.arxiv_2106_03277.ex27Alpha₁_def`,
  `Papers.arxiv_2106_03277.ex27Mul₂`, `Papers.arxiv_2106_03277.ex27Mul₂_def`,
  `Papers.arxiv_2106_03277.ex27Alpha₂`, `Papers.arxiv_2106_03277.ex27Alpha₂_def`.
- Parametric Hom-Poisson family, counterexamples, and sharp parameter characterization:
  `Papers.arxiv_2106_03277.ex218Mul`, `Papers.arxiv_2106_03277.ex218Br`,
  `Papers.arxiv_2106_03277.ex218Alpha`,
  `Papers.arxiv_2106_03277.not_isCommHomAssociative_ex218_counterexample`,
  `Papers.arxiv_2106_03277.not_isHomPoisson_ex218_counterexample`,
  `Papers.arxiv_2106_03277.not_isHomPoisson_ex218_homAssoc_counterexample`,
  `Papers.arxiv_2106_03277.isHomPoisson_ex218_iff`,
  `Papers.arxiv_2106_03277.isHomPoisson_ex218_nontrivial_witness`.
- Two-dimensional Wronskian family, incompatibility test, and sign repairs:
  `Papers.arxiv_2106_03277.ex224Mul`, `Papers.arxiv_2106_03277.ex224Deriv`,
  `Papers.arxiv_2106_03277.ex224Br`, `Papers.arxiv_2106_03277.ex224Alpha`,
  `Papers.arxiv_2106_03277.not_isCommHomAssociative_ex224_neg_id`,
  `Papers.arxiv_2106_03277.not_isTransposedHomPoisson_ex224_neg_id`,
  `Papers.arxiv_2106_03277.not_isHomPoisson_ex224_neg_id`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_ex224`,
  `Papers.arxiv_2106_03277.isHomPoisson_ex224_iff`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_dualNum_ex224`,
  `Papers.arxiv_2106_03277.isHomPoisson_dualNum_ex224_iff`.
- Multiplication-twist construction from untwisted transposed Poisson algebras:
  `Papers.arxiv_2106_03277.mixed_mul_bracket_of_id`,
  `Papers.arxiv_2106_03277.mixed_mul_bracket_ring`,
  `Papers.arxiv_2106_03277.isHomLieBracket_mul_left`,
  `Papers.arxiv_2106_03277.isHomLieBracket_mulLeft`,
  `Papers.arxiv_2106_03277.isCommHomAssociative_mul_left`,
  `Papers.arxiv_2106_03277.isCommHomAssociative_mulLeft`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_mul_left`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_mulLeft`.
- Two-dimensional multiplication-twist example, counterexample, and sharp repair:
  `Papers.arxiv_2106_03277.ex229Mul`, `Papers.arxiv_2106_03277.ex229Alpha`,
  `Papers.arxiv_2106_03277.ex229BrBad`, `Papers.arxiv_2106_03277.ex229BrFixed`,
  `Papers.arxiv_2106_03277.not_isTransposedHomPoisson_ex229Bad_id`,
  `Papers.arxiv_2106_03277.not_isTransposedHomPoisson_ex229Bad_alpha`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_ex229Fixed_id`,
  `Papers.arxiv_2106_03277.isTransposedHomPoisson_ex229Fixed`.

## Source correspondence

- `main.tex` (`arXiv:2106.03277v1`, Section 2 ``):
  - Defs 2.1–2.5 (``, ``),
    Ex 2.6(1)–(2), Ex 2.7(1)–(2), Def 2.8 (``).
  - Def 2.12 (``, ``),
    Ex 2.13 (``).
  - Def 2.17 (``, ``),
    Ex 2.18, Prop 2.19.
  - Def 2.20 (``), Def 2.21, Prop 2.22, Prop 2.23 (``),
    Ex 2.24 (``).
  - Lem 2.25 (``, ``),
    Lem 2.26 (``, ``), Lem 2.27 (``),
    Thm 2.28 (``), Ex 2.29.
  - Lem 2.30 (``), Prop 2.31 (``), Ex 2.32.
  - Def 2.34, Thm 2.35 (``), Def 2.36 (``),
    Prop 2.37 (``).

## Formalization Notes

- Ex 2.18 (lines 524–532): the source claims `(ex218Mul, ex218Br a b c d, ex218Alpha l₁ ... l₆)`
  is Hom-Poisson for unconstrained parameters; we formalize counterexamples over any field `K` and
  prove the exact 8-equation parameter characterization `isHomPoisson_ex218_iff`.
- Ex 2.24 (lines 683–692): with `e₁·e₁ = -e₁`, `e₁·e₂ = e₂`, the printed `α = -id` fails
  Hom-associativity at `(e₁, e₁, e₂)` in characteristic `0` (and `{eᵢ, eⱼ} = 0` for
  `(i, j) ≠ (1, 2)` omits `{e₂, e₁} = -λ e₂`); we formalize the counterexample for `-LinearMap.id`
  together with both repairs (`ex224Alpha` with `α(e₁) = -e₁, α(e₂) = e₂`, and `dualNumMul` with
  `-LinearMap.id`), proving `IsTransposedHomPoisson` and the Ex 2.32 incompatibility `↔ lam = 0`.
- Ex 2.29 (lines 750–756): the bracket `{e₁, e₂} = e₂` fails the transposed Leibniz identity;
  we formalize counterexamples for both `LinearMap.id` and `ex229Alpha`, and the sharp repair
  `ex229BrFixed` (`{e₁, e₂} = e₁`).
- Note on Ex 2.7(2) (lines 338–346): `(ex27Mul₂ p₁ p₂ p₃, ex27Alpha₂)` is multiplicative
  (`IsMultiplicativeHomAlg`) for all `p₁, p₂, p₃` since `α(e₃) = 0` and `α(e₃·e₃) = p₃ α(e₃) = 0`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2106_03277

private lemma eq_zero_of_two_nsmul_eq_zero {K A : Type*} [Field K] [CharZero K]
    [AddCommGroup A] [Module K A] {x : A} (hx : (2 : ℕ) • x = 0) : x = 0 := by
  have h2 : (2 : K) • x = 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := K), Nat.cast_smul_eq_nsmul]; exact hx
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### 1. Paper-Level Interfaces over a Characteristic-Zero Field -/

section Interfaces
variable {K M N A A₁ A₂ : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup A] [Module K A] [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]

/-- Pointwise characterization of a Hom-module morphism `f ∘ₗ α = β ∘ₗ f`. -/
theorem isHomIntertwiner_iff_apply {f : M →ₗ[K] N} {α : Module.End K M} {β : Module.End K N} :
    LinearMap.IsHomIntertwiner f α β ↔ ∀ x : M, f (α x) = β (f x) :=
  ⟨fun h ↦ h.apply, fun h ↦ LinearMap.isHomIntertwiner_iff.mpr (LinearMap.ext h)⟩
/-- A Hom-algebra `(μ, α)` is multiplicative iff `α` is a Hom-algebra endomorphism of `(μ, α)`. -/
theorem isMultiplicativeHomAlg_iff_isHomAlgHom (μ : A →ₗ[K] A →ₗ[K] A) (α : Module.End K A) :
    LinearMap.IsMultiplicativeHomAlg μ α ↔ LinearMap.IsHomAlgHom μ α μ α α :=
  (LinearMap.isHomAlgHom_self_iff_isMultiplicativeHomAlg μ α).symm
/-- Hom-associativity is equivalent to identical vanishing of the Hom-associator. -/
theorem isHomAssociative_iff_homAssociator (μ : A →ₗ[K] A →ₗ[K] A) (α : Module.End K A) :
    LinearMap.IsHomAssociative μ α ↔ ∀ x y z : A, LinearMap.homAssociator μ α x y z = 0 :=
  LinearMap.isHomAssociative_iff_homAssociator_eq_zero
/-- Commutative Hom-associativity unpacked into symmetry and vanishing Hom-associator. -/
theorem isCommHomAssociative_iff_comm_homAssociator (μ : A →ₗ[K] A →ₗ[K] A)
    (α : Module.End K A) :
    LinearMap.IsCommHomAssociative μ α ↔
      (∀ x y : A, μ x y = μ y x) ∧ ∀ x y z : A, LinearMap.homAssociator μ α x y z = 0 := by
  rw [LinearMap.isCommHomAssociative_iff, LinearMap.isSymmMul_iff,
    LinearMap.isHomAssociative_iff_homAssociator_eq_zero]
/-- Pointwise characterization of a Hom-derivation of `(μ, α)`. -/
theorem isHomDerivation_iff_apply {μ : A →ₗ[K] A →ₗ[K] A} {α D : Module.End K A} :
    LinearMap.IsHomDerivation μ α D ↔
      (∀ x : A, α (D x) = D (α x)) ∧ ∀ x y : A, D (μ x y) = μ (D x) y + μ x (D y) :=
  ⟨fun h ↦ ⟨h.alpha_apply, h.map_mul⟩,
    fun ⟨hc, hm⟩ ↦ LinearMap.isHomDerivation_iff.mpr ⟨LinearMap.ext hc, hm⟩⟩
/-- Commuting Hom-derivations of a commutative Hom-associative algebra yield a Hom-Lie bracket. -/
theorem isHomLieBracket_commDerivBracket {μ : A →ₗ[K] A →ₗ[K] A} {α D₁ D₂ : Module.End K A}
    (hμ : LinearMap.IsCommHomAssociative μ α) (hD₁ : LinearMap.IsHomDerivation μ α D₁)
    (hD₂ : LinearMap.IsHomDerivation μ α D₂) (hcomm : D₁ ∘ₗ D₂ = D₂ ∘ₗ D₁) :
    LinearMap.IsHomLieBracket (LinearMap.commDerivBracket μ D₁ D₂) α :=
  hμ.isHomLieBracket_commDerivBracket hD₁ hD₂ hcomm
/-- Left-hand Hom-Leibniz equivalence for `LinearMap.IsHomPoisson`. -/
theorem isHomPoisson_iff_left (μ br : A →ₗ[K] A →ₗ[K] A) (α : Module.End K A) :
    LinearMap.IsHomPoisson μ br α ↔
      LinearMap.IsCommHomAssociative μ α ∧ LinearMap.IsHomLieBracket br α ∧
        ∀ x y z : A, br (μ x y) (α z) = μ (br x z) (α y) + μ (α x) (br y z) := by
  refine ⟨fun ⟨hμ, hbr, hL⟩ ↦ ?_, fun ⟨hμ, hbr, hL⟩ ↦ ?_⟩
  · exact ⟨hμ, hbr, (LinearMap.isHomLeibniz_iff_left hμ.isSymmMul hbr.1).mp hL⟩
  · exact ⟨hμ, hbr, (LinearMap.isHomLeibniz_iff_left hμ.isSymmMul hbr.1).mpr hL⟩
/-- Commuting Hom-derivations of a commutative Hom-associative algebra yield a Hom-Poisson
algebra. -/
theorem isHomPoisson_commDerivBracket {μ : A →ₗ[K] A →ₗ[K] A} {α D₁ D₂ : Module.End K A}
    (hμ : LinearMap.IsCommHomAssociative μ α) (hD₁ : LinearMap.IsHomDerivation μ α D₁)
    (hD₂ : LinearMap.IsHomDerivation μ α D₂) (hcomm : D₁ ∘ₗ D₂ = D₂ ∘ₗ D₁) :
    LinearMap.IsHomPoisson μ (LinearMap.commDerivBracket μ D₁ D₂) α :=
  hμ.isHomPoisson_commDerivBracket hD₁ hD₂ hcomm
/-- Every Hom-ideal is a Hom-subalgebra, and under symmetry of `μ` and skew-symmetry of `br`
is closed on the left as well. -/
theorem isHomIdeal_isHomSubalgebra {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    {H : Submodule K A} (hH : Submodule.IsHomIdeal μ br α H) (hμ : LinearMap.IsSymmMul μ)
    (hbr : LinearMap.IsSkewMul br) :
    Submodule.IsHomSubalgebra μ br α H ∧
      (∀ x ∈ H, ∀ y : A, μ x y ∈ H) ∧ (∀ x ∈ H, ∀ y : A, br x y ∈ H) :=
  ⟨hH.isHomSubalgebra, fun _ hx y ↦ hH.mul_mem_left hμ hx y,
    fun _ hx y ↦ hH.br_mem_left hbr hx y⟩
/-- A Hom-derivation `D` of a commutative Hom-associative algebra `(μ, α)` induces a transposed
Hom-Poisson structure via `LinearMap.homWronskianBracket`. -/
theorem isTransposedHomPoisson_homWronskianBracket {μ : A →ₗ[K] A →ₗ[K] A}
    {α D : Module.End K A} (hμ : LinearMap.IsCommHomAssociative μ α)
    (hD : LinearMap.IsHomDerivation μ α D) :
    LinearMap.IsTransposedHomPoisson μ (LinearMap.homWronskianBracket μ D) α :=
  hμ.isTransposedHomPoisson_homWronskianBracket hD
/-- When `μ = 0`, any Hom-Lie algebra `(br, α)` forms both a Hom-Poisson algebra and a transposed
Hom-Poisson algebra. -/
theorem isHomPoisson_and_isTransposedHomPoisson_of_mul_zero {br : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} (hbr : LinearMap.IsHomLieBracket br α) :
    LinearMap.IsHomPoisson (0 : A →ₗ[K] A →ₗ[K] A) br α ∧
      LinearMap.IsTransposedHomPoisson (0 : A →ₗ[K] A →ₗ[K] A) br α :=
  ⟨⟨⟨LinearMap.isSymmMul_zero, fun _ _ _ ↦ rfl⟩, hbr, fun _ _ _ ↦ by simp⟩,
    ⟨⟨LinearMap.isSymmMul_zero, fun _ _ _ ↦ rfl⟩, hbr, fun _ _ _ ↦ by simp⟩⟩
/-- When `br = 0`, any commutative Hom-associative algebra `(μ, α)` forms both a Hom-Poisson
algebra and a transposed Hom-Poisson algebra. -/
theorem isHomPoisson_and_isTransposedHomPoisson_of_br_zero {μ : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} (hμ : LinearMap.IsCommHomAssociative μ α) :
    LinearMap.IsHomPoisson μ (0 : A →ₗ[K] A →ₗ[K] A) α ∧
      LinearMap.IsTransposedHomPoisson μ (0 : A →ₗ[K] A →ₗ[K] A) α :=
  ⟨⟨hμ, ⟨LinearMap.isSkewMul_zero, fun _ _ _ ↦ by simp [LinearMap.cyclicSum_apply]⟩,
      fun _ _ _ ↦ by simp⟩,
    ⟨hμ, ⟨LinearMap.isSkewMul_zero, fun _ _ _ ↦ by simp [LinearMap.cyclicSum_apply]⟩,
      fun _ _ _ ↦ by simp⟩⟩
/-- Yau twist of an untwisted transposed Poisson algebra `(μ, br, LinearMap.id)` by a morphism `α`
yields a transposed Hom-Poisson algebra. -/
theorem yauTwist_of_transposedPoisson {μ br : A →ₗ[K] A →ₗ[K] A} {α : Module.End K A}
    (h : LinearMap.IsTransposedHomPoisson μ br LinearMap.id)
    (hα : LinearMap.IsHomPairHom μ br LinearMap.id μ br LinearMap.id α) :
    LinearMap.IsTransposedHomPoisson (LinearMap.yauTwist μ α) (LinearMap.yauTwist br α) α :=
  h.yauTwist_of_id hα
/-- Functoriality of morphisms under Yau twisting of transposed Poisson algebras. -/
theorem yauTwist_isHomPairHom {μ₁ br₁ : A₁ →ₗ[K] A₁ →ₗ[K] A₁} {α₁ : Module.End K A₁}
    {μ₂ br₂ : A₂ →ₗ[K] A₂ →ₗ[K] A₂} {α₂ : Module.End K A₂} {f : A₁ →ₗ[K] A₂}
    (hf : LinearMap.IsHomPairHom μ₁ br₁ LinearMap.id μ₂ br₂ LinearMap.id f)
    (hα : f ∘ₗ α₁ = α₂ ∘ₗ f) :
    LinearMap.IsHomPairHom (LinearMap.yauTwist μ₁ α₁) (LinearMap.yauTwist br₁ α₁) α₁
      (LinearMap.yauTwist μ₂ α₂) (LinearMap.yauTwist br₂ α₂) α₂ f := by
  simpa using hf.yauTwist hα
end Interfaces

section CharZeroInterfaces
variable {K A A₁ A₂ : Type*} [Field K] [CharZero K]
  [AddCommGroup A] [Module K A] [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]

/-- Over a field of characteristic `0`, a Hom-Lie bracket is equivalently an alternating bilinear
map satisfying the Hom-Jacobi identity. -/
theorem isHomLieBracket_iff_alt (br : A →ₗ[K] A →ₗ[K] A) (α : Module.End K A) :
    LinearMap.IsHomLieBracket br α ↔ LinearMap.IsAltMul br ∧ LinearMap.IsHomJacobi br α := by
  have h2 : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  rw [LinearMap.isHomLieBracket_iff, LinearMap.isAltMul_iff_isSkewMul]
/-- Over a field of characteristic `0`, characterization of `LinearMap.IsTransposedHomPoisson`
using scalar division by `2`. -/
theorem isTransposedHomPoisson_iff_half (μ br : A →ₗ[K] A →ₗ[K] A) (α : Module.End K A) :
    LinearMap.IsTransposedHomPoisson μ br α ↔
      LinearMap.IsCommHomAssociative μ α ∧ LinearMap.IsHomLieBracket br α ∧
        ∀ x y z : A, μ (α z) (br x y) = (2 : K)⁻¹ • (br (μ z x) (α y) + br (α x) (μ z y)) := by
  have h2 : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  rw [LinearMap.isTransposedHomPoisson_iff, LinearMap.isTransposedHomLeibniz_iff_invOf_two]
  simp only [invOf_eq_inv]
/-- Over a field of characteristic `0`, the tensor product of two transposed Hom-Poisson algebras
is a transposed Hom-Poisson algebra. -/
theorem isTransposedHomPoisson_homTensor {μ₁ br₁ : A₁ →ₗ[K] A₁ →ₗ[K] A₁} {α₁ : Module.End K A₁}
    {μ₂ br₂ : A₂ →ₗ[K] A₂ →ₗ[K] A₂} {α₂ : Module.End K A₂}
    (h₁ : LinearMap.IsTransposedHomPoisson μ₁ br₁ α₁)
    (h₂ : LinearMap.IsTransposedHomPoisson μ₂ br₂ α₂) :
    LinearMap.IsTransposedHomPoisson (LinearMap.homTensorMul μ₁ μ₂)
      (LinearMap.homTensorBracket μ₁ br₁ μ₂ br₂) (LinearMap.homTensorAlpha α₁ α₂) := by
  have h2 : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  exact h₁.homTensor h₂
/-- Cyclic compatibility identity `μ (α x) (br y z) + μ (α y) (br z x) + μ (α z) (br x y) = 0`
for any transposed Hom-Poisson algebra over a field of characteristic `0`. -/
theorem cyclic_mul_apply_of_isTransposedHomPoisson {μ br : A →ₗ[K] A →ₗ[K] A}
    {α : Module.End K A} (h : LinearMap.IsTransposedHomPoisson μ br α) (x y z : A) :
    μ (α x) (br y z) + μ (α y) (br z x) + μ (α z) (br x y) = 0 := by
  have h2 : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  exact h.cyclic_mul_apply x y z
/-- Over a field of characteristic `0`, `(μ, br, α)` is both Hom-Poisson and transposed
Hom-Poisson iff `(μ, α)` is commutative Hom-associative, `(br, α)` is Hom-Lie, and all mixed
products `μ (α x) (br y z)` and `br (μ x y) (α z)` vanish. -/
theorem isHomPoisson_and_isTransposedHomPoisson_iff (μ br : A →ₗ[K] A →ₗ[K] A)
    (α : Module.End K A) :
    (LinearMap.IsHomPoisson μ br α ∧ LinearMap.IsTransposedHomPoisson μ br α) ↔
      LinearMap.IsCommHomAssociative μ α ∧ LinearMap.IsHomLieBracket br α ∧
        ∀ x y z : A, μ (α x) (br y z) = 0 ∧ br (μ x y) (α z) = 0 := by
  have h2 : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  exact LinearMap.isHomPoisson_and_isTransposedHomPoisson_iff μ br α
/-- Non-rigidity criterion: if the Yau twist of a transposed Poisson algebra `(μ, br)` by a
morphism `α` fails associativity or the Jacobi identity, then `(μ, br)` is not rigid. -/
theorem not_isRigid_of_yauTwist {μ br : A →ₗ[K] A →ₗ[K] A}
    (h : LinearMap.IsTransposedHomPoisson μ br LinearMap.id) {α : Module.End K A}
    (hα : LinearMap.IsHomPairHom μ br LinearMap.id μ br LinearMap.id α)
    (hne : ¬ LinearMap.IsAssociative (LinearMap.yauTwist μ α) ∨
      ¬ LinearMap.IsHomJacobi (LinearMap.yauTwist br α) LinearMap.id) :
    ¬ LinearMap.IsRigid μ br := by
  have h2 : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  have hμ : LinearMap.IsAssociative μ := LinearMap.isHomAssociative_id_iff.mp h.1.2
  have hbr : LinearMap.IsLieBracket br := LinearMap.isHomLieBracket_id_iff.mp h.2.1
  refine LinearMap.not_isRigid_of_yauTwist hμ hbr hα ?_
  rcases hne with hna | hnj
  · exact Or.inl hna
  · exact Or.inr fun hl ↦ hnj hl.2
end CharZeroInterfaces

/-! ### 2. Two- and Three-Dimensional Commutative Hom-Associative Examples -/

section Dim2And3Examples
variable {K : Type*}

/-- Bilinear multiplication on `Fin 2 → K` with `e₀·e₀ = -e₀`, `e₀·e₁ = e₁·e₀ = e₁`,
`e₁·e₁ = e₀`. -/
def ex26Mul₁ [CommRing K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with
      | 0 => -(x 0 * y 0) + x 1 * y 1 | 1 => x 0 * y 1 + x 1 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
theorem ex26Mul₁_def [CommRing K] (x y : Fin 2 → K) : ex26Mul₁ x y = fun i ↦
    match i with | 0 => -(x 0 * y 0) + x 1 * y 1 | 1 => x 0 * y 1 + x 1 * y 0 := rfl
@[simp, grind =] theorem ex26Mul₁_apply [CommRing K] (x y : Fin 2 → K) (i : Fin 2) :
    ex26Mul₁ x y i = match i with
      | 0 => -(x 0 * y 0) + x 1 * y 1 | 1 => x 0 * y 1 + x 1 * y 0 := rfl

/-- Twisting linear map `(x₀, x₁) ↦ (x₀, -x₁)` on `Fin 2 → K`. -/
def ex26Alpha₁ [CommRing K] : Module.End K (Fin 2 → K) where
  toFun x i := match i with | 0 => x 0 | 1 => -x 1
  map_add' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  map_smul' _ _ := by ext i; fin_cases i <;> simp
theorem ex26Alpha₁_def [CommRing K] (x : Fin 2 → K) :
    ex26Alpha₁ x = fun i ↦ match i with | 0 => x 0 | 1 => -x 1 := rfl
@[simp, grind =] theorem ex26Alpha₁_apply [CommRing K] (x : Fin 2 → K) (i : Fin 2) :
    ex26Alpha₁ x i = match i with | 0 => x 0 | 1 => -x 1 := rfl

/-- `(ex26Mul₁, ex26Alpha₁)` is a commutative Hom-associative algebra. -/
theorem isCommHomAssociative_ex26₁ [Field K] :
    LinearMap.IsCommHomAssociative (ex26Mul₁ (K := K)) ex26Alpha₁ := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp <;> ring
/-- Nontriviality and non-associativity of `(ex26Mul₁, ex26Alpha₁)` in characteristic `0`. -/
theorem ex26₁_nontrivial [Field K] [CharZero K] :
    ex26Mul₁ (K := K) ≠ 0 ∧ ex26Alpha₁ (K := K) ≠ 0 ∧
      ex26Alpha₁ (K := K) ≠ LinearMap.id ∧ ¬ LinearMap.IsAssociative (ex26Mul₁ (K := K)) := by
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrArg (fun m ↦ m e₀ e₀) h) 0; simp [e₀] at h0
  · have h0 := congrFun (LinearMap.congr_fun h e₀) 0; simp [e₀] at h0
  · have h1 := congrFun (LinearMap.congr_fun h e₁) 1
    simp only [ex26Alpha₁_apply, LinearMap.id_apply, e₁, ↓reduceIte] at h1
    have h2 : (2 : K) = 0 := by linear_combination -h1
    exact (by norm_num : (2 : K) ≠ 0) h2
  · have ha := congrFun (h e₀ e₀ e₁) 1; simp only [ex26Mul₁_apply, e₀, e₁] at ha; norm_num at ha

/-- Componentwise bilinear multiplication `(x₀, x₁) · (y₀, y₁) = (x₀ y₀, x₁ y₁)` on `Fin 2 → K`. -/
def ex26Mul₂ [CommRing K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with | 0 => x 0 * y 0 | 1 => x 1 * y 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
theorem ex26Mul₂_def [CommRing K] (x y : Fin 2 → K) :
    ex26Mul₂ x y = fun i ↦ match i with | 0 => x 0 * y 0 | 1 => x 1 * y 1 := rfl
@[simp, grind =] theorem ex26Mul₂_apply [CommRing K] (x y : Fin 2 → K) (i : Fin 2) :
    ex26Mul₂ x y i = match i with | 0 => x 0 * y 0 | 1 => x 1 * y 1 := rfl

/-- Projection endomorphism `(x₀, x₁) ↦ (x₀, 0)` on `Fin 2 → K`. -/
def ex26Alpha₂ [CommRing K] : Module.End K (Fin 2 → K) where
  toFun x i := match i with | 0 => x 0 | 1 => 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
theorem ex26Alpha₂_def [CommRing K] (x : Fin 2 → K) :
    ex26Alpha₂ x = fun i ↦ match i with | 0 => x 0 | 1 => 0 := rfl
@[simp, grind =] theorem ex26Alpha₂_apply [CommRing K] (x : Fin 2 → K) (i : Fin 2) :
    ex26Alpha₂ x i = match i with | 0 => x 0 | 1 => 0 := rfl

/-- `(ex26Mul₂, ex26Alpha₂)` is a commutative Hom-associative algebra. -/
theorem isCommHomAssociative_ex26₂ [Field K] :
    LinearMap.IsCommHomAssociative (ex26Mul₂ (K := K)) ex26Alpha₂ := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
/-- Nontriviality of `(ex26Mul₂, ex26Alpha₂)` over any field. -/
theorem ex26₂_nontrivial [Field K] :
    ex26Mul₂ (K := K) ≠ 0 ∧ ex26Alpha₂ (K := K) ≠ 0 ∧ ex26Alpha₂ (K := K) ≠ LinearMap.id := by
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrArg (fun m ↦ m e₀ e₀) h) 0; simp [e₀] at h0
  · have h0 := congrFun (LinearMap.congr_fun h e₀) 0; simp [e₀] at h0
  · have h1 := congrFun (LinearMap.congr_fun h e₁) 1; simp [e₁] at h1

/-- Three-dimensional commutative multiplication on `Fin 3 → K` with `e₀·e₀ = e₀` and
`eᵢ·eⱼ = e₁ + e₂` for `i, j ∈ {1, 2}`. -/
def ex27Mul₁ [CommRing K] : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with
      | 0 => x 0 * y 0 | 1 => (x 1 + x 2) * (y 1 + y 2) | 2 => (x 1 + x 2) * (y 1 + y 2))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
theorem ex27Mul₁_def [CommRing K] (x y : Fin 3 → K) : ex27Mul₁ x y = fun i ↦ match i with
    | 0 => x 0 * y 0 | 1 => (x 1 + x 2) * (y 1 + y 2) | 2 => (x 1 + x 2) * (y 1 + y 2) := rfl
@[simp, grind =] theorem ex27Mul₁_apply [CommRing K] (x y : Fin 3 → K) (i : Fin 3) :
    ex27Mul₁ x y i = match i with
      | 0 => x 0 * y 0 | 1 => (x 1 + x 2) * (y 1 + y 2) | 2 => (x 1 + x 2) * (y 1 + y 2) := rfl

/-- Projection endomorphism `(x₀, x₁, x₂) ↦ (x₀, 0, 0)` on `Fin 3 → K`. -/
def ex27Alpha₁ [CommRing K] : Module.End K (Fin 3 → K) where
  toFun x i := match i with | 0 => x 0 | 1 => 0 | 2 => 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
theorem ex27Alpha₁_def [CommRing K] (x : Fin 3 → K) :
    ex27Alpha₁ x = fun i ↦ match i with | 0 => x 0 | 1 => 0 | 2 => 0 := rfl
@[simp, grind =] theorem ex27Alpha₁_apply [CommRing K] (x : Fin 3 → K) (i : Fin 3) :
    ex27Alpha₁ x i = match i with | 0 => x 0 | 1 => 0 | 2 => 0 := rfl

/-- `(ex27Mul₁, ex27Alpha₁)` is a commutative Hom-associative algebra. -/
theorem isCommHomAssociative_ex27₁ [Field K] :
    LinearMap.IsCommHomAssociative (ex27Mul₁ (K := K)) ex27Alpha₁ := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
/-- Nontriviality of `(ex27Mul₁, ex27Alpha₁)` over any field. -/
theorem ex27₁_nontrivial [Field K] :
    ex27Mul₁ (K := K) ≠ 0 ∧ ex27Alpha₁ (K := K) ≠ 0 ∧ ex27Alpha₁ (K := K) ≠ LinearMap.id := by
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → K := fun i ↦ if i = 1 then 1 else 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrArg (fun m ↦ m e₀ e₀) h) 0; simp [e₀] at h0
  · have h0 := congrFun (LinearMap.congr_fun h e₀) 0; simp [e₀] at h0
  · have h1 := congrFun (LinearMap.congr_fun h e₁) 1; simp [e₁] at h1

/-- Parametric diagonal multiplication
`(x₀, x₁, x₂) · (y₀, y₁, y₂) = (p₁ x₀ y₀, p₂ x₁ y₁, p₃ x₂ y₂)` on `Fin 3 → K`. -/
def ex27Mul₂ [CommRing K] (p₁ p₂ p₃ : K) :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with
      | 0 => p₁ * x 0 * y 0 | 1 => p₂ * x 1 * y 1 | 2 => p₃ * x 2 * y 2)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
theorem ex27Mul₂_def [CommRing K] (p₁ p₂ p₃ : K) (x y : Fin 3 → K) : ex27Mul₂ p₁ p₂ p₃ x y =
    fun i ↦ match i with | 0 => p₁ * x 0 * y 0 | 1 => p₂ * x 1 * y 1 | 2 => p₃ * x 2 * y 2 := rfl
@[simp, grind =] theorem ex27Mul₂_apply [CommRing K] (p₁ p₂ p₃ : K) (x y : Fin 3 → K)
    (i : Fin 3) :
    ex27Mul₂ p₁ p₂ p₃ x y i = match i with
      | 0 => p₁ * x 0 * y 0 | 1 => p₂ * x 1 * y 1 | 2 => p₃ * x 2 * y 2 := rfl

/-- Projection endomorphism `(x₀, x₁, x₂) ↦ (x₀, x₁, 0)` on `Fin 3 → K`. -/
def ex27Alpha₂ [CommRing K] : Module.End K (Fin 3 → K) where
  toFun x i := match i with | 0 => x 0 | 1 => x 1 | 2 => 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
theorem ex27Alpha₂_def [CommRing K] (x : Fin 3 → K) :
    ex27Alpha₂ x = fun i ↦ match i with | 0 => x 0 | 1 => x 1 | 2 => 0 := rfl
@[simp, grind =] theorem ex27Alpha₂_apply [CommRing K] (x : Fin 3 → K) (i : Fin 3) :
    ex27Alpha₂ x i = match i with | 0 => x 0 | 1 => x 1 | 2 => 0 := rfl

/-- `(ex27Mul₂ p₁ p₂ p₃, ex27Alpha₂)` is a commutative Hom-associative algebra for all
parameters `p₁, p₂, p₃`. -/
theorem isCommHomAssociative_ex27₂ [Field K] (p₁ p₂ p₃ : K) :
    LinearMap.IsCommHomAssociative (ex27Mul₂ p₁ p₂ p₃) ex27Alpha₂ := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
/-- `(ex27Mul₂ p₁ p₂ p₃, ex27Alpha₂)` is multiplicative for all parameters `p₁, p₂, p₃`, because
`ex27Alpha₂` kills the third coordinate on both sides. -/
theorem isMultiplicativeHomAlg_ex27₂ [Field K] (p₁ p₂ p₃ : K) :
    LinearMap.IsMultiplicativeHomAlg (ex27Mul₂ p₁ p₂ p₃) ex27Alpha₂ := fun x y ↦ by
  ext i; fin_cases i <;> simp
/-- Nontriviality of `(ex27Mul₂ p₁ p₂ p₃, ex27Alpha₂)` when `p₃ ≠ 0`: both maps are nonzero,
`ex27Alpha₂ ≠ LinearMap.id`, and multiplication is nonzero on `LinearMap.ker ex27Alpha₂`. -/
theorem ex27₂_nontrivial [Field K] {p₁ p₂ p₃ : K} (hp₃ : p₃ ≠ 0) :
    ex27Mul₂ p₁ p₂ p₃ ≠ 0 ∧ ex27Alpha₂ (K := K) ≠ 0 ∧ ex27Alpha₂ (K := K) ≠ LinearMap.id ∧
      ∃ u ∈ LinearMap.ker (ex27Alpha₂ (K := K)), ex27Mul₂ p₁ p₂ p₃ u u ≠ 0 := by
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  let e₂ : Fin 3 → K := fun i ↦ if i = 2 then 1 else 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, e₂, ?_, ?_⟩
  · apply hp₃; simpa [e₂] using congrFun (congrArg (fun m ↦ m e₂ e₂) h) 2
  · have h0 := congrFun (LinearMap.congr_fun h e₀) 0; simp [e₀] at h0
  · have h2 := congrFun (LinearMap.congr_fun h e₂) 2; simp [e₂] at h2
  · rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [e₂]
  · intro h0; apply hp₃; simpa [e₂] using congrFun h0 2
end Dim2And3Examples

/-! ### 3. Parametric Hom-Poisson Family, Counterexamples, and Sharp Repair -/

section Ex218
variable {K : Type*}

/-- Multiplication on `Fin 3 → K` with `e₀·e₀ = e₀` and `e₀·e₁ = e₁·e₀ = e₂`. -/
def ex218Mul [CommRing K] : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with
      | 0 => x 0 * y 0 | 1 => 0 | 2 => x 0 * y 1 + x 1 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
theorem ex218Mul_def [CommRing K] (x y : Fin 3 → K) : ex218Mul x y = fun i ↦
    match i with | 0 => x 0 * y 0 | 1 => 0 | 2 => x 0 * y 1 + x 1 * y 0 := rfl
@[simp, grind =] theorem ex218Mul_apply [CommRing K] (x y : Fin 3 → K) (i : Fin 3) :
    ex218Mul x y i = match i with
      | 0 => x 0 * y 0 | 1 => 0 | 2 => x 0 * y 1 + x 1 * y 0 := rfl

/-- Parametric skew-symmetric bracket on `Fin 3 → K` with `{e₀, e₁} = a e₁ + b e₂` and
`{e₀, e₂} = c e₁ + d e₂`. -/
def ex218Br [CommRing K] (a b c d : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with
      | 0 => 0
      | 1 => a * (x 0 * y 1 - x 1 * y 0) + c * (x 0 * y 2 - x 2 * y 0)
      | 2 => b * (x 0 * y 1 - x 1 * y 0) + d * (x 0 * y 2 - x 2 * y 0))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
theorem ex218Br_def [CommRing K] (a b c d : K) (x y : Fin 3 → K) :
    ex218Br a b c d x y = fun i ↦ match i with
      | 0 => 0
      | 1 => a * (x 0 * y 1 - x 1 * y 0) + c * (x 0 * y 2 - x 2 * y 0)
      | 2 => b * (x 0 * y 1 - x 1 * y 0) + d * (x 0 * y 2 - x 2 * y 0) := rfl
@[simp, grind =] theorem ex218Br_apply [CommRing K] (a b c d : K) (x y : Fin 3 → K) (i : Fin 3) :
    ex218Br a b c d x y i = match i with
      | 0 => 0
      | 1 => a * (x 0 * y 1 - x 1 * y 0) + c * (x 0 * y 2 - x 2 * y 0)
      | 2 => b * (x 0 * y 1 - x 1 * y 0) + d * (x 0 * y 2 - x 2 * y 0) := rfl

/-- Parametric linear map `α` on `Fin 3 → K` mapping into `span {e₁, e₂}` with coefficients
`l₁, l₂, l₃, l₄, l₅, l₆`. -/
def ex218Alpha [CommRing K] (l₁ l₂ l₃ l₄ l₅ l₆ : K) : Module.End K (Fin 3 → K) where
  toFun x i := match i with
    | 0 => 0 | 1 => l₁ * x 0 + l₃ * x 1 + l₅ * x 2 | 2 => l₂ * x 0 + l₄ * x 1 + l₆ * x 2
  map_add' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  map_smul' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
theorem ex218Alpha_def [CommRing K] (l₁ l₂ l₃ l₄ l₅ l₆ : K) (x : Fin 3 → K) :
    ex218Alpha l₁ l₂ l₃ l₄ l₅ l₆ x = fun i ↦ match i with
      | 0 => 0 | 1 => l₁ * x 0 + l₃ * x 1 + l₅ * x 2 | 2 => l₂ * x 0 + l₄ * x 1 + l₆ * x 2 := rfl
@[simp, grind =] theorem ex218Alpha_apply [CommRing K] (l₁ l₂ l₃ l₄ l₅ l₆ : K) (x : Fin 3 → K)
    (i : Fin 3) :
    ex218Alpha l₁ l₂ l₃ l₄ l₅ l₆ x i = match i with
      | 0 => 0 | 1 => l₁ * x 0 + l₃ * x 1 + l₅ * x 2 | 2 => l₂ * x 0 + l₄ * x 1 + l₆ * x 2 := rfl

/-- Counterexample showing `(ex218Mul, ex218Alpha 0 0 1 0 0 0)` fails commutative Hom-associativity
over any field `K`. -/
theorem not_isCommHomAssociative_ex218_counterexample [Field K] :
    ¬ LinearMap.IsCommHomAssociative (ex218Mul (K := K)) (ex218Alpha 0 0 1 0 0 0) := by
  intro h
  have ha := congrFun (h.assoc (fun i ↦ if i = 0 then 1 else 0)
    (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 1 then 1 else 0)) 2
  simp at ha
/-- Counterexample showing `(ex218Mul, ex218Br 1 0 0 0, ex218Alpha 1 0 1 0 0 0)` is not a
Hom-Poisson algebra over any field `K`. -/
theorem not_isHomPoisson_ex218_counterexample [Field K] :
    ¬ LinearMap.IsHomPoisson (ex218Mul (K := K)) (ex218Br 1 0 0 0) (ex218Alpha 1 0 1 0 0 0) := by
  intro h
  have ha := congrFun (h.1.assoc (fun i ↦ if i = 0 then 1 else 0)
    (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 1 then 1 else 0)) 2
  simp at ha
/-- Even when Hom-associativity holds (`l₃ = l₅ = 0`), Hom-Leibniz fails for
`(ex218Mul, ex218Br 1 0 0 0, ex218Alpha 1 0 0 0 0 0)`. -/
theorem not_isHomPoisson_ex218_homAssoc_counterexample [Field K] :
    LinearMap.IsCommHomAssociative (ex218Mul (K := K)) (ex218Alpha 1 0 0 0 0 0) ∧
      LinearMap.IsHomLieBracket (ex218Br (1 : K) 0 0 0) (ex218Alpha 1 0 0 0 0 0) ∧
      ¬ LinearMap.IsHomPoisson (ex218Mul (K := K)) (ex218Br 1 0 0 0)
        (ex218Alpha 1 0 0 0 0 0) := by
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun h ↦ ?_⟩
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  · ext i; fin_cases i <;> simp [LinearMap.cyclicSum_apply]
  · have hl := congrFun (h.2.2 (fun i ↦ if i = 0 then 1 else 0)
      (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 0 then 1 else 0)) 1
    simp at hl
/-- Exact characterization of the parameter locus on which
`(ex218Mul, ex218Br a b c d, ex218Alpha l₁ l₂ l₃ l₄ l₅ l₆)` is a Hom-Poisson algebra. -/
theorem isHomPoisson_ex218_iff [Field K] (a b c d l₁ l₂ l₃ l₄ l₅ l₆ : K) :
    LinearMap.IsHomPoisson ex218Mul (ex218Br a b c d) (ex218Alpha l₁ l₂ l₃ l₄ l₅ l₆) ↔
      l₃ = 0 ∧ l₅ = 0 ∧ a * l₁ + c * l₂ = 0 ∧ b * l₁ + d * l₂ = 0 ∧
        c * l₄ = 0 ∧ d * l₄ = 0 ∧ c * l₆ = 0 ∧ d * l₆ = 0 := by
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → K := fun i ↦ if i = 1 then 1 else 0
  let e₂ : Fin 3 → K := fun i ↦ if i = 2 then 1 else 0
  constructor
  · intro h
    have hl₃ : l₃ = 0 := by
      have ha := congrFun (h.1.assoc e₀ e₀ e₁) 2; simpa [e₀, e₁] using ha
    have hl₅ : l₅ = 0 := by
      have ha := congrFun (h.1.assoc e₀ e₀ e₂) 2; simpa [e₀, e₂] using ha
    have hL0 := h.2.2 e₀ e₀ e₀; have hL1 := h.2.2 e₁ e₀ e₀; have hL2 := h.2.2 e₂ e₀ e₀
    have h01 : a * l₁ + c * l₂ = 0 := by
      have hv : -(a * l₁) + -(c * l₂) = 0 := by simpa [e₀] using congrFun hL0 1
      linear_combination -hv
    have h02 : b * l₁ + d * l₂ = 0 := by
      have hv : -(b * l₁) + -(d * l₂) = 0 := by simpa [e₀] using congrFun hL0 2
      linear_combination -hv
    have h11 : c * l₄ = 0 := by
      have hv := congrFun hL1 1; simpa [e₀, e₁, hl₃] using hv
    have h12 : d * l₄ = 0 := by
      have hv := congrFun hL1 2; simpa [e₀, e₁, hl₃] using hv
    have h21 : c * l₆ = 0 := by
      have hv := congrFun hL2 1; simpa [e₀, e₂, hl₅] using hv
    have h22 : d * l₆ = 0 := by
      have hv := congrFun hL2 2; simpa [e₀, e₂, hl₅] using hv
    exact ⟨hl₃, hl₅, h01, h02, h11, h12, h21, h22⟩
  · rintro ⟨rfl, rfl, h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
    · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
    · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
    · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
    · ext i; fin_cases i <;> simp [LinearMap.cyclicSum_apply]
    · ext i; fin_cases i
      · simp
      · simp; linear_combination -(x 0 * y 0 * z 0) * h1 -
          (x 1 * y 0 * z 0) * h3 - (x 2 * y 0 * z 0) * h5
      · simp; linear_combination -(x 0 * y 0 * z 0) * h2 -
          (x 1 * y 0 * z 0) * h4 - (x 2 * y 0 * z 0) * h6
/-- Nontriviality witness inside the repaired Hom-Poisson locus of `isHomPoisson_ex218_iff`. -/
theorem isHomPoisson_ex218_nontrivial_witness [Field K] :
    LinearMap.IsHomPoisson (ex218Mul (K := K)) (ex218Br (1 : K) 0 (-1) 0)
        (ex218Alpha 1 1 0 0 0 0) ∧
      ex218Mul (K := K) ≠ 0 ∧ ex218Br (1 : K) 0 (-1) 0 ≠ 0 ∧
        ex218Alpha (1 : K) 1 0 0 0 0 ≠ 0 := by
  let e₀ : Fin 3 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 3 → K := fun i ↦ if i = 1 then 1 else 0
  refine ⟨(isHomPoisson_ex218_iff (1 : K) 0 (-1) 0 1 1 0 0 0 0).mpr
      ⟨rfl, rfl, by ring, by ring, by ring, by ring, by ring, by ring⟩,
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrArg (fun m ↦ m e₀ e₀) h) 0; simp [e₀] at h0
  · have h1 := congrFun (congrArg (fun m ↦ m e₀ e₁) h) 1; simp [e₀, e₁] at h1
  · have h1 := congrFun (LinearMap.congr_fun h e₀) 1; simp [e₀] at h1
end Ex218

/-! ### 4. Two-Dimensional Wronskian Family, Discrepancy, and Repairs -/

section Ex224AndEx232
variable {K : Type*}

/-- Two-dimensional commutative multiplication on `Fin 2 → K` with `e₀·e₀ = -e₀` and
`e₀·e₁ = e₁·e₀ = e₁`. -/
def ex224Mul [CommRing K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with | 0 => -(x 0 * y 0) | 1 => x 0 * y 1 + x 1 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
theorem ex224Mul_def [CommRing K] (x y : Fin 2 → K) :
    ex224Mul x y = fun i ↦ match i with | 0 => -(x 0 * y 0) | 1 => x 0 * y 1 + x 1 * y 0 := rfl
@[simp, grind =] theorem ex224Mul_apply [CommRing K] (x y : Fin 2 → K) (i : Fin 2) :
    ex224Mul x y i = match i with | 0 => -(x 0 * y 0) | 1 => x 0 * y 1 + x 1 * y 0 := rfl

/-- Grading derivation `(x₀, x₁) ↦ (0, lam * x₁)` on `Fin 2 → K`. -/
def ex224Deriv [CommRing K] (lam : K) : Module.End K (Fin 2 → K) where
  toFun x i := match i with | 0 => 0 | 1 => lam * x 1
  map_add' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  map_smul' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
theorem ex224Deriv_def [CommRing K] (lam : K) (x : Fin 2 → K) :
    ex224Deriv lam x = fun i ↦ match i with | 0 => 0 | 1 => lam * x 1 := rfl
@[simp, grind =] theorem ex224Deriv_apply [CommRing K] (lam : K) (x : Fin 2 → K) (i : Fin 2) :
    ex224Deriv lam x i = match i with | 0 => 0 | 1 => lam * x 1 := rfl

/-- Wronskian bracket attached to `ex224Mul` and `ex224Deriv lam`. -/
def ex224Br [CommRing K] (lam : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.homWronskianBracket ex224Mul (ex224Deriv lam)
theorem ex224Br_def [CommRing K] (lam : K) :
    ex224Br lam = LinearMap.homWronskianBracket ex224Mul (ex224Deriv lam) := rfl
@[simp, grind =] theorem ex224Br_apply [CommRing K] (lam : K) (x y : Fin 2 → K) (i : Fin 2) :
    ex224Br lam x y i = match i with | 0 => 0 | 1 => lam * (x 0 * y 1 - x 1 * y 0) := by
  fin_cases i <;> first | (simp [ex224Br_def]; done) | (simp [ex224Br_def]; ring)

/-- Counterexample showing `(ex224Mul, -LinearMap.id)` fails Hom-associativity at `(e₀, e₀, e₁)`
over any characteristic-zero field `K`. -/
theorem not_isCommHomAssociative_ex224_neg_id [Field K] [CharZero K] :
    ¬ LinearMap.IsCommHomAssociative (ex224Mul (K := K)) (-LinearMap.id) := by
  intro h
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  have ha := congrFun (h.assoc e₀ e₀ e₁) 1
  simp only [ex224Mul_apply, LinearMap.neg_apply, LinearMap.id_apply, Pi.neg_apply, e₀, e₁] at ha
  norm_num at ha
/-- Counterexample showing `(ex224Mul, ex224Br lam, -LinearMap.id)` fails
`LinearMap.IsTransposedHomPoisson` over any characteristic-zero field `K`. -/
theorem not_isTransposedHomPoisson_ex224_neg_id [Field K] [CharZero K] (lam : K) :
    ¬ LinearMap.IsTransposedHomPoisson (ex224Mul (K := K)) (ex224Br lam) (-LinearMap.id) :=
  fun h ↦ not_isCommHomAssociative_ex224_neg_id h.1
/-- Counterexample showing `(ex224Mul, ex224Br lam, -LinearMap.id)` also fails
`LinearMap.IsHomPoisson` over any characteristic-zero field `K`. -/
theorem not_isHomPoisson_ex224_neg_id [Field K] [CharZero K] (lam : K) :
    ¬ LinearMap.IsHomPoisson (ex224Mul (K := K)) (ex224Br lam) (-LinearMap.id) :=
  fun h ↦ not_isCommHomAssociative_ex224_neg_id h.1

/-- Sign-repaired twisting map `(x₀, x₁) ↦ (-x₀, x₁)` compatible with `ex224Mul`. -/
def ex224Alpha [CommRing K] : Module.End K (Fin 2 → K) where
  toFun x i := match i with | 0 => -x 0 | 1 => x 1
  map_add' _ _ := by ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  map_smul' _ _ := by ext i; fin_cases i <;> simp
theorem ex224Alpha_def [CommRing K] (x : Fin 2 → K) :
    ex224Alpha x = fun i ↦ match i with | 0 => -x 0 | 1 => x 1 := rfl
@[simp, grind =] theorem ex224Alpha_apply [CommRing K] (x : Fin 2 → K) (i : Fin 2) :
    ex224Alpha x i = match i with | 0 => -x 0 | 1 => x 1 := rfl

/-- `(ex224Mul, ex224Alpha)` is a commutative Hom-associative algebra. -/
theorem isCommHomAssociative_ex224 [Field K] :
    LinearMap.IsCommHomAssociative (ex224Mul (K := K)) ex224Alpha := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp <;> ring
/-- `ex224Deriv lam` is a Hom-derivation of `(ex224Mul, ex224Alpha)` for all `lam : K`. -/
theorem isHomDerivation_ex224 [Field K] (lam : K) :
    LinearMap.IsHomDerivation (ex224Mul (K := K)) ex224Alpha (ex224Deriv lam) := by
  rw [LinearMap.isHomDerivation_iff]
  refine ⟨by ext x i; fin_cases i <;> simp, fun x y ↦ ?_⟩
  ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
/-- Under the repaired twisting map `ex224Alpha`, `(ex224Mul, ex224Br lam, ex224Alpha)` is a
transposed Hom-Poisson algebra for every `lam : K`. -/
theorem isTransposedHomPoisson_ex224 [Field K] (lam : K) :
    LinearMap.IsTransposedHomPoisson ex224Mul (ex224Br lam) ex224Alpha :=
  (isCommHomAssociative_ex224 (K := K)).isTransposedHomPoisson_homWronskianBracket
    (isHomDerivation_ex224 lam)
/-- Incompatibility test: `(ex224Mul, ex224Br lam, ex224Alpha)` is a Hom-Poisson algebra if and
only if `lam = 0`. -/
theorem isHomPoisson_ex224_iff [Field K] [CharZero K] (lam : K) :
    LinearMap.IsHomPoisson ex224Mul (ex224Br lam) ex224Alpha ↔ lam = 0 := by
  constructor
  · intro hP
    have h0 := (isHomPoisson_and_isTransposedHomPoisson_iff ex224Mul (ex224Br lam) ex224Alpha).mp
      ⟨hP, isTransposedHomPoisson_ex224 lam⟩
    let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
    simpa [e₀, e₁] using congrFun (h0.2.2 e₀ e₀ e₁).1 1
  · rintro rfl
    have hbr0 : ex224Br (0 : K) = 0 := by ext x y i; fin_cases i <;> simp
    rw [hbr0]
    exact (isHomPoisson_and_isTransposedHomPoisson_of_br_zero isCommHomAssociative_ex224).1
/-- Alternative dual-number repair keeping `-LinearMap.id` and taking `e₀·e₀ = e₀`
(`LinearMap.dualNumMul K`), yielding a transposed Hom-Poisson algebra for all `lam : K`. -/
theorem isTransposedHomPoisson_dualNum_ex224 [Field K] (lam : K) :
    LinearMap.IsTransposedHomPoisson (LinearMap.dualNumMul K) (ex224Br lam) (-LinearMap.id) := by
  have hμ : LinearMap.IsCommHomAssociative (LinearMap.dualNumMul K) (-LinearMap.id) :=
    ⟨fun x y ↦ by ext i; fin_cases i <;> simp <;> ring,
      fun x y z ↦ by ext i; fin_cases i <;> simp <;> ring⟩
  have hD : LinearMap.IsHomDerivation (LinearMap.dualNumMul K) (-LinearMap.id)
      (ex224Deriv lam) := by
    rw [LinearMap.isHomDerivation_iff]
    refine ⟨by ext x i; fin_cases i <;> simp, fun x y ↦ ?_⟩
    ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  have heq : LinearMap.homWronskianBracket (LinearMap.dualNumMul K) (ex224Deriv lam) =
      ex224Br lam := by
    ext x y i; fin_cases i <;> first | (simp; done) | (simp; ring)
  rw [← heq]
  exact hμ.isTransposedHomPoisson_homWronskianBracket hD
/-- Incompatibility test for the dual-number repair: `(dualNumMul K, ex224Br lam, -LinearMap.id)`
is a Hom-Poisson algebra if and only if `lam = 0`. -/
theorem isHomPoisson_dualNum_ex224_iff [Field K] [CharZero K] (lam : K) :
    LinearMap.IsHomPoisson (LinearMap.dualNumMul K) (ex224Br lam) (-LinearMap.id) ↔ lam = 0 := by
  constructor
  · intro hP
    have h0 := (isHomPoisson_and_isTransposedHomPoisson_iff (LinearMap.dualNumMul K)
      (ex224Br lam) (-LinearMap.id)).mp ⟨hP, isTransposedHomPoisson_dualNum_ex224 lam⟩
    let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
    simpa [e₀, e₁] using congrFun (h0.2.2 e₀ e₀ e₁).1 1
  · rintro rfl
    have hbr0 : ex224Br (0 : K) = 0 := by ext x y i; fin_cases i <;> simp
    rw [hbr0]
    exact (isHomPoisson_and_isTransposedHomPoisson_of_br_zero
      (isTransposedHomPoisson_dualNum_ex224 (0 : K)).1).1
end Ex224AndEx232

/-! ### 5. Multiplication-Twist Construction from Transposed Poisson Algebras -/

section MulTwistConstruction

section AbstractAlg
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Four-variable mixed identity `{μ z x, μ t y} + {μ t x, μ z y} = (2 : ℕ) • μ (μ z t) {x, y}`
for an untwisted transposed Poisson algebra `(μ, br, LinearMap.id)`. -/
theorem mixed_mul_bracket_of_id {μ br : A →ₗ[K] A →ₗ[K] A}
    (h : LinearMap.IsTransposedHomPoisson μ br LinearMap.id) (x y z t : A) :
    br (μ z x) (μ t y) + br (μ t x) (μ z y) = (2 : ℕ) • μ (μ z t) (br x y) := by
  refine add_right_cancel (b := (2 : ℕ) • μ (μ z t) (br x y)) ?_
  have hassoc : ∀ a b c : A, μ (μ a b) c = μ a (μ b c) := h.1.assoc
  have htl : ∀ a b c : A, (2 : ℕ) • μ c (br a b) = br (μ c a) b + br a (μ c b) :=
    fun a b c ↦ by simpa using h.transposedHomLeibniz a b c
  have h1 : br (μ (μ z t) x) y + br x (μ (μ z t) y) = (2 : ℕ) • μ (μ z t) (br x y) :=
    (htl x y (μ z t)).symm
  have h2 : br (μ z x) (μ t y) + br x (μ z (μ t y)) = (2 : ℕ) • μ z (br x (μ t y)) :=
    (htl x (μ t y) z).symm
  have h3 : br (μ z (μ t x)) y + br (μ t x) (μ z y) = (2 : ℕ) • μ z (br (μ t x) y) :=
    (htl (μ t x) y z).symm
  have h4 : br x (μ t y) + br (μ t x) y = (2 : ℕ) • μ t (br x y) := by rw [htl x y t, add_comm]
  calc (br (μ z x) (μ t y) + br (μ t x) (μ z y)) + (2 : ℕ) • μ (μ z t) (br x y)
      = (br (μ z x) (μ t y) + br x (μ (μ z t) y)) +
          (br (μ (μ z t) x) y + br (μ t x) (μ z y)) := by rw [← h1]; abel
    _ = (br (μ z x) (μ t y) + br x (μ z (μ t y))) +
          (br (μ z (μ t x)) y + br (μ t x) (μ z y)) := by rw [hassoc z t y, hassoc z t x]
    _ = (2 : ℕ) • μ z (br x (μ t y) + br (μ t x) y) := by rw [h2, h3, map_add, smul_add]
    _ = (2 : ℕ) • μ z ((2 : ℕ) • μ t (br x y)) := by rw [h4]
    _ = (2 : ℕ) • μ (μ z t) (br x y) + (2 : ℕ) • μ (μ z t) (br x y) := by
        rw [map_nsmul, two_nsmul, ← hassoc z t (br x y)]

/-- Left multiplication `μ h` defines a commutative Hom-associative algebra `(μ, μ h)` whenever
`(μ, LinearMap.id)` is commutative associative. -/
theorem isCommHomAssociative_mul_left {μ : A →ₗ[K] A →ₗ[K] A}
    (hμ : LinearMap.IsCommHomAssociative μ LinearMap.id) (h : A) :
    LinearMap.IsCommHomAssociative μ (μ h) := by
  refine ⟨hμ.isSymmMul, fun x y z ↦ ?_⟩
  have ha : ∀ a b c : A, μ (μ a b) c = μ a (μ b c) := hμ.assoc
  calc μ (μ x y) (μ h z) = μ (μ (μ x y) h) z := (ha (μ x y) h z).symm
    _ = μ (μ h (μ x y)) z := by rw [hμ.comm (μ x y) h]
    _ = μ (μ (μ h x) y) z := by rw [ha h x y]
    _ = μ (μ h x) (μ y z) := ha (μ h x) y z

variable [CharZero K]

/-- Twisting the bracket of an untwisted transposed Poisson algebra `(μ, br, LinearMap.id)` by
left multiplication `μ h` produces a Hom-Lie algebra over characteristic `0`. -/
theorem isHomLieBracket_mul_left {μ br : A →ₗ[K] A →ₗ[K] A}
    (hTP : LinearMap.IsTransposedHomPoisson μ br LinearMap.id) (h : A) :
    LinearMap.IsHomLieBracket br (μ h) := by
  refine ⟨hTP.2.1.1, fun x y z ↦ ?_⟩
  change br (μ h x) (br y z) + br (μ h y) (br z x) + br (μ h z) (br x y) = 0
  have hcyc : ∀ a b c : A, μ a (br b c) + μ b (br c a) + μ c (br a b) = 0 := fun a b c ↦ by
    simpa using cyclic_mul_apply_of_isTransposedHomPoisson hTP a b c
  have hstep1 : ∀ a b c : A,
      br (μ h (br a b)) c - br (μ h c) (br a b) = -((2 : ℕ) • μ h (br c (br a b))) := by
    intro a b c
    have htl := hTP.transposedHomLeibniz (br a b) c h; simp only [LinearMap.id_apply] at htl
    rw [hTP.2.1.skew (br a b) c, map_neg, smul_neg, hTP.2.1.skew (br a b) (μ h c)] at htl
    exact (sub_eq_add_neg _ _).trans htl.symm
  have heq : br (μ h (br x y)) z + br (μ h (br y z)) x + br (μ h (br z x)) y =
      br (μ h x) (br y z) + br (μ h y) (br z x) + br (μ h z) (br x y) := by
    refine sub_eq_zero.mp ?_
    calc (br (μ h (br x y)) z + br (μ h (br y z)) x + br (μ h (br z x)) y) -
          (br (μ h x) (br y z) + br (μ h y) (br z x) + br (μ h z) (br x y))
        = (br (μ h (br x y)) z - br (μ h z) (br x y)) +
            (br (μ h (br y z)) x - br (μ h x) (br y z)) +
            (br (μ h (br z x)) y - br (μ h y) (br z x)) := by abel
      _ = -((2 : ℕ) • μ h (br x (br y z) + br y (br z x) + br z (br x y))) := by
          rw [hstep1 x y z, hstep1 y z x, hstep1 z x y]; simp only [map_add, smul_add]; abel
      _ = 0 := by
          have hj := hTP.2.1.jacobi x y z
          simp only [LinearMap.id_apply] at hj; rw [hj, map_zero, smul_zero, neg_zero]
  have hpos : (2 : ℕ) • (μ (br h x) (br y z) + μ (br h y) (br z x) + μ (br h z) (br x y)) =
      br (μ h (br x y)) z + br (μ h (br y z)) x + br (μ h (br z x)) y := by
    have hstep2 : ∀ a b c : A,
        (2 : ℕ) • μ (br h a) (br b c) = br (μ h (br b c)) a + br h (μ a (br b c)) := by
      intro a b c
      have htl := hTP.transposedHomLeibniz h a (br b c); simp only [LinearMap.id_apply] at htl
      rwa [hTP.1.comm (br b c) (br h a), hTP.1.comm (br b c) h, hTP.1.comm (br b c) a] at htl
    rw [smul_add, smul_add, hstep2 x y z, hstep2 y z x, hstep2 z x y]
    calc br (μ h (br y z)) x + br h (μ x (br y z)) +
          (br (μ h (br z x)) y + br h (μ y (br z x))) +
          (br (μ h (br x y)) z + br h (μ z (br x y)))
        = (br (μ h (br x y)) z + br (μ h (br y z)) x + br (μ h (br z x)) y) +
            br h (μ x (br y z) + μ y (br z x) + μ z (br x y)) := by simp only [map_add]; abel
      _ = br (μ h (br x y)) z + br (μ h (br y z)) x + br (μ h (br z x)) y := by
          rw [hcyc x y z, map_zero, add_zero]
  have hneg : -((2 : ℕ) • (μ (br h x) (br y z) + μ (br h y) (br z x) + μ (br h z) (br x y))) =
      br (μ h x) (br y z) + br (μ h y) (br z x) + br (μ h z) (br x y) := by
    have hjac : ∀ a b : A, br h (br a b) = br (br h a) b + br a (br h b) := fun a b ↦ by
      have hj := hTP.2.1.jacobi h a b; simp only [LinearMap.id_apply] at hj
      rw [hTP.2.1.skew b h, map_neg, hTP.2.1.skew b (br h a)] at hj
      exact eq_of_sub_eq_zero (by rw [← hj]; abel)
    have hgrp : ∀ a b c : A,
        μ a (br (br h b) c) + μ c (br a (br h b)) = -(μ (br h b) (br c a)) := fun a b c ↦
      eq_neg_of_add_eq_zero_left (by rw [← hcyc a (br h b) c]; abel)
    have hlhs : μ x (br h (br y z)) + μ y (br h (br z x)) + μ z (br h (br x y)) =
        -(μ (br h x) (br y z) + μ (br h y) (br z x) + μ (br h z) (br x y)) := by
      rw [hjac y z, hjac z x, hjac x y, map_add, map_add, map_add]
      calc μ x (br (br h y) z) + μ x (br y (br h z)) +
            (μ y (br (br h z) x) + μ y (br z (br h x))) +
            (μ z (br (br h x) y) + μ z (br x (br h y)))
          = (μ z (br (br h x) y) + μ y (br z (br h x))) +
              (μ x (br (br h y) z) + μ z (br x (br h y))) +
              (μ y (br (br h z) x) + μ x (br y (br h z))) := by abel
        _ = -(μ (br h x) (br y z) + μ (br h y) (br z x) + μ (br h z) (br x y)) := by
            rw [hgrp z x y, hgrp x y z, hgrp y z x]; abel
    have hstep3 : ∀ a b c : A,
        (2 : ℕ) • μ a (br h (br b c)) = br (μ h a) (br b c) + br h (μ a (br b c)) := by
      intro a b c
      have htl := hTP.transposedHomLeibniz h (br b c) a
      simp only [LinearMap.id_apply] at htl; rwa [hTP.1.comm a h] at htl
    calc -((2 : ℕ) • (μ (br h x) (br y z) + μ (br h y) (br z x) + μ (br h z) (br x y)))
        = (2 : ℕ) • (μ x (br h (br y z)) + μ y (br h (br z x)) + μ z (br h (br x y))) := by
          rw [hlhs, smul_neg]
      _ = (br (μ h x) (br y z) + br (μ h y) (br z x) + br (μ h z) (br x y)) +
            br h (μ x (br y z) + μ y (br z x) + μ z (br x y)) := by
          rw [smul_add, smul_add, hstep3 x y z, hstep3 y z x, hstep3 z x y]
          simp only [map_add]; abel
      _ = br (μ h x) (br y z) + br (μ h y) (br z x) + br (μ h z) (br x y) := by
          rw [hcyc x y z, map_zero, add_zero]
  apply eq_zero_of_two_nsmul_eq_zero (K := K); rw [two_nsmul]
  calc (br (μ h x) (br y z) + br (μ h y) (br z x) + br (μ h z) (br x y)) +
        (br (μ h x) (br y z) + br (μ h y) (br z x) + br (μ h z) (br x y))
      = (br (μ h (br x y)) z + br (μ h (br y z)) x + br (μ h (br z x)) y) +
          (br (μ h x) (br y z) + br (μ h y) (br z x) + br (μ h z) (br x y)) := by rw [heq]
    _ = 0 := by rw [← hpos, ← hneg, add_neg_cancel]

/-- Twisting an untwisted transposed Poisson algebra `(μ, br, LinearMap.id)` by `μ h` produces a
transposed Hom-Poisson algebra `(μ, br, μ h)` over characteristic `0`. -/
theorem isTransposedHomPoisson_mul_left {μ br : A →ₗ[K] A →ₗ[K] A}
    (hTP : LinearMap.IsTransposedHomPoisson μ br LinearMap.id) (h : A) :
    LinearMap.IsTransposedHomPoisson μ br (μ h) := by
  refine ⟨isCommHomAssociative_mul_left hTP.1 h, isHomLieBracket_mul_left hTP h, fun x y z ↦ ?_⟩
  rw [hTP.1.comm h z, ← mixed_mul_bracket_of_id hTP x y z h]
end AbstractAlg

section NonUnitalRingAlg
variable {K A : Type*} [Field K] [NonUnitalCommRing A] [Module K A]

/-- Four-variable mixed identity `B (z * x) (t * y) + B (t * x) (z * y) = (2 : ℕ) • (z * t * B x y)`
for a transposed Poisson bracket on a non-unital commutative ring `A`. -/
theorem mixed_mul_bracket_ring {B : A →ₗ[K] A →ₗ[K] A}
    (hB : B.IsTransposedPoissonBracket) (x y z t : A) :
    B (z * x) (t * y) + B (t * x) (z * y) = (2 : ℕ) • (z * t * B x y) := by
  rw [mul_comm z x, mul_comm t y, mul_comm t x, mul_comm z y]
  exact hB.mixed_mul_bracket x y z t

variable [IsScalarTower K A A] [SMulCommClass K A A]

/-- Left multiplication by `h : A` equips a non-unital commutative ring `A` with a commutative
Hom-associative algebra structure. -/
theorem isCommHomAssociative_mulLeft (h : A) :
    LinearMap.IsCommHomAssociative (LinearMap.mul K A) (LinearMap.mulLeft K h) := by
  refine ⟨fun x y ↦ mul_comm x y, fun x y z ↦ ?_⟩
  simp only [LinearMap.mul_apply', LinearMap.mulLeft_apply]
  rw [mul_left_comm (x * y) h z, mul_assoc h x (y * z), mul_assoc x y z]

variable [CharZero K]

/-- Left multiplication by `h : A` turns any transposed Poisson bracket on `A` into a Hom-Lie
bracket over characteristic `0`. -/
theorem isHomLieBracket_mulLeft {B : A →ₗ[K] A →ₗ[K] A}
    (hB : B.IsTransposedPoissonBracket) (h : A) :
    LinearMap.IsHomLieBracket B (LinearMap.mulLeft K h) := by
  have h2 : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  exact (hB.isTransposedHomPoisson_mulLeft h).isHomLieBracket
/-- Left multiplication by `h : A` turns any transposed Poisson algebra `(A, B)` into a
transposed Hom-Poisson algebra `(LinearMap.mul K A, B, LinearMap.mulLeft K h)`. -/
theorem isTransposedHomPoisson_mulLeft {B : A →ₗ[K] A →ₗ[K] A}
    (hB : B.IsTransposedPoissonBracket) (h : A) :
    LinearMap.IsTransposedHomPoisson (LinearMap.mul K A) B (LinearMap.mulLeft K h) := by
  have h2 : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  exact hB.isTransposedHomPoisson_mulLeft h
end NonUnitalRingAlg

end MulTwistConstruction

/-! ### 6. Two-Dimensional Multiplication-Twist Example, Counterexample, and Repair -/

section Ex229
variable {K : Type*}

/-- Two-dimensional commutative associative multiplication on `Fin 2 → K` with
`e₀·e₁ = e₁·e₀ = e₀` and `e₁·e₁ = e₁`. -/
def ex229Mul [CommRing K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with | 0 => x 0 * y 1 + x 1 * y 0 | 1 => x 1 * y 1)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> simp <;> ring)
theorem ex229Mul_def [CommRing K] (x y : Fin 2 → K) :
    ex229Mul x y = fun i ↦ match i with | 0 => x 0 * y 1 + x 1 * y 0 | 1 => x 1 * y 1 := rfl
@[simp, grind =] theorem ex229Mul_apply [CommRing K] (x y : Fin 2 → K) (i : Fin 2) :
    ex229Mul x y i = match i with | 0 => x 0 * y 1 + x 1 * y 0 | 1 => x 1 * y 1 := rfl

/-- Twisting map `α_{e₀}` sending `(x₀, x₁) ↦ (x₁, 0)` on `Fin 2 → K`. -/
def ex229Alpha [CommRing K] : Module.End K (Fin 2 → K) where
  toFun x i := match i with | 0 => x 1 | 1 => 0
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
theorem ex229Alpha_def [CommRing K] (x : Fin 2 → K) :
    ex229Alpha x = fun i ↦ match i with | 0 => x 1 | 1 => 0 := rfl
@[simp, grind =] theorem ex229Alpha_apply [CommRing K] (x : Fin 2 → K) (i : Fin 2) :
    ex229Alpha x i = match i with | 0 => x 1 | 1 => 0 := rfl

/-- `ex229Alpha` equals left multiplication by `e₀ = (1, 0)` under `ex229Mul`. -/
theorem ex229Alpha_eq_mul_e0 [CommRing K] :
    ex229Alpha (K := K) = ex229Mul (fun i ↦ if i = 0 then (1 : K) else 0) := by
  ext x i; fin_cases i <;> simp

/-- Skew-symmetric bracket on `Fin 2 → K` with `{e₀, e₁} = e₁`. -/
def ex229BrBad [CommRing K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with | 0 => 0 | 1 => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
theorem ex229BrBad_def [CommRing K] (x y : Fin 2 → K) :
    ex229BrBad x y = fun i ↦ match i with | 0 => 0 | 1 => x 0 * y 1 - x 1 * y 0 := rfl
@[simp, grind =] theorem ex229BrBad_apply [CommRing K] (x y : Fin 2 → K) (i : Fin 2) :
    ex229BrBad x y i = match i with | 0 => 0 | 1 => x 0 * y 1 - x 1 * y 0 := rfl

/-- Repaired skew-symmetric bracket on `Fin 2 → K` with `{e₀, e₁} = e₀`. -/
def ex229BrFixed [CommRing K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K (fun x y i ↦ match i with | 0 => x 0 * y 1 - x 1 * y 0 | 1 => 0)
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
    (fun _ _ _ ↦ by ext i; fin_cases i <;> first | (simp; done) | (simp; ring))
theorem ex229BrFixed_def [CommRing K] (x y : Fin 2 → K) :
    ex229BrFixed x y = fun i ↦ match i with | 0 => x 0 * y 1 - x 1 * y 0 | 1 => 0 := rfl
@[simp, grind =] theorem ex229BrFixed_apply [CommRing K] (x y : Fin 2 → K) (i : Fin 2) :
    ex229BrFixed x y i = match i with | 0 => x 0 * y 1 - x 1 * y 0 | 1 => 0 := rfl

/-- Counterexample showing `(ex229Mul, ex229BrBad, LinearMap.id)` fails the transposed Leibniz
identity over any characteristic-zero field `K`. -/
theorem not_isTransposedHomPoisson_ex229Bad_id [Field K] [CharZero K] :
    ¬ LinearMap.IsTransposedHomPoisson (ex229Mul (K := K)) ex229BrBad LinearMap.id := by
  intro h
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  have htl := congrFun (h.transposedHomLeibniz e₀ e₁ e₀) 0; simp [e₀, e₁] at htl
/-- Counterexample showing `(ex229Mul, ex229BrBad, ex229Alpha)` fails the transposed Hom-Leibniz
identity over any characteristic-zero field `K`. -/
theorem not_isTransposedHomPoisson_ex229Bad_alpha [Field K] [CharZero K] :
    ¬ LinearMap.IsTransposedHomPoisson (ex229Mul (K := K)) ex229BrBad ex229Alpha := by
  intro h
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  have htl := congrFun (h.transposedHomLeibniz e₀ e₁ e₁) 0; simp [e₀, e₁] at htl
/-- Repaired untwisted transposed Poisson algebra `(ex229Mul, ex229BrFixed, LinearMap.id)`. -/
theorem isTransposedHomPoisson_ex229Fixed_id [Field K] :
    LinearMap.IsTransposedHomPoisson (ex229Mul (K := K)) ex229BrFixed LinearMap.id := by
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
  · ext i; fin_cases i <;> first | (simp; done) | (simp [LinearMap.cyclicSum_apply]; ring)
  · ext i; fin_cases i <;> first | (simp; done) | (simp; ring)
/-- Repaired multiplication-twisted transposed Hom-Poisson algebra
`(ex229Mul, ex229BrFixed, ex229Alpha)` obtained from `isTransposedHomPoisson_ex229Fixed_id` and
`isTransposedHomPoisson_mul_left`. -/
theorem isTransposedHomPoisson_ex229Fixed [Field K] [CharZero K] :
    LinearMap.IsTransposedHomPoisson (ex229Mul (K := K)) ex229BrFixed ex229Alpha := by
  rw [ex229Alpha_eq_mul_e0]
  exact isTransposedHomPoisson_mul_left isTransposedHomPoisson_ex229Fixed_id
    (fun i ↦ if i = 0 then 1 else 0)
end Ex229

/-! ### 7. Non-Rigidity Witness -/

section NonRigidityWitness

/-- Concrete two-dimensional non-rigid transposed Poisson algebra `(ex26Mul₂, 0)` witnessed via
coordinate swap. -/
theorem nonRigid_witness_2d {K : Type*} [Field K] [CharZero K] :
    LinearMap.IsTransposedHomPoisson (ex26Mul₂ (K := K)) 0 LinearMap.id ∧
      ¬ LinearMap.IsRigid (ex26Mul₂ (K := K)) 0 := by
  have hTP : LinearMap.IsTransposedHomPoisson (ex26Mul₂ (K := K)) 0 LinearMap.id :=
    (isHomPoisson_and_isTransposedHomPoisson_of_br_zero
      ⟨fun x y ↦ by ext i; fin_cases i <;> simp <;> ring,
        fun x y z ↦ by ext i; fin_cases i <;> simp <;> ring⟩).2
  let swap : Module.End K (Fin 2 → K) :=
    { toFun := fun x i ↦ match i with | 0 => x 1 | 1 => x 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have hα : LinearMap.IsHomPairHom (ex26Mul₂ (K := K)) 0 LinearMap.id
      (ex26Mul₂ (K := K)) 0 LinearMap.id swap := by
    rw [LinearMap.isHomPairHom_iff]
    refine ⟨rfl, fun x y ↦ ?_, fun _ _ ↦ by simp⟩
    ext i; fin_cases i <;> simp [swap]
  refine ⟨hTP, not_isRigid_of_yauTwist hTP hα (Or.inl fun hA ↦ ?_)⟩
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → K := fun i ↦ if i = 1 then 1 else 0
  have ha := congrFun (hA e₀ e₀ e₁) 0
  simp only [LinearMap.yauTwist_apply, ex26Mul₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    swap, e₀, e₁] at ha
  norm_num at ha
end NonRigidityWitness

end Papers.arxiv_2106_03277
