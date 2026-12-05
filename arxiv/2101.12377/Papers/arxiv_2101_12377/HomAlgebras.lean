module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mafoya Landry Dassoundo, Sergei Silvestrov,
   "Nearly associative and nearly Hom-associative algebras and bialgebras", arXiv:2101.12377,
   https://arxiv.org/abs/2101.12377. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.HomAlgebra.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.Abel

/-!
# Hom-Algebras, $G$-Hom-Associativity, and Nearly Hom-Associative Algebras

Formalization under standard Lean axioms of Sections 6 and 7 of Mafoya Landry Dassoundo and
Sergei Silvestrov, *Nearly associative and nearly Hom-associative algebras and bialgebras*
(`arXiv:2101.12377`). Following the paper's convention, a general Hom-algebra `(A, μ, α)`
(`HomAlg R A`) over a commutative ring `R` carries an `R`-bilinear product `μ` and an `R`-linear
map `α` without requiring multiplicativity of `α` (`HomAlg.ofHomAlgebra` embeds multiplicative
`HomAlgebra R A` into `HomAlg R A`).

## Main declarations

- `HomAlg`, `HomAlg.homAssociator`, `HomAlg.ofId`, `HomAlg.opp`, `HomAlg.commHomAlg`,
  `HomAlg.ofHomAlgebra`: general Hom-algebras, $\alpha$-associator, untwisted, opposite, and
  commutator Hom-algebras.
- `HomAlg.IsHomLie`, `HomAlg.IsHomLieAdmissible`, `HomAlg.IsHomAssociative`,
  `HomAlg.IsGHomAssociative`, `HomAlg.isHomLieAdmissible_iff_isGHomAssociative_top`,
  `HomAlg.IsGHomAssociative.isHomLieAdmissible`: Hom-Lie, Hom-Lie admissible, Hom-associative, and
  $G$-Hom-associative Hom-algebras ($G \le \mathcal{S}_3$), equivalence of Hom-Lie admissibility
  with $\mathcal{S}_3$-Hom-associativity, and Hom-Lie admissibility of every $G$-Hom-associative
  algebra.
- `permSubgroupG1`–`permSubgroupG6`, `HomAlg.IsHomLeftSymmetric`, `HomAlg.IsHomRightSymmetric`,
  `HomAlg.IsHomAntiFlexible`, `HomAlg.IsA3HomAssociative`, `HomAlg.IsHomFlexible`: the six
  subgroups of $\mathcal{S}_3$, their defining-identity characterizations, opposite duality,
  equivalence of skew-symmetric $\mathcal{A}_3$-Hom-associative and Hom-Lie algebras when $2$ is
  invertible, and Hom-flexible / Hom-anti-flexible associator identities.
- `HomAlg.IsNearlyHomAssociative`, `HomAlg.IsNearlyHomBimodule`, `NearlyHomBimodule`,
  `HomAlg.semidirectHomAlg`: nearly Hom-associative algebras, Hom-Lie admissibility, commutative
  Hom-anti-flexibility, bimodules, and split extensions on $A \oplus V$.
- `HomAlg.IsHomLieRep`, `HomAlg.IsHomLieMatchedPair`, `HomAlg.homLieMatchedSum`,
  `HomAlg.IsNearlyHomMatchedPair`, `NearlyHomMatchedPair`, `HomAlg.nearlyHomMatchedSum`:
  Hom-Lie representations, commutator representations $l - r$, matched pairs of Hom-Lie and nearly
  Hom-associative algebras, direct-sum structures, and underlying Hom-Lie matched pairs.

## Source correspondence

- Section 6 (`\label{sec:homLieadmGHomass}`, lines 2123–2400): `HomAlg.IsHomLie`
  (`\label{eq_hom_skewsym_identity}`, `\label{eq_hom_jacobi_identity}`),
  `HomAlg.IsHomLieAdmissible`, `HomAlg.IsHomAssociative` (`\label{Homass}`, `\label{Homass_ass}`),
  `HomAlg.IsGHomAssociative` (`\label{admi}`), `HomAlg.IsGHomAssociative.isHomLieAdmissible`,
  `permSubgroupG1`–`permSubgroupG6` (`\label{Table:GHomass}`),
  `HomAlg.isGHomAssociative_G1_iff`–`HomAlg.isGHomAssociative_G6_iff`,
  `HomAlg.isGHomAssociative_G5_iff_isHomLie`, `HomAlg.isHomRightSymmetric_opp_iff`,
  `HomAlg.IsHomFlexible` (`\label{flexible}`–`\label{flexible4}`), `HomAlg.IsHomAntiFlexible`
  (`\label{def:antiflexible}`–`\label{antiflexible3}`).
- Section 7 (`\label{sec:nearlyhomass}`, lines 2402–2715): `HomAlg.IsNearlyHomAssociative`
  (`\label{eq_hom_identity}`), `HomAlg.IsNearlyHomAssociative.isHomLieAdmissible`
  (`\label{prop_hom_Lie_adm}`), `HomAlg.IsNearlyHomAssociative.isHomAntiFlexible_of_comm`,
  `HomAlg.IsNearlyHomBimodule` (`\label{eq_hom_bimodule0}`–`\label{eq_hom_bimodule3}`),
  `HomAlg.semidirectHomAlg` & `HomAlg.isNearlyHomBimodule_iff_semidirect`
  (`\label{prop_hom_bimodule}`), `HomAlg.IsHomLieRep` (`\label{dfn_representation_hom_Lie}`),
  `HomAlg.IsNearlyHomBimodule.isHomLieRep_sub`
  (`\label{propo_represention_Lie_sub_adjacent_hom_algebra}`), `HomAlg.IsHomLieMatchedPair` &
  `HomAlg.IsHomLieMatchedPair.isHomLie_matchedSum`
  (`\label{eq_matched_Hom-Lie_commu_1}`–`\label{eq_matched_Hom-Lie_commu_2}`),
  `HomAlg.IsNearlyHomMatchedPair`, `HomAlg.nearlyHomMatchedSum` (`\label{eq_hom_csa}`),
  `HomAlg.IsNearlyHomMatchedPair.isNearlyHomAssociative_matchedSum`
  (`\label{eq_Hom-matched_1}`–`\label{eq_Hom-matched_6}`),
  `HomAlg.IsNearlyHomMatchedPair.isHomLieMatchedPair_commHomAlg`.

## Formalization notes

- Display `\eqref{antiflexible1}` (line 2384 of `arXiv:2101.12377v1`) contains an extra `\mu(` on
  each right-hand term; consistent with Table 1 (line 2297) and `\eqref{antiflexible3}` (line 2391),
  the intended identity is $\mu(\mu(x, y), \alpha(z)) - \mu(\mu(z, y), \alpha(x)) =
  \mu(\alpha(x), \mu(y, z)) - \mu(\alpha(z), \mu(y, x))$.
- Proposition `\ref{prop_hom_bimodule}` (lines 2477–2489 of `arXiv:2101.12377v1`) states that
  $(l, r, V, \varphi)$ is a bimodule of $(A, \ast, \alpha)$ if and only if the split extension
  $A \oplus V$ is nearly Hom-associative. Nearly Hom-associativity of $A \oplus V$ is equivalent to
  `(15b)`–`(15d)`, while twist compatibility `(15a)` is independent
  (`semidirect_counterexample_not_bimodule`, `HomAlg.isNearlyHomBimodule_iff_semidirect`).
-/

@[expose] public section

namespace Papers.arxiv_2101_12377

universe u v w

/-! ### 1. General Hom-Algebras and the Hom-Associator -/

/-- A general (not necessarily multiplicative) *Hom-algebra* `(A, μ, α)` over a commutative ring
`R`, consisting of an `R`-module `A` equipped with an `R`-bilinear multiplication `mul` and an
`R`-linear twisting map `twist`. -/
@[ext]
structure HomAlg (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- The `R`-bilinear multiplication map `A × A → A`. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The `R`-linear twisting endomorphism `α : A → A`. -/
  twist : A →ₗ[R] A

namespace HomAlg

/-- The zero Hom-algebra `(A, 0, 0)` on an `R`-module `A`. -/
def zero (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A] : HomAlg R A :=
  ⟨0, 0⟩

section Basic

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

/-- Inhabited instance on `HomAlg R A` given by the zero Hom-algebra. -/
instance instInhabited : Inhabited (HomAlg R A) := ⟨zero R A⟩

/-- Untwisted Hom-algebra `(A, μ, id_A)` associated with an `R`-bilinear product `μ`. -/
def ofId (mul : A →ₗ[R] A →ₗ[R] A) : HomAlg R A := ⟨mul, LinearMap.id⟩

/-- Multiplication on `HomAlg.ofId`. -/
@[simp, grind =]
theorem ofId_mul (mul : A →ₗ[R] A →ₗ[R] A) (x y : A) : (ofId mul).mul x y = mul x y := rfl

/-- Twisting map on `HomAlg.ofId`. -/
@[simp, grind =]
theorem ofId_twist (mul : A →ₗ[R] A →ₗ[R] A) (x : A) : (ofId mul).twist x = x := rfl

/-- Underlying general Hom-algebra of a multiplicative `HomAlgebra R A`. -/
def ofHomAlgebra (H : HomAlgebra R A) : HomAlg R A := ⟨H.mul, H.twist⟩

/-- Multiplication on `HomAlg.ofHomAlgebra`. -/
@[simp, grind =]
theorem ofHomAlgebra_mul (H : HomAlgebra R A) (x y : A) :
    (ofHomAlgebra H).mul x y = H.mul x y := rfl

/-- Twisting map on `HomAlg.ofHomAlgebra`. -/
@[simp, grind =]
theorem ofHomAlgebra_twist (H : HomAlgebra R A) (x : A) :
    (ofHomAlgebra H).twist x = H.twist x := rfl

/-- A Hom-algebra `(A, μ, α)` is *multiplicative* if `α(μ(x, y)) = μ(α(x), α(y))` for all
`x, y ∈ A`. -/
def IsMultiplicative (H : HomAlg R A) : Prop :=
  ∀ x y : A, H.twist (H.mul x y) = H.mul (H.twist x) (H.twist y)

/-- Definitional unfolding of `HomAlg.IsMultiplicative`. -/
theorem isMultiplicative_def (H : HomAlg R A) :
    H.IsMultiplicative ↔ ∀ x y : A, H.twist (H.mul x y) = H.mul (H.twist x) (H.twist y) :=
  Iff.rfl

/-- Every `HomAlgebra R A` yields a multiplicative `HomAlg R A`. -/
theorem isMultiplicative_ofHomAlgebra (H : HomAlgebra R A) :
    (ofHomAlgebra H).IsMultiplicative := H.map_mul

/-- A Hom-algebra `(A, μ, α)` is *commutative* if `μ(x, y) = μ(y, x)` for all `x, y ∈ A`. -/
def IsCommutative (H : HomAlg R A) : Prop := ∀ x y : A, H.mul x y = H.mul y x

/-- Definitional unfolding of `HomAlg.IsCommutative`. -/
theorem isCommutative_def (H : HomAlg R A) :
    H.IsCommutative ↔ ∀ x y : A, H.mul x y = H.mul y x := Iff.rfl

/-- A Hom-algebra `(A, μ, α)` is *skew-symmetric* if `μ(x, y) = -μ(y, x)` for all `x, y ∈ A`. -/
def IsSkewSymmetric (H : HomAlg R A) : Prop := ∀ x y : A, H.mul x y = -H.mul y x

/-- Definitional unfolding of `HomAlg.IsSkewSymmetric`. -/
theorem isSkewSymmetric_def (H : HomAlg R A) :
    H.IsSkewSymmetric ↔ ∀ x y : A, H.mul x y = -H.mul y x := Iff.rfl

/-- The *opposite Hom-algebra* `(A, μ^op, α)` with reversed product `μ^op(x, y) = μ(y, x)` and the
same twisting map `α`. -/
def opp (H : HomAlg R A) : HomAlg R A := ⟨H.mul.flip, H.twist⟩

/-- Multiplication in the opposite Hom-algebra. -/
@[simp, grind =]
theorem opp_mul (H : HomAlg R A) (x y : A) : H.opp.mul x y = H.mul y x := rfl

/-- Twisting map in the opposite Hom-algebra. -/
@[simp, grind =]
theorem opp_twist (H : HomAlg R A) (x : A) : H.opp.twist x = H.twist x := rfl

/-- Taking the opposite Hom-algebra is an involution. -/
@[simp, grind =]
theorem opp_opp (H : HomAlg R A) : H.opp.opp = H := rfl

/-- The *commutator Hom-algebra* `(A, [·, ·], α)` of `H`, with bracket `[x, y] = μ(x, y) - μ(y, x)`
and the same twisting map `α`. -/
def commHomAlg (H : HomAlg R A) : HomAlg R A := ⟨H.mul - H.mul.flip, H.twist⟩

/-- Bracket evaluation in `H.commHomAlg`. -/
@[simp, grind =]
theorem commHomAlg_mul (H : HomAlg R A) (x y : A) :
    H.commHomAlg.mul x y = H.mul x y - H.mul y x := rfl

/-- Twisting map in `H.commHomAlg`. -/
@[simp, grind =]
theorem commHomAlg_twist (H : HomAlg R A) (x : A) : H.commHomAlg.twist x = H.twist x := rfl

/-- The commutator Hom-algebra is always skew-symmetric over any commutative ring. -/
theorem isSkewSymmetric_commHomAlg (H : HomAlg R A) : H.commHomAlg.IsSkewSymmetric :=
  fun x y ↦ by simp only [commHomAlg_mul, neg_sub]

/-- The *Hom-associator* ($\alpha$-associator) of `H`:
`a_{α, μ}(x, y, z) = μ(μ(x, y), α(z)) - μ(α(x), μ(y, z))`. -/
def homAssociator (H : HomAlg R A) (x y z : A) : A :=
  H.mul (H.mul x y) (H.twist z) - H.mul (H.twist x) (H.mul y z)

/-- Definitional unfolding of `HomAlg.homAssociator`. -/
theorem homAssociator_def (H : HomAlg R A) (x y z : A) :
    H.homAssociator x y z = H.mul (H.mul x y) (H.twist z) - H.mul (H.twist x) (H.mul y z) := rfl

/-- On an untwisted Hom-algebra `(A, μ, id_A)`, the Hom-associator reduces to the ordinary
associator `μ(μ(x, y), z) - μ(x, μ(y, z))`. -/
@[simp, grind =]
theorem ofId_homAssociator (mul : A →ₗ[R] A →ₗ[R] A) (x y z : A) :
    (ofId mul).homAssociator x y z = mul (mul x y) z - mul x (mul y z) := rfl

/-- Compatibility of `homAssociator` with `HomAlg.ofHomAlgebra`. -/
@[simp, grind =]
theorem ofHomAlgebra_homAssociator (H : HomAlgebra R A) (x y z : A) :
    (ofHomAlgebra H).homAssociator x y z = H.homAssociator x y z := rfl

/-- Hom-associator of the opposite Hom-algebra: `a_{α, μ^op}(x, y, z) = -a_{α, μ}(z, y, x)`. -/
@[simp, grind =]
theorem opp_homAssociator (H : HomAlg R A) (x y z : A) :
    H.opp.homAssociator x y z = -H.homAssociator z y x := by
  simp only [homAssociator_def, opp_mul, opp_twist, neg_sub]

/-- Subtraction identity
`a(z - x, y, z - x) = a(z, y, z) + a(x, y, x) - a(x, y, z) - a(z, y, x)`. -/
theorem homAssociator_sub_self (H : HomAlg R A) (x y z : A) :
    H.homAssociator (z - x) y (z - x) =
      H.homAssociator z y z + H.homAssociator x y x -
        H.homAssociator x y z - H.homAssociator z y x := by
  simp only [homAssociator_def, map_sub, LinearMap.sub_apply]
  abel

end Basic

/-! ### 2. Hom-Lie, Hom-Lie Admissible, and $G$-Hom-Associative Algebras -/

section GHomAssociative

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

/-- A *Hom-Lie algebra* is a Hom-algebra `(A, [·, ·], α)` whose product is skew-symmetric and
satisfies the Hom-Jacobi identity
`[α(x), [y, z]] + [α(y), [z, x]] + [α(z), [x, y]] = 0`. -/
structure IsHomLie (L : HomAlg R A) : Prop where
  /-- Skew-symmetry `[x, y] = -[y, x]`. -/
  skew_symm : ∀ x y : A, L.mul x y = -L.mul y x
  /-- Hom-Jacobi identity `[α(x), [y, z]] + [α(y), [z, x]] + [α(z), [x, y]] = 0`. -/
  hom_jacobi : ∀ x y z : A,
    L.mul (L.twist x) (L.mul y z) + L.mul (L.twist y) (L.mul z x) +
      L.mul (L.twist z) (L.mul x y) = 0

/-- Equivalence characterization of `HomAlg.IsHomLie`. -/
theorem isHomLie_iff (L : HomAlg R A) :
    L.IsHomLie ↔
      (∀ x y : A, L.mul x y = -L.mul y x) ∧
      (∀ x y z : A,
        L.mul (L.twist x) (L.mul y z) + L.mul (L.twist y) (L.mul z x) +
          L.mul (L.twist z) (L.mul x y) = 0) :=
  ⟨fun h ↦ ⟨h.skew_symm, h.hom_jacobi⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A Hom-algebra `H` is *Hom-Lie admissible* if its commutator Hom-algebra `H.commHomAlg` is a
Hom-Lie algebra. -/
def IsHomLieAdmissible (H : HomAlg R A) : Prop :=
  H.commHomAlg.IsHomLie

/-- Definitional unfolding of `HomAlg.IsHomLieAdmissible`. -/
theorem isHomLieAdmissible_def (H : HomAlg R A) :
    H.IsHomLieAdmissible ↔ H.commHomAlg.IsHomLie := Iff.rfl

/-- Since the commutator bracket is automatically skew-symmetric, `H` is Hom-Lie admissible if and
only if its commutator bracket satisfies the Hom-Jacobi identity. -/
theorem isHomLieAdmissible_iff_hom_jacobi (H : HomAlg R A) :
    H.IsHomLieAdmissible ↔
      ∀ x y z : A,
        H.commHomAlg.mul (H.twist x) (H.commHomAlg.mul y z) +
          H.commHomAlg.mul (H.twist y) (H.commHomAlg.mul z x) +
          H.commHomAlg.mul (H.twist z) (H.commHomAlg.mul x y) = 0 :=
  ⟨fun h ↦ h.hom_jacobi, fun h ↦ ⟨H.isSkewSymmetric_commHomAlg, h⟩⟩

/-- A Hom-algebra `(A, μ, α)` is *Hom-associative* if `μ(μ(x, y), α(z)) = μ(α(x), μ(y, z))` for
all `x, y, z ∈ A`. -/
def IsHomAssociative (H : HomAlg R A) : Prop :=
  ∀ x y z : A, H.mul (H.mul x y) (H.twist z) = H.mul (H.twist x) (H.mul y z)

/-- Definitional unfolding of `HomAlg.IsHomAssociative`. -/
theorem isHomAssociative_def (H : HomAlg R A) :
    H.IsHomAssociative ↔
      ∀ x y z : A, H.mul (H.mul x y) (H.twist z) = H.mul (H.twist x) (H.mul y z) := Iff.rfl

/-- Hom-associativity is equivalent to the vanishing of the Hom-associator. -/
theorem isHomAssociative_iff_homAssociator_eq_zero (H : HomAlg R A) :
    H.IsHomAssociative ↔ ∀ x y z : A, H.homAssociator x y z = 0 := by
  simp only [IsHomAssociative, homAssociator_def, sub_eq_zero]

/-- Compatibility of Hom-associativity with `HomAlg.ofHomAlgebra`. -/
@[simp, grind =]
theorem isHomAssociative_ofHomAlgebra_iff (H : HomAlgebra R A) :
    (ofHomAlgebra H).IsHomAssociative ↔ H.IsHomAssociative :=
  ⟨fun h ↦ ⟨(isHomAssociative_iff_homAssociator_eq_zero _).mp h⟩,
    fun h ↦ (isHomAssociative_iff_homAssociator_eq_zero _).mpr h.homAssociator_eq_zero⟩

/-- For a subgroup `G` of the symmetric group on three elements `Equiv.Perm (Fin 3)`, a
Hom-algebra `H` is *`G`-Hom-associative* if for every triple `x : Fin 3 → A`,
`∑ σ ∈ G, sign(σ) • a_{α, μ}(x_{σ(0)}, x_{σ(1)}, x_{σ(2)}) = 0`. -/
def IsGHomAssociative (G : Subgroup (Equiv.Perm (Fin 3))) (H : HomAlg R A) : Prop :=
  ∀ x : Fin 3 → A,
    ∑ σ ∈ (G : Set (Equiv.Perm (Fin 3))).toFinite.toFinset,
      (Equiv.Perm.sign σ : ℤ) • H.homAssociator (x (σ 0)) (x (σ 1)) (x (σ 2)) = 0

/-- Definitional unfolding of `HomAlg.IsGHomAssociative`. -/
theorem isGHomAssociative_def (G : Subgroup (Equiv.Perm (Fin 3))) (H : HomAlg R A) :
    H.IsGHomAssociative G ↔
      ∀ x : Fin 3 → A,
        ∑ σ ∈ (G : Set (Equiv.Perm (Fin 3))).toFinite.toFinset,
          (Equiv.Perm.sign σ : ℤ) • H.homAssociator (x (σ 0)) (x (σ 1)) (x (σ 2)) = 0 :=
  Iff.rfl

/-- Equivalence between the Hom-associator formulation of `G`-Hom-associativity and the expanded
multiplication sum `∑ σ ∈ G, sign(σ) • (μ(μ(x_{σ(0)}, x_{σ(1)}), α(x_{σ(2)})) -
μ(α(x_{σ(0)}), μ(x_{σ(1)}, x_{σ(2)}))) = 0`. -/
theorem isGHomAssociative_iff_mul_sum (G : Subgroup (Equiv.Perm (Fin 3))) (H : HomAlg R A) :
    H.IsGHomAssociative G ↔
      ∀ x : Fin 3 → A,
        ∑ σ ∈ (G : Set (Equiv.Perm (Fin 3))).toFinite.toFinset,
          (Equiv.Perm.sign σ : ℤ) •
            (H.mul (H.mul (x (σ 0)) (x (σ 1))) (H.twist (x (σ 2))) -
              H.mul (H.twist (x (σ 0))) (H.mul (x (σ 1)) (x (σ 2)))) = 0 :=
  Iff.rfl

/-- Explicit enumeration of the six elements of `Equiv.Perm (Fin 3)`. -/
private theorem univ_perm_fin3_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  decide

/-- Exact algebraic identity expressing the full `S₃`-signed sum of the Hom-associator as the
negated Hom-Jacobiator of the commutator Hom-algebra `H.commHomAlg`. -/
theorem sum_perm_fin3_homAssociator (H : HomAlg R A) (x : Fin 3 → A) :
    (∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℤ) • H.homAssociator (x (σ 0)) (x (σ 1)) (x (σ 2))) =
    -(H.commHomAlg.mul (H.twist (x 0)) (H.commHomAlg.mul (x 1) (x 2)) +
      H.commHomAlg.mul (H.twist (x 1)) (H.commHomAlg.mul (x 2) (x 0)) +
      H.commHomAlg.mul (H.twist (x 2)) (H.commHomAlg.mul (x 0) (x 1))) := by
  rw [univ_perm_fin3_eq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs01 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) = -1 := by decide
  have hs12 : (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) : ℤ) = -1 := by decide
  have hs02 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) : ℤ) = -1 := by decide
  have hc1 :
      (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : ℤ) = 1 := by decide
  have hc2 :
      (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : ℤ) = 1 := by decide
  simp only [Equiv.Perm.sign_one, Units.val_one, hs01, hs12, hs02, hc1, hc2,
    one_zsmul, neg_one_zsmul]
  change H.homAssociator (x 0) (x 1) (x 2) +
      (-H.homAssociator (x 1) (x 0) (x 2) +
        (-H.homAssociator (x 0) (x 2) (x 1) +
          (-H.homAssociator (x 2) (x 1) (x 0) +
            (H.homAssociator (x 1) (x 2) (x 0) +
              H.homAssociator (x 2) (x 0) (x 1))))) = _
  simp only [homAssociator_def, commHomAlg_mul, map_sub]
  abel

/-- Equivalence between `(⊤ : Subgroup (Equiv.Perm (Fin 3)))`-Hom-associativity and the full
`S₃`-signed Hom-associator sum. -/
theorem isGHomAssociative_top_iff_sum_univ (H : HomAlg R A) :
    H.IsGHomAssociative ⊤ ↔
      ∀ x : Fin 3 → A,
        ∑ σ : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign σ : ℤ) • H.homAssociator (x (σ 0)) (x (σ 1)) (x (σ 2)) = 0 := by
  have htop :
      ((⊤ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))).toFinite.toFinset =
        Finset.univ := by
    ext σ
    simp
  simp only [IsGHomAssociative, htop]

/-- A Hom-algebra is Hom-Lie admissible if and only if it is `S₃`-Hom-associative (`G = ⊤`),
valid over any commutative ring `R`. -/
theorem isHomLieAdmissible_iff_isGHomAssociative_top (H : HomAlg R A) :
    H.IsHomLieAdmissible ↔ H.IsGHomAssociative ⊤ := by
  rw [isHomLieAdmissible_iff_hom_jacobi, isGHomAssociative_top_iff_sum_univ]
  constructor
  · intro h x
    rw [sum_perm_fin3_homAssociator, h (x 0) (x 1) (x 2), neg_zero]
  · intro h x y z
    have hx := h ![x, y, z]
    rw [sum_perm_fin3_homAssociator] at hx
    have hx' :
        -(H.commHomAlg.mul (H.twist x) (H.commHomAlg.mul y z) +
          H.commHomAlg.mul (H.twist y) (H.commHomAlg.mul z x) +
          H.commHomAlg.mul (H.twist z) (H.commHomAlg.mul x y)) = 0 := hx
    exact neg_eq_zero.mp hx'

/-- Left-coset decomposition bijection `(Perm (Fin 3) ⧸ G) × G ≃ Perm (Fin 3)` used to partition
the `S₃`-sum into `G`-cosets. -/
private noncomputable def permCosetEquiv (G : Subgroup (Equiv.Perm (Fin 3))) :
    (Equiv.Perm (Fin 3) ⧸ G) × G ≃ Equiv.Perm (Fin 3) where
  toFun p := Quotient.out p.1 * p.2.1
  invFun σ :=
    (QuotientGroup.mk σ,
      ⟨(Quotient.out (QuotientGroup.mk σ))⁻¹ * σ,
        QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq (QuotientGroup.mk σ)))⟩)
  left_inv := by
    rintro ⟨q, g, hg⟩
    have hq : QuotientGroup.mk (Quotient.out q * g) = q := by
      have hmk :
          (QuotientGroup.mk (Quotient.out q * g) : Equiv.Perm (Fin 3) ⧸ G) =
            QuotientGroup.mk (Quotient.out q) := by
        refine QuotientGroup.eq.mpr ?_
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact G.inv_mem hg
      exact hmk.trans (Quotient.out_eq q)
    ext
    · exact hq
    · simp [hq]
  right_inv σ := by simp

/-- Every `G`-Hom-associative Hom-algebra (for any subgroup `G` of `S₃`) is Hom-Lie admissible. -/
theorem IsGHomAssociative.isHomLieAdmissible {G : Subgroup (Equiv.Perm (Fin 3))} {H : HomAlg R A}
    (hG : H.IsGHomAssociative G) : H.IsHomLieAdmissible := by
  classical
  rw [isHomLieAdmissible_iff_isGHomAssociative_top, isGHomAssociative_top_iff_sum_univ]
  intro x
  rw [← (permCosetEquiv G).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  set τ : Equiv.Perm (Fin 3) := Quotient.out q
  have hfin :
      (G : Set (Equiv.Perm (Fin 3))).toFinite.toFinset =
        Finset.univ.map (Function.Embedding.subtype (· ∈ G)) := by
    ext σ
    simp
  have hcoset :
      (∑ g : G,
        (Equiv.Perm.sign (τ * g.1) : ℤ) •
          H.homAssociator (x ((τ * g.1) 0)) (x ((τ * g.1) 1)) (x ((τ * g.1) 2))) =
      (Equiv.Perm.sign τ : ℤ) •
        ∑ σ ∈ (G : Set (Equiv.Perm (Fin 3))).toFinite.toFinset,
          (Equiv.Perm.sign σ : ℤ) •
            H.homAssociator ((x ∘ τ) (σ 0)) ((x ∘ τ) (σ 1)) ((x ∘ τ) (σ 2)) := by
    rw [hfin, Finset.sum_map, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [Function.Embedding.coe_subtype, Equiv.Perm.sign_mul, Units.val_mul, mul_zsmul,
      Equiv.Perm.mul_apply, Function.comp_apply]
  change (∑ g : G,
      (Equiv.Perm.sign (τ * g.1) : ℤ) •
        H.homAssociator (x ((τ * g.1) 0)) (x ((τ * g.1) 1)) (x ((τ * g.1) 2))) = 0
  rw [hcoset, hG (x ∘ τ), smul_zero]

end GHomAssociative
end HomAlg

/-! ### 3. The Six Subgroups of $\mathcal{S}_3$ and Flexible / Anti-Flexible Hom-Algebras -/

/-- The trivial subgroup `G₁ = {id}` of `Equiv.Perm (Fin 3)`. -/
def permSubgroupG1 : Subgroup (Equiv.Perm (Fin 3)) := ⊥

/-- The transposition subgroup `G₂ = {id, (0 1)}` of `Equiv.Perm (Fin 3)`. -/
def permSubgroupG2 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap 0 1}

/-- The transposition subgroup `G₃ = {id, (1 2)}` of `Equiv.Perm (Fin 3)`. -/
def permSubgroupG3 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap 1 2}

/-- The transposition subgroup `G₄ = {id, (0 2)}` of `Equiv.Perm (Fin 3)`. -/
def permSubgroupG4 : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure {Equiv.swap 0 2}

/-- The alternating subgroup `G₅ = A₃` of `Equiv.Perm (Fin 3)`. -/
def permSubgroupG5 : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)

/-- The full symmetric group `G₆ = S₃` as a subgroup of `Equiv.Perm (Fin 3)`. -/
def permSubgroupG6 : Subgroup (Equiv.Perm (Fin 3)) := ⊤

/-- Characterization of membership in `Subgroup.closure {τ}` for an involution `τ`. -/
private theorem mem_closure_involution {τ : Equiv.Perm (Fin 3)} (hτ : τ * τ = 1)
    (σ : Equiv.Perm (Fin 3)) :
    σ ∈ Subgroup.closure ({τ} : Set (Equiv.Perm (Fin 3))) ↔ σ = 1 ∨ σ = τ := by
  have hinv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right hτ
  constructor
  · intro h
    refine Subgroup.closure_induction (fun x hx ↦ Or.inr (Set.mem_singleton_iff.mp hx))
      (Or.inl rfl) ?_ ?_ h
    · rintro x y _ _ (rfl | hx) (rfl | hy)
      · exact Or.inl (mul_one 1)
      · exact Or.inr (by rw [hy, one_mul])
      · exact Or.inr (by rw [hx, mul_one])
      · exact Or.inl (by rw [hx, hy, hτ])
    · rintro x _ (rfl | hx)
      · exact Or.inl inv_one
      · exact Or.inr (by rw [hx, hinv])
  · rintro (rfl | hσ)
    · exact Subgroup.one_mem _
    · rw [hσ]
      exact Subgroup.subset_closure (Set.mem_singleton τ)

namespace HomAlg

section SubgroupsAndFlexibility

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]

/-- Helper turning `a - b = c - d` into `c - a = d - b` in any additive commutative group. -/
private theorem sub_eq_sub_iff_flip (a b c d : A) : a - b = c - d ↔ c - a = d - b := by
  constructor <;> intro h <;>
    exact sub_eq_zero.mp (by rw [← sub_eq_zero] at h; convert neg_eq_zero.mpr h using 1; abel)

/-- Helper turning `a - b = c - d` into `a - c = b - d` in any additive commutative group. -/
private theorem sub_eq_sub_iff_swap (a b c d : A) : a - b = c - d ↔ a - c = b - d := by
  constructor <;> intro h <;>
    exact sub_eq_zero.mp (by rw [← sub_eq_zero] at h; convert h using 1; abel)

/-- A Hom-algebra `(A, μ, α)` is *Hom-left-symmetric* (or *Hom-Vinberg*) if
`μ(α(x), μ(y, z)) - μ(α(y), μ(x, z)) = μ(μ(x, y), α(z)) - μ(μ(y, x), α(z))` for all `x, y, z`. -/
def IsHomLeftSymmetric (H : HomAlg R A) : Prop :=
  ∀ x y z : A,
    H.mul (H.twist x) (H.mul y z) - H.mul (H.twist y) (H.mul x z) =
      H.mul (H.mul x y) (H.twist z) - H.mul (H.mul y x) (H.twist z)

/-- Definitional unfolding of `HomAlg.IsHomLeftSymmetric`. -/
theorem isHomLeftSymmetric_def (H : HomAlg R A) :
    H.IsHomLeftSymmetric ↔
      ∀ x y z : A,
        H.mul (H.twist x) (H.mul y z) - H.mul (H.twist y) (H.mul x z) =
          H.mul (H.mul x y) (H.twist z) - H.mul (H.mul y x) (H.twist z) := Iff.rfl

/-- Hom-associator characterization of Hom-left-symmetric algebras:
`a_{α, μ}(x, y, z) = a_{α, μ}(y, x, z)`. -/
theorem isHomLeftSymmetric_iff_homAssociator (H : HomAlg R A) :
    H.IsHomLeftSymmetric ↔ ∀ x y z : A, H.homAssociator x y z = H.homAssociator y x z :=
  forall₃_congr fun _ _ _ ↦ sub_eq_sub_iff_flip _ _ _ _

/-- A Hom-algebra `(A, μ, α)` is *Hom-right-symmetric* (or *Hom-pre-Lie*) if
`μ(α(x), μ(y, z)) - μ(α(x), μ(z, y)) = μ(μ(x, y), α(z)) - μ(μ(x, z), α(y))` for all `x, y, z`. -/
def IsHomRightSymmetric (H : HomAlg R A) : Prop :=
  ∀ x y z : A,
    H.mul (H.twist x) (H.mul y z) - H.mul (H.twist x) (H.mul z y) =
      H.mul (H.mul x y) (H.twist z) - H.mul (H.mul x z) (H.twist y)

/-- Definitional unfolding of `HomAlg.IsHomRightSymmetric`. -/
theorem isHomRightSymmetric_def (H : HomAlg R A) :
    H.IsHomRightSymmetric ↔
      ∀ x y z : A,
        H.mul (H.twist x) (H.mul y z) - H.mul (H.twist x) (H.mul z y) =
          H.mul (H.mul x y) (H.twist z) - H.mul (H.mul x z) (H.twist y) := Iff.rfl

/-- Hom-associator characterization of Hom-right-symmetric algebras:
`a_{α, μ}(x, y, z) = a_{α, μ}(x, z, y)`. -/
theorem isHomRightSymmetric_iff_homAssociator (H : HomAlg R A) :
    H.IsHomRightSymmetric ↔ ∀ x y z : A, H.homAssociator x y z = H.homAssociator x z y :=
  forall₃_congr fun _ _ _ ↦ sub_eq_sub_iff_flip _ _ _ _

/-- The opposite Hom-algebra `H.opp` is Hom-right-symmetric if and only if `H` is
Hom-left-symmetric. -/
theorem isHomRightSymmetric_opp_iff (H : HomAlg R A) :
    H.opp.IsHomRightSymmetric ↔ H.IsHomLeftSymmetric := by
  rw [isHomRightSymmetric_iff_homAssociator, isHomLeftSymmetric_iff_homAssociator]
  simp only [opp_homAssociator, neg_inj]
  exact ⟨fun h x y z ↦ h z y x, fun h x y z ↦ h z y x⟩

/-- A Hom-algebra `(A, μ, α)` is *Hom-anti-flexible* (or *Hom-center-symmetric*) if
`μ(μ(x, y), α(z)) - μ(μ(z, y), α(x)) = μ(α(x), μ(y, z)) - μ(α(z), μ(y, x))` for all `x, y, z`. -/
def IsHomAntiFlexible (H : HomAlg R A) : Prop :=
  ∀ x y z : A,
    H.mul (H.mul x y) (H.twist z) - H.mul (H.mul z y) (H.twist x) =
      H.mul (H.twist x) (H.mul y z) - H.mul (H.twist z) (H.mul y x)

/-- Definitional unfolding of `HomAlg.IsHomAntiFlexible`. -/
theorem isHomAntiFlexible_def (H : HomAlg R A) :
    H.IsHomAntiFlexible ↔
      ∀ x y z : A,
        H.mul (H.mul x y) (H.twist z) - H.mul (H.mul z y) (H.twist x) =
          H.mul (H.twist x) (H.mul y z) - H.mul (H.twist z) (H.mul y x) := Iff.rfl

/-- Hom-anti-flexibility is equivalent to outer symmetry of the Hom-associator:
`a_{α, μ}(x, y, z) = a_{α, μ}(z, y, x)`. -/
theorem isHomAntiFlexible_iff_homAssociator_symm (H : HomAlg R A) :
    H.IsHomAntiFlexible ↔ ∀ x y z : A, H.homAssociator x y z = H.homAssociator z y x :=
  forall₃_congr fun _ _ _ ↦ sub_eq_sub_iff_swap _ _ _ _

/-- Symmetric difference form of the Hom-anti-flexible identity:
`μ(α(x), μ(y, z)) - μ(α(z), μ(y, x)) = μ(μ(x, y), α(z)) - μ(μ(z, y), α(x))`. -/
theorem isHomAntiFlexible_iff_table (H : HomAlg R A) :
    H.IsHomAntiFlexible ↔
      ∀ x y z : A,
        H.mul (H.twist x) (H.mul y z) - H.mul (H.twist z) (H.mul y x) =
          H.mul (H.mul x y) (H.twist z) - H.mul (H.mul z y) (H.twist x) :=
  forall₃_congr fun _ _ _ ↦ eq_comm

/-- A Hom-algebra `(A, μ, α)` is *`A₃`-Hom-associative* if
`μ(α(x), μ(y, z)) + μ(α(y), μ(z, x)) + μ(α(z), μ(x, y)) =
 μ(μ(x, y), α(z)) + μ(μ(y, z), α(x)) + μ(μ(z, x), α(y))` for all `x, y, z`. -/
def IsA3HomAssociative (H : HomAlg R A) : Prop :=
  ∀ x y z : A,
    H.mul (H.twist x) (H.mul y z) + H.mul (H.twist y) (H.mul z x) +
      H.mul (H.twist z) (H.mul x y) =
    H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y z) (H.twist x) +
      H.mul (H.mul z x) (H.twist y)

/-- Definitional unfolding of `HomAlg.IsA3HomAssociative`. -/
theorem isA3HomAssociative_def (H : HomAlg R A) :
    H.IsA3HomAssociative ↔
      ∀ x y z : A,
        H.mul (H.twist x) (H.mul y z) + H.mul (H.twist y) (H.mul z x) +
          H.mul (H.twist z) (H.mul x y) =
        H.mul (H.mul x y) (H.twist z) + H.mul (H.mul y z) (H.twist x) +
          H.mul (H.mul z x) (H.twist y) := Iff.rfl

/-- Hom-associator characterization of `A₃`-Hom-associativity: cyclic sum of the Hom-associator
vanishes. -/
theorem isA3HomAssociative_iff_homAssociator (H : HomAlg R A) :
    H.IsA3HomAssociative ↔
      ∀ x y z : A,
        H.homAssociator x y z + H.homAssociator y z x + H.homAssociator z x y = 0 := by
  refine forall₃_congr fun x y z ↦ ?_
  simp only [homAssociator_def]
  constructor
  · intro h
    have h' := sub_eq_zero.mpr h
    convert neg_eq_zero.mpr h' using 1
    abel
  · intro h
    refine sub_eq_zero.mp ?_
    convert neg_eq_zero.mpr h using 1
    abel

/-- `G₁`-Hom-associativity (`G₁ = {id}`) is equivalent to Hom-associativity. -/
theorem isGHomAssociative_G1_iff (H : HomAlg R A) :
    H.IsGHomAssociative permSubgroupG1 ↔ H.IsHomAssociative := by
  have hfin : (permSubgroupG1 : Set (Equiv.Perm (Fin 3))).toFinite.toFinset = {1} := by
    ext σ
    simp [permSubgroupG1]
  rw [IsGHomAssociative, isHomAssociative_iff_homAssociator_eq_zero]
  simp only [hfin, Finset.sum_singleton, Equiv.Perm.sign_one, Units.val_one, one_zsmul,
    Equiv.Perm.coe_one, id_eq]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h x ↦ h (x 0) (x 1) (x 2)⟩

/-- Characterization of `(Subgroup.closure {τ})`-Hom-associativity for an odd involution `τ`. -/
private theorem isGHomAssociative_closure_odd_involution (H : HomAlg R A)
    {τ : Equiv.Perm (Fin 3)} (hne : (1 : Equiv.Perm (Fin 3)) ∉ ({τ} : Finset _))
    (hτ : τ * τ = 1) (hs : (Equiv.Perm.sign τ : ℤ) = -1) :
    H.IsGHomAssociative (Subgroup.closure {τ}) ↔
      ∀ x : Fin 3 → A, H.homAssociator (x 0) (x 1) (x 2) =
        H.homAssociator (x (τ 0)) (x (τ 1)) (x (τ 2)) := by
  have hfin : (Subgroup.closure ({τ} : Set _) : Set _).toFinite.toFinset = {1, τ} := by
    ext σ
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_closure_involution hτ,
      Finset.mem_insert, Finset.mem_singleton]
  rw [IsGHomAssociative]
  refine forall_congr' fun x ↦ ?_
  rw [hfin, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [Equiv.Perm.sign_one, Units.val_one, hs, one_zsmul, neg_one_zsmul,
    Equiv.Perm.coe_one, id_eq, ← sub_eq_add_neg, sub_eq_zero]

/-- `G₂`-Hom-associativity (`G₂ = {id, (0 1)}`) is equivalent to `IsHomLeftSymmetric`. -/
theorem isGHomAssociative_G2_iff (H : HomAlg R A) :
    H.IsGHomAssociative permSubgroupG2 ↔ H.IsHomLeftSymmetric := by
  rw [permSubgroupG2, isGHomAssociative_closure_odd_involution H (by decide) (by decide)
    (by decide), isHomLeftSymmetric_iff_homAssociator]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h x ↦ h (x 0) (x 1) (x 2)⟩

/-- `G₃`-Hom-associativity (`G₃ = {id, (1 2)}`) is equivalent to `IsHomRightSymmetric`. -/
theorem isGHomAssociative_G3_iff (H : HomAlg R A) :
    H.IsGHomAssociative permSubgroupG3 ↔ H.IsHomRightSymmetric := by
  rw [permSubgroupG3, isGHomAssociative_closure_odd_involution H (by decide) (by decide)
    (by decide), isHomRightSymmetric_iff_homAssociator]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h x ↦ h (x 0) (x 1) (x 2)⟩

/-- `G₄`-Hom-associativity (`G₄ = {id, (0 2)}`) is equivalent to `IsHomAntiFlexible`. -/
theorem isGHomAssociative_G4_iff (H : HomAlg R A) :
    H.IsGHomAssociative permSubgroupG4 ↔ H.IsHomAntiFlexible := by
  rw [permSubgroupG4, isGHomAssociative_closure_odd_involution H (by decide) (by decide)
    (by decide), isHomAntiFlexible_iff_homAssociator_symm]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h x ↦ h (x 0) (x 1) (x 2)⟩

/-- `G₅`-Hom-associativity (`G₅ = A₃`) is equivalent to `IsA3HomAssociative`. -/
theorem isGHomAssociative_G5_iff (H : HomAlg R A) :
    H.IsGHomAssociative permSubgroupG5 ↔ H.IsA3HomAssociative := by
  have hfin :
      (permSubgroupG5 : Set (Equiv.Perm (Fin 3))).toFinite.toFinset =
        {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    ext σ
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, permSubgroupG5,
      Equiv.Perm.mem_alternatingGroup, Finset.mem_insert, Finset.mem_singleton]
    revert σ
    decide
  have hc1 :
      (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) : ℤ) = 1 := by decide
  have hc2 :
      (Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) : ℤ) = 1 := by decide
  rw [IsGHomAssociative, isA3HomAssociative_iff_homAssociator]
  constructor
  · intro h x y z
    have hx := h ![x, y, z]
    rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hx
    simp only [Equiv.Perm.sign_one, Units.val_one, hc1, hc2, one_zsmul] at hx
    change H.homAssociator x y z +
        (H.homAssociator y z x + H.homAssociator z x y) = 0 at hx
    rwa [← add_assoc] at hx
  · intro h x
    rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [Equiv.Perm.sign_one, Units.val_one, hc1, hc2, one_zsmul]
    change H.homAssociator (x 0) (x 1) (x 2) +
        (H.homAssociator (x 1) (x 2) (x 0) + H.homAssociator (x 2) (x 0) (x 1)) = 0
    rw [← add_assoc]
    exact h (x 0) (x 1) (x 2)

/-- `G₆`-Hom-associativity (`G₆ = S₃`) is equivalent to `IsHomLieAdmissible`. -/
theorem isGHomAssociative_G6_iff (H : HomAlg R A) :
    H.IsGHomAssociative permSubgroupG6 ↔ H.IsHomLieAdmissible :=
  (isHomLieAdmissible_iff_isGHomAssociative_top H).symm

/-- Over a commutative ring in which `2` is invertible, a skew-symmetric Hom-algebra is
`G₅`-Hom-associative (`A₃`-Hom-associative) if and only if it is a Hom-Lie algebra. -/
theorem isGHomAssociative_G5_iff_isHomLie [Invertible (2 : R)] (H : HomAlg R A)
    (hskew : H.IsSkewSymmetric) :
    H.IsGHomAssociative permSubgroupG5 ↔ H.IsHomLie := by
  rw [isGHomAssociative_G5_iff]
  constructor
  · intro h
    refine ⟨hskew, fun x y z ↦ ?_⟩
    set s := H.mul (H.twist x) (H.mul y z) + H.mul (H.twist y) (H.mul z x) +
      H.mul (H.twist z) (H.mul x y)
    have hEq := h x y z
    rw [hskew (H.mul x y) (H.twist z), hskew (H.mul y z) (H.twist x),
      hskew (H.mul z x) (H.twist y)] at hEq
    have h2 : (2 : R) • s = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (by convert hEq using 1; dsimp only [s]; abel)
    simpa only [invOf_smul_smul, smul_zero] using congrArg (fun v : A ↦ (⅟(2 : R)) • v) h2
  · intro h x y z
    rw [hskew (H.mul x y) (H.twist z), hskew (H.mul y z) (H.twist x),
      hskew (H.mul z x) (H.twist y)]
    have hj := h.hom_jacobi x y z
    rw [hj]
    symm
    convert neg_zero (G := A) using 1
    rw [← hj]
    abel

/-- A Hom-algebra `(A, μ, α)` is *Hom-flexible* if `μ(μ(x, y), α(x)) = μ(α(x), μ(y, x))` for all
`x, y ∈ A`. -/
def IsHomFlexible (H : HomAlg R A) : Prop :=
  ∀ x y : A, H.mul (H.mul x y) (H.twist x) = H.mul (H.twist x) (H.mul y x)

/-- Definitional unfolding of `HomAlg.IsHomFlexible`. -/
theorem isHomFlexible_def (H : HomAlg R A) :
    H.IsHomFlexible ↔
      ∀ x y : A, H.mul (H.mul x y) (H.twist x) = H.mul (H.twist x) (H.mul y x) := Iff.rfl

/-- Hom-flexibility is equivalent to `a_{α, μ}(x, y, x) = 0` for all `x, y ∈ A`. -/
theorem isHomFlexible_iff_homAssociator_eq_zero (H : HomAlg R A) :
    H.IsHomFlexible ↔ ∀ x y : A, H.homAssociator x y x = 0 := by
  simp only [IsHomFlexible, homAssociator_def, sub_eq_zero]

/-- In any Hom-flexible Hom-algebra over an arbitrary commutative ring `R`, the Hom-associator is
skew-symmetric in its outer arguments: `a_{α, μ}(x, y, z) = -a_{α, μ}(z, y, x)`. -/
theorem IsHomFlexible.homAssociator_skew {H : HomAlg R A} (h : H.IsHomFlexible)
    (x y z : A) : H.homAssociator x y z = -H.homAssociator z y x := by
  have hz := (isHomFlexible_iff_homAssociator_eq_zero H).mp h
  have hsub := H.homAssociator_sub_self x y z
  rw [hz (z - x) y, hz z y, hz x y] at hsub
  exact eq_neg_iff_add_eq_zero.mpr
    (neg_eq_zero.mp (by convert hsub.symm using 1; abel))

/-- Expanded multiplication form of outer skew-symmetry of the Hom-associator:
`μ(μ(x, y), α(z)) - μ(α(x), μ(y, z)) = μ(α(z), μ(y, x)) - μ(μ(z, y), α(x))`. -/
theorem homAssociator_skew_iff_mul (H : HomAlg R A) (x y z : A) :
    H.homAssociator x y z = -H.homAssociator z y x ↔
      H.mul (H.mul x y) (H.twist z) - H.mul (H.twist x) (H.mul y z) =
        H.mul (H.twist z) (H.mul y x) - H.mul (H.mul z y) (H.twist x) := by
  simp only [homAssociator_def, neg_sub]

/-- Over a commutative ring in which `2` is invertible, a Hom-algebra is Hom-flexible if and only
if its Hom-associator satisfies `a_{α, μ}(x, y, z) = -a_{α, μ}(z, y, x)` for all `x, y, z`. -/
theorem isHomFlexible_iff_homAssociator_skew [Invertible (2 : R)] (H : HomAlg R A) :
    H.IsHomFlexible ↔ ∀ x y z : A, H.homAssociator x y z = -H.homAssociator z y x := by
  refine ⟨fun h ↦ h.homAssociator_skew, fun h ↦ ?_⟩
  rw [isHomFlexible_iff_homAssociator_eq_zero]
  intro x y
  have h2 : (2 : R) • H.homAssociator x y x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h x y x)
  simpa only [invOf_smul_smul, smul_zero] using congrArg (fun v : A ↦ (⅟(2 : R)) • v) h2

end SubgroupsAndFlexibility

/-! ### 4. Nearly Hom-Associative Algebras, Bimodules, and Split Extensions -/

section NearlyHomAssociative

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-- A Hom-algebra `(A, ∗, α)` is *nearly Hom-associative* if
`α(x) ∗ (y ∗ z) = (z ∗ x) ∗ α(y)` for all `x, y, z ∈ A`. -/
class IsNearlyHomAssociative (H : HomAlg R A) : Prop where
  /-- Defining identity `α(x) ∗ (y ∗ z) = (z ∗ x) ∗ α(y)`. -/
  nearly_hom_assoc : ∀ x y z : A, H.mul (H.twist x) (H.mul y z) = H.mul (H.mul z x) (H.twist y)

/-- Equivalence characterization of `HomAlg.IsNearlyHomAssociative`. -/
theorem isNearlyHomAssociative_iff (H : HomAlg R A) :
    H.IsNearlyHomAssociative ↔
      ∀ x y z : A, H.mul (H.twist x) (H.mul y z) = H.mul (H.mul z x) (H.twist y) :=
  ⟨fun h ↦ h.nearly_hom_assoc, fun h ↦ ⟨h⟩⟩

/-- Any Hom-algebra with zero multiplication `(A, 0, φ)` is nearly Hom-associative. -/
def zeroMul (φ : Module.End R A) : HomAlg R A := ⟨0, φ⟩

/-- Multiplication on `HomAlg.zeroMul` vanishes. -/
@[simp, grind =]
theorem zeroMul_mul (φ : Module.End R A) (x y : A) : (zeroMul φ).mul x y = 0 := rfl

/-- Twisting map on `HomAlg.zeroMul`. -/
@[simp, grind =]
theorem zeroMul_twist (φ : Module.End R A) (x : A) : (zeroMul φ).twist x = φ x := rfl

/-- `HomAlg.zeroMul φ` is nearly Hom-associative for any endomorphism `φ`. -/
instance instIsNearlyHomAssociativeZeroMul (φ : Module.End R A) :
    (zeroMul φ).IsNearlyHomAssociative := ⟨fun _ _ _ ↦ by simp⟩

/-- `HomAlg.zero R A` is nearly Hom-associative. -/
instance instIsNearlyHomAssociativeZero : (zero R A).IsNearlyHomAssociative := ⟨fun _ _ _ ↦ rfl⟩

/-- Every nearly Hom-associative algebra over a commutative ring is Hom-Lie admissible. -/
theorem IsNearlyHomAssociative.isHomLieAdmissible {H : HomAlg R A} [h : H.IsNearlyHomAssociative] :
    H.IsHomLieAdmissible := by
  rw [isHomLieAdmissible_iff_hom_jacobi]
  intro x y z
  simp only [commHomAlg_mul, map_sub, h.nearly_hom_assoc]
  abel

/-- Every commutative nearly Hom-associative algebra is Hom-anti-flexible. -/
theorem IsNearlyHomAssociative.isHomAntiFlexible_of_comm {H : HomAlg R A}
    [h : H.IsNearlyHomAssociative] (hcomm : H.IsCommutative) : H.IsHomAntiFlexible := by
  rw [isHomAntiFlexible_iff_homAssociator_symm]
  intro x y z
  simp only [homAssociator_def]
  calc
    H.mul (H.mul x y) (H.twist z) - H.mul (H.twist x) (H.mul y z)
      = H.mul (H.twist y) (H.mul z x) - H.mul (H.mul z x) (H.twist y) := by
          rw [← h.nearly_hom_assoc y z x, h.nearly_hom_assoc x y z]
    _ = H.mul (H.twist y) (H.mul x z) - H.mul (H.mul x z) (H.twist y) := by rw [hcomm z x]
    _ = H.mul (H.mul z y) (H.twist x) - H.mul (H.twist z) (H.mul y x) := by
          rw [h.nearly_hom_assoc y x z, ← h.nearly_hom_assoc z y x]

/-- Unbundled predicate stating that `(l, r, V, φ)` is a *bimodule* of a Hom-algebra `H`,
satisfying twist compatibility `φ ∘ l(x) = l(α(x)) ∘ φ`, `φ ∘ r(x) = r(α(x)) ∘ φ` and the three
nearly Hom-associative action identities `l(α(x)) ∘ l(y) = r(α(y)) ∘ r(x)`,
`l(α(x)) ∘ r(y) = l(y ∗ x) ∘ φ`, and `r(α(x)) ∘ l(y) = r(x ∗ y) ∘ φ`. -/
structure IsNearlyHomBimodule (H : HomAlg R A) (l r : A →ₗ[R] Module.End R V)
    (φ : Module.End R V) : Prop where
  /-- Left twist compatibility `φ ∘ l(x) = l(α(x)) ∘ φ`. -/
  twist_left : ∀ x : A, φ.comp (l x) = (l (H.twist x)).comp φ
  /-- Right twist compatibility `φ ∘ r(x) = r(α(x)) ∘ φ`. -/
  twist_right : ∀ x : A, φ.comp (r x) = (r (H.twist x)).comp φ
  /-- Mixed left-left / right-right identity `l(α(x)) ∘ l(y) = r(α(y)) ∘ r(x)`. -/
  left_left : ∀ x y : A, (l (H.twist x)).comp (l y) = (r (H.twist y)).comp (r x)
  /-- Mixed left-right identity `l(α(x)) ∘ r(y) = l(y ∗ x) ∘ φ`. -/
  left_right : ∀ x y : A, (l (H.twist x)).comp (r y) = (l (H.mul y x)).comp φ
  /-- Mixed right-left identity `r(α(x)) ∘ l(y) = r(x ∗ y) ∘ φ`. -/
  right_left : ∀ x y : A, (r (H.twist x)).comp (l y) = (r (H.mul x y)).comp φ

/-- Pointwise evaluation of `IsNearlyHomBimodule.twist_left`. -/
theorem IsNearlyHomBimodule.twist_left_apply {H : HomAlg R A} {l r : A →ₗ[R] Module.End R V}
    {φ : Module.End R V} (h : H.IsNearlyHomBimodule l r φ) (x : A) (v : V) :
    φ (l x v) = l (H.twist x) (φ v) := LinearMap.congr_fun (h.twist_left x) v

/-- Pointwise evaluation of `IsNearlyHomBimodule.twist_right`. -/
theorem IsNearlyHomBimodule.twist_right_apply {H : HomAlg R A} {l r : A →ₗ[R] Module.End R V}
    {φ : Module.End R V} (h : H.IsNearlyHomBimodule l r φ) (x : A) (v : V) :
    φ (r x v) = r (H.twist x) (φ v) := LinearMap.congr_fun (h.twist_right x) v

/-- Pointwise evaluation of `IsNearlyHomBimodule.left_left`. -/
theorem IsNearlyHomBimodule.left_left_apply {H : HomAlg R A} {l r : A →ₗ[R] Module.End R V}
    {φ : Module.End R V} (h : H.IsNearlyHomBimodule l r φ) (x y : A) (v : V) :
    l (H.twist x) (l y v) = r (H.twist y) (r x v) := LinearMap.congr_fun (h.left_left x y) v

/-- Pointwise evaluation of `IsNearlyHomBimodule.left_right`. -/
theorem IsNearlyHomBimodule.left_right_apply {H : HomAlg R A} {l r : A →ₗ[R] Module.End R V}
    {φ : Module.End R V} (h : H.IsNearlyHomBimodule l r φ) (x y : A) (v : V) :
    l (H.twist x) (r y v) = l (H.mul y x) (φ v) := LinearMap.congr_fun (h.left_right x y) v

/-- Pointwise evaluation of `IsNearlyHomBimodule.right_left`. -/
theorem IsNearlyHomBimodule.right_left_apply {H : HomAlg R A} {l r : A →ₗ[R] Module.End R V}
    {φ : Module.End R V} (h : H.IsNearlyHomBimodule l r φ) (x y : A) (v : V) :
    r (H.twist x) (l y v) = r (H.mul x y) (φ v) := LinearMap.congr_fun (h.right_left x y) v

/-- Every multiplicative nearly Hom-associative algebra is a bimodule over itself via left and
right multiplication `(H.mul, H.mul.flip, H.twist)`. -/
theorem IsNearlyHomAssociative.isNearlyHomBimodule_regular {H : HomAlg R A}
    [h : H.IsNearlyHomAssociative] (hmul : H.IsMultiplicative) :
    H.IsNearlyHomBimodule H.mul H.mul.flip H.twist :=
  ⟨fun x ↦ LinearMap.ext fun v ↦ hmul x v, fun x ↦ LinearMap.ext fun v ↦ hmul v x,
   fun x y ↦ LinearMap.ext fun v ↦ h.nearly_hom_assoc x y v,
   fun x y ↦ LinearMap.ext fun v ↦ h.nearly_hom_assoc x v y,
   fun x y ↦ LinearMap.ext fun v ↦ (h.nearly_hom_assoc v x y).symm⟩

/-- The split-extension (semidirect-sum) Hom-algebra on `A × V` attached to linear maps
`l, r : A →ₗ[R] End_R(V)` and `φ : End_R(V)`, with twist `(x, u) ↦ (α(x), φ(u))` and product
`(x, u) ⋆ (y, v) = (x ∗ y, l(x)v + r(y)u)`. -/
def semidirectHomAlg (H : HomAlg R A) (l r : A →ₗ[R] Module.End R V) (φ : Module.End R V) :
    HomAlg R (A × V) where
  mul :=
    { toFun p :=
        { toFun q := (H.mul p.1 q.1, l p.1 q.2 + r q.1 p.2)
          map_add' _ _ := by ext <;> simp [add_assoc, add_left_comm]
          map_smul' _ _ := by ext <;> simp [smul_add] }
      map_add' _ _ := by ext <;> simp [add_left_comm, add_comm]
      map_smul' _ _ := by ext <;> simp [smul_add] }
  twist := { toFun p := (H.twist p.1, φ p.2), map_add' _ _ := by ext <;> simp,
             map_smul' _ _ := by ext <;> simp }

/-- Product formula in `HomAlg.semidirectHomAlg`. -/
@[simp, grind =]
theorem semidirectHomAlg_mul (H : HomAlg R A) (l r : A →ₗ[R] Module.End R V) (φ : Module.End R V)
    (p q : A × V) :
    (H.semidirectHomAlg l r φ).mul p q = (H.mul p.1 q.1, l p.1 q.2 + r q.1 p.2) := rfl

/-- Twist formula in `HomAlg.semidirectHomAlg`. -/
@[simp, grind =]
theorem semidirectHomAlg_twist (H : HomAlg R A) (l r : A →ₗ[R] Module.End R V)
    (φ : Module.End R V) (p : A × V) :
    (H.semidirectHomAlg l r φ).twist p = (H.twist p.1, φ p.2) := rfl

/-- Exact characterization of when the split extension `H.semidirectHomAlg l r φ` is nearly
Hom-associative: it holds if and only if `H` is nearly Hom-associative and `(l, r, φ)` satisfies
the three action identities `left_left`, `left_right`, and `right_left`. -/
theorem isNearlyHomAssociative_semidirect_iff (H : HomAlg R A) (l r : A →ₗ[R] Module.End R V)
    (φ : Module.End R V) :
    (H.semidirectHomAlg l r φ).IsNearlyHomAssociative ↔
      H.IsNearlyHomAssociative ∧
        (∀ x y : A, (l (H.twist x)).comp (l y) = (r (H.twist y)).comp (r x)) ∧
        (∀ x y : A, (l (H.twist x)).comp (r y) = (l (H.mul y x)).comp φ) ∧
        (∀ x y : A, (r (H.twist x)).comp (l y) = (r (H.mul x y)).comp φ) := by
  rw [isNearlyHomAssociative_iff, isNearlyHomAssociative_iff]
  constructor
  · intro h
    refine ⟨fun x y z ↦ congrArg Prod.fst (h (x, 0) (y, 0) (z, 0)),
      fun x y ↦ LinearMap.ext fun w ↦ by simpa using congrArg Prod.snd (h (x, 0) (y, 0) (0, w)),
      fun x y ↦ LinearMap.ext fun v ↦ by simpa using congrArg Prod.snd (h (x, 0) (0, v) (y, 0)),
      fun x y ↦ LinearMap.ext fun u ↦
        by simpa using (congrArg Prod.snd (h (0, u) (x, 0) (y, 0))).symm⟩
  · rintro ⟨hH, hll, hlr, hrl⟩ ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩
    ext
    · exact hH x y z
    · simp only [semidirectHomAlg_mul, semidirectHomAlg_twist, map_add]
      have e1 := LinearMap.congr_fun (hll x y) w
      have e2 := LinearMap.congr_fun (hlr x z) v
      have e3 := LinearMap.congr_fun (hrl y z) u
      simp only [LinearMap.comp_apply] at e1 e2 e3
      rw [e1, e2, ← e3]
      abel

/-- Forward direction of the split-extension criterion: if `H` is nearly Hom-associative and
`(l, r, V, φ)` is a bimodule of `H`, then `H.semidirectHomAlg l r φ` is nearly Hom-associative. -/
theorem IsNearlyHomBimodule.isNearlyHomAssociative_semidirect {H : HomAlg R A}
    [hH : H.IsNearlyHomAssociative] {l r : A →ₗ[R] Module.End R V} {φ : Module.End R V}
    (hb : H.IsNearlyHomBimodule l r φ) :
    (H.semidirectHomAlg l r φ).IsNearlyHomAssociative :=
  (isNearlyHomAssociative_semidirect_iff H l r φ).mpr
    ⟨hH, hb.left_left, hb.left_right, hb.right_left⟩

/-- Repaired biconditional for split extensions of a nearly Hom-associative algebra `H`:
`(l, r, V, φ)` is a bimodule of `H` if and only if `H.semidirectHomAlg l r φ` is nearly
Hom-associative and `φ` intertwines `l` and `r` with `H.twist`. -/
theorem isNearlyHomBimodule_iff_semidirect (H : HomAlg R A) [hH : H.IsNearlyHomAssociative]
    (l r : A →ₗ[R] Module.End R V) (φ : Module.End R V) :
    H.IsNearlyHomBimodule l r φ ↔
      (H.semidirectHomAlg l r φ).IsNearlyHomAssociative ∧
        (∀ x : A, φ.comp (l x) = (l (H.twist x)).comp φ) ∧
        (∀ x : A, φ.comp (r x) = (r (H.twist x)).comp φ) := by
  rw [isNearlyHomAssociative_semidirect_iff]
  exact ⟨fun hb ↦ ⟨⟨hH, hb.left_left, hb.left_right, hb.right_left⟩, hb.twist_left, hb.twist_right⟩,
    fun ⟨⟨_, hll, hlr, hrl⟩, htl, htr⟩ ↦ ⟨htl, htr, hll, hlr, hrl⟩⟩

end NearlyHomAssociative

/-! ### 5. Hom-Lie Representations and Matched Pairs -/

section MatchedPairs

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]

/-- A *representation* of a Hom-Lie algebra `(G, [·, ·]_G, α_G)` on an `R`-module `B` with respect
to `ψ : End_R(B)` is a linear map `ρ : A →ₗ[R] End_R(B)` satisfying `ρ(α_G(x)) ∘ ψ = ψ ∘ ρ(x)`
and `ρ([x, y]_G) ∘ ψ = ρ(α_G(x)) ∘ ρ(y) - ρ(α_G(y)) ∘ ρ(x)`. -/
structure IsHomLieRep (G : HomAlg R A) (ψ : Module.End R B) (ρ : A →ₗ[R] Module.End R B) :
    Prop where
  /-- Twist compatibility `ρ(α(x)) ∘ ψ = ψ ∘ ρ(x)`. -/
  twist_comm : ∀ x : A, (ρ (G.twist x)).comp ψ = ψ.comp (ρ x)
  /-- Bracket representation identity `ρ([x, y]) ∘ ψ = ρ(α(x)) ∘ ρ(y) - ρ(α(y)) ∘ ρ(x)`. -/
  map_bracket : ∀ x y : A,
    (ρ (G.mul x y)).comp ψ = (ρ (G.twist x)).comp (ρ y) - (ρ (G.twist y)).comp (ρ x)

/-- Every bimodule `(l, r, B, φ)` of a Hom-algebra `H` induces a representation `l - r` of the
commutator Hom-algebra `H.commHomAlg` with respect to `φ` (valid for arbitrary modules `B`,
without finite-dimensionality restrictions). -/
theorem IsNearlyHomBimodule.isHomLieRep_sub {H : HomAlg R A} {l r : A →ₗ[R] Module.End R B}
    {φ : Module.End R B} (hb : H.IsNearlyHomBimodule l r φ) :
    H.commHomAlg.IsHomLieRep φ (l - r) where
  twist_comm x := LinearMap.ext fun v ↦ by
    simp only [commHomAlg_twist, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
      hb.twist_left_apply, hb.twist_right_apply]
  map_bracket x y := LinearMap.ext fun v ↦ by
    simp only [commHomAlg_mul, commHomAlg_twist, LinearMap.sub_apply, LinearMap.comp_apply,
      map_sub]
    rw [hb.left_left_apply x y v, ← hb.left_left_apply y x v, hb.left_right_apply x y v,
      hb.left_right_apply y x v, hb.right_left_apply x y v, hb.right_left_apply y x v]
    abel

/-- Unbundled predicate stating that `(G, H, μG, ρH)` is a *matched pair of Hom-Lie algebras*. -/
structure IsHomLieMatchedPair (G : HomAlg R A) (H : HomAlg R B)
    (μG : A →ₗ[R] Module.End R B) (ρH : B →ₗ[R] Module.End R A) : Prop where
  /-- `G` is a Hom-Lie algebra. -/
  homLieG : G.IsHomLie
  /-- `H` is a Hom-Lie algebra. -/
  homLieH : H.IsHomLie
  /-- `μG` is a Hom-Lie representation of `G` on `(B, α_H)`. -/
  repG : G.IsHomLieRep H.twist μG
  /-- `ρH` is a Hom-Lie representation of `H` on `(A, α_G)`. -/
  repH : H.IsHomLieRep G.twist ρH
  /-- Compatibility of `μG` with `[a, b]_H` and `ρH`. -/
  compat_H : ∀ (x : A) (a b : B),
    μG (G.twist x) (H.mul a b) =
      H.mul (μG x a) (H.twist b) + H.mul (H.twist a) (μG x b) -
        μG (ρH a x) (H.twist b) + μG (ρH b x) (H.twist a)
  /-- Compatibility of `ρH` with `[x, y]_G` and `μG`. -/
  compat_G : ∀ (a : B) (x y : A),
    ρH (H.twist a) (G.mul x y) =
      G.mul (ρH a x) (G.twist y) + G.mul (G.twist x) (ρH a y) -
        ρH (μG x a) (G.twist y) + ρH (μG y a) (G.twist x)

/-- Symmetry of Hom-Lie matched pairs under exchanging `(G, μG)` and `(H, ρH)`. -/
theorem IsHomLieMatchedPair.symm {G : HomAlg R A} {H : HomAlg R B}
    {μG : A →ₗ[R] Module.End R B} {ρH : B →ₗ[R] Module.End R A}
    (hm : IsHomLieMatchedPair G H μG ρH) : IsHomLieMatchedPair H G ρH μG :=
  ⟨hm.homLieH, hm.homLieG, hm.repH, hm.repG, hm.compat_G, hm.compat_H⟩

/-- Direct-sum Hom-algebra `G ⊕ H` of a Hom-Lie matched pair, with twist `α_G × α_H` and bracket
`[(x, a), (y, b)] = ([x, y]_G + ρH(a)y - ρH(b)x, [a, b]_H + μG(x)b - μG(y)a)`. -/
def homLieMatchedSum (G : HomAlg R A) (H : HomAlg R B)
    (μG : A →ₗ[R] Module.End R B) (ρH : B →ₗ[R] Module.End R A) : HomAlg R (A × B) where
  mul :=
    { toFun p :=
        { toFun q := (G.mul p.1 q.1 + ρH p.2 q.1 - ρH q.2 p.1,
            H.mul p.2 q.2 + μG p.1 q.2 - μG q.1 p.2)
          map_add' _ _ := by
            ext
            · simp; abel
            · simp; abel
          map_smul' _ _ := by ext <;> simp [smul_add, smul_sub] }
      map_add' _ _ := by
        ext
        · simp; abel
        · simp; abel
      map_smul' _ _ := by ext <;> simp [smul_add, smul_sub] }
  twist := { toFun p := (G.twist p.1, H.twist p.2), map_add' _ _ := by ext <;> simp,
             map_smul' _ _ := by ext <;> simp }

/-- Bracket formula on `HomAlg.homLieMatchedSum`. -/
@[simp, grind =]
theorem homLieMatchedSum_mul (G : HomAlg R A) (H : HomAlg R B)
    (μG : A →ₗ[R] Module.End R B) (ρH : B →ₗ[R] Module.End R A) (p q : A × B) :
    (homLieMatchedSum G H μG ρH).mul p q =
      (G.mul p.1 q.1 + ρH p.2 q.1 - ρH q.2 p.1,
        H.mul p.2 q.2 + μG p.1 q.2 - μG q.1 p.2) := rfl

/-- Twist formula on `HomAlg.homLieMatchedSum`. -/
@[simp, grind =]
theorem homLieMatchedSum_twist (G : HomAlg R A) (H : HomAlg R B)
    (μG : A →ₗ[R] Module.End R B) (ρH : B →ₗ[R] Module.End R A) (p : A × B) :
    (homLieMatchedSum G H μG ρH).twist p = (G.twist p.1, H.twist p.2) := rfl

/-- First-component Hom-Jacobi vanishing for `homLieMatchedSum`. -/
private theorem homLieMatchedSum_jacobi_fst {G : HomAlg R A} {H : HomAlg R B}
    {μG : A →ₗ[R] Module.End R B} {ρH : B →ₗ[R] Module.End R A}
    (hm : IsHomLieMatchedPair G H μG ρH) (x y z : A) (a b c : B) :
    (((homLieMatchedSum G H μG ρH).mul ((homLieMatchedSum G H μG ρH).twist (x, a))
        ((homLieMatchedSum G H μG ρH).mul (y, b) (z, c)) +
      (homLieMatchedSum G H μG ρH).mul ((homLieMatchedSum G H μG ρH).twist (y, b))
        ((homLieMatchedSum G H μG ρH).mul (z, c) (x, a)) +
      (homLieMatchedSum G H μG ρH).mul ((homLieMatchedSum G H μG ρH).twist (z, c))
        ((homLieMatchedSum G H μG ρH).mul (x, a) (y, b))).1) = 0 := by
  simp only [homLieMatchedSum_mul, homLieMatchedSum_twist, Prod.fst_add, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  have r1 := LinearMap.congr_fun (hm.repH.map_bracket b c) x
  have r2 := LinearMap.congr_fun (hm.repH.map_bracket c a) y
  have r3 := LinearMap.congr_fun (hm.repH.map_bracket a b) z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at r1 r2 r3
  rw [hm.compat_G a y z, hm.compat_G b z x, hm.compat_G c x y, r1, r2, r3,
    hm.homLieG.skew_symm (G.twist z) (ρH a y),
    hm.homLieG.skew_symm (G.twist x) (ρH b z),
    hm.homLieG.skew_symm (G.twist y) (ρH c x)]
  convert hm.homLieG.hom_jacobi x y z using 1
  abel

/-- Direct-sum theorem for Hom-Lie matched pairs: if `(G, H, μG, ρH)` is a matched pair of Hom-Lie
algebras, then `homLieMatchedSum G H μG ρH` is a Hom-Lie algebra on `A × B`. -/
theorem IsHomLieMatchedPair.isHomLie_matchedSum {G : HomAlg R A} {H : HomAlg R B}
    {μG : A →ₗ[R] Module.End R B} {ρH : B →ₗ[R] Module.End R A}
    (hm : IsHomLieMatchedPair G H μG ρH) :
    (homLieMatchedSum G H μG ρH).IsHomLie where
  skew_symm p q := by
    ext
    · simp only [homLieMatchedSum_mul, Prod.fst_neg, hm.homLieG.skew_symm p.1 q.1]; abel
    · simp only [homLieMatchedSum_mul, Prod.snd_neg, hm.homLieH.skew_symm p.2 q.2]; abel
  hom_jacobi := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
    ext
    · exact homLieMatchedSum_jacobi_fst hm x y z a b c
    · exact homLieMatchedSum_jacobi_fst hm.symm a b c x y z

/-- Unbundled predicate stating that `(HA, HB, lA, rA, lB, rB)` is a *matched pair of nearly
Hom-associative algebras*. -/
structure IsNearlyHomMatchedPair (HA : HomAlg R A) (HB : HomAlg R B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) : Prop where
  /-- `HA` is nearly Hom-associative. -/
  nearlyA : HA.IsNearlyHomAssociative
  /-- `HB` is nearly Hom-associative. -/
  nearlyB : HB.IsNearlyHomAssociative
  /-- `(lA, rA, B, α_B)` is a bimodule of `HA`. -/
  bimodA : HA.IsNearlyHomBimodule lA rA HB.twist
  /-- `(lB, rB, A, α_A)` is a bimodule of `HB`. -/
  bimodB : HB.IsNearlyHomBimodule lB rB HA.twist
  /-- First matched-pair compatibility on `A`. -/
  matched1 : ∀ (x y : A) (a : B),
    HA.mul (HA.twist x) (rB a y) + rB (lA y a) (HA.twist x) -
      HA.mul (lB a x) (HA.twist y) - lB (rA x a) (HA.twist y) = 0
  /-- Second matched-pair compatibility on `A`. -/
  matched2 : ∀ (x y : A) (a : B),
    HA.mul (HA.twist x) (lB a y) + rB (rA y a) (HA.twist x) -
      rB (HB.twist a) (HA.mul y x) = 0
  /-- Third matched-pair compatibility on `A`. -/
  matched3 : ∀ (x y : A) (a : B),
    lB (HB.twist a) (HA.mul x y) - HA.mul (rB a y) (HA.twist x) -
      lB (lA y a) (HA.twist x) = 0
  /-- Fourth matched-pair compatibility on `B`. -/
  matched4 : ∀ (x : A) (a b : B),
    HB.mul (HB.twist a) (rA x b) + rA (lB b x) (HB.twist a) -
      HB.mul (lA x a) (HB.twist b) - lA (rB a x) (HB.twist b) = 0
  /-- Fifth matched-pair compatibility on `B`. -/
  matched5 : ∀ (x : A) (a b : B),
    HB.mul (HB.twist a) (lA x b) + rA (rB b x) (HB.twist a) -
      rA (HA.twist x) (HB.mul b a) = 0
  /-- Sixth matched-pair compatibility on `B`. -/
  matched6 : ∀ (x : A) (a b : B),
    lA (HA.twist x) (HB.mul b a) - HB.mul (rA x a) (HB.twist b) -
      lA (lB a x) (HB.twist b) = 0

/-- Symmetry of nearly Hom-associative matched pairs under exchanging `A` and `B`. -/
theorem IsNearlyHomMatchedPair.symm {HA : HomAlg R A} {HB : HomAlg R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hm : IsNearlyHomMatchedPair HA HB lA rA lB rB) :
    IsNearlyHomMatchedPair HB HA lB rB lA rA :=
  ⟨hm.nearlyB, hm.nearlyA, hm.bimodB, hm.bimodA,
    fun a b x ↦ hm.matched4 x a b, fun a b x ↦ hm.matched5 x a b,
    fun a b x ↦ hm.matched6 x b a, fun a x y ↦ hm.matched1 x y a,
    fun a x y ↦ hm.matched2 x y a, fun a x y ↦ hm.matched3 y x a⟩

/-- Direct-sum Hom-algebra `A ⊕ B` attached to `lA, rA, lB, rB`, with twist `α_A × α_B` and
product `(x, a) ∗ (y, b) = (x · y + lB(a)y + rB(b)x, a ∘ b + lA(x)b + rA(y)a)`. -/
def nearlyHomMatchedSum (HA : HomAlg R A) (HB : HomAlg R B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) : HomAlg R (A × B) where
  mul :=
    { toFun p :=
        { toFun q := (HA.mul p.1 q.1 + lB p.2 q.1 + rB q.2 p.1,
            HB.mul p.2 q.2 + lA p.1 q.2 + rA q.1 p.2)
          map_add' _ _ := by
            ext
            · simp; abel
            · simp; abel
          map_smul' _ _ := by ext <;> simp [smul_add] }
      map_add' _ _ := by
        ext
        · simp; abel
        · simp; abel
      map_smul' _ _ := by ext <;> simp [smul_add] }
  twist := { toFun p := (HA.twist p.1, HB.twist p.2), map_add' _ _ := by ext <;> simp,
             map_smul' _ _ := by ext <;> simp }

/-- Multiplication formula on `HomAlg.nearlyHomMatchedSum`. -/
@[simp, grind =]
theorem nearlyHomMatchedSum_mul (HA : HomAlg R A) (HB : HomAlg R B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) (p q : A × B) :
    (nearlyHomMatchedSum HA HB lA rA lB rB).mul p q =
      (HA.mul p.1 q.1 + lB p.2 q.1 + rB q.2 p.1,
        HB.mul p.2 q.2 + lA p.1 q.2 + rA q.1 p.2) := rfl

/-- Twist formula on `HomAlg.nearlyHomMatchedSum`. -/
@[simp, grind =]
theorem nearlyHomMatchedSum_twist (HA : HomAlg R A) (HB : HomAlg R B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) (p : A × B) :
    (nearlyHomMatchedSum HA HB lA rA lB rB).twist p = (HA.twist p.1, HB.twist p.2) := rfl

/-- First-component nearly Hom-associativity identity for `nearlyHomMatchedSum`. -/
private theorem nearlyHomMatchedSum_assoc_fst {HA : HomAlg R A} {HB : HomAlg R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hm : IsNearlyHomMatchedPair HA HB lA rA lB rB) (x y z : A) (a b c : B) :
    (((nearlyHomMatchedSum HA HB lA rA lB rB).mul
        ((nearlyHomMatchedSum HA HB lA rA lB rB).twist (x, a))
        ((nearlyHomMatchedSum HA HB lA rA lB rB).mul (y, b) (z, c))).1) =
    (((nearlyHomMatchedSum HA HB lA rA lB rB).mul
        ((nearlyHomMatchedSum HA HB lA rA lB rB).mul (z, c) (x, a))
        ((nearlyHomMatchedSum HA HB lA rA lB rB).twist (y, b))).1) := by
  simp only [nearlyHomMatchedSum_mul, nearlyHomMatchedSum_twist, map_add, LinearMap.add_apply]
  rw [hm.nearlyA.nearly_hom_assoc x y z, hm.bimodB.left_left_apply a b z,
    hm.bimodB.left_right_apply a c y, ← hm.bimodB.right_left_apply b c x]
  have hsum := congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (hm.matched1 x y c) (hm.matched2 x z b)) (hm.matched3 y z a)
  rw [add_zero, add_zero] at hsum
  refine sub_eq_zero.mp ?_
  convert hsum using 1
  abel

/-- Every matched pair of nearly Hom-associative algebras endows `A ⊕ B` (`nearlyHomMatchedSum`)
with a nearly Hom-associative algebra structure. -/
theorem IsNearlyHomMatchedPair.isNearlyHomAssociative_matchedSum
    {HA : HomAlg R A} {HB : HomAlg R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hm : IsNearlyHomMatchedPair HA HB lA rA lB rB) :
    (nearlyHomMatchedSum HA HB lA rA lB rB).IsNearlyHomAssociative where
  nearly_hom_assoc := by
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
    ext
    · exact nearlyHomMatchedSum_assoc_fst hm x y z a b c
    · exact nearlyHomMatchedSum_assoc_fst hm.symm a b c x y z

/-- Compatibility identity `compat_G` for the commutator Hom-Lie matched pair induced by a nearly
Hom-associative matched pair. -/
private theorem nearlyHomMatched_commCompatG {HA : HomAlg R A} {HB : HomAlg R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hm : IsNearlyHomMatchedPair HA HB lA rA lB rB) (a : B) (x y : A) :
    (lB - rB) (HB.commHomAlg.twist a) (HA.commHomAlg.mul x y) =
      HA.commHomAlg.mul ((lB - rB) a x) (HA.commHomAlg.twist y) +
        HA.commHomAlg.mul (HA.commHomAlg.twist x) ((lB - rB) a y) -
        (lB - rB) ((lA - rA) x a) (HA.commHomAlg.twist y) +
        (lB - rB) ((lA - rA) y a) (HA.commHomAlg.twist x) := by
  simp only [commHomAlg_mul, commHomAlg_twist, LinearMap.sub_apply, map_sub]
  have h12 := congrArg₂ (· - ·) (hm.matched3 x y a) (hm.matched3 y x a)
  have h34 := congrArg₂ (· - ·) (hm.matched2 y x a) (hm.matched2 x y a)
  have h56 := congrArg₂ (· - ·) (hm.matched1 x y a) (hm.matched1 y x a)
  have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) h12 h34) h56
  simp only [sub_zero, add_zero] at hsum
  refine sub_eq_zero.mp ?_
  convert hsum using 1
  abel

/-- Every matched pair `(HA, HB, lA, rA, lB, rB)` of nearly Hom-associative algebras induces a
matched pair `(HA.commHomAlg, HB.commHomAlg, lA - rA, lB - rB)` of the underlying Hom-Lie
algebras. -/
theorem IsNearlyHomMatchedPair.isHomLieMatchedPair_commHomAlg
    {HA : HomAlg R A} {HB : HomAlg R B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hm : IsNearlyHomMatchedPair HA HB lA rA lB rB) :
    IsHomLieMatchedPair HA.commHomAlg HB.commHomAlg (lA - rA) (lB - rB) where
  homLieG := @IsNearlyHomAssociative.isHomLieAdmissible R _ A _ _ HA hm.nearlyA
  homLieH := @IsNearlyHomAssociative.isHomLieAdmissible R _ B _ _ HB hm.nearlyB
  repG := hm.bimodA.isHomLieRep_sub
  repH := hm.bimodB.isHomLieRep_sub
  compat_H x a b := nearlyHomMatched_commCompatG hm.symm x a b
  compat_G a x y := nearlyHomMatched_commCompatG hm a x y

/-- The commutator Hom-algebra of the nearly Hom-associative matched sum `nearlyHomMatchedSum`
coincides with the Hom-Lie matched sum `homLieMatchedSum` of the underlying commutator Hom-Lie
algebras. -/
theorem nearlyHomMatchedSum_commHomAlg (HA : HomAlg R A) (HB : HomAlg R B)
    (lA rA : A →ₗ[R] Module.End R B) (lB rB : B →ₗ[R] Module.End R A) :
    (nearlyHomMatchedSum HA HB lA rA lB rB).commHomAlg =
      homLieMatchedSum HA.commHomAlg HB.commHomAlg (lA - rA) (lB - rB) := by
  ext p q <;> simp <;> abel

/-- Every bimodule `(l, r, B, φ)` of a nearly Hom-associative algebra `HA` yields a matched pair
with the zero-multiplication Hom-algebra `zeroMul φ` on `B`. -/
theorem IsNearlyHomBimodule.isNearlyHomMatchedPair_zeroMul {HA : HomAlg R A}
    [hA : HA.IsNearlyHomAssociative] {l r : A →ₗ[R] Module.End R B} {φ : Module.End R B}
    (hb : HA.IsNearlyHomBimodule l r φ) :
    IsNearlyHomMatchedPair HA (zeroMul φ) l r 0 0 where
  nearlyA := hA
  nearlyB := inferInstance
  bimodA := hb
  bimodB := ⟨fun _ ↦ by ext; simp, fun _ ↦ by ext; simp, fun _ _ ↦ by ext; simp,
    fun _ _ ↦ by ext; simp, fun _ _ ↦ by ext; simp⟩
  matched1 _ _ _ := by simp
  matched2 _ _ _ := by simp
  matched3 _ _ _ := by simp
  matched4 _ _ _ := by simp
  matched5 _ _ _ := by simp
  matched6 _ _ _ := by simp

/-- The matched sum associated with `IsNearlyHomBimodule.isNearlyHomMatchedPair_zeroMul` coincides
with the split extension `semidirectHomAlg`. -/
@[simp, grind =]
theorem nearlyHomMatchedSum_zeroMul (HA : HomAlg R A) (l r : A →ₗ[R] Module.End R B)
    (φ : Module.End R B) :
    nearlyHomMatchedSum HA (zeroMul φ) l r 0 0 = HA.semidirectHomAlg l r φ := by
  ext p q <;> simp

end MatchedPairs
end HomAlg

/-! ### 6. Bundled Structures, Counterexample, and Non-Degenerate Intended-Domain Witnesses -/

/-- Bundled *bimodule* `(l, r, V, φ)` over a Hom-algebra `H`. -/
@[ext]
structure NearlyHomBimodule {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
    (H : HomAlg R A) (V : Type w) [AddCommGroup V] [Module R V] where
  /-- Left action map `l : A →ₗ[R] End_R(V)`. -/
  l : A →ₗ[R] Module.End R V
  /-- Right action map `r : A →ₗ[R] End_R(V)`. -/
  r : A →ₗ[R] Module.End R V
  /-- Module twisting endomorphism `φ : End_R(V)`. -/
  φ : Module.End R V
  /-- Proof that `(l, r, φ)` satisfies the five nearly Hom-associative bimodule axioms. -/
  isBimodule : H.IsNearlyHomBimodule l r φ

namespace NearlyHomBimodule

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- Regular bimodule `(L, R, A, α)` of a multiplicative nearly Hom-associative algebra `H`. -/
def regular (H : HomAlg R A) [H.IsNearlyHomAssociative] (hmul : H.IsMultiplicative) :
    NearlyHomBimodule H A :=
  ⟨H.mul, H.mul.flip, H.twist, HomAlg.IsNearlyHomAssociative.isNearlyHomBimodule_regular hmul⟩

/-- Commutator Hom-Lie representation `l - r` attached to a bundled `NearlyHomBimodule`. -/
theorem isHomLieRep_sub {H : HomAlg R A} {V : Type w} [AddCommGroup V] [Module R V]
    (M : NearlyHomBimodule H V) : H.commHomAlg.IsHomLieRep M.φ (M.l - M.r) :=
  M.isBimodule.isHomLieRep_sub

end NearlyHomBimodule

/-- Bundled *matched pair* of nearly Hom-associative algebras `(HA, HB)`. -/
@[ext]
structure NearlyHomMatchedPair {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (HA : HomAlg R A) (HB : HomAlg R B) where
  /-- Left action of `A` on `B`. -/
  lA : A →ₗ[R] Module.End R B
  /-- Right action of `A` on `B`. -/
  rA : A →ₗ[R] Module.End R B
  /-- Left action of `B` on `A`. -/
  lB : B →ₗ[R] Module.End R A
  /-- Right action of `B` on `A`. -/
  rB : B →ₗ[R] Module.End R A
  /-- Proof of the matched-pair axioms. -/
  isMatchedPair : HomAlg.IsNearlyHomMatchedPair HA HB lA rA lB rB

/-- Finite-dimensional counterexample over any characteristic-zero field `K` showing that the
split extension `semidirectHomAlg` can be nearly Hom-associative even when `(l, r, V, φ)` fails
twist-intertwining `φ ∘ l(x) = l(α(x)) ∘ φ` and is therefore not a bimodule: take `A = K` with
`μ = 0` and `α = 0`, and `V = K` with `l(c)(v) = c • v`, `r = 0`, and `φ = id_K`. -/
theorem semidirect_counterexample_not_bimodule (K : Type u) [Field K] [CharZero K] :
    ((HomAlg.zero K K).semidirectHomAlg
        (LinearMap.lsmul K K) 0 LinearMap.id).IsNearlyHomAssociative ∧
      ¬ (HomAlg.zero K K).IsNearlyHomBimodule (LinearMap.lsmul K K) 0 LinearMap.id := by
  constructor
  · rw [HomAlg.isNearlyHomAssociative_semidirect_iff]
    refine ⟨inferInstance, ?_, ?_, ?_⟩ <;> (intro x y; ext; simp [HomAlg.zero])
  · intro hb
    have h1 := hb.twist_left_apply 1 1
    simp [HomAlg.zero] at h1

/-- Non-degenerate 2-dimensional multiplicative Hom-algebra on `R × R` with non-identity twist
`α(x₁, x₂) = (x₂, x₁)` and twisted product `(x₁, x₂) ∗ (y₁, y₂) = (x₂ y₂, x₁ y₁)`. -/
def swapHomAlg (R : Type u) [CommRing R] : HomAlg R (R × R) where
  mul :=
    { toFun p :=
        { toFun q := (p.2 * q.2, p.1 * q.1)
          map_add' _ _ := by ext <;> simp [mul_add]
          map_smul' _ _ := by ext <;> simp [mul_left_comm] }
      map_add' _ _ := by ext <;> simp [add_mul]
      map_smul' _ _ := by ext <;> simp [mul_assoc] }
  twist := { toFun p := (p.2, p.1), map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- `swapHomAlg R` is nearly Hom-associative over every commutative ring `R`. -/
instance instIsNearlyHomAssociativeSwap (R : Type u) [CommRing R] :
    (swapHomAlg R).IsNearlyHomAssociative where
  nearly_hom_assoc _ _ _ := by ext <;> simp [swapHomAlg, mul_comm, mul_left_comm]

/-- `swapHomAlg R` is multiplicative over every commutative ring `R`. -/
theorem isMultiplicative_swapHomAlg (R : Type u) [CommRing R] :
    (swapHomAlg R).IsMultiplicative := fun _ _ ↦ rfl

/-- Non-degenerate regular bimodule of `swapHomAlg R` over itself. -/
def swapRegularBimodule (R : Type u) [CommRing R] : NearlyHomBimodule (swapHomAlg R) (R × R) :=
  NearlyHomBimodule.regular (swapHomAlg R) (isMultiplicative_swapHomAlg R)

/-- Non-degenerate matched pair built from `swapHomAlg R` acting regularly on `(R × R, 0, swap)`. -/
def swapMatchedPair (R : Type u) [CommRing R] :
    NearlyHomMatchedPair (swapHomAlg R) (HomAlg.zeroMul (swapHomAlg R).twist) where
  lA := (swapRegularBimodule R).l
  rA := (swapRegularBimodule R).r
  lB := 0
  rB := 0
  isMatchedPair := (swapRegularBimodule R).isBimodule.isNearlyHomMatchedPair_zeroMul

/-- Joint non-degeneracy of `swapHomAlg R` and `swapMatchedPair R` over any nontrivial commutative
ring `R`: the multiplication is nonzero, the twist is neither zero nor the identity, and the
matched-pair actions are nonzero. -/
theorem swapMatchedPair_nontrivial (R : Type u) [CommRing R] [Nontrivial R] :
    (swapHomAlg R).mul (1, 0) (1, 0) ≠ 0 ∧
      (swapHomAlg R).twist ≠ LinearMap.id ∧
      (swapMatchedPair R).lA (1, 0) (1, 0) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 := congrArg Prod.snd h
    simp [swapHomAlg] at h2
  · intro h
    have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
    simp [swapHomAlg] at h1
  · intro h
    have h2 := congrArg Prod.snd h
    simp [swapMatchedPair, swapRegularBimodule, NearlyHomBimodule.regular, swapHomAlg] at h2

end Papers.arxiv_2101_12377
