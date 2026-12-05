module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Casas, Xabier García-Martínez,
   Natalia Pacheco-Rego, "On some properties of $\mathsf{Lie}$-centroids of Leibniz algebras",
   arXiv:2107.08210, https://arxiv.org/abs/2107.08210. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08210.Preliminaries
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Almost Inner Lie-Derivations and Comparison with Central Lie-Derivations

Formalization of Section 5 and Corollary 6.1 of Casas–García-Martínez–Pacheco-Rego,
*On some properties of $\mathsf{Lie}$-centroids of Leibniz algebras* (`arXiv:2107.08210`),
covering almost inner $\mathsf{Lie}$-derivations, inner $\mathsf{Lie}$-derivations, the
nilpotent-class-2 isomorphism with $T_c$, the finite-dimensional coincidence criterion with
central $\mathsf{Lie}$-derivations, and the 3-dimensional witness algebras.

## Main declarations

- `Papers.arxiv_2107_08210.lieBracketOrbit`,
  `Papers.arxiv_2107_08210.IsAlmostInnerLieDerivation`,
  `Papers.arxiv_2107_08210.almostInnerLieDerivSubmodule`,
  `Papers.arxiv_2107_08210.tcSubmodule`: the $\mathsf{Lie}$-bracket orbit
  $[x, \mathfrak{g}]_{\mathsf{Lie}}$, almost inner $\mathsf{Lie}$-derivations
  $\mathsf{Der}_c^{\mathsf{Lie}}$, and the target space $T_c$.
- `Papers.arxiv_2107_08210.AbelianRightLeibniz`,
  `Papers.arxiv_2107_08210.almostInnerLieDerivLieSubalgebra`,
  `Papers.arxiv_2107_08210.almostInnerEquivTc`: abelian right Leibniz structure on
  $\mathsf{Der}_c^{\mathsf{Lie}}$ and isomorphism with $T_c$ when
  $\gamma_3^{\mathsf{Lie}} = 0$.
- `Papers.arxiv_2107_08210.forall_isLieDerivation_lieAd_iff`,
  `Papers.arxiv_2107_08210.innerLieDerivSubmodule`,
  `Papers.arxiv_2107_08210.quotLieCenterEquivInner`,
  `Papers.arxiv_2107_08210.Nilp3DEx54`: characterization of inner $\mathsf{Lie}$-derivations
  and the first 3-dimensional class-2 nilpotent witness algebra.
- `Papers.arxiv_2107_08210.almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule_iff`,
  `almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule_iff_of_finrank_eq_one`,
  `Papers.arxiv_2107_08210.Nilp3DEx57`,
  `Papers.arxiv_2107_08210.almostInnerLieDerivSubmodule_eq_lieDeriv_inf_lieCentroid_iff`:
  characterizations of when $\mathsf{Der}_c^{\mathsf{Lie}}(\mathfrak{g}) =
  \mathsf{Der}_z^{\mathsf{Lie}}(\mathfrak{g})$ and $\mathsf{Der}^{\mathsf{Lie}}(\mathfrak{g}) \cap
  \Gamma^{\mathsf{Lie}}(\mathfrak{g})$, together with the second 3-dimensional witness algebra.

## Source correspondence

- `main.tex` (Section 5, lines 534–638; Section 6, lines 658–663).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_08210

open scoped Papers.arxiv_2107_08210

universe u v

/-! ### 1. Almost inner Lie-derivations and the space `T_c` -/

section AlmostInnerDefinitions

variable (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The $\mathsf{Lie}$-bracket orbit `[x, L]_Lie = {[x, z]_Lie | z : L}` as an
`R`-submodule of `L`. -/
def lieBracketOrbit (x : L) : Submodule R L :=
  LinearMap.range (lieAd R L x)

variable {R L}

@[simp] theorem mem_lieBracketOrbit_iff {x y : L} :
    y ∈ lieBracketOrbit R L x ↔ ∃ z : L, lieBracket x z = y :=
  Iff.rfl

/-- Every $\mathsf{Lie}$-bracket orbit `[x, L]_Lie` is contained in `γ_2^Lie(L)`. -/
theorem lieBracketOrbit_le_lowerLieCentralSeries_two (x : L) :
    lieBracketOrbit R L x ≤ lowerLieCentralSeries R L ⊤ 2 := by
  rintro _ ⟨z, rfl⟩
  exact lieBracket_mem_lowerLieCentralSeries_two R L x z

/-- Elements in the $\mathsf{Lie}$-centre have trivial $\mathsf{Lie}$-bracket orbit. -/
theorem lieBracketOrbit_eq_bot_of_mem_lieCenter {x : L} (hx : x ∈ lieCenter R L) :
    lieBracketOrbit R L x = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨z, rfl⟩
  rw [Submodule.mem_bot, lieAd_apply]
  exact mem_lieCenter_iff_left.mp hx z

/-- The $\mathsf{Lie}$-bracket orbit depends only on the coset modulo `lieCenter R L`. -/
theorem lieBracketOrbit_eq_of_sub_mem_lieCenter {x y : L} (h : x - y ∈ lieCenter R L) :
    lieBracketOrbit R L x = lieBracketOrbit R L y := by
  ext w
  simp only [mem_lieBracketOrbit_iff]
  constructor <;> rintro ⟨z, rfl⟩ <;> refine ⟨z, ?_⟩
  · have hsub : lieBracket x z - lieBracket y z = 0 := by
      rw [← sub_lieBracket]
      exact mem_lieCenter_iff_left.mp h z
    exact (sub_eq_zero.mp hsub).symm
  · have hsub : lieBracket x z - lieBracket y z = 0 := by
      rw [← sub_lieBracket]
      exact mem_lieCenter_iff_left.mp h z
    exact sub_eq_zero.mp hsub

/-- An almost inner $\mathsf{Lie}$-derivation of `L` is a $\mathsf{Lie}$-derivation `d`
satisfying `d x ∈ [x, L]_Lie` for all `x : L`. -/
def IsAlmostInnerLieDerivation (d : L →ₗ[R] L) : Prop :=
  IsLieDerivation d ∧ ∀ x : L, d x ∈ lieBracketOrbit R L x

@[simp] theorem isAlmostInnerLieDerivation_iff {d : L →ₗ[R] L} :
    IsAlmostInnerLieDerivation d ↔ IsLieDerivation d ∧ ∀ x : L, d x ∈ lieBracketOrbit R L x :=
  Iff.rfl

/-- Every almost inner $\mathsf{Lie}$-derivation annihilates the $\mathsf{Lie}$-centre. -/
theorem IsAlmostInnerLieDerivation.lieCenter_le_ker {d : L →ₗ[R] L}
    (hd : IsAlmostInnerLieDerivation d) : (lieCenter R L).toSubmodule ≤ LinearMap.ker d := by
  intro z hz
  rw [LinearMap.mem_ker]
  have hmem := hd.2 z
  rw [lieBracketOrbit_eq_bot_of_mem_lieCenter hz, Submodule.mem_bot] at hmem
  exact hmem

/-- Every almost inner $\mathsf{Lie}$-derivation takes values in `γ_2^Lie(L)`. -/
theorem IsAlmostInnerLieDerivation.range_le_lowerLieCentralSeries_two {d : L →ₗ[R] L}
    (hd : IsAlmostInnerLieDerivation d) :
    LinearMap.range d ≤ lowerLieCentralSeries R L ⊤ 2 := by
  rintro _ ⟨x, rfl⟩
  exact lieBracketOrbit_le_lowerLieCentralSeries_two x (hd.2 x)

variable (R L)

/-- The `R`-submodule `Der_c^Lie(L) ≤ End_R(L)` of almost inner $\mathsf{Lie}$-derivations. -/
def almostInnerLieDerivSubmodule : Submodule R (Module.End R L) where
  carrier := {d | IsAlmostInnerLieDerivation d}
  zero_mem' := ⟨(lieDerivSubmodule R L).zero_mem, fun _ ↦ Submodule.zero_mem _⟩
  add_mem' hd₁ hd₂ :=
    ⟨(lieDerivSubmodule R L).add_mem hd₁.1 hd₂.1,
      fun x ↦ Submodule.add_mem _ (hd₁.2 x) (hd₂.2 x)⟩
  smul_mem' r _ hd :=
    ⟨(lieDerivSubmodule R L).smul_mem r hd.1, fun x ↦ Submodule.smul_mem _ r (hd.2 x)⟩

@[simp] theorem mem_almostInnerLieDerivSubmodule_iff {d : Module.End R L} :
    d ∈ almostInnerLieDerivSubmodule R L ↔ IsAlmostInnerLieDerivation d :=
  Iff.rfl

/-- `Der_c^Lie(L)` is a submodule of `Der^Lie(L)`. -/
theorem almostInnerLieDerivSubmodule_le_lieDerivSubmodule :
    almostInnerLieDerivSubmodule R L ≤ lieDerivSubmodule R L :=
  fun _ hd ↦ hd.1

/-- The `R`-submodule `T_c(L / Z^Lie(L), γ_2^Lie(L))` of linear maps `f` satisfying
`f (x + Z^Lie(L)) ∈ [x, L]_Lie` for all `x : L`. -/
def tcSubmodule :
    Submodule R ((L ⧸ (lieCenter R L).toSubmodule) →ₗ[R] lowerLieCentralSeries R L ⊤ 2) where
  carrier :=
    {f | ∀ x : L, (f ((lieCenter R L).toSubmodule.mkQ x) : L) ∈ lieBracketOrbit R L x}
  zero_mem' x := by change (0 : L) ∈ _; exact Submodule.zero_mem _
  add_mem' {f g} hf hg x := by
    change (f ((lieCenter R L).toSubmodule.mkQ x) : L) +
      (g ((lieCenter R L).toSubmodule.mkQ x) : L) ∈ lieBracketOrbit R L x
    exact Submodule.add_mem _ (hf x) (hg x)
  smul_mem' r f hf x := by
    change r • (f ((lieCenter R L).toSubmodule.mkQ x) : L) ∈ lieBracketOrbit R L x
    exact Submodule.smul_mem _ r (hf x)

@[simp] theorem mem_tcSubmodule_iff
    {f : (L ⧸ (lieCenter R L).toSubmodule) →ₗ[R] lowerLieCentralSeries R L ⊤ 2} :
    f ∈ tcSubmodule R L ↔
      ∀ x : L, (f ((lieCenter R L).toSubmodule.mkQ x) : L) ∈ lieBracketOrbit R L x :=
  Iff.rfl

end AlmostInnerDefinitions

/-! ### 2. Abelian right Leibniz structure and isomorphism `Der_c^Lie ≃ T_c` -/

/-- Type synonym equipping an additive commutative group (and `R`-module) `M` with the
zero-bracket abelian right Leibniz structure. -/
@[ext]
structure AbelianRightLeibniz (M : Type*) where
  /-- Underlying element of `M`. -/
  val : M

namespace AbelianRightLeibniz

section Instances

variable {R : Type u} {M : Type v}

instance instZero [Zero M] : Zero (AbelianRightLeibniz M) := ⟨⟨0⟩⟩
instance instAdd [Add M] : Add (AbelianRightLeibniz M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg [Neg M] : Neg (AbelianRightLeibniz M) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub [Sub M] : Sub (AbelianRightLeibniz M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMul [SMul R M] : SMul R (AbelianRightLeibniz M) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instBracket [Zero M] : Bracket (AbelianRightLeibniz M) (AbelianRightLeibniz M) :=
  ⟨fun _ _ ↦ 0⟩

@[simp] theorem zero_val [Zero M] : (0 : AbelianRightLeibniz M).val = 0 := rfl
@[simp] theorem add_val [Add M] (x y : AbelianRightLeibniz M) :
    (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val [Neg M] (x : AbelianRightLeibniz M) : (-x).val = -x.val := rfl
@[simp] theorem sub_val [Sub M] (x y : AbelianRightLeibniz M) :
    (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val [SMul R M] (r : R) (x : AbelianRightLeibniz M) :
    (r • x).val = r • x.val := rfl
@[simp] theorem bracket_eq_zero [Zero M] (x y : AbelianRightLeibniz M) : ⁅x, y⁆ = 0 := rfl

instance instAddCommGroup [AddCommGroup M] : AddCommGroup (AbelianRightLeibniz M) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRightLeibnizRing [AddCommGroup M] :
    RightLeibnizRing (AbelianRightLeibniz M) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_leibniz _ _ _ := by simp

instance instModule [CommRing R] [AddCommGroup M] [Module R M] :
    Module R (AbelianRightLeibniz M) where
  one_smul _ := by ext; exact one_smul R _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul R _

instance instRightLeibnizAlgebra [CommRing R] [AddCommGroup M] [Module R M] :
    RightLeibnizAlgebra R (AbelianRightLeibniz M) where
  smul_lie _ _ _ := by simp
  lie_smul _ _ _ := by simp

/-- The zero-bracket right Leibniz algebra `AbelianRightLeibniz M` is abelian. -/
theorem isAbelian (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    RightLeibnizAlgebra.IsAbelian R (AbelianRightLeibniz M) :=
  RightLeibnizAlgebra.isAbelian_iff.mpr fun _ _ ↦ rfl

/-- Underlying `R`-linear equivalence between `AbelianRightLeibniz M` and `M`. -/
def linearEquiv (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    AbelianRightLeibniz M ≃ₗ[R] M where
  toFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem linearEquiv_apply [CommRing R] [AddCommGroup M] [Module R M]
    (x : AbelianRightLeibniz M) : linearEquiv R M x = x.val := rfl

@[simp] theorem linearEquiv_symm_apply [CommRing R] [AddCommGroup M] [Module R M] (x : M) :
    (linearEquiv R M).symm x = ⟨x⟩ := rfl

end Instances

end AbelianRightLeibniz

section Proposition52

variable (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Canonical linear map sending an almost inner $\mathsf{Lie}$-derivation `d` to the induced
linear map `L / Z^Lie(L) →ₗ[R] γ_2^Lie(L)` defined by `x + Z^Lie(L) ↦ d x`. -/
def almostInnerToHom :
    almostInnerLieDerivSubmodule R L →ₗ[R]
      ((L ⧸ (lieCenter R L).toSubmodule) →ₗ[R] lowerLieCentralSeries R L ⊤ 2) where
  toFun d :=
    (lieCenter R L).toSubmodule.liftQ
      (d.1.codRestrict (lowerLieCentralSeries R L ⊤ 2)
        fun x ↦ d.2.range_le_lowerLieCentralSeries_two ⟨x, rfl⟩)
      fun x hx ↦ LinearMap.mem_ker.mpr <| Subtype.ext <|
        LinearMap.mem_ker.mp (d.2.lieCenter_le_ker hx)
  map_add' _ _ := LinearMap.ext fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rfl
  map_smul' _ _ := LinearMap.ext fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rfl

variable {R L}

@[simp] theorem almostInnerToHom_apply (d : almostInnerLieDerivSubmodule R L) (x : L) :
    (almostInnerToHom R L d (Submodule.Quotient.mk x) : L) = d.1 x := rfl

theorem almostInnerToHom_injective : Function.Injective (almostInnerToHom R L) := by
  intro d₁ d₂ h
  ext x
  have hx := congrArg (fun f ↦ (f (Submodule.Quotient.mk x) : L)) h
  rwa [almostInnerToHom_apply, almostInnerToHom_apply] at hx

theorem almostInnerToHom_mem_tcSubmodule (d : almostInnerLieDerivSubmodule R L) :
    almostInnerToHom R L d ∈ tcSubmodule R L :=
  fun x ↦ d.2.2 x

variable (R L)

/-- Canonical `R`-linear map `Der_c^Lie(L) →ₗ[R] T_c(L / Z^Lie(L), γ_2^Lie(L))`. -/
def almostInnerToTc : almostInnerLieDerivSubmodule R L →ₗ[R] tcSubmodule R L :=
  (almostInnerToHom R L).codRestrict (tcSubmodule R L) almostInnerToHom_mem_tcSubmodule

variable {R L}

@[simp] theorem almostInnerToTc_apply (d : almostInnerLieDerivSubmodule R L) (x : L) :
    ((almostInnerToTc R L d).1 (Submodule.Quotient.mk x) : L) = d.1 x := rfl

theorem almostInnerToTc_injective : Function.Injective (almostInnerToTc R L) := fun _ _ h ↦
  almostInnerToHom_injective (congrArg Subtype.val h)

/-- When `γ_3^Lie(L) = ⊥`, the product of any two almost inner $\mathsf{Lie}$-derivations
vanishes. -/
theorem almostInnerLieDeriv_mul_eq_zero (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥)
    {d₁ d₂ : Module.End R L} (h₁ : d₁ ∈ almostInnerLieDerivSubmodule R L)
    (h₂ : d₂ ∈ almostInnerLieDerivSubmodule R L) : d₁ * d₂ = 0 := by
  ext x
  have h2z : lowerLieCentralSeries R L ⊤ 2 ≤ (lieCenter R L).toSubmodule :=
    (lowerLieCentralSeries_three_eq_bot_iff R L).mp h3
  have hd2x : d₂ x ∈ (lieCenter R L).toSubmodule :=
    h2z (h₂.range_le_lowerLieCentralSeries_two ⟨x, rfl⟩)
  exact LinearMap.mem_ker.mp (h₁.lieCenter_le_ker hd2x)

/-- When `γ_3^Lie(L) = ⊥`, the commutator bracket of any two almost inner
$\mathsf{Lie}$-derivations vanishes. -/
theorem almostInnerLieDeriv_lie_eq_zero (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥)
    {d₁ d₂ : Module.End R L} (h₁ : d₁ ∈ almostInnerLieDerivSubmodule R L)
    (h₂ : d₂ ∈ almostInnerLieDerivSubmodule R L) : ⁅d₁, d₂⁆ = 0 := by
  change d₁ * d₂ - d₂ * d₁ = 0
  rw [almostInnerLieDeriv_mul_eq_zero h3 h₁ h₂, almostInnerLieDeriv_mul_eq_zero h3 h₂ h₁,
    sub_zero]

variable (R L)

/-- When `γ_3^Lie(L) = ⊥`, `Der_c^Lie(L)` is a Lie subalgebra of `End_R(L)`. -/
def almostInnerLieDerivLieSubalgebra (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥) :
    LieSubalgebra R (Module.End R L) :=
  { almostInnerLieDerivSubmodule R L with
    lie_mem' := fun {d₁ d₂} h₁ h₂ ↦ by
      rw [almostInnerLieDeriv_lie_eq_zero h3 h₁ h₂]
      exact (almostInnerLieDerivSubmodule R L).zero_mem }

@[simp] theorem almostInnerLieDerivLieSubalgebra_toSubmodule
    (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥) :
    (almostInnerLieDerivLieSubalgebra R L h3 : Submodule R (Module.End R L)) =
      almostInnerLieDerivSubmodule R L := rfl

@[simp] theorem mem_almostInnerLieDerivLieSubalgebra_iff
    (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥) {d : Module.End R L} :
    d ∈ almostInnerLieDerivLieSubalgebra R L h3 ↔ IsAlmostInnerLieDerivation d := Iff.rfl

@[simp] theorem almostInnerLieDerivLieSubalgebra_bracket_eq_zero
    (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥)
    (d₁ d₂ : almostInnerLieDerivLieSubalgebra R L h3) : ⁅d₁, d₂⁆ = 0 :=
  Subtype.ext (almostInnerLieDeriv_lie_eq_zero h3 d₁.2 d₂.2)

/-- When `γ_3^Lie(L) = ⊥`, `Der_c^Lie(L)` is an abelian right Leibniz algebra under the induced
commutator bracket. -/
theorem isAbelian_almostInnerLieDerivLieSubalgebra
    (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥) :
    RightLeibnizAlgebra.IsAbelian R (almostInnerLieDerivLieSubalgebra R L h3) :=
  RightLeibnizAlgebra.isAbelian_iff.mpr fun d₁ d₂ ↦
    almostInnerLieDerivLieSubalgebra_bracket_eq_zero R L h3 d₁ d₂

/-- Underlying linear equivalence between `almostInnerLieDerivLieSubalgebra R L h3` and
`almostInnerLieDerivSubmodule R L`. -/
def almostInnerLieSubalgebraLinearEquiv (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥) :
    almostInnerLieDerivLieSubalgebra R L h3 ≃ₗ[R] almostInnerLieDerivSubmodule R L where
  toFun d := ⟨d.1, d.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- When `γ_3^Lie(L) = ⊥`, `Der_c^Lie(L)` is `R`-linearly equivalent to
`T_c(L / Z^Lie(L), γ_2^Lie(L))`. -/
def almostInnerLinearEquivTc (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥) :
    almostInnerLieDerivSubmodule R L ≃ₗ[R] tcSubmodule R L where
  toFun := almostInnerToTc R L
  map_add' := (almostInnerToTc R L).map_add
  map_smul' := (almostInnerToTc R L).map_smul
  invFun f :=
    ⟨(lowerLieCentralSeries R L ⊤ 2).subtype.comp
        (f.1.comp (lieCenter R L).toSubmodule.mkQ),
      ⟨fun x y ↦ by
        have h2z : lowerLieCentralSeries R L ⊤ 2 ≤ (lieCenter R L).toSubmodule :=
          (lowerLieCentralSeries_three_eq_bot_iff R L).mp h3
        have hxy : lieBracket x y ∈ (lieCenter R L).toSubmodule :=
          h2z (lieBracket_mem_lowerLieCentralSeries_two R L x y)
        have hqxy : (lieCenter R L).toSubmodule.mkQ (lieBracket x y) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hxy
        have hx : (f.1 ((lieCenter R L).toSubmodule.mkQ x) : L) ∈ (lieCenter R L).toSubmodule :=
          h2z (f.1 ((lieCenter R L).toSubmodule.mkQ x)).2
        have hy : (f.1 ((lieCenter R L).toSubmodule.mkQ y) : L) ∈ (lieCenter R L).toSubmodule :=
          h2z (f.1 ((lieCenter R L).toSubmodule.mkQ y)).2
        change (f.1 ((lieCenter R L).toSubmodule.mkQ (lieBracket x y)) : L) =
          lieBracket (f.1 ((lieCenter R L).toSubmodule.mkQ x) : L) y +
            lieBracket x (f.1 ((lieCenter R L).toSubmodule.mkQ y) : L)
        rw [hqxy, map_zero, Submodule.coe_zero,
          mem_lieCenter_iff_left.mp hx y, mem_lieCenter_iff.mp hy x, add_zero],
      fun x ↦ f.2 x⟩⟩
  left_inv d := by
    ext x; rfl
  right_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with | _ x =>
    apply Subtype.ext
    rfl

@[simp] theorem almostInnerLinearEquivTc_apply (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥)
    (d : almostInnerLieDerivSubmodule R L) (x : L) :
    ((almostInnerLinearEquivTc R L h3 d).1 (Submodule.Quotient.mk x) : L) = d.1 x :=
  rfl

@[simp] theorem almostInnerLinearEquivTc_symm_apply (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥)
    (f : tcSubmodule R L) (x : L) :
    ((almostInnerLinearEquivTc R L h3).symm f).1 x =
      (f.1 ((lieCenter R L).toSubmodule.mkQ x) : L) :=
  rfl

/-- Isomorphism of abelian right Leibniz algebras between `Der_c^Lie(L)` (with the commutator
bracket) and `T_c(L / Z^Lie(L), γ_2^Lie(L))` (with the zero bracket) when `γ_3^Lie(L) = ⊥`. -/
def almostInnerEquivTc (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥) :
    RightLeibnizEquiv R (almostInnerLieDerivLieSubalgebra R L h3)
      (AbelianRightLeibniz (tcSubmodule R L)) :=
  let φ := (almostInnerLieSubalgebraLinearEquiv R L h3).trans
    ((almostInnerLinearEquivTc R L h3).trans (AbelianRightLeibniz.linearEquiv R _).symm)
  { toLinearEquiv := φ
    map_lie' := fun d₁ d₂ ↦ by
      change φ ⁅d₁, d₂⁆ = 0
      rw [almostInnerLieDerivLieSubalgebra_bracket_eq_zero, map_zero] }

@[simp] theorem almostInnerEquivTc_apply (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥)
    (d : almostInnerLieDerivLieSubalgebra R L h3) (x : L) :
    ((almostInnerEquivTc R L h3 d).val.1 (Submodule.Quotient.mk x) : L) = d.1 x :=
  rfl

@[simp] theorem almostInnerEquivTc_symm_apply (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥)
    (f : AbelianRightLeibniz (tcSubmodule R L)) (x : L) :
    ((RightLeibnizEquiv.symm (almostInnerEquivTc R L h3) f).1 : Module.End R L) x =
      (f.val.1 ((lieCenter R L).toSubmodule.mkQ x) : L) :=
  rfl

/-- Isomorphism of zero-bracket abelian right Leibniz algebras between `Der_c^Lie(L)` and
`T_c(L / Z^Lie(L), γ_2^Lie(L))` when `γ_3^Lie(L) = ⊥`. -/
def almostInnerEquivTcAbelian (h3 : lowerLieCentralSeries R L ⊤ 3 = ⊥) :
    RightLeibnizEquiv R (AbelianRightLeibniz (almostInnerLieDerivSubmodule R L))
      (AbelianRightLeibniz (tcSubmodule R L)) :=
  let φ := (AbelianRightLeibniz.linearEquiv R _).trans
    ((almostInnerLinearEquivTc R L h3).trans (AbelianRightLeibniz.linearEquiv R _).symm)
  { toLinearEquiv := φ
    map_lie' := fun d₁ d₂ ↦ by
      change φ ⁅d₁, d₂⁆ = 0
      rw [AbelianRightLeibniz.bracket_eq_zero, map_zero] }

/-- Specialization of the isomorphism `Der_c^Lie(L) ≃ T_c` to `IsLieNilpotent R L 2`. -/
def almostInnerEquivTcOfLieNilpotent (h : IsLieNilpotent R L 2) :
    RightLeibnizEquiv R (almostInnerLieDerivLieSubalgebra R L h.1)
      (AbelianRightLeibniz (tcSubmodule R L)) :=
  almostInnerEquivTc R L h.1

end Proposition52

/-! ### 3. Inner Lie-derivations and the first 3D witness algebra -/

section InnerLieDerivations

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- If `γ_2^Lie(L) ≤ Z(L)`, then every $\mathsf{Lie}$-adjoint map `lieAd R L x` is a
$\mathsf{Lie}$-derivation (over any commutative ring `R`). -/
theorem lieAd_isLieDerivation_of_lowerLieCentralSeries_two_le_center
    (h : lowerLieCentralSeries R L ⊤ 2 ≤ RightLeibnizAlgebra.center R L) (x : L) :
    IsLieDerivation (lieAd R L x) := by
  intro y z
  have hyz : lieBracket y z ∈ RightLeibnizAlgebra.center R L :=
    h (lieBracket_mem_lowerLieCentralSeries_two R L y z)
  have hxy : lieBracket x y ∈ (lieCenter R L).toSubmodule :=
    center_le_lieCenter (h (lieBracket_mem_lowerLieCentralSeries_two R L x y))
  have hxz : lieBracket x z ∈ (lieCenter R L).toSubmodule :=
    center_le_lieCenter (h (lieBracket_mem_lowerLieCentralSeries_two R L x z))
  have hlhs : lieAd R L x (lieBracket y z) = 0 := by
    rw [lieAd_apply, lieBracket_def, lie_lieBracket, hyz.1 x, add_zero]
  have hrhs1 : lieBracket (lieAd R L x y) z = 0 := by
    rw [lieAd_apply]; exact mem_lieCenter_iff_left.mp hxy z
  have hrhs2 : lieBracket y (lieAd R L x z) = 0 := by
    rw [lieAd_apply]; exact mem_lieCenter_iff.mp hxz y
  rw [hlhs, hrhs1, hrhs2, add_zero]

/-- If every $\mathsf{Lie}$-adjoint map `lieAd R L x` is a $\mathsf{Lie}$-derivation and `2`
is a non-zero-divisor on `L`, then `γ_2^Lie(L) ≤ Z(L)`. -/
theorem lowerLieCentralSeries_two_le_center_of_lieAd_isLieDerivation
    (h2 : ∀ w : L, (2 : R) • w = 0 → w = 0)
    (h : ∀ x : L, IsLieDerivation (lieAd R L x)) :
    lowerLieCentralSeries R L ⊤ 2 ≤ RightLeibnizAlgebra.center R L := by
  rw [lowerLieCentralSeries_two_le_iff]
  intro x y
  refine ⟨fun z ↦ ?_, fun z ↦ lie_lieBracket z x y⟩
  have hx := h x y z
  have hy := h y x z
  simp only [lieAd_apply] at hx hy
  have hL : ∀ a b c : L, lieBracket a (lieBracket b c) = ⁅lieBracket b c, a⁆ := fun a b c ↦ by
    rw [lieBracket_def, lie_lieBracket, zero_add]
  have hR : ∀ a b c : L, lieBracket (lieBracket a b) c = ⁅lieBracket a b, c⁆ := fun a b c ↦ by
    rw [lieBracket_def, lie_lieBracket, add_zero]
  rw [hL x y z, hR x y z, hL y x z] at hx
  rw [hL y x z, hR y x z, hL x y z, lieBracket_comm y x] at hy
  have hzero : (2 : R) • ⁅lieBracket x y, z⁆ = 0 := by
    rw [two_smul]
    apply add_left_cancel (a := ⁅lieBracket x z, y⁆ + ⁅lieBracket y z, x⁆)
    calc
      ⁅lieBracket x z, y⁆ + ⁅lieBracket y z, x⁆ +
          (⁅lieBracket x y, z⁆ + ⁅lieBracket x y, z⁆)
          = (⁅lieBracket x y, z⁆ + ⁅lieBracket x z, y⁆) +
              (⁅lieBracket x y, z⁆ + ⁅lieBracket y z, x⁆) := by abel
      _ = ⁅lieBracket y z, x⁆ + ⁅lieBracket x z, y⁆ := by rw [← hx, ← hy]
      _ = ⁅lieBracket x z, y⁆ + ⁅lieBracket y z, x⁆ + 0 := by rw [add_zero, add_comm]
  exact h2 ⁅lieBracket x y, z⁆ hzero

/-- Every $\mathsf{Lie}$-adjoint map is a $\mathsf{Lie}$-derivation if and only if
`γ_2^Lie(L) ≤ Z(L)` (assuming `2` is a non-zero-divisor on `L`). -/
theorem forall_isLieDerivation_lieAd_iff (h2 : ∀ w : L, (2 : R) • w = 0 → w = 0) :
    (∀ x : L, IsLieDerivation (lieAd R L x)) ↔
      lowerLieCentralSeries R L ⊤ 2 ≤ RightLeibnizAlgebra.center R L :=
  ⟨lowerLieCentralSeries_two_le_center_of_lieAd_isLieDerivation h2,
    lieAd_isLieDerivation_of_lowerLieCentralSeries_two_le_center⟩

variable (R L)

/-- The `R`-submodule `IDer^Lie(L)` of inner $\mathsf{Lie}$-derivations `{lieAd R L x | x : L}`. -/
def innerLieDerivSubmodule : Submodule R (Module.End R L) :=
  lieAdRange R L

variable {R L}

@[simp] theorem mem_innerLieDerivSubmodule_iff {f : Module.End R L} :
    f ∈ innerLieDerivSubmodule R L ↔ ∃ x : L, lieAd R L x = f :=
  Iff.rfl

/-- The kernel of `lieAd R L` is `lieCenter R L`. -/
theorem ker_lieAd_eq_lieCenter :
    LinearMap.ker (lieAd R L) = (lieCenter R L).toSubmodule := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, lieAd_apply, LinearMap.zero_apply,
    RightLeibnizIdeal.mem_toSubmodule, mem_lieCenter_iff_left]

variable (R L)

/-- The canonical isomorphism `(L / Z^Lie(L)) ≃ₗ[R] IDer^Lie(L)`. -/
noncomputable def quotLieCenterEquivInner :
    (L ⧸ (lieCenter R L).toSubmodule) ≃ₗ[R] innerLieDerivSubmodule R L :=
  (Submodule.quotEquivOfEq _ _ ker_lieAd_eq_lieCenter.symm).trans
    (lieAd R L).quotKerEquivRange

variable {R L}

@[simp] theorem quotLieCenterEquivInner_apply (x : L) :
    (quotLieCenterEquivInner R L (Submodule.Quotient.mk x) : Module.End R L) =
      lieAd R L x :=
  rfl

/-- When `γ_2^Lie(L) ≤ Z(L)`, every inner $\mathsf{Lie}$-derivation is an almost inner
$\mathsf{Lie}$-derivation. -/
theorem innerLieDerivSubmodule_le_almostInnerLieDerivSubmodule
    (h : lowerLieCentralSeries R L ⊤ 2 ≤ RightLeibnizAlgebra.center R L) :
    innerLieDerivSubmodule R L ≤ almostInnerLieDerivSubmodule R L := by
  rintro _ ⟨x, rfl⟩
  refine ⟨lieAd_isLieDerivation_of_lowerLieCentralSeries_two_le_center h x, fun y ↦ ?_⟩
  rw [mem_lieBracketOrbit_iff]
  exact ⟨x, by rw [lieBracket_comm, lieAd_apply]⟩

/-- When `γ_2^Lie(L) ≤ Z(L)`, every inner $\mathsf{Lie}$-derivation is a central
$\mathsf{Lie}$-derivation. -/
theorem innerLieDerivSubmodule_le_lieCentralDerivSubmodule
    (h : lowerLieCentralSeries R L ⊤ 2 ≤ RightLeibnizAlgebra.center R L) :
    innerLieDerivSubmodule R L ≤ lieCentralDerivSubmodule R L := by
  rintro _ ⟨x, rfl⟩
  refine ⟨lieAd_isLieDerivation_of_lowerLieCentralSeries_two_le_center h x, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact center_le_lieCenter (h (lieBracket_mem_lowerLieCentralSeries_two R L x y))

end InnerLieDerivations

/-- Over a field `K` with `(2 : K) ≠ 0`, every $\mathsf{Lie}$-adjoint map is a
$\mathsf{Lie}$-derivation if and only if `γ_2^Lie(L) ≤ Z(L)`. -/
theorem forall_isLieDerivation_lieAd_iff_field {K : Type u} {L : Type v} [Field K]
    (h2 : (2 : K) ≠ 0) [RightLeibnizRing L] [RightLeibnizAlgebra K L] :
    (∀ x : L, IsLieDerivation (lieAd K L x)) ↔
      lowerLieCentralSeries K L ⊤ 2 ≤ RightLeibnizAlgebra.center K L :=
  forall_isLieDerivation_lieAd_iff fun w hw ↦ by
    have h0 : w = ((2 : K)⁻¹ * (2 : K)) • w := by simp [h2]
    rw [h0, mul_smul, hw, smul_zero]

/-- The 3-dimensional right Leibniz `R`-algebra with basis `{a₁, a₂, a₃}` and bracket
`⁅a₃, a₃⁆ = a₁` (zero elsewhere), i.e., `⁅(x₁, x₂, x₃), (y₁, y₂, y₃)⁆ = (x₃ * y₃, 0, 0)`. -/
@[ext]
structure Nilp3DEx54 (R : Type u) where
  /-- Coefficient of `a₁`. -/
  c1 : R
  /-- Coefficient of `a₂`. -/
  c2 : R
  /-- Coefficient of `a₃`. -/
  c3 : R

namespace Nilp3DEx54

section CommRing

variable {R : Type u} [CommRing R]

instance instZero : Zero (Nilp3DEx54 R) := ⟨⟨0, 0, 0⟩⟩
instance instAdd : Add (Nilp3DEx54 R) :=
  ⟨fun x y ↦ ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance instNeg : Neg (Nilp3DEx54 R) := ⟨fun x ↦ ⟨-x.c1, -x.c2, -x.c3⟩⟩
instance instSub : Sub (Nilp3DEx54 R) :=
  ⟨fun x y ↦ ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
instance instSMul : SMul R (Nilp3DEx54 R) :=
  ⟨fun r x ↦ ⟨r * x.c1, r * x.c2, r * x.c3⟩⟩
instance instBracket : Bracket (Nilp3DEx54 R) (Nilp3DEx54 R) :=
  ⟨fun x y ↦ ⟨x.c3 * y.c3, 0, 0⟩⟩

@[simp] theorem zero_c1 : (0 : Nilp3DEx54 R).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Nilp3DEx54 R).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Nilp3DEx54 R).c3 = 0 := rfl
@[simp] theorem add_c1 (x y : Nilp3DEx54 R) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : Nilp3DEx54 R) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_c3 (x y : Nilp3DEx54 R) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] theorem neg_c1 (x : Nilp3DEx54 R) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : Nilp3DEx54 R) : (-x).c2 = -x.c2 := rfl
@[simp] theorem neg_c3 (x : Nilp3DEx54 R) : (-x).c3 = -x.c3 := rfl
@[simp] theorem sub_c1 (x y : Nilp3DEx54 R) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_c2 (x y : Nilp3DEx54 R) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem sub_c3 (x y : Nilp3DEx54 R) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] theorem smul_c1 (r : R) (x : Nilp3DEx54 R) : (r • x).c1 = r * x.c1 := rfl
@[simp] theorem smul_c2 (r : R) (x : Nilp3DEx54 R) : (r • x).c2 = r * x.c2 := rfl
@[simp] theorem smul_c3 (r : R) (x : Nilp3DEx54 R) : (r • x).c3 = r * x.c3 := rfl
@[simp] theorem bracket_c1 (x y : Nilp3DEx54 R) : ⁅x, y⁆.c1 = x.c3 * y.c3 := rfl
@[simp] theorem bracket_c2 (x y : Nilp3DEx54 R) : ⁅x, y⁆.c2 = 0 := rfl
@[simp] theorem bracket_c3 (x y : Nilp3DEx54 R) : ⁅x, y⁆.c3 = 0 := rfl

instance instAddCommGroup : AddCommGroup (Nilp3DEx54 R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRightLeibnizRing : RightLeibnizRing (Nilp3DEx54 R) where
  add_lie _ _ _ := by ext <;> simp [add_mul]
  lie_add _ _ _ := by ext <;> simp [mul_add]
  lie_leibniz _ _ _ := by ext <;> simp

instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (Nilp3DEx54 R) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  smul_lie _ _ _ := by ext <;> simp [mul_assoc]
  lie_smul _ _ _ := by ext <;> simp [mul_left_comm]

instance instNontrivial [Nontrivial R] : Nontrivial (Nilp3DEx54 R) :=
  ⟨⟨⟨1, 0, 0⟩, 0, fun h ↦ one_ne_zero (congrArg c1 h)⟩⟩

@[simp] theorem lieBracket_c1 (x y : Nilp3DEx54 R) :
    (lieBracket x y).c1 = 2 * x.c3 * y.c3 := by
  change x.c3 * y.c3 + y.c3 * x.c3 = 2 * x.c3 * y.c3
  ring

@[simp] theorem lieBracket_c2 (x y : Nilp3DEx54 R) : (lieBracket x y).c2 = 0 := by
  rw [lieBracket_def]; simp

@[simp] theorem lieBracket_c3 (x y : Nilp3DEx54 R) : (lieBracket x y).c3 = 0 := by
  rw [lieBracket_def]; simp

/-- Linear equivalence between `Nilp3DEx54 R` and `Fin 3 → R`. -/
def linearEquivFin3 : Nilp3DEx54 R ≃ₗ[R] (Fin 3 → R) where
  toFun x i := match i with | 0 => x.c1 | 1 => x.c2 | 2 => x.c3
  map_add' x y := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' r x := funext fun i ↦ by fin_cases i <;> rfl
  invFun f := ⟨f 0, f 1, f 2⟩
  left_inv x := by ext <;> rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl

/-- Over any nontrivial commutative ring `R`, `Nilp3DEx54 R` is non-abelian. -/
theorem not_isAbelian [Nontrivial R] : ¬ RightLeibnizAlgebra.IsAbelian R (Nilp3DEx54 R) := by
  rw [RightLeibnizAlgebra.isAbelian_iff]
  push Not
  exact ⟨⟨0, 0, 1⟩, ⟨0, 0, 1⟩, fun h ↦ one_ne_zero (α := R) (by simpa using congrArg c1 h)⟩

/-- `Nilp3DEx54 R` satisfies `γ_2^Lie ≤ Z` over any commutative ring `R`. -/
theorem lowerLieCentralSeries_two_le_center :
    lowerLieCentralSeries R (Nilp3DEx54 R) ⊤ 2 ≤ RightLeibnizAlgebra.center R (Nilp3DEx54 R) := by
  rw [lowerLieCentralSeries_two_le_iff]
  intro x y
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩ <;> ext <;> simp

/-- Every $\mathsf{Lie}$-adjoint map on `Nilp3DEx54 R` is a $\mathsf{Lie}$-derivation. -/
theorem forall_isLieDerivation_lieAd (x : Nilp3DEx54 R) :
    IsLieDerivation (lieAd R (Nilp3DEx54 R) x) :=
  lieAd_isLieDerivation_of_lowerLieCentralSeries_two_le_center
    lowerLieCentralSeries_two_le_center x

end CommRing

section Field

variable {K : Type u} [Field K]

instance instFiniteDimensional : FiniteDimensional K (Nilp3DEx54 K) :=
  Module.Finite.equiv (linearEquivFin3 (R := K)).symm

/-- `a₂ ∈ Z^Lie(Nilp3DEx54 K)` while `a₂ ∉ γ_2^Lie`, so `Z^Lie ≠ γ_2^Lie`. -/
theorem lieCenter_ne_lowerLieCentralSeries_two :
    (lieCenter K (Nilp3DEx54 K)).toSubmodule ≠
      lowerLieCentralSeries K (Nilp3DEx54 K) ⊤ 2 := by
  intro h
  have ha2z : (⟨0, 1, 0⟩ : Nilp3DEx54 K) ∈ (lieCenter K (Nilp3DEx54 K)).toSubmodule := by
    intro x
    ext <;> simp
  rw [h] at ha2z
  have hmem : ∀ w ∈ lowerLieCentralSeries K (Nilp3DEx54 K) ⊤ 2, w.c2 = 0 := by
    intro w hw
    change w ∈ Submodule.span K _ at hw
    induction hw using Submodule.span_induction with
    | mem _ hm => obtain ⟨_, _, _, _, rfl⟩ := hm; simp
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ ha => simp [ha]
  exact one_ne_zero (hmem ⟨0, 1, 0⟩ ha2z)

end Field

end Nilp3DEx54

/-! ### 4. Coincidence theorems (Theorem 5.4, Corollary 5.5, Example 5.6, Corollary 6.1) -/

section EqualityAndCorollaries

variable {K : Type u} {L : Type v} [Field K] [RightLeibnizRing L] [RightLeibnizAlgebra K L]

/-- Any non-abelian right Leibniz algebra is nontrivial. -/
theorem nontrivial_of_not_isAbelian (hnonab : ¬ RightLeibnizAlgebra.IsAbelian K L) :
    Nontrivial L := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact hnonab (RightLeibnizAlgebra.isAbelian_iff.mpr fun x y ↦ Subsingleton.elim _ _)

private theorem finrank_pos_of_not_isAbelian [FiniteDimensional K L]
    (hnonab : ¬ RightLeibnizAlgebra.IsAbelian K L) : 0 < Module.finrank K L :=
  Module.finrank_pos_iff.mpr (nontrivial_of_not_isAbelian hnonab)

private theorem lieCenter_finrank_eq :
    Module.finrank K (lieCenter K L) = Module.finrank K (lieCenter K L).toSubmodule :=
  (LinearEquiv.refl K (lieCenter K L)).finrank_eq

private theorem almostInner_finrank_le [FiniteDimensional K L] :
    Module.finrank K (almostInnerLieDerivSubmodule K L) ≤
      Module.finrank K (L ⧸ (lieCenter K L).toSubmodule) *
        Module.finrank K (lowerLieCentralSeries K L ⊤ 2) := by
  have hle := LinearMap.finrank_le_finrank_of_injective
    (almostInnerToHom_injective (R := K) (L := L))
  rwa [Module.finrank_linearMap] at hle

private theorem lieCentralDeriv_finrank_eq [FiniteDimensional K L] :
    Module.finrank K (lieCentralDerivSubmodule K L) =
      Module.finrank K (L ⧸ lowerLieCentralSeries K L ⊤ 2) *
        Module.finrank K (lieCenter K L) := by
  rw [(lieCentralDerivEquiv K L).finrank_eq, Module.finrank_linearMap]

/-- Characterization of when `Der_c^Lie(L) = Der_z^Lie(L)` in a finite-dimensional non-abelian
right Leibniz algebra satisfying `γ_2^Lie(L) ≤ Z(L)`. -/
theorem almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule_iff
    [FiniteDimensional K L] (hnonab : ¬ RightLeibnizAlgebra.IsAbelian K L)
    (hcent : lowerLieCentralSeries K L ⊤ 2 ≤ RightLeibnizAlgebra.center K L) :
    almostInnerLieDerivSubmodule K L = lieCentralDerivSubmodule K L ↔
      (lieCenter K L).toSubmodule = lowerLieCentralSeries K L ⊤ 2 ∧
        Nonempty (almostInnerLieDerivSubmodule K L ≃ₗ[K]
          ((L ⧸ (lieCenter K L).toSubmodule) →ₗ[K] lowerLieCentralSeries K L ⊤ 2)) := by
  have hG2Z : lowerLieCentralSeries K L ⊤ 2 ≤ (lieCenter K L).toSubmodule :=
    hcent.trans center_le_lieCenter
  constructor
  · intro heq
    have hpos : 0 < Module.finrank K L := finrank_pos_of_not_isAbelian hnonab
    have hkz : Module.finrank K (lowerLieCentralSeries K L ⊤ 2) ≤
        Module.finrank K (lieCenter K L).toSubmodule :=
      Submodule.finrank_mono hG2Z
    have hqZ : Module.finrank K (L ⧸ (lieCenter K L).toSubmodule) +
        Module.finrank K (lieCenter K L).toSubmodule = Module.finrank K L :=
      Submodule.finrank_quotient_add_finrank (lieCenter K L).toSubmodule
    have hqG2 : Module.finrank K (L ⧸ lowerLieCentralSeries K L ⊤ 2) +
        Module.finrank K (lowerLieCentralSeries K L ⊤ 2) = Module.finrank K L :=
      Submodule.finrank_quotient_add_finrank (lowerLieCentralSeries K L ⊤ 2)
    have hdimle :
        Module.finrank K (L ⧸ lowerLieCentralSeries K L ⊤ 2) *
          Module.finrank K (lieCenter K L).toSubmodule ≤
        Module.finrank K (L ⧸ (lieCenter K L).toSubmodule) *
          Module.finrank K (lowerLieCentralSeries K L ⊤ 2) := by
      rw [← lieCenter_finrank_eq, ← lieCentralDeriv_finrank_eq, ← heq]
      exact almostInner_finrank_le
    have hmul :
        Module.finrank K L * Module.finrank K (lieCenter K L).toSubmodule ≤
          Module.finrank K L * Module.finrank K (lowerLieCentralSeries K L ⊤ 2) := by
      calc
        Module.finrank K L * Module.finrank K (lieCenter K L).toSubmodule
            = (Module.finrank K (L ⧸ lowerLieCentralSeries K L ⊤ 2) +
                Module.finrank K (lowerLieCentralSeries K L ⊤ 2)) *
                Module.finrank K (lieCenter K L).toSubmodule := by rw [hqG2]
        _ = Module.finrank K (L ⧸ lowerLieCentralSeries K L ⊤ 2) *
                Module.finrank K (lieCenter K L).toSubmodule +
              Module.finrank K (lowerLieCentralSeries K L ⊤ 2) *
                Module.finrank K (lieCenter K L).toSubmodule := add_mul _ _ _
        _ ≤ Module.finrank K (L ⧸ (lieCenter K L).toSubmodule) *
                Module.finrank K (lowerLieCentralSeries K L ⊤ 2) +
              Module.finrank K (lieCenter K L).toSubmodule *
                Module.finrank K (lowerLieCentralSeries K L ⊤ 2) := by
              rw [mul_comm (Module.finrank K (lowerLieCentralSeries K L ⊤ 2))
                (Module.finrank K (lieCenter K L).toSubmodule)]
              exact Nat.add_le_add_right hdimle _
        _ = (Module.finrank K (L ⧸ (lieCenter K L).toSubmodule) +
                Module.finrank K (lieCenter K L).toSubmodule) *
                Module.finrank K (lowerLieCentralSeries K L ⊤ 2) := (add_mul _ _ _).symm
        _ = Module.finrank K L * Module.finrank K (lowerLieCentralSeries K L ⊤ 2) := by rw [hqZ]
    have hzk : Module.finrank K (lieCenter K L).toSubmodule ≤
        Module.finrank K (lowerLieCentralSeries K L ⊤ 2) :=
      Nat.le_of_mul_le_mul_left hmul hpos
    have hG2_eq_Z : lowerLieCentralSeries K L ⊤ 2 = (lieCenter K L).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hG2Z (le_antisymm hkz hzk)
    have hZ_eq_G2 : (lieCenter K L).toSubmodule = lowerLieCentralSeries K L ⊤ 2 := hG2_eq_Z.symm
    have hfin : Module.finrank K (lieCenter K L).toSubmodule =
        Module.finrank K (lowerLieCentralSeries K L ⊤ 2) :=
      (LinearEquiv.ofEq _ _ hZ_eq_G2).finrank_eq
    have hqfin : Module.finrank K (L ⧸ (lieCenter K L).toSubmodule) =
        Module.finrank K (L ⧸ lowerLieCentralSeries K L ⊤ 2) :=
      (Submodule.quotEquivOfEq _ _ hZ_eq_G2).finrank_eq
    refine ⟨hZ_eq_G2, ⟨LinearEquiv.ofInjectiveOfFinrankEq (almostInnerToHom K L)
      almostInnerToHom_injective ?_⟩⟩
    rw [heq, lieCentralDeriv_finrank_eq, Module.finrank_linearMap, lieCenter_finrank_eq, hfin,
      hqfin]
  · rintro ⟨hZ_eq_G2, ⟨e⟩⟩
    have hsub : almostInnerLieDerivSubmodule K L ≤ lieCentralDerivSubmodule K L := by
      intro d hd
      refine ⟨hd.1, ?_⟩
      rw [hZ_eq_G2]
      exact hd.range_le_lowerLieCentralSeries_two
    have hfin : Module.finrank K (lieCenter K L).toSubmodule =
        Module.finrank K (lowerLieCentralSeries K L ⊤ 2) :=
      (LinearEquiv.ofEq _ _ hZ_eq_G2).finrank_eq
    have hqfin : Module.finrank K (L ⧸ (lieCenter K L).toSubmodule) =
        Module.finrank K (L ⧸ lowerLieCentralSeries K L ⊤ 2) :=
      (Submodule.quotEquivOfEq _ _ hZ_eq_G2).finrank_eq
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    rw [e.finrank_eq, Module.finrank_linearMap, lieCentralDeriv_finrank_eq, lieCenter_finrank_eq,
      hfin, hqfin]

/-- Right Leibniz algebra equivalence form of the coincidence criterion
`Der_c^Lie(L) = Der_z^Lie(L)`. -/
theorem almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule_iff_rightLeibnizEquiv
    [FiniteDimensional K L] (hnonab : ¬ RightLeibnizAlgebra.IsAbelian K L)
    (hcent : lowerLieCentralSeries K L ⊤ 2 ≤ RightLeibnizAlgebra.center K L) :
    almostInnerLieDerivSubmodule K L = lieCentralDerivSubmodule K L ↔
      (lieCenter K L).toSubmodule = lowerLieCentralSeries K L ⊤ 2 ∧
        Nonempty (RightLeibnizEquiv K
          (almostInnerLieDerivLieSubalgebra K L
            ((lowerLieCentralSeries_three_eq_bot_iff K L).mpr (hcent.trans center_le_lieCenter)))
          (AbelianRightLeibniz
            ((L ⧸ (lieCenter K L).toSubmodule) →ₗ[K] lowerLieCentralSeries K L ⊤ 2))) := by
  have h3 : lowerLieCentralSeries K L ⊤ 3 = ⊥ :=
    (lowerLieCentralSeries_three_eq_bot_iff K L).mpr (hcent.trans center_le_lieCenter)
  rw [almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule_iff hnonab hcent]
  refine and_congr_right fun _ ↦ ⟨fun ⟨e⟩ ↦ ⟨?_⟩, fun ⟨e⟩ ↦ ⟨?_⟩⟩
  · let φ := (almostInnerLieSubalgebraLinearEquiv K L h3).trans
      (e.trans (AbelianRightLeibniz.linearEquiv K _).symm)
    exact
      { toLinearEquiv := φ
        map_lie' := fun d₁ d₂ ↦ by
          change φ ⁅d₁, d₂⁆ = 0
          rw [almostInnerLieDerivLieSubalgebra_bracket_eq_zero, map_zero] }
  · exact (almostInnerLieSubalgebraLinearEquiv K L h3).symm.trans
      (e.toLinearEquiv.trans (AbelianRightLeibniz.linearEquiv K _))

/-- When `γ_2^Lie(L) ≤ Z(L)`, `Z^Lie(L) = γ_2^Lie(L)`, and `dim Z^Lie(L) = 1`, we have
`IDer^Lie(L) = Der_z^Lie(L)`. -/
theorem innerLieDerivSubmodule_eq_lieCentralDerivSubmodule_of_finrank_eq_one
    [FiniteDimensional K L]
    (hcent : lowerLieCentralSeries K L ⊤ 2 ≤ RightLeibnizAlgebra.center K L)
    (hZ : (lieCenter K L).toSubmodule = lowerLieCentralSeries K L ⊤ 2)
    (hdim : Module.finrank K (lieCenter K L) = 1) :
    innerLieDerivSubmodule K L = lieCentralDerivSubmodule K L := by
  have hqfin : Module.finrank K (L ⧸ (lieCenter K L).toSubmodule) =
      Module.finrank K (L ⧸ lowerLieCentralSeries K L ⊤ 2) :=
    (Submodule.quotEquivOfEq _ _ hZ).finrank_eq
  refine Submodule.eq_of_le_of_finrank_eq
    (innerLieDerivSubmodule_le_lieCentralDerivSubmodule hcent) ?_
  rw [← (quotLieCenterEquivInner K L).finrank_eq, lieCentralDeriv_finrank_eq, hqfin, hdim, mul_one]

/-- In a finite-dimensional non-abelian right Leibniz algebra satisfying `γ_2^Lie(L) ≤ Z(L)` and
`dim Z^Lie(L) = 1`, `Der_c^Lie(L) = Der_z^Lie(L)` if and only if `Z^Lie(L) = γ_2^Lie(L)`. -/
theorem almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule_iff_of_finrank_eq_one
    [FiniteDimensional K L] (hnonab : ¬ RightLeibnizAlgebra.IsAbelian K L)
    (hcent : lowerLieCentralSeries K L ⊤ 2 ≤ RightLeibnizAlgebra.center K L)
    (hdim : Module.finrank K (lieCenter K L) = 1) :
    almostInnerLieDerivSubmodule K L = lieCentralDerivSubmodule K L ↔
      (lieCenter K L).toSubmodule = lowerLieCentralSeries K L ⊤ 2 := by
  constructor
  · intro heq
    exact ((almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule_iff hnonab hcent).mp heq).1
  · intro hZ
    have hinner := innerLieDerivSubmodule_eq_lieCentralDerivSubmodule_of_finrank_eq_one
      hcent hZ hdim
    refine le_antisymm ?_ ?_
    · intro d hd
      refine ⟨hd.1, ?_⟩
      rw [hZ]
      exact hd.range_le_lowerLieCentralSeries_two
    · rw [← hinner]
      exact innerLieDerivSubmodule_le_almostInnerLieDerivSubmodule hcent

end EqualityAndCorollaries

/-- The 3-dimensional right Leibniz `R`-algebra with basis `{a₁, a₂, a₃}` and bracket
`⁅a₂, a₂⁆ = ⁅a₃, a₃⁆ = a₁` (zero elsewhere), i.e.,
`⁅(x₁, x₂, x₃), (y₁, y₂, y₃)⁆ = (x₂ * y₂ + x₃ * y₃, 0, 0)`. -/
@[ext]
structure Nilp3DEx57 (R : Type u) where
  /-- Coefficient of `a₁`. -/
  c1 : R
  /-- Coefficient of `a₂`. -/
  c2 : R
  /-- Coefficient of `a₃`. -/
  c3 : R

namespace Nilp3DEx57

section CommRing

variable {R : Type u} [CommRing R]

instance instZero : Zero (Nilp3DEx57 R) := ⟨⟨0, 0, 0⟩⟩
instance instAdd : Add (Nilp3DEx57 R) :=
  ⟨fun x y ↦ ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance instNeg : Neg (Nilp3DEx57 R) := ⟨fun x ↦ ⟨-x.c1, -x.c2, -x.c3⟩⟩
instance instSub : Sub (Nilp3DEx57 R) :=
  ⟨fun x y ↦ ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
instance instSMul : SMul R (Nilp3DEx57 R) :=
  ⟨fun r x ↦ ⟨r * x.c1, r * x.c2, r * x.c3⟩⟩
instance instBracket : Bracket (Nilp3DEx57 R) (Nilp3DEx57 R) :=
  ⟨fun x y ↦ ⟨x.c2 * y.c2 + x.c3 * y.c3, 0, 0⟩⟩

@[simp] theorem zero_c1 : (0 : Nilp3DEx57 R).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Nilp3DEx57 R).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Nilp3DEx57 R).c3 = 0 := rfl
@[simp] theorem add_c1 (x y : Nilp3DEx57 R) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : Nilp3DEx57 R) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_c3 (x y : Nilp3DEx57 R) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] theorem neg_c1 (x : Nilp3DEx57 R) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : Nilp3DEx57 R) : (-x).c2 = -x.c2 := rfl
@[simp] theorem neg_c3 (x : Nilp3DEx57 R) : (-x).c3 = -x.c3 := rfl
@[simp] theorem sub_c1 (x y : Nilp3DEx57 R) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_c2 (x y : Nilp3DEx57 R) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem sub_c3 (x y : Nilp3DEx57 R) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] theorem smul_c1 (r : R) (x : Nilp3DEx57 R) : (r • x).c1 = r * x.c1 := rfl
@[simp] theorem smul_c2 (r : R) (x : Nilp3DEx57 R) : (r • x).c2 = r * x.c2 := rfl
@[simp] theorem smul_c3 (r : R) (x : Nilp3DEx57 R) : (r • x).c3 = r * x.c3 := rfl
@[simp] theorem bracket_c1 (x y : Nilp3DEx57 R) :
    ⁅x, y⁆.c1 = x.c2 * y.c2 + x.c3 * y.c3 := rfl
@[simp] theorem bracket_c2 (x y : Nilp3DEx57 R) : ⁅x, y⁆.c2 = 0 := rfl
@[simp] theorem bracket_c3 (x y : Nilp3DEx57 R) : ⁅x, y⁆.c3 = 0 := rfl

instance instAddCommGroup : AddCommGroup (Nilp3DEx57 R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRightLeibnizRing : RightLeibnizRing (Nilp3DEx57 R) where
  add_lie _ _ _ := by ext <;> simp [add_mul, add_add_add_comm]
  lie_add _ _ _ := by ext <;> simp [mul_add, add_add_add_comm]
  lie_leibniz _ _ _ := by ext <;> simp

instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (Nilp3DEx57 R) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  smul_lie _ _ _ := by ext <;> simp [mul_add, mul_assoc]
  lie_smul _ _ _ := by ext <;> simp [mul_add, mul_left_comm]

instance instNontrivial [Nontrivial R] : Nontrivial (Nilp3DEx57 R) :=
  ⟨⟨⟨1, 0, 0⟩, 0, fun h ↦ one_ne_zero (congrArg c1 h)⟩⟩

@[simp] theorem lieBracket_c1 (x y : Nilp3DEx57 R) :
    (lieBracket x y).c1 = 2 * (x.c2 * y.c2 + x.c3 * y.c3) := by
  change x.c2 * y.c2 + x.c3 * y.c3 + (y.c2 * x.c2 + y.c3 * x.c3) =
    2 * (x.c2 * y.c2 + x.c3 * y.c3)
  ring

@[simp] theorem lieBracket_c2 (x y : Nilp3DEx57 R) : (lieBracket x y).c2 = 0 := by
  rw [lieBracket_def]; simp

@[simp] theorem lieBracket_c3 (x y : Nilp3DEx57 R) : (lieBracket x y).c3 = 0 := by
  rw [lieBracket_def]; simp

/-- Linear equivalence between `Nilp3DEx57 R` and `Fin 3 → R`. -/
def linearEquivFin3 : Nilp3DEx57 R ≃ₗ[R] (Fin 3 → R) where
  toFun x i := match i with | 0 => x.c1 | 1 => x.c2 | 2 => x.c3
  map_add' x y := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' r x := funext fun i ↦ by fin_cases i <;> rfl
  invFun f := ⟨f 0, f 1, f 2⟩
  left_inv x := by ext <;> rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl

/-- Over any nontrivial commutative ring `R`, `Nilp3DEx57 R` is non-abelian. -/
theorem not_isAbelian [Nontrivial R] : ¬ RightLeibnizAlgebra.IsAbelian R (Nilp3DEx57 R) := by
  rw [RightLeibnizAlgebra.isAbelian_iff]
  push Not
  exact ⟨⟨0, 1, 0⟩, ⟨0, 1, 0⟩, fun h ↦ one_ne_zero (α := R) (by simpa using congrArg c1 h)⟩

/-- `Nilp3DEx57 R` satisfies `γ_2^Lie ≤ Z` over any commutative ring `R`. -/
theorem lowerLieCentralSeries_two_le_center :
    lowerLieCentralSeries R (Nilp3DEx57 R) ⊤ 2 ≤ RightLeibnizAlgebra.center R (Nilp3DEx57 R) := by
  rw [lowerLieCentralSeries_two_le_iff]
  intro x y
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩ <;> ext <;> simp

end CommRing

section Field

variable {K : Type u} [Field K]

instance instFiniteDimensional : FiniteDimensional K (Nilp3DEx57 K) :=
  Module.Finite.equiv (linearEquivFin3 (R := K)).symm

/-- Over a field `K` with `(2 : K) ≠ 0`, `z ∈ Z^Lie(Nilp3DEx57 K)` if and only if
`z.c2 = 0 ∧ z.c3 = 0`. -/
theorem mem_lieCenter_iff (h2 : (2 : K) ≠ 0) {z : Nilp3DEx57 K} :
    z ∈ lieCenter K (Nilp3DEx57 K) ↔ z.c2 = 0 ∧ z.c3 = 0 := by
  refine ⟨fun hz ↦ ⟨?_, ?_⟩, fun ⟨hz2, hz3⟩ x ↦ ?_⟩
  · have h := congrArg c1 (hz ⟨0, 1, 0⟩)
    simp only [lieBracket_c1, zero_c1, one_mul, zero_mul, add_zero, mul_eq_zero] at h
    exact h.resolve_left h2
  · have h := congrArg c1 (hz ⟨0, 0, 1⟩)
    simp only [lieBracket_c1, zero_c1, zero_mul, one_mul, zero_add, mul_eq_zero] at h
    exact h.resolve_left h2
  · ext <;> simp [hz2, hz3]

/-- Over a field `K` with `(2 : K) ≠ 0`, `Z^Lie(Nilp3DEx57 K) = γ_2^Lie(Nilp3DEx57 K)`. -/
theorem lieCenter_eq_lowerLieCentralSeries_two (h2 : (2 : K) ≠ 0) :
    (lieCenter K (Nilp3DEx57 K)).toSubmodule =
      lowerLieCentralSeries K (Nilp3DEx57 K) ⊤ 2 := by
  refine le_antisymm (fun z hz ↦ ?_)
    (lowerLieCentralSeries_two_le_center.trans center_le_lieCenter)
  obtain ⟨hz2, hz3⟩ := (mem_lieCenter_iff h2).mp hz
  have hrep : z = lieBracket (⟨0, z.c1 * (2 : K)⁻¹, 0⟩ : Nilp3DEx57 K) ⟨0, 1, 0⟩ := by
    ext
    · simp only [lieBracket_c1, zero_mul, add_zero]
      rw [mul_one, mul_left_comm, mul_inv_cancel₀ h2, mul_one]
    · simp [hz2]
    · simp [hz3]
  rw [hrep]
  exact lieBracket_mem_lowerLieCentralSeries_two K (Nilp3DEx57 K) _ _

/-- Linear equivalence `lieCenter K (Nilp3DEx57 K) ≃ₗ[K] K` when `(2 : K) ≠ 0`. -/
def lieCenterEquiv (h2 : (2 : K) ≠ 0) : lieCenter K (Nilp3DEx57 K) ≃ₗ[K] K where
  toFun z := z.1.c1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨⟨a, 0, 0⟩, (mem_lieCenter_iff h2).mpr ⟨rfl, rfl⟩⟩
  left_inv z := by
    obtain ⟨hz2, hz3⟩ := (mem_lieCenter_iff h2).mp z.2
    exact Subtype.ext (by ext <;> simp [hz2, hz3])
  right_inv _ := rfl

/-- Over a field `K` with `(2 : K) ≠ 0`, `dim Z^Lie(Nilp3DEx57 K) = 1`. -/
theorem finrank_lieCenter_eq_one (h2 : (2 : K) ≠ 0) :
    Module.finrank K (lieCenter K (Nilp3DEx57 K)) = 1 := by
  rw [(lieCenterEquiv h2).finrank_eq, Module.finrank_self]

/-- Over a field `K` with `(2 : K) ≠ 0`, `Nilp3DEx57 K` satisfies
`Der_c^Lie = Der_z^Lie`. -/
theorem almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule (h2 : (2 : K) ≠ 0) :
    almostInnerLieDerivSubmodule K (Nilp3DEx57 K) =
      lieCentralDerivSubmodule K (Nilp3DEx57 K) :=
  (almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule_iff_of_finrank_eq_one
    (not_isAbelian (R := K)) lowerLieCentralSeries_two_le_center
    (finrank_lieCenter_eq_one h2)).mpr (lieCenter_eq_lowerLieCentralSeries_two h2)

end Field

end Nilp3DEx57

section Corollary61

variable {K : Type u} {L : Type v} [Field K] [RightLeibnizRing L] [RightLeibnizAlgebra K L]

/-- Over a field `K`, in a finite-dimensional non-abelian right Leibniz algebra satisfying
`γ_2^Lie(L) ≤ Z(L)` and `dim Z^Lie(L) = 1`, we have
`Der_c^Lie(L) = Der^Lie(L) ∩ Γ^Lie(L)` if and only if `Z^Lie(L) = γ_2^Lie(L)`. -/
theorem almostInnerLieDerivSubmodule_eq_lieDeriv_inf_lieCentroid_iff
    [FiniteDimensional K L] (hnonab : ¬ RightLeibnizAlgebra.IsAbelian K L)
    (hcent : lowerLieCentralSeries K L ⊤ 2 ≤ RightLeibnizAlgebra.center K L)
    (hdim : Module.finrank K (lieCenter K L) = 1) :
    almostInnerLieDerivSubmodule K L = lieDerivSubmodule K L ⊓ lieCentroidSubmodule K L ↔
      (lieCenter K L).toSubmodule = lowerLieCentralSeries K L ⊤ 2 := by
  rw [← lieCentralDerivSubmodule_eq_inf]
  exact almostInnerLieDerivSubmodule_eq_lieCentralDerivSubmodule_iff_of_finrank_eq_one
    hnonab hcent hdim

end Corollary61

end Papers.arxiv_2107_08210
