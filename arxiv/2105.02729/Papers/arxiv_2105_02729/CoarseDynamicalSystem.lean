module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najmeh Khajoei, "Unified dynamical systems
   on coarse spaces", arXiv:2105.02729v1, https://arxiv.org/abs/2105.02729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Coarse.CoarseGroup
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Coarse Dynamical Systems, Coarse Conjugacy, and Coarse Orbits

This module formalizes coarse dynamical systems with coarse time, unified dynamical systems,
sub-coarse dynamical systems, coarse conjugacy, and coarse orbits from Najmeh Khajoei, *Unified
dynamical systems on coarse spaces* (`arXiv:2105.02729v1`, 2021), under standard Lean axioms.

## Main declarations

- `CoarseDynamicalSystem`: coarse dynamical system on a nonempty coarse space acted on by a left
  coarse group via asymorphisms, with `toMulAction`, `ofMulAction`, `trivial`, and inverse laws.
- `UnifiedDynamicalSystemInt`, `UnifiedDynamicalSystemReal`: unified dynamical systems with metric
  coarse time groups `Multiplicative ℤ` and `Multiplicative ℝ`, translation examples, and the
  explicit metric coarse equivalence between `ℤ` and `ℝ` via `Int.cast` and `Int.floor`.
- `CoarseDynamicalSystem.restrict`: sub-coarse dynamical system on a nonempty `H`-invariant subset
  and subgroup endowed with subspace coarse structures.
- `IsCoarseConjugate`, `CoarseConjugate`: coarse conjugacy and its reflexivity, symmetry, and
  transitivity.
- `CoarseDynamicalSystem.coarseOrbit`, `IsCoarseConjugate.image_coarseOrbit`: coarse orbits and
  their preservation under coarse conjugacy.
- `exists_coarseDynamicalSystem_orbit_op_not_wellDefined`, `not_exists_orbitDiv_sym3`,
  `CoarseDynamicalSystem.orbit_div_wellDefined_iff_normal`,
  `CoarseDynamicalSystem.orbit_div_wellDefined_of_free`: counterexample on `Equiv.Perm (Fin 3)`
  acting on `Fin 3` and the exact normal-stabilizer characterization for the orbit division rule.

## Source correspondence

- Definition 3.1 (`\label{n2}`, `main.tex:236-241`): `CoarseDynamicalSystem`,
  `CoarseDynamicalSystem.evol_one_apply`, `CoarseDynamicalSystem.evol_mul_comp`,
  `CoarseDynamicalSystem.evol_inv`.
- Remark 3.2(i) (`main.tex:243-251`): `UnifiedDynamicalSystemInt`, `UnifiedDynamicalSystemReal`,
  `isBornologous_intCast_real`, `isBornologous_intFloor_real`,
  `isCoarselyClose_intFloor_comp_intCast`, `isCoarselyClose_intCast_comp_intFloor`,
  `isCoarseEquiv_intCast_metricGroup`, `isCoarselyEquivalent_int_real_metricGroup`,
  `isCoarselyEquivalent_metricCoarseInt_real`.
- Remark 3.2(ii) (`main.tex:252-254`): `CoarseDynamicalSystem.restrict`,
  `CoarseDynamicalSystem.restrict_evol_apply`.
- Definition 3.3 (`\label{n1}`, `main.tex:256-266`): `IsCoarseConjugate`,
  `isCoarseConjugate_iff_comp`, `isCoarseConjugate_mk_mulEquiv_iff`, `CoarseConjugate`,
  `coarseConjugate_iff_equiv`.
- Theorem 3.4 (`main.tex:271-282`): `IsCoarseConjugate.refl`, `IsCoarseConjugate.symm`,
  `IsCoarseConjugate.trans`, `CoarseConjugate.refl`, `CoarseConjugate.symm`,
  `CoarseConjugate.trans`.
- Definition 3.5 (`main.tex:284-286`): `CoarseDynamicalSystem.coarseOrbit`,
  `CoarseDynamicalSystem.mem_coarseOrbit_iff`, `CoarseDynamicalSystem.self_mem_coarseOrbit`.
- Theorem 3.6 (`main.tex:289-294`): `IsCoarseConjugate.image_coarseOrbit`.
- Prose remark after Definition 3.5 (`main.tex:287`):
  `exists_coarseDynamicalSystem_orbit_op_not_wellDefined`, `not_exists_orbitDiv_sym3`,
  `CoarseDynamicalSystem.orbit_div_wellDefined_iff_normal`,
  `CoarseDynamicalSystem.orbit_div_wellDefined_of_normal`,
  `CoarseDynamicalSystem.orbit_div_wellDefined_of_free`,
  `CoarseDynamicalSystem.exists_orbitDiv_of_normal`.

## Formalization notes

- In Theorem 3.4(ii) (`main.tex:274`), the codomain of `(k ∘ f, l ∘ h)` is printed as `\tilde{M}`
  instead of `\bar{M}`; `IsCoarseConjugate.trans` states the intended codomain `S₃`.
- In the prose after Definition 3.5 (`main.tex:287`), the orbit operation
  `φ^g(m) * φ^{k⁻¹}(m) = φ^{g * k⁻¹}(m)` is claimed to be well-defined in general. It is
  well-defined if and only if the stabilizer of `m` is a normal subgroup of `G`
  (`CoarseDynamicalSystem.orbit_div_wellDefined_iff_normal`), and fails for `Equiv.Perm (Fin 3)`
  acting on `Fin 3` (`exists_coarseDynamicalSystem_orbit_op_not_wellDefined`,
  `not_exists_orbitDiv_sym3`).
-/

public section

namespace Papers.arxiv_2105_02729

open CoarseSpace Set

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ### 1. Coarse Dynamical Systems -/

section CoarseDynamicalSystemDefs

/-- A **coarse dynamical system with coarse time**: a nonempty coarse space `M`, a left coarse
group `G`, and a group action `evol : G → (M ≃ M)` by asymorphisms of `M`. -/
structure CoarseDynamicalSystem (M : Type u) (G : Type v)
    [CoarseSpace M] [Group G] [CoarseSpace G] [IsLeftGroupCoarse G] where
  /-- The underlying coarse space `M` is nonempty. -/
  nonempty : Nonempty M
  /-- The coarse evolution operator `φ^g : M ≃ M` for each `g : G`. -/
  evol : G → (M ≃ M)
  /-- Each evolution operator `φ^g` is an asymorphism of `M`. -/
  isAsymorphism_evol : ∀ g : G, IsAsymorphism (evol g)
  /-- Composition law `φ^{g₁} ∘ φ^{g₂} = φ^{g₁ * g₂}`. -/
  evol_mul : ∀ (g₁ g₂ : G) (m : M), evol g₁ (evol g₂ m) = evol (g₁ * g₂) m
  /-- Identity law `φ^1 = id_M`. -/
  evol_one : evol 1 = Equiv.refl M

variable {M : Type u} {G : Type v}
variable [CoarseSpace M] [Group G] [CoarseSpace G] [IsLeftGroupCoarse G]

/-- Extensionality for coarse dynamical systems: two systems with the same pointwise evolution
operators are equal. -/
@[ext]
theorem CoarseDynamicalSystem.ext {S₁ S₂ : CoarseDynamicalSystem M G}
    (h : ∀ (g : G) (m : M), S₁.evol g m = S₂.evol g m) : S₁ = S₂ := by
  cases S₁
  cases S₂
  congr
  funext g
  exact Equiv.ext (h g)

/-- The identity element of `G` acts as the identity map on `M`. -/
@[simp]
theorem CoarseDynamicalSystem.evol_one_apply (S : CoarseDynamicalSystem M G) (m : M) :
    S.evol 1 m = m := by
  rw [S.evol_one]
  rfl

/-- Function-composition form of the evolution law: `φ^{g₁} ∘ φ^{g₂} = φ^{g₁ * g₂}`. -/
theorem CoarseDynamicalSystem.evol_mul_comp (S : CoarseDynamicalSystem M G) (g₁ g₂ : G) :
    (S.evol g₁ : M → M) ∘ (S.evol g₂ : M → M) = S.evol (g₁ * g₂) := by
  funext m
  exact S.evol_mul g₁ g₂ m

/-- Equivalence-composition form of the evolution law: `(φ^{g₂}).trans (φ^{g₁}) = φ^{g₁ * g₂}`. -/
theorem CoarseDynamicalSystem.evol_mul_trans (S : CoarseDynamicalSystem M G) (g₁ g₂ : G) :
    (S.evol g₂).trans (S.evol g₁) = S.evol (g₁ * g₂) := by
  ext m
  exact S.evol_mul g₁ g₂ m

/-- Left cancellation `φ^{g⁻¹} (φ^g m) = m`. -/
@[simp]
theorem CoarseDynamicalSystem.evol_inv_mul_cancel (S : CoarseDynamicalSystem M G)
    (g : G) (m : M) : S.evol g⁻¹ (S.evol g m) = m := by
  rw [S.evol_mul, inv_mul_cancel, S.evol_one_apply]

/-- Right cancellation `φ^g (φ^{g⁻¹} m) = m`. -/
@[simp]
theorem CoarseDynamicalSystem.evol_mul_inv_cancel (S : CoarseDynamicalSystem M G)
    (g : G) (m : M) : S.evol g (S.evol g⁻¹ m) = m := by
  rw [S.evol_mul, mul_inv_cancel, S.evol_one_apply]

/-- The inverse of `φ^g` is `φ^{g⁻¹}`. -/
@[simp]
theorem CoarseDynamicalSystem.evol_inv (S : CoarseDynamicalSystem M G) (g : G) :
    (S.evol g).symm = S.evol g⁻¹ := by
  ext m
  apply (S.evol g).injective
  simp

/-- Applying `(φ^g)⁻¹` equals applying `φ^{g⁻¹}`. -/
theorem CoarseDynamicalSystem.evol_inv_apply (S : CoarseDynamicalSystem M G) (g : G) (m : M) :
    (S.evol g).symm m = S.evol g⁻¹ m := by
  rw [S.evol_inv]

/-- A coarse dynamical system induces a `MulAction G M`. -/
@[instance_reducible]
def CoarseDynamicalSystem.toMulAction (S : CoarseDynamicalSystem M G) : MulAction G M where
  smul g m := S.evol g m
  one_smul m := S.evol_one_apply m
  mul_smul g₁ g₂ m := (S.evol_mul g₁ g₂ m).symm

/-- Action formula for `CoarseDynamicalSystem.toMulAction`. -/
theorem CoarseDynamicalSystem.toMulAction_smul (S : CoarseDynamicalSystem M G) (g : G) (m : M) :
    @HSMul.hSMul G M M (@instHSMul G M S.toMulAction.toSMul) g m = S.evol g m := by
  rfl

/-- Construct a coarse dynamical system from a `MulAction G M` whose permutations are
asymorphisms. -/
def CoarseDynamicalSystem.ofMulAction [hM : Nonempty M] [MulAction G M]
    (hasym : ∀ g : G, IsAsymorphism (MulAction.toPerm g : M ≃ M)) :
    CoarseDynamicalSystem M G where
  nonempty := hM
  evol g := MulAction.toPerm g
  isAsymorphism_evol := hasym
  evol_mul g₁ g₂ m := by
    simp [MulAction.toPerm_apply, mul_smul]
  evol_one := by
    ext m
    simp [MulAction.toPerm_apply]

/-- Evaluation of the evolution operator of `CoarseDynamicalSystem.ofMulAction`. -/
@[simp]
theorem CoarseDynamicalSystem.ofMulAction_evol_apply [Nonempty M] [MulAction G M]
    (hasym : ∀ g : G, IsAsymorphism (MulAction.toPerm g : M ≃ M)) (g : G) (m : M) :
    (CoarseDynamicalSystem.ofMulAction hasym).evol g m = g • m := by
  rfl

/-- The trivial coarse dynamical system on a nonempty coarse space `M` and left coarse group `G`,
where every element of `G` acts as the identity. -/
def CoarseDynamicalSystem.trivial [hM : Nonempty M] : CoarseDynamicalSystem M G where
  nonempty := hM
  evol _ := Equiv.refl M
  isAsymorphism_evol _ := IsAsymorphism.refl M
  evol_mul _ _ _ := rfl
  evol_one := rfl

/-- Evaluation of the trivial coarse dynamical system. -/
@[simp]
theorem CoarseDynamicalSystem.trivial_evol [Nonempty M] (g : G) :
    (CoarseDynamicalSystem.trivial (M := M) (G := G)).evol g = Equiv.refl M := by
  rfl

end CoarseDynamicalSystemDefs

/-! ### 2. Unified Dynamical Systems and Metric Coarse Equivalence of `ℤ` and `ℝ` -/

section UnifiedDynamicalSystems

/-- Pullback of a coarse structure on `A` along `Multiplicative.toAdd : Multiplicative A → A`. -/
@[instance_reducible]
def coarseSpaceMultiplicative (A : Type u) [CoarseSpace A] : CoarseSpace (Multiplicative A) :=
  CoarseSpace.comap Multiplicative.toAdd ‹CoarseSpace A›

/-- Characterization of controlled relations on `coarseSpaceMultiplicative A`. -/
theorem isControlled_coarseSpaceMultiplicative_iff {A : Type u} [CoarseSpace A]
    {E : SetRel (Multiplicative A) (Multiplicative A)} :
    @IsControlled (Multiplicative A) (coarseSpaceMultiplicative A) E ↔
      IsControlled (Prod.map Multiplicative.toAdd Multiplicative.toAdd '' E) := by
  change @IsControlled (Multiplicative A) (CoarseSpace.comap Multiplicative.toAdd _) E ↔ _
  exact CoarseSpace.isControlled_comap_iff

/-- `Multiplicative.toAdd` is an asymorphism between `coarseSpaceMultiplicative A` and `A`. -/
theorem isAsymorphism_multiplicativeToAdd (A : Type u) [CoarseSpace A] :
    @IsAsymorphism (Multiplicative A) A (coarseSpaceMultiplicative A) ‹CoarseSpace A›
      Multiplicative.toAdd := by
  let _ : CoarseSpace (Multiplicative A) := coarseSpaceMultiplicative A
  exact isAsymorphism_iff_eq_comap.mpr rfl

/-- Pulling back a left additive coarse group structure along `Multiplicative.toAdd` yields a left
multiplicative coarse group structure on `Multiplicative A`. -/
theorem isLeftGroupCoarse_coarseSpaceMultiplicative {A : Type u} [AddGroup A] [CoarseSpace A]
    [IsLeftAddGroupCoarse A] :
    @IsLeftGroupCoarse (Multiplicative A) _ (coarseSpaceMultiplicative A) := by
  let _ : CoarseSpace (Multiplicative A) := coarseSpaceMultiplicative A
  refine ⟨fun E hE ↦ ?_⟩
  rw [isControlled_coarseSpaceMultiplicative_iff] at hE ⊢
  refine (IsLeftAddGroupCoarse.left_add_controlled hE).mono ?_
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  rw [mem_leftTranslateRel_iff] at hxy
  obtain ⟨g, ⟨a, b⟩, hab, hEq⟩ := hxy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  rw [mem_leftAddTranslateRel_iff]
  refine ⟨Multiplicative.toAdd g, (Multiplicative.toAdd a, Multiplicative.toAdd b),
    ⟨(a, b), hab, rfl⟩, ?_⟩
  simp

/-- The metric coarse structure on `Multiplicative ℤ` pulled back from `ofPseudoMetricSpace ℤ`. -/
@[instance_reducible]
def metricCoarseInt : CoarseSpace (Multiplicative ℤ) :=
  @coarseSpaceMultiplicative ℤ (ofPseudoMetricSpace ℤ)

/-- `Multiplicative ℤ` with `metricCoarseInt` is a left coarse group. -/
theorem isLeftGroupCoarse_metricCoarseInt :
    @IsLeftGroupCoarse (Multiplicative ℤ) _ metricCoarseInt := by
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  have _ : IsLeftAddGroupCoarse ℤ := isLeftAddGroupCoarse_ofPseudoMetricSpace dist_add_left
  exact isLeftGroupCoarse_coarseSpaceMultiplicative

/-- The metric coarse structure on `Multiplicative ℝ` pulled back from `ofPseudoMetricSpace ℝ`. -/
@[instance_reducible]
def metricCoarseReal : CoarseSpace (Multiplicative ℝ) :=
  @coarseSpaceMultiplicative ℝ (ofPseudoMetricSpace ℝ)

/-- `Multiplicative ℝ` with `metricCoarseReal` is a left coarse group. -/
theorem isLeftGroupCoarse_metricCoarseReal :
    @IsLeftGroupCoarse (Multiplicative ℝ) _ metricCoarseReal := by
  let _ : CoarseSpace ℝ := ofPseudoMetricSpace ℝ
  have _ : IsLeftAddGroupCoarse ℝ := isLeftAddGroupCoarse_ofPseudoMetricSpace dist_add_left
  exact isLeftGroupCoarse_coarseSpaceMultiplicative

/-- A **unified dynamical system** with discrete coarse time `ℤ` equipped with its metric coarse
structure. -/
abbrev UnifiedDynamicalSystemInt (M : Type u) [CoarseSpace M] :=
  @CoarseDynamicalSystem M (Multiplicative ℤ) _ _ metricCoarseInt
    isLeftGroupCoarse_metricCoarseInt

/-- A **unified dynamical system** with continuous coarse time `ℝ` equipped with its metric coarse
structure. -/
abbrev UnifiedDynamicalSystemReal (M : Type u) [CoarseSpace M] :=
  @CoarseDynamicalSystem M (Multiplicative ℝ) _ _ metricCoarseReal
    isLeftGroupCoarse_metricCoarseReal

private theorem isBornologous_add_left_metric {A : Type*} [AddGroup A] [PseudoMetricSpace A]
    (hinv : ∀ a x y : A, dist (a + x) (a + y) = dist x y) (a : A) :
    @IsBornologous A A (ofPseudoMetricSpace A) (ofPseudoMetricSpace A) (a + ·) := by
  rw [isBornologous_ofPseudoMetricSpace_iff]
  intro R hR
  exact ⟨R, hR, fun x x' hxx' ↦ by rwa [hinv]⟩

/-- The canonical integer translation action on `(ℤ, ofPseudoMetricSpace ℤ)` as a non-degenerate
`UnifiedDynamicalSystemInt`. -/
def intTranslationSystem : @UnifiedDynamicalSystemInt ℤ (ofPseudoMetricSpace ℤ) :=
  @CoarseDynamicalSystem.mk ℤ (Multiplicative ℤ) (ofPseudoMetricSpace ℤ) _ metricCoarseInt
    isLeftGroupCoarse_metricCoarseInt
    ⟨0⟩
    (fun g ↦ Equiv.addLeft (Multiplicative.toAdd g))
    (fun g ↦ by
      let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
      rw [isAsymorphism_iff]
      refine ⟨isBornologous_add_left_metric dist_add_left _, ?_⟩
      simpa [Equiv.addLeft_symm] using
        isBornologous_add_left_metric dist_add_left (-(Multiplicative.toAdd g)))
    (fun g₁ g₂ m ↦ by simp)
    (by ext m; simp)

/-- Evaluation of `intTranslationSystem`. -/
@[simp]
theorem intTranslationSystem_evol_apply (g : Multiplicative ℤ) (m : ℤ) :
    (@CoarseDynamicalSystem.evol ℤ (Multiplicative ℤ) (ofPseudoMetricSpace ℤ) _
      metricCoarseInt isLeftGroupCoarse_metricCoarseInt intTranslationSystem g) m =
      Multiplicative.toAdd g + m := by
  rfl

/-- The canonical real translation flow on `(ℝ, ofPseudoMetricSpace ℝ)` as a non-degenerate
`UnifiedDynamicalSystemReal`. -/
def realTranslationSystem : @UnifiedDynamicalSystemReal ℝ (ofPseudoMetricSpace ℝ) :=
  @CoarseDynamicalSystem.mk ℝ (Multiplicative ℝ) (ofPseudoMetricSpace ℝ) _ metricCoarseReal
    isLeftGroupCoarse_metricCoarseReal
    ⟨0⟩
    (fun g ↦ Equiv.addLeft (Multiplicative.toAdd g))
    (fun g ↦ by
      let _ : CoarseSpace ℝ := ofPseudoMetricSpace ℝ
      rw [isAsymorphism_iff]
      refine ⟨isBornologous_add_left_metric dist_add_left _, ?_⟩
      simpa [Equiv.addLeft_symm] using
        isBornologous_add_left_metric dist_add_left (-(Multiplicative.toAdd g)))
    (fun g₁ g₂ m ↦ by simp)
    (by ext m; simp)

/-- Evaluation of `realTranslationSystem`. -/
@[simp]
theorem realTranslationSystem_evol_apply (g : Multiplicative ℝ) (m : ℝ) :
    (@CoarseDynamicalSystem.evol ℝ (Multiplicative ℝ) (ofPseudoMetricSpace ℝ) _
      metricCoarseReal isLeftGroupCoarse_metricCoarseReal realTranslationSystem g) m =
      Multiplicative.toAdd g + m := by
  rfl

/-- The inclusion `Int.cast : ℤ → ℝ` is bornologous for the metric coarse structures on `ℤ` and
`ℝ`. -/
theorem isBornologous_intCast_real :
    @IsBornologous ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ) Int.cast := by
  rw [isBornologous_ofPseudoMetricSpace_iff]
  intro R hR
  exact ⟨R, hR, fun x x' hxx' ↦ by simpa [Int.dist_cast_real] using hxx'⟩

/-- The floor map `Int.floor : ℝ → ℤ` is bornologous for the metric coarse structures on `ℝ` and
`ℤ`. -/
theorem isBornologous_intFloor_real :
    @IsBornologous ℝ ℤ (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace ℤ) Int.floor := by
  rw [isBornologous_ofPseudoMetricSpace_iff]
  intro R hR
  refine ⟨R + 1, by linarith, fun x x' hxx' ↦ ?_⟩
  rw [Int.dist_eq, abs_le]
  rw [Real.dist_eq, abs_le] at hxx'
  have hx1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hx2 : x - 1 < (⌊x⌋ : ℝ) := Int.sub_one_lt_floor x
  have hx'1 : (⌊x'⌋ : ℝ) ≤ x' := Int.floor_le x'
  have hx'2 : x' - 1 < (⌊x'⌋ : ℝ) := Int.sub_one_lt_floor x'
  constructor <;> linarith

/-- `Int.floor ∘ Int.cast` is coarsely close to `id` on `(ℤ, ofPseudoMetricSpace ℤ)`. -/
theorem isCoarselyClose_intFloor_comp_intCast :
    @IsCoarselyClose ℤ ℤ (ofPseudoMetricSpace ℤ)
      (Int.floor ∘ (Int.cast : ℤ → ℝ)) id := by
  have hcomp : Int.floor ∘ (Int.cast : ℤ → ℝ) = id := by
    funext n
    simp
  rw [hcomp]
  exact @IsCoarselyClose.refl ℤ ℤ (ofPseudoMetricSpace ℤ) id

/-- `Int.cast ∘ Int.floor` is coarsely close to `id` on `(ℝ, ofPseudoMetricSpace ℝ)`. -/
theorem isCoarselyClose_intCast_comp_intFloor :
    @IsCoarselyClose ℝ ℝ (ofPseudoMetricSpace ℝ)
      ((Int.cast : ℤ → ℝ) ∘ Int.floor) id :=
  CoarseSpace.isCoarselyClose_intCast_floor_id_real

/-- `Int.cast : ℤ → ℝ` is a coarse equivalence between `ℤ` and `ℝ` endowed with their metric-group
coarse structures. -/
theorem isCoarseEquiv_intCast_metricGroup :
    @IsCoarseEquiv ℤ ℝ
      (ofAddGroupIdealLeft (AddGroupIdeal.ofPseudoMetric (G := ℤ) dist_add_left))
      (ofAddGroupIdealLeft (AddGroupIdeal.ofPseudoMetric (G := ℝ) dist_add_left))
      Int.cast := by
  rw [ofAddGroupIdealLeft_ofPseudoMetric_eq (G := ℤ) dist_add_left,
    ofAddGroupIdealLeft_ofPseudoMetric_eq (G := ℝ) dist_add_left]
  exact ⟨isBornologous_intCast_real, Int.floor, isBornologous_intFloor_real,
    isCoarselyClose_intFloor_comp_intCast, isCoarselyClose_intCast_comp_intFloor⟩

/-- `ℤ` and `ℝ` are coarsely equivalent as metric coarse groups. -/
theorem isCoarselyEquivalent_int_real_metricGroup :
    @IsCoarselyEquivalent ℤ ℝ
      (ofAddGroupIdealLeft (AddGroupIdeal.ofPseudoMetric (G := ℤ) dist_add_left))
      (ofAddGroupIdealLeft (AddGroupIdeal.ofPseudoMetric (G := ℝ) dist_add_left)) :=
  ⟨Int.cast, isCoarseEquiv_intCast_metricGroup⟩

/-- `(Multiplicative ℤ, metricCoarseInt)` and `(Multiplicative ℝ, metricCoarseReal)` are coarsely
equivalent. -/
theorem isCoarselyEquivalent_metricCoarseInt_real :
    @IsCoarselyEquivalent (Multiplicative ℤ) (Multiplicative ℝ)
      metricCoarseInt metricCoarseReal := by
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  let _ : CoarseSpace ℝ := ofPseudoMetricSpace ℝ
  let _ : CoarseSpace (Multiplicative ℤ) := metricCoarseInt
  let _ : CoarseSpace (Multiplicative ℝ) := metricCoarseReal
  have h1 : IsCoarselyEquivalent (Multiplicative ℤ) ℤ :=
    (isAsymorphism_multiplicativeToAdd ℤ).isAsymorphic.isCoarselyEquivalent
  have h2 : IsCoarselyEquivalent ℤ ℝ := isCoarselyEquivalent_int_real
  have h3 : IsCoarselyEquivalent ℝ (Multiplicative ℝ) :=
    (isAsymorphism_multiplicativeToAdd ℝ).symm.isAsymorphic.isCoarselyEquivalent
  exact h1.trans (h2.trans h3)

end UnifiedDynamicalSystems

/-! ### 3. Sub-Coarse Dynamical Systems -/

section SubCoarseDynamicalSystem

variable {M : Type u} {G : Type v}
variable [CoarseSpace M] [Group G] [CoarseSpace G] [IsLeftGroupCoarse G]

private theorem isBornologous_restrict_equiv {N : Set M} {e : M ≃ M}
    (he : IsBornologous e) (hN : ∀ m ∈ N, e m ∈ N) :
    IsBornologous (fun x : N ↦ (⟨e x.1, hN x.1 x.2⟩ : N)) := by
  intro E hE
  rw [isControlled_subtype_iff] at hE ⊢
  refine (he hE).mono ?_
  rintro _ ⟨⟨a, b⟩, ⟨⟨x, y⟩, hxy, h1⟩, rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  exact ⟨(x.1, y.1), ⟨(x, y), hxy, rfl⟩, rfl⟩

/-- The **sub-coarse dynamical system** obtained by restricting a coarse dynamical system `S` to a
nonempty `H`-invariant subset `N ⊆ M` and a subgroup `H ≤ G` with subspace coarse structures. -/
def CoarseDynamicalSystem.restrict (S : CoarseDynamicalSystem M G)
    (N : Set M) (H : Subgroup G) (hNne : N.Nonempty)
    (hinv : ∀ h ∈ H, ∀ m ∈ N, S.evol h m ∈ N) :
    CoarseDynamicalSystem N H where
  nonempty := hNne.to_subtype
  evol h :=
    { toFun := fun m ↦ ⟨S.evol h.1 m.1, hinv h.1 h.2 m.1 m.2⟩
      invFun := fun m ↦ ⟨S.evol h.1⁻¹ m.1, hinv h.1⁻¹ (H.inv_mem h.2) m.1 m.2⟩
      left_inv := fun m ↦ Subtype.ext (S.evol_inv_mul_cancel h.1 m.1)
      right_inv := fun m ↦ Subtype.ext (S.evol_mul_inv_cancel h.1 m.1) }
  isAsymorphism_evol h := by
    rw [isAsymorphism_iff]
    refine ⟨isBornologous_restrict_equiv (S.isAsymorphism_evol h.1).isBornologous (hinv h.1 h.2),
      ?_⟩
    have hsymm : IsBornologous (S.evol h.1⁻¹ : M → M) :=
      (S.isAsymorphism_evol h.1⁻¹).isBornologous
    exact isBornologous_restrict_equiv hsymm (hinv h.1⁻¹ (H.inv_mem h.2))
  evol_mul h₁ h₂ m := Subtype.ext (S.evol_mul h₁.1 h₂.1 m.1)
  evol_one := by
    ext m
    exact S.evol_one_apply m.1

/-- Evaluation of the restricted evolution operator on a sub-coarse dynamical system. -/
@[simp]
theorem CoarseDynamicalSystem.restrict_evol_apply (S : CoarseDynamicalSystem M G)
    (N : Set M) (H : Subgroup G) (hNne : N.Nonempty)
    (hinv : ∀ h ∈ H, ∀ m ∈ N, S.evol h m ∈ N) (h : H) (m : N) :
    ((S.restrict N H hNne hinv).evol h m : M) = S.evol (h : G) (m : M) := by
  rfl

end SubCoarseDynamicalSystem

/-! ### 4. Coarse Conjugacy and Equivalence Relation -/

section CoarseConjugacy

variable {M₁ : Type u₁} {G₁ : Type v₁} {M₂ : Type u₂} {G₂ : Type v₂} {M₃ : Type u₃} {G₃ : Type v₃}
variable [CoarseSpace M₁] [Group G₁] [CoarseSpace G₁] [IsLeftGroupCoarse G₁]
variable [CoarseSpace M₂] [Group G₂] [CoarseSpace G₂] [IsLeftGroupCoarse G₂]
variable [CoarseSpace M₃] [Group G₃] [CoarseSpace G₃] [IsLeftGroupCoarse G₃]

/-- Two coarse dynamical systems `S₁` and `S₂` are **`(f, h)`-coarsely conjugate** if `f : M₁ ≃ M₂`
is an asymorphism, `h : G₁ ≃* G₂` is a group isomorphism that is an asymorphism of coarse spaces,
and `f (S₁.evol g m) = S₂.evol (h g) (f m)` for all `g : G₁` and `m : M₁`. -/
def IsCoarseConjugate (S₁ : CoarseDynamicalSystem M₁ G₁) (S₂ : CoarseDynamicalSystem M₂ G₂)
    (f : M₁ ≃ M₂) (h : G₁ ≃* G₂) : Prop :=
  IsAsymorphism f ∧ IsAsymorphism h.toEquiv ∧
    ∀ (g : G₁) (m : M₁), f (S₁.evol g m) = S₂.evol (h g) (f m)

/-- Definitional unfolding of `IsCoarseConjugate`. -/
theorem isCoarseConjugate_def (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (f : M₁ ≃ M₂) (h : G₁ ≃* G₂) :
    IsCoarseConjugate S₁ S₂ f h ↔
      IsAsymorphism f ∧ IsAsymorphism h.toEquiv ∧
        ∀ (g : G₁) (m : M₁), f (S₁.evol g m) = S₂.evol (h g) (f m) :=
  Iff.rfl

/-- Characterization of `IsCoarseConjugate`. -/
theorem isCoarseConjugate_iff {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂} :
    IsCoarseConjugate S₁ S₂ f h ↔
      IsAsymorphism f ∧ IsAsymorphism h.toEquiv ∧
        ∀ (g : G₁) (m : M₁), f (S₁.evol g m) = S₂.evol (h g) (f m) :=
  Iff.rfl

/-- Commutative-diagram form of `IsCoarseConjugate`: `f ∘ φ^g = φ̃^{h g} ∘ f` for all `g : G₁`. -/
theorem isCoarseConjugate_iff_comp {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂} :
    IsCoarseConjugate S₁ S₂ f h ↔
      IsAsymorphism f ∧ IsAsymorphism h.toEquiv ∧
        ∀ g : G₁, (f : M₁ → M₂) ∘ (S₁.evol g : M₁ → M₁) =
          (S₂.evol (h g) : M₂ → M₂) ∘ (f : M₁ → M₂) := by
  rw [isCoarseConjugate_iff]
  simp only [funext_iff, Function.comp_apply]

/-- Equivalence between `IsCoarseConjugate` for a bundled `MulEquiv` and the unbundled conjugacy
conditions for a bijection `h : G₁ ≃ G₂` preserving multiplication. -/
theorem isCoarseConjugate_mk_mulEquiv_iff
    (S₁ : CoarseDynamicalSystem M₁ G₁) (S₂ : CoarseDynamicalSystem M₂ G₂)
    (f : M₁ ≃ M₂) (h : G₁ ≃ G₂) (hmul : ∀ g₁ g₂ : G₁, h (g₁ * g₂) = h g₁ * h g₂) :
    IsCoarseConjugate S₁ S₂ f ⟨h, hmul⟩ ↔
      IsAsymorphism f ∧ IsAsymorphism h ∧
        ∀ g : G₁, (f : M₁ → M₂) ∘ (S₁.evol g : M₁ → M₁) =
          (S₂.evol (h g) : M₂ → M₂) ∘ (f : M₁ → M₂) :=
  isCoarseConjugate_iff_comp

/-- The spatial map `f` of a coarse conjugacy is an asymorphism. -/
theorem IsCoarseConjugate.isAsymorphism_space {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂}
    (hc : IsCoarseConjugate S₁ S₂ f h) : IsAsymorphism f :=
  hc.1

/-- The time-group isomorphism `h` of a coarse conjugacy is an asymorphism. -/
theorem IsCoarseConjugate.isAsymorphism_group {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂}
    (hc : IsCoarseConjugate S₁ S₂ f h) : IsAsymorphism h.toEquiv :=
  hc.2.1

/-- Pointwise equivariance `f (φ^g m) = φ̃^{h g} (f m)` of a coarse conjugacy. -/
theorem IsCoarseConjugate.equivariant {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂}
    (hc : IsCoarseConjugate S₁ S₂ f h) (g : G₁) (m : M₁) :
    f (S₁.evol g m) = S₂.evol (h g) (f m) :=
  hc.2.2 g m

/-- Function-composition equivariance `f ∘ φ^g = φ̃^{h g} ∘ f` of a coarse conjugacy. -/
theorem IsCoarseConjugate.comp_evol {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂}
    (hc : IsCoarseConjugate S₁ S₂ f h) (g : G₁) :
    (f : M₁ → M₂) ∘ (S₁.evol g : M₁ → M₁) =
      (S₂.evol (h g) : M₂ → M₂) ∘ (f : M₁ → M₂) :=
  (isCoarseConjugate_iff_comp.mp hc).2.2 g

/-- Reflexivity of `(f, h)`-coarse conjugacy. -/
theorem IsCoarseConjugate.refl (S : CoarseDynamicalSystem M₁ G₁) :
    IsCoarseConjugate S S (Equiv.refl M₁) (MulEquiv.refl G₁) :=
  ⟨IsAsymorphism.refl M₁, IsAsymorphism.refl G₁, fun _ _ ↦ rfl⟩

/-- Symmetry of coarse conjugacy: if `(f, h)` is a coarse conjugacy from `S₁` to `S₂`, then
`(f⁻¹, h⁻¹)` is a coarse conjugacy from `S₂` to `S₁`. -/
theorem IsCoarseConjugate.symm {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂}
    (hc : IsCoarseConjugate S₁ S₂ f h) :
    IsCoarseConjugate S₂ S₁ f.symm h.symm := by
  refine ⟨hc.isAsymorphism_space.symm, hc.isAsymorphism_group.symm, fun g₂ m₂ ↦ ?_⟩
  apply f.injective
  rw [f.apply_symm_apply, hc.equivariant, h.apply_symm_apply, f.apply_symm_apply]

/-- Transitivity of coarse conjugacy: if `(f, h)` is a coarse conjugacy from `S₁` to `S₂` and
`(k, l)` is a coarse conjugacy from `S₂` to `S₃`, then `(k ∘ f, l ∘ h)` is a coarse conjugacy from
`S₁` to `S₃`. -/
theorem IsCoarseConjugate.trans {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {S₃ : CoarseDynamicalSystem M₃ G₃}
    {f : M₁ ≃ M₂} {h : G₁ ≃* G₂} {k : M₂ ≃ M₃} {l : G₂ ≃* G₃}
    (hc₁ : IsCoarseConjugate S₁ S₂ f h) (hc₂ : IsCoarseConjugate S₂ S₃ k l) :
    IsCoarseConjugate S₁ S₃ (f.trans k) (h.trans l) := by
  refine ⟨hc₁.isAsymorphism_space.trans hc₂.isAsymorphism_space,
    hc₁.isAsymorphism_group.trans hc₂.isAsymorphism_group, fun g m ↦ ?_⟩
  simp only [Equiv.trans_apply, MulEquiv.trans_apply]
  rw [hc₁.equivariant, hc₂.equivariant]

/-- Two coarse dynamical systems are **coarsely conjugate** if there exists a coarse conjugacy
`(f, h)` between them. -/
def CoarseConjugate (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) : Prop :=
  ∃ (f : M₁ ≃ M₂) (h : G₁ ≃* G₂), IsCoarseConjugate S₁ S₂ f h

/-- Definitional unfolding of `CoarseConjugate`. -/
theorem coarseConjugate_def (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) :
    CoarseConjugate S₁ S₂ ↔ ∃ (f : M₁ ≃ M₂) (h : G₁ ≃* G₂), IsCoarseConjugate S₁ S₂ f h :=
  Iff.rfl

/-- Unbundled characterization of `CoarseConjugate` in terms of bijections `f : M₁ ≃ M₂` and
`h : G₁ ≃ G₂` preserving multiplication and intertwining the evolution operators. -/
theorem coarseConjugate_iff_equiv {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} :
    CoarseConjugate S₁ S₂ ↔
      ∃ (f : M₁ ≃ M₂) (h : G₁ ≃ G₂),
        IsAsymorphism f ∧ IsAsymorphism h ∧
          (∀ g₁ g₂ : G₁, h (g₁ * g₂) = h g₁ * h g₂) ∧
          (∀ g : G₁, (f : M₁ → M₂) ∘ (S₁.evol g : M₁ → M₁) =
            (S₂.evol (h g) : M₂ → M₂) ∘ (f : M₁ → M₂)) := by
  constructor
  · rintro ⟨f, h, hc⟩
    exact ⟨f, h.toEquiv, hc.isAsymorphism_space, hc.isAsymorphism_group,
      fun g₁ g₂ ↦ h.map_mul g₁ g₂, hc.comp_evol⟩
  · rintro ⟨f, h, hf, hh, hmul, hcomp⟩
    exact ⟨f, ⟨h, hmul⟩, (isCoarseConjugate_mk_mulEquiv_iff S₁ S₂ f h hmul).mpr ⟨hf, hh, hcomp⟩⟩

/-- Coarse conjugacy is reflexive. -/
theorem CoarseConjugate.refl (S : CoarseDynamicalSystem M₁ G₁) : CoarseConjugate S S :=
  ⟨Equiv.refl M₁, MulEquiv.refl G₁, IsCoarseConjugate.refl S⟩

/-- Coarse conjugacy is symmetric. -/
theorem CoarseConjugate.symm {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} (hc : CoarseConjugate S₁ S₂) :
    CoarseConjugate S₂ S₁ :=
  let ⟨f, h, hfh⟩ := hc
  ⟨f.symm, h.symm, hfh.symm⟩

/-- Coarse conjugacy is transitive. -/
theorem CoarseConjugate.trans {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {S₃ : CoarseDynamicalSystem M₃ G₃}
    (hc₁ : CoarseConjugate S₁ S₂) (hc₂ : CoarseConjugate S₂ S₃) :
    CoarseConjugate S₁ S₃ :=
  let ⟨f, h, hfh⟩ := hc₁
  let ⟨k, l, hkl⟩ := hc₂
  ⟨f.trans k, h.trans l, hfh.trans hkl⟩

end CoarseConjugacy

/-! ### 5. Coarse Orbits, Conjugacy Invariance, and Orbit-Operation Counterexample -/

section CoarseOrbits

variable {M : Type u} {G : Type v}
variable [CoarseSpace M] [Group G] [CoarseSpace G] [IsLeftGroupCoarse G]

/-- The **coarse orbit** of `m ∈ M` under a coarse dynamical system `S`:
`O^G(m) = {φ^g(m) | g ∈ G}`. -/
def CoarseDynamicalSystem.coarseOrbit (S : CoarseDynamicalSystem M G) (m : M) : Set M :=
  {x | ∃ g : G, S.evol g m = x}

/-- Definitional unfolding of `CoarseDynamicalSystem.coarseOrbit`. -/
theorem CoarseDynamicalSystem.coarseOrbit_def (S : CoarseDynamicalSystem M G) (m : M) :
    S.coarseOrbit m = {x | ∃ g : G, S.evol g m = x} := by
  rfl

/-- Membership characterization of `CoarseDynamicalSystem.coarseOrbit`. -/
@[simp]
theorem CoarseDynamicalSystem.mem_coarseOrbit_iff {S : CoarseDynamicalSystem M G} {m x : M} :
    x ∈ S.coarseOrbit m ↔ ∃ g : G, S.evol g m = x :=
  Iff.rfl

/-- Every point lies in its own coarse orbit. -/
theorem CoarseDynamicalSystem.self_mem_coarseOrbit (S : CoarseDynamicalSystem M G) (m : M) :
    m ∈ S.coarseOrbit m :=
  ⟨1, S.evol_one_apply m⟩

/-- Every image `φ^g(m)` lies in the coarse orbit of `m`. -/
theorem CoarseDynamicalSystem.evol_mem_coarseOrbit (S : CoarseDynamicalSystem M G)
    (g : G) (m : M) : S.evol g m ∈ S.coarseOrbit m :=
  ⟨g, rfl⟩

/-- Every coarse orbit is nonempty. -/
theorem CoarseDynamicalSystem.coarseOrbit_nonempty (S : CoarseDynamicalSystem M G) (m : M) :
    (S.coarseOrbit m).Nonempty :=
  ⟨m, S.self_mem_coarseOrbit m⟩

/-- Every coarse orbit is `G`-invariant. -/
theorem CoarseDynamicalSystem.coarseOrbit_invariant (S : CoarseDynamicalSystem M G)
    (m : M) (g : G) {x : M} (hx : x ∈ S.coarseOrbit m) :
    S.evol g x ∈ S.coarseOrbit m := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨g * k, (S.evol_mul g k m).symm⟩

/-- A coarse conjugacy `(f, h)` sends coarse orbits onto coarse orbits:
`f(O^G(m)) = O^{G̃}(f(m))`. -/
theorem IsCoarseConjugate.image_coarseOrbit {M₁ : Type u₁} {G₁ : Type v₁}
    {M₂ : Type u₂} {G₂ : Type v₂}
    [CoarseSpace M₁] [Group G₁] [CoarseSpace G₁] [IsLeftGroupCoarse G₁]
    [CoarseSpace M₂] [Group G₂] [CoarseSpace G₂] [IsLeftGroupCoarse G₂]
    {S₁ : CoarseDynamicalSystem M₁ G₁} {S₂ : CoarseDynamicalSystem M₂ G₂}
    {f : M₁ ≃ M₂} {h : G₁ ≃* G₂}
    (hc : IsCoarseConjugate S₁ S₂ f h) (m : M₁) :
    f '' S₁.coarseOrbit m = S₂.coarseOrbit (f m) := by
  ext y
  simp only [mem_image, CoarseDynamicalSystem.mem_coarseOrbit_iff]
  constructor
  · rintro ⟨x, ⟨g, rfl⟩, rfl⟩
    exact ⟨h g, (hc.equivariant g m).symm⟩
  · rintro ⟨g₂, rfl⟩
    refine ⟨S₁.evol (h.symm g₂) m, ⟨h.symm g₂, rfl⟩, ?_⟩
    rw [hc.equivariant, h.apply_symm_apply]

/-- The stabilizer subgroup of `m ∈ M` in a coarse dynamical system `S`. -/
def CoarseDynamicalSystem.stabilizer (S : CoarseDynamicalSystem M G) (m : M) : Subgroup G where
  carrier := {g : G | S.evol g m = m}
  mul_mem' {a b} ha hb := by
    change S.evol (a * b) m = m
    rw [← S.evol_mul, hb, ha]
  one_mem' := S.evol_one_apply m
  inv_mem' {a} ha := by
    change S.evol a⁻¹ m = m
    conv_lhs => rw [← ha]
    exact S.evol_inv_mul_cancel a m

/-- Membership characterization of `CoarseDynamicalSystem.stabilizer`. -/
@[simp]
theorem CoarseDynamicalSystem.mem_stabilizer_iff {S : CoarseDynamicalSystem M G} {m : M} {g : G} :
    g ∈ S.stabilizer m ↔ S.evol g m = m :=
  Iff.rfl

/-- Exact necessary and sufficient condition for the orbit division rule
`(φ^g(m), φ^k(m)) ↦ φ^{g * k⁻¹}(m)` to be independent of the choice of representatives
`g, k ∈ G`: it is well-defined if and only if the stabilizer of `m` is a normal subgroup of `G`. -/
theorem CoarseDynamicalSystem.orbit_div_wellDefined_iff_normal (S : CoarseDynamicalSystem M G)
    (m : M) :
    (∀ g₁ g₂ k₁ k₂ : G, S.evol g₁ m = S.evol g₂ m → S.evol k₁ m = S.evol k₂ m →
      S.evol (g₁ * k₁⁻¹) m = S.evol (g₂ * k₂⁻¹) m) ↔
    (S.stabilizer m).Normal := by
  constructor
  · intro hwd
    refine ⟨fun n hn g ↦ ?_⟩
    rw [mem_stabilizer_iff] at hn ⊢
    have h1 : S.evol n m = S.evol 1 m := by rw [hn, S.evol_one_apply]
    have h2 : S.evol (n * g⁻¹) m = S.evol (1 * g⁻¹) m := hwd n 1 g g h1 rfl
    rw [one_mul] at h2
    calc
      S.evol (g * n * g⁻¹) m = S.evol g (S.evol (n * g⁻¹) m) := by
        rw [mul_assoc, ← S.evol_mul]
      _ = S.evol g (S.evol g⁻¹ m) := by rw [h2]
      _ = m := S.evol_mul_inv_cancel g m
  · intro hnorm g₁ g₂ k₁ k₂ hg hk
    have h1 : g₂⁻¹ * g₁ ∈ S.stabilizer m := by
      rw [mem_stabilizer_iff, ← S.evol_mul, hg, S.evol_inv_mul_cancel]
    have h2 : k₁⁻¹ * k₂ ∈ S.stabilizer m := by
      rw [mem_stabilizer_iff, ← S.evol_mul, ← hk, S.evol_inv_mul_cancel]
    have hconj1 : k₁ * (g₂⁻¹ * g₁) * k₁⁻¹ ∈ S.stabilizer m :=
      hnorm.conj_mem _ h1 k₁
    have hconj2 : k₁ * (k₁⁻¹ * k₂) * k₁⁻¹ ∈ S.stabilizer m :=
      hnorm.conj_mem _ h2 k₁
    have hprod : k₂ * g₂⁻¹ * (g₁ * k₁⁻¹) ∈ S.stabilizer m := by
      have hmul := (S.stabilizer m).mul_mem hconj2 hconj1
      have hsimp :
          k₁ * (k₁⁻¹ * k₂) * k₁⁻¹ * (k₁ * (g₂⁻¹ * g₁) * k₁⁻¹) =
            k₂ * g₂⁻¹ * (g₁ * k₁⁻¹) := by
        group
      rwa [hsimp] at hmul
    rw [mem_stabilizer_iff] at hprod
    have hstep : S.evol (g₂ * k₂⁻¹) (S.evol (k₂ * g₂⁻¹ * (g₁ * k₁⁻¹)) m) =
        S.evol (g₂ * k₂⁻¹) m := congrArg (S.evol (g₂ * k₂⁻¹)) hprod
    rw [S.evol_mul] at hstep
    have hcancel : g₂ * k₂⁻¹ * (k₂ * g₂⁻¹ * (g₁ * k₁⁻¹)) = g₁ * k₁⁻¹ := by
      group
    rwa [hcancel] at hstep

/-- When `(S.stabilizer m).Normal`, the orbit division rule `(φ^g(m), φ^k(m)) ↦ φ^{g * k⁻¹}(m)` is
independent of representatives. -/
theorem CoarseDynamicalSystem.orbit_div_wellDefined_of_normal (S : CoarseDynamicalSystem M G)
    (m : M) (hnorm : (S.stabilizer m).Normal) {g₁ g₂ k₁ k₂ : G}
    (hg : S.evol g₁ m = S.evol g₂ m) (hk : S.evol k₁ m = S.evol k₂ m) :
    S.evol (g₁ * k₁⁻¹) m = S.evol (g₂ * k₂⁻¹) m :=
  (S.orbit_div_wellDefined_iff_normal m).mpr hnorm g₁ g₂ k₁ k₂ hg hk

/-- When the action is free at `m` (only `1 : G` fixes `m`), the orbit division rule is
well-defined. -/
theorem CoarseDynamicalSystem.orbit_div_wellDefined_of_free (S : CoarseDynamicalSystem M G)
    (m : M) (hfree : ∀ g : G, S.evol g m = m → g = 1) {g₁ g₂ k₁ k₂ : G}
    (hg : S.evol g₁ m = S.evol g₂ m) (hk : S.evol k₁ m = S.evol k₂ m) :
    S.evol (g₁ * k₁⁻¹) m = S.evol (g₂ * k₂⁻¹) m := by
  have hnorm : (S.stabilizer m).Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    have hn1 : n = 1 := hfree n hn
    subst hn1
    simp
  exact S.orbit_div_wellDefined_of_normal m hnorm hg hk

/-- When `(S.stabilizer m).Normal`, there exists a well-defined binary operation on
`S.coarseOrbit m` realizing `(φ^g(m), φ^k(m)) ↦ φ^{g * k⁻¹}(m)`. -/
theorem CoarseDynamicalSystem.exists_orbitDiv_of_normal (S : CoarseDynamicalSystem M G) (m : M)
    (hnorm : (S.stabilizer m).Normal) :
    ∃ op : S.coarseOrbit m → S.coarseOrbit m → S.coarseOrbit m,
      ∀ g k : G,
        op ⟨S.evol g m, S.evol_mem_coarseOrbit g m⟩ ⟨S.evol k m, S.evol_mem_coarseOrbit k m⟩ =
          ⟨S.evol (g * k⁻¹) m, S.evol_mem_coarseOrbit (g * k⁻¹) m⟩ := by
  refine ⟨fun x y ↦
      ⟨S.evol (x.2.choose * y.2.choose⁻¹) m, S.evol_mem_coarseOrbit _ m⟩,
    fun g k ↦ Subtype.ext ?_⟩
  exact S.orbit_div_wellDefined_of_normal m hnorm
    (S.evol_mem_coarseOrbit g m).choose_spec
    (S.evol_mem_coarseOrbit k m).choose_spec

/-- If two group elements have the same action on `m` while `g₁ * k⁻¹` and `g₂ * k⁻¹` act
differently on `m`, then no binary operation on `S.coarseOrbit m` satisfies
`op (φ^g(m)) (φ^h(m)) = φ^{g * h⁻¹}(m)` for all `g, h ∈ G`. -/
theorem CoarseDynamicalSystem.not_exists_orbitDiv_of_witness (S : CoarseDynamicalSystem M G)
    (m : M) {g₁ g₂ k : G} (h12 : S.evol g₁ m = S.evol g₂ m)
    (hne : S.evol (g₁ * k⁻¹) m ≠ S.evol (g₂ * k⁻¹) m) :
    ¬ ∃ op : S.coarseOrbit m → S.coarseOrbit m → S.coarseOrbit m,
      ∀ g h : G,
        op ⟨S.evol g m, S.evol_mem_coarseOrbit g m⟩ ⟨S.evol h m, S.evol_mem_coarseOrbit h m⟩ =
          ⟨S.evol (g * h⁻¹) m, S.evol_mem_coarseOrbit (g * h⁻¹) m⟩ := by
  rintro ⟨op, hop⟩
  have hsub :
      (⟨S.evol g₁ m, S.evol_mem_coarseOrbit g₁ m⟩ : S.coarseOrbit m) =
      ⟨S.evol g₂ m, S.evol_mem_coarseOrbit g₂ m⟩ :=
    Subtype.ext h12
  have heq := congrArg
    (fun x ↦ (op x ⟨S.evol k m, S.evol_mem_coarseOrbit k m⟩ : M)) hsub
  simp only [hop] at heq
  exact hne heq

/-- The natural permutation action of `Equiv.Perm (Fin 3)` on `Fin 3`, with indiscrete (`⊤`)
coarse structures on both spaces, as a coarse dynamical system. -/
def sym3CoarseDynamicalSystem :
    @CoarseDynamicalSystem (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
      (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) :=
  @CoarseDynamicalSystem.mk (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
    (isLeftGroupCoarse_top (Equiv.Perm (Fin 3)))
    ⟨0⟩
    (fun σ ↦ σ)
    (fun σ ↦ by
      let _ : CoarseSpace (Fin 3) := ⊤
      rw [isAsymorphism_iff]
      exact ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩)
    (fun _ _ _ ↦ rfl)
    rfl

/-- Evaluation of `sym3CoarseDynamicalSystem`. -/
@[simp]
theorem sym3CoarseDynamicalSystem_evol (σ : Equiv.Perm (Fin 3)) :
    (@CoarseDynamicalSystem.evol (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
      (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) sym3CoarseDynamicalSystem σ) = σ := by
  rfl

/-- Counterexample showing the orbit division rule is not well-defined in general: in
`sym3CoarseDynamicalSystem`, there exist `m : Fin 3` and `g₁, g₂, k : Equiv.Perm (Fin 3)` with
`φ^{g₁}(m) = φ^{g₂}(m)` yet `φ^{g₁ * k⁻¹}(m) ≠ φ^{g₂ * k⁻¹}(m)`. -/
theorem exists_coarseDynamicalSystem_orbit_op_not_wellDefined :
    ∃ (S : @CoarseDynamicalSystem (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
        (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))))
      (m : Fin 3) (g₁ g₂ k : Equiv.Perm (Fin 3)),
      (@CoarseDynamicalSystem.evol (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
          (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) S g₁) m =
        (@CoarseDynamicalSystem.evol (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
          (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) S g₂) m ∧
      (@CoarseDynamicalSystem.evol (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
          (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) S (g₁ * k⁻¹)) m ≠
        (@CoarseDynamicalSystem.evol (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
          (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) S (g₂ * k⁻¹)) m := by
  refine ⟨sym3CoarseDynamicalSystem, 0, 1, Equiv.swap (1 : Fin 3) 2, Equiv.swap (0 : Fin 3) 1,
    ?_, ?_⟩
  · rw [sym3CoarseDynamicalSystem_evol, sym3CoarseDynamicalSystem_evol]
    decide
  · rw [sym3CoarseDynamicalSystem_evol, sym3CoarseDynamicalSystem_evol]
    decide

/-- Direct refutation of the orbit division formula on `sym3CoarseDynamicalSystem`: no binary
operation on the coarse orbit of `0 : Fin 3` satisfies `op (φ^g(0)) (φ^k(0)) = φ^{g * k⁻¹}(0)`
for all `g, k ∈ Equiv.Perm (Fin 3)`. -/
theorem not_exists_orbitDiv_sym3 :
    ¬ ∃ op :
        (@CoarseDynamicalSystem.coarseOrbit (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
            (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) sym3CoarseDynamicalSystem 0) →
        (@CoarseDynamicalSystem.coarseOrbit (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
            (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) sym3CoarseDynamicalSystem 0) →
        (@CoarseDynamicalSystem.coarseOrbit (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
            (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) sym3CoarseDynamicalSystem 0),
      ∀ g k : Equiv.Perm (Fin 3),
        op ⟨(@CoarseDynamicalSystem.evol (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
              (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) sym3CoarseDynamicalSystem g) 0,
            @CoarseDynamicalSystem.evol_mem_coarseOrbit (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
              (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) sym3CoarseDynamicalSystem g 0⟩
          ⟨(@CoarseDynamicalSystem.evol (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
              (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) sym3CoarseDynamicalSystem k) 0,
            @CoarseDynamicalSystem.evol_mem_coarseOrbit (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
              (isLeftGroupCoarse_top (Equiv.Perm (Fin 3))) sym3CoarseDynamicalSystem k 0⟩ =
          ⟨(@CoarseDynamicalSystem.evol (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
              (isLeftGroupCoarse_top (Equiv.Perm (Fin 3)))
              sym3CoarseDynamicalSystem (g * k⁻¹)) 0,
            @CoarseDynamicalSystem.evol_mem_coarseOrbit (Fin 3) (Equiv.Perm (Fin 3)) ⊤ _ ⊤
              (isLeftGroupCoarse_top (Equiv.Perm (Fin 3)))
              sym3CoarseDynamicalSystem (g * k⁻¹) 0⟩ := by
  let _ : CoarseSpace (Fin 3) := ⊤
  let _ : CoarseSpace (Equiv.Perm (Fin 3)) := ⊤
  have _ : IsLeftGroupCoarse (Equiv.Perm (Fin 3)) := isLeftGroupCoarse_top (Equiv.Perm (Fin 3))
  exact sym3CoarseDynamicalSystem.not_exists_orbitDiv_of_witness 0
    (g₁ := 1) (g₂ := Equiv.swap (1 : Fin 3) 2) (k := Equiv.swap (0 : Fin 3) 1)
    (by rw [sym3CoarseDynamicalSystem_evol, sym3CoarseDynamicalSystem_evol]; decide)
    (by rw [sym3CoarseDynamicalSystem_evol, sym3CoarseDynamicalSystem_evol]; decide)

end CoarseOrbits

end Papers.arxiv_2105_02729
