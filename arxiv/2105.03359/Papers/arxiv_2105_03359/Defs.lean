module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.Commutators
public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

import Mathlib.LinearAlgebra.Projection

/-!
# Superalgebras, `SuperVar`, `(ℱ⁰, ℱ¹)`, $T_2$-Ideals, and Ordered $q$-Commutators

This module develops the graded algebra, $T_2$-ideal, and upper-triangular matrix preliminaries
for polynomial superidentities of $UT_2$ and $UT_3$ over finite fields, building on
`Papers.arxiv_2105_03359.Commutators`, under standard Lean axioms:

1. **Superalgebras, graded subalgebras, and morphisms**: `IsSuperGrading` (bridged to and from
   `GradedAlgebra` on unital algebras), `IsInducedSuperSubalgebra`, `inducedGrading`,
   `IsSuperHom`, and `SuperAlgEquiv`.
2. **`SuperVar`, `(ℱ⁰, ℱ¹)`, and $T_2$-ideals**: the linearly ordered graded alphabet `SuperVar`,
   $Z$-degree `zDegSemigroup`, `freeSuperGrading`, even-variable embedding `embedY`,
   `IsSuperValuation`, `IsSuperIdentity`, `IsSuperEndo`, `IsT2Ideal`, `superId`, `t2IdealSpan`,
   `IsT2Basis`, `IsOrdinaryTIdeal`, `tIdealSpanNU`, `IsOrdinaryTBasis`, and automatic membership of
   $Z$-degree $\ge 2$ (resp. $\ge 3$) polynomials in $\langle z_1 z_2 \rangle_{T_2}$ (resp.
   $\langle z_1 z_2 z_3 \rangle_{T_2}$).
3. **Upper-triangular matrix algebras `UT n F`, $\Omega_i$, and ordered $q$-commutators**:
   `UT`, `elemMat`, `frobDiff`, `omegaSet`, `omegaSetSuper`, `qCommTypeI`, `qCommTypeII`,
   `IsOrderedQCommutator`, and `IsProperOrderedQCommutator`.

## Main declarations

- `Papers.arxiv_2105_03359.IsSuperGrading`,
  `Papers.arxiv_2105_03359.isSuperGrading_of_gradedAlgebra`,
  `Papers.arxiv_2105_03359.gradedAlgebraOfIsSuperGrading`
- `Papers.arxiv_2105_03359.IsInducedSuperSubalgebra`, `Papers.arxiv_2105_03359.inducedGrading`,
  `Papers.arxiv_2105_03359.IsSuperHom`, `Papers.arxiv_2105_03359.SuperAlgEquiv`
- `Papers.arxiv_2105_03359.SuperVar`, `Papers.arxiv_2105_03359.zDegSemigroup`,
  `Papers.arxiv_2105_03359.freeSuperGrading`, `Papers.arxiv_2105_03359.embedY`
- `Papers.arxiv_2105_03359.IsSuperValuation`, `Papers.arxiv_2105_03359.IsSuperIdentity`,
  `Papers.arxiv_2105_03359.IsSuperEndo`, `Papers.arxiv_2105_03359.IsT2Ideal`,
  `Papers.arxiv_2105_03359.superId`, `Papers.arxiv_2105_03359.t2IdealSpan`,
  `Papers.arxiv_2105_03359.IsT2Basis`, `Papers.arxiv_2105_03359.IsOrdinaryTIdeal`,
  `Papers.arxiv_2105_03359.tIdealSpanNU`, `Papers.arxiv_2105_03359.IsOrdinaryTBasis`
- `Papers.arxiv_2105_03359.z_mul_mul_z_mem_t2IdealSpan`,
  `Papers.arxiv_2105_03359.mem_t2IdealSpan_zz_of_zDeg_ge_two`,
  `Papers.arxiv_2105_03359.mem_t2IdealSpan_zzz_of_zDeg_ge_three`
- `Papers.arxiv_2105_03359.UT`, `Papers.arxiv_2105_03359.elemMat`,
  `Papers.arxiv_2105_03359.frobDiff`, `Papers.arxiv_2105_03359.omegaSet`,
  `Papers.arxiv_2105_03359.omegaSetSuper`, `Papers.arxiv_2105_03359.qCommTypeI`,
  `Papers.arxiv_2105_03359.qCommTypeII`, `Papers.arxiv_2105_03359.IsOrderedQCommutator`,
  `Papers.arxiv_2105_03359.IsProperOrderedQCommutator`

## Source correspondence

- Section 1 (`Preliminaries`, lines 95–255 of `artigoversaofinalarkiv.tex`):
  superalgebras, graded subalgebras, superhomomorphisms, $\mathbb{Z}_2$-graded free algebra
  `(\ℱ⁰, ℱ¹)`, $T_2$-ideals, `UT n F`, $\Omega_1, \Omega_2$, and ordered $q$-commutators, plus
  `\label{non z's}` (Lemma 1.2, lines 185–194).

## Formalization Notes

None.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2105_03359

/-! ### 1. Superalgebras, graded subalgebras, morphisms, `SuperVar`, `(ℱ⁰, ℱ¹)`, and $T_2$-ideals -/

section Superalgebras

/-- Internal $\mathbb{Z}_2$-supergrading `(𝒜 0, 𝒜 1)` on a non-unital `F`-algebra `A`:
`A` decomposes directly as `𝒜 0 ⊕ 𝒜 1` and multiplication respects `ZMod 2` parity. -/
def IsSuperGrading (F : Type*) {A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    (𝒜 : ZMod 2 → Submodule F A) : Prop :=
  (∀ x : A, ∃ a₀ ∈ 𝒜 0, ∃ a₁ ∈ 𝒜 1, x = a₀ + a₁) ∧
    Disjoint (𝒜 0) (𝒜 1) ∧
    ∀ i j : ZMod 2, ∀ x ∈ 𝒜 i, ∀ y ∈ 𝒜 j, x * y ∈ 𝒜 (i + j)

/-- Definitional formula for `IsSuperGrading`. -/
theorem isSuperGrading_def (F : Type*) {A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    (𝒜 : ZMod 2 → Submodule F A) :
    IsSuperGrading F 𝒜 =
      ((∀ x : A, ∃ a₀ ∈ 𝒜 0, ∃ a₁ ∈ 𝒜 1, x = a₀ + a₁) ∧
        Disjoint (𝒜 0) (𝒜 1) ∧
        ∀ i j : ZMod 2, ∀ x ∈ 𝒜 i, ∀ y ∈ 𝒜 j, x * y ∈ 𝒜 (i + j)) := rfl

namespace IsSuperGrading

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A] {𝒜 : ZMod 2 → Submodule F A}

/-- Homogeneous decomposition witness `x = a₀ + a₁` with `a₀ ∈ 𝒜 0` and `a₁ ∈ 𝒜 1`. -/
theorem exists_add (h : IsSuperGrading F 𝒜) (x : A) :
    ∃ a₀ ∈ 𝒜 0, ∃ a₁ ∈ 𝒜 1, x = a₀ + a₁ := h.1 x
/-- Disjointness `𝒜 0 ⊓ 𝒜 1 = ⊥` of the even and odd components. -/
theorem disjoint (h : IsSuperGrading F 𝒜) : Disjoint (𝒜 0) (𝒜 1) := h.2.1
/-- Graded multiplication `x * y ∈ 𝒜 (i + j)` for `x ∈ 𝒜 i` and `y ∈ 𝒜 j`. -/
theorem mul_mem (h : IsSuperGrading F 𝒜) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : x * y ∈ 𝒜 (i + j) := h.2.2 i j x hx y hy

/-- `𝒜 0` and `𝒜 1` span `A`. -/
theorem sup_eq_top (h : IsSuperGrading F 𝒜) : 𝒜 0 ⊔ 𝒜 1 = ⊤ := by
  rw [eq_top_iff]; intro x _; obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := h.exists_add x
  exact Submodule.add_mem_sup ha₀ ha₁

/-- `𝒜 0` and `𝒜 1` are complementary `F`-submodules of `A`. -/
theorem isCompl (h : IsSuperGrading F 𝒜) : IsCompl (𝒜 0) (𝒜 1) :=
  ⟨h.disjoint, codisjoint_iff.mpr h.sup_eq_top⟩

/-- Any element belonging to both `𝒜 0` and `𝒜 1` is `0`. -/
theorem eq_zero_of_mem_both (h : IsSuperGrading F 𝒜) {x : A} (h0 : x ∈ 𝒜 0) (h1 : x ∈ 𝒜 1) :
    x = 0 := h.disjoint.le_bot ⟨h0, h1⟩

/-- Direct-sum vanishing: `a₀ + a₁ = 0 ↔ a₀ = 0 ∧ a₁ = 0` for `a₀ ∈ 𝒜 0` and `a₁ ∈ 𝒜 1`. -/
theorem add_eq_zero_iff (h : IsSuperGrading F 𝒜) {a₀ a₁ : A} (h0 : a₀ ∈ 𝒜 0) (h1 : a₁ ∈ 𝒜 1) :
    a₀ + a₁ = 0 ↔ a₀ = 0 ∧ a₁ = 0 := by
  refine ⟨fun hsum ↦ ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have ha0 : a₀ = -a₁ := eq_neg_of_add_eq_zero_left hsum
  have ha0_z : a₀ = 0 := h.eq_zero_of_mem_both h0 (ha0 ▸ (𝒜 1).neg_mem h1)
  exact ⟨ha0_z, by simpa [ha0_z] using hsum⟩

/-- Commutator homogeneity: `lieBracket x y ∈ 𝒜 (i + j)` for `x ∈ 𝒜 i` and `y ∈ 𝒜 j`. -/
theorem lieBracket_mem (h : IsSuperGrading F 𝒜) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) : lieBracket x y ∈ 𝒜 (i + j) := by
  rw [lieBracket_def]
  exact (𝒜 (i + j)).sub_mem (h.mul_mem hx hy) (add_comm j i ▸ h.mul_mem hy hx)

/-- Iterated commutator homogeneity: `iterCommutator x y r ∈ 𝒜 (i + r • j)`. -/
theorem iterCommutator_mem (h : IsSuperGrading F 𝒜) {i j : ZMod 2} {x y : A}
    (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (r : ℕ) :
    iterCommutator x y r ∈ 𝒜 (i + r • j) := by
  induction r with
  | zero => simpa using hx
  | succ r ih => rw [iterCommutator_succ, succ_nsmul, ← add_assoc]; exact h.lieBracket_mem ih hy

/-- Even projection onto `𝒜 0` along `IsSuperGrading F 𝒜`. -/
noncomputable def evenProj (h : IsSuperGrading F 𝒜) : A →ₗ[F] A :=
  (𝒜 0).subtype.comp (Submodule.projectionOnto (𝒜 0) (𝒜 1) h.isCompl)
/-- Odd projection onto `𝒜 1` along `IsSuperGrading F 𝒜`. -/
noncomputable def oddProj (h : IsSuperGrading F 𝒜) : A →ₗ[F] A :=
  (𝒜 1).subtype.comp (Submodule.projectionOnto (𝒜 1) (𝒜 0) h.isCompl.symm)
theorem evenProj_mem (h : IsSuperGrading F 𝒜) (x : A) : h.evenProj x ∈ 𝒜 0 := Submodule.coe_mem _
theorem oddProj_mem (h : IsSuperGrading F 𝒜) (x : A) : h.oddProj x ∈ 𝒜 1 := Submodule.coe_mem _

theorem evenProj_add_oddProj (h : IsSuperGrading F 𝒜) (x : A) :
    h.evenProj x + h.oddProj x = x :=
  DFunLike.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id h.isCompl) x

@[simp]
theorem evenProj_of_mem_zero (h : IsSuperGrading F 𝒜) {x : A} (hx : x ∈ 𝒜 0) :
    h.evenProj x = x := by
  change ((Submodule.projectionOnto (𝒜 0) (𝒜 1) h.isCompl x : 𝒜 0) : A) = x
  rw [Submodule.projectionOnto_apply_of_mem_left h.isCompl hx]

@[simp]
theorem evenProj_of_mem_one (h : IsSuperGrading F 𝒜) {x : A} (hx : x ∈ 𝒜 1) :
    h.evenProj x = 0 := by
  change ((Submodule.projectionOnto (𝒜 0) (𝒜 1) h.isCompl x : 𝒜 0) : A) = 0
  rw [Submodule.projectionOnto_apply_of_mem_right h.isCompl hx, Submodule.coe_zero]

@[simp]
theorem oddProj_of_mem_one (h : IsSuperGrading F 𝒜) {x : A} (hx : x ∈ 𝒜 1) :
    h.oddProj x = x := by
  change ((Submodule.projectionOnto (𝒜 1) (𝒜 0) h.isCompl.symm x : 𝒜 1) : A) = x
  rw [Submodule.projectionOnto_apply_of_mem_left h.isCompl.symm hx]

@[simp]
theorem oddProj_of_mem_zero (h : IsSuperGrading F 𝒜) {x : A} (hx : x ∈ 𝒜 0) :
    h.oddProj x = 0 := by
  change ((Submodule.projectionOnto (𝒜 1) (𝒜 0) h.isCompl.symm x : 𝒜 1) : A) = 0
  rw [Submodule.projectionOnto_apply_of_mem_right h.isCompl.symm hx, Submodule.coe_zero]

end IsSuperGrading

/-- Bridge from Mathlib's `GradedAlgebra 𝒜` on a unital `F`-algebra `U` to `IsSuperGrading F 𝒜`. -/
theorem isSuperGrading_of_gradedAlgebra {F U : Type*} [CommRing F] [Ring U] [Algebra F U]
    (𝒜 : ZMod 2 → Submodule F U) [GradedAlgebra 𝒜] :
    IsSuperGrading F 𝒜 := by
  classical
  refine ⟨fun x ↦ ?_, ?_, fun i j x hx y hy ↦ SetLike.mul_mem_graded hx hy⟩
  · refine ⟨DirectSum.decompose 𝒜 x 0, SetLike.coe_mem _,
      DirectSum.decompose 𝒜 x 1, SetLike.coe_mem _, ?_⟩
    have hsum := DirectSum.sum_support_decompose 𝒜 x
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have hsum2 : ∑ i ∈ (DirectSum.decompose 𝒜 x).support, ((DirectSum.decompose 𝒜 x i : 𝒜 i) : U) =
        ∑ i : ZMod 2, ((DirectSum.decompose 𝒜 x i : 𝒜 i) : U) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hzero : DirectSum.decompose 𝒜 x i = 0 := DFinsupp.notMem_support_iff.mp hi
      rw [hzero, Submodule.coe_zero]
    rw [hsum2, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hsum
    exact hsum.symm
  · rw [Submodule.disjoint_def]
    intro x h0 h1
    have hd0 : (DirectSum.decompose 𝒜 x 1 : U) = 0 := by
      rw [DirectSum.decompose_of_mem_ne 𝒜 h0 (by decide : (0 : ZMod 2) ≠ 1)]
    have hd1 : (DirectSum.decompose 𝒜 x 1 : U) = x :=
      DirectSum.decompose_of_mem_same 𝒜 h1
    exact hd1.symm.trans hd0

/-- Bridge from `IsSuperGrading F 𝒜` with `1 ∈ 𝒜 0` on a unital `F`-algebra `U` to Mathlib's
`GradedAlgebra 𝒜`. -/
@[instance_reducible]
noncomputable def gradedAlgebraOfIsSuperGrading {F U : Type*} [CommRing F] [Ring U] [Algebra F U]
    {𝒜 : ZMod 2 → Submodule F U} (h : IsSuperGrading F 𝒜) (hone : (1 : U) ∈ 𝒜 0) :
    GradedAlgebra 𝒜 :=
  let _ : SetLike.GradedMonoid 𝒜 :=
    { one_mem := hone
      mul_mem := fun {i j x y} hx hy ↦ h.mul_mem hx hy }
  { toGradedMonoid := inferInstance
    decompose' := fun x ↦
      DFinsupp.equivFunOnFintype.symm fun i : ZMod 2 ↦
        match i with
        | 0 => ⟨h.evenProj x, h.evenProj_mem x⟩
        | 1 => ⟨h.oddProj x, h.oddProj_mem x⟩
    left_inv := fun x ↦ by
      classical
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      have hsup : ∀ f : DirectSum (ZMod 2) (fun i ↦ 𝒜 i),
          DFinsupp.sum f (fun _ y ↦ (y : U)) = ∑ i : ZMod 2, (f i : U) := fun f ↦ by
        rw [DFinsupp.sum, Finset.sum_subset (Finset.subset_univ _)]
        intro i _ hi
        have : f i = 0 := DFinsupp.notMem_support_iff.mp hi
        simp [this]
      rw [hsup, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      exact h.evenProj_add_oddProj x
    right_inv := fun f ↦ by
      classical
      ext i
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      have hval : DirectSum.coeAddMonoidHom 𝒜 f = (f 0 : U) + (f 1 : U) := by
        rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum,
          Finset.sum_subset (Finset.subset_univ _)]
        · rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
        · intro j _ hj
          have : f j = 0 := DFinsupp.notMem_support_iff.mp hj
          simp [this]
      fin_cases i
      · simp [DFinsupp.equivFunOnFintype, hval, map_add,
          h.evenProj_of_mem_zero (SetLike.coe_mem (f 0)),
          h.evenProj_of_mem_one (SetLike.coe_mem (f 1))]
        rfl
      · simp [DFinsupp.equivFunOnFintype, hval, map_add,
          h.oddProj_of_mem_zero (SetLike.coe_mem (f 0)),
          h.oddProj_of_mem_one (SetLike.coe_mem (f 1))]
        rfl }

/-- A non-unital subalgebra `B` of `A` is a graded subalgebra induced by `𝒜` if every `b ∈ B`
splits into an `𝒜 0 ∩ B` part and an `𝒜 1 ∩ B` part. -/
def IsInducedSuperSubalgebra (F : Type*) {A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    (𝒜 : ZMod 2 → Submodule F A) (B : NonUnitalSubalgebra F A) : Prop :=
  ∀ b ∈ B, ∃ b₀ ∈ B, b₀ ∈ 𝒜 0 ∧ ∃ b₁ ∈ B, b₁ ∈ 𝒜 1 ∧ b = b₀ + b₁

/-- Definitional formula for `IsInducedSuperSubalgebra`. -/
theorem isInducedSuperSubalgebra_def (F : Type*) {A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] (𝒜 : ZMod 2 → Submodule F A) (B : NonUnitalSubalgebra F A) :
    IsInducedSuperSubalgebra F 𝒜 B =
      ∀ b ∈ B, ∃ b₀ ∈ B, b₀ ∈ 𝒜 0 ∧ ∃ b₁ ∈ B, b₁ ∈ 𝒜 1 ∧ b = b₀ + b₁ := rfl

/-- Restricted `ZMod 2` grading on a `NonUnitalSubalgebra F A` induced by `𝒜`. -/
def inducedGrading {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    (𝒜 : ZMod 2 → Submodule F A) (B : NonUnitalSubalgebra F A) (i : ZMod 2) : Submodule F B :=
  (𝒜 i).comap B.toSubmodule.subtype

@[simp, grind =]
theorem mem_inducedGrading_iff {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    {𝒜 : ZMod 2 → Submodule F A} {B : NonUnitalSubalgebra F A} {i : ZMod 2} {b : B} :
    b ∈ inducedGrading 𝒜 B i ↔ (b : A) ∈ 𝒜 i := Iff.rfl

/-- An induced graded subalgebra inherits `IsSuperGrading`. -/
theorem isSuperGrading_inducedGrading {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    {𝒜 : ZMod 2 → Submodule F A} {B : NonUnitalSubalgebra F A} (h𝒜 : IsSuperGrading F 𝒜)
    (hB : IsInducedSuperSubalgebra F 𝒜 B) :
    IsSuperGrading F (inducedGrading 𝒜 B) := by
  refine ⟨fun b ↦ ?_, ?_, fun i j x hx y hy ↦ h𝒜.mul_mem hx hy⟩
  · obtain ⟨b₀, hb₀B, hb₀0, b₁, hb₁B, hb₁1, hsum⟩ := hB b.1 b.2
    exact ⟨⟨b₀, hb₀B⟩, hb₀0, ⟨b₁, hb₁B⟩, hb₁1, Subtype.ext hsum⟩
  · rw [Submodule.disjoint_def]
    intro b h0 h1
    exact Subtype.ext (h𝒜.eq_zero_of_mem_both h0 h1)

/-- A non-unital `F`-algebra homomorphism `φ : A →ₙₐ[F] B` is a homomorphism of superalgebras if it
maps `𝒜 i` into `ℬ i` for `i = 0, 1`. -/
def IsSuperHom {F A B : Type*} [CommRing F] [NonUnitalRing A] [Module F A] [NonUnitalRing B]
    [Module F B] (𝒜 : ZMod 2 → Submodule F A) (ℬ : ZMod 2 → Submodule F B)
    (φ : A →ₙₐ[F] B) : Prop :=
  ∀ i : ZMod 2, ∀ x ∈ 𝒜 i, φ x ∈ ℬ i

/-- Definitional formula for `IsSuperHom`. -/
theorem isSuperHom_def {F A B : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [NonUnitalRing B] [Module F B] (𝒜 : ZMod 2 → Submodule F A) (ℬ : ZMod 2 → Submodule F B)
    (φ : A →ₙₐ[F] B) :
    IsSuperHom 𝒜 ℬ φ = ∀ i : ZMod 2, ∀ x ∈ 𝒜 i, φ x ∈ ℬ i := rfl

/-- The inclusion of `B` with `inducedGrading 𝒜 B` into `(A, 𝒜)` is a superalgebra homomorphism. -/
theorem isSuperHom_inclusion {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    (𝒜 : ZMod 2 → Submodule F A) (B : NonUnitalSubalgebra F A) :
    IsSuperHom (inducedGrading 𝒜 B) 𝒜
      { toFun := Subtype.val
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  fun _ _ hx ↦ hx

/-- Bundled isomorphism of non-unital `F`-superalgebras `(A, 𝒜)` and `(B, ℬ)`, consisting of a
non-unital `F`-algebra equivalence `A ≃ₙₐ[F] B` preserving both `ZMod 2` components in both
directions. -/
structure SuperAlgEquiv (F : Type*) {A B : Type*} [CommRing F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [NonUnitalRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]
    (𝒜 : ZMod 2 → Submodule F A) (ℬ : ZMod 2 → Submodule F B) extends A ≃ₙₐ[F] B where
  /-- Forward preservation of homogeneous components. -/
  map_mem' : ∀ (i : ZMod 2) {x : A}, x ∈ 𝒜 i → toNonUnitalAlgEquiv x ∈ ℬ i
  /-- Inverse preservation of homogeneous components. -/
  symm_map_mem' : ∀ (i : ZMod 2) {y : B}, y ∈ ℬ i → toNonUnitalAlgEquiv.symm y ∈ 𝒜 i

namespace SuperAlgEquiv

section Basic

variable {F A B C : Type*} [CommRing F]
  [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
  [NonUnitalRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]
  [NonUnitalRing C] [Module F C] [IsScalarTower F C C] [SMulCommClass F C C]
  {𝒜 : ZMod 2 → Submodule F A} {ℬ : ZMod 2 → Submodule F B} {𝒞 : ZMod 2 → Submodule F C}

instance : FunLike (SuperAlgEquiv F 𝒜 ℬ) A B where
  coe e := e.toNonUnitalAlgEquiv
  coe_injective := fun e₁ e₂ h ↦ by
    cases e₁; cases e₂; congr
    exact DFunLike.coe_injective h

@[simp, grind =]
theorem coe_toNonUnitalAlgEquiv (e : SuperAlgEquiv F 𝒜 ℬ) :
    ⇑e.toNonUnitalAlgEquiv = ⇑e := rfl

theorem map_mem (e : SuperAlgEquiv F 𝒜 ℬ) {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) :
    e x ∈ ℬ i := e.map_mem' i hx

/-- Identity superalgebra equivalence. -/
def refl (𝒜 : ZMod 2 → Submodule F A) : SuperAlgEquiv F 𝒜 𝒜 where
  toNonUnitalAlgEquiv := NonUnitalAlgEquiv.refl F A
  map_mem' _ _ hx := hx
  symm_map_mem' _ _ hx := hx

/-- Inverse superalgebra equivalence. -/
def symm (e : SuperAlgEquiv F 𝒜 ℬ) : SuperAlgEquiv F ℬ 𝒜 where
  toNonUnitalAlgEquiv := e.toNonUnitalAlgEquiv.symm
  map_mem' i _ hy := e.symm_map_mem' i hy
  symm_map_mem' i _ hx := e.map_mem' i hx

/-- Composition of superalgebra equivalences. -/
def trans (e₁ : SuperAlgEquiv F 𝒜 ℬ) (e₂ : SuperAlgEquiv F ℬ 𝒞) : SuperAlgEquiv F 𝒜 𝒞 where
  toNonUnitalAlgEquiv := e₁.toNonUnitalAlgEquiv.trans e₂.toNonUnitalAlgEquiv
  map_mem' i _ hx := e₂.map_mem' i (e₁.map_mem' i hx)
  symm_map_mem' i _ hz := e₁.symm_map_mem' i (e₂.symm_map_mem' i hz)

@[simp]
theorem symm_apply_apply (e : SuperAlgEquiv F 𝒜 ℬ) (x : A) : e.symm (e x) = x :=
  e.toNonUnitalAlgEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply (e : SuperAlgEquiv F 𝒜 ℬ) (y : B) : e (e.symm y) = y :=
  e.toNonUnitalAlgEquiv.apply_symm_apply y

/-- Superhomomorphism view of `e : SuperAlgEquiv F 𝒜 ℬ`. -/
theorem isSuperHom_toNonUnitalAlgHom (e : SuperAlgEquiv F 𝒜 ℬ) :
    IsSuperHom 𝒜 ℬ (e.toNonUnitalAlgEquiv : A →ₙₐ[F] B) :=
  fun i _ hx ↦ e.map_mem' i hx

/-- Constructor of `SuperAlgEquiv` from a forward grade-preserving `NonUnitalAlgEquiv` when both
gradings satisfy `IsSuperGrading`. -/
def ofIsSuperGrading (h𝒜 : IsSuperGrading F 𝒜) (hℬ : IsSuperGrading F ℬ)
    (e : A ≃ₙₐ[F] B) (he : ∀ (i : ZMod 2) {x : A}, x ∈ 𝒜 i → e x ∈ ℬ i) :
    SuperAlgEquiv F 𝒜 ℬ where
  toNonUnitalAlgEquiv := e
  map_mem' := he
  symm_map_mem' i {y} hy := by
    obtain ⟨a₀, ha₀, a₁, ha₁, hsum⟩ := h𝒜.exists_add (e.symm y)
    have hey : y = e a₀ + e a₁ := by
      calc y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e (a₀ + a₁) := by rw [hsum]
        _ = e a₀ + e a₁ := map_add e a₀ a₁
    fin_cases i
    · have h1 : e a₁ = y - e a₀ := eq_sub_of_add_eq' hey.symm
      have h1_mem0 : e a₁ ∈ ℬ 0 := h1 ▸ (ℬ 0).sub_mem hy (he 0 ha₀)
      have ha1_z : a₁ = 0 := e.injective ((hℬ.eq_zero_of_mem_both h1_mem0 (he 1 ha₁)).trans
        (map_zero e).symm)
      have heq : e.symm y = a₀ := by rw [hsum, ha1_z, add_zero]
      rw [heq]; exact ha₀
    · have h0 : e a₀ = y - e a₁ := eq_sub_of_add_eq hey.symm
      have h0_mem1 : e a₀ ∈ ℬ 1 := h0 ▸ (ℬ 1).sub_mem hy (he 1 ha₁)
      have ha0_z : a₀ = 0 := e.injective ((hℬ.eq_zero_of_mem_both (he 0 ha₀) h0_mem1).trans
        (map_zero e).symm)
      have heq : e.symm y = a₁ := by rw [hsum, ha0_z, zero_add]
      rw [heq]; exact ha₁

end Basic

end SuperAlgEquiv

/-- Countably infinite graded variable alphabet $Y \cup Z$, with even variables `y i` and odd
variables `z j`. -/
inductive SuperVar : Type
  | y (i : ℕ)
  | z (j : ℕ)
  deriving DecidableEq

namespace SuperVar

/-- Boolean predicate detecting odd variables `z j` in `SuperVar`. -/
def isZ : SuperVar → Bool
  | y _ => false
  | z _ => true

@[simp, grind =]
theorem isZ_y (i : ℕ) : (y i).isZ = false := rfl

@[simp, grind =]
theorem isZ_z (j : ℕ) : (z j).isZ = true := rfl

/-- Lexicographic order key on `SuperVar` embedding all even variables `y i` strictly before all
odd variables `z j`. -/
def toLexKey : SuperVar → Bool ×ₗ ℕ
  | y i => toLex (false, i)
  | z j => toLex (true, j)

theorem toLexKey_injective : Function.Injective SuperVar.toLexKey := fun a b h ↦ by
  cases a with
  | y i =>
    cases b with
    | y i' =>
      have h' : (false, i) = (false, i') := toLex.injective h
      exact congrArg (fun p : Bool × ℕ ↦ y p.2) h'
    | z j' =>
      have h' : (false, i) = (true, j') := toLex.injective h
      simp at h'
  | z j =>
    cases b with
    | y i' =>
      have h' : (true, j) = (false, i') := toLex.injective h
      simp at h'
    | z j' =>
      have h' : (true, j) = (true, j') := toLex.injective h
      exact congrArg (fun p : Bool × ℕ ↦ z p.2) h'

instance instLinearOrder : LinearOrder SuperVar :=
  LinearOrder.lift' SuperVar.toLexKey toLexKey_injective

@[simp, grind =]
theorem y_lt_y_iff {i j : ℕ} : y i < y j ↔ i < j := by
  change SuperVar.toLexKey (y i) < SuperVar.toLexKey (y j) ↔ i < j
  simp [SuperVar.toLexKey, Prod.Lex.lt_iff]
@[simp, grind =]
theorem y_le_y_iff {i j : ℕ} : y i ≤ y j ↔ i ≤ j := by rw [← not_lt, y_lt_y_iff, not_lt]
@[simp, grind =]
theorem z_lt_z_iff {i j : ℕ} : z i < z j ↔ i < j := by
  change SuperVar.toLexKey (z i) < SuperVar.toLexKey (z j) ↔ i < j
  simp [SuperVar.toLexKey, Prod.Lex.lt_iff]
@[simp, grind =]
theorem z_le_z_iff {i j : ℕ} : z i ≤ z j ↔ i ≤ j := by rw [← not_lt, z_lt_z_iff, not_lt]
@[simp]
theorem y_lt_z (i j : ℕ) : y i < z j := by
  change SuperVar.toLexKey (y i) < SuperVar.toLexKey (z j)
  simp [SuperVar.toLexKey, Prod.Lex.lt_iff]
@[simp]
theorem not_z_lt_y (i j : ℕ) : ¬ z i < y j := not_lt_of_gt (y_lt_z j i)
@[simp]
theorem not_z_le_y (i j : ℕ) : ¬ z i ≤ y j := not_le_of_gt (y_lt_z j i)
theorem y_injective : Function.Injective SuperVar.y := fun _ _ h ↦ by injection h
theorem z_injective : Function.Injective SuperVar.z := fun _ _ h ↦ by injection h

end SuperVar

/-- Degree in $Z$ of a nonempty word `w : FreeSemigroup SuperVar`, counting occurrences of odd
variables `SuperVar.z j`. -/
def zDegSemigroup (w : FreeSemigroup SuperVar) : ℕ :=
  w.toFreeMonoid.toList.countP SuperVar.isZ
/-- Definitional formula for `zDegSemigroup`. -/
theorem zDegSemigroup_def (w : FreeSemigroup SuperVar) :
    zDegSemigroup w = w.toFreeMonoid.toList.countP SuperVar.isZ := rfl
@[simp, grind =]
theorem zDegSemigroup_of_y (i : ℕ) : zDegSemigroup (FreeSemigroup.of (.y i)) = 0 := by
  simp [zDegSemigroup]
@[simp, grind =]
theorem zDegSemigroup_of_z (j : ℕ) : zDegSemigroup (FreeSemigroup.of (.z j)) = 1 := by
  simp [zDegSemigroup]
@[simp, grind =]
theorem zDegSemigroup_mul (u v : FreeSemigroup SuperVar) :
    zDegSemigroup (u * v) = zDegSemigroup u + zDegSemigroup v := by
  simp [zDegSemigroup, List.countP_append]
@[simp]
theorem zDegSemigroup_map_y (w : FreeSemigroup ℕ) :
    zDegSemigroup (FreeSemigroup.map SuperVar.y w) = 0 := by
  induction w using FreeSemigroup.recOnMul with | ih1 i => simp | ih2 i u _ ih => simp [ih]

/-- Canonical $\mathbb{Z}_2$-grading `(ℱ⁰, ℱ¹)` on `NonUnitalFreeAlgebra F SuperVar`, where `ℱⁱ`
consists of polynomials whose nonzero word coefficients all have `zDegSemigroup w : ZMod 2` equal
to `i`. -/
def freeSuperGrading (F : Type*) [CommRing F] (i : ZMod 2) :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) where
  carrier := {f | ∀ w : FreeSemigroup SuperVar, f.coeff w ≠ 0 → (zDegSemigroup w : ZMod 2) = i}
  zero_mem' w hw := by simp at hw
  add_mem' {f g} hf hg w hw := by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hw
    by_cases hfw : f.coeff w = 0
    · rw [hfw, zero_add] at hw; exact hg w hw
    · exact hf w hfw
  smul_mem' c {f} hf w hw := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hw
    exact hf w (right_ne_zero_of_mul hw)

@[simp, grind =]
theorem mem_freeSuperGrading_iff {F : Type*} [CommRing F] {i : ZMod 2}
    {f : NonUnitalFreeAlgebra F SuperVar} :
    f ∈ freeSuperGrading F i ↔
      ∀ w : FreeSemigroup SuperVar, f.coeff w ≠ 0 → (zDegSemigroup w : ZMod 2) = i := by rfl

/-- Every word monomial `MonoidAlgebra.single w r` belongs to `freeSuperGrading` of degree
`zDegSemigroup w`. -/
theorem single_mem_freeSuperGrading {F : Type*} [CommRing F] (w : FreeSemigroup SuperVar)
    (r : F) :
    MonoidAlgebra.single w r ∈ freeSuperGrading F (zDegSemigroup w : ZMod 2) := by
  rw [mem_freeSuperGrading_iff]
  intro u hu
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hu
  by_cases hwu : w = u
  · subst hwu; rfl
  · simp [hwu] at hu

/-- Every even generator `NonUnitalFreeAlgebra.of (.y i)` belongs to `freeSuperGrading F 0`. -/
theorem of_y_mem_freeSuperGrading_zero (F : Type*) [CommRing F] (i : ℕ) :
    NonUnitalFreeAlgebra.of (.y i) ∈ freeSuperGrading F 0 := by
  have h := single_mem_freeSuperGrading (F := F) (FreeSemigroup.of (.y i)) 1
  simpa [NonUnitalFreeAlgebra.of_def] using h

/-- Every odd generator `NonUnitalFreeAlgebra.of (.z j)` belongs to `freeSuperGrading F 1`. -/
theorem of_z_mem_freeSuperGrading_one (F : Type*) [CommRing F] (j : ℕ) :
    NonUnitalFreeAlgebra.of (.z j) ∈ freeSuperGrading F 1 := by
  have h := single_mem_freeSuperGrading (F := F) (FreeSemigroup.of (.z j)) 1
  simpa [NonUnitalFreeAlgebra.of_def] using h

private noncomputable def filterZModLinearMap (F : Type*) [CommRing F] (i : ZMod 2) :
    NonUnitalFreeAlgebra F SuperVar →ₗ[F] NonUnitalFreeAlgebra F SuperVar :=
  (MonoidAlgebra.coeffLinearEquiv F).symm.toLinearMap.comp
    ((Finsupp.llift (FreeSemigroup SuperVar →₀ F) F F (FreeSemigroup SuperVar)
      fun w : FreeSemigroup SuperVar ↦
        if (zDegSemigroup w : ZMod 2) = i then Finsupp.single w (1 : F) else 0).comp
      (MonoidAlgebra.coeffLinearEquiv F).toLinearMap)

private theorem filterZModLinearMap_single (F : Type*) [CommRing F] (i : ZMod 2)
    (w : FreeSemigroup SuperVar) (r : F) :
    filterZModLinearMap F i (MonoidAlgebra.single w r) =
      if (zDegSemigroup w : ZMod 2) = i then MonoidAlgebra.single w r else 0 := by
  have hsingle : (MonoidAlgebra.coeffLinearEquiv F) (MonoidAlgebra.single w r) =
      Finsupp.single w r := by ext u; simp [MonoidAlgebra.coeff_single]
  rw [filterZModLinearMap, LinearMap.comp_apply]
  rw [LinearMap.comp_apply (g := (MonoidAlgebra.coeffLinearEquiv F).toLinearMap),
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_coe, hsingle, Finsupp.llift_apply,
    Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
  split_ifs <;> simp [Finsupp.smul_single]

private theorem filterZModLinearMap_mem (F : Type*) [CommRing F] (i : ZMod 2)
    (f : NonUnitalFreeAlgebra F SuperVar) : filterZModLinearMap F i f ∈ freeSuperGrading F i := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact (freeSuperGrading F i).zero_mem
  | add a b ha hb => rw [map_add]; exact (freeSuperGrading F i).add_mem ha hb
  | single w r =>
    rw [filterZModLinearMap_single]
    split_ifs with hw
    · exact hw ▸ single_mem_freeSuperGrading w r
    · exact (freeSuperGrading F i).zero_mem

private theorem nonUnital_eq_sum_single {F X : Type*} [CommRing F]
    (f : NonUnitalFreeAlgebra F X) :
    f = ∑ w ∈ f.coeff.support, MonoidAlgebra.single w (f.coeff w) := by
  ext u
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hu : u ∈ f.coeff.support
  · rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [MonoidAlgebra.coeff_single, hwu])
      (fun h ↦ absurd hu h)]
    simp
  · rw [Finset.sum_eq_zero (fun w hw ↦ by
      have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
      simp [MonoidAlgebra.coeff_single, hwu])]
    exact Finsupp.notMem_support_iff.mp hu

private theorem filterZModLinearMap_eq_self_of_mem {F : Type*} [CommRing F] {i : ZMod 2}
    {f : NonUnitalFreeAlgebra F SuperVar} (hf : f ∈ freeSuperGrading F i) :
    filterZModLinearMap F i f = f := by
  have hsum := nonUnital_eq_sum_single f
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hdeg : (zDegSemigroup w : ZMod 2) = i :=
    (mem_freeSuperGrading_iff.mp hf) w (Finsupp.mem_support_iff.mp hw)
  rw [filterZModLinearMap_single, ite_eq_left hdeg]

/-- `(freeSuperGrading F 0, freeSuperGrading F 1)` is a `ZMod 2`-supergrading on
`NonUnitalFreeAlgebra F SuperVar`. -/
theorem isSuperGrading_freeSuperGrading (F : Type*) [CommRing F] :
    IsSuperGrading F (freeSuperGrading F) := by
  refine ⟨fun f ↦ ⟨filterZModLinearMap F 0 f, filterZModLinearMap_mem F 0 f,
      filterZModLinearMap F 1 f, filterZModLinearMap_mem F 1 f, ?_⟩, ?_,
      fun i j f hf g hg ↦ ?_⟩
  · induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add]
      calc a + b = (filterZModLinearMap F 0 a + filterZModLinearMap F 1 a) +
            (filterZModLinearMap F 0 b + filterZModLinearMap F 1 b) := by rw [← ha, ← hb]
        _ = (filterZModLinearMap F 0 a + filterZModLinearMap F 0 b) +
            (filterZModLinearMap F 1 a + filterZModLinearMap F 1 b) := by abel
    | single w r =>
      rw [filterZModLinearMap_single, filterZModLinearMap_single]
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (zDegSemigroup w : ZMod 2) with h0 | h1
      · simp [h0]
      · simp [h1]
  · rw [Submodule.disjoint_def]
    intro f h0 h1
    ext w
    by_contra hw
    have eq0 := (mem_freeSuperGrading_iff.mp h0) w hw
    have eq1 := (mem_freeSuperGrading_iff.mp h1) w hw
    exact absurd (eq0.symm.trans eq1) (by decide)
  · rw [← filterZModLinearMap_eq_self_of_mem hf, ← filterZModLinearMap_eq_self_of_mem hg]
    have hmul_single : ∀ (u v : FreeSemigroup SuperVar) (r s : F),
        (zDegSemigroup u : ZMod 2) = i → (zDegSemigroup v : ZMod 2) = j →
          MonoidAlgebra.single u r * MonoidAlgebra.single v s ∈ freeSuperGrading F (i + j) := by
      intro u v r s hu hv
      rw [MonoidAlgebra.single_mul_single]
      have hdeg : (zDegSemigroup (u * v) : ZMod 2) = i + j := by
        rw [zDegSemigroup_mul, Nat.cast_add, hu, hv]
      exact hdeg ▸ single_mem_freeSuperGrading (u * v) (r * s)
    have hleft : ∀ a : NonUnitalFreeAlgebra F SuperVar,
        ∀ b : NonUnitalFreeAlgebra F SuperVar,
          filterZModLinearMap F i a * filterZModLinearMap F j b ∈ freeSuperGrading F (i + j) := by
      intro a b
      induction a using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero, zero_mul]; exact (freeSuperGrading F (i + j)).zero_mem
      | add a₁ a₂ ha₁ ha₂ =>
        rw [map_add, add_mul]; exact (freeSuperGrading F (i + j)).add_mem ha₁ ha₂
      | single u r =>
        rw [filterZModLinearMap_single]
        split_ifs with hu
        · induction b using MonoidAlgebra.induction_linear with
          | zero => rw [map_zero, mul_zero]; exact (freeSuperGrading F (i + j)).zero_mem
          | add b₁ b₂ hb₁ hb₂ =>
            rw [map_add, mul_add]; exact (freeSuperGrading F (i + j)).add_mem hb₁ hb₂
          | single v s =>
            rw [filterZModLinearMap_single]
            split_ifs with hv
            · exact hmul_single u v r s hu hv
            · rw [mul_zero]; exact (freeSuperGrading F (i + j)).zero_mem
        · rw [zero_mul]; exact (freeSuperGrading F (i + j)).zero_mem
    exact hleft f g

/-- Canonical embedding `F⟨Y⟩ →ₙₐ[F] F⟨Y ∪ Z⟩` sending `i : ℕ` to `SuperVar.y i`. -/
noncomputable def embedY (F : Type*) [CommRing F] :
    NonUnitalFreeAlgebra F ℕ →ₙₐ[F] NonUnitalFreeAlgebra F SuperVar :=
  NonUnitalFreeAlgebra.rename SuperVar.y

/-- Definitional formula for `embedY`. -/
theorem embedY_def (F : Type*) [CommRing F] :
    embedY F = NonUnitalFreeAlgebra.rename SuperVar.y := rfl

@[simp, grind =]
theorem embedY_of (F : Type*) [CommRing F] (i : ℕ) :
    embedY F (NonUnitalFreeAlgebra.of i) = NonUnitalFreeAlgebra.of (.y i) := by
  simp [embedY_def]

/-- `embedY F` is injective. -/
theorem embedY_injective (F : Type*) [CommRing F] :
    Function.Injective (embedY F) := fun f g hfg ↦ by
  ext w
  rw [← NonUnitalFreeAlgebra.coeff_rename_of_injective SuperVar.y_injective f w,
    ← NonUnitalFreeAlgebra.coeff_rename_of_injective SuperVar.y_injective g w]
  exact congrArg (fun p : NonUnitalFreeAlgebra F SuperVar ↦ p.coeff _) hfg

/-- Every polynomial in the image of `embedY F` lies in `freeSuperGrading F 0`. -/
theorem embedY_mem_freeSuperGrading_zero (F : Type*) [CommRing F]
    (f : NonUnitalFreeAlgebra F ℕ) :
    embedY F f ∈ freeSuperGrading F 0 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact (freeSuperGrading F 0).zero_mem
  | add a b ha hb => rw [map_add]; exact (freeSuperGrading F 0).add_mem ha hb
  | single w r =>
    rw [embedY_def, NonUnitalFreeAlgebra.rename_single]
    have hmem := single_mem_freeSuperGrading (FreeSemigroup.map SuperVar.y w) r
    rwa [zDegSemigroup_map_y, Nat.cast_zero] at hmem

private theorem exists_map_y_of_zDegSemigroup_eq_zero {w : FreeSemigroup SuperVar}
    (hw : zDegSemigroup w = 0) :
    ∃ u : FreeSemigroup ℕ, FreeSemigroup.map SuperVar.y u = w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x =>
    cases x with
    | y i => exact ⟨FreeSemigroup.of i, FreeSemigroup.map_of SuperVar.y i⟩
    | z j => simp at hw
  | ih2 x v _ ih =>
    rw [zDegSemigroup_mul] at hw
    cases x with
    | y i =>
      simp only [zDegSemigroup_of_y, zero_add] at hw
      obtain ⟨u, rfl⟩ := ih hw
      exact ⟨FreeSemigroup.of i * u, by rw [map_mul, FreeSemigroup.map_of]⟩
    | z j =>
      simp only [zDegSemigroup_of_z] at hw
      omega

/-- The image of `embedY F` is precisely the set of $Z$-free polynomials in
`NonUnitalFreeAlgebra F SuperVar` (all lying inside `freeSuperGrading F 0`). -/
theorem range_embedY (F : Type*) [CommRing F] :
    Set.range (embedY F) =
      {f : NonUnitalFreeAlgebra F SuperVar |
        ∀ w : FreeSemigroup SuperVar, f.coeff w ≠ 0 → zDegSemigroup w = 0} := by
  ext f
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨g, rfl⟩ w hw
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp at hw
    | add a b ha hb =>
      rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply] at hw
      by_cases haw : (embedY F a).coeff w = 0
      · rw [haw, zero_add] at hw; exact hb hw
      · exact ha haw
    | single u r =>
      rw [embedY_def, NonUnitalFreeAlgebra.rename_single, MonoidAlgebra.coeff_single,
        Finsupp.single_apply] at hw
      by_cases hwu : FreeSemigroup.map SuperVar.y u = w
      · subst hwu; exact zDegSemigroup_map_y u
      · simp [hwu] at hw
  · have hsum := nonUnital_eq_sum_single f
    choose pre hpre using fun w : f.coeff.support ↦
      exists_map_y_of_zDegSemigroup_eq_zero (hf w.1 (Finsupp.mem_support_iff.mp w.2))
    refine ⟨∑ w : f.coeff.support, MonoidAlgebra.single (pre w) (f.coeff w.1), ?_⟩
    rw [map_sum]
    conv_rhs => rw [hsum, ← Finset.sum_attach f.coeff.support]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [embedY_def, NonUnitalFreeAlgebra.rename_single, hpre w]

/-- A valuation `v : SuperVar → A` is a **supervaluation** into `(A, 𝒜)` if `v (y i) ∈ 𝒜 0` and
`v (z j) ∈ 𝒜 1` for all `i, j : ℕ`. -/
def IsSuperValuation {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    (𝒜 : ZMod 2 → Submodule F A) (v : SuperVar → A) : Prop :=
  (∀ i : ℕ, v (.y i) ∈ 𝒜 0) ∧ (∀ j : ℕ, v (.z j) ∈ 𝒜 1)

/-- Definitional formula for `IsSuperValuation`. -/
theorem isSuperValuation_def {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    (𝒜 : ZMod 2 → Submodule F A) (v : SuperVar → A) :
    IsSuperValuation 𝒜 v = ((∀ i : ℕ, v (.y i) ∈ 𝒜 0) ∧ (∀ j : ℕ, v (.z j) ∈ 𝒜 1)) := rfl

/-- Evaluating a supervaluation `v` gives a superalgebra homomorphism `(ℱ⁰, ℱ¹) → (𝒜 0, 𝒜 1)`. -/
theorem isSuperHom_eval_of_isSuperValuation {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {𝒜 : ZMod 2 → Submodule F A}
    (h𝒜 : IsSuperGrading F 𝒜) {v : SuperVar → A} (hv : IsSuperValuation 𝒜 v) :
    IsSuperHom (freeSuperGrading F) 𝒜 (NonUnitalFreeAlgebra.eval v) := by
  have hword : ∀ w : FreeSemigroup SuperVar,
      FreeSemigroup.lift v w ∈ 𝒜 (zDegSemigroup w : ZMod 2) := fun w ↦ by
    induction w using FreeSemigroup.recOnMul with
    | ih1 x =>
      cases x with
      | y i => simpa using hv.1 i
      | z j => simpa using hv.2 j
    | ih2 x u _ ih =>
      rw [map_mul, FreeSemigroup.lift_of, zDegSemigroup_mul, Nat.cast_add]
      cases x with
      | y i =>
        have h0 : (0 : ZMod 2) + (zDegSemigroup u : ZMod 2) = (zDegSemigroup u : ZMod 2) :=
          zero_add _
        rw [zDegSemigroup_of_y, Nat.cast_zero, h0]
        simpa using h𝒜.mul_mem (hv.1 i) ih
      | z j =>
        rw [zDegSemigroup_of_z, Nat.cast_one]
        exact h𝒜.mul_mem (hv.2 j) ih
  intro i f hf
  rw [← filterZModLinearMap_eq_self_of_mem hf]
  have hstep : ∀ g : NonUnitalFreeAlgebra F SuperVar,
      NonUnitalFreeAlgebra.eval v (filterZModLinearMap F i g) ∈ 𝒜 i := fun g ↦ by
    induction g using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]; exact (𝒜 i).zero_mem
    | add a b ha hb => rw [map_add, map_add]; exact (𝒜 i).add_mem ha hb
    | single w r =>
      rw [filterZModLinearMap_single]
      split_ifs with hw
      · rw [NonUnitalFreeAlgebra.eval_single]
        exact (𝒜 i).smul_mem r (hw ▸ hword w)
      · rw [map_zero]; exact (𝒜 i).zero_mem
  exact hstep f

/-- `f : NonUnitalFreeAlgebra F SuperVar` is a **polynomial superidentity** for `(A, 𝒜)` if
`eval v f = 0` for every supervaluation `v : SuperVar → A`. -/
def IsSuperIdentity (F : Type*) {A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (𝒜 : ZMod 2 → Submodule F A)
    (f : NonUnitalFreeAlgebra F SuperVar) : Prop :=
  ∀ v : SuperVar → A, IsSuperValuation 𝒜 v → NonUnitalFreeAlgebra.eval v f = 0

/-- Definitional formula for `IsSuperIdentity`. -/
theorem isSuperIdentity_def (F : Type*) {A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (𝒜 : ZMod 2 → Submodule F A)
    (f : NonUnitalFreeAlgebra F SuperVar) :
    IsSuperIdentity F 𝒜 f =
      ∀ v : SuperVar → A, IsSuperValuation 𝒜 v → NonUnitalFreeAlgebra.eval v f = 0 := rfl

/-- A superalgebra endomorphism of `NonUnitalFreeAlgebra F SuperVar` is a non-unital `F`-algebra
endomorphism preserving `freeSuperGrading F`. -/
def IsSuperEndo (F : Type*) [CommRing F]
    (φ : NonUnitalFreeAlgebra F SuperVar →ₙₐ[F] NonUnitalFreeAlgebra F SuperVar) : Prop :=
  IsSuperHom (freeSuperGrading F) (freeSuperGrading F) φ

/-- Definitional formula for `IsSuperEndo`. -/
theorem isSuperEndo_def (F : Type*) [CommRing F]
    (φ : NonUnitalFreeAlgebra F SuperVar →ₙₐ[F] NonUnitalFreeAlgebra F SuperVar) :
    IsSuperEndo F φ = IsSuperHom (freeSuperGrading F) (freeSuperGrading F) φ := rfl

/-- Universal constructor for superalgebra endomorphisms of `F⟨Y ∪ Z⟩`: `eval σ` is a super
endomorphism whenever `σ` is a supervaluation into `freeSuperGrading F`. -/
theorem isSuperEndo_eval {F : Type*} [CommRing F]
    {σ : SuperVar → NonUnitalFreeAlgebra F SuperVar}
    (hσ : IsSuperValuation (freeSuperGrading F) σ) :
    IsSuperEndo F (NonUnitalFreeAlgebra.eval σ) :=
  isSuperHom_eval_of_isSuperValuation (isSuperGrading_freeSuperGrading F) hσ

/-- An `F`-submodule `I` of `NonUnitalFreeAlgebra F SuperVar` is a **$T_2$-ideal** if it is a
two-sided ideal closed under all superalgebra endomorphisms `IsSuperEndo F`. -/
def IsT2Ideal (F : Type*) [CommRing F]
    (I : Submodule F (NonUnitalFreeAlgebra F SuperVar)) : Prop :=
  (∀ g : NonUnitalFreeAlgebra F SuperVar, ∀ f ∈ I, g * f ∈ I) ∧
    (∀ f ∈ I, ∀ g : NonUnitalFreeAlgebra F SuperVar, f * g ∈ I) ∧
    (∀ φ : NonUnitalFreeAlgebra F SuperVar →ₙₐ[F] NonUnitalFreeAlgebra F SuperVar,
      IsSuperEndo F φ → ∀ f ∈ I, φ f ∈ I)

/-- Definitional formula for `IsT2Ideal`. -/
theorem isT2Ideal_def (F : Type*) [CommRing F]
    (I : Submodule F (NonUnitalFreeAlgebra F SuperVar)) :
    IsT2Ideal F I =
      ((∀ g : NonUnitalFreeAlgebra F SuperVar, ∀ f ∈ I, g * f ∈ I) ∧
        (∀ f ∈ I, ∀ g : NonUnitalFreeAlgebra F SuperVar, f * g ∈ I) ∧
        (∀ φ : NonUnitalFreeAlgebra F SuperVar →ₙₐ[F] NonUnitalFreeAlgebra F SuperVar,
          IsSuperEndo F φ → ∀ f ∈ I, φ f ∈ I)) := rfl

/-- The $T_2$-ideal $\mathrm{Id}^{\mathrm{gr}}(A) = \mathrm{Id}(\mathcal{A}^{(0)},
\mathcal{A}^{(1)})$ of all polynomial superidentities of `(A, 𝒜)`. -/
def superId (F : Type*) {A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (𝒜 : ZMod 2 → Submodule F A) :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) where
  carrier := {f | IsSuperIdentity F 𝒜 f}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg v hv := by rw [map_add, hf v hv, hg v hv, add_zero]
  smul_mem' r _ hf v hv := by rw [map_smul, hf v hv, smul_zero]

@[simp, grind =]
theorem mem_superId_iff {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {𝒜 : ZMod 2 → Submodule F A}
    {f : NonUnitalFreeAlgebra F SuperVar} :
    f ∈ superId F 𝒜 ↔ IsSuperIdentity F 𝒜 f := Iff.rfl

/-- `superId F 𝒜` is a $T_2$-ideal whenever `𝒜` satisfies `IsSuperGrading F 𝒜`. -/
theorem isT2Ideal_superId {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {𝒜 : ZMod 2 → Submodule F A}
    (h𝒜 : IsSuperGrading F 𝒜) :
    IsT2Ideal F (superId F 𝒜) := by
  refine ⟨fun g f hf v hv ↦ by rw [map_mul, hf v hv, mul_zero],
    fun f hf g v hv ↦ by rw [map_mul, hf v hv, zero_mul],
    fun φ hφ f hf v hv ↦ ?_⟩
  let v' : SuperVar → A := NonUnitalFreeAlgebra.eval v ∘ φ ∘ NonUnitalFreeAlgebra.of
  have hcomp : (NonUnitalFreeAlgebra.eval v).comp φ = NonUnitalFreeAlgebra.eval v' := by
    ext x; simp [v']
  have hv' : IsSuperValuation 𝒜 v' := by
    have heval := isSuperHom_eval_of_isSuperValuation h𝒜 hv
    refine ⟨fun i ↦ heval 0 _ (hφ 0 _ (of_y_mem_freeSuperGrading_zero F i)),
      fun j ↦ heval 1 _ (hφ 1 _ (of_z_mem_freeSuperGrading_one F j))⟩
  rw [← NonUnitalAlgHom.comp_apply, hcomp]
  exact hf v' hv'

/-- Injective superalgebra homomorphisms reflect superidentities: `superId F ℬ ≤ superId F 𝒜`. -/
theorem superId_le_of_injective {F A B : Type*} [CommRing F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [NonUnitalRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]
    {𝒜 : ZMod 2 → Submodule F A} {ℬ : ZMod 2 → Submodule F B}
    (φ : A →ₙₐ[F] B) (hφ : IsSuperHom 𝒜 ℬ φ) (hinj : Function.Injective φ) :
    superId F ℬ ≤ superId F 𝒜 := fun f hf v hv ↦ hinj <| by
  rw [map_zero, ← NonUnitalAlgHom.comp_apply, NonUnitalFreeAlgebra.comp_eval]
  exact hf (φ ∘ v) ⟨fun i ↦ hφ 0 _ (hv.1 i), fun j ↦ hφ 1 _ (hv.2 j)⟩

/-- Invariance of `superId` under `SuperAlgEquiv`. -/
theorem SuperAlgEquiv.superId_eq {F A B : Type*} [CommRing F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [NonUnitalRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]
    {𝒜 : ZMod 2 → Submodule F A} {ℬ : ZMod 2 → Submodule F B} (e : SuperAlgEquiv F 𝒜 ℬ) :
    superId F 𝒜 = superId F ℬ := by
  let eF : A →ₙₐ[F] B :=
    { toFun := e.toNonUnitalAlgEquiv
      map_zero' := map_zero e.toNonUnitalAlgEquiv
      map_add' := map_add e.toNonUnitalAlgEquiv
      map_mul' := map_mul e.toNonUnitalAlgEquiv
      map_smul' := map_smul e.toNonUnitalAlgEquiv }
  let eB : B →ₙₐ[F] A :=
    { toFun := e.symm.toNonUnitalAlgEquiv
      map_zero' := map_zero e.symm.toNonUnitalAlgEquiv
      map_add' := map_add e.symm.toNonUnitalAlgEquiv
      map_mul' := map_mul e.symm.toNonUnitalAlgEquiv
      map_smul' := map_smul e.symm.toNonUnitalAlgEquiv }
  exact le_antisymm
    (superId_le_of_injective eB e.symm.isSuperHom_toNonUnitalAlgHom
      e.symm.toNonUnitalAlgEquiv.injective)
    (superId_le_of_injective eF e.isSuperHom_toNonUnitalAlgHom e.toNonUnitalAlgEquiv.injective)

/-- Even-variable specialization: `embedY F f ∈ superId F 𝒜` if and only if the even subalgebra
`𝒜 0` satisfies `f` as an ordinary non-unital polynomial identity. -/
theorem embedY_mem_superId_iff {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {𝒜 : ZMod 2 → Submodule F A}
    (f : NonUnitalFreeAlgebra F ℕ) :
    embedY F f ∈ superId F 𝒜 ↔
      ∀ u : ℕ → A, (∀ i, u i ∈ 𝒜 0) → NonUnitalFreeAlgebra.eval u f = 0 := by
  refine ⟨fun hf u hu ↦ ?_, fun hf v hv ↦ ?_⟩
  · let v : SuperVar → A := fun x ↦ match x with | .y i => u i | .z _ => 0
    have hv : IsSuperValuation 𝒜 v := ⟨hu, fun _ ↦ (𝒜 1).zero_mem⟩
    have heq := hf v hv
    rwa [embedY_def, NonUnitalFreeAlgebra.eval_rename_apply] at heq
  · rw [embedY_def, NonUnitalFreeAlgebra.eval_rename_apply]
    exact hf (v ∘ SuperVar.y) hv.1

/-- The $T_2$-ideal $\langle S \rangle_{T_2}$ generated by a subset
`S : Set (NonUnitalFreeAlgebra F SuperVar)`, defined as the infimum of all $T_2$-ideals containing
`S`. -/
noncomputable def t2IdealSpan (F : Type*) [CommRing F] (S : Set (NonUnitalFreeAlgebra F SuperVar)) :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  sInf {I | IsT2Ideal F I ∧ S ⊆ I}

/-- Definitional formula for `t2IdealSpan`. -/
theorem t2IdealSpan_def (F : Type*) [CommRing F] (S : Set (NonUnitalFreeAlgebra F SuperVar)) :
    t2IdealSpan F S = sInf {I | IsT2Ideal F I ∧ S ⊆ I} := rfl

/-- `t2IdealSpan F S` is always a $T_2$-ideal. -/
theorem isT2Ideal_t2IdealSpan (F : Type*) [CommRing F]
    (S : Set (NonUnitalFreeAlgebra F SuperVar)) :
    IsT2Ideal F (t2IdealSpan F S) := by
  refine ⟨fun g f hf ↦ ?_, fun f hf g ↦ ?_, fun φ hφ f hf ↦ ?_⟩
  · rw [t2IdealSpan_def, Submodule.mem_sInf] at hf ⊢
    exact fun I ⟨hI, hSI⟩ ↦ hI.1 g f (hf I ⟨hI, hSI⟩)
  · rw [t2IdealSpan_def, Submodule.mem_sInf] at hf ⊢
    exact fun I ⟨hI, hSI⟩ ↦ hI.2.1 f (hf I ⟨hI, hSI⟩) g
  · rw [t2IdealSpan_def, Submodule.mem_sInf] at hf ⊢
    exact fun I ⟨hI, hSI⟩ ↦ hI.2.2 φ hφ f (hf I ⟨hI, hSI⟩)

/-- Every generator in `S` belongs to `t2IdealSpan F S`. -/
theorem subset_t2IdealSpan {F : Type*} [CommRing F]
    (S : Set (NonUnitalFreeAlgebra F SuperVar)) :
    S ⊆ t2IdealSpan F S := fun _ hs ↦
  Submodule.mem_sInf.mpr fun _ ⟨_, hSI⟩ ↦ hSI hs

/-- Universal minimality of `t2IdealSpan`: `t2IdealSpan F S ≤ I ↔ S ⊆ I` for any $T_2$-ideal `I`. -/
theorem t2IdealSpan_le_iff {F : Type*} [CommRing F]
    {S : Set (NonUnitalFreeAlgebra F SuperVar)}
    {I : Submodule F (NonUnitalFreeAlgebra F SuperVar)} (hI : IsT2Ideal F I) :
    t2IdealSpan F S ≤ I ↔ S ⊆ I :=
  ⟨Set.Subset.trans (subset_t2IdealSpan S), fun hSI ↦ sInf_le ⟨hI, hSI⟩⟩

/-- Monotonicity of `t2IdealSpan` with respect to set inclusion. -/
theorem t2IdealSpan_mono {F : Type*} [CommRing F]
    {S T : Set (NonUnitalFreeAlgebra F SuperVar)} (hST : S ⊆ T) :
    t2IdealSpan F S ≤ t2IdealSpan F T :=
  (t2IdealSpan_le_iff (isT2Ideal_t2IdealSpan F T)).mpr (hST.trans (subset_t2IdealSpan T))

/-- A subset `S` is a **basis** of a $T_2$-ideal `I` if `I = t2IdealSpan F S`. -/
def IsT2Basis (F : Type*) [CommRing F]
    (I : Submodule F (NonUnitalFreeAlgebra F SuperVar))
    (S : Set (NonUnitalFreeAlgebra F SuperVar)) : Prop :=
  I = t2IdealSpan F S

/-- Definitional formula for `IsT2Basis`. -/
theorem isT2Basis_def (F : Type*) [CommRing F]
    (I : Submodule F (NonUnitalFreeAlgebra F SuperVar))
    (S : Set (NonUnitalFreeAlgebra F SuperVar)) :
    IsT2Basis F I S = (I = t2IdealSpan F S) := rfl

/-- Characterization of `superId F 𝒜 = t2IdealSpan F S` for a superalgebra `(A, 𝒜)`. -/
theorem superId_eq_t2IdealSpan_iff {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {𝒜 : ZMod 2 → Submodule F A}
    (h𝒜 : IsSuperGrading F 𝒜) {S : Set (NonUnitalFreeAlgebra F SuperVar)} :
    superId F 𝒜 = t2IdealSpan F S ↔
      (∀ s ∈ S, IsSuperIdentity F 𝒜 s) ∧ superId F 𝒜 ≤ t2IdealSpan F S := by
  rw [eq_comm, le_antisymm_iff, t2IdealSpan_le_iff (isT2Ideal_superId h𝒜)]
  rfl

/-- An `F`-submodule `I` of `NonUnitalFreeAlgebra F ℕ` is an **ordinary non-unital $T$-ideal** if
it is a two-sided ideal closed under all non-unital `F`-algebra endomorphisms. -/
def IsOrdinaryTIdeal (F : Type*) [CommRing F]
    (I : Submodule F (NonUnitalFreeAlgebra F ℕ)) : Prop :=
  (∀ g : NonUnitalFreeAlgebra F ℕ, ∀ f ∈ I, g * f ∈ I) ∧
    (∀ f ∈ I, ∀ g : NonUnitalFreeAlgebra F ℕ, f * g ∈ I) ∧
    (∀ φ : NonUnitalFreeAlgebra F ℕ →ₙₐ[F] NonUnitalFreeAlgebra F ℕ, ∀ f ∈ I, φ f ∈ I)

/-- Definitional formula for `IsOrdinaryTIdeal`. -/
theorem isOrdinaryTIdeal_def (F : Type*) [CommRing F]
    (I : Submodule F (NonUnitalFreeAlgebra F ℕ)) :
    IsOrdinaryTIdeal F I =
      ((∀ g : NonUnitalFreeAlgebra F ℕ, ∀ f ∈ I, g * f ∈ I) ∧
        (∀ f ∈ I, ∀ g : NonUnitalFreeAlgebra F ℕ, f * g ∈ I) ∧
        (∀ φ : NonUnitalFreeAlgebra F ℕ →ₙₐ[F] NonUnitalFreeAlgebra F ℕ, ∀ f ∈ I, φ f ∈ I)) := rfl

/-- `NonUnitalAlgebra.ordinaryTIdeal F A ℕ` is an ordinary non-unital $T$-ideal. -/
theorem isOrdinaryTIdeal_ordinaryTIdeal (F A : Type*) [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] :
    IsOrdinaryTIdeal F (NonUnitalAlgebra.ordinaryTIdeal F A ℕ) :=
  ⟨fun g _ hf ↦ NonUnitalAlgebra.ordinaryTIdeal_mul_left g hf,
   fun _ hf g ↦ NonUnitalAlgebra.ordinaryTIdeal_mul_right hf g,
   fun φ _ hf ↦ NonUnitalAlgebra.ordinaryTIdeal_comp_nonUnitalAlgHom φ hf⟩

/-- The ordinary non-unital $T$-ideal $\langle S \rangle_T \subseteq F\langle Y\rangle$ generated
by `S : Set (NonUnitalFreeAlgebra F ℕ)`. -/
noncomputable def tIdealSpanNU (F : Type*) [CommRing F] (S : Set (NonUnitalFreeAlgebra F ℕ)) :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  sInf {I | IsOrdinaryTIdeal F I ∧ S ⊆ I}

/-- Definitional formula for `tIdealSpanNU`. -/
theorem tIdealSpanNU_def (F : Type*) [CommRing F] (S : Set (NonUnitalFreeAlgebra F ℕ)) :
    tIdealSpanNU F S = sInf {I | IsOrdinaryTIdeal F I ∧ S ⊆ I} := rfl

/-- `tIdealSpanNU F S` is an ordinary non-unital $T$-ideal. -/
theorem isOrdinaryTIdeal_tIdealSpanNU (F : Type*) [CommRing F]
    (S : Set (NonUnitalFreeAlgebra F ℕ)) :
    IsOrdinaryTIdeal F (tIdealSpanNU F S) := by
  refine ⟨fun g f hf ↦ ?_, fun f hf g ↦ ?_, fun φ f hf ↦ ?_⟩
  · rw [tIdealSpanNU_def, Submodule.mem_sInf] at hf ⊢
    exact fun I ⟨hI, hSI⟩ ↦ hI.1 g f (hf I ⟨hI, hSI⟩)
  · rw [tIdealSpanNU_def, Submodule.mem_sInf] at hf ⊢
    exact fun I ⟨hI, hSI⟩ ↦ hI.2.1 f (hf I ⟨hI, hSI⟩) g
  · rw [tIdealSpanNU_def, Submodule.mem_sInf] at hf ⊢
    exact fun I ⟨hI, hSI⟩ ↦ hI.2.2 φ f (hf I ⟨hI, hSI⟩)

/-- Every generator in `S` belongs to `tIdealSpanNU F S`. -/
theorem subset_tIdealSpanNU {F : Type*} [CommRing F] (S : Set (NonUnitalFreeAlgebra F ℕ)) :
    S ⊆ tIdealSpanNU F S := fun _ hs ↦
  Submodule.mem_sInf.mpr fun _ ⟨_, hSI⟩ ↦ hSI hs

/-- Universal minimality of `tIdealSpanNU`. -/
theorem tIdealSpanNU_le_iff {F : Type*} [CommRing F] {S : Set (NonUnitalFreeAlgebra F ℕ)}
    {I : Submodule F (NonUnitalFreeAlgebra F ℕ)} (hI : IsOrdinaryTIdeal F I) :
    tIdealSpanNU F S ≤ I ↔ S ⊆ I :=
  ⟨Set.Subset.trans (subset_tIdealSpanNU S), fun hSI ↦ sInf_le ⟨hI, hSI⟩⟩

/-- A subset `S` is a **basis** of an ordinary non-unital $T$-ideal `I` if
`I = tIdealSpanNU F S`. -/
def IsOrdinaryTBasis (F : Type*) [CommRing F]
    (I : Submodule F (NonUnitalFreeAlgebra F ℕ))
    (S : Set (NonUnitalFreeAlgebra F ℕ)) : Prop :=
  I = tIdealSpanNU F S

/-- Definitional formula for `IsOrdinaryTBasis`. -/
theorem isOrdinaryTBasis_def (F : Type*) [CommRing F]
    (I : Submodule F (NonUnitalFreeAlgebra F ℕ))
    (S : Set (NonUnitalFreeAlgebra F ℕ)) :
    IsOrdinaryTBasis F I S = (I = tIdealSpanNU F S) := rfl

private theorem odd_mul_odd_mem_t2IdealSpan_zz {F : Type*} [CommRing F]
    {a b : NonUnitalFreeAlgebra F SuperVar}
    (ha : a ∈ freeSuperGrading F 1) (hb : b ∈ freeSuperGrading F 1) :
    a * b ∈ t2IdealSpan F {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1)} := by
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
    match x with
    | .y _ => 0
    | .z 0 => a
    | .z (_ + 1) => b
  have hσ : IsSuperValuation (freeSuperGrading F) σ :=
    ⟨fun _ ↦ (freeSuperGrading F 0).zero_mem,
      fun j ↦ by cases j with | zero => exact ha | succ _ => exact hb⟩
  have hgen : NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) ∈
      t2IdealSpan F {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1)} :=
    subset_t2IdealSpan _ (Set.mem_singleton _)
  have himg := (isT2Ideal_t2IdealSpan F _).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ)
    _ hgen
  simpa [σ] using himg

/-- Any product $z_1 f z_2$ (`of (.z 0) * f * of (.z 1)`) lies in the $T_2$-ideal generated by
$z_1 z_2$ (`of (.z 0) * of (.z 1)`), for every $f \in F\langle Y \cup Z\rangle$. -/
theorem z_mul_mul_z_mem_t2IdealSpan (F : Type*) [CommRing F]
    (f : NonUnitalFreeAlgebra F SuperVar) :
    NonUnitalFreeAlgebra.of (.z 0) * f * NonUnitalFreeAlgebra.of (.z 1) ∈
      t2IdealSpan F {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1)} := by
  have hFG := isSuperGrading_freeSuperGrading F
  obtain ⟨f₀, hf₀, f₁, hf₁, rfl⟩ := hFG.exists_add f
  have hz0 : NonUnitalFreeAlgebra.of (.z 0) ∈ freeSuperGrading F 1 :=
    of_z_mem_freeSuperGrading_one F 0
  have hz1 : NonUnitalFreeAlgebra.of (.z 1) ∈ freeSuperGrading F 1 :=
    of_z_mem_freeSuperGrading_one F 1
  rw [mul_add, add_mul]
  refine (t2IdealSpan F _).add_mem ?_ ?_
  · have hzf0 : NonUnitalFreeAlgebra.of (.z 0) * f₀ ∈ freeSuperGrading F 1 := by
      simpa using hFG.mul_mem hz0 hf₀
    exact odd_mul_odd_mem_t2IdealSpan_zz hzf0 hz1
  · exact (isT2Ideal_t2IdealSpan F _).2.1 _ (odd_mul_odd_mem_t2IdealSpan_zz hz0 hf₁) _

private theorem single_one_mem_t2IdealSpan_zz {F : Type*} [CommRing F]
    (w : FreeSemigroup SuperVar) (hw : 2 ≤ zDegSemigroup w) :
    MonoidAlgebra.single w (1 : F) ∈
      t2IdealSpan F {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1)} := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => cases x <;> simp at hw
  | ih2 x u _ ih =>
    have hsplit : MonoidAlgebra.single (FreeSemigroup.of x * u) (1 : F) =
        NonUnitalFreeAlgebra.of x * MonoidAlgebra.single u (1 : F) := by
      rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single, one_mul]
    rw [hsplit]
    rw [zDegSemigroup_mul] at hw
    cases x with
    | y i =>
      simp only [zDegSemigroup_of_y, zero_add] at hw
      exact (isT2Ideal_t2IdealSpan F _).1 _ _ (ih hw)
    | z j =>
      simp only [zDegSemigroup_of_z] at hw
      by_cases hu2 : 2 ≤ zDegSemigroup u
      · exact (isT2Ideal_t2IdealSpan F _).1 _ _ (ih hu2)
      · have hu1 : zDegSemigroup u = 1 := by omega
        have hu_odd : MonoidAlgebra.single u (1 : F) ∈ freeSuperGrading F 1 := by
          simpa [hu1] using single_mem_freeSuperGrading (F := F) u 1
        exact odd_mul_odd_mem_t2IdealSpan_zz (of_z_mem_freeSuperGrading_one F j) hu_odd

/-- Every polynomial `f` whose nonzero word coefficients all have $Z$-degree at least `2` lies in
`t2IdealSpan F {of (.z 0) * of (.z 1)}`. -/
theorem mem_t2IdealSpan_zz_of_zDeg_ge_two {F : Type*} [CommRing F]
    {f : NonUnitalFreeAlgebra F SuperVar}
    (hf : ∀ w : FreeSemigroup SuperVar, f.coeff w ≠ 0 → 2 ≤ zDegSemigroup w) :
    f ∈ t2IdealSpan F {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1)} := by
  have hsum := nonUnital_eq_sum_single f
  nth_rw 1 [hsum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  have h1 : MonoidAlgebra.single w (f.coeff w) = f.coeff w • MonoidAlgebra.single w (1 : F) := by
    ext u; simp [MonoidAlgebra.coeff_single]
  rw [h1]
  exact (t2IdealSpan F _).smul_mem _
    (single_one_mem_t2IdealSpan_zz w (hf w (Finsupp.mem_support_iff.mp hw)))

private theorem odd_mul_odd_mul_odd_mem_t2IdealSpan_zzz {F : Type*} [CommRing F]
    {a b c : NonUnitalFreeAlgebra F SuperVar}
    (ha : a ∈ freeSuperGrading F 1) (hb : b ∈ freeSuperGrading F 1)
    (hc : c ∈ freeSuperGrading F 1) :
    a * b * c ∈ t2IdealSpan F
      {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
        NonUnitalFreeAlgebra.of (.z 2)} := by
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := fun x ↦
    match x with
    | .y _ => 0
    | .z 0 => a
    | .z 1 => b
    | .z (_ + 2) => c
  have hσ : IsSuperValuation (freeSuperGrading F) σ :=
    ⟨fun _ ↦ (freeSuperGrading F 0).zero_mem, fun j ↦ by
      rcases j with _ | _ | _
      · exact ha
      · exact hb
      · exact hc⟩
  have hgen : NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
      NonUnitalFreeAlgebra.of (.z 2) ∈
      t2IdealSpan F {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
        NonUnitalFreeAlgebra.of (.z 2)} :=
    subset_t2IdealSpan _ (Set.mem_singleton _)
  have himg := (isT2Ideal_t2IdealSpan F _).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ)
    _ hgen
  simpa [σ] using himg

private theorem split_word_zDeg_two (w : FreeSemigroup SuperVar) (hw : zDegSemigroup w = 2) :
    ∃ u v : FreeSemigroup SuperVar, w = u * v ∧ zDegSemigroup u = 1 ∧ zDegSemigroup v = 1 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => cases x <;> simp at hw
  | ih2 x t _ ih =>
    rw [zDegSemigroup_mul] at hw
    cases x with
    | y i =>
      simp only [zDegSemigroup_of_y, zero_add] at hw
      obtain ⟨u, v, rfl, hu, hv⟩ := ih hw
      exact ⟨FreeSemigroup.of (.y i) * u, v, (mul_assoc _ _ _).symm, by simp [hu], hv⟩
    | z j =>
      simp only [zDegSemigroup_of_z] at hw
      exact ⟨FreeSemigroup.of (.z j), t, rfl, by simp, by omega⟩

private theorem single_one_mem_t2IdealSpan_zzz {F : Type*} [CommRing F]
    (w : FreeSemigroup SuperVar) (hw : 3 ≤ zDegSemigroup w) :
    MonoidAlgebra.single w (1 : F) ∈ t2IdealSpan F
      {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
        NonUnitalFreeAlgebra.of (.z 2)} := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => cases x <;> simp at hw
  | ih2 x u _ ih =>
    have hsplit : MonoidAlgebra.single (FreeSemigroup.of x * u) (1 : F) =
        NonUnitalFreeAlgebra.of x * MonoidAlgebra.single u (1 : F) := by
      rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single, one_mul]
    rw [hsplit]
    rw [zDegSemigroup_mul] at hw
    cases x with
    | y i =>
      simp only [zDegSemigroup_of_y, zero_add] at hw
      exact (isT2Ideal_t2IdealSpan F _).1 _ _ (ih hw)
    | z j =>
      simp only [zDegSemigroup_of_z] at hw
      by_cases hu3 : 3 ≤ zDegSemigroup u
      · exact (isT2Ideal_t2IdealSpan F _).1 _ _ (ih hu3)
      · have hu2 : zDegSemigroup u = 2 := by omega
        obtain ⟨u₁, u₂, rfl, hd1, hd2⟩ := split_word_zDeg_two u hu2
        have hmul_u : NonUnitalFreeAlgebra.of (.z j) *
            MonoidAlgebra.single (u₁ * u₂) (1 : F) =
            NonUnitalFreeAlgebra.of (.z j) * MonoidAlgebra.single u₁ (1 : F) *
              MonoidAlgebra.single u₂ (1 : F) := by
          rw [mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
        rw [hmul_u]
        have ho1 : MonoidAlgebra.single u₁ (1 : F) ∈ freeSuperGrading F 1 := by
          simpa [hd1] using single_mem_freeSuperGrading (F := F) u₁ 1
        have ho2 : MonoidAlgebra.single u₂ (1 : F) ∈ freeSuperGrading F 1 := by
          simpa [hd2] using single_mem_freeSuperGrading (F := F) u₂ 1
        exact odd_mul_odd_mul_odd_mem_t2IdealSpan_zzz
          (of_z_mem_freeSuperGrading_one F j) ho1 ho2

/-- Every polynomial `f` whose nonzero word coefficients all have $Z$-degree at least `3` lies in
`t2IdealSpan F {of (.z 0) * of (.z 1) * of (.z 2)}`. -/
theorem mem_t2IdealSpan_zzz_of_zDeg_ge_three {F : Type*} [CommRing F]
    {f : NonUnitalFreeAlgebra F SuperVar}
    (hf : ∀ w : FreeSemigroup SuperVar, f.coeff w ≠ 0 → 3 ≤ zDegSemigroup w) :
    f ∈ t2IdealSpan F
      {NonUnitalFreeAlgebra.of (.z 0) * NonUnitalFreeAlgebra.of (.z 1) *
        NonUnitalFreeAlgebra.of (.z 2)} := by
  have hsum := nonUnital_eq_sum_single f
  nth_rw 1 [hsum]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  have h1 : MonoidAlgebra.single w (f.coeff w) = f.coeff w • MonoidAlgebra.single w (1 : F) := by
    ext u; simp [MonoidAlgebra.coeff_single]
  rw [h1]
  exact (t2IdealSpan F _).smul_mem _
    (single_one_mem_t2IdealSpan_zzz w (hf w (Finsupp.mem_support_iff.mp hw)))

end Superalgebras

/-! ### 2. Upper-triangular matrix algebras `UT n F`, $\Omega_i$, and ordered $q$-commutators -/

section UpperTriangularAndQCommutators

/-- The unital `F`-subalgebra $UT_n(F)$ of $n \times n$ upper-triangular matrices over `F`,
extending `Matrix.upperTriangularSubring (Fin n) F`. -/
def UT (n : ℕ) (F : Type*) [CommRing F] : Subalgebra F (Matrix (Fin n) (Fin n) F) where
  __ := Matrix.upperTriangularSubring (Fin n) F
  algebraMap_mem' r := by
    rw [Matrix.algebraMap_eq_diagonal]
    exact Matrix.diagonalSubring_le_upperTriangularSubring (Matrix.diagonal_mem_diagonalSubring _)

/-- Definitional carrier formula for `UT n F`. -/
theorem UT_def (n : ℕ) (F : Type*) [CommRing F] :
    (UT n F).toSubring = Matrix.upperTriangularSubring (Fin n) F := rfl

@[simp, grind =]
theorem mem_UT_iff {n : ℕ} {F : Type*} [CommRing F] {M : Matrix (Fin n) (Fin n) F} :
    M ∈ UT n F ↔ M.IsUpperTriangular := by
  change M ∈ Matrix.upperTriangularSubring (Fin n) F ↔ M.IsUpperTriangular
  exact Matrix.mem_upperTriangularSubring

/-- Elementary matrix unit $e_{ij} \in UT_n(F)$ for $i \le j$ in `Fin n`. -/
def elemMat {n : ℕ} (F : Type*) [CommRing F] (i j : Fin n) (hij : i ≤ j) : UT n F :=
  ⟨Matrix.single i j (1 : F), by
    change Matrix.single i j (1 : F) ∈ Matrix.upperTriangularSubring (Fin n) F
    exact Matrix.single_mem_upperTriangularSubring hij (1 : F)⟩

/-- Definitional formula for `(elemMat F i j hij : Matrix (Fin n) (Fin n) F)`. -/
@[simp, grind =]
theorem coe_elemMat {n : ℕ} (F : Type*) [CommRing F] (i j : Fin n) (hij : i ≤ j) :
    (elemMat F i j hij : Matrix (Fin n) (Fin n) F) = Matrix.single i j 1 := rfl

/-- Multiplication table for elementary matrix units in `UT n F`:
$e_{ij} e_{kl} = \delta_{jk} e_{il}$. -/
@[simp, grind =]
theorem elemMat_mul_elemMat {n : ℕ} (F : Type*) [CommRing F]
    (i j k l : Fin n) (hij : i ≤ j) (hkl : k ≤ l) :
    elemMat F i j hij * elemMat F k l hkl =
      if hjk : j = k then elemMat F i l (hij.trans (hjk ▸ hkl)) else 0 := by
  ext a b
  split_ifs with hjk
  · subst hjk
    change (Matrix.single i j (1 : F) * Matrix.single j l (1 : F)) a b =
      (Matrix.single i l (1 : F)) a b
    rw [Matrix.single_mul_single_same, one_mul]
  · change (Matrix.single i j (1 : F) * Matrix.single k l (1 : F)) a b = 0
    rw [Matrix.single_mul_single_of_ne (d := (1 : F)) (c := (1 : F)) i j k hjk,
      Matrix.zero_apply]

/-- Frobenius difference $u^q - u$ (`nuPow u (Fintype.card F) - u`) in any non-unital ring `A`
relative to a finite type `F` of cardinality $q$. -/
def frobDiff (F : Type*) [Fintype F] {A : Type*} [NonUnitalRing A] (u : A) : A :=
  nuPow u (Fintype.card F) - u

/-- Definitional formula for `frobDiff`. -/
theorem frobDiff_def (F : Type*) [Fintype F] {A : Type*} [NonUnitalRing A]
    (u : A) : frobDiff F u = nuPow u (Fintype.card F) - u := rfl

/-- Over a nontrivial finite type `F`, `frobDiff F u` in a unital ring `R` equals `u ^ q - u`. -/
@[simp]
theorem frobDiff_eq_pow_sub (F : Type*) [Fintype F] [Nontrivial F]
    {R : Type*} [Ring R] (u : R) :
    frobDiff F u = u ^ Fintype.card F - u := by
  rw [frobDiff_def, nuPow_eq_pow u (Nat.one_le_of_lt Fintype.one_lt_card)]

@[simp, grind =]
theorem map_frobDiff (F : Type*) [Fintype F]
    {R A B : Type*} [CommSemiring R] [NonUnitalRing A] [NonUnitalRing B]
    [Module R A] [Module R B] (φ : A →ₙₐ[R] B) (u : A) :
    φ (frobDiff F u) = frobDiff F (φ u) := by
  simp [frobDiff_def, map_sub]

/-- The two two-element generator sets $\Omega_1, \Omega_2 \subseteq F\langle Y\rangle$ indexed by
`i : Fin 2` (`0` and `1`), with $\Omega_i = \{[y_{2i}, y_{2i+1}], y_{2i+1}^q - y_{2i+1}\}$. -/
noncomputable def omegaSet (F : Type*) [Field F] [Fintype F] (i : Fin 2) :
    Set (NonUnitalFreeAlgebra F ℕ) :=
  {lieBracket (NonUnitalFreeAlgebra.of (2 * i.1)) (NonUnitalFreeAlgebra.of (2 * i.1 + 1)),
    frobDiff F (NonUnitalFreeAlgebra.of (2 * i.1 + 1))}

/-- Definitional formula for `omegaSet`. -/
theorem omegaSet_def (F : Type*) [Field F] [Fintype F] (i : Fin 2) :
    omegaSet F i =
      {lieBracket (NonUnitalFreeAlgebra.of (2 * i.1)) (NonUnitalFreeAlgebra.of (2 * i.1 + 1)),
        frobDiff F (NonUnitalFreeAlgebra.of (2 * i.1 + 1))} := rfl

@[simp]
theorem omegaSet_zero (F : Type*) [Field F] [Fintype F] :
    omegaSet F 0 =
      {lieBracket (NonUnitalFreeAlgebra.of 0) (NonUnitalFreeAlgebra.of 1),
        frobDiff F (NonUnitalFreeAlgebra.of 1)} := by simp [omegaSet_def]

@[simp]
theorem omegaSet_one (F : Type*) [Field F] [Fintype F] :
    omegaSet F 1 =
      {lieBracket (NonUnitalFreeAlgebra.of 2) (NonUnitalFreeAlgebra.of 3),
        frobDiff F (NonUnitalFreeAlgebra.of 3)} := by simp [omegaSet_def]

/-- Image of `omegaSet F i` inside `NonUnitalFreeAlgebra F SuperVar` along `embedY F`. -/
noncomputable def omegaSetSuper (F : Type*) [Field F] [Fintype F] (i : Fin 2) :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  embedY F '' omegaSet F i

/-- Definitional formula for `omegaSetSuper`. -/
theorem omegaSetSuper_def (F : Type*) [Field F] [Fintype F] (i : Fin 2) :
    omegaSetSuper F i = embedY F '' omegaSet F i := rfl

/-- Ordered $q$-commutator of Type I in `NonUnitalFreeAlgebra F ℕ`:
$[y_{j_1}, y_{j_2}^{(s_2)}, y_{j_1}^{(s_1 - 1)}, y_{j_3}^{(s_3)}, \ldots, y_{j_n}^{(s_n)}]$. -/
noncomputable def qCommTypeI (F : Type*) [CommRing F] (j₁ j₂ : ℕ) (js : List ℕ)
    (s₁ s₂ : ℕ) (ss : List ℕ) : NonUnitalFreeAlgebra F ℕ :=
  iterCommutatorSeq (NonUnitalFreeAlgebra.of j₁)
    ((NonUnitalFreeAlgebra.of j₂, s₂) :: (NonUnitalFreeAlgebra.of j₁, s₁ - 1) ::
      (js.zip ss).map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2))

/-- Definitional formula for `qCommTypeI`. -/
theorem qCommTypeI_def (F : Type*) [CommRing F] (j₁ j₂ : ℕ) (js : List ℕ)
    (s₁ s₂ : ℕ) (ss : List ℕ) :
    qCommTypeI F j₁ j₂ js s₁ s₂ ss = iterCommutatorSeq (NonUnitalFreeAlgebra.of j₁)
      ((NonUnitalFreeAlgebra.of j₂, s₂) :: (NonUnitalFreeAlgebra.of j₁, s₁ - 1) ::
        (js.zip ss).map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) := rfl

/-- Ordered $q$-commutator of Type II in `NonUnitalFreeAlgebra F ℕ`:
$[y_{l_1}^q - y_{l_1}, y_{l_2}^{(t_2)}, \ldots, y_{l_k}^{(t_k)}]$. -/
noncomputable def qCommTypeII (F : Type*) [CommRing F] [Fintype F] (l₁ : ℕ)
    (lt : List (ℕ × ℕ)) : NonUnitalFreeAlgebra F ℕ :=
  iterCommutatorSeq (frobDiff F (NonUnitalFreeAlgebra.of l₁))
    (lt.map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2))

/-- Definitional formula for `qCommTypeII`. -/
theorem qCommTypeII_def (F : Type*) [CommRing F] [Fintype F] (l₁ : ℕ) (lt : List (ℕ × ℕ)) :
    qCommTypeII F l₁ lt = iterCommutatorSeq (frobDiff F (NonUnitalFreeAlgebra.of l₁))
      (lt.map fun p ↦ (NonUnitalFreeAlgebra.of p.1, p.2)) := rfl

@[simp]
theorem qCommTypeII_nil (F : Type*) [CommRing F] [Fintype F] (l₁ : ℕ) :
    qCommTypeII F l₁ [] = frobDiff F (NonUnitalFreeAlgebra.of l₁) := rfl

/-- Predicate characterizing **ordered $q$-commutators** in `NonUnitalFreeAlgebra F ℕ` over a
finite field `F` of cardinality $q$:
either Type I ($[y_{j_1}, y_{j_2}^{(s_2)}, y_{j_1}^{(s_1-1)}, y_{j_3}^{(s_3)}, \ldots,
y_{j_n}^{(s_n)}]$ with $j_1, j_2, \ldots, j_n$ distinct, $j_1 > j_2 < j_3 < \cdots < j_n$, and
$1 \le s_i < q$), or Type II ($[y_{l_1}^q - y_{l_1}, y_{l_2}^{(t_2)}, \ldots, y_{l_k}^{(t_k)}]$
with $l_1, l_2, \ldots, l_k$ distinct, $l_2 < \cdots < l_k$, and $0 \le t_i < q$). -/
def IsOrderedQCommutator (F : Type*) [Field F] [Fintype F]
    (p : NonUnitalFreeAlgebra F ℕ) : Prop :=
  (∃ (j₁ j₂ : ℕ) (js : List ℕ) (s₁ s₂ : ℕ) (ss : List ℕ),
    js.length = ss.length ∧ (j₁ :: j₂ :: js).Nodup ∧ j₂ < j₁ ∧ (j₂ :: js).SortedLT ∧
    1 ≤ s₁ ∧ s₁ < Fintype.card F ∧ 1 ≤ s₂ ∧ s₂ < Fintype.card F ∧
    (∀ s ∈ ss, 1 ≤ s ∧ s < Fintype.card F) ∧ p = qCommTypeI F j₁ j₂ js s₁ s₂ ss) ∨
  (∃ (l₁ : ℕ) (lt : List (ℕ × ℕ)),
    (l₁ :: lt.map Prod.fst).Nodup ∧ (lt.map Prod.fst).SortedLT ∧
    (∀ t ∈ lt.map Prod.snd, t < Fintype.card F) ∧ p = qCommTypeII F l₁ lt)

/-- Definitional formula for `IsOrderedQCommutator`. -/
theorem isOrderedQCommutator_def (F : Type*) [Field F] [Fintype F]
    (p : NonUnitalFreeAlgebra F ℕ) :
    IsOrderedQCommutator F p =
      ((∃ (j₁ j₂ : ℕ) (js : List ℕ) (s₁ s₂ : ℕ) (ss : List ℕ),
        js.length = ss.length ∧ (j₁ :: j₂ :: js).Nodup ∧ j₂ < j₁ ∧ (j₂ :: js).SortedLT ∧
        1 ≤ s₁ ∧ s₁ < Fintype.card F ∧ 1 ≤ s₂ ∧ s₂ < Fintype.card F ∧
        (∀ s ∈ ss, 1 ≤ s ∧ s < Fintype.card F) ∧ p = qCommTypeI F j₁ j₂ js s₁ s₂ ss) ∨
      (∃ (l₁ : ℕ) (lt : List (ℕ × ℕ)),
        (l₁ :: lt.map Prod.fst).Nodup ∧ (lt.map Prod.fst).SortedLT ∧
        (∀ t ∈ lt.map Prod.snd, t < Fintype.card F) ∧ p = qCommTypeII F l₁ lt)) := rfl

/-- Proper (commutator-form) ordered $q$-commutators: either Type I, or Type II with positive
total commutator multiplicity `(lt.map Prod.snd).sum ≥ 1`. -/
def IsProperOrderedQCommutator (F : Type*) [Field F] [Fintype F]
    (p : NonUnitalFreeAlgebra F ℕ) : Prop :=
  (∃ (j₁ j₂ : ℕ) (js : List ℕ) (s₁ s₂ : ℕ) (ss : List ℕ),
    js.length = ss.length ∧ (j₁ :: j₂ :: js).Nodup ∧ j₂ < j₁ ∧ (j₂ :: js).SortedLT ∧
    1 ≤ s₁ ∧ s₁ < Fintype.card F ∧ 1 ≤ s₂ ∧ s₂ < Fintype.card F ∧
    (∀ s ∈ ss, 1 ≤ s ∧ s < Fintype.card F) ∧ p = qCommTypeI F j₁ j₂ js s₁ s₂ ss) ∨
  (∃ (l₁ : ℕ) (lt : List (ℕ × ℕ)),
    (l₁ :: lt.map Prod.fst).Nodup ∧ (lt.map Prod.fst).SortedLT ∧
    (∀ t ∈ lt.map Prod.snd, t < Fintype.card F) ∧ 1 ≤ (lt.map Prod.snd).sum ∧
    p = qCommTypeII F l₁ lt)

/-- Every proper ordered $q$-commutator is an ordered $q$-commutator. -/
theorem IsProperOrderedQCommutator.isOrderedQCommutator {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsProperOrderedQCommutator F p) :
    IsOrderedQCommutator F p := by
  rcases hp with hI | ⟨l₁, lt, hnd, hsort, hlt, _, hp⟩
  · exact Or.inl hI
  · exact Or.inr ⟨l₁, lt, hnd, hsort, hlt, hp⟩

/-- Every Frobenius difference $y_{l_1}^q - y_{l_1}$ is a Type II ordered $q$-commutator. -/
theorem isOrderedQCommutator_frobDiff_of (F : Type*) [Field F] [Fintype F] (l₁ : ℕ) :
    IsOrderedQCommutator F (frobDiff F (NonUnitalFreeAlgebra.of l₁)) :=
  Or.inr ⟨l₁, [], by simp, List.sortedLT_nil, by simp, rfl⟩

end UpperTriangularAndQCommutators

end Papers.arxiv_2105_03359
