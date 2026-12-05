module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Markova, C. Martínez, R. L.
   Rodrigues, "Algebras of length one", arXiv:2108.04109, https://arxiv.org/abs/2108.04109.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04109.CharNeTwo
public import PaperLib.Algebra.Algebra.Length.Basic
public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor
public import Mathlib.Data.List.TFAE

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Jordan, Flexible, and Associative Algebras of Length One (char ≠ 2)

Formalization of the Jordan, flexible, and associative algebra characterizations from Section 3 of
Markova, Martínez, and Rodrigues, *Algebras of length one* (`arXiv:2108.04109`), under standard
Lean axioms, over a field of characteristic different from `2`.

## Main declarations

- `Papers.«arxiv-2108.04109».IsJordanAlgebra`,
  `Papers.«arxiv-2108.04109».isJordanAlgebra_def`,
  `Papers.«arxiv-2108.04109».isJordanAlgebra_iff`,
  `Papers.«arxiv-2108.04109».isJordanAlgebra_iff_isCommJordan`: linear Jordan algebra predicate
  and equivalence with Mathlib's `IsCommJordan`.
- `Papers.«arxiv-2108.04109».theorem_jordan_length_one`,
  `Papers.«arxiv-2108.04109».corollary_jordan_spinFactor`,
  `Papers.«arxiv-2108.04109».spinFactor_algLength_eq_one`,
  `Papers.«arxiv-2108.04109».spinFactor_dotBilin_rat_witness`: equivalence of Jordan,
  commutative, and symmetric special-basis parameters, and identification of unital Jordan algebras
  of length one with quadratic spin factors.
- `Papers.«arxiv-2108.04109».theorem3_12`: flexibility criterion in terms of special-basis
  structure constants.
- `Papers.«arxiv-2108.04109».theorem3_9_repaired`,
  `Papers.«arxiv-2108.04109».theorem3_9_dim_two_counterexample`: associativity criterion with sharp
  dimension hypothesis `3 ≤ n`, plus a 2-dimensional counterexample (`ℂ` over `ℝ`).

## Source correspondence

- `main.tex`, Section 3 (lines 408–548):
  - Definition 3.9, Theorem 3.10, Corollary 3.11 (lines 408–441) — `IsJordanAlgebra`,
    `theorem_jordan_length_one`, `corollary_jordan_spinFactor`, `spinFactor_algLength_eq_one`
  - Theorem 3.12 (`\label{3.12}`) — `theorem3_12`
  - Theorem 3.13 (`\label{theorem3.9}`) — `theorem3_9_repaired`, `theorem3_9_dim_two_counterexample`

## Formalization Notes

- In Theorem 3.13 (`\label{theorem3.9}`, `main.tex` line 508), the forward implication
  (`associative → μ_i = β_i^2`) fails in dimension `2` because `β_1` never appears in the
  multiplication table of `{1, a_2}` (e.g., `ℂ` over `ℝ` with `{1, i}` has `μ_1 = -1` and
  `β_1 = 0`). The formalized theorem `theorem3_9_repaired` includes the sharp hypothesis `3 ≤ n`,
  witnessed by `theorem3_9_dim_two_counterexample`.
- In Theorem 3.12 (`\label{3.12}`, `main.tex` lines 464–472), intermediate proof displays
  swap/misprint signs and indices on `a_i(a_j a_h) + a_h(a_j a_i)` and
  `(a_i a_j) a_h + (a_h a_j) a_i`, while the theorem statement itself holds verbatim
  (`theorem3_12`).
- In Remark 3.14 (`main.tex` line 547), the displayed 3-dimensional product has
  `(a + b)^2 = 2 · 1 + b ∉ span {1, a + b}`, so its length exceeds `1`;
  `spinFactor_dotBilin_rat_witness` provides a verified nonassociative length-one example.
-/

public section

namespace Papers.arxiv_2108_04109

open PaperLib

private lemma coord_basis_self {F A ι : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    (b : Module.Basis ι F A) (i : ι) : b.coord i (b i) = 1 := by
  classical
  simp

private lemma coord_basis_ne {F A ι : Type*} [Semiring F] [AddCommMonoid A] [Module F A]
    (b : Module.Basis ι F A) {i j : ι} (hij : i ≠ j) : b.coord j (b i) = 0 := by
  classical
  simp [hij.symm]

private lemma coord_zero_triple {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} (hb0 : b 0 = 1)
    {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) (a c d : F) :
    b.coord 0 (a • (1 : A) + c • b i + d • b j) = a := by
  rw [← hb0, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, coord_basis_self, coord_basis_ne b hi, coord_basis_ne b hj]
  ring

private lemma coord_left_triple {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} (hb0 : b 0 = 1)
    {i j : Fin n} (hi : i ≠ 0) (hij : i ≠ j) (a c d : F) :
    b.coord i (a • (1 : A) + c • b i + d • b j) = c := by
  rw [← hb0, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, coord_basis_ne b hi.symm, coord_basis_self, coord_basis_ne b hij.symm]
  ring

private lemma coord_right_triple {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A} (hb0 : b 0 = 1)
    {i j : Fin n} (hj : j ≠ 0) (hij : i ≠ j) (a c d : F) :
    b.coord j (a • (1 : A) + c • b i + d • b j) = d := by
  rw [← hb0, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, coord_basis_ne b hj.symm, coord_basis_ne b hij, coord_basis_self]
  ring

/-! ### 1. Jordan algebras of length one and quadratic spin factors -/

section JordanLengthOne

/-- A magma `A` is a *Jordan algebra* (in the linear sense) if it is commutative and satisfies the
Jordan identity `(x * x) * (y * x) = ((x * x) * y) * x`. -/
@[expose]
def IsJordanAlgebra (A : Type*) [Mul A] : Prop :=
  (∀ x y : A, x * y = y * x) ∧ (∀ x y : A, (x * x) * (y * x) = ((x * x) * y) * x)

/-- Definitional unfolding of `IsJordanAlgebra`. -/
theorem isJordanAlgebra_def (A : Type*) [Mul A] :
    IsJordanAlgebra A ↔
      (∀ x y : A, x * y = y * x) ∧ (∀ x y : A, (x * x) * (y * x) = ((x * x) * y) * x) :=
  Iff.rfl

/-- Characterization of `IsJordanAlgebra`. -/
@[simp, grind =]
theorem isJordanAlgebra_iff (A : Type*) [Mul A] :
    IsJordanAlgebra A ↔
      (∀ x y : A, x * y = y * x) ∧ (∀ x y : A, (x * x) * (y * x) = ((x * x) * y) * x) :=
  Iff.rfl

/-- Over a commutative magma, `IsJordanAlgebra A` agrees with Mathlib's `IsCommJordan A`. -/
theorem isJordanAlgebra_iff_isCommJordan {A : Type*} [CommMagma A] :
    IsJordanAlgebra A ↔ IsCommJordan A := by
  refine ⟨fun ⟨_, hJ⟩ ↦ ⟨fun a b ↦ ?_⟩, fun hCJ ↦ ⟨mul_comm, fun x y ↦ ?_⟩⟩
  · calc (a * b) * (a * a)
        = (a * a) * (b * a) := by rw [mul_comm (a * b) (a * a), mul_comm a b]
      _ = ((a * a) * b) * a := hJ a b
      _ = a * (b * (a * a)) := by rw [mul_comm ((a * a) * b) a, mul_comm (a * a) b]
  · calc (x * x) * (y * x)
        = (x * y) * (x * x) := by rw [mul_comm (x * x) (y * x), mul_comm y x]
      _ = x * (y * (x * x)) := hCJ.lmul_comm_rmul_rmul x y
      _ = ((x * x) * y) * x := by rw [mul_comm x (y * (x * x)), mul_comm y (x * x)]

private lemma spinFactor_equiv_of_params {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A}
    {μ β : Fin n → F} {α : Fin n → Fin n → F} (hb : IsSpecialBasisWith b μ β α)
    (hpar : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → α i j = α j i ∧ β j = 0) :
    ∃ (V : Submodule F A) (B : LinearMap.BilinForm F V) (_ : Fact B.IsSymm),
      ∃ e : A ≃ₙₐ[F] CommJordan.SpinFactor B, e 1 = 1 := by
  classical
  let ι := {i : Fin n // i ≠ 0}
  let v : ι → A := fun i ↦ b i.1
  have hv_li : LinearIndependent F v :=
    b.linearIndependent.comp (fun i : ι ↦ i.1) Subtype.coe_injective
  let V : Submodule F A := Submodule.span F (Set.range v)
  let bV : Module.Basis ι F V := Module.Basis.span hv_li
  have hbV_coe : ∀ i : ι, (bV i : A) = b i.1 := fun i ↦
    Module.Basis.coe_span_apply hv_li i
  let B : LinearMap.BilinForm F V :=
    bV.constr F fun i ↦ bV.constr F fun j ↦ if i = j then μ i.1 else α i.1 j.1
  have hB_apply : ∀ i j : ι, B (bV i) (bV j) = if i = j then μ i.1 else α i.1 j.1 := by
    intro i j
    dsimp [B]
    rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
  have hB_exp : ∀ x y : V,
      B x y = ∑ i : ι, ∑ j : ι, bV.repr x i * bV.repr y j * B (bV i) (bV j) := by
    intro x y
    conv_lhs => rw [← bV.sum_repr x]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [← bV.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hB_symm : B.IsSymm := by
    refine ⟨fun x y ↦ ?_⟩
    have hbasis : ∀ i j : ι, B (bV i) (bV j) = B (bV j) (bV i) := by
      intro i j
      rw [hB_apply, hB_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp only [hij, Ne.symm hij, ↓reduceIte]
        exact (hpar i.1 j.1 i.2 j.2 hij').1
    have hexp_swap :
        (∑ i : ι, ∑ j : ι, bV.repr x i * bV.repr y j * B (bV i) (bV j)) =
          ∑ j : ι, ∑ i : ι, bV.repr y j * bV.repr x i * B (bV j) (bV i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbasis i j, mul_comm (bV.repr x i)]
    rw [hB_exp x y, hB_exp y x, hexp_swap]
  have hB_fact : Fact B.IsSymm := ⟨hB_symm⟩
  have hmul_V : ∀ u v : V, (u : A) * (v : A) = B u v • (1 : A) := by
    have hbasis : ∀ i j : ι, (bV i : A) * (bV j : A) = B (bV i) (bV j) • (1 : A) := by
      intro i j
      rw [hbV_coe, hbV_coe, hB_apply]
      by_cases hij : i = j
      · subst hij
        simp [hb.2.1 i.1 i.2]
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp only [hij, ↓reduceIte]
        rw [hb.2.2 i.1 j.1 i.2 j.2 hij']
        have hβj : β j.1 = 0 := (hpar i.1 j.1 i.2 j.2 hij').2
        have hβi : β i.1 = 0 := (hpar j.1 i.1 j.2 i.2 hij'.symm).2
        rw [hβj, hβi, zero_smul, zero_smul, add_zero, sub_zero]
    intro u v
    have hL : (u : A) * (v : A) =
        ∑ i : ι, ∑ j : ι, (bV.repr u i * bV.repr v j) • ((bV i : A) * (bV j : A)) := by
      conv_lhs => rw [← bV.sum_repr u, ← bV.sum_repr v]
      simp only [Submodule.coe_sum, SetLike.val_smul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hR : B u v • (1 : A) =
        ∑ i : ι, ∑ j : ι, (bV.repr u i * bV.repr v j * B (bV i) (bV j)) • (1 : A) := by
      rw [hB_exp u v]
      simp only [Finset.sum_smul]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbasis i j, smul_smul]
  let toFun : A → CommJordan.SpinFactor B :=
    fun x ↦ ⟨b.repr x 0, ∑ i : ι, b.repr x i.1 • bV i⟩
  let invFun : CommJordan.SpinFactor B → A := fun y ↦ y.scalar • (1 : A) + (y.vec : A)
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    dsimp [invFun, toFun]
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul, hbV_coe]
    have herase : (∑ i : ι, b.repr x i.1 • b i.1) =
        ∑ i ∈ Finset.univ.erase 0, b.repr x i • b i :=
      (Finset.sum_subtype (Finset.univ.erase 0) (fun _ ↦ by simp)
        (fun i ↦ b.repr x i • b i)).symm
    have hsr := b.sum_repr x
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun i ↦ b.repr x i • b i) (Finset.mem_univ 0)
    rw [← herase, hb.1, hsr] at hsplit
    exact hsplit
  have hright : Function.RightInverse invFun toFun := by
    intro ⟨s, w⟩
    refine CommJordan.SpinFactor.ext ?_ ?_
    · dsimp [toFun, invFun]
      have hw : (w : A) = ∑ i : ι, bV.repr w i • b i.1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul, hbV_coe] using
          congrArg Subtype.val (bV.sum_repr w).symm
      rw [← b.coord_apply 0, hw, ← hb.1, map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul, coord_basis_self, mul_one]
      have h0 : (∑ i : ι, bV.repr w i * b.coord 0 (b i.1)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [coord_basis_ne b i.2, mul_zero]
      rw [h0, add_zero]
    · dsimp [toFun, invFun]
      have hw : (w : A) = ∑ i : ι, bV.repr w i • b i.1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul, hbV_coe] using
          congrArg Subtype.val (bV.sum_repr w).symm
      conv_rhs => rw [← bV.sum_repr w]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [← b.coord_apply j.1, hw, ← hb.1, map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul, coord_basis_ne b j.2.symm, mul_zero, zero_add]
      rw [Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [coord_basis_ne b (fun h ↦ hij (Subtype.ext h)), mul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), coord_basis_self, mul_one]
  let eInv : CommJordan.SpinFactor B ≃ₙₐ[F] A :=
    { toFun := invFun
      invFun := toFun
      left_inv := hright
      right_inv := hleft
      map_mul' := fun y₁ y₂ ↦ by
        dsimp [invFun]
        simp only [CommJordan.SpinFactor.mul_scalar, CommJordan.SpinFactor.mul_vec, add_mul,
          mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, Submodule.coe_add,
          SetLike.val_smul, hmul_V y₁.vec y₂.vec]
        module
      map_add' := fun y₁ y₂ ↦ by
        dsimp [invFun]
        simp only [CommJordan.SpinFactor.add_scalar, CommJordan.SpinFactor.add_vec, add_smul,
          Submodule.coe_add]
        abel
      map_smul' := fun r y ↦ by
        dsimp [invFun]
        simp only [CommJordan.SpinFactor.smul_scalar, CommJordan.SpinFactor.smul_vec,
          SetLike.val_smul, smul_add, smul_smul, smul_eq_mul] }
  refine ⟨V, B, hB_fact, eInv.symm, ?_⟩
  change toFun 1 = 1
  refine CommJordan.SpinFactor.ext ?_ ?_
  · dsimp [toFun]; rw [← hb.1]; simp
  · dsimp [toFun]; rw [← hb.1]
    simp only [CommJordan.SpinFactor.one_vec]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← b.coord_apply i.1, coord_basis_ne b i.2.symm, zero_smul]

/-- For a unital algebra over a field of characteristic different from `2` with a special basis
`b` with parameters `(μ, β, α)` (in particular, any length-one algebra with `b`), the Jordan
condition, commutativity, and symmetry and vanishing condition `α i j = α j i ∧ β j = 0` are
equivalent. -/
theorem theorem_jordan_length_one {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A}
    {μ β : Fin n → F} {α : Fin n → Fin n → F}
    (hb : IsSpecialBasisWith b μ β α) :
    List.TFAE [IsJordanAlgebra A,
      ∀ x y : A, x * y = y * x,
      ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → α i j = α j i ∧ β j = 0] := by
  tfae_have 1 → 2 := fun hJ ↦ hJ.1
  tfae_have 2 → 3 := by
    intro hcomm i j hi hj hij
    have h12 : α i j • (1 : A) + β j • b i + (-β i) • b j =
        α j i • (1 : A) + (-β j) • b i + β i • b j := by
      have hc := hcomm (b i) (b j)
      rw [hb.2.2 i j hi hj hij, hb.2.2 j i hj hi hij.symm] at hc
      linear_combination (norm := module) hc
    have hr0 : α i j = α j i := by
      have h := congrArg (b.coord 0) h12
      rwa [coord_zero_triple hb.1 hi hj, coord_zero_triple hb.1 hi hj] at h
    have hri : β j = -β j := by
      have h := congrArg (b.coord i) h12
      rwa [coord_left_triple hb.1 hi hij, coord_left_triple hb.1 hi hij] at h
    have h2β : 2 * β j = 0 := by linear_combination hri
    exact ⟨hr0, (mul_eq_zero.mp h2β).resolve_left h2⟩
  tfae_have 3 → 1 := by
    intro hpar
    obtain ⟨V, B, hsymm, e, _⟩ := spinFactor_equiv_of_params hb hpar
    have hJ_spin : IsJordanAlgebra (CommJordan.SpinFactor B) :=
      isJordanAlgebra_iff_isCommJordan.mpr inferInstance
    refine ⟨fun x y ↦ e.injective ?_, fun x y ↦ e.injective ?_⟩
    · simp only [map_mul, hJ_spin.1]
    · simp only [map_mul, hJ_spin.2]
  tfae_finish

/-- Over a field of characteristic different from `2`, every unital Jordan algebra of length `1` is
isomorphic (via a unital `NonUnitalAlgEquiv`) to a quadratic spin factor `CommJordan.SpinFactor B`
for a symmetric bilinear form `B` on a submodule `V ≤ A`. -/
theorem corollary_jordan_spinFactor {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) [FiniteDimensional F A]
    (hlen : NonAssocAlgebra.algLength F A = 1) (hJ : IsJordanAlgebra A) :
    ∃ (V : Submodule F A) (B : LinearMap.BilinForm F V) (_ : Fact B.IsSymm),
      ∃ e : A ≃ₙₐ[F] CommJordan.SpinFactor B, e 1 = 1 := by
  have h1lt : 1 < Module.finrank F A :=
    (NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span.mp hlen).1
  let n := Module.finrank F A
  have hnz : NeZero n := ⟨by omega⟩
  obtain ⟨b, hb_can⟩ := lemma3_1 h2 hlen (rfl : Module.finrank F A = n)
  obtain ⟨μ, β, α, hb_spec⟩ := theorem3_5 h2 hlen hb_can
  have hpar : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → α i j = α j i ∧ β j = 0 :=
    ((theorem_jordan_length_one h2 hb_spec).out 1 3).mp hJ
  exact spinFactor_equiv_of_params hb_spec hpar

private def spinFactorLinearEquiv {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) : CommJordan.SpinFactor B ≃ₗ[F] F × V where
  toFun x := (x.scalar, x.vec)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Conversely, for any nontrivial finite-dimensional `F`-vector space `V` and symmetric bilinear
form `B`, the quadratic spin factor `CommJordan.SpinFactor B` is a Jordan algebra of length `1`. -/
theorem spinFactor_algLength_eq_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Nontrivial V]
    (B : LinearMap.BilinForm F V) [Fact B.IsSymm] :
    IsJordanAlgebra (CommJordan.SpinFactor B) ∧
      NonAssocAlgebra.algLength F (CommJordan.SpinFactor B) = 1 := by
  refine ⟨isJordanAlgebra_iff_isCommJordan.mpr inferInstance, ?_⟩
  have e : CommJordan.SpinFactor B ≃ₗ[F] F × V := spinFactorLinearEquiv B
  have hfd : FiniteDimensional F (CommJordan.SpinFactor B) := e.symm.finiteDimensional
  have hdim_pos : 0 < Module.finrank F V := Module.finrank_pos
  have hdim : 1 < Module.finrank F (CommJordan.SpinFactor B) := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega
  rw [NonAssocAlgebra.algLength_eq_one_iff_forall_mul_mem_span]
  refine ⟨hdim, fun x y ↦ Submodule.mem_span_triple.mpr ?_⟩
  refine ⟨B x.vec y.vec - x.scalar * y.scalar, y.scalar, x.scalar, ?_⟩
  refine CommJordan.SpinFactor.ext ?_ ?_
  · simp only [CommJordan.SpinFactor.add_scalar, CommJordan.SpinFactor.smul_scalar,
      CommJordan.SpinFactor.one_scalar, CommJordan.SpinFactor.mul_scalar, smul_eq_mul]
    ring
  · simp only [CommJordan.SpinFactor.add_vec, CommJordan.SpinFactor.smul_vec,
      CommJordan.SpinFactor.one_vec, CommJordan.SpinFactor.mul_vec, smul_zero, zero_add]
    module

/-- Concrete nonassociative length-one Jordan algebra witness over `ℚ`:
`CommJordan.SpinFactor (CommJordan.dotBilin ℚ)`. -/
theorem spinFactor_dotBilin_rat_witness :
    NonAssocAlgebra.algLength ℚ (CommJordan.SpinFactor (CommJordan.dotBilin ℚ)) = 1 ∧
      IsJordanAlgebra (CommJordan.SpinFactor (CommJordan.dotBilin ℚ)) ∧
      ∃ x y z : CommJordan.SpinFactor (CommJordan.dotBilin ℚ), (x * y) * z ≠ x * (y * z) :=
  haveI : Fact (CommJordan.dotBilin ℚ).IsSymm := ⟨CommJordan.dotBilin_isSymm ℚ⟩
  ⟨(spinFactor_algLength_eq_one (CommJordan.dotBilin ℚ)).2,
    (spinFactor_algLength_eq_one (CommJordan.dotBilin ℚ)).1,
    CommJordan.exists_mul_assoc_ne_spinFactor_dotBilin ℚ⟩

end JordanLengthOne

/-! ### 2. Flexibility and associativity of algebras of length one -/

section FlexibleAndAssociative

private def associatorLinear (F A : Type*) [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] :
    A →ₗ[F] A →ₗ[F] A →ₗ[F] A where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ associator x y z
          map_add' := fun z₁ z₂ ↦ by simp only [associator_apply, mul_add]; abel
          map_smul' := fun r z ↦ by simp only [associator_apply, mul_smul_comm, smul_sub]; rfl }
      map_add' := fun y₁ y₂ ↦ by
        ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, associator_apply,
          mul_add, add_mul]; abel
      map_smul' := fun r y ↦ by
        ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, associator_apply,
          mul_smul_comm, smul_mul_assoc, smul_sub]; rfl }
  map_add' x₁ x₂ := by
    ext y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, associator_apply,
      add_mul]; abel
  map_smul' r x := by
    ext y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, associator_apply,
      smul_mul_assoc, smul_sub]; rfl

private lemma associatorLinear_apply {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (x y z : A) :
    associatorLinear F A x y z = associator x y z := rfl

private def flexAssociatorLinear (F A : Type*) [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] :
    A →ₗ[F] A →ₗ[F] A →ₗ[F] A where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ associator x y z + associator z y x
          map_add' := fun z₁ z₂ ↦ by simp only [associator_apply, mul_add, add_mul]; abel
          map_smul' := fun r z ↦ by
            simp only [associator_apply, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]; rfl }
      map_add' := fun y₁ y₂ ↦ by
        ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, associator_apply,
          mul_add, add_mul]; abel
      map_smul' := fun r y ↦ by
        ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, associator_apply,
          mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]; rfl }
  map_add' x₁ x₂ := by
    ext y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, associator_apply,
      mul_add, add_mul]; abel
  map_smul' r x := by
    ext y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, associator_apply,
      mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]; rfl

private lemma flexAssociatorLinear_apply {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (x y z : A) :
    flexAssociatorLinear F A x y z = associator x y z + associator z y x := rfl

private lemma associator_one_zero {A : Type*} [NonAssocRing A] (x y z : A)
    (h : x = 1 ∨ y = 1 ∨ z = 1) : associator x y z = 0 := by
  rcases h with rfl | rfl | rfl <;> simp [associator_apply]

private lemma special_mul_assoc_self_outer {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A}
    {μ β : Fin n → F} {α : Fin n → Fin n → F} (hb : IsSpecialBasisWith b μ β α)
    {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    associator (b i) (b j) (b i) =
      (2 * β j * μ i - β i * (α i j + α j i)) • (1 : A) + (α i j - α j i) • b i := by
  have h1 : b i * (b j * b i) =
      (β i * α i j - β j * μ i) • (1 : A) + (α j i + β i * β j) • b i - (β i * β i) • b j := by
    rw [hb.2.2 j i hj hi hij.symm]
    simp only [mul_add, mul_sub, mul_smul_comm, mul_one, hb.2.1 i hi,
      hb.2.2 i j hi hj hij, smul_add, smul_sub, smul_smul]
    module
  have h2 : (b i * b j) * b i =
      (β j * μ i - β i * α j i) • (1 : A) + (α i j + β i * β j) • b i - (β i * β i) • b j := by
    rw [hb.2.2 i j hi hj hij]
    simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, hb.2.1 i hi,
      hb.2.2 j i hj hi hij.symm, smul_add, smul_sub, smul_smul]
    module
  rw [associator_apply, h1, h2]
  module

private lemma special_mul_assoc_self_left {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A}
    {μ β : Fin n → F} {α : Fin n → Fin n → F} (hb : IsSpecialBasisWith b μ β α)
    {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    associator (b i) (b i) (b j) =
      (β i * α i j - β j * μ i) • (1 : A) + (β i * β j - α i j) • b i +
        (μ i - β i ^ 2) • b j := by
  have h1 : (b i * b i) * b j = μ i • b j := by
    rw [hb.2.1 i hi, smul_mul_assoc, one_mul]
  have h2 : b i * (b i * b j) =
      (β j * μ i - β i * α i j) • (1 : A) + (α i j - β i * β j) • b i + β i ^ 2 • b j := by
    rw [hb.2.2 i j hi hj hij]
    simp only [mul_add, mul_sub, mul_smul_comm, mul_one, hb.2.1 i hi,
      hb.2.2 i j hi hj hij, smul_add, smul_sub, smul_smul, sq]
    module
  rw [associator_apply, h1, h2]
  module

private lemma special_mul_assoc_self_right {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A}
    {μ β : Fin n → F} {α : Fin n → Fin n → F} (hb : IsSpecialBasisWith b μ β α)
    {i j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    associator (b i) (b j) (b j) =
      (β j * α i j - β i * μ j) • (1 : A) + (β j ^ 2 - μ j) • b i +
        (α i j - β j * β i) • b j := by
  have h1 : (b i * b j) * b j =
      (β j * α i j - β i * μ j) • (1 : A) + β j ^ 2 • b i + (α i j - β j * β i) • b j := by
    rw [hb.2.2 i j hi hj hij]
    simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, hb.2.1 j hj,
      hb.2.2 i j hi hj hij, smul_add, smul_sub, smul_smul, sq]
    module
  have h2 : b i * (b j * b j) = μ j • b i := by
    rw [hb.2.1 j hj, mul_smul_comm, mul_one]
  rw [associator_apply, h1, h2]
  module

private lemma special_mul_assoc_distinct {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A}
    {μ β : Fin n → F} {α : Fin n → Fin n → F} (hb : IsSpecialBasisWith b μ β α)
    {i j h : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) (hh : h ≠ 0)
    (hij : i ≠ j) (hih : i ≠ h) (hjh : j ≠ h) :
    associator (b i) (b j) (b h) =
      (β j * α i h - β i * α j h - β h * α i j + β j * α i h) • (1 : A) +
        (β j * β h - α j h) • b i + (β h * β i - β i * β h) • b j +
        (α i j - β j * β i) • b h := by
  have hL : (b i * b j) * b h =
      (β j * α i h - β i * α j h) • (1 : A) + (β j * β h) • b i -
        (β i * β h) • b j + α i j • b h := by
    rw [hb.2.2 i j hi hj hij]
    simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, hb.2.2 i h hi hh hih,
      hb.2.2 j h hj hh hjh, smul_add, smul_sub, smul_smul]
    module
  have hR : b i * (b j * b h) =
      (β h * α i j - β j * α i h) • (1 : A) + α j h • b i -
        (β h * β i) • b j + (β j * β i) • b h := by
    rw [hb.2.2 j h hj hh hjh]
    simp only [mul_add, mul_sub, mul_smul_comm, mul_one, hb.2.2 i j hi hj hij,
      hb.2.2 i h hi hh hih, smul_add, smul_sub, smul_smul]
    module
  rw [associator_apply, hL, hR]
  module

/-- In characteristic different from `2`, a unital algebra with special basis `b` with parameters
`(μ, β, α)` (in particular, any length-one algebra with `b`) is flexible if and only if
`α i j = α j i`, `β j * μ i = β i * α i j`, and
`β h * α i j + β i * α h j = 2 * β j * α i h` for pairwise distinct non-unit indices. -/
theorem theorem3_12 {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) {n : ℕ} [NeZero n] {b : Module.Basis (Fin n) F A}
    {μ β : Fin n → F} {α : Fin n → Fin n → F} (hb : IsSpecialBasisWith b μ β α) :
    IsFlexible A ↔
      (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
        α i j = α j i ∧ β j * μ i = β i * α i j) ∧
      (∀ i j h : Fin n, i ≠ 0 → j ≠ 0 → h ≠ 0 → i ≠ j → i ≠ h → j ≠ h →
        β h * α i j + β i * α h j = 2 * β j * α i h) := by
  refine ⟨fun hflex ↦ ?_, fun ⟨hpair, htriple⟩ ↦ ?_⟩
  · have hpair_res : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
        α i j = α j i ∧ β j * μ i = β i * α i j := by
      intro i j hi hj hij
      have ha : (2 * β j * μ i - β i * (α i j + α j i)) • (1 : A) +
          (α i j - α j i) • b i + (0 : F) • b j = 0 := by
        have ha' : associator (b i) (b j) (b i) = 0 := associator_self_outer (b i) (b j)
        rw [special_mul_assoc_self_outer hb hi hj hij] at ha'
        simpa using ha'
      have hri : α i j - α j i = 0 := by
        have h := congrArg (b.coord i) ha
        rwa [coord_left_triple hb.1 hi hij, map_zero] at h
      have hr0 : 2 * β j * μ i - β i * (α i j + α j i) = 0 := by
        have h := congrArg (b.coord 0) ha
        rwa [coord_zero_triple hb.1 hi hj, map_zero] at h
      have hα : α i j = α j i := sub_eq_zero.mp hri
      have h2β : 2 * (β j * μ i - β i * α i j) = 0 := by linear_combination hr0 - β i * hα
      exact ⟨hα, sub_eq_zero.mp ((mul_eq_zero.mp h2β).resolve_left h2)⟩
    refine ⟨hpair_res, fun i j h hi hj hh hij hih hjh ↦ ?_⟩
    have hl := associator_add_swap_outer (b i) (b j) (b h)
    rw [special_mul_assoc_distinct hb hi hj hh hij hih hjh,
      special_mul_assoc_distinct hb hh hj hi hjh.symm hih.symm hij.symm] at hl
    have hr0 := congrArg (b.coord 0) hl
    rw [← hb.1] at hr0
    simp only [map_add, map_smul, map_zero, smul_eq_mul, coord_basis_self,
      coord_basis_ne b hi, coord_basis_ne b hj, coord_basis_ne b hh] at hr0
    obtain ⟨hαih, _⟩ := hpair_res i h hi hh hih
    obtain ⟨hαij, _⟩ := hpair_res i j hi hj hij
    obtain ⟨hαhj, _⟩ := hpair_res h j hh hj hjh.symm
    rw [← hαih, ← hαij, ← hαhj] at hr0
    have h2eq : 2 * (2 * β j * α i h - β h * α i j - β i * α h j) = 0 := by
      linear_combination hr0
    have heq := (mul_eq_zero.mp h2eq).resolve_left h2
    linear_combination -heq
  · have hflex_lin : flexAssociatorLinear F A = 0 := by
      apply b.ext
      intro i
      apply b.ext
      intro j
      apply b.ext
      intro h
      rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
        flexAssociatorLinear_apply]
      by_cases hi : i = 0
      · subst hi; rw [hb.1, associator_one_zero _ _ _ (Or.inl rfl),
          associator_one_zero _ _ _ (Or.inr (Or.inr rfl)), add_zero]
      by_cases hj : j = 0
      · subst hj; rw [hb.1, associator_one_zero _ _ _ (Or.inr (Or.inl rfl)),
          associator_one_zero _ _ _ (Or.inr (Or.inl rfl)), add_zero]
      by_cases hh : h = 0
      · subst hh; rw [hb.1, associator_one_zero _ _ _ (Or.inr (Or.inr rfl)),
          associator_one_zero _ _ _ (Or.inl rfl), add_zero]
      by_cases hih : i = h
      · subst hih
        by_cases hij : i = j
        · subst hij
          have hself : associator (b i) (b i) (b i) = 0 := by
            rw [associator_apply, hb.2.1 i hi, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              sub_self]
          rw [hself, add_zero]
        · obtain ⟨hα, hβ⟩ := hpair i j hi hj hij
          rw [special_mul_assoc_self_outer hb hi hj hij, mul_assoc 2, hβ, hα]
          module
      by_cases hij : i = j
      · subst hij
        obtain ⟨hα, hβ⟩ := hpair i h hi hh hih
        rw [special_mul_assoc_self_left hb hi hh hih,
          special_mul_assoc_self_right hb hh hi (Ne.symm hih), hβ, hα]
        module
      by_cases hjh : j = h
      · subst hjh
        obtain ⟨hαji, hβ⟩ := hpair j i hj hi (Ne.symm hij)
        rw [special_mul_assoc_self_right hb hi hj hij,
          special_mul_assoc_self_left hb hj hi (Ne.symm hij), hβ, hαji]
        module
      · obtain ⟨hαij, _⟩ := hpair i j hi hj hij
        obtain ⟨hαih, _⟩ := hpair i h hi hh hih
        obtain ⟨hαjh, _⟩ := hpair j h hj hh hjh
        have hF1 := htriple i j h hi hj hh hij hih hjh
        rw [special_mul_assoc_distinct hb hi hj hh hij hih hjh,
          special_mul_assoc_distinct hb hh hj hi (Ne.symm hjh) (Ne.symm hih) (Ne.symm hij),
          ← hαij, ← hαih, ← hαjh]
        have h1_simp :
            (β j * α i h - β i * α j h - β h * α i j + β j * α i h) +
              (β j * α i h - β h * α i j - β i * α j h + β j * α i h) = 0 := by
          linear_combination -2 * hF1 - 2 * β i * hαjh
        calc ((β j * α i h - β i * α j h - β h * α i j + β j * α i h) • (1 : A) +
                (β j * β h - α j h) • b i + (β h * β i - β i * β h) • b j +
                (α i j - β j * β i) • b h) +
              ((β j * α i h - β h * α i j - β i * α j h + β j * α i h) • (1 : A) +
                (β j * β i - α i j) • b h + (β i * β h - β h * β i) • b j +
                (α j h - β j * β h) • b i)
            = ((β j * α i h - β i * α j h - β h * α i j + β j * α i h) +
                (β j * α i h - β h * α i j - β i * α j h + β j * α i h)) • (1 : A) := by
              module
          _ = 0 := by rw [h1_simp, zero_smul]
    rw [isFlexible_iff_associator_eq_zero]
    intro x y
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hflex_lin x) y) x
    rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      flexAssociatorLinear_apply] at h0
    have h2a : (2 : F) • associator x y x = 0 := by
      rw [two_smul]
      exact h0
    exact (smul_eq_zero.mp h2a).resolve_left h2

/-- **Associativity criterion (`3 ≤ n`, repaired)**: in characteristic different from `2`, a
unital algebra of dimension `n ≥ 3` with special basis `b` with parameters `(μ, β, α)` (in
particular, any length-one algebra with `b`) is associative if and only if `μ i = β i ^ 2` for
`i ≠ 0` and `α i j = β j * β i = α j i` for distinct `i, j ≠ 0`. -/
theorem theorem3_9_repaired {F A : Type*} [Field F] [NonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (h2 : (2 : F) ≠ 0) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {b : Module.Basis (Fin n) F A} {μ β : Fin n → F} {α : Fin n → Fin n → F}
    (hb : IsSpecialBasisWith b μ β α) :
    (∀ x y z : A, (x * y) * z = x * (y * z)) ↔
      (∀ i : Fin n, i ≠ 0 → μ i = β i ^ 2) ∧
      (∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j → α i j = β j * β i ∧ β j * β i = α j i) := by
  refine ⟨fun hassoc ↦ ?_, fun ⟨hμ, hα⟩ ↦ ?_⟩
  · have hpair_aux : ∀ i j : Fin n, i ≠ 0 → j ≠ 0 → i ≠ j →
        μ i = β i ^ 2 ∧ α i j = β j * β i := by
      intro i j hi hj hij
      have ha : (β i * α i j - β j * μ i) • (1 : A) + (β i * β j - α i j) • b i +
          (μ i - β i ^ 2) • b j = 0 := by
        have ha' : associator (b i) (b i) (b j) = 0 := by
          rw [associator_apply, hassoc, sub_self]
        rwa [special_mul_assoc_self_left hb hi hj hij] at ha'
      have hri : β i * β j - α i j = 0 := by
        have h := congrArg (b.coord i) ha
        rw [coord_left_triple hb.1 hi hij, map_zero] at h
        exact h
      have hrj : μ i - β i ^ 2 = 0 := by
        have h := congrArg (b.coord j) ha
        rw [coord_right_triple hb.1 hj hij, map_zero] at h
        exact h
      exact ⟨eq_of_sub_eq_zero hrj, (sub_eq_zero.mp hri).symm.trans (mul_comm _ _)⟩
    have h1_ne_0 : (1 : Fin n) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at this
    have h2_ne_0 : (2 : Fin n) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at this
    have h1_ne_2 : (1 : Fin n) ≠ 2 := by
      intro h; have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)] at this
    refine ⟨fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
    · let j : Fin n := if i = 1 then 2 else 1
      have hj0 : j ≠ 0 := by dsimp [j]; split_ifs <;> assumption
      have hij : i ≠ j := by
        dsimp [j]; split_ifs with hi1
        · rw [hi1]; exact h1_ne_2
        · exact hi1
      exact (hpair_aux i j hi hj0 hij).1
    · exact ⟨(hpair_aux i j hi hj hij).2,
        ((hpair_aux j i hj hi hij.symm).2.trans (mul_comm _ _)).symm⟩
  · have hflex : IsFlexible A := by
      rw [theorem3_12 h2 hb]
      refine ⟨fun i j hi hj hij ↦ ?_, fun i j h hi hj hh hij hih hjh ↦ ?_⟩
      · obtain ⟨h1, h2'⟩ := hα i j hi hj hij
        refine ⟨h1.trans h2', ?_⟩
        rw [hμ i hi, h1]
        ring
      · obtain ⟨h1, _⟩ := hα i j hi hj hij
        obtain ⟨h2', _⟩ := hα h j hh hj (Ne.symm hjh)
        obtain ⟨h3, _⟩ := hα i h hi hh hih
        rw [h1, h2', h3]
        ring
    have hassoc_lin : associatorLinear F A = 0 := by
      apply b.ext
      intro i
      apply b.ext
      intro j
      apply b.ext
      intro k
      rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
        associatorLinear_apply]
      by_cases hi : i = 0
      · subst hi; rw [hb.1]; exact associator_one_zero _ _ _ (Or.inl rfl)
      by_cases hj : j = 0
      · subst hj; rw [hb.1]; exact associator_one_zero _ _ _ (Or.inr (Or.inl rfl))
      by_cases hk : k = 0
      · subst hk; rw [hb.1]; exact associator_one_zero _ _ _ (Or.inr (Or.inr rfl))
      by_cases hij : i = j
      · subst hij
        by_cases hik : i = k
        · subst hik
          rw [associator_apply, hb.2.1 i hi, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            sub_self]
        · obtain ⟨h1, _⟩ := hα i k hi hk hik
          rw [special_mul_assoc_self_left hb hi hk hik, hμ i hi, h1]
          have hc0 : β i * (β k * β i) - β k * β i ^ 2 = 0 := by ring
          have hci : β i * β k - β k * β i = 0 := by ring
          have hck : β i ^ 2 - β i ^ 2 = 0 := by ring
          rw [hc0, hci, hck, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
      by_cases hjk : j = k
      · subst hjk
        obtain ⟨h1, _⟩ := hα i j hi hj hij
        rw [special_mul_assoc_self_right hb hi hj hij, hμ j hj, h1]
        have hc0 : β j * (β j * β i) - β i * β j ^ 2 = 0 := by ring
        have hci : β j ^ 2 - β j ^ 2 = 0 := by ring
        have hcj : β j * β i - β j * β i = 0 := by ring
        rw [hc0, hci, hcj, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
      by_cases hik : i = k
      · subst hik
        exact @associator_self_outer A _ hflex (b i) (b j)
      · obtain ⟨h1, _⟩ := hα i j hi hj hij
        obtain ⟨h2', _⟩ := hα j k hj hk hjk
        obtain ⟨h3, _⟩ := hα i k hi hk hik
        rw [special_mul_assoc_distinct hb hi hj hk hij hik hjk, h1, h2', h3]
        have hc0 : β j * (β k * β i) - β i * (β k * β j) - β k * (β j * β i) +
            β j * (β k * β i) = 0 := by ring
        have hci : β j * β k - β k * β j = 0 := by ring
        have hcj : β k * β i - β i * β k = 0 := by ring
        have hck : β j * β i - β j * β i = 0 := by ring
        rw [hc0, hci, hcj, hck, zero_smul, zero_smul, zero_smul, zero_smul,
          add_zero, add_zero, add_zero]
    intro x y z
    have h0 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hassoc_lin x) y) z
    rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      associatorLinear_apply, associator_apply, sub_eq_zero] at h0
    exact h0

/-- Counterexample showing `3 ≤ n` is essential in `theorem3_9_repaired`: `ℂ` over `ℝ` has
characteristic `≠ 2`, length `1`, and is associative, yet its canonical basis `{1, I}` is special
with `μ 1 = -1 ≠ 0 = β 1 ^ 2`. -/
theorem theorem3_9_dim_two_counterexample :
    (2 : ℝ) ≠ 0 ∧
      NonAssocAlgebra.algLength ℝ ℂ = 1 ∧
      IsSpecialBasisWith Complex.basisOneI ![0, (-1 : ℝ)] 0 0 ∧
      (∀ x y z : ℂ, (x * y) * z = x * (y * z)) ∧
      ((![0, (-1 : ℝ)] : Fin 2 → ℝ) 1 ≠ ((0 : Fin 2 → ℝ) 1) ^ 2) := by
  refine ⟨two_ne_zero, NonAssocAlgebra.algLength_real_complex, ?_, mul_assoc, by norm_num⟩
  refine ⟨by simp, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
  · fin_cases i
    · exact absurd rfl hi
    · simp [Complex.I_mul_I]
  · fin_cases i <;> fin_cases j <;> simp_all

end FlexibleAndAssociative

end Papers.arxiv_2108_04109

end
