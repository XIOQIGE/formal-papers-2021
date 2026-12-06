module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Allamigeon, Ricardo D. Katz,
   Pierre-Yves Strub, "Formalizing the Face Lattice of Polyhedra", arXiv:2104.15021,
   https://arxiv.org/abs/2104.15021, DOI: https://doi.org/10.46298/lmcs-18(2:10)2022. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Lattice
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# H-Representations, Polyhedra, Halfspaces, and Inequality Bases

This module formalizes Section 1.1 and the foundational primitives of Section 1.2 of
Allamigeon, Katz, and Strub, *Formalizing the Face Lattice of Polyhedra* (`arXiv:2104.15021`,
`journalR.tex` lines 153–221, 529), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_15021.HPoly`: H-representations `(m, A, b)` representing `{x | b ≤ A *ᵥ x}`
- `Papers.arxiv_2104_15021.polySubset`, `polyEquiv`: inclusion and extensional equivalence on
  H-representations (`poly_subsetP`, `poly_subsetPn`, `poly_equivP`)
- `Papers.arxiv_2104_15021.Polyhedron`: convex polyhedra in `Fin n → R` with `SetLike`
  extensionality (`poly_eqP`) and quotient equivalence `quotientHPolyEquivPolyhedron`
- `Papers.arxiv_2104_15021.LRel`, `hs`, `hp`, `polyOfBase`, `polyOfBaseEq`, `pt`: linear affine
  relations, halfspaces (`in_hs`), hyperplanes (`in_hp`), finite inequality bases, mixed
  inequality/equality systems, and singleton point polyhedra
- `Papers.arxiv_2104_15021.IsBoundedPoly`, `CompactPoly`: bounded polyhedra (polytopes)

## Source correspondence

- `journalR.tex` lines 166–194 (Section 1.1: `hpoly`, `poly_subsetP`, `poly_subsetPn`,
  `poly_equiv`, `poly_equivP`, `'poly_n`, `poly_eqP`)
- `journalR.tex` lines 203–221, 529 (Section 1.2 & 3.2: `lrel_n`, `in_hs`, `in_hp`,
  `poly_of_base`, `[poly0]`, `[polyT]`, `'P^=(base; I)`, `compact`)

## Formalization Notes

In the Coq/MathComp source (`journalR.tex` lines 172–186), `HPoly` membership, `poly_subset`, and
`poly_equiv` are formulated as computable `bool` predicates paired with `reflect` lemmas. In Lean 4,
we define `polySubset` and `polyEquiv` as `Prop` predicates with `↔` characterizations
(`poly_subsetP`, `poly_subsetPn`, `poly_equivP`), equip `HPoly.toSet` with a computable
`Decidable` instance `HPoly.instDecidableMemToSet`, and provide computable Fourier–Motzkin
`Bool` decision procedures `polySubsetBool` and `polyEquivBool` in `Operations.lean`.
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

/-! ### Section 1.1: H-Polyhedra and Quotient Equivalence -/

/-- An H-representation (`'hpoly[R]_n`) of a convex polyhedron in `Fin n → R`, consisting of a
number of constraints `m`, a matrix `A : Matrix (Fin m) (Fin n) R`, and a right-hand side vector
`b : Fin m → R` encoding the linear inequality system `A *ᵥ x ≥ b`. -/
structure HPoly (R : Type*) (n : ℕ) where
  /-- Number of linear inequality constraints. -/
  m : ℕ
  /-- Constraint matrix `A ∈ R^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) R
  /-- Right-hand side vector `b ∈ R^m`. -/
  b : Fin m → R

section HPolyBasic

variable {R : Type*} {n : ℕ}

/-- The solution set `{x : Fin n → R | b ≤ A *ᵥ x}` of an H-polyhedron `P`. -/
def HPoly.toSet [Semiring R] [LE R] (P : HPoly R n) : Set (Fin n → R) :=
  {x | P.b ≤ P.A *ᵥ x}

theorem HPoly.toSet_def [Semiring R] [LE R] (P : HPoly R n) :
    P.toSet = {x | P.b ≤ P.A *ᵥ x} := by rfl

@[simp, grind =]
theorem HPoly.mem_toSet_iff [Semiring R] [LE R] {P : HPoly R n} {x : Fin n → R} :
    x ∈ P.toSet ↔ ∀ i : Fin P.m, P.b i ≤ (P.A *ᵥ x) i := by rfl

theorem HPoly.mem_toSet_iff_le [Semiring R] [LE R] {P : HPoly R n} {x : Fin n → R} :
    x ∈ P.toSet ↔ P.b ≤ P.A *ᵥ x := by rfl

/-- Computable decidability of point membership `x ∈ P.toSet` for an H-polyhedron `P`. -/
instance HPoly.instDecidableMemToSet [Semiring R] [LE R] [DecidableLE R]
    (P : HPoly R n) (x : Fin n → R) : Decidable (x ∈ P.toSet) :=
  decidable_of_iff (∀ i : Fin P.m, P.b i ≤ (P.A *ᵥ x) i) HPoly.mem_toSet_iff.symm

/-- Bridge identifying `HPoly.toSet` with `TauCeti.polyhedron`. -/
theorem HPoly.toSet_eq_tauCeti_polyhedron [Field R] [LinearOrder R] (P : HPoly R n) :
    P.toSet = TauCeti.polyhedron (fun i ↦ LinearMap.proj i ∘ₗ P.A.mulVecLin) P.b := by
  ext x
  simp [TauCeti.mem_polyhedron]

/-- Every H-polyhedron solution set is convex. -/
theorem HPoly.convex_toSet [CommSemiring R] [PartialOrder R] [IsOrderedRing R] (P : HPoly R n) :
    Convex R P.toSet := by
  intro x hx y hy a b ha hb hab i
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    P.b i = (a + b) * P.b i := by rw [hab, one_mul]
    _ = a * P.b i + b * P.b i := add_mul a b (P.b i)
    _ ≤ a * (P.A *ᵥ x) i + b * (P.A *ᵥ y) i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)

/-- Inclusion relation between two H-polyhedra (`poly_subset`). -/
def polySubset [Semiring R] [LE R] (P Q : HPoly R n) : Prop :=
  P.toSet ⊆ Q.toSet

theorem polySubset_def [Semiring R] [LE R] (P Q : HPoly R n) :
    polySubset P Q = (P.toSet ⊆ Q.toSet) := by rfl

/-- Characterization of H-polyhedron inclusion (`poly_subsetP`). -/
@[simp, grind =]
theorem poly_subsetP [Semiring R] [LE R] (P Q : HPoly R n) :
    polySubset P Q ↔ ∀ x, x ∈ P.toSet → x ∈ Q.toSet := by rfl

/-- Negated characterization of H-polyhedron inclusion (`poly_subsetPn`). -/
theorem poly_subsetPn [Semiring R] [LE R] (P Q : HPoly R n) :
    ¬ polySubset P Q ↔ ∃ x, x ∈ P.toSet ∧ x ∉ Q.toSet := by
  rw [polySubset_def, Set.not_subset]

/-- Extensional equivalence of two H-polyhedra (`poly_equiv`). -/
def polyEquiv [Semiring R] [LE R] (P Q : HPoly R n) : Prop :=
  polySubset P Q ∧ polySubset Q P

theorem polyEquiv_def [Semiring R] [LE R] (P Q : HPoly R n) :
    polyEquiv P Q = (polySubset P Q ∧ polySubset Q P) := by rfl

/-- Two H-polyhedra are equivalent if and only if they have the same points (`poly_equivP`). -/
@[simp, grind =]
theorem poly_equivP [Semiring R] [LE R] (P Q : HPoly R n) :
    polyEquiv P Q ↔ ∀ x, x ∈ P.toSet ↔ x ∈ Q.toSet := by
  simp only [polyEquiv_def, poly_subsetP]
  exact ⟨fun ⟨h1, h2⟩ x ↦ ⟨h1 x, h2 x⟩,
    fun h ↦ ⟨fun x hx ↦ (h x).mp hx, fun x hx ↦ (h x).mpr hx⟩⟩

theorem polyEquiv_iff_toSet_eq [Semiring R] [LE R] {P Q : HPoly R n} :
    polyEquiv P Q ↔ P.toSet = Q.toSet := by
  rw [Set.ext_iff, poly_equivP]

/-- Setoid of H-polyhedra up to extensional equality of their solution sets. -/
def HPoly.instSetoid (R : Type*) [Semiring R] [LE R] (n : ℕ) : Setoid (HPoly R n) where
  r := polyEquiv
  iseqv := {
    refl := fun _ ↦ polyEquiv_iff_toSet_eq.mpr rfl
    symm := fun h ↦ polyEquiv_iff_toSet_eq.mpr (polyEquiv_iff_toSet_eq.mp h).symm
    trans := fun h1 h2 ↦
      polyEquiv_iff_toSet_eq.mpr
        ((polyEquiv_iff_toSet_eq.mp h1).trans (polyEquiv_iff_toSet_eq.mp h2))
  }

/-- Predicate characterizing subsets of `Fin n → R` representable by an H-polyhedron. -/
def IsPolyhedronSet (R : Type*) [Semiring R] [LE R] {n : ℕ} (S : Set (Fin n → R)) : Prop :=
  ∃ H : HPoly R n, H.toSet = S

theorem isPolyhedronSet_def (R : Type*) [Semiring R] [LE R] {n : ℕ} (S : Set (Fin n → R)) :
    IsPolyhedronSet R S = ∃ H : HPoly R n, H.toSet = S := by rfl

@[simp, grind =]
theorem isPolyhedronSet_iff [Semiring R] [LE R] {S : Set (Fin n → R)} :
    IsPolyhedronSet R S ↔ ∃ H : HPoly R n, H.toSet = S := by rfl

/-- The quotient type `'poly[R]_n` of convex polyhedra in `Fin n → R`, represented canonically by
their underlying point set paired with existence of an H-representation. -/
structure Polyhedron (R : Type*) [Semiring R] [LE R] (n : ℕ) where
  /-- Underlying point set of the polyhedron. -/
  carrier : Set (Fin n → R)
  /-- Proof that `carrier` admits a finite linear inequality representation. -/
  isPolyhedronSet' : IsPolyhedronSet R carrier

instance instSetLikePolyhedron [Semiring R] [LE R] : SetLike (Polyhedron R n) (Fin n → R) where
  coe := Polyhedron.carrier
  coe_injective P Q h := by cases P; cases Q; congr

@[ext]
theorem Polyhedron.ext [Semiring R] [LE R] {P Q : Polyhedron R n}
    (h : ∀ x, x ∈ P ↔ x ∈ Q) : P = Q :=
  SetLike.ext h

@[simp]
theorem Polyhedron.carrier_eq_coe [Semiring R] [LE R] (P : Polyhedron R n) :
    P.carrier = (P : Set (Fin n → R)) := by rfl

@[simp]
theorem Polyhedron.mem_mk [Semiring R] [LE R] {S : Set (Fin n → R)} {hS : IsPolyhedronSet R S}
    {x : Fin n → R} : x ∈ (⟨S, hS⟩ : Polyhedron R n) ↔ x ∈ S := by rfl

/-- Equality of two polyhedra is equivalent to extensional membership equality (`poly_eqP`). -/
theorem poly_eqP [Semiring R] [LE R] (P Q : Polyhedron R n) :
    P = Q ↔ ∀ x, x ∈ P ↔ x ∈ Q := SetLike.ext_iff

/-- Every polyhedron admits an H-representation with the same point set. -/
theorem Polyhedron.exists_hpoly [Semiring R] [LE R] (P : Polyhedron R n) :
    ∃ H : HPoly R n, H.toSet = (P : Set (Fin n → R)) := P.isPolyhedronSet'

/-- Canonical projection from H-representations `HPoly R n` to `Polyhedron R n`. -/
def HPoly.toPolyhedron [Semiring R] [LE R] (H : HPoly R n) : Polyhedron R n :=
  ⟨H.toSet, ⟨H, rfl⟩⟩

@[simp]
theorem HPoly.coe_toPolyhedron [Semiring R] [LE R] (H : HPoly R n) :
    (H.toPolyhedron : Set (Fin n → R)) = H.toSet := by rfl

@[simp, grind =]
theorem HPoly.mem_toPolyhedron [Semiring R] [LE R] (H : HPoly R n) (x : Fin n → R) :
    x ∈ H.toPolyhedron ↔ x ∈ H.toSet := by rfl

/-- Explicit equivalence between the setoid quotient `Quotient (HPoly.instSetoid R n)` and
`Polyhedron R n`, formalizing the quotient construction of Section 1.1. -/
noncomputable def quotientHPolyEquivPolyhedron (R : Type*) [Semiring R] [LE R] (n : ℕ) :
    Quotient (HPoly.instSetoid R n) ≃ Polyhedron R n where
  toFun := Quotient.lift HPoly.toPolyhedron fun _ _ h ↦
    SetLike.coe_injective (polyEquiv_iff_toSet_eq.mp h)
  invFun P := Quotient.mk (HPoly.instSetoid R n) P.exists_hpoly.choose
  left_inv := Quotient.ind fun H ↦ Quotient.sound <| by
    have h := H.toPolyhedron.exists_hpoly.choose_spec
    exact polyEquiv_iff_toSet_eq.mpr h
  right_inv P := SetLike.coe_injective P.exists_hpoly.choose_spec

@[simp]
theorem quotientHPolyEquivPolyhedron_mk [Semiring R] [LE R] (H : HPoly R n) :
    quotientHPolyEquivPolyhedron R n (Quotient.mk (HPoly.instSetoid R n) H) = H.toPolyhedron := by
  rfl

/-- Every polyhedron is a convex subset of `Fin n → R`. -/
theorem Polyhedron.convex [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (P : Polyhedron R n) : Convex R (P : Set (Fin n → R)) := by
  obtain ⟨H, hH⟩ := P.exists_hpoly
  rw [← hH]
  exact H.convex_toSet

end HPolyBasic

/-! ### Bridge to `TauCeti.IsConvexPolyhedron` over `ℝ` -/

/-- Over `ℝ`, subsets of `Fin n → ℝ` representable as `Polyhedron ℝ n` coincide with
`TauCeti.IsConvexPolyhedron`. -/
theorem isPolyhedronSet_real_iff_isConvexPolyhedron {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsPolyhedronSet ℝ S ↔ TauCeti.IsConvexPolyhedron S := by
  rw [isPolyhedronSet_iff, TauCeti.isConvexPolyhedron_iff]
  constructor
  · rintro ⟨H, rfl⟩
    refine ⟨H.m, fun i ↦ ?_, ?_⟩
    · refine ⟨⟨fun x ↦ H.b i - (H.A *ᵥ x) i,
        -(LinearMap.proj i ∘ₗ H.A.mulVecLin), fun p v ↦ ?_⟩, ?_⟩
      · simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.proj_apply, mulVecLin_apply, mulVec_add, Pi.add_apply]
        ring
      · simp only [Matrix.mulVec, dotProduct]; fun_prop
    · ext x
      simp only [HPoly.mem_toSet_iff, Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      change H.b i ≤ (H.A *ᵥ x) i ↔ H.b i - (H.A *ᵥ x) i ≤ 0
      constructor <;> intro h <;> linarith
  · rintro ⟨m, g, rfl⟩
    let b : Fin m → ℝ := fun i ↦ g i 0
    let A : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun i j ↦ -(g i).toAffineMap.linear (Pi.single j 1)
    refine ⟨⟨m, A, b⟩, ?_⟩
    ext x
    simp only [HPoly.mem_toSet_iff, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    have hgx : g i x = (g i).toAffineMap.linear x + g i 0 := by
      simpa using (g i).toAffineMap.map_vadd (0 : Fin n → ℝ) x
    have hlin : (g i).toAffineMap.linear x = -((A *ᵥ x) i) := by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [A, Matrix.mulVec, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [hgx, hlin]
    change b i ≤ (A *ᵥ x) i ↔ -((A *ᵥ x) i) + b i ≤ 0
    constructor <;> intro h <;> linarith

/-- Every `Polyhedron ℝ n` satisfies `TauCeti.IsConvexPolyhedron`. -/
theorem Polyhedron.isConvexPolyhedron {n : ℕ} (P : Polyhedron ℝ n) :
    TauCeti.IsConvexPolyhedron (P : Set (Fin n → ℝ)) :=
  isPolyhedronSet_real_iff_isConvexPolyhedron.mp P.isPolyhedronSet'

/-! ### Order, Semilattice, Halfspaces, Hyperplanes, and Inequality Bases -/

section PartialOrderAndInf

variable {R : Type*} {n : ℕ}

instance instPartialOrderPolyhedron [Semiring R] [LE R] : PartialOrder (Polyhedron R n) :=
  PartialOrder.ofSetLike (Polyhedron R n)

theorem Polyhedron.le_iff_subset [Semiring R] [LE R] {P Q : Polyhedron R n} :
    P ≤ Q ↔ (P : Set (Fin n → R)) ⊆ (Q : Set (Fin n → R)) :=
  SetLike.coe_subset_coe.symm

theorem Polyhedron.lt_iff_ssubset [Semiring R] [LE R] {P Q : Polyhedron R n} :
    P < Q ↔ (P : Set (Fin n → R)) ⊂ (Q : Set (Fin n → R)) :=
  SetLike.coe_ssubset_coe.symm

/-- Intersection of two H-representations by stacking their inequality systems. -/
def HPoly.inter (P Q : HPoly R n) : HPoly R n where
  m := P.m + Q.m
  A := Matrix.of (Fin.addCases P.A Q.A)
  b := Fin.addCases P.b Q.b

@[simp]
theorem HPoly.toSet_inter [Semiring R] [LE R] (P Q : HPoly R n) :
    (P.inter Q).toSet = P.toSet ∩ Q.toSet := by
  ext x
  simp only [HPoly.mem_toSet_iff, Set.mem_inter_iff, HPoly.inter, Fin.forall_fin_add]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · have h : Fin.addCases (motive := fun _ ↦ Fin n → R) P.A Q.A (Fin.castAdd Q.m i) = P.A i :=
      Fin.addCases_left i
    simp [Matrix.mulVec, dotProduct, h]
  · have h : Fin.addCases (motive := fun _ ↦ Fin n → R) P.A Q.A (Fin.natAdd P.m j) = Q.A j :=
      Fin.addCases_right j
    simp [Matrix.mulVec, dotProduct, h]

/-- The full ambient polyhedron `[polyT]` defined by zero inequalities. -/
def polyT [Semiring R] [LE R] : Polyhedron R n :=
  HPoly.toPolyhedron ⟨0, Matrix.of fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- The empty polyhedron `[poly0]` defined by the contradictory inequality `1 ≤ 0`. -/
def poly0 [Semiring R] [LE R] : Polyhedron R n :=
  HPoly.toPolyhedron ⟨1, 0, fun _ ↦ 1⟩

instance instInfPolyhedron [Semiring R] [LE R] : Min (Polyhedron R n) where
  min P Q := ⟨(P : Set (Fin n → R)) ∩ (Q : Set (Fin n → R)), by
    obtain ⟨HP, hP⟩ := P.exists_hpoly
    obtain ⟨HQ, hQ⟩ := Q.exists_hpoly
    exact ⟨HP.inter HQ, by rw [HPoly.toSet_inter, hP, hQ]⟩⟩

instance instSemilatticeInfPolyhedron [Semiring R] [LE R] : SemilatticeInf (Polyhedron R n) :=
  { instPartialOrderPolyhedron with
    inf := fun P Q ↦ P ⊓ Q
    inf_le_left := fun _ _ _ hx ↦ hx.1
    inf_le_right := fun _ _ _ hx ↦ hx.2
    le_inf := fun _ _ _ h1 h2 _ hx ↦ ⟨h1 hx, h2 hx⟩ }

instance instOrderTopPolyhedron [Semiring R] [LE R] : OrderTop (Polyhedron R n) where
  top := polyT
  le_top _ _ _ := by simp [polyT]

instance instOrderBotPolyhedron [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    OrderBot (Polyhedron R n) where
  bot := poly0
  bot_le _ x hx := by
    exfalso
    have h0 : (1 : R) ≤ 0 := by simpa [poly0, Matrix.zero_mulVec] using hx ⟨0, Nat.zero_lt_one⟩
    exact not_le_of_gt zero_lt_one h0

instance instBoundedOrderPolyhedron [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    BoundedOrder (Polyhedron R n) :=
  { instOrderTopPolyhedron, instOrderBotPolyhedron with }

@[simp]
theorem polyT_eq_top [Semiring R] [LE R] : (polyT : Polyhedron R n) = ⊤ := by rfl

@[simp]
theorem coe_top_polyhedron [Semiring R] [LE R] :
    ((⊤ : Polyhedron R n) : Set (Fin n → R)) = Set.univ := by
  ext x
  rw [← polyT_eq_top]
  simp [polyT]

@[simp]
theorem mem_top_polyhedron [Semiring R] [LE R] (x : Fin n → R) :
    x ∈ (⊤ : Polyhedron R n) := by
  rw [← SetLike.mem_coe, coe_top_polyhedron]
  trivial

@[simp]
theorem coe_inf_polyhedron [Semiring R] [LE R] (P Q : Polyhedron R n) :
    ((P ⊓ Q : Polyhedron R n) : Set (Fin n → R)) =
      (P : Set (Fin n → R)) ∩ (Q : Set (Fin n → R)) := by
  rfl

@[simp, grind =]
theorem mem_inf_polyhedron [Semiring R] [LE R] {P Q : Polyhedron R n} {x : Fin n → R} :
    x ∈ P ⊓ Q ↔ x ∈ P ∧ x ∈ Q := by rfl

theorem coe_finset_inf_polyhedron [Semiring R] [LE R] {ι : Type*} (s : Finset ι)
    (f : ι → Polyhedron R n) :
    ((s.inf f : Polyhedron R n) : Set (Fin n → R)) = ⋂ i ∈ s, (f i : Set (Fin n → R)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert, coe_inf_polyhedron, ih]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert, forall_eq_or_imp]

@[simp]
theorem mem_finset_inf_polyhedron [Semiring R] [LE R] {ι : Type*} {s : Finset ι}
    {f : ι → Polyhedron R n} {x : Fin n → R} :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  rw [← SetLike.mem_coe, coe_finset_inf_polyhedron]
  simp only [Set.mem_iInter, SetLike.mem_coe]

@[simp]
theorem poly0_eq_bot [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    (poly0 : Polyhedron R n) = ⊥ := by rfl

@[simp]
theorem coe_bot_polyhedron [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    ((⊥ : Polyhedron R n) : Set (Fin n → R)) = ∅ := by
  ext x
  rw [← poly0_eq_bot]
  simp only [SetLike.mem_coe, Set.mem_empty_iff_false, iff_false]
  intro hx
  have h0 : (1 : R) ≤ 0 := by
    simpa [poly0, Matrix.zero_mulVec] using hx ⟨0, Nat.zero_lt_one⟩
  exact not_le_of_gt zero_lt_one h0

@[simp]
theorem notMem_bot_polyhedron [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Fin n → R) : x ∉ (⊥ : Polyhedron R n) := by
  rw [← SetLike.mem_coe, coe_bot_polyhedron]
  exact Set.notMem_empty x

theorem Polyhedron.eq_bot_iff [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : Polyhedron R n} : P = ⊥ ↔ (P : Set (Fin n → R)) = ∅ := by
  rw [← coe_bot_polyhedron, SetLike.coe_set_eq]

theorem Polyhedron.ne_bot_iff_nonempty [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : Polyhedron R n} : P ≠ ⊥ ↔ (P : Set (Fin n → R)).Nonempty := by
  rw [ne_eq, Polyhedron.eq_bot_iff, Set.nonempty_iff_ne_empty]

theorem Polyhedron.bot_lt_iff_nonempty [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : Polyhedron R n} : ⊥ < P ↔ (P : Set (Fin n → R)).Nonempty := by
  rw [bot_lt_iff_ne_bot, Polyhedron.ne_bot_iff_nonempty]

/-- The `R`-module `lrel[R]_n` of linear affine relations `(α, β) ∈ (Fin n → R) × R`, representing
inequalities `α ⬝ᵥ x ≥ β` or equalities `α ⬝ᵥ x = β`. -/
abbrev LRel (R : Type*) (n : ℕ) := (Fin n → R) × R

/-- The closed halfspace `[hs e]` defined by `e.1 ⬝ᵥ x ≥ e.2` (`e : LRel R n`). -/
def hs [Semiring R] [LE R] (e : LRel R n) : Polyhedron R n :=
  HPoly.toPolyhedron ⟨1, Matrix.of fun _ ↦ e.1, fun _ ↦ e.2⟩

theorem hs_def [Semiring R] [LE R] (e : LRel R n) :
    hs e = HPoly.toPolyhedron ⟨1, Matrix.of fun _ ↦ e.1, fun _ ↦ e.2⟩ := by rfl

/-- Membership characterization for a halfspace (`in_hs`). -/
@[simp, grind =]
theorem in_hs [Semiring R] [LE R] (e : LRel R n) (x : Fin n → R) :
    x ∈ hs e ↔ e.2 ≤ e.1 ⬝ᵥ x := by
  simp [hs, Matrix.mulVec]

@[simp]
theorem coe_hs [Semiring R] [LE R] (e : LRel R n) :
    (hs e : Set (Fin n → R)) = {x | e.2 ≤ e.1 ⬝ᵥ x} := by
  ext x; exact in_hs e x

/-- The affine hyperplane `[hp e] = [hs e] ⊓ [hs (-e)]` defined by `e.1 ⬝ᵥ x = e.2`. -/
def hp [Ring R] [LE R] (e : LRel R n) : Polyhedron R n :=
  hs e ⊓ hs (-e)

theorem hp_def [Ring R] [LE R] (e : LRel R n) : hp e = hs e ⊓ hs (-e) := by rfl

/-- Membership characterization for a hyperplane (`in_hp`). -/
@[simp, grind =]
theorem in_hp [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] (e : LRel R n) (x : Fin n → R) :
    x ∈ hp e ↔ e.1 ⬝ᵥ x = e.2 := by
  rw [hp_def, mem_inf_polyhedron, in_hs, in_hs]
  simp only [Prod.fst_neg, Prod.snd_neg, neg_dotProduct, neg_le_neg_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.symm.le, h.le⟩⟩

@[simp]
theorem coe_hp [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] (e : LRel R n) :
    (hp e : Set (Fin n → R)) = {x | e.1 ⬝ᵥ x = e.2} := by
  ext x; exact in_hp e x

@[simp]
theorem hp_neg [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] (e : LRel R n) :
    hp (-e) = hp e := by
  ext x
  simp only [in_hp, Prod.fst_neg, Prod.snd_neg, neg_dotProduct]
  exact ⟨neg_inj.mp, congrArg Neg.neg⟩

theorem hp_le_hs [Ring R] [LE R] (e : LRel R n) : hp e ≤ hs e := by
  rw [hp_def]
  exact inf_le_left

/-- Polyhedron `'P(base)` defined as the intersection of halfspaces `[hs e]` for `e ∈ base`
(`poly_of_base`). -/
def polyOfBase [Semiring R] [LE R] (base : Finset (LRel R n)) : Polyhedron R n :=
  base.inf hs

theorem polyOfBase_def [Semiring R] [LE R] (base : Finset (LRel R n)) :
    polyOfBase base = base.inf hs := by rfl

@[simp, grind =]
theorem mem_polyOfBase_iff [Semiring R] [LE R] {base : Finset (LRel R n)} {x : Fin n → R} :
    x ∈ polyOfBase base ↔ ∀ e ∈ base, e.2 ≤ e.1 ⬝ᵥ x := by
  rw [polyOfBase_def, mem_finset_inf_polyhedron]
  exact forall₂_congr fun e _ ↦ in_hs e x

@[simp]
theorem coe_polyOfBase [Semiring R] [LE R] (base : Finset (LRel R n)) :
    (polyOfBase base : Set (Fin n → R)) = {x | ∀ e ∈ base, e.2 ≤ e.1 ⬝ᵥ x} := by
  ext x; exact mem_polyOfBase_iff

@[simp]
theorem polyOfBase_empty [Semiring R] [LE R] : polyOfBase (∅ : Finset (LRel R n)) = ⊤ := by
  rw [polyOfBase_def, Finset.inf_empty]

@[simp]
theorem polyOfBase_singleton [Semiring R] [LE R] (e : LRel R n) :
    polyOfBase {e} = hs e := by
  rw [polyOfBase_def, Finset.inf_singleton]

theorem polyOfBase_union [Semiring R] [LE R] [DecidableEq (LRel R n)]
    (B₁ B₂ : Finset (LRel R n)) :
    polyOfBase (B₁ ∪ B₂) = polyOfBase B₁ ⊓ polyOfBase B₂ := by
  simp only [polyOfBase_def, Finset.inf_union]

theorem polyOfBase_insert [Semiring R] [LE R] [DecidableEq (LRel R n)]
    (e : LRel R n) (base : Finset (LRel R n)) :
    polyOfBase (insert e base) = hs e ⊓ polyOfBase base := by
  simp only [polyOfBase_def, Finset.inf_insert]

theorem polyOfBase_anti [Semiring R] [LE R] {B₁ B₂ : Finset (LRel R n)} (h : B₁ ⊆ B₂) :
    polyOfBase B₂ ≤ polyOfBase B₁ := by
  rw [ ← SetLike.coe_subset_coe]
  intro x hx
  rw [SetLike.mem_coe, mem_polyOfBase_iff] at hx ⊢
  exact fun e he ↦ hx e (h he)

/-- Every polyhedron `P : Polyhedron R n` is of the form `polyOfBase base` for some finite set
`base : Finset (LRel R n)`. -/
theorem exists_finset_polyOfBase [Semiring R] [LE R] (P : Polyhedron R n) :
    ∃ base : Finset (LRel R n), P = polyOfBase base := by
  classical
  obtain ⟨H, hH⟩ := P.exists_hpoly
  refine ⟨Finset.univ.image fun i : Fin H.m ↦ (fun j ↦ H.A i j, H.b i), ?_⟩
  ext x
  have hxP : x ∈ P ↔ x ∈ H.toSet := by rw [← SetLike.mem_coe, hH]
  rw [hxP, mem_polyOfBase_iff]
  simp [HPoly.mem_toSet_iff, Matrix.mulVec, dotProduct]

/-- Polyhedron `'P^=(base; I)` defined by the inequalities in `base` and equalities in `I`. -/
def polyOfBaseEq [Ring R] [LE R] (base I : Finset (LRel R n)) : Polyhedron R n :=
  polyOfBase base ⊓ I.inf hp

theorem polyOfBaseEq_def [Ring R] [LE R] (base I : Finset (LRel R n)) :
    polyOfBaseEq base I = polyOfBase base ⊓ I.inf hp := by rfl

@[simp, grind =]
theorem mem_polyOfBaseEq_iff [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {base I : Finset (LRel R n)} {x : Fin n → R} :
    x ∈ polyOfBaseEq base I ↔
      (∀ e ∈ base, e.2 ≤ e.1 ⬝ᵥ x) ∧ ∀ e ∈ I, e.1 ⬝ᵥ x = e.2 := by
  rw [polyOfBaseEq_def, mem_inf_polyhedron, mem_polyOfBase_iff, mem_finset_inf_polyhedron]
  exact and_congr_right' (forall₂_congr fun e _ ↦ in_hp e x)

@[simp]
theorem polyOfBaseEq_empty_right [Ring R] [LE R] (base : Finset (LRel R n)) :
    polyOfBaseEq base ∅ = polyOfBase base := by
  rw [polyOfBaseEq_def, Finset.inf_empty, inf_top_eq]

theorem polyOfBaseEq_le_polyOfBase [Ring R] [LE R] (base I : Finset (LRel R n)) :
    polyOfBaseEq base I ≤ polyOfBase base := by
  rw [polyOfBaseEq_def]
  exact inf_le_left

theorem polyOfBaseEq_anti_right [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {base I J : Finset (LRel R n)} (h : I ⊆ J) :
    polyOfBaseEq base J ≤ polyOfBaseEq base I := by
  rw [← SetLike.coe_subset_coe]
  intro x hx
  rw [SetLike.mem_coe, mem_polyOfBaseEq_iff] at hx ⊢
  exact ⟨hx.1, fun e he ↦ hx.2 e (h he)⟩

theorem polyOfBaseEq_union_right [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [DecidableEq (LRel R n)] (base I J : Finset (LRel R n)) :
    polyOfBaseEq base (I ∪ J) = polyOfBaseEq base I ⊓ polyOfBaseEq base J := by
  ext x
  simp only [mem_polyOfBaseEq_iff, Finset.mem_union, mem_inf_polyhedron]
  exact ⟨fun ⟨hb, hIJ⟩ ↦ ⟨⟨hb, fun e he ↦ hIJ e (Or.inl he)⟩, ⟨hb, fun e he ↦ hIJ e (Or.inr he)⟩⟩,
    fun ⟨⟨hb, hI⟩, _, hJ⟩ ↦ ⟨hb, fun e he ↦ he.elim (hI e) (hJ e)⟩⟩

/-- Flattening identity (`journalR.tex` line 358): `'P^=(base; I)` equals the pure-inequality
polyhedron `'P(base ∪ I ∪ (-I))`. -/
theorem polyOfBaseEq_eq_polyOfBase_union_neg [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [DecidableEq (LRel R n)] (base I : Finset (LRel R n)) :
    polyOfBaseEq base I = polyOfBase (base ∪ I ∪ I.image (- ·)) := by
  ext x
  simp only [mem_polyOfBaseEq_iff, mem_polyOfBase_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hbase, hI⟩ e ((he | he) | ⟨d, hd, rfl⟩)
    · exact hbase e he
    · exact (hI e he).symm.le
    · simp [hI d hd]
  · intro h
    refine ⟨fun e he ↦ h e (Or.inl (Or.inl he)),
      fun e he ↦ le_antisymm ?_ (h e (Or.inl (Or.inr he)))⟩
    have hneg := h (-e) (Or.inr ⟨e, he, rfl⟩)
    simpa [neg_dotProduct] using hneg

/-- Singleton point polyhedron `[pt x₀]` representing `{x₀}`. -/
def pt [Ring R] [LE R] (x₀ : Fin n → R) : Polyhedron R n :=
  (Finset.univ : Finset (Fin n)).inf fun i ↦ hp (Pi.single i 1, x₀ i)

theorem pt_def [Ring R] [LE R] (x₀ : Fin n → R) :
    pt x₀ = (Finset.univ : Finset (Fin n)).inf fun i ↦ hp (Pi.single i 1, x₀ i) := by rfl

@[simp, grind =]
theorem mem_pt_iff [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] {x₀ x : Fin n → R} :
    x ∈ pt x₀ ↔ x = x₀ := by
  rw [pt_def, mem_finset_inf_polyhedron, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp [in_hp]

@[simp]
theorem coe_pt [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] (x₀ : Fin n → R) :
    (pt x₀ : Set (Fin n → R)) = {x₀} := by
  ext x; exact mem_pt_iff

theorem pt_ne_bot [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (x₀ : Fin n → R) :
    pt x₀ ≠ ⊥ := by
  rw [Polyhedron.ne_bot_iff_nonempty, coe_pt]
  exact Set.singleton_nonempty x₀

end PartialOrderAndInf

/-! ### Boundedness (`compact P`) and Free-Variable LP Strong Duality -/

section BoundedDefs

variable {R : Type*} {n : ℕ}

/-- A polyhedron `P` in `Fin n → R` is bounded (`compact P` in `journalR.tex` line 529) if its
coordinates are uniformly bounded in absolute value. -/
def IsBoundedPoly [Ring R] [LinearOrder R] (P : Polyhedron R n) : Prop :=
  ∃ M : R, ∀ x ∈ P, ∀ i : Fin n, |x i| ≤ M

theorem isBoundedPoly_def [Ring R] [LinearOrder R] (P : Polyhedron R n) :
    IsBoundedPoly P = ∃ M : R, ∀ x ∈ P, ∀ i : Fin n, |x i| ≤ M := by rfl

@[grind =]
theorem isBoundedPoly_iff [Ring R] [LinearOrder R] {P : Polyhedron R n} :
    IsBoundedPoly P ↔ ∃ M : R, ∀ x ∈ P, ∀ i : Fin n, |x i| ≤ M := by rfl

/-- Subtype `'compact_n` of bounded polyhedra (polytopes) in `Fin n → R`. -/
abbrev CompactPoly (R : Type*) [Ring R] [LinearOrder R] (n : ℕ) :=
  { P : Polyhedron R n // IsBoundedPoly P }

theorem IsBoundedPoly.mono [Ring R] [LinearOrder R] {P Q : Polyhedron R n}
    (hQ : IsBoundedPoly Q) (hPQ : P ≤ Q) : IsBoundedPoly P := by
  obtain ⟨M, hM⟩ := hQ
  exact ⟨M, fun x hx i ↦ hM x (hPQ hx) i⟩

@[simp]
theorem isBoundedPoly_bot [Ring R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsBoundedPoly (⊥ : Polyhedron R n) :=
  ⟨0, fun x hx ↦ False.elim (notMem_bot_polyhedron x hx)⟩

@[simp]
theorem isBoundedPoly_pt [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (x₀ : Fin n → R) :
    IsBoundedPoly (pt x₀) := by
  refine ⟨∑ i : Fin n, |x₀ i|, fun x hx i ↦ ?_⟩
  rw [mem_pt_iff.mp hx]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x₀ j)) (Finset.mem_univ i)

/-- Over `ℝ`, `IsBoundedPoly P` coincides with `Bornology.IsBounded (P : Set (Fin n → ℝ))`. -/
theorem isBoundedPoly_real_iff_isBounded {P : Polyhedron ℝ n} :
    IsBoundedPoly P ↔ Bornology.IsBounded (P : Set (Fin n → ℝ)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max M 0, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right M 0)]
    intro i
    simpa [Real.norm_eq_abs] using (hM x hx i).trans (le_max_left M 0)
  · rintro ⟨r, hr⟩
    refine ⟨r, fun x hx i ↦ ?_⟩
    have hx' := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    exact (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hx'

end BoundedDefs

end Papers.arxiv_2104_15021
