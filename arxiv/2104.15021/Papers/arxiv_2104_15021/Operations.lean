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

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2104_15021.LPDuality
import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Operations over Polyhedra: Projection, Linear Images, Convex Hulls, and Separation

This module formalizes the polyhedral operations and separation theorem of Section 1.2 (and the
boundedness of finite convex hulls cited in Section 4.2) of Allamigeon, Katz, and Strub,
*Formalizing the Face Lattice of Polyhedra* (`arXiv:2104.15021`, `journalR.tex` lines 222–243,
754), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_15021.proj0Base`, `proj0`, `proj0P`: Fourier–Motzkin elimination of the
  first coordinate on finite inequality bases and on `Polyhedron R (n + 1)`
- `Papers.arxiv_2104_15021.polyOfBaseNonemptyBool`, `polySubsetBool`, `polyEquivBool`:
  computable Fourier–Motzkin decision procedures for `HPoly` inclusion (`poly_subset_boolP`,
  `poly_subset_boolPn`) and equivalence (`poly_equiv_boolP`), with computable `Decidable`
  instances `instDecidablePolySubset` and `instDecidablePolyEquiv`
- `Papers.arxiv_2104_15021.mapPoly`, `in_map_polyP`, `IsBoundedPoly.mapPoly`: image of a
  polyhedron under a linear map `A *ᵥ ·`, constructed via graph embedding and iterated `proj0`
- `Papers.arxiv_2104_15021.simplexPoly`, `conv`, `in_convP`, `coe_conv`, `compact_conv`:
  standard simplex and finite convex hull polyhedron
- `Papers.arxiv_2104_15021.segm`, `coe_segm`, `compact_segm`: line segment polyhedron
- `Papers.arxiv_2104_15021.separation`: hyperplane/halfspace separation of a point outside
  `conv V` from `conv V`

## Source correspondence

- `journalR.tex` lines 172–186 (`poly_subset`, `poly_subsetP`, `poly_subsetPn`, `poly_equiv`,
  `poly_equivP`)
- `journalR.tex` lines 222–227 (`proj0`, `Theorem proj0P`)
- `journalR.tex` lines 229–233 (`map_poly`, `Lemma in_map_polyP`)
- `journalR.tex` lines 235–236, 754 (`conv`, `Lemma in_convP`, `[segm x & y]`,
  `Lemma compact_conv`)
- `journalR.tex` lines 239–241 (`Theorem separation`)

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_15021

open Matrix

/-! ### Fourier–Motzkin Projection `proj0` -/

section Projection

private lemma dotProduct_fin_succ {R : Type*} [Semiring R] {n : ℕ} (a y : Fin (n + 1) → R) :
    a ⬝ᵥ y = a 0 * y 0 + Fin.tail a ⬝ᵥ Fin.tail y := by
  simp [dotProduct, Fin.sum_univ_succ, Fin.tail]

/-- Fourier–Motzkin elimination step on a finite inequality base `B : Finset (LRel R (n + 1))`,
eliminating coordinate `0 : Fin (n + 1)` by keeping zero-coefficient constraints and forming
nonnegative pairwise combinations of positive- and negative-coefficient constraints. -/
def proj0Base {R : Type*} [Field R] [LinearOrder R] {n : ℕ}
    (B : Finset (LRel R (n + 1))) : Finset (LRel R n) :=
  let Bzero := B.filter fun e ↦ e.1 0 = 0
  let Bpos := B.filter fun e ↦ 0 < e.1 0
  let Bneg := B.filter fun e ↦ e.1 0 < 0
  Bzero.image (fun e ↦ (Fin.tail e.1, e.2)) ∪
    (Bpos ×ˢ Bneg).image fun p ↦
      ((-p.2.1 0) • Fin.tail p.1.1 + p.1.1 0 • Fin.tail p.2.1,
        (-p.2.1 0) * p.1.2 + p.1.1 0 * p.2.2)

/-- Defining formula for `proj0Base`. -/
theorem proj0Base_def {R : Type*} [Field R] [LinearOrder R] {n : ℕ}
    (B : Finset (LRel R (n + 1))) :
    proj0Base B =
      (B.filter fun e ↦ e.1 0 = 0).image (fun e ↦ (Fin.tail e.1, e.2)) ∪
        ((B.filter fun e ↦ 0 < e.1 0) ×ˢ (B.filter fun e ↦ e.1 0 < 0)).image fun p ↦
          ((-p.2.1 0) • Fin.tail p.1.1 + p.1.1 0 • Fin.tail p.2.1,
            (-p.2.1 0) * p.1.2 + p.1.1 0 * p.2.2) := by
  rfl

/-- Projection `proj0 Q` of a polyhedron `Q : Polyhedron R (n + 1)` onto its last `n` coordinates,
constructed by Fourier–Motzkin elimination. -/
noncomputable def proj0 {R : Type*} [Field R] [LinearOrder R] {n : ℕ}
    (Q : Polyhedron R (n + 1)) : Polyhedron R n :=
  polyOfBase (proj0Base (exists_finset_polyOfBase Q).choose)

/-- Defining formula for `proj0`. -/
theorem proj0_def {R : Type*} [Field R] [LinearOrder R] {n : ℕ} (Q : Polyhedron R (n + 1)) :
    proj0 Q = polyOfBase (proj0Base (exists_finset_polyOfBase Q).choose) := by rfl

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Exactness of Fourier–Motzkin elimination on finite inequality bases: `x` satisfies
`proj0Base B` if and only if `x = Fin.tail y` for some `y ∈ polyOfBase B`. -/
theorem mem_polyOfBase_proj0Base_iff (B : Finset (LRel R (n + 1))) (x : Fin n → R) :
    x ∈ polyOfBase (proj0Base B) ↔ ∃ y ∈ polyOfBase B, Fin.tail y = x := by
  rw [mem_polyOfBase_iff]
  constructor
  · intro hx
    let Bpos := B.filter fun e ↦ 0 < e.1 0
    let Bneg := B.filter fun e ↦ e.1 0 < 0
    let lb : LRel R (n + 1) → R := fun e ↦ (e.2 - Fin.tail e.1 ⬝ᵥ x) / e.1 0
    let ub : LRel R (n + 1) → R := fun e ↦ (Fin.tail e.1 ⬝ᵥ x - e.2) / (-e.1 0)
    have hpair : ∀ epos ∈ Bpos, ∀ eneg ∈ Bneg, lb epos ≤ ub eneg := by
      intro epos hepos eneg heneg
      have hp : 0 < epos.1 0 := (Finset.mem_filter.mp hepos).2
      have hq : 0 < -eneg.1 0 := neg_pos.mpr (Finset.mem_filter.mp heneg).2
      have hmem : ((-eneg.1 0) • Fin.tail epos.1 + epos.1 0 • Fin.tail eneg.1,
          (-eneg.1 0) * epos.2 + epos.1 0 * eneg.2) ∈ proj0Base B := by
        rw [proj0Base_def, Finset.mem_union]
        exact Or.inr (Finset.mem_image.mpr ⟨(epos, eneg),
          Finset.mem_product.mpr ⟨hepos, heneg⟩, rfl⟩)
      have hineq := hx _ hmem
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hineq
      rw [div_le_div_iff₀ hp hq]
      linarith
    have hy₀ : ∃ y₀ : R, (∀ epos ∈ Bpos, lb epos ≤ y₀) ∧ (∀ eneg ∈ Bneg, y₀ ≤ ub eneg) := by
      by_cases hpos : Bpos.Nonempty
      · refine ⟨Bpos.sup' hpos lb, fun epos hepos ↦ Finset.le_sup' lb hepos, fun eneg heneg ↦ ?_⟩
        exact Finset.sup'_le hpos lb fun epos hepos ↦ hpair epos hepos eneg heneg
      · by_cases hneg : Bneg.Nonempty
        · refine ⟨Bneg.inf' hneg ub, fun epos hepos ↦ False.elim (hpos ⟨epos, hepos⟩),
            fun eneg heneg ↦ Finset.inf'_le ub heneg⟩
        · exact ⟨0, fun epos hepos ↦ False.elim (hpos ⟨epos, hepos⟩),
            fun eneg heneg ↦ False.elim (hneg ⟨eneg, heneg⟩)⟩
    obtain ⟨y₀, hlb, hub⟩ := hy₀
    refine ⟨Fin.cons y₀ x, mem_polyOfBase_iff.mpr fun e he ↦ ?_, by simp⟩
    rw [dotProduct_fin_succ, Fin.cons_zero, Fin.tail_cons]
    rcases lt_trichotomy (e.1 0) 0 with hlt | hzero | hgt
    · have heneg : e ∈ Bneg := Finset.mem_filter.mpr ⟨he, hlt⟩
      have hle := (le_div_iff₀ (neg_pos.mpr hlt)).mp (hub e heneg)
      linarith
    · have hezero : (Fin.tail e.1, e.2) ∈ proj0Base B := by
        rw [proj0Base_def, Finset.mem_union]
        exact Or.inl (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hzero⟩, rfl⟩)
      have hle : e.2 ≤ Fin.tail e.1 ⬝ᵥ x := hx _ hezero
      rw [hzero, zero_mul, zero_add]
      exact hle
    · have hepos : e ∈ Bpos := Finset.mem_filter.mpr ⟨he, hgt⟩
      have hle := (div_le_iff₀ hgt).mp (hlb e hepos)
      linarith
  · rintro ⟨y, hy, rfl⟩ f hf
    rw [mem_polyOfBase_iff] at hy
    rw [proj0Base_def, Finset.mem_union] at hf
    rcases hf with hf₀ | hfpm
    · rcases Finset.mem_image.mp hf₀ with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heB, he0⟩
      have hye := hy e heB
      rw [dotProduct_fin_succ, he0, zero_mul, zero_add] at hye
      exact hye
    · rcases Finset.mem_image.mp hfpm with ⟨⟨epos, eneg⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hepos, heneg⟩
      rcases Finset.mem_filter.mp hepos with ⟨heposB, hpos⟩
      rcases Finset.mem_filter.mp heneg with ⟨henegB, hneg⟩
      have hypos := hy epos heposB
      have hyneg := hy eneg henegB
      rw [dotProduct_fin_succ] at hypos hyneg
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hypos (neg_nonneg.mpr hneg.le)
      have h2 := mul_le_mul_of_nonneg_left hyneg hpos.le
      linarith

/-- Membership characterization for `proj0 Q` (`proj0P`). -/
@[simp, grind =]
theorem proj0P (Q : Polyhedron R (n + 1)) (x : Fin n → R) :
    x ∈ proj0 Q ↔ ∃ y ∈ Q, Fin.tail y = x := by
  rw [proj0_def, mem_polyOfBase_proj0Base_iff, ← (exists_finset_polyOfBase Q).choose_spec]

/-- Underlying point set of `proj0 Q` as the image under `Fin.tail`. -/
@[simp]
theorem coe_proj0 (Q : Polyhedron R (n + 1)) :
    (proj0 Q : Set (Fin n → R)) = Fin.tail '' (Q : Set (Fin (n + 1) → R)) := by
  ext x
  simp [proj0P Q, Set.mem_image]

/-- Monotonicity of `proj0` with respect to polyhedron inclusion. -/
theorem proj0_mono {Q₁ Q₂ : Polyhedron R (n + 1)} (h : Q₁ ≤ Q₂) :
    proj0 Q₁ ≤ proj0 Q₂ := by
  intro x hx
  rw [proj0P] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, h hy, rfl⟩

end Projection

/-! ### Computable Fourier–Motzkin Decision Procedures for `HPoly` -/

section HPolyDecidability

/-- Computable Fourier–Motzkin nonemptiness test for a finite inequality base `B`. -/
def polyOfBaseNonemptyBool {R : Type*} [Field R] [LinearOrder R] :
    {k : ℕ} → Finset (LRel R k) → Bool
  | 0, B => decide (∀ e ∈ B, e.2 ≤ 0)
  | _ + 1, B => polyOfBaseNonemptyBool (proj0Base B)

/-- Homogenized finite inequality system in `Fin (n + 1) → R` whose feasibility witnesses
`∃ x ∈ P.toSet, e.1 ⬝ᵥ x < e.2`. -/
def hpolyWitnessNegBase {R : Type*} [Ring R] [DecidableEq R] {n : ℕ}
    (P : HPoly R n) (e : LRel R n) : Finset (LRel R (n + 1)) :=
  insert (Pi.single 0 1, 1)
    (insert (Fin.cons e.2 (-e.1), 1)
      ((Finset.univ : Finset (Fin P.m)).image fun i ↦ (Fin.cons (-P.b i) (P.A i), 0)))

/-- Computable Boolean inclusion test on `HPoly R n` via Fourier–Motzkin elimination
(`poly_subset` in `journalR.tex` line 172). -/
def polySubsetBool {R : Type*} [Field R] [LinearOrder R] {n : ℕ} (P Q : HPoly R n) : Bool :=
  decide (∀ i : Fin Q.m, polyOfBaseNonemptyBool (hpolyWitnessNegBase P (Q.A i, Q.b i)) = false)

/-- Computable Boolean equivalence test on `HPoly R n` (`poly_equiv` in `journalR.tex` line 183).
-/
def polyEquivBool {R : Type*} [Field R] [LinearOrder R] {n : ℕ} (P Q : HPoly R n) : Bool :=
  polySubsetBool P Q && polySubsetBool Q P

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Exactness of `polyOfBaseNonemptyBool`. -/
theorem polyOfBaseNonemptyBool_iff :
    ∀ {k : ℕ} (B : Finset (LRel R k)),
      polyOfBaseNonemptyBool B = true ↔ (polyOfBase B : Set (Fin k → R)).Nonempty
  | 0, B => by
    simp only [polyOfBaseNonemptyBool, decide_eq_true_eq, Set.Nonempty, SetLike.mem_coe,
      mem_polyOfBase_iff]
    constructor
    · intro h
      refine ⟨0, fun e he ↦ ?_⟩
      simpa [dotProduct] using h e he
    · rintro ⟨x, hx⟩ e he
      have hx0 : x = 0 := Subsingleton.elim x 0
      simpa [hx0, dotProduct] using hx e he
  | k + 1, B => by
    rw [polyOfBaseNonemptyBool, polyOfBaseNonemptyBool_iff (proj0Base B)]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, _⟩ := (mem_polyOfBase_proj0Base_iff B x).mp hx
      exact ⟨y, hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨Fin.tail y, (mem_polyOfBase_proj0Base_iff B (Fin.tail y)).mpr ⟨y, hy, rfl⟩⟩

private lemma mem_hpolyWitnessNegBase_iff (P : HPoly R n) (e : LRel R n)
    (y : Fin (n + 1) → R) :
    y ∈ polyOfBase (hpolyWitnessNegBase P e) ↔
      1 ≤ y 0 ∧ 1 ≤ e.2 * y 0 - e.1 ⬝ᵥ Fin.tail y ∧
        ∀ i : Fin P.m, P.b i * y 0 ≤ P.A i ⬝ᵥ Fin.tail y := by
  rw [mem_polyOfBase_iff]
  simp only [hpolyWitnessNegBase, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · intro hy
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · have h0 := hy _ (Or.inl rfl)
      simpa [dotProduct_single] using h0
    · have h1 := hy _ (Or.inr (Or.inl rfl))
      dsimp only at h1
      rw [dotProduct_fin_succ, Fin.cons_zero, Fin.tail_cons, neg_dotProduct] at h1
      linarith
    · have hi := hy _ (Or.inr (Or.inr ⟨i, rfl⟩))
      dsimp only at hi
      rw [dotProduct_fin_succ, Fin.cons_zero, Fin.tail_cons] at hi
      linarith
  · rintro ⟨hy0, hy1, hyi⟩ f (rfl | rfl | ⟨i, rfl⟩)
    · simpa [dotProduct_single] using hy0
    · dsimp only
      rw [dotProduct_fin_succ, Fin.cons_zero, Fin.tail_cons, neg_dotProduct]
      linarith
    · dsimp only
      rw [dotProduct_fin_succ, Fin.cons_zero, Fin.tail_cons]
      have := hyi i
      linarith

/-- Feasibility of `hpolyWitnessNegBase P e` characterizes `∃ x ∈ P.toSet, e.1 ⬝ᵥ x < e.2`. -/
theorem nonempty_hpolyWitnessNegBase_iff (P : HPoly R n) (e : LRel R n) :
    (polyOfBase (hpolyWitnessNegBase P e) : Set (Fin (n + 1) → R)).Nonempty ↔
      ∃ x ∈ P.toSet, e.1 ⬝ᵥ x < e.2 := by
  constructor
  · rintro ⟨y, hy⟩
    rw [SetLike.mem_coe, mem_hpolyWitnessNegBase_iff] at hy
    obtain ⟨hy0, hy1, hyi⟩ := hy
    have ht : 0 < y 0 := lt_of_lt_of_le zero_lt_one hy0
    refine ⟨(y 0)⁻¹ • Fin.tail y, HPoly.mem_toSet_iff.mpr fun i ↦ ?_, ?_⟩
    · have hmul : P.A i ⬝ᵥ ((y 0)⁻¹ • Fin.tail y) = (y 0)⁻¹ * (P.A i ⬝ᵥ Fin.tail y) := by
        rw [dotProduct_smul, smul_eq_mul]
      have hrow : (P.A *ᵥ ((y 0)⁻¹ • Fin.tail y)) i = (y 0)⁻¹ * (P.A i ⬝ᵥ Fin.tail y) := by
        simp [Matrix.mulVec]
      rw [hrow]
      have hle := mul_le_mul_of_nonneg_left (hyi i) (inv_nonneg.mpr ht.le)
      rwa [mul_left_comm, inv_mul_cancel₀ ht.ne', mul_one] at hle
    · rw [dotProduct_smul, smul_eq_mul]
      have hlt : (y 0)⁻¹ * (e.1 ⬝ᵥ Fin.tail y) < (y 0)⁻¹ * (e.2 * y 0) :=
        mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr ht)
      rwa [mul_left_comm, inv_mul_cancel₀ ht.ne', mul_one] at hlt
  · rintro ⟨x, hx, hlt⟩
    let δ : R := e.2 - e.1 ⬝ᵥ x
    have hδ : 0 < δ := sub_pos.mpr hlt
    let t : R := max 1 δ⁻¹
    have ht1 : 1 ≤ t := le_max_left 1 δ⁻¹
    have htδ : δ⁻¹ ≤ t := le_max_right 1 δ⁻¹
    refine ⟨Fin.cons t (t • x), ?_⟩
    rw [SetLike.mem_coe, mem_hpolyWitnessNegBase_iff, Fin.cons_zero, Fin.tail_cons]
    refine ⟨ht1, ?_, fun i ↦ ?_⟩
    · rw [dotProduct_smul, smul_eq_mul]
      have hmul : 1 ≤ t * δ := by
        calc
          1 = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
          _ ≤ t * δ := mul_le_mul_of_nonneg_right htδ hδ.le
      dsimp [δ] at hmul
      linarith
    · rw [dotProduct_smul, smul_eq_mul]
      have hx' := HPoly.mem_toSet_iff.mp hx i
      have hmul := mul_le_mul_of_nonneg_left hx' (zero_le_one.trans ht1)
      simpa [Matrix.mulVec, mul_comm] using hmul

/-- Soundness and completeness of `polySubsetBool` (`poly_subsetP`). -/
theorem poly_subset_boolP (P Q : HPoly R n) : polySubsetBool P Q = true ↔ polySubset P Q := by
  rw [polySubsetBool, decide_eq_true_eq, poly_subsetP]
  simp only [Bool.eq_false_iff, ne_eq, polyOfBaseNonemptyBool_iff,
    nonempty_hpolyWitnessNegBase_iff, not_exists, not_and, not_lt]
  constructor
  · intro h x hx
    exact HPoly.mem_toSet_iff.mpr fun i ↦ by simpa [Matrix.mulVec] using h i x hx
  · intro h i x hx
    simpa [Matrix.mulVec] using HPoly.mem_toSet_iff.mp (h x hx) i

/-- Negated soundness and completeness of `polySubsetBool` (`poly_subsetPn`). -/
theorem poly_subset_boolPn (P Q : HPoly R n) :
    polySubsetBool P Q = false ↔ ∃ x, x ∈ P.toSet ∧ x ∉ Q.toSet := by
  rw [← Bool.not_eq_true, poly_subset_boolP, poly_subsetPn]

/-- Soundness and completeness of `polyEquivBool` (`poly_equivP`). -/
theorem poly_equiv_boolP (P Q : HPoly R n) : polyEquivBool P Q = true ↔ polyEquiv P Q := by
  rw [polyEquivBool, Bool.and_eq_true, poly_subset_boolP, poly_subset_boolP, polyEquiv_def]

/-- Computable decidability of H-polyhedron inclusion `polySubset P Q`. -/
instance instDecidablePolySubset (P Q : HPoly R n) : Decidable (polySubset P Q) :=
  decidable_of_bool (polySubsetBool P Q) (poly_subset_boolP P Q)

/-- Computable decidability of H-polyhedron equivalence `polyEquiv P Q`. -/
instance instDecidablePolyEquiv (P Q : HPoly R n) : Decidable (polyEquiv P Q) :=
  decidable_of_bool (polyEquivBool P Q) (poly_equiv_boolP P Q)

end HPolyDecidability

/-! ### Linear Images `mapPoly` -/

section MapPoly

private def comapCoord {R : Type*} [Field R] [LinearOrder R] {m n : ℕ} (f : Fin n → Fin m)
    (P : Polyhedron R n) : Polyhedron R m where
  carrier := {z | (fun j ↦ z (f j)) ∈ P}
  isPolyhedronSet' := by
    rw [isPolyhedronSet_iff]
    obtain ⟨H, hH⟩ := P.exists_hpoly
    let M : Matrix (Fin n) (Fin m) R := Matrix.of fun j i ↦ if i = f j then 1 else 0
    have hM (z : Fin m → R) : M *ᵥ z = fun j ↦ z (f j) := by
      ext j
      simp [M, Matrix.mulVec, dotProduct]
    refine ⟨⟨H.m, H.A * M, H.b⟩, ?_⟩
    ext z
    rw [HPoly.mem_toSet_iff]
    have hz : (fun j ↦ z (f j)) ∈ P ↔ (fun j ↦ z (f j)) ∈ H.toSet := by
      rw [← SetLike.mem_coe, hH]
    simp only [Set.mem_ofPred_eq, hz, HPoly.mem_toSet_iff, ← Matrix.mulVec_mulVec, hM]

private lemma mem_comapCoord_iff {R : Type*} [Field R] [LinearOrder R] {m n : ℕ}
    {f : Fin n → Fin m} {P : Polyhedron R n} {z : Fin m → R} :
    z ∈ comapCoord f P ↔ (fun j ↦ z (f j)) ∈ P := by
  rfl

private noncomputable def projFirst {R : Type*} [Field R] [LinearOrder R] :
    ∀ (m k : ℕ), Polyhedron R (m + k) → Polyhedron R k
  | 0, k, Q => comapCoord (Fin.cast (Nat.zero_add k)) Q
  | m + 1, k, Q => projFirst m k (proj0 (comapCoord (Fin.cast (Nat.succ_add m k)) Q))

private lemma cons_addCases_comp_cast {R : Type*} {m k : ℕ} (x₀ : R) (x' : Fin m → R)
    (y : Fin k → R) :
    (fun i : Fin ((m + 1) + k) ↦
      (Fin.cons x₀ (Fin.addCases x' y : Fin (m + k) → R) : Fin ((m + k) + 1) → R)
        (Fin.cast (Nat.succ_add m k) i)) =
      (Fin.addCases (Fin.cons x₀ x' : Fin (m + 1) → R) y : Fin ((m + 1) + k) → R) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have hc : Fin.cast (Nat.succ_add m k) (Fin.castAdd k (0 : Fin (m + 1))) = 0 := rfl
      simp [hc]
    · have hc : Fin.cast (Nat.succ_add m k) (Fin.castAdd k j'.succ) =
          (Fin.castAdd k j').succ := by
        ext; rfl
      simp [hc]
  · have hc : Fin.cast (Nat.succ_add m k) (Fin.natAdd (m + 1) r) = (Fin.natAdd m r).succ := by
      ext
      simp [Nat.succ_add]
    simp [hc]

/-- Image `mapPoly A P` of a polyhedron `P : Polyhedron R n` under the linear map `A *ᵥ ·`,
constructed by embedding `P` into `Polyhedron R (n + k)`, intersecting with the graph hyperplanes
`y = A *ᵥ x`, and projecting out the first `n` coordinates via `proj0`. -/
noncomputable def mapPoly {R : Type*} [Field R] [LinearOrder R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (P : Polyhedron R n) : Polyhedron R k :=
  projFirst n k (comapCoord (Fin.castAdd k) P ⊓
    (Finset.univ : Finset (Fin k)).inf fun r ↦ hp (Fin.addCases (-A r) (Pi.single r 1), 0))

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma mem_projFirst_iff : ∀ (m k : ℕ) (Q : Polyhedron R (m + k)) (y : Fin k → R),
    y ∈ projFirst m k Q ↔ ∃ x : Fin m → R, Fin.addCases x y ∈ Q
  | 0, k, Q, y => by
    rw [projFirst, mem_comapCoord_iff]
    constructor
    · intro hy
      refine ⟨Fin.elim0, ?_⟩
      convert hy using 1
      ext i
      have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add k) i) := by ext; simp
      conv_lhs => rw [hi]
      rw [Fin.addCases_right]
    · rintro ⟨x, hx⟩
      convert hx using 1
      ext i
      have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add k) i) := by ext; simp
      conv_rhs => rw [hi]
      rw [Fin.addCases_right]
  | m + 1, k, Q, y => by
    rw [projFirst, mem_projFirst_iff m k]
    simp only [proj0P, mem_comapCoord_iff]
    constructor
    · rintro ⟨x', z, hz, htail⟩
      refine ⟨Fin.cons (z 0) x', ?_⟩
      have hcons : z = Fin.cons (z 0) (Fin.addCases x' y) := by
        rw [← htail, Fin.cons_self_tail]
      rw [hcons, cons_addCases_comp_cast] at hz
      exact hz
    · rintro ⟨x, hx⟩
      refine ⟨Fin.tail x, Fin.cons (x 0) (Fin.addCases (Fin.tail x) y), ?_, by simp⟩
      rw [cons_addCases_comp_cast, Fin.cons_self_tail]
      exact hx

/-- Membership characterization for the linear image `mapPoly A P` (`in_map_polyP`). -/
@[simp, grind =]
theorem in_map_polyP {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) (P : Polyhedron R n)
    (y : Fin k → R) :
    y ∈ mapPoly A P ↔ ∃ x ∈ P, y = A *ᵥ x := by
  rw [mapPoly, mem_projFirst_iff]
  refine exists_congr fun x ↦ ?_
  rw [mem_inf_polyhedron, mem_comapCoord_iff, mem_finset_inf_polyhedron]
  have hleft : (fun j ↦ Fin.addCases x y (Fin.castAdd k j)) = x := by
    ext j; exact Fin.addCases_left j
  rw [hleft]
  refine and_congr_right' ⟨fun h ↦ ?_, fun hy r _ ↦ ?_⟩
  · ext r
    have hr := (in_hp _ _).mp (h r (Finset.mem_univ r))
    simp only [dotProduct, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hr
    have hsingle : ∑ i : Fin k, (Pi.single r (1 : R) : Fin k → R) i * y i = y r := by
      simp [Pi.single_apply]
    rw [hsingle] at hr
    have hmul : ∑ i : Fin n, A r i * x i = (A *ᵥ x) r := rfl
    linarith
  · rw [in_hp]
    simp only [dotProduct, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hsingle : ∑ i : Fin k, (Pi.single r (1 : R) : Fin k → R) i * y i = y r := by
      simp [Pi.single_apply]
    rw [hsingle, hy]
    have hmul : ∑ i : Fin n, A r i * x i = (A *ᵥ x) r := rfl
    linarith

/-- Underlying point set of `mapPoly A P` as the image under `A *ᵥ ·`. -/
@[simp]
theorem coe_mapPoly {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) (P : Polyhedron R n) :
    (mapPoly A P : Set (Fin k → R)) = (A *ᵥ ·) '' (P : Set (Fin n → R)) := by
  ext y
  simp only [SetLike.mem_coe, in_map_polyP A P, Set.mem_image, eq_comm]

/-- Monotonicity of `mapPoly A` with respect to polyhedron inclusion. -/
theorem mapPoly_mono {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) {P₁ P₂ : Polyhedron R n}
    (h : P₁ ≤ P₂) :
    mapPoly A P₁ ≤ mapPoly A P₂ := by
  intro y hy
  rw [in_map_polyP] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, h hx, rfl⟩

/-- Linear images preserve boundedness of polyhedra. -/
theorem IsBoundedPoly.mapPoly {k n : ℕ} (A : Matrix (Fin k) (Fin n) R) {P : Polyhedron R n}
    (hP : IsBoundedPoly P) :
    IsBoundedPoly (mapPoly A P) := by
  obtain ⟨M, hM⟩ := isBoundedPoly_iff.mp hP
  rw [isBoundedPoly_iff]
  refine ⟨∑ s : Fin k, ∑ j : Fin n, |A s j| * max M 0, fun y hy r ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := (in_map_polyP A P y).mp hy
  calc
    |(A *ᵥ x) r| = |∑ j : Fin n, A r j * x j| := rfl
    _ ≤ ∑ j : Fin n, |A r j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |A r j| * |x j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin n, |A r j| * max M 0 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ((hM x hx j).trans (le_max_left M 0)) (abs_nonneg _)
    _ ≤ ∑ s : Fin k, ∑ j : Fin n, |A s j| * max M 0 :=
        Finset.single_le_sum (fun s _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (abs_nonneg _) (le_max_right M 0)) (Finset.mem_univ r)

end MapPoly

/-! ### Standard Simplex, Finite Convex Hull `conv`, and Segments `segm` -/

section ConvexHullAndSegment

/-- The standard `(p - 1)`-dimensional simplex polyhedron
`{μ : Fin p → R | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1}` in `Fin p → R`. -/
def simplexPoly (R : Type*) [Field R] [LinearOrder R] (p : ℕ) : Polyhedron R p :=
  ((Finset.univ : Finset (Fin p)).inf fun i ↦ hs (Pi.single i 1, 0)) ⊓ hp (fun _ ↦ 1, 1)

/-- Defining formula for `simplexPoly`. -/
theorem simplexPoly_def (R : Type*) [Field R] [LinearOrder R] (p : ℕ) :
    simplexPoly R p =
      ((Finset.univ : Finset (Fin p)).inf fun i ↦ hs (Pi.single i 1, 0)) ⊓ hp (fun _ ↦ 1, 1) := by
  rfl

variable {R : Type*} [Field R] [LinearOrder R] {n : ℕ}

/-- Convex hull polyhedron `conv V` of a finite point set `V : Finset (Fin n → R)`, constructed as
the linear image of `simplexPoly R V.card` under the matrix whose columns enumerate `V`. -/
noncomputable def conv (V : Finset (Fin n → R)) : Polyhedron R n :=
  mapPoly (Matrix.of fun r (j : Fin V.card) ↦ (V.equivFin.symm j).1 r) (simplexPoly R V.card)

/-- Defining formula for `conv`. -/
theorem conv_def (V : Finset (Fin n → R)) :
    conv V = mapPoly (Matrix.of fun r (j : Fin V.card) ↦ (V.equivFin.symm j).1 r)
      (simplexPoly R V.card) := by
  rfl

/-- Line segment polyhedron `[segm x & y]` defined as `conv {x, y}`. -/
noncomputable def segm (x y : Fin n → R) : Polyhedron R n :=
  conv {x, y}

/-- Defining formula for `segm`. -/
theorem segm_def (x y : Fin n → R) : segm x y = conv {x, y} := by
  rfl

variable [IsStrictOrderedRing R]

/-- Membership characterization for `simplexPoly R p`. -/
@[simp, grind =]
theorem mem_simplexPoly_iff {p : ℕ} {μ : Fin p → R} :
    μ ∈ simplexPoly R p ↔ (∀ i : Fin p, 0 ≤ μ i) ∧ ∑ i : Fin p, μ i = 1 := by
  rw [simplexPoly_def, mem_inf_polyhedron, mem_finset_inf_polyhedron, in_hp]
  refine and_congr ?_ ?_
  · refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
    · simpa [in_hs] using h i (Finset.mem_univ i)
    · simpa [in_hs] using h i
  · simp [dotProduct]

/-- Underlying point set of `simplexPoly R p`. -/
@[simp]
theorem coe_simplexPoly (p : ℕ) :
    (simplexPoly R p : Set (Fin p → R)) = {μ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1} := by
  ext μ
  exact mem_simplexPoly_iff

/-- The standard simplex polyhedron is bounded. -/
theorem isBoundedPoly_simplexPoly (p : ℕ) : IsBoundedPoly (simplexPoly R p) := by
  rw [isBoundedPoly_iff]
  refine ⟨1, fun μ hμ i ↦ ?_⟩
  obtain ⟨hnonneg, hsum⟩ := mem_simplexPoly_iff.mp hμ
  rw [abs_of_nonneg (hnonneg i), ← hsum]
  exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)

/-- Barycentric convex-combination characterization of membership in `conv V` (`in_convP`). -/
theorem in_convP (V : Finset (Fin n → R)) (x : Fin n → R) :
    x ∈ conv V ↔ ∃ w : (Fin n → R) → R,
      (∀ v ∈ V, 0 ≤ w v) ∧ (∑ v ∈ V, w v = 1) ∧ x = ∑ v ∈ V, w v • v := by
  rw [conv_def, in_map_polyP]
  let eqv : Fin V.card ≃ {v // v ∈ V} := V.equivFin.symm
  have hmul (μ : Fin V.card → R) :
      Matrix.of (fun r (j : Fin V.card) ↦ (eqv j).1 r) *ᵥ μ =
        ∑ j : Fin V.card, μ j • (eqv j).1 := by
    ext r
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨hnonneg, hsum⟩ := mem_simplexPoly_iff.mp hμ
    let w : (Fin n → R) → R := fun v ↦ if hv : v ∈ V then μ (eqv.symm ⟨v, hv⟩) else 0
    refine ⟨w, fun v hv ↦ by simp only [w, hv, ↓reduceDIte]; exact hnonneg _, ?_, ?_⟩
    · rw [← V.sum_attach, ← hsum]
      refine Fintype.sum_equiv eqv.symm _ _ fun ⟨v, hv⟩ ↦ ?_
      simp [w, hv]
    · rw [hmul, ← V.sum_attach]
      symm
      refine Fintype.sum_equiv eqv.symm _ _ fun ⟨v, hv⟩ ↦ ?_
      simp [w, hv]
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    let μ : Fin V.card → R := fun j ↦ w (eqv j).1
    refine ⟨μ, mem_simplexPoly_iff.mpr ⟨fun j ↦ hw₀ (eqv j).1 (eqv j).2, ?_⟩, ?_⟩
    · rw [← hw₁, ← V.sum_attach]
      exact Fintype.sum_equiv eqv _ _ fun j ↦ rfl
    · rw [hmul, ← V.sum_attach]
      symm
      exact Fintype.sum_equiv eqv _ _ fun j ↦ rfl

/-- Underlying point set of `conv V` coincides with `convexHull R (V : Set (Fin n → R))`. -/
@[simp]
theorem coe_conv (V : Finset (Fin n → R)) :
    (conv V : Set (Fin n → R)) = convexHull R (V : Set (Fin n → R)) := by
  ext x
  rw [SetLike.mem_coe, in_convP, Finset.mem_convexHull']
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- Membership in `conv V` coincides with membership in `convexHull R (V : Set (Fin n → R))`. -/
@[simp]
theorem mem_conv_iff_mem_convexHull {V : Finset (Fin n → R)} {x : Fin n → R} :
    x ∈ conv V ↔ x ∈ convexHull R (V : Set (Fin n → R)) := by
  rw [← SetLike.mem_coe, coe_conv]

/-- Every finite set `V` is contained in `conv V`. -/
theorem subset_conv (V : Finset (Fin n → R)) :
    (V : Set (Fin n → R)) ⊆ (conv V : Set (Fin n → R)) := by
  rw [coe_conv]
  exact subset_convexHull R (V : Set (Fin n → R))

/-- Any element of `V` belongs to `conv V`. -/
theorem mem_conv_of_mem {V : Finset (Fin n → R)} {v : Fin n → R} (hv : v ∈ V) :
    v ∈ conv V :=
  subset_conv V hv

/-- Universal property of `conv V` as the least polyhedron containing `V`. -/
theorem conv_le_iff {V : Finset (Fin n → R)} {P : Polyhedron R n} :
    conv V ≤ P ↔ ∀ v ∈ V, v ∈ P := by
  rw [← SetLike.coe_subset_coe, coe_conv, P.convex.convexHull_subset_iff]
  simp [Set.subset_def]

/-- Convex hull of the empty finite set is the empty polyhedron `⊥`. -/
@[simp]
theorem conv_empty : conv (∅ : Finset (Fin n → R)) = ⊥ := by
  apply SetLike.coe_injective
  simp

/-- Convex hull of a singleton `{x}` is the point polyhedron `pt x`. -/
@[simp]
theorem conv_singleton (x : Fin n → R) : conv {x} = pt x := by
  apply SetLike.coe_injective
  simp

/-- Every finite convex hull `conv V` is a bounded polyhedron (`compact_conv`). -/
theorem compact_conv (V : Finset (Fin n → R)) : IsBoundedPoly (conv V) :=
  (isBoundedPoly_simplexPoly V.card).mapPoly _

/-- Underlying point set of `segm x y` coincides with `segment R x y`. -/
@[simp]
theorem coe_segm (x y : Fin n → R) :
    (segm x y : Set (Fin n → R)) = segment R x y := by
  rw [segm_def, coe_conv, Finset.coe_insert, Finset.coe_singleton, convexHull_pair]

/-- Membership in `segm x y` coincides with membership in `segment R x y`. -/
@[simp]
theorem mem_segm_iff {x y z : Fin n → R} :
    z ∈ segm x y ↔ z ∈ segment R x y := by
  rw [← SetLike.mem_coe, coe_segm]

/-- Left endpoint belongs to `segm x y`. -/
theorem left_mem_segm (x y : Fin n → R) : x ∈ segm x y := by
  rw [mem_segm_iff]
  exact left_mem_segment R x y

/-- Right endpoint belongs to `segm x y`. -/
theorem right_mem_segm (x y : Fin n → R) : y ∈ segm x y := by
  rw [mem_segm_iff]
  exact right_mem_segment R x y

/-- Symmetry of the segment polyhedron `segm x y = segm y x`. -/
theorem segm_comm (x y : Fin n → R) : segm x y = segm y x := by
  apply SetLike.coe_injective
  rw [coe_segm, coe_segm, segment_symm]

/-- Degenerate segment `segm x x` equals the singleton point polyhedron `pt x`. -/
@[simp]
theorem segm_self (x : Fin n → R) : segm x x = pt x := by
  apply SetLike.coe_injective
  rw [coe_segm, segment_same, coe_pt]

/-- Every segment polyhedron `segm x y` is bounded. -/
theorem compact_segm (x y : Fin n → R) : IsBoundedPoly (segm x y) :=
  compact_conv {x, y}

/-- A segment `segm x y` is contained in a polyhedron `P` if and only if both endpoints belong to
`P`. -/
theorem segm_le_iff {x y : Fin n → R} {P : Polyhedron R n} :
    segm x y ≤ P ↔ x ∈ P ∧ y ∈ P := by
  rw [segm_def, conv_le_iff]
  simp

end ConvexHullAndSegment

/-! ### Separation Theorem -/

section Separation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- **Hyperplane separation for finite convex hulls** (`separation`): if `x ∉ conv V`, there
exists an affine halfspace `hs e` containing `conv V` such that `x ∉ hs e`. -/
theorem separation (V : Finset (Fin n → R)) (x : Fin n → R) (hx : x ∉ conv V) :
    ∃ e : LRel R n, x ∉ hs e ∧ conv V ≤ hs e := by
  let eqv : Fin V.card ≃ {v // v ∈ V} := V.equivFin.symm
  let RowIdx := Fin V.card ⊕ Bool ⊕ (Bool × Fin n)
  let D : Matrix RowIdx (Fin V.card) R := Matrix.of fun row j ↦
    match row with
    | .inl i => if i = j then -1 else 0
    | .inr (.inl true) => 1
    | .inr (.inl false) => -1
    | .inr (.inr (true, k)) => (eqv j).1 k
    | .inr (.inr (false, k)) => -(eqv j).1 k
  let d : RowIdx → R := fun row ↦
    match row with
    | .inl _ => 0
    | .inr (.inl true) => 1
    | .inr (.inl false) => -1
    | .inr (.inr (true, k)) => x k
    | .inr (.inr (false, k)) => -x k
  have hno : ¬ ∃ μ : Fin V.card → R, D *ᵥ μ ≤ d := by
    rintro ⟨μ, hμ⟩
    apply hx
    rw [conv_def, in_map_polyP]
    refine ⟨μ, mem_simplexPoly_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · have hi := hμ (.inl i)
      simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
      linarith
    · have h1 := hμ (.inr (.inl true))
      have h2 := hμ (.inr (.inl false))
      simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, neg_mul,
        Finset.sum_neg_distrib] at h1 h2
      linarith
    · ext k
      have h1 := hμ (.inr (.inr (true, k)))
      have h2 := hμ (.inr (.inr (false, k)))
      simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib] at h1 h2
      have hxk : ∑ j : Fin V.card, (eqv j).1 k * μ j = x k := by linarith
      simpa [Matrix.mulVec, dotProduct] using hxk.symm
  have hdual : ∃ w : RowIdx → R, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0 := by
    by_contra hnot
    exact hno ((D.exists_mulVec_le_iff_not_exists_dual d).mpr hnot)
  obtain ⟨w, hw, hDw, hwd⟩ := hdual
  let t : R := w (.inr (.inl true)) - w (.inr (.inl false))
  let c : Fin n → R := fun k ↦ w (.inr (.inr (true, k))) - w (.inr (.inr (false, k)))
  refine ⟨(c, -t), ?_, conv_le_iff.mpr fun v hv ↦ ?_⟩
  · rw [in_hs, not_le]
    dsimp only
    have hwd' : w ⬝ᵥ d = t + c ⬝ᵥ x := by
      simp only [dotProduct, RowIdx, Fintype.sum_sum_type, Fintype.sum_bool,
        Fintype.sum_prod_type, d, mul_zero, Finset.sum_const_zero, zero_add, mul_one, mul_neg,
        t, c]
      have hsub : (∑ k : Fin n, w (.inr (.inr (true, k))) * x k) +
          ∑ k : Fin n, -(w (.inr (.inr (false, k))) * x k) =
          ∑ k : Fin n, (w (.inr (.inr (true, k))) - w (.inr (.inr (false, k)))) * x k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    linarith
  · rw [in_hs]
    dsimp only
    let j : Fin V.card := eqv.symm ⟨v, hv⟩
    have hjv : (eqv j).1 = v := by simp [j]
    have hDj : (Dᵀ *ᵥ w) j = 0 := by simpa using congrFun hDw j
    have hDj' : (Dᵀ *ᵥ w) j = -w (.inl j) + t + c ⬝ᵥ v := by
      simp only [Matrix.mulVec, dotProduct, transpose_apply, RowIdx, Fintype.sum_sum_type,
        Fintype.sum_bool, Fintype.sum_prod_type, D, Matrix.of_apply, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib,
        hjv, t, c]
      have hsub : (∑ k : Fin n, v k * w (.inr (.inr (true, k)))) -
          ∑ k : Fin n, v k * w (.inr (.inr (false, k))) =
          ∑ k : Fin n, (w (.inr (.inr (true, k))) - w (.inr (.inr (false, k)))) * v k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have hwj : 0 ≤ w (.inl j) := hw (.inl j)
    linarith

end Separation

end Papers.arxiv_2104_15021
