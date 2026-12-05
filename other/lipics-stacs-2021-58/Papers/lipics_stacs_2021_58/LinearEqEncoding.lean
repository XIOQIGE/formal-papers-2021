module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Schweitzer and Constantin Seebach,
   "Resolution with Symmetry Rule Applied to Linear Equations", lipics-stacs-2021-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2021.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2021_58.Resolution
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# CNF Encoding, Sum Resolution, and Translation Symmetries for Linear Equations

This module formalizes Sections 2.5, 4.1, and the symmetry lemmas of Section 4.2 of Pascal
Schweitzer and Constantin Seebach, *Resolution with Symmetry Rule Applied to Linear Equations*
(STACS 2021, `doi:10.4230/LIPIcs.STACS.2021.58`).

## Main definitions

* `Papers.lipics_stacs_2021_58.vecSupport`, `rowSum`, `vecSum`, `restrictTo`, `vanishingSet`:
  vector support, row sum `ΣA`, restriction `r|_v`, and vanishing index set `ϑ(x, y)`.
* `Papers.lipics_stacs_2021_58.LinVar`, `unsatVectors`, `rowClause`, `rowFormula`,
  `sysFormula`, `subSysFormula`, `valFormula`, `forbidFormula`: CNF encoding `F(A, b) ∧ V` of
  linear equations over `𝔽_p` and the contradiction block `Ω(θ)`.
* `Papers.lipics_stacs_2021_58.shiftRenaming`: variable translation symmetry `Δ_d`.

## Main results

* `Papers.lipics_stacs_2021_58.lemma_16`: inconsistent linear systems admit a dual certificate
  `v A = 0`, `v · b = 1` (Lemma 16).
* `Papers.lipics_stacs_2021_58.lemma_17`: `∃ x, A x = b ↔ F(A, b) ∧ V` is satisfiable
  (Lemma 17).
* `Papers.lipics_stacs_2021_58.lemma_19`: `Ω(θ) ∧ V ⊢_{(p^{|θ|+1} - p) / (p - 1)} ⊥`
  (Lemma 19).
* `Papers.lipics_stacs_2021_58.theorem_20` and `theorem_20_subset`: sum resolution in
  `2(p^{|θ|} - 1)` steps (Theorem 20).
* `Papers.lipics_stacs_2021_58.lemma_21`, `corollary_22`, `lemma_23`: translation symmetries
  of linear-equation CNFs (Lemma 21, Corollary 22, Lemma 23).
-/

public section

namespace Papers.lipics_stacs_2021_58

open Cslib.Logic.PL Matrix

/-! ### Linear algebra preliminaries and Lemma 16 (Section 2.5) -/

/-- Support `supp(r) = {i | r i ≠ 0}` of a vector `r : Fin n → K`. -/
def vecSupport {n : ℕ} {K : Type*} [Zero K] [DecidableEq K] (r : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter (fun i => r i ≠ 0)

/-- Membership in `vecSupport r`. -/
@[simp]
theorem mem_vecSupport {n : ℕ} {K : Type*} [Zero K] [DecidableEq K] (r : Fin n → K)
    (i : Fin n) : i ∈ vecSupport r ↔ r i ≠ 0 := by
  simp [vecSupport]

/-- Support of the zero vector is empty. -/
@[simp]
theorem vecSupport_zero {n : ℕ} {K : Type*} [Zero K] [DecidableEq K] :
    vecSupport (0 : Fin n → K) = ∅ := by
  ext i
  simp

/-- Scaling by a nonzero scalar preserves vector support over a field. -/
theorem vecSupport_smul {n : ℕ} {K : Type*} [Field K] [DecidableEq K] {k : K} (hk : k ≠ 0)
    (r : Fin n → K) : vecSupport (k • r) = vecSupport r := by
  ext i
  simp [hk]

/-- Row sum `ΣA = ∑_i A_{i, *}` of a matrix `A`. -/
def rowSum {m n : ℕ} {K : Type*} [AddCommMonoid K] (A : Matrix (Fin m) (Fin n) K) : Fin n → K :=
  fun j => ∑ i : Fin m, A i j

/-- Sum of entries `Σb = ∑_i b_i` of a vector `b`. -/
def vecSum {m : ℕ} {K : Type*} [AddCommMonoid K] (b : Fin m → K) : K :=
  ∑ i : Fin m, b i

/-- `rowSum A = 1 ᵥ* A`. -/
theorem rowSum_eq_ones_vecMul {m n : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin m) (Fin n) K) : rowSum A = (fun _ : Fin m => (1 : K)) ᵥ* A := by
  ext j
  simp [rowSum, Matrix.vecMul, dotProduct]

/-- `vecSum b = 1 ⬝ᵥ b`. -/
theorem vecSum_eq_ones_dotProduct {m : ℕ} {K : Type*} [Semiring K] (b : Fin m → K) :
    vecSum b = (fun _ : Fin m => (1 : K)) ⬝ᵥ b := by
  simp [vecSum, dotProduct]

/-- Restriction `r|_v` of vector `r` to the support of `v`. -/
def restrictTo {n : ℕ} {K : Type*} [Zero K] [DecidableEq K] (r v : Fin n → K) : Fin n → K :=
  fun i => if v i ≠ 0 then r i else 0

/-- Support of `r|_v` is contained in `supp(v)`. -/
theorem vecSupport_restrictTo_subset {n : ℕ} {K : Type*} [Zero K] [DecidableEq K]
    (r v : Fin n → K) : vecSupport (restrictTo r v) ⊆ vecSupport v := by
  intro i hi
  rw [mem_vecSupport] at hi ⊢
  intro hv
  exact hi (by simp [restrictTo, hv])

/-- Dot product with `a` is unchanged by restricting the other vector to `supp(a)`. -/
theorem dotProduct_restrictTo {n : ℕ} {K : Type*} [Semiring K] [DecidableEq K]
    (a x : Fin n → K) : a ⬝ᵥ restrictTo x a = a ⬝ᵥ x := by
  simp only [dotProduct, restrictTo]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : a i = 0 <;> simp [ha]

/-- Vanishing index set `ϑ(x, y) = (supp(x) ∪ supp(y)) \ supp(x + y)` (Section 4.1). -/
def vanishingSet {n : ℕ} {K : Type*} [AddCommMonoid K] [DecidableEq K] (x y : Fin n → K) :
    Finset (Fin n) :=
  (vecSupport x ∪ vecSupport y) \ vecSupport (x + y)

/-- Membership in `vanishingSet x y`. -/
theorem mem_vanishingSet {n : ℕ} {K : Type*} [AddCommMonoid K] [DecidableEq K]
    (x y : Fin n → K) (i : Fin n) :
    i ∈ vanishingSet x y ↔ (x i ≠ 0 ∨ y i ≠ 0) ∧ x i + y i = 0 := by
  simp [vanishingSet]

/-- Every index in `ϑ(x, y)` lies in both `supp(x)` and `supp(y)`. -/
theorem vanishingSet_subset_inter {n : ℕ} {K : Type*} [AddCommGroup K] [DecidableEq K]
    (x y : Fin n → K) : vanishingSet x y ⊆ vecSupport x ∩ vecSupport y := by
  intro i hi
  rw [mem_vanishingSet] at hi
  rw [Finset.mem_inter, mem_vecSupport, mem_vecSupport]
  rcases hi with ⟨hx | hy, hsum⟩
  · refine ⟨hx, fun hy0 => hx ?_⟩
    simpa [hy0] using hsum
  · refine ⟨fun hx0 => hy ?_, hy⟩
    simpa [hx0] using hsum

/-- `supp(x + y) = (supp(x) ∪ supp(y)) \ ϑ(x, y)`. -/
theorem vecSupport_add_eq_sdiff_vanishingSet {n : ℕ} {K : Type*} [AddCommMonoid K]
    [DecidableEq K] (x y : Fin n → K) :
    vecSupport (x + y) = (vecSupport x ∪ vecSupport y) \ vanishingSet x y := by
  ext i
  simp only [vanishingSet, Finset.mem_sdiff, Finset.mem_union, mem_vecSupport, Pi.add_apply]
  constructor
  · intro hne
    refine ⟨?_, fun h => h.2 hne⟩
    by_contra hboth
    push Not at hboth
    exact hne (by simp [hboth.1, hboth.2])
  · rintro ⟨hxy, hnot⟩
    by_contra h0
    exact hnot ⟨hxy, not_not.2 h0⟩

/-- **Lemma 16** (over any field `K`): if `A x = b` has no solution, then there exists `v` with
`v ᵥ* A = 0` and `v ⬝ᵥ b = 1`. -/
theorem exists_dual_cert_of_not_exists_mulVec {m n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (hunsat : ¬ ∃ x : Fin n → K, A *ᵥ x = b) :
    ∃ v : Fin m → K, v ᵥ* A = 0 ∧ v ⬝ᵥ b = 1 := by
  let W : Submodule K (Fin m → K) := LinearMap.range A.mulVecLin
  have hbW : b ∉ W := by
    rintro ⟨x, hx⟩
    exact hunsat ⟨x, hx⟩
  let q : (Fin m → K) ⧸ W := Submodule.Quotient.mk b
  have hq : q ≠ 0 := by
    intro h0
    exact hbW ((Submodule.Quotient.mk_eq_zero W).1 h0)
  let S : Submodule K ((Fin m → K) ⧸ W) := Submodule.span K {q}
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  let π : ((Fin m → K) ⧸ W) →ₗ[K] S := S.projectionOnto T hT
  have hinj : Function.Injective (LinearMap.toSpanSingleton K ((Fin m → K) ⧸ W) q) := by
    intro c₁ c₂ h
    have hsub : (c₁ - c₂) • q = 0 := by
      simp only [LinearMap.toSpanSingleton_apply] at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 hsub with h0 | hq0
    · exact sub_eq_zero.1 h0
    · exact (hq hq0).elim
  let e : K ≃ₗ[K] S :=
    LinearEquiv.ofInjective (LinearMap.toSpanSingleton K ((Fin m → K) ⧸ W) q) hinj ≪≫ₗ
      LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton (R := K) q)
  let f : (Fin m → K) →ₗ[K] K := e.symm.toLinearMap.comp (π.comp W.mkQ)
  have hfW : ∀ y ∈ W, f y = 0 := by
    intro y hy
    have hq0 : W.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero W).2 hy
    simp [f, hq0]
  have hfb : f b = 1 := by
    have hqmem : q ∈ S := Submodule.subset_span (Set.mem_singleton q)
    have hπ : π q = ⟨q, hqmem⟩ := Submodule.projectionOnto_apply_left hT ⟨q, hqmem⟩
    have he1 : e 1 = ⟨q, hqmem⟩ := by
      apply Subtype.ext
      simp [e]
    have hsymm : e.symm ⟨q, hqmem⟩ = 1 := by
      rw [← he1, LinearEquiv.symm_apply_apply]
    simpa [f, q, hπ] using hsymm
  let v : Fin m → K := fun i => f (Pi.single i 1)
  have hfv : ∀ y : Fin m → K, v ⬝ᵥ y = f y := by
    intro y
    have hy : y = ∑ i : Fin m, y i • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, v]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨v, ?_, ?_⟩
  · ext j
    have hcol : (v ᵥ* A) j = v ⬝ᵥ (A *ᵥ Pi.single j 1) := by
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, hfv, Pi.zero_apply]
    exact hfW _ ⟨Pi.single j 1, rfl⟩
  · rw [hfv, hfb]

/-- **Lemma 16**: for `A ∈ 𝔽_p^{m × n}` and `b ∈ 𝔽_p^m`, if `A x = b` has no solution then
there exists `v ∈ 𝔽_p^m` with `v A = 0` and `v · b = 1`. -/
theorem lemma_16 {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p)
    (hunsat : ¬ ∃ x : Fin n → ZMod p, A *ᵥ x = b) :
    ∃ v : Fin m → ZMod p, v ᵥ* A = 0 ∧ v ⬝ᵥ b = 1 :=
  exists_dual_cert_of_not_exists_mulVec A b hunsat

/-! ### CNF encoding of linear equation systems (Section 2.5) -/

/-- Variable `ξ_{i, k}` for `i ∈ Fin n` and `k ∈ 𝔽_p` (Section 2.5). -/
abbrev LinVar (n p : ℕ) := Fin n × ZMod p

/-- Forbidden assignment vectors `P(a, b) = {x ∈ 𝔽_p^n | a · x ≠ b ∧ supp(x) ⊆ supp(a)}`. -/
def unsatVectors {n p : ℕ} [NeZero p] (a : Fin n → ZMod p) (b : ZMod p) :
    Finset (Fin n → ZMod p) :=
  Finset.univ.filter (fun x => a ⬝ᵥ x ≠ b ∧ vecSupport x ⊆ vecSupport a)

/-- Membership in `unsatVectors a b`. -/
theorem mem_unsatVectors {n p : ℕ} [NeZero p] (a : Fin n → ZMod p) (b : ZMod p)
    (x : Fin n → ZMod p) :
    x ∈ unsatVectors a b ↔ a ⬝ᵥ x ≠ b ∧ vecSupport x ⊆ vecSupport a := by
  simp [unsatVectors]

/-- Clause `C_a(x) = ⋁_{i ∈ supp(a)} ¬ξ_{i, x_i}` forbidding `x` on `supp(a)`. -/
def rowClause {n p : ℕ} (a x : Fin n → ZMod p) : SetClause (LinVar n p) :=
  (vecSupport a).image (fun i => (((i, x i), false) : Literal (LinVar n p)))

/-- Membership in `rowClause a x`. -/
theorem mem_rowClause {n p : ℕ} (a x : Fin n → ZMod p) (l : Literal (LinVar n p)) :
    l ∈ rowClause a x ↔ ∃ i ∈ vecSupport a, (((i, x i), false) : Literal (LinVar n p)) = l := by
  simp [rowClause]

/-- Cardinality of `rowClause a x` is bounded by `|supp(a)|`. -/
theorem card_rowClause_le {n p : ℕ} (a x : Fin n → ZMod p) :
    (rowClause a x).card ≤ (vecSupport a).card :=
  Finset.card_image_le

/-- CNF formula `F(a, b) = {C_a(x) | x ∈ P(a, b)}` for a single linear equation `a · x = b`. -/
def rowFormula {n p : ℕ} [NeZero p] (a : Fin n → ZMod p) (b : ZMod p) :
    ClauseSet (LinVar n p) :=
  (unsatVectors a b).image (rowClause a)

/-- Membership in `rowFormula a b`. -/
theorem mem_rowFormula {n p : ℕ} [NeZero p] (a : Fin n → ZMod p) (b : ZMod p)
    (c : SetClause (LinVar n p)) :
    c ∈ rowFormula a b ↔ ∃ x ∈ unsatVectors a b, rowClause a x = c := by
  simp [rowFormula]

/-- CNF formula `F(A, b) = ⋃_i F(A_{i, *}, b_i)` for a linear system `A x = b`. -/
def sysFormula {m n p : ℕ} [NeZero p] (A : Matrix (Fin m) (Fin n) (ZMod p))
    (b : Fin m → ZMod p) : ClauseSet (LinVar n p) :=
  Finset.univ.biUnion (fun i => rowFormula (A i) (b i))

/-- Subsystem CNF formula restricted to a row subset `I ⊆ Fin m`. -/
def subSysFormula {m n p : ℕ} [NeZero p] (A : Matrix (Fin m) (Fin n) (ZMod p))
    (b : Fin m → ZMod p) (I : Finset (Fin m)) : ClauseSet (LinVar n p) :=
  I.biUnion (fun i => rowFormula (A i) (b i))

/-- `subSysFormula A b Finset.univ = sysFormula A b`. -/
@[simp]
theorem subSysFormula_univ {m n p : ℕ} [NeZero p] (A : Matrix (Fin m) (Fin n) (ZMod p))
    (b : Fin m → ZMod p) : subSysFormula A b Finset.univ = sysFormula A b := by
  rfl

/-- Membership in `subSysFormula A b I`. -/
theorem mem_subSysFormula {m n p : ℕ} [NeZero p] (A : Matrix (Fin m) (Fin n) (ZMod p))
    (b : Fin m → ZMod p) (I : Finset (Fin m)) (c : SetClause (LinVar n p)) :
    c ∈ subSysFormula A b I ↔ ∃ i ∈ I, c ∈ rowFormula (A i) (b i) := by
  simp [subSysFormula]

/-- Monotonicity of `subSysFormula` in `I`. -/
theorem subSysFormula_mono {m n p : ℕ} [NeZero p] (A : Matrix (Fin m) (Fin n) (ZMod p))
    (b : Fin m → ZMod p) {I J : Finset (Fin m)} (h : I ⊆ J) :
    subSysFormula A b I ⊆ subSysFormula A b J :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- Value-assignment clauses `V = ⋀_{i ∈ Fin n} ⋁_{k ∈ 𝔽_p} ξ_{i, k}` (Section 2.5). -/
def valFormula (n p : ℕ) [NeZero p] : ClauseSet (LinVar n p) :=
  (Finset.univ : Finset (Fin n)).image fun i =>
    (Finset.univ : Finset (ZMod p)).image fun k => (((i, k), true) : Literal (LinVar n p))

/-- Membership in `valFormula n p`. -/
theorem mem_valFormula {n p : ℕ} [NeZero p] (c : SetClause (LinVar n p)) :
    c ∈ valFormula n p ↔ ∃ i : Fin n,
      (Finset.univ : Finset (ZMod p)).image (fun k => (((i, k), true) : Literal (LinVar n p))) =
        c := by
  simp [valFormula]

/-- `rowClause a` depends only on `x` restricted to `supp(a)`. -/
theorem rowClause_restrictTo {n p : ℕ} (a x : Fin n → ZMod p) :
    rowClause a (restrictTo x a) = rowClause a x := by
  ext l
  simp only [rowClause, Finset.mem_image, mem_vecSupport, restrictTo]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp [hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp [hi]⟩

/-- `rowClause a` is injective on vectors supported inside `supp(a)`. -/
theorem rowClause_injOn {n p : ℕ} (a : Fin n → ZMod p) :
    Set.InjOn (rowClause a) { x : Fin n → ZMod p | vecSupport x ⊆ vecSupport a } := by
  intro x hx y hy heq
  ext i
  by_cases hi : a i = 0
  · have hx0 : x i = 0 := by
      by_contra hne
      exact ((mem_vecSupport a i).1 (hx ((mem_vecSupport x i).2 hne))) hi
    have hy0 : y i = 0 := by
      by_contra hne
      exact ((mem_vecSupport a i).1 (hy ((mem_vecSupport y i).2 hne))) hi
    rw [hx0, hy0]
  · have hmem : (((i, x i), false) : Literal (LinVar n p)) ∈ rowClause a y := by
      rw [← heq]
      exact Finset.mem_image_of_mem _ ((mem_vecSupport a i).2 hi)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
    simp only [Prod.mk.injEq, and_true] at hj
    rw [← hj.2, hj.1]

/-- Scaling invariance of `rowFormula`: for `k ≠ 0`, `F(k a, k b) = F(a, b)` (Section 4.1). -/
theorem rowFormula_smul {n p : ℕ} [Fact p.Prime] {k : ZMod p} (hk : k ≠ 0)
    (a : Fin n → ZMod p) (b : ZMod p) :
    rowFormula (k • a) (k * b) = rowFormula a b := by
  have hsupp : vecSupport (k • a) = vecSupport a := vecSupport_smul hk a
  have hP : unsatVectors (k • a) (k * b) = unsatVectors a b := by
    ext x
    rw [mem_unsatVectors, mem_unsatVectors, hsupp]
    have hdot : (k • a) ⬝ᵥ x ≠ k * b ↔ a ⬝ᵥ x ≠ b := by
      rw [smul_dotProduct, smul_eq_mul, ne_eq, mul_eq_mul_left_iff]
      simp [hk]
    rw [hdot]
  have hC : rowClause (k • a) = rowClause a := by
    funext x
    simp only [rowClause, hsupp]
  rw [rowFormula, rowFormula, hP, hC]

/-- `F(0, 0) = ∅`. -/
@[simp]
theorem rowFormula_zero_zero {n p : ℕ} [NeZero p] :
    rowFormula (0 : Fin n → ZMod p) 0 = ∅ := by
  ext c
  simp [rowFormula, unsatVectors]

/-- For `b ≠ 0`, `F(0, b) = {∅}`. -/
theorem rowFormula_zero_ne {n p : ℕ} [NeZero p] {b : ZMod p} (hb : b ≠ 0) :
    rowFormula (0 : Fin n → ZMod p) b = {∅} := by
  ext c
  simp only [rowFormula, unsatVectors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, zero_dotProduct, vecSupport_zero, Finset.subset_empty, rowClause,
    Finset.image_empty, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, ⟨hb.symm, by simp⟩, rfl⟩

/-- **Lemma 17**: there exists `x ∈ 𝔽_p^n` with `A x = b` iff `F(A, b) ∧ V` is satisfiable. -/
theorem lemma_17 {m n p : ℕ} [NeZero p]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p) :
    (∃ x : Fin n → ZMod p, A *ᵥ x = b) ↔ ClauseSetSat (sysFormula A b ∪ valFormula n p) := by
  rw [clauseSetSat_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun v => decide (x v.1 = v.2), ?_⟩
    intro c hc
    rcases Finset.mem_union.1 hc with hF | hV
    · obtain ⟨j, -, hc'⟩ := Finset.mem_biUnion.1 hF
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hc'
      have hne : A j ⬝ᵥ x' ≠ b j := (Finset.mem_filter.1 hx').2.1
      have hax : A j ⬝ᵥ x = b j := congrFun hx j
      have hex : ∃ i ∈ vecSupport (A j), x i ≠ x' i := by
        by_contra hall
        push Not at hall
        apply hne
        rw [← hax]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hai : A j i = 0
        · simp [hai]
        · rw [hall i ((mem_vecSupport (A j) i).2 hai)]
      obtain ⟨i, hi, hxi⟩ := hex
      exact ⟨((i, x' i), false), Finset.mem_image_of_mem _ hi, by simp [hxi]⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hV
      exact ⟨((i, x i), true), Finset.mem_image_of_mem _ (Finset.mem_univ (x i)), by simp⟩
  · rintro ⟨α, hα⟩
    have hex : ∀ i : Fin n, ∃ k : ZMod p, α (i, k) = true := by
      intro i
      have hmem : (Finset.univ : Finset (ZMod p)).image
          (fun k => (((i, k), true) : Literal (LinVar n p))) ∈ sysFormula A b ∪ valFormula n p :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      obtain ⟨l, hl, hval⟩ := hα _ hmem
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
      exact ⟨k, hval⟩
    choose x hx using hex
    refine ⟨x, ?_⟩
    ext j
    by_contra hne
    have hrest : restrictTo x (A j) ∈ unsatVectors (A j) (b j) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, vecSupport_restrictTo_subset x (A j)⟩
      rw [dotProduct_restrictTo]
      exact hne
    have hcmem : rowClause (A j) x ∈ sysFormula A b ∪ valFormula n p := by
      rw [← rowClause_restrictTo (A j) x]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2
        ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hrest⟩)
    obtain ⟨l, hl, hval⟩ := hα _ hcmem
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
    exact Bool.false_ne_true (hval.symm.trans (hx i))

/-! ### Contradiction blocks `Ω(θ)`, Lemma 19, and Theorem 20 (Section 4.1) -/

/-- `Ω(θ) = { ⋁_{i ∈ θ} ¬ξ_{i, x_i} | x ∈ 𝔽_p^n, supp(x) ⊆ θ }` (Section 4.1). -/
def forbidFormula {n p : ℕ} [NeZero p] (θ : Finset (Fin n)) : ClauseSet (LinVar n p) :=
  (Finset.univ.filter (fun x : Fin n → ZMod p => vecSupport x ⊆ θ)).image fun x =>
    θ.image fun i => (((i, x i), false) : Literal (LinVar n p))

/-- Cardinality of `Ω(θ)` is `p ^ |θ|`. -/
theorem card_forbidFormula {n p : ℕ} [NeZero p] (θ : Finset (Fin n)) :
    (forbidFormula (p := p) θ).card = p ^ θ.card := by
  let e : (θ → ZMod p) ↪ SetClause (LinVar n p) :=
    { toFun := fun f => θ.attach.image fun i => (((i.1, f i), false) : Literal (LinVar n p))
      inj' := fun f g h => by
        dsimp only at h
        ext ⟨i, hi⟩
        have hmem : (((i, f ⟨i, hi⟩), false) : Literal (LinVar n p)) ∈
            θ.attach.image (fun j => (((j.1, g j), false) : Literal (LinVar n p))) := by
          rw [← h]
          exact Finset.mem_image_of_mem _ (Finset.mem_attach θ ⟨i, hi⟩)
        obtain ⟨⟨j, hj⟩, -, hjeq⟩ := Finset.mem_image.1 hmem
        simp only [Prod.mk.injEq, and_true] at hjeq
        rcases hjeq with ⟨rfl, hval⟩
        exact hval.symm }
  have himg : forbidFormula (p := p) θ = Finset.univ.map e := by
    ext c
    simp only [forbidFormula, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · rintro ⟨x, _, rfl⟩
      refine ⟨fun i => x i.1, ?_⟩
      ext l
      change l ∈ θ.attach.image (fun j => (((j.1, x j.1), false) : Literal (LinVar n p))) ↔
        l ∈ θ.image (fun i => (((i, x i), false) : Literal (LinVar n p)))
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, exists_prop]
    · rintro ⟨f, rfl⟩
      refine ⟨fun i => if hi : i ∈ θ then f ⟨i, hi⟩ else 0, ?_, ?_⟩
      · intro i hi
        rw [mem_vecSupport] at hi
        by_contra hnot
        exact hi (dite_eq_right hnot)
      · ext l
        change l ∈ θ.image (fun i =>
            (((i, if hi : i ∈ θ then f ⟨i, hi⟩ else 0), false) : Literal (LinVar n p))) ↔
          l ∈ θ.attach.image (fun j => (((j.1, f j), false) : Literal (LinVar n p)))
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, hi, by simp [hi]⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, hi, by simp [hi]⟩
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]

/-- Exact divisibility `(p - 1) ∣ (p ^ (k + 1) - p)` and step recurrence for Lemma 19. -/
private theorem lemma_19_arith {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    p ^ (k + 1) + (p ^ (k + 1) - p) / (p - 1) = (p ^ (k + 2) - p) / (p - 1) := by
  have hp1 : 0 < p - 1 := by omega
  have hdiv : ∀ r : ℕ, (p - 1) ∣ (p ^ (r + 1) - p) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have hge : p ≤ p ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) p
      have hstep : p ^ (r + 2) - p = (p - 1) * p ^ (r + 1) + (p ^ (r + 1) - p) := by
        have hmul : (p - 1) * p ^ (r + 1) + p ^ (r + 1) = p ^ (r + 2) := by
          have : (p - 1 + 1) * p ^ (r + 1) = p * p ^ (r + 1) := by
            rw [Nat.sub_add_cancel (by omega)]
          rw [add_mul, one_mul] at this
          simpa [pow_succ'] using this
        omega
      rw [hstep]
      exact dvd_add (dvd_mul_right _ _) ih
  have h1 := Nat.mul_div_cancel' (hdiv k)
  have h2 := Nat.mul_div_cancel' (hdiv (k + 1))
  have hge : p ≤ p ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) p
  have hstep : p ^ (k + 2) - p = (p - 1) * p ^ (k + 1) + (p ^ (k + 1) - p) := by
    have hmul : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 2) := by
      have : (p - 1 + 1) * p ^ (k + 1) = p * p ^ (k + 1) := by
        rw [Nat.sub_add_cancel (by omega)]
      rw [add_mul, one_mul] at this
      simpa [pow_succ'] using this
    omega
  apply Nat.eq_of_mul_eq_mul_left hp1
  rw [mul_add, h1, h2, hstep]

/-- **Lemma 19**: `Ω(θ) ∪ V ⊢_{(p^{|θ|+1} - p) / (p - 1)} ⊥`. -/
theorem lemma_19 {n p : ℕ} [Fact p.Prime] (θ : Finset (Fin n)) :
    ResDerivesIn (forbidFormula (p := p) θ ∪ valFormula n p)
      ((p ^ (θ.card + 1) - p) / (p - 1)) {∅} := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction θ using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, zero_add, pow_one, Nat.sub_self, Nat.zero_div]
    refine resDerivesIn_of_subset (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ ?_))
    exact Finset.mem_image.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, by simp⟩
  | @insert j θ' hj ih =>
    have hstep_each : ∀ c' ∈ forbidFormula (p := p) θ',
        ResDerivesIn (forbidFormula (p := p) (insert j θ') ∪ valFormula n p) p {c'} := by
      intro c' hc'
      obtain ⟨x, hxsupp, rfl⟩ := Finset.mem_image.1 hc'
      have hxsub : vecSupport x ⊆ θ' := (Finset.mem_filter.1 hxsupp).2
      let v : ZMod p → LinVar n p := fun k => (j, k)
      let R : ZMod p → SetClause (LinVar n p) :=
        fun _ => θ'.image fun i => (((i, x i), false) : Literal (LinVar n p))
      have hinj : Set.InjOn v ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)) :=
        fun _ _ _ _ h => (Prod.mk.inj h).2
      have hdisj : ∀ s ∈ (Finset.univ : Finset (ZMod p)), ∀ t ∈ (Finset.univ : Finset (ZMod p)),
          ∀ b : Bool, ((v t, b) : Literal (LinVar n p)) ∉ R s := by
        intro _ _ t _ b hmem
        obtain ⟨i, hi, hieq⟩ := Finset.mem_image.1 hmem
        have hij : i = j := congrArg Prod.fst (congrArg Prod.fst hieq)
        exact hj (hij ▸ hi)
      have hpos : (Finset.univ : Finset (ZMod p)).image (fun s => ((v s, true) : Literal _)) ∈
          forbidFormula (p := p) (insert j θ') ∪ valFormula n p :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hneg : ∀ k ∈ (Finset.univ : Finset (ZMod p)),
          insert ((v k, false) : Literal (LinVar n p)) (R k) ∈
            forbidFormula (p := p) (insert j θ') ∪ valFormula n p := by
        intro k _
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨Function.update x j k, ?_, ?_⟩)
        · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          intro i hi
          rw [mem_vecSupport] at hi
          by_cases hij : i = j
          · exact hij ▸ Finset.mem_insert_self j θ'
          · rw [Function.update_of_ne hij] at hi
            exact Finset.mem_insert_of_mem (hxsub ((mem_vecSupport x i).2 hi))
        · ext l
          simp only [Finset.mem_image, Finset.mem_insert, v, R]
          constructor
          · rintro ⟨i, rfl | hi', rfl⟩
            · exact Or.inl (by simp)
            · have hne : i ≠ j := fun h => hj (h ▸ hi')
              exact Or.inr ⟨i, hi', by simp [Function.update_of_ne hne]⟩
          · rintro (rfl | ⟨i, hi', rfl⟩)
            · exact ⟨j, Or.inl rfl, by simp⟩
            · have hne : i ≠ j := fun h => hj (h ▸ hi')
              exact ⟨i, Or.inr hi', by simp [Function.update_of_ne hne]⟩
      have hder := resDerivesIn_biUnion_elim (Finset.univ : Finset (ZMod p)) v R
        hinj hdisj hpos hneg
      have hcard : (Finset.univ : Finset (ZMod p)).card = p := by rw [Finset.card_univ, ZMod.card]
      have hbi : (Finset.univ : Finset (ZMod p)).biUnion R =
          θ'.image (fun i => (((i, x i), false) : Literal (LinVar n p))) := by
        ext l
        simp [R]
      rw [hcard, hbi] at hder
      exact hder
    have hall : ∀ (S : Finset (SetClause (LinVar n p))),
        S ⊆ forbidFormula (p := p) θ' →
        ResDerivesIn (forbidFormula (p := p) (insert j θ') ∪ valFormula n p) (S.card * p) S := by
      intro S hS
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.card_empty, zero_mul]
        exact resDerivesIn_of_subset (Finset.empty_subset _)
      | @insert c S hc ihS =>
        have h1 := hstep_each c (hS (Finset.mem_insert_self c S))
        have h2 := ihS ((Finset.subset_insert c S).trans hS)
        have hu := h1.union h2
        rw [Finset.union_idempotent, Finset.singleton_union] at hu
        rw [Finset.card_insert_of_notMem hc, add_mul, one_mul, add_comm]
        exact hu
    have hΩ : ResDerivesIn (forbidFormula (p := p) (insert j θ') ∪ valFormula n p)
        (p ^ (θ'.card + 1)) (forbidFormula (p := p) θ' ∪ valFormula n p) := by
      have h1 := hall (forbidFormula (p := p) θ') (Finset.Subset.refl _)
      rw [card_forbidFormula, ← pow_succ] at h1
      have h2 : ResDerivesIn (forbidFormula (p := p) (insert j θ') ∪ valFormula n p) 0
          (valFormula n p) :=
        resDerivesIn_of_subset Finset.subset_union_right
      have hu := h1.union h2
      rw [Finset.union_idempotent, add_zero] at hu
      exact hu
    have htot := hΩ.trans ih
    rw [Finset.card_insert_of_notMem hj, ← lemma_19_arith hp2 θ'.card]
    exact htot

/-- Bound `(p^{k+1} - p) / (p - 1) ≤ 2 * (p^k - 1)` for `p ≥ 2` (used in Theorem 20). -/
private theorem lemma_19_bound_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (p ^ (k + 1) - p) / (p - 1) ≤ 2 * (p ^ k - 1) := by
  have hp1 : 0 < p - 1 := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hp1]
  have h1 : p ^ (k + 1) - p = p * (p ^ k - 1) := by
    rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
  have h2 : p ≤ 2 * (p - 1) := by omega
  have h3 : p * (p ^ k - 1) ≤ 2 * (p - 1) * (p ^ k - 1) := Nat.mul_le_mul_right _ h2
  calc p ^ (k + 1) - p = p * (p ^ k - 1) := h1
    _ ≤ 2 * (p - 1) * (p ^ k - 1) := h3
    _ = (p - 1) * (2 * (p ^ k - 1)) := by ring
    _ ≤ (p - 1) * (2 * (p ^ k - 1)) + (p - 1 - 1) := Nat.le_add_right _ _

/-- **Theorem 20 (Sum Resolution, refined with used-clause count)**:
for `c ∈ F(a₁ + a₂, b₁ + b₂)` and `θ = ϑ(a₁, a₂)`, there is a subset `H₁ ⊆ F(a₁, b₁)` of size
`|H₁| ≤ p^{|θ|}` such that `H₁ ∪ F(a₂, b₂) ∪ V ⊢_{2(p^{|θ|} - 1)}^w {c}`. -/
theorem theorem_20_subset {n p : ℕ} [Fact p.Prime]
    (a₁ a₂ : Fin n → ZMod p) (b₁ b₂ : ZMod p)
    {c : SetClause (LinVar n p)} (hc : c ∈ rowFormula (a₁ + a₂) (b₁ + b₂)) :
    ∃ H₁ ⊆ rowFormula a₁ b₁, H₁.card ≤ p ^ (vanishingSet a₁ a₂).card ∧
      ResDerivesWeakIn (H₁ ∪ rowFormula a₂ b₂ ∪ valFormula n p)
        (2 * (p ^ (vanishingSet a₁ a₂).card - 1)) {c} := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set θ := vanishingSet a₁ a₂
  obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨-, hxne, hxsupp⟩ := Finset.mem_filter.1 hxP
  let R₁ : SetClause (LinVar n p) :=
    (vecSupport a₁ \ θ).image fun i => (((i, x i), false) : Literal (LinVar n p))
  let R₂ : SetClause (LinVar n p) :=
    (vecSupport a₂ \ θ).image fun i => (((i, x i), false) : Literal (LinVar n p))
  have hR12 : R₁ ∪ R₂ = rowClause (a₁ + a₂) x := by
    rw [rowClause, vecSupport_add_eq_sdiff_vanishingSet, Finset.union_sdiff_distrib,
      Finset.image_union]
  have hθsub := vanishingSet_subset_inter a₁ a₂
  have hθ1 : θ ⊆ vecSupport a₁ := hθsub.trans Finset.inter_subset_left
  have hθ2 : θ ⊆ vecSupport a₂ := hθsub.trans Finset.inter_subset_right
  have hchoice : ∀ y : Fin n → ZMod p, vecSupport y ⊆ θ →
      (a₁ ⬝ᵥ (x + y) ≠ b₁) ∨ (a₂ ⬝ᵥ (x + y) ≠ b₂) := by
    intro y hy
    by_contra hboth
    push Not at hboth
    apply hxne
    have hy0 : (a₁ + a₂) ⬝ᵥ y = 0 := by
      simp only [dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hyi : y i = 0
      · simp [hyi]
      · have hiθ : i ∈ θ := hy ((mem_vecSupport y i).2 hyi)
        have hzero : (a₁ + a₂) i = 0 := by
          by_contra hne
          exact (Finset.mem_sdiff.1 hiθ).2 ((mem_vecSupport (a₁ + a₂) i).2 hne)
        simp [hzero]
    calc (a₁ + a₂) ⬝ᵥ x = (a₁ + a₂) ⬝ᵥ x + (a₁ + a₂) ⬝ᵥ y := by rw [hy0, add_zero]
      _ = (a₁ + a₂) ⬝ᵥ (x + y) := by rw [dotProduct_add]
      _ = a₁ ⬝ᵥ (x + y) + a₂ ⬝ᵥ (x + y) := by rw [add_dotProduct]
      _ = b₁ + b₂ := by rw [hboth.1, hboth.2]
  let Y : Finset (Fin n → ZMod p) := Finset.univ.filter (fun y => vecSupport y ⊆ θ)
  let Y₁ : Finset (Fin n → ZMod p) := Y.filter (fun y => a₁ ⬝ᵥ (x + y) ≠ b₁)
  let H₁ : ClauseSet (LinVar n p) := Y₁.image (fun y => rowClause a₁ (restrictTo (x + y) a₁))
  have hH₁sub : H₁ ⊆ rowFormula a₁ b₁ := by
    intro d hd
    obtain ⟨y, hy₁, rfl⟩ := Finset.mem_image.1 hd
    have hne1 : a₁ ⬝ᵥ (x + y) ≠ b₁ := (Finset.mem_filter.1 hy₁).2
    refine Finset.mem_image.2 ⟨restrictTo (x + y) a₁, ?_, rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, vecSupport_restrictTo_subset _ _⟩
    rwa [dotProduct_restrictTo]
  have hclause_split : ∀ (a : Fin n → ZMod p) (R : SetClause (LinVar n p)),
      θ ⊆ vecSupport a →
      R = (vecSupport a \ θ).image (fun i => (((i, x i), false) : Literal (LinVar n p))) →
      ∀ y ∈ Y, rowClause a (restrictTo (x + y) a) =
        θ.image (fun i => (((i, y i), false) : Literal (LinVar n p))) ∪ R := by
    intro a R hθa hR y hy
    have hysupp : vecSupport y ⊆ θ := (Finset.mem_filter.1 hy).2
    rw [rowClause_restrictTo, rowClause, hR]
    ext l
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hiθ : i ∈ θ
      · have hxi : x i = 0 := by
          by_contra hne
          exact (Finset.mem_sdiff.1 hiθ).2 (hxsupp ((mem_vecSupport x i).2 hne))
        exact Or.inl ⟨i, hiθ, by simp [hxi]⟩
      · have hyi : y i = 0 := by
          by_contra hne
          exact hiθ (hysupp ((mem_vecSupport y i).2 hne))
        exact Or.inr ⟨i, ⟨hi, hiθ⟩, by simp [hyi]⟩
    · rintro (⟨i, hiθ, rfl⟩ | ⟨i, ⟨hi, hiθ⟩, rfl⟩)
      · have hxi : x i = 0 := by
          by_contra hne
          exact (Finset.mem_sdiff.1 hiθ).2 (hxsupp ((mem_vecSupport x i).2 hne))
        exact ⟨i, hθa hiθ, by simp [hxi]⟩
      · have hyi : y i = 0 := by
          by_contra hne
          exact hiθ (hysupp ((mem_vecSupport y i).2 hne))
        exact ⟨i, hi, by simp [hyi]⟩
  have hH₁card : H₁.card ≤ p ^ θ.card := by
    have hle : H₁.card ≤ (forbidFormula (p := p) θ).card := by
      have hinj_map : ∀ y ∈ Y₁,
          rowClause a₁ (restrictTo (x + y) a₁) =
            (θ.image fun i => (((i, y i), false) : Literal (LinVar n p))) ∪ R₁ :=
        fun y hy => hclause_split a₁ R₁ hθ1 rfl y (Finset.mem_filter.1 hy).1
      have hsub_img : H₁ ⊆ (forbidFormula (p := p) θ).image (· ∪ R₁) := by
        intro d hd
        obtain ⟨y, hy₁, rfl⟩ := Finset.mem_image.1 hd
        rw [hinj_map y hy₁]
        exact Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.1 hy₁).1, rfl⟩
      exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
    rwa [card_forbidFormula] at hle
  refine ⟨H₁, hH₁sub, hH₁card, ?_⟩
  have hsubsumed : IsSubsumedBy
      ((forbidFormula (p := p) θ ∪ valFormula n p).image (· ∪ rowClause (a₁ + a₂) x))
      (H₁ ∪ rowFormula a₂ b₂ ∪ valFormula n p) := by
    rw [isSubsumedBy_iff]
    intro d hd
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.1 hd
    rcases Finset.mem_union.1 hc₀ with hΩ | hV
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hΩ
      by_cases h1 : a₁ ⬝ᵥ (x + y) ≠ b₁
      · refine ⟨rowClause a₁ (restrictTo (x + y) a₁),
          Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hy, h1⟩))), ?_⟩
        rw [hclause_split a₁ R₁ hθ1 rfl y hy, ← hR12]
        exact Finset.union_subset_union_right Finset.subset_union_left
      · have h2 : a₂ ⬝ᵥ (x + y) ≠ b₂ :=
          (hchoice y (Finset.mem_filter.1 hy).2).resolve_left h1
        have hmem2 : rowClause a₂ (restrictTo (x + y) a₂) ∈ rowFormula a₂ b₂ :=
          Finset.mem_image.2 ⟨restrictTo (x + y) a₂,
            Finset.mem_filter.2 ⟨Finset.mem_univ _,
              by rwa [dotProduct_restrictTo], vecSupport_restrictTo_subset _ _⟩, rfl⟩
        refine ⟨rowClause a₂ (restrictTo (x + y) a₂),
          Finset.mem_union_left _ (Finset.mem_union_right _ hmem2), ?_⟩
        rw [hclause_split a₂ R₂ hθ2 rfl y hy, ← hR12]
        exact Finset.union_subset_union_right Finset.subset_union_right
    · exact ⟨c₀, Finset.mem_union_right _ hV, Finset.subset_union_left⟩
  have hder := resDerivesWeakIn_of_append_clause (lemma_19 (p := p) θ) hsubsumed
  rw [resDerivesWeakIn_iff] at hder ⊢
  obtain ⟨B', hBsub, hBder⟩ := hder
  exact ⟨B', hBsub, hBder.mono_steps (lemma_19_bound_le hp2 θ.card)⟩

/-- **Theorem 20 (Sum Resolution)**: for `c ∈ F(a₁ + a₂, b₁ + b₂)` and `θ = ϑ(a₁, a₂)`,
`F(a₁, b₁) ∪ F(a₂, b₂) ∪ V ⊢_{2(p^{|θ|} - 1)}^w {c}`. -/
theorem theorem_20 {n p : ℕ} [Fact p.Prime]
    (a₁ a₂ : Fin n → ZMod p) (b₁ b₂ : ZMod p)
    {c : SetClause (LinVar n p)} (hc : c ∈ rowFormula (a₁ + a₂) (b₁ + b₂)) :
    ResDerivesWeakIn (rowFormula a₁ b₁ ∪ rowFormula a₂ b₂ ∪ valFormula n p)
      (2 * (p ^ (vanishingSet a₁ a₂).card - 1)) {c} := by
  obtain ⟨H₁, hH₁sub, -, hder⟩ := theorem_20_subset a₁ a₂ b₁ b₂ hc
  rw [resDerivesWeakIn_iff] at hder ⊢
  obtain ⟨B', hBsub, hBder⟩ := hder
  refine ⟨B', hBsub, hBder.mono_left ?_⟩
  exact Finset.union_subset_union_left (Finset.union_subset_union_left hH₁sub)

/-- Zero-step corollary of Theorem 20: when `ϑ(a₁, a₂) = ∅`,
`F(a₁ + a₂, b₁ + b₂) ⊑ F(a₁, b₁) ∪ F(a₂, b₂)`. -/
theorem isSubsumedBy_rowFormula_add_of_vanishingSet_empty {n p : ℕ} [Fact p.Prime]
    {a₁ a₂ : Fin n → ZMod p} (b₁ b₂ : ZMod p) (hθ : vanishingSet a₁ a₂ = ∅) :
    IsSubsumedBy (rowFormula (a₁ + a₂) (b₁ + b₂)) (rowFormula a₁ b₁ ∪ rowFormula a₂ b₂) := by
  rw [isSubsumedBy_iff]
  intro c hc
  obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨-, hxne, hxsupp⟩ := Finset.mem_filter.1 hxP
  have h12 : a₁ ⬝ᵥ x ≠ b₁ ∨ a₂ ⬝ᵥ x ≠ b₂ := by
    by_contra hboth
    push Not at hboth
    apply hxne
    rw [add_dotProduct, hboth.1, hboth.2]
  have hsub1 : vecSupport a₁ ⊆ vecSupport (a₁ + a₂) := by
    rw [vecSupport_add_eq_sdiff_vanishingSet, hθ, Finset.sdiff_empty]
    exact Finset.subset_union_left
  have hsub2 : vecSupport a₂ ⊆ vecSupport (a₁ + a₂) := by
    rw [vecSupport_add_eq_sdiff_vanishingSet, hθ, Finset.sdiff_empty]
    exact Finset.subset_union_right
  rcases h12 with h1 | h2
  · refine ⟨rowClause a₁ (restrictTo x a₁), Finset.mem_union_left _ ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨restrictTo x a₁,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [dotProduct_restrictTo],
          vecSupport_restrictTo_subset _ _⟩, rfl⟩
    · rw [rowClause_restrictTo, rowClause, rowClause]
      exact Finset.image_subset_image hsub1
  · refine ⟨rowClause a₂ (restrictTo x a₂), Finset.mem_union_right _ ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨restrictTo x a₂,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [dotProduct_restrictTo],
          vecSupport_restrictTo_subset _ _⟩, rfl⟩
    · rw [rowClause_restrictTo, rowClause, rowClause]
      exact Finset.image_subset_image hsub2

/-! ### Translation symmetries: Lemma 21, Corollary 22, Lemma 23 (Section 4.2) -/

/-- Translation renaming `Δ_d(ξ_{i, k}) = ξ_{i, k + d_i}` (Section 4.2). -/
def shiftRenaming {n p : ℕ} (d : Fin n → ZMod p) : LiteralRenaming (LinVar n p) :=
  LiteralRenaming.ofVarEquiv
    { toFun := fun v => (v.1, v.2 + d v.1)
      invFun := fun v => (v.1, v.2 - d v.1)
      left_inv := fun ⟨i, k⟩ => by simp
      right_inv := fun ⟨i, k⟩ => by simp }

/-- Evaluation of `shiftRenaming d` on any literal. -/
@[simp]
theorem shiftRenaming_apply {n p : ℕ} (d : Fin n → ZMod p) (l : Literal (LinVar n p)) :
    (shiftRenaming d).toEquiv l = ((l.1.1, l.1.2 + d l.1.1), l.2) := by
  rcases l with ⟨⟨i, k⟩, b⟩
  simp [shiftRenaming]

/-- Action of `shiftRenaming d` on `rowClause a x`. -/
theorem shiftRenaming_mapClause_rowClause {n p : ℕ} (d a x : Fin n → ZMod p) :
    (shiftRenaming d).mapClause (rowClause a x) = rowClause a (x + d) := by
  ext ⟨⟨i, k⟩, b⟩
  simp only [LiteralRenaming.mem_mapClause, shiftRenaming_apply, rowClause, Finset.mem_image,
    Prod.mk.injEq, Pi.add_apply]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨j, hj, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨j, hj, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨((j, x j), false), ⟨j, hj, rfl⟩, by simp⟩

/-- Every translation `Δ_d` is a symmetry of `V` (Section 4.2). -/
theorem isSymmetry_shiftRenaming_valFormula {n p : ℕ} [NeZero p] (d : Fin n → ZMod p) :
    (shiftRenaming d).IsSymmetry (valFormula n p) := by
  rw [LiteralRenaming.isSymmetry_iff]
  intro c hc
  obtain ⟨c', hc', rfl⟩ := ((shiftRenaming d).mem_mapClauseSet _ c).1 hc
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc'
  have heq : (shiftRenaming d).mapClause
      ((Finset.univ : Finset (ZMod p)).image fun k => (((i, k), true) : Literal (LinVar n p))) =
      (Finset.univ : Finset (ZMod p)).image fun k => (((i, k), true) : Literal (LinVar n p)) := by
    ext ⟨⟨j, k⟩, b⟩
    simp only [LiteralRenaming.mem_mapClause, shiftRenaming_apply, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨k', rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨k' + d i, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨k', ⟨rfl, rfl⟩, rfl⟩
      exact ⟨((i, k' - d i), true), ⟨k' - d i, rfl⟩, by simp⟩
  rw [heq]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- **Lemma 21**: `Δ_d ∈ Sym(F(a, b))` if and only if `a · d = 0`. -/
theorem lemma_21 {n p : ℕ} [Fact p.Prime] (a d : Fin n → ZMod p) (b : ZMod p) :
    (shiftRenaming d).IsSymmetry (rowFormula a b) ↔ a ⬝ᵥ d = 0 := by
  rw [LiteralRenaming.isSymmetry_iff]
  constructor
  · intro hsym
    by_contra hne
    have ha0 : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by simp [dotProduct, hall])
    obtain ⟨i₀, hi₀⟩ := ha0
    let x : Fin n → ZMod p := Pi.single i₀ ((b - a ⬝ᵥ d) * (a i₀)⁻¹)
    have hxsupp : vecSupport x ⊆ vecSupport a := by
      intro i hi
      rw [mem_vecSupport] at hi ⊢
      have hij : i = i₀ := by
        by_contra h
        exact hi (by simp [x, Pi.single_eq_of_ne h])
      exact hij ▸ hi₀
    have hax : a ⬝ᵥ x = b - a ⬝ᵥ d := by
      simp only [x, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      calc a i₀ * ((b - ∑ i, a i * d i) * (a i₀)⁻¹)
          = (b - ∑ i, a i * d i) * (a i₀ * (a i₀)⁻¹) := by ring
        _ = b - ∑ i, a i * d i := by rw [mul_inv_cancel₀ hi₀, mul_one]
    have hxP : x ∈ unsatVectors a b := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hxsupp⟩
      rw [hax]
      intro hsub
      exact hne (sub_eq_self.1 hsub)
    have hmem : (shiftRenaming d).mapClause (rowClause a x) ∈ rowFormula a b :=
      hsym (((shiftRenaming d).apply_mem_mapClauseSet (rowFormula a b) _).2
        (Finset.mem_image_of_mem _ hxP))
    rw [shiftRenaming_mapClause_rowClause, ← rowClause_restrictTo a (x + d)] at hmem
    obtain ⟨y, hyP, hyEq⟩ := Finset.mem_image.1 hmem
    obtain ⟨-, hyne, hysupp⟩ := Finset.mem_filter.1 hyP
    have hyeq : y = restrictTo (x + d) a :=
      rowClause_injOn a hysupp (vecSupport_restrictTo_subset _ _) hyEq
    apply hyne
    rw [hyeq, dotProduct_restrictTo, dotProduct_add, hax, sub_add_cancel]
  · intro had c hc
    obtain ⟨c', hc', rfl⟩ := ((shiftRenaming d).mem_mapClauseSet _ c).1 hc
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.1 hc'
    have hxne : a ⬝ᵥ x ≠ b := (Finset.mem_filter.1 hxP).2.1
    rw [shiftRenaming_mapClause_rowClause, ← rowClause_restrictTo a (x + d)]
    refine Finset.mem_image.2 ⟨restrictTo (x + d) a, ?_, rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, vecSupport_restrictTo_subset _ _⟩
    rw [dotProduct_restrictTo, dotProduct_add, had, add_zero]
    exact hxne

/-- **Corollary 22**: if `A d = 0`, then `Δ_d ∈ Sym(F(A, b))`. -/
theorem corollary_22 {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p) (d : Fin n → ZMod p)
    (hAd : A *ᵥ d = 0) : (shiftRenaming d).IsSymmetry (sysFormula A b) := by
  rw [LiteralRenaming.isSymmetry_iff]
  intro c hc
  obtain ⟨c', hc', rfl⟩ := ((shiftRenaming d).mem_mapClauseSet _ c).1 hc
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hc'
  have hsym := (LiteralRenaming.isSymmetry_iff _ _).1 ((lemma_21 (A i) d (b i)).2 (congrFun hAd i))
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
    hsym (((shiftRenaming d).apply_mem_mapClauseSet _ _).2 hi)⟩

/-- **Lemma 23**: if `A d' = 0` and `diag(ΣA) d' = diag(ΣA) d`, then `Δ_{d'} ∈ Sym(F(A, b))`
and `Δ_{d'}(c) = Δ_d(c)` for all `c ∈ F(ΣA, Σb)`. -/
theorem lemma_23 {m n p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (b : Fin m → ZMod p) (d d' : Fin n → ZMod p)
    (_hd : (shiftRenaming d).IsSymmetry (rowFormula (rowSum A) (vecSum b)))
    (hAd' : A *ᵥ d' = 0)
    (hdiag : Matrix.diagonal (rowSum A) *ᵥ d' = Matrix.diagonal (rowSum A) *ᵥ d) :
    (shiftRenaming d').IsSymmetry (sysFormula A b) ∧
      ∀ c ∈ rowFormula (rowSum A) (vecSum b),
        (shiftRenaming d').mapClause c = (shiftRenaming d).mapClause c := by
  refine ⟨corollary_22 A b d' hAd', ?_⟩
  intro c hc
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
  rw [shiftRenaming_mapClause_rowClause, shiftRenaming_mapClause_rowClause]
  ext l
  simp only [rowClause, Finset.mem_image, mem_vecSupport, Pi.add_apply]
  have hagree : ∀ i : Fin n, rowSum A i ≠ 0 → d' i = d i := by
    intro i hi
    have hmul : rowSum A i * d' i = rowSum A i * d i := by
      simpa [Matrix.mulVec_diagonal] using congrFun hdiag i
    exact mul_left_cancel₀ hi hmul
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by rw [hagree i hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by rw [hagree i hi]⟩

end Papers.lipics_stacs_2021_58
