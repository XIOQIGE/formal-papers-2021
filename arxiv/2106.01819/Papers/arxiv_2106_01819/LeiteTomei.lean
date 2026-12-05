/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Maciążek, Uzy Smilansky, "Can one
   hear a matrix? Recovering a real symmetric matrix from its spectral data", arXiv:2106.01819,
   https://arxiv.org/abs/2106.01819, DOI: https://doi.org/10.1007/s00023-021-01135-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01819.GeneralReconstruction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Leite–Tomei Bordered Interlacing Parameterization

This module formalizes the complementary bordered inverse spectral parameterization of
Leite–Tomei (`arXiv:2108.06285`) discussed in `Inversion.tex`, proved completely under standard
Lean axioms:

Given a real symmetric `n × n` matrix `A` with simple ascending spectrum `lam : Fin n → ℝ`,
an orthonormal eigenbasis `b`, and orthant sign choices `s : Fin n → ℝ` (`∀ r, s r ^ 2 = 1`):

1. **Interlacing domains, orthant cylinders, and reconstruction maps**:
   `WeakInterlacingSet`, `StrictInterlacingSet`, `ClosedOrthantCylinder`, `OpenOrthantCylinder`,
   the constructive Leite–Tomei reconstruction map `leiteTomeiMap`, and the forward bordered
   eigenvalue map `borderedSpectrumMap`.
2. **Weakly-interlacing realization and global closed-orthant homeomorphism**:
   continuity of `borderedSpectrumMap` and `leiteTomeiMap`, convex homotopy into
   `StrictInterlacingSet`, existence and uniqueness of `(a, h)` in the prescribed closed orthant
   realizing any weakly interlacing list `μ`, and `leiteTomeiClosedHomeomorph`.
3. **Open-orthant smooth (`C^∞`) diffeomorphism**:
   openness of `StrictInterlacingSet` and `OpenOrthantCylinder`, `leiteTomeiOpenHomeomorph`,
   invertibility of `fderiv ℝ (leiteTomeiMap b lam s) μ₀` via differentiation of the secular
   identity, and `ContDiffOn ℝ m` smoothness (including `C^∞` and `C^ω`) of both `leiteTomeiMap`
   and `borderedSpectrumMap` via the inverse function theorem.
4. **Concrete `n = 2` non-vacuity witness**:
   explicit verification on `Matrix.symTridiag 2 0 (fun _ ↦ 1)` (`lam = ![-1, 1]`) at both
   `μ = ![-2, 0, 2]` and the boundary point `μ = ![-1, 0, 1]`.

## Main declarations

* `WeakInterlacingSet`, `StrictInterlacingSet`, `ClosedOrthantCylinder`, `OpenOrthantCylinder`
* `leiteTomeiMap`, `borderedSpectrumMap`, `continuous_leiteTomeiMap`,
  `continuous_borderedSpectrumMap`
* `borderedSpectrumMap_leiteTomeiMap_of_mem_weakInterlacingSet`,
  `leiteTomeiMap_borderedSpectrumMap_of_mem_closedOrthantCylinder`,
  `existsUnique_closedOrthantCylinder_of_mem_weakInterlacingSet`,
  `leiteTomeiClosedHomeomorph`, `image_leiteTomeiMap_weakInterlacingSet`
* `isOpen_strictInterlacingSet`, `isOpen_openOrthantCylinder`, `leiteTomeiOpenHomeomorph`,
  `exists_continuousLinearEquiv_hasStrictFDerivAt_leiteTomeiMap`,
  `contDiffOn_leiteTomeiMap`, `contDiffOn_borderedSpectrumMap`
* `leiteTomei_fin_two_witness`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819`):
  - `\label{carlos}` (lines 332–334): weakly-interlacing bordered completion in a prescribed
    eigenbasis orthant, homeomorphism onto the closed orthant image, and smooth diffeomorphism on
    the strictly interlacing open orthant.

## Formalization notes

None.
-/

public section

open scoped BigOperators ContDiff Topology
open Filter Finset Function Set

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### 1. Interlacing Domains, Orthant Cylinders, and Forward/Inverse Maps -/

section DomainsAndMaps

/-- Weakly interlacing target spectra `μ : Fin (n + 1) → ℝ` relative to `lam : Fin n → ℝ`. -/
def WeakInterlacingSet {n : ℕ} (lam : Fin n → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {μ | Monotone μ ∧ ∀ r : Fin n, μ r.castSucc ≤ lam r ∧ lam r ≤ μ r.succ}

theorem weakInterlacingSet_def {n : ℕ} (lam : Fin n → ℝ) :
    WeakInterlacingSet lam =
      {μ | Monotone μ ∧ ∀ r : Fin n, μ r.castSucc ≤ lam r ∧ lam r ≤ μ r.succ} := by rfl

@[simp, grind =] theorem mem_weakInterlacingSet_iff {n : ℕ} {lam : Fin n → ℝ}
    {μ : Fin (n + 1) → ℝ} :
    μ ∈ WeakInterlacingSet lam ↔
      Monotone μ ∧ ∀ r : Fin n, μ r.castSucc ≤ lam r ∧ lam r ≤ μ r.succ := by rfl

/-- Strictly interlacing target spectra `μ : Fin (n + 1) → ℝ` relative to `lam : Fin n → ℝ`. -/
def StrictInterlacingSet {n : ℕ} (lam : Fin n → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {μ | StrictMono μ ∧ ∀ r : Fin n, μ r.castSucc < lam r ∧ lam r < μ r.succ}

theorem strictInterlacingSet_def {n : ℕ} (lam : Fin n → ℝ) :
    StrictInterlacingSet lam =
      {μ | StrictMono μ ∧ ∀ r : Fin n, μ r.castSucc < lam r ∧ lam r < μ r.succ} := by rfl

@[simp, grind =] theorem mem_strictInterlacingSet_iff {n : ℕ} {lam : Fin n → ℝ}
    {μ : Fin (n + 1) → ℝ} :
    μ ∈ StrictInterlacingSet lam ↔
      StrictMono μ ∧ ∀ r : Fin n, μ r.castSucc < lam r ∧ lam r < μ r.succ := by rfl

private lemma monotone_of_castSucc_le_succ {n : ℕ} {μ : Fin (n + 1) → ℝ}
    (h : ∀ r : Fin n, μ r.castSucc ≤ μ r.succ) : Monotone μ := by
  have hstep : ∀ (a d : ℕ) (had : a + (d + 1) < n + 1),
      μ ⟨a, by omega⟩ ≤ μ ⟨a + (d + 1), had⟩ := fun a d ↦ by
    induction d with
    | zero => exact fun had ↦ h ⟨a, by omega⟩
    | succ d ih => exact fun had ↦ (ih (by omega)).trans (h ⟨a + d + 1, by omega⟩)
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hlt' : i.1 < j.1 := hlt
    rw [show j = ⟨i.1 + ((j.1 - i.1 - 1) + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hstep i.1 (j.1 - i.1 - 1) (by omega)

private lemma strictMono_of_castSucc_lt_succ {n : ℕ} {μ : Fin (n + 1) → ℝ}
    (h : ∀ r : Fin n, μ r.castSucc < μ r.succ) : StrictMono μ := by
  have hstep : ∀ (a d : ℕ) (had : a + (d + 1) < n + 1),
      μ ⟨a, by omega⟩ < μ ⟨a + (d + 1), had⟩ := fun a d ↦ by
    induction d with
    | zero => exact fun had ↦ h ⟨a, by omega⟩
    | succ d ih => exact fun had ↦ (ih (by omega)).trans (h ⟨a + d + 1, by omega⟩)
  intro i j hij
  have hlt : i.1 < j.1 := hij
  rw [show j = ⟨i.1 + ((j.1 - i.1 - 1) + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
  exact hstep i.1 (j.1 - i.1 - 1) (by omega)

/-- Pairwise strict interlacing inequalities automatically imply `StrictMono μ`. -/
theorem strictMono_of_strictInterlacing {n : ℕ} {lam : Fin n → ℝ} {μ : Fin (n + 1) → ℝ}
    (h : ∀ r : Fin n, μ r.castSucc < lam r ∧ lam r < μ r.succ) : StrictMono μ :=
  strictMono_of_castSucc_lt_succ fun r ↦ (h r).1.trans (h r).2

theorem mem_strictInterlacingSet_iff_forall {n : ℕ} {lam : Fin n → ℝ} {μ : Fin (n + 1) → ℝ} :
    μ ∈ StrictInterlacingSet lam ↔ ∀ r : Fin n, μ r.castSucc < lam r ∧ lam r < μ r.succ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨strictMono_of_strictInterlacing h, h⟩⟩

theorem mem_weakInterlacingSet_iff_forall {n : ℕ} {lam : Fin n → ℝ} {μ : Fin (n + 1) → ℝ} :
    μ ∈ WeakInterlacingSet lam ↔ ∀ r : Fin n, μ r.castSucc ≤ lam r ∧ lam r ≤ μ r.succ :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨monotone_of_castSucc_le_succ fun r ↦ (h r).1.trans (h r).2, h⟩⟩

theorem strictInterlacingSet_subset_weakInterlacingSet {n : ℕ} (lam : Fin n → ℝ) :
    StrictInterlacingSet lam ⊆ WeakInterlacingSet lam :=
  fun _ hμ ↦ ⟨hμ.1.monotone, fun r ↦ ⟨(hμ.2 r).1.le, (hμ.2 r).2.le⟩⟩

/-- Closed orthant cylinder `(a, h) ∈ ℝ^n × ℝ` with `0 ≤ s_r ⟨a | v_r⟩` for every `r`. -/
def ClosedOrthantCylinder {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin n → ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | ∀ r : Fin n, 0 ≤ s r * (p.1 ⬝ᵥ ⇑(b r))}

theorem closedOrthantCylinder_def {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin n → ℝ) :
    ClosedOrthantCylinder b s = {p | ∀ r : Fin n, 0 ≤ s r * (p.1 ⬝ᵥ ⇑(b r))} := by rfl

@[simp, grind =] theorem mem_closedOrthantCylinder_iff {n : ℕ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → ℝ}
    {p : (Fin n → ℝ) × ℝ} :
    p ∈ ClosedOrthantCylinder b s ↔ ∀ r : Fin n, 0 ≤ s r * (p.1 ⬝ᵥ ⇑(b r)) := by rfl

/-- Open orthant cylinder `(a, h) ∈ ℝ^n × ℝ` with `0 < s_r ⟨a | v_r⟩` for every `r`. -/
def OpenOrthantCylinder {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin n → ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | ∀ r : Fin n, 0 < s r * (p.1 ⬝ᵥ ⇑(b r))}

theorem openOrthantCylinder_def {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin n → ℝ) :
    OpenOrthantCylinder b s = {p | ∀ r : Fin n, 0 < s r * (p.1 ⬝ᵥ ⇑(b r))} := by rfl

@[simp, grind =] theorem mem_openOrthantCylinder_iff {n : ℕ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin n → ℝ}
    {p : (Fin n → ℝ) × ℝ} :
    p ∈ OpenOrthantCylinder b s ↔ ∀ r : Fin n, 0 < s r * (p.1 ⬝ᵥ ⇑(b r)) := by rfl

theorem openOrthantCylinder_subset_closedOrthantCylinder {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin n → ℝ) :
    OpenOrthantCylinder b s ⊆ ClosedOrthantCylinder b s :=
  fun _ hp r ↦ (hp r).le

/-- Constructive Leite–Tomei inverse spectral map assigning `(a, h)` in the `s`-orthant of `b`
to a target spectrum `μ : Fin (n + 1) → ℝ`. -/
noncomputable def leiteTomeiMap {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (s : Fin n → ℝ) (μ : Fin (n + 1) → ℝ) : (Fin n → ℝ) × ℝ :=
  (borderedOffDiag b lam μ s, borderedDiag lam μ)

theorem leiteTomeiMap_def {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (s : Fin n → ℝ) :
    leiteTomeiMap b lam s = fun μ ↦ (borderedOffDiag b lam μ s, borderedDiag lam μ) := by rfl

@[simp, grind =] theorem leiteTomeiMap_apply {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (s : Fin n → ℝ) (μ : Fin (n + 1) → ℝ) :
    leiteTomeiMap b lam s μ = (borderedOffDiag b lam μ s, borderedDiag lam μ) := by rfl

/-- Forward bordered spectral map assigning to `(a, h) : (Fin n → ℝ) × ℝ` the ascending eigenvalue
list of `symBorderMatrix A a h`. -/
noncomputable def borderedSpectrumMap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (p : (Fin n → ℝ) × ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ ((isHermitian_symBorderMatrix_iff_of_trivialStar A p.1 p.2).mpr hA).eigenvaluesInc
    (Fin.cast (Fintype.card_fin (n + 1)).symm k)

theorem borderedSpectrumMap_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    borderedSpectrumMap hA = fun p k ↦
      ((isHermitian_symBorderMatrix_iff_of_trivialStar A p.1 p.2).mpr hA).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (n + 1)).symm k) := by rfl

@[simp, grind =] theorem borderedSpectrumMap_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (p : (Fin n → ℝ) × ℝ) (k : Fin (n + 1)) :
    borderedSpectrumMap hA p k =
      ((isHermitian_symBorderMatrix_iff_of_trivialStar A p.1 p.2).mpr hA).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (n + 1)).symm k) := by rfl

end DomainsAndMaps

/-! ### 2. Continuity, Weakly-Interlacing Realization, and Closed-Orthant Homeomorphism -/

section WeakRealizationAndClosedHomeomorph

private lemma orthonormalBasis_dotProduct_eq {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    (⇑(b i) : Fin n → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  rw [← star_trivial ⇑(b j), ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
  exact orthonormal_iff_ite.mp b.orthonormal i j

private lemma sum_dotProduct_smul_eq {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (v : Fin n → ℝ) :
    ∑ r : Fin n, (v ⬝ᵥ ⇑(b r)) • (⇑(b r) : Fin n → ℝ) = v := by
  have hsum := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 v))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hsum
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hsum
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma continuous_sum_finset {X ι M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {X ι R : Type*} [TopologicalSpace X] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset ι) {f : ι → X → R}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_symBorderMatrix_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦ symBorderMatrix A p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [symBorderMatrix_apply_last_last]; fun_prop
  · simp only [symBorderMatrix_apply_last_castSucc]; fun_prop
  · simp only [symBorderMatrix_apply_castSucc_last]; fun_prop
  · simp only [symBorderMatrix_apply_castSucc_castSucc]; fun_prop

/-- The forward bordered spectrum map `borderedSpectrumMap hA` is globally continuous. -/
theorem continuous_borderedSpectrumMap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Continuous (borderedSpectrumMap hA) := by
  refine continuous_pi fun k ↦ ?_
  let emb : ((Fin n → ℝ) × ℝ) → {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ // M.IsHermitian} :=
    fun p ↦ ⟨symBorderMatrix A p.1 p.2,
      (isHermitian_symBorderMatrix_iff_of_trivialStar A p.1 p.2).mpr hA⟩
  have hemb : Continuous emb := (continuous_symBorderMatrix_pair A).subtype_mk _
  let idx : Fin (Fintype.card (Fin (n + 1))) := (Fin.cast (Fintype.card_fin (n + 1)).symm k).rev
  have hcomp : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ (emb p).2.eigenvalues₀ idx) :=
    (continuous_apply idx).comp (Matrix.continuous_eigenvalues₀.comp hemb)
  exact hcomp.congr fun p ↦ by rw [borderedSpectrumMap_apply, IsHermitian.eigenvaluesInc_def]

/-- The constructive reconstruction map `leiteTomeiMap b lam s` is globally continuous. -/
theorem continuous_leiteTomeiMap {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (s : Fin n → ℝ) : Continuous (leiteTomeiMap b lam s) := by
  have h1 : Continuous (fun μ : Fin (n + 1) → ℝ ↦ borderedOffDiag b lam μ s) := by
    refine continuous_pi fun i ↦ ?_
    have hcoord : (fun μ : Fin (n + 1) → ℝ ↦ borderedOffDiag b lam μ s i) = fun μ ↦ ∑ r : Fin n,
        (s r * Real.sqrt (-(nodalProd μ (lam r) / nodalEraseProd lam r (lam r)))) * ⇑(b r) i := by
      ext μ; simp [borderedOffDiag_def]
    rw [hcoord]; simp only [nodalProd_def]
    refine continuous_sum_finset _ fun r _ ↦ Continuous.mul ?_ continuous_const
    refine continuous_const.mul (Real.continuous_sqrt.comp (Continuous.neg ?_))
    exact (continuous_prod_finset _ fun k _ ↦ continuous_const.sub (continuous_apply k)).div_const _
  have h2 : Continuous (fun μ : Fin (n + 1) → ℝ ↦ borderedDiag lam μ) := by
    simp only [borderedDiag_def]
    exact (continuous_sum_finset _ fun k _ ↦ continuous_apply k).sub continuous_const
  exact (h1.prodMk h2).congr fun _ ↦ (leiteTomeiMap_apply _ _ _ _).symm

theorem continuousOn_leiteTomeiMap {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (s : Fin n → ℝ) :
    ContinuousOn (leiteTomeiMap b lam s) (WeakInterlacingSet lam) :=
  (continuous_leiteTomeiMap b lam s).continuousOn

/-- Explicit strictly-interlacing midpoint witness associated to `lam : Fin n → ℝ`. -/
noncomputable def strictInterlacingWitness {n : ℕ} (lam : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  if hn : 0 < n then
    if k.1 = 0 then lam ⟨0, hn⟩ - 1
    else if hk : k.1 < n then (lam ⟨k.1 - 1, by omega⟩ + lam ⟨k.1, hk⟩) / 2
    else lam ⟨n - 1, by omega⟩ + 1
  else 0

theorem strictInterlacingWitness_def {n : ℕ} (lam : Fin n → ℝ) :
    strictInterlacingWitness lam = fun k ↦
      if hn : 0 < n then
        if k.1 = 0 then lam ⟨0, hn⟩ - 1
        else if hk : k.1 < n then (lam ⟨k.1 - 1, by omega⟩ + lam ⟨k.1, hk⟩) / 2
        else lam ⟨n - 1, by omega⟩ + 1
      else 0 := by rfl

@[simp] theorem strictInterlacingWitness_apply {n : ℕ} (lam : Fin n → ℝ) (k : Fin (n + 1)) :
    strictInterlacingWitness lam k =
      if hn : 0 < n then
        if k.1 = 0 then lam ⟨0, hn⟩ - 1
        else if hk : k.1 < n then (lam ⟨k.1 - 1, by omega⟩ + lam ⟨k.1, hk⟩) / 2
        else lam ⟨n - 1, by omega⟩ + 1
      else 0 := by rfl

theorem strictInterlacingWitness_mem {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam) :
    strictInterlacingWitness lam ∈ StrictInterlacingSet lam := by
  rw [mem_strictInterlacingSet_iff_forall]
  intro r
  have hn : 0 < n := Nat.zero_lt_of_lt r.isLt
  constructor
  · simp only [strictInterlacingWitness_apply, hn, ↓reduceDIte, Fin.val_castSucc, r.isLt]
    split_ifs with hr0
    · linarith [congrArg lam (show r = ⟨0, hn⟩ from Fin.ext hr0)]
    · have hlam_lt := hlam (show (⟨r.1 - 1, by omega⟩ : Fin n) < r by simp [Fin.lt_def]; omega)
      rw [show (⟨r.1, r.isLt⟩ : Fin n) = r from Fin.ext rfl]; linarith
  · simp only [strictInterlacingWitness_apply, hn, ↓reduceDIte, Fin.val_succ]
    rw [ite_eq_right_iff.mpr fun h0 : r.1 + 1 = 0 ↦ by omega]
    split_ifs with hlt
    · have hlam_lt := hlam (show r < ⟨r.1 + 1, hlt⟩ by simp [Fin.lt_def])
      rw [show (⟨r.1 + 1 - 1, by omega⟩ : Fin n) = r from Fin.ext rfl]; linarith
    · rw [show (⟨n - 1, by omega⟩ : Fin n) = r from Fin.ext (by have := r.isLt; dsimp; omega)]
      linarith

/-- Convex combinations `(1 - t) • μ + t • ν` lie in `StrictInterlacingSet lam` for `t ∈ (0, 1]`. -/
theorem convex_combo_mem_strictInterlacingSet {n : ℕ} {lam : Fin n → ℝ}
    {μ ν : Fin (n + 1) → ℝ} (hμ : μ ∈ WeakInterlacingSet lam)
    (hν : ν ∈ StrictInterlacingSet lam) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • μ + t • ν ∈ StrictInterlacingSet lam := by
  rw [mem_strictInterlacingSet_iff_forall]
  intro r
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hμr := (mem_weakInterlacingSet_iff.mp hμ).2 r
  have hνr := (mem_strictInterlacingSet_iff.mp hν).2 r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith⟩

theorem tendsto_convex_combo_nhdsWithin_zero {n : ℕ} (μ ν : Fin (n + 1) → ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - t) • μ + t • ν) (𝓝[>] 0) (𝓝 μ) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • μ + t • ν) := by fun_prop
  simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

/-- Whenever `∀ r, s r ^ 2 = 1`, `leiteTomeiMap b lam s μ` lies in `ClosedOrthantCylinder b s`. -/
theorem leiteTomeiMap_mem_closedOrthantCylinder {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) (μ : Fin (n + 1) → ℝ) :
    leiteTomeiMap b lam s μ ∈ ClosedOrthantCylinder b s := by
  rw [mem_closedOrthantCylinder_iff]; intro r
  rw [leiteTomeiMap_apply, borderedOffDiag_dotProduct, ← mul_assoc, ← sq, hs r, one_mul]
  exact Real.sqrt_nonneg _

/-- On `StrictInterlacingSet lam`, `borderedSpectrumMap hA` left-inverts `leiteTomeiMap b lam s`. -/
theorem borderedSpectrumMap_leiteTomeiMap_of_mem_strictInterlacingSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) {μ : Fin (n + 1) → ℝ}
    (hμ : μ ∈ StrictInterlacingSet lam) :
    borderedSpectrumMap hA (leiteTomeiMap b lam s μ) = μ := by
  rw [mem_strictInterlacingSet_iff] at hμ
  have hex := (eigenvaluesInc_symBorderMatrix_borderedOffDiag hA hb hlam hμ.1 hμ.2 hs).1
  ext k; rw [borderedSpectrumMap_apply, leiteTomeiMap_apply]
  simpa using hex (Fin.cast (Fintype.card_fin (n + 1)).symm k)

/-- Weakly-interlacing spectral realization: for every `μ ∈ WeakInterlacingSet lam`,
`leiteTomeiMap b lam s μ` has ascending bordered spectrum `μ`. -/
theorem borderedSpectrumMap_leiteTomeiMap_of_mem_weakInterlacingSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) {μ : Fin (n + 1) → ℝ}
    (hμ : μ ∈ WeakInterlacingSet lam) :
    borderedSpectrumMap hA (leiteTomeiMap b lam s μ) = μ := by
  let ν := strictInterlacingWitness lam
  have hν : ν ∈ StrictInterlacingSet lam := strictInterlacingWitness_mem hlam
  let tSeq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  let μSeq : ℕ → (Fin (n + 1) → ℝ) := fun m ↦ (1 - tSeq m) • μ + tSeq m • ν
  have hμ_tend : Tendsto μSeq atTop (𝓝 μ) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) • μ + t • ν) := by fun_prop
    simpa [μSeq, tSeq, Function.comp_def] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hlhs : Tendsto (fun m ↦ borderedSpectrumMap hA (leiteTomeiMap b lam s (μSeq m))) atTop
      (𝓝 (borderedSpectrumMap hA (leiteTomeiMap b lam s μ))) :=
    (((continuous_borderedSpectrumMap hA).comp
      (continuous_leiteTomeiMap b lam s)).continuousAt.tendsto).comp hμ_tend
  have heq : ∀ m : ℕ, borderedSpectrumMap hA (leiteTomeiMap b lam s (μSeq m)) = μSeq m := fun m ↦
    borderedSpectrumMap_leiteTomeiMap_of_mem_strictInterlacingSet hA hb hlam hs
      (convex_combo_mem_strictInterlacingSet hμ hν (by dsimp [tSeq]; positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)))
  exact tendsto_nhds_unique hlhs (by simpa only [heq] using hμ_tend)

private lemma eigenvaluesInc_eq_of_orthonormalBasis {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) {b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))}
    {lam : Fin m → ℝ} (hb : ∀ r, M *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : Monotone lam)
    (k : Fin (Fintype.card (Fin m))) :
    hM.eigenvaluesInc k = lam (Fin.cast (Fintype.card_fin m) k) := by
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin m).symm)
  let bRev := b.reindex e
  let lamRev : Fin (Fintype.card (Fin m)) → ℝ := fun j ↦ lam (Fin.cast (Fintype.card_fin m) j).rev
  have hlamRev_ant : Antitone lamRev := fun _ _ hij ↦
    hlam (Fin.rev_le_rev.mpr (by simpa only [Fin.le_def, Fin.val_cast] using hij))
  have hbRev : ∀ j, M.toEuclideanLin (bRev j) = (lamRev j : ℝ) • bRev j := fun j ↦ by
    apply WithLp.ofLp_injective 2
    have he_symm : e.symm j = (Fin.cast (Fintype.card_fin m) j).rev := rfl
    simp only [bRev, OrthonormalBasis.reindex_apply, he_symm, toLpLin_apply, WithLp.ofLp_smul,
      lamRev]
    exact hb _
  have heig_rev := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace bRev hlamRev_ant hbRev
  have hk := congrFun heig_rev k.rev
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀]
  have hklt : k.1 < m := by simpa using k.isLt
  simpa only [lamRev, Fin.rev_rev] using hk.trans (congrArg lam (Fin.ext (by simp; omega)))

/-- For every border pair `p`, `borderedSpectrumMap hA p` weakly interlaces `lam`. -/
theorem borderedSpectrumMap_mem_weakInterlacingSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : Monotone lam) (p : (Fin n → ℝ) × ℝ) :
    borderedSpectrumMap hA p ∈ WeakInterlacingSet lam := by
  rw [mem_weakInterlacingSet_iff]
  let hM : (symBorderMatrix A p.1 p.2).IsHermitian :=
    (isHermitian_symBorderMatrix_iff_of_trivialStar A p.1 p.2).mpr hA
  refine ⟨fun i j hij ↦ ?_, fun r ↦ ?_⟩
  · rw [borderedSpectrumMap_apply, borderedSpectrumMap_apply]
    exact hM.eigenvaluesInc_mono (by simpa using hij)
  · have hinter := isHermitian_leadingEigenvalues_interlacing hM (Nat.le_refl (n + 1)) r
    have hcongr := IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_symBorderMatrix A p.1
      p.2) (hM.leadingPrincipalSubmatrix (Nat.le_succ n)) hA
    have hself := IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_self _ _)
      (hM.leadingPrincipalSubmatrix (Nat.le_refl (n + 1))) hM
    dsimp only at hinter
    rw [hcongr, hself, eigenvaluesInc_eq_of_orthonormalBasis hA hb hlam] at hinter
    simpa only [borderedSpectrumMap_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using hinter

private lemma borderedSpectrumMap_ne_lam_of_dotProduct_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : Function.Injective lam)
    {p : (Fin n → ℝ) × ℝ} (hp : ∀ r : Fin n, p.1 ⬝ᵥ ⇑(b r) ≠ 0)
    (k : Fin (n + 1)) (r₀ : Fin n) : borderedSpectrumMap hA p k ≠ lam r₀ := by
  intro heq
  let hM : (symBorderMatrix A p.1 p.2).IsHermitian :=
    (isHermitian_symBorderMatrix_iff_of_trivialStar A p.1 p.2).mpr hA
  let w : Fin (n + 1) → ℝ := ⇑(hM.eigenvectorBasisInc k)
  have hw_ne : w ≠ 0 := fun h0 ↦
    (hM.eigenvectorBasisInc.orthonormal.ne_zero k) (WithLp.ofLp_injective 2 h0)
  have hw_eig : symBorderMatrix A p.1 p.2 *ᵥ w = lam r₀ • w := by
    have hm := hM.mulVec_eigenvectorBasisInc k
    rwa [← borderedSpectrumMap_apply hA p k, heq] at hm
  have hw_last : w (Fin.last n) = 0 := by
    have h0 := symBorderMatrix_eigenvector_proj_init hA hb p.1 p.2 (lam r₀) hw_eig r₀
    rw [sub_self, zero_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right (hp r₀)
  have hw_other : ∀ r : Fin n, r ≠ r₀ → Fin.init w ⬝ᵥ ⇑(b r) = 0 := fun r hr ↦ by
    have hr0 := symBorderMatrix_eigenvector_proj_init hA hb p.1 p.2 (lam r₀) hw_eig r
    rw [hw_last, zero_mul] at hr0
    exact (mul_eq_zero.mp hr0).resolve_left (sub_ne_zero.mpr (hlam.ne hr.symm))
  have hw_r0 : Fin.init w ⬝ᵥ ⇑(b r₀) = 0 := by
    have hlast := symBorderMatrix_eigenvector_proj_last (b := b) p.1 p.2 (lam r₀) hw_eig
    rw [hw_last, mul_zero, Finset.sum_eq_single r₀ (fun r _ hr ↦ by rw [hw_other r hr, mul_zero])
      (fun hmem ↦ absurd (Finset.mem_univ r₀) hmem)] at hlast
    exact (mul_eq_zero.mp hlast.symm).resolve_left (hp r₀)
  have hinit_zero : Fin.init w = 0 := by
    rw [← sum_dotProduct_smul_eq b (Fin.init w)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r = r₀
    · subst hr; rw [hw_r0, zero_smul]
    · rw [hw_other r hr, zero_smul]
  apply hw_ne; rw [← Fin.snoc_init_self w, hinit_zero, hw_last]
  ext i; induction i using Fin.lastCases <;> simp

/-- When `∀ r, p.1 ⬝ᵥ ⇑(b r) ≠ 0`, `borderedSpectrumMap hA p` strictly interlaces `lam`. -/
theorem borderedSpectrumMap_mem_strictInterlacingSet_of_dotProduct_ne_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {p : (Fin n → ℝ) × ℝ} (hp : ∀ r : Fin n, p.1 ⬝ᵥ ⇑(b r) ≠ 0) :
    borderedSpectrumMap hA p ∈ StrictInterlacingSet lam := by
  rw [mem_strictInterlacingSet_iff_forall]
  have hw := (mem_weakInterlacingSet_iff.mp
    (borderedSpectrumMap_mem_weakInterlacingSet hA hb hlam.monotone p)).2
  exact fun r ↦ ⟨lt_of_le_of_ne (hw r).1
      (borderedSpectrumMap_ne_lam_of_dotProduct_ne_zero hA hb hlam.injective hp r.castSucc r),
    lt_of_le_of_ne (hw r).2
      (borderedSpectrumMap_ne_lam_of_dotProduct_ne_zero hA hb hlam.injective hp r.succ r).symm⟩

theorem borderedSpectrumMap_mem_strictInterlacingSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} {p : (Fin n → ℝ) × ℝ} (hp : p ∈ OpenOrthantCylinder b s) :
    borderedSpectrumMap hA p ∈ StrictInterlacingSet lam :=
  borderedSpectrumMap_mem_strictInterlacingSet_of_dotProduct_ne_zero hA hb hlam fun r h0 ↦ by
    have hpos := mem_openOrthantCylinder_iff.mp hp r
    rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- On `OpenOrthantCylinder b s`, `leiteTomeiMap b lam s` left-inverts `borderedSpectrumMap hA`. -/
theorem leiteTomeiMap_borderedSpectrumMap_of_mem_openOrthantCylinder {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) {p : (Fin n → ℝ) × ℝ}
    (hp : p ∈ OpenOrthantCylinder b s) :
    leiteTomeiMap b lam s (borderedSpectrumMap hA p) = p := by
  have hμ := mem_strictInterlacingSet_iff.mp
    (borderedSpectrumMap_mem_strictInterlacingSet hA hb hlam hp)
  have hp' := mem_openOrthantCylinder_iff.mp hp
  have hne : ∀ r, p.1 ⬝ᵥ ⇑(b r) ≠ 0 := fun r h0 ↦ by
    have hpos := hp' r; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  let hM : (symBorderMatrix A p.1 p.2).IsHermitian :=
    (isHermitian_symBorderMatrix_iff_of_trivialStar A p.1 p.2).mpr hA
  have heig : ∀ k : Fin (Fintype.card (Fin (n + 1))),
      hM.eigenvaluesInc k = borderedSpectrumMap hA p (Fin.cast (Fintype.card_fin (n + 1)) k) :=
    fun k ↦ by rw [borderedSpectrumMap_apply]; congr 1
  obtain ⟨hh_eq, ha_eq, -⟩ := eq_symBorderMatrix_of_eigenvaluesInc_eq hA hb hlam.injective
    hμ.1.injective (borderedSpectrumMap_ne_lam_of_dotProduct_ne_zero hA hb hlam.injective hne)
    hs hM heig (fun r ↦ (hp' r).le)
  rw [leiteTomeiMap_apply]; exact Prod.ext ha_eq.symm hh_eq.symm

/-- Closed-orthant left inverse: for every `p ∈ ClosedOrthantCylinder b s`,
`leiteTomeiMap b lam s (borderedSpectrumMap hA p) = p`. -/
theorem leiteTomeiMap_borderedSpectrumMap_of_mem_closedOrthantCylinder {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) {p : (Fin n → ℝ) × ℝ}
    (hp : p ∈ ClosedOrthantCylinder b s) :
    leiteTomeiMap b lam s (borderedSpectrumMap hA p) = p := by
  have hp' := mem_closedOrthantCylinder_iff.mp hp
  let dir : Fin n → ℝ := ∑ j : Fin n, s j • ⇑(b j)
  let pSeq : ℕ → (Fin n → ℝ) × ℝ := fun m ↦ (p.1 + (1 / ((m : ℝ) + 1)) • dir, p.2)
  have hp_tend : Tendsto pSeq atTop (𝓝 p) := by
    have hcont : Continuous (fun t : ℝ ↦ (p.1 + t • dir, p.2)) := by fun_prop
    simpa [pSeq, Function.comp_def] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hlhs : Tendsto (fun m ↦ leiteTomeiMap b lam s (borderedSpectrumMap hA (pSeq m))) atTop
      (𝓝 (leiteTomeiMap b lam s (borderedSpectrumMap hA p))) :=
    (((continuous_leiteTomeiMap b lam s).comp
      (continuous_borderedSpectrumMap hA)).continuousAt.tendsto).comp hp_tend
  have heq : ∀ m : ℕ, leiteTomeiMap b lam s (borderedSpectrumMap hA (pSeq m)) = pSeq m := fun m ↦ by
    refine leiteTomeiMap_borderedSpectrumMap_of_mem_openOrthantCylinder hA hb hlam hs ?_
    rw [mem_openOrthantCylinder_iff]; intro r
    have hdir_dot : dir ⬝ᵥ ⇑(b r) = s r := by
      simp only [dir, sum_dotProduct, smul_dotProduct, smul_eq_mul,
        orthonormalBasis_dotProduct_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hp_dot : (pSeq m).1 ⬝ᵥ ⇑(b r) = p.1 ⬝ᵥ ⇑(b r) + (1 / ((m : ℝ) + 1)) * s r := by
      simp only [pSeq, add_dotProduct, smul_dotProduct, smul_eq_mul, hdir_dot]
    calc 0 < s r * (p.1 ⬝ᵥ ⇑(b r)) + (1 / ((m : ℝ) + 1)) :=
          add_pos_of_nonneg_of_pos (hp' r) (by positivity)
      _ = s r * (p.1 ⬝ᵥ ⇑(b r)) + (1 / ((m : ℝ) + 1)) * (s r ^ 2) := by rw [hs r, mul_one]
      _ = s r * ((pSeq m).1 ⬝ᵥ ⇑(b r)) := by rw [hp_dot]; ring
  exact tendsto_nhds_unique hlhs (by simpa only [heq] using hp_tend)

/-- Existence and uniqueness of the bordered completion in `ClosedOrthantCylinder b s` for any
weakly interlacing target spectrum `μ ∈ WeakInterlacingSet lam`. -/
theorem existsUnique_closedOrthantCylinder_of_mem_weakInterlacingSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) {μ : Fin (n + 1) → ℝ}
    (hμ : μ ∈ WeakInterlacingSet lam) :
    ∃! p : (Fin n → ℝ) × ℝ, p ∈ ClosedOrthantCylinder b s ∧ borderedSpectrumMap hA p = μ := by
  refine ⟨leiteTomeiMap b lam s μ,
    ⟨leiteTomeiMap_mem_closedOrthantCylinder b lam hs μ,
      borderedSpectrumMap_leiteTomeiMap_of_mem_weakInterlacingSet hA hb hlam hs hμ⟩, ?_⟩
  rintro p ⟨hp, rfl⟩
  exact (leiteTomeiMap_borderedSpectrumMap_of_mem_closedOrthantCylinder hA hb hlam hs hp).symm

/-- Global Leite–Tomei homeomorphism between `WeakInterlacingSet lam` and its image
`ClosedOrthantCylinder b s`. -/
noncomputable def leiteTomeiClosedHomeomorph {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) :
    WeakInterlacingSet lam ≃ₜ ClosedOrthantCylinder b s where
  toFun μ := ⟨leiteTomeiMap b lam s μ.1, leiteTomeiMap_mem_closedOrthantCylinder b lam hs μ.1⟩
  invFun p := ⟨borderedSpectrumMap hA p.1,
    borderedSpectrumMap_mem_weakInterlacingSet hA hb hlam.monotone p.1⟩
  left_inv μ := Subtype.ext
    (borderedSpectrumMap_leiteTomeiMap_of_mem_weakInterlacingSet hA hb hlam hs μ.2)
  right_inv p := Subtype.ext
    (leiteTomeiMap_borderedSpectrumMap_of_mem_closedOrthantCylinder hA hb hlam hs p.2)
  continuous_toFun :=
    ((continuous_leiteTomeiMap b lam s).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_borderedSpectrumMap hA).comp continuous_subtype_val).subtype_mk _

@[simp] theorem leiteTomeiClosedHomeomorph_apply_coe {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) (μ : WeakInterlacingSet lam) :
    (leiteTomeiClosedHomeomorph hA hb hlam hs μ : (Fin n → ℝ) × ℝ) =
      leiteTomeiMap b lam s μ.1 := by rfl

@[simp] theorem leiteTomeiClosedHomeomorph_symm_apply_coe {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) (p : ClosedOrthantCylinder b s) :
    ((leiteTomeiClosedHomeomorph hA hb hlam hs).symm p : Fin (n + 1) → ℝ) =
      borderedSpectrumMap hA p.1 := by rfl

/-- The image of `WeakInterlacingSet lam` under `leiteTomeiMap b lam s` equals
`ClosedOrthantCylinder b s`. -/
theorem image_leiteTomeiMap_weakInterlacingSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) :
    leiteTomeiMap b lam s '' WeakInterlacingSet lam = ClosedOrthantCylinder b s := by
  ext p
  refine ⟨fun ⟨μ, _, heq⟩ ↦ heq ▸ leiteTomeiMap_mem_closedOrthantCylinder b lam hs μ, fun hp ↦ ?_⟩
  exact ⟨borderedSpectrumMap hA p, borderedSpectrumMap_mem_weakInterlacingSet hA hb hlam.monotone p,
    leiteTomeiMap_borderedSpectrumMap_of_mem_closedOrthantCylinder hA hb hlam hs hp⟩

end WeakRealizationAndClosedHomeomorph

/-! ### 3. Open Orthant Homeomorphism and Smooth (`C^∞`) Diffeomorphism -/

section SmoothDiffeomorphism

/-- `StrictInterlacingSet lam` is open in `Fin (n + 1) → ℝ`. -/
theorem isOpen_strictInterlacingSet {n : ℕ} (lam : Fin n → ℝ) :
    IsOpen (StrictInterlacingSet lam) := by
  have heq : StrictInterlacingSet lam =
      ⋂ r : Fin n, ({μ : Fin (n + 1) → ℝ | μ r.castSucc < lam r} ∩
        {μ : Fin (n + 1) → ℝ | lam r < μ r.succ}) := by
    ext μ; rw [mem_strictInterlacingSet_iff_forall]
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  exact isOpen_iInter_of_finite fun r ↦
    (isOpen_lt (continuous_apply r.castSucc) continuous_const).inter
      (isOpen_lt continuous_const (continuous_apply r.succ))

/-- `OpenOrthantCylinder b s` is open in `(Fin n → ℝ) × ℝ`. -/
theorem isOpen_openOrthantCylinder {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (s : Fin n → ℝ) :
    IsOpen (OpenOrthantCylinder b s) := by
  have heq : OpenOrthantCylinder b s =
      ⋂ r : Fin n, {p : (Fin n → ℝ) × ℝ | 0 < s r * (p.1 ⬝ᵥ ⇑(b r))} := by
    ext p; simp [mem_openOrthantCylinder_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun r ↦ isOpen_lt continuous_const ?_
  simp only [dotProduct]
  exact continuous_const.mul (continuous_sum_finset _ fun i _ ↦ by fun_prop)

/-- On `StrictInterlacingSet lam`, `leiteTomeiMap b lam s` maps into `OpenOrthantCylinder b s`. -/
theorem leiteTomeiMap_mem_openOrthantCylinder {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) {μ : Fin (n + 1) → ℝ}
    (hμ : μ ∈ StrictInterlacingSet lam) :
    leiteTomeiMap b lam s μ ∈ OpenOrthantCylinder b s := by
  rw [mem_strictInterlacingSet_iff] at hμ; rw [mem_openOrthantCylinder_iff]; intro r
  rw [leiteTomeiMap_apply, borderedOffDiag_dotProduct, ← mul_assoc, ← sq, hs r, one_mul]
  exact Real.sqrt_pos.mpr (nodalProd_div_nodalEraseProd_neg_pos hlam hμ.1 hμ.2 r)

/-- Open-orthant Leite–Tomei homeomorphism between `StrictInterlacingSet lam` and
`OpenOrthantCylinder b s`. -/
noncomputable def leiteTomeiOpenHomeomorph {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) :
    StrictInterlacingSet lam ≃ₜ OpenOrthantCylinder b s where
  toFun μ := ⟨leiteTomeiMap b lam s μ.1, leiteTomeiMap_mem_openOrthantCylinder b hlam hs μ.2⟩
  invFun p := ⟨borderedSpectrumMap hA p.1,
    borderedSpectrumMap_mem_strictInterlacingSet hA hb hlam p.2⟩
  left_inv μ := Subtype.ext
    (borderedSpectrumMap_leiteTomeiMap_of_mem_strictInterlacingSet hA hb hlam hs μ.2)
  right_inv p := Subtype.ext
    (leiteTomeiMap_borderedSpectrumMap_of_mem_openOrthantCylinder hA hb hlam hs p.2)
  continuous_toFun :=
    ((continuous_leiteTomeiMap b lam s).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_borderedSpectrumMap hA).comp continuous_subtype_val).subtype_mk _

@[simp] theorem leiteTomeiOpenHomeomorph_apply_coe {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) (μ : StrictInterlacingSet lam) :
    (leiteTomeiOpenHomeomorph hA hb hlam hs μ : (Fin n → ℝ) × ℝ) =
      leiteTomeiMap b lam s μ.1 := by rfl

@[simp] theorem leiteTomeiOpenHomeomorph_symm_apply_coe {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) (p : OpenOrthantCylinder b s) :
    ((leiteTomeiOpenHomeomorph hA hb hlam hs).symm p : Fin (n + 1) → ℝ) =
      borderedSpectrumMap hA p.1 := by rfl

private lemma contDiffAt_prod_finset {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (s : Finset ι) {f : ι → E → ℝ} {x₀ : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ m (f i) x₀) : ContDiffAt ℝ m (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const (c := (1 : ℝ))
  | insert a t ha ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x from
      funext fun _ ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `leiteTomeiMap b lam s` is `ContDiffAt ℝ m` at every `μ₀ ∈ StrictInterlacingSet lam`. -/
theorem contDiffAt_leiteTomeiMap {n : ℕ} {m : WithTop ℕ∞}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} (hlam : StrictMono lam) (s : Fin n → ℝ)
    {μ₀ : Fin (n + 1) → ℝ} (hμ₀ : μ₀ ∈ StrictInterlacingSet lam) :
    ContDiffAt ℝ m (leiteTomeiMap b lam s) μ₀ := by
  have hμ₀' := mem_strictInterlacingSet_iff.mp hμ₀
  let proj_clm : Fin (n + 1) → ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) := ContinuousLinearMap.proj
  have h1 : ContDiffAt ℝ m (fun μ : Fin (n + 1) → ℝ ↦ borderedOffDiag b lam μ s) μ₀ := by
    rw [contDiffAt_pi]; intro i
    have hcoord : (fun μ : Fin (n + 1) → ℝ ↦ borderedOffDiag b lam μ s i) = fun μ ↦ ∑ r : Fin n,
        (s r * Real.sqrt (-(nodalProd μ (lam r) / nodalEraseProd lam r (lam r)))) * ⇑(b r) i := by
      ext μ; simp [borderedOffDiag_def]
    rw [hcoord]
    refine ContDiffAt.sum fun r _ ↦ ContDiffAt.mul ?_ contDiffAt_const
    let g : (Fin (n + 1) → ℝ) → ℝ :=
      fun μ ↦ -(nodalProd μ (lam r) / nodalEraseProd lam r (lam r))
    have hg_smooth : ContDiffAt ℝ m g μ₀ := by
      dsimp only [g]; simp only [nodalProd_def, div_eq_mul_inv]
      refine ContDiffAt.neg (ContDiffAt.mul ?_ contDiffAt_const)
      exact contDiffAt_prod_finset _ fun k _ ↦
        contDiffAt_const.sub (proj_clm k).contDiff.contDiffAt
    have hg_pos : 0 < g μ₀ := nodalProd_div_nodalEraseProd_neg_pos hlam hμ₀'.1 hμ₀'.2 r
    exact contDiffAt_const.mul ((Real.contDiffAt_sqrt hg_pos.ne').comp μ₀ hg_smooth)
  have h2 : ContDiffAt ℝ m (fun μ : Fin (n + 1) → ℝ ↦ borderedDiag lam μ) μ₀ := by
    simp only [borderedDiag_def]
    exact (ContDiffAt.sum fun k _ ↦ (proj_clm k).contDiff.contDiffAt).sub contDiffAt_const
  rw [leiteTomeiMap_def b lam s]
  exact h1.prodMk h2

/-- `leiteTomeiMap b lam s` is `ContDiffOn ℝ m` on `StrictInterlacingSet lam` for every `m`. -/
theorem contDiffOn_leiteTomeiMap {n : ℕ} (m : WithTop ℕ∞)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} (hlam : StrictMono lam) (s : Fin n → ℝ) :
    ContDiffOn ℝ m (leiteTomeiMap b lam s) (StrictInterlacingSet lam) :=
  fun _ hμ₀ ↦ (contDiffAt_leiteTomeiMap b hlam s hμ₀).contDiffWithinAt

private lemma strictInterlacing_ne_lam {n : ℕ} {lam : Fin n → ℝ} {μ : Fin (n + 1) → ℝ}
    (hμ : μ ∈ StrictInterlacingSet lam) (k : Fin (n + 1)) (r : Fin n) : μ k ≠ lam r := by
  have hμ' := mem_strictInterlacingSet_iff.mp hμ
  rcases le_or_gt k.1 r.1 with hle | hgt
  · exact ((hμ'.1.monotone (show k ≤ r.castSucc from hle)).trans_lt (hμ'.2 r).1).ne
  · exact ((hμ'.2 r).2.trans_le (hμ'.1.monotone (show r.succ ≤ k from hgt))).ne'

private lemma fderiv_leiteTomeiMap_injective {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} (hlam : StrictMono lam) {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1)
    {μ₀ : Fin (n + 1) → ℝ} (hμ₀ : μ₀ ∈ StrictInterlacingSet lam) :
    Function.Injective (fderiv ℝ (leiteTomeiMap b lam s) μ₀) := by
  let F := leiteTomeiMap b lam s
  let L := fderiv ℝ F μ₀
  have hF : HasFDerivAt F L μ₀ :=
    ((contDiffAt_leiteTomeiMap (m := ∞) b hlam s hμ₀).differentiableAt (by simp)).hasFDerivAt
  intro v₁ v₂ hv_eq
  rw [← sub_eq_zero]; set v := v₁ - v₂
  have hLv : L v = 0 := by dsimp [v, L]; rw [map_sub, hv_eq, sub_self]
  ext k; change v k = 0
  let γ : ℝ → (Fin (n + 1) → ℝ) := fun t ↦ μ₀ + t • v
  have hγ_cont : Continuous γ := by fun_prop
  have hγ : HasDerivAt γ v 0 := by
    simpa only [γ, one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add μ₀
  have hFγ : HasDerivAt (F ∘ γ) 0 0 :=
    hLv ▸ hF.comp_hasDerivAt_of_eq 0 hγ (by simp [γ])
  have hhγ : HasDerivAt (fun t ↦ (F (γ t)).2) 0 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', map_zero] using
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt 0 hFγ
  let xi : Fin n → ℝ → ℝ := fun r t ↦ (F (γ t)).1 ⬝ᵥ ⇑(b r)
  have hxi_sq : ∀ r : Fin n, HasDerivAt (fun t ↦ (xi r t) ^ 2) 0 0 := fun r ↦ by
    let clm : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ :=
      ∑ i : Fin n, (⇑(b r) i) •
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)
    have hclm_eq : xi r = clm ∘ (F ∘ γ) := by
      ext t
      simp only [xi, clm, Function.comp_apply, sum_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', smul_eq_mul, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hxi0 : HasDerivAt (xi r) 0 0 := by
      rw [hclm_eq]; simpa only [map_zero] using clm.hasFDerivAt.comp_hasDerivAt 0 hFγ
    simpa [sq] using hxi0.fun_mul hxi0
  let sec_t : ℝ → ℝ := fun t ↦ γ t k - (F (γ t)).2 - ∑ r : Fin n, (xi r t) ^ 2 / (γ t k - lam r)
  have hsec_zero : sec_t =ᶠ[𝓝 0] 0 := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ StrictInterlacingSet lam :=
      hγ_cont.continuousAt.preimage_mem_nhds
        (by simpa [γ] using (isOpen_strictInterlacingSet lam).mem_nhds hμ₀)
    filter_upwards [hmem] with t ht
    have ht' := mem_strictInterlacingSet_iff.mp ht
    change γ t k - (F (γ t)).2 - ∑ r : Fin n, (xi r t) ^ 2 / (γ t k - lam r) = 0
    have hsq : ∀ r : Fin n,
        (xi r t) ^ 2 = -(nodalProd (γ t) (lam r) / nodalEraseProd lam r (lam r)) := fun r ↦ by
      dsimp only [xi, F]
      rw [leiteTomeiMap_apply, borderedOffDiag_dotProduct, mul_pow, hs r, one_mul,
        Real.sq_sqrt (nodalProd_div_nodalEraseProd_neg_pos hlam ht'.1 ht'.2 r).le]
    simp_rw [hsq]
    have hcons := secular_consistency_of_interlacing hlam.injective ht'.1.injective
      (strictInterlacing_ne_lam ht) k
    have hh : (F (γ t)).2 = borderedDiag lam (γ t) := by simp [F]
    rw [hh]; linarith
  have hsec0 : HasDerivAt sec_t 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hsec_zero
  have hγk : HasDerivAt (fun t ↦ γ t k) (v k) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hterm : ∀ r : Fin n, HasDerivAt (fun t ↦ (xi r t) ^ 2 / (γ t k - lam r))
      ((0 * (μ₀ k - lam r) - (xi r 0) ^ 2 * v k) / (μ₀ k - lam r) ^ 2) 0 := fun r ↦ by
    have hden : HasDerivAt (fun t ↦ γ t k - lam r) (v k) 0 := hγk.sub_const (lam r)
    have hden0 : γ 0 k - lam r = μ₀ k - lam r := by simp [γ]
    have hne : γ 0 k - lam r ≠ 0 := hden0 ▸ sub_ne_zero.mpr (strictInterlacing_ne_lam hμ₀ k r)
    simpa only [hden0] using (hxi_sq r).fun_div hden hne
  have hsec_d : HasDerivAt sec_t
      (v k - 0 - ∑ r : Fin n, ((0 * (μ₀ k - lam r) - (xi r 0) ^ 2 * v k) / (μ₀ k - lam r) ^ 2))
      0 := (hγk.sub hhγ).sub (HasDerivAt.fun_sum fun r _ ↦ hterm r)
  have heq0 := hsec_d.unique hsec0
  have hlin : v k - 0 - ∑ r : Fin n,
      ((0 * (μ₀ k - lam r) - (xi r 0) ^ 2 * v k) / (μ₀ k - lam r) ^ 2) =
      (1 + ∑ r : Fin n, (xi r 0) ^ 2 / (μ₀ k - lam r) ^ 2) * v k := by
    rw [sub_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib, one_add_mul, Finset.sum_mul]
    exact congrArg (v k + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hlin] at heq0
  have hpos : 0 < 1 + ∑ r : Fin n, (xi r 0) ^ 2 / (μ₀ k - lam r) ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (mul_eq_zero.mp heq0).resolve_left hpos.ne'

/-- At every `μ₀ ∈ StrictInterlacingSet lam`, `leiteTomeiMap b lam s` has an invertible strict
Fréchet derivative `e : (Fin (n + 1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ)`. -/
theorem exists_continuousLinearEquiv_hasStrictFDerivAt_leiteTomeiMap {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} (hlam : StrictMono lam) {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1)
    {μ₀ : Fin (n + 1) → ℝ} (hμ₀ : μ₀ ∈ StrictInterlacingSet lam) :
    ∃ e : (Fin (n + 1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ),
      HasStrictFDerivAt (leiteTomeiMap b lam s)
        (e : (Fin (n + 1) → ℝ) →L[ℝ] ((Fin n → ℝ) × ℝ)) μ₀ := by
  let F := leiteTomeiMap b lam s
  let L : (Fin (n + 1) → ℝ) →L[ℝ] ((Fin n → ℝ) × ℝ) := fderiv ℝ F μ₀
  have hinj : Function.Injective L.toLinearMap := fderiv_leiteTomeiMap_injective b hlam hs hμ₀
  have hfin : Module.finrank ℝ (Fin (n + 1) → ℝ) = Module.finrank ℝ ((Fin n → ℝ) × ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  have hsurj : Function.Surjective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  let e : (Fin (n + 1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : (e : (Fin (n + 1) → ℝ) →L[ℝ] ((Fin n → ℝ) × ℝ)) = L := DFunLike.ext _ _ fun _ ↦ rfl
  have hcont : ContDiffAt ℝ ∞ F μ₀ := contDiffAt_leiteTomeiMap b hlam s hμ₀
  have hf : HasFDerivAt F L μ₀ := (hcont.differentiableAt (by simp)).hasFDerivAt
  exact ⟨e, he.symm ▸ hcont.hasStrictFDerivAt hf (by simp)⟩

/-- At every `p₀ ∈ OpenOrthantCylinder b s`, `borderedSpectrumMap hA` is `ContDiffAt ℝ m` for all
`m : WithTop ℕ∞` via the inverse function theorem. -/
theorem contDiffAt_borderedSpectrumMap {n : ℕ} {m : WithTop ℕ∞}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1)
    {p₀ : (Fin n → ℝ) × ℝ} (hp₀ : p₀ ∈ OpenOrthantCylinder b s) :
    ContDiffAt ℝ m (borderedSpectrumMap hA) p₀ := by
  by_cases hm : m = 0
  · subst hm
    exact contDiffAt_zero.mpr ⟨Set.univ, Filter.univ_mem,
      (continuous_borderedSpectrumMap hA).continuousOn⟩
  · let F := leiteTomeiMap b lam s
    let μ₀ := borderedSpectrumMap hA p₀
    have hμ₀ : μ₀ ∈ StrictInterlacingSet lam :=
      borderedSpectrumMap_mem_strictInterlacingSet hA hb hlam hp₀
    have hFp₀ : F μ₀ = p₀ :=
      leiteTomeiMap_borderedSpectrumMap_of_mem_openOrthantCylinder hA hb hlam hs hp₀
    obtain ⟨e, hsf⟩ := exists_continuousLinearEquiv_hasStrictFDerivAt_leiteTomeiMap b hlam hs hμ₀
    have hf : ContDiffAt ℝ m F μ₀ := contDiffAt_leiteTomeiMap b hlam s hμ₀
    have hf' : HasFDerivAt F (e : (Fin (n + 1) → ℝ) →L[ℝ] ((Fin n → ℝ) × ℝ)) μ₀ := hsf.hasFDerivAt
    have hsf_m := hf.hasStrictFDerivAt hf' hm
    have hg : ∀ᶠ μ in 𝓝 μ₀, borderedSpectrumMap hA (F μ) = μ := by
      filter_upwards [(isOpen_strictInterlacingSet lam).mem_nhds hμ₀] with μ hμ
      exact borderedSpectrumMap_leiteTomeiMap_of_mem_strictInterlacingSet hA hb hlam hs hμ
    rw [← hFp₀]
    exact (hf.to_localInverse hf' hm).congr_of_eventuallyEq (hsf_m.localInverse_unique hg)

/-- `borderedSpectrumMap hA` is `ContDiffOn ℝ m` on `OpenOrthantCylinder b s` for every `m`
(including `C^∞` for `m = ∞` and real-analytic `C^ω` for `m = ⊤`). -/
theorem contDiffOn_borderedSpectrumMap {n : ℕ} (m : WithTop ℕ∞)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) :
    ContDiffOn ℝ m (borderedSpectrumMap hA) (OpenOrthantCylinder b s) :=
  fun _ hp₀ ↦ (contDiffAt_borderedSpectrumMap hA hb hlam hs hp₀).contDiffWithinAt

end SmoothDiffeomorphism

/-! ### 4. Concrete `n = 2` Non-Vacuity Witness -/

section Witness

/-- Concrete `n = 2` non-vacuity witness on `A = symTridiag 2 0 (fun _ ↦ 1)` (`lam = ![-1, 1]`):
verifies both the strictly-interlacing point `μ = ![-2, 0, 2]` (mapping smoothly to
`(![0, √3], 0) ∈ OpenOrthantCylinder b s`) and the boundary weakly-interlacing point
`μWeak = ![-1, 0, 1]` (mapping continuously to `(0, 0) ∈ ClosedOrthantCylinder b s`). -/
theorem leiteTomei_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := symTridiag 2 0 (fun _ ↦ 1)
    let hA : A.IsHermitian := isHermitian_symTridiag 2 0 (fun _ ↦ 1)
    let lam : Fin 2 → ℝ := ![-1, 1]
    let s : Fin 2 → ℝ := fun _ ↦ 1
    let μ : Fin 3 → ℝ := ![-2, 0, 2]
    let μWeak : Fin 3 → ℝ := ![-1, 0, 1]
    ∃ b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) ∧ StrictMono lam ∧ (∀ r, s r ^ 2 = 1) ∧
      μ ∈ StrictInterlacingSet lam ∧ leiteTomeiMap b lam s μ = (![0, Real.sqrt 3], 0) ∧
      (![0, Real.sqrt 3], (0 : ℝ)) ∈ OpenOrthantCylinder b s ∧
      borderedSpectrumMap hA (![0, Real.sqrt 3], 0) = μ ∧
      μWeak ∈ WeakInterlacingSet lam ∧ μWeak ∉ StrictInterlacingSet lam ∧
      leiteTomeiMap b lam s μWeak = (0, 0) ∧ borderedSpectrumMap hA (0, 0) = μWeak := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := symTridiag 2 0 (fun _ ↦ 1)
  let hA : A.IsHermitian := isHermitian_symTridiag 2 0 (fun _ ↦ 1)
  let lam : Fin 2 → ℝ := ![-1, 1]
  let s : Fin 2 → ℝ := fun _ ↦ 1
  let μ : Fin 3 → ℝ := ![-2, 0, 2]
  let μWeak : Fin 3 → ℝ := ![-1, 0, 1]
  let invSqrt2 : ℝ := (Real.sqrt 2)⁻¹
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun r ↦
    if r = 0 then WithLp.toLp 2 ![-invSqrt2, invSqrt2] else WithLp.toLp 2 ![invSqrt2, invSqrt2]
  have hsq2 : invSqrt2 * invSqrt2 = 2⁻¹ := by
    dsimp [invSqrt2]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have horth : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    fin_cases i <;> fin_cases j <;> simp [u, dotProduct, Fin.sum_univ_two, hsq2] <;> ring
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range u) :=
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := OrthonormalBasis.mk horth hspan
  have hb_coe : ∀ r, ⇑(b r) = ⇑(u r) := fun r ↦ by dsimp [b]; rw [OrthonormalBasis.coe_mk]
  have hb : ∀ r : Fin 2, A *ᵥ ⇑(b r) = lam r • ⇑(b r) := fun r ↦ by
    rw [hb_coe]; ext i
    fin_cases r <;> fin_cases i <;>
      simp [A, u, lam, symTridiag_def, mulVec, dotProduct, Fin.sum_univ_two]
  have hlam : StrictMono lam := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hs : ∀ r : Fin 2, s r ^ 2 = 1 := fun _ ↦ by norm_num [s]
  have hμ : μ ∈ StrictInterlacingSet lam := by
    rw [mem_strictInterlacingSet_iff_forall]; intro r; fin_cases r <;> norm_num [μ, lam]
  have hμWeak : μWeak ∈ WeakInterlacingSet lam := by
    rw [mem_weakInterlacingSet_iff_forall]; intro r; fin_cases r <;> norm_num [μWeak, lam]
  have hμWeak_not : μWeak ∉ StrictInterlacingSet lam := by
    rw [mem_strictInterlacingSet_iff_forall]
    intro h; have h0 := (h 0).1; norm_num [μWeak, lam] at h0
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hmap_μ : leiteTomeiMap b lam s μ = (![0, Real.sqrt 3], 0) := by
    rw [leiteTomeiMap_apply]
    refine Prod.ext ?_ (by simp [borderedDiag_def, Fin.sum_univ_three, Fin.sum_univ_two, μ, lam])
    ext i; rw [borderedOffDiag_def, Fin.sum_univ_two, hb_coe 0, hb_coe 1]
    have hn0 : -(nodalProd μ (lam 0) / nodalEraseProd lam 0 (lam 0)) = 3 / 2 := by
      rw [nodalProd_def, nodalEraseProd_def, Fin.prod_univ_three, he0, Finset.prod_singleton]
      norm_num [μ, lam]
    have hn1 : -(nodalProd μ (lam 1) / nodalEraseProd lam 1 (lam 1)) = 3 / 2 := by
      rw [nodalProd_def, nodalEraseProd_def, Fin.prod_univ_three, he1, Finset.prod_singleton]
      norm_num [μ, lam]
    rw [hn0, hn1]; fin_cases i
    · simp [u, s]
    · suffices Real.sqrt 3 / Real.sqrt 2 * (Real.sqrt 2)⁻¹ +
          Real.sqrt 3 / Real.sqrt 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 3 by simpa [u, s, invSqrt2]
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := hsq2
      rw [div_eq_mul_inv, mul_assoc, h2]; ring
  have hmap_weak : leiteTomeiMap b lam s μWeak = (0, 0) := by
    rw [leiteTomeiMap_apply]
    refine Prod.ext ?_
      (by simp [borderedDiag_def, Fin.sum_univ_three, Fin.sum_univ_two, μWeak, lam])
    ext i; rw [borderedOffDiag_def, Fin.sum_univ_two]
    have hz0 : nodalProd μWeak (lam 0) = 0 := by
      simp [nodalProd_def, Fin.prod_univ_three, μWeak, lam]
    have hz1 : nodalProd μWeak (lam 1) = 0 := by
      simp [nodalProd_def, Fin.prod_univ_three, μWeak, lam]
    simp [hz0, hz1]
  exact ⟨b, hb, hlam, hs, hμ, hmap_μ,
    hmap_μ ▸ leiteTomeiMap_mem_openOrthantCylinder b hlam hs hμ,
    hmap_μ ▸ borderedSpectrumMap_leiteTomeiMap_of_mem_strictInterlacingSet hA hb hlam hs hμ,
    hμWeak, hμWeak_not, hmap_weak,
    hmap_weak ▸ borderedSpectrumMap_leiteTomeiMap_of_mem_weakInterlacingSet hA hb hlam hs hμWeak⟩

end Witness

end Papers.arxiv_2106_01819
