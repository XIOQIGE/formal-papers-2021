module

/- Source paper attribution (adapted work):
   Title: "Semicomplete Arithmetic Sequences, Division of Hypercubes, and the Pell Constant"
   Author: Zachary Hoelscher
   Source: arXiv:2102.07083 (arXiv:2102.07083v1, https://arxiv.org/abs/2102.07083);
   The PUMP Journal of Undergraduate Research, 4 (2021), 108-116.
   Copyright (c) 2021 Zachary Hoelscher. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without
   warranties per Section 5 of CC BY 4.0).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the
   source paper; attribution does not imply endorsement by the original author. -/

public import PaperLib.Geometry.HyperplaneArrangement.Regions

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Geometry of Hypercube Division by Hyperplanes (`arXiv:2102.07083v1`)

Geometric hypercube-cutting model and Buck/Vandermonde exact piece-count formula from Sections 1
and 3 of Zachary Hoelscher, *Semicomplete Arithmetic Sequences, Division of Hypercubes, and the Pell
Constant* (`arXiv:2102.07083v1`): open/closed cut complements, strict sign cells, closed-polytope
decomposition of `[0, 1]^M`, and `hypercubePieces M N = ∑ k ∈ range (M + 1), (N - 1).choose k`.
-/

public section

namespace Papers.arxiv_2102_07083

open scoped Finset
open HyperplaneArrangement

/-! ### 1. Closed and Open Unit Hypercubes -/

/-- The closed `M`-dimensional unit hypercube `[0, 1]^M` in `Fin M → ℝ`. -/
def unitHypercube (M : ℕ) : Set (Fin M → ℝ) := Set.Icc 0 1
/-- Definitional equality for `unitHypercube`. -/
theorem unitHypercube_def (M : ℕ) : unitHypercube M = Set.Icc 0 1 := by rfl
/-- Coordinatewise membership characterization of `unitHypercube M`. -/
@[simp, grind =]
theorem mem_unitHypercube_iff {M : ℕ} {x : Fin M → ℝ} :
    x ∈ unitHypercube M ↔ ∀ i : Fin M, 0 ≤ x i ∧ x i ≤ 1 := by
  simp only [unitHypercube_def, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, forall_and]

private lemma convex_unitHypercube (M : ℕ) : Convex ℝ (unitHypercube M) := convex_Icc 0 1

/-- The open `M`-dimensional unit hypercube `(0, 1)^M` in `Fin M → ℝ`. -/
def openUnitHypercube (M : ℕ) : Set (Fin M → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo 0 1
/-- Definitional equality for `openUnitHypercube`. -/
theorem openUnitHypercube_def (M : ℕ) :
    openUnitHypercube M = Set.pi Set.univ fun _ ↦ Set.Ioo 0 1 := by rfl
/-- Coordinatewise membership characterization of `openUnitHypercube M`. -/
@[simp, grind =]
theorem mem_openUnitHypercube_iff {M : ℕ} {x : Fin M → ℝ} :
    x ∈ openUnitHypercube M ↔ ∀ i : Fin M, 0 < x i ∧ x i < 1 := by simp [openUnitHypercube_def]

/-- The open unit hypercube `(0, 1)^M` is open in `Fin M → ℝ`. -/
theorem isOpen_openUnitHypercube (M : ℕ) : IsOpen (openUnitHypercube M) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
/-- The open unit hypercube `(0, 1)^M` is convex over `ℝ`. -/
theorem convex_openUnitHypercube (M : ℕ) : Convex ℝ (openUnitHypercube M) :=
  convex_pi fun _ _ ↦ convex_Ioo 0 1
/-- The open unit hypercube `(0, 1)^M` is nonempty (witnessed by `(1/2, ..., 1/2)`). -/
theorem nonempty_openUnitHypercube (M : ℕ) : (openUnitHypercube M).Nonempty :=
  ⟨fun _ ↦ 1 / 2, by simp; norm_num⟩

/-- The topological closure of `(0, 1)^M` is `[0, 1]^M`. -/
theorem closure_openUnitHypercube (M : ℕ) : closure (openUnitHypercube M) = unitHypercube M := by
  rw [openUnitHypercube_def, closure_pi_set, unitHypercube_def, ← Set.pi_univ_Icc]
  exact Set.pi_congr rfl fun _ _ ↦ by simp [closure_Ioo (zero_ne_one' ℝ)]

/-- The topological interior of `[0, 1]^M` is `(0, 1)^M`. -/
theorem interior_unitHypercube (M : ℕ) : interior (unitHypercube M) = openUnitHypercube M := by
  rw [unitHypercube_def, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ, openUnitHypercube_def]
  exact Set.pi_congr rfl fun _ _ ↦ interior_Icc

/-! ### 2. Genuine Arrangements, Cut Complements, and Strict Sign Cells -/

/-- An indexed family `A` on `Fin M → ℝ` is genuine if every normal `(A i).1` is nonzero. -/
def IsGenuineArrangement {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Prop :=
  ∀ i : Fin n, (A i).1 ≠ 0
/-- Definitional equality for `IsGenuineArrangement`. -/
theorem isGenuineArrangement_def {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    IsGenuineArrangement A = ∀ i : Fin n, (A i).1 ≠ 0 := by rfl
/-- Pointwise characterization of `IsGenuineArrangement`. -/
@[simp, grind =]
theorem isGenuineArrangement_iff {M n : ℕ} {A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ} :
    IsGenuineArrangement A ↔ ∀ i : Fin n, (A i).1 ≠ 0 := by rfl

/-- Open complement in `(0, 1)^M` obtained by removing all `{x | eval (A i) x = 0}`. -/
def hypercubeCutComplement {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Set (Fin M → ℝ) :=
  openUnitHypercube M \ ⋃ i : Fin n, {x : Fin M → ℝ | eval (A i) x = 0}
/-- Definitional equality for `hypercubeCutComplement`. -/
theorem hypercubeCutComplement_def {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    hypercubeCutComplement A =
      openUnitHypercube M \ ⋃ i : Fin n, {x : Fin M → ℝ | eval (A i) x = 0} := by rfl
/-- Membership characterization of `hypercubeCutComplement A`. -/
@[simp, grind =]
theorem mem_hypercubeCutComplement_iff {M n : ℕ} {A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ}
    {x : Fin M → ℝ} :
    x ∈ hypercubeCutComplement A ↔ x ∈ openUnitHypercube M ∧ ∀ i : Fin n, eval (A i) x ≠ 0 := by
  simp [hypercubeCutComplement_def]

/-- Closed-hypercube complement in `[0, 1]^M` removing all `{x | eval (A i) x = 0}`. -/
def closedHypercubeCutComplement {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) : Set (Fin M → ℝ) :=
  unitHypercube M \ ⋃ i : Fin n, {x : Fin M → ℝ | eval (A i) x = 0}
/-- Definitional equality for `closedHypercubeCutComplement`. -/
theorem closedHypercubeCutComplement_def {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    closedHypercubeCutComplement A =
      unitHypercube M \ ⋃ i : Fin n, {x : Fin M → ℝ | eval (A i) x = 0} := by rfl
/-- Membership characterization of `closedHypercubeCutComplement A`. -/
@[simp, grind =]
theorem mem_closedHypercubeCutComplement_iff {M n : ℕ}
    {A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ} {x : Fin M → ℝ} :
    x ∈ closedHypercubeCutComplement A ↔
      x ∈ unitHypercube M ∧ ∀ i : Fin n, eval (A i) x ≠ 0 := by
  simp [closedHypercubeCutComplement_def]

private def boxSignCell {M n : ℕ} (B : Set (Fin M → ℝ))
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) (σ : Fin n → Bool) : Set (Fin M → ℝ) :=
  {x ∈ B | ∀ i : Fin n, if σ i then 0 < eval (A i) x else eval (A i) x < 0}

/-- The open convex strict sign cell inside `(0, 1)^M` prescribed by `σ : Fin n → Bool`. -/
def strictSignCell {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (σ : Fin n → Bool) : Set (Fin M → ℝ) :=
  {x ∈ openUnitHypercube M | ∀ i : Fin n, if σ i then 0 < eval (A i) x else eval (A i) x < 0}
/-- Definitional equality for `strictSignCell`. -/
theorem strictSignCell_def {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (σ : Fin n → Bool) :
    strictSignCell A σ =
      {x ∈ openUnitHypercube M |
        ∀ i : Fin n, if σ i then 0 < eval (A i) x else eval (A i) x < 0} := by rfl
/-- Membership characterization of `strictSignCell A σ`. -/
@[simp, grind =]
theorem mem_strictSignCell_iff {M n : ℕ} {A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ}
    {σ : Fin n → Bool} {x : Fin M → ℝ} :
    x ∈ strictSignCell A σ ↔
      x ∈ openUnitHypercube M ∧
        ∀ i : Fin n, if σ i then 0 < eval (A i) x else eval (A i) x < 0 := by rfl

private lemma continuous_eval_fin {M : ℕ} (h : ((Fin M →
    ℝ) →ₗ[ℝ] ℝ) × ℝ) : Continuous (eval h) := by
  have hrep : eval h = fun x ↦ (∑ j : Fin M, x j * h.1 (Pi.single j 1)) - h.2 := by
    ext x; have hx : x = ∑ j : Fin M, x j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [eval_def]; conv_lhs => lhs; rw [hx]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hrep]; refine Continuous.sub ?_ continuous_const
  induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]; exact ((continuous_apply j).mul continuous_const).add ih

private lemma isOpen_signOrthant {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (σ : Fin n → Bool) :
    IsOpen {x : Fin M → ℝ | ∀ i : Fin n, if σ i then 0 < eval (A i) x else eval (A i) x < 0} := by
  rw [show {x : Fin M → ℝ | ∀ i : Fin n, if σ i then 0 < eval (A i) x else eval (A i) x < 0} =
    ⋂ i : Fin n, {x : Fin M → ℝ | if σ i then 0 < eval (A i) x else eval (A i) x < 0} from
    Set.ext fun x ↦ by simp]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  cases hσ : σ i
  · simpa [hσ] using isOpen_lt (continuous_eval_fin (A i)) continuous_const
  · simpa [hσ] using isOpen_lt continuous_const (continuous_eval_fin (A i))

/-- Every strict sign cell `strictSignCell A σ` is open in `Fin M → ℝ`. -/
theorem isOpen_strictSignCell {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (σ : Fin n → Bool) : IsOpen (strictSignCell A σ) :=
  (isOpen_openUnitHypercube M).inter (isOpen_signOrthant A σ)

private lemma convex_boxSignCell {M n : ℕ} {B : Set (Fin M → ℝ)} (hB : Convex ℝ B)
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) (σ : Fin n → Bool) :
    Convex ℝ (boxSignCell B A σ) := fun x hx y hy a b ha hb hab ↦
  ⟨hB hx.1 hy.1 ha hb hab, fun i ↦ by
    have hxi := hx.2 i; have hyi := hy.2 i; rw [eval_convex_combo (A i) hab]
    cases hσ : σ i <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hxi hyi ⊢ <;>
      · rcases eq_or_lt_of_le ha with rfl | ha'
        · rw [zero_add] at hab; subst hab; simpa using hyi
        · nlinarith⟩

/-- Every strict sign cell `strictSignCell A σ` is convex over `ℝ`. -/
theorem convex_strictSignCell {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (σ : Fin n → Bool) : Convex ℝ (strictSignCell A σ) :=
  convex_boxSignCell (convex_openUnitHypercube M) A σ

/-- Every strict sign cell `strictSignCell A σ` is preconnected. -/
theorem isPreconnected_strictSignCell {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (σ : Fin n → Bool) : IsPreconnected (strictSignCell A σ) :=
  (convex_strictSignCell A σ).isPreconnected

/-- Every strict sign cell `strictSignCell A σ` is contained in `hypercubeCutComplement A`. -/
theorem strictSignCell_subset_hypercubeCutComplement {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) (σ : Fin n → Bool) :
    strictSignCell A σ ⊆ hypercubeCutComplement A := fun _ hx ↦
  mem_hypercubeCutComplement_iff.mpr ⟨hx.1, fun i ↦ by
    have hi := hx.2 i
    cases hσ : σ i <;> simp only [hσ] at hi <;> [exact ne_of_lt hi; exact ne_of_gt hi]⟩

private lemma decide_pos_eq_of_mem_boxSignCell {M n : ℕ} {B : Set (Fin M → ℝ)}
    {A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ} {σ : Fin n → Bool} {x : Fin M → ℝ}
    (hx : x ∈ boxSignCell B A σ) : (fun i : Fin n ↦ decide (0 < eval (A i) x)) = σ := by
  funext i; have hi := hx.2 i
  cases hσ : σ i <;> simp only [hσ] at hi
  · exact decide_eq_false (not_lt.mpr hi.le)
  · exact decide_eq_true hi

private lemma mem_boxSignCell_decide {M n : ℕ} {B : Set (Fin M → ℝ)}
    {A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ} {x : Fin M → ℝ}
    (hxB : x ∈ B) (hx0 : ∀ i : Fin n, eval (A i) x ≠ 0) :
    x ∈ boxSignCell B A (fun i : Fin n ↦ decide (0 < eval (A i) x)) :=
  ⟨hxB, fun i ↦ by
    by_cases hpos : 0 < eval (A i) x
    · simp [hpos]
    · simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
      exact lt_of_le_of_ne (not_lt.mp hpos) (hx0 i)⟩

private lemma boxSignCell_preimage_cover {M n : ℕ} {B : Set (Fin M → ℝ)} (hB : Convex ℝ B)
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    let C := B \ ⋃ i : Fin n, {x : Fin M → ℝ | eval (A i) x = 0}
    let U : {σ : Fin n → Bool // (boxSignCell B A σ).Nonempty} → Set ↥C :=
      fun s ↦ Subtype.val ⁻¹' boxSignCell B A s.1
    (∀ s, IsClopen (U s)) ∧ (Pairwise fun s₁ s₂ ↦ Disjoint (U s₁) (U s₂)) ∧
      (⋃ s, U s) = Set.univ ∧ (∀ s, IsConnected (U s)) := by
  intro C U
  have hopen_raw : ∀ τ, IsOpen (Subtype.val ⁻¹' boxSignCell B A τ : Set ↥C) := fun τ ↦
    (show (Subtype.val ⁻¹' boxSignCell B A τ : Set ↥C) = Subtype.val ⁻¹'
      {x | ∀ i, if τ i then 0 < eval (A i) x else eval (A i) x < 0} from
      Set.ext fun p ↦ and_iff_right p.2.1) ▸
      continuous_subtype_val.isOpen_preimage _ (isOpen_signOrthant A τ)
  have hpt : ∀ p : ↥C, p.1 ∈ boxSignCell B A (fun i ↦ decide (0 < eval (A i) p.1)) :=
    fun p ↦ mem_boxSignCell_decide p.2.1 (by simpa [C] using p.2.2)
  refine ⟨fun s ↦ ⟨?_, hopen_raw s.1⟩, fun s₁ s₂ hne ↦ ?_, ?_, fun s ↦ ?_⟩
  · rw [← isOpen_compl_iff]
    exact (show (U s)ᶜ = ⋃ (τ : Fin n → Bool) (_ : τ ≠ s.1),
      (Subtype.val ⁻¹' boxSignCell B A τ : Set ↥C) from Set.ext fun p ↦ by
      simp only [U, Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun hp ↦ ⟨_, fun h ↦ hp (h ▸ hpt p), hpt p⟩, fun ⟨_, hne, hpτ⟩ hps ↦
        hne ((decide_pos_eq_of_mem_boxSignCell hpτ).symm.trans
          (decide_pos_eq_of_mem_boxSignCell hps))⟩) ▸
      isOpen_iUnion fun τ ↦ isOpen_iUnion fun _ ↦ hopen_raw τ
  · exact Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (Subtype.ext
      ((decide_pos_eq_of_mem_boxSignCell hp₁).symm.trans (decide_pos_eq_of_mem_boxSignCell hp₂)))
  · exact Set.ext fun p ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨⟨_, ⟨p.1, hpt p⟩⟩, hpt p⟩⟩
  · obtain ⟨x, hx⟩ := s.2
    have hsub : boxSignCell B A s.1 ⊆ C := fun y hy ↦ ⟨hy.1, by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]; intro i; have hi := hy.2 i
      cases hσ : s.1 i <;> simp only [hσ] at hi <;> [exact ne_of_lt hi; exact ne_of_gt hi]⟩
    refine ⟨⟨⟨x, hsub hx⟩, hx⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : Subtype.val '' U s = boxSignCell B A s.1 := Set.ext fun y ↦
      ⟨fun ⟨⟨_, _⟩, hy, rfl⟩ ↦ hy, fun hy ↦ ⟨⟨y, hsub hy⟩, hy, rfl⟩⟩
    exact himg ▸ (convex_boxSignCell hB A s.1).isPreconnected

/-- The preimages in `↥(hypercubeCutComplement A)` of nonempty strict sign cells form a pairwise
disjoint clopen connected cover. -/
theorem strictSignCell_preimage_cover {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    let U : {σ : Fin n → Bool // (strictSignCell A σ).Nonempty} → Set ↥(hypercubeCutComplement A) :=
      fun s ↦ Subtype.val ⁻¹' strictSignCell A s.1
    (∀ s, IsClopen (U s)) ∧ (Pairwise fun s₁ s₂ ↦ Disjoint (U s₁) (U s₂)) ∧
      (⋃ s, U s) = Set.univ ∧ (∀ s, IsConnected (U s)) :=
  boxSignCell_preimage_cover (convex_openUnitHypercube M) A

/-- Canonical equivalence between the connected components of `hypercubeCutComplement A` and
nonempty strict sign cells `{σ : Fin n → Bool // (strictSignCell A σ).Nonempty}`. -/
noncomputable def connectedComponentsEquivStrictSignCell {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    ConnectedComponents ↥(hypercubeCutComplement A) ≃
      {σ : Fin n → Bool // (strictSignCell A σ).Nonempty} :=
  ConnectedComponents.equivOfIsClopenOfIsConnected
    (strictSignCell_preimage_cover A).1 (strictSignCell_preimage_cover A).2.1
    (strictSignCell_preimage_cover A).2.2.1 (strictSignCell_preimage_cover A).2.2.2

/-- The cut open hypercube `hypercubeCutComplement A` has finitely many connected components. -/
instance instFiniteConnectedComponentsHypercubeCutComplement {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    Finite (ConnectedComponents ↥(hypercubeCutComplement A)) :=
  Finite.of_equiv _ (connectedComponentsEquivStrictSignCell A).symm

/-- A finite hyperplane arrangement has finitely many nonempty strict sign cells in `(0, 1)^M`. -/
noncomputable instance instFintypeStrictSignCell {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    Fintype {σ : Fin n → Bool // (strictSignCell A σ).Nonempty} :=
  @Fintype.ofFinite _ Subtype.finite

/-- Open pieces (connected components) into which `A` divides `(0, 1)^M`. -/
noncomputable def hypercubeCutPieceCount {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) : ℕ :=
  Nat.card (ConnectedComponents ↥(hypercubeCutComplement A))
/-- Definitional equality for `hypercubeCutPieceCount`. -/
theorem hypercubeCutPieceCount_def {M n : ℕ} (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    hypercubeCutPieceCount A = Nat.card (ConnectedComponents ↥(hypercubeCutComplement A)) := by rfl

/-- `hypercubeCutPieceCount A` equals the finite cardinality of nonempty strict sign cells. -/
theorem hypercubeCutPieceCount_eq_card_strictSignCell {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    hypercubeCutPieceCount A =
      Fintype.card {σ : Fin n → Bool // (strictSignCell A σ).Nonempty} := by
  rw [hypercubeCutPieceCount_def, Nat.card_congr (connectedComponentsEquivStrictSignCell A),
    Nat.card_eq_fintype_card]

private lemma boxSignCell_unit_nonempty_iff {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) (σ : Fin n → Bool) :
    (boxSignCell (unitHypercube M) A σ).Nonempty ↔ (strictSignCell A σ).Nonempty := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨x, mem_unitHypercube_iff.mpr fun i ↦
    ⟨(mem_openUnitHypercube_iff.mp hx.1 i).1.le, (mem_openUnitHypercube_iff.mp hx.1 i).2.le⟩, hx.2⟩⟩
  let γ : ℝ → Fin M → ℝ := fun t ↦ (1 - t) • y + t • (fun _ ↦ 1 / 2)
  have hopen : IsOpen (γ ⁻¹' {x | ∀ i, if σ i then 0 < eval (A i) x else eval (A i) x < 0}) :=
    (isOpen_signOrthant A σ).preimage (((continuous_const.sub continuous_id).smul
      continuous_const).add (continuous_id.smul continuous_const))
  have h0 : (0 : ℝ) ∈ γ ⁻¹' {x | ∀ i, if σ i then 0 < eval (A i) x else eval (A i) x < 0} := by
    simpa [γ] using hy.2
  obtain ⟨a, b, ⟨ha, hb⟩, hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds h0)
  let t : ℝ := min (b / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hb) (by norm_num)
  have ht_lt : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨γ t, mem_openUnitHypercube_iff.mpr fun j ↦ ?_,
    hIoo ⟨by linarith, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb)⟩⟩
  obtain ⟨hy0, hy1⟩ := mem_unitHypercube_iff.mp hy.1 j
  have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
  have hle : (1 - t) * y j ≤ 1 - t := by simpa using mul_le_mul_of_nonneg_left hy1 h1t.le
  have hge : 0 ≤ (1 - t) * y j := mul_nonneg h1t.le hy0
  simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; constructor <;> linarith

/-- Canonical equivalence between the connected components of `closedHypercubeCutComplement A` and
nonempty strict sign cells in `(0, 1)^M`. -/
noncomputable def closedHypercubeCutComplementEquivStrictSignCell {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    ConnectedComponents ↥(closedHypercubeCutComplement A) ≃
      {σ : Fin n → Bool // (strictSignCell A σ).Nonempty} :=
  let hcov := boxSignCell_preimage_cover (convex_unitHypercube M) A
  (ConnectedComponents.equivOfIsClopenOfIsConnected
    hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2).trans
    (Equiv.subtypeEquivRight fun σ ↦ boxSignCell_unit_nonempty_iff A σ)

/-- Cutting `[0, 1]^M` and cutting `(0, 1)^M` by `A` produce the same number of components. -/
theorem natCard_connectedComponents_closedHypercubeCutComplement {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    Nat.card (ConnectedComponents ↥(closedHypercubeCutComplement A)) =
      hypercubeCutPieceCount A := by
  rw [hypercubeCutPieceCount_def]
  exact Nat.card_congr
    ((closedHypercubeCutComplementEquivStrictSignCell A).trans
      (connectedComponentsEquivStrictSignCell A).symm)

private lemma exists_forall_linearMap_ne_zero {M : ℕ} {α : Type*} (s : Finset α)
    (φ : α → ((Fin M → ℝ) →ₗ[ℝ] ℝ)) (hφ : ∀ a ∈ s, φ a ≠ 0) :
    ∃ v : Fin M → ℝ, ∀ a ∈ s, φ a v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert a s _ ih =>
    obtain ⟨u, hu⟩ := ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb)
    obtain ⟨w, hw⟩ : ∃ w : Fin M → ℝ, φ a w ≠ 0 := by
      by_contra h; push Not at h; exact hφ a (Finset.mem_insert_self a s) (LinearMap.ext h)
    let t : ℝ := 1 + ∑ c ∈ insert a s, |-φ c u / φ c w|
    refine ⟨u + t • w, fun c hc ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hcw : φ c w = 0
    · rw [hcw, mul_zero, add_zero]
      exact (Finset.mem_insert.mp hc).elim (fun h ↦ False.elim (hw (h ▸ hcw))) (hu c)
    · intro hzero
      have hle := (by rw [eq_div_iff hcw]; linarith : t = -φ c u / φ c w) ▸
        Finset.single_le_sum (f := fun d ↦ |-φ d u / φ d w|) (fun _ _ ↦ abs_nonneg _) hc
      have ht_pos : 0 < t := lt_add_of_lt_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [abs_of_pos ht_pos] at hle; dsimp [t] at hle; linarith

/-- Closed-polytope decomposition of `[0, 1]^M`: for any genuine arrangement `A`, the union of
the closures of its nonempty strict sign cells equals `unitHypercube M`. -/
theorem iUnion_closure_strictSignCell_eq_unitHypercube {M n : ℕ}
    {A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ} (hA : IsGenuineArrangement A) :
    (⋃ s : {σ : Fin n → Bool // (strictSignCell A σ).Nonempty},
      closure (strictSignCell A s.1)) = unitHypercube M := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun s ↦ ?_) ?_
  · rw [← closure_openUnitHypercube]; exact closure_mono fun _ hx ↦ hx.1
  · rw [← closure_openUnitHypercube]
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    have hcomp : hypercubeCutComplement A =
        ⋃ s : {σ : Fin n → Bool // (strictSignCell A σ).Nonempty}, strictSignCell A s.1 :=
      Set.Subset.antisymm (fun y hy ↦ by
        obtain ⟨hyO, hy0⟩ := mem_hypercubeCutComplement_iff.mp hy
        have hyτ := mem_boxSignCell_decide hyO hy0
        exact Set.mem_iUnion.mpr ⟨⟨_, ⟨y, hyτ⟩⟩, hyτ⟩)
        (Set.iUnion_subset fun s ↦ strictSignCell_subset_hypercubeCutComplement A s.1)
    refine (by rw [hcomp, closure_iUnion_of_finite] : closure (hypercubeCutComplement A) ⊆ _)
      (mem_closure_iff.mpr fun U hU hxU ↦ ?_)
    obtain ⟨v, hv⟩ := exists_forall_linearMap_ne_zero (Finset.univ : Finset (Fin n))
      (fun i ↦ (A i).1) fun i _ ↦ isGenuineArrangement_iff.mp hA i
    let γ : ℝ → Fin M → ℝ := fun t ↦ x + t • v
    have hopen : IsOpen (γ ⁻¹' (U ∩ openUnitHypercube M)) :=
      (hU.inter (isOpen_openUnitHypercube M)).preimage
        (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : (0 : ℝ) ∈ γ ⁻¹' (U ∩ openUnitHypercube M) := by simpa [γ] using And.intro hxU hx
    obtain ⟨a, b, ⟨_, hb⟩, hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds h0)
    obtain ⟨t, ⟨ht0, htb⟩, htbad⟩ := (Set.Ioo_infinite hb).exists_notMem_finset
      (Finset.univ.image fun i : Fin n ↦ -eval (A i) x / (A i).1 v)
    have hγt : γ t ∈ U ∩ openUnitHypercube M := hIoo ⟨by linarith, htb⟩
    refine ⟨γ t, hγt.1, mem_hypercubeCutComplement_iff.mpr ⟨hγt.2, fun i hzero ↦ htbad ?_⟩⟩
    rw [eval_add_smul] at hzero
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
      by rw [div_eq_iff (hv i (Finset.mem_univ i))]; linarith⟩

/-! ### 3. Exact Piece-Count Formula Inside `(0, 1)^M` -/

/-- Buck upper bound: `n` affine hyperplanes cut `(0, 1)^M` into at most
`∑ k ∈ Finset.range (M + 1), n.choose k` pieces. -/
theorem hypercubeCutPieceCount_le_sum_choose {M n : ℕ}
    (A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ) :
    hypercubeCutPieceCount A ≤ ∑ k ∈ Finset.range (M + 1), n.choose k := by
  rw [hypercubeCutPieceCount_eq_card_strictSignCell]
  have hsub : ∀ (σ : Fin n → Bool) {x : Fin M → ℝ}, x ∈ strictSignCell A σ →
      strictSignCell A σ ⊆ (faceAt A x).1 := fun σ x hx y hy ↦ by
    rw [coe_faceAt, mem_faceOfPoint_iff]; funext i; rw [signVector_apply, signVector_apply]
    have hxi := hx.2 i; have hyi := hy.2 i
    cases hσ : σ i <;> simp only [hσ] at hxi hyi <;>
      [rw [sign_neg hyi, sign_neg hxi]; rw [sign_pos hyi, sign_pos hxi]]
  have hdim : ∀ s : {σ : Fin n → Bool // (strictSignCell A σ).Nonempty},
      faceDim (faceAt A s.2.choose).1 = Module.finrank ℝ (Fin M → ℝ) := fun s ↦ by
    refine le_antisymm (faceDim_le_finrank _) ?_
    rw [Module.finrank_fin_fun]
    refine le_faceDim_of_basis_dirs (L := LinearMap.id) Function.injective_id
      (self_mem_faceOfPoint A s.2.choose) fun j ↦ ?_
    let γ : ℝ → Fin M → ℝ := fun t ↦ s.2.choose + t • Pi.single j (1 : ℝ)
    have hopen : IsOpen (γ ⁻¹' strictSignCell A s.1) := (isOpen_strictSignCell A s.1).preimage
      (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : (0 : ℝ) ∈ γ ⁻¹' strictSignCell A s.1 := by simpa [γ] using s.2.choose_spec
    obtain ⟨a, b, ⟨_, hb⟩, hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds h0)
    exact ⟨b / 2, half_pos hb, hsub s.1 s.2.choose_spec (hIoo ⟨by linarith, half_lt_self hb⟩)⟩
  let φ : {σ : Fin n → Bool // (strictSignCell A σ).Nonempty} →
      FaceOfDim A (Module.finrank ℝ (Fin M → ℝ)) := fun s ↦ ⟨faceAt A s.2.choose, hdim s⟩
  have hφ : Function.Injective φ := fun s₁ s₂ hφ ↦ by
    have hsign := (faceAt_eq_iff A _ _).mp (congrArg Subtype.val hφ)
    refine Subtype.ext ?_
    rw [← decide_pos_eq_of_mem_boxSignCell s₁.2.choose_spec,
      ← decide_pos_eq_of_mem_boxSignCell s₂.2.choose_spec]
    funext i
    have hi : SignType.sign (eval (A i) s₁.2.choose) =
        SignType.sign (eval (A i) s₂.2.choose) := by simpa [signVector_apply] using congrFun hsign i
    simp [← sign_eq_one_iff, hi]
  have hle1 := Fintype.card_le_of_injective φ hφ
  have hbuck := card_faceOfDim_top_le A; dsimp only at hbuck
  have hcard : @Fintype.card (Fin n) (Fintype.ofFinite (Fin n)) = n := by
    rw [Subsingleton.elim (Fintype.ofFinite (Fin n)) inferInstance, Fintype.card_fin]
  rw [hcard, Module.finrank_fin_fun] at hbuck; rw [Module.finrank_fin_fun] at hle1
  exact hle1.trans hbuck

/-- The Vandermonde linear functional `x ↦ ∑ j : Fin M, t ^ j * x j` on `Fin M → ℝ`. -/
def vandermondeLinear (M : ℕ) (t : ℝ) : (Fin M → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : Fin M, (t ^ (j : ℕ)) • LinearMap.proj j
/-- Definitional equality for `vandermondeLinear`. -/
theorem vandermondeLinear_def (M : ℕ) (t : ℝ) :
    vandermondeLinear M t = ∑ j : Fin M, (t ^ (j : ℕ)) • LinearMap.proj j := by rfl
/-- Coordinatewise evaluation of `vandermondeLinear M t` at `x : Fin M → ℝ`. -/
@[simp, grind =]
theorem vandermondeLinear_apply (M : ℕ) (t : ℝ) (x : Fin M → ℝ) :
    vandermondeLinear M t x = ∑ j : Fin M, t ^ (j : ℕ) * x j := by
  simp [vandermondeLinear_def, LinearMap.sum_apply]

/-- For every `1 ≤ M` and `t : ℝ`, `vandermondeLinear M t` is a nonzero linear functional. -/
theorem vandermondeLinear_ne_zero {M : ℕ} (hM : 1 ≤ M) (t : ℝ) : vandermondeLinear M t ≠ 0 := by
  intro hzero; let e0 : Fin M → ℝ := Pi.single ⟨0, hM⟩ 1
  have heval : vandermondeLinear M t e0 = 0 := by rw [hzero]; rfl
  rw [vandermondeLinear_apply] at heval
  have hsum : (∑ j : Fin M, t ^ (j : ℕ) * e0 j) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hM⟩]
    · simp [e0]
    · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  linarith

private lemma tail_parity_injective {n : ℕ} :
    Function.Injective (fun S : Finset (Fin n) ↦
      fun m : Fin n ↦ decide (Even {i ∈ S | m ≤ i}.card)) := by
  intro S₁ S₂ hpar; ext m
  let tail : Finset (Fin n) → ℕ → Finset (Fin n) := fun S k ↦ {i ∈ S | k ≤ i.1}
  have htail : ∀ (S : Finset (Fin n)) (k : Fin n), tail S k.1 = {i ∈ S | k ≤ i} :=
    fun S k ↦ Finset.ext fun i ↦ by simp only [tail, Finset.mem_filter, Fin.le_def]
  have hpar' : ∀ k : Fin n, Even (tail S₁ k.1).card ↔ Even (tail S₂ k.1).card := fun k ↦ by
    rw [htail S₁ k, htail S₂ k]
    exact decide_eq_decide.mp (congrFun hpar k)
  have hnext : Even (tail S₁ (m.1 + 1)).card ↔ Even (tail S₂ (m.1 + 1)).card := by
    by_cases hmn : m.1 + 1 < n
    · exact hpar' ⟨m.1 + 1, hmn⟩
    · have hempty : ∀ S, tail S (m.1 + 1) = ∅ :=
        fun S ↦ Finset.filter_eq_empty_iff.mpr fun i _ ↦ by omega
      rw [hempty S₁, hempty S₂]
  have hcur : Even (tail S₁ m.1).card ↔ Even (tail S₂ m.1).card := hpar' m
  have hstep : ∀ S, m ∈ S ↔ ¬ (Even (tail S m.1).card ↔ Even (tail S (m.1 + 1)).card) := fun S ↦ by
    by_cases hm : m ∈ S
    · have hins : tail S m.1 = insert m (tail S (m.1 + 1)) := Finset.ext fun i ↦ by
        simp only [tail, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hS, h⟩ ↦ (eq_or_lt_of_le h).elim (fun e ↦ Or.inl (Fin.ext e.symm))
          (fun l ↦ Or.inr ⟨hS, l⟩), fun h ↦ h.elim (fun e ↦ by subst e; exact ⟨hm, le_rfl⟩)
          (fun ⟨hS, l⟩ ↦ ⟨hS, by omega⟩)⟩
      rw [hins, Finset.card_insert_of_notMem (by simp [tail]), Nat.even_add_one]; tauto
    · have heq : tail S m.1 = tail S (m.1 + 1) := Finset.ext fun i ↦ by
        simp only [tail, Finset.mem_filter]
        refine and_congr_right fun hS ↦ ?_
        have hne : i.1 ≠ m.1 := fun h ↦ hm (Fin.ext h ▸ hS); omega
      rw [heq]; tauto
  rw [hstep S₁, hstep S₂, hcur, hnext]

private lemma card_finset_card_le_eq_sum_choose (n M : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card ≤ M} =
      ∑ k ∈ Finset.range (M + 1), n.choose k := by
  rw [Fintype.card_subtype]
  have hbi : ({S : Finset (Fin n) | S.card ≤ M} : Finset (Finset (Fin n))) =
      (Finset.range (M + 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, Finset.subset_univ S, rfl⟩,
      fun ⟨_, _, _, hcard⟩ ↦ by omega⟩
  rw [hbi, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [Finset.card_powersetCard]
  · intro k₁ _ k₂ _ hne; exact Finset.disjoint_left.mpr fun S h₁ h₂ ↦
      hne (by rw [← (Finset.mem_powersetCard.mp h₁).2, (Finset.mem_powersetCard.mp h₂).2])

/-- Achievability of the Buck bound inside `(0, 1)^M` via a Vandermonde arrangement. -/
theorem exists_isGenuineArrangement_hypercubeCutPieceCount_eq {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    ∃ A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ,
      IsGenuineArrangement A ∧
        hypercubeCutPieceCount A = ∑ k ∈ Finset.range (M + 1), n.choose k := by
  let P : Finset (Fin n) → Polynomial ℝ := fun S ↦
    Polynomial.X ^ (M - S.card) * ∏ i ∈ S, (Polynomial.X - Polynomial.C (2 * ((i : ℕ) : ℝ) + 2))
  let xVec : Finset (Fin n) → Fin M → ℝ := fun S j ↦ (P S).coeff j
  let B : ℝ := 1 + ∑ S : Finset (Fin n), ∑ j : Fin M, |xVec S j|
  have hB_ge : 1 ≤ B := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h2B_pos : 0 < 2 * B := by linarith
  let tPt : Fin n → ℝ := fun m ↦ 2 * ((m : ℕ) : ℝ) + 1
  let A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ := fun m ↦
    ((2 * B) • vandermondeLinear M (tPt m), -(tPt m ^ M) + B * vandermondeLinear M (tPt m) 1)
  have hA : IsGenuineArrangement A :=
    fun m ↦ smul_ne_zero h2B_pos.ne' (vandermondeLinear_ne_zero hM (tPt m))
  refine ⟨A, hA, le_antisymm (hypercubeCutPieceCount_le_sum_choose A) ?_⟩
  rw [hypercubeCutPieceCount_eq_card_strictSignCell, ← card_finset_card_le_eq_sum_choose n M]
  let yVec : Finset (Fin n) → Fin M → ℝ := fun S j ↦ (xVec S j + B) / (2 * B)
  have hy_open : ∀ S : Finset (Fin n), yVec S ∈ openUnitHypercube M := fun S ↦
    mem_openUnitHypercube_iff.mpr fun j ↦ by
      have hj := Finset.single_le_sum (f := fun j' ↦ |xVec S j'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)
      have hS := Finset.single_le_sum (f := fun S' ↦ ∑ j' : Fin M, |xVec S' j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ S)
      obtain ⟨hlow, hhigh⟩ := abs_lt.mp (by dsimp [B]; linarith : |xVec S j| < B)
      exact ⟨div_pos (by linarith) h2B_pos, (div_lt_one h2B_pos).mpr (by linarith)⟩
  have heval_eq : ∀ S : Finset (Fin n), S.card ≤ M → ∀ m : Fin n,
      eval (A m) (yVec S) = (P S).eval (tPt m) := fun S hSM m ↦ by
    have hmonQ : (∏ i ∈ S, (Polynomial.X - Polynomial.C (2 * ((i : ℕ) : ℝ) + 2))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    have hdegQ : (∏ i ∈ S, (Polynomial.X - Polynomial.C (2 * ((i : ℕ) : ℝ) + 2))).natDegree =
        S.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    have hdegP : (P S).natDegree = M := by
      dsimp [P]; rw [(Polynomial.monic_X_pow (M - S.card)).natDegree_mul hmonQ,
        Polynomial.natDegree_X_pow, hdegQ]; omega
    have hlead : (P S).coeff M = 1 :=
      hdegP ▸ ((Polynomial.monic_X_pow (M - S.card)).mul hmonQ).leadingCoeff
    have hPeval : (P S).eval (tPt m) = vandermondeLinear M (tPt m) (xVec S) + tPt m ^ M := by
      rw [Polynomial.eval_eq_sum_range, hdegP, Finset.sum_range_succ, hlead, one_mul,
        vandermondeLinear_apply, ← Fin.sum_univ_eq_sum_range]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [xVec]; ring
    have hy_lin : yVec S = (2 * B)⁻¹ • (xVec S + B • (1 : Fin M → ℝ)) := by
      ext j; simp [yVec, div_eq_inv_mul]
    change eval ((2 * B) • vandermondeLinear M (tPt m),
      -(tPt m ^ M) + B * vandermondeLinear M (tPt m) 1) (yVec S) = _
    rw [eval_mk, hy_lin, LinearMap.smul_apply, map_smul, map_add, map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ h2B_pos.ne', hPeval]; ring
  let τ : Finset (Fin n) → Fin n → Bool := fun S m ↦ decide (Even {i ∈ S | m ≤ i}.card)
  have hy_cell : ∀ S : Finset (Fin n), S.card ≤ M → yVec S ∈ strictSignCell A (τ S) :=
    fun S hSM ↦ ⟨hy_open S, fun m ↦ by
      rw [heval_eq S hSM m]; dsimp [P]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_C]
      have ht_pos : 0 < tPt m ^ (M - S.card) := pow_pos (by dsimp [tPt]; positivity) _
      let f : Fin n → ℝ := fun i ↦ tPt m - (2 * ((i : ℕ) : ℝ) + 2)
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ m ≤ i) f]
      have hpos : 0 < ∏ i ∈ S with ¬ m ≤ i, f i := Finset.prod_pos fun i hi ↦ by
        have hlt : (i : ℕ) + 1 ≤ (m : ℕ) := by
          have hnot := (Finset.mem_filter.mp hi).2; rw [Fin.le_def] at hnot; omega
        have : ((i : ℕ) : ℝ) + 1 ≤ ((m : ℕ) : ℝ) := by exact_mod_cast hlt
        dsimp [f, tPt]; linarith
      have hneg : (∏ i ∈ S with m ≤ i, f i) =
          (-1 : ℝ) ^ ({i ∈ S | m ≤ i}).card * ∏ i ∈ S with m ≤ i, (-f i) := by
        rw [Finset.prod_congr rfl (fun i _ ↦ show f i = (-1 : ℝ) * (-f i) by ring),
          Finset.prod_mul_distrib, Finset.prod_const]
      have habs : 0 < ∏ i ∈ S with m ≤ i, (-f i) := Finset.prod_pos fun i hi ↦ by
        have : ((m : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by
          exact_mod_cast Fin.le_def.mp (Finset.mem_filter.mp hi).2
        dsimp [f, tPt]; linarith
      rw [hneg]
      by_cases hev : Even ({i ∈ S | m ≤ i}).card
      · simp only [τ, decide_eq_true hev, ↓reduceIte, hev.neg_one_pow, one_mul]
        exact mul_pos ht_pos (mul_pos habs hpos)
      · have hodd := Nat.not_even_iff_odd.mp hev
        simp only [τ, decide_eq_false hev, Bool.false_eq_true, ↓reduceIte, hodd.neg_one_pow]
        nlinarith [mul_pos habs hpos]⟩
  let ψ : {S : Finset (Fin n) // S.card ≤ M} →
      {σ : Fin n → Bool // (strictSignCell A σ).Nonempty} :=
    fun S ↦ ⟨τ S.1, ⟨yVec S.1, hy_cell S.1 S.2⟩⟩
  exact Fintype.card_le_of_injective ψ fun S₁ S₂ hψ ↦
    Subtype.ext (tail_parity_injective (congrArg Subtype.val hψ))

/-- Concrete non-degenerate witness: two orthogonal midplanes divide `(0, 1)^2` into `4` pieces. -/
theorem exists_nondegenerate_hypercubeCut :
    ∃ A : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ,
      IsGenuineArrangement A ∧ hypercubeCutPieceCount A = 4 := by
  let A : Fin 2 → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ) × ℝ := fun i ↦ (LinearMap.proj i, 1 / 2)
  refine ⟨A, fun i hzero ↦ ?_, ?_⟩
  · have h1 := LinearMap.congr_fun hzero (Pi.single i (1 : ℝ)); simp [A] at h1
  · rw [hypercubeCutPieceCount_eq_card_strictSignCell]
    have hne : ∀ σ : Fin 2 → Bool, (strictSignCell A σ).Nonempty := fun σ ↦
      ⟨fun i ↦ if σ i then 3 / 4 else 1 / 4,
        mem_openUnitHypercube_iff.mpr fun i ↦ by cases σ i <;> norm_num,
        fun i ↦ by cases hσ : σ i <;> simp only [A, eval_mk, LinearMap.proj_apply, hσ] <;> norm_num⟩
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hne)]; simp

/-- Piece counts `hypercubeCutPieceCount A` realized on `(0, 1)^M` by `n` hyperplanes. -/
def hypercubeCutPieceCounts (M n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ,
    IsGenuineArrangement A ∧ hypercubeCutPieceCount A = k}
/-- Definitional equality for `hypercubeCutPieceCounts`. -/
theorem hypercubeCutPieceCounts_def (M n : ℕ) :
    hypercubeCutPieceCounts M n = {k : ℕ | ∃ A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ,
      IsGenuineArrangement A ∧ hypercubeCutPieceCount A = k} := by rfl
/-- Membership characterization of `hypercubeCutPieceCounts M n`. -/
@[simp, grind =]
theorem mem_hypercubeCutPieceCounts_iff {M n k : ℕ} :
    k ∈ hypercubeCutPieceCounts M n ↔ ∃ A : Fin n → ((Fin M → ℝ) →ₗ[ℝ] ℝ) × ℝ,
      IsGenuineArrangement A ∧ hypercubeCutPieceCount A = k := by rfl

/-- For every `1 ≤ M` and `n : ℕ`, `hypercubeCutPieceCounts M n` is nonempty. -/
theorem hypercubeCutPieceCounts_nonempty {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    (hypercubeCutPieceCounts M n).Nonempty := by
  obtain ⟨A, hA, hcount⟩ := exists_isGenuineArrangement_hypercubeCutPieceCount_eq hM n
  exact ⟨_, A, hA, hcount⟩

/-- For every `M, n : ℕ`, `hypercubeCutPieceCounts M n` is bounded above. -/
theorem hypercubeCutPieceCounts_bddAbove (M n : ℕ) : BddAbove (hypercubeCutPieceCounts M n) :=
  ⟨∑ k ∈ Finset.range (M + 1), n.choose k, fun _ ⟨A, _, hk⟩ ↦
    hk ▸ hypercubeCutPieceCount_le_sum_choose A⟩

/-- For `1 ≤ M` and `n : ℕ`, `∑ k ∈ Finset.range (M + 1), n.choose k` is the greatest element. -/
theorem isGreatest_hypercubeCutPieceCounts {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    IsGreatest (hypercubeCutPieceCounts M n) (∑ k ∈ Finset.range (M + 1), n.choose k) :=
  ⟨exists_isGenuineArrangement_hypercubeCutPieceCount_eq hM n,
    fun _ ⟨A, _, hk⟩ ↦ hk ▸ hypercubeCutPieceCount_le_sum_choose A⟩

/-- Maximum number of pieces $C_M^N$ of an `M`-cube cut by `N - 1` hyperplanes (`N ≥ 1`). -/
noncomputable def hypercubePieces (M N : ℕ) : ℕ := sSup (hypercubeCutPieceCounts M (N - 1))
/-- Definitional equality for `hypercubePieces`. -/
theorem hypercubePieces_def (M N : ℕ) :
    hypercubePieces M N = sSup (hypercubeCutPieceCounts M (N - 1)) := by rfl

/-- Exact binomial-sum formula for `hypercubePieces M N` (`1 ≤ M`, `1 ≤ N`). -/
theorem hypercubePieces_eq_sum_choose {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    hypercubePieces M N = ∑ k ∈ Finset.range (M + 1), (N - 1).choose k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [hypercubePieces_def, Nat.add_sub_cancel]
  exact (isGreatest_hypercubeCutPieceCounts hM n).csSup_eq

/-- Successor-indexed form of `hypercubePieces_eq_sum_choose`. -/
theorem hypercubePieces_succ_eq_sum_choose {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    hypercubePieces M (n + 1) = ∑ k ∈ Finset.range (M + 1), n.choose k :=
  hypercubePieces_eq_sum_choose hM (Nat.succ_pos n)

end Papers.arxiv_2102_07083
