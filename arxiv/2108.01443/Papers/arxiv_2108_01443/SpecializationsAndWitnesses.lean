module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "Inertia indices of a
   complex unit gain graph in terms of matching number", arXiv:2108.01443 (v1),
   https://arxiv.org/abs/2108.01443. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01443.OptimalityCharacterization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Specializations to Simple, Signed, and Mixed Graphs, and Concrete Witnesses

This module formalizes the Section 3 `Remark` (`main.tex:553-555`) of Lu and Wu (*Inertia indices
of a complex unit gain graph in terms of matching number*, `arXiv:2108.01443v1`), specializing
Theorem 3.1 and Theorems 3.9–3.12 to simple, signed, and mixed graphs, together with non-vacuity and
sharpness witnesses on cyclic, connected `𝔊`-class, and non-optimal graphs, all inside
`Papers.arxiv_2108_01443`.

## Main declarations

1. **Simple, signed, and mixed graph specializations (`Remark`, `main.tex:553-555`)**:
   `IsSimpleUnitGain`, `cycleType_one_eq_typeA_iff`, `cycleType_one_eq_typeB_iff`,
   `cycleType_one_eq_typeC_iff`, `cycleType_one_eq_typeD_iff`, `cycleType_one_ne_typeE`,
   `posInertiaIndex_one_eq`, `negInertiaIndex_one_eq`, `remark_simple_bounds`,
   `remark_simple_pLowerOptimal`, `remark_simple_pUpperOptimal`, `remark_simple_nLowerOptimal`,
   `remark_simple_nUpperOptimal`, `IsSignedUnitGain`, `isSignedUnitGain_ofEdgeLabeling`,
   `isSignedUnitGain_iff_exists_ofEdgeLabeling`, `cycleType_ne_typeE_of_isSignedUnitGain`,
   `remark_signed_bounds`, `remark_signed_optimality`, `circleI`, `IsMixedUnitGain`,
   `ofMixedDir`, `isMixedUnitGain_iff_exists_ofMixedDir`, `remark_mixed_bounds`,
   `remark_mixed_optimality`.
2. **Non-vacuity and sharpness witnesses**:
   `cycleEdgeGain`, `witness_cycle_typeA`, `witness_cycle_typeB`, `witness_cycle_typeC`,
   `witness_cycle_typeD`, `witness_cycle_typeE`, `tadpoleK2`,
   `witness_connected_classG_th39_th311`, `witness_connected_classG_th310_th312`,
   `dumbbellC4`, `witness_connected_classG_nonOptimal`.

## Source correspondence

Corresponds to the Section 3 `Remark` (`main.tex:553-555`) and illustrates Theorem 3.1, Lemma 2.8,
and Theorems 3.9–3.12 of `main.tex`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_01443

/-! ### 1. Simple, Signed, and Mixed Graph Specializations (`Remark`) -/

section RemarkSpecializations

variable {V : Type*}

/-- Predicate asserting that `φ` is a simple-graph unit gain (`φ(→E) ⊆ {1}`). -/
def IsSimpleUnitGain {G : SimpleGraph V} (φ : G.UnitGain) : Prop :=
  ∀ u v (h : G.Adj u v), φ.toFun u v h = 1

/-- Definitional unfolding of `IsSimpleUnitGain`. -/
theorem isSimpleUnitGain_def {G : SimpleGraph V} (φ : G.UnitGain) :
    IsSimpleUnitGain φ ↔ ∀ u v (h : G.Adj u v), φ.toFun u v h = 1 := Iff.rfl

/-- Characterization of `IsSimpleUnitGain`. -/
theorem isSimpleUnitGain_iff {G : SimpleGraph V} (φ : G.UnitGain) :
    IsSimpleUnitGain φ ↔ ∀ u v (h : G.Adj u v), φ.toFun u v h = 1 := Iff.rfl

/-- A unit gain graph satisfies `IsSimpleUnitGain` iff `φ = 1`. -/
@[simp, grind =]
theorem isSimpleUnitGain_iff_eq_one {G : SimpleGraph V} (φ : G.UnitGain) :
    IsSimpleUnitGain φ ↔ φ = 1 := by
  rw [isSimpleUnitGain_iff, UnitGain.ext_apply_iff]
  simp only [UnitGain.one_apply]

private lemma simple_cycleType_cases_aux (n : ℕ) :
    ((Even n ∧ ((1 : ℂ) = (-1 : ℂ) ^ (n / 2))) ↔ 4 ∣ n) ∧
      ((Even n ∧ ((1 : ℂ) ≠ (-1 : ℂ) ^ (n / 2))) ↔ n % 4 = 2) ∧
      ((Odd n ∧ 0 < ((-1 : ℂ) ^ ((n - 1) / 2) * (1 : ℂ)).re) ↔ n % 4 = 1) ∧
      ((Odd n ∧ ((-1 : ℂ) ^ ((n - 1) / 2) * (1 : ℂ)).re < 0) ↔ n % 4 = 3) ∧
      ¬ (Odd n ∧ ((-1 : ℂ) ^ ((n - 1) / 2) * (1 : ℂ)).re = 0) := by
  have h1 : ∀ k : ℕ, ((-1 : ℂ) ^ k : ℂ) = if Even k then 1 else -1 := fun k ↦ by
    rcases Nat.even_or_odd k with hk | hk
    · simp [hk, hk.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow]
  have h2 : ∀ k : ℕ, ((-1 : ℂ) ^ k * (1 : ℂ)).re = if Even k then (1 : ℝ) else -1 := fun k ↦ by
    rcases Nat.even_or_odd k with hk | hk
    · simp [hk, hk.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow]
  simp_rw [h2, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨⟨m, rfl⟩, h⟩
      split_ifs at h with hm
      · obtain ⟨r, hr⟩ := hm; exact ⟨r, by omega⟩
      · norm_num at h
    · rintro ⟨r, rfl⟩
      refine ⟨⟨2 * r, by omega⟩, ?_⟩
      have hev : Even (4 * r / 2) := ⟨r, by omega⟩
      simp [hev]
  · constructor
    · rintro ⟨⟨m, rfl⟩, h⟩
      split_ifs at h with hm
      · contradiction
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hm; omega
    · intro hmod
      refine ⟨⟨n / 2, by omega⟩, ?_⟩
      have hodd : ¬ Even (n / 2) := Nat.not_even_iff_odd.mpr ⟨n / 4, by omega⟩
      simp [hodd]
      norm_num
  · constructor
    · rintro ⟨⟨m, rfl⟩, h⟩
      split_ifs at h with hm
      · obtain ⟨r, hr⟩ := hm; omega
      · linarith
    · intro hmod
      refine ⟨⟨n / 2, by omega⟩, ?_⟩
      have hev : Even ((n - 1) / 2) := ⟨n / 4, by omega⟩
      simp [hev]
  · constructor
    · rintro ⟨⟨m, rfl⟩, h⟩
      split_ifs at h with hm
      · linarith
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hm; omega
    · intro hmod
      refine ⟨⟨n / 2, by omega⟩, ?_⟩
      have hodd : ¬ Even ((n - 1) / 2) := Nat.not_even_iff_odd.mpr ⟨n / 4, by omega⟩
      simp [hodd]
  · rintro ⟨_, h⟩
    split_ifs at h <;> linarith

/-- In a simple graph (`φ = 1`), a cycle `C` is of Type A iff `4 ∣ C.length`. -/
theorem cycleType_one_eq_typeA_iff (G : SimpleGraph V) (C : SimpleCycle G) :
    cycleType (1 : G.UnitGain) C = .typeA ↔ 4 ∣ C.length := by
  rw [cycleType_eq_typeA_iff]
  constructor
  · rintro ⟨u, c, hc, rfl, he, hg⟩
    rw [Walk.gain_one, Circle.coe_one] at hg
    simpa [SimpleCycle.length_ofWalk] using (simple_cycleType_cases_aux c.length).1.mp ⟨he, hg⟩
  · intro hdvd
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hdvd
    obtain ⟨he, hg⟩ := (simple_cycleType_cases_aux c.length).1.mpr hdvd
    exact ⟨u, c, hc, rfl, he, by simpa [Walk.gain_one] using hg⟩

/-- In a simple graph (`φ = 1`), a cycle `C` is of Type B iff `C.length % 4 = 2`. -/
theorem cycleType_one_eq_typeB_iff (G : SimpleGraph V) (C : SimpleCycle G) :
    cycleType (1 : G.UnitGain) C = .typeB ↔ C.length % 4 = 2 := by
  rw [cycleType_eq_typeB_iff]
  constructor
  · rintro ⟨u, c, hc, rfl, he, hg⟩
    rw [Walk.gain_one, Circle.coe_one] at hg
    simpa [SimpleCycle.length_ofWalk] using (simple_cycleType_cases_aux c.length).2.1.mp ⟨he, hg⟩
  · intro hmod
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hmod
    obtain ⟨he, hg⟩ := (simple_cycleType_cases_aux c.length).2.1.mpr hmod
    exact ⟨u, c, hc, rfl, he, by simpa [Walk.gain_one] using hg⟩

/-- In a simple graph (`φ = 1`), a cycle `C` is of Type C iff `C.length % 4 = 1`. -/
theorem cycleType_one_eq_typeC_iff (G : SimpleGraph V) (C : SimpleCycle G) :
    cycleType (1 : G.UnitGain) C = .typeC ↔ C.length % 4 = 1 := by
  rw [cycleType_eq_typeC_iff]
  constructor
  · rintro ⟨u, c, hc, rfl, ho, hre⟩
    rw [Walk.gain_one, Circle.coe_one] at hre
    simpa [SimpleCycle.length_ofWalk] using
      (simple_cycleType_cases_aux c.length).2.2.1.mp ⟨ho, hre⟩
  · intro hmod
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hmod
    obtain ⟨ho, hre⟩ := (simple_cycleType_cases_aux c.length).2.2.1.mpr hmod
    exact ⟨u, c, hc, rfl, ho, by simpa [Walk.gain_one] using hre⟩

/-- In a simple graph (`φ = 1`), a cycle `C` is of Type D iff `C.length % 4 = 3`. -/
theorem cycleType_one_eq_typeD_iff (G : SimpleGraph V) (C : SimpleCycle G) :
    cycleType (1 : G.UnitGain) C = .typeD ↔ C.length % 4 = 3 := by
  rw [cycleType_eq_typeD_iff]
  constructor
  · rintro ⟨u, c, hc, rfl, ho, hre⟩
    rw [Walk.gain_one, Circle.coe_one] at hre
    simpa [SimpleCycle.length_ofWalk] using
      (simple_cycleType_cases_aux c.length).2.2.2.1.mp ⟨ho, hre⟩
  · intro hmod
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk] at hmod
    obtain ⟨ho, hre⟩ := (simple_cycleType_cases_aux c.length).2.2.2.1.mpr hmod
    exact ⟨u, c, hc, rfl, ho, by simpa [Walk.gain_one] using hre⟩

/-- Simple graphs (`φ = 1`) have no Type E cycles. -/
theorem cycleType_one_ne_typeE (G : SimpleGraph V) (C : SimpleCycle G) :
    cycleType (1 : G.UnitGain) C ≠ .typeE := by
  rw [ne_eq, cycleType_eq_typeE_iff]
  rintro ⟨u, c, _, _, ho, hre⟩
  rw [Walk.gain_one, Circle.coe_one] at hre
  exact (simple_cycleType_cases_aux c.length).2.2.2.2 ⟨ho, hre⟩

/-- `posInertiaIndex (1 : G.UnitGain)` equals the positive inertia of `G.adjMatrix ℂ`. -/
theorem posInertiaIndex_one_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    posInertiaIndex (1 : G.UnitGain) = (G.isHermitian_adjMatrix ℂ).posInertia := by
  rw [posInertiaIndex_def]
  have key : ∀ {A : Matrix V V ℂ} (hA : A.IsHermitian),
      A = G.adjMatrix ℂ → hA.posInertia = (G.isHermitian_adjMatrix ℂ).posInertia := by
    rintro _ hA rfl; rfl
  exact key _ UnitGain.adjMatrix_one

/-- `negInertiaIndex (1 : G.UnitGain)` equals the negative inertia of `G.adjMatrix ℂ`. -/
theorem negInertiaIndex_one_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    negInertiaIndex (1 : G.UnitGain) = (G.isHermitian_adjMatrix ℂ).negInertia := by
  rw [negInertiaIndex_def]
  have key : ∀ {A : Matrix V V ℂ} (hA : A.IsHermitian),
      A = G.adjMatrix ℂ → hA.negInertia = (G.isHermitian_adjMatrix ℂ).negInertia := by
    rintro _ hA rfl; rfl
  exact key _ UnitGain.adjMatrix_one

/-- **Remark (`main.tex:553-555`, simple graph bounds)**: specialization of Theorem 3.1 to the
complex adjacency matrix `G.adjMatrix ℂ` of a finite simple graph `G`. -/
theorem remark_simple_bounds [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤
          ((G.isHermitian_adjMatrix ℂ).posInertia : ℤ) ∧
        ((G.isHermitian_adjMatrix ℂ).posInertia : ℤ) ≤
          (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)) ∧
      ((G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤
          ((G.isHermitian_adjMatrix ℂ).negInertia : ℤ) ∧
        ((G.isHermitian_adjMatrix ℂ).negInertia : ℤ) ≤
          (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)) := by
  simpa [posInertiaIndex_one_eq, negInertiaIndex_one_eq] using theorem_3_1 (1 : G.UnitGain)

/-- **Remark (`main.tex:553-555`, simple graph `p`-lower optimality)**: specialization of
Theorem 3.9 to `φ = 1` (`G.adjMatrix ℂ`). -/
theorem remark_simple_pLowerOptimal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    ((G.isHermitian_adjMatrix ℂ).posInertia : ℤ) =
        (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ↔
      PairwiseDisjointCycles G ∧ (∀ C : SimpleCycle G, 4 ∣ C.length) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  rw [← posInertiaIndex_one_eq, ← isPLowerOptimal_def, theorem_3_9]
  simp_rw [cycleType_one_eq_typeA_iff]

/-- **Remark (`main.tex:553-555`, simple graph `p`-upper optimality)**: specialization of
Theorem 3.10 to `φ = 1` (`G.adjMatrix ℂ`). -/
theorem remark_simple_pUpperOptimal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    ((G.isHermitian_adjMatrix ℂ).posInertia : ℤ) =
        (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ) ↔
      PairwiseDisjointCycles G ∧ (∀ C : SimpleCycle G, C.length % 4 = 1) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  rw [← posInertiaIndex_one_eq, ← isPUpperOptimal_def, theorem_3_10]
  simp_rw [cycleType_one_eq_typeC_iff]

/-- **Remark (`main.tex:553-555`, simple graph `n`-lower optimality)**: specialization of
Theorem 3.11 to `φ = 1` (`G.adjMatrix ℂ`). -/
theorem remark_simple_nLowerOptimal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    ((G.isHermitian_adjMatrix ℂ).negInertia : ℤ) =
        (G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ↔
      PairwiseDisjointCycles G ∧ (∀ C : SimpleCycle G, 4 ∣ C.length) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  rw [← negInertiaIndex_one_eq, ← isNLowerOptimal_def, theorem_3_11]
  simp_rw [cycleType_one_eq_typeA_iff]

/-- **Remark (`main.tex:553-555`, simple graph `n`-upper optimality)**: specialization of
Theorem 3.12 to `φ = 1` (`G.adjMatrix ℂ`). -/
theorem remark_simple_nUpperOptimal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    ((G.isHermitian_adjMatrix ℂ).negInertia : ℤ) =
        (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ) ↔
      PairwiseDisjointCycles G ∧ (∀ C : SimpleCycle G, C.length % 4 = 3) ∧
        (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize := by
  rw [← negInertiaIndex_one_eq, ← isNUpperOptimal_def, theorem_3_12]
  simp_rw [cycleType_one_eq_typeD_iff]

/-- Predicate asserting that `φ` is a signed-graph unit gain (`φ(→E) ⊆ {1, -1}`). -/
def IsSignedUnitGain {G : SimpleGraph V} (φ : G.UnitGain) : Prop :=
  ∀ u v (h : G.Adj u v), φ.toFun u v h = 1 ∨ φ.toFun u v h = -1

/-- Definitional unfolding of `IsSignedUnitGain`. -/
theorem isSignedUnitGain_def {G : SimpleGraph V} (φ : G.UnitGain) :
    IsSignedUnitGain φ ↔ ∀ u v (h : G.Adj u v), φ.toFun u v h = 1 ∨ φ.toFun u v h = -1 :=
  Iff.rfl

/-- Characterization of `IsSignedUnitGain`. -/
theorem isSignedUnitGain_iff {G : SimpleGraph V} (φ : G.UnitGain) :
    IsSignedUnitGain φ ↔ ∀ u v (h : G.Adj u v), φ.toFun u v h = 1 ∨ φ.toFun u v h = -1 :=
  Iff.rfl

/-- Every simple unit gain graph is a signed unit gain graph. -/
theorem isSignedUnitGain_of_isSimpleUnitGain {G : SimpleGraph V} {φ : G.UnitGain}
    (h : IsSimpleUnitGain φ) : IsSignedUnitGain φ :=
  fun u v hadj ↦ Or.inl (h u v hadj)

/-- Every unit gain induced by a `ℤˣ`-valued signed edge labeling satisfies `IsSignedUnitGain`. -/
theorem isSignedUnitGain_ofEdgeLabeling {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsSignedUnitGain (UnitGain.ofEdgeLabeling σ) := fun u v h ↦ by
  rw [UnitGain.ofEdgeLabeling_apply]
  split_ifs <;> simp

/-- Equivalence between `IsSignedUnitGain φ` and realizing `φ` as `UnitGain.ofEdgeLabeling σ`. -/
theorem isSignedUnitGain_iff_exists_ofEdgeLabeling {G : SimpleGraph V} (φ : G.UnitGain) :
    IsSignedUnitGain φ ↔ ∃ σ : G.EdgeLabeling ℤˣ, φ = UnitGain.ofEdgeLabeling σ := by
  classical
  constructor
  · intro hs
    let f : (x y : V) → G.Adj x y → ℤˣ := fun x y h ↦ if φ.toFun x y h = 1 then 1 else -1
    have hneg_ne : (-1 : Circle) ≠ 1 := by
      intro h; have := congrArg (fun z : Circle ↦ (z : ℂ)) h; norm_num at this
    have hf_symm : ∀ (x y : V) (h : G.Adj x y), f y x h.symm = f x y h := fun x y h ↦ by
      dsimp only [f]
      rcases hs x y h with h1 | h1
      · have h2 : φ.toFun y x h.symm = 1 := by rw [φ.apply_symm h, h1, inv_one]
        simp [h1, h2]
      · have h2 : φ.toFun y x h.symm = -1 := by
          rw [φ.apply_symm h, h1]; exact Circle.ext (by simp)
        simp [h1, h2, hneg_ne]
    refine ⟨EdgeLabeling.mk f hf_symm, UnitGain.ext_apply_iff.mpr fun u v h ↦ ?_⟩
    rw [UnitGain.ofEdgeLabeling_apply, EdgeLabeling.get_mk]
    dsimp only [f]
    rcases hs u v h with h1 | h1
    · simp [h1]
    · have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp [h1, hneg_ne, hne1]
  · rintro ⟨σ, rfl⟩
    exact isSignedUnitGain_ofEdgeLabeling σ

private lemma walk_gain_of_isSignedUnitGain {G : SimpleGraph V} {φ : G.UnitGain}
    (hs : IsSignedUnitGain φ) : ∀ {u v : V} (w : G.Walk u v), w.gain φ = 1 ∨ w.gain φ = -1
  | _, _, .nil => Or.inl rfl
  | u, _, .cons h p => by
    rw [Walk.gain_cons]
    rcases hs u _ h with h1 | h1 <;> rcases walk_gain_of_isSignedUnitGain hs p with hp | hp <;>
      simp [h1, hp, Circle.ext_iff]

/-- Signed unit gain graphs never contain Type E cycles. -/
theorem cycleType_ne_typeE_of_isSignedUnitGain {G : SimpleGraph V} {φ : G.UnitGain}
    (hs : IsSignedUnitGain φ) (C : SimpleCycle G) : cycleType φ C ≠ .typeE := by
  rw [ne_eq, cycleType_eq_typeE_iff]
  rintro ⟨u, c, _, _, _, hre⟩
  have hpow : ∀ k : ℕ, ((-1 : ℂ) ^ k : ℂ) = 1 ∨ (-1 : ℂ) ^ k = -1 := fun k ↦ by
    rcases Nat.even_or_odd k with hk | hk
    · exact Or.inl hk.neg_one_pow
    · exact Or.inr hk.neg_one_pow
  rcases hpow ((c.length - 1) / 2) with h1 | h1 <;>
    rcases walk_gain_of_isSignedUnitGain hs c with h2 | h2 <;>
    simp [h1, h2] at hre

/-- **Remark (`main.tex:553-555`, signed graph bounds)**: Theorem 3.1 specialized to any signed
graph `σ : G.EdgeLabeling ℤˣ`. -/
theorem remark_signed_bounds [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) :
    ((G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤
          (posInertiaIndex (UnitGain.ofEdgeLabeling σ) : ℤ) ∧
        (posInertiaIndex (UnitGain.ofEdgeLabeling σ) : ℤ) ≤
          (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)) ∧
      ((G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤
          (negInertiaIndex (UnitGain.ofEdgeLabeling σ) : ℤ) ∧
        (negInertiaIndex (UnitGain.ofEdgeLabeling σ) : ℤ) ≤
          (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)) :=
  theorem_3_1 (UnitGain.ofEdgeLabeling σ)

/-- **Remark (`main.tex:553-555`, signed graph optimality)**: Theorems 3.9–3.12 specialized to any
signed graph `σ : G.EdgeLabeling ℤˣ`. -/
theorem remark_signed_optimality [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    (IsPLowerOptimal (UnitGain.ofEdgeLabeling σ) ↔
        PairwiseDisjointCycles G ∧
          (∀ C : SimpleCycle G, cycleType (UnitGain.ofEdgeLabeling σ) C = .typeA) ∧
          (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) ∧
      (IsPUpperOptimal (UnitGain.ofEdgeLabeling σ) ↔
        PairwiseDisjointCycles G ∧
          (∀ C : SimpleCycle G, cycleType (UnitGain.ofEdgeLabeling σ) C = .typeC) ∧
          (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) ∧
      (IsNLowerOptimal (UnitGain.ofEdgeLabeling σ) ↔
        PairwiseDisjointCycles G ∧
          (∀ C : SimpleCycle G, cycleType (UnitGain.ofEdgeLabeling σ) C = .typeA) ∧
          (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) ∧
      (IsNUpperOptimal (UnitGain.ofEdgeLabeling σ) ↔
        PairwiseDisjointCycles G ∧
          (∀ C : SimpleCycle G, cycleType (UnitGain.ofEdgeLabeling σ) C = .typeD) ∧
          (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) :=
  ⟨theorem_3_9 _, theorem_3_10 _, theorem_3_11 _, theorem_3_12 _⟩

/-- The imaginary unit `i` as an element of `Circle`. -/
@[expose] noncomputable def circleI : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

/-- Definitional unfolding of `circleI`. -/
theorem circleI_def : circleI = ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩ := rfl

/-- Complex coercion of `circleI` equals `Complex.I`. -/
@[simp]
theorem circleI_coe : (circleI : ℂ) = Complex.I := rfl

/-- Inversion of `circleI` inside `Circle` equals `-circleI`. -/
@[simp]
theorem circleI_inv : circleI⁻¹ = -circleI := by
  apply Circle.ext
  simp [Circle.coe_inv]

/-- Predicate asserting that `φ` is a mixed-graph unit gain (`φ(→E) ⊆ {1, i, -i}`). -/
def IsMixedUnitGain {G : SimpleGraph V} (φ : G.UnitGain) : Prop :=
  ∀ u v (h : G.Adj u v),
    φ.toFun u v h = 1 ∨ φ.toFun u v h = circleI ∨ φ.toFun u v h = circleI⁻¹

/-- Definitional unfolding of `IsMixedUnitGain`. -/
theorem isMixedUnitGain_def {G : SimpleGraph V} (φ : G.UnitGain) :
    IsMixedUnitGain φ ↔
      ∀ u v (h : G.Adj u v),
        φ.toFun u v h = 1 ∨ φ.toFun u v h = circleI ∨ φ.toFun u v h = circleI⁻¹ :=
  Iff.rfl

/-- Characterization of `IsMixedUnitGain`. -/
theorem isMixedUnitGain_iff {G : SimpleGraph V} (φ : G.UnitGain) :
    IsMixedUnitGain φ ↔
      ∀ u v (h : G.Adj u v),
        φ.toFun u v h = 1 ∨ φ.toFun u v h = circleI ∨ φ.toFun u v h = circleI⁻¹ :=
  Iff.rfl

/-- Every simple unit gain graph is a mixed unit gain graph. -/
theorem isMixedUnitGain_of_isSimpleUnitGain {G : SimpleGraph V} {φ : G.UnitGain}
    (h : IsSimpleUnitGain φ) : IsMixedUnitGain φ :=
  fun u v hadj ↦ Or.inl (h u v hadj)

/-- Unit gain graph of a mixed graph whose directed arcs are given by an oriented sub-relation
`dir` of `G.Adj`, assigning `i` on forward arcs, `-i = i⁻¹` on reverse arcs, and `1` on undirected
edges. -/
noncomputable def ofMixedDir {G : SimpleGraph V} (dir : V → V → Prop)
    (hdir : ∀ u v, dir u v → G.Adj u v ∧ ¬ dir v u) : G.UnitGain where
  toFun u v _ :=
    let _ := Classical.propDecidable
    if dir u v then circleI else if dir v u then circleI⁻¹ else 1
  symm' u v _ := by
    classical
    by_cases huv : dir u v
    · have hvu : ¬ dir v u := (hdir u v huv).2
      simp [huv, hvu]
    · by_cases hvu : dir v u
      · simp [huv, hvu]
      · simp [huv, hvu]

/-- Definitional evaluation of `ofMixedDir` as a function of oriented edges. -/
theorem ofMixedDir_def {G : SimpleGraph V} (dir : V → V → Prop)
    (hdir : ∀ u v, dir u v → G.Adj u v ∧ ¬ dir v u) :
    (ofMixedDir dir hdir).toFun = fun u v _ ↦
      let _ := Classical.propDecidable
      if dir u v then circleI else if dir v u then circleI⁻¹ else 1 := by
  rfl

/-- Evaluation of `ofMixedDir` on an oriented edge. -/
@[simp]
theorem ofMixedDir_apply {G : SimpleGraph V} (dir : V → V → Prop)
    (hdir : ∀ u v, dir u v → G.Adj u v ∧ ¬ dir v u) {u v : V} (h : G.Adj u v) :
    (ofMixedDir dir hdir).toFun u v h =
      let _ := Classical.propDecidable
      if dir u v then circleI else if dir v u then circleI⁻¹ else 1 := by
  rfl

/-- Every `ofMixedDir dir hdir` satisfies `IsMixedUnitGain`. -/
theorem isMixedUnitGain_ofMixedDir {G : SimpleGraph V} (dir : V → V → Prop)
    (hdir : ∀ u v, dir u v → G.Adj u v ∧ ¬ dir v u) :
    IsMixedUnitGain (ofMixedDir dir hdir) := fun u v h ↦ by
  classical
  rw [ofMixedDir_apply]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

/-- Characterization of `IsMixedUnitGain` as precisely the unit gains coming from mixed-graph
orientations `ofMixedDir`. -/
theorem isMixedUnitGain_iff_exists_ofMixedDir {G : SimpleGraph V} (φ : G.UnitGain) :
    IsMixedUnitGain φ ↔
      ∃ (dir : V → V → Prop) (hdir : ∀ u v, dir u v → G.Adj u v ∧ ¬ dir v u),
        φ = ofMixedDir dir hdir := by
  classical
  constructor
  · intro hm
    let dir : V → V → Prop := fun u v ↦ ∃ h : G.Adj u v, φ.toFun u v h = circleI
    have hne_i : circleI⁻¹ ≠ circleI := by
      intro h
      have him := congrArg (fun z : Circle ↦ (z : ℂ).im) h
      norm_num at him
    have hne_1i : (1 : Circle) ≠ circleI := by
      intro h
      have him := congrArg (fun z : Circle ↦ (z : ℂ).im) h
      norm_num at him
    have hdir : ∀ u v, dir u v → G.Adj u v ∧ ¬ dir v u := fun u v ⟨h, hval⟩ ↦
      ⟨h, fun ⟨h', hval'⟩ ↦ hne_i (by
        calc
          circleI⁻¹ = (φ.toFun u v h)⁻¹ := by rw [hval]
          _ = φ.toFun v u h' := (φ.apply_symm h).symm
          _ = circleI := hval')⟩
    refine ⟨dir, hdir, UnitGain.ext_apply_iff.mpr fun u v h ↦ ?_⟩
    rw [ofMixedDir_apply]
    rcases hm u v h with h1 | hi | hinv
    · have hu : ¬ dir u v := fun ⟨_, hv⟩ ↦ hne_1i (h1.symm.trans hv)
      have hv : ¬ dir v u := fun ⟨_, hv'⟩ ↦ hne_1i (by
        have heq : φ.toFun v u h.symm = 1 := by rw [φ.apply_symm h, h1, inv_one]
        exact heq.symm.trans hv')
      simp only [hu, hv, ↓reduceIte, h1]
    · have hu : dir u v := ⟨h, hi⟩
      simp only [hu, ↓reduceIte, hi]
    · have hv : dir v u := ⟨h.symm, by rw [φ.apply_symm h, hinv, inv_inv]⟩
      have hu : ¬ dir u v := (hdir v u hv).2
      simp only [hu, hv, ↓reduceIte, hinv]
  · rintro ⟨dir, hdir, rfl⟩
    exact isMixedUnitGain_ofMixedDir dir hdir

/-- **Remark (`main.tex:553-555`, mixed graph bounds)**: Theorem 3.1 specialized to any mixed
graph `ofMixedDir dir hdir`. -/
theorem remark_mixed_bounds [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (dir : V → V → Prop) (hdir : ∀ u v, dir u v → G.Adj u v ∧ ¬ dir v u) :
    ((G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤
          (posInertiaIndex (ofMixedDir dir hdir) : ℤ) ∧
        (posInertiaIndex (ofMixedDir dir hdir) : ℤ) ≤
          (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)) ∧
      ((G.maxMatchingSize : ℤ) - (G.cyclomaticNumber : ℤ) ≤
          (negInertiaIndex (ofMixedDir dir hdir) : ℤ) ∧
        (negInertiaIndex (ofMixedDir dir hdir) : ℤ) ≤
          (G.maxMatchingSize : ℤ) + (G.cyclomaticNumber : ℤ)) :=
  theorem_3_1 (ofMixedDir dir hdir)

/-- **Remark (`main.tex:553-555`, mixed graph optimality)**: Theorems 3.9–3.12 specialized to any
mixed graph `ofMixedDir dir hdir`. -/
theorem remark_mixed_optimality [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (dir : V → V → Prop) (hdir : ∀ u v, dir u v → G.Adj u v ∧ ¬ dir v u)
    [Fintype ((cycleVertSet G)ᶜ : Set V)] :
    (IsPLowerOptimal (ofMixedDir dir hdir) ↔
        PairwiseDisjointCycles G ∧
          (∀ C : SimpleCycle G, cycleType (ofMixedDir dir hdir) C = .typeA) ∧
          (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) ∧
      (IsPUpperOptimal (ofMixedDir dir hdir) ↔
        PairwiseDisjointCycles G ∧
          (∀ C : SimpleCycle G, cycleType (ofMixedDir dir hdir) C = .typeC) ∧
          (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) ∧
      (IsNLowerOptimal (ofMixedDir dir hdir) ↔
        PairwiseDisjointCycles G ∧
          (∀ C : SimpleCycle G, cycleType (ofMixedDir dir hdir) C = .typeA) ∧
          (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) ∧
      (IsNUpperOptimal (ofMixedDir dir hdir) ↔
        PairwiseDisjointCycles G ∧
          (∀ C : SimpleCycle G, cycleType (ofMixedDir dir hdir) C = .typeD) ∧
          (cycleQuotient G).maxMatchingSize = (G.induce (cycleVertSet G)ᶜ).maxMatchingSize) :=
  ⟨theorem_3_9 _, theorem_3_10 _, theorem_3_11 _, theorem_3_12 _⟩

end RemarkSpecializations

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

/-- Complex unit gain on `cycleGraph n` assigning `z` to the oriented edge `0 → 1` (`z⁻¹` on
`1 → 0`) and `1` to all other edges. -/
noncomputable def cycleEdgeGain (n : ℕ) (z : Circle) : (cycleGraph n).UnitGain where
  toFun (u v : Fin n) _ :=
    if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then z else if (u : ℕ) = 1 ∧ (v : ℕ) = 0 then z⁻¹ else 1
  symm' (u v : Fin n) _ := by
    by_cases h01 : (u : ℕ) = 0 ∧ (v : ℕ) = 1
    · simp [h01]
    · by_cases h10 : (u : ℕ) = 1 ∧ (v : ℕ) = 0
      · simp [h10]
      · have hvu1 : ¬ ((v : ℕ) = 0 ∧ (u : ℕ) = 1) := fun h ↦ h10 ⟨h.2, h.1⟩
        have hvu2 : ¬ ((v : ℕ) = 1 ∧ (u : ℕ) = 0) := fun h ↦ h01 ⟨h.2, h.1⟩
        simp [h01, h10, hvu1, hvu2]

/-- Definitional evaluation of `cycleEdgeGain` as a function of oriented edges. -/
theorem cycleEdgeGain_def (n : ℕ) (z : Circle) :
    (cycleEdgeGain n z).toFun = fun (u v : Fin n) _ ↦
      if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then z else if (u : ℕ) = 1 ∧ (v : ℕ) = 0 then z⁻¹ else 1 := by
  rfl

/-- Evaluation of `cycleEdgeGain` on an edge of `cycleGraph n`. -/
@[simp]
theorem cycleEdgeGain_apply {n : ℕ} (z : Circle) {u v : Fin n} (h : (cycleGraph n).Adj u v) :
    (cycleEdgeGain n z).toFun u v h =
      if (u : ℕ) = 0 ∧ (v : ℕ) = 1 then z else if (u : ℕ) = 1 ∧ (v : ℕ) = 0 then z⁻¹ else 1 := by
  rfl

private def c3Walk : (cycleGraph 3).Walk 0 0 :=
  .cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 3) 0)
    (.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 3) 1)
      (.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 3) 2) .nil))

private lemma c3Walk_isCycle : c3Walk.IsCycle := by
  refine (Walk.cons_isCycle_iff _ _).mpr ⟨(Walk.isPath_def _).mpr ?_, ?_⟩ <;> decide

private def c4Walk : (cycleGraph 4).Walk 0 0 :=
  .cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 0)
    (.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 1)
      (.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 2)
        (.cons (TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 4) 3) .nil)))

private lemma c4Walk_isCycle : c4Walk.IsCycle := by
  refine (Walk.cons_isCycle_iff _ _).mpr ⟨(Walk.isPath_def _).mpr ?_, ?_⟩ <;> decide

private lemma c3Walk_gain_cycleEdgeGain (z : Circle) :
    c3Walk.gain (cycleEdgeGain 3 z) = z := by
  simp [c3Walk, Walk.gain_cons, Walk.gain_nil]

private lemma c4Walk_gain_cycleEdgeGain (z : Circle) :
    c4Walk.gain (cycleEdgeGain 4 z) = z := by
  simp [c4Walk, Walk.gain_cons, Walk.gain_nil]

private lemma cycleGraph_cyclomaticNumber_eq_one_w {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).cyclomaticNumber = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hhand := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg :
      ∑ _v : Fin (m + 3), (cycleGraph (m + 3)).degree _v = 2 * Fintype.card (Fin (m + 3)) :=
    (Finset.sum_congr rfl fun _ _ ↦ cycleGraph_degree_three_le).trans (by simp [mul_comm])
  have hc : (cycleGraph (m + 3)).cyclomaticNumber =
      (cycleGraph (m + 3)).edgeFinset.card + 1 - Fintype.card (Fin (m + 3)) := by
    convert (@connected_cycleGraph_add_one (m + 2)).cyclomaticNumber_eq
  rw [Fintype.card_fin] at hdeg hc
  omega

/-- **Witness (Type A, `le:2.8` & `th:3.1` lower sharpness)**: `C_4^1` is simple of Type A with
`m(C_4) = 2`, `c(C_4) = 1`, `p(C_4^1) = n(C_4^1) = 1 = m - c`, and both `IsPLowerOptimal` and
`IsNLowerOptimal`. -/
theorem witness_cycle_typeA :
    ∃ γ : (cycleGraph 4).SimpleCycle,
      let φ : (cycleGraph 4).UnitGain := 1
      IsSimpleUnitGain φ ∧ cycleType φ γ = .typeA ∧
        (cycleGraph 4).maxMatchingSize = 2 ∧ (cycleGraph 4).cyclomaticNumber = 1 ∧
        posInertiaIndex φ = 1 ∧ negInertiaIndex φ = 1 ∧
        IsPLowerOptimal φ ∧ IsNLowerOptimal φ := by
  let γ := SimpleCycle.ofWalk c4Walk c4Walk_isCycle
  let φ : (cycleGraph 4).UnitGain := 1
  have hA : cycleType φ γ = .typeA :=
    (cycleType_one_eq_typeA_iff (cycleGraph 4) γ).mpr (by decide)
  have h8 := lemma_2_8_typeA (by decide : 3 ≤ 4) Iso.refl φ hA
  have hm := maxMatchingSize_cycleGraph 4
  have hc := cycleGraph_cyclomaticNumber_eq_one_w (by decide : 3 ≤ 4)
  refine ⟨γ, (isSimpleUnitGain_iff_eq_one φ).mpr rfl, hA, hm, hc, h8.1, h8.2, ?_, ?_⟩
  · rw [isPLowerOptimal_def, h8.1, hm, hc]; norm_num
  · rw [isNLowerOptimal_def, h8.2, hm, hc]; norm_num

/-- **Witness (Type B, `le:2.8` & `th:3.1` strict interiority)**: `C_4` with a single edge gain `-1`
is signed of Type B with `m(C_4) = 2`, `c(C_4) = 1`, and `m - c < p = n = 2 < m + c`. -/
theorem witness_cycle_typeB :
    ∃ γ : (cycleGraph 4).SimpleCycle,
      let φ := cycleEdgeGain 4 (-1)
      IsSignedUnitGain φ ∧ cycleType φ γ = .typeB ∧
        posInertiaIndex φ = 2 ∧ negInertiaIndex φ = 2 ∧
        ((cycleGraph 4).maxMatchingSize : ℤ) - ((cycleGraph 4).cyclomaticNumber : ℤ) <
          (posInertiaIndex φ : ℤ) ∧
        (posInertiaIndex φ : ℤ) <
          ((cycleGraph 4).maxMatchingSize : ℤ) + ((cycleGraph 4).cyclomaticNumber : ℤ) := by
  let γ := SimpleCycle.ofWalk c4Walk c4Walk_isCycle
  let φ := cycleEdgeGain 4 (-1)
  have hs : IsSignedUnitGain φ := fun u v h ↦ by
    rw [cycleEdgeGain_apply]; split_ifs <;> simp
  have hB : cycleType φ γ = .typeB := by
    rw [cycleType_eq_typeB_iff]
    refine ⟨0, c4Walk, c4Walk_isCycle, rfl, by decide, ?_⟩
    rw [c4Walk_gain_cycleEdgeGain]
    simp [c4Walk]
    norm_num
  have h8 := lemma_2_8_typeB (by decide : 3 ≤ 4) Iso.refl φ hB
  have hm := maxMatchingSize_cycleGraph 4
  have hc := cycleGraph_cyclomaticNumber_eq_one_w (by decide : 3 ≤ 4)
  have hp : posInertiaIndex (cycleEdgeGain 4 (-1)) = 2 := h8.1
  refine ⟨γ, hs, hB, h8.1, h8.2, ?_, ?_⟩ <;> omega

/-- **Witness (Type C, `le:2.8` & `th:3.1` `p`-upper sharpness)**: `C_3^{-1}` is signed of Type C
with `m(C_3) = 1`, `c(C_3) = 1`, `p(C_3^{-1}) = 2 = m + c` (`IsPUpperOptimal`), and
`n(C_3^{-1}) = 1`. -/
theorem witness_cycle_typeC :
    ∃ γ : (cycleGraph 3).SimpleCycle,
      let φ : (cycleGraph 3).UnitGain := -1
      IsSignedUnitGain φ ∧ cycleType φ γ = .typeC ∧
        (cycleGraph 3).maxMatchingSize = 1 ∧ (cycleGraph 3).cyclomaticNumber = 1 ∧
        posInertiaIndex φ = 2 ∧ negInertiaIndex φ = 1 ∧ IsPUpperOptimal φ := by
  let γ := SimpleCycle.ofWalk c3Walk c3Walk_isCycle
  let φ : (cycleGraph 3).UnitGain := -1
  have hs : IsSignedUnitGain φ := fun u v h ↦ Or.inr (UnitGain.neg_apply 1 h)
  have hD : cycleType (1 : (cycleGraph 3).UnitGain) γ = .typeD :=
    (cycleType_one_eq_typeD_iff (cycleGraph 3) γ).mpr (by decide)
  have hC : cycleType φ γ = .typeC := (cycleType_neg_eq_typeC_iff 1 γ).mpr hD
  have h8 := lemma_2_8_typeC (by decide : 3 ≤ 3) Iso.refl φ hC
  have hm := maxMatchingSize_cycleGraph 3
  have hc := cycleGraph_cyclomaticNumber_eq_one_w (by decide : 3 ≤ 3)
  refine ⟨γ, hs, hC, hm, hc, h8.1, h8.2, ?_⟩
  rw [isPUpperOptimal_def, h8.1, hm, hc]; norm_num

/-- **Witness (Type D, `le:2.8` & `th:3.1` `n`-upper sharpness)**: `C_3^1` is simple of Type D with
`m(C_3) = 1`, `c(C_3) = 1`, `p(C_3^1) = 1`, and `n(C_3^1) = 2 = m + c` (`IsNUpperOptimal`). -/
theorem witness_cycle_typeD :
    ∃ γ : (cycleGraph 3).SimpleCycle,
      let φ : (cycleGraph 3).UnitGain := 1
      IsSimpleUnitGain φ ∧ cycleType φ γ = .typeD ∧
        posInertiaIndex φ = 1 ∧ negInertiaIndex φ = 2 ∧ IsNUpperOptimal φ := by
  let γ := SimpleCycle.ofWalk c3Walk c3Walk_isCycle
  let φ : (cycleGraph 3).UnitGain := 1
  have hD : cycleType φ γ = .typeD :=
    (cycleType_one_eq_typeD_iff (cycleGraph 3) γ).mpr (by decide)
  have h8 := lemma_2_8_typeD (by decide : 3 ≤ 3) Iso.refl φ hD
  have hm := maxMatchingSize_cycleGraph 3
  have hc := cycleGraph_cyclomaticNumber_eq_one_w (by decide : 3 ≤ 3)
  refine ⟨γ, (isSimpleUnitGain_iff_eq_one φ).mpr rfl, hD, h8.1, h8.2, ?_⟩
  rw [isNUpperOptimal_def, h8.2, hm, hc]; norm_num

/-- **Witness (Type E, `le:2.8` & `th:3.1` strict interiority)**: `C_3` with a single edge gain `i`
is mixed of Type E with `m(C_3) = 1`, `c(C_3) = 1`, and `m - c < p = n = 1 < m + c`. -/
theorem witness_cycle_typeE :
    ∃ γ : (cycleGraph 3).SimpleCycle,
      let φ := cycleEdgeGain 3 circleI
      IsMixedUnitGain φ ∧ cycleType φ γ = .typeE ∧
        posInertiaIndex φ = 1 ∧ negInertiaIndex φ = 1 ∧
        ((cycleGraph 3).maxMatchingSize : ℤ) - ((cycleGraph 3).cyclomaticNumber : ℤ) <
          (posInertiaIndex φ : ℤ) ∧
        (posInertiaIndex φ : ℤ) <
          ((cycleGraph 3).maxMatchingSize : ℤ) + ((cycleGraph 3).cyclomaticNumber : ℤ) := by
  let γ := SimpleCycle.ofWalk c3Walk c3Walk_isCycle
  let φ := cycleEdgeGain 3 circleI
  have hmix : IsMixedUnitGain φ := fun u v h ↦ by
    rw [cycleEdgeGain_apply]; split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  have hE : cycleType φ γ = .typeE := by
    rw [cycleType_eq_typeE_iff]
    refine ⟨0, c3Walk, c3Walk_isCycle, rfl, by decide, ?_⟩
    rw [c3Walk_gain_cycleEdgeGain, circleI_coe]
    simp [c3Walk]
  have h8 := lemma_2_8_typeE (by decide : 3 ≤ 3) Iso.refl φ hE
  have hm := maxMatchingSize_cycleGraph 3
  have hc := cycleGraph_cyclomaticNumber_eq_one_w (by decide : 3 ≤ 3)
  have hp : posInertiaIndex (cycleEdgeGain 3 circleI) = 1 := h8.1
  refine ⟨γ, hmix, hE, h8.1, h8.2, ?_, ?_⟩ <;> omega

/-- Tadpole-type graph obtained by joining vertex `0` of `cycleGraph n` to vertex `0` of `K_2`
(`⊤ : SimpleGraph (Fin 2)`), serving as a connected `IsClassG` (`𝔊`) family for `n ≥ 3`. -/
@[expose] def tadpoleK2 (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin 2) :=
  joinByEdge (cycleGraph n) (⊤ : SimpleGraph (Fin 2)) 0 0

/-- Definitional unfolding of `tadpoleK2`. -/
theorem tadpoleK2_def (n : ℕ) [NeZero n] :
    tadpoleK2 n = joinByEdge (cycleGraph n) (⊤ : SimpleGraph (Fin 2)) 0 0 := rfl

/-- Decidable adjacency relation on `tadpoleK2 n`. -/
instance instDecidableRelTadpoleK2 (n : ℕ) [NeZero n] : DecidableRel (tadpoleK2 n).Adj :=
  instDecidableRelJoinByEdge (G₁ := cycleGraph n) (G₂ := (⊤ : SimpleGraph (Fin 2))) 0 0

private lemma isAcyclic_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsAcyclic := fun _ c hc ↦ by
  have h3 := (SimpleCycle.ofWalk c hc).three_le_length
  have h2 := (SimpleCycle.ofWalk c hc).length_le_card
  rw [SimpleCycle.length_ofWalk] at h3 h2
  simp at h2
  omega

private lemma isAcyclic_bot_unit : (⊥ : SimpleGraph Unit).IsAcyclic := fun _ c hc ↦ by
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ _ _ h _ => exact h

private lemma isTree_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  refine (isTree_iff _).mpr ⟨Connected.mk fun a b ↦ ?_, isAcyclic_top_fin_two⟩
  rcases eq_or_ne a b with rfl | hab
  · exact Reachable.refl _
  · exact (show (⊤ : SimpleGraph (Fin 2)).Adj a b from hab).reachable

private lemma tadpoleK2_connected {n : ℕ} (hn : 3 ≤ n) [NeZero n] : (tadpoleK2 n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : (cycleGraph (m + 1)).Connected := connected_cycleGraph_add_one
  have hk : (⊤ : SimpleGraph (Fin 2)).Connected := isTree_top_fin_two.connected
  have h0 : ∀ x : Fin (m + 1) ⊕ Fin 2, (tadpoleK2 (m + 1)).Reachable (.inl 0) x := by
    rintro (a | b)
    · exact (hc 0 a).map ⟨Sum.inl, fun {u v} h ↦ (joinByEdge_adj_inl_inl _ _ 0 0 u v).mpr h⟩
    · have hadj : (tadpoleK2 (m + 1)).Adj (.inl 0) (.inr 0) :=
        (joinByEdge_adj_inl_inr (cycleGraph (m + 1)) (⊤ : SimpleGraph (Fin 2)) 0 0 0 0).mpr
          ⟨rfl, rfl⟩
      exact hadj.reachable.trans
        ((hk 0 b).map ⟨Sum.inr, fun {u v} h ↦ (joinByEdge_adj_inr_inr _ _ 0 0 u v).mpr h⟩)
  exact Connected.mk fun x y ↦ (h0 x).symm.trans (h0 y)

private lemma tadpoleK2_isClassG {n : ℕ} (hn : 3 ≤ n) [NeZero n] : IsClassG (tadpoleK2 n) := by
  classical
  have hdisj : PairwiseDisjointCycles (tadpoleK2 n) := by
    rw [tadpoleK2_def, pairwiseDisjointCycles_joinByEdge_iff]
    refine ⟨pairwiseDisjointCycles_iff.mpr fun _ _ hne ↦
        absurd ((subsingleton_simpleCycle_cycleGraph hn).elim _ _) hne,
      pairwiseDisjointCycles_iff.mpr fun C _ _ ↦ by
        obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
        exact False.elim (isAcyclic_top_fin_two c hc)⟩
  obtain ⟨_, c₀, hc₀⟩ := exists_isCycle_cycleGraph hn
  have hnot_acyc : ¬ (tadpoleK2 n).IsAcyclic := fun hacyc ↦
    hacyc _ (hc₀.map (f := ⟨Sum.inl, fun {u v} h ↦ (joinByEdge_adj_inl_inl _ _ 0 0 u v).mpr h⟩)
      Sum.inl_injective)
  refine isClassG_iff.mpr ⟨hnot_acyc, hdisj, fun hc ↦ ?_⟩
  let c₀' := (tadpoleK2 n).connectedComponentMk (.inl 0)
  have hmem : ∀ z : Fin n ⊕ Fin 2, z ∈ c₀' := fun z ↦
    ConnectedComponent.sound (tadpoleK2_connected hn z (.inl 0))
  let iso : c₀'.toSimpleGraph ≃g tadpoleK2 n :=
    ⟨⟨Subtype.val, fun z ↦ ⟨z, hmem z⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun {a b} ↦ c₀'.toSimpleGraph_adj a.2 b.2⟩
  rcases hc c₀' with htree | ⟨m, hm, ⟨eC⟩⟩
  · exact hnot_acyc fun x p hp ↦ htree.isAcyclic (p.map iso.symm.toHom) (hp.map iso.symm.injective)
  · have hdeg1 : (tadpoleK2 n).degree (.inr (1 : Fin 2)) = 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hnbr : (tadpoleK2 n).neighborFinset (.inr (1 : Fin 2)) = {.inr 0} :=
        Finset.ext fun z ↦ by
          rw [(tadpoleK2 n).mem_neighborFinset, Finset.mem_singleton]
          rcases z with a | b
          · simp [tadpoleK2_def]
          · fin_cases b <;> simp [tadpoleK2_def]
      rw [hnbr, Finset.card_singleton]
    have hdeg_iso := SimpleGraph.Iso.degree_eq (iso.symm.trans eC) (.inr (1 : Fin 2))
    obtain ⟨k, hk⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    subst hk
    have hdeg2 : (cycleGraph (k + 3)).degree ((iso.symm.trans eC) (.inr 1)) = 2 :=
      cycleGraph_degree_three_le
    omega

private lemma maxMatchingSize_top_fin_two : (⊤ : SimpleGraph (Fin 2)).maxMatchingSize = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := (⊤ : SimpleGraph (Fin 2)).exists_isMatchingSet_card_eq_maxMatchingSize
    rw [← hcard]
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by
      by_contra hne
      have hdisj := hM.2 he₁ he₂ hne
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have ha1 : a₁ ≠ b₁ := hM.1 he₁
      have ha2 : a₂ ≠ b₂ := hM.1 he₂
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp_all
  · let M : Finset (Sym2 (Fin 2)) := {s(0, 1)}
    have hM : (⊤ : SimpleGraph (Fin 2)).IsMatchingSet (M : Set (Sym2 (Fin 2))) :=
      ⟨fun e he ↦ by
        simp only [M, Finset.coe_singleton, Set.mem_singleton_iff] at he
        subst he
        decide,
       fun e₁ he₁ e₂ he₂ hne ↦ by
         simp only [M, Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
         exact absurd (he₁.trans he₂.symm) hne⟩
    simpa [M] using hM.card_le_maxMatchingSize

private lemma tadpoleK2_matching_quotient_eq {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    [Fintype ((cycleVertSet (tadpoleK2 n))ᶜ : Set (Fin n ⊕ Fin 2))] :
    (cycleQuotient (tadpoleK2 n)).maxMatchingSize = 1 ∧
      ((tadpoleK2 n).induce (cycleVertSet (tadpoleK2 n))ᶜ).maxMatchingSize = 1 := by
  classical
  obtain ⟨_, c₀, hc₀⟩ := exists_isCycle_cycleGraph hn
  let γ₀ := SimpleCycle.ofWalk c₀ hc₀
  have hcyc_cyc : ∀ x : Fin n, x ∈ cycleVertSet (cycleGraph n) := fun x ↦
    mem_cycleVertSet_iff.mpr ⟨γ₀,
      (simpleCycle_cycleGraph_vertSet_eq_univ hn γ₀).symm ▸ Set.mem_univ x⟩
  have hcyc_iff : ∀ z : Fin n ⊕ Fin 2,
      z ∈ cycleVertSet (tadpoleK2 n) ↔ ∃ x : Fin n, z = .inl x := fun z ↦ by
    rcases z with x | y
    · rw [tadpoleK2_def, mem_cycleVertSet_joinByEdge_inl_iff]
      exact iff_of_true (hcyc_cyc x) ⟨x, rfl⟩
    · rw [tadpoleK2_def, mem_cycleVertSet_joinByEdge_inr_iff, mem_cycleVertSet_iff]
      exact iff_of_false
        (by
          rintro ⟨C, _⟩
          obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
          exact isAcyclic_top_fin_two c hc)
        (by rintro ⟨_, h⟩; cases h)
  let iso_compl : (tadpoleK2 n).induce (cycleVertSet (tadpoleK2 n))ᶜ ≃g
      (⊤ : SimpleGraph (Fin 2)) :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | .inl x => False.elim (hz ((hcyc_iff (.inl x)).mpr ⟨x, rfl⟩))
        | .inr y => y
      invFun := fun y ↦ ⟨.inr y, fun h ↦ by obtain ⟨_, hc⟩ := (hcyc_iff (.inr y)).mp h; cases hc⟩
      left_inv := fun ⟨z, hz⟩ ↦ match z with
        | .inl x => False.elim (hz ((hcyc_iff (.inl x)).mpr ⟨x, rfl⟩))
        | .inr _ => rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
        · exact False.elim (ha ((hcyc_iff (.inl a)).mpr ⟨a, rfl⟩))
        · exact False.elim (ha ((hcyc_iff (.inl a)).mpr ⟨a, rfl⟩))
        · exact False.elim (hb ((hcyc_iff (.inl b)).mpr ⟨b, rfl⟩))
        · change (a ≠ b) ↔ (tadpoleK2 n).Adj (.inr a) (.inr b)
          rw [tadpoleK2_def, joinByEdge_adj_inr_inr, top_adj] }
  have hm_compl : ((tadpoleK2 n).induce (cycleVertSet (tadpoleK2 n))ᶜ).maxMatchingSize = 1 :=
    (maxMatchingSize_congr iso_compl).trans maxMatchingSize_top_fin_two
  let P₃ := joinByEdge (⊥ : SimpleGraph Unit) (⊤ : SimpleGraph (Fin 2)) () 0
  have hP₃_acyc : P₃.IsAcyclic := fun _ c hc ↦ by
    let γ := SimpleCycle.ofWalk c hc
    rcases h : simpleCycleJoinByEdgeEquiv _ _ () 0 γ with γ₁ | γ₂ <;>
      obtain ⟨_, c', hc', _⟩ := (by first | exact γ₁.exists_ofWalk_eq | exact γ₂.exists_ofWalk_eq)
    · exact isAcyclic_bot_unit c' hc'
    · exact isAcyclic_top_fin_two c' hc'
  have _ : IsEmpty (SimpleCycle P₃) := ⟨fun C ↦ by
    obtain ⟨_, c, hc, _⟩ := C.exists_ofWalk_eq
    exact hP₃_acyc c hc⟩
  let iso_T : cycleQuotient P₃ ≃g P₃ :=
    { toFun := fun
        | .nonCyclic v => v.1
        | .cyclic C => IsEmpty.elim inferInstance C
      invFun := fun v ↦ .nonCyclic ⟨v, by
        rw [mem_cycleVertSet_iff]
        rintro ⟨C, _⟩
        exact IsEmpty.elim inferInstance C⟩
      left_inv := fun
        | .nonCyclic _ => rfl
        | .cyclic C => IsEmpty.elim inferInstance C
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {p q} ↦ by
        rcases p with v | C
        · rcases q with w | D
          · simp only [cycleQuotient_adj_iff, ne_eq, CycleQuotientVert.nonCyclic.injEq,
              Subtype.ext_iff, cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff, exists_eq_left]
            exact ⟨fun h ↦ ⟨P₃.ne_of_adj h, h⟩, And.right⟩
          · exact IsEmpty.elim inferInstance D
        · exact IsEmpty.elim inferInstance C }
  have hm_P₃ : P₃.maxMatchingSize = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨M, hM, hcard⟩ := P₃.exists_isMatchingSet_card_eq_maxMatchingSize
      have hhit : ∀ e ∈ M, Sum.inr (0 : Fin 2) ∈ e := fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        have hadj := hM.1 he
        rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
        · simp [P₃] at hadj
        · obtain ⟨_, rfl⟩ := (joinByEdge_adj_inl_inr _ _ () 0 () b).mp hadj
          exact Sym2.mem_mk_right _ _
        · obtain ⟨rfl, _⟩ := (joinByEdge_adj_inr_inl _ _ () 0 a ()).mp hadj
          exact Sym2.mem_mk_left _ _
        · have hab : a ≠ b := by simpa [P₃] using hadj
          fin_cases a <;> fin_cases b <;> simp_all
      rw [← hcard]
      exact Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (hM.2 he₁ he₂ hne) (hhit e₁ he₁) (hhit e₂ he₂)
    · let M : Finset (Sym2 (Unit ⊕ Fin 2)) := {s(.inl (), .inr 0)}
      have hM : P₃.IsMatchingSet (M : Set (Sym2 (Unit ⊕ Fin 2))) :=
        ⟨fun e he ↦ by
          simp only [M, Finset.coe_singleton, Set.mem_singleton_iff] at he; subst he; simp [P₃],
         fun e₁ he₁ e₂ he₂ hne ↦ by
           simp only [M, Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
           exact absurd (he₁.trans he₂.symm) hne⟩
      simpa [M] using hM.card_le_maxMatchingSize
  have hm_quot : (cycleQuotient (tadpoleK2 n)).maxMatchingSize = 1 := by
    have h1 := maxMatchingSize_congr
      (cycleQuotient_joinByEdge_cycleGraph_iso (H := (⊤ : SimpleGraph (Fin 2))) hn
        Iso.refl 0 0)
    have h2 := maxMatchingSize_congr iso_T
    exact h1.trans (h2.trans hm_P₃)
  exact ⟨hm_quot, hm_compl⟩

private lemma simpleCycle_length_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (C : (cycleGraph n).SimpleCycle) : C.length = n := by
  classical
  rw [← C.card_vertSet, simpleCycle_cycleGraph_vertSet_eq_univ hn C,
    Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma simpleCycle_length_joinByEdge_inl {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂) (C₁ : G₁.SimpleCycle) :
    ((simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm (.inl C₁)).length = C₁.length := by
  classical
  let hsub := (simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm (.inl C₁)
  have heq : hsub.vertSet = Sum.inl '' C₁.vertSet := Set.ext fun z ↦ by
    simp only [hsub, mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inl, Set.mem_image, eq_comm]
  rw [← hsub.card_vertSet, heq, Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ Sum.inl_injective, ← Nat.card_coe_set_eq, C₁.card_vertSet]

private lemma simpleCycle_length_joinByEdge_inr {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂) (C₂ : G₂.SimpleCycle) :
    ((simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm (.inr C₂)).length = C₂.length := by
  classical
  let hsub := (simpleCycleJoinByEdgeEquiv G₁ G₂ u v).symm (.inr C₂)
  have heq : hsub.vertSet = Sum.inr '' C₂.vertSet := Set.ext fun z ↦ by
    simp only [hsub, mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr, Set.mem_image, eq_comm]
  rw [← hsub.card_vertSet, heq, Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ Sum.inr_injective, ← Nat.card_coe_set_eq, C₂.card_vertSet]

private lemma simpleCycle_length_tadpoleK2 {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (C : (tadpoleK2 n).SimpleCycle) : C.length = n := by
  rw [← (simpleCycleJoinByEdgeEquiv _ _ 0 0).symm_apply_apply C]
  rcases simpleCycleJoinByEdgeEquiv (cycleGraph n) (⊤ : SimpleGraph (Fin 2)) 0 0 C with C₁ | C₂
  · exact (simpleCycle_length_joinByEdge_inl _ _ 0 0 C₁).trans
      (simpleCycle_length_cycleGraph hn C₁)
  · obtain ⟨_, c, hc, _⟩ := C₂.exists_ofWalk_eq
    exact False.elim (isAcyclic_top_fin_two c hc)

private lemma edgeFinset_card_tadpoleK2_four : (tadpoleK2 4).edgeFinset.card = 6 := by
  have hed : (cycleGraph 4).edgeFinset.card = 4 := by
    have h := (cycleGraph 4).sum_degrees_eq_twice_card_edges
    have hd : ∑ _v : Fin 4, (cycleGraph 4).degree _v = 2 * 4 :=
      (Finset.sum_congr rfl fun _ _ ↦ cycleGraph_degree_three_le (n := 1)).trans (by simp)
    omega
  have hk : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  let eL : Sym2 (Fin 4) ↪ Sym2 (Fin 4 ⊕ Fin 2) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let eR : Sym2 (Fin 2) ↪ Sym2 (Fin 4 ⊕ Fin 2) :=
    ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  have hsplit : (tadpoleK2 4).edgeFinset =
      ((cycleGraph 4).edgeFinset.map eL ∪ (⊤ : SimpleGraph (Fin 2)).edgeFinset.map eR) ∪
        {s(.inl 0, .inr 0)} := by
    refine Finset.ext fun e ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_singleton, mem_edgeFinset, mem_edgeSet]
    constructor
    · intro h
      rcases x with a | a <;> rcases y with b | b
      · rw [tadpoleK2_def, joinByEdge_adj_inl_inl] at h
        exact Or.inl (Or.inl ⟨s(a, b), h, rfl⟩)
      · rw [tadpoleK2_def, joinByEdge_adj_inl_inr] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr rfl
      · rw [tadpoleK2_def, joinByEdge_adj_inr_inl] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr (Sym2.eq_swap)
      · rw [tadpoleK2_def, joinByEdge_adj_inr_inr] at h
        exact Or.inl (Or.inr ⟨s(a, b), h, rfl⟩)
    · rintro ((⟨e', he', heq⟩ | ⟨e', he', heq⟩) | heq)
      · have hpair : s(x, y) = Sym2.map Sum.inl e' := heq.symm
        induction e' using Sym2.ind with | _ a b =>
        rw [Sym2.map_mk] at hpair
        rw [tadpoleK2_def]
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (joinByEdge_adj_inl_inl _ _ 0 0 a b).mpr he'
        · exact (joinByEdge_adj_inl_inl _ _ 0 0 b a).mpr he'.symm
      · have hpair : s(x, y) = Sym2.map Sum.inr e' := heq.symm
        induction e' using Sym2.ind with | _ a b =>
        rw [Sym2.map_mk] at hpair
        rw [tadpoleK2_def]
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (joinByEdge_adj_inr_inr _ _ 0 0 a b).mpr he'
        · exact (joinByEdge_adj_inr_inr _ _ 0 0 b a).mpr he'.symm
      · change s(x, y) ∈ (tadpoleK2 4).edgeSet
        rw [heq, mem_edgeSet, tadpoleK2_def]
        exact (joinByEdge_adj_inl_inr _ _ 0 0 0 0).mpr ⟨rfl, rfl⟩
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_map, Finset.card_map, Finset.card_singleton, hed, hk]
  · rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨e1, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨e2, _, heq⟩ := Finset.mem_map.mp h2
    induction e1 using Sym2.ind with | _ a _ =>
    have hmem : Sum.inl a ∈ Sym2.map Sum.inr e2 := by
      change Sum.inl a ∈ eR e2
      rw [heq]
      exact Sym2.mem_map.mpr ⟨a, Sym2.mem_mk_left _ _, rfl⟩
    obtain ⟨_, _, hb⟩ := Sym2.mem_map.mp hmem
    cases hb
  · rw [Finset.disjoint_singleton_right, Finset.mem_union]
    rintro (h | h) <;> obtain ⟨e', _, heq⟩ := Finset.mem_map.mp h
    · have hmem : Sum.inr (0 : Fin 2) ∈ Sym2.map Sum.inl e' := by
        change Sum.inr (0 : Fin 2) ∈ eL e'
        rw [heq]
        exact Sym2.mem_mk_right _ _
      obtain ⟨_, _, ha⟩ := Sym2.mem_map.mp hmem
      cases ha
    · have hmem : Sum.inl (0 : Fin 4) ∈ Sym2.map Sum.inr e' := by
        change Sum.inl (0 : Fin 4) ∈ eR e'
        rw [heq]
        exact Sym2.mem_mk_left _ _
      obtain ⟨_, _, ha⟩ := Sym2.mem_map.mp hmem
      cases ha

/-- **Witness (`th:3.9` and `th:3.11` on connected `𝔊`)**: `tadpoleK2 4` with `φ = 1` is connected
in `𝔊`, simple, `p`-lower optimal, and `n`-lower optimal with `m = 3, c = 1, p = n = 2`. -/
theorem witness_connected_classG_th39_th311 :
    (tadpoleK2 4).Connected ∧ IsClassG (tadpoleK2 4) ∧
      IsSimpleUnitGain (1 : (tadpoleK2 4).UnitGain) ∧
      (tadpoleK2 4).maxMatchingSize = 3 ∧ (tadpoleK2 4).cyclomaticNumber = 1 ∧
      posInertiaIndex (1 : (tadpoleK2 4).UnitGain) = 2 ∧
      negInertiaIndex (1 : (tadpoleK2 4).UnitGain) = 2 ∧
      IsPLowerOptimal (1 : (tadpoleK2 4).UnitGain) ∧
      IsNLowerOptimal (1 : (tadpoleK2 4).UnitGain) := by
  let G := tadpoleK2 4
  let φ : G.UnitGain := 1
  have _ : Fintype ((cycleVertSet G)ᶜ : Set (Fin 4 ⊕ Fin 2)) := Fintype.ofFinite _
  have hdisj : PairwiseDisjointCycles G := (isClassG_iff.mp (tadpoleK2_isClassG (by decide))).2.1
  have hcyc : ∀ C : SimpleCycle G, cycleType φ C = .typeA := fun C ↦ by
    rw [cycleType_one_eq_typeA_iff, simpleCycle_length_tadpoleK2 (by decide) C]
  have hT := tadpoleK2_matching_quotient_eq (by decide : 3 ≤ 4)
  have hp : IsPLowerOptimal φ :=
    (theorem_3_9_of_connected (tadpoleK2_connected (by decide)) φ).mpr
      ⟨hdisj, hcyc, hT.1.trans hT.2.symm⟩
  have hn : IsNLowerOptimal φ :=
    (theorem_3_11_of_connected (tadpoleK2_connected (by decide)) φ).mpr
      ⟨hdisj, hcyc, hT.1.trans hT.2.symm⟩
  have hm : G.maxMatchingSize = 3 := by
    have h22 := lemma_2_2 (cycleGraph 4) (⊤ : SimpleGraph (Fin 2)) 0 0 (n := 4)
      (by decide) (by decide) ⟨Iso.refl⟩
    rw [maxMatchingSize_cycleGraph 4, maxMatchingSize_top_fin_two] at h22
    exact h22
  have hc : G.cyclomaticNumber = 1 := by
    have hed : G.edgeFinset.card = 6 := by convert edgeFinset_card_tadpoleK2_four
    have hc1 := (tadpoleK2_connected (by decide : 3 ≤ 4)).cyclomaticNumber_eq
    rw [hed, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc1
    omega
  have hp_val : posInertiaIndex φ = 2 := by
    have hdef := (isPLowerOptimal_def φ).mp hp
    omega
  have hn_val : negInertiaIndex φ = 2 := by
    have hdef := (isNLowerOptimal_def φ).mp hn
    omega
  exact ⟨tadpoleK2_connected (by decide), tadpoleK2_isClassG (by decide),
    (isSimpleUnitGain_iff_eq_one φ).mpr rfl, hm, hc, hp_val, hn_val, hp, hn⟩

/-- **Witness (`th:3.10` and `th:3.12` on connected `𝔊`)**: `tadpoleK2 3` with `φ = -1` is
connected in `𝔊`, signed, and `p`-upper optimal (`th:3.10`), while `tadpoleK2 3` with `φ = 1`
is connected in `𝔊`, simple, and `n`-upper optimal (`th:3.12`). -/
theorem witness_connected_classG_th310_th312 :
    (tadpoleK2 3).Connected ∧ IsClassG (tadpoleK2 3) ∧
      IsSignedUnitGain (-1 : (tadpoleK2 3).UnitGain) ∧
      IsPUpperOptimal (-1 : (tadpoleK2 3).UnitGain) ∧
      IsSimpleUnitGain (1 : (tadpoleK2 3).UnitGain) ∧
      IsNUpperOptimal (1 : (tadpoleK2 3).UnitGain) := by
  let G := tadpoleK2 3
  have _ : Fintype ((cycleVertSet G)ᶜ : Set (Fin 3 ⊕ Fin 2)) := Fintype.ofFinite _
  have hdisj : PairwiseDisjointCycles G := (isClassG_iff.mp (tadpoleK2_isClassG (by decide))).2.1
  have hD1 : ∀ C : SimpleCycle G, cycleType (1 : G.UnitGain) C = .typeD := fun C ↦ by
    rw [cycleType_one_eq_typeD_iff, simpleCycle_length_tadpoleK2 (by decide) C]
  have hC_neg : ∀ C : SimpleCycle G, cycleType (-1 : G.UnitGain) C = .typeC := fun C ↦
    (cycleType_neg_eq_typeC_iff (1 : G.UnitGain) C).mpr (hD1 C)
  have hT := tadpoleK2_matching_quotient_eq (by decide : 3 ≤ 3)
  exact ⟨tadpoleK2_connected (by decide), tadpoleK2_isClassG (by decide),
    fun _ _ h ↦ Or.inr (UnitGain.neg_apply 1 h),
    (theorem_3_10_of_connected (tadpoleK2_connected (by decide)) (-1 : G.UnitGain)).mpr
      ⟨hdisj, hC_neg, hT.1.trans hT.2.symm⟩,
    (isSimpleUnitGain_iff_eq_one (1 : G.UnitGain)).mpr rfl,
    (theorem_3_12_of_connected (tadpoleK2_connected (by decide)) (1 : G.UnitGain)).mpr
      ⟨hdisj, hD1, hT.1.trans hT.2.symm⟩⟩

/-- Connected two-cycle graph obtained by joining two copies of `C_4` by a single bridge edge. -/
@[expose] def dumbbellC4 : SimpleGraph (Fin 4 ⊕ Fin 4) :=
  joinByEdge (cycleGraph 4) (cycleGraph 4) 0 0

/-- Definitional unfolding of `dumbbellC4`. -/
theorem dumbbellC4_def :
    dumbbellC4 = joinByEdge (cycleGraph 4) (cycleGraph 4) 0 0 := rfl

/-- Decidable adjacency relation on `dumbbellC4`. -/
instance instDecidableRelDumbbellC4 : DecidableRel dumbbellC4.Adj :=
  instDecidableRelJoinByEdge (G₁ := cycleGraph 4) (G₂ := cycleGraph 4) 0 0

/-- **Witness (Necessity of condition (c) in `th:3.9` and `th:3.11`)**: `dumbbellC4` with `φ = 1`
is connected in `𝔊`, satisfies pairwise vertex-disjoint cycles and every cycle is of Type A, yet
`m(T_G) ≠ m(G - O(G))` (`1` vs `0`) so `¬ IsPLowerOptimal` and `¬ IsNLowerOptimal`. -/
theorem witness_connected_classG_nonOptimal :
    let _ : Fintype ((cycleVertSet dumbbellC4)ᶜ : Set (Fin 4 ⊕ Fin 4)) := Fintype.ofFinite _
    let φ : dumbbellC4.UnitGain := 1
    dumbbellC4.Connected ∧ IsClassG dumbbellC4 ∧ PairwiseDisjointCycles dumbbellC4 ∧
      (∀ C : SimpleCycle dumbbellC4, cycleType φ C = .typeA) ∧
      (dumbbellC4.induce (cycleVertSet dumbbellC4)ᶜ).maxMatchingSize = 0 ∧
      1 ≤ (cycleQuotient dumbbellC4).maxMatchingSize ∧
      (cycleQuotient dumbbellC4).maxMatchingSize ≠
        (dumbbellC4.induce (cycleVertSet dumbbellC4)ᶜ).maxMatchingSize ∧
      ¬ IsPLowerOptimal φ ∧ ¬ IsNLowerOptimal φ := by
  intro _
  classical
  let φ : dumbbellC4.UnitGain := 1
  have hc4 : (cycleGraph 4).Connected := @connected_cycleGraph_add_one 3
  have hConn : dumbbellC4.Connected := by
    have h0 : ∀ x : Fin 4 ⊕ Fin 4, dumbbellC4.Reachable (.inl 0) x := by
      rintro (a | b)
      · exact (hc4 0 a).map ⟨Sum.inl, fun {u v} h ↦ (joinByEdge_adj_inl_inl _ _ 0 0 u v).mpr h⟩
      · have hadj : dumbbellC4.Adj (.inl 0) (.inr 0) :=
          (joinByEdge_adj_inl_inr (cycleGraph 4) (cycleGraph 4) 0 0 0 0).mpr ⟨rfl, rfl⟩
        exact hadj.reachable.trans
          ((hc4 0 b).map ⟨Sum.inr, fun {u v} h ↦ (joinByEdge_adj_inr_inr _ _ 0 0 u v).mpr h⟩)
    exact Connected.mk fun x y ↦ (h0 x).symm.trans (h0 y)
  have hdisj : PairwiseDisjointCycles dumbbellC4 := by
    rw [dumbbellC4_def, pairwiseDisjointCycles_joinByEdge_iff]
    exact ⟨pairwiseDisjointCycles_iff.mpr fun _ _ hne ↦
        absurd ((subsingleton_simpleCycle_cycleGraph (by decide : 3 ≤ 4)).elim _ _) hne,
      pairwiseDisjointCycles_iff.mpr fun _ _ hne ↦
        absurd ((subsingleton_simpleCycle_cycleGraph (by decide : 3 ≤ 4)).elim _ _) hne⟩
  let γ₄ := SimpleCycle.ofWalk c4Walk c4Walk_isCycle
  let eJoin : dumbbellC4.SimpleCycle ≃ (cycleGraph 4).SimpleCycle ⊕ (cycleGraph 4).SimpleCycle :=
    simpleCycleJoinByEdgeEquiv (cycleGraph 4) (cycleGraph 4) 0 0
  let C_L : dumbbellC4.SimpleCycle := eJoin.symm (.inl γ₄)
  let C_R : dumbbellC4.SimpleCycle := eJoin.symm (.inr γ₄)
  have hCLR_ne : C_L ≠ C_R := fun h ↦ by
    have heq := eJoin.symm.injective h
    cases heq
  have hnot_acyc : ¬ dumbbellC4.IsAcyclic := fun hacyc ↦ by
    obtain ⟨_, c, hc, _⟩ := C_L.exists_ofWalk_eq
    exact hacyc c hc
  have hClassG : IsClassG dumbbellC4 := by
    refine isClassG_iff.mpr ⟨hnot_acyc, hdisj, fun hc ↦ ?_⟩
    let c₀ := dumbbellC4.connectedComponentMk (.inl 0)
    have hmem : ∀ z : Fin 4 ⊕ Fin 4, z ∈ c₀ := fun z ↦
      ConnectedComponent.sound (hConn z (.inl 0))
    let iso : c₀.toSimpleGraph ≃g dumbbellC4 :=
      ⟨⟨Subtype.val, fun z ↦ ⟨z, hmem z⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun {a b} ↦ c₀.toSimpleGraph_adj a.2 b.2⟩
    rcases hc c₀ with htree | ⟨m, hm, ⟨eC⟩⟩
    · exact hnot_acyc fun x p hp ↦
        htree.isAcyclic (p.map iso.symm.toHom) (hp.map iso.symm.injective)
    · have _ : Subsingleton (cycleGraph m).SimpleCycle := subsingleton_simpleCycle_cycleGraph hm
      have hsub := (mapSimpleCycleIso (iso.symm.trans eC)).injective.subsingleton
      exact hCLR_ne (hsub.elim C_L C_R)
  have hlen4 : ∀ C : (joinByEdge (cycleGraph 4) (cycleGraph 4) 0 0).SimpleCycle,
      C.length = 4 := fun C ↦ by
    rw [← (simpleCycleJoinByEdgeEquiv _ _ 0 0).symm_apply_apply C]
    rcases simpleCycleJoinByEdgeEquiv (cycleGraph 4) (cycleGraph 4) 0 0 C with C₁ | C₂
    · rw [simpleCycle_length_joinByEdge_inl, simpleCycle_length_cycleGraph (by decide)]
    · rw [simpleCycle_length_joinByEdge_inr, simpleCycle_length_cycleGraph (by decide)]
  have hA : ∀ C : SimpleCycle dumbbellC4, cycleType φ C = .typeA := by
    intro C
    rw [cycleType_one_eq_typeA_iff]
    revert C
    rw [dumbbellC4_def]
    intro C
    rw [hlen4 C]
  have hmem_all : ∀ z : Fin 4 ⊕ Fin 4, z ∈ cycleVertSet dumbbellC4 := fun z ↦ by
    have h4 : ∀ x : Fin 4, x ∈ cycleVertSet (cycleGraph 4) := fun x ↦
      mem_cycleVertSet_iff.mpr ⟨γ₄,
        (simpleCycle_cycleGraph_vertSet_eq_univ (by decide) γ₄).symm ▸ Set.mem_univ x⟩
    rcases z with a | b
    · exact (mem_cycleVertSet_joinByEdge_inl_iff a).mpr (h4 a)
    · exact (mem_cycleVertSet_joinByEdge_inr_iff b).mpr (h4 b)
  have hm0 : (dumbbellC4.induce (cycleVertSet dumbbellC4)ᶜ).maxMatchingSize = 0 := by
    obtain ⟨M, _, hcard⟩ :=
      (dumbbellC4.induce (cycleVertSet dumbbellC4)ᶜ).exists_isMatchingSet_card_eq_maxMatchingSize
    rw [← hcard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e _
    induction e using Sym2.ind with | _ a _ => exact a.2 (hmem_all a.1)
  have hadj_Q : (cycleQuotient dumbbellC4).Adj (.cyclic C_L) (.cyclic C_R) := by
    refine cycleQuotient_adj_iff.mpr ⟨fun h ↦ hCLR_ne (CycleQuotientVert.cyclic.inj h), .inl 0, ?_,
      .inr 0, ?_, by simp [dumbbellC4_def]⟩
    · have hmem : Sum.inl (0 : Fin 4) ∈
          (eJoin.symm (.inl γ₄)).vertSet :=
        (mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inl _ _ 0 0 γ₄ _).mpr
          ⟨0, (simpleCycle_cycleGraph_vertSet_eq_univ (by decide) γ₄).symm ▸ Set.mem_univ 0, rfl⟩
      rw [cycleQuotientFiber_cyclic]
      exact hmem
    · have hmem : Sum.inr (0 : Fin 4) ∈
          (eJoin.symm (.inr γ₄)).vertSet :=
        (mem_vertSet_simpleCycleJoinByEdgeEquiv_symm_inr _ _ 0 0 γ₄ _).mpr
          ⟨0, (simpleCycle_cycleGraph_vertSet_eq_univ (by decide) γ₄).symm ▸ Set.mem_univ 0, rfl⟩
      rw [cycleQuotientFiber_cyclic]
      exact hmem
  have hmQ : 1 ≤ (cycleQuotient dumbbellC4).maxMatchingSize := by
    let M : Finset (Sym2 (CycleQuotientVert dumbbellC4)) := {s(.cyclic C_L, .cyclic C_R)}
    have hM : (cycleQuotient dumbbellC4).IsMatchingSet (M : Set _) :=
      ⟨fun e he ↦ by
        simp only [M, Finset.coe_singleton, Set.mem_singleton_iff] at he; subst he; exact hadj_Q,
       fun e₁ he₁ e₂ he₂ hne ↦ by
         simp only [M, Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
         exact absurd (he₁.trans he₂.symm) hne⟩
    simpa [M] using hM.card_le_maxMatchingSize
  have hne_T : (cycleQuotient dumbbellC4).maxMatchingSize ≠
      (dumbbellC4.induce (cycleVertSet dumbbellC4)ᶜ).maxMatchingSize := by omega
  have hnotP : ¬ IsPLowerOptimal φ := fun hopt ↦
    hne_T ((theorem_3_9_of_connected hConn φ).mp hopt).2.2
  have hnotN : ¬ IsNLowerOptimal φ := fun hopt ↦
    hne_T ((theorem_3_11_of_connected hConn φ).mp hopt).2.2
  exact ⟨hConn, hClassG, hdisj, hA, hm0, hmQ, hne_T, hnotP, hnotN⟩

end NonVacuityWitnesses

end Papers.arxiv_2108_01443
