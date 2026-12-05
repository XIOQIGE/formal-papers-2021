module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Nur Cakir, Mehwish Saleemi,
   Karl-Heinz Zimmermann, "On the Theory of Stochastic Automata", arXiv:2103.14423 (v1),
   https://arxiv.org/abs/2103.14423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2103_14423.Minimality

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Shimon Even's Example, Strong Reduction, and Geometric Simplex Characterization

This module formalizes the second part of Chapter 5 ("Minimality": Shimon Even's 1965 example,
Strong Reduction, and the Geometric Simplex Interpretation) of Cakir, Saleemi, and Zimmermann,
*On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, lines 2277–2491):

- **Shimon Even's 1965 example (`evenAutomatonA`, `evenAutomatonB`)**: two 5-state minimal,
  `S`-equivalent (and hence equivalent) stochastic automata that are not isomorphic (line 2277),
  explicit `5 × 4` basis matrix `H_A = H_B` (`evenAutomatonA_resultDim`,
  `evenAutomatonA_hMatrix_eq_B`, `evenAutomatonA_paperBasis_span_and_li`,
  `evenAutomatonA_hMatrix`), and non-strong-reducedness (`evenAutomatonA_not_isStronglyReduced`,
  line 2381).
- **Strongly reduced stochastic automata (`StochasticAutomaton.IsStronglyReduced`)**: automata in
  which equivalent state distributions are equal, together with `IsStronglyReduced.isMinimal` and
  `evenAutomatonA_not_isStronglyReduced`.
- **Rank criterion for strong reduction (`isStronglyReduced_iff_resultDim_eq_card`,
  `StochasticAutomaton.isStronglyReduced_iff_rank_hMatrix`)**: an `n`-state stochastic
  automaton `A` is strongly reduced if and only if `\dim V_A = n` (and equivalently
  `\mathrm{rank}(H_A) = n`), proved via the paper's `u = u⁺ - u⁻` decomposition of a kernel vector
  (Proposition ``, line 2390), together with the 2-state example
  `isStronglyReduced_of_isReduced_card_two` (line 2420).
- **Geometric simplex interpretation (`StochasticAutomaton.resultSimplex`,
  Proposition ``, line 2443)**:
  - `not_isReduced_iff_exists_row_eq`: `A` is not reduced iff two distinct states have identical
    rows in `H_A`.
  - `not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced` and
    `not_isMinimal_iff_not_isReduced_or_notMem_extremePoints`: for reduced `A`, `A` is not minimal
    iff some row of `H_A` is not an extreme point of `resultSimplex A`; for arbitrary `A`, the
    exact characterization includes duplicate rows, witnessed by the explicit 2-state counterexample
    `exampleTwoIdenticalStates_not_isMinimal_all_extremePoints`.
  - `finrank_vectorSpan_resultSimplex_add_one` and
    `not_isStronglyReduced_iff_finrank_vectorSpan_lt`: `\dim(C_A) + 1 = \mathrm{rank}(H_A)`, so `A`
    is not strongly reduced iff `\dim(C_A) < |S| - 1`.
  - Worked simplex examples (lines 2453–2490): `exampleRedA_not_isReduced`,
    `exampleRedB_resultDim`, `exampleRedB_hMatrix`, `exampleRedB_resultSimplex_finrank`,
    `exampleRedB_hMatrix_row0_mem_extremePoints`, `exampleRedB_hMatrix_row1_mem_extremePoints`,
    `exampleRedB_hMatrix_row2_notMem_extremePoints`, `exampleRedB_not_isMinimal`,
    `evenAutomatonA_resultSimplex_finrank`, and `evenAutomatonA_hMatrix_mem_extremePoints`.

## Main declarations

- `StochasticAutomaton.evenAutomatonA`, `StochasticAutomaton.evenAutomatonB`,
  `StochasticAutomaton.evenAutomatonA_isMinimal`, `StochasticAutomaton.evenAutomatonB_isMinimal`,
  `StochasticAutomaton.evenAutomatonA_sEquiv_B`,
  `StochasticAutomaton.evenAutomatonA_automatonEquiv_B`,
  `StochasticAutomaton.evenAutomatonA_not_iso_B`,
  `StochasticAutomaton.evenAutomatonA_resultDim`,
  `StochasticAutomaton.evenAutomatonA_hMatrix_eq_B`,
  `StochasticAutomaton.evenAutomatonA_paperBasis_span_and_li`,
  `StochasticAutomaton.evenAutomatonA_hMatrix`.
- `StochasticAutomaton.IsStronglyReduced`, `StochasticAutomaton.IsStronglyReduced.isMinimal`,
  `StochasticAutomaton.evenAutomatonA_not_isStronglyReduced`.
- `StochasticAutomaton.isStronglyReduced_iff_resultDim_eq_card`,
  `StochasticAutomaton.isStronglyReduced_iff_rank_hMatrix`,
  `StochasticAutomaton.isStronglyReduced_of_isReduced_card_two`.
- `StochasticAutomaton.resultSimplex`, `StochasticAutomaton.not_isReduced_iff_exists_row_eq`,
  `StochasticAutomaton.not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced`,
  `StochasticAutomaton.not_isMinimal_iff_not_isReduced_or_notMem_extremePoints`,
  `StochasticAutomaton.exampleTwoIdenticalStates`,
  `StochasticAutomaton.exampleTwoIdenticalStates_not_isMinimal_all_extremePoints`,
  `StochasticAutomaton.finrank_vectorSpan_resultSimplex_add_one`,
  `StochasticAutomaton.not_isStronglyReduced_iff_finrank_vectorSpan_lt`.
- `StochasticAutomaton.exampleRedA_not_isReduced`, `StochasticAutomaton.exampleRedB_resultDim`,
  `StochasticAutomaton.exampleRedB_hMatrix`,
  `StochasticAutomaton.exampleRedB_resultSimplex_finrank`,
  `StochasticAutomaton.exampleRedB_hMatrix_row0_mem_extremePoints`,
  `StochasticAutomaton.exampleRedB_hMatrix_row1_mem_extremePoints`,
  `StochasticAutomaton.exampleRedB_hMatrix_row2_notMem_extremePoints`,
  `StochasticAutomaton.exampleRedB_not_isMinimal`,
  `StochasticAutomaton.evenAutomatonA_resultSimplex_finrank`,
  `StochasticAutomaton.evenAutomatonA_hMatrix_mem_extremePoints`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 5, lines 2277–2491):
  - Shimon Even's example (lines 2277–2361): `StochasticAutomaton.evenAutomatonA`,
    `StochasticAutomaton.evenAutomatonB`, `StochasticAutomaton.evenAutomatonA_resultDim`,
    `StochasticAutomaton.evenAutomatonA_hMatrix_eq_B`,
    `StochasticAutomaton.evenAutomatonA_paperBasis_span_and_li`,
    `StochasticAutomaton.evenAutomatonA_hMatrix`, and associated minimality, equivalence, and
    non-isomorphism theorems.
  - Definition of strongly reduced automaton (line 2377):
    `StochasticAutomaton.IsStronglyReduced`, `StochasticAutomaton.IsStronglyReduced.isMinimal`.
  - Example of minimal non-strongly-reduced automaton (line 2381):
    `StochasticAutomaton.evenAutomatonA_not_isStronglyReduced`.
  - Proposition `` (line 2390):
    `StochasticAutomaton.isStronglyReduced_iff_resultDim_eq_card`,
    `StochasticAutomaton.isStronglyReduced_iff_rank_hMatrix`.
  - Two-state example (line 2420):
    `StochasticAutomaton.isStronglyReduced_of_isReduced_card_two`.
  - Simplex `C_A` (line 2438) and Proposition `` (line 2443):
    `StochasticAutomaton.resultSimplex`, `StochasticAutomaton.not_isReduced_iff_exists_row_eq`,
    `StochasticAutomaton.not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced`,
    `StochasticAutomaton.not_isMinimal_iff_not_isReduced_or_notMem_extremePoints`,
    `StochasticAutomaton.not_isStronglyReduced_iff_finrank_vectorSpan_lt`.
  - Worked simplex examples (lines 2453–2490): `StochasticAutomaton.exampleRedA_not_isReduced`,
    `StochasticAutomaton.exampleRedB_resultDim`, `StochasticAutomaton.exampleRedB_hMatrix`,
    `StochasticAutomaton.exampleRedB_resultSimplex_finrank`,
    `StochasticAutomaton.exampleRedB_hMatrix_row0_mem_extremePoints`,
    `StochasticAutomaton.exampleRedB_hMatrix_row1_mem_extremePoints`,
    `StochasticAutomaton.exampleRedB_hMatrix_row2_notMem_extremePoints`,
    `StochasticAutomaton.exampleRedB_not_isMinimal`,
    `StochasticAutomaton.evenAutomatonA_resultSimplex_finrank`,
    `StochasticAutomaton.evenAutomatonA_hMatrix_mem_extremePoints`.

## Formalization Notes

- Proposition ``, item 2 (Chapter 5, line 2447 of `arXiv:2103.14423v1`), states
  that "`A` is not minimal if and only if one of the generating vectors of `C_A` is not a vertex."
  Under the standard extreme-point interpretation `h_s ∈ C_A.extremePoints`, a non-reduced
  automaton with identical rows (such as `exampleTwoIdenticalStates`) is not minimal even though
  every generating vector `h_s` is an extreme point of `C_A`. The biconditional holds verbatim when
  `A` is reduced (`not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced`), and holds in full
  generality in the disjunctive form
  `not_isMinimal_iff_not_isReduced_or_notMem_extremePoints`.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2103_14423

namespace StochasticAutomaton

/-! ### 1. Shimon Even's Example (1965, lines 2277–2361) -/

section EvenExample

/-- Raw transition kernel for Shimon Even's first 5-state automaton `A`. -/
noncomputable def evenProbA (b : Fin 3) (s' : Fin 5) (a : Bool) (s : Fin 5) : ℝ :=
  if b = 2 then
    if s = 4 then (if s' = 0 ∨ s' = 2 then 1 / 2 else 0)
    else (if s' = 4 then 1 / 2 else 0)
  else if a = false then
    if b = 0 then (if (s = 0 ∨ s = 1) ∧ s' = 1 then 1 / 2 else 0)
    else (if (s = 2 ∨ s = 3) ∧ s' = 3 then 1 / 2 else 0)
  else
    if b = 0 then (if (s = 0 ∨ s = 3) ∧ s' = 0 then 1 / 2 else 0)
    else (if (s = 1 ∨ s = 2) ∧ s' = 2 then 1 / 2 else 0)

/-- Raw transition kernel for Shimon Even's second 5-state automaton `B`. -/
noncomputable def evenProbB (b : Fin 3) (s' : Fin 5) (a : Bool) (s : Fin 5) : ℝ :=
  if b = 2 ∧ s = 4 then (if s' ≠ 4 then 1 / 4 else 0)
  else evenProbA b s' a s

theorem evenProbA_nonneg (b : Fin 3) (s' : Fin 5) (a : Bool) (s : Fin 5) :
    0 ≤ evenProbA b s' a s := by
  dsimp [evenProbA]
  split_ifs <;> norm_num

theorem evenProbB_nonneg (b : Fin 3) (s' : Fin 5) (a : Bool) (s : Fin 5) :
    0 ≤ evenProbB b s' a s := by
  dsimp [evenProbB]
  split_ifs
  · norm_num
  · norm_num
  · exact evenProbA_nonneg b s' a s

/-- Shimon Even's first 5-state stochastic automaton `A` (`\Sigma = \{a, b\}` encoded as `Bool`,
`\Omega = \{c, d, e\}` encoded as `Fin 3`, states `s_1, \dots, s_5` encoded as `Fin 5`). -/
noncomputable def evenAutomatonA : StochasticAutomaton (Fin 5) Bool (Fin 3) where
  nonempty := ⟨0⟩
  p := evenProbA
  nonneg := evenProbA_nonneg
  sum_prob a s := by
    cases a <;> fin_cases s <;>
      simp [evenProbA, Fin.sum_univ_three, Fin.sum_univ_five] <;> norm_num

/-- Shimon Even's second 5-state stochastic automaton `B` differing from `evenAutomatonA` only in
the last row of `P_B(e ∣ a) = P_B(e ∣ b)`, which equals `(1/4, 1/4, 1/4, 1/4, 0)`. -/
noncomputable def evenAutomatonB : StochasticAutomaton (Fin 5) Bool (Fin 3) where
  nonempty := ⟨0⟩
  p := evenProbB
  nonneg := evenProbB_nonneg
  sum_prob a s := by
    cases a <;> fin_cases s <;>
      simp [evenProbB, evenProbA, Fin.sum_univ_three, Fin.sum_univ_five] <;> norm_num

@[simp]
theorem evenAutomatonA_p (b : Fin 3) (s' : Fin 5) (a : Bool) (s : Fin 5) :
    evenAutomatonA.p b s' a s = evenProbA b s' a s := rfl

@[simp]
theorem evenAutomatonB_p (b : Fin 3) (s' : Fin 5) (a : Bool) (s : Fin 5) :
    evenAutomatonB.p b s' a s = evenProbB b s' a s := rfl

/-- Key linear invariant of Even's example: for every word pair `(y, x)`, `evenAutomatonA` and
`evenAutomatonB` have identical result vectors, and their first four components satisfy
`\eta_0 + \eta_2 = \eta_1 + \eta_3`. -/
theorem evenAutomatonA_resultVector_eq_B_and_invariant (y : List (Fin 3)) (x : List Bool) :
    evenAutomatonA.resultVector y x = evenAutomatonB.resultVector y x ∧
      evenAutomatonA.resultVector y x 0 + evenAutomatonA.resultVector y x 2 =
        evenAutomatonA.resultVector y x 1 + evenAutomatonA.resultVector y x 3 := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => exact ⟨rfl, by simp⟩
    | cons _ _ => exact ⟨rfl, by simp⟩
  | cons b y' ih =>
    cases x with
    | nil => exact ⟨rfl, by simp⟩
    | cons a x' =>
      obtain ⟨ihEq, ihInv⟩ := ih x'
      have hvec : evenAutomatonA.resultVector (b :: y') (a :: x') =
          evenAutomatonB.resultVector (b :: y') (a :: x') := by
        ext s
        rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply, ihEq]
        cases a <;> fin_cases b <;> fin_cases s <;>
          simp [evenProbB, evenProbA, Fin.sum_univ_five] <;> linarith [ihEq ▸ ihInv]
      refine ⟨hvec, ?_⟩
      rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply,
        resultVector_cons_cons_apply, resultVector_cons_cons_apply]
      cases a <;> fin_cases b <;> simp [evenProbA]

/-- Each state `s` of `evenAutomatonA` is equivalent to state `s` of `evenAutomatonB`. -/
theorem evenAutomatonA_stateEquiv_B (s : Fin 5) :
    evenAutomatonA.StateEquiv evenAutomatonB s s :=
  fun y x ↦ congrFun (evenAutomatonA_resultVector_eq_B_and_invariant y x).1 s

/-- `evenAutomatonA` is minimal (verified directly via the four basis words `(\epsilon \mid
\epsilon)`, `(c \mid a)`, `(c \mid b)`, and `(e \mid a)`). -/
theorem evenAutomatonA_isMinimal : evenAutomatonA.IsMinimal := by
  intro s π hπ
  have hsum : π 0 + π 1 + π 2 + π 3 + π 4 = 1 := by
    have h := π.coe_sum_eq_one; rwa [Fin.sum_univ_five] at h
  have h0 := π.coe_nonneg 0; have h1 := π.coe_nonneg 1; have h2 := π.coe_nonneg 2
  have h3 := π.coe_nonneg 3; have h4 := π.coe_nonneg 4
  have hca := hπ [0] [false]; have hcb := hπ [0] [true]; have hea := hπ [2] [false]
  rw [distResult_single, distResult_def, Fin.sum_univ_five] at hca hcb hea
  simp only [resultVector_cons_cons_apply, resultVector_nil_nil, mul_one,
    Fin.sum_univ_five, evenAutomatonA_p] at hca hcb hea
  fin_cases s <;>
    (simp only [evenProbA] at hca hcb hea; norm_num at hca hcb hea
     apply DFunLike.ext; intro t; fin_cases t <;> simp <;> linarith)

/-- `evenAutomatonB` is minimal. -/
theorem evenAutomatonB_isMinimal : evenAutomatonB.IsMinimal := by
  intro s π hπ
  exact evenAutomatonA_isMinimal s π fun y x ↦ by
    simpa [distResult_def, (evenAutomatonA_resultVector_eq_B_and_invariant y x).1] using hπ y x

/-- `evenAutomatonA` and `evenAutomatonB` are `S`-equivalent. -/
theorem evenAutomatonA_sEquiv_B : evenAutomatonA.SEquiv evenAutomatonB := by
  rw [sEquiv_iff]
  exact ⟨fun s ↦ ⟨s, evenAutomatonA_stateEquiv_B s⟩, fun s ↦ ⟨s, evenAutomatonA_stateEquiv_B s⟩⟩

/-- `evenAutomatonA` and `evenAutomatonB` are equivalent. -/
theorem evenAutomatonA_automatonEquiv_B : evenAutomatonA.AutomatonEquiv evenAutomatonB :=
  evenAutomatonA_sEquiv_B.automatonEquiv

/-- `evenAutomatonA` and `evenAutomatonB` are not isomorphic: every entry of `evenAutomatonA.p`
is `0` or `1/2`, whereas `evenAutomatonB.p 2 0 false 4 = 1/4`. -/
theorem evenAutomatonA_not_iso_B : IsEmpty (AutomatonIso evenAutomatonA evenAutomatonB) := by
  refine ⟨fun e ↦ ?_⟩
  have hp := e.symm.map_p 2 0 false 4
  have hval : evenAutomatonB.p 2 0 false 4 = 1 / 4 := by simp [evenProbB]
  rw [hval] at hp
  have hmem : evenAutomatonA.p 2 (e.symm.toEquiv 0) false (e.symm.toEquiv 4) = 0 ∨
      evenAutomatonA.p 2 (e.symm.toEquiv 0) false (e.symm.toEquiv 4) = 1 / 2 := by
    simp only [evenAutomatonA_p, evenProbA]; split_ifs <;> simp
  rcases hmem with h | h <;> linarith

end EvenExample

/-! ### 2. Strong Reduction and Proposition `` -/

section StrongReduction

variable {S α Ω : Type*} [Fintype S] [Fintype Ω]

/-- A stochastic automaton `A` is strongly reduced if any two equivalent state distributions of `A`
are equal. -/
def IsStronglyReduced (A : StochasticAutomaton S α Ω) : Prop :=
  ∀ π₁ π₂ : StateDistribution S, A.DistEquiv A π₁ π₂ → π₁ = π₂

theorem isStronglyReduced_def (A : StochasticAutomaton S α Ω) :
    A.IsStronglyReduced ↔
      ∀ π₁ π₂ : StateDistribution S, A.DistEquiv A π₁ π₂ → π₁ = π₂ :=
  Iff.rfl

/-- Every strongly reduced stochastic automaton is minimal. -/
theorem IsStronglyReduced.isMinimal {A : StochasticAutomaton S α Ω}
    (hA : A.IsStronglyReduced) : A.IsMinimal :=
  fun s π hdist ↦ (hA (StateDistribution.single s) π hdist).symm

/-- Every strongly reduced stochastic automaton is reduced. -/
theorem IsStronglyReduced.isReduced {A : StochasticAutomaton S α Ω}
    (hA : A.IsStronglyReduced) : A.IsReduced :=
  hA.isMinimal.isReduced

/-- Example (line 2381): Shimon Even's minimal automaton `evenAutomatonA` is not strongly reduced,
since `\pi = (1/2, 0, 1/2, 0, 0)` and `\pi' = (0, 1/2, 0, 1/2, 0)` are distinct equivalent state
distributions. -/
theorem evenAutomatonA_not_isStronglyReduced : ¬ evenAutomatonA.IsStronglyReduced := by
  intro hsr
  let π₁ : StateDistribution (Fin 5) :=
    { toFun := ![1 / 2, 0, 1 / 2, 0, 0]
      nonneg := fun s ↦ by fin_cases s <;> norm_num
      sum_eq_one := by simp [Fin.sum_univ_five]; norm_num }
  let π₂ : StateDistribution (Fin 5) :=
    { toFun := ![0, 1 / 2, 0, 1 / 2, 0]
      nonneg := fun s ↦ by fin_cases s <;> norm_num
      sum_eq_one := by simp [Fin.sum_univ_five]; norm_num }
  have hdist : evenAutomatonA.DistEquiv evenAutomatonA π₁ π₂ := fun y x ↦ by
    have hinv := (evenAutomatonA_resultVector_eq_B_and_invariant y x).2
    rw [distResult_def, distResult_def, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [π₁, π₂, StateDistribution.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  have h0 := congrArg (fun d : StateDistribution (Fin 5) ↦ d 0) (hsr π₁ π₂ hdist)
  simp [π₁, π₂] at h0

/-- Example (line 2420): every reduced stochastic automaton with two states is strongly reduced. -/
theorem isStronglyReduced_of_isReduced_card_two (A : StochasticAutomaton S α Ω)
    (hcard : Fintype.card S = 2) (hRed : A.IsReduced) : A.IsStronglyReduced := by
  classical
  obtain ⟨s₁, s₂, hne, huniv⟩ := Finset.card_eq_two.1 (by simpa using hcard : Finset.univ.card = 2)
  have hsum_two : ∀ f : S → ℝ, ∑ s : S, f s = f s₁ + f s₂ := fun f ↦ by
    rw [huniv, Finset.sum_pair hne]
  intro π₁ π₂ hdist; by_contra hne_dist
  have hsum₁ : π₁ s₁ + π₁ s₂ = 1 := by have h := π₁.coe_sum_eq_one; rwa [hsum_two] at h
  have hsum₂ : π₂ s₁ + π₂ s₂ = 1 := by have h := π₂.coe_sum_eq_one; rwa [hsum_two] at h
  have hdiff : π₁ s₁ ≠ π₂ s₁ := fun heq1 ↦ hne_dist (DFunLike.ext _ _ fun s ↦ by
    have hs : s = s₁ ∨ s = s₂ := by
      simpa using (huniv ▸ Finset.mem_univ s : s ∈ ({s₁, s₂} : Finset S))
    rcases hs with rfl | rfl
    · exact heq1
    · linarith)
  refine hne (hRed s₁ s₂ fun y x ↦ ?_)
  have hxy := hdist y x; rw [distResult_def, distResult_def, hsum_two, hsum_two] at hxy
  have hfac : (π₁ s₁ - π₂ s₁) * (A.resultVector y x s₁ - A.resultVector y x s₂) = 0 := by
    have hp1 : π₁ s₂ = 1 - π₁ s₁ := by linarith
    have hp2 : π₂ s₂ = 1 - π₂ s₁ := by linarith
    rw [hp1, hp2] at hxy; linarith
  have hsub := (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hdiff); linarith

/-- Proposition `` (dimension form): `A` is strongly reduced if and only if
`\dim V_A = |S|`. -/
theorem isStronglyReduced_iff_resultDim_eq_card (A : StochasticAutomaton S α Ω) :
    A.IsStronglyReduced ↔ A.resultDim = Fintype.card S := by
  classical
  let b := Module.finBasis ℝ A.fullResultSubspace
  let M : Matrix S (Fin A.resultDim) ℝ := Matrix.of fun s j ↦ (b j).1 s
  have hcol_span : Submodule.span ℝ (Set.range (Matrix.col M)) = A.fullResultSubspace := by
    have hrange : Set.range (Matrix.col M) = Set.range fun j : Fin A.resultDim ↦ (b j).1 :=
      Set.ext fun _ ↦ ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj⟩⟩
    rw [hrange]
    have hmap := congrArg (Submodule.map A.fullResultSubspace.subtype) b.span_eq
    rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hmap
  have hrankM : Matrix.rank M = A.resultDim := by
    rw [Matrix.rank_eq_finrank_span_cols, hcol_span, resultDim_def]
  have hdot_zero : ∀ (u : S → ℝ), u ᵥ* M = 0 → ∀ v ∈ A.fullResultSubspace, ∑ s, u s * v s = 0 :=
    fun u huM v hv ↦ by
      let ψ : (S → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun w ↦ ∑ s : S, u s * w s
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      have hker : A.fullResultSubspace ≤ LinearMap.ker ψ := by
        rw [← hcol_span, Submodule.span_le]; rintro _ ⟨j, rfl⟩
        simpa [ψ, Matrix.vecMul, dotProduct] using congrFun huM j
      exact hker hv
  have hdist_iff : ∀ π₁ π₂ : StateDistribution S,
      A.DistEquiv A π₁ π₂ ↔ (π₁ : S → ℝ) ᵥ* M = (π₂ : S → ℝ) ᵥ* M := fun π₁ π₂ ↦ by
    refine ⟨fun h ↦ funext fun j ↦ ?_, fun h y x ↦ ?_⟩
    · have hlin : ∀ v ∈ A.fullResultSubspace, ∑ s, π₁ s * v s = ∑ s, π₂ s * v s := fun v hv ↦ by
        induction hv using Submodule.span_induction with
        | mem _ hu => obtain ⟨y, x, rfl⟩ := hu; exact h y x
        | zero => simp
        | add _ _ _ _ ihu ihv => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ihu, ihv]
        | smul c u _ ihu =>
          have hc : ∀ π : StateDistribution S, ∑ s, π s * (c * u s) = c * ∑ s, π s * u s :=
            fun π ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          simp only [Pi.smul_apply, smul_eq_mul, hc, ihu]
      simpa [Matrix.vecMul, dotProduct, M] using hlin (b j).1 (b j).2
    · have hsubM : ((π₁ : S → ℝ) - (π₂ : S → ℝ)) ᵥ* M = 0 := funext fun j ↦ by
        have hj := congrFun h j
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
          Pi.zero_apply] at hj ⊢
        exact sub_eq_zero.2 hj
      have h0 := hdot_zero _ hsubM _ (A.resultVector_mem_fullResultSubspace y x)
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h0
      exact sub_eq_zero.1 h0
  let T : (S → ℝ) →ₗ[ℝ] (Fin A.resultDim → ℝ) := Matrix.vecMulLinear M
  have hrange_finrank : Module.finrank ℝ (LinearMap.range T) = A.resultDim := by
    have hT : T = Matrix.mulVecLin Mᵀ := by ext u j; simp [T, Matrix.vecMul, dotProduct]
    rw [hT, ← Matrix.rank, Matrix.rank_transpose, hrankM]
  have hrank_nullity :
      A.resultDim + Module.finrank ℝ (LinearMap.ker T) = Fintype.card S := by
    have hfn := LinearMap.finrank_range_add_finrank_ker T
    have hcard : Module.finrank ℝ (S → ℝ) = Fintype.card S := Module.finrank_fintype_fun_eq_card ℝ
    omega
  refine ⟨fun hsr ↦ ?_, fun hdim π₁ π₂ hdist ↦ ?_⟩
  · have hker_bot : LinearMap.ker T = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro u hu; by_contra hu_ne
      have huM : u ᵥ* M = 0 := by simpa [T] using hu
      have hsum_u : ∑ s : S, u s = 0 := by
        simpa using hdot_zero u huM _ (A.resultVector_mem_fullResultSubspace [] [])
      let uPos : S → ℝ := fun s ↦ max (u s) 0
      let uNeg : S → ℝ := fun s ↦ max (-u s) 0
      have huPos_nn : ∀ s, 0 ≤ uPos s := fun s ↦ le_max_right _ _
      have huNeg_nn : ∀ s, 0 ≤ uNeg s := fun s ↦ le_max_right _ _
      have hu_decomp : ∀ s, uPos s - uNeg s = u s := fun s ↦ by
        dsimp [uPos, uNeg]; rcases le_total (u s) 0 with hle | hge
        · rw [max_eq_right hle, max_eq_left (neg_nonneg.2 hle)]; ring
        · rw [max_eq_left hge, max_eq_right (neg_nonpos.2 hge)]; ring
      have hsum_eq : ∑ s, uPos s = ∑ s, uNeg s := by
        have hsub : ∑ s, (uPos s - uNeg s) = 0 := by simpa [hu_decomp] using hsum_u
        rw [Finset.sum_sub_distrib] at hsub; linarith
      have hpos_alpha : 0 < ∑ s, uPos s := by
        have hne_s : ∃ s, u s ≠ 0 := by
          by_contra hall; push Not at hall; exact hu_ne (funext hall)
        obtain ⟨s₀, hs₀⟩ := hne_s
        rcases lt_or_gt_of_ne hs₀ with hlt | hgt
        · have hneg_pos : 0 < ∑ s, uNeg s := Finset.sum_pos' (fun s _ ↦ huNeg_nn s)
            ⟨s₀, Finset.mem_univ s₀, lt_max_of_lt_left (neg_pos.2 hlt)⟩
          linarith
        · exact Finset.sum_pos' (fun s _ ↦ huPos_nn s)
            ⟨s₀, Finset.mem_univ s₀, lt_max_of_lt_left hgt⟩
      let πPos := StateDistribution.ofNonnegSumPos uPos huPos_nn hpos_alpha
      let πNeg := StateDistribution.ofNonnegSumPos uNeg huNeg_nn (hsum_eq ▸ hpos_alpha)
      have hvec_eq : (πPos : S → ℝ) ᵥ* M = (πNeg : S → ℝ) ᵥ* M := funext fun j ↦ by
        have hj : ∑ s, u s * M s j = 0 := by
          simpa [Matrix.vecMul, dotProduct] using congrFun huM j
        simp only [Matrix.vecMul, dotProduct, πPos, πNeg,
          StateDistribution.ofNonnegSumPos_apply, ← hsum_eq]
        have hdiff : ∑ s, (∑ t, uPos t)⁻¹ * uPos s * M s j -
            ∑ s, (∑ t, uPos t)⁻¹ * uNeg s * M s j = 0 := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ s, ((∑ t, uPos t)⁻¹ * uPos s * M s j - (∑ t, uPos t)⁻¹ * uNeg s * M s j)
              = (∑ t, uPos t)⁻¹ * ∑ s, (uPos s - uNeg s) * M s j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = (∑ t, uPos t)⁻¹ * ∑ s, u s * M s j := by simp_rw [hu_decomp]
            _ = 0 := by rw [hj, mul_zero]
        linarith
      have hπ_eq := hsr πPos πNeg ((hdist_iff πPos πNeg).2 hvec_eq)
      refine hu_ne (funext fun s ↦ ?_)
      have hs := congrArg (fun d : StateDistribution S ↦ d s) hπ_eq
      simp only [πPos, πNeg, StateDistribution.ofNonnegSumPos_apply, ← hsum_eq] at hs
      have hu_eq : uPos s = uNeg s := mul_left_cancel₀ (inv_ne_zero hpos_alpha.ne') hs
      change u s = 0
      linarith [hu_decomp s]
    have hker0 : Module.finrank ℝ (LinearMap.ker T) = 0 := by rw [hker_bot, finrank_bot]
    omega
  · have hker_bot : LinearMap.ker T = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have hvec := (hdist_iff π₁ π₂).1 hdist
    have hmem : ((π₁ : S → ℝ) - (π₂ : S → ℝ)) ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker]; ext j; have hj := congrFun hvec j
      simp only [T, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, Pi.zero_apply] at hj ⊢
      exact sub_eq_zero.2 hj
    rw [hker_bot, Submodule.mem_bot] at hmem
    exact DFunLike.ext _ _ fun s ↦ sub_eq_zero.1 (congrFun hmem s)

end StrongReduction

section StrongReductionRank

variable {S α Ω : Type*} [Fintype S] [Fintype Ω] [LinearOrder α] [LinearOrder Ω] [WellFoundedLT α]

/-- Proposition `` (rank form): an `n`-state stochastic automaton `A` is strongly
reduced if and only if `\mathrm{rank}(H_A) = n`. -/
theorem isStronglyReduced_iff_rank_hMatrix (A : StochasticAutomaton S α Ω) :
    A.IsStronglyReduced ↔ Matrix.rank A.hMatrix = Fintype.card S := by
  rw [A.isStronglyReduced_iff_resultDim_eq_card, A.rank_hMatrix]

end StrongReductionRank

/-! ### 3. Geometric Simplex Interpretation and Proposition `` -/

section GeometricSimplex

variable {S α Ω : Type*} [Fintype S] [Fintype Ω] [LinearOrder α] [LinearOrder Ω] [WellFoundedLT α]

/-- The polytope (simplex hull) `C_A = \mathrm{conv}\{ h_s \mid s \in S \}` spanned by the rows
of `H_A` (Chapter 5, equation at line 2438). -/
noncomputable def resultSimplex (A : StochasticAutomaton S α Ω) :
    Set (Fin A.resultDim → ℝ) :=
  convexHull ℝ (Set.range fun s : S ↦ A.hMatrix s)

theorem resultSimplex_def (A : StochasticAutomaton S α Ω) :
    A.resultSimplex = convexHull ℝ (Set.range fun s : S ↦ A.hMatrix s) :=
  rfl

theorem hMatrix_row_mem_resultSimplex (A : StochasticAutomaton S α Ω) (s : S) :
    A.hMatrix s ∈ A.resultSimplex :=
  subset_convexHull ℝ _ ⟨s, rfl⟩

/-- Proposition ``, item 1: `A` is not reduced if and only if two distinct
generating row vectors of `C_A` are equal. -/
theorem not_isReduced_iff_exists_row_eq (A : StochasticAutomaton S α Ω) :
    ¬ A.IsReduced ↔ ∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ A.hMatrix s₁ = A.hMatrix s₂ := by
  simp only [isReduced_def, not_forall, exists_prop]
  refine exists_congr fun s₁ ↦ exists_congr fun s₂ ↦ ?_
  rw [A.stateEquiv_self_iff_hMatrix_row, and_comm]

/-- Helper: if `h_s ∉ conv(range \ {h_s})`, then `h_s` is an extreme point of `C_A`. -/
private theorem mem_extremePoints_resultSimplex_of_notMem_convexHull_ne
    (A : StochasticAutomaton S α Ω) (s : S)
    (hnot : A.hMatrix s ∉ convexHull ℝ (Set.range (fun t : S ↦ A.hMatrix t) \ {A.hMatrix s})) :
    A.hMatrix s ∈ A.resultSimplex.extremePoints ℝ := by
  classical
  refine ⟨A.hMatrix_row_mem_resultSimplex s, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  rw [resultSimplex, convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq] at hx₁ hx₂
  obtain ⟨u₁, w₁, hw₁_nn, hw₁_sum, hw₁_eq⟩ := hx₁
  obtain ⟨u₂, w₂, hw₂_nn, hw₂_sum, hw₂_eq⟩ := hx₂
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁_sum] at hw₁_eq
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₂_sum] at hw₂_eq
  let W : S → ℝ := fun t ↦
    (if t ∈ u₁ then a * w₁ t else 0) + (if t ∈ u₂ then b * w₂ t else 0)
  have hW_nn : ∀ t : S, 0 ≤ W t := fun t ↦ by
    dsimp [W]
    refine add_nonneg ?_ ?_
    · split_ifs with ht
      · exact mul_nonneg ha.le (hw₁_nn t ht)
      · exact le_rfl
    · split_ifs with ht
      · exact mul_nonneg hb.le (hw₂_nn t ht)
      · exact le_rfl
  have hW_sum : ∑ t : S, W t = 1 := by
    simp only [W, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hab]
  have hW_comb : ∑ t : S, W t • A.hMatrix t = A.hMatrix s := by
    simp_rw [W, add_smul, Finset.sum_add_distrib]
    have h1 : ∑ t : S, (if t ∈ u₁ then a * w₁ t else 0) • A.hMatrix t = a • x₁ := by
      have hite : ∀ t : S, (if t ∈ u₁ then a * w₁ t else 0) • A.hMatrix t =
          if t ∈ u₁ then (a * w₁ t) • A.hMatrix t else 0 := fun t ↦ by split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, mul_smul, ← Finset.smul_sum, hw₁_eq]
    have h2 : ∑ t : S, (if t ∈ u₂ then b * w₂ t else 0) • A.hMatrix t = b • x₂ := by
      have hite : ∀ t : S, (if t ∈ u₂ then b * w₂ t else 0) • A.hMatrix t =
          if t ∈ u₂ then (b * w₂ t) • A.hMatrix t else 0 := fun t ↦ by split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, mul_smul, ← Finset.smul_sum, hw₂_eq]
    rw [h1, h2, hcomb]
  let uNe : Finset S := Finset.univ.filter fun t ↦ A.hMatrix t ≠ A.hMatrix s
  let uEq : Finset S := Finset.univ.filter fun t ↦ A.hMatrix t = A.hMatrix s
  have hβ_zero : ∑ t ∈ uNe, W t = 0 := by
    by_contra hβ_ne
    have hβ_pos : 0 < ∑ t ∈ uNe, W t :=
      lt_of_le_of_ne (Finset.sum_nonneg fun t _ ↦ hW_nn t) (Ne.symm hβ_ne)
    have hαβ : (∑ t ∈ uEq, W t) + (∑ t ∈ uNe, W t) = 1 := by
      simpa [uEq, uNe] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t ↦ A.hMatrix t = A.hMatrix s) W).trans hW_sum
    have hcomb_split : (∑ t ∈ uEq, W t) • A.hMatrix s + ∑ t ∈ uNe, W t • A.hMatrix t =
        A.hMatrix s := by
      have hpart1 : ∑ t ∈ uEq, W t • A.hMatrix t = (∑ t ∈ uEq, W t) • A.hMatrix s := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [(Finset.mem_filter.1 ht).2]
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t ↦ A.hMatrix t = A.hMatrix s) (fun t ↦ W t • A.hMatrix t)
      rw [hW_comb] at htot
      have huEq_def : Finset.univ.filter (fun t ↦ A.hMatrix t = A.hMatrix s) = uEq := rfl
      have huNe_def : Finset.univ.filter (fun t ↦ ¬ A.hMatrix t = A.hMatrix s) = uNe := rfl
      rw [huEq_def, huNe_def, hpart1] at htot
      exact htot
    have hne_comb : ∑ t ∈ uNe, W t • A.hMatrix t = (∑ t ∈ uNe, W t) • A.hMatrix s := by
      have h1 : (∑ t ∈ uEq, W t) • A.hMatrix s + (∑ t ∈ uNe, W t) • A.hMatrix s =
          A.hMatrix s := by
        rw [← add_smul, hαβ, one_smul]
      exact add_left_cancel (hcomb_split.trans h1.symm)
    have hmem : A.hMatrix s ∈
        convexHull ℝ (Set.range (fun t : S ↦ A.hMatrix t) \ {A.hMatrix s}) := by
      have hcm : uNe.centerMass W (fun t ↦ A.hMatrix t) = A.hMatrix s := by
        rw [Finset.centerMass, hne_comb, smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
      have hcm_mem : uNe.centerMass W (fun t ↦ A.hMatrix t) ∈
          convexHull ℝ (Set.range (fun t : S ↦ A.hMatrix t) \ {A.hMatrix s}) := by
        refine uNe.centerMass_mem_convexHull (fun t _ ↦ hW_nn t) hβ_pos fun t ht ↦ ?_
        exact ⟨⟨t, rfl⟩, (Finset.mem_filter.1 ht).2⟩
      rwa [hcm] at hcm_mem
    exact hnot hmem
  have hW_ne_zero : ∀ t ∈ uNe, W t = 0 := fun t ht ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hW_nn r).1 hβ_zero t ht
  have hw₁_zero : ∀ t ∈ u₁, A.hMatrix t ≠ A.hMatrix s → w₁ t = 0 := by
    intro t ht hne
    have hWt : W t = 0 := hW_ne_zero t (Finset.mem_filter.2 ⟨Finset.mem_univ t, hne⟩)
    dsimp [W] at hWt
    have hterm1 : 0 ≤ (if t ∈ u₁ then a * w₁ t else 0) := by
      rw [ite_eq_left ht]; exact mul_nonneg ha.le (hw₁_nn t ht)
    have hterm2 : 0 ≤ (if t ∈ u₂ then b * w₂ t else 0) := by
      split_ifs with ht2
      · exact mul_nonneg hb.le (hw₂_nn t ht2)
      · exact le_rfl
    have hmul0 : a * w₁ t = 0 := by
      rw [ite_eq_left ht] at hWt hterm1
      linarith
    exact (mul_eq_zero.1 hmul0).resolve_left ha.ne'
  rw [← hw₁_eq]
  calc ∑ t ∈ u₁, w₁ t • A.hMatrix t
      = ∑ t ∈ u₁, w₁ t • A.hMatrix s := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        by_cases heq : A.hMatrix t = A.hMatrix s
        · rw [heq]
        · rw [hw₁_zero t ht heq, zero_smul, zero_smul]
    _ = (∑ t ∈ u₁, w₁ t) • A.hMatrix s := by rw [Finset.sum_smul]
    _ = A.hMatrix s := by rw [hw₁_sum, one_smul]

/-- Exact characterization of when a row `h_s` is an extreme point of `resultSimplex A`. -/
theorem hMatrix_row_mem_extremePoints_iff (A : StochasticAutomaton S α Ω) (s : S) :
    A.hMatrix s ∈ A.resultSimplex.extremePoints ℝ ↔
      A.hMatrix s ∉ convexHull ℝ (Set.range (fun t : S ↦ A.hMatrix t) \ {A.hMatrix s}) := by
  have hconv : Convex ℝ A.resultSimplex := convex_convexHull ℝ _
  refine ⟨fun hex hmem ↦ ?_, mem_extremePoints_resultSimplex_of_notMem_convexHull_ne A s⟩
  have hdiff := (hconv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.1 hex).2
  have hsub : Set.range (fun t : S ↦ A.hMatrix t) \ {A.hMatrix s} ⊆
      A.resultSimplex \ {A.hMatrix s} := fun v hv ↦ ⟨subset_convexHull ℝ _ hv.1, hv.2⟩
  exact hdiff (convexHull_mono hsub hmem)

/-- Proposition ``, item 2 (reduced form): for a reduced stochastic automaton `A`,
`A` is not minimal if and only if some generating row vector `h_s` is not an extreme point of
`C_A`. -/
theorem not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced
    (A : StochasticAutomaton S α Ω) (hRed : A.IsReduced) :
    ¬ A.IsMinimal ↔ ∃ s : S, A.hMatrix s ∉ A.resultSimplex.extremePoints ℝ := by
  rw [A.isMinimal_iff_row_notMem_convexHull]
  push Not
  refine exists_congr fun s ↦ ?_
  rw [A.hMatrix_row_mem_extremePoints_iff s, not_not]
  have heq : (fun t : S ↦ A.hMatrix t) '' { t : S | t ≠ s } =
      Set.range (fun t : S ↦ A.hMatrix t) \ {A.hMatrix s} := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_range,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨t, hts, htv⟩ ↦ ⟨⟨t, htv⟩, fun hvs ↦ hts (hRed t s
      ((A.stateEquiv_self_iff_hMatrix_row t s).2 (htv.trans hvs)))⟩,
      fun ⟨⟨t, htv⟩, hvs⟩ ↦ ⟨t, fun hts ↦ hvs (htv ▸ hts ▸ rfl), htv⟩⟩
  rw [heq]

/-- Proposition ``, item 2 (general form for arbitrary `A`): `A` is not minimal
if and only if either two distinct states have identical rows in `H_A` (`¬ A.IsReduced`) or some
generating row vector `h_s` is not an extreme point of `C_A`. -/
theorem not_isMinimal_iff_not_isReduced_or_notMem_extremePoints
    (A : StochasticAutomaton S α Ω) :
    ¬ A.IsMinimal ↔
      (∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ A.hMatrix s₁ = A.hMatrix s₂) ∨
      (∃ s : S, A.hMatrix s ∉ A.resultSimplex.extremePoints ℝ) := by
  by_cases hRed : A.IsReduced
  · have hno : ¬ ∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ A.hMatrix s₁ = A.hMatrix s₂ := by
      rwa [← A.not_isReduced_iff_exists_row_eq, not_not]
    simp [hno, A.not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced hRed]
  · have hnotmin : ¬ A.IsMinimal := fun hmin ↦ hRed hmin.isReduced
    have hex : ∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ A.hMatrix s₁ = A.hMatrix s₂ :=
      (A.not_isReduced_iff_exists_row_eq).1 hRed
    simp [hnotmin, hex]

/-- Two-state stochastic automaton with identical transitions (`p((), s' ∣ (), s) = 1/2`), serving
as a counterexample to the literal unreduced reading of Proposition ``, item 2:
it is not minimal yet every generating row of `H_A` is an extreme point of `C_A`. -/
noncomputable def exampleTwoIdenticalStates : StochasticAutomaton (Fin 2) Unit Unit where
  nonempty := ⟨0⟩
  p _ _ _ _ := 1 / 2
  nonneg _ _ _ _ := by norm_num
  sum_prob _ _ := by simp

/-- Counterexample to Proposition ``, item 2 without the reducedness hypothesis:
`exampleTwoIdenticalStates` is not minimal, yet every generating row vector `h_s` is an extreme
point of `C_A` (since `C_A` is a singleton). -/
theorem exampleTwoIdenticalStates_not_isMinimal_all_extremePoints :
    ¬ exampleTwoIdenticalStates.IsMinimal ∧
      ∀ s : Fin 2, exampleTwoIdenticalStates.hMatrix s ∈
        exampleTwoIdenticalStates.resultSimplex.extremePoints ℝ := by
  have heq_row : ∀ s : Fin 2, exampleTwoIdenticalStates.hMatrix s =
      exampleTwoIdenticalStates.hMatrix 0 := by
    intro s
    rw [← exampleTwoIdenticalStates.stateEquiv_self_iff_hMatrix_row]
    intro y x
    have hsame : ∀ (y : List Unit) (x : List Unit),
        exampleTwoIdenticalStates.resultVector y x 1 =
          exampleTwoIdenticalStates.resultVector y x 0 := by
      intro y
      induction y with
      | nil =>
        intro x
        cases x <;> simp
      | cons b y' _ =>
        intro x
        cases x with
        | nil => simp
        | cons a x' =>
          simp [resultVector_cons_cons_apply, exampleTwoIdenticalStates]
    fin_cases s
    · rfl
    · exact hsame y x
  refine ⟨fun hmin ↦ ?_, fun s ↦ ?_⟩
  · have hred := hmin.isReduced
    have h01 : (0 : Fin 2) = 1 := hred 0 1
      ((exampleTwoIdenticalStates.stateEquiv_self_iff_hMatrix_row 0 1).2 (heq_row 1).symm)
    norm_num at h01
  · have hrange : Set.range (fun t : Fin 2 ↦ exampleTwoIdenticalStates.hMatrix t) =
        {exampleTwoIdenticalStates.hMatrix 0} := by
      ext v
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨t, ht⟩ ↦ (heq_row t) ▸ ht.symm, fun hv ↦ ⟨0, hv.symm⟩⟩
    rw [resultSimplex, hrange, convexHull_singleton, extremePoints_singleton, heq_row s]
    exact Set.mem_singleton _

/-- Dimensional identity relating the affine dimension of `C_A` to `\mathrm{rank}(H_A)`: since the
first column of `H_A` is the all-ones vector, `h_s ∉ vectorSpan ℝ C_A` and
`\dim(C_A) + 1 = \mathrm{rank}(H_A)`. -/
theorem finrank_vectorSpan_resultSimplex_add_one (A : StochasticAutomaton S α Ω) :
    Module.finrank ℝ (vectorSpan ℝ A.resultSimplex) + 1 = Matrix.rank A.hMatrix := by
  have hvs_eq : vectorSpan ℝ A.resultSimplex =
      vectorSpan ℝ (Set.range fun s : S ↦ A.hMatrix s) := by
    rw [resultSimplex, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  rw [hvs_eq]
  let s₀ : S := A.nonempty.some
  let j₀ : Fin A.resultDim := Fin.mk 0 A.one_le_resultDim
  have hvs_span : vectorSpan ℝ (Set.range fun s : S ↦ A.hMatrix s) =
      Submodule.span ℝ (Set.range fun s : S ↦ A.hMatrix s - A.hMatrix s₀) := by
    simpa [vsub_eq_sub] using
      vectorSpan_range_eq_span_range_vsub_right (k := ℝ) (fun s : S ↦ A.hMatrix s) s₀
  let W : Submodule ℝ (Fin A.resultDim → ℝ) := vectorSpan ℝ (Set.range fun s : S ↦ A.hMatrix s)
  let R : Submodule ℝ (Fin A.resultDim → ℝ) :=
    Submodule.span ℝ (Set.range fun s : S ↦ A.hMatrix s)
  have hW_zero : ∀ v ∈ W, v j₀ = 0 := by
    intro v hv
    rw [show W = Submodule.span ℝ (Set.range fun s : S ↦ A.hMatrix s - A.hMatrix s₀) from
      hvs_span] at hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨s, rfl⟩ := hu
      simp [j₀]
    | zero => rfl
    | add u w _ _ ihu ihw => simp [ihu, ihw]
    | smul c u _ ihu => simp [ihu]
  have hsup : W ⊔ (ℝ ∙ A.hMatrix s₀) = R := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [show W = Submodule.span ℝ (Set.range fun s : S ↦ A.hMatrix s - A.hMatrix s₀) from
        hvs_span, Submodule.span_le]
      rintro v ⟨s, rfl⟩
      exact R.sub_mem (Submodule.subset_span ⟨s, rfl⟩) (Submodule.subset_span ⟨s₀, rfl⟩)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨s₀, rfl⟩
    · rw [Submodule.span_le]
      rintro v ⟨s, rfl⟩
      change A.hMatrix s ∈ W ⊔ (ℝ ∙ A.hMatrix s₀)
      have hdecomp : A.hMatrix s = (A.hMatrix s - A.hMatrix s₀) + A.hMatrix s₀ := by abel
      rw [hdecomp]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      · rw [show W = Submodule.span ℝ (Set.range fun s : S ↦ A.hMatrix s - A.hMatrix s₀) from
          hvs_span]
        exact Submodule.subset_span ⟨s, rfl⟩
      · exact Submodule.mem_span_singleton_self _
  have hinf : W ⊓ (ℝ ∙ A.hMatrix s₀) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvW, hvL⟩
    change v ∈ (ℝ ∙ A.hMatrix s₀) at hvL
    rw [Submodule.mem_span_singleton] at hvL
    obtain ⟨c, rfl⟩ := hvL
    have hj0 := hW_zero (c • A.hMatrix s₀) hvW
    simp only [Pi.smul_apply, smul_eq_mul, j₀, A.hMatrix_col_zero, mul_one] at hj0
    simp [hj0]
  have hs₀_ne : A.hMatrix s₀ ≠ 0 := by
    intro h0
    have := congrFun h0 j₀
    rw [A.hMatrix_col_zero] at this
    norm_num at this
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ A.hMatrix s₀)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hs₀_ne] at hmod
  have hR_rank : Module.finrank ℝ R = Matrix.rank A.hMatrix := by
    rw [Matrix.rank_eq_finrank_span_row]
    rfl
  rw [← hR_rank]
  exact hmod.symm

/-- Proposition ``, item 3: `A` is not strongly reduced if and only if the affine
dimension `\dim(C_A)` is strictly less than `|S| - 1`. -/
theorem not_isStronglyReduced_iff_finrank_vectorSpan_lt (A : StochasticAutomaton S α Ω) :
    ¬ A.IsStronglyReduced ↔
      Module.finrank ℝ (vectorSpan ℝ A.resultSimplex) < Fintype.card S - 1 := by
  have hdim := A.finrank_vectorSpan_resultSimplex_add_one
  have hrank_le : Matrix.rank A.hMatrix ≤ Fintype.card S := by
    rw [A.rank_hMatrix]
    exact A.resultDim_le_card
  have hcard_pos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.2 A.nonempty
  rw [A.isStronglyReduced_iff_rank_hMatrix]
  omega

end GeometricSimplex

/-! ### 4. Worked Simplex Examples (Chapter 5, lines 2340–2354 & 2453–2490) -/

section SimplexExamples

private theorem exampleRedA_hMatrix_row2_eq_row3 :
    exampleRedA.hMatrix 2 = exampleRedA.hMatrix 3 := by
  ext j
  have hj : j = Fin.cast exampleRedA_resultDim.symm 0 ∨
      j = Fin.cast exampleRedA_resultDim.symm 1 := by
    have hlt : j.1 < 2 := exampleRedA_resultDim ▸ j.2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h0 | h1
    · exact Or.inl (Fin.ext (Nat.lt_one_iff.1 h0))
    · exact Or.inr (Fin.ext h1)
  rcases hj with rfl | rfl
  · rw [(exampleRedA_hMatrix 2).1, (exampleRedA_hMatrix 3).1]
  · rw [(exampleRedA_hMatrix 2).2, (exampleRedA_hMatrix 3).2]; simp

/-- Worked Example (Chapter 5, lines 2453–2461): `exampleRedA` is not reduced, as rows `2` and `3`
of `H_{exampleRedA}` coincide. -/
theorem exampleRedA_not_isReduced : ¬ exampleRedA.IsReduced :=
  exampleRedA.not_isReduced_iff_exists_row_eq.2 ⟨2, 3, by decide, exampleRedA_hMatrix_row2_eq_row3⟩

private theorem exampleRedB_stateEquiv_A :
    ∀ s : Fin 3, exampleRedB.StateEquiv exampleRedA s ⟨s.1, by omega⟩ := by
  have hrel : ∀ (y : List Bool) (x : List Unit),
      (∀ s : Fin 3, exampleRedB.resultVector y x s =
        exampleRedA.resultVector y x ⟨s.1, by omega⟩) ∧
      exampleRedA.resultVector y x 2 = exampleRedA.resultVector y x 3 ∧
      exampleRedA.resultVector y x 0 + exampleRedA.resultVector y x 1 =
        2 * exampleRedA.resultVector y x 3 := by
    intro y
    induction y with
    | nil =>
      intro x; cases x
      · exact ⟨fun _ ↦ by simp, by simp, by simp; norm_num⟩
      · exact ⟨fun _ ↦ by simp, by simp, by simp⟩
    | cons b y' ih =>
      intro x
      cases x with
      | nil => exact ⟨fun _ ↦ by simp, by simp, by simp⟩
      | cons a x' =>
        obtain ⟨hB, h23, h01⟩ := ih x'
        have hA : ∀ s : Fin 4, exampleRedA.resultVector (b :: y') (a :: x') s =
            exampleRedA.resultVector y' x' 3 *
              (match b, s with
               | false, 0 => 1 / 3 | false, 1 => 2 / 3 | true, 0 => 2 / 3 | true, 1 => 1 / 3
               | _, _ => 1 / 2) := fun s ↦ by
          rw [resultVector_cons_cons_apply]
          cases b <;> fin_cases s <;> simp [Fin.sum_univ_four] <;> linarith
        refine ⟨fun s ↦ ?_, by rw [hA 2, hA 3]; cases b <;> rfl, ?_⟩
        · rw [resultVector_cons_cons_apply, hA]
          have hB0 := hB 0; have hB1 := hB 1; have hB2 := hB 2
          cases b <;> fin_cases s <;>
            simp [Fin.sum_univ_three, hB0, hB1, hB2] <;> linarith
        · rw [hA 0, hA 1, hA 3]
          cases b
          · change _ * (1 / 3) + _ * (2 / 3) = 2 * (_ * (1 / 2)); ring
          · change _ * (2 / 3) + _ * (1 / 3) = 2 * (_ * (1 / 2)); ring
  exact fun s y x ↦ (hrel y x).1 s

private theorem exampleRedA_fullResultSubspace_eq_23 (v : Fin 4 → ℝ)
    (hv : v ∈ exampleRedA.fullResultSubspace) : v 2 = v 3 := by
  induction hv using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨y, x, rfl⟩ := hu
    exact (exampleRedA.stateEquiv_self_iff_hMatrix_row 2 3).2 exampleRedA_hMatrix_row2_eq_row3 y x
  | zero => rfl
  | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | smul _ _ _ ih => simp [ih]

/-- Worked Example (Chapter 5, lines 2462–2467): `\dim V_{exampleRedB} = 2`. -/
theorem exampleRedB_resultDim : exampleRedB.resultDim = 2 := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v s ↦ v ⟨s.1, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hLres : ∀ y x, L (exampleRedA.resultVector y x) = exampleRedB.resultVector y x := fun y x ↦
    funext fun s ↦ (exampleRedB_stateEquiv_A s y x).symm
  have hmap : Submodule.map L exampleRedA.fullResultSubspace = exampleRedB.fullResultSubspace := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap]
      intro v hv
      induction hv using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨y, x, rfl⟩ := hu
        rw [Submodule.mem_comap, hLres y x]
        exact exampleRedB.resultVector_mem_fullResultSubspace y x
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => exact Submodule.smul_mem _ c ih
    · intro v hv
      induction hv using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨y, x, rfl⟩ := hu
        exact ⟨exampleRedA.resultVector y x,
          exampleRedA.resultVector_mem_fullResultSubspace y x, hLres y x⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
      | smul c _ _ ih => exact Submodule.smul_mem _ c ih
  have hinj : Function.Injective (L.domRestrict exampleRedA.fullResultSubspace) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hLv; apply Subtype.ext
    have hv' : ∀ s : Fin 3, v ⟨s.1, by omega⟩ = 0 := fun s ↦ congrFun hLv s
    have h23 := exampleRedA_fullResultSubspace_eq_23 v hv
    ext s; fin_cases s <;>
      first | exact hv' 0 | exact hv' 1 | exact hv' 2 | exact h23.symm.trans (hv' 2)
  have hrange : LinearMap.range (L.domRestrict exampleRedA.fullResultSubspace) =
      exampleRedB.fullResultSubspace := by rw [← hmap]; ext v; simp
  rw [resultDim_def, ← hrange, LinearMap.finrank_range_of_inj hinj, ← resultDim_def]
  exact exampleRedA_resultDim

/-- Worked Example (Chapter 5, lines 2462–2467): explicit `3 × 2` basis matrix `H_{exampleRedB}`
with rows `(1, 1/3)`, `(1, 2/3)`, `(1, 1/2)`. -/
theorem exampleRedB_hMatrix :
    ∀ s : Fin 3,
      exampleRedB.hMatrix s (Fin.cast exampleRedB_resultDim.symm 0) = 1 ∧
      exampleRedB.hMatrix s (Fin.cast exampleRedB_resultDim.symm 1) = ![1 / 3, 2 / 3, 1 / 2] s := by
  have hsub : exampleRedB.greedyBasisSet = exampleRedA.greedyBasisSet := by
    let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun := fun v s ↦ v ⟨s.1, by omega⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    have hLvec : ∀ u : MatchedWord Bool Unit,
        L (exampleRedA.pairResultVector u) = exampleRedB.pairResultVector u := fun u ↦
      funext fun s ↦ (exampleRedB_stateEquiv_A s _ _).symm
    ext w; simp only [mem_greedyBasisSet_iff]
    have himg : Submodule.map L
        (Submodule.span ℝ { v : Fin 4 → ℝ | ∃ u < w, v = exampleRedA.pairResultVector u }) =
        Submodule.span ℝ { v : Fin 3 → ℝ | ∃ u < w, v = exampleRedB.pairResultVector u } := by
      rw [Submodule.map_span]; congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, ⟨u, hu, rfl⟩, hv⟩ ↦ ⟨u, hu, hv.symm.trans (hLvec u)⟩,
        fun ⟨u, hu, hv⟩ ↦ ⟨exampleRedA.pairResultVector u, ⟨u, hu, rfl⟩, (hLvec u).trans hv.symm⟩⟩
    refine ⟨fun hB hA ↦ hB ?_, fun hA hB ↦ hA ?_⟩
    · have hm := Submodule.mem_map_of_mem (f := L) hA; rwa [himg, hLvec] at hm
    · rw [← himg, Submodule.mem_map] at hB
      obtain ⟨v, hv, hLv⟩ := hB
      have hsub_full : Submodule.span ℝ
          { u : Fin 4 → ℝ | ∃ r < w, u = exampleRedA.pairResultVector r } ≤
          exampleRedA.fullResultSubspace :=
        Submodule.span_le.2 fun _ ⟨r, _, hr⟩ ↦
          hr ▸ exampleRedA.pairResultVector_mem_fullResultSubspace r
      have heq : v = exampleRedA.pairResultVector w := by
        ext s
        have hs' : ∀ t : Fin 3,
            v ⟨t.1, by omega⟩ = exampleRedA.pairResultVector w ⟨t.1, by omega⟩ :=
          fun t ↦ (congrFun hLv t).trans (exampleRedB_stateEquiv_A t _ _)
        have hv23 := exampleRedA_fullResultSubspace_eq_23 v (hsub_full hv)
        have hw23 := exampleRedA_fullResultSubspace_eq_23 _
          (exampleRedA.pairResultVector_mem_fullResultSubspace w)
        fin_cases s <;>
          first | exact hs' 0 | exact hs' 1 | exact hs' 2
                | exact hv23.symm.trans ((hs' 2).trans hw23)
      rwa [← heq]
  let f : exampleRedB.greedyBasisSet ≃o exampleRedA.greedyBasisSet :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, hsub ▸ hw⟩, invFun := fun ⟨w, hw⟩ ↦ ⟨w, hsub.symm ▸ hw⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hiso : (Fin.castOrderIso exampleRedB_resultDim.symm).trans
      (exampleRedB.greedyBasisWord.trans f) =
      (Fin.castOrderIso exampleRedA_resultDim.symm).trans exampleRedA.greedyBasisWord :=
    Subsingleton.elim _ _
  have hcol : ∀ i : Fin 2,
      (exampleRedB.greedyBasisWord (Fin.cast exampleRedB_resultDim.symm i)).1 =
        (exampleRedA.greedyBasisWord (Fin.cast exampleRedA_resultDim.symm i)).1 := fun i ↦ by
    simpa [f] using congrArg (fun iso : Fin 2 ≃o exampleRedA.greedyBasisSet ↦ (iso i).1) hiso
  intro s
  have hA := exampleRedA_hMatrix ⟨s.1, by omega⟩
  refine ⟨exampleRedB.hMatrix_col_zero s, ?_⟩
  rw [hMatrix_apply, hcol 1, pairResultVector_apply, exampleRedB_stateEquiv_A s,
    ← pairResultVector_apply, ← hMatrix_apply, hA.2]
  fin_cases s <;> simp

/-- Worked Example (Chapter 5, lines 2468–2473): `C_{exampleRedB}` is a `1`-dimensional line
segment (`\dim C_B = 1`). -/
theorem exampleRedB_resultSimplex_finrank :
    Module.finrank ℝ (vectorSpan ℝ exampleRedB.resultSimplex) = 1 := by
  have h := exampleRedB.finrank_vectorSpan_resultSimplex_add_one
  have hr : Matrix.rank exampleRedB.hMatrix = 2 := by
    rw [exampleRedB.rank_hMatrix, exampleRedB_resultDim]
  omega

private theorem exampleRedB_hMatrix_row2_eq_midpoint :
    exampleRedB.hMatrix 2 =
      (1 / 2 : ℝ) • exampleRedB.hMatrix 0 + (1 / 2 : ℝ) • exampleRedB.hMatrix 1 := by
  ext j
  have hj : j = Fin.cast exampleRedB_resultDim.symm 0 ∨
      j = Fin.cast exampleRedB_resultDim.symm 1 := by
    have hlt : j.1 < 2 := exampleRedB_resultDim ▸ j.2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt0 | heq1
    · exact Or.inl (Fin.ext (Nat.lt_one_iff.1 hlt0))
    · exact Or.inr (Fin.ext heq1)
  rcases hj with rfl | rfl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (exampleRedB_hMatrix 0).1,
      (exampleRedB_hMatrix 1).1, (exampleRedB_hMatrix 2).1]; norm_num
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (exampleRedB_hMatrix 0).2,
      (exampleRedB_hMatrix 1).2, (exampleRedB_hMatrix 2).2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Worked Example (Chapter 5, lines 2468–2473): row `h_0 = (1, 1/3)` is an extreme point of
`C_{exampleRedB}`. -/
theorem exampleRedB_hMatrix_row0_mem_extremePoints :
    exampleRedB.hMatrix 0 ∈ exampleRedB.resultSimplex.extremePoints ℝ := by
  rw [exampleRedB.hMatrix_row_mem_extremePoints_iff 0]; intro hmem
  let j₁ : Fin exampleRedB.resultDim := Fin.cast exampleRedB_resultDim.symm 1
  have hsub : Set.range (fun t : Fin 3 ↦ exampleRedB.hMatrix t) \ {exampleRedB.hMatrix 0} ⊆
      { v : Fin exampleRedB.resultDim → ℝ | 1 / 2 ≤ v j₁ } := by
    rintro v ⟨⟨t, rfl⟩, hne⟩; change 1 / 2 ≤ exampleRedB.hMatrix t j₁
    fin_cases t
    · exact (hne rfl).elim
    · have h1 := (exampleRedB_hMatrix 1).2; simp only [Matrix.cons_val_one] at h1
      change 1 / 2 ≤ exampleRedB.hMatrix 1 (Fin.cast exampleRedB_resultDim.symm 1)
      rw [h1]; norm_num
    · have h2 := (exampleRedB_hMatrix 2).2; simp only [Matrix.cons_val] at h2
      change 1 / 2 ≤ exampleRedB.hMatrix 2 (Fin.cast exampleRedB_resultDim.symm 1); rw [h2]
  have hge : 1 / 2 ≤ exampleRedB.hMatrix 0 j₁ :=
    convexHull_min hsub (convex_halfSpace_ge (LinearMap.proj j₁).isLinear (1 / 2)) hmem
  have h0 := (exampleRedB_hMatrix 0).2; simp only [Matrix.cons_val_zero] at h0
  change 1 / 2 ≤ exampleRedB.hMatrix 0 (Fin.cast exampleRedB_resultDim.symm 1) at hge
  rw [h0] at hge; norm_num at hge

/-- Worked Example (Chapter 5, lines 2468–2473): row `h_1 = (1, 2/3)` is an extreme point of
`C_{exampleRedB}`. -/
theorem exampleRedB_hMatrix_row1_mem_extremePoints :
    exampleRedB.hMatrix 1 ∈ exampleRedB.resultSimplex.extremePoints ℝ := by
  rw [exampleRedB.hMatrix_row_mem_extremePoints_iff 1]; intro hmem
  let j₁ : Fin exampleRedB.resultDim := Fin.cast exampleRedB_resultDim.symm 1
  have hsub : Set.range (fun t : Fin 3 ↦ exampleRedB.hMatrix t) \ {exampleRedB.hMatrix 1} ⊆
      { v : Fin exampleRedB.resultDim → ℝ | v j₁ ≤ 1 / 2 } := by
    rintro v ⟨⟨t, rfl⟩, hne⟩; change exampleRedB.hMatrix t j₁ ≤ 1 / 2
    fin_cases t
    · have h0 := (exampleRedB_hMatrix 0).2; simp only [Matrix.cons_val_zero] at h0
      change exampleRedB.hMatrix 0 (Fin.cast exampleRedB_resultDim.symm 1) ≤ 1 / 2
      rw [h0]; norm_num
    · exact (hne rfl).elim
    · have h2 := (exampleRedB_hMatrix 2).2; simp only [Matrix.cons_val] at h2
      change exampleRedB.hMatrix 2 (Fin.cast exampleRedB_resultDim.symm 1) ≤ 1 / 2; rw [h2]
  have hle : exampleRedB.hMatrix 1 j₁ ≤ 1 / 2 :=
    convexHull_min hsub (convex_halfSpace_le (LinearMap.proj j₁).isLinear (1 / 2)) hmem
  have h1 := (exampleRedB_hMatrix 1).2; simp only [Matrix.cons_val_one] at h1
  change exampleRedB.hMatrix 1 (Fin.cast exampleRedB_resultDim.symm 1) ≤ 1 / 2 at hle
  rw [h1] at hle; norm_num at hle

/-- Worked Example (Chapter 5, lines 2468–2473): row `h_2 = (1, 1/2) = (1/2) h_0 + (1/2) h_1` is
not an extreme point of `C_{exampleRedB}`. -/
theorem exampleRedB_hMatrix_row2_notMem_extremePoints :
    exampleRedB.hMatrix 2 ∉ exampleRedB.resultSimplex.extremePoints ℝ := by
  intro hex
  have h01 : exampleRedB.hMatrix 0 = exampleRedB.hMatrix 2 :=
    hex.2 (exampleRedB.hMatrix_row_mem_resultSimplex 0)
      (exampleRedB.hMatrix_row_mem_resultSimplex 1)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        exampleRedB_hMatrix_row2_eq_midpoint.symm⟩
  have hj := congrFun h01 (Fin.cast exampleRedB_resultDim.symm 1)
  rw [(exampleRedB_hMatrix 0).2, (exampleRedB_hMatrix 2).2] at hj
  norm_num at hj

/-- Worked Example (Chapter 5, lines 2468–2473): `exampleRedB` is not minimal, since row `2` is
not an extreme point of `C_{exampleRedB}`. -/
theorem exampleRedB_not_isMinimal : ¬ exampleRedB.IsMinimal :=
  (exampleRedB.not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced
    exampleRedB_isReduced_and_sEquiv.1).2 ⟨2, exampleRedB_hMatrix_row2_notMem_extremePoints⟩

private theorem evenAutomatonA_paperBasis_vals :
    evenAutomatonA.resultVector [] [] = (fun _ : Fin 5 ↦ (1 : ℝ)) ∧
    evenAutomatonA.resultVector [0] [false] = ![1 / 2, 1 / 2, 0, 0, 0] ∧
    evenAutomatonA.resultVector [0] [true] = ![1 / 2, 0, 0, 1 / 2, 0] ∧
    evenAutomatonA.resultVector [2] [false] = ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1] := by
  refine ⟨evenAutomatonA.resultVector_nil_nil, ?_, ?_, ?_⟩
  · ext s; fin_cases s <;> simp [resultVector_apply, evenProbA]
  · ext s; fin_cases s <;> simp [resultVector_apply, evenProbA]
  · ext s; fin_cases s <;> simp [resultVector_apply, Fin.sum_univ_five, evenProbA]; norm_num

/-- Worked Example (Chapter 5, lines 2340–2353): the four displayed basis vectors
`\eta_A(\epsilon \mid \epsilon)`, `\eta_A(c \mid a)`, `\eta_A(c \mid b)`, `\eta_A(e \mid a)` match
the `5 × 4` columns of `H_A`, are linearly independent, and span `V_{evenAutomatonA}`. -/
theorem evenAutomatonA_paperBasis_span_and_li :
    let v : Fin 4 → Fin 5 → ℝ :=
      ![evenAutomatonA.resultVector [] [],
        evenAutomatonA.resultVector [0] [false],
        evenAutomatonA.resultVector [0] [true],
        evenAutomatonA.resultVector [2] [false]]
    (∀ s : Fin 5,
        (v 0 s, v 1 s, v 2 s, v 3 s) =
          (![(1, 1 / 2, 1 / 2, 1 / 2), (1, 1 / 2, 0, 1 / 2), (1, 0, 0, 1 / 2),
             (1, 0, 1 / 2, 1 / 2), (1, 0, 0, 1)] : Fin 5 → ℝ × ℝ × ℝ × ℝ) s) ∧
      LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) = evenAutomatonA.fullResultSubspace := by
  obtain ⟨hv0, hv1, hv2, hv3⟩ := evenAutomatonA_paperBasis_vals
  let v : Fin 4 → Fin 5 → ℝ :=
    ![evenAutomatonA.resultVector [] [], evenAutomatonA.resultVector [0] [false],
      evenAutomatonA.resultVector [0] [true], evenAutomatonA.resultVector [2] [false]]
  have hentries : ∀ s : Fin 5,
      (v 0 s, v 1 s, v 2 s, v 3 s) =
        (![(1, 1 / 2, 1 / 2, 1 / 2), (1, 1 / 2, 0, 1 / 2), (1, 0, 0, 1 / 2),
           (1, 0, 1 / 2, 1 / 2), (1, 0, 0, 1)] : Fin 5 → ℝ × ℝ × ℝ × ℝ) s := fun s ↦ by
    fin_cases s <;> simp [v, hv0, hv1, hv2, hv3]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : g 0 + g 1 * (1 / 2) + g 2 * (1 / 2) + g 3 * (1 / 2) = 0 := by
      simpa [v, hv0, hv1, hv2, hv3, Fin.sum_univ_four] using congrFun hg 0
    have h1 : g 0 + g 1 * (1 / 2) + g 3 * (1 / 2) = 0 := by
      simpa [v, hv0, hv1, hv2, hv3, Fin.sum_univ_four] using congrFun hg 1
    have h2 : g 0 + g 3 * (1 / 2) = 0 := by
      simpa [v, hv0, hv1, hv2, hv3, Fin.sum_univ_four] using congrFun hg 2
    have h4 : g 0 + g 3 = 0 := by
      simpa [v, hv0, hv1, hv2, hv3, Fin.sum_univ_four] using congrFun hg 4
    have h0123 : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    intro i; fin_cases i <;> simp [h0123]
  have hspan : Submodule.span ℝ (Set.range v) = evenAutomatonA.fullResultSubspace := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> exact evenAutomatonA.resultVector_mem_fullResultSubspace _ _
    · rintro _ ⟨y, x, rfl⟩
      have hinv := (evenAutomatonA_resultVector_eq_B_and_invariant y x).2
      have hcomb : evenAutomatonA.resultVector y x =
          (2 * evenAutomatonA.resultVector y x 2 - evenAutomatonA.resultVector y x 4) • v 0 +
          (2 * (evenAutomatonA.resultVector y x 1 - evenAutomatonA.resultVector y x 2)) • v 1 +
          (2 * (evenAutomatonA.resultVector y x 3 - evenAutomatonA.resultVector y x 2)) • v 2 +
          (2 * (evenAutomatonA.resultVector y x 4 - evenAutomatonA.resultVector y x 2)) • v 3 := by
        ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fin_cases s <;> simp [v, hv0, hv1, hv2, hv3] <;> linarith
      rw [hcomb]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact ⟨hentries, hli, hspan⟩

/-- Worked Example (Chapter 5, lines 2340–2354): `\dim V_{evenAutomatonA} = 4`. -/
theorem evenAutomatonA_resultDim : evenAutomatonA.resultDim = 4 := by
  obtain ⟨_, hli, hspan⟩ := evenAutomatonA_paperBasis_span_and_li
  rw [resultDim_def, ← hspan]; simpa using finrank_span_eq_card hli

/-- Worked Example (Chapter 5, line 2354): `evenAutomatonA` and `evenAutomatonB` have identical
result-basis matrices `H_A = H_B`. -/
theorem evenAutomatonA_hMatrix_eq_B :
    ∃ hdim : evenAutomatonA.resultDim = evenAutomatonB.resultDim,
      ∀ (s : Fin 5) (j : Fin evenAutomatonA.resultDim),
        evenAutomatonA.hMatrix s j = evenAutomatonB.hMatrix s (Fin.cast hdim j) :=
  hMatrix_eq_of_stateEquiv evenAutomatonA evenAutomatonB (Equiv.refl _) evenAutomatonA_stateEquiv_B

private theorem evenAutomatonA_pairResultVector_mk (b : Fin 3) (a : Bool) :
    evenAutomatonA.pairResultVector (matchedMk [b] [a]) = evenAutomatonA.resultVector [b] [a] := by
  have ho : matchedOut (matchedMk [b] [a]) = [b] := matchedOut_matchedMk rfl
  have hi : matchedIn (matchedMk [b] [a]) = [a] := matchedIn_matchedMk rfl
  rw [pairResultVector_def, ho, hi]

private theorem evenAutomatonA_greedyWords :
    let w₁ : MatchedWord (Fin 3) Bool := matchedMk [0] [false]
    let w₂ : MatchedWord (Fin 3) Bool := matchedMk [0] [true]
    let w₃ : MatchedWord (Fin 3) Bool := matchedMk [1] [false]
    (evenAutomatonA.greedyBasisWord (Fin.cast evenAutomatonA_resultDim.symm 0)).1 = ⊥ ∧
    (evenAutomatonA.greedyBasisWord (Fin.cast evenAutomatonA_resultDim.symm 1)).1 = w₁ ∧
    (evenAutomatonA.greedyBasisWord (Fin.cast evenAutomatonA_resultDim.symm 2)).1 = w₂ ∧
    (evenAutomatonA.greedyBasisWord (Fin.cast evenAutomatonA_resultDim.symm 3)).1 = w₃ := by
  obtain ⟨_, hv1, hv2, _⟩ := evenAutomatonA_paperBasis_vals
  let w₁ : MatchedWord (Fin 3) Bool := matchedMk [0] [false]
  let w₂ : MatchedWord (Fin 3) Bool := matchedMk [0] [true]
  let w₃ : MatchedWord (Fin 3) Bool := matchedMk [1] [false]
  have hw₁_vec : evenAutomatonA.pairResultVector w₁ = ![1 / 2, 1 / 2, 0, 0, 0] :=
    (evenAutomatonA_pairResultVector_mk 0 false).trans hv1
  have hw₂_vec : evenAutomatonA.pairResultVector w₂ = ![1 / 2, 0, 0, 1 / 2, 0] :=
    (evenAutomatonA_pairResultVector_mk 0 true).trans hv2
  have hw₃_vec : evenAutomatonA.pairResultVector w₃ = ![0, 0, 1 / 2, 1 / 2, 0] := by
    rw [evenAutomatonA_pairResultVector_mk]
    ext s; fin_cases s <;> simp [resultVector_apply, evenProbA]
  have htoList : ∀ (b : Fin 3) (a : Bool),
      (FreeMonoid.ofDegLex (matchedMk [b] [a])).toList = [_root_.toLex (b, a)] := fun b a ↦ by
    simp [matchedMk_def]
  have hlen1 : ∀ (u : MatchedWord (Fin 3) Bool) (b : Fin 3) (a : Bool),
      u < matchedMk [b] [a] →
        u = ⊥ ∨ ∃ b' : Fin 3, ∃ a' : Bool,
          _root_.toLex (b', a') < _root_.toLex (b, a) ∧ u = matchedMk [b'] [a'] := by
    intro u b a hu; rw [FreeMonoid.DegLex.lt_iff, htoList] at hu
    rcases hu with hlen | ⟨hlen, hlex⟩
    · left
      simp only [List.length_singleton, Nat.lt_one_iff, List.length_eq_zero_iff] at hlen
      have hbot : (FreeMonoid.ofDegLex (⊥ : MatchedWord (Fin 3) Bool)).toList = [] := by
        change (FreeMonoid.ofDegLex (1 : FreeMonoid.DegLex (Fin 3 ×ₗ Bool))).toList = []; simp
      exact FreeMonoid.ofDegLex.injective (FreeMonoid.ext (hlen.trans hbot.symm))
    · right; rcases List.length_eq_one_iff.1 hlen with ⟨p, hp⟩; rw [hp] at hlex
      cases hlex with
      | rel hlt =>
        refine ⟨(_root_.ofLex p).1, (_root_.ofLex p).2, hlt, ?_⟩
        apply FreeMonoid.ofDegLex.injective; apply FreeMonoid.ext; simpa [htoList] using hp
      | cons hnil => cases hnil
  have hw₁_mem : w₁ ∈ evenAutomatonA.greedyBasisSet := by
    rw [mem_greedyBasisSet_iff]; intro hmem
    let φ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v 0 - v 2, map_add' := fun _ _ ↦ by simp; ring,
        map_smul' := fun _ _ ↦ by simp; ring }
    have hsub : Submodule.span ℝ
        { v : Fin 5 → ℝ | ∃ u < w₁, v = evenAutomatonA.pairResultVector u } ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro v ⟨u, hu, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
      rcases hlen1 u 0 false hu with rfl | ⟨b', a', hlt, rfl⟩
      · simp [φ]
      · rw [Prod.Lex.toLex_lt_toLex] at hlt
        fin_cases b' <;> cases a' <;> exact absurd hlt (by decide)
    have h02 : φ (evenAutomatonA.pairResultVector w₁) = 0 := hsub hmem
    simp [φ, hw₁_vec] at h02
  have hw₂_mem : w₂ ∈ evenAutomatonA.greedyBasisSet := by
    rw [mem_greedyBasisSet_iff]; intro hmem
    let φ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v 0 - v 1, map_add' := fun _ _ ↦ by simp; ring,
        map_smul' := fun _ _ ↦ by simp; ring }
    have hsub : Submodule.span ℝ
        { v : Fin 5 → ℝ | ∃ u < w₂, v = evenAutomatonA.pairResultVector u } ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro v ⟨u, hu, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
      rcases hlen1 u 0 true hu with rfl | ⟨b', a', hlt, rfl⟩
      · simp [φ]
      · rw [Prod.Lex.toLex_lt_toLex] at hlt
        fin_cases b' <;> cases a'
        · simp [φ, evenAutomatonA_pairResultVector_mk, hv1]
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
    have h01 : φ (evenAutomatonA.pairResultVector w₂) = 0 := hsub hmem
    simp [φ, hw₂_vec] at h01
  have hw₃_mem : w₃ ∈ evenAutomatonA.greedyBasisSet := by
    rw [mem_greedyBasisSet_iff]; intro hmem
    let φ : (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v 2 - v 4, map_add' := fun _ _ ↦ by simp; ring,
        map_smul' := fun _ _ ↦ by simp; ring }
    have hsub : Submodule.span ℝ
        { v : Fin 5 → ℝ | ∃ u < w₃, v = evenAutomatonA.pairResultVector u } ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro v ⟨u, hu, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
      rcases hlen1 u 1 false hu with rfl | ⟨b', a', hlt, rfl⟩
      · simp [φ]
      · rw [Prod.Lex.toLex_lt_toLex] at hlt
        fin_cases b' <;> cases a'
        · simp [φ, evenAutomatonA_pairResultVector_mk, hv1]
        · simp [φ, evenAutomatonA_pairResultVector_mk, hv2]
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
    have heq : φ (evenAutomatonA.pairResultVector w₃) = 0 := hsub hmem
    simp [φ, hw₃_vec] at heq
  have hlt01 : (⊥ : MatchedWord (Fin 3) Bool) < w₁ := by
    rw [FreeMonoid.DegLex.lt_iff]; left
    change (FreeMonoid.ofDegLex (1 : FreeMonoid.DegLex (Fin 3 ×ₗ Bool))).toList.length < _
    simp [w₁, htoList]
  have hlt12 : w₁ < w₂ := by
    rw [FreeMonoid.DegLex.lt_iff]; right
    refine ⟨by simp [w₁, w₂, htoList], ?_⟩
    simp only [w₁, w₂, htoList]
    exact List.Lex.rel (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by decide⟩))
  have hlt23 : w₂ < w₃ := by
    rw [FreeMonoid.DegLex.lt_iff]; right
    refine ⟨by simp [w₂, w₃, htoList], ?_⟩
    simp only [w₂, w₃, htoList]
    exact List.Lex.rel (Prod.Lex.toLex_lt_toLex.2 (Or.inl (by decide)))
  let e : Fin 4 → evenAutomatonA.greedyBasisSet :=
    ![⟨⊥, evenAutomatonA.bot_mem_greedyBasisSet⟩, ⟨w₁, hw₁_mem⟩, ⟨w₂, hw₂_mem⟩, ⟨w₃, hw₃_mem⟩]
  have hstrict : StrictMono e := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    · exact hlt01
    · exact hlt01.trans hlt12
    · exact (hlt01.trans hlt12).trans hlt23
    · exact hlt12
    · exact hlt12.trans hlt23
    · exact hlt23
  have hcard : Fintype.card evenAutomatonA.greedyBasisSet = 4 := by
    rw [evenAutomatonA.card_greedyBasisSet_eq_resultDim, evenAutomatonA_resultDim]
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).2 ⟨hstrict.injective, by simp [hcard]⟩
  let iso : Fin 4 ≃o evenAutomatonA.greedyBasisSet :=
    OrderIso.ofSurjective (OrderEmbedding.ofStrictMono e hstrict) hbij.2
  have hiso : (Fin.castOrderIso evenAutomatonA_resultDim.symm).trans
      evenAutomatonA.greedyBasisWord = iso := Subsingleton.elim _ _
  have hval : ∀ i : Fin 4,
      (evenAutomatonA.greedyBasisWord (Fin.cast evenAutomatonA_resultDim.symm i)).1 = (e i).1 :=
    fun i ↦ congrArg (fun f : Fin 4 ≃o evenAutomatonA.greedyBasisSet ↦ (f i).1) hiso
  exact ⟨hval 0, hval 1, hval 2, hval 3⟩

/-- Worked Example (Chapter 5, lines 2340–2353 & 2477–2485): explicit `5 × 4` greedy basis matrix
`H_{evenAutomatonA}` (with greedy columns `\eta(\epsilon\mid\epsilon), \eta(c\mid a),
\eta(c\mid b), \eta(d\mid a)`, differing from the paper's displayed basis by the invertible column
change `\eta(e\mid a) = \eta(\epsilon\mid\epsilon) - \eta(c\mid a) - \eta(d\mid a)`). -/
theorem evenAutomatonA_hMatrix :
    ∀ s : Fin 5,
      (evenAutomatonA.hMatrix s (Fin.cast evenAutomatonA_resultDim.symm 0),
       evenAutomatonA.hMatrix s (Fin.cast evenAutomatonA_resultDim.symm 1),
       evenAutomatonA.hMatrix s (Fin.cast evenAutomatonA_resultDim.symm 2),
       evenAutomatonA.hMatrix s (Fin.cast evenAutomatonA_resultDim.symm 3)) =
      (![(1, 1 / 2, 1 / 2, 0),
         (1, 1 / 2, 0, 0),
         (1, 0, 0, 1 / 2),
         (1, 0, 1 / 2, 1 / 2),
         (1, 0, 0, 0)] : Fin 5 → ℝ × ℝ × ℝ × ℝ) s := by
  obtain ⟨hw0, hw1, hw2, hw3⟩ := evenAutomatonA_greedyWords
  obtain ⟨_, hv1, hv2, _⟩ := evenAutomatonA_paperBasis_vals
  have hv3 : evenAutomatonA.resultVector [1] [false] = ![0, 0, 1 / 2, 1 / 2, 0] := by
    ext s; fin_cases s <;> simp [resultVector_apply, evenProbA]
  intro s
  have h0 : evenAutomatonA.hMatrix s (Fin.cast evenAutomatonA_resultDim.symm 0) = 1 := by
    rw [hMatrix_apply, hw0, pairResultVector_bot]
  have h1 : evenAutomatonA.hMatrix s (Fin.cast evenAutomatonA_resultDim.symm 1) =
      (![1 / 2, 1 / 2, 0, 0, 0] : Fin 5 → ℝ) s := by
    rw [hMatrix_apply, hw1, evenAutomatonA_pairResultVector_mk, hv1]
  have h2 : evenAutomatonA.hMatrix s (Fin.cast evenAutomatonA_resultDim.symm 2) =
      (![1 / 2, 0, 0, 1 / 2, 0] : Fin 5 → ℝ) s := by
    rw [hMatrix_apply, hw2, evenAutomatonA_pairResultVector_mk, hv2]
  have h3 : evenAutomatonA.hMatrix s (Fin.cast evenAutomatonA_resultDim.symm 3) =
      (![0, 0, 1 / 2, 1 / 2, 0] : Fin 5 → ℝ) s := by
    rw [hMatrix_apply, hw3, evenAutomatonA_pairResultVector_mk, hv3]
  rw [h0, h1, h2, h3]
  fin_cases s <;> simp

/-- Worked Example (Chapter 5, line 2488): the simplex `C_{evenAutomatonA}` spanned by the 5 rows
of `H_{evenAutomatonA}` has affine dimension `3` (a pyramid over a square base). -/
theorem evenAutomatonA_resultSimplex_finrank :
    Module.finrank ℝ (vectorSpan ℝ evenAutomatonA.resultSimplex) = 3 := by
  have h := evenAutomatonA.finrank_vectorSpan_resultSimplex_add_one
  have hr : Matrix.rank evenAutomatonA.hMatrix = 4 := by
    rw [evenAutomatonA.rank_hMatrix, evenAutomatonA_resultDim]
  omega

/-- Worked Example (Chapter 5, lines 2486–2487): every row of `H_{evenAutomatonA}` is an extreme
point (vertex) of `C_{evenAutomatonA}`. -/
theorem evenAutomatonA_hMatrix_mem_extremePoints :
    ∀ s : Fin 5, evenAutomatonA.hMatrix s ∈ evenAutomatonA.resultSimplex.extremePoints ℝ := by
  by_contra hall
  push Not at hall
  exact (evenAutomatonA.not_isMinimal_iff_exists_notMem_extremePoints_of_isReduced
    evenAutomatonA_isMinimal.isReduced).2 hall evenAutomatonA_isMinimal

end SimplexExamples

end StochasticAutomaton

end Papers.arxiv_2103_14423
