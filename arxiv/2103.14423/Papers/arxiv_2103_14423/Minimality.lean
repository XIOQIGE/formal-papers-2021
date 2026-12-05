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

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2103_14423.BasisMatrix

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Minimality of Stochastic Automata

This module formalizes the first part of Chapter 5 ("Minimality") of Cakir, Saleemi, and
Zimmermann, *On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, lines 2027–2276):

- **Minimal stochastic automata (`StochasticAutomaton.IsMinimal`)**: automata in which no state is
  equivalent to any other state distribution, together with `IsMinimal.isReduced` and the worked
  non-minimal reduced example `exampleRedB'_not_isMinimal` (Example ``).
- **Stochastic inverse matrices (`isPermutationMatrix_of_isStochasticMatrix_mul_eq_one`)**: two
  mutually inverse row-stochastic matrices are necessarily square and permutation matrices
  (Lemma ``), provided in rectangular, square `Matrix.IsPermutationMatrix`, and
  `Fin m × Fin n` forms.
- **Equivalence vs. `S`-equivalence for minimal automata
  (`StochasticAutomaton.automatonEquiv_iff_sEquiv_of_isMinimal`)**: two minimal stochastic automata
  are equivalent if and only if they are `S`-equivalent (Proposition ``).
- **Minimization theorem (`StochasticAutomaton.exists_isMinimal_automatonEquiv`)**: every reduced
  stochastic automaton is equivalent to a minimal stochastic automaton obtained by iteratively
  eliminating redundant states `Z_A` (`StochasticAutomaton.redundantStates`), constructing `B` on
  `S \ Z_A` with transitions `p_B(b, s_j ∣ a, s) = p_A(b, s_j ∣ a, s) + ∑_{i ∈ Z_A} π_i(s_j) *
  p_A(b, s_i ∣ a, s)` and proving `SR η_A = η_A`, `R P_A S = P_B`, and `η_B = R η_A`
  (Theorem ``).
- **Worked minimization example and Algorithm `` counterexample**: the 3-state
  reduced automaton `exampleMinA` and its 2-state minimal equivalent `exampleMinB1` (line 2202),
  demonstrating `exampleMinA.AutomatonEquiv exampleMinB1` and `¬ exampleMinA.SEquiv exampleMinB1`.
- **Convex-hull criterion (`StochasticAutomaton.isMinimal_iff_row_notMem_convexHull`)**: `A` is
  minimal if and only if no row of `H_A` is a convex combination of the remaining rows
  (Proposition ``).

## Main declarations

- `StochasticAutomaton.IsMinimal`, `StochasticAutomaton.IsMinimal.isReduced`,
  `StochasticAutomaton.exampleRedB'_not_isMinimal`.
- `isStochasticMatrix_mul_eq_one_exists_equiv`,
  `isPermutationMatrix_of_isStochasticMatrix_mul_eq_one`,
  `isPermutationMatrix_fin_of_isStochasticMatrix_mul_eq_one`.
- `StochasticAutomaton.automatonEquiv_iff_sEquiv_of_isMinimal`.
- `StochasticAutomaton.redundantStates`, `StochasticAutomaton.exists_isMinimal_automatonEquiv`,
  `StochasticAutomaton.exampleMinA`, `StochasticAutomaton.exampleMinB1`,
  `StochasticAutomaton.exampleMinA_automatonEquiv_B1`,
  `StochasticAutomaton.exampleMinA_not_sEquiv_B1`.
- `StochasticAutomaton.isMinimal_iff_row_notMem_convexHull`,
  `StochasticAutomaton.isMinimal_iff_not_convexComb_other_rows`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 5, lines 2027–2276):
  - Definition of minimal automaton (line 2029): `StochasticAutomaton.IsMinimal`.
  - Example `` (line 2033): `StochasticAutomaton.exampleRedB'_not_isMinimal`.
  - Lemma `` (line 2053): `isStochasticMatrix_mul_eq_one_exists_equiv`,
    `isPermutationMatrix_of_isStochasticMatrix_mul_eq_one`,
    `isPermutationMatrix_fin_of_isStochasticMatrix_mul_eq_one`.
  - Proposition `` (line 2076):
    `StochasticAutomaton.automatonEquiv_iff_sEquiv_of_isMinimal`.
  - Theorem `` (line 2113): `StochasticAutomaton.redundantStates`,
    `StochasticAutomaton.exists_isMinimal_automatonEquiv`.
  - Worked example (line 2202): `StochasticAutomaton.exampleMinA`,
    `StochasticAutomaton.exampleMinB1`, `StochasticAutomaton.exampleMinA_automatonEquiv_B1`,
    `StochasticAutomaton.exampleMinA_not_sEquiv_B1`.
  - Proposition `` (line 2265):
    `StochasticAutomaton.isMinimal_iff_row_notMem_convexHull`,
    `StochasticAutomaton.isMinimal_iff_not_convexComb_other_rows`.

## Formalization Notes

- Algorithm `` (Chapter 3, lines 1429–1442 of `arXiv:2103.14423v1`) states that
  it tests equivalence (`\mathcal{D}_A = \mathcal{D}_B`), whereas its condition checks
  `S`-equivalence (`\mathcal{S}_A = \mathcal{S}_B`). `exampleMinA_automatonEquiv_B1` and
  `exampleMinA_not_sEquiv_B1` witness that the two notions differ for non-minimal automata (while
  they coincide for minimal automata by `automatonEquiv_iff_sEquiv_of_isMinimal`).
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2103_14423

/-! ### 1. Lemma ``: Mutually Inverse Stochastic Matrices -/

section StochasticInverse

variable {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]

/-- Extract the unique `1` entry in each row of `M` and the corresponding column of `N` when `M`
and `N` are mutually inverse row-stochastic matrices. -/
private theorem stochastic_inv_row_unique [DecidableEq S₁] [DecidableEq S₂]
    {M : Matrix S₁ S₂ ℝ} {N : Matrix S₂ S₁ ℝ}
    (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N)
    (hMN : M * N = 1) (hNM : N * M = 1) (i : S₁) :
    ∃ l : S₂, M i l = 1 ∧ N l i = 1 ∧ (∀ j : S₂, j ≠ l → M i j = 0) := by
  have hM_le : ∀ r c, M r c ≤ 1 := fun r c ↦
    (Finset.single_le_sum (fun k _ ↦ hM.1 r k) (Finset.mem_univ c)).trans_eq (hM.2 r)
  have hN_le : ∀ r c, N r c ≤ 1 := fun r c ↦
    (Finset.single_le_sum (fun k _ ↦ hN.1 r k) (Finset.mem_univ c)).trans_eq (hN.2 r)
  have hdiag : ∑ j : S₂, M i j * N j i = 1 := by
    have h := congrFun (congrFun hMN i) i
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  obtain ⟨l, _, hlpos⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ ↦
    mul_nonneg (hM.1 i j) (hN.1 j i)).1 (by linarith)
  have hMil_pos : 0 < M i l := lt_of_le_of_ne (hM.1 i l) fun h0 ↦ by
    rw [← h0, zero_mul] at hlpos; exact lt_irrefl _ hlpos
  have hNji_zero : ∀ j : S₂, j ≠ l → N j i = 0 := fun j hjl ↦ by
    have h0 : ∑ k : S₁, N j k * M k l = 0 := by
      have h := congrFun (congrFun hNM j) l
      simpa [Matrix.mul_apply, Matrix.one_apply, hjl] using h
    have hterm : N j i * M i l = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hN.1 j k) (hM.1 k l)).1 h0 i (Finset.mem_univ i)
    exact (mul_eq_zero.1 hterm).resolve_right hMil_pos.ne'
  have hprod_one : M i l * N l i = 1 := by
    rw [← hdiag, Finset.sum_eq_single l]
    · intro j _ hjl; rw [hNji_zero j hjl, mul_zero]
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  have hMil_one : M i l = 1 := by
    have hle : M i l * N l i ≤ M i l * 1 := mul_le_mul_of_nonneg_left (hN_le l i) (hM.1 i l)
    linarith [hM_le i l]
  have hNli_one : N l i = 1 := by rw [hMil_one, one_mul] at hprod_one; exact hprod_one
  refine ⟨l, hMil_one, hNli_one, fun j hjl ↦ ?_⟩
  have hrest : ∑ k ∈ Finset.univ.erase l, M i k = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ M i k) (Finset.mem_univ l)
    rw [hM.2 i, hMil_one] at hsplit; linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hM.1 i k).1 hrest j
    (Finset.mem_erase.2 ⟨hjl, Finset.mem_univ j⟩)

/-- Lemma `` (rectangular form): if `M : Matrix S₁ S₂ ℝ` and `N : Matrix S₂ S₁ ℝ`
are row-stochastic matrices with `M * N = 1` and `N * M = 1`, then `|S₁| = |S₂|` and there is a
bijection `e : S₁ ≃ S₂` such that `M` and `N` are the corresponding permutation matrices. -/
theorem isStochasticMatrix_mul_eq_one_exists_equiv [DecidableEq S₁] [DecidableEq S₂]
    {M : Matrix S₁ S₂ ℝ} {N : Matrix S₂ S₁ ℝ}
    (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    Fintype.card S₁ = Fintype.card S₂ ∧
      ∃ e : S₁ ≃ S₂,
        (∀ i j, M i j = if e i = j then 1 else 0) ∧
        (∀ j i, N j i = if e.symm j = i then 1 else 0) := by
  choose f hfM hfN hfM0 using stochastic_inv_row_unique hM hN hMN hNM
  choose g hgN hgM hgN0 using stochastic_inv_row_unique hN hM hNM hMN
  have hgf : ∀ i : S₁, g (f i) = i := fun i ↦ by
    by_contra hne
    linarith [hfN i, hgN0 (f i) i (Ne.symm hne)]
  have hfg : ∀ j : S₂, f (g j) = j := fun j ↦ by
    by_contra hne
    linarith [hgM j, hfM0 (g j) j (Ne.symm hne)]
  let e : S₁ ≃ S₂ := ⟨f, g, hgf, hfg⟩
  refine ⟨Fintype.card_congr e, e, fun i j ↦ ?_, fun j i ↦ ?_⟩
  · split_ifs with hij
    · subst hij; exact hfM i
    · exact hfM0 i j (Ne.symm hij)
  · split_ifs with hji
    · subst hji; exact hgN j
    · exact hgN0 j i (Ne.symm hji)

/-- Lemma `` (square canonical form): if `M, N : Matrix S S ℝ` are row-stochastic
matrices with `M * N = 1` and `N * M = 1`, then `M` and `N` are permutation matrices with
`M = σ.permMatrix ℝ` and `N = σ⁻¹.permMatrix ℝ`. -/
theorem isPermutationMatrix_of_isStochasticMatrix_mul_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    {M N : Matrix S S ℝ} (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    M.IsPermutationMatrix ∧ N.IsPermutationMatrix ∧
      ∃ σ : Equiv.Perm S, M = σ.permMatrix ℝ ∧ N = σ⁻¹.permMatrix ℝ := by
  obtain ⟨_, e, hMe, hNe⟩ := isStochasticMatrix_mul_eq_one_exists_equiv hM hN hMN hNM
  let σ : Equiv.Perm S := e
  have hMeq : M = σ.permMatrix ℝ := by
    ext i j
    rw [hMe i j]
    simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hNeq : N = σ⁻¹.permMatrix ℝ := by
    ext j i
    rw [hNe j i]
    simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  exact ⟨⟨σ, hMeq⟩, ⟨σ⁻¹, hNeq⟩, ⟨σ, hMeq, hNeq⟩⟩

/-- Lemma `` (`Fin m × Fin n` form): if `M : Matrix (Fin m) (Fin n) ℝ` and
`N : Matrix (Fin n) (Fin m) ℝ` are row-stochastic with `M * N = 1` and `N * M = 1`, then `m = n`
and the reindexed square matrices are permutation matrices. -/
theorem isPermutationMatrix_fin_of_isStochasticMatrix_mul_eq_one {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
    (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N)
    (hMN : M * N = 1) (hNM : N * M = 1) :
    ∃ h : m = n,
      (M.submatrix id (Fin.cast h)).IsPermutationMatrix ∧
      (N.submatrix (Fin.cast h) id).IsPermutationMatrix := by
  obtain ⟨hcard, _⟩ := isStochasticMatrix_mul_eq_one_exists_equiv hM hN hMN hNM
  have hmn : m = n := by simpa using hcard
  subst hmn
  have hres := isPermutationMatrix_of_isStochasticMatrix_mul_eq_one hM hN hMN hNM
  exact ⟨rfl, by simpa using hres.1, by simpa using hres.2.1⟩

end StochasticInverse

namespace StochasticAutomaton

/-! ### 2. Minimal Stochastic Automata and Proposition `` -/

section MinimalityDef

variable {S S₁ S₂ α Ω : Type*} [Fintype S] [Fintype S₁] [Fintype S₂] [Fintype Ω]

/-- A stochastic automaton `A` is minimal if no state `s` is equivalent to any state distribution
`\pi` different from the unit-mass distribution `StateDistribution.single s`. -/
def IsMinimal (A : StochasticAutomaton S α Ω) : Prop :=
  ∀ s : S, ∀ π : StateDistribution S,
    A.DistEquiv A (StateDistribution.single s) π → π = StateDistribution.single s

theorem isMinimal_def (A : StochasticAutomaton S α Ω) :
    A.IsMinimal ↔
      ∀ s : S, ∀ π : StateDistribution S,
        A.DistEquiv A (StateDistribution.single s) π → π = StateDistribution.single s :=
  Iff.rfl

/-- Every minimal stochastic automaton is reduced. -/
theorem IsMinimal.isReduced {A : StochasticAutomaton S α Ω} (hA : A.IsMinimal) : A.IsReduced := by
  classical
  intro s₁ s₂ hs
  have hdist : A.DistEquiv A (StateDistribution.single s₁) (StateDistribution.single s₂) :=
    (stateEquiv_iff_distEquiv_single A A s₁ s₂).1 hs
  have heq := hA s₁ (StateDistribution.single s₂) hdist
  have hval := congrArg (fun π : StateDistribution S ↦ π s₂) heq
  simp only [StateDistribution.single_apply, ↓reduceIte] at hval
  split_ifs at hval with h
  · exact h.symm
  · norm_num at hval

/-- Example ``: the 3-state reduced automaton `exampleRedB'` is not minimal,
since state `2` is equivalent to the distribution `\pi = (1/2, 1/2, 0)`. -/
theorem exampleRedB'_not_isMinimal : ¬ exampleRedB'.IsMinimal := by
  intro hmin
  let π : StateDistribution (Fin 3) :=
    { toFun := ![1 / 2, 1 / 2, 0]
      nonneg := fun s ↦ by fin_cases s <;> norm_num
      sum_eq_one := by simp [Fin.sum_univ_three]; norm_num }
  have hrel : ∀ (y : List Bool) (x : List Unit),
      2 * exampleRedB'.resultVector y x 2 =
        exampleRedB'.resultVector y x 0 + exampleRedB'.resultVector y x 1 := by
    intro y
    induction y with
    | nil =>
      intro x
      cases x with
      | nil => simp; norm_num
      | cons _ _ => simp
    | cons b y' _ =>
      intro x
      cases x with
      | nil => simp
      | cons a x' =>
        rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply,
          resultVector_cons_cons_apply]
        cases b <;> simp [Fin.sum_univ_three] <;> ring
  have hequiv : exampleRedB'.DistEquiv exampleRedB' (StateDistribution.single (2 : Fin 3)) π := by
    intro y x
    rw [distResult_single, distResult_def, Fin.sum_univ_three]
    have h := hrel y x
    change exampleRedB'.resultVector y x 2 =
      (1 / 2 : ℝ) * exampleRedB'.resultVector y x 0 +
      (1 / 2 : ℝ) * exampleRedB'.resultVector y x 1 +
      0 * exampleRedB'.resultVector y x 2
    linarith
  have heq := hmin 2 π hequiv
  have h0 := congrArg (fun d : StateDistribution (Fin 3) ↦ d 0) heq
  simp [π] at h0

/-- Proposition ``: two minimal stochastic automata `A` and `B` with the same
input and output alphabets are equivalent if and only if they are `S`-equivalent. -/
theorem automatonEquiv_iff_sEquiv_of_isMinimal
    {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    (hA : A.IsMinimal) (hB : B.IsMinimal) :
    A.AutomatonEquiv B ↔ A.SEquiv B := by
  classical
  refine ⟨fun hAB ↦ ?_, SEquiv.automatonEquiv⟩
  rw [automatonEquiv_iff_covers, covers_iff_forall_state, covers_iff_forall_state] at hAB
  obtain ⟨hA_cov, hB_cov⟩ := hAB
  choose πA hπA using hA_cov
  choose πB hπB using hB_cov
  let C : Matrix S₁ S₂ ℝ := Matrix.of fun i k ↦ πB i k
  let D : Matrix S₂ S₁ ℝ := Matrix.of fun j l ↦ πA j l
  have hC : IsStochasticMatrix C := ⟨fun i k ↦ (πB i).coe_nonneg k, fun i ↦ (πB i).coe_sum_eq_one⟩
  have hD : IsStochasticMatrix D := ⟨fun j l ↦ (πA j).coe_nonneg l, fun j ↦ (πA j).coe_sum_eq_one⟩
  have hCD : C * D = 1 := by
    ext i l
    have hdist : A.DistEquiv A (StateDistribution.single i) ((πB i).mix πA) := by
      intro y x
      have h1 := (hπB i y x).symm
      rw [distResult_single] at h1
      rw [distResult_single, h1, distResult_def, distResult_mix]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← distResult_single, (hπA k y x).symm]
    have heq := hA i ((πB i).mix πA) hdist
    have hl := congrArg (fun d : StateDistribution S₁ ↦ d l) heq
    simp only [StateDistribution.mix_apply, StateDistribution.single_apply] at hl
    simpa [Matrix.mul_apply, Matrix.one_apply, C, D, eq_comm] using hl
  have hDC : D * C = 1 := by
    ext j k
    have hdist : B.DistEquiv B (StateDistribution.single j) ((πA j).mix πB) := by
      intro y x
      have h1 := (hπA j y x).symm
      rw [distResult_single] at h1
      rw [distResult_single, h1, distResult_def, distResult_mix]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← distResult_single, (hπB l y x).symm]
    have heq := hB j ((πA j).mix πB) hdist
    have hk := congrArg (fun d : StateDistribution S₂ ↦ d k) heq
    simp only [StateDistribution.mix_apply, StateDistribution.single_apply] at hk
    simpa [Matrix.mul_apply, Matrix.one_apply, C, D, eq_comm] using hk
  obtain ⟨_, e, hCe, hDe⟩ := isStochasticMatrix_mul_eq_one_exists_equiv hC hD hCD hDC
  rw [sEquiv_iff]
  refine ⟨fun s₁ ↦ ⟨e s₁, ?_⟩, fun s₂ ↦ ⟨e.symm s₂, ?_⟩⟩
  · have hπBeq : πB s₁ = StateDistribution.single (e s₁) := by
      apply DFunLike.ext
      intro k
      have hk : πB s₁ k = if e s₁ = k then 1 else 0 := hCe s₁ k
      rw [hk, StateDistribution.single_apply]
      by_cases h : k = e s₁
      · subst h; simp
      · have h' : e s₁ ≠ k := Ne.symm h
        simp [h, h']
    rw [stateEquiv_iff_distEquiv_single]
    simpa [hπBeq] using (hπB s₁).symm
  · have hπAeq : πA s₂ = StateDistribution.single (e.symm s₂) := by
      apply DFunLike.ext
      intro l
      have hl : πA s₂ l = if e.symm s₂ = l then 1 else 0 := hDe s₂ l
      rw [hl, StateDistribution.single_apply]
      by_cases h : l = e.symm s₂
      · subst h; simp
      · have h' : e.symm s₂ ≠ l := Ne.symm h
        simp [h, h']
    rw [stateEquiv_iff_distEquiv_single]
    simpa [hπAeq] using hπA s₂

end MinimalityDef

/-! ### 3. Theorem ``: Minimization of Reduced Stochastic Automata -/

section MinimizationTheorem

universe u

variable {S : Type u} {α Ω : Type*} [Fintype S] [Fintype Ω]

/-- The set `Z_A` of redundant states of `A`: states `s` equivalent to some state distribution `\pi`
different from `StateDistribution.single s`. -/
def redundantStates (A : StochasticAutomaton S α Ω) : Set S :=
  { s : S | ∃ π : StateDistribution S,
    π ≠ StateDistribution.single s ∧ A.DistEquiv A (StateDistribution.single s) π }

theorem mem_redundantStates_iff (A : StochasticAutomaton S α Ω) (s : S) :
    s ∈ A.redundantStates ↔
      ∃ π : StateDistribution S,
        π ≠ StateDistribution.single s ∧ A.DistEquiv A (StateDistribution.single s) π :=
  Iff.rfl

theorem isMinimal_iff_redundantStates_eq_empty (A : StochasticAutomaton S α Ω) :
    A.IsMinimal ↔ A.redundantStates = ∅ := by
  simp only [isMinimal_def, Set.eq_empty_iff_forall_notMem, mem_redundantStates_iff, not_exists,
    not_and]
  exact ⟨fun h s π hne heq ↦ hne (h s π heq), fun h s π heq ↦ by_contra fun hne ↦ h s π hne heq⟩

/-- Re-normalizing a distribution `\pi` equivalent to `s` with `\pi s < 1` removes the weight on
`s` while preserving equivalence to `s` and zeroing no previously zero coordinates. -/
private theorem elim_self_weight (A : StochasticAutomaton S α Ω) (s : S)
    (π : StateDistribution S) (hπ_lt : π s < 1)
    (heq : A.DistEquiv A (StateDistribution.single s) π) :
    ∃ π' : StateDistribution S,
      π' s = 0 ∧
      (∀ t : S, π t = 0 → π' t = 0) ∧
      A.DistEquiv A (StateDistribution.single s) π' := by
  classical
  have hden : 0 < 1 - π s := sub_pos.2 hπ_lt
  let f : S → ℝ := fun t ↦ if t = s then 0 else π t / (1 - π s)
  have hf_nn : ∀ t : S, 0 ≤ f t := fun t ↦ by
    dsimp [f]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (π.coe_nonneg t) hden.le
  have hf_sum : ∑ t : S, f t = 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun t ↦ π t) (Finset.mem_univ s)
    rw [π.coe_sum_eq_one] at hsplit
    have herase : ∑ t ∈ Finset.univ.erase s, π t = 1 - π s := by linarith
    have hsum_f : ∑ t : S, f t = (∑ t ∈ Finset.univ.erase s, π t) / (1 - π s) := by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ s)]
      simp only [f, ↓reduceIte, zero_add]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ s := (Finset.mem_erase.1 ht).1
      simp [hne]
    rw [hsum_f, herase, div_self hden.ne']
  let π' : StateDistribution S := ⟨f, hf_nn, hf_sum⟩
  refine ⟨π', by simp [π', f], fun t ht ↦ ?_, fun y x ↦ ?_⟩
  · dsimp [π', f]
    split_ifs
    · rfl
    · simp [ht]
  · have hxy := heq y x
    rw [distResult_single, distResult_def] at hxy
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun t ↦ π t * A.resultVector y x t) (Finset.mem_univ s)
    rw [← hxy] at hsplit
    have hrest : ∑ t ∈ Finset.univ.erase s, π t * A.resultVector y x t =
        (1 - π s) * A.resultVector y x s := by linarith
    rw [distResult_single, distResult_def,
      ← Finset.add_sum_erase Finset.univ (fun t ↦ π' t * A.resultVector y x t) (Finset.mem_univ s)]
    have hs0 : π' s * A.resultVector y x s = 0 := by simp [π', f]
    rw [hs0, zero_add]
    have hterm : ∑ t ∈ Finset.univ.erase s, π' t * A.resultVector y x t =
        (∑ t ∈ Finset.univ.erase s, π t * A.resultVector y x t) / (1 - π s) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ s := (Finset.mem_erase.1 ht).1
      simp only [π', StateDistribution.coe_mk, f, hne, ↓reduceIte]
      ring
    rw [hterm, hrest, mul_div_cancel_left₀ _ hden.ne']

/-- If `s` is equivalent to `\pi` and `\pi ≠ single s`, then `\pi s < 1`. -/
private theorem apply_self_lt_one_of_ne_single {s : S} {π : StateDistribution S}
    (hne : π ≠ StateDistribution.single s) : π s < 1 := by
  classical
  refine lt_of_le_of_ne (π.le_one s) fun h1 ↦ hne ?_
  have hrest : ∑ t ∈ Finset.univ.erase s, π t = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun t ↦ π t) (Finset.mem_univ s)
    rw [π.coe_sum_eq_one, h1] at hsplit
    linarith
  apply DFunLike.ext
  intro t
  rw [StateDistribution.single_apply]
  split_ifs with ht
  · subst ht; exact h1
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ π.coe_nonneg u).1 hrest t
      (Finset.mem_erase.2 ⟨ht, Finset.mem_univ t⟩)

/-- Core inductive step of Theorem ``: for any finite subset `F ⊆ redundantStates A`
of a reduced stochastic automaton `A`, every state `s ∈ F` is equivalent to a state distribution
supported strictly outside `F`. -/
private theorem exists_distEquiv_disjoint_of_subset_redundantStates
    (A : StochasticAutomaton S α Ω) (hRed : A.IsReduced) (F : Finset S)
    (hF : (F : Set S) ⊆ A.redundantStates) :
    ∀ s ∈ F, ∃ π : StateDistribution S,
      (∀ t ∈ F, π t = 0) ∧ A.DistEquiv A (StateDistribution.single s) π := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro s hs
    simp at hs
  | @insert s₀ F₀ hs₀ ih =>
    have hF₀ : (F₀ : Set S) ⊆ A.redundantStates :=
      fun t ht ↦ hF (Finset.mem_coe.2 (Finset.mem_insert_of_mem ht))
    have hs₀_red : s₀ ∈ A.redundantStates := hF (Finset.mem_coe.2 (Finset.mem_insert_self s₀ F₀))
    have hIH := ih hF₀
    choose π₀ hπ₀_zero hπ₀_eq using fun t : F₀ ↦ hIH t.1 t.2
    obtain ⟨ρ, hρ_ne, hρ_eq⟩ := hs₀_red
    obtain ⟨ρ₁, hρ₁_s₀, _, hρ₁_eq⟩ :=
      elim_self_weight A s₀ ρ (apply_self_lt_one_of_ne_single hρ_ne) hρ_eq
    let substMap : S → StateDistribution S := fun t ↦
      if ht : t ∈ F₀ then π₀ ⟨t, ht⟩ else StateDistribution.single t
    let ρ₂ : StateDistribution S := ρ₁.mix substMap
    have hρ₂_eq : A.DistEquiv A (StateDistribution.single s₀) ρ₂ := by
      intro y x
      rw [hρ₁_eq y x, distResult_def, distResult_mix]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [substMap]
      split_ifs with ht
      · rw [← distResult_single, hπ₀_eq ⟨t, ht⟩ y x]
      · simp
    have hρ₂_F₀ : ∀ t ∈ F₀, ρ₂ t = 0 := by
      intro t ht
      rw [StateDistribution.mix_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      dsimp [substMap]
      split_ifs with hu
      · rw [hπ₀_zero ⟨u, hu⟩ t ht, mul_zero]
      · have htu : t ≠ u := fun h ↦ hu (h ▸ ht)
        simp [htu]
    have hρ₂_lt : ρ₂ s₀ < 1 := by
      refine lt_of_le_of_ne (ρ₂.le_one s₀) fun h1 ↦ ?_
      have hsum1 : ∑ u : S, ρ₁ u * substMap u s₀ = 1 := h1
      have hpos_exists : ∃ u : S, 0 < ρ₁ u := by
        have hpos : 0 < ∑ u : S, ρ₁ u := by rw [ρ₁.coe_sum_eq_one]; norm_num
        obtain ⟨u, _, hu⟩ := (Finset.sum_pos_iff_of_nonneg fun u _ ↦ ρ₁.coe_nonneg u).1 hpos
        exact ⟨u, hu⟩
      have hsub_le : ∀ u : S, ρ₁ u * substMap u s₀ ≤ ρ₁ u := fun u ↦ by
        have hle := (substMap u).le_one s₀
        have hnn := ρ₁.coe_nonneg u
        nlinarith
      have hdiff0 : ∑ u : S, (ρ₁ u - ρ₁ u * substMap u s₀) = 0 := by
        rw [Finset.sum_sub_distrib, ρ₁.coe_sum_eq_one, hsum1, sub_self]
      obtain ⟨u, hu_pos⟩ := hpos_exists
      have hu_eq : ρ₁ u - ρ₁ u * substMap u s₀ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ by linarith [hsub_le v]).1 hdiff0 u
          (Finset.mem_univ u)
      have hsubst_one : substMap u s₀ = 1 := by nlinarith
      have hus₀ : u ≠ s₀ := fun h ↦ by
        rw [h, hρ₁_s₀] at hu_pos
        exact lt_irrefl _ hu_pos
      have huF₀ : u ∈ F₀ := by
        by_contra hu_not
        simp [substMap, hu_not, hus₀.symm] at hsubst_one
      have hπ₀u_eq : π₀ ⟨u, huF₀⟩ = StateDistribution.single s₀ := by
        have hval : π₀ ⟨u, huF₀⟩ s₀ = 1 := by simpa [substMap, huF₀] using hsubst_one
        by_contra hne
        exact (apply_self_lt_one_of_ne_single hne).ne hval
      have hst : A.StateEquiv A u s₀ := by
        rw [stateEquiv_iff_distEquiv_single]
        simpa [hπ₀u_eq] using hπ₀_eq ⟨u, huF₀⟩
      exact hus₀ (hRed u s₀ hst)
    obtain ⟨πs₀, hπs₀_s₀, hπs₀_pres, hπs₀_eq⟩ := elim_self_weight A s₀ ρ₂ hρ₂_lt hρ₂_eq
    have hπs₀_zero : ∀ t ∈ insert s₀ F₀, πs₀ t = 0 := by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | htF₀
      · exact hπs₀_s₀
      · exact hπs₀_pres t (hρ₂_F₀ t htF₀)
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hsF₀
    · exact ⟨πs₀, hπs₀_zero, hπs₀_eq⟩
    · let replS₀ : S → StateDistribution S := fun u ↦
        if u = s₀ then πs₀ else StateDistribution.single u
      let πs : StateDistribution S := (π₀ ⟨s, hsF₀⟩).mix replS₀
      refine ⟨πs, fun t ht ↦ ?_, fun y x ↦ ?_⟩
      · rw [StateDistribution.mix_apply]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        by_cases hus₀ : u = s₀
        · subst hus₀
          simp [replS₀, hπs₀_zero t ht]
        · simp only [replS₀, hus₀, ↓reduceIte, StateDistribution.single_apply]
          split_ifs with htu
          · subst htu
            rcases Finset.mem_insert.1 ht with rfl | htF₀
            · exact (hus₀ rfl).elim
            · rw [hπ₀_zero ⟨s, hsF₀⟩ t htF₀, zero_mul]
          · rw [mul_zero]
      · rw [hπ₀_eq ⟨s, hsF₀⟩ y x, distResult_def, distResult_mix]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp [replS₀]
        split_ifs with hus₀
        · subst hus₀
          rw [← distResult_single, hπs₀_eq y x]
        · simp

/-- For a reduced stochastic automaton `A`, the complement `S \ Z_A` is nonempty and every
redundant state `s ∈ Z_A` is equivalent to a state distribution supported outside `Z_A`. -/
theorem exists_distEquiv_outside_redundantStates (A : StochasticAutomaton S α Ω)
    (hRed : A.IsReduced) :
    Nonempty { s : S // s ∉ A.redundantStates } ∧
      ∀ s ∈ A.redundantStates, ∃ π : StateDistribution S,
        (∀ t ∈ A.redundantStates, π t = 0) ∧ A.DistEquiv A (StateDistribution.single s) π := by
  classical
  let Z : Finset S := Finset.univ.filter fun s ↦ s ∈ A.redundantStates
  have hZ : (Z : Set S) ⊆ A.redundantStates := fun s hs ↦
    (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
  have hdisj := exists_distEquiv_disjoint_of_subset_redundantStates A hRed Z hZ
  have hAll : ∀ s ∈ A.redundantStates, ∃ π : StateDistribution S,
      (∀ t ∈ A.redundantStates, π t = 0) ∧ A.DistEquiv A (StateDistribution.single s) π := by
    intro s hs
    obtain ⟨π, hπ0, hπeq⟩ := hdisj s (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)
    exact ⟨π, fun t ht ↦ hπ0 t (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩), hπeq⟩
  have hne : Nonempty { s : S // s ∉ A.redundantStates } := by
    by_contra hEmpty
    have hEvery : ∀ s : S, s ∈ A.redundantStates := fun s ↦ by
      by_contra hs
      exact hEmpty ⟨⟨s, hs⟩⟩
    obtain ⟨π, hπ0, _⟩ := hAll A.nonempty.some (hEvery A.nonempty.some)
    have hsum0 : ∑ t : S, π t = 0 := Finset.sum_eq_zero fun t _ ↦ hπ0 t (hEvery t)
    linarith [π.coe_sum_eq_one]
  exact ⟨hne, hAll⟩

/-- Theorem ``: every reduced stochastic automaton `A` is equivalent to a minimal
stochastic automaton `B` on the subtype `S \ Z_A` of non-redundant states. -/
theorem exists_isMinimal_automatonEquiv (A : StochasticAutomaton S α Ω) (hRed : A.IsReduced) :
    ∃ (S' : Type u) (_ : Fintype S') (B : StochasticAutomaton S' α Ω),
      B.IsMinimal ∧ A.AutomatonEquiv B := by
  classical
  obtain ⟨hneS', hRedDist⟩ := exists_distEquiv_outside_redundantStates A hRed
  let S' := { s : S // s ∉ A.redundantStates }
  let Z : Finset S := Finset.univ.filter fun s ↦ s ∈ A.redundantStates
  choose πZ hπZ_zero hπZ_eq using fun s : { s : S // s ∈ A.redundantStates } ↦ hRedDist s.1 s.2
  have hsum_nonred : ∀ f : S → ℝ, (∀ u ∈ A.redundantStates, f u = 0) →
      ∑ t : S', f t.1 = ∑ u : S, f u := by
    intro f hf0
    have h := Fintype.sum_subtype_add_sum_subtype (fun u : S ↦ u ∉ A.redundantStates) f
    have h2 : ∑ u : { u : S // ¬ u ∉ A.redundantStates }, f u.1 = 0 :=
      Finset.sum_eq_zero fun u _ ↦ hf0 u.1 (not_not.1 u.2)
    linarith
  let πFun : S → S' → ℝ := fun s t ↦
    if hs : s ∈ A.redundantStates then πZ ⟨s, hs⟩ t.1 else if s = t.1 then 1 else 0
  have hπFun_nn : ∀ s t, 0 ≤ πFun s t := fun s t ↦ by
    dsimp [πFun]
    split_ifs with hs hst
    · exact (πZ ⟨s, hs⟩).coe_nonneg t.1
    · exact zero_le_one
    · exact le_rfl
  have hπFun_sum : ∀ s : S, ∑ t : S', πFun s t = 1 := fun s ↦ by
    dsimp [πFun]
    split_ifs with hs
    · rw [hsum_nonred (fun u ↦ πZ ⟨s, hs⟩ u) (hπZ_zero ⟨s, hs⟩), (πZ ⟨s, hs⟩).coe_sum_eq_one]
    · rw [Finset.sum_eq_single ⟨s, hs⟩]
      · simp
      · intro t _ ht
        have hne : s ≠ t.1 := fun h ↦ ht (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  let B : StochasticAutomaton S' α Ω :=
    { nonempty := hneS'
      p := fun b s' a s ↦
        A.p b s'.1 a s.1 + ∑ i ∈ Z, πFun i s' * A.p b i a s.1
      nonneg := fun b s' a s ↦
        add_nonneg (A.nonneg b s'.1 a s.1)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπFun_nn i s') (A.nonneg b i a s.1))
      sum_prob := fun a s ↦ by
        have hinner : ∀ b : Ω,
            ∑ s' : S', (A.p b s'.1 a s.1 + ∑ i ∈ Z, πFun i s' * A.p b i a s.1) =
              ∑ u : S, A.p b u a s.1 := fun b ↦ by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          have hZsum : ∑ i ∈ Z, ∑ s' : S', πFun i s' * A.p b i a s.1 =
              ∑ i ∈ Z, A.p b i a s.1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_mul, hπFun_sum i, one_mul]
          rw [hZsum]
          have hcompl : ∑ s' : S', A.p b s'.1 a s.1 =
              ∑ u ∈ Finset.univ.filter (fun u : S ↦ u ∉ A.redundantStates), A.p b u a s.1 := by
            rw [Finset.sum_subtype (Finset.univ.filter (fun u : S ↦ u ∉ A.redundantStates))]
            intro u; simp
          rw [hcompl]
          have hZeq : Z = Finset.univ.filter (fun u : S ↦ ¬ u ∉ A.redundantStates) := by
            ext u; simp [Z]
          rw [hZeq, Finset.sum_filter_add_sum_filter_not]
        simp_rw [hinner]
        exact A.sum_prob a s.1 }
  let R : Matrix S' S ℝ := Matrix.of fun s' u ↦ if s'.1 = u then 1 else 0
  let Smat : Matrix S S' ℝ := Matrix.of fun u s' ↦ πFun u s'
  -- Step 1 (``): `(Smat * R) *ᵥ η_A(y ∣ x) = η_A(y ∣ x)`.
  have hSR : ∀ (y : List Ω) (x : List α),
      (Smat * R) *ᵥ A.resultVector y x = A.resultVector y x := by
    intro y x
    rw [← Matrix.mulVec_mulVec]
    have hRvec : R *ᵥ A.resultVector y x = fun s' : S' ↦ A.resultVector y x s'.1 := by
      ext s'
      simp [Matrix.mulVec, dotProduct, R]
    rw [hRvec]
    ext u
    simp only [Matrix.mulVec, dotProduct, Smat, Matrix.of_apply, πFun]
    split_ifs with hu
    · have hEq := (hπZ_eq ⟨u, hu⟩ y x).symm
      rw [distResult_single, distResult_def] at hEq
      rw [hsum_nonred (fun v ↦ πZ ⟨u, hu⟩ v * A.resultVector y x v)
        (fun v hv ↦ by rw [hπZ_zero ⟨u, hu⟩ v hv, zero_mul]), hEq]
    · rw [Finset.sum_eq_single ⟨u, hu⟩]
      · simp
      · intro s' _ hs'
        have hne : u ≠ s'.1 := fun h ↦ hs' (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 2 (``): `R * P_A(b ∣ a) * Smat = P_B(b ∣ a)`.
  have hRS : ∀ (a : α) (b : Ω), R * A.stepMatrix b a * Smat = B.stepMatrix b a := by
    intro a b
    ext s s'
    have hRA : ∀ u : S, (R * A.stepMatrix b a) s u = A.p b u a s.1 := fun u ↦ by
      simp [Matrix.mul_apply, R]
    rw [Matrix.mul_apply]
    simp_rw [hRA]
    simp only [Smat, Matrix.of_apply, stepMatrix_apply, B]
    have hsplit : ∑ u : S, A.p b u a s.1 * πFun u s' =
        ∑ u ∈ Finset.univ.filter (fun u : S ↦ u ∉ A.redundantStates), A.p b u a s.1 * πFun u s' +
        ∑ u ∈ Finset.univ.filter (fun u : S ↦ ¬ u ∉ A.redundantStates),
          A.p b u a s.1 * πFun u s' :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    congr 1
    · rw [Finset.sum_eq_single s'.1]
      · simp [πFun, s'.2]
      · intro u hu hne
        have huNot : u ∉ A.redundantStates := (Finset.mem_filter.1 hu).2
        simp [πFun, huNot, hne]
      · intro hnot
        exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ s'.1, s'.2⟩)).elim
    · have hZeq : Finset.univ.filter (fun u : S ↦ ¬ u ∉ A.redundantStates) = Z := by
        ext u; simp [Z]
      rw [hZeq]
      refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  -- Step 3: induction on word length showing `η_B(y ∣ x) = R *ᵥ η_A(y ∣ x)`.
  have hEtaB : ∀ (y : List Ω) (x : List α), B.resultVector y x = R *ᵥ A.resultVector y x := by
    intro y
    induction y with
    | nil =>
      intro x
      cases x with
      | nil => ext s'; simp [Matrix.mulVec, dotProduct, R]
      | cons a x' => ext s'; simp [Matrix.mulVec, dotProduct]
    | cons b y' ih =>
      intro x
      cases x with
      | nil => ext s'; simp [Matrix.mulVec, dotProduct]
      | cons a x' =>
        calc B.resultVector (b :: y') (a :: x')
            = B.stepMatrix b a *ᵥ B.resultVector y' x' := B.resultVector_cons_cons b y' a x'
          _ = (R * A.stepMatrix b a * Smat) *ᵥ (R *ᵥ A.resultVector y' x') := by
              rw [← hRS a b, ih x']
          _ = R *ᵥ (A.stepMatrix b a *ᵥ ((Smat * R) *ᵥ A.resultVector y' x')) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = R *ᵥ (A.stepMatrix b a *ᵥ A.resultVector y' x') := by rw [hSR y' x']
          _ = R *ᵥ A.resultVector (b :: y') (a :: x') := by rw [← A.resultVector_cons_cons]
  have hStateB : ∀ s' : S', B.StateEquiv A s' s'.1 := fun s' y x ↦ by
    have h := congrFun (hEtaB y x) s'
    simpa [Matrix.mulVec, dotProduct, R] using h
  -- Step 4: `B` is minimal.
  have hBmin : B.IsMinimal := by
    intro s' πB hπB
    let fA : S → ℝ := fun u ↦ if hu : u ∉ A.redundantStates then πB ⟨u, hu⟩ else 0
    have hfA_nn : ∀ u : S, 0 ≤ fA u := fun u ↦ by
      by_cases hu : u ∉ A.redundantStates
      · dsimp [fA]; rw [dite_eq_left hu]; exact πB.coe_nonneg ⟨u, hu⟩
      · dsimp [fA]; rw [dite_eq_right hu]
    have hfA_sum : ∑ u : S, fA u = 1 := by
      rw [← hsum_nonred fA (fun u hu ↦ by simp [fA, hu])]
      have hsub : ∑ t : S', fA t.1 = ∑ t : S', πB t :=
        Finset.sum_congr rfl fun t _ ↦ by simp [fA, t.2]
      rw [hsub, πB.coe_sum_eq_one]
    let πA : StateDistribution S := ⟨fA, hfA_nn, hfA_sum⟩
    have hDistA : A.DistEquiv A (StateDistribution.single s'.1) πA := by
      intro y x
      rw [distResult_single, ← hStateB s' y x, ← distResult_single, hπB y x,
        distResult_def, distResult_def,
        ← hsum_nonred (fun u ↦ πA u * A.resultVector y x u)
          (fun u hu ↦ by simp [πA, fA, hu])]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [πA, fA, t.2, hStateB t y x]
    have hπA_eq : πA = StateDistribution.single s'.1 := by
      by_contra hne
      exact s'.2 ⟨πA, hne, hDistA⟩
    apply DFunLike.ext
    intro t
    have ht := congrArg (fun d : StateDistribution S ↦ d t.1) hπA_eq
    have ht' : πB t = if t.1 = s'.1 then 1 else 0 := by
      simpa [πA, fA, t.2, StateDistribution.single_apply] using ht
    rw [ht', StateDistribution.single_apply]
    by_cases heq : t = s'
    · subst heq; simp
    · have hne : t.1 ≠ s'.1 := fun h ↦ heq (Subtype.ext h)
      simp [heq, hne]
  -- Step 5: `A` and `B` are equivalent.
  have hEquiv : A.AutomatonEquiv B := by
    rw [automatonEquiv_iff_covers, covers_iff_forall_state, covers_iff_forall_state]
    refine ⟨fun s' ↦ ⟨StateDistribution.single s'.1,
        (stateEquiv_iff_distEquiv_single A B s'.1 s').1 (hStateB s').symm⟩, fun u ↦ ?_⟩
    by_cases hu : u ∈ A.redundantStates
    · let πB : StateDistribution S' :=
        { toFun := fun s' ↦ πZ ⟨u, hu⟩ s'.1
          nonneg := fun s' ↦ (πZ ⟨u, hu⟩).coe_nonneg s'.1
          sum_eq_one := by simpa [πFun, hu] using hπFun_sum u }
      refine ⟨πB, fun y x ↦ ?_⟩
      have hZ := hπZ_eq ⟨u, hu⟩ y x
      rw [distResult_single] at hZ
      rw [distResult_single, hZ, distResult_def, distResult_def,
        ← hsum_nonred (fun v ↦ πZ ⟨u, hu⟩ v * A.resultVector y x v)
          (fun v hv ↦ by rw [hπZ_zero ⟨u, hu⟩ v hv, zero_mul])]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp [πB, hStateB s' y x]
    · exact ⟨StateDistribution.single ⟨u, hu⟩,
        (stateEquiv_iff_distEquiv_single B A ⟨u, hu⟩ u).1 (hStateB ⟨u, hu⟩)⟩
  exact ⟨S', inferInstance, B, hBmin, hEquiv⟩

end MinimizationTheorem

/-! ### 4. Worked Minimization Example (line 2202) & Alg. `` Counterexample -/

section MinimizationExample

/-- Three-state reduced, non-minimal automaton `A` from Chapter 5 (line 2202) with `\Sigma = \{a\}`
and `\Omega = \{b, c\}`. -/
noncomputable def exampleMinA : StochasticAutomaton (Fin 3) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 2 => 1 / 2
    | false, 1, 2 => 1 / 3
    | false, 2, 2 => 2 / 3
    | true, 0, 2 => 1 / 2
    | true, 1, 2 => 2 / 3
    | true, 2, 2 => 1 / 3
    | _, _, _ => 0
  nonneg b s' _ s := by
    cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by
    fin_cases s <;> simp [Fin.sum_univ_three] <;> norm_num

@[simp]
theorem exampleMinA_p (b : Bool) (s' : Fin 3) (a : Unit) (s : Fin 3) :
    exampleMinA.p b s' a s =
      match b, s, s' with
      | false, 0, 2 => 1 / 2
      | false, 1, 2 => 1 / 3
      | false, 2, 2 => 2 / 3
      | true, 0, 2 => 1 / 2
      | true, 1, 2 => 2 / 3
      | true, 2, 2 => 1 / 3
      | _, _, _ => 0 := rfl

/-- Two-state minimal automaton `B_1` obtained from `exampleMinA` by eliminating state `s_1`
(Chapter 5, line 2233). -/
noncomputable def exampleMinB1 : StochasticAutomaton (Fin 2) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 1 => 1 / 3
    | false, 1, 1 => 2 / 3
    | true, 0, 1 => 2 / 3
    | true, 1, 1 => 1 / 3
    | _, _, _ => 0
  nonneg b s' _ s := by
    cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by
    fin_cases s <;> simp [Fin.sum_univ_two] <;> norm_num

@[simp]
theorem exampleMinB1_p (b : Bool) (s' : Fin 2) (a : Unit) (s : Fin 2) :
    exampleMinB1.p b s' a s =
      match b, s, s' with
      | false, 0, 1 => 1 / 3
      | false, 1, 1 => 2 / 3
      | true, 0, 1 => 2 / 3
      | true, 1, 1 => 1 / 3
      | _, _, _ => 0 := rfl

private theorem exampleMinA_resultVector_rel (y : List Bool) (x : List Unit) :
    exampleMinA.resultVector y x 1 = exampleMinB1.resultVector y x 0 ∧
      exampleMinA.resultVector y x 2 = exampleMinB1.resultVector y x 1 ∧
      2 * exampleMinA.resultVector y x 0 =
        exampleMinB1.resultVector y x 0 + exampleMinB1.resultVector y x 1 := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => simp; norm_num
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      obtain ⟨_, ih2, _⟩ := ih x'
      rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply,
        resultVector_cons_cons_apply, resultVector_cons_cons_apply,
        resultVector_cons_cons_apply]
      cases b <;> simp [Fin.sum_univ_three, Fin.sum_univ_two, ih2] <;> ring

/-- `exampleMinA` is reduced and not minimal. -/
theorem exampleMinA_isReduced_and_not_isMinimal :
    exampleMinA.IsReduced ∧ ¬ exampleMinA.IsMinimal := by
  refine ⟨fun s₁ s₂ hs ↦ ?_, fun hmin ↦ ?_⟩
  · fin_cases s₁ <;> fin_cases s₂ <;>
      first
      | rfl
      | ( have h := hs [false] [()]
          simp only [resultVector_cons_cons_apply, resultVector_nil_nil, mul_one,
            Fin.sum_univ_three, exampleMinA_p] at h
          norm_num at h )
  · let π : StateDistribution (Fin 3) :=
      { toFun := ![0, 1 / 2, 1 / 2]
        nonneg := fun s ↦ by fin_cases s <;> norm_num
        sum_eq_one := by simp [Fin.sum_univ_three]; norm_num }
    have hdist : exampleMinA.DistEquiv exampleMinA (StateDistribution.single (0 : Fin 3)) π := by
      intro y x
      obtain ⟨h1, h2, h0⟩ := exampleMinA_resultVector_rel y x
      rw [distResult_single, distResult_def, Fin.sum_univ_three]
      change exampleMinA.resultVector y x 0 =
        (0 : ℝ) * exampleMinA.resultVector y x 0 +
        (1 / 2 : ℝ) * exampleMinA.resultVector y x 1 +
        (1 / 2 : ℝ) * exampleMinA.resultVector y x 2
      linarith
    have heq := hmin 0 π hdist
    have h0 := congrArg (fun d : StateDistribution (Fin 3) ↦ d 0) heq
    simp [π] at h0

/-- `exampleMinB1` is minimal. -/
theorem exampleMinB1_isMinimal : exampleMinB1.IsMinimal := by
  intro s π hπ
  have hsum : π 0 + π 1 = 1 := by
    have h := π.coe_sum_eq_one
    rwa [Fin.sum_univ_two] at h
  fin_cases s
  · have h1 := hπ [false] [()]
    rw [distResult_single, distResult_def, Fin.sum_univ_two] at h1
    simp only [resultVector_cons_cons_apply, resultVector_nil_nil, mul_one,
      Fin.sum_univ_two, exampleMinB1_p] at h1
    change (0 + 1 / 3 : ℝ) = π 0 * (0 + 1 / 3) + π 1 * (0 + 2 / 3) at h1
    have hπ0 : π 0 = 1 := by linarith
    have hπ1 : π 1 = 0 := by linarith
    apply DFunLike.ext
    intro t
    fin_cases t
    · simpa using hπ0
    · simpa using hπ1
  · have h1 := hπ [false] [()]
    rw [distResult_single, distResult_def, Fin.sum_univ_two] at h1
    simp only [resultVector_cons_cons_apply, resultVector_nil_nil, mul_one,
      Fin.sum_univ_two, exampleMinB1_p] at h1
    change (0 + 2 / 3 : ℝ) = π 0 * (0 + 1 / 3) + π 1 * (0 + 2 / 3) at h1
    have hπ0 : π 0 = 0 := by linarith
    have hπ1 : π 1 = 1 := by linarith
    apply DFunLike.ext
    intro t
    fin_cases t
    · simpa using hπ0
    · simpa using hπ1

/-- `exampleMinA` and `exampleMinB1` are equivalent stochastic automata. -/
theorem exampleMinA_automatonEquiv_B1 : exampleMinA.AutomatonEquiv exampleMinB1 := by
  rw [automatonEquiv_iff_covers, covers_iff_forall_state, covers_iff_forall_state]
  refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
  · fin_cases t
    · refine ⟨StateDistribution.single (1 : Fin 3), fun y x ↦ ?_⟩
      simpa using (exampleMinA_resultVector_rel y x).1
    · refine ⟨StateDistribution.single (2 : Fin 3), fun y x ↦ ?_⟩
      simpa using (exampleMinA_resultVector_rel y x).2.1
  · fin_cases s
    · let π : StateDistribution (Fin 2) :=
        { toFun := ![1 / 2, 1 / 2]
          nonneg := fun t ↦ by fin_cases t <;> norm_num
          sum_eq_one := by simp [Fin.sum_univ_two]; norm_num }
      refine ⟨π, fun y x ↦ ?_⟩
      rw [distResult_single, distResult_def, Fin.sum_univ_two]
      have h0 := (exampleMinA_resultVector_rel y x).2.2
      change (1 / 2 : ℝ) * exampleMinB1.resultVector y x 0 +
          (1 / 2 : ℝ) * exampleMinB1.resultVector y x 1 =
        exampleMinA.resultVector y x 0
      linarith
    · refine ⟨StateDistribution.single (0 : Fin 2), fun y x ↦ ?_⟩
      simpa using (exampleMinA_resultVector_rel y x).1.symm
    · refine ⟨StateDistribution.single (1 : Fin 2), fun y x ↦ ?_⟩
      simpa using (exampleMinA_resultVector_rel y x).2.1.symm

/-- Counterexample to Algorithm `` (Chapter 3, lines 1429–1442): `exampleMinA`
and `exampleMinB1` are equivalent (`\mathcal{D}_A = \mathcal{D}_{B_1}`) yet not `S`-equivalent
(`\mathcal{S}_A ≠ \mathcal{S}_{B_1}`), because state `0` of `exampleMinA` has
`\eta^0(b ∣ a) = 1/2` whereas the states of `exampleMinB1` have `1/3` and `2/3`. -/
theorem exampleMinA_not_sEquiv_B1 : ¬ exampleMinA.SEquiv exampleMinB1 := by
  intro hs
  obtain ⟨t, ht⟩ := ((sEquiv_iff exampleMinA exampleMinB1).1 hs).1 0
  have h := ht [false] [()]
  simp only [resultVector_cons_cons_apply, resultVector_nil_nil, mul_one,
    Fin.sum_univ_three, Fin.sum_univ_two, exampleMinA_p, exampleMinB1_p] at h
  fin_cases t <;> norm_num at h

end MinimizationExample

/-! ### 5. Proposition ``: Convex-Hull Criterion via `H_A` -/

section ConvexHullCriterion

variable {S α Ω : Type*} [Fintype S] [Fintype Ω] [LinearOrder α] [LinearOrder Ω] [WellFoundedLT α]

/-- Explicit convex-combination weight form of Proposition ``: a stochastic
automaton `A` is minimal if and only if no row of `H_A` is a convex combination of the remaining
rows. -/
theorem isMinimal_iff_not_convexComb_other_rows (A : StochasticAutomaton S α Ω) :
    A.IsMinimal ↔
      ∀ s : S, ¬ ∃ w : S → ℝ,
        w s = 0 ∧ (∀ t : S, 0 ≤ w t) ∧ ∑ t : S, w t = 1 ∧
        ∑ t : S, w t • A.hMatrix t = A.hMatrix s := by
  classical
  refine ⟨fun hmin s ⟨w, hws, hw_nn, hw_sum, hcomb⟩ ↦ ?_, fun hno s π hdist ↦ ?_⟩
  · let π : StateDistribution S := ⟨w, hw_nn, hw_sum⟩
    have hvec : ((StateDistribution.single s : StateDistribution S) : S → ℝ) ᵥ* A.hMatrix =
        (π : S → ℝ) ᵥ* A.hMatrix := by
      ext j
      have hj := congrFun hcomb j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      simpa [Matrix.vecMul, dotProduct, π] using hj.symm
    have heq := hmin s π ((A.distEquiv_self_iff_vecMul_hMatrix _ _).2 hvec)
    have hs := congrArg (fun d : StateDistribution S ↦ d s) heq
    simp [π, hws] at hs
  · by_contra hne
    obtain ⟨π', hπ'_s, _, hπ'_eq⟩ :=
      elim_self_weight A s π (apply_self_lt_one_of_ne_single hne) hdist
    have hvec := (A.distEquiv_self_iff_vecMul_hMatrix (StateDistribution.single s) π').1 hπ'_eq
    refine hno s ⟨π', hπ'_s, π'.coe_nonneg, π'.coe_sum_eq_one, ?_⟩
    ext j
    have hj := congrFun hvec j
    simp only [Matrix.vecMul, dotProduct, StateDistribution.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj.symm

/-- Proposition ``: a stochastic automaton `A` is minimal if and only if no row
of `H_A` belongs to the convex hull of the remaining rows. -/
theorem isMinimal_iff_row_notMem_convexHull (A : StochasticAutomaton S α Ω) :
    A.IsMinimal ↔
      ∀ s : S, A.hMatrix s ∉ convexHull ℝ ((fun t : S ↦ A.hMatrix t) '' { t : S | t ≠ s }) := by
  classical
  rw [A.isMinimal_iff_not_convexComb_other_rows]
  refine forall_congr' fun s ↦ not_congr ?_
  have himg : ((fun t : S ↦ A.hMatrix t) '' { t : S | t ≠ s }) =
      Set.range (fun t : { t : S // t ≠ s } ↦ A.hMatrix t.1) := by
    ext v
    simp
  rw [himg, convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq]
  refine ⟨fun ⟨w, hws, hw_nn, hw_sum, hcomb⟩ ↦ ?_, fun ⟨u, c, hc_nn, hc_sum, haff⟩ ↦ ?_⟩
  · have hsum1 : ∑ t : { t : S // t ≠ s }, w t.1 = 1 := by
      have hsumS := Finset.add_sum_erase Finset.univ w (Finset.mem_univ s)
      rw [hws, zero_add, hw_sum] at hsumS
      have hsub : ∑ t : { t : S // t ≠ s }, w t.1 = ∑ t ∈ Finset.univ.erase s, w t := by
        rw [Finset.sum_subtype (Finset.univ.erase s)]
        intro t; simp
      rw [hsub, hsumS]
    refine ⟨Finset.univ, fun t ↦ w t.1, fun t _ ↦ hw_nn t.1, hsum1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
    have hsub : ∑ t : { t : S // t ≠ s }, w t.1 • A.hMatrix t.1 =
        ∑ t ∈ Finset.univ.erase s, w t • A.hMatrix t := by
      rw [Finset.sum_subtype (Finset.univ.erase s)]
      intro t; simp
    rw [hsub]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun t : S ↦ w t • A.hMatrix t) (Finset.mem_univ s)
    rw [hws, zero_smul, zero_add] at hsplit
    exact hsplit.trans hcomb
  · let w : S → ℝ := fun t ↦
      if ht : t ≠ s then if ⟨t, ht⟩ ∈ u then c ⟨t, ht⟩ else 0 else 0
    have hw_s : w s = 0 := by simp [w]
    have hw_nn : ∀ t : S, 0 ≤ w t := fun t ↦ by
      dsimp [w]
      split_ifs with ht hmem
      · exact le_rfl
      · exact hc_nn _ hmem
      · exact le_rfl
    have hsum_subtype_erase : ∀ (g : S → ℝ), g s = 0 →
        ∑ t : S, g t = ∑ t : { t : S // t ≠ s }, g t.1 := fun g hgs ↦ by
      have hsplit := Finset.add_sum_erase Finset.univ g (Finset.mem_univ s)
      rw [hgs, zero_add] at hsplit
      rw [← hsplit, Finset.sum_subtype (Finset.univ.erase s)]
      intro t; simp
    have hw_sum : ∑ t : S, w t = 1 := by
      rw [hsum_subtype_erase w hw_s]
      have hcongr : ∑ t : { t : S // t ≠ s }, w t.1 =
          ∑ t : { t : S // t ≠ s }, if t ∈ u then c t else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by simp [w, t.2]
      rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter, hc_sum]
    refine ⟨w, hw_s, hw_nn, hw_sum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hc_sum] at haff
    rw [← haff]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun t : S ↦ w t • A.hMatrix t) (Finset.mem_univ s)
    rw [hw_s, zero_smul, zero_add] at hsplit
    rw [← hsplit]
    have hsub : ∑ t ∈ Finset.univ.erase s, w t • A.hMatrix t =
        ∑ t : { t : S // t ≠ s }, if t ∈ u then c t • A.hMatrix t.1 else 0 := by
      symm
      rw [Finset.sum_subtype (Finset.univ.erase s) (p := fun t ↦ t ≠ s)]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp [w]
        rw [dite_eq_left t.2]
        split_ifs <;> simp
      · intro t; simp
    rw [hsub, Finset.sum_ite_mem, Finset.univ_inter]

end ConvexHullCriterion

end StochasticAutomaton

end Papers.arxiv_2103_14423
