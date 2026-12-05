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

public import PaperLib.RingTheory.Groebner.WordReduction
public import Mathlib.Data.Fintype.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2103_14423.Reduction

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Hankel/Result Basis Matrix `H_A` and Rank Criteria for Reduction

This module formalizes the second half of Chapter 4 ("Reduction") of Cakir, Saleemi, and
Zimmermann, *On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, lines 1832–2022):

- **ShortLex order on matched input-output word pairs (`MatchedWord`)**: defined via the canonical
  length-lexicographic well-order `FreeMonoid.DegLex (Ω ×ₗ α)`, ordering equal-length pairs
  `(y \mid x)` first by length and then lexicographically, with minimum element `⊥ = (ε \mid ε)`.
- **Greedy result basis matrix (`StochasticAutomaton.hMatrix`)**: the `|S| × d` matrix `H_A`
  whose columns are the result vectors `\eta(y_1 \mid x_1), \dots, \eta(y_d \mid x_d)` selected
  greedily in `DegLex` order for linear independence, forming a basis of `V_A`
  (`StochasticAutomaton.linearIndependent_cols_hMatrix`,
  `StochasticAutomaton.span_cols_hMatrix_eq_fullResultSubspace`,
  `StochasticAutomaton.rank_hMatrix`), together with the worked `4 × 2` computation for
  `exampleRedA` (`exampleRedA_resultDim`, `exampleRedA_rank_hMatrix`, `exampleRedA_hMatrix`).
- **Equivalence via `H_A` (`StochasticAutomaton.distEquiv_self_iff_vecMul_hMatrix`,
  `StochasticAutomaton.stateEquiv_self_iff_hMatrix_row`)**: two state distributions `\pi, \pi'`
  are equivalent if and only if `\pi H_A = \pi' H_A`, and two states are equivalent if and only
  if their rows in `H_A` coincide.
- **Uniqueness up to row permutation (`StochasticAutomaton.hMatrix_perm_of_isReduced_of_sEquiv`)**:
  reduced `S`-equivalent automata have identical `H`-matrices up to a permutation of rows.
- **Matrix characterization of `S`-equivalence
  (`StochasticAutomaton.exists_sEquiv_of_stepMatrix_mul_hMatrix` and
  `StochasticAutomaton.stepMatrix_mul_hMatrix_of_stateEquiv`)**: a family of nonnegative
  matrices `\{P_B(b \mid a)\}` defines a stochastic automaton with `s \in S_A` equivalent to
  `s \in S_B` if and only if `P_A(b \mid a) H_A = P_B(b \mid a) H_A` for all `a, b`.
- **Full-rank sufficiency and strictness (`StochasticAutomaton.isReduced_of_resultDim_eq_card`,
  `StochasticAutomaton.exampleReducedNotFullRank`)**: if `\dim V_A = |S|` then `A` is reduced,
  while the converse fails on a 3-state reduced automaton with `\dim V_A = 2`.

## Main declarations

- `StochasticAutomaton.MatchedWord`, `StochasticAutomaton.greedyBasisSet`,
  `StochasticAutomaton.resultDim`, `StochasticAutomaton.greedyBasisWord`,
  `StochasticAutomaton.hMatrix`, `StochasticAutomaton.hMatrix_col_zero`,
  `StochasticAutomaton.rank_hMatrix`.
- `StochasticAutomaton.exampleRedA_resultDim`, `StochasticAutomaton.exampleRedA_rank_hMatrix`,
  `StochasticAutomaton.exampleRedA_hMatrix`.
- `StochasticAutomaton.distEquiv_self_iff_vecMul_hMatrix`,
  `StochasticAutomaton.stateEquiv_self_iff_hMatrix_row`.
- `StochasticAutomaton.hMatrix_eq_of_stateEquiv`,
  `StochasticAutomaton.hMatrix_perm_of_isReduced_of_sEquiv`.
- `StochasticAutomaton.exists_sEquiv_of_stepMatrix_mul_hMatrix`,
  `StochasticAutomaton.stepMatrix_mul_hMatrix_of_stateEquiv`.
- `StochasticAutomaton.isReduced_of_resultDim_eq_card`,
  `StochasticAutomaton.exampleReducedNotFullRank`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 4, lines 1832–2022):
  - Ordering on `M` (``) and `H_A`: `StochasticAutomaton.MatchedWord`,
    `StochasticAutomaton.hMatrix`.
  - Worked example (lines 1868–1882): `StochasticAutomaton.exampleRedA_resultDim`,
    `StochasticAutomaton.exampleRedA_rank_hMatrix`, `StochasticAutomaton.exampleRedA_hMatrix`.
  - Proposition ``: `StochasticAutomaton.distEquiv_self_iff_vecMul_hMatrix`,
    `StochasticAutomaton.stateEquiv_self_iff_hMatrix_row`.
  - Proposition ``: `StochasticAutomaton.hMatrix_perm_of_isReduced_of_sEquiv`.
  - Theorem ``: `StochasticAutomaton.exists_sEquiv_of_stepMatrix_mul_hMatrix`.
  - Reverse Theorem (line 1963): `StochasticAutomaton.stepMatrix_mul_hMatrix_of_stateEquiv`.
  - Full-rank Corollary (line 1983): `StochasticAutomaton.isReduced_of_resultDim_eq_card`.
  - Converse counterexample (line 1995): `StochasticAutomaton.exampleReducedNotFullRank`,
    `StochasticAutomaton.exampleReducedNotFullRank_isReduced_and_dim`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2103_14423

namespace StochasticAutomaton

section MatchedWords

/-- Matched input-output word pairs `(y \mid x)` ordered by length-lexicographic (`DegLex`) order
on `FreeMonoid (Ω ×ₗ α)`. -/
abbrev MatchedWord (Ω α : Type*) := FreeMonoid.DegLex (Ω ×ₗ α)

/-- Output word `y \in \Omega^*` extracted from a matched word `w`. -/
def matchedOut {Ω α : Type*} (w : MatchedWord Ω α) : List Ω :=
  (FreeMonoid.ofDegLex w).toList.map fun p ↦ (_root_.ofLex p).1

/-- Input word `x \in \alpha^*` extracted from a matched word `w`. -/
def matchedIn {Ω α : Type*} (w : MatchedWord Ω α) : List α :=
  (FreeMonoid.ofDegLex w).toList.map fun p ↦ (_root_.ofLex p).2

@[simp]
theorem matchedOut_length {Ω α : Type*} (w : MatchedWord Ω α) :
    (matchedOut w).length = (FreeMonoid.ofDegLex w).toList.length := by
  simp [matchedOut]

@[simp]
theorem matchedIn_length {Ω α : Type*} (w : MatchedWord Ω α) :
    (matchedIn w).length = (FreeMonoid.ofDegLex w).toList.length := by
  simp [matchedIn]

@[simp]
theorem matchedOut_bot {Ω α : Type*} [LinearOrder Ω] [LinearOrder α] :
    matchedOut (⊥ : MatchedWord Ω α) = [] := by
  change (FreeMonoid.ofDegLex (1 : FreeMonoid.DegLex (Ω ×ₗ α))).toList.map _ = []
  simp

@[simp]
theorem matchedIn_bot {Ω α : Type*} [LinearOrder Ω] [LinearOrder α] :
    matchedIn (⊥ : MatchedWord Ω α) = [] := by
  change (FreeMonoid.ofDegLex (1 : FreeMonoid.DegLex (Ω ×ₗ α))).toList.map _ = []
  simp

/-- Construct a `MatchedWord Ω α` from equal-length output and input words. -/
def matchedMk {Ω α : Type*} (y : List Ω) (x : List α) : MatchedWord Ω α :=
  FreeMonoid.toDegLex (FreeMonoid.ofList (List.zipWith (fun b a ↦ _root_.toLex (b, a)) y x))

theorem matchedMk_def {Ω α : Type*} (y : List Ω) (x : List α) :
    matchedMk y x =
      FreeMonoid.toDegLex (FreeMonoid.ofList (List.zipWith (fun b a ↦ _root_.toLex (b, a)) y x)) :=
  rfl

theorem matchedOut_matchedMk {Ω α : Type*} {y : List Ω} {x : List α} (h : y.length = x.length) :
    matchedOut (matchedMk y x) = y := by
  simp only [matchedMk, matchedOut, FreeMonoid.ofDegLex_toDegLex, FreeMonoid.toList_ofList]
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b y' ih =>
    cases x with
    | nil => simp at h
    | cons a x' =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      congr 1
      exact ih (by simpa using h)

theorem matchedIn_matchedMk {Ω α : Type*} {y : List Ω} {x : List α} (h : y.length = x.length) :
    matchedIn (matchedMk y x) = x := by
  simp only [matchedMk, matchedIn, FreeMonoid.ofDegLex_toDegLex, FreeMonoid.toList_ofList]
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b y' ih =>
    cases x with
    | nil => simp at h
    | cons a x' =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      congr 1
      exact ih (by simpa using h)

end MatchedWords

section ResultDimension

variable {S α Ω : Type*} [Fintype S] [Fintype Ω]

/-- Result vector `\eta(y \mid x)` associated with a matched word `w = (y \mid x)`. -/
noncomputable def pairResultVector (A : StochasticAutomaton S α Ω) (w : MatchedWord Ω α) :
    S → ℝ :=
  A.resultVector (matchedOut w) (matchedIn w)

theorem pairResultVector_def (A : StochasticAutomaton S α Ω) (w : MatchedWord Ω α) :
    A.pairResultVector w = A.resultVector (matchedOut w) (matchedIn w) := rfl

theorem pairResultVector_apply (A : StochasticAutomaton S α Ω) (w : MatchedWord Ω α) (s : S) :
    A.pairResultVector w s = A.resultVector (matchedOut w) (matchedIn w) s := rfl

@[simp]
theorem pairResultVector_bot [LinearOrder Ω] [LinearOrder α] (A : StochasticAutomaton S α Ω) :
    A.pairResultVector ⊥ = fun _ ↦ 1 := by
  simp [pairResultVector]

theorem pairResultVector_mem_fullResultSubspace (A : StochasticAutomaton S α Ω)
    (w : MatchedWord Ω α) :
    A.pairResultVector w ∈ A.fullResultSubspace :=
  A.resultVector_mem_fullResultSubspace (matchedOut w) (matchedIn w)

/-- Dimension `d = \dim V_A` of the subspace spanned by all result vectors of `A`. -/
noncomputable def resultDim (A : StochasticAutomaton S α Ω) : ℕ :=
  Module.finrank ℝ A.fullResultSubspace

theorem resultDim_def (A : StochasticAutomaton S α Ω) :
    A.resultDim = Module.finrank ℝ A.fullResultSubspace := rfl

theorem one_le_resultDim (A : StochasticAutomaton S α Ω) : 1 ≤ A.resultDim :=
  A.one_le_finrank_resultSubspace_zero.trans
    (Submodule.finrank_mono (A.resultSubspace_le_full 0))

theorem resultDim_le_card (A : StochasticAutomaton S α Ω) : A.resultDim ≤ Fintype.card S := by
  simpa [resultDim] using Submodule.finrank_le A.fullResultSubspace

/-- Full-rank sufficiency Corollary (line 1983): if `V_A` has dimension `d = |S|`, then `A` is
reduced. -/
theorem isReduced_of_resultDim_eq_card (A : StochasticAutomaton S α Ω)
    (hdim : A.resultDim = Fintype.card S) : A.IsReduced := by
  classical
  have htop : A.fullResultSubspace = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    simpa [resultDim] using hdim
  intro s₁ s₂ hs
  have hmem : Pi.single s₁ (1 : ℝ) ∈ A.fullResultSubspace := by
    rw [htop]
    exact Submodule.mem_top
  have hagree : ∀ v ∈ A.fullResultSubspace, v s₁ = v s₂ := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨y, x, rfl⟩ := hu
      exact hs y x
    | zero => rfl
    | add u v _ _ ihu ihv => simp [ihu, ihv]
    | smul c u _ ihu => simp [ihu]
  have h1 := hagree (Pi.single s₁ (1 : ℝ)) hmem
  simp only [Pi.single_apply, ↓reduceIte] at h1
  split_ifs at h1 with heq
  · exact heq.symm
  · norm_num at h1

end ResultDimension

section HankelMatrix

variable {S α Ω : Type*} [Fintype S] [Fintype Ω] [LinearOrder α] [LinearOrder Ω]

/-- Greedy ShortLex basis index set: those matched words `w` whose result vector `\eta(w)`
is linearly independent of `\{\eta(u) \mid u < w\}`. -/
def greedyBasisSet (A : StochasticAutomaton S α Ω) : Set (MatchedWord Ω α) :=
  { w : MatchedWord Ω α |
    A.pairResultVector w ∉ Submodule.span ℝ { v : S → ℝ | ∃ u < w, v = A.pairResultVector u } }

@[simp]
theorem mem_greedyBasisSet_iff (A : StochasticAutomaton S α Ω) (w : MatchedWord Ω α) :
    w ∈ A.greedyBasisSet ↔
      A.pairResultVector w ∉ Submodule.span ℝ { v : S → ℝ | ∃ u < w, v = A.pairResultVector u } :=
  Iff.rfl

theorem bot_mem_greedyBasisSet (A : StochasticAutomaton S α Ω) :
    (⊥ : MatchedWord Ω α) ∈ A.greedyBasisSet := by
  rw [greedyBasisSet, Set.mem_ofPred_eq]
  have hempty : { v : S → ℝ | ∃ u < (⊥ : MatchedWord Ω α), v = A.pairResultVector u } = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro u hu _
    exact not_lt_bot hu
  rw [hempty, Submodule.span_empty, Submodule.mem_bot]
  intro hzero
  have h1 : A.pairResultVector (⊥ : MatchedWord Ω α) A.nonempty.some = 0 :=
    congrFun hzero A.nonempty.some
  rw [pairResultVector_bot] at h1
  norm_num at h1

theorem linearIndependent_greedyBasisSet (A : StochasticAutomaton S α Ω) :
    LinearIndependent ℝ (fun w : A.greedyBasisSet ↦ A.pairResultVector w.1) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra! hne
  obtain ⟨w₀, hw₀, hc₀⟩ := hne
  let s' := s.filter fun w ↦ c w ≠ 0
  have hs' : s'.Nonempty := ⟨w₀, Finset.mem_filter.2 ⟨hw₀, hc₀⟩⟩
  let wmax := s'.max' hs'
  have hwmax_mem : wmax ∈ s' := Finset.max'_mem s' hs'
  have hcmax : c wmax ≠ 0 := (Finset.mem_filter.1 hwmax_mem).2
  have hzero : ∑ w ∈ s', c w • A.pairResultVector w.1 = 0 := by
    rw [← hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hcw
    · rfl
    · rw [not_not.1 hcw, zero_smul]
  have hsplit := Finset.add_sum_erase s' (fun w ↦ c w • A.pairResultVector w.1) hwmax_mem
  rw [hzero] at hsplit
  have hvec : A.pairResultVector wmax.1 =
      ∑ w ∈ s'.erase wmax, (-(c w / c wmax)) • A.pairResultVector w.1 := by
    have h1 : c wmax • A.pairResultVector wmax.1 =
        -(∑ w ∈ s'.erase wmax, c w • A.pairResultVector w.1) :=
      eq_neg_of_add_eq_zero_left hsplit
    have h2 : A.pairResultVector wmax.1 =
        (c wmax)⁻¹ • (c wmax • A.pairResultVector wmax.1) := by
      rw [smul_smul, inv_mul_cancel₀ hcmax, one_smul]
    rw [h2, h1, ← Finset.sum_neg_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [smul_neg, smul_smul, ← neg_smul]
    congr 1
    ring
  have hspan : A.pairResultVector wmax.1 ∈
      Submodule.span ℝ { v : S → ℝ | ∃ u < wmax.1, v = A.pairResultVector u } := by
    rw [hvec]
    refine Submodule.sum_mem _ fun w hw ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hlt : w < wmax :=
      lt_of_le_of_ne (Finset.le_max' s' w (Finset.erase_subset _ _ hw))
        (Finset.ne_of_mem_erase hw)
    exact ⟨w.1, hlt, rfl⟩
  exact wmax.2 hspan

variable [WellFoundedLT α]

theorem span_greedyBasisSet_eq_fullResultSubspace (A : StochasticAutomaton S α Ω) :
    Submodule.span ℝ (Set.range fun w : A.greedyBasisSet ↦ A.pairResultVector w.1) =
      A.fullResultSubspace := by
  let _ : WellFoundedLT Ω := Finite.to_wellFoundedLT
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro v ⟨⟨w, _⟩, rfl⟩
    exact A.pairResultVector_mem_fullResultSubspace w
  · have hpair : ∀ w : MatchedWord Ω α,
        A.pairResultVector w ∈
          Submodule.span ℝ (Set.range fun u : A.greedyBasisSet ↦ A.pairResultVector u.1) := by
      intro w
      induction w using WellFoundedLT.induction with
      | ind w ih =>
        by_cases hw : w ∈ A.greedyBasisSet
        · exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
        · simp only [greedyBasisSet, Set.mem_ofPred_eq, not_not] at hw
          have hsub : Submodule.span ℝ { v : S → ℝ | ∃ u < w, v = A.pairResultVector u } ≤
              Submodule.span ℝ (Set.range fun u : A.greedyBasisSet ↦ A.pairResultVector u.1) := by
            rw [Submodule.span_le]
            rintro v ⟨u, hu, rfl⟩
            exact ih u hu
          exact hsub hw
    rintro v ⟨y, x, rfl⟩
    by_cases hlen : y.length = x.length
    · have heq : A.resultVector y x = A.pairResultVector (matchedMk y x) := by
        simp [pairResultVector, matchedOut_matchedMk hlen, matchedIn_matchedMk hlen]
      rw [heq]
      exact hpair (matchedMk y x)
    · rw [A.resultVector_of_length_ne (Ne.symm hlen)]
      exact Submodule.zero_mem _

noncomputable instance instFintypeGreedyBasisSet (A : StochasticAutomaton S α Ω) :
    Fintype A.greedyBasisSet := by
  have : Finite A.greedyBasisSet := A.linearIndependent_greedyBasisSet.finite
  exact Fintype.ofFinite _

/-- Canonical basis of `A.fullResultSubspace` indexed by `A.greedyBasisSet`. -/
noncomputable def greedyResultBasis (A : StochasticAutomaton S α Ω) :
    Module.Basis A.greedyBasisSet ℝ A.fullResultSubspace :=
  Module.Basis.mk
    (v := fun w : A.greedyBasisSet ↦
      ⟨A.pairResultVector w.1, A.pairResultVector_mem_fullResultSubspace w.1⟩)
    (by
      have h := A.linearIndependent_greedyBasisSet
      exact h.of_comp (f := A.fullResultSubspace.subtype))
    (by
      rw [← Submodule.map_le_map_iff_of_injective A.fullResultSubspace.injective_subtype]
      simp only [Submodule.map_top, Submodule.range_subtype, Submodule.map_span,
        ← Set.range_comp]
      exact A.span_greedyBasisSet_eq_fullResultSubspace.ge)

theorem card_greedyBasisSet_eq_resultDim (A : StochasticAutomaton S α Ω) :
    Fintype.card A.greedyBasisSet = A.resultDim :=
  (Module.finrank_eq_card_basis A.greedyResultBasis).symm

/-- Order-preserving enumeration `Fin d ≃o A.greedyBasisSet` of the greedy basis words in
ShortLex order. -/
noncomputable def greedyBasisWord (A : StochasticAutomaton S α Ω) :
    Fin A.resultDim ≃o A.greedyBasisSet :=
  monoEquivOfFin A.greedyBasisSet A.card_greedyBasisSet_eq_resultDim

@[simp]
theorem greedyBasisWord_zero_val (A : StochasticAutomaton S α Ω) :
    (A.greedyBasisWord (Fin.mk 0 A.one_le_resultDim)).1 = ⊥ := by
  let _ : NeZero A.resultDim := ⟨Nat.ne_of_gt A.one_le_resultDim⟩
  let _ : OrderBot (Fin A.resultDim) :=
    { bot := Fin.mk 0 A.one_le_resultDim
      bot_le := fun i ↦ Fin.zero_le i }
  let _ : OrderBot A.greedyBasisSet :=
    { bot := ⟨⊥, A.bot_mem_greedyBasisSet⟩
      bot_le := fun w ↦ bot_le (a := w.1) }
  exact congrArg Subtype.val (OrderIso.map_bot A.greedyBasisWord)

/-- Basis matrix `H_A` of size `|S| × d`, whose `j`-th column is the `j`-th greedy ShortLex basis
result vector `\eta(y_j \mid x_j)`. -/
noncomputable def hMatrix (A : StochasticAutomaton S α Ω) : Matrix S (Fin A.resultDim) ℝ :=
  Matrix.of fun s j ↦ A.pairResultVector (A.greedyBasisWord j).1 s

@[simp]
theorem hMatrix_apply (A : StochasticAutomaton S α Ω) (s : S) (j : Fin A.resultDim) :
    A.hMatrix s j = A.pairResultVector (A.greedyBasisWord j).1 s := rfl

theorem hMatrix_col_zero (A : StochasticAutomaton S α Ω) (s : S) :
    A.hMatrix s (Fin.mk 0 A.one_le_resultDim) = 1 := by
  simp

theorem linearIndependent_cols_hMatrix (A : StochasticAutomaton S α Ω) :
    LinearIndependent ℝ (Matrix.col A.hMatrix) := by
  have hcol : Matrix.col A.hMatrix =
      (fun w : A.greedyBasisSet ↦ A.pairResultVector w.1) ∘ A.greedyBasisWord := by
    ext j s
    rfl
  rw [hcol]
  exact A.linearIndependent_greedyBasisSet.comp A.greedyBasisWord A.greedyBasisWord.injective

theorem span_cols_hMatrix_eq_fullResultSubspace (A : StochasticAutomaton S α Ω) :
    Submodule.span ℝ (Set.range (Matrix.col A.hMatrix)) = A.fullResultSubspace := by
  have hrange : Set.range (Matrix.col A.hMatrix) =
      Set.range (fun w : A.greedyBasisSet ↦ A.pairResultVector w.1) := by
    ext v
    simp only [Set.mem_range, Subtype.exists]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨(A.greedyBasisWord j).1, (A.greedyBasisWord j).2, hj⟩,
      fun ⟨w, hw, hv⟩ ↦ ⟨A.greedyBasisWord.symm ⟨w, hw⟩, ?_⟩⟩
    ext s
    change A.pairResultVector (A.greedyBasisWord (A.greedyBasisWord.symm ⟨w, hw⟩)).1 s = v s
    rw [A.greedyBasisWord.apply_symm_apply]
    exact congrFun hv s
  rw [hrange, A.span_greedyBasisSet_eq_fullResultSubspace]

theorem rank_hMatrix (A : StochasticAutomaton S α Ω) : Matrix.rank A.hMatrix = A.resultDim := by
  rw [Matrix.rank_eq_finrank_span_cols, A.span_cols_hMatrix_eq_fullResultSubspace, resultDim]

/-- Proposition `` (part 1): two state distributions `\pi_1` and `\pi_2` of `A`
are equivalent if and only if `\pi_1 H_A = \pi_2 H_A`. -/
theorem distEquiv_self_iff_vecMul_hMatrix (A : StochasticAutomaton S α Ω)
    (π₁ π₂ : StateDistribution S) :
    A.DistEquiv A π₁ π₂ ↔ (π₁ : S → ℝ) ᵥ* A.hMatrix = (π₂ : S → ℝ) ᵥ* A.hMatrix := by
  refine ⟨fun h ↦ ?_, fun h y x ↦ ?_⟩
  · ext j
    simp only [Matrix.vecMul, dotProduct, hMatrix_apply]
    exact h (matchedOut (A.greedyBasisWord j).1) (matchedIn (A.greedyBasisWord j).1)
  · let φ : (S → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ ∑ s : S, (π₁ s - π₂ s) * v s
        map_add' := fun u v ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring }
    have hker : A.fullResultSubspace ≤ LinearMap.ker φ := by
      rw [← A.span_cols_hMatrix_eq_fullResultSubspace, Submodule.span_le]
      rintro v ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hj := congrFun h j
      simp only [Matrix.vecMul, dotProduct, hMatrix_apply] at hj
      change ∑ s : S, (π₁ s - π₂ s) * A.hMatrix s j = 0
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hj
    have hmem := hker (A.resultVector_mem_fullResultSubspace y x)
    rw [LinearMap.mem_ker] at hmem
    change ∑ s : S, (π₁ s - π₂ s) * A.resultVector y x s = 0 at hmem
    simp_rw [sub_mul, Finset.sum_sub_distrib] at hmem
    exact sub_eq_zero.1 hmem

/-- Proposition `` (part 2): two states `s_1` and `s_2` of `A` are equivalent if
and only if the `s_1`-th and `s_2`-th rows of `H_A` coincide. -/
theorem stateEquiv_self_iff_hMatrix_row (A : StochasticAutomaton S α Ω) (s₁ s₂ : S) :
    A.StateEquiv A s₁ s₂ ↔ A.hMatrix s₁ = A.hMatrix s₂ := by
  classical
  rw [stateEquiv_iff_distEquiv_single, A.distEquiv_self_iff_vecMul_hMatrix]
  have hrow : ∀ s : S, ((StateDistribution.single s : StateDistribution S) : S → ℝ) ᵥ* A.hMatrix =
      A.hMatrix s := by
    intro s
    ext j
    simp [Matrix.vecMul, dotProduct]
  rw [hrow s₁, hrow s₂]

section CompareAutomata

variable {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]

/-- If `e : S₁ ≃ S₂` witnesses state equivalence between `A` and `B`, then `H_A` and `H_B` have
the same column count and agree up to row reindexing by `e`. -/
theorem hMatrix_eq_of_stateEquiv (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (e : S₁ ≃ S₂)
    (he : ∀ s : S₁, A.StateEquiv B s (e s)) :
    ∃ hdim : A.resultDim = B.resultDim,
      ∀ (s : S₁) (j : Fin A.resultDim), A.hMatrix s j = B.hMatrix (e s) (Fin.cast hdim j) := by
  have hpair : ∀ w : MatchedWord Ω α, ∀ s : S₁,
      A.pairResultVector w s = B.pairResultVector w (e s) :=
    fun w s ↦ he s (matchedOut w) (matchedIn w)
  let L : (S₂ → ℝ) ≃ₗ[ℝ] (S₁ → ℝ) :=
    { toFun := fun v s ↦ v (e s)
      invFun := fun u t ↦ u (e.symm t)
      left_inv := fun v ↦ by ext t; simp
      right_inv := fun u ↦ by ext s; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hset : A.greedyBasisSet = B.greedyBasisSet := by
    ext w
    simp only [greedyBasisSet, Set.mem_ofPred_eq]
    have himg : { v : S₁ → ℝ | ∃ u < w, v = A.pairResultVector u } =
        (L : (S₂ → ℝ) →ₗ[ℝ] (S₁ → ℝ)) '' { v : S₂ → ℝ | ∃ u < w, v = B.pairResultVector u } := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨u, hu, hv⟩ ↦ ⟨B.pairResultVector u, ⟨u, hu, rfl⟩, ?_⟩,
        fun ⟨v', ⟨u, hu, hv'⟩, hv⟩ ↦ ⟨u, hu, ?_⟩⟩
      · ext s
        rw [hv, hpair u s]
        rfl
      · ext s
        rw [← hv, hv', hpair u s]
        rfl
    have hmap₁ : Submodule.map (L : (S₂ → ℝ) →ₗ[ℝ] (S₁ → ℝ))
        (Submodule.span ℝ { v : S₂ → ℝ | ∃ u < w, v = B.pairResultVector u }) =
        Submodule.span ℝ { v : S₁ → ℝ | ∃ u < w, v = A.pairResultVector u } := by
      rw [Submodule.map_span, ← himg]
    have hmap₂ : Submodule.map (L.symm : (S₁ → ℝ) →ₗ[ℝ] (S₂ → ℝ))
        (Submodule.span ℝ { v : S₁ → ℝ | ∃ u < w, v = A.pairResultVector u }) =
        Submodule.span ℝ { v : S₂ → ℝ | ∃ u < w, v = B.pairResultVector u } := by
      rw [← hmap₁, ← Submodule.map_comp]
      have hcomp : (L.symm : (S₁ → ℝ) →ₗ[ℝ] (S₂ → ℝ)).comp
          (L : (S₂ → ℝ) →ₗ[ℝ] (S₁ → ℝ)) = LinearMap.id := by
        ext v s
        simp
      rw [hcomp, Submodule.map_id]
    refine ⟨fun hA hB ↦ hA ?_, fun hB hA ↦ hB ?_⟩
    · have hm := Submodule.mem_map_of_mem (f := (L : (S₂ → ℝ) →ₗ[ℝ] (S₁ → ℝ))) hB
      rw [hmap₁] at hm
      have hL : (L : (S₂ → ℝ) →ₗ[ℝ] (S₁ → ℝ)) (B.pairResultVector w) = A.pairResultVector w := by
        ext s
        simp [L, hpair]
      rwa [hL] at hm
    · have hm := Submodule.mem_map_of_mem (f := (L.symm : (S₁ → ℝ) →ₗ[ℝ] (S₂ → ℝ))) hA
      rw [hmap₂] at hm
      have hLsymm : (L.symm : (S₁ → ℝ) →ₗ[ℝ] (S₂ → ℝ)) (A.pairResultVector w) =
          B.pairResultVector w := by
        ext s
        simp [L, hpair]
      rwa [hLsymm] at hm
  have hcard : Fintype.card A.greedyBasisSet = Fintype.card B.greedyBasisSet := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w, hset ▸ hw⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w, hset.symm ▸ hw⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hdim : A.resultDim = B.resultDim := by
    rw [← A.card_greedyBasisSet_eq_resultDim, ← B.card_greedyBasisSet_eq_resultDim, hcard]
  refine ⟨hdim, fun s j ↦ ?_⟩
  let f : A.greedyBasisSet ≃o B.greedyBasisSet :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, hset ▸ hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, hset.symm ▸ hw⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have heq : A.greedyBasisWord.trans f = (Fin.castOrderIso hdim).trans B.greedyBasisWord :=
    Subsingleton.elim _ _
  have hval : (B.greedyBasisWord (Fin.cast hdim j)).1 = (A.greedyBasisWord j).1 := by
    have hj := congrArg (fun iso : Fin A.resultDim ≃o B.greedyBasisSet ↦ (iso j).1) heq
    simpa [f] using hj.symm
  simp only [hMatrix_apply, hval, hpair]

/-- Proposition ``: if `A` and `B` are reduced and `S`-equivalent stochastic
automata, then `H_A = H_B` up to a permutation of matrix rows. -/
theorem hMatrix_perm_of_isReduced_of_sEquiv
    (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (hA : A.IsReduced) (hB : B.IsReduced) (hAB : A.SEquiv B) :
    ∃ (e : S₁ ≃ S₂) (hdim : A.resultDim = B.resultDim),
      ∀ (s : S₁) (j : Fin A.resultDim), A.hMatrix s j = B.hMatrix (e s) (Fin.cast hdim j) := by
  let e := equivOfIsReducedOfSEquiv A B hA hB hAB
  obtain ⟨hdim, hmat⟩ := hMatrix_eq_of_stateEquiv A B e
    (equivOfIsReducedOfSEquiv_stateEquiv A B hA hB hAB)
  exact ⟨e, hdim, hmat⟩

end CompareAutomata

/-- Theorem ``: if `\{P_B(b \mid a)\}` is a collection of nonnegative `S × S`
matrices satisfying `P_A(b \mid a) H_A = P_B(b \mid a) H_A` for all `a, b`, then `\{P_B(b \mid a)\}`
defines a stochastic automaton `B` on `S` such that each state `s \in S` in `A` is equivalent to
`s \in S` in `B`; in particular `A \equiv_S B`. -/
theorem exists_sEquiv_of_stepMatrix_mul_hMatrix (A : StochasticAutomaton S α Ω)
    (P_B : Ω → α → Matrix S S ℝ) (hNonneg : ∀ b a s s', 0 ≤ P_B b a s s')
    (hEq : ∀ a b, A.stepMatrix b a * A.hMatrix = P_B b a * A.hMatrix) :
    ∃ B : StochasticAutomaton S α Ω,
      (∀ b a, B.stepMatrix b a = P_B b a) ∧
      (∀ s : S, A.StateEquiv B s s) ∧ A.SEquiv B := by
  have hRowSum : ∀ a b s, ∑ s' : S, P_B b a s s' = ∑ s' : S, A.p b s' a s := by
    intro a b s
    have h0 := congrFun (congrFun (hEq a b) s) (Fin.mk 0 A.one_le_resultDim)
    simp only [Matrix.mul_apply, hMatrix_col_zero, mul_one, stepMatrix_apply] at h0
    exact h0.symm
  let B : StochasticAutomaton S α Ω :=
    { nonempty := A.nonempty
      p := fun b s' a s ↦ P_B b a s s'
      nonneg := fun b s' a s ↦ hNonneg b a s s'
      sum_prob := fun a s ↦ by
        simp_rw [hRowSum a _ s]
        exact A.sum_prob a s }
  have hBstep : ∀ b a, B.stepMatrix b a = P_B b a := fun b a ↦ rfl
  have hMulVec : ∀ (a : α) (b : Ω) (y : List Ω) (x : List α), y.length = x.length →
      (A.stepMatrix b a) *ᵥ A.resultVector y x = (B.stepMatrix b a) *ᵥ A.resultVector y x := by
    intro a b y x hlen
    have hmem : A.resultVector y x ∈ Submodule.span ℝ (Set.range (Matrix.col A.hMatrix)) := by
      rw [A.span_cols_hMatrix_eq_fullResultSubspace]
      exact A.resultVector_mem_fullResultSubspace y x
    let T₁ : (S → ℝ) →ₗ[ℝ] (S → ℝ) := Matrix.mulVecLin (A.stepMatrix b a)
    let T₂ : (S → ℝ) →ₗ[ℝ] (S → ℝ) := Matrix.mulVecLin (B.stepMatrix b a)
    have hEqOn : Set.EqOn T₁ T₂ (Submodule.span ℝ (Set.range (Matrix.col A.hMatrix))) := by
      refine LinearMap.eqOn_span' ?_
      rintro v ⟨j, rfl⟩
      ext s
      have hs := congrFun (congrFun (hEq a b) s) j
      simpa [T₁, T₂, hBstep b a, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hs
    exact hEqOn hmem
  have hRes : ∀ (y : List Ω) (x : List α), A.resultVector y x = B.resultVector y x := by
    intro y
    induction y with
    | nil =>
      intro x
      cases x <;> simp
    | cons b y' ih =>
      intro x
      cases x with
      | nil => simp
      | cons a x' =>
        by_cases hlen : y'.length = x'.length
        · rw [A.resultVector_cons_cons, hMulVec a b y' x' hlen, ih x', ← B.resultVector_cons_cons]
        · have hlen' : x'.length ≠ y'.length := fun h ↦ hlen h.symm
          have hlen'' : (a :: x').length ≠ (b :: y').length := by simp [hlen']
          rw [A.resultVector_of_length_ne hlen'', B.resultVector_of_length_ne hlen'']
  have hState : ∀ s : S, A.StateEquiv B s s := fun s y x ↦ congrFun (hRes y x) s
  refine ⟨B, hBstep, hState, ?_⟩
  rw [sEquiv_iff]
  exact ⟨fun s ↦ ⟨s, hState s⟩, fun s ↦ ⟨s, hState s⟩⟩

/-- Converse of Theorem `` (line 1963): if `A` and `B` have the same state set `S`
and each state `s \in S` in `A` is equivalent to `s \in S` in `B`, then
`P_A(b \mid a) H_A = P_B(b \mid a) H_A` for all `a \in \alpha` and `b \in \Omega`. -/
theorem stepMatrix_mul_hMatrix_of_stateEquiv (A B : StochasticAutomaton S α Ω)
    (hState : ∀ s : S, A.StateEquiv B s s) (a : α) (b : Ω) :
    A.stepMatrix b a * A.hMatrix = B.stepMatrix b a * A.hMatrix := by
  have hRes : ∀ (y : List Ω) (x : List α), A.resultVector y x = B.resultVector y x := by
    intro y x
    ext s
    exact hState s y x
  ext s j
  let w := (A.greedyBasisWord j).1
  have h1 : (A.stepMatrix b a * A.hMatrix) s j =
      ((A.stepMatrix b a) *ᵥ A.resultVector (matchedOut w) (matchedIn w)) s := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, pairResultVector]
  have h2 : (B.stepMatrix b a * A.hMatrix) s j =
      ((B.stepMatrix b a) *ᵥ B.resultVector (matchedOut w) (matchedIn w)) s := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, pairResultVector,
      ← hRes (matchedOut w) (matchedIn w)]
  rw [h1, h2, ← A.resultVector_cons_cons, ← B.resultVector_cons_cons, hRes]

/-- Matrix-rank form of the full-rank sufficiency Corollary (line 1983): if
`\mathrm{rank}(H_A) = |S|`, then `A` is reduced. -/
theorem isReduced_of_rank_hMatrix (A : StochasticAutomaton S α Ω)
    (hrank : Matrix.rank A.hMatrix = Fintype.card S) : A.IsReduced :=
  A.isReduced_of_resultDim_eq_card (A.rank_hMatrix.symm.trans hrank)

/-- Three-state reduced stochastic automaton (`\alpha = Unit`, `\Omega = Bool`) whose basis matrix
`H_A` has rank `2 < 3`, showing the converse of the full-rank corollary does not hold. -/
noncomputable def exampleReducedNotFullRank : StochasticAutomaton (Fin 3) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 0 => 1
    | false, 2, 0 => 1 / 2
    | true, 1, 1 => 1
    | true, 2, 1 => 1 / 2
    | _, _, _ => 0
  nonneg b s' _ s := by
    cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by
    fin_cases s <;> simp [Fin.sum_univ_three]; norm_num

@[simp]
theorem exampleReducedNotFullRank_p (b : Bool) (s' : Fin 3) (a : Unit) (s : Fin 3) :
    exampleReducedNotFullRank.p b s' a s =
      match b, s, s' with
      | false, 0, 0 => 1
      | false, 2, 0 => 1 / 2
      | true, 1, 1 => 1
      | true, 2, 1 => 1 / 2
      | _, _, _ => 0 := rfl

private theorem exampleReducedNotFullRank_resultVector_mem_span (y : List Bool) (x : List Unit) :
    exampleReducedNotFullRank.resultVector y x ∈
      Submodule.span ℝ ({(fun _ : Fin 3 ↦ (1 : ℝ)), ![1, 0, 1 / 2]} : Set (Fin 3 → ℝ)) := by
  let V : Submodule ℝ (Fin 3 → ℝ) :=
    Submodule.span ℝ ({(fun _ : Fin 3 ↦ (1 : ℝ)), ![1, 0, 1 / 2]} : Set (Fin 3 → ℝ))
  have h1 : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ V := Submodule.subset_span (by simp)
  have h2 : (![1, 0, 1 / 2] : Fin 3 → ℝ) ∈ V := Submodule.subset_span (by simp)
  have h3 : (![0, 1, 1 / 2] : Fin 3 → ℝ) ∈ V := by
    have heq : (![0, 1, 1 / 2] : Fin 3 → ℝ) =
        (fun _ : Fin 3 ↦ (1 : ℝ)) - ![1, 0, 1 / 2] := by
      ext s
      fin_cases s <;> simp; norm_num
    rw [heq]
    exact V.sub_mem h1 h2
  induction y generalizing x with
  | nil =>
    cases x with
    | nil =>
      rw [resultVector_nil_nil]
      exact h1
    | cons _ _ =>
      rw [resultVector_nil_cons]
      exact V.zero_mem
  | cons b y' ih =>
    cases x with
    | nil =>
      rw [resultVector_cons_nil]
      exact V.zero_mem
    | cons a x' =>
      have ih' := ih x'
      cases b
      · have heq : exampleReducedNotFullRank.resultVector (false :: y') (a :: x') =
            (exampleReducedNotFullRank.resultVector y' x' 0) • (![1, 0, 1 / 2] : Fin 3 → ℝ) := by
          ext s
          rw [resultVector_cons_cons_apply]
          fin_cases s <;> simp [Fin.sum_univ_three]; ring
        rw [heq]
        exact V.smul_mem _ h2
      · have heq : exampleReducedNotFullRank.resultVector (true :: y') (a :: x') =
            (exampleReducedNotFullRank.resultVector y' x' 1) • (![0, 1, 1 / 2] : Fin 3 → ℝ) := by
          ext s
          rw [resultVector_cons_cons_apply]
          fin_cases s <;> simp [Fin.sum_univ_three]; ring
        rw [heq]
        exact V.smul_mem _ h3

/-- Counterexample (line 1995): `exampleReducedNotFullRank` is reduced, yet
`\dim V_A = 2 < 3 = |S|`. -/
theorem exampleReducedNotFullRank_isReduced_and_dim :
    exampleReducedNotFullRank.IsReduced ∧
      exampleReducedNotFullRank.resultDim = 2 ∧
      exampleReducedNotFullRank.resultDim < Fintype.card (Fin 3) := by
  have hRed : exampleReducedNotFullRank.IsReduced := by
    intro s₁ s₂ hs
    fin_cases s₁ <;> fin_cases s₂ <;>
      first
      | rfl
      | ( have h := hs [false] [()]
          simp only [resultVector_cons_cons_apply, resultVector_nil_nil, mul_one,
            Fin.sum_univ_three, exampleReducedNotFullRank_p] at h
          norm_num at h )
  let v₁ : Fin 3 → ℝ := fun _ ↦ 1
  let v₂ : Fin 3 → ℝ := ![1, 0, 1 / 2]
  have hspan : exampleReducedNotFullRank.fullResultSubspace =
      Submodule.span ℝ ({v₁, v₂} : Set (Fin 3 → ℝ)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro v ⟨y, x, rfl⟩
      exact exampleReducedNotFullRank_resultVector_mem_span y x
    · rintro v (rfl | rfl)
      · have hv1 : v₁ = exampleReducedNotFullRank.resultVector [] [] :=
          (exampleReducedNotFullRank.resultVector_nil_nil).symm
        rw [hv1]
        exact exampleReducedNotFullRank.resultVector_mem_fullResultSubspace [] []
      · have hv2 : v₂ = exampleReducedNotFullRank.resultVector [false] [()] := by
          ext s
          fin_cases s <;> simp [v₂, resultVector_apply, Fin.sum_univ_three]
        rw [hv2]
        exact exampleReducedNotFullRank.resultVector_mem_fullResultSubspace [false] [()]
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 + g 1 = 0 := by
      simpa [v₁, v₂, Fin.sum_univ_two] using congrFun hg 0
    have h1 : g 0 = 0 := by
      simpa [v₁, v₂, Fin.sum_univ_two] using congrFun hg 1
    have h01 : g 0 = 0 ∧ g 1 = 0 := ⟨h1, by linarith⟩
    intro i
    fin_cases i
    · exact h01.1
    · exact h01.2
  have hdim : exampleReducedNotFullRank.resultDim = 2 := by
    rw [resultDim, hspan]
    have hrange : ({v₁, v₂} : Set (Fin 3 → ℝ)) = Set.range ![v₁, v₂] := by
      ext v
      simp [or_comm]
    rw [hrange]
    simpa using finrank_span_eq_card hli
  refine ⟨hRed, hdim, ?_⟩
  simp [hdim]

private theorem exampleRedA_resultVector_mem_span (y : List Bool) (x : List Unit) :
    exampleRedA.resultVector y x ∈
      Submodule.span ℝ ({(fun _ : Fin 4 ↦ (1 : ℝ)), ![1 / 3, 2 / 3, 1 / 2, 1 / 2]} :
        Set (Fin 4 → ℝ)) ∧
      exampleRedA.resultVector y x 0 + exampleRedA.resultVector y x 1 =
        2 * exampleRedA.resultVector y x 3 ∧
      exampleRedA.resultVector y x 2 = exampleRedA.resultVector y x 3 := by
  let V : Submodule ℝ (Fin 4 → ℝ) :=
    Submodule.span ℝ ({(fun _ : Fin 4 ↦ (1 : ℝ)), ![1 / 3, 2 / 3, 1 / 2, 1 / 2]} :
      Set (Fin 4 → ℝ))
  have h1 : (fun _ : Fin 4 ↦ (1 : ℝ)) ∈ V := Submodule.subset_span (by simp)
  have h2 : (![1 / 3, 2 / 3, 1 / 2, 1 / 2] : Fin 4 → ℝ) ∈ V := Submodule.subset_span (by simp)
  have h3 : (![2 / 3, 1 / 3, 1 / 2, 1 / 2] : Fin 4 → ℝ) ∈ V := by
    have heq : (![2 / 3, 1 / 3, 1 / 2, 1 / 2] : Fin 4 → ℝ) =
        (fun _ : Fin 4 ↦ (1 : ℝ)) - ![1 / 3, 2 / 3, 1 / 2, 1 / 2] := by
      ext s
      fin_cases s <;> simp <;> norm_num
    rw [heq]
    exact V.sub_mem h1 h2
  induction y generalizing x with
  | nil =>
    cases x with
    | nil =>
      refine ⟨?_, by simp; norm_num, by simp⟩
      rw [resultVector_nil_nil]
      exact h1
    | cons _ _ =>
      refine ⟨?_, by simp, by simp⟩
      rw [resultVector_nil_cons]
      exact V.zero_mem
  | cons b y' ih =>
    cases x with
    | nil =>
      refine ⟨?_, by simp, by simp⟩
      rw [resultVector_cons_nil]
      exact V.zero_mem
    | cons a x' =>
      obtain ⟨_, h01, h23⟩ := ih x'
      cases b
      · have heq : exampleRedA.resultVector (false :: y') (a :: x') =
            (exampleRedA.resultVector y' x' 3) •
              (![1 / 3, 2 / 3, 1 / 2, 1 / 2] : Fin 4 → ℝ) := by
          ext s
          rw [resultVector_cons_cons_apply]
          fin_cases s <;> simp [Fin.sum_univ_four] <;> linarith
        refine ⟨heq ▸ V.smul_mem _ h2, ?_, ?_⟩
        · simp [heq]; ring
        · simp [heq]
      · have heq : exampleRedA.resultVector (true :: y') (a :: x') =
            (exampleRedA.resultVector y' x' 3) •
              (![2 / 3, 1 / 3, 1 / 2, 1 / 2] : Fin 4 → ℝ) := by
          ext s
          rw [resultVector_cons_cons_apply]
          fin_cases s <;> simp [Fin.sum_univ_four] <;> linarith
        refine ⟨heq ▸ V.smul_mem _ h3, ?_, ?_⟩
        · simp [heq]; ring
        · simp [heq]

/-- Worked Example (Chapter 4, lines 1868–1882): the result subspace `V_{exampleRedA}` has
dimension `2`. -/
theorem exampleRedA_resultDim : exampleRedA.resultDim = 2 := by
  let v₁ : Fin 4 → ℝ := fun _ ↦ 1
  let v₂ : Fin 4 → ℝ := ![1 / 3, 2 / 3, 1 / 2, 1 / 2]
  have hv2 : v₂ = exampleRedA.resultVector [false] [()] := by
    ext s
    fin_cases s <;> simp [v₂, resultVector_apply, Fin.sum_univ_four] <;> norm_num
  have hspan : exampleRedA.fullResultSubspace =
      Submodule.span ℝ ({v₁, v₂} : Set (Fin 4 → ℝ)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro v ⟨y, x, rfl⟩
      exact (exampleRedA_resultVector_mem_span y x).1
    · rintro v (rfl | rfl)
      · rw [show v₁ = exampleRedA.resultVector [] [] from exampleRedA.resultVector_nil_nil.symm]
        exact exampleRedA.resultVector_mem_fullResultSubspace [] []
      · rw [hv2]
        exact exampleRedA.resultVector_mem_fullResultSubspace [false] [()]
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 + g 1 * (1 / 3) = 0 := by
      simpa [v₁, v₂, Fin.sum_univ_two] using congrFun hg 0
    have h1 : g 0 + g 1 * (2 / 3) = 0 := by
      simpa [v₁, v₂, Fin.sum_univ_two] using congrFun hg 1
    have h01 : g 0 = 0 ∧ g 1 = 0 := ⟨by linarith, by linarith⟩
    intro i
    fin_cases i
    · exact h01.1
    · exact h01.2
  rw [resultDim, hspan]
  have hrange : ({v₁, v₂} : Set (Fin 4 → ℝ)) = Set.range ![v₁, v₂] := by
    ext v
    simp [or_comm]
  rw [hrange]
  simpa using finrank_span_eq_card hli

/-- Worked Example (Chapter 4, lines 1868–1882): `\mathrm{rank}(H_{exampleRedA}) = 2`. -/
theorem exampleRedA_rank_hMatrix : Matrix.rank exampleRedA.hMatrix = 2 := by
  rw [exampleRedA.rank_hMatrix, exampleRedA_resultDim]

/-- Worked Example (Chapter 4, lines 1868–1882): explicit `4 × 2` entries of
`H_{exampleRedA} = (\eta(\epsilon \mid \epsilon), \eta(b \mid a))`. -/
theorem exampleRedA_hMatrix :
    ∀ s : Fin 4,
      exampleRedA.hMatrix s (Fin.cast exampleRedA_resultDim.symm 0) = 1 ∧
      exampleRedA.hMatrix s (Fin.cast exampleRedA_resultDim.symm 1) =
        ![1 / 3, 2 / 3, 1 / 2, 1 / 2] s := by
  let w₁ : MatchedWord Bool Unit := matchedMk [false] [()]
  have hw₁_vec : exampleRedA.pairResultVector w₁ = ![1 / 3, 2 / 3, 1 / 2, 1 / 2] := by
    ext s
    have hout : matchedOut w₁ = [false] := matchedOut_matchedMk rfl
    have hin : matchedIn w₁ = [()] := matchedIn_matchedMk rfl
    rw [pairResultVector, hout, hin]
    fin_cases s <;> simp [resultVector_apply, Fin.sum_univ_four] <;> norm_num
  have hlt_w₁ : ∀ u : MatchedWord Bool Unit, u < w₁ → u = ⊥ := by
    intro u hu
    rw [FreeMonoid.DegLex.lt_iff] at hu
    have hw₁_list : (FreeMonoid.ofDegLex w₁).toList = [_root_.toLex (false, ())] := by
      simp [w₁, matchedMk]
    rw [hw₁_list] at hu
    rcases hu with hlen | ⟨hlen, hlex⟩
    · simp only [List.length_singleton, Nat.lt_one_iff, List.length_eq_zero_iff] at hlen
      have hbot : (FreeMonoid.ofDegLex (⊥ : MatchedWord Bool Unit)).toList = [] := by
        change (FreeMonoid.ofDegLex (1 : FreeMonoid.DegLex (Bool ×ₗ Unit))).toList = []
        simp
      exact FreeMonoid.ofDegLex.injective (FreeMonoid.ext (hlen.trans hbot.symm))
    · rcases List.length_eq_one_iff.1 hlen with ⟨p, hp⟩
      rw [hp] at hlex
      cases hlex with
      | rel hlt =>
        have hfp : p = _root_.toLex (false, ()) := by
          rcases p with ⟨b, a⟩
          cases b <;> cases a
          · rfl
          · exfalso
            exact not_lt_of_ge (show _root_.toLex (false, ()) ≤ _root_.toLex (true, ()) by
              exact Prod.Lex.toLex_le_toLex.2 (Or.inl (by decide))) hlt
        exact (lt_irrefl _ (hfp ▸ hlt)).elim
      | cons hnil => cases hnil
  have hw₁_mem : w₁ ∈ exampleRedA.greedyBasisSet := by
    rw [greedyBasisSet, Set.mem_ofPred_eq]
    intro hmem
    have hsub : Submodule.span ℝ
        { v : Fin 4 → ℝ | ∃ u < w₁, v = exampleRedA.pairResultVector u } ≤
        ℝ ∙ (fun _ : Fin 4 ↦ (1 : ℝ)) := by
      rw [Submodule.span_le]
      rintro v ⟨u, hu, rfl⟩
      rw [hlt_w₁ u hu, pairResultVector_bot]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsub hmem)
    have h0 : c = 1 / 3 := by
      have := congrFun hc 0
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, hw₁_vec, Matrix.cons_val_zero] at this
      exact this
    have h1 : c = 2 / 3 := by
      have := congrFun hc 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, hw₁_vec, Matrix.cons_val_one,
        Matrix.cons_val_zero] at this
      exact this
    linarith
  have hw₁_ne_bot : w₁ ≠ ⊥ := by
    intro h
    have h0 := congrFun (h ▸ hw₁_vec) 0
    simp only [pairResultVector_bot, Matrix.cons_val_zero] at h0
    norm_num at h0
  let j₁ : Fin exampleRedA.resultDim := exampleRedA.greedyBasisWord.symm ⟨w₁, hw₁_mem⟩
  have hj₁_ne : j₁ ≠ Fin.mk 0 exampleRedA.one_le_resultDim := by
    intro h
    apply hw₁_ne_bot
    have hval := congrArg (fun j ↦ (exampleRedA.greedyBasisWord j).1) h
    have happ : (exampleRedA.greedyBasisWord j₁).1 = w₁ :=
      congrArg Subtype.val (exampleRedA.greedyBasisWord.apply_symm_apply ⟨w₁, hw₁_mem⟩)
    rw [happ, greedyBasisWord_zero_val] at hval
    exact hval
  have hj₁_eq : j₁ = Fin.cast exampleRedA_resultDim.symm 1 := by
    apply Fin.ext
    have hlt : j₁.1 < 2 := exampleRedA_resultDim ▸ j₁.2
    have hne0 : j₁.1 ≠ 0 := fun h0 ↦ hj₁_ne (Fin.ext h0)
    change j₁.1 = 1
    omega
  have hw₁_col : (exampleRedA.greedyBasisWord (Fin.cast exampleRedA_resultDim.symm 1)).1 = w₁ := by
    rw [← hj₁_eq]
    exact congrArg Subtype.val (exampleRedA.greedyBasisWord.apply_symm_apply ⟨w₁, hw₁_mem⟩)
  intro s
  refine ⟨?_, ?_⟩
  · exact exampleRedA.hMatrix_col_zero s
  · rw [hMatrix_apply, hw₁_col, hw₁_vec]

end HankelMatrix

end StochasticAutomaton

end Papers.arxiv_2103_14423
