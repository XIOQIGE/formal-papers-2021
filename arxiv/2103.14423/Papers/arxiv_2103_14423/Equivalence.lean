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

public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2103_14423.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Result Vectors, State Distributions, and Equivalence of Stochastic Automata

This module formalizes Chapter 3 ("Equivalence") of Cakir, Saleemi, and Zimmermann,
*On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`):

- **Result vectors (`StochasticAutomaton.resultVector`)**: column vectors
  `\eta(y ∣ x) = P(y ∣ x) · 1` whose `s`-th component
  `\eta_s(y ∣ x) = ∑ s', \hat{p}(y, s' ∣ x, s)` gives the probability of emitting `y` when
  starting in state `s` and reading `x`, together with their normalization and concatenation
  laws (`resultVector_nil_nil`, `sum_resultVector_eq_one`, `tsum_resultVector_eq_one`,
  `resultVector_append`).
- **State distributions (`StateDistribution`)**: probability vectors `\pi : S → ℝ` (`\pi_s ≥ 0`,
  `∑ s, \pi_s = 1`), canonically equivalent to `Convexity.StdSimplex ℝ S`
  (`StateDistribution.equivStdSimplex`), together with unit-mass distributions
  `StateDistribution.single`, convex mixtures `StateDistribution.mix`, pushforwards along
  canonical rectangular row-stochastic matrices (`ProbabilityTheory.IsStochasticMatrix`), and
  induced output probabilities `StochasticAutomaton.distResult` (`\eta^\pi(y ∣ x)`).
- **Equivalence relations and coverings**: equivalence and `k`-equivalence of state distributions
  (`DistEquiv`, `KDistEquiv`) and of states (`StateEquiv`, `KStateEquiv`), automaton covering
  (`Covers`), automaton equivalence (`AutomatonEquiv`), `S`-equivalence (`SEquiv`), and their
  fundamental characterizations (`automatonEquiv_iff_covers`, `covers_iff_forall_state`,
  `SEquiv.automatonEquiv`).
- **Worked example**: the two-state, two-input, two-output stochastic automaton from Chapter 3 with
  non-equivalent states.

## Main declarations

- `StochasticAutomaton.resultVector`, `StochasticAutomaton.resultVector_nil_nil`,
  `StochasticAutomaton.sum_resultVector_eq_one`, `StochasticAutomaton.tsum_resultVector_eq_one`,
  `StochasticAutomaton.resultVector_append`.
- `StateDistribution`, `StateDistribution.equivStdSimplex`, `StateDistribution.single`,
  `StateDistribution.mix`, `StochasticAutomaton.distResult`.
- `StochasticAutomaton.DistEquiv`, `StochasticAutomaton.KDistEquiv`,
  `StochasticAutomaton.StateEquiv`, `StochasticAutomaton.KStateEquiv`,
  `StochasticAutomaton.Covers`, `StochasticAutomaton.AutomatonEquiv`,
  `StochasticAutomaton.SEquiv`, `StochasticAutomaton.automatonEquiv_iff_covers`,
  `StochasticAutomaton.covers_iff_forall_state`, `StochasticAutomaton.SEquiv.automatonEquiv`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 3):
  - Result vector (``): `StochasticAutomaton.resultVector`,
    `StochasticAutomaton.stepResultVector`.
  - Proposition ``: `StochasticAutomaton.resultVector_nil_nil`,
    `StochasticAutomaton.sum_resultVector_eq_one`, `StochasticAutomaton.tsum_resultVector_eq_one`,
    `StochasticAutomaton.resultVector_append`.
  - State distributions and behavior sets (`\mathcal{D}_A`, `\mathcal{S}_A`):
    `StateDistribution`, `StochasticAutomaton.distResult`,
    `StochasticAutomaton.resultBehaviorSet`, `StochasticAutomaton.stateBehaviorSet`.
  - Equivalence, `k`-equivalence, `S`-equivalence, and covering:
    `StochasticAutomaton.DistEquiv`, `StochasticAutomaton.KDistEquiv`,
    `StochasticAutomaton.StateEquiv`, `StochasticAutomaton.KStateEquiv`,
    `StochasticAutomaton.Covers`, `StochasticAutomaton.AutomatonEquiv`,
    `StochasticAutomaton.SEquiv`.
  - Lemma ``: `StochasticAutomaton.automatonEquiv_iff_covers`.
  - Lemma ``: `StochasticAutomaton.covers_iff_forall_state`.
  - Proposition ``: `StochasticAutomaton.SEquiv.automatonEquiv`.
  - Example (line 1444): `StochasticAutomaton.exampleCh3`,
    `StochasticAutomaton.exampleCh3_not_stateEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2103_14423

/-- A state distribution `\pi` over a finite state set `S`, assigning nonnegative probabilities
`\pi s` summing to `1`. -/
@[ext]
structure StateDistribution (S : Type*) [Fintype S] where
  /-- Probability weight assigned to each state. -/
  toFun : S → ℝ
  /-- All state probabilities are nonnegative. -/
  nonneg : ∀ s : S, 0 ≤ toFun s
  /-- Total probability over all states equals `1`. -/
  sum_eq_one : ∑ s : S, toFun s = 1

namespace StateDistribution

section Basic

variable {S : Type*} [Fintype S]

instance : FunLike (StateDistribution S) S ℝ where
  coe := StateDistribution.toFun
  coe_injective π₁ π₂ h := by
    ext s
    exact congrFun h s

@[simp]
theorem coe_mk (f : S → ℝ) (hnonneg : ∀ s, 0 ≤ f s) (hsum : ∑ s, f s = 1) :
    ((⟨f, hnonneg, hsum⟩ : StateDistribution S) : S → ℝ) = f := rfl

@[simp]
theorem coe_nonneg (π : StateDistribution S) (s : S) : 0 ≤ π s :=
  π.nonneg s

@[simp]
theorem coe_sum_eq_one (π : StateDistribution S) : ∑ s : S, π s = 1 :=
  π.sum_eq_one

theorem le_one (π : StateDistribution S) (s : S) : π s ≤ 1 := by
  rw [← π.coe_sum_eq_one]
  exact Finset.single_le_sum (fun t _ ↦ π.coe_nonneg t) (Finset.mem_univ s)

/-- Point-mass state distribution concentrated on a single state `s`. -/
noncomputable def single (s : S) : StateDistribution S where
  toFun t := by classical exact if t = s then 1 else 0
  nonneg t := by
    classical
    split_ifs <;> norm_num
  sum_eq_one := by
    classical
    simp

@[simp]
theorem single_apply [DecidableEq S] (s t : S) :
    (single s : StateDistribution S) t = if t = s then 1 else 0 := by
  classical
  simp [single]

/-- Convex mixture `∑ s, \pi s * f s` of state distributions `f s : StateDistribution S'`. -/
def mix {S' : Type*} [Fintype S'] (π : StateDistribution S)
    (f : S → StateDistribution S') : StateDistribution S' where
  toFun s' := ∑ s : S, π s * f s s'
  nonneg s' := Finset.sum_nonneg fun s _ ↦ mul_nonneg (π.coe_nonneg s) ((f s).coe_nonneg s')
  sum_eq_one := by
    rw [Finset.sum_comm]
    calc ∑ s : S, ∑ s' : S', π s * f s s'
        = ∑ s : S, π s * ∑ s' : S', f s s' := by
          refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ s : S, π s := by
          simp
      _ = 1 := π.coe_sum_eq_one

@[simp]
theorem mix_apply {S' : Type*} [Fintype S'] (π : StateDistribution S)
    (f : S → StateDistribution S') (s' : S') :
    π.mix f s' = ∑ s : S, π s * f s s' := rfl

/-- Normalize a nonnegative vector `v : S → ℝ` with strictly positive sum into a
`StateDistribution S`. -/
noncomputable def ofNonnegSumPos (v : S → ℝ) (hv : ∀ s, 0 ≤ v s)
    (hpos : 0 < ∑ s : S, v s) : StateDistribution S where
  toFun s := (∑ t : S, v t)⁻¹ * v s
  nonneg s := mul_nonneg (inv_nonneg.2 hpos.le) (hv s)
  sum_eq_one := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']

@[simp]
theorem ofNonnegSumPos_apply (v : S → ℝ) (hv : ∀ s, 0 ≤ v s) (hpos : 0 < ∑ s : S, v s) (s : S) :
    ofNonnegSumPos v hv hpos s = (∑ t : S, v t)⁻¹ * v s := rfl

/-- Push forward a state distribution `\pi` along a row-stochastic matrix `Q : Matrix S S' ℝ`. -/
def vecMul {S' : Type*} [Fintype S'] (π : StateDistribution S) (Q : Matrix S S' ℝ)
    (hQ : IsStochasticMatrix Q) : StateDistribution S' where
  toFun s' := ∑ s : S, π s * Q s s'
  nonneg s' := Finset.sum_nonneg fun s _ ↦ mul_nonneg (π.coe_nonneg s) (hQ.1 s s')
  sum_eq_one := by
    rw [Finset.sum_comm]
    calc ∑ s : S, ∑ s' : S', π s * Q s s'
        = ∑ s : S, π s * ∑ s' : S', Q s s' := by
          refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ s : S, π s := by
          simp_rw [hQ.2, mul_one]
      _ = 1 := π.coe_sum_eq_one

@[simp]
theorem vecMul_apply {S' : Type*} [Fintype S'] (π : StateDistribution S) (Q : Matrix S S' ℝ)
    (hQ : IsStochasticMatrix Q) (s' : S') :
    π.vecMul Q hQ s' = ∑ s : S, π s * Q s s' := rfl

/-- View each row `i` of a row-stochastic matrix `Q : Matrix S₁ S₂ ℝ` as a
`StateDistribution S₂`. -/
def ofMatrixRow {S₁ S₂ : Type*} [Fintype S₂] (Q : Matrix S₁ S₂ ℝ)
    (hQ : IsStochasticMatrix Q) (i : S₁) : StateDistribution S₂ where
  toFun j := Q i j
  nonneg j := hQ.1 i j
  sum_eq_one := hQ.2 i

@[simp]
theorem ofMatrixRow_apply {S₁ S₂ : Type*} [Fintype S₂] (Q : Matrix S₁ S₂ ℝ)
    (hQ : IsStochasticMatrix Q) (i : S₁) (j : S₂) :
    ofMatrixRow Q hQ i j = Q i j := rfl

end Basic

/-- Canonical equivalence between `StateDistribution S` and `Convexity.StdSimplex ℝ S`. -/
noncomputable def equivStdSimplex (S : Type*) [Fintype S] :
    StateDistribution S ≃ Convexity.StdSimplex ℝ S where
  toFun π :=
    { weights := Finsupp.equivFunOnFinite.symm π
      nonneg := fun s ↦ by simp
      total := by simp [Finsupp.sum_fintype] }
  invFun w :=
    { toFun := w.weights
      nonneg := fun s ↦ w.weights_nonneg s
      sum_eq_one := w.total_of_fintype }
  left_inv π := by
    ext s
    rfl
  right_inv w := by
    ext s
    simp

@[simp]
theorem equivStdSimplex_apply_weights {S : Type*} [Fintype S] (π : StateDistribution S) (s : S) :
    (equivStdSimplex S π).weights s = π s := by
  simp [equivStdSimplex]

@[simp]
theorem equivStdSimplex_symm_apply {S : Type*} [Fintype S]
    (w : Convexity.StdSimplex ℝ S) (s : S) :
    (equivStdSimplex S).symm w s = w.weights s := rfl

end StateDistribution

namespace StochasticAutomaton

section ResultVectors

variable {S α Ω : Type*} [Fintype S] [Fintype Ω] (A : StochasticAutomaton S α Ω)

/-- One-step marginal result vector `\eta(b ∣ a)`, whose `s`-th entry is
`∑ s', p(b, s' ∣ a, s)`. -/
def stepResultVector (b : Ω) (a : α) : S → ℝ :=
  fun s ↦ ∑ s' : S, A.p b s' a s

@[simp]
theorem stepResultVector_apply (b : Ω) (a : α) (s : S) :
    A.stepResultVector b a s = ∑ s' : S, A.p b s' a s := rfl

/-- Result vector `\eta(y ∣ x) = P(y ∣ x) · 1` of emitting output word `y` on input word `x`
from each starting state `s`. -/
noncomputable def resultVector (y : List Ω) (x : List α) : S → ℝ :=
  fun s ↦ ∑ s' : S, A.wordProb y s' x s

theorem resultVector_def (y : List Ω) (x : List α) :
    A.resultVector y x = fun s ↦ ∑ s' : S, A.wordProb y s' x s := rfl

theorem resultVector_apply (y : List Ω) (x : List α) (s : S) :
    A.resultVector y x s = ∑ s' : S, A.wordProb y s' x s := rfl

theorem resultVector_eq_mulVec (y : List Ω) (x : List α) :
    A.resultVector y x = (A.wordMatrix y x) *ᵥ fun _ ↦ 1 := by
  ext s
  simp [resultVector_apply, Matrix.mulVec, dotProduct]

@[simp]
theorem resultVector_nonneg (y : List Ω) (x : List α) (s : S) :
    0 ≤ A.resultVector y x s :=
  Finset.sum_nonneg fun s' _ ↦ A.wordProb_nonneg y s' x s

theorem resultVector_le_one (y : List Ω) (x : List α) (s : S) :
    A.resultVector y x s ≤ 1 := by
  by_cases hlen : x.length = y.length
  · rw [resultVector_apply]
    exact Finset.single_le_sum
      (f := fun y' : { y' : List Ω // y'.length = x.length } ↦ ∑ s' : S, A.wordProb y'.1 s' x s)
      (fun y' _ ↦ Finset.sum_nonneg fun s' _ ↦ A.wordProb_nonneg y'.1 s' x s)
      (Finset.mem_univ ⟨y, hlen.symm⟩) |>.trans_eq (A.sum_wordProb_eq_one x s)
  · simp [resultVector_apply, A.wordProb_of_length_ne hlen]

@[simp]
theorem resultVector_nil_cons (a : α) (x : List α) :
    A.resultVector [] (a :: x) = 0 := by
  ext s
  simp [resultVector_apply]

@[simp]
theorem resultVector_cons_nil (b : Ω) (y : List Ω) :
    A.resultVector (b :: y) [] = 0 := by
  ext s
  simp [resultVector_apply]

theorem resultVector_of_length_ne {x : List α} {y : List Ω} (h : x.length ≠ y.length) :
    A.resultVector y x = 0 := by
  ext s
  simp [resultVector_apply, A.wordProb_of_length_ne h]

@[simp]
theorem resultVector_singleton (b : Ω) (a : α) :
    A.resultVector [b] [a] = A.stepResultVector b a := by
  classical
  ext s
  simp only [resultVector_apply, wordProb_cons_cons, wordProb_nil_nil, stepResultVector_apply]
  rw [Finset.sum_comm]
  simp

theorem resultVector_cons_cons_apply (b : Ω) (y : List Ω) (a : α) (x : List α) (s : S) :
    A.resultVector (b :: y) (a :: x) s = ∑ t : S, A.p b t a s * A.resultVector y x t := by
  simp only [resultVector_apply, wordProb_cons_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm

theorem resultVector_cons_cons (b : Ω) (y : List Ω) (a : α) (x : List α) :
    A.resultVector (b :: y) (a :: x) = (A.stepMatrix b a) *ᵥ A.resultVector y x := by
  ext s
  simp [Matrix.mulVec, dotProduct, A.resultVector_cons_cons_apply]

/-- First part of Proposition ``: `\eta(\epsilon ∣ \epsilon) = 1`. -/
@[simp]
theorem resultVector_nil_nil : A.resultVector [] [] = fun _ ↦ 1 := by
  classical
  ext s
  simp [resultVector_apply]

/-- Second part of Proposition `` (finite sum over `|y| = |x|`):
`∑_{|y| = |x|} \eta(y ∣ x) = 1`. -/
theorem sum_resultVector_eq_one (x : List α) :
    ∑ y : { y : List Ω // y.length = x.length }, A.resultVector y.1 x = fun _ ↦ 1 := by
  ext s
  simp only [Finset.sum_apply, resultVector_apply]
  exact A.sum_wordProb_eq_one x s

/-- Second part of Proposition `` (`tsum` over `Ω^*`):
`∑' y : List Ω, \eta(y ∣ x) = 1`. -/
theorem tsum_resultVector_eq_one (x : List α) :
    ∑' y : List Ω, A.resultVector y x = fun _ ↦ 1 := by
  classical
  let f : { y : List Ω // y.length = x.length } → List Ω := Subtype.val
  have hsum : (Finset.univ.image f : Finset (List Ω)).sum (fun y ↦ A.resultVector y x) =
      fun _ ↦ 1 := by
    rw [Finset.sum_image]
    · exact A.sum_resultVector_eq_one x
    · intro y₁ _ y₂ _ hy
      exact Subtype.ext hy
  rw [← hsum]
  refine tsum_eq_sum fun y hy ↦ ?_
  have hlen : x.length ≠ y.length := by
    intro heq
    apply hy
    exact Finset.mem_image.mpr ⟨⟨y, heq.symm⟩, Finset.mem_univ _, rfl⟩
  exact A.resultVector_of_length_ne hlen

/-- Third part of Proposition ``: for `|x| = |y|`,
`\eta(yy' ∣ xx') = P(y ∣ x) · \eta(y' ∣ x')`. -/
theorem resultVector_append {x x' : List α} {y y' : List Ω} (hlen : x.length = y.length) :
    A.resultVector (y ++ y') (x ++ x') = (A.wordMatrix y x) *ᵥ A.resultVector y' x' := by
  rw [resultVector_eq_mulVec, resultVector_eq_mulVec, A.wordMatrix_append hlen,
    Matrix.mulVec_mulVec]

theorem resultVector_append_apply {x x' : List α} {y y' : List Ω} (hlen : x.length = y.length)
    (s : S) :
    A.resultVector (y ++ y') (x ++ x') s =
      ∑ t : S, A.wordProb y t x s * A.resultVector y' x' t := by
  rw [A.resultVector_append hlen]
  simp [Matrix.mulVec, dotProduct]

/-- Output probability `\eta^\pi(y ∣ x) = \pi · \eta(y ∣ x)` for a state distribution `\pi`. -/
noncomputable def distResult (π : StateDistribution S) (y : List Ω) (x : List α) : ℝ :=
  ∑ s : S, π s * A.resultVector y x s

theorem distResult_def (π : StateDistribution S) (y : List Ω) (x : List α) :
    A.distResult π y x = ∑ s : S, π s * A.resultVector y x s := rfl

theorem distResult_eq_dotProduct (π : StateDistribution S) (y : List Ω) (x : List α) :
    A.distResult π y x = π ⬝ᵥ A.resultVector y x := rfl

@[simp]
theorem distResult_single (s : S) (y : List Ω) (x : List α) :
    A.distResult (StateDistribution.single s) y x = A.resultVector y x s := by
  classical
  simp [distResult_def]

@[simp]
theorem distResult_nil_nil (π : StateDistribution S) :
    A.distResult π [] [] = 1 := by
  simp [distResult_def]

theorem distResult_of_length_ne (π : StateDistribution S) {x : List α} {y : List Ω}
    (h : x.length ≠ y.length) :
    A.distResult π y x = 0 := by
  simp [distResult_def, A.resultVector_of_length_ne h]

theorem distResult_nonneg (π : StateDistribution S) (y : List Ω) (x : List α) :
    0 ≤ A.distResult π y x :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (π.coe_nonneg s) (A.resultVector_nonneg y x s)

theorem distResult_le_one (π : StateDistribution S) (y : List Ω) (x : List α) :
    A.distResult π y x ≤ 1 := by
  rw [distResult_def]
  calc ∑ s : S, π s * A.resultVector y x s
      ≤ ∑ s : S, π s * 1 :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (A.resultVector_le_one y x s) (π.coe_nonneg s)
    _ = 1 := by simp

@[simp]
theorem distResult_mix {S₀ : Type*} [Fintype S₀] (π : StateDistribution S₀)
    (f : S₀ → StateDistribution S) (y : List Ω) (x : List α) :
    A.distResult (π.mix f) y x = ∑ s₀ : S₀, π s₀ * A.distResult (f s₀) y x := by
  simp only [distResult_def, StateDistribution.mix_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The set `\mathcal{D}_A = \{ \eta^\pi ∣ \pi \text{ state distribution of } A \}` of
input-output behavior maps realized by state distributions of `A`. -/
def resultBehaviorSet : Set (List Ω → List α → ℝ) :=
  { f | ∃ π : StateDistribution S, f = fun y x ↦ A.distResult π y x }

/-- The set `\mathcal{S}_A = \{ \eta^s ∣ s \in S \}` of input-output behavior maps realized
by individual states of `A`. -/
def stateBehaviorSet : Set (List Ω → List α → ℝ) :=
  { f | ∃ s : S, f = fun y x ↦ A.resultVector y x s }

theorem stateBehaviorSet_subset_resultBehaviorSet :
    A.stateBehaviorSet ⊆ A.resultBehaviorSet := by
  rintro f ⟨s, rfl⟩
  refine ⟨StateDistribution.single s, ?_⟩
  ext y x
  simp

end ResultVectors

section Equivalences

variable {S₁ S₂ S₃ α Ω : Type*} [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype Ω]

/-- Equivalence of state distributions `\pi_1` of `A` and `\pi_2` of `B`:
`\eta_A^{\pi_1}(y ∣ x) = \eta_B^{\pi_2}(y ∣ x)` for all `x ∈ α^*` and `y ∈ Ω^*`. -/
def DistEquiv (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (π₁ : StateDistribution S₁) (π₂ : StateDistribution S₂) : Prop :=
  ∀ y : List Ω, ∀ x : List α, A.distResult π₁ y x = B.distResult π₂ y x

theorem distEquiv_def (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (π₁ : StateDistribution S₁) (π₂ : StateDistribution S₂) :
    A.DistEquiv B π₁ π₂ ↔ ∀ y : List Ω, ∀ x : List α, A.distResult π₁ y x = B.distResult π₂ y x :=
  Iff.rfl

/-- `k`-equivalence of state distributions `\pi_1` of `A` and `\pi_2` of `B`:
`\eta_A^{\pi_1}(y ∣ x) = \eta_B^{\pi_2}(y ∣ x)` for all `|x| = |y| ≤ k`. -/
def KDistEquiv (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) (k : ℕ)
    (π₁ : StateDistribution S₁) (π₂ : StateDistribution S₂) : Prop :=
  ∀ y : List Ω, ∀ x : List α, x.length = y.length → x.length ≤ k →
    A.distResult π₁ y x = B.distResult π₂ y x

theorem kDistEquiv_def (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) (k : ℕ)
    (π₁ : StateDistribution S₁) (π₂ : StateDistribution S₂) :
    A.KDistEquiv B k π₁ π₂ ↔
      ∀ y : List Ω, ∀ x : List α, x.length = y.length → x.length ≤ k →
        A.distResult π₁ y x = B.distResult π₂ y x :=
  Iff.rfl

theorem distEquiv_iff_forall_kDistEquiv (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (π₁ : StateDistribution S₁) (π₂ : StateDistribution S₂) :
    A.DistEquiv B π₁ π₂ ↔ ∀ k : ℕ, A.KDistEquiv B k π₁ π₂ := by
  refine ⟨fun h k y x _ _ ↦ h y x, fun h y x ↦ ?_⟩
  by_cases hlen : x.length = y.length
  · exact h x.length y x hlen le_rfl
  · rw [A.distResult_of_length_ne π₁ hlen, B.distResult_of_length_ne π₂ hlen]

/-- Equivalence of individual states `s_1` of `A` and `s_2` of `B`:
`\eta_A^{s_1}(y ∣ x) = \eta_B^{s_2}(y ∣ x)` for all `x ∈ α^*` and `y ∈ Ω^*`. -/
def StateEquiv (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (s₁ : S₁) (s₂ : S₂) : Prop :=
  ∀ y : List Ω, ∀ x : List α, A.resultVector y x s₁ = B.resultVector y x s₂

theorem stateEquiv_def (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (s₁ : S₁) (s₂ : S₂) :
    A.StateEquiv B s₁ s₂ ↔
      ∀ y : List Ω, ∀ x : List α, A.resultVector y x s₁ = B.resultVector y x s₂ :=
  Iff.rfl

@[simp]
theorem stateEquiv_iff_distEquiv_single (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (s₁ : S₁) (s₂ : S₂) :
    A.StateEquiv B s₁ s₂ ↔
      A.DistEquiv B (StateDistribution.single s₁) (StateDistribution.single s₂) := by
  simp [StateEquiv, DistEquiv]

/-- `k`-equivalence of individual states `s_1` of `A` and `s_2` of `B`:
`\eta_A^{s_1}(y ∣ x) = \eta_B^{s_2}(y ∣ x)` for all `|x| = |y| ≤ k`. -/
def KStateEquiv (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) (k : ℕ)
    (s₁ : S₁) (s₂ : S₂) : Prop :=
  ∀ y : List Ω, ∀ x : List α, x.length = y.length → x.length ≤ k →
    A.resultVector y x s₁ = B.resultVector y x s₂

theorem kStateEquiv_def (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) (k : ℕ)
    (s₁ : S₁) (s₂ : S₂) :
    A.KStateEquiv B k s₁ s₂ ↔
      ∀ y : List Ω, ∀ x : List α, x.length = y.length → x.length ≤ k →
        A.resultVector y x s₁ = B.resultVector y x s₂ :=
  Iff.rfl

@[simp]
theorem kStateEquiv_iff_kDistEquiv_single (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (k : ℕ) (s₁ : S₁) (s₂ : S₂) :
    A.KStateEquiv B k s₁ s₂ ↔
      A.KDistEquiv B k (StateDistribution.single s₁) (StateDistribution.single s₂) := by
  simp [KStateEquiv, KDistEquiv]

theorem stateEquiv_iff_forall_kStateEquiv (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (s₁ : S₁) (s₂ : S₂) :
    A.StateEquiv B s₁ s₂ ↔ ∀ k : ℕ, A.KStateEquiv B k s₁ s₂ := by
  simp [stateEquiv_iff_distEquiv_single, distEquiv_iff_forall_kDistEquiv]

theorem DistEquiv.symm {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {π₁ : StateDistribution S₁} {π₂ : StateDistribution S₂} (h : A.DistEquiv B π₁ π₂) :
    B.DistEquiv A π₂ π₁ :=
  fun y x ↦ (h y x).symm

theorem DistEquiv.trans {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {C : StochasticAutomaton S₃ α Ω}
    {π₁ : StateDistribution S₁} {π₂ : StateDistribution S₂} {π₃ : StateDistribution S₃}
    (h₁₂ : A.DistEquiv B π₁ π₂) (h₂₃ : B.DistEquiv C π₂ π₃) :
    A.DistEquiv C π₁ π₃ :=
  fun y x ↦ (h₁₂ y x).trans (h₂₃ y x)

theorem StateEquiv.symm {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {s₁ : S₁} {s₂ : S₂} (h : A.StateEquiv B s₁ s₂) :
    B.StateEquiv A s₂ s₁ :=
  fun y x ↦ (h y x).symm

theorem StateEquiv.trans {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {C : StochasticAutomaton S₃ α Ω} {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    (h₁₂ : A.StateEquiv B s₁ s₂) (h₂₃ : B.StateEquiv C s₂ s₃) :
    A.StateEquiv C s₁ s₃ :=
  fun y x ↦ (h₁₂ y x).trans (h₂₃ y x)

theorem KDistEquiv.symm {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {k : ℕ} {π₁ : StateDistribution S₁} {π₂ : StateDistribution S₂}
    (h : A.KDistEquiv B k π₁ π₂) :
    B.KDistEquiv A k π₂ π₁ :=
  fun y x hlen hk ↦ (h y x hlen hk).symm

theorem KDistEquiv.trans {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {C : StochasticAutomaton S₃ α Ω} {k : ℕ}
    {π₁ : StateDistribution S₁} {π₂ : StateDistribution S₂} {π₃ : StateDistribution S₃}
    (h₁₂ : A.KDistEquiv B k π₁ π₂) (h₂₃ : B.KDistEquiv C k π₂ π₃) :
    A.KDistEquiv C k π₁ π₃ :=
  fun y x hlen hk ↦ (h₁₂ y x hlen hk).trans (h₂₃ y x hlen hk)

theorem KStateEquiv.symm {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {k : ℕ} {s₁ : S₁} {s₂ : S₂} (h : A.KStateEquiv B k s₁ s₂) :
    B.KStateEquiv A k s₂ s₁ :=
  fun y x hlen hk ↦ (h y x hlen hk).symm

theorem KStateEquiv.trans {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {C : StochasticAutomaton S₃ α Ω} {k : ℕ} {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    (h₁₂ : A.KStateEquiv B k s₁ s₂) (h₂₃ : B.KStateEquiv C k s₂ s₃) :
    A.KStateEquiv C k s₁ s₃ :=
  fun y x hlen hk ↦ (h₁₂ y x hlen hk).trans (h₂₃ y x hlen hk)

theorem equivalence_distEquiv (A : StochasticAutomaton S₁ α Ω) :
    Equivalence (A.DistEquiv A) :=
  ⟨fun _ _ _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem equivalence_kDistEquiv (A : StochasticAutomaton S₁ α Ω) (k : ℕ) :
    Equivalence (A.KDistEquiv A k) :=
  ⟨fun _ _ _ _ _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem equivalence_stateEquiv (A : StochasticAutomaton S₁ α Ω) :
    Equivalence (A.StateEquiv A) :=
  ⟨fun _ _ _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem equivalence_kStateEquiv (A : StochasticAutomaton S₁ α Ω) (k : ℕ) :
    Equivalence (A.KStateEquiv A k) :=
  ⟨fun _ _ _ _ _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Automaton `A` covers automaton `B` (`A ≥ B`) if `\mathcal{D}_B ⊆ \mathcal{D}_A`. -/
def Covers (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) : Prop :=
  B.resultBehaviorSet ⊆ A.resultBehaviorSet

theorem covers_def (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) :
    A.Covers B ↔
      ∀ π₂ : StateDistribution S₂, ∃ π₁ : StateDistribution S₁, A.DistEquiv B π₁ π₂ := by
  refine ⟨fun h π₂ ↦ ?_, fun h f ⟨π₂, hf⟩ ↦ ?_⟩
  · obtain ⟨π₁, hπ⟩ := h ⟨π₂, rfl⟩
    exact ⟨π₁, fun y x ↦ (congrFun (congrFun hπ y) x).symm⟩
  · obtain ⟨π₁, hπ⟩ := h π₂
    refine ⟨π₁, hf.trans ?_⟩
    ext y x
    exact (hπ y x).symm

/-- Two stochastic automata `A` and `B` are equivalent (`A ≡ B`) if
`\mathcal{D}_A = \mathcal{D}_B`. -/
def AutomatonEquiv (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) : Prop :=
  A.resultBehaviorSet = B.resultBehaviorSet

/-- Two stochastic automata `A` and `B` are `S`-equivalent (`A ≡_S B`) if
`\mathcal{S}_A = \mathcal{S}_B`. -/
def SEquiv (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) : Prop :=
  A.stateBehaviorSet = B.stateBehaviorSet

@[simp]
theorem sEquiv_iff (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) :
    A.SEquiv B ↔
      (∀ s₁ : S₁, ∃ s₂ : S₂, A.StateEquiv B s₁ s₂) ∧
      (∀ s₂ : S₂, ∃ s₁ : S₁, A.StateEquiv B s₁ s₂) := by
  rw [SEquiv]
  refine ⟨fun h ↦ ⟨fun s₁ ↦ ?_, fun s₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ Set.Subset.antisymm ?_ ?_⟩
  · have hm : (fun y x ↦ A.resultVector y x s₁) ∈ B.stateBehaviorSet :=
      h ▸ (⟨s₁, rfl⟩ : (fun y x ↦ A.resultVector y x s₁) ∈ A.stateBehaviorSet)
    obtain ⟨s₂, hs⟩ := hm
    exact ⟨s₂, fun y x ↦ congrFun (congrFun hs y) x⟩
  · have hm : (fun y x ↦ B.resultVector y x s₂) ∈ A.stateBehaviorSet :=
      h.symm ▸ (⟨s₂, rfl⟩ : (fun y x ↦ B.resultVector y x s₂) ∈ B.stateBehaviorSet)
    obtain ⟨s₁, hs⟩ := hm
    exact ⟨s₁, fun y x ↦ (congrFun (congrFun hs y) x).symm⟩
  · rintro f ⟨s₁, rfl⟩
    obtain ⟨s₂, hs⟩ := h₁ s₁
    refine ⟨s₂, ?_⟩
    ext y x
    exact hs y x
  · rintro f ⟨s₂, rfl⟩
    obtain ⟨s₁, hs⟩ := h₂ s₂
    refine ⟨s₁, ?_⟩
    ext y x
    exact (hs y x).symm

theorem SEquiv.symm {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    (h : A.SEquiv B) : B.SEquiv A :=
  Eq.symm h

theorem SEquiv.trans {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {C : StochasticAutomaton S₃ α Ω} (h₁₂ : A.SEquiv B) (h₂₃ : B.SEquiv C) :
    A.SEquiv C :=
  Eq.trans h₁₂ h₂₃

theorem AutomatonEquiv.symm {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    (h : A.AutomatonEquiv B) : B.AutomatonEquiv A :=
  Eq.symm h

theorem AutomatonEquiv.trans {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {C : StochasticAutomaton S₃ α Ω} (h₁₂ : A.AutomatonEquiv B) (h₂₃ : B.AutomatonEquiv C) :
    A.AutomatonEquiv C :=
  Eq.trans h₁₂ h₂₃

/-- Lemma ``: `A ≡ B` if and only if `A` covers `B` and `B` covers `A`. -/
theorem automatonEquiv_iff_covers (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) :
    A.AutomatonEquiv B ↔ A.Covers B ∧ B.Covers A := by
  rw [AutomatonEquiv, Covers, Covers]
  exact ⟨fun h ↦ ⟨h.symm.subset, h.subset⟩, fun ⟨hAB, hBA⟩ ↦ Set.Subset.antisymm hBA hAB⟩

/-- Lemma ``: `A` covers `B` if and only if for each state `t` of `B` there is
an equivalent state distribution of `A`. -/
theorem covers_iff_forall_state (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) :
    A.Covers B ↔
      ∀ s₂ : S₂, ∃ π₁ : StateDistribution S₁,
        A.DistEquiv B π₁ (StateDistribution.single s₂) := by
  classical
  rw [covers_def]
  refine ⟨fun h s₂ ↦ h (StateDistribution.single s₂), fun h π₂ ↦ ?_⟩
  choose f hf using h
  refine ⟨π₂.mix f, fun y x ↦ ?_⟩
  simp only [distResult_mix]
  calc ∑ s₂ : S₂, π₂ s₂ * A.distResult (f s₂) y x
      = ∑ s₂ : S₂, π₂ s₂ * B.distResult (StateDistribution.single s₂) y x := by
        refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        rw [hf s₂ y x]
    _ = B.distResult π₂ y x := by
        simp [distResult_def]

/-- Proposition ``: if `A` and `B` are `S`-equivalent, then `A` and `B` are
equivalent. -/
theorem SEquiv.automatonEquiv {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} (h : A.SEquiv B) :
    A.AutomatonEquiv B := by
  rw [sEquiv_iff] at h
  rw [automatonEquiv_iff_covers, covers_iff_forall_state, covers_iff_forall_state]
  refine ⟨fun s₂ ↦ ?_, fun s₁ ↦ ?_⟩
  · obtain ⟨s₁, hs⟩ := h.2 s₂
    exact ⟨StateDistribution.single s₁, (stateEquiv_iff_distEquiv_single A B s₁ s₂).1 hs⟩
  · obtain ⟨s₂, hs⟩ := h.1 s₁
    exact ⟨StateDistribution.single s₂, (stateEquiv_iff_distEquiv_single B A s₂ s₁).1 hs.symm⟩

end Equivalences

section Example

/-- Two-state, two-input, two-output stochastic automaton from Chapter 3. -/
noncomputable def exampleCh3 : StochasticAutomaton (Fin 2) Bool Bool where
  nonempty := ⟨0⟩
  p b s' a s :=
    match a, b, s, s' with
    | false, false, 0, 0 => 1 / 4
    | false, false, 0, 1 => 1 / 8
    | false, false, 1, 0 => 0
    | false, false, 1, 1 => 1 / 2
    | false, true, 0, 0 => 1 / 8
    | false, true, 0, 1 => 1 / 2
    | false, true, 1, 0 => 0
    | false, true, 1, 1 => 1 / 2
    | true, false, 0, 0 => 1 / 4
    | true, false, 0, 1 => 1 / 4
    | true, false, 1, 0 => 1 / 4
    | true, false, 1, 1 => 0
    | true, true, 0, 0 => 3 / 8
    | true, true, 0, 1 => 1 / 8
    | true, true, 1, 0 => 3 / 4
    | true, true, 1, 1 => 0
  nonneg b s' a s := by
    cases a <;> cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob a s := by
    cases a <;> fin_cases s <;> simp <;> norm_num

@[simp]
theorem exampleCh3_p (b : Bool) (s' : Fin 2) (a : Bool) (s : Fin 2) :
    exampleCh3.p b s' a s =
      match a, b, s, s' with
      | false, false, 0, 0 => 1 / 4
      | false, false, 0, 1 => 1 / 8
      | false, false, 1, 0 => 0
      | false, false, 1, 1 => 1 / 2
      | false, true, 0, 0 => 1 / 8
      | false, true, 0, 1 => 1 / 2
      | false, true, 1, 0 => 0
      | false, true, 1, 1 => 1 / 2
      | true, false, 0, 0 => 1 / 4
      | true, false, 0, 1 => 1 / 4
      | true, false, 1, 0 => 1 / 4
      | true, false, 1, 1 => 0
      | true, true, 0, 0 => 3 / 8
      | true, true, 0, 1 => 1 / 8
      | true, true, 1, 0 => 3 / 4
      | true, true, 1, 1 => 0 := rfl

/-- Stochastic transition matrix `P(a)` of `exampleCh3`. -/
theorem exampleCh3_inputMatrix_false :
    exampleCh3.inputMatrix false =
      Matrix.of fun s s' : Fin 2 ↦
        match s, s' with
        | 0, 0 => 3 / 8
        | 0, 1 => 5 / 8
        | 1, 0 => 0
        | 1, 1 => 1 := by
  ext s s'
  fin_cases s <;> fin_cases s' <;> simp [inputMatrix_apply] <;> norm_num

/-- Stochastic transition matrix `P(b)` of `exampleCh3`. -/
theorem exampleCh3_inputMatrix_true :
    exampleCh3.inputMatrix true =
      Matrix.of fun s s' : Fin 2 ↦
        match s, s' with
        | 0, 0 => 5 / 8
        | 0, 1 => 3 / 8
        | 1, 0 => 1
        | 1, 1 => 0 := by
  ext s s'
  fin_cases s <;> fin_cases s' <;> simp [inputMatrix_apply] <;> norm_num

/-- Single-step result vectors `\eta(c ∣ a)`, `\eta(d ∣ a)`, `\eta(c ∣ b)`, `\eta(d ∣ b)` of
`exampleCh3`. -/
theorem exampleCh3_stepResultVectors :
    exampleCh3.stepResultVector false false = (fun s : Fin 2 ↦ if s = 0 then 3 / 8 else 1 / 2) ∧
    exampleCh3.stepResultVector true false = (fun s : Fin 2 ↦ if s = 0 then 5 / 8 else 1 / 2) ∧
    exampleCh3.stepResultVector false true = (fun s : Fin 2 ↦ if s = 0 then 1 / 2 else 1 / 4) ∧
    exampleCh3.stepResultVector true true = (fun s : Fin 2 ↦ if s = 0 then 1 / 2 else 3 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext s; fin_cases s <;> norm_num [Fin.sum_univ_two])

/-- States `0` and `1` of `exampleCh3` are not equivalent since
`\eta^0(c ∣ a) = 3/8 ≠ 1/2 = \eta^1(c ∣ a)`. -/
theorem exampleCh3_not_stateEquiv : ¬ exampleCh3.StateEquiv exampleCh3 0 1 := by
  intro h
  have hval := h [false] [false]
  simp [resultVector_apply, Fin.sum_univ_two] at hval
  norm_num at hval

end Example

end StochasticAutomaton

end Papers.arxiv_2103_14423
