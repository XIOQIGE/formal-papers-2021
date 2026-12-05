module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "C-MinHash:
   Practically Reducing Two Permutations to Just One", arXiv:2109.04595,
   https://arxiv.org/abs/2109.04595. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04595.Defs
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 3.1 Formula Definitions and Combinatorial Counting Lemmas

This module defines every quantity appearing in Theorem 3.1 (``,
`main.tex:277-299`) of Xiaoyun Li and Ping Li,
*C-MinHash: Practically Reducing Two Permutations to Just One* (`arXiv:2109.04595`),
using `TauCeti.Probability.multivariateHypergeometricMeasure` for the 6-class multivariate
hypergeometric distribution `P_j(Z)`, together with both the repaired RHS (matching Appendix A)
and the literal un-repaired expressions from `main.tex:284, 290` used to establish the
counterexamples. It also proves the core finite-bijection and powerset-averaging counting lemmas.

## Main definitions

* `Papers.arxiv_2109_04595.Side`, `region`, `cell`, `classCounts`:
  the split `\mathcal{A}_-(j), \mathcal{A}_+(j)` and class sizes `n_{\pm,q}(j)`.
* `Papers.arxiv_2109_04595.thetaDomain`, `hyperProb`:
  the support `\Theta_j` and multivariate hypergeometric mass `P_j(Z)`.
* `Papers.arxiv_2109_04595.bZero`, `remCount`, `jStar`, `tildeP`, `jBar`:
  auxiliary quantities `b_0`, `r_1, r_2, r_3`, `J^*`, `\tilde P_q`, `\bar J_q`.
* `Papers.arxiv_2109_04595.psi`, `case1bTerm`, `theoremMeanM2RHS`:
  the repaired Theorem 3.1 expectation formula.
* `Papers.arxiv_2109_04595.psiLiteral`, `theoremMeanM2LiteralRHS`,
  `theoremMeanM2Case1bOnlyRHS`:
  the literal expressions from `main.tex:284, 290` for counterexample verification.
-/

public section

namespace Papers.arxiv_2109_04595

open MeasureTheory Finset
open scoped BigOperators

section FormulaDefs

/-- The two halves `\mathcal{A}_-(j)` (`i^* \le j`) and `\mathcal{A}_+(j)` (`i^* > j`)
in Theorem 3.1 (`main.tex:280`). -/
inductive Side : Type
  | minus
  | plus
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Side`. -/
instance instFintypeSide : Fintype Side where
  elems := {.minus, .plus}
  complete s := by cases s <;> simp

/-- Cardinality of `Side` is `2`. -/
@[simp]
theorem card_side : Fintype.card Side = 2 := by
  rfl

variable {D : ℕ}

/-- Region `\mathcal{A}_-(j) = \{i : i^* \le j\}` (`Side.minus`) or
`\mathcal{A}_+(j) = \{i : i^* > j\}` (`Side.plus`) (`main.tex:280`). -/
def region (k : ℕ) (j : Fin D) : Side → Finset (Fin D)
  | .minus => Finset.univ.filter fun i ↦ circShift D k i ≤ j
  | .plus => Finset.univ.filter fun i ↦ j < circShift D k i

/-- Membership in `region k j .minus`. -/
@[simp]
theorem mem_region_minus {k : ℕ} {j i : Fin D} :
    i ∈ region k j .minus ↔ circShift D k i ≤ j := by
  simp [region]

/-- Membership in `region k j .plus`. -/
@[simp]
theorem mem_region_plus {k : ℕ} {j i : Fin D} :
    i ∈ region k j .plus ↔ j < circShift D k i := by
  simp [region]

/-- The 6-cell partition `\mathcal{A}_{\pm}(j) \cap \mathcal{B}_q` of `Fin D`. -/
def cell (v w : Fin D → Bool) (k : ℕ) (j : Fin D) (c : Side × LocType) : Finset (Fin D) :=
  region k j c.1 ∩ locSet v w c.2

/-- Membership in `cell v w k j c`. -/
@[simp]
theorem mem_cell {v w : Fin D → Bool} {k : ℕ} {j i : Fin D} {c : Side × LocType} :
    i ∈ cell v w k j c ↔ i ∈ region k j c.1 ∧ locVec v w i = c.2 := by
  simp [cell]

/-- The class sizes `n_{-,1}(j), \dots, n_{+,3}(j)` in Theorem 3.1 (`main.tex:282`). -/
def classCounts (v w : Fin D → Bool) (k : ℕ) (j : Fin D) (c : Side × LocType) : ℕ :=
  (cell v w k j c).card

/-- Express `classCounts` as the cardinality of `cell`. -/
theorem classCounts_eq (v w : Fin D → Bool) (k : ℕ) (j : Fin D) (c : Side × LocType) :
    classCounts v w k j c = (cell v w k j c).card := by
  rfl

/-- The 6 cells are pairwise disjoint. -/
theorem pairwiseDisjoint_cell (v w : Fin D → Bool) (k : ℕ) (j : Fin D) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Side × LocType)) (cell v w k j) := by
  intro c₁ _ c₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i h₁ h₂
  rw [mem_cell] at h₁ h₂
  apply hne
  ext
  · rcases c₁ with ⟨s₁, q₁⟩; rcases c₂ with ⟨s₂, q₂⟩
    cases s₁ <;> cases s₂ <;> simp_all only [mem_region_minus, mem_region_plus]
    · exact absurd h₂.1 (not_lt.mpr h₁.1)
    · exact absurd h₁.1 (not_lt.mpr h₂.1)
  · exact h₁.2.symm.trans h₂.2

/-- The 6 cells cover `Finset.univ : Finset (Fin D)`. -/
theorem biUnion_cell (v w : Fin D → Bool) (k : ℕ) (j : Fin D) :
    Finset.univ.biUnion (cell v w k j) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cell, iff_true]
  by_cases h : circShift D k i ≤ j
  · exact ⟨(.minus, locVec v w i), by simp [h], rfl⟩
  · exact ⟨(.plus, locVec v w i), by simp [lt_of_not_ge h], rfl⟩

/-- The sum of all 6 class counts equals `D`. -/
theorem sum_classCounts (v w : Fin D → Bool) (k : ℕ) (j : Fin D) :
    ∑ c : Side × LocType, classCounts v w k j c = D := by
  have h := Finset.card_biUnion (pairwiseDisjoint_cell v w k j)
  rw [biUnion_cell, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- For each location type `q`, `n_{-,q}(j) + n_{+,q}(j) = |\mathcal B_q|`. -/
theorem classCounts_minus_add_plus (v w : Fin D → Bool) (k : ℕ) (j : Fin D) (q : LocType) :
    classCounts v w k j (.minus, q) + classCounts v w k j (.plus, q) = (locSet v w q).card := by
  have hdisj : Disjoint (cell v w k j (.minus, q)) (cell v w k j (.plus, q)) :=
    pairwiseDisjoint_cell v w k j (Finset.mem_univ _) (Finset.mem_univ _) (by simp)
  have hunion : cell v w k j (.minus, q) ∪ cell v w k j (.plus, q) = locSet v w q := by
    ext i
    simp only [Finset.mem_union, mem_cell, mem_region_minus, mem_region_plus, mem_locSet]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hle : circShift D k i ≤ j
      · exact Or.inl ⟨hle, h⟩
      · exact Or.inr ⟨lt_of_not_ge hle, h⟩
  rw [classCounts, classCounts, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Cardinality of `\mathcal{A}_-(j)` is `j + 1` (1-based index `j`). -/
theorem card_region_minus (k : ℕ) (j : Fin D) : (region k j .minus).card = j.val + 1 := by
  have hbij : (region k j .minus).card = (Finset.univ.filter fun m : Fin D ↦ m ≤ j).card := by
    refine Finset.card_bij (fun i _ ↦ circShift D k i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_region_minus] at hi ⊢
      exact hi
    · intro _ _ _ _ h; exact (circShift D k).injective h
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact ⟨(circShift D k).symm m, by simp [hm], by simp⟩
  rw [hbij]
  have hIic : (Finset.univ.filter fun m : Fin D ↦ m ≤ j) = Finset.Iic j := by
    ext m; simp
  rw [hIic, Fin.card_Iic]

/-- Cardinality of `\mathcal{A}_+(j)` is `D - (j + 1)`. -/
theorem card_region_plus (k : ℕ) (j : Fin D) : (region k j .plus).card = D - (j.val + 1) := by
  have hdisj : Disjoint (region k j .minus) (region k j .plus) := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    rw [mem_region_minus] at h₁; rw [mem_region_plus] at h₂
    exact not_lt_of_ge h₁ h₂
  have hunion : region k j .minus ∪ region k j .plus = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_region_minus, mem_region_plus, Finset.mem_univ, iff_true]
    exact le_or_gt _ _
  have hsum : (region k j .minus).card + (region k j .plus).card = D := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_region_minus] at hsum
  omega

/-- Sum of `n_{+,q}(j)` over `q` equals `D - (j + 1)`. -/
theorem sum_classCounts_plus (v w : Fin D → Bool) (k : ℕ) (j : Fin D) :
    ∑ q : LocType, classCounts v w k j (.plus, q) = D - (j.val + 1) := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset LocType)
      (fun q ↦ cell v w k j (.plus, q)) := by
    intro q₁ _ q₂ _ hq
    exact pairwiseDisjoint_cell v w k j (Finset.mem_univ _) (Finset.mem_univ _) (by simp [hq])
  have hunion : Finset.univ.biUnion (fun q ↦ cell v w k j (.plus, q)) = region k j .plus := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cell]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨locVec v w i, h, rfl⟩⟩
  have h := Finset.card_biUnion hdisj
  rw [hunion, card_region_plus] at h
  exact h.symm

/-- The domain `\Theta_j` of valid hypergeometric count vectors `Z = (z_{-,q}, z_{+,q})`
summing to `D - f` with `0 \le z_c \le n_c(j)` (`main.tex:286`). -/
def thetaDomain (v w : Fin D → Bool) (k : ℕ) (j : Fin D) : Finset (Side × LocType → ℕ) :=
  (Finset.piAntidiag Finset.univ (D - unionCard v w)).filter
    fun z ↦ ∀ c, z c ≤ classCounts v w k j c

/-- Membership in `thetaDomain v w k j`. -/
theorem mem_thetaDomain {v w : Fin D → Bool} {k : ℕ} {j : Fin D} {z : Side × LocType → ℕ} :
    z ∈ thetaDomain v w k j ↔
      (∑ c, z c = D - unionCard v w) ∧ ∀ c, z c ≤ classCounts v w k j c := by
  simp [thetaDomain, Finset.mem_piAntidiag]

/-- The 6-class multivariate hypergeometric probability `P_j(Z)` (`main.tex:286`), defined
directly via `TauCeti.Probability.multivariateHypergeometricMeasure`. -/
noncomputable def hyperProb (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) : ℝ :=
  (TauCeti.Probability.multivariateHypergeometricMeasure
    (classCounts v w k j) (D - unionCard v w)).real {z}

/-- Explicit binomial product formula for `hyperProb` on `z ∈ thetaDomain`. -/
theorem hyperProb_eq_of_mem {v w : Fin D → Bool} {k : ℕ} {j : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j) :
    hyperProb v w k j z =
      (∏ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ)) /
        (D.choose (D - unionCard v w) : ℝ) := by
  rw [hyperProb, TauCeti.Probability.multivariateHypergeometricMeasure_real_singleton,
    ite_eq_left (mem_thetaDomain.mp hz).1, sum_classCounts]

/-- `b_0 = \sum_{q=1}^3 z_{+,q}` (`main.tex:297`). -/
def bZero (z : Side × LocType → ℕ) : ℕ :=
  ∑ q : LocType, z (.plus, q)

/-- Evaluation equation for `bZero`. -/
theorem bZero_eq (z : Side × LocType → ℕ) :
    bZero z = ∑ q : LocType, z (.plus, q) := by
  rfl

/-- `bZero z` is at most `D - (j + 1)` on `thetaDomain`. -/
theorem bZero_le_of_mem {v w : Fin D → Bool} {k : ℕ} {j : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j) :
    bZero z ≤ D - (j.val + 1) := by
  rw [bZero, ← sum_classCounts_plus v w k j]
  exact Finset.sum_le_sum fun q _ ↦ (mem_thetaDomain.mp hz).2 (.plus, q)

/-- Remaining counts `r_1 = a - z_{-,1} - z_{+,1}`, `r_2 = f - a - z_{-,2} - z_{+,2}`,
`r_3 = D - f - z_{-,3} - z_{+,3}` (`main.tex:297`). -/
def remCount (v w : Fin D → Bool) (z : Side × LocType → ℕ) (q : LocType) : ℕ :=
  (locSet v w q).card - (z (.minus, q) + z (.plus, q))

/-- Evaluation equation for `remCount`. -/
theorem remCount_eq (v w : Fin D → Bool) (z : Side × LocType → ℕ) (q : LocType) :
    remCount v w z q = (locSet v w q).card - (z (.minus, q) + z (.plus, q)) := by
  rfl

/-- Explicit values of `remCount` for `O`, `X`, `dash`. -/
theorem remCount_O (v w : Fin D → Bool) (z : Side × LocType → ℕ) :
    remCount v w z .O = commonCard v w - (z (.minus, .O) + z (.plus, .O)) := by
  simp [remCount]

/-- Explicit value of `remCount` for `X`. -/
theorem remCount_X (v w : Fin D → Bool) (z : Side × LocType → ℕ) :
    remCount v w z .X = (unionCard v w - commonCard v w) - (z (.minus, .X) + z (.plus, .X)) := by
  simp [remCount]

/-- Explicit value of `remCount` for `dash`. -/
theorem remCount_dash (v w : Fin D → Bool) (z : Side × LocType → ℕ) :
    remCount v w z .dash = (D - unionCard v w) - (z (.minus, .dash) + z (.plus, .dash)) := by
  simp [remCount]

/-- `J^* = (a - r_1) / (f - r_1 - r_2)` (`main.tex:292`). -/
noncomputable def jStar (v w : Fin D → Bool) (z : Side × LocType → ℕ) : ℝ :=
  ((commonCard v w - remCount v w z .O : ℕ) : ℝ) /
    ((unionCard v w - remCount v w z .O - remCount v w z .X : ℕ) : ℝ)

/-- Evaluation equation for `jStar`. -/
theorem jStar_eq (v w : Fin D → Bool) (z : Side × LocType → ℕ) :
    jStar v w z =
      ((commonCard v w - remCount v w z .O : ℕ) : ℝ) /
        ((unionCard v w - remCount v w z .O - remCount v w z .X : ℕ) : ℝ) := by
  rfl

/-- `\tilde P_1 = \tilde P_2` and `\tilde P_3` (`main.tex:294`). -/
noncomputable def tildeP (v w : Fin D → Bool) (j : Fin D) (z : Side × LocType → ℕ)
    (q : LocType) : ℝ :=
  let r₁ := remCount v w z .O
  let r₂ := remCount v w z .X
  let r₃ := remCount v w z .dash
  let b₀ := bZero z
  let remPos := D - (j.val + 1) - b₀
  let f := unionCard v w
  match q with
  | .O | .X =>
    (1 / ((r₁ + r₂ : ℕ) : ℝ)) *
      (((b₀.choose r₃ : ℝ) * (remPos.choose (r₁ + r₂ - 1) : ℝ)) /
        (((D - f).choose r₃ : ℝ) * (f.choose (r₁ + r₂) : ℝ)))
  | .dash =>
    (1 / (r₃ : ℝ)) *
      (((b₀.choose (r₃ - 1) : ℝ) * (remPos.choose (r₁ + r₂) : ℝ)) /
        (((D - f).choose r₃ : ℝ) * (f.choose (r₁ + r₂) : ℝ)))

/-- Evaluation of `tildeP` for `LocType.O`. -/
theorem tildeP_O (v w : Fin D → Bool) (j : Fin D) (z : Side × LocType → ℕ) :
    tildeP v w j z .O =
      (1 / ((remCount v w z .O + remCount v w z .X : ℕ) : ℝ)) *
        ((((bZero z).choose (remCount v w z .dash) : ℝ) *
            ((D - (j.val + 1) - bZero z).choose (remCount v w z .O + remCount v w z .X - 1) : ℝ)) /
          ((((D - unionCard v w).choose (remCount v w z .dash) : ℝ) *
            ((unionCard v w).choose (remCount v w z .O + remCount v w z .X) : ℝ)))) := by
  rfl

/-- `tildeP` takes the same value on `LocType.X` as on `LocType.O` (`\tilde P_2 = \tilde P_1`). -/
theorem tildeP_X (v w : Fin D → Bool) (j : Fin D) (z : Side × LocType → ℕ) :
    tildeP v w j z .X = tildeP v w j z .O := by
  rfl

/-- Evaluation of `tildeP` for `LocType.dash`. -/
theorem tildeP_dash (v w : Fin D → Bool) (j : Fin D) (z : Side × LocType → ℕ) :
    tildeP v w j z .dash =
      (1 / ((remCount v w z .dash : ℕ) : ℝ)) *
        ((((bZero z).choose (remCount v w z .dash - 1) : ℝ) *
            ((D - (j.val + 1) - bZero z).choose (remCount v w z .O + remCount v w z .X) : ℝ)) /
          ((((D - unionCard v w).choose (remCount v w z .dash) : ℝ) *
            ((unionCard v w).choose (remCount v w z .O + remCount v w z .X) : ℝ)))) := by
  rfl

/-- `\bar J_q` for `q = 1, 2, 3` (`main.tex:295`). -/
noncomputable def jBar (v w : Fin D → Bool) (j : Fin D) (z : Side × LocType → ℕ)
    (q : LocType) : ℝ :=
  let r₁ := remCount v w z .O
  let r₂ := remCount v w z .X
  let remPos := D - (j.val + 1) - bZero z
  match q with
  | .O =>
    ((r₁ - 1 : ℕ) : ℝ) / (remPos : ℝ) +
      (1 - ((r₁ + r₂ - 1 : ℕ) : ℝ) / (remPos : ℝ)) * jStar v w z
  | .X =>
    (r₁ : ℝ) / (remPos : ℝ) +
      (1 - ((r₁ + r₂ - 1 : ℕ) : ℝ) / (remPos : ℝ)) * jStar v w z
  | .dash =>
    (r₁ : ℝ) / (remPos : ℝ) +
      (1 - ((r₁ + r₂ : ℕ) : ℝ) / (remPos : ℝ)) * jStar v w z

/-- Evaluation of `jBar` for `LocType.O`. -/
theorem jBar_O (v w : Fin D → Bool) (j : Fin D) (z : Side × LocType → ℕ) :
    jBar v w j z .O =
      ((remCount v w z .O - 1 : ℕ) : ℝ) / ((D - (j.val + 1) - bZero z : ℕ) : ℝ) +
        (1 - ((remCount v w z .O + remCount v w z .X - 1 : ℕ) : ℝ) /
          ((D - (j.val + 1) - bZero z : ℕ) : ℝ)) * jStar v w z := by
  rfl

/-- Evaluation of `jBar` for `LocType.X`. -/
theorem jBar_X (v w : Fin D → Bool) (j : Fin D) (z : Side × LocType → ℕ) :
    jBar v w j z .X =
      (remCount v w z .O : ℝ) / ((D - (j.val + 1) - bZero z : ℕ) : ℝ) +
        (1 - ((remCount v w z .O + remCount v w z .X - 1 : ℕ) : ℝ) /
          ((D - (j.val + 1) - bZero z : ℕ) : ℝ)) * jStar v w z := by
  rfl

/-- Evaluation of `jBar` for `LocType.dash`. -/
theorem jBar_dash (v w : Fin D → Bool) (j : Fin D) (z : Side × LocType → ℕ) :
    jBar v w j z .dash =
      (remCount v w z .O : ℝ) / ((D - (j.val + 1) - bZero z : ℕ) : ℝ) +
        (1 - ((remCount v w z .O + remCount v w z .X : ℕ) : ℝ) /
          ((D - (j.val + 1) - bZero z : ℕ) : ℝ)) * jStar v w z := by
  rfl

/-- Indicator `\mathbbm{1}^\#_p = \mathbbm{1}\{j^\# \in \mathcal B_p\}` (`main.tex:286`). -/
def indHash (v w : Fin D → Bool) (k : ℕ) (j : Fin D) (p : LocType) : ℝ :=
  if (circShift D k).symm j ∈ locSet v w p then 1 else 0

/-- Evaluation equation for `indHash`. -/
theorem indHash_eq (v w : Fin D → Bool) (k : ℕ) (j : Fin D) (p : LocType) :
    indHash v w k j p = if (circShift D k).symm j ∈ locSet v w p then 1 else 0 := by
  rfl

/-- First (`j < i^*`) summand of `\Psi_q(j)` (`main.tex:289`). -/
noncomputable def psiLtTerm (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) (q : LocType) : ℝ :=
  ∑ _i ∈ (locSet v w q).filter (fun i ↦ j < circShift D k i),
    (∑ p : LocType, indHash v w k j p *
      (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ) +
        (if q = .dash then (1 : ℝ) else 0) *
          (2 * ((z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ)) - 1))) *
      (1 - (z (.plus, q) : ℝ) / (classCounts v w k j (.plus, q) : ℝ)) *
      tildeP v w j z q * jBar v w j z q

/-- Evaluation equation for `psiLtTerm`. -/
theorem psiLtTerm_eq (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) (q : LocType) :
    psiLtTerm v w k j z q =
      ∑ _i ∈ (locSet v w q).filter (fun i ↦ j < circShift D k i),
        (∑ p : LocType, indHash v w k j p *
          (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ) +
            (if q = .dash then (1 : ℝ) else 0) *
              (2 * ((z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ)) - 1))) *
          (1 - (z (.plus, q) : ℝ) / (classCounts v w k j (.plus, q) : ℝ)) *
          tildeP v w j z q * jBar v w j z q := by
  rfl

/-- Repaired second (`j > i^*`) summand of `\Psi_q(j)` (Appendix A Eq. `\ref{thm4-1>}`,
`\ref{thm4-2>}`, and `\ref{thm4-3>}`, `main.tex:912, 936, 964`). -/
noncomputable def psiGtTerm (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) (q : LocType) : ℝ :=
  ∑ _i ∈ (locSet v w q).filter (fun i ↦ circShift D k i < j),
    (match q with
    | .O | .X =>
      indHash v w k j q *
        (1 - (z (.minus, q) : ℝ) / (classCounts v w k j (.minus, q) : ℝ)) *
        (1 - (z (.minus, q) : ℝ) / ((classCounts v w k j (.minus, q) - 1 : ℕ) : ℝ)) +
      ∑ p ∈ Finset.univ.filter (· ≠ q),
        indHash v w k j p *
          (1 - (z (.minus, q) : ℝ) / (classCounts v w k j (.minus, q) : ℝ)) *
          (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))
    | .dash =>
      indHash v w k j .dash *
        ((z (.minus, .dash) : ℝ) / (classCounts v w k j (.minus, .dash) : ℝ)) *
        (((classCounts v w k j (.minus, .dash) - z (.minus, .dash) : ℕ) : ℝ) /
          ((classCounts v w k j (.minus, .dash) - 1 : ℕ) : ℝ)) +
      (1 - (z (.minus, .dash) : ℝ) / (classCounts v w k j (.minus, .dash) : ℝ)) *
        ∑ p ∈ Finset.univ.filter (· ≠ LocType.dash),
          indHash v w k j p *
            ((z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))) *
      tildeP v w j z q * jStar v w z

/-- Evaluation of `psiGtTerm` when `q ≠ .dash`. -/
theorem psiGtTerm_of_ne_dash (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) {q : LocType} (hq : q ≠ .dash) :
    psiGtTerm v w k j z q =
      ∑ _i ∈ (locSet v w q).filter (fun i ↦ circShift D k i < j),
        (indHash v w k j q *
          (1 - (z (.minus, q) : ℝ) / (classCounts v w k j (.minus, q) : ℝ)) *
          (1 - (z (.minus, q) : ℝ) / ((classCounts v w k j (.minus, q) - 1 : ℕ) : ℝ)) +
        ∑ p ∈ Finset.univ.filter (· ≠ q),
          indHash v w k j p *
            (1 - (z (.minus, q) : ℝ) / (classCounts v w k j (.minus, q) : ℝ)) *
            (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))) *
          tildeP v w j z q * jStar v w z := by
  cases q with
  | O => rfl
  | X => rfl
  | dash => exact absurd rfl hq

/-- Evaluation of `psiGtTerm` when `q = .dash`. -/
theorem psiGtTerm_dash (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) :
    psiGtTerm v w k j z .dash =
      ∑ _i ∈ (locSet v w .dash).filter (fun i ↦ circShift D k i < j),
        (indHash v w k j .dash *
          ((z (.minus, .dash) : ℝ) / (classCounts v w k j (.minus, .dash) : ℝ)) *
          (((classCounts v w k j (.minus, .dash) - z (.minus, .dash) : ℕ) : ℝ) /
            ((classCounts v w k j (.minus, .dash) - 1 : ℕ) : ℝ)) +
        (1 - (z (.minus, .dash) : ℝ) / (classCounts v w k j (.minus, .dash) : ℝ)) *
          ∑ p ∈ Finset.univ.filter (· ≠ LocType.dash),
            indHash v w k j p *
              ((z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))) *
          tildeP v w j z .dash * jStar v w z := by
  rfl

/-- Repaired `\Psi_q(j)` combining `j < i^*` and `j > i^*`. -/
noncomputable def psi (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) (q : LocType) : ℝ :=
  psiLtTerm v w k j z q + psiGtTerm v w k j z q

/-- Evaluation equation for `psi`. -/
theorem psi_eq (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) (q : LocType) :
    psi v w k j z q = psiLtTerm v w k j z q + psiGtTerm v w k j z q := by
  rfl

/-- Repaired Case 1b (`j = i^*`, `i \in \mathcal B_1`) contribution
(Appendix A Eq. `\ref{thm4-1=}`, `main.tex:897`). -/
noncomputable def case1bTerm (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) : ℝ :=
  ∑ _i ∈ (locSet v w .O).filter (fun i ↦ j = circShift D k i),
    (1 - (z (.minus, .O) : ℝ) / (classCounts v w k j (.minus, .O) : ℝ)) *
      tildeP v w j z .O

/-- Evaluation equation for `case1bTerm`. -/
theorem case1bTerm_eq (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) :
    case1bTerm v w k j z =
      ∑ _i ∈ (locSet v w .O).filter (fun i ↦ j = circShift D k i),
        (1 - (z (.minus, .O) : ℝ) / (classCounts v w k j (.minus, .O) : ℝ)) *
          tildeP v w j z .O := by
  rfl

/-- The repaired right-hand side of Theorem 3.1 (``). -/
noncomputable def theoremMeanM2RHS (v w : Fin D → Bool) (k : ℕ) : ℝ :=
  ∑ j : Fin D, ∑ z ∈ thetaDomain v w k j,
    hyperProb v w k j z * ((∑ q : LocType, psi v w k j z q) + case1bTerm v w k j z)

/-- Evaluation equation for `theoremMeanM2RHS`. -/
theorem theoremMeanM2RHS_eq (v w : Fin D → Bool) (k : ℕ) :
    theoremMeanM2RHS v w k =
      ∑ j : Fin D, ∑ z ∈ thetaDomain v w k j,
        hyperProb v w k j z * ((∑ q : LocType, psi v w k j z q) + case1bTerm v w k j z) := by
  rfl

/-- Literal second (`j > i^*`) summand from `main.tex:290` (uniformly applying the `q \in \{1,2\}`
expression to `q = 3` as well). -/
noncomputable def psiGtTermLiteral (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) (q : LocType) : ℝ :=
  ∑ _i ∈ (locSet v w q).filter (fun i ↦ circShift D k i < j),
    (indHash v w k j q *
      (1 - (z (.minus, q) : ℝ) / (classCounts v w k j (.minus, q) : ℝ)) *
      (1 - (z (.minus, q) : ℝ) / ((classCounts v w k j (.minus, q) - 1 : ℕ) : ℝ)) +
    ∑ p ∈ Finset.univ.filter (· ≠ q),
      indHash v w k j p *
        (1 - (z (.minus, q) : ℝ) / (classCounts v w k j (.minus, q) : ℝ)) *
        (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))) *
      tildeP v w j z q * jStar v w z

/-- Evaluation equation for `psiGtTermLiteral`. -/
theorem psiGtTermLiteral_eq (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) (q : LocType) :
    psiGtTermLiteral v w k j z q =
      ∑ _i ∈ (locSet v w q).filter (fun i ↦ circShift D k i < j),
        (indHash v w k j q *
          (1 - (z (.minus, q) : ℝ) / (classCounts v w k j (.minus, q) : ℝ)) *
          (1 - (z (.minus, q) : ℝ) / ((classCounts v w k j (.minus, q) - 1 : ℕ) : ℝ)) +
        ∑ p ∈ Finset.univ.filter (· ≠ q),
          indHash v w k j p *
            (1 - (z (.minus, q) : ℝ) / (classCounts v w k j (.minus, q) : ℝ)) *
            (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))) *
          tildeP v w j z q * jStar v w z := by
  rfl

/-- Literal `\Psi_q(j)` from `main.tex:289-290`. -/
noncomputable def psiLiteral (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) (q : LocType) : ℝ :=
  psiLtTerm v w k j z q + psiGtTermLiteral v w k j z q

/-- Evaluation equation for `psiLiteral`. -/
theorem psiLiteral_eq (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) (q : LocType) :
    psiLiteral v w k j z q = psiLtTerm v w k j z q + psiGtTermLiteral v w k j z q := by
  rfl

/-- Literal right-hand side of Theorem 3.1 as printed in `main.tex:284-291` (omitting `j = i^*`
on the final sum and using `psiLiteral` for `q = 3`). -/
noncomputable def theoremMeanM2LiteralRHS (v w : Fin D → Bool) (k : ℕ) : ℝ :=
  ∑ j : Fin D, ∑ z ∈ thetaDomain v w k j,
    hyperProb v w k j z *
      ((∑ q : LocType, psiLiteral v w k j z q) +
        ∑ i ∈ locSet v w .O,
          (1 - (z (.minus, .O) : ℝ) / (classCounts v w k (circShift D k i) (.minus, .O) : ℝ)) *
            tildeP v w j z .O)

/-- Evaluation equation for `theoremMeanM2LiteralRHS`. -/
theorem theoremMeanM2LiteralRHS_eq (v w : Fin D → Bool) (k : ℕ) :
    theoremMeanM2LiteralRHS v w k =
      ∑ j : Fin D, ∑ z ∈ thetaDomain v w k j,
        hyperProb v w k j z *
          ((∑ q : LocType, psiLiteral v w k j z q) +
            ∑ i ∈ locSet v w .O,
              (1 - (z (.minus, .O) : ℝ) /
                  (classCounts v w k (circShift D k i) (.minus, .O) : ℝ)) *
                tildeP v w j z .O) := by
  rfl

/-- Partially repaired right-hand side of Theorem 3.1 (restoring `j = i^*` in Case 1b, while
retaining the literal `q = 3` branch of `main.tex:290`). -/
noncomputable def theoremMeanM2Case1bOnlyRHS (v w : Fin D → Bool) (k : ℕ) : ℝ :=
  ∑ j : Fin D, ∑ z ∈ thetaDomain v w k j,
    hyperProb v w k j z * ((∑ q : LocType, psiLiteral v w k j z q) + case1bTerm v w k j z)

/-- Evaluation equation for `theoremMeanM2Case1bOnlyRHS`. -/
theorem theoremMeanM2Case1bOnlyRHS_eq (v w : Fin D → Bool) (k : ℕ) :
    theoremMeanM2Case1bOnlyRHS v w k =
      ∑ j : Fin D, ∑ z ∈ thetaDomain v w k j,
        hyperProb v w k j z * ((∑ q : LocType, psiLiteral v w k j z q) + case1bTerm v w k j z) := by
  rfl

end FormulaDefs

section CountingHelpers

/-- Number of bijections `e : A ≃ B` between finite types of equal cardinality `n` that map
a given subset `U ⊆ A` into a given subset `T ⊆ B`:
equals `|T|.choose |U| * |U|! * (n - |U|)!`. -/
theorem card_equiv_maps_subset {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β)
    (U : Finset α) (T : Finset β) :
    (Finset.univ.filter fun e : α ≃ β ↦ ∀ u ∈ U, e u ∈ T).card =
      T.card.choose U.card * U.card.factorial * (Fintype.card α - U.card).factorial := by
  classical
  let E := Finset.univ.filter fun e : α ≃ β ↦ ∀ u ∈ U, e u ∈ T
  let img : (α ≃ β) → Finset β := fun e ↦ U.map e.toEmbedding
  let fib : Finset β → Finset (α ≃ β) := fun W ↦ Finset.univ.filter fun e : α ≃ β ↦ img e = W
  have hcover : E = (T.powersetCard U.card).biUnion fib := by
    ext e
    simp only [E, fib, img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard]
    constructor
    · intro h
      refine ⟨U.map e.toEmbedding, ⟨?_, Finset.card_map _⟩, rfl⟩
      intro b hb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hb
      exact h u hu
    · rintro ⟨W, ⟨hWT, _⟩, rfl⟩ u hu
      exact hWT (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
  have hdisj : Set.PairwiseDisjoint (T.powersetCard U.card : Set (Finset β)) fib := by
    intro W₁ _ W₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hfib_card : ∀ W ∈ T.powersetCard U.card,
      (fib W).card = U.card.factorial * (Fintype.card α - U.card).factorial := by
    intro W hW
    have hWcard : W.card = U.card := (Finset.mem_powersetCard.mp hW).2
    let ebij : {e : α ≃ β // img e = W} ≃
        ({a : α // a ∈ U} ≃ {b : β // b ∈ W}) × ({a : α // a ∉ U} ≃ {b : β // b ∉ W}) :=
      { toFun := fun ⟨e, he⟩ ↦
          ( { toFun := fun ⟨a, ha⟩ ↦ ⟨e a, he ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
              invFun := fun ⟨b, hb⟩ ↦
                ⟨e.symm b, by
                  have hb' : b ∈ U.map e.toEmbedding := by
                    change U.map e.toEmbedding = W at he
                    rwa [he]
                  obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp hb'
                  have : e.symm b = a := by
                    simpa [Equiv.toEmbedding_apply] using (congrArg e.symm hab).symm
                  rwa [this]⟩
              left_inv := fun ⟨a, _⟩ ↦ by simp
              right_inv := fun ⟨b, _⟩ ↦ by simp },
            { toFun := fun ⟨a, ha⟩ ↦
                ⟨e a, fun hWmem ↦ by
                  have hb' : e a ∈ U.map e.toEmbedding := by
                    change U.map e.toEmbedding = W at he
                    rwa [he]
                  obtain ⟨u, hu, hua⟩ := Finset.mem_map.mp hb'
                  exact ha (e.injective hua ▸ hu)⟩
              invFun := fun ⟨b, hb⟩ ↦
                ⟨e.symm b, fun hUmem ↦
                  hb (he ▸ Finset.mem_map.mpr ⟨e.symm b, hUmem, by simp⟩)⟩
              left_inv := fun ⟨a, _⟩ ↦ by simp
              right_inv := fun ⟨b, _⟩ ↦ by simp } )
        invFun := fun ⟨e₁, e₂⟩ ↦
          ⟨ (Equiv.sumCompl (· ∈ U)).symm.trans
              ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ W))),
            by
              ext b
              simp only [img, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.trans_apply]
              constructor
              · rintro ⟨a, ha, rfl⟩
                simp only [Equiv.sumCompl_symm_apply_of_pos ha, Equiv.sumCongr_apply,
                  Sum.map_inl, Equiv.sumCompl_apply_inl]
                exact (e₁ ⟨a, ha⟩).2
              · intro hb
                refine ⟨(e₁.symm ⟨b, hb⟩).1, (e₁.symm ⟨b, hb⟩).2, ?_⟩
                simp only [Equiv.sumCompl_symm_apply_of_pos (e₁.symm ⟨b, hb⟩).2,
                  Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl,
                  Subtype.coe_eta, Equiv.apply_symm_apply] ⟩
        left_inv := fun ⟨e, he⟩ ↦ by
          ext a
          by_cases ha : a ∈ U <;> simp [ha]
        right_inv := fun ⟨e₁, e₂⟩ ↦
          Prod.ext (by ext ⟨a, ha⟩; simp) (by ext ⟨a, ha⟩; simp) }
    have h1 : (fib W).card = Fintype.card {e : α ≃ β // img e = W} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr ebij, Fintype.card_prod]
    have hc1 : Fintype.card {a : α // a ∈ U} = U.card := Fintype.card_coe U
    have hc2 : Fintype.card {b : β // b ∈ W} = U.card := by rw [Fintype.card_coe, hWcard]
    have hc3 : Fintype.card {a : α // a ∉ U} = Fintype.card α - U.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hc4 : Fintype.card {b : β // b ∉ W} = Fintype.card α - U.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hWcard]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hc1.trans hc2.symm)),
      Fintype.card_equiv (Fintype.equivOfCardEq (hc3.trans hc4.symm)), hc1, hc3]
  change E.card = _
  rw [hcover, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card,
    Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_assoc]

/-- Number of bijections `e : α ≃ β` sending `a₀ ↦ b₀` and mapping `U ⊆ α \ {a₀}` into
`T ⊆ β \ {b₀}`. -/
theorem card_equiv_fix_and_maps_subset {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β)
    (a₀ : α) (b₀ : β) (U : Finset α) (T : Finset β)
    (haU : a₀ ∉ U) (hbT : b₀ ∉ T) :
    (Finset.univ.filter fun e : α ≃ β ↦ e a₀ = b₀ ∧ ∀ u ∈ U, e u ∈ T).card =
      T.card.choose U.card * U.card.factorial * (Fintype.card α - 1 - U.card).factorial := by
  classical
  let α' := {a : α // a ≠ a₀}
  let β' := {b : β // b ≠ b₀}
  let U' : Finset α' := U.subtype (· ≠ a₀)
  let T' : Finset β' := T.subtype (· ≠ b₀)
  have hU'card : U'.card = U.card := by
    have hfilt : U.filter (· ≠ a₀) = U := Finset.filter_true_of_mem fun x hx h ↦ haU (h ▸ hx)
    rw [Finset.card_subtype, hfilt]
  have hT'card : T'.card = T.card := by
    have hfilt : T.filter (· ≠ b₀) = T := Finset.filter_true_of_mem fun x hx h ↦ hbT (h ▸ hx)
    rw [Finset.card_subtype, hfilt]
  have hα'card : Fintype.card α' = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hβ'card : Fintype.card β' = Fintype.card β - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hbij : (Finset.univ.filter fun e : α ≃ β ↦ e a₀ = b₀ ∧ ∀ u ∈ U, e u ∈ T).card =
      (Finset.univ.filter fun e' : α' ≃ β' ↦ ∀ u ∈ U', e' u ∈ T').card := by
    refine Finset.card_bij'
      (fun e he ↦
        { toFun := fun ⟨a, ha⟩ ↦
            ⟨e a, fun h ↦ ha (e.injective (h.trans (Finset.mem_filter.mp he).2.1.symm))⟩
          invFun := fun ⟨b, hb⟩ ↦
            ⟨e.symm b, fun h ↦ hb (by rw [← (Finset.mem_filter.mp he).2.1, ← h,
              Equiv.apply_symm_apply])⟩
          left_inv := fun ⟨a, _⟩ ↦ by simp
          right_inv := fun ⟨b, _⟩ ↦ by simp })
      (fun e' _ ↦
        { toFun := fun a ↦ if ha : a = a₀ then b₀ else (e' ⟨a, ha⟩).1
          invFun := fun b ↦ if hb : b = b₀ then a₀ else (e'.symm ⟨b, hb⟩).1
          left_inv := fun a ↦ by
            by_cases ha : a = a₀
            · subst ha; simp
            · simp only [ha, ↓reduceDIte, (e' ⟨a, ha⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
          right_inv := fun b ↦ by
            by_cases hb : b = b₀
            · subst hb; simp
            · simp only [hb, ↓reduceDIte, (e'.symm ⟨b, hb⟩).2, Subtype.coe_eta,
                Equiv.apply_symm_apply] })
      ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rintro ⟨u, hu⟩ huU
      exact Finset.mem_subtype.mpr (he.2 u (Finset.mem_subtype.mp huU))
    · intro e' he'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      refine ⟨by simp, fun u hu ↦ ?_⟩
      have hne : u ≠ a₀ := fun h ↦ haU (h ▸ hu)
      simp only [Equiv.coe_fn_mk, hne, ↓reduceDIte]
      exact (Finset.mem_subtype.mp (he' ⟨u, hne⟩ (Finset.mem_subtype.mpr hu)))
    · intro e he
      ext a
      by_cases ha : a = a₀
      · subst ha; simp [(Finset.mem_filter.mp he).2.1]
      · simp [ha]
    · intro e' _
      ext ⟨a, ha⟩
      simp [ha]
  rw [hbij, card_equiv_maps_subset (by omega : Fintype.card α' = Fintype.card β') U' T',
    hU'card, hT'card, hα'card]

/-- Cardinality of `z`-subsets of `S` avoiding a given element `x ∈ S`. -/
theorem card_powersetCard_notMem {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∈ S) (z : ℕ) :
    ((S.powersetCard z).filter fun C ↦ x ∉ C).card = (S.card - 1).choose z := by
  have heq : (S.powersetCard z).filter (fun C ↦ x ∉ C) = (S.erase x).powersetCard z := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

/-- Cardinality of `z`-subsets of `S` containing a given element `x ∈ S`. -/
theorem card_powersetCard_mem {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∈ S) (z : ℕ) :
    ((S.powersetCard z).filter fun C ↦ x ∈ C).card =
      if z = 0 then 0 else (S.card - 1).choose (z - 1) := by
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, Finset.powersetCard_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact Finset.notMem_empty x
  · simp only [hz, ↓reduceIte]
    have hbij : ((S.powersetCard z).filter fun C ↦ x ∈ C).card =
        ((S.erase x).powersetCard (z - 1)).card := by
      refine Finset.card_bij' (fun C _ ↦ C.erase x) (fun C' _ ↦ insert x C') ?_ ?_ ?_ ?_
      · intro C hC
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hC
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase x hC.1.1, by rw [Finset.card_erase_of_mem hC.2, hC.1.2]⟩
      · intro C' hC'
        rw [Finset.mem_powersetCard] at hC'
        have hxC' : x ∉ C' := fun h ↦ (Finset.notMem_erase x S) (hC'.1 h)
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hx, hC'.1.trans (Finset.erase_subset x S)⟩, ?_⟩,
          Finset.mem_insert_self x C'⟩
        rw [Finset.card_insert_of_notMem hxC', hC'.2]
        omega
      · intro C hC
        exact Finset.insert_erase (Finset.mem_filter.mp hC).2
      · intro C' hC'
        have hxC' : x ∉ C' := fun h ↦
          (Finset.notMem_erase x S) ((Finset.mem_powersetCard.mp hC').1 h)
        exact Finset.erase_insert hxC'
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]

/-- Real fraction of `z`-subsets of an `n`-element set avoiding a fixed element. -/
theorem choose_sub_one_div_choose {n z : ℕ} (hn : 0 < n) (hzn : z ≤ n) :
    (((n - 1).choose z : ℝ)) / ((n.choose z : ℝ)) = 1 - (z : ℝ) / (n : ℝ) := by
  have hchoose_pos : 0 < n.choose z := Nat.choose_pos hzn
  have hchoose_ne : (n.choose z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hid : (n - 1).choose z * n = (n - z) * n.choose z := by
    by_cases hzm : z ≤ n - 1
    · have h1 := Nat.choose_mul_factorial_mul_factorial hzn
      have h2 := Nat.choose_mul_factorial_mul_factorial hzm
      have hfac_n : n.factorial = n * (n - 1).factorial := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      have hfac_sub : (n - z).factorial = (n - z) * (n - 1 - z).factorial := by
        have hsub : n - z = (n - 1 - z) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
      have hmul : (n - 1).choose z * n * z.factorial * (n - 1 - z).factorial =
          (n - z) * n.choose z * z.factorial * (n - 1 - z).factorial := by
        calc
          (n - 1).choose z * n * z.factorial * (n - 1 - z).factorial
            = n * ((n - 1).choose z * z.factorial * (n - 1 - z).factorial) := by ring
          _ = n * (n - 1).factorial := by rw [h2]
          _ = n.factorial := hfac_n.symm
          _ = n.choose z * z.factorial * (n - z).factorial := h1.symm
          _ = (n - z) * n.choose z * z.factorial * (n - 1 - z).factorial := by
            rw [hfac_sub]; ring
      have hpos : 0 < z.factorial * (n - 1 - z).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    · have hzeq : z = n := by omega
      rw [hzeq, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n), zero_mul, Nat.sub_self, zero_mul]
  have hidR : ((n - 1).choose z : ℝ) * (n : ℝ) = ((n : ℝ) - (z : ℝ)) * (n.choose z : ℝ) := by
    have : ((n - 1).choose z : ℝ) * (n : ℝ) = ((n - z : ℕ) : ℝ) * (n.choose z : ℝ) := by
      exact_mod_cast hid
    rw [this, Nat.cast_sub hzn]
  field_simp [hchoose_ne, hn_ne]
  linarith

/-- Real fraction of `z`-subsets of an `n`-element set containing a fixed element. -/
theorem choose_sub_one_sub_one_div_choose {n z : ℕ} (hn : 0 < n) (hzn : z ≤ n) :
    ((if z = 0 then (0 : ℕ) else (n - 1).choose (z - 1)) : ℝ) / ((n.choose z : ℝ)) =
      (z : ℝ) / (n : ℝ) := by
  have hchoose_pos : 0 < n.choose z := Nat.choose_pos hzn
  have hchoose_ne : (n.choose z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hchoose_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    have hzm : z - 1 ≤ n - 1 := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hzn
    have h2 := Nat.choose_mul_factorial_mul_factorial hzm
    have hsub : n - 1 - (z - 1) = n - z := by omega
    rw [hsub] at h2
    have hfac_n : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hfac_z : z.factorial = z * (z - 1).factorial := by
      cases z with
      | zero => exact absurd rfl hz
      | succ k => simp [Nat.factorial_succ]
    have hmul : (n - 1).choose (z - 1) * n * (z - 1).factorial * (n - z).factorial =
        z * n.choose z * (z - 1).factorial * (n - z).factorial := by
      calc
        (n - 1).choose (z - 1) * n * (z - 1).factorial * (n - z).factorial
          = n * ((n - 1).choose (z - 1) * (z - 1).factorial * (n - z).factorial) := by ring
        _ = n * (n - 1).factorial := by rw [h2]
        _ = n.factorial := hfac_n.symm
        _ = n.choose z * z.factorial * (n - z).factorial := h1.symm
        _ = z * n.choose z * (z - 1).factorial * (n - z).factorial := by rw [hfac_z]; ring
    have hpos : 0 < (z - 1).factorial * (n - z).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hid : (n - 1).choose (z - 1) * n = z * n.choose z :=
      Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    have hidR : ((n - 1).choose (z - 1) : ℝ) * (n : ℝ) = (z : ℝ) * (n.choose z : ℝ) := by
      exact_mod_cast hid
    field_simp [hchoose_ne, hn_ne]
    linarith

/-- Real fraction of `z`-subsets of an `n`-element set (`n ≥ 2`) avoiding two distinct elements. -/
theorem choose_sub_two_div_choose {n z : ℕ} (hn : 2 ≤ n) (hzn : z ≤ n) :
    (((n - 2).choose z : ℝ)) / ((n.choose z : ℝ)) =
      (1 - (z : ℝ) / (n : ℝ)) * (1 - (z : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  by_cases hzn1 : z ≤ n - 1
  · have hn0 : 0 < n := by omega
    have hn1 : 0 < n - 1 := by omega
    have h1 := choose_sub_one_div_choose hn0 hzn
    have h2 := choose_sub_one_div_choose hn1 hzn1
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at h2
    have hne1 : ((n - 1).choose z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hzn1).ne'
    calc
      ((n - 2).choose z : ℝ) / (n.choose z : ℝ)
        = (((n - 1).choose z : ℝ) / (n.choose z : ℝ)) *
            (((n - 2).choose z : ℝ) / ((n - 1).choose z : ℝ)) := by
          field_simp [hne1]
      _ = (1 - (z : ℝ) / (n : ℝ)) * (1 - (z : ℝ) / ((n - 1 : ℕ) : ℝ)) := by rw [h1, h2]
  · have hzeq : z = n := by omega
    rw [hzeq]
    have h0 : (n - 2).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h0, Nat.cast_zero, zero_div, div_self hn_ne, sub_self, zero_mul]

/-- Real fraction of `z`-subsets of an `n`-element set (`n ≥ 2`) containing one fixed element
and avoiding a second distinct element. -/
theorem choose_sub_two_sub_one_div_choose {n z : ℕ} (hn : 2 ≤ n) (hzn : z ≤ n) :
    ((if z = 0 then (0 : ℕ) else (n - 2).choose (z - 1)) : ℝ) / ((n.choose z : ℝ)) =
      ((z : ℝ) / (n : ℝ)) * (((n - z : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    have hn0 : 0 < n := by omega
    have hn1 : 0 < n - 1 := by omega
    have hzn1 : z - 1 ≤ n - 1 := by omega
    have h1 := choose_sub_one_sub_one_div_choose hn0 hzn
    simp only [hz, ↓reduceIte] at h1
    have h2 := choose_sub_one_div_choose hn1 hzn1
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub] at h2
    have hne1 : ((n - 1).choose (z - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hzn1).ne'
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2' : 1 - ((z - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) =
        ((n - z : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) := by
      have hz1 : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ z)
      have hn1' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      have hnz : ((n - z : ℕ) : ℝ) = (n : ℝ) - (z : ℝ) := Nat.cast_sub hzn
      rw [hz1, hnz]
      field_simp [hn1_ne]
      linarith
    calc
      ((n - 2).choose (z - 1) : ℝ) / (n.choose z : ℝ)
        = (((n - 1).choose (z - 1) : ℝ) / (n.choose z : ℝ)) *
            (((n - 2).choose (z - 1) : ℝ) / ((n - 1).choose (z - 1) : ℝ)) := by
          field_simp [hne1]
      _ = ((z : ℝ) / (n : ℝ)) * (((n - z : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
          rw [h1, h2, h2']

end CountingHelpers

end Papers.arxiv_2109_04595
