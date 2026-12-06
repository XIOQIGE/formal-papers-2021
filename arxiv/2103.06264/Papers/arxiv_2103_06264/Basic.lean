module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, "A Lattice Linear Predicate
   Parallel Algorithm for the Dynamic Programming Problems", arXiv:2103.06264,
   https://arxiv.org/abs/2103.06264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Background: Lattice-Linear Predicates and the LLP Algorithm

This module formalizes Section 2 (`sec:back`) and Section 3 (`sec:prog`) of Vijay K. Garg,
*A Lattice Linear Predicate Parallel Algorithm for the Dynamic Programming Problems*
(`arXiv:2103.06264`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2103_06264.boxLattice`: the bounded vector lattice `L = [0, T]` in `ι → α`.
* `Papers.arxiv_2103_06264.Forbidden`: forbidden state / index (Definition 1, `main.tex:277`).
* `Papers.arxiv_2103_06264.IsLatticeLinear`: lattice-linear predicate (Definition 2,
  `main.tex:287`).
* `Papers.arxiv_2103_06264.AlphaForbidden`: `α`-forbidden index (Definition 3, `main.tex:298`).
* `Papers.arxiv_2103_06264.llpStep`, `Papers.arxiv_2103_06264.llpRun`,
  `Papers.arxiv_2103_06264.getLeastFeasible`: synchronous parallel LLP algorithm
  (Algorithm 1 `LLP`, `main.tex:313`).
* `Papers.arxiv_2103_06264.AsyncLLPStep`, `Papers.arxiv_2103_06264.AsyncLLPReachable`:
  asynchronous stale-read parallel LLP execution (`main.tex:222–227`).
* `Papers.arxiv_2103_06264.jobSchedulingPred`: job-scheduling predicate (`main.tex:344–351`,
  Fig. 2 `main.tex:419–444`).
* `Papers.arxiv_2103_06264.sumGeOnePred`: non-lattice-linear example (`main.tex:353–360`).

## Main results

* `Papers.arxiv_2103_06264.isLatticeLinear_iff_inf_closed`: equivalence of lattice-linearity
  and meet-closure on finite meet-closed lattices (`main.tex:192`).
* `Papers.arxiv_2103_06264.isLatticeLinear_ge_monotone`,
  `Papers.arxiv_2103_06264.isLatticeLinear_and`,
  `Papers.arxiv_2103_06264.isLatticeLinear_iAll`: Lemma 1 (`lem:basic-LLP`, `main.tex:336–342`).
* `Papers.arxiv_2103_06264.getLeastFeasible_eq_none_iff`,
  `Papers.arxiv_2103_06264.getLeastFeasible_eq_some_iff`,
  `Papers.arxiv_2103_06264.llpRun_terminates_nat`,
  `Papers.arxiv_2103_06264.llpRun_terminates_of_finite`,
  `Papers.arxiv_2103_06264.llpRun_terminates_real_of_step`: correctness and termination of
  Algorithm `LLP` (`main.tex:191, 313–332`).
* `Papers.arxiv_2103_06264.llpRun_not_terminates_real_counterexample`: counterexample showing
  unrestricted real-valued `ValidAdvance` need not terminate without finiteness or a positive
  step lower bound (`main.tex:251, 317`).
* `Papers.arxiv_2103_06264.asyncLLPReachable_le_feasible`,
  `Papers.arxiv_2103_06264.asyncLLPReachable_isLeast_of_not_forbidden`: correctness under
  asynchronous stale reads (`main.tex:222–227`).
* `Papers.arxiv_2103_06264.isLatticeLinear_jobSchedulingPred`,
  `Papers.arxiv_2103_06264.not_isLatticeLinear_sumGeOnePred`: Section 2 examples.
-/

public section

namespace Papers.arxiv_2103_06264

/-! ### Bounded vector lattices and core definitions (Section 2) -/

section Definitions

variable {ι α : Type*}

/-- The bounded product lattice `L = {G : ι → α | 0 ≤ G ∧ G ≤ T}` of vectors between `0` and `T`
with componentwise order (`main.tex:251–252`). -/
@[expose]
def boxLattice [Zero α] [Preorder α] (T : ι → α) : Set (ι → α) :=
  Set.Icc (0 : ι → α) T

/-- Membership characterization for `boxLattice`. -/
theorem mem_boxLattice_iff [Zero α] [Preorder α] {T G : ι → α} :
    G ∈ boxLattice T ↔ (∀ j, (0 : α) ≤ G j) ∧ (∀ j, G j ≤ T j) := by
  simp only [boxLattice, Set.mem_Icc, Pi.le_def, Pi.zero_apply]

/-- The zero vector belongs to `boxLattice T` whenever `0 ≤ T`. -/
theorem zero_mem_boxLattice [Zero α] [Preorder α] {T : ι → α} (hT : (0 : ι → α) ≤ T) :
    (0 : ι → α) ∈ boxLattice T :=
  ⟨le_rfl, hT⟩

/-- `boxLattice T` is closed under componentwise meet. -/
theorem inf_mem_boxLattice [Zero α] [SemilatticeInf α] {T G H : ι → α}
    (hG : G ∈ boxLattice T) (hH : H ∈ boxLattice T) :
    G ⊓ H ∈ boxLattice T :=
  ⟨le_inf hG.1 hH.1, le_trans inf_le_left hG.2⟩

/-- **Definition 1 (Forbidden State, `main.tex:277–281`)**: index `j` is forbidden in `G` with
respect to predicate `B` on `L` if no vector `H ∈ L` with `G ≤ H` and `G j = H j` satisfies `B`. -/
@[expose]
def Forbidden [Preorder α] (L : Set (ι → α)) (B : (ι → α) → Prop) (G : ι → α) (j : ι) : Prop :=
  ∀ H ∈ L, G ≤ H → G j = H j → ¬ B H

/-- **Definition 2 (Lattice-Linear Predicate, `main.tex:287–292`)**: `B` is lattice-linear on `L`
if every `G ∈ L` falsifying `B` has a forbidden index `j`. -/
@[expose]
def IsLatticeLinear [Preorder α] (L : Set (ι → α)) (B : (ι → α) → Prop) : Prop :=
  ∀ G ∈ L, ¬ B G → ∃ j, Forbidden L B G j

/-- **Definition 3 (`α`-forbidden, `main.tex:298–302`)**: for `v > G j`, index `j` is
`v`-forbidden in `G` with respect to `B` on `L` if every `H ∈ L` with `G ≤ H` and `H j < v`
falsifies `B`. -/
@[expose]
def AlphaForbidden [Preorder α] (L : Set (ι → α)) (B : (ι → α) → Prop)
    (G : ι → α) (j : ι) (v : α) : Prop :=
  G j < v ∧ ∀ H ∈ L, G ≤ H → H j < v → ¬ B H

/-- Any `v`-forbidden index is forbidden. -/
theorem AlphaForbidden.forbidden [Preorder α] {L : Set (ι → α)} {B : (ι → α) → Prop}
    {G : ι → α} {j : ι} {v : α} (h : AlphaForbidden L B G j v) :
    Forbidden L B G j := by
  intro H hHL hGH heq
  exact h.2 H hHL hGH (heq ▸ h.1)

/-- If `j` is `v`-forbidden in `G`, then every feasible `H ∈ L` with `G ≤ H` satisfies
`v ≤ H j`. -/
theorem AlphaForbidden.le_of_feasible [LinearOrder α] {L : Set (ι → α)} {B : (ι → α) → Prop}
    {G H : ι → α} {j : ι} {v : α} (h : AlphaForbidden L B G j v)
    (hHL : H ∈ L) (hGH : G ≤ H) (hBH : B H) : v ≤ H j :=
  le_of_not_gt fun hlt => h.2 H hHL hGH hlt hBH

/-- If `G ∈ L` has no forbidden index for a lattice-linear predicate `B`, then `B G` holds. -/
theorem IsLatticeLinear.holds_of_not_forbidden [Preorder α] {L : Set (ι → α)}
    {B : (ι → α) → Prop} (hLL : IsLatticeLinear L B) {G : ι → α} (hGL : G ∈ L)
    (hnf : ∀ j, ¬ Forbidden L B G j) : B G := by
  by_contra hB
  obtain ⟨j, hj⟩ := hLL G hGL hB
  exact hnf j hj

/-- Any lattice-linear predicate is closed under binary meets whenever `α` is linearly ordered and
`L` is meet-closed (`main.tex:192`). -/
theorem IsLatticeLinear.inf_closed [LinearOrder α] {L : Set (ι → α)} {B : (ι → α) → Prop}
    (hLL : IsLatticeLinear L B) {G₁ G₂ : ι → α} (h₁ : G₁ ∈ L) (h₂ : G₂ ∈ L)
    (hinf : G₁ ⊓ G₂ ∈ L) (hB₁ : B G₁) (hB₂ : B G₂) : B (G₁ ⊓ G₂) := by
  by_contra hnot
  obtain ⟨j, hj⟩ := hLL (G₁ ⊓ G₂) hinf hnot
  rcases le_total (G₁ j) (G₂ j) with hle | hle
  · exact hj G₁ h₁ inf_le_left (min_eq_left hle) hB₁
  · exact hj G₂ h₂ inf_le_right (min_eq_right hle) hB₂

/-- On a finite meet-closed lattice `L ⊆ (ι → α)` with nonempty index set `ι` and linear order `α`,
lattice-linearity is equivalent to closure under binary meets (`main.tex:192`). -/
theorem isLatticeLinear_iff_inf_closed [LinearOrder α] [Nonempty ι] {L : Set (ι → α)}
    (hfin : L.Finite) (hLinf : ∀ G₁ ∈ L, ∀ G₂ ∈ L, G₁ ⊓ G₂ ∈ L) (B : (ι → α) → Prop) :
    IsLatticeLinear L B ↔
      (∀ G₁ ∈ L, ∀ G₂ ∈ L, B G₁ → B G₂ → B (G₁ ⊓ G₂)) := by
  classical
  constructor
  · intro hLL G₁ h₁ G₂ h₂ hB₁ hB₂
    exact hLL.inf_closed h₁ h₂ (hLinf G₁ h₁ G₂ h₂) hB₁ hB₂
  · intro hclosed G hGL hnotB
    let S : Set (ι → α) := {H | H ∈ L ∧ G ≤ H ∧ B H}
    have hSfin : S.Finite := hfin.subset fun H hH => hH.1
    by_cases hSne : S.Nonempty
    · let F : Finset (ι → α) := hSfin.toFinset
      have hFne : F.Nonempty := by
        obtain ⟨H, hH⟩ := hSne
        exact ⟨H, hSfin.mem_toFinset.mpr hH⟩
      have hFmem : ∀ H ∈ F, H ∈ L ∧ G ≤ H ∧ B H := fun H hH => hSfin.mem_toFinset.mp hH
      have hMin : ∀ (F : Finset (ι → α)) (hFne : F.Nonempty),
          (∀ H ∈ F, H ∈ L ∧ G ≤ H ∧ B H) →
          F.inf' hFne id ∈ L ∧ G ≤ F.inf' hFne id ∧ B (F.inf' hFne id) := by
        intro F
        induction F using Finset.cons_induction with
        | empty => intro hFne; exact absurd hFne Finset.not_nonempty_empty
        | cons x s hx ih =>
          intro _ hmem
          by_cases hs : s.Nonempty
          · have hxs := hmem x (Finset.mem_cons_self x s)
            have hs_mem : ∀ H ∈ s, H ∈ L ∧ G ≤ H ∧ B H :=
              fun H hH => hmem H (Finset.mem_cons_of_mem hH)
            have ih' := ih hs hs_mem
            rw [Finset.inf'_cons hs]
            exact ⟨hLinf x hxs.1 _ ih'.1, le_inf hxs.2.1 ih'.2.1,
              hclosed x hxs.1 _ ih'.1 hxs.2.2 ih'.2.2⟩
          · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            simpa using hmem x (Finset.mem_cons_self x ∅)
      have hMinF := hMin F hFne hFmem
      have hne : G ≠ F.inf' hFne id := fun heq => hnotB (heq ▸ hMinF.2.2)
      have hex : ∃ j, G j < F.inf' hFne id j := by
        by_contra hall
        push Not at hall
        exact hne (le_antisymm hMinF.2.1 hall)
      obtain ⟨j, hj⟩ := hex
      refine ⟨j, fun H hHL hGH heq hBH => ?_⟩
      have hHF : H ∈ F := hSfin.mem_toFinset.mpr ⟨hHL, hGH, hBH⟩
      have hle : F.inf' hFne id ≤ H := Finset.inf'_le id hHF
      exact not_lt_of_ge (hle j) (heq ▸ hj)
    · obtain ⟨j₀⟩ := ‹Nonempty ι›
      refine ⟨j₀, fun H hHL hGH _ hBH => hSne ⟨H, hHL, hGH, hBH⟩⟩

/-! ### Lemma 1 (`lem:basic-LLP`, `main.tex:336–342`) -/

/-- **Lemma 1(a) (`lem:basic-LLP`, `main.tex:338–340`)**: if `f` is monotone on `L` and `α` is
linearly ordered, then the predicate `G i ≥ f G` is lattice-linear on `L`. Moreover, whenever
`G i < f G`, index `i` is `(f G)`-forbidden. -/
theorem alphaForbidden_ge_monotone [LinearOrder α] {L : Set (ι → α)} {f : (ι → α) → α}
    (hf : MonotoneOn f L) (i : ι) {G : ι → α} (hGL : G ∈ L) (hlt : G i < f G) :
    AlphaForbidden L (fun H => f H ≤ H i) G i (f G) := by
  refine ⟨hlt, fun H hHL hGH hHlt hge => ?_⟩
  have hmono : f G ≤ f H := hf hGL hHL hGH
  exact not_lt_of_ge (le_trans hmono hge) hHlt

/-- **Lemma 1(a) (`lem:basic-LLP`, `main.tex:338–340`)**: for any monotone function `f` on `L`
and fixed index `i`, the predicate `G i ≥ f G` is lattice-linear on `L`. -/
theorem isLatticeLinear_ge_monotone [LinearOrder α] {L : Set (ι → α)} {f : (ι → α) → α}
    (hf : MonotoneOn f L) (i : ι) :
    IsLatticeLinear L (fun G => f G ≤ G i) := by
  intro G hGL hnot
  exact ⟨i, (alphaForbidden_ge_monotone hf i hGL (lt_of_not_ge hnot)).forbidden⟩

/-- **Lemma 1(a) specialized to `ℝ` and `boxLattice T`** (`main.tex:338–340`). -/
theorem isLatticeLinear_ge_monotone_real {n : ℕ} {T : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : MonotoneOn f (boxLattice T)) (i : Fin n) :
    IsLatticeLinear (boxLattice T) (fun G => f G ≤ G i) :=
  isLatticeLinear_ge_monotone hf i

/-- **Lemma 1(b) (`lem:basic-LLP`, `main.tex:341`)**: the conjunction of two lattice-linear
predicates is lattice-linear. -/
theorem isLatticeLinear_and [Preorder α] {L : Set (ι → α)} {B₁ B₂ : (ι → α) → Prop}
    (h₁ : IsLatticeLinear L B₁) (h₂ : IsLatticeLinear L B₂) :
    IsLatticeLinear L (fun G => B₁ G ∧ B₂ G) := by
  intro G hGL hnot
  by_cases hB₁ : B₁ G
  · have hB₂ : ¬ B₂ G := fun h => hnot ⟨hB₁, h⟩
    obtain ⟨j, hj⟩ := h₂ G hGL hB₂
    exact ⟨j, fun H hHL hGH heq hB => hj H hHL hGH heq hB.2⟩
  · obtain ⟨j, hj⟩ := h₁ G hGL hB₁
    exact ⟨j, fun H hHL hGH heq hB => hj H hHL hGH heq hB.1⟩

/-- Indexed conjunction of lattice-linear predicates is lattice-linear (generalizing Lemma 1(b)). -/
theorem isLatticeLinear_iAll [Preorder α] {κ : Type*} {L : Set (ι → α)}
    {B : κ → (ι → α) → Prop} (hB : ∀ k, IsLatticeLinear L (B k)) :
    IsLatticeLinear L (fun G => ∀ k, B k G) := by
  intro G hGL hnot
  push Not at hnot
  obtain ⟨k, hk⟩ := hnot
  obtain ⟨j, hj⟩ := hB k G hGL hk
  exact ⟨j, fun H hHL hGH heq hall => hj H hHL hGH heq (hall k)⟩

/-- Monotonicity of a constant function gives lattice-linearity of `c ≤ G i`. -/
theorem isLatticeLinear_const_le [LinearOrder α] (L : Set (ι → α)) (i : ι) (c : α) :
    IsLatticeLinear L (fun G => c ≤ G i) :=
  isLatticeLinear_ge_monotone (f := fun _ => c) (fun _ _ _ _ _ => le_rfl) i

/-- Adding a fixed `Prop` guard preserves lattice-linearity. -/
theorem isLatticeLinear_imp_const [Preorder α] {L : Set (ι → α)} {P : Prop}
    {B : (ι → α) → Prop} (hB : IsLatticeLinear L B) :
    IsLatticeLinear L (fun G => P → B G) := by
  intro G hGL hnot
  push Not at hnot
  obtain ⟨hP, hnB⟩ := hnot
  obtain ⟨j, hj⟩ := hB G hGL hnB
  exact ⟨j, fun H hHL hGH heq hPB => hj H hHL hGH heq (hPB hP)⟩

/-- Dependent `Prop`-indexed conjunction preserves lattice-linearity. -/
theorem isLatticeLinear_pAll [Preorder α] {P : Prop} {L : Set (ι → α)}
    {B : P → (ι → α) → Prop} (hB : ∀ h : P, IsLatticeLinear L (B h)) :
    IsLatticeLinear L (fun G => ∀ h : P, B h G) := by
  intro G hGL hnot
  push Not at hnot
  obtain ⟨hP, hnB⟩ := hnot
  obtain ⟨j, hj⟩ := hB hP G hGL hnB
  exact ⟨j, fun H hHL hGH heq hall => hj H hHL hGH heq (hall hP)⟩

end Definitions

/-! ### Algorithm 1 (`LLP` / `getLeastFeasible`, `main.tex:313–332`) -/

section LLPAlgorithm

variable {ι α : Type*}

/-- Specification of an advance function `adv` for a predicate `B` on `boxLattice T`:
whenever `j` is forbidden in `G ∈ boxLattice T`, `j` is `(adv G j)`-forbidden in `G`. -/
structure ValidAdvance [Zero α] [Preorder α] (T : ι → α) (B : (ι → α) → Prop)
    (adv : (ι → α) → ι → α) : Prop where
  /-- For every `G ∈ boxLattice T` and forbidden `j`, `adv G j` satisfies `AlphaForbidden`. -/
  alphaForbidden : ∀ G ∈ boxLattice T, ∀ j,
    Forbidden (boxLattice T) B G j → AlphaForbidden (boxLattice T) B G j (adv G j)

/-- One synchronous parallel iteration of Algorithm 1 (`LLP`, `main.tex:318–325`).
Returns `none` (`null`) if some forbidden index `j` requires advancing beyond `T j`;
otherwise advances all forbidden indices `j` in parallel to `adv G j`. -/
noncomputable def llpStep [Zero α] [LinearOrder α] (T : ι → α) (B : (ι → α) → Prop)
    (adv : (ι → α) → ι → α) (G : ι → α) : Option (ι → α) := by
  classical
  exact if ∃ j, Forbidden (boxLattice T) B G j ∧ T j < adv G j then
    none
  else
    some fun j => if Forbidden (boxLattice T) B G j then adv G j else G j

/-- `k`-step iteration of Algorithm `LLP`, starting from `0` (terminating early on `none` or
when no index is forbidden). -/
noncomputable def llpRun [Zero α] [LinearOrder α] (T : ι → α) (B : (ι → α) → Prop)
    (adv : (ι → α) → ι → α) : ℕ → Option (ι → α)
  | 0 => some (0 : ι → α)
  | k + 1 =>
    match llpRun T B adv k with
    | none => none
    | some G => llpStep T B adv G

/-- Every synchronous `llpStep` from `G ∈ boxLattice T` is nondecreasing. -/
theorem le_of_llpStep_eq_some [Zero α] [LinearOrder α] {T : ι → α} {B : (ι → α) → Prop}
    {adv : (ι → α) → ι → α} (hadv : ValidAdvance T B adv) {G G' : ι → α}
    (hG : G ∈ boxLattice T) (hstep : llpStep T B adv G = some G') : G ≤ G' := by
  classical
  simp only [llpStep] at hstep
  split_ifs at hstep with hex
  injection hstep with hG'
  intro j
  rw [← hG']
  dsimp only
  split_ifs with hf
  · exact le_of_lt (hadv.alphaForbidden G hG j hf).1
  · exact le_rfl

/-- Every synchronous `llpStep` stays within `boxLattice T`. -/
theorem mem_boxLattice_of_llpStep_eq_some [Zero α] [LinearOrder α] {T : ι → α}
    {B : (ι → α) → Prop} {adv : (ι → α) → ι → α} (hadv : ValidAdvance T B adv) {G G' : ι → α}
    (hG : G ∈ boxLattice T) (hstep : llpStep T B adv G = some G') : G' ∈ boxLattice T := by
  classical
  have hle : G ≤ G' := le_of_llpStep_eq_some hadv hG hstep
  refine ⟨le_trans hG.1 hle, ?_⟩
  simp only [llpStep] at hstep
  split_ifs at hstep with hex
  injection hstep with hG'
  intro j
  rw [← hG']
  dsimp only
  split_ifs with hf
  · exact not_lt.mp fun hlt => hex ⟨j, hf, hlt⟩
  · exact hG.2 j

/-- Key invariant of `llpStep`: if `G ≤ H` for a feasible `H ∈ boxLattice T`, then `llpStep`
cannot return `none` and its successor `G'` still satisfies `G' ≤ H`. -/
theorem llpStep_le_feasible [Zero α] [LinearOrder α] {T : ι → α} {B : (ι → α) → Prop}
    {adv : (ι → α) → ι → α} (hadv : ValidAdvance T B adv) {G H : ι → α}
    (hG : G ∈ boxLattice T) (hH : H ∈ boxLattice T) (hBH : B H) (hGH : G ≤ H) :
    ∃ G', llpStep T B adv G = some G' ∧ G' ≤ H := by
  classical
  have hnot_ex : ¬ ∃ j, Forbidden (boxLattice T) B G j ∧ T j < adv G j := by
    rintro ⟨j, hf, hlt⟩
    have hle : adv G j ≤ H j :=
      (hadv.alphaForbidden G hG j hf).le_of_feasible hH hGH hBH
    exact not_lt_of_ge (le_trans hle (hH.2 j)) hlt
  refine ⟨fun j => if Forbidden (boxLattice T) B G j then adv G j else G j, ?_, ?_⟩
  · simp only [llpStep, ite_eq_right hnot_ex]
  · intro j
    dsimp only
    split_ifs with hf
    · exact (hadv.alphaForbidden G hG j hf).le_of_feasible hH hGH hBH
    · exact hGH j

/-- If `llpStep` returns `none`, then no feasible vector exists in `boxLattice T` above `G`. -/
theorem not_feasible_of_llpStep_eq_none [Zero α] [LinearOrder α] {T : ι → α}
    {B : (ι → α) → Prop} {adv : (ι → α) → ι → α} (hadv : ValidAdvance T B adv) {G : ι → α}
    (hG : G ∈ boxLattice T) (hnone : llpStep T B adv G = none) :
    ∀ H ∈ boxLattice T, G ≤ H → ¬ B H := by
  intro H hH hGH hBH
  obtain ⟨G', hG', _⟩ := llpStep_le_feasible hadv hG hH hBH hGH
  rw [hnone] at hG'
  cases hG'

/-- Inductive invariant of `llpRun`: every produced vector lies in `boxLattice T` and is below
every feasible vector in `boxLattice T`. -/
theorem llpRun_invariant [Zero α] [LinearOrder α] {T : ι → α} (hT : (0 : ι → α) ≤ T)
    {B : (ι → α) → Prop} {adv : (ι → α) → ι → α} (hadv : ValidAdvance T B adv) (k : ℕ) :
    (∀ G, llpRun T B adv k = some G →
      G ∈ boxLattice T ∧ ∀ H ∈ boxLattice T, B H → G ≤ H) ∧
    (llpRun T B adv k = none → ∀ H ∈ boxLattice T, ¬ B H) := by
  induction k with
  | zero =>
    refine ⟨fun G hG => ?_, fun h => by simp [llpRun] at h⟩
    simp only [llpRun, Option.some.injEq] at hG
    subst hG
    exact ⟨zero_mem_boxLattice hT, fun H hH _ => hH.1⟩
  | succ k ih =>
    cases hk : llpRun T B adv k with
    | none =>
      refine ⟨fun G hG => ?_, fun _ => ih.2 hk⟩
      simp only [llpRun, hk] at hG
      cases hG
    | some G₀ =>
      obtain ⟨hG₀mem, hG₀le⟩ := ih.1 G₀ hk
      constructor
      · intro G hG
        simp only [llpRun, hk] at hG
        refine ⟨mem_boxLattice_of_llpStep_eq_some hadv hG₀mem hG, fun H hH hBH => ?_⟩
        obtain ⟨G', hG', hG'le⟩ := llpStep_le_feasible hadv hG₀mem hH hBH (hG₀le H hH hBH)
        rw [hG] at hG'
        injection hG' with heq
        exact heq ▸ hG'le
      · intro hnone H hH hBH
        simp only [llpRun, hk] at hnone
        exact not_feasible_of_llpStep_eq_none hadv hG₀mem hnone H hH (hG₀le H hH hBH) hBH

/-- When `llpRun` reaches a fixed point `G` with no forbidden index and `B` is lattice-linear,
`G` is the unique least feasible vector in `boxLattice T`. -/
theorem llpRun_isLeast_of_not_forbidden [Zero α] [LinearOrder α] {T : ι → α}
    (hT : (0 : ι → α) ≤ T) {B : (ι → α) → Prop} (hLL : IsLatticeLinear (boxLattice T) B)
    {adv : (ι → α) → ι → α} (hadv : ValidAdvance T B adv) {k : ℕ} {G : ι → α}
    (hrun : llpRun T B adv k = some G) (hnf : ∀ j, ¬ Forbidden (boxLattice T) B G j) :
    IsLeast {H ∈ boxLattice T | B H} G := by
  obtain ⟨hGmem, hGle⟩ := (llpRun_invariant hT hadv k).1 G hrun
  exact ⟨⟨hGmem, hLL.holds_of_not_forbidden hGmem hnf⟩, fun H ⟨hHL, hBH⟩ => hGle H hHL hBH⟩

/-- Base step of `llpRun`. -/
theorem llpRun_zero [Zero α] [LinearOrder α] (T : ι → α) (B : (ι → α) → Prop)
    (adv : (ι → α) → ι → α) : llpRun T B adv 0 = some 0 := by
  rw [llpRun]

/-- Inductive step of `llpRun`. -/
theorem llpRun_succ [Zero α] [LinearOrder α] (T : ι → α) (B : (ι → α) → Prop)
    (adv : (ι → α) → ι → α) (k : ℕ) :
    llpRun T B adv (k + 1) = (llpRun T B adv k).bind (llpStep T B adv) := by
  rw [llpRun]
  cases llpRun T B adv k <;> rfl

/-- If no index is forbidden in `G₀` and `llpStep` succeeds, `llpStep` fixes `G₀`. -/
theorem llpStep_eq_self_of_not_forbidden [Zero α] [LinearOrder α] {T : ι → α}
    {B : (ι → α) → Prop} {adv : (ι → α) → ι → α} {G₀ G : ι → α}
    (hstep : llpStep T B adv G₀ = some G) (hnf : ∀ j, ¬ Forbidden (boxLattice T) B G₀ j) :
    G = G₀ := by
  classical
  simp only [llpStep] at hstep
  have hnot_ex : ¬ ∃ j, Forbidden (boxLattice T) B G₀ j ∧ T j < adv G₀ j := by
    rintro ⟨j, hj, _⟩
    exact hnf j hj
  rw [ite_eq_right hnot_ex] at hstep
  injection hstep with hfun
  ext j
  rw [← hfun]
  dsimp only
  rw [ite_eq_right (hnf j)]

/-- If index `j` is forbidden in `G₀` and `llpStep` returns `some G`, then `G j = adv G₀ j`. -/
theorem llpStep_apply_of_forbidden [Zero α] [LinearOrder α] {T : ι → α}
    {B : (ι → α) → Prop} {adv : (ι → α) → ι → α} {G₀ G : ι → α}
    (hstep : llpStep T B adv G₀ = some G) {j : ι} (hf : Forbidden (boxLattice T) B G₀ j) :
    G j = adv G₀ j := by
  classical
  simp only [llpStep] at hstep
  split_ifs at hstep with hex
  injection hstep with hfun
  rw [← hfun]
  dsimp only
  exact ite_eq_left hf

private theorem llpRun_not_forbidden_or_le_sum [Fintype ι] {T : ι → ℕ} {B : (ι → ℕ) → Prop}
    {adv : (ι → ℕ) → ι → ℕ} (hadv : ValidAdvance T B adv) :
    ∀ k G, llpRun T B adv k = some G →
      (∀ j, ¬ Forbidden (boxLattice T) B G j) ∨ k ≤ ∑ j, G j := by
  classical
  intro k
  induction k with
  | zero =>
    intro G _
    exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    intro G hsucc
    cases hk : llpRun T B adv k with
    | none =>
      simp only [llpRun, hk] at hsucc
      cases hsucc
    | some G₀ =>
      simp only [llpRun, hk] at hsucc
      have hG₀mem := (llpRun_invariant (fun _ => Nat.zero_le _) hadv k).1 G₀ hk |>.1
      have hle := le_of_llpStep_eq_some hadv hG₀mem hsucc
      by_cases hnf₀ : ∀ j, ¬ Forbidden (boxLattice T) B G₀ j
      · exact Or.inl (llpStep_eq_self_of_not_forbidden hsucc hnf₀ ▸ hnf₀)
      · push Not at hnf₀
        obtain ⟨j₀, hj₀⟩ := hnf₀
        have hlt₀ : G₀ j₀ < G j₀ := by
          rw [llpStep_apply_of_forbidden hsucc hj₀]
          exact (hadv.alphaForbidden G₀ hG₀mem j₀ hj₀).1
        have hsum_lt : ∑ j, G₀ j < ∑ j, G j :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨j₀, Finset.mem_univ j₀, hlt₀⟩
        rcases ih G₀ hk with hnf₀' | hk_le
        · exact absurd hj₀ (hnf₀' j₀)
        · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt hk_le hsum_lt))

/-- On a finite index set with `ℕ`-valued vectors bounded by `T`, Algorithm `LLP` terminates
within `(∑ j, T j) + 1` steps: either `llpRun` returns `none` (infeasible) or reaches a state
with no forbidden index (hence the least feasible vector). -/
theorem llpRun_terminates_nat [Fintype ι] {T : ι → ℕ} {B : (ι → ℕ) → Prop}
    {adv : (ι → ℕ) → ι → ℕ} (hadv : ValidAdvance T B adv) :
    llpRun T B adv ((∑ j, T j) + 1) = none ∨
      ∃ G, llpRun T B adv ((∑ j, T j) + 1) = some G ∧
        ∀ j, ¬ Forbidden (boxLattice T) B G j := by
  cases hfin : llpRun T B adv ((∑ j, T j) + 1) with
  | none => exact Or.inl rfl
  | some G =>
    refine Or.inr ⟨G, rfl, ?_⟩
    rcases llpRun_not_forbidden_or_le_sum hadv ((∑ j, T j) + 1) G hfin with hnf | hge
    · exact hnf
    · have hGmem := (llpRun_invariant (fun _ => Nat.zero_le _) hadv ((∑ j, T j) + 1)).1 G hfin |>.1
      have hle : ∑ j, G j ≤ ∑ j, T j := Finset.sum_le_sum fun j _ => hGmem.2 j
      omega

/-- **Algorithm 1 (`getLeastFeasible`, `main.tex:313–332`)** on `ℕ`-valued vectors over a finite
index set: runs `(∑ j, T j) + 1` synchronous iterations of `llpStep`. -/
noncomputable def getLeastFeasible [Fintype ι] (T : ι → ℕ) (B : (ι → ℕ) → Prop)
    (adv : (ι → ℕ) → ι → ℕ) : Option (ι → ℕ) :=
  llpRun T B adv ((∑ j, T j) + 1)

/-- Correctness of `getLeastFeasible` (termination + exactness) on `ℕ`-valued vectors:
it returns `none` iff no feasible vector exists in `boxLattice T`, and `some G` iff `G` is the
unique least feasible vector in `boxLattice T`. -/
theorem getLeastFeasible_spec [Fintype ι] {T : ι → ℕ} {B : (ι → ℕ) → Prop}
    (hLL : IsLatticeLinear (boxLattice T) B) {adv : (ι → ℕ) → ι → ℕ}
    (hadv : ValidAdvance T B adv) :
    (getLeastFeasible T B adv = none → ∀ H ∈ boxLattice T, ¬ B H) ∧
    (∀ G, getLeastFeasible T B adv = some G → IsLeast {H ∈ boxLattice T | B H} G) := by
  constructor
  · exact (llpRun_invariant (fun _ => Nat.zero_le _) hadv ((∑ j, T j) + 1)).2
  · intro G hG
    rcases llpRun_terminates_nat hadv with hnone | ⟨G', hG', hnf⟩
    · rw [getLeastFeasible, hnone] at hG
      cases hG
    · rw [getLeastFeasible, hG'] at hG
      injection hG with heq
      subst heq
      exact llpRun_isLeast_of_not_forbidden (fun _ => Nat.zero_le _) hLL hadv hG' hnf

/-- `getLeastFeasible` returns `none` iff `{H ∈ boxLattice T | B H}` is empty. -/
theorem getLeastFeasible_eq_none_iff [Fintype ι] {T : ι → ℕ} {B : (ι → ℕ) → Prop}
    (hLL : IsLatticeLinear (boxLattice T) B) {adv : (ι → ℕ) → ι → ℕ}
    (hadv : ValidAdvance T B adv) :
    getLeastFeasible T B adv = none ↔ ∀ H ∈ boxLattice T, ¬ B H := by
  have hspec := getLeastFeasible_spec hLL hadv
  constructor
  · exact hspec.1
  · intro hnone
    cases h : getLeastFeasible T B adv with
    | none => rfl
    | some G =>
      have hG := (hspec.2 G h).1
      exact absurd hG.2 (hnone G hG.1)

/-- `getLeastFeasible` returns `some G` iff `G` is the least feasible vector in `boxLattice T`. -/
theorem getLeastFeasible_eq_some_iff [Fintype ι] {T : ι → ℕ} {B : (ι → ℕ) → Prop}
    (hLL : IsLatticeLinear (boxLattice T) B) {adv : (ι → ℕ) → ι → ℕ}
    (hadv : ValidAdvance T B adv) (G : ι → ℕ) :
    getLeastFeasible T B adv = some G ↔ IsLeast {H ∈ boxLattice T | B H} G := by
  have hspec := getLeastFeasible_spec hLL hadv
  constructor
  · exact hspec.2 G
  · intro hleast
    cases h : getLeastFeasible T B adv with
    | none => exact absurd hleast.1.2 (hspec.1 h G hleast.1.1)
    | some G' =>
      have hleast' := hspec.2 G' h
      have heq : G' = G := le_antisymm (hleast'.2 hleast.1) (hleast.2 hleast'.1)
      rw [heq]

private theorem llpRun_not_forbidden_or_card_le [Zero α] [LinearOrder α] {T : ι → α}
    (hT : (0 : ι → α) ≤ T) (hfin : (boxLattice T).Finite) {B : (ι → α) → Prop}
    {adv : (ι → α) → ι → α} (hadv : ValidAdvance T B adv) :
    ∀ k G, llpRun T B adv k = some G →
      (∀ j, ¬ Forbidden (boxLattice T) B G j) ∨
        ∃ s : Finset (ι → α), s ⊆ hfin.toFinset ∧ k + 1 ≤ s.card ∧ ∀ X ∈ s, X ≤ G := by
  classical
  intro k
  induction k with
  | zero =>
    intro G h0
    simp only [llpRun, Option.some.injEq] at h0
    subst h0
    right
    refine ⟨{0}, Finset.singleton_subset_iff.mpr (hfin.mem_toFinset.mpr (zero_mem_boxLattice hT)),
      by simp, fun X hX => ?_⟩
    rw [Finset.mem_singleton] at hX
    exact hX ▸ le_rfl
  | succ k ih =>
    intro G hsucc
    cases hk : llpRun T B adv k with
    | none =>
      simp only [llpRun, hk] at hsucc
      cases hsucc
    | some G₀ =>
      simp only [llpRun, hk] at hsucc
      have hG₀mem := (llpRun_invariant hT hadv k).1 G₀ hk |>.1
      have hGmem := mem_boxLattice_of_llpStep_eq_some hadv hG₀mem hsucc
      have hle := le_of_llpStep_eq_some hadv hG₀mem hsucc
      by_cases hnf₀ : ∀ j, ¬ Forbidden (boxLattice T) B G₀ j
      · exact Or.inl (llpStep_eq_self_of_not_forbidden hsucc hnf₀ ▸ hnf₀)
      · push Not at hnf₀
        obtain ⟨j₀, hj₀⟩ := hnf₀
        have hlt₀ : G₀ j₀ < G j₀ := by
          rw [llpStep_apply_of_forbidden hsucc hj₀]
          exact (hadv.alphaForbidden G₀ hG₀mem j₀ hj₀).1
        have hnot_le : ¬ (G ≤ G₀) := fun h => not_lt_of_ge (h j₀) hlt₀
        rcases ih G₀ hk with hnf₀' | ⟨s, hs_sub, hk_le, hs_le⟩
        · exact absurd hj₀ (hnf₀' j₀)
        · right
          have hG_notin : G ∉ s := fun h => hnot_le (hs_le G h)
          refine ⟨insert G s, Finset.insert_subset_iff.mpr
            ⟨hfin.mem_toFinset.mpr hGmem, hs_sub⟩, ?_, fun X hX => ?_⟩
          · rw [Finset.card_insert_of_notMem hG_notin]
            omega
          · rcases Finset.mem_insert.mp hX with rfl | hXs
            · exact le_rfl
            · exact le_trans (hs_le X hXs) hle

/-- **General finite-lattice termination (`main.tex:191`)**: for any ordered carrier `α` and any
finite `boxLattice T` with `0 ≤ T`, Algorithm 1 (`llpRun`) terminates within `hfin.toFinset.card`
steps: either it returns `none` (infeasible) or reaches a state with no forbidden index. -/
theorem llpRun_terminates_of_finite [Zero α] [LinearOrder α] {T : ι → α}
    (hT : (0 : ι → α) ≤ T) (hfin : (boxLattice T).Finite) {B : (ι → α) → Prop}
    {adv : (ι → α) → ι → α} (hadv : ValidAdvance T B adv) :
    llpRun T B adv hfin.toFinset.card = none ∨
      ∃ G, llpRun T B adv hfin.toFinset.card = some G ∧
        ∀ j, ¬ Forbidden (boxLattice T) B G j := by
  cases hfinRun : llpRun T B adv hfin.toFinset.card with
  | none => exact Or.inl rfl
  | some G =>
    refine Or.inr ⟨G, rfl, ?_⟩
    rcases llpRun_not_forbidden_or_card_le hT hfin hadv hfin.toFinset.card G hfinRun with
      hnf | ⟨s, hs_sub, hge, _⟩
    · exact hnf
    · have hle := Finset.card_le_card hs_sub
      omega

/-- **Algorithm 1 (`getLeastFeasibleOfFinite`, `main.tex:191, 313–332`)** for any finite
`boxLattice T` over any `[Zero α] [LinearOrder α]`. -/
noncomputable def getLeastFeasibleOfFinite [Zero α] [LinearOrder α] (T : ι → α)
    (hfin : (boxLattice T).Finite) (B : (ι → α) → Prop) (adv : (ι → α) → ι → α) :
    Option (ι → α) :=
  llpRun T B adv hfin.toFinset.card

/-- Correctness of `getLeastFeasibleOfFinite` on any finite box lattice: it returns `none` iff
no feasible vector exists in `boxLattice T`, and `some G` iff `G` is the least feasible vector. -/
theorem getLeastFeasibleOfFinite_spec [Zero α] [LinearOrder α] {T : ι → α}
    (hT : (0 : ι → α) ≤ T) (hfin : (boxLattice T).Finite) {B : (ι → α) → Prop}
    (hLL : IsLatticeLinear (boxLattice T) B) {adv : (ι → α) → ι → α}
    (hadv : ValidAdvance T B adv) :
    (getLeastFeasibleOfFinite T hfin B adv = none → ∀ H ∈ boxLattice T, ¬ B H) ∧
    (∀ G, getLeastFeasibleOfFinite T hfin B adv = some G → IsLeast {H ∈ boxLattice T | B H} G) := by
  constructor
  · exact (llpRun_invariant hT hadv hfin.toFinset.card).2
  · intro G hG
    rcases llpRun_terminates_of_finite hT hfin hadv with hnone | ⟨G', hG', hnf⟩
    · rw [getLeastFeasibleOfFinite, hnone] at hG
      cases hG
    · rw [getLeastFeasibleOfFinite, hG'] at hG
      injection hG with heq
      subst heq
      exact llpRun_isLeast_of_not_forbidden hT hLL hadv hG' hnf

/-- `getLeastFeasibleOfFinite` returns `none` iff `{H ∈ boxLattice T | B H}` is empty. -/
theorem getLeastFeasibleOfFinite_eq_none_iff [Zero α] [LinearOrder α] {T : ι → α}
    (hT : (0 : ι → α) ≤ T) (hfin : (boxLattice T).Finite) {B : (ι → α) → Prop}
    (hLL : IsLatticeLinear (boxLattice T) B) {adv : (ι → α) → ι → α}
    (hadv : ValidAdvance T B adv) :
    getLeastFeasibleOfFinite T hfin B adv = none ↔ ∀ H ∈ boxLattice T, ¬ B H := by
  have hspec := getLeastFeasibleOfFinite_spec hT hfin hLL hadv
  constructor
  · exact hspec.1
  · intro hnone
    cases h : getLeastFeasibleOfFinite T hfin B adv with
    | none => rfl
    | some G =>
      have hG := (hspec.2 G h).1
      exact absurd hG.2 (hnone G hG.1)

/-- `getLeastFeasibleOfFinite` returns `some G` iff `G` is the least feasible vector. -/
theorem getLeastFeasibleOfFinite_eq_some_iff [Zero α] [LinearOrder α] {T : ι → α}
    (hT : (0 : ι → α) ≤ T) (hfin : (boxLattice T).Finite) {B : (ι → α) → Prop}
    (hLL : IsLatticeLinear (boxLattice T) B) {adv : (ι → α) → ι → α}
    (hadv : ValidAdvance T B adv) (G : ι → α) :
    getLeastFeasibleOfFinite T hfin B adv = some G ↔ IsLeast {H ∈ boxLattice T | B H} G := by
  have hspec := getLeastFeasibleOfFinite_spec hT hfin hLL hadv
  constructor
  · exact hspec.2 G
  · intro hleast
    cases h : getLeastFeasibleOfFinite T hfin B adv with
    | none => exact absurd hleast.1.2 (hspec.1 h G hleast.1.1)
    | some G' =>
      have hleast' := hspec.2 G' h
      have heq : G' = G := le_antisymm (hleast'.2 hleast.1) (hleast.2 hleast'.1)
      rw [heq]

private theorem llpRun_not_forbidden_or_le_sum_real [Fintype ι] {T : ι → ℝ}
    (hT : (0 : ι → ℝ) ≤ T) {B : (ι → ℝ) → Prop} {adv : (ι → ℝ) → ι → ℝ}
    (hadv : ValidAdvance T B adv) {δ : ℝ}
    (hstep : ∀ k G, llpRun T B adv k = some G →
      ∀ j, Forbidden (boxLattice T) B G j → G j + δ ≤ adv G j) :
    ∀ k G, llpRun T B adv k = some G →
      (∀ j, ¬ Forbidden (boxLattice T) B G j) ∨ (k : ℝ) * δ ≤ ∑ j, G j := by
  classical
  intro k
  induction k with
  | zero =>
    intro G h0
    simp only [llpRun, Option.some.injEq] at h0
    subst h0
    right
    simp
  | succ k ih =>
    intro G hsucc
    cases hk : llpRun T B adv k with
    | none =>
      simp only [llpRun, hk] at hsucc
      cases hsucc
    | some G₀ =>
      simp only [llpRun, hk] at hsucc
      have hG₀mem := (llpRun_invariant hT hadv k).1 G₀ hk |>.1
      have hle := le_of_llpStep_eq_some hadv hG₀mem hsucc
      by_cases hnf₀ : ∀ j, ¬ Forbidden (boxLattice T) B G₀ j
      · exact Or.inl (llpStep_eq_self_of_not_forbidden hsucc hnf₀ ▸ hnf₀)
      · push Not at hnf₀
        obtain ⟨j₀, hj₀⟩ := hnf₀
        have hGj₀ : G₀ j₀ + δ ≤ G j₀ := by
          rw [llpStep_apply_of_forbidden hsucc hj₀]
          exact hstep k G₀ hk j₀ hj₀
        have hsum_step : ∑ j, G₀ j + δ ≤ ∑ j, G j := by
          have hs₀ := Finset.add_sum_erase Finset.univ G₀ (Finset.mem_univ j₀)
          have hs₁ := Finset.add_sum_erase Finset.univ G (Finset.mem_univ j₀)
          have hrest : ∑ j ∈ Finset.univ.erase j₀, G₀ j ≤
              ∑ j ∈ Finset.univ.erase j₀, G j :=
            Finset.sum_le_sum fun j _ => hle j
          linarith
        rcases ih G₀ hk with hnf₀' | hk_le
        · exact absurd hj₀ (hnf₀' j₀)
        · right
          push_cast
          linarith

/-- Step bound `N` satisfying `(∑ j, T j) / δ < N` via the Archimedean property of `ℝ`. -/
noncomputable def realStepBound [Fintype ι] (T : ι → ℝ) (δ : ℝ) : ℕ :=
  Classical.choose (exists_nat_gt ((∑ j, T j) / δ))

/-- **Real-vector termination with uniform positive step (`main.tex:251, 313–332`)**: on a
finite index set with `ℝ`-valued vectors `0 ≤ T`, if every forbidden advance along `llpRun`
increases the coordinate by at least `δ > 0`, then Algorithm 1 (`llpRun`) terminates within any `N`
satisfying `∑ j, T j < (N : ℝ) * δ` (in particular `realStepBound T δ`). -/
theorem llpRun_terminates_real_of_step [Fintype ι] {T : ι → ℝ} (hT : (0 : ι → ℝ) ≤ T)
    {B : (ι → ℝ) → Prop} {adv : (ι → ℝ) → ι → ℝ} (hadv : ValidAdvance T B adv)
    {δ : ℝ} (_hδ : 0 < δ)
    (hstep : ∀ k G, llpRun T B adv k = some G →
      ∀ j, Forbidden (boxLattice T) B G j → G j + δ ≤ adv G j)
    {N : ℕ} (hN : ∑ j, T j < (N : ℝ) * δ) :
    llpRun T B adv N = none ∨
      ∃ G, llpRun T B adv N = some G ∧ ∀ j, ¬ Forbidden (boxLattice T) B G j := by
  cases hfin : llpRun T B adv N with
  | none => exact Or.inl rfl
  | some G =>
    refine Or.inr ⟨G, rfl, ?_⟩
    rcases llpRun_not_forbidden_or_le_sum_real hT hadv hstep N G hfin with hnf | hge
    · exact hnf
    · have hGmem := (llpRun_invariant hT hadv N).1 G hfin |>.1
      have hle : ∑ j, G j ≤ ∑ j, T j := Finset.sum_le_sum fun j _ => hGmem.2 j
      linarith

/-- **Algorithm 1 (`getLeastFeasibleReal`)** on `ℝ`-valued vectors with uniform positive advance
lower bound `δ > 0`. -/
noncomputable def getLeastFeasibleReal [Fintype ι] (T : ι → ℝ) (B : (ι → ℝ) → Prop)
    (adv : (ι → ℝ) → ι → ℝ) (δ : ℝ) : Option (ι → ℝ) :=
  llpRun T B adv (realStepBound T δ)

/-- Correctness of `getLeastFeasibleReal` (termination + exactness) on `ℝ`-valued vectors whenever
`0 ≤ T` and every forbidden advance along `llpRun` increases its coordinate by at least `δ > 0`. -/
theorem getLeastFeasibleReal_spec [Fintype ι] {T : ι → ℝ} (hT : (0 : ι → ℝ) ≤ T)
    {B : (ι → ℝ) → Prop} (hLL : IsLatticeLinear (boxLattice T) B)
    {adv : (ι → ℝ) → ι → ℝ} (hadv : ValidAdvance T B adv) {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ k G, llpRun T B adv k = some G →
      ∀ j, Forbidden (boxLattice T) B G j → G j + δ ≤ adv G j) :
    (getLeastFeasibleReal T B adv δ = none → ∀ H ∈ boxLattice T, ¬ B H) ∧
    (∀ G, getLeastFeasibleReal T B adv δ = some G → IsLeast {H ∈ boxLattice T | B H} G) := by
  have hgt : (∑ j, T j) / δ < (realStepBound T δ : ℝ) :=
    Classical.choose_spec (exists_nat_gt ((∑ j, T j) / δ))
  have hN : ∑ j, T j < (realStepBound T δ : ℝ) * δ := (div_lt_iff₀ hδ).mp hgt
  constructor
  · exact (llpRun_invariant hT hadv _).2
  · intro G hG
    rcases llpRun_terminates_real_of_step hT hadv hδ hstep hN with hnone | ⟨G', hG', hnf⟩
    · rw [getLeastFeasibleReal, hnone] at hG
      cases hG
    · rw [getLeastFeasibleReal, hG'] at hG
      injection hG with heq
      subst heq
      exact llpRun_isLeast_of_not_forbidden hT hLL hadv hG' hnf

/-- **Formalization Note Counterexample (`main.tex:251, 317`)**: on `ℝ`-valued vectors without
finiteness or a uniform positive step lower bound, Algorithm 1 (`llpRun`) need not terminate in
finitely many steps even for a lattice-linear predicate `B` and a `ValidAdvance` `adv`.
Specifically, on `Fin 1 → ℝ` with `T = 1`, `B G := 1 ≤ G 0`, and `adv G _ := (G 0 + 1) / 2`,
every step `k` produces `1 - (1 / 2) ^ k < 1` with index `0` still forbidden. -/
theorem llpRun_not_terminates_real_counterexample :
    let T : Fin 1 → ℝ := fun _ => 1
    let B : (Fin 1 → ℝ) → Prop := fun G => (1 : ℝ) ≤ G 0
    let adv : (Fin 1 → ℝ) → Fin 1 → ℝ := fun G _ => (G 0 + 1) / 2
    IsLatticeLinear (boxLattice T) B ∧
    ValidAdvance T B adv ∧
    ∀ k : ℕ, ∃ G, llpRun T B adv k = some G ∧
      G 0 = 1 - (1 / 2 : ℝ) ^ k ∧
      Forbidden (boxLattice T) B G 0 := by
  classical
  intro T B adv
  have hLL : IsLatticeLinear (boxLattice T) B := isLatticeLinear_const_le (boxLattice T) 0 1
  have hadv : ValidAdvance T B adv := by
    refine ⟨fun G hG j hj => ?_⟩
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hnot : ¬ B G := fun hB => hj G hG le_rfl rfl hB
    have hlt1 : G 0 < 1 := lt_of_not_ge hnot
    refine ⟨by dsimp only [adv]; linarith, fun H hH hGH hHlt hBH => ?_⟩
    have h1 : (G 0 + 1) / 2 < 1 := by linarith
    exact not_lt_of_ge hBH (lt_trans hHlt h1)
  refine ⟨hLL, hadv, fun k => ?_⟩
  have hrun : ∀ m : ℕ, llpRun T B adv m = some (fun _ => 1 - (1 / 2 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero =>
      simp only [llpRun, pow_zero, sub_self]
      rfl
    | succ m ih =>
      simp only [llpRun, ih]
      let G : Fin 1 → ℝ := fun _ => 1 - (1 / 2 : ℝ) ^ m
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      have hpow_le : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hGmem : G ∈ boxLattice T :=
        ⟨fun _ => by change (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ m; linarith,
         fun _ => by change 1 - (1 / 2 : ℝ) ^ m ≤ (1 : ℝ); linarith⟩
      have hforb : Forbidden (boxLattice T) B G 0 := fun H _ _ heq hBH => by
        have h1 : (1 : ℝ) ≤ G 0 := heq ▸ hBH
        dsimp only [G] at h1
        linarith
      have hnot_ex : ¬ ∃ j, Forbidden (boxLattice T) B G j ∧ T j < adv G j := by
        rintro ⟨j, _, hlt⟩
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        dsimp only [T, adv, G] at hlt
        linarith
      simp only [llpStep]
      split_ifs with hex
      · exact absurd hex hnot_ex
      · congr 1
        funext j
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        split_ifs with hforb'
        · dsimp only [adv, G]
          rw [pow_succ]
          linarith
        · exact absurd hforb hforb'
  refine ⟨fun _ => 1 - (1 / 2 : ℝ) ^ k, hrun k, rfl, fun H _ _ heq hBH => ?_⟩
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have h1 : (1 : ℝ) ≤ (fun _ : Fin 1 => 1 - (1 / 2 : ℝ) ^ k) 0 := heq ▸ hBH
  dsimp only at h1
  linarith

/-! ### Asynchronous / Stale-Read Parallel LLP Execution (`main.tex:222–227`) -/

/-- One asynchronous stale-read parallel advance of thread `j`: thread `j` observes some prior
componentwise snapshot `G' ∈ boxLattice T` with `G' ≤ G` (reflecting cached or delayed reads of
monotonically increasing shared registers), verifies that `j` is `v`-forbidden in `G'`, and
updates `G j` to `max (G j) v` (staying within `T j`). -/
inductive AsyncLLPStep [DecidableEq ι] [Zero α] [LinearOrder α]
    (T : ι → α) (B : (ι → α) → Prop) : (ι → α) → (ι → α) → Prop
  | advance (G G' : ι → α) (j : ι) (v : α)
      (hG : G ∈ boxLattice T) (hG' : G' ∈ boxLattice T) (hG'le : G' ≤ G)
      (hforb : AlphaForbidden (boxLattice T) B G' j v) (hvT : v ≤ T j) :
      AsyncLLPStep T B G (Function.update G j (max (G j) v))

/-- Reflexive-transitive closure of asynchronous stale-read LLP steps from `0`. -/
abbrev AsyncLLPReachable [DecidableEq ι] [Zero α] [LinearOrder α]
    (T : ι → α) (B : (ι → α) → Prop) (G : ι → α) : Prop :=
  Relation.ReflTransGen (AsyncLLPStep T B) (0 : ι → α) G

/-- Every asynchronous stale-read step is nondecreasing and stays in `boxLattice T`. -/
theorem AsyncLLPStep.le_and_mem [DecidableEq ι] [Zero α] [LinearOrder α]
    {T : ι → α} {B : (ι → α) → Prop} {G₁ G₂ : ι → α} (h : AsyncLLPStep T B G₁ G₂) :
    G₁ ≤ G₂ ∧ G₂ ∈ boxLattice T := by
  cases h with
  | advance G' j v hG _ _ _ hvT =>
    have hle : G₁ ≤ Function.update G₁ j (max (G₁ j) v) := by
      intro i
      by_cases hi : i = j
      · subst hi; simp only [Function.update_self]; exact le_max_left _ _
      · simp only [Function.update_of_ne hi]; exact le_rfl
    refine ⟨hle, le_trans hG.1 hle, fun i => ?_⟩
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; exact max_le (hG.2 i) hvT
    · simp only [Function.update_of_ne hi]; exact hG.2 i

/-- **Asynchronous stale-read safety (`main.tex:222–227`)**: every state `G` reachable from `0`
via arbitrary asynchronous stale-read advances stays in `boxLattice T` and satisfies `G ≤ H`
for every feasible vector `H ∈ boxLattice T`. -/
theorem asyncLLPReachable_le_feasible [DecidableEq ι] [Zero α] [LinearOrder α]
    {T : ι → α} (hT : (0 : ι → α) ≤ T) {B : (ι → α) → Prop} {G : ι → α}
    (hreach : AsyncLLPReachable T B G) :
    G ∈ boxLattice T ∧ ∀ H ∈ boxLattice T, B H → G ≤ H := by
  induction hreach with
  | refl => exact ⟨zero_mem_boxLattice hT, fun H hH _ => hH.1⟩
  | @tail G₁ G₂ _ hstep ih =>
    cases hstep with
    | advance G' j v hG₁ hG' hG'le hforb hvT =>
      refine ⟨(AsyncLLPStep.advance G₁ G' j v hG₁ hG' hG'le hforb hvT).le_and_mem.2,
        fun H hH hBH i => ?_⟩
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        have hG₁H : G₁ ≤ H := ih.2 H hH hBH
        exact max_le (hG₁H i) (hforb.le_of_feasible hH (le_trans hG'le hG₁H) hBH)
      · simp only [Function.update_of_ne hi]
        exact ih.2 H hH hBH i

/-- Any asynchronously reachable state `G` with no forbidden index for a lattice-linear `B`
is the unique least feasible vector in `boxLattice T`. -/
theorem asyncLLPReachable_isLeast_of_not_forbidden [DecidableEq ι] [Zero α] [LinearOrder α]
    {T : ι → α} (hT : (0 : ι → α) ≤ T) {B : (ι → α) → Prop}
    (hLL : IsLatticeLinear (boxLattice T) B) {G : ι → α}
    (hreach : AsyncLLPReachable T B G) (hnf : ∀ j, ¬ Forbidden (boxLattice T) B G j) :
    IsLeast {H ∈ boxLattice T | B H} G := by
  obtain ⟨hGmem, hGle⟩ := asyncLLPReachable_le_feasible hT hreach
  exact ⟨⟨hGmem, hLL.holds_of_not_forbidden hGmem hnf⟩, fun H ⟨hH, hBH⟩ => hGle H hH hBH⟩

end LLPAlgorithm

/-! ### Section 2 Examples: Job Scheduling and Non-Lattice-Linear Sum Predicate -/

section Examples

/-- Job-scheduling feasibility predicate (`main.tex:344–351`, Fig. 2 `main.tex:419–444`):
job `j` finishes at time `G j ≥ t j` and after every prerequisite `i ∈ pre j` by at least `t j`. -/
@[expose]
def jobSchedulingPred {n : ℕ} (t : Fin n → ℝ) (pre : Fin n → Finset (Fin n))
    (G : Fin n → ℝ) : Prop :=
  ∀ j, t j ≤ G j ∧ ∀ i ∈ pre j, G i + t j ≤ G j

/-- The job-scheduling predicate is lattice-linear on `boxLattice T` (`main.tex:349–351`). -/
theorem isLatticeLinear_jobSchedulingPred {n : ℕ} (t : Fin n → ℝ)
    (pre : Fin n → Finset (Fin n)) (T : Fin n → ℝ) :
    IsLatticeLinear (boxLattice T) (jobSchedulingPred t pre) := by
  refine isLatticeLinear_iAll fun j => isLatticeLinear_and ?_ ?_
  · exact isLatticeLinear_const_le (boxLattice T) j (t j)
  · refine isLatticeLinear_iAll fun i => isLatticeLinear_imp_const ?_
    exact isLatticeLinear_ge_monotone (f := fun G => G i + t j)
      (fun G₁ _ G₂ _ hle => add_le_add_left (hle i) (t j)) j

/-- Non-lattice-linear example (`main.tex:353–360`): `G 0 + G 1 ≥ 1` on 2-dimensional real
vectors in `boxLattice T`. -/
@[expose]
def sumGeOnePred (G : Fin 2 → ℝ) : Prop :=
  (1 : ℝ) ≤ G 0 + G 1

/-- The predicate `G 0 + G 1 ≥ 1` is NOT lattice-linear on `boxLattice T` whenever `1 ≤ T 0`
and `1 ≤ T 1` (`main.tex:353–360`). -/
theorem not_isLatticeLinear_sumGeOnePred {T : Fin 2 → ℝ} (hT0 : (1 : ℝ) ≤ T 0)
    (hT1 : (1 : ℝ) ≤ T 1) :
    ¬ IsLatticeLinear (boxLattice T) sumGeOnePred := by
  intro hLL
  have h0T : (0 : Fin 2 → ℝ) ≤ T := fun i => by
    fin_cases i
    · change (0 : ℝ) ≤ T 0; linarith
    · change (0 : ℝ) ≤ T 1; linarith
  have h0not : ¬ sumGeOnePred (0 : Fin 2 → ℝ) := by
    simp [sumGeOnePred]
  obtain ⟨j, hj⟩ := hLL 0 (zero_mem_boxLattice h0T) h0not
  fin_cases j
  · let H : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    have hHmem : H ∈ boxLattice T := by
      rw [mem_boxLattice_iff]
      refine ⟨fun i => by fin_cases i <;> simp [H], fun i => by
        fin_cases i
        · change H 0 ≤ T 0; simp [H]; linarith
        · change H 1 ≤ T 1; simp [H]; linarith⟩
    have hHeq : (0 : Fin 2 → ℝ) 0 = H 0 := by simp [H]
    have hHB : sumGeOnePred H := by simp [sumGeOnePred, H]
    exact hj H hHmem hHmem.1 hHeq hHB
  · let H : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    have hHmem : H ∈ boxLattice T := by
      rw [mem_boxLattice_iff]
      refine ⟨fun i => by fin_cases i <;> simp [H], fun i => by
        fin_cases i
        · change H 0 ≤ T 0; simp [H]; linarith
        · change H 1 ≤ T 1; simp [H]; linarith⟩
    have hHeq : (0 : Fin 2 → ℝ) 1 = H 1 := by simp [H]
    have hHB : sumGeOnePred H := by simp [sumGeOnePred, H]
    exact hj H hHmem hHmem.1 hHeq hHB

end Examples

attribute [nolint defsWithUnderscore]
  boxLattice Forbidden IsLatticeLinear AlphaForbidden llpStep llpRun getLeastFeasible
  getLeastFeasibleOfFinite realStepBound getLeastFeasibleReal AsyncLLPReachable
  jobSchedulingPred sumGeOnePred

end Papers.arxiv_2103_06264
