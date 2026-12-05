module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steve Alpern and Li Zeng, "Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks", arXiv:2111.05958 (v1), https://arxiv.org/abs/2111.05958. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_05958.Model.Absorbing
public import Papers.arxiv_2111_05958.Model.Basic

import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Coalescing Sticky Gathering of Three Agents on the Five-Cycle

Formalizes Section 5 (triangular arc-distance state classification) and Section 5.1 ("Gathering on
`C_5`", matrix `B`, absorption times `t₁, …, t₄`, random-start gathering time, and Table 1) of
Steve Alpern and Li Zeng, *Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks* (`arXiv:2111.05958v1`).

## Main declarations

- `Papers.arxiv_2111_05958.c5ArcDist`,
  `Papers.arxiv_2111_05958.c5ArcDist_eq_dist`,
  `Papers.arxiv_2111_05958.c5TriState`,
  `Papers.arxiv_2111_05958.isGathered_c5_iff`,
  `Papers.arxiv_2111_05958.isSociallyDistanced_c5_one_iff`,
  `Papers.arxiv_2111_05958.card_c5TriState_zero`–`card_c5TriState_four`: cyclic distance on
  `cycleGraph 5`, five-state triangular arc-distance classification `(j, k)`, characterization of
  gathering and social distancing, and exact configuration counts `(30, 30, 30, 30, 5)` of `125`.
- `Papers.arxiv_2111_05958.c5GatheringMatrix`,
  `Papers.arxiv_2111_05958.stickyLRWKernel_c5_lumpable`: reduced `4 × 4` transition matrix `B`
  and strong lumpability of `stickyLRWKernel (cycleGraph 5) 3 p`.
- `Papers.arxiv_2111_05958.c5GatheringDen1`,
  `Papers.arxiv_2111_05958.c5GatheringDen2`,
  `Papers.arxiv_2111_05958.c5GatheringTime1`–`c5GatheringTime4`,
  `Papers.arxiv_2111_05958.c5GatheringRandomTime`,
  `Papers.arxiv_2111_05958.c5GatheringMatrix_one_sub_mulVec`,
  `Papers.arxiv_2111_05958.c5Gathering_meanSetHittingTime`,
  `Papers.arxiv_2111_05958.c5Gathering_uniform_meanSetHittingTime`: exact rational absorption
  times and identification with `meanSetHittingTime` on `Fin 3 → Fin 5`.
- `Papers.arxiv_2111_05958.twenty_five_fourths_le_c5GatheringTime4`,
  `Papers.arxiv_2111_05958.c5GatheringTime1_certified_opt`–`c5GatheringRandomTime_certified_opt`:
  exact global minimum `t₄(1 / 5) = 25 / 4 = 6.25` and certified Table 1 optimality bounds.

## Source correspondence

- Section 5, Figures 7–8 (`name.tex` lines 968–1014): `c5ArcDist`, `c5TriState`,
  `card_c5TriState_*`.
- Section 5.1, Figure 10, matrix `B`, `t₁, …, t₄`, and Table 1 (`name.tex` lines 1015–1118):
  `c5GatheringMatrix`, `stickyLRWKernel_c5_lumpable`, `c5GatheringTime1`–`4`,
  `c5GatheringRandomTime`, `c5Gathering_meanSetHittingTime`,
  `twenty_five_fourths_le_c5GatheringTime4`, `c5GatheringTime1_certified_opt`–`RandomTime`.

## Formalization Notes

- **Section 5.1 (`name.tex` lines 1020–1024)**: Line 1020 states `"state 1 is (1, 1)"`, and Table 1
  (lines 1106–1107) pairs state `#1` with `(1, 1)` (`p̄ = 0.301, t̄₁ = 7.914`) and state `#2` with
  `(1, 2)` (`p̄ = 0.262, t̄₂ = 8.183`), matching the actual sticky-walk lumped matrix `B` (lines
  1037–1049) whose row 1 is `(1, 1)` and row 2 is `(1, 2)`. Lines 1021–1024 accidentally assign
  `d = (1, 1)` and `e = (1, 2)` and list the rows as `e(1), d(2)`. We index `c5TriState` with
  `0 = (1, 1)` and `1 = (1, 2)`, consistent with line 1020, matrix `B`, and Table 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2111_05958

/-! ### 1. Triangular arc-distance state classification and configuration counts on `C_5` -/

/-- Shortest cyclic step distance between two vertices of `cycleGraph 5`. -/
def c5ArcDist (u v : Fin 5) : ℕ :=
  min (v - u).val (u - v).val

/-- Definitional expansion of `c5ArcDist`. -/
theorem c5ArcDist_def (u v : Fin 5) :
    c5ArcDist u v = min (v - u).val (u - v).val := rfl

/-- `c5ArcDist u v` agrees with the graph distance on `cycleGraph 5`. -/
theorem c5ArcDist_eq_dist (u v : Fin 5) :
    c5ArcDist u v = (cycleGraph 5).dist u v := by
  have hconn : (cycleGraph 5).Connected := connected_cycleGraph_add_one
  by_cases huv : u = v
  · subst huv; simp [c5ArcDist_def]
  · by_cases hadj : (cycleGraph 5).Adj u v
    · have hd1 : (cycleGraph 5).dist u v = 1 := by
        have he : ((cycleGraph 5).dist u v : ℕ∞) = 1 :=
          (hconn u v).coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr hadj)
        exact_mod_cast he
      rw [hd1]
      revert huv hadj; fin_cases u <;> fin_cases v <;> decide
    · have h2le : 2 ≤ (cycleGraph 5).dist u v :=
        (two_le_dist_iff_ne_and_not_adj hconn u v).mpr ⟨huv, hadj⟩
      have hex : ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v := by
        revert huv hadj; fin_cases u <;> fin_cases v <;> decide
      obtain ⟨w, hw1, hw2⟩ := hex
      have hd2 : (cycleGraph 5).dist u v = 2 :=
        le_antisymm (SimpleGraph.dist_le (Walk.cons hw1 (Walk.cons hw2 Walk.nil))) h2le
      rw [hd2]
      revert huv hadj; fin_cases u <;> fin_cases v <;> decide

/-- Triangular arc-distance state classification `(j, k)` for three agents `x : Fin 3 → Fin 5`,
where `j ≤ k` are the two smallest pairwise cyclic distances:
- `0`: `(1, 1)` (state 1 in matrix `B` and Table 1),
- `1`: `(1, 2)` (state 2 in matrix `B` and Table 1),
- `2`: `(0, 1)` (state 3 in matrix `B` and Table 1),
- `3`: `(0, 2)` (state 4 in matrix `B` and Table 1),
- `4`: `(0, 0)` (absorbing gathered state 5). -/
def c5TriState (x : Fin 3 → Fin 5) : Fin 5 :=
  let d01 := c5ArcDist (x 0) (x 1)
  let d02 := c5ArcDist (x 0) (x 2)
  let d12 := c5ArcDist (x 1) (x 2)
  let j := min d01 (min d02 d12)
  let k := max (min d01 d02) (min (max d01 d02) d12)
  if j = 1 ∧ k = 1 then 0
  else if j = 1 ∧ k = 2 then 1
  else if j = 0 ∧ k = 1 then 2
  else if j = 0 ∧ k = 2 then 3
  else 4

/-- Definitional expansion of `c5TriState`. -/
theorem c5TriState_def (x : Fin 3 → Fin 5) :
    c5TriState x =
      let d01 := c5ArcDist (x 0) (x 1)
      let d02 := c5ArcDist (x 0) (x 2)
      let d12 := c5ArcDist (x 1) (x 2)
      let j := min d01 (min d02 d12)
      let k := max (min d01 d02) (min (max d01 d02) d12)
      if j = 1 ∧ k = 1 then 0
      else if j = 1 ∧ k = 2 then 1
      else if j = 0 ∧ k = 1 then 2
      else if j = 0 ∧ k = 2 then 3
      else 4 := rfl

/-- Gathering on `cycleGraph 5` for three agents is equivalent to `c5TriState x = 4`. -/
theorem isGathered_c5_iff (x : Fin 3 → Fin 5) :
    IsGathered x ↔ c5TriState x = 4 := by
  have hvec : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hvec, isGathered_def, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  generalize x 0 = a, x 1 = b, x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Social distancing at threshold `D = 1` on `cycleGraph 5` for three agents is equivalent to
`c5TriState x = 0 ∨ c5TriState x = 1`. -/
theorem isSociallyDistanced_c5_one_iff (x : Fin 3 → Fin 5) :
    IsSociallyDistanced (cycleGraph 5) 1 x ↔ c5TriState x = 0 ∨ c5TriState x = 1 := by
  rw [isSociallyDistanced_one_iff_injective connected_cycleGraph_add_one]
  have hvec : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [hvec]
  generalize x 0 = a, x 1 = b, x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- `30` of the `125` configurations on `C_5` have `c5TriState x = 0` (`(1, 1)`, `6 / 25`). -/
theorem card_c5TriState_zero :
    (Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5TriState x = 0).card = 30 := by decide

/-- `30` of the `125` configurations on `C_5` have `c5TriState x = 1` (`(1, 2)`, `6 / 25`). -/
theorem card_c5TriState_one :
    (Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5TriState x = 1).card = 30 := by decide

/-- `30` of the `125` configurations on `C_5` have `c5TriState x = 2` (`(0, 1)`, `6 / 25`). -/
theorem card_c5TriState_two :
    (Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5TriState x = 2).card = 30 := by decide

/-- `30` of the `125` configurations on `C_5` have `c5TriState x = 3` (`(0, 2)`, `6 / 25`). -/
theorem card_c5TriState_three :
    (Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5TriState x = 3).card = 30 := by decide

/-- `5` of the `125` configurations on `C_5` have `c5TriState x = 4` (`(0, 0)`, `1 / 25`). -/
theorem card_c5TriState_four :
    (Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5TriState x = 4).card = 5 := by decide

/-! ### 2. Dihedral/permutation symmetry and strong lumpability for sticky gathering -/

private def d5Map (s : Bool) (c : Fin 5) : Equiv.Perm (Fin 5) :=
  if s then (Equiv.neg (Fin 5)).trans (Equiv.addRight c) else Equiv.addRight c

private lemma d5Map_adj (s : Bool) (c u v : Fin 5) :
    (cycleGraph 5).Adj (d5Map s c u) (d5Map s c v) ↔ (cycleGraph 5).Adj u v := by
  fin_cases s <;> fin_cases c <;> fin_cases u <;> fin_cases v <;> decide

private lemma c5ArcDist_d5Map (s : Bool) (c u v : Fin 5) :
    c5ArcDist (d5Map s c u) (d5Map s c v) = c5ArcDist u v := by
  fin_cases s <;> fin_cases c <;> fin_cases u <;> fin_cases v <;> decide

private lemma c5TriState_d5Map (s : Bool) (c : Fin 5) (x : Fin 3 → Fin 5) :
    c5TriState (d5Map s c ∘ x) = c5TriState x := by
  simp only [c5TriState, Function.comp_apply, c5ArcDist_d5Map]

private lemma c5TriState_comp_perm (τ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 5) :
    c5TriState (x ∘ τ) = c5TriState x := by
  have hvec : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  have hvec' : x ∘ τ = ![x (τ 0), x (τ 1), x (τ 2)] := by ext i; fin_cases i <;> rfl
  have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have h02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have h12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  rw [hvec', hvec]
  generalize hi0 : τ 0 = i0, hi1 : τ 1 = i1, hi2 : τ 2 = i2
  rw [hi0, hi1] at h01; rw [hi0, hi2] at h02; rw [hi1, hi2] at h12
  generalize x 0 = a, x 1 = b, x 2 = c
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
  all_goals first
    | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
    | (fin_cases a <;> fin_cases b <;> fin_cases c <;> decide)

private lemma c5_degree (u : Fin 5) : (cycleGraph 5).degree u = 2 := by fin_cases u <;> decide

private lemma lrwStepProb_c5 (p : ℝ) (u v : Fin 5) :
    lrwStepProb (cycleGraph 5) p u v =
      if v = u then p else if (cycleGraph 5).Adj u v then (1 - p) / 2 else 0 := by
  have hdeg : (cycleGraph 5).degree u = 2 := c5_degree u
  rw [lrwStepProb_of_degree_pos (by omega), hdeg]; norm_num

private lemma lrwStepProb_c5_d5Map (s : Bool) (c : Fin 5) (p : ℝ) (u v : Fin 5) :
    lrwStepProb (cycleGraph 5) p (d5Map s c u) (d5Map s c v) =
      lrwStepProb (cycleGraph 5) p u v := by
  simp only [lrwStepProb_c5, (d5Map s c).injective.eq_iff, d5Map_adj]

private lemma stickyLRWProb_c5_d5Map (s : Bool) (c : Fin 5) (p : ℝ) (x y : Fin 3 → Fin 5) :
    stickyLRWProb (cycleGraph 5) 3 p (d5Map s c ∘ x) (d5Map s c ∘ y) =
      stickyLRWProb (cycleGraph 5) 3 p x y := by
  let g := d5Map s c
  let φ (f : Fin 5 → Fin 5) : Fin 5 → Fin 5 := g.symm ∘ f ∘ g
  let ψ (f : Fin 5 → Fin 5) : Fin 5 → Fin 5 := g ∘ f ∘ g.symm
  simp only [stickyLRWProb_def]
  refine Finset.sum_bij (fun f _ ↦ φ f) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
    have hi : f (g (x i)) = g (y i) := congr_fun hf.2 i
    dsimp [φ]
    rw [hi, Equiv.symm_apply_apply]
  · intro f₁ _ f₂ _ h
    funext v
    have hv := congr_fun h (g.symm v)
    dsimp [φ] at hv
    simp only [Equiv.apply_symm_apply] at hv
    exact g.symm.injective hv
  · intro f' hf'
    rw [Finset.mem_filter] at hf'
    refine ⟨ψ f', Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩,
      funext fun v ↦ by dsimp [φ, ψ]; simp⟩
    have hi : f' (x i) = y i := congr_fun hf'.2 i
    dsimp [ψ]
    rw [Equiv.symm_apply_apply, hi]
  · intro f _
    rw [← Fintype.prod_equiv g _ (fun v ↦ lrwStepProb (cycleGraph 5) p v (f v)) (fun _ ↦ rfl)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hφ : f (g u) = g (φ f u) := by dsimp [φ]; simp
    rw [hφ]
    exact lrwStepProb_c5_d5Map s c p u (φ f u)

private lemma stickyLRWProb_c5_comp_perm (τ : Equiv.Perm (Fin 3)) (p : ℝ) (x y : Fin 3 → Fin 5) :
    stickyLRWProb (cycleGraph 5) 3 p (x ∘ τ) (y ∘ τ) = stickyLRWProb (cycleGraph 5) 3 p x y := by
  simp only [stickyLRWProb_def]
  congr 1; ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Function.comp_apply]
  exact ⟨fun h k ↦ by simpa using h (τ.symm k), fun h k ↦ h (τ k)⟩

private def c5GatherRep : Fin 4 → Fin 3 → Fin 5
  | 0 => ![0, 1, 2]
  | 1 => ![0, 1, 3]
  | 2 => ![0, 0, 1]
  | 3 => ![0, 0, 2]

private lemma exists_d5_perm_of_c5TriState {x : Fin 3 → Fin 5} {i : Fin 4}
    (hx : c5TriState x = i.castAdd 1) :
    ∃ (s : Bool) (c : Fin 5) (τ : Equiv.Perm (Fin 3)),
      x = d5Map s c ∘ c5GatherRep i ∘ τ := by
  let x' : Fin 3 → Fin 5 := fun k ↦ x k - x 0
  have hxx' : x = d5Map false (x 0) ∘ x' := funext fun k ↦ by
    simp [d5Map, x', sub_add_cancel]
  have hx'state : c5TriState x' = i.castAdd 1 := by
    rw [← hx, hxx', c5TriState_d5Map]
  suffices h : ∃ (s : Bool) (c : Fin 5) (τ : Equiv.Perm (Fin 3)),
      x' = d5Map s c ∘ c5GatherRep i ∘ τ by
    obtain ⟨s, c, τ, hrep⟩ := h
    revert hxx'
    generalize x 0 = x0
    intro hxx'
    by_cases hs : s
    · refine ⟨true, c + x0, τ, ?_⟩
      rw [hxx', hrep]; ext k; simp [d5Map, hs, add_assoc]
    · refine ⟨false, c + x0, τ, ?_⟩
      rw [hxx', hrep]; ext k; simp [d5Map, hs, add_assoc]
  have hx'vec : x' = ![0, x' 1, x' 2] := by
    ext k; fin_cases k <;> simp [x']
  rw [hx'vec] at hx'state ⊢
  generalize x' 1 = b, x' 2 = c at hx'state ⊢
  fin_cases i <;> fin_cases b <;> fin_cases c
  all_goals first
    | (exfalso; revert hx'state; decide)
    | (refine ⟨false, 0, 1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 0, Equiv.swap 1 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 0, Equiv.swap 0 1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 2, Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 2, Equiv.swap 1 2 * Equiv.swap 0 1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 3, Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 3, Equiv.swap 1 2 * Equiv.swap 0 1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 4, Equiv.swap 0 1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 4, Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 4, Equiv.swap 0 1 * Equiv.swap 1 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨true, 0, 1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨true, 0, Equiv.swap 1 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨true, 1, Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨true, 2, Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)

private def fin5VecEquiv : (Fin 5 × Fin 5 × Fin 5) ≃ (Fin 3 → Fin 5) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun y := (y 0, y 1, y 2)
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i <;> rfl

private lemma sum_fin5_vec {M : Type*} [AddCommMonoid M] (g : (Fin 3 → Fin 5) → M) :
    ∑ y : Fin 3 → Fin 5, g y = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, g ![a, b, c] := by
  rw [← Fintype.sum_equiv fin5VecEquiv _ g (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]; rfl

private lemma stickyLRWProb_c5GatherRep_vec (p : ℝ) (i : Fin 4) (a b c : Fin 5) :
    stickyLRWProb (cycleGraph 5) 3 p (c5GatherRep i) ![a, b, c] =
      match i with
      | 0 => lrwStepProb (cycleGraph 5) p 0 a * lrwStepProb (cycleGraph 5) p 1 b *
          lrwStepProb (cycleGraph 5) p 2 c
      | 1 => lrwStepProb (cycleGraph 5) p 0 a * lrwStepProb (cycleGraph 5) p 1 b *
          lrwStepProb (cycleGraph 5) p 3 c
      | 2 => if a = b then lrwStepProb (cycleGraph 5) p 0 a * lrwStepProb (cycleGraph 5) p 1 c
          else 0
      | 3 => if a = b then lrwStepProb (cycleGraph 5) p 0 a * lrwStepProb (cycleGraph 5) p 2 c
          else 0 := by
  fin_cases i
  · dsimp [c5GatherRep]
    rw [stickyLRWProb_of_injective (cycleGraph 5) p (by decide), Fin.prod_univ_three]; rfl
  · dsimp [c5GatherRep]
    rw [stickyLRWProb_of_injective (cycleGraph 5) p (by decide), Fin.prod_univ_three]; rfl
  · by_cases hab : a = b
    · subst hab; dsimp [c5GatherRep]
      rw [stickyLRWProb_of_two_nodes (cycleGraph 5) p (i₀ := 0) (i₁ := 2) (by decide)
        (fun k ↦ by fin_cases k <;> simp) (fun k ↦ by fin_cases k <;> simp)]
      simp
    · dsimp [c5GatherRep]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      exact stickyLRWProb_eq_zero_of_not_coalesced (cycleGraph 5) p (i := 0) (j := 1) rfl hab
  · by_cases hab : a = b
    · subst hab; dsimp [c5GatherRep]
      rw [stickyLRWProb_of_two_nodes (cycleGraph 5) p (i₀ := 0) (i₁ := 2) (by decide)
        (fun k ↦ by fin_cases k <;> simp) (fun k ↦ by fin_cases k <;> simp)]
      simp
    · dsimp [c5GatherRep]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      exact stickyLRWProb_eq_zero_of_not_coalesced (cycleGraph 5) p (i := 0) (j := 1) rfl hab

/-- Reduced `4 × 4` transition matrix `B(p)` on the four non-absorbing states `(1, 1)`, `(1, 2)`,
`(0, 1)`, `(0, 2)` for coalescing sticky gathering on `cycleGraph 5` (`q = 1 - p`). -/
noncomputable def c5GatheringMatrix (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let q := 1 - p
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => p ^ 3 + p * q ^ 2 / 2 + q ^ 3 / 2
    | 0, 1 => p ^ 2 * q + 3 * p * q ^ 2 / 4 + q ^ 3 / 4
    | 0, 2 => p ^ 2 * q + p * q ^ 2 / 2 + q ^ 3 / 4
    | 0, 3 => p ^ 2 * q + p * q ^ 2
    | 1, 0 => p ^ 2 * q + 3 * p * q ^ 2 / 4 + q ^ 3 / 4
    | 1, 1 => p ^ 3 + p ^ 2 * q + 3 * p * q ^ 2 / 4 + q ^ 3 / 4
    | 1, 2 => p * q ^ 2 / 2 + q ^ 3 / 4
    | 1, 3 => p ^ 2 * q + p * q ^ 2 + q ^ 3 / 4
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => p ^ 2 + 3 * q ^ 2 / 4
    | 2, 3 => p * q + q ^ 2 / 4
    | 3, 0 => 0
    | 3, 1 => 0
    | 3, 2 => p * q + q ^ 2 / 4
    | 3, 3 => p ^ 2 + p * q + q ^ 2 / 2

/-- Definitional expansion of `c5GatheringMatrix`. -/
theorem c5GatheringMatrix_def (p : ℝ) (i j : Fin 4) :
    c5GatheringMatrix p i j =
      let q := 1 - p
      match i, j with
      | 0, 0 => p ^ 3 + p * q ^ 2 / 2 + q ^ 3 / 2
      | 0, 1 => p ^ 2 * q + 3 * p * q ^ 2 / 4 + q ^ 3 / 4
      | 0, 2 => p ^ 2 * q + p * q ^ 2 / 2 + q ^ 3 / 4
      | 0, 3 => p ^ 2 * q + p * q ^ 2
      | 1, 0 => p ^ 2 * q + 3 * p * q ^ 2 / 4 + q ^ 3 / 4
      | 1, 1 => p ^ 3 + p ^ 2 * q + 3 * p * q ^ 2 / 4 + q ^ 3 / 4
      | 1, 2 => p * q ^ 2 / 2 + q ^ 3 / 4
      | 1, 3 => p ^ 2 * q + p * q ^ 2 + q ^ 3 / 4
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => p ^ 2 + 3 * q ^ 2 / 4
      | 2, 3 => p * q + q ^ 2 / 4
      | 3, 0 => 0
      | 3, 1 => 0
      | 3, 2 => p * q + q ^ 2 / 4
      | 3, 3 => p ^ 2 + p * q + q ^ 2 / 2 := rfl

private abbrev Poly3Z := ℤ × ℤ × ℤ × ℤ

private noncomputable def evalPoly3Z (p : ℝ) (c : Poly3Z) : ℝ :=
  ((c.1 : ℝ) + (c.2.1 : ℝ) * p + (c.2.2.1 : ℝ) * p ^ 2 + (c.2.2.2 : ℝ) * p ^ 3) / 8

private def mulPoly3Z (a b : Poly3Z) : Poly3Z :=
  (a.1 * b.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

private lemma evalPoly3Z_mul_lin (p : ℝ) (a b : Poly3Z)
    (ha : a.2.2.2 = 0) (hb : b.2.2.1 = 0 ∧ b.2.2.2 = 0) :
    evalPoly3Z p (mulPoly3Z a b) = 8 * evalPoly3Z p a * evalPoly3Z p b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  obtain ⟨rfl, rfl⟩ := hb
  subst ha
  simp only [evalPoly3Z, mulPoly3Z, Int.cast_add, Int.cast_mul, Int.cast_zero,
    zero_mul, mul_zero, add_zero]
  ring

private noncomputable def evalPoly3ZHom (p : ℝ) : Poly3Z →+ ℝ where
  toFun := evalPoly3Z p
  map_zero' := by simp [evalPoly3Z]
  map_add' := fun a b ↦ by simp only [evalPoly3Z, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

private lemma c5_adj_iff (u v : Fin 5) :
    (cycleGraph 5).Adj u v ↔ (v - u = 1 ∨ u - v = 1) := by
  fin_cases u <;> fin_cases v <;> decide

private def c5StepPoly2 (u v : Fin 5) : Poly3Z :=
  if v = u then (0, 2, 0, 0)
  else if v - u = 1 ∨ u - v = 1 then (1, -1, 0, 0)
  else (0, 0, 0, 0)

private lemma c5StepPoly2_lin (u v : Fin 5) :
    (c5StepPoly2 u v).2.2.1 = 0 ∧ (c5StepPoly2 u v).2.2.2 = 0 := by
  simp only [c5StepPoly2]; split_ifs <;> simp

private lemma lrwStepProb_c5_poly (p : ℝ) (u v : Fin 5) :
    lrwStepProb (cycleGraph 5) p u v = 4 * evalPoly3Z p (c5StepPoly2 u v) := by
  simp only [lrwStepProb_c5, c5_adj_iff, c5StepPoly2, evalPoly3Z]
  split_ifs <;> simp <;> ring

private def c5GatherTermPoly (i j : Fin 4) (a b c : Fin 5) : Poly3Z :=
  if c5TriState ![a, b, c] = j.castAdd 1 then
    match i with
    | 0 => mulPoly3Z (mulPoly3Z (c5StepPoly2 0 a) (c5StepPoly2 1 b)) (c5StepPoly2 2 c)
    | 1 => mulPoly3Z (mulPoly3Z (c5StepPoly2 0 a) (c5StepPoly2 1 b)) (c5StepPoly2 3 c)
    | 2 => if a = b then mulPoly3Z (mulPoly3Z (c5StepPoly2 0 a) (c5StepPoly2 1 c)) (2, 0, 0, 0)
           else (0, 0, 0, 0)
    | 3 => if a = b then mulPoly3Z (mulPoly3Z (c5StepPoly2 0 a) (c5StepPoly2 2 c)) (2, 0, 0, 0)
           else (0, 0, 0, 0)
  else (0, 0, 0, 0)

private lemma c5GatherTerm_eq_poly (p : ℝ) (i j : Fin 4) (a b c : Fin 5) :
    (if c5TriState ![a, b, c] = j.castAdd 1 then
      stickyLRWProb (cycleGraph 5) 3 p (c5GatherRep i) ![a, b, c] else 0) =
      evalPoly3Z p (c5GatherTermPoly i j a b c) := by
  have hconst2 : evalPoly3Z p (2, 0, 0, 0) = 1 / 4 := by simp [evalPoly3Z]; norm_num
  have hlin2 : ∀ u₁ v₁ u₂ v₂,
      (mulPoly3Z (c5StepPoly2 u₁ v₁) (c5StepPoly2 u₂ v₂)).2.2.2 = 0 := fun u₁ v₁ u₂ v₂ ↦ by
    simp [mulPoly3Z, c5StepPoly2_lin]
  simp only [c5GatherTermPoly]
  fin_cases i <;> dsimp only
  · split_ifs with hst
    · simp only [stickyLRWProb_c5GatherRep_vec, lrwStepProb_c5_poly,
        evalPoly3Z_mul_lin _ _ _ (hlin2 _ _ _ _) (c5StepPoly2_lin _ _),
        evalPoly3Z_mul_lin _ _ _ (c5StepPoly2_lin _ _).2 (c5StepPoly2_lin _ _)]; ring
    · simp [evalPoly3Z]
  · split_ifs with hst
    · simp only [stickyLRWProb_c5GatherRep_vec, lrwStepProb_c5_poly,
        evalPoly3Z_mul_lin _ _ _ (hlin2 _ _ _ _) (c5StepPoly2_lin _ _),
        evalPoly3Z_mul_lin _ _ _ (c5StepPoly2_lin _ _).2 (c5StepPoly2_lin _ _)]; ring
    · simp [evalPoly3Z]
  · split_ifs with hst hab
    · simp only [stickyLRWProb_c5GatherRep_vec, hab, ↓reduceIte, lrwStepProb_c5_poly,
        evalPoly3Z_mul_lin _ _ _ (hlin2 _ _ _ _) (by simp : ((2, 0, 0, 0) : Poly3Z).2.2.1 = 0 ∧
          ((2, 0, 0, 0) : Poly3Z).2.2.2 = 0),
        evalPoly3Z_mul_lin _ _ _ (c5StepPoly2_lin _ _).2 (c5StepPoly2_lin _ _), hconst2]; ring
    · simp [stickyLRWProb_c5GatherRep_vec, hab, evalPoly3Z]
    · simp [evalPoly3Z]
  · split_ifs with hst hab
    · simp only [stickyLRWProb_c5GatherRep_vec, hab, ↓reduceIte, lrwStepProb_c5_poly,
        evalPoly3Z_mul_lin _ _ _ (hlin2 _ _ _ _) (by simp : ((2, 0, 0, 0) : Poly3Z).2.2.1 = 0 ∧
          ((2, 0, 0, 0) : Poly3Z).2.2.2 = 0),
        evalPoly3Z_mul_lin _ _ _ (c5StepPoly2_lin _ _).2 (c5StepPoly2_lin _ _), hconst2]; ring
    · simp [stickyLRWProb_c5GatherRep_vec, hab, evalPoly3Z]
    · simp [evalPoly3Z]

private def c5GatherTargetPoly : Fin 4 → Fin 4 → Poly3Z
  | 0, 0 => (4, -8, 4, 8)
  | 0, 1 => (2, 0, 2, -4)
  | 0, 2 => (2, -2, 6, -6)
  | 0, 3 => (0, 8, -8, 0)
  | 1, 0 => (2, 0, 2, -4)
  | 1, 1 => (2, 0, 2, 4)
  | 1, 2 => (2, -2, -2, 2)
  | 1, 3 => (2, 2, -2, -2)
  | 2, 0 => (0, 0, 0, 0)
  | 2, 1 => (0, 0, 0, 0)
  | 2, 2 => (6, -12, 14, 0)
  | 2, 3 => (2, 4, -6, 0)
  | 3, 0 => (0, 0, 0, 0)
  | 3, 1 => (0, 0, 0, 0)
  | 3, 2 => (2, 4, -6, 0)
  | 3, 3 => (4, 0, 4, 0)

private lemma sum_c5GatherTermPoly (i j : Fin 4) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, c5GatherTermPoly i j a b c) =
      c5GatherTargetPoly i j := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;> decide

/-- Strong lumpability of `stickyLRWKernel (cycleGraph 5) 3 p` onto `c5GatheringMatrix p` for
all `p ∈ [0, 1]`. -/
theorem stickyLRWKernel_c5_lumpable {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin 3 → Fin 5} {i : Fin 4} (hx : c5TriState x = i.castAdd 1) (j : Fin 4) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 5 ↦ c5TriState y = j.castAdd 1),
      (stickyLRWKernel (cycleGraph 5) 3 p x {y}).toReal = c5GatheringMatrix p i j := by
  simp_rw [stickyLRWKernel_toReal_singleton (cycleGraph 5) 3 hp.1 hp.2]
  obtain ⟨s, c, τ, rfl⟩ := exists_d5_perm_of_c5TriState hx
  let e : (Fin 3 → Fin 5) ≃ (Fin 3 → Fin 5) :=
    { toFun := fun y ↦ d5Map s c ∘ y ∘ τ
      invFun := fun y ↦ (d5Map s c).symm ∘ y ∘ τ.symm
      left_inv := fun y ↦ funext fun k ↦ by simp
      right_inv := fun y ↦ funext fun k ↦ by simp }
  have hsum :
      ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 5 ↦ c5TriState y = j.castAdd 1),
        stickyLRWProb (cycleGraph 5) 3 p (d5Map s c ∘ c5GatherRep i ∘ τ) y =
      ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 5 ↦ c5TriState y = j.castAdd 1),
        stickyLRWProb (cycleGraph 5) 3 p (c5GatherRep i) y := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Fintype.sum_equiv e _ (fun y ↦ if c5TriState y = j.castAdd 1 then
        stickyLRWProb (cycleGraph 5) 3 p (d5Map s c ∘ c5GatherRep i ∘ τ) y else 0) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change (if c5TriState (d5Map s c ∘ y ∘ τ) = j.castAdd 1 then
      stickyLRWProb (cycleGraph 5) 3 p (d5Map s c ∘ c5GatherRep i ∘ τ) (d5Map s c ∘ y ∘ τ) else 0) =
      if c5TriState y = j.castAdd 1 then stickyLRWProb (cycleGraph 5) 3 p (c5GatherRep i) y else 0
    rw [c5TriState_d5Map, c5TriState_comp_perm, stickyLRWProb_c5_d5Map,
      stickyLRWProb_c5_comp_perm]
  rw [hsum, Finset.sum_filter, sum_fin5_vec]
  simp_rw [c5GatherTerm_eq_poly]
  have heval :
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, evalPoly3Z p (c5GatherTermPoly i j a b c)) =
      evalPoly3Z p (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, c5GatherTermPoly i j a b c) := by
    change ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, evalPoly3ZHom p (c5GatherTermPoly i j a b c) =
      evalPoly3ZHom p (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, c5GatherTermPoly i j a b c)
    simp only [map_sum]
  rw [heval, sum_c5GatherTermPoly]
  fin_cases i <;> fin_cases j <;>
    · simp only [evalPoly3Z, c5GatherTargetPoly, c5GatheringMatrix_def]
      ring

/-! ### 3. Exact rational absorption times and mean hitting time identities -/

/-- First denominator polynomial `D₁(p)` in the exact gathering absorption times `t₁, t₂`. -/
def c5GatheringDen1 (p : ℝ) : ℝ :=
  (1 - p) * (5 + 72 * p + 274 * p ^ 2 + 420 * p ^ 3 + 349 * p ^ 4 + 140 * p ^ 5 + 20 * p ^ 6)

/-- Definitional expansion of `c5GatheringDen1`. -/
theorem c5GatheringDen1_def (p : ℝ) :
    c5GatheringDen1 p =
      (1 - p) * (5 + 72 * p + 274 * p ^ 2 + 420 * p ^ 3 + 349 * p ^ 4 + 140 * p ^ 5 +
        20 * p ^ 6) := rfl

/-- Second denominator polynomial `D₂(p) = (1 - p)(1 + 10p + 5p²)` in `t₃, t₄`. -/
def c5GatheringDen2 (p : ℝ) : ℝ :=
  1 + 9 * p - 5 * p ^ 2 - 5 * p ^ 3

/-- Definitional expansion of `c5GatheringDen2`. -/
theorem c5GatheringDen2_def (p : ℝ) :
    c5GatheringDen2 p = 1 + 9 * p - 5 * p ^ 2 - 5 * p ^ 3 := rfl

/-- Positivity of `c5GatheringDen1 p` on `[0, 1)`. -/
theorem c5GatheringDen1_pos {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) : 0 < c5GatheringDen1 p := by
  have h1 : 0 < 1 - p := sub_pos.mpr hp.2
  have h2 : 0 < 5 + 72 * p + 274 * p ^ 2 + 420 * p ^ 3 + 349 * p ^ 4 + 140 * p ^ 5 +
      20 * p ^ 6 := by have := hp.1; positivity
  exact mul_pos h1 h2

/-- Positivity of `c5GatheringDen2 p` on `[0, 1)`. -/
theorem c5GatheringDen2_pos {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) : 0 < c5GatheringDen2 p := by
  have hfac : c5GatheringDen2 p = (1 - p) * (1 + 10 * p + 5 * p ^ 2) := by
    rw [c5GatheringDen2_def]; ring
  rw [hfac]
  have h1 : 0 < 1 - p := sub_pos.mpr hp.2
  have h2 : 0 < 1 + 10 * p + 5 * p ^ 2 := by have := hp.1; positivity
  exact mul_pos h1 h2

/-- Expected sticky gathering time `t₁(p)` starting from state 1 (`(1, 1)`). -/
noncomputable def c5GatheringTime1 (p : ℝ) : ℝ :=
  8 * (9 + 58 * p + 152 * p ^ 2 + 170 * p ^ 3 + 103 * p ^ 4 + 20 * p ^ 5) / c5GatheringDen1 p

/-- Definitional expansion of `c5GatheringTime1`. -/
theorem c5GatheringTime1_def (p : ℝ) :
    c5GatheringTime1 p =
      8 * (9 + 58 * p + 152 * p ^ 2 + 170 * p ^ 3 + 103 * p ^ 4 + 20 * p ^ 5) /
        c5GatheringDen1 p := rfl

/-- Expected sticky gathering time `t₂(p)` starting from state 2 (`(1, 2)`). -/
noncomputable def c5GatheringTime2 (p : ℝ) : ℝ :=
  4 * (16 + 121 * p + 331 * p ^ 2 + 385 * p ^ 3 + 249 * p ^ 4 + 50 * p ^ 5) / c5GatheringDen1 p

/-- Definitional expansion of `c5GatheringTime2`. -/
theorem c5GatheringTime2_def (p : ℝ) :
    c5GatheringTime2 p =
      4 * (16 + 121 * p + 331 * p ^ 2 + 385 * p ^ 3 + 249 * p ^ 4 + 50 * p ^ 5) /
        c5GatheringDen1 p := rfl

/-- Expected sticky gathering time `t₃(p)` starting from state 3 (`(0, 1)`). -/
noncomputable def c5GatheringTime3 (p : ℝ) : ℝ :=
  (12 + 20 * p) / c5GatheringDen2 p

/-- Definitional expansion of `c5GatheringTime3`. -/
theorem c5GatheringTime3_def (p : ℝ) :
    c5GatheringTime3 p = (12 + 20 * p) / c5GatheringDen2 p := rfl

/-- Expected sticky gathering time `t₄(p)` starting from state 4 (`(0, 2)`). -/
noncomputable def c5GatheringTime4 (p : ℝ) : ℝ :=
  (8 + 40 * p) / c5GatheringDen2 p

/-- Definitional expansion of `c5GatheringTime4`. -/
theorem c5GatheringTime4_def (p : ℝ) :
    c5GatheringTime4 p = (8 + 40 * p) / c5GatheringDen2 p := rfl

/-- Expected sticky gathering time starting from a uniform random configuration on `C_5`. -/
noncomputable def c5GatheringRandomTime (p : ℝ) : ℝ :=
  (6 / 25) * (c5GatheringTime1 p + c5GatheringTime2 p + c5GatheringTime3 p + c5GatheringTime4 p)

/-- Definitional expansion of `c5GatheringRandomTime`. -/
theorem c5GatheringRandomTime_def (p : ℝ) :
    c5GatheringRandomTime p =
      (6 / 25) *
        (c5GatheringTime1 p + c5GatheringTime2 p + c5GatheringTime3 p + c5GatheringTime4 p) := rfl

/-- Linear fundamental-matrix equation `(I₄ - B(p)) *ᵥ [t₁, t₂, t₃, t₄] = 1` for `p ∈ [0, 1)`. -/
theorem c5GatheringMatrix_one_sub_mulVec {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (1 - c5GatheringMatrix p).mulVec
      ![c5GatheringTime1 p, c5GatheringTime2 p, c5GatheringTime3 p, c5GatheringTime4 p] =
      fun _ ↦ 1 := by
  have hd1 : c5GatheringDen1 p ≠ 0 := (c5GatheringDen1_pos hp).ne'
  have hd2 : c5GatheringDen2 p ≠ 0 := (c5GatheringDen2_pos hp).ne'
  ext i
  fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, c5GatheringMatrix_def,
        c5GatheringTime1_def, c5GatheringTime2_def, c5GatheringTime3_def, c5GatheringTime4_def]
      field_simp [hd1, hd2]
      simp only [c5GatheringDen1_def, c5GatheringDen2_def]
      ring

private lemma c5GatheringMatrix_canExit {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) (i : Fin 4) :
    CanExit (c5GatheringMatrix p) i := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hp0 := hp.1
  have hex3 : CanExit (c5GatheringMatrix p) 3 := CanExit.direct <| by
    have hrow : ∑ j : Fin 4, c5GatheringMatrix p 3 j = 1 - (1 - p) ^ 2 / 4 := by
      simp only [Fin.sum_univ_four, c5GatheringMatrix_def]; ring
    rw [hrow]; have : 0 < (1 - p) ^ 2 / 4 := by positivity
    linarith
  have hex2 : CanExit (c5GatheringMatrix p) 2 := CanExit.step (q' := 3) (by
    simp only [c5GatheringMatrix_def]; positivity) hex3
  fin_cases i
  · refine CanExit.step (q' := 2) ?_ hex2
    simp only [c5GatheringMatrix_def]; positivity
  · refine CanExit.step (q' := 2) ?_ hex2
    simp only [c5GatheringMatrix_def]; positivity
  · exact hex2
  · exact hex3

/-- Exact expected gathering time `(stickyLRWKernel (cycleGraph 5) 3 p).meanSetHittingTime` from
every configuration `x : Fin 3 → Fin 5` for `p ∈ [0, 1)`. -/
theorem c5Gathering_meanSetHittingTime {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) (x : Fin 3 → Fin 5) :
    @Kernel.meanSetHittingTime _ _ (stickyLRWKernel (cycleGraph 5) 3 p)
        (isMarkovKernel_stickyLRWKernel (cycleGraph 5) 3 hp.1 hp.2.le)
        {y | IsGathered y} x =
      if hx : c5TriState x = 4 then 0
      else ENNReal.ofReal (![c5GatheringTime1 p, c5GatheringTime2 p, c5GatheringTime3 p,
        c5GatheringTime4 p] ⟨c5TriState x, by omega⟩) := by
  let _ := isMarkovKernel_stickyLRWKernel (cycleGraph 5) 3 hp.1 hp.2.le
  have hset : ({y : Fin 3 → Fin 5 | IsGathered y} : Set (Fin 3 → Fin 5)) =
      c5TriState ⁻¹' ({4} : Set (Fin 5)) := by ext y; exact isGathered_c5_iff y
  rw [hset]
  let eQ : {q : Fin 5 // q ∉ ({4} : Set (Fin 5))} ≃ Fin 4 :=
    { toFun := fun q ↦ ⟨q.1, by have := q.2; simp at this; omega⟩
      invFun := fun i ↦ ⟨i.castAdd 1, by simp [Fin.ext_iff]; omega⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨i, _⟩ ↦ rfl }
  let B_Q : Matrix {q : Fin 5 // q ∉ ({4} : Set (Fin 5))}
      {q : Fin 5 // q ∉ ({4} : Set (Fin 5))} ℝ :=
    Matrix.of fun q q' ↦ c5GatheringMatrix p (eQ q) (eQ q')
  let t_Q : {q : Fin 5 // q ∉ ({4} : Set (Fin 5))} → ℝ :=
    fun q ↦ ![c5GatheringTime1 p, c5GatheringTime2 p, c5GatheringTime3 p, c5GatheringTime4 p]
      (eQ q)
  have hlump : ∀ (z : Fin 3 → Fin 5) (hz : c5TriState z ∉ ({4} : Set (Fin 5)))
      (q' : {q : Fin 5 // q ∉ ({4} : Set (Fin 5))}),
      ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 5 ↦ c5TriState y = q'.1),
        (stickyLRWKernel (cycleGraph 5) 3 p z {y}).toReal = B_Q ⟨c5TriState z, hz⟩ q' := by
    intro z hz q'
    have h1 : (eQ ⟨c5TriState z, hz⟩).castAdd 1 = c5TriState z := Fin.ext rfl
    have h2 : (eQ q').castAdd 1 = q'.1 := Fin.ext rfl
    rw [← h2]; exact stickyLRWKernel_c5_lumpable ⟨hp.1, hp.2.le⟩ h1.symm (eQ q')
  have hexit : ∀ q : {q : Fin 5 // q ∉ ({4} : Set (Fin 5))}, CanExit B_Q q := by
    intro q
    suffices ∀ i : Fin 4, CanExit (c5GatheringMatrix p) i → CanExit B_Q (eQ.symm i) by
      simpa using this (eQ q) (c5GatheringMatrix_canExit hp (eQ q))
    intro i hi
    induction hi with
    | @direct k hlt =>
      refine CanExit.direct ?_
      simp only [B_Q, Matrix.of_apply, Equiv.apply_symm_apply]
      rw [Fintype.sum_equiv eQ _ (fun j ↦ c5GatheringMatrix p k j) (fun _ ↦ rfl)]; exact hlt
    | @step k k' hB _ ih =>
      refine CanExit.step (q' := eQ.symm k') ?_ ih
      simp only [B_Q, Matrix.of_apply, Equiv.apply_symm_apply]
      exact hB
  have ht_nonneg : ∀ q, 0 ≤ t_Q q := by
    intro q; have hd1 := c5GatheringDen1_pos hp; have hd2 := c5GatheringDen2_pos hp
    have hp0 := hp.1
    rcases hq : eQ q with ⟨_ | _ | _ | _ | k, hk⟩
    · dsimp [t_Q]; rw [hq]; dsimp [c5GatheringTime1]; positivity
    · dsimp [t_Q]; rw [hq]; dsimp [c5GatheringTime2]; positivity
    · dsimp [t_Q]; rw [hq]; dsimp [c5GatheringTime3]; positivity
    · dsimp [t_Q]; rw [hq]; dsimp [c5GatheringTime4]; positivity
    · omega
  have heq : (1 - B_Q).mulVec t_Q = fun _ ↦ 1 := by
    ext q
    have hrow := congr_fun (c5GatheringMatrix_one_sub_mulVec hp) (eQ q)
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, B_Q, t_Q,
      Matrix.of_apply] at hrow ⊢
    rw [Fintype.sum_equiv eQ _ (fun j ↦
      ((if eQ q = j then (1 : ℝ) else 0) - c5GatheringMatrix p (eQ q) j) *
        ![c5GatheringTime1 p, c5GatheringTime2 p, c5GatheringTime3 p, c5GatheringTime4 p] j)
      (fun q' ↦ by simp [eQ.injective.eq_iff])]
    exact hrow
  rw [meanSetHittingTime_eq_of_lumped (stickyLRWKernel (cycleGraph 5) 3 p) c5TriState
    ({4} : Set (Fin 5)) B_Q hlump hexit ht_nonneg heq x]
  by_cases hx : c5TriState x = 4
  · simp [hx]
  · simp [hx, t_Q, eQ]

/-- Uniform random-start expected gathering time on `cycleGraph 5` for `p ∈ [0, 1)`. -/
theorem c5Gathering_uniform_meanSetHittingTime {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (∑ x : Fin 3 → Fin 5,
      @Kernel.meanSetHittingTime _ _ (stickyLRWKernel (cycleGraph 5) 3 p)
        (isMarkovKernel_stickyLRWKernel (cycleGraph 5) 3 hp.1 hp.2.le)
        {y | IsGathered y} x) / 125 =
      ENNReal.ofReal (c5GatheringRandomTime p) := by
  let _ := isMarkovKernel_stickyLRWKernel (cycleGraph 5) 3 hp.1 hp.2.le
  simp_rw [c5Gathering_meanSetHittingTime hp]
  have hd1 := c5GatheringDen1_pos hp; have hd2 := c5GatheringDen2_pos hp; have hp0 := hp.1
  have ht1 : 0 ≤ c5GatheringTime1 p := by dsimp [c5GatheringTime1]; positivity
  have ht2 : 0 ≤ c5GatheringTime2 p := by dsimp [c5GatheringTime2]; positivity
  have ht3 : 0 ≤ c5GatheringTime3 p := by dsimp [c5GatheringTime3]; positivity
  have ht4 : 0 ≤ c5GatheringTime4 p := by dsimp [c5GatheringTime4]; positivity
  have hpart : ∀ j : Fin 5,
      ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5TriState x = j),
        (if hx : c5TriState x = 4 then (0 : ℝ≥0∞)
          else ENNReal.ofReal (![c5GatheringTime1 p, c5GatheringTime2 p, c5GatheringTime3 p,
            c5GatheringTime4 p] ⟨c5TriState x, by omega⟩)) =
      match j with
      | 0 => 30 * ENNReal.ofReal (c5GatheringTime1 p)
      | 1 => 30 * ENNReal.ofReal (c5GatheringTime2 p)
      | 2 => 30 * ENNReal.ofReal (c5GatheringTime3 p)
      | 3 => 30 * ENNReal.ofReal (c5GatheringTime4 p)
      | 4 => 0 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5TriState x = 0),
          (if hx : c5TriState x = 4 then (0 : ℝ≥0∞)
            else ENNReal.ofReal (![c5GatheringTime1 p, c5GatheringTime2 p, c5GatheringTime3 p,
              c5GatheringTime4 p] ⟨c5TriState x, by omega⟩)) =
          ∑ _ ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5TriState x = 0),
            ENNReal.ofReal (c5GatheringTime1 p) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx0 : c5TriState x = 0 := (Finset.mem_filter.mp hx).2; simp [hx0]
      rw [hcongr, Finset.sum_const, card_c5TriState_zero, nsmul_eq_mul]; norm_num
    · have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5TriState x = 1),
          (if hx : c5TriState x = 4 then (0 : ℝ≥0∞)
            else ENNReal.ofReal (![c5GatheringTime1 p, c5GatheringTime2 p, c5GatheringTime3 p,
              c5GatheringTime4 p] ⟨c5TriState x, by omega⟩)) =
          ∑ _ ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5TriState x = 1),
            ENNReal.ofReal (c5GatheringTime2 p) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 : c5TriState x = 1 := (Finset.mem_filter.mp hx).2; simp [hx1]
      rw [hcongr, Finset.sum_const, card_c5TriState_one, nsmul_eq_mul]; norm_num
    · have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5TriState x = 2),
          (if hx : c5TriState x = 4 then (0 : ℝ≥0∞)
            else ENNReal.ofReal (![c5GatheringTime1 p, c5GatheringTime2 p, c5GatheringTime3 p,
              c5GatheringTime4 p] ⟨c5TriState x, by omega⟩)) =
          ∑ _ ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5TriState x = 2),
            ENNReal.ofReal (c5GatheringTime3 p) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx2 : c5TriState x = 2 := (Finset.mem_filter.mp hx).2; simp [hx2]
      rw [hcongr, Finset.sum_const, card_c5TriState_two, nsmul_eq_mul]; norm_num
    · have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5TriState x = 3),
          (if hx : c5TriState x = 4 then (0 : ℝ≥0∞)
            else ENNReal.ofReal (![c5GatheringTime1 p, c5GatheringTime2 p, c5GatheringTime3 p,
              c5GatheringTime4 p] ⟨c5TriState x, by omega⟩)) =
          ∑ _ ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5TriState x = 3),
            ENNReal.ofReal (c5GatheringTime4 p) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx3 : c5TriState x = 3 := (Finset.mem_filter.mp hx).2; simp [hx3]
      rw [hcongr, Finset.sum_const, card_c5TriState_three, nsmul_eq_mul]; norm_num
    · exact Finset.sum_eq_zero fun x hx ↦ by
        have hx4 : c5TriState x = 4 := (Finset.mem_filter.mp hx).2; simp [hx4]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
      (fun j : Fin 5 ↦ Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5TriState x = j) :=
    fun _ _ _ _ hj ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hj (h1.symm.trans h2)
  have hunion : (Finset.univ.biUnion fun j : Fin 5 ↦
      Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5TriState x = j) = Finset.univ := by ext x; simp
  have h30 : (30 : ℝ≥0∞) = ENNReal.ofReal 30 := by norm_num
  have h125 : (125 : ℝ≥0∞) = ENNReal.ofReal 125 := by norm_num
  rw [← hunion, Finset.sum_biUnion hdisj, Fin.sum_univ_five, hpart 0, hpart 1, hpart 2, hpart 3,
    hpart 4, add_zero, h30, h125]
  dsimp only
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 125)]
  congr 1; rw [c5GatheringRandomTime_def]; ring

/-! ### 4. Table 1 exact and certified interval optimality bounds -/

private lemma poly_pos_of_bernstein {a b p : ℝ} (hab : a < b) (ha : a ≤ p) (hb : p ≤ b)
    {d : ℕ} (c : Fin (d + 1) → ℝ) (hc : ∀ k, 0 < c k) :
    0 < ∑ k : Fin (d + 1), c k * (p - a) ^ (k : ℕ) * (b - p) ^ (d - k) := by
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ c k * (p - a) ^ (k : ℕ) * (b - p) ^ (d - k) := fun k _ ↦
    mul_nonneg (mul_nonneg (hc k).le (pow_nonneg (sub_nonneg.mpr ha) _))
      (pow_nonneg (sub_nonneg.mpr hb) _)
  rcases eq_or_lt_of_le ha with rfl | hlt
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (Finset.mem_univ 0))
    simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero]
    exact mul_pos (hc 0) (pow_pos (sub_pos.mpr hab) d)
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (Finset.mem_univ (Fin.last d)))
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    exact mul_pos (hc (Fin.last d)) (pow_pos (sub_pos.mpr hlt) d)

/-- Exact global minimum of `c5GatheringTime4` on `[0, 1)` (Table 1, row 4): `t₄(p) ≥ 25 / 4`
with equality if and only if `p = 1 / 5`. -/
theorem twenty_five_fourths_le_c5GatheringTime4 {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    25 / 4 ≤ c5GatheringTime4 p ∧ (c5GatheringTime4 p = 25 / 4 ↔ p = 1 / 5) := by
  have hd2 : 0 < c5GatheringDen2 p := c5GatheringDen2_pos hp
  have hdiff : c5GatheringTime4 p - 25 / 4 =
      (5 * p - 1) ^ 2 * (5 * p + 7) / (4 * c5GatheringDen2 p) := by
    rw [c5GatheringTime4_def]; field_simp [hd2.ne']; rw [c5GatheringDen2_def]; ring
  have hpos7 : 0 < 5 * p + 7 := by linarith [hp.1]
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ c5GatheringTime4 p - 25 / 4 := by rw [hdiff]; positivity
    linarith
  · rw [← sub_eq_zero, hdiff, div_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun hp5 ↦ by left; subst hp5; norm_num⟩
    rcases h with hnum | hden
    · rcases mul_eq_zero.mp hnum with hsq | h7
      · have hlin : 5 * p - 1 = 0 := sq_eq_zero_iff.mp hsq; linarith
      · linarith
    · linarith

/-- Certified Table 1 optimality for state 1 (`(1, 1)`): `t₁(301 / 1000) < t₁(p)` for every
`p ∈ [0, 1) \ (300 / 1000, 302 / 1000)`. -/
theorem c5GatheringTime1_certified_opt {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hout : p ≤ 300 / 1000 ∨ 302 / 1000 ≤ p) :
    c5GatheringTime1 (301 / 1000) < c5GatheringTime1 p := by
  have hd : 0 < c5GatheringDen1 p := c5GatheringDen1_pos hp
  have hd0 : 0 < c5GatheringDen1 (301 / 1000) := by rw [c5GatheringDen1_def]; norm_num
  rw [c5GatheringTime1_def, c5GatheringTime1_def, div_lt_div_iff₀ hd0 hd]
  rcases hout with hleft | hright
  · let c : Fin 8 → ℝ :=
      ![93755905190456066670910000, 598836519637533607926796000, 1524582095960249793011449200,
        1937785709520453591719320100, 1233050085937450496483251757, 317327362535946633399219585,
        2466162568626362327924299, 4735739674385562939571]
    have hid : 13668750000000000000 *
        (8 * (9 + 58 * p + 152 * p ^ 2 + 170 * p ^ 3 + 103 * p ^ 4 + 20 * p ^ 5) *
          c5GatheringDen1 (301 / 1000) -
        8 * (9 + 58 * (301 / 1000) + 152 * (301 / 1000) ^ 2 + 170 * (301 / 1000) ^ 3 +
          103 * (301 / 1000) ^ 4 + 20 * (301 / 1000) ^ 5) * c5GatheringDen1 p) =
        ∑ k : Fin 8, c k * (p - 0) ^ (k : ℕ) * (300 / 1000 - p) ^ (7 - (k : ℕ)) := by
      simp only [Fin.sum_univ_eight, c5GatheringDen1_def]; dsimp [c]; norm_num; ring
    have hpos := poly_pos_of_bernstein (by norm_num) hp.1 hleft c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith
  · let c : Fin 8 → ℝ :=
      ![321872415015993788405332628878, 600075844731971049147121210085573,
        264958092188785046611027446029955924, 1946010879623448215860921696763017425,
        5744444015950815762996897694763975000, 8485106212841976056538299965750000000,
        6266824516824444322206751925000000000, 1850281386842565481519200000000000000]
    have hid : 788293601989756186250000000000 *
        (8 * (9 + 58 * p + 152 * p ^ 2 + 170 * p ^ 3 + 103 * p ^ 4 + 20 * p ^ 5) *
          c5GatheringDen1 (301 / 1000) -
        8 * (9 + 58 * (301 / 1000) + 152 * (301 / 1000) ^ 2 + 170 * (301 / 1000) ^ 3 +
          103 * (301 / 1000) ^ 4 + 20 * (301 / 1000) ^ 5) * c5GatheringDen1 p) =
        ∑ k : Fin 8, c k * (p - 302 / 1000) ^ (k : ℕ) * (1 - p) ^ (7 - (k : ℕ)) := by
      simp only [Fin.sum_univ_eight, c5GatheringDen1_def]; dsimp [c]; norm_num; ring
    have hpos := poly_pos_of_bernstein (by norm_num) hright hp.2.le c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith

/-- Certified Table 1 value for state 1: `t₁(301 / 1000) ∈ (7.913, 7.915)` (`7.914`). -/
theorem c5GatheringTime1_opt_approx :
    c5GatheringTime1 (301 / 1000) ∈ Set.Ioo (7913 / 1000 : ℝ) (7915 / 1000) := by
  rw [c5GatheringTime1_def, c5GatheringDen1_def]; constructor <;> norm_num

/-- Certified Table 1 optimality for state 2 (`(1, 2)`): `t₂(262 / 1000) < t₂(p)` for every
`p ∈ [0, 1) \ (261 / 1000, 263 / 1000)`. -/
theorem c5GatheringTime2_certified_opt {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hout : p ≤ 261 / 1000 ∨ 263 / 1000 ≤ p) :
    c5GatheringTime2 (262 / 1000) < c5GatheringTime2 p := by
  have hd : 0 < c5GatheringDen1 p := c5GatheringDen1_pos hp
  have hd0 : 0 < c5GatheringDen1 (262 / 1000) := by rw [c5GatheringDen1_def]; norm_num
  rw [c5GatheringTime2_def, c5GatheringTime2_def, div_lt_div_iff₀ hd0 hd]
  rcases hout with hleft | hright
  · let c : Fin 8 → ℝ :=
      ![256589061735693848960000000000000, 1609717495862015154845360000000000,
        4020867669026582250986308560000000, 5007428461375186779325829863600000,
        3116107720819808460368733921741040, 780752200136779152958685731279548,
        4188409768651379423992451713976, 4784569308366965325883924511]
    have hid : 23873154988362679687500000 *
        (4 * (16 + 121 * p + 331 * p ^ 2 + 385 * p ^ 3 + 249 * p ^ 4 + 50 * p ^ 5) *
          c5GatheringDen1 (262 / 1000) -
        4 * (16 + 121 * (262 / 1000) + 331 * (262 / 1000) ^ 2 + 385 * (262 / 1000) ^ 3 +
          249 * (262 / 1000) ^ 4 + 50 * (262 / 1000) ^ 5) * c5GatheringDen1 p) =
        ∑ k : Fin 8, c k * (p - 0) ^ (k : ℕ) * (261 / 1000 - p) ^ (7 - (k : ℕ)) := by
      simp only [Fin.sum_univ_eight, c5GatheringDen1_def]; dsimp [c]; norm_num; ring
    have hpos := poly_pos_of_bernstein (by norm_num) hp.1 hleft c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith
  · let c : Fin 8 → ℝ :=
      ![476510610956868326292654907935, 579356436078131567155398021319056,
        169771653420848263729640098450207548, 1285912908068961406983403640672317680,
        3918968059491262348894657451841840000, 5971735794799978950403989014400000000,
        4546547214617528279707127040000000000, 1382860001437126842378240000000000000]
    have hid : 922704089332920400257812500000 *
        (4 * (16 + 121 * p + 331 * p ^ 2 + 385 * p ^ 3 + 249 * p ^ 4 + 50 * p ^ 5) *
          c5GatheringDen1 (262 / 1000) -
        4 * (16 + 121 * (262 / 1000) + 331 * (262 / 1000) ^ 2 + 385 * (262 / 1000) ^ 3 +
          249 * (262 / 1000) ^ 4 + 50 * (262 / 1000) ^ 5) * c5GatheringDen1 p) =
        ∑ k : Fin 8, c k * (p - 263 / 1000) ^ (k : ℕ) * (1 - p) ^ (7 - (k : ℕ)) := by
      simp only [Fin.sum_univ_eight, c5GatheringDen1_def]; dsimp [c]; norm_num; ring
    have hpos := poly_pos_of_bernstein (by norm_num) hright hp.2.le c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith

/-- Certified Table 1 value for state 2: `t₂(262 / 1000) ∈ (8.182, 8.184)` (`8.183`). -/
theorem c5GatheringTime2_opt_approx :
    c5GatheringTime2 (262 / 1000) ∈ Set.Ioo (8182 / 1000 : ℝ) (8184 / 1000) := by
  rw [c5GatheringTime2_def, c5GatheringDen1_def]; constructor <;> norm_num

/-- Certified Table 1 optimality for state 3 (`(0, 1)`): `t₃(358 / 1000) < t₃(p)` for every
`p ∈ [0, 1) \ (357 / 1000, 359 / 1000)`. -/
theorem c5GatheringTime3_certified_opt {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hout : p ≤ 357 / 1000 ∨ 359 / 1000 ≤ p) :
    c5GatheringTime3 (358 / 1000) < c5GatheringTime3 p := by
  have hd : 0 < c5GatheringDen2 p := c5GatheringDen2_pos hp
  have hd0 : 0 < c5GatheringDen2 (358 / 1000) := by rw [c5GatheringDen2_def]; norm_num
  rw [c5GatheringTime3_def, c5GatheringTime3_def, div_lt_div_iff₀ hd0 hd]
  rcases hout with hleft | hright
  · let c : Fin 4 → ℝ := ![105305986400, 127770621108, 671354016, 880655]
    have hid : 227496465 *
        ((12 + 20 * p) * c5GatheringDen2 (358 / 1000) -
          (12 + 20 * (358 / 1000)) * c5GatheringDen2 p) =
        ∑ k : Fin 4, c k * (p - 0) ^ (k : ℕ) * (357 / 1000 - p) ^ (3 - (k : ℕ)) := by
      simp only [Fin.sum_univ_four, c5GatheringDen2_def]; dsimp [c]; norm_num; ring
    have hpos := poly_pos_of_bernstein (by norm_num) hp.1 hleft c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith
  · let c : Fin 4 → ℝ := ![1106237, 1349829592, 411474862396, 536282630400]
    have hid : 1316873605 *
        ((12 + 20 * p) * c5GatheringDen2 (358 / 1000) -
          (12 + 20 * (358 / 1000)) * c5GatheringDen2 p) =
        ∑ k : Fin 4, c k * (p - 359 / 1000) ^ (k : ℕ) * (1 - p) ^ (3 - (k : ℕ)) := by
      simp only [Fin.sum_univ_four, c5GatheringDen2_def]; dsimp [c]; norm_num; ring
    have hpos := poly_pos_of_bernstein (by norm_num) hright hp.2.le c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith

/-- Certified Table 1 value for state 3: `t₃(358 / 1000) ∈ (5.715, 5.717)` (`5.716`). -/
theorem c5GatheringTime3_opt_approx :
    c5GatheringTime3 (358 / 1000) ∈ Set.Ioo (5715 / 1000 : ℝ) (5717 / 1000) := by
  rw [c5GatheringTime3_def, c5GatheringDen2_def]; constructor <;> norm_num

/-- Certified Table 1 optimality for random start: `t_rand(283 / 1000) < t_rand(p)` for every
`p ∈ [0, 1) \ (282 / 1000, 284 / 1000)`. -/
theorem c5GatheringRandomTime_certified_opt {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hout : p ≤ 282 / 1000 ∨ 284 / 1000 ≤ p) :
    c5GatheringRandomTime (283 / 1000) < c5GatheringRandomTime p := by
  let q2 (x : ℝ) := 1 + 10 * x + 5 * x ^ 2
  let numR (x : ℝ) :=
    (6 / 25) *
      ((8 * (9 + 58 * x + 152 * x ^ 2 + 170 * x ^ 3 + 103 * x ^ 4 + 20 * x ^ 5) +
          4 * (16 + 121 * x + 331 * x ^ 2 + 385 * x ^ 3 + 249 * x ^ 4 + 50 * x ^ 5)) * q2 x +
        (20 + 60 * x) *
          (5 + 72 * x + 274 * x ^ 2 + 420 * x ^ 3 + 349 * x ^ 4 + 140 * x ^ 5 + 20 * x ^ 6))
  let denR (x : ℝ) := c5GatheringDen1 x * q2 x
  have hq2_pos : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < q2 x := fun x hx ↦ by
    dsimp [q2]; have := hx.1; positivity
  have hdenR_pos : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < denR x := fun x hx ↦
    mul_pos (c5GatheringDen1_pos hx) (hq2_pos x hx)
  have hform : ∀ x ∈ Set.Ico (0 : ℝ) 1, c5GatheringRandomTime x = numR x / denR x := by
    intro x hx
    have hd1 : c5GatheringDen1 x ≠ 0 := (c5GatheringDen1_pos hx).ne'
    have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hq2 : q2 x ≠ 0 := (hq2_pos x hx).ne'
    have hd2 : c5GatheringDen2 x = (1 - x) * q2 x := by
      rw [c5GatheringDen2_def]; dsimp [q2]; ring
    rw [c5GatheringRandomTime_def, c5GatheringTime1_def, c5GatheringTime2_def,
      c5GatheringTime3_def, c5GatheringTime4_def, hd2]
    dsimp [numR, denR]
    field_simp [hd1, h1x, hq2]
    dsimp [q2]; rw [c5GatheringDen1_def]; ring
  rw [hform _ ⟨by norm_num, by norm_num⟩, hform p hp,
    div_lt_div_iff₀ (hdenR_pos _ ⟨by norm_num, by norm_num⟩) (hdenR_pos p hp)]
  have hsum10 : ∀ f : Fin 10 → ℝ, ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f ↦ by
    simp [Fin.sum_univ_succ, add_assoc]
  rcases hout with hleft | hright
  · let c : Fin 10 → ℝ :=
      ![1328286790857237956720791875718750000000000000,
        14872758100445742505168456850814000000000000000,
        67928460723700862383132870079184890625000000000,
        166563487367835608326780930635333349972500000000,
        239086094051294767312855128974078985222112500000,
        202304016255460257741844794838912405673859900000,
        94092694128608986156731952771869098026033827750,
        18875249069317149796856755690153974706406315421,
        179930356837967093685736013540720596735463592,
        404237903664482450602285828192043020015285]
    have hid : 3671307517013627143500000000000000000 *
        (numR p * denR (283 / 1000) - numR (283 / 1000) * denR p) =
        ∑ k : Fin 10, c k * (p - 0) ^ (k : ℕ) * (282 / 1000 - p) ^ (9 - (k : ℕ)) := by
      rw [hsum10]; dsimp [c, numR, denR, q2, c5GatheringDen1_def]; norm_num; ring
    have hpos := poly_pos_of_bernstein (by norm_num) hp.1 hleft c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith
  · let c : Fin 10 → ℝ :=
      ![1020070300047373177835548225406946909096,
        4546620079700106863387823418585391591089911,
        2780217127031879827457768186813974669979494518,
        32269380761988817362853018724135930294015754375,
        159279803485646970735631902893140747753885050000,
        432145092399070590548338995770672585838300000000,
        696734618682234858299704999192119742342500000000,
        668379372400865726578981397818341303750000000000,
        353607667926631417642825392458076750000000000000,
        79650059840895467637995880017250000000000000000]
    have hid : 377317783422159526438000000000000000000 *
        (numR p * denR (283 / 1000) - numR (283 / 1000) * denR p) =
        ∑ k : Fin 10, c k * (p - 284 / 1000) ^ (k : ℕ) * (1 - p) ^ (9 - (k : ℕ)) := by
      rw [hsum10]; dsimp [c, numR, denR, q2, c5GatheringDen1_def]; norm_num; ring
    have hpos := poly_pos_of_bernstein (by norm_num) hright hp.2.le c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith

/-- Certified Table 1 value for random start: `t_rand(283 / 1000) ∈ (6.793, 6.795)` (`6.794`). -/
theorem c5GatheringRandomTime_opt_approx :
    c5GatheringRandomTime (283 / 1000) ∈ Set.Ioo (6793 / 1000 : ℝ) (6795 / 1000) := by
  rw [c5GatheringRandomTime_def, c5GatheringTime1_def, c5GatheringTime2_def,
    c5GatheringTime3_def, c5GatheringTime4_def, c5GatheringDen1_def, c5GatheringDen2_def]
  constructor <;> norm_num

end Papers.arxiv_2111_05958
