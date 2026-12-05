module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steve Alpern and Li Zeng, "Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks", arXiv:2111.05958 (v1), https://arxiv.org/abs/2111.05958. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_05958.CycleC5.Gathering

import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Social Distancing of Three Agents on the Five-Cycle

Formalizes Section 5.2 ("Social distancing on `C_5`", `m = 3`, `D = 1`, matrix `B`, absorption
times `t₁, t₂, t₃`, random-start dispersal time, and Table 2) of Steve Alpern and Li Zeng,
*Social Distancing, Gathering, Search Games: Mobile Agents on Simple Networks*
(`arXiv:2111.05958v1`).

## Main declarations

- `Papers.arxiv_2111_05958.c5DistState`,
  `Papers.arxiv_2111_05958.isSociallyDistanced_c5_one_iff_c5DistState`,
  `Papers.arxiv_2111_05958.card_c5DistState_zero`,
  `Papers.arxiv_2111_05958.card_c5DistState_one`,
  `Papers.arxiv_2111_05958.card_c5DistState_two`,
  `Papers.arxiv_2111_05958.card_c5DistState_three`,
  `Papers.arxiv_2111_05958.card_c5_sociallyDistanced_one`,
  `Papers.arxiv_2111_05958.card_c5_not_sociallyDistanced_one`: four-state classification
  separating the non-dispersed states `S₁ = (0, 0)`, `S₂ = (0, 1)`, `S₃ = (0, 2)` from the
  absorbing socially distanced states, with exact configuration counts `(5, 30, 30, 60)` of `125`.
- `Papers.arxiv_2111_05958.c5DistancingMatrix`,
  `Papers.arxiv_2111_05958.commonLRWKernel_c5_lumpable`: reduced `3 × 3` transition matrix `B`
  and strong lumpability of `commonLRWKernel (cycleGraph 5) 3 p`.
- `Papers.arxiv_2111_05958.c5DistancingDen`,
  `Papers.arxiv_2111_05958.c5DistancingTime1`,
  `Papers.arxiv_2111_05958.c5DistancingTime2`,
  `Papers.arxiv_2111_05958.c5DistancingTime3`,
  `Papers.arxiv_2111_05958.c5DistancingRandomTime`,
  `Papers.arxiv_2111_05958.c5DistancingMatrix_one_sub_mulVec`,
  `Papers.arxiv_2111_05958.c5Distancing_meanSetHittingTime`,
  `Papers.arxiv_2111_05958.c5Distancing_uniform_meanSetHittingTime`: exact rational absorption
  times and identification with `meanSetHittingTime` on `Fin 3 → Fin 5`.
- `Papers.arxiv_2111_05958.c5DistancingTime1_certified_opt`,
  `Papers.arxiv_2111_05958.c5DistancingTime2_certified_opt`,
  `Papers.arxiv_2111_05958.c5DistancingTime3_certified_opt`: certified Table 2 interval
  optimality bounds and numerical optimal values.

## Source correspondence

- Section 5.2, Figure 12, matrix `B`, `t₁, t₂, t₃`, and Table 2 (`name.tex` lines 1119–1195):
  `c5DistState`, `card_c5_sociallyDistanced_one`, `c5DistancingMatrix`,
  `commonLRWKernel_c5_lumpable`, `c5DistancingTime1`–`3`, `c5DistancingRandomTime`,
  `c5Distancing_meanSetHittingTime`, `c5DistancingTime1_certified_opt`–`3_certified_opt`.

## Formalization Notes

- **Section 5.2 (`name.tex` line 1193)**: The text writes `"there is already a high probability
  (13/25) that they are dispersed, in which case the dispersal time is 0"`, whereas out of
  `5^3 = 125` configurations on `C_5`, `60` configurations (`12 / 25`) are socially distanced
  (`card_c5_sociallyDistanced_one`) and `65` configurations (`13 / 25 = (1 + 6 + 6) / 25`) are
  non-dispersed (`card_c5_not_sociallyDistanced_one`), yielding the random-start expected dispersal
  time `(1 / 25) t₁ + (6 / 25) t₂ + (6 / 25) t₃` (`c5Distancing_uniform_meanSetHittingTime`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2111_05958

/-! ### 1. Social distancing state indexing and configuration counts on `C_5` -/

/-- Four-state classification of configurations `x : Fin 3 → Fin 5` for social distancing at
threshold `D = 1` on `cycleGraph 5`:
- `0`: `S₁ = (0, 0)` (`c5TriState x = 4`, all three agents at one vertex),
- `1`: `S₂ = (0, 1)` (`c5TriState x = 2`, two agents together and one at distance `1`),
- `2`: `S₃ = (0, 2)` (`c5TriState x = 3`, two agents together and one at distance `2`),
- `3`: socially distanced (`c5TriState x = 0 ∨ c5TriState x = 1`, all three agents at distinct
  vertices). -/
def c5DistState (x : Fin 3 → Fin 5) : Fin 4 :=
  if c5TriState x = 4 then 0
  else if c5TriState x = 2 then 1
  else if c5TriState x = 3 then 2
  else 3

/-- Definitional expansion of `c5DistState`. -/
theorem c5DistState_def (x : Fin 3 → Fin 5) :
    c5DistState x =
      if c5TriState x = 4 then 0
      else if c5TriState x = 2 then 1
      else if c5TriState x = 3 then 2
      else 3 := rfl

/-- Social distancing at threshold `D = 1` on `cycleGraph 5` is equivalent to `c5DistState x = 3`.
-/
theorem isSociallyDistanced_c5_one_iff_c5DistState (x : Fin 3 → Fin 5) :
    IsSociallyDistanced (cycleGraph 5) 1 x ↔ c5DistState x = 3 := by
  rw [isSociallyDistanced_c5_one_iff, c5DistState_def]
  generalize c5TriState x = s
  fin_cases s <;> decide

/-- Exactly `5` of the `125` configurations on `C_5` lie in `S₁ = (0, 0)` (`1 / 25`). -/
theorem card_c5DistState_zero :
    (Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5DistState x = 0).card = 5 := by decide

/-- Exactly `30` of the `125` configurations on `C_5` lie in `S₂ = (0, 1)` (`6 / 25`). -/
theorem card_c5DistState_one :
    (Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5DistState x = 1).card = 30 := by decide

/-- Exactly `30` of the `125` configurations on `C_5` lie in `S₃ = (0, 2)` (`6 / 25`). -/
theorem card_c5DistState_two :
    (Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5DistState x = 2).card = 30 := by decide

/-- Exactly `60` of the `125` configurations on `C_5` are socially distanced (`12 / 25`). -/
theorem card_c5DistState_three :
    (Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5DistState x = 3).card = 60 := by decide

/-- Exactly `60` of the `125` configurations on `C_5` satisfy `IsSociallyDistanced (cycleGraph 5) 1`
(`12 / 25`, clarifying `13 / 25` in `name.tex` line 1193). -/
theorem card_c5_sociallyDistanced_one :
    (@Finset.filter _ (fun x : Fin 3 → Fin 5 ↦ IsSociallyDistanced (cycleGraph 5) 1 x)
      (Classical.decPred _) Finset.univ).card = 60 := by
  have hcongr : (@Finset.filter _ (fun x : Fin 3 → Fin 5 ↦ IsSociallyDistanced (cycleGraph 5) 1 x)
      (Classical.decPred _) Finset.univ) =
      Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5DistState x = 3 := by
    ext x; simp [isSociallyDistanced_c5_one_iff_c5DistState]
  rw [hcongr, card_c5DistState_three]

/-- Exactly `65` of the `125` configurations on `C_5` are not socially distanced (`13 / 25`). -/
theorem card_c5_not_sociallyDistanced_one :
    (@Finset.filter _ (fun x : Fin 3 → Fin 5 ↦ ¬ IsSociallyDistanced (cycleGraph 5) 1 x)
      (Classical.decPred _) Finset.univ).card = 65 := by
  have hcongr : (@Finset.filter _ (fun x : Fin 3 → Fin 5 ↦
      ¬ IsSociallyDistanced (cycleGraph 5) 1 x) (Classical.decPred _) Finset.univ) =
      Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5DistState x ≠ 3 := by
    ext x; simp [isSociallyDistanced_c5_one_iff_c5DistState]
  rw [hcongr]; decide

/-! ### 2. Dihedral/permutation symmetry and strong lumpability for social distancing -/

private def d5RotRefl (s : Bool) (c : Fin 5) : Equiv.Perm (Fin 5) :=
  if s then (Equiv.neg (Fin 5)).trans (Equiv.addRight c) else Equiv.addRight c

private lemma d5RotRefl_adj (s : Bool) (c u v : Fin 5) :
    (cycleGraph 5).Adj (d5RotRefl s c u) (d5RotRefl s c v) ↔ (cycleGraph 5).Adj u v := by
  fin_cases s <;> fin_cases c <;> fin_cases u <;> fin_cases v <;> decide

private lemma c5DistState_d5RotRefl (s : Bool) (c : Fin 5) (x : Fin 3 → Fin 5) :
    c5DistState (d5RotRefl s c ∘ x) = c5DistState x := by
  have hd : ∀ u v : Fin 5, c5ArcDist (d5RotRefl s c u) (d5RotRefl s c v) = c5ArcDist u v := by
    intro u v; fin_cases s <;> fin_cases c <;> fin_cases u <;> fin_cases v <;> decide
  simp only [c5DistState_def, c5TriState_def, Function.comp_apply, hd]; rfl

private lemma c5DistState_comp_perm (τ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 5) :
    c5DistState (x ∘ τ) = c5DistState x := by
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

private lemma c5_deg (u : Fin 5) : (cycleGraph 5).degree u = 2 := by fin_cases u <;> decide

private lemma lrwStepProb_c5' (p : ℝ) (u v : Fin 5) :
    lrwStepProb (cycleGraph 5) p u v =
      if v = u then p else if (cycleGraph 5).Adj u v then (1 - p) / 2 else 0 := by
  have hdeg : (cycleGraph 5).degree u = 2 := c5_deg u
  rw [lrwStepProb_of_degree_pos (by omega), hdeg]; norm_num

private lemma commonLRW_toReal_d5RotRefl {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (s : Bool) (c : Fin 5) (x y : Fin 3 → Fin 5) :
    (commonLRWKernel (cycleGraph 5) 3 p (d5RotRefl s c ∘ x) {d5RotRefl s c ∘ y}).toReal =
      (commonLRWKernel (cycleGraph 5) 3 p x {y}).toReal := by
  simp only [commonLRWKernel_toReal_singleton (cycleGraph 5) 3 hp.1 hp.2, Function.comp_apply,
    lrwStepProb_c5', (d5RotRefl s c).injective.eq_iff, d5RotRefl_adj]

private lemma commonLRW_toReal_comp_perm {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (τ : Equiv.Perm (Fin 3)) (x y : Fin 3 → Fin 5) :
    (commonLRWKernel (cycleGraph 5) 3 p (x ∘ τ) {y ∘ τ}).toReal =
      (commonLRWKernel (cycleGraph 5) 3 p x {y}).toReal := by
  simp only [commonLRWKernel_toReal_singleton (cycleGraph 5) 3 hp.1 hp.2, Function.comp_apply]
  exact Fintype.prod_equiv τ _ (fun k ↦ lrwStepProb (cycleGraph 5) p (x k) (y k)) (fun _ ↦ rfl)

private def c5DistRep : Fin 3 → Fin 3 → Fin 5
  | 0 => ![0, 0, 0]
  | 1 => ![0, 0, 1]
  | 2 => ![0, 0, 2]

private lemma exists_d5_perm_of_c5DistState {x : Fin 3 → Fin 5} {i : Fin 3}
    (hx : c5DistState x = i.castAdd 1) :
    ∃ (s : Bool) (c : Fin 5) (τ : Equiv.Perm (Fin 3)),
      x = d5RotRefl s c ∘ c5DistRep i ∘ τ := by
  let x' : Fin 3 → Fin 5 := fun k ↦ x k - x 0
  have hxx' : x = d5RotRefl false (x 0) ∘ x' := funext fun k ↦ by
    simp [d5RotRefl, x', sub_add_cancel]
  have hx'state : c5DistState x' = i.castAdd 1 := by
    rw [← hx, hxx', c5DistState_d5RotRefl]
  suffices h : ∃ (s : Bool) (c : Fin 5) (τ : Equiv.Perm (Fin 3)),
      x' = d5RotRefl s c ∘ c5DistRep i ∘ τ by
    obtain ⟨s, c, τ, hrep⟩ := h
    revert hxx'
    generalize x 0 = x0
    intro hxx'
    by_cases hs : s
    · refine ⟨true, c + x0, τ, ?_⟩
      rw [hxx', hrep]; ext k; simp [d5RotRefl, hs, add_assoc]
    · refine ⟨false, c + x0, τ, ?_⟩
      rw [hxx', hrep]; ext k; simp [d5RotRefl, hs, add_assoc]
  have hx'vec : x' = ![0, x' 1, x' 2] := by
    ext k; fin_cases k <;> simp [x']
  rw [hx'vec] at hx'state ⊢
  generalize x' 1 = b, x' 2 = c at hx'state ⊢
  fin_cases i <;> fin_cases b <;> fin_cases c
  all_goals first
    | (exfalso; revert hx'state; decide)
    | (refine ⟨false, 0, 1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 0, Equiv.swap 1 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 3, Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨false, 4, Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨true, 0, 1, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨true, 0, Equiv.swap 1 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨true, 1, Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)
    | (refine ⟨true, 2, Equiv.swap 0 2, ?_⟩; ext k; fin_cases k <;> decide)

private def fin5TripleEquiv : (Fin 5 × Fin 5 × Fin 5) ≃ (Fin 3 → Fin 5) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun y := (y 0, y 1, y 2)
  left_inv _ := rfl
  right_inv y := by ext i; fin_cases i <;> rfl

private lemma sum_fin5_triple {M : Type*} [AddCommMonoid M] (g : (Fin 3 → Fin 5) → M) :
    ∑ y : Fin 3 → Fin 5, g y = ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, g ![a, b, c] := by
  rw [← Fintype.sum_equiv fin5TripleEquiv _ g (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]; rfl

/-- Reduced `3 × 3` transition matrix `B(p)` on the three non-dispersed states `S₁ = (0, 0)`,
`S₂ = (0, 1)`, `S₃ = (0, 2)` for independent lazy random walks on `cycleGraph 5` (`q = 1 - p`). -/
noncomputable def c5DistancingMatrix (p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let q := 1 - p
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => p ^ 3 + q ^ 3 / 4
    | 0, 1 => 3 * p ^ 2 * q + 3 * p * q ^ 2 / 2
    | 0, 2 => 3 * q ^ 3 / 4
    | 1, 0 => p * q ^ 2 / 4 + p ^ 2 * q / 2
    | 1, 1 => p ^ 3 + p * q ^ 2 + p ^ 2 * q + 3 * q ^ 3 / 8
    | 1, 2 => p ^ 2 * q / 2 + 3 * p * q ^ 2 / 4 + q ^ 3 / 8
    | 2, 0 => q ^ 3 / 8
    | 2, 1 => p ^ 2 * q / 2 + 3 * p * q ^ 2 / 4 + q ^ 3 / 8
    | 2, 2 => p ^ 3 + p ^ 2 * q / 2 + p * q ^ 2 / 4 + q ^ 3 / 2

/-- Definitional expansion of `c5DistancingMatrix`. -/
theorem c5DistancingMatrix_def (p : ℝ) (i j : Fin 3) :
    c5DistancingMatrix p i j =
      let q := 1 - p
      match i, j with
      | 0, 0 => p ^ 3 + q ^ 3 / 4
      | 0, 1 => 3 * p ^ 2 * q + 3 * p * q ^ 2 / 2
      | 0, 2 => 3 * q ^ 3 / 4
      | 1, 0 => p * q ^ 2 / 4 + p ^ 2 * q / 2
      | 1, 1 => p ^ 3 + p * q ^ 2 + p ^ 2 * q + 3 * q ^ 3 / 8
      | 1, 2 => p ^ 2 * q / 2 + 3 * p * q ^ 2 / 4 + q ^ 3 / 8
      | 2, 0 => q ^ 3 / 8
      | 2, 1 => p ^ 2 * q / 2 + 3 * p * q ^ 2 / 4 + q ^ 3 / 8
      | 2, 2 => p ^ 3 + p ^ 2 * q / 2 + p * q ^ 2 / 4 + q ^ 3 / 2 := rfl

private abbrev Poly3Z' := ℤ × ℤ × ℤ × ℤ

private noncomputable def evalPoly3Z' (p : ℝ) (c : Poly3Z') : ℝ :=
  ((c.1 : ℝ) + (c.2.1 : ℝ) * p + (c.2.2.1 : ℝ) * p ^ 2 + (c.2.2.2 : ℝ) * p ^ 3) / 8

private def mulPoly3Z' (a b : Poly3Z') : Poly3Z' :=
  (a.1 * b.1,
   a.1 * b.2.1 + a.2.1 * b.1,
   a.1 * b.2.2.1 + a.2.1 * b.2.1 + a.2.2.1 * b.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

private lemma evalPoly3Z'_mul_lin (p : ℝ) (a b : Poly3Z')
    (ha : a.2.2.2 = 0) (hb : b.2.2.1 = 0 ∧ b.2.2.2 = 0) :
    evalPoly3Z' p (mulPoly3Z' a b) = 8 * evalPoly3Z' p a * evalPoly3Z' p b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  obtain ⟨rfl, rfl⟩ := hb
  subst ha
  simp only [evalPoly3Z', mulPoly3Z', Int.cast_add, Int.cast_mul, Int.cast_zero,
    zero_mul, mul_zero, add_zero]
  ring

private noncomputable def evalPoly3Z'Hom (p : ℝ) : Poly3Z' →+ ℝ where
  toFun := evalPoly3Z' p
  map_zero' := by simp [evalPoly3Z']
  map_add' := fun a b ↦ by simp only [evalPoly3Z', Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

private lemma c5_adj_iff' (u v : Fin 5) :
    (cycleGraph 5).Adj u v ↔ (v - u = 1 ∨ u - v = 1) := by
  fin_cases u <;> fin_cases v <;> decide

private def c5StepPoly2' (u v : Fin 5) : Poly3Z' :=
  if v = u then (0, 2, 0, 0)
  else if v - u = 1 ∨ u - v = 1 then (1, -1, 0, 0)
  else (0, 0, 0, 0)

private lemma c5StepPoly2'_lin (u v : Fin 5) :
    (c5StepPoly2' u v).2.2.1 = 0 ∧ (c5StepPoly2' u v).2.2.2 = 0 := by
  simp only [c5StepPoly2']; split_ifs <;> simp

private lemma lrwStepProb_c5'_poly (p : ℝ) (u v : Fin 5) :
    lrwStepProb (cycleGraph 5) p u v = 4 * evalPoly3Z' p (c5StepPoly2' u v) := by
  simp only [lrwStepProb_c5', c5_adj_iff', c5StepPoly2', evalPoly3Z']
  split_ifs <;> simp <;> ring

private def c5DistTermPoly (i j : Fin 3) (a b c : Fin 5) : Poly3Z' :=
  if c5DistState ![a, b, c] = j.castAdd 1 then
    mulPoly3Z' (mulPoly3Z' (c5StepPoly2' (c5DistRep i 0) a) (c5StepPoly2' (c5DistRep i 1) b))
      (c5StepPoly2' (c5DistRep i 2) c)
  else (0, 0, 0, 0)

private lemma c5DistTerm_eq_poly (p : ℝ) (i j : Fin 3) (a b c : Fin 5) :
    (if c5DistState ![a, b, c] = j.castAdd 1 then
      lrwStepProb (cycleGraph 5) p (c5DistRep i 0) a *
        lrwStepProb (cycleGraph 5) p (c5DistRep i 1) b *
        lrwStepProb (cycleGraph 5) p (c5DistRep i 2) c else 0) =
      evalPoly3Z' p (c5DistTermPoly i j a b c) := by
  have hlin2 : ∀ u₁ v₁ u₂ v₂,
      (mulPoly3Z' (c5StepPoly2' u₁ v₁) (c5StepPoly2' u₂ v₂)).2.2.2 = 0 := fun u₁ v₁ u₂ v₂ ↦ by
    simp [mulPoly3Z', c5StepPoly2'_lin]
  simp only [c5DistTermPoly]
  split_ifs
  · simp only [lrwStepProb_c5'_poly,
      evalPoly3Z'_mul_lin _ _ _ (hlin2 _ _ _ _) (c5StepPoly2'_lin _ _),
      evalPoly3Z'_mul_lin _ _ _ (c5StepPoly2'_lin _ _).2 (c5StepPoly2'_lin _ _)]; ring
  · simp [evalPoly3Z']

private def c5DistTargetPoly : Fin 3 → Fin 3 → Poly3Z'
  | 0, 0 => (2, -6, 6, 6)
  | 0, 1 => (0, 12, 0, -12)
  | 0, 2 => (6, -18, 18, -6)
  | 1, 0 => (0, 2, 0, -2)
  | 1, 1 => (3, -1, 1, 5)
  | 1, 2 => (1, 3, -5, 1)
  | 2, 0 => (1, -3, 3, -1)
  | 2, 1 => (1, 3, -5, 1)
  | 2, 2 => (4, -10, 12, 2)

private lemma sum_c5DistTermPoly (i j : Fin 3) :
    (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, c5DistTermPoly i j a b c) =
      c5DistTargetPoly i j := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl <;> decide

/-- Strong lumpability of `commonLRWKernel (cycleGraph 5) 3 p` onto `c5DistancingMatrix p` for
all `p ∈ [0, 1]`. -/
theorem commonLRWKernel_c5_lumpable {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin 3 → Fin 5} {i : Fin 3} (hx : c5DistState x = i.castAdd 1) (j : Fin 3) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 5 ↦ c5DistState y = j.castAdd 1),
      (commonLRWKernel (cycleGraph 5) 3 p x {y}).toReal = c5DistancingMatrix p i j := by
  obtain ⟨s, c, τ, rfl⟩ := exists_d5_perm_of_c5DistState hx
  let e : (Fin 3 → Fin 5) ≃ (Fin 3 → Fin 5) :=
    { toFun := fun y ↦ d5RotRefl s c ∘ y ∘ τ
      invFun := fun y ↦ (d5RotRefl s c).symm ∘ y ∘ τ.symm
      left_inv := fun y ↦ funext fun k ↦ by simp
      right_inv := fun y ↦ funext fun k ↦ by simp }
  have hsum :
      ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 5 ↦ c5DistState y = j.castAdd 1),
        (commonLRWKernel (cycleGraph 5) 3 p (d5RotRefl s c ∘ c5DistRep i ∘ τ) {y}).toReal =
      ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 5 ↦ c5DistState y = j.castAdd 1),
        (commonLRWKernel (cycleGraph 5) 3 p (c5DistRep i) {y}).toReal := by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Fintype.sum_equiv e _ (fun y ↦ if c5DistState y = j.castAdd 1 then
        (commonLRWKernel (cycleGraph 5) 3 p (d5RotRefl s c ∘ c5DistRep i ∘ τ) {y}).toReal
        else 0) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, c5DistState_d5RotRefl, c5DistState_comp_perm,
      (commonLRW_toReal_d5RotRefl hp s c (c5DistRep i ∘ τ) (y ∘ τ)).trans
        (commonLRW_toReal_comp_perm hp τ (c5DistRep i) y)]
  rw [hsum, Finset.sum_filter, sum_fin5_triple]
  have hv : ∀ a b c : Fin 5, (![a, b, c] 0 = a) ∧ (![a, b, c] 1 = b) ∧ (![a, b, c] 2 = c) :=
    fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩
  conv_lhs =>
    simp only [commonLRWKernel_toReal_singleton (cycleGraph 5) 3 hp.1 hp.2, Fin.prod_univ_three,
      hv, c5DistTerm_eq_poly]
  have heval :
      (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, evalPoly3Z' p (c5DistTermPoly i j a b c)) =
      evalPoly3Z' p (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, c5DistTermPoly i j a b c) := by
    change ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, evalPoly3Z'Hom p (c5DistTermPoly i j a b c) =
      evalPoly3Z'Hom p (∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, c5DistTermPoly i j a b c)
    simp only [map_sum]
  rw [heval, sum_c5DistTermPoly, c5DistancingMatrix_def]
  fin_cases i <;> fin_cases j <;>
    · simp only [evalPoly3Z', c5DistTargetPoly]
      ring

/-! ### 3. Exact rational absorption times and mean hitting time identities -/

/-- Denominator polynomial `D₃(p)` in the exact social distancing absorption times `t₁, t₂, t₃`. -/
def c5DistancingDen (p : ℝ) : ℝ :=
  3 * (1 - p) * (7 + 67 * p + 126 * p ^ 2 + 158 * p ^ 3 + 75 * p ^ 4 + 15 * p ^ 5)

/-- Definitional expansion of `c5DistancingDen`. -/
theorem c5DistancingDen_def (p : ℝ) :
    c5DistancingDen p =
      3 * (1 - p) * (7 + 67 * p + 126 * p ^ 2 + 158 * p ^ 3 + 75 * p ^ 4 + 15 * p ^ 5) := rfl

/-- Positivity of `c5DistancingDen p` on `[0, 1)`. -/
theorem c5DistancingDen_pos {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) : 0 < c5DistancingDen p := by
  have h1 : 0 < 3 * (1 - p) := by linarith [hp.2]
  have h2 : 0 < 7 + 67 * p + 126 * p ^ 2 + 158 * p ^ 3 + 75 * p ^ 4 + 15 * p ^ 5 := by
    have := hp.1; positivity
  exact mul_pos h1 h2

/-- Expected social distancing time `t₁(p)` starting from `S₁ = (0, 0)`. -/
noncomputable def c5DistancingTime1 (p : ℝ) : ℝ :=
  2 * (55 + 134 * p + 316 * p ^ 2 + 330 * p ^ 3 + 45 * p ^ 4) / c5DistancingDen p

/-- Definitional expansion of `c5DistancingTime1`. -/
theorem c5DistancingTime1_def (p : ℝ) :
    c5DistancingTime1 p =
      2 * (55 + 134 * p + 316 * p ^ 2 + 330 * p ^ 3 + 45 * p ^ 4) / c5DistancingDen p := rfl

/-- Expected social distancing time `t₂(p)` starting from `S₂ = (0, 1)`. -/
noncomputable def c5DistancingTime2 (p : ℝ) : ℝ :=
  2 * (25 + 214 * p + 232 * p ^ 2 + 170 * p ^ 3 + 15 * p ^ 4) / c5DistancingDen p

/-- Definitional expansion of `c5DistancingTime2`. -/
theorem c5DistancingTime2_def (p : ℝ) :
    c5DistancingTime2 p =
      2 * (25 + 214 * p + 232 * p ^ 2 + 170 * p ^ 3 + 15 * p ^ 4) / c5DistancingDen p := rfl

/-- Expected social distancing time `t₃(p)` starting from `S₃ = (0, 2)`. -/
noncomputable def c5DistancingTime3 (p : ℝ) : ℝ :=
  2 * (41 + 142 * p + 152 * p ^ 2 + 50 * p ^ 3 + 15 * p ^ 4) / c5DistancingDen p

/-- Definitional expansion of `c5DistancingTime3`. -/
theorem c5DistancingTime3_def (p : ℝ) :
    c5DistancingTime3 p =
      2 * (41 + 142 * p + 152 * p ^ 2 + 50 * p ^ 3 + 15 * p ^ 4) / c5DistancingDen p := rfl

/-- Expected social distancing time starting from a uniform random configuration on `C_5`. -/
noncomputable def c5DistancingRandomTime (p : ℝ) : ℝ :=
  (1 / 25) * c5DistancingTime1 p + (6 / 25) * c5DistancingTime2 p +
    (6 / 25) * c5DistancingTime3 p

/-- Definitional expansion of `c5DistancingRandomTime`. -/
theorem c5DistancingRandomTime_def (p : ℝ) :
    c5DistancingRandomTime p =
      (1 / 25) * c5DistancingTime1 p + (6 / 25) * c5DistancingTime2 p +
        (6 / 25) * c5DistancingTime3 p := rfl

/-- Linear fundamental-matrix equation `(I₃ - B(p)) *ᵥ [t₁, t₂, t₃] = 1` for `p ∈ [0, 1)`. -/
theorem c5DistancingMatrix_one_sub_mulVec {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (1 - c5DistancingMatrix p).mulVec
      ![c5DistancingTime1 p, c5DistancingTime2 p, c5DistancingTime3 p] = fun _ ↦ 1 := by
  have hd : c5DistancingDen p ≠ 0 := (c5DistancingDen_pos hp).ne'
  ext i
  fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c5DistancingMatrix_def,
        c5DistancingTime1_def, c5DistancingTime2_def, c5DistancingTime3_def]
      field_simp [hd]
      rw [c5DistancingDen_def]
      ring

private lemma c5DistancingMatrix_canExit {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) (i : Fin 3) :
    CanExit (c5DistancingMatrix p) i := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hp0 := hp.1
  have hex1 : CanExit (c5DistancingMatrix p) 1 := CanExit.direct <| by
    have hrow : ∑ j : Fin 3, c5DistancingMatrix p 1 j =
        1 - (1 - p) * (1 + p ^ 2) / 2 := by
      simp only [Fin.sum_univ_three, c5DistancingMatrix_def]; ring
    rw [hrow]
    have hpos : 0 < (1 - p) * (1 + p ^ 2) / 2 := by positivity
    linarith
  have hex2 : CanExit (c5DistancingMatrix p) 2 := CanExit.step (q' := 1) (by
    simp only [c5DistancingMatrix_def]; positivity) hex1
  fin_cases i
  · refine CanExit.step (q' := 2) ?_ hex2
    simp only [c5DistancingMatrix_def]; positivity
  · exact hex1
  · exact hex2

/-- Exact expected social distancing time `(commonLRWKernel (cycleGraph 5) 3 p).meanSetHittingTime`
from every configuration `x : Fin 3 → Fin 5` for `p ∈ [0, 1)`. -/
theorem c5Distancing_meanSetHittingTime {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (x : Fin 3 → Fin 5) :
    @Kernel.meanSetHittingTime _ _ (commonLRWKernel (cycleGraph 5) 3 p)
        (isMarkovKernel_commonLRWKernel (cycleGraph 5) 3 hp.1 hp.2.le)
        {y | IsSociallyDistanced (cycleGraph 5) 1 y} x =
      if hx : c5DistState x = 3 then 0
      else ENNReal.ofReal (![c5DistancingTime1 p, c5DistancingTime2 p, c5DistancingTime3 p]
        ⟨c5DistState x, by omega⟩) := by
  let _ := isMarkovKernel_commonLRWKernel (cycleGraph 5) 3 hp.1 hp.2.le
  have hset : ({y : Fin 3 → Fin 5 | IsSociallyDistanced (cycleGraph 5) 1 y} :
      Set (Fin 3 → Fin 5)) = c5DistState ⁻¹' ({3} : Set (Fin 4)) := by
    ext y; exact isSociallyDistanced_c5_one_iff_c5DistState y
  rw [hset]
  let eQ : {q : Fin 4 // q ∉ ({3} : Set (Fin 4))} ≃ Fin 3 :=
    { toFun := fun q ↦ ⟨q.1, by have := q.2; simp at this; omega⟩
      invFun := fun i ↦ ⟨i.castAdd 1, by simp [Fin.ext_iff]; omega⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨i, _⟩ ↦ rfl }
  let B_Q : Matrix {q : Fin 4 // q ∉ ({3} : Set (Fin 4))}
      {q : Fin 4 // q ∉ ({3} : Set (Fin 4))} ℝ :=
    Matrix.of fun q q' ↦ c5DistancingMatrix p (eQ q) (eQ q')
  let t_Q : {q : Fin 4 // q ∉ ({3} : Set (Fin 4))} → ℝ :=
    fun q ↦ ![c5DistancingTime1 p, c5DistancingTime2 p, c5DistancingTime3 p] (eQ q)
  have hlump : ∀ (z : Fin 3 → Fin 5) (hz : c5DistState z ∉ ({3} : Set (Fin 4)))
      (q' : {q : Fin 4 // q ∉ ({3} : Set (Fin 4))}),
      ∑ y ∈ Finset.univ.filter (fun y : Fin 3 → Fin 5 ↦ c5DistState y = q'.1),
        (commonLRWKernel (cycleGraph 5) 3 p z {y}).toReal = B_Q ⟨c5DistState z, hz⟩ q' := by
    intro z hz q'
    have h1 : (eQ ⟨c5DistState z, hz⟩).castAdd 1 = c5DistState z := Fin.ext rfl
    have h2 : (eQ q').castAdd 1 = q'.1 := Fin.ext rfl
    rw [← h2]
    exact commonLRWKernel_c5_lumpable ⟨hp.1, hp.2.le⟩ h1.symm (eQ q')
  have hexit : ∀ q : {q : Fin 4 // q ∉ ({3} : Set (Fin 4))}, CanExit B_Q q := by
    intro q
    suffices ∀ i : Fin 3, CanExit (c5DistancingMatrix p) i → CanExit B_Q (eQ.symm i) by
      simpa using this (eQ q) (c5DistancingMatrix_canExit hp (eQ q))
    intro i hi
    induction hi with
    | @direct k hlt =>
      refine CanExit.direct ?_
      simp only [B_Q, Matrix.of_apply, Equiv.apply_symm_apply]
      rw [Fintype.sum_equiv eQ _ (fun j ↦ c5DistancingMatrix p k j) (fun _ ↦ rfl)]
      exact hlt
    | @step k k' hB _ ih =>
      refine CanExit.step (q' := eQ.symm k') ?_ ih
      simp only [B_Q, Matrix.of_apply, Equiv.apply_symm_apply]
      exact hB
  have ht_nonneg : ∀ q, 0 ≤ t_Q q := by
    intro q
    have hd := c5DistancingDen_pos hp
    have hp0 := hp.1
    rcases hq : eQ q with ⟨_ | _ | _ | k, hk⟩
    · dsimp [t_Q]; rw [hq]; dsimp [c5DistancingTime1]; positivity
    · dsimp [t_Q]; rw [hq]; dsimp [c5DistancingTime2]; positivity
    · dsimp [t_Q]; rw [hq]; dsimp [c5DistancingTime3]; positivity
    · omega
  have heq : (1 - B_Q).mulVec t_Q = fun _ ↦ 1 := by
    ext q
    have hrow := congr_fun (c5DistancingMatrix_one_sub_mulVec hp) (eQ q)
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, B_Q, t_Q,
      Matrix.of_apply] at hrow ⊢
    rw [Fintype.sum_equiv eQ _ (fun j ↦
      ((if eQ q = j then (1 : ℝ) else 0) - c5DistancingMatrix p (eQ q) j) *
        ![c5DistancingTime1 p, c5DistancingTime2 p, c5DistancingTime3 p] j)
      (fun q' ↦ by simp [eQ.injective.eq_iff])]
    exact hrow
  rw [meanSetHittingTime_eq_of_lumped (commonLRWKernel (cycleGraph 5) 3 p) c5DistState
    ({3} : Set (Fin 4)) B_Q hlump hexit ht_nonneg heq x]
  by_cases hx : c5DistState x = 3
  · simp [hx]
  · simp [hx, t_Q, eQ]

/-- Uniform random-start expected social distancing time on `cycleGraph 5` for `p ∈ [0, 1)`. -/
theorem c5Distancing_uniform_meanSetHittingTime {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (∑ x : Fin 3 → Fin 5,
      @Kernel.meanSetHittingTime _ _ (commonLRWKernel (cycleGraph 5) 3 p)
        (isMarkovKernel_commonLRWKernel (cycleGraph 5) 3 hp.1 hp.2.le)
        {y | IsSociallyDistanced (cycleGraph 5) 1 y} x) / 125 =
      ENNReal.ofReal (c5DistancingRandomTime p) := by
  let _ := isMarkovKernel_commonLRWKernel (cycleGraph 5) 3 hp.1 hp.2.le
  simp_rw [c5Distancing_meanSetHittingTime hp]
  have hd := c5DistancingDen_pos hp
  have hp0 := hp.1
  have ht1 : 0 ≤ c5DistancingTime1 p := by dsimp [c5DistancingTime1]; positivity
  have ht2 : 0 ≤ c5DistancingTime2 p := by dsimp [c5DistancingTime2]; positivity
  have ht3 : 0 ≤ c5DistancingTime3 p := by dsimp [c5DistancingTime3]; positivity
  have hpart : ∀ j : Fin 4,
      ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5DistState x = j),
        (if hx : c5DistState x = 3 then (0 : ℝ≥0∞)
          else ENNReal.ofReal (![c5DistancingTime1 p, c5DistancingTime2 p, c5DistancingTime3 p]
            ⟨c5DistState x, by omega⟩)) =
      match j with
      | 0 => 5 * ENNReal.ofReal (c5DistancingTime1 p)
      | 1 => 30 * ENNReal.ofReal (c5DistancingTime2 p)
      | 2 => 30 * ENNReal.ofReal (c5DistancingTime3 p)
      | 3 => 0 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5DistState x = 0),
          (if hx : c5DistState x = 3 then (0 : ℝ≥0∞)
            else ENNReal.ofReal (![c5DistancingTime1 p, c5DistancingTime2 p, c5DistancingTime3 p]
              ⟨c5DistState x, by omega⟩)) =
          ∑ _ ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5DistState x = 0),
            ENNReal.ofReal (c5DistancingTime1 p) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx0 : c5DistState x = 0 := (Finset.mem_filter.mp hx).2
        simp [hx0]
      rw [hcongr, Finset.sum_const, card_c5DistState_zero, nsmul_eq_mul]; norm_num
    · have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5DistState x = 1),
          (if hx : c5DistState x = 3 then (0 : ℝ≥0∞)
            else ENNReal.ofReal (![c5DistancingTime1 p, c5DistancingTime2 p, c5DistancingTime3 p]
              ⟨c5DistState x, by omega⟩)) =
          ∑ _ ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5DistState x = 1),
            ENNReal.ofReal (c5DistancingTime2 p) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 : c5DistState x = 1 := (Finset.mem_filter.mp hx).2
        simp [hx1]
      rw [hcongr, Finset.sum_const, card_c5DistState_one, nsmul_eq_mul]; norm_num
    · have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5DistState x = 2),
          (if hx : c5DistState x = 3 then (0 : ℝ≥0∞)
            else ENNReal.ofReal (![c5DistancingTime1 p, c5DistancingTime2 p, c5DistancingTime3 p]
              ⟨c5DistState x, by omega⟩)) =
          ∑ _ ∈ Finset.univ.filter (fun x : Fin 3 → Fin 5 ↦ c5DistState x = 2),
            ENNReal.ofReal (c5DistancingTime3 p) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx2 : c5DistState x = 2 := (Finset.mem_filter.mp hx).2
        simp [hx2]
      rw [hcongr, Finset.sum_const, card_c5DistState_two, nsmul_eq_mul]; norm_num
    · refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx3 : c5DistState x = 3 := (Finset.mem_filter.mp hx).2
      simp [hx3]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4))
      (fun j : Fin 4 ↦ Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5DistState x = j) :=
    fun j₁ _ j₂ _ hj ↦ Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ hj (h1.symm.trans h2)
  have hunion : (Finset.univ.biUnion fun j : Fin 4 ↦
      Finset.univ.filter fun x : Fin 3 → Fin 5 ↦ c5DistState x = j) = Finset.univ := by
    ext x; simp
  have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by norm_num
  have h30 : (30 : ℝ≥0∞) = ENNReal.ofReal 30 := by norm_num
  have h125 : (125 : ℝ≥0∞) = ENNReal.ofReal 125 := by norm_num
  rw [← hunion, Finset.sum_biUnion hdisj, Fin.sum_univ_four, hpart 0, hpart 1, hpart 2, hpart 3,
    add_zero, h5, h30, h125]
  dsimp only
  rw [← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 125)]
  congr 1
  rw [c5DistancingRandomTime_def]
  ring

/-! ### 4. Table 2 certified interval optimality bounds -/

private lemma bernstein_pos_deg6 {a b p : ℝ} (hab : a < b) (ha : a ≤ p) (hb : p ≤ b)
    (c : Fin 7 → ℝ) (hc : ∀ k, 0 < c k) :
    0 < ∑ k : Fin 7, c k * (p - a) ^ (k : ℕ) * (b - p) ^ (6 - (k : ℕ)) := by
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ c k * (p - a) ^ (k : ℕ) * (b - p) ^ (6 - (k : ℕ)) :=
    fun k _ ↦
      mul_nonneg (mul_nonneg (hc k).le (pow_nonneg (sub_nonneg.mpr ha) _))
        (pow_nonneg (sub_nonneg.mpr hb) _)
  rcases eq_or_lt_of_le ha with rfl | hlt
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (Finset.mem_univ 0))
    simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero]
    exact mul_pos (hc 0) (pow_pos (sub_pos.mpr hab) 6)
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (Finset.mem_univ (Fin.last 6)))
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    exact mul_pos (hc (Fin.last 6)) (pow_pos (sub_pos.mpr hlt) 6)

/-- Certified Table 2 optimality for `S₁ = (0, 0)`: `t₁(287 / 1000) < t₁(p)` for every
`p ∈ [0, 1) \ (286 / 1000, 288 / 1000)`. -/
theorem c5DistancingTime1_certified_opt {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hout : p ≤ 286 / 1000 ∨ 288 / 1000 ≤ p) :
    c5DistancingTime1 (287 / 1000) < c5DistancingTime1 p := by
  have hd : 0 < c5DistancingDen p := c5DistancingDen_pos hp
  have hd0 : 0 < c5DistancingDen (287 / 1000) := by rw [c5DistancingDen_def]; norm_num
  rw [c5DistancingTime1_def, c5DistancingTime1_def, div_lt_div_iff₀ hd0 hd]
  rcases hout with hleft | hright
  · let c : Fin 7 → ℝ :=
      ![5324875024546583531812500000000, 23906003597759225685841950000000,
        40689207381932763480941899800000, 31165568957432638402138019289000,
        9145602373021332373288855350471, 80427202304562936790643337942,
        170514423442788577738579707]
    have hid : 684078926307920000000000 *
        (2 * (55 + 134 * p + 316 * p ^ 2 + 330 * p ^ 3 + 45 * p ^ 4) *
          c5DistancingDen (287 / 1000) -
        2 * (55 + 134 * (287 / 1000) + 316 * (287 / 1000) ^ 2 + 330 * (287 / 1000) ^ 3 +
          45 * (287 / 1000) ^ 4) * c5DistancingDen p) =
        ∑ k : Fin 7, c k * (p - 0) ^ (k : ℕ) * (286 / 1000 - p) ^ (6 - (k : ℕ)) := by
      simp only [Fin.sum_univ_seven, c5DistancingDen_def]; dsimp [c]; norm_num; ring
    have hpos := bernstein_pos_deg6 (by norm_num) hp.1 hleft c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith
  · let c : Fin 7 → ℝ :=
      ![173913307616375087630325, 425007355156522158510246072,
        216213762213764307018572035161, 1140950214243401190174903384750,
        2320354561845832745621760075000, 2139357773229209720415243750000,
        751469487171996626988281250000]
    have hid : 636136052430080000000000 *
        (2 * (55 + 134 * p + 316 * p ^ 2 + 330 * p ^ 3 + 45 * p ^ 4) *
          c5DistancingDen (287 / 1000) -
        2 * (55 + 134 * (287 / 1000) + 316 * (287 / 1000) ^ 2 + 330 * (287 / 1000) ^ 3 +
          45 * (287 / 1000) ^ 4) * c5DistancingDen p) =
        ∑ k : Fin 7, c k * (p - 288 / 1000) ^ (k : ℕ) * (1 - p) ^ (6 - (k : ℕ)) := by
      simp only [Fin.sum_univ_seven, c5DistancingDen_def]; dsimp [c]; norm_num; ring
    have hpos := bernstein_pos_deg6 (by norm_num) hright hp.2.le c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith

/-- Certified Table 2 value for `S₁`: `t₁(287 / 1000) ∈ (2.917, 2.919)` (`2.918`). -/
theorem c5DistancingTime1_opt_approx :
    c5DistancingTime1 (287 / 1000) ∈ Set.Ioo (2917 / 1000 : ℝ) (2919 / 1000) := by
  rw [c5DistancingTime1_def, c5DistancingDen_def]; constructor <;> norm_num

/-- Certified Table 2 optimality for `S₂ = (0, 1)`: `t₂(6 / 1000) < t₂(p)` for every
`p ∈ [0, 1) \ (5 / 1000, 7 / 1000)`. -/
theorem c5DistancingTime2_certified_opt {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hout : p ≤ 5 / 1000 ∨ 7 / 1000 ≤ p) :
    c5DistancingTime2 (6 / 1000) < c5DistancingTime2 p := by
  have hd : 0 < c5DistancingDen p := c5DistancingDen_pos hp
  have hd0 : 0 < c5DistancingDen (6 / 1000) := by rw [c5DistancingDen_def]; norm_num
  rw [c5DistancingTime2_def, c5DistancingTime2_def, div_lt_div_iff₀ hd0 hd]
  rcases hout with hleft | hright
  · let c : Fin 7 → ℝ :=
      ![78587076462048000000000, 348682519695551654400000,
        611635474814896187136000, 532073540240546093284800,
        234444017108763448471668, 47319232207877757372936,
        3408723832215212779743]
    have hid : 31250000000 *
        (2 * (25 + 214 * p + 232 * p ^ 2 + 170 * p ^ 3 + 15 * p ^ 4) *
          c5DistancingDen (6 / 1000) -
        2 * (25 + 214 * (6 / 1000) + 232 * (6 / 1000) ^ 2 + 170 * (6 / 1000) ^ 3 +
          15 * (6 / 1000) ^ 4) * c5DistancingDen p) =
        ∑ k : Fin 7, c k * (p - 0) ^ (k : ℕ) * (5 / 1000 - p) ^ (6 - (k : ℕ)) := by
      simp only [Fin.sum_univ_seven, c5DistancingDen_def]; dsimp [c]; norm_num; ring
    have hpos := bernstein_pos_deg6 (by norm_num) hp.1 hleft c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith
  · let c : Fin 7 → ℝ :=
      ![113089671064485643567277, 524039807672006995307718312,
        411969871479080104694832228156, 2805811534476723731851482856000,
        11658707971281737326329907200000, 20392964878946053400294400000000,
        12073894518502173862400000000000]
    have hid : 399470073297614853750000000 *
        (2 * (25 + 214 * p + 232 * p ^ 2 + 170 * p ^ 3 + 15 * p ^ 4) *
          c5DistancingDen (6 / 1000) -
        2 * (25 + 214 * (6 / 1000) + 232 * (6 / 1000) ^ 2 + 170 * (6 / 1000) ^ 3 +
          15 * (6 / 1000) ^ 4) * c5DistancingDen p) =
        ∑ k : Fin 7, c k * (p - 7 / 1000) ^ (k : ℕ) * (1 - p) ^ (6 - (k : ℕ)) := by
      simp only [Fin.sum_univ_seven, c5DistancingDen_def]; dsimp [c]; norm_num; ring
    have hpos := bernstein_pos_deg6 (by norm_num) hright hp.2.le c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith

/-- Certified Table 2 value for `S₂`: `t₂(6 / 1000) ∈ (2.380, 2.382)` (`2.381`). -/
theorem c5DistancingTime2_opt_approx :
    c5DistancingTime2 (6 / 1000) ∈ Set.Ioo (2380 / 1000 : ℝ) (2382 / 1000) := by
  rw [c5DistancingTime2_def, c5DistancingDen_def]; constructor <;> norm_num

/-- Certified Table 2 optimality for `S₃ = (0, 2)`: `t₃(403 / 1000) < t₃(p)` for every
`p ∈ [0, 1) \ (402 / 1000, 404 / 1000)`. -/
theorem c5DistancingTime3_certified_opt {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1)
    (hout : p ≤ 402 / 1000 ∨ 404 / 1000 ≤ p) :
    c5DistancingTime3 (403 / 1000) < c5DistancingTime3 p := by
  have hd : 0 < c5DistancingDen p := c5DistancingDen_pos hp
  have hd0 : 0 < c5DistancingDen (403 / 1000) := by rw [c5DistancingDen_def]; norm_num
  rw [c5DistancingTime3_def, c5DistancingTime3_def, div_lt_div_iff₀ hd0 hd]
  rcases hout with hleft | hright
  · let c : Fin 7 → ℝ :=
      ![1881281564347047759162500000000, 9358334157079248465561150000000,
        18009449845187737693042588800000, 15746769424173960512813355265000,
        5272811014871141143482656062839, 38468707310969684719959762678,
        63229507936248060658542155]
    have hid : 1758510949365360000000000 *
        (2 * (41 + 142 * p + 152 * p ^ 2 + 50 * p ^ 3 + 15 * p ^ 4) *
          c5DistancingDen (403 / 1000) -
        2 * (41 + 142 * (403 / 1000) + 152 * (403 / 1000) ^ 2 + 50 * (403 / 1000) ^ 3 +
          15 * (403 / 1000) ^ 4) * c5DistancingDen p) =
        ∑ k : Fin 7, c k * (p - 0) ^ (k : ℕ) * (402 / 1000 - p) ^ (6 - (k : ℕ)) := by
      simp only [Fin.sum_univ_seven, c5DistancingDen_def]; dsimp [c]; norm_num; ring
    have hpos := bernstein_pos_deg6 (by norm_num) hp.1 hleft c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith
  · let c : Fin 7 → ℝ :=
      ![21941755423294845208809, 3569850612303409116891167934,
        2142729680093468102250445103217, 11591206582231080034622695639500,
        23792128599054879670113701100000, 21793674615845160554742450000000,
        7493483885365811449687500000000]
    have hid : 3501608507712320000000000 *
        (2 * (41 + 142 * p + 152 * p ^ 2 + 50 * p ^ 3 + 15 * p ^ 4) *
          c5DistancingDen (403 / 1000) -
        2 * (41 + 142 * (403 / 1000) + 152 * (403 / 1000) ^ 2 + 50 * (403 / 1000) ^ 3 +
          15 * (403 / 1000) ^ 4) * c5DistancingDen p) =
        ∑ k : Fin 7, c k * (p - 404 / 1000) ^ (k : ℕ) * (1 - p) ^ (6 - (k : ℕ)) := by
      simp only [Fin.sum_univ_seven, c5DistancingDen_def]; dsimp [c]; norm_num; ring
    have hpos := bernstein_pos_deg6 (by norm_num) hright hp.2.le c fun k ↦ by
      dsimp [c]; fin_cases k <;> norm_num
    linarith

/-- Certified Table 2 value for `S₃`: `t₃(403 / 1000) ∈ (2.110, 2.112)` (`2.111`). -/
theorem c5DistancingTime3_opt_approx :
    c5DistancingTime3 (403 / 1000) ∈ Set.Ioo (2110 / 1000 : ℝ) (2112 / 1000) := by
  rw [c5DistancingTime3_def, c5DistancingDen_def]; constructor <;> norm_num

end Papers.arxiv_2111_05958
