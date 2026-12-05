module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghazaleh Parvini, David Fernández-Baca,
   "Exact Algorithms for No-Rainbow Coloring and Phylogenetic Decisiveness", arXiv:2104.02103,
   https://arxiv.org/abs/2104.02103. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF
public import Papers.arxiv_2104_02103.Deterministic

import CslibFrontier.Probability.PMF.Bool
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Local Search: PMF Semantics, Soundness, and Running-Time Bounds

This module formalizes Algorithm 2 (`RandNRC` and `RandLocalSearch`, `main.tex:293–335`) of
Parvini and Fernández-Baca, *"Exact Algorithms for No-Rainbow Coloring and Phylogenetic
Decisiveness"* (`arXiv:2104.02103`), using discrete probability mass functions from `Cslib` and
`CslibFrontier` (`Cslib.Probability.PMF`, `Cslib.Probability.PMF.iid`).

As formally established in `Refutation.lean`, the success-probability lower bounds claimed in
Lemma 4 (`lem:localSearch`, `main.tex:348–350`) and Theorem 2 (`main.tex:376–379`) are false in
general. This module proves all sound components of Section 4:
1. Exact one-sided soundness (zero false positives) of `RandLocalSearch` and `RandNRC`.
2. Worst-case `O*((r / 2)^n)` running time of `RandNRC` (`O*(1.5^n)` for `r = 3` and `O*(2^n)` for
   `r = 4`).
3. The elementary binomial identity (`main.tex:362–365`) and standard repetition amplification
   inequality (`main.tex:382`).

## Main definitions

- `uniformOtherColor`, `uniformExtendColoring`: uniform color resampling on `Fin r \ {a}` and
  independent uniform random coloring on `V \ F` extending a fixed coloring on `F`.
- `randLocalSearchFuel`, `randLocalSearchLiteral`, `randLocalSearchPMF`: discrete `PMF Bool`
  semantics of `RandLocalSearch` (`main.tex:312–332`) for arbitrary edge selector `sel` and step
  budget `k` (covering both the literal `n - r` loop and repaired `n - r + 1`/arbitrary-fuel runs).
- `orListPMF`, `randNRCTrialPMF`, `randNRCPMF`: discrete `PMF Bool` semantics of `RandNRC`
  (`main.tex:295–308`) using `Cslib.Probability.PMF.iid`.
- `canonSeeds`, `allSeeds`: canonical one-bijection-per-`F` and full all-bijections-per-`F` seed
  lists of `r`-element frozen subsets.
- `randLocalSearchMaxTime`, `randNRCMaxTime`, `randNRCWorstCaseTime`: worst-case running-time
  bounds for `RandLocalSearch` and `RandNRC`.

## Main results

- `randLocalSearchFuel_sound`, `randLocalSearchPMF_eq_zero_of_no_extension`, `randNRCPMF_sound`:
  zero-false-positive soundness of `RandLocalSearch` and `RandNRC`.
- `randLocalSearchLiteral_le_fuel`, `randNRCPMF_true_le_mul`, `randNRCPMF_true_toReal_le`:
  comparison and union-bound lemmas used in `Refutation.lean`.
- `isOStar_randNRCWorstCaseTime`, `isOStar_randNRCWorstCaseTime_three`,
  `isOStar_randNRCWorstCaseTime_four`: worst-case running-time bounds of Theorem 2
  (`main.tex:377–379`).
- `sum_choose_mul_pow_inv_eq`, `two_div_r_pow_ge`, `prob_amplification_ge_one_sub_exp`: algebraic
  and amplification identities from Section 4.
-/

public section

open Finset Filter Cslib.Probability.PMF
open scoped ENNReal Asymptotics

namespace Papers.arxiv_2104_02103

section UniformSamplers

variable {r : ℕ} {V : Type*}

/-- Uniform distribution on `Fin r \ {a}` for `2 ≤ r` (`main.tex:327`). -/
noncomputable def uniformOtherColor (hr : 2 ≤ r) (a : Fin r) : PMF (Fin r) :=
  uniformOfFinset (Finset.univ.erase a) (by
    rw [← card_pos, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    omega)

/-- Support characterization of `uniformOtherColor`. -/
theorem mem_support_uniformOtherColor_iff (hr : 2 ≤ r) (a j : Fin r) :
    j ∈ (uniformOtherColor hr a).support ↔ j ≠ a := by
  simp [uniformOtherColor]

/-- Probability mass of `uniformOtherColor hr a` at any color `j ≠ a`. -/
theorem uniformOtherColor_apply_of_ne (hr : 2 ≤ r) {a j : Fin r} (hne : j ≠ a) :
    uniformOtherColor hr a j = ((r - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  simp only [uniformOtherColor, uniformOfFinset_apply, mem_erase, mem_univ, and_true,
    card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  simp [hne]

/-- Probability mass of `uniformOtherColor hr a` at `a` itself is `0`. -/
@[simp]
theorem uniformOtherColor_apply_self (hr : 2 ≤ r) (a : Fin r) :
    uniformOtherColor hr a a = 0 := by
  classical
  simp [uniformOtherColor]

/-- Extend a fixed coloring `c₀` on `F` by a function `g` on unfrozen vertices `{v // v ∉ F}`. -/
def extendFromOutside [DecidableEq V] (c₀ : V → Fin r) (F : Finset V)
    (g : {v : V // v ∉ F} → Fin r) : V → Fin r :=
  fun v ↦ if hv : v ∈ F then c₀ v else g ⟨v, hv⟩

/-- `extendFromOutside` is injective in the outside assignment `g`. -/
theorem extendFromOutside_injective [DecidableEq V] (c₀ : V → Fin r) (F : Finset V) :
    Function.Injective (extendFromOutside c₀ F) := by
  intro g₁ g₂ h
  funext ⟨v, hv⟩
  have hv' := congrFun h v
  simpa [extendFromOutside, hv] using hv'

/-- `extendFromOutside` always agrees with `c₀` on `F`. -/
theorem agreeOn_extendFromOutside [DecidableEq V] (c₀ : V → Fin r) (F : Finset V)
    (g : {v : V // v ∉ F} → Fin r) : AgreeOn c₀ (extendFromOutside c₀ F g) F :=
  agreeOn_iff.mpr fun v hv ↦ by simp [extendFromOutside, hv]

/-- Distribution obtained by fixing `c₀` on `F` and assigning each vertex in `V \ F` independently
and uniformly at random from `Fin r` (`main.tex:303, 349`). -/
noncomputable def uniformExtendColoring [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    (c₀ : V → Fin r) (F : Finset V) : PMF (V → Fin r) :=
  let _ : Nonempty ({v : V // v ∉ F} → Fin r) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  (uniformOfFintype ({v : V // v ∉ F} → Fin r)).map (extendFromOutside c₀ F)

/-- Cardinality of `{v : V // v ∉ F}` equals `Fintype.card V - F.card`. -/
private theorem card_subtype_notMem [Fintype V] [DecidableEq V] (F : Finset V) :
    Fintype.card {v : V // v ∉ F} = Fintype.card V - F.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Exact probability mass of `uniformExtendColoring` at any coloring `c` agreeing with `c₀` on
`F`: `r ^ -(card V - card F)`. -/
theorem uniformExtendColoring_apply_of_agreeOn [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    {c₀ c : V → Fin r} {F : Finset V} (hagree : AgreeOn c₀ c F) :
    uniformExtendColoring hr c₀ F c = (((r ^ (Fintype.card V - F.card) : ℕ) : ℝ≥0∞))⁻¹ := by
  let _ : Nonempty ({v : V // v ∉ F} → Fin r) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let g₀ : {v : V // v ∉ F} → Fin r := fun x ↦ c x.1
  have hg₀ : extendFromOutside c₀ F g₀ = c := by
    ext v
    by_cases hv : v ∈ F
    · simp [extendFromOutside, hv, hagree.apply hv]
    · simp [extendFromOutside, hv, g₀]
  unfold uniformExtendColoring
  rw [PMF.map_apply, tsum_eq_single g₀]
  · simp only [hg₀, ↓reduceIte, uniformOfFintype_apply, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, card_univ, card_subtype_notMem]
  · intro g hne
    have hne' : c ≠ extendFromOutside c₀ F g := fun h ↦
      hne (extendFromOutside_injective c₀ F (hg₀.trans h).symm)
    simp [hne']

/-- `uniformExtendColoring` assigns probability `0` to any coloring disagreeing with `c₀` on `F`. -/
theorem uniformExtendColoring_apply_of_not_agreeOn [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    {c₀ c : V → Fin r} {F : Finset V} (hnot : ¬ AgreeOn c₀ c F) :
    uniformExtendColoring hr c₀ F c = 0 := by
  let _ : Nonempty ({v : V // v ∉ F} → Fin r) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  unfold uniformExtendColoring
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro g
  have hne : c ≠ extendFromOutside c₀ F g := fun h ↦
    hnot (h ▸ agreeOn_extendFromOutside c₀ F g)
  simp [hne]

/-- Support characterization of `uniformExtendColoring`. -/
theorem mem_support_uniformExtendColoring_iff [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    (c₀ c : V → Fin r) (F : Finset V) :
    c ∈ (uniformExtendColoring hr c₀ F).support ↔ AgreeOn c₀ c F := by
  rw [PMF.mem_support_iff]
  by_cases h : AgreeOn c₀ c F
  · rw [uniformExtendColoring_apply_of_agreeOn hr h]
    simp only [h, ne_eq, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true]
  · rw [uniformExtendColoring_apply_of_not_agreeOn hr h]
    simp [h]

end UniformSamplers

section AlgorithmTwo

variable {r : ℕ} {V : Type*}

/-- Fuel-bounded discrete `PMF Bool` semantics of `RandLocalSearch(H, c, F)` (`main.tex:312–332`)
performing the three base checks before checking fuel `k` (thus fixing the `1 to n - r`
off-by-one loop defect while preserving exact Algorithm 2 step transitions). -/
noncomputable def randLocalSearchFuel [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) : ℕ → (V → Fin r) → Finset V → PMF Bool
  | 0, c, F =>
    if InducesRainbowEdgeIn H c F then PMF.pure false
    else if IsNoRainbowColoring H c then PMF.pure true
    else if ∀ e ∈ H.edges, (e ∩ F).card ≠ r - 1 then PMF.pure true
    else PMF.pure false
  | k + 1, c, F =>
    if InducesRainbowEdgeIn H c F then PMF.pure false
    else if IsNoRainbowColoring H c then PMF.pure true
    else if ∀ e ∈ H.edges, (e ∩ F).card ≠ r - 1 then PMF.pure true
    else
      match sel c F with
      | none => PMF.pure false
      | some e =>
        if h1 : (e \ F).card = 1 then
          let v := uniqueUnfrozen e F h1
          (uniformOtherColor hr (c v)).bind fun j ↦
            randLocalSearchFuel H sel hr k (Function.update c v j) (insert v F)
        else PMF.pure false

/-- Literal `for i = 1 to iters` semantics of `RandLocalSearch(H, c, F)` (`main.tex:316–331`),
which immediately returns `false` when `iters = 0`. -/
noncomputable def randLocalSearchLiteral [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) : ℕ → (V → Fin r) → Finset V → PMF Bool
  | 0, _, _ => PMF.pure false
  | k + 1, c, F =>
    if InducesRainbowEdgeIn H c F then PMF.pure false
    else if IsNoRainbowColoring H c then PMF.pure true
    else if ∀ e ∈ H.edges, (e ∩ F).card ≠ r - 1 then PMF.pure true
    else
      match sel c F with
      | none => PMF.pure false
      | some e =>
        if h1 : (e \ F).card = 1 then
          let v := uniqueUnfrozen e F h1
          (uniformOtherColor hr (c v)).bind fun j ↦
            randLocalSearchLiteral H sel hr k (Function.update c v j) (insert v F)
        else PMF.pure false

/-- The literal `for i = 1 to k` loop never exceeds the success probability of
`randLocalSearchFuel` with step budget `k`. -/
theorem randLocalSearchLiteral_le_fuel [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (k : ℕ) (c : V → Fin r) (F : Finset V) :
    randLocalSearchLiteral H sel hr k c F true ≤ randLocalSearchFuel H sel hr k c F true := by
  induction k generalizing c F with
  | zero =>
    simp [randLocalSearchLiteral]
  | succ k ih =>
    simp only [randLocalSearchLiteral, randLocalSearchFuel]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · cases hopt : sel c F with
      | none => exact le_rfl
      | some e =>
        dsimp only
        split_ifs with h1
        · simp only [PMF.bind_apply]
          refine tsum_le_tsum fun j ↦ ?_
          gcongr
          exact ih (Function.update c (uniqueUnfrozen e F h1) j)
            (insert (uniqueUnfrozen e F h1) F)
        · exact le_rfl

/-- Success distribution of `RandLocalSearch` starting from fixed colors `c₀` on `F` and uniform
random colors on `V \ F` (`main.tex:303, 349`). -/
noncomputable def randLocalSearchPMF [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (k : ℕ) (c₀ : V → Fin r) (F : Finset V) : PMF Bool :=
  (uniformExtendColoring (by omega) c₀ F).bind fun c ↦
    randLocalSearchFuel H sel hr k c F

/-- Success distribution of the literal `for i = 1 to n - r` loop from random extension outside
`F`. -/
noncomputable def randLocalSearchLiteralPMF [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (c₀ : V → Fin r) (F : Finset V) : PMF Bool :=
  (uniformExtendColoring (by omega) c₀ F).bind fun c ↦
    randLocalSearchLiteral H sel hr (Fintype.card V - r) c F

/-- Equation lemma for `randLocalSearchFuel` at step budget `0`. -/
theorem randLocalSearchFuel_zero [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (c : V → Fin r) (F : Finset V) :
    randLocalSearchFuel H sel hr 0 c F =
      if InducesRainbowEdgeIn H c F then PMF.pure false
      else if IsNoRainbowColoring H c then PMF.pure true
      else if ∀ e ∈ H.edges, (e ∩ F).card ≠ r - 1 then PMF.pure true
      else PMF.pure false := by
  rfl

/-- Equation lemma for `randLocalSearchFuel` at step budget `k + 1`. -/
theorem randLocalSearchFuel_succ [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (k : ℕ) (c : V → Fin r) (F : Finset V) :
    randLocalSearchFuel H sel hr (k + 1) c F =
      if InducesRainbowEdgeIn H c F then PMF.pure false
      else if IsNoRainbowColoring H c then PMF.pure true
      else if ∀ e ∈ H.edges, (e ∩ F).card ≠ r - 1 then PMF.pure true
      else
        match sel c F with
        | none => PMF.pure false
        | some e =>
          if h1 : (e \ F).card = 1 then
            let v := uniqueUnfrozen e F h1
            (uniformOtherColor hr (c v)).bind fun j ↦
              randLocalSearchFuel H sel hr k (Function.update c v j) (insert v F)
          else PMF.pure false := by
  rfl

/-- When `c` induces a rainbow edge contained in `F`, `randLocalSearchFuel` returns `true` with
probability `0` for every step budget `k`. -/
theorem randLocalSearchFuel_eq_zero_of_inducesRainbowEdgeIn [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V}
    {sel : (V → Fin r) → Finset V → Option (Finset V)} {hr : 2 ≤ r}
    (k : ℕ) {c : V → Fin r} {F : Finset V} (hrb : InducesRainbowEdgeIn H c F) :
    randLocalSearchFuel H sel hr k c F true = 0 := by
  cases k <;> simp [randLocalSearchFuel, hrb]

/-- Success probability expansion of `randLocalSearchPMF` as a finite sum over all colorings. -/
theorem randLocalSearchPMF_apply_true [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (k : ℕ) (c₀ : V → Fin r) (F : Finset V) :
    randLocalSearchPMF H sel hr k c₀ F true =
      ∑ c : V → Fin r,
        uniformExtendColoring (by omega) c₀ F c * randLocalSearchFuel H sel hr k c F true := by
  rw [randLocalSearchPMF, PMF.bind_apply, tsum_fintype]

/-- When `Fintype.card V ≤ r`, the literal `for i = 1 to n - r` loop runs `0` iterations and
returns `true` with probability `0`. -/
theorem randLocalSearchLiteralPMF_eq_zero_of_card_le [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (c₀ : V → Fin r) (F : Finset V) (hle : Fintype.card V ≤ r) :
    randLocalSearchLiteralPMF H sel hr c₀ F true = 0 := by
  have hsub : Fintype.card V - r = 0 := Nat.sub_eq_zero_of_le hle
  simp [randLocalSearchLiteralPMF, hsub, randLocalSearchLiteral]

/-- **Soundness (zero false positives) of `randLocalSearchFuel`:** if `true` is in the support of
`randLocalSearchFuel H sel hr k c F` for a candidate pair `(c, F)`, then `H` admits a no-rainbow
`r`-coloring agreeing with `c` on `F`. -/
theorem randLocalSearchFuel_sound [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V}
    {sel : (V → Fin r) → Finset V → Option (Finset V)} {hr : 2 ≤ r}
    {k : ℕ} {c : V → Fin r} {F : Finset V}
    (hcand : IsCandidatePair c F)
    (hsupp : true ∈ (randLocalSearchFuel H sel hr k c F).support) :
    ∃ cStar : V → Fin r, IsNoRainbowColoring H cStar ∧ AgreeOn c cStar F := by
  induction k generalizing c F with
  | zero =>
    simp only [randLocalSearchFuel] at hsupp
    split_ifs at hsupp with hrbF hnr hne
    · simp at hsupp
    · exact ⟨c, hnr, agreeOn_refl c F⟩
    · exact exists_noRainbowColoring_of_card_inter_ne (by omega) hcand hrbF hne
    · simp at hsupp
  | succ k ih =>
    simp only [randLocalSearchFuel] at hsupp
    split_ifs at hsupp with hrbF hnr hne
    · simp at hsupp
    · exact ⟨c, hnr, agreeOn_refl c F⟩
    · exact exists_noRainbowColoring_of_card_inter_ne (by omega) hcand hrbF hne
    · cases hopt : sel c F with
      | none => simp [hopt] at hsupp
      | some e =>
        simp only [hopt] at hsupp
        split_ifs at hsupp with h1
        · rw [PMF.mem_support_bind_iff] at hsupp
          obtain ⟨j, -, hsub⟩ := hsupp
          set v := uniqueUnfrozen e F h1
          have hvF : v ∉ F := uniqueUnfrozen_notMem e F h1
          obtain ⟨cStar, hStar, hagree'⟩ := ih (hcand.update_insert hvF j) hsub
          exact ⟨cStar, hStar,
            (agreeOn_update_of_notMem hvF j).trans (hagree'.mono (subset_insert v F))⟩
        · simp at hsupp

/-- If `H` admits no no-rainbow `r`-coloring agreeing with `c₀` on `F`, then `randLocalSearchPMF`
returns `true` with probability `0`. -/
theorem randLocalSearchPMF_eq_zero_of_no_extension [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V}
    {sel : (V → Fin r) → Finset V → Option (Finset V)} {hr : 2 ≤ r} {k : ℕ}
    {c₀ : V → Fin r} {F : Finset V}
    (hcand : IsCandidatePair c₀ F)
    (hno : ¬ ∃ cStar : V → Fin r, IsNoRainbowColoring H cStar ∧ AgreeOn c₀ cStar F) :
    randLocalSearchPMF H sel hr k c₀ F true = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hsupp
  rw [randLocalSearchPMF, PMF.mem_support_bind_iff] at hsupp
  obtain ⟨c, hc_supp, htrue⟩ := hsupp
  have hagree : AgreeOn c₀ c F :=
    (mem_support_uniformExtendColoring_iff (by omega) c₀ c F).mp hc_supp
  obtain ⟨cStar, hStar, hagree'⟩ := randLocalSearchFuel_sound (hcand.of_agreeOn hagree) htrue
  exact hno ⟨cStar, hStar, hagree.trans hagree'⟩

/-- Short-circuiting disjunction of a list of independent Boolean `PMF`s. -/
noncomputable def orListPMF : List (PMF Bool) → PMF Bool
  | [] => PMF.pure false
  | p :: ps => p.bind fun b ↦ if b then PMF.pure true else orListPMF ps

/-- Union bound on `orListPMF`: `Pr[orListPMF ps = true] ≤ ∑ p ∈ ps, Pr[p = true]`. -/
theorem orListPMF_true_le_sum (ps : List (PMF Bool)) :
    orListPMF ps true ≤ (ps.map fun p ↦ p true).sum := by
  induction ps with
  | nil => simp [orListPMF]
  | cons p ps ih =>
    simp only [orListPMF, List.map_cons, List.sum_cons, PMF.bind_apply, tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply_self, mul_one]
    have hle1 : p false * orListPMF ps true ≤ 1 * orListPMF ps true := by
      gcongr
      exact PMF.coe_le_one p false
    rw [one_mul] at hle1
    calc p false * orListPMF ps true + p true
        ≤ orListPMF ps true + p true := by gcongr
      _ = p true + orListPMF ps true := add_comm _ _
      _ ≤ p true + (ps.map fun q ↦ q true).sum := by gcongr

/-- Support characterization of `orListPMF`: `true` is supported iff some element supports
`true`. -/
theorem true_mem_support_orListPMF_iff (ps : List (PMF Bool)) :
    true ∈ (orListPMF ps).support ↔ ∃ p ∈ ps, true ∈ p.support := by
  induction ps with
  | nil => simp [orListPMF]
  | cons p ps ih =>
    simp only [orListPMF, PMF.mem_support_bind_iff, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ⟨b, hb, hsub⟩
      cases b
      · exact Or.inr (ih.mp (by simpa using hsub))
      · exact Or.inl hb
    · rintro (hp | hps)
      · exact ⟨true, hp, by simp⟩
      · by_cases hpf : false ∈ p.support
        · exact ⟨false, hpf, by simpa using ih.mpr hps⟩
        · have hp0 : p false = 0 := (PMF.apply_eq_zero_iff p false).mpr hpf
          have hp1 : p true = 1 := by
            have hsum := apply_true_add_apply_false p
            rw [hp0, add_zero] at hsum
            exact hsum
          exact ⟨true, by rw [PMF.mem_support_iff, hp1]; exact one_ne_zero, by simp⟩

/-- Real-valued union bound for `orListPMF`. -/
theorem orListPMF_true_toReal_le_sum (ps : List (PMF Bool)) :
    (orListPMF ps true).toReal ≤ (ps.map fun p ↦ (p true).toReal).sum := by
  have hfin_all : ∀ qs : List (PMF Bool), (qs.map fun p ↦ p true).sum ≠ ⊤ := by
    intro qs
    induction qs with
    | nil => simp
    | cons p qs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top p true, ih⟩
  have htoReal_sum : ∀ qs : List (PMF Bool),
      ENNReal.toReal (qs.map fun p ↦ p true).sum = (qs.map fun p ↦ (p true).toReal).sum := by
    intro qs
    induction qs with
    | nil => simp
    | cons p qs ih =>
      simp only [List.map_cons, List.sum_cons,
        ENNReal.toReal_add (PMF.apply_ne_top p true) (hfin_all qs), ih]
  exact (ENNReal.toReal_mono (hfin_all ps) (orListPMF_true_le_sum ps)).trans_eq (htoReal_sum ps)

/-- One outer trial of `RandNRC` (`main.tex:302–305`) over a list of candidate seed pairs `(c₀, F)`
with `|F| = r`. -/
noncomputable def randNRCTrialPMF [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (k : ℕ) (seeds : List ((V → Fin r) × Finset V)) : PMF Bool :=
  orListPMF (seeds.map fun p ↦ randLocalSearchPMF H sel hr k p.1 p.2)

/-- Full `RandNRC` distribution (`main.tex:295–308`): `trials` independent executions of
`randNRCTrialPMF` via `Cslib.Probability.PMF.iid`, returning `true` iff at least one trial
succeeds. -/
noncomputable def randNRCPMF [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (k : ℕ) (seeds : List ((V → Fin r) × Finset V)) (trials : ℕ) : PMF Bool :=
  (iid (randNRCTrialPMF H sel hr k seeds) trials).map fun v ↦
    decide (∃ j : Fin trials, v j = true)

/-- **Soundness (zero false positives) of `RandNRC`:** if every seed is a candidate pair and
`true` is in the support of `randNRCPMF`, then `H` admits a no-rainbow `r`-coloring. -/
theorem randNRCPMF_sound [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V}
    {sel : (V → Fin r) → Finset V → Option (Finset V)} {hr : 2 ≤ r} {k : ℕ}
    {seeds : List ((V → Fin r) × Finset V)} {trials : ℕ}
    (hseeds : ∀ p ∈ seeds, IsCandidatePair p.1 p.2)
    (hsupp : true ∈ (randNRCPMF H sel hr k seeds trials).support) :
    HasNoRainbowColoring H := by
  rw [randNRCPMF, PMF.mem_support_map_iff] at hsupp
  obtain ⟨v, hv_supp, hv_true⟩ := hsupp
  simp only [decide_eq_true_eq] at hv_true
  obtain ⟨j, hj⟩ := hv_true
  have htrial : true ∈ (randNRCTrialPMF H sel hr k seeds).support := by
    have hcoord := (mem_support_iid_iff _ v).mp hv_supp j
    rwa [hj] at hcoord
  rw [randNRCTrialPMF, true_mem_support_orListPMF_iff] at htrial
  obtain ⟨q, hq_mem, hq_true⟩ := htrial
  rw [List.mem_map] at hq_mem
  obtain ⟨⟨c₀, F⟩, hp_mem, rfl⟩ := hq_mem
  rw [randLocalSearchPMF, PMF.mem_support_bind_iff] at hq_true
  obtain ⟨c, hc_supp, htrue⟩ := hq_true
  have hagree : AgreeOn c₀ c F :=
    (mem_support_uniformExtendColoring_iff (by omega) c₀ c F).mp hc_supp
  obtain ⟨cStar, hStar, -⟩ :=
    randLocalSearchFuel_sound ((hseeds (c₀, F) hp_mem).of_agreeOn hagree) htrue
  exact hasNoRainbowColoring_iff.mpr ⟨cStar, hStar⟩

/-- Union bound on `randNRCPMF` in `ℝ≥0∞`: at most `trials` times the single-trial probability. -/
theorem randNRCPMF_true_le_mul [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (k : ℕ) (seeds : List ((V → Fin r) × Finset V)) (trials : ℕ) :
    randNRCPMF H sel hr k seeds trials true ≤
      (trials : ℝ≥0∞) * randNRCTrialPMF H sel hr k seeds true := by
  unfold randNRCPMF
  set μ := randNRCTrialPMF H sel hr k seeds
  have hsum := map_true_le_sum (iid μ trials) (Finset.univ : Finset (Fin trials))
    (E := fun v : Fin trials → Bool ↦ decide (∃ j : Fin trials, v j = true))
    (F := fun j v ↦ v j)
    (fun v _ hv ↦ by
      simp only [decide_eq_true_eq] at hv
      obtain ⟨j, hj⟩ := hv
      exact ⟨j, mem_univ j, hj⟩)
  refine hsum.trans_eq ?_
  have hcoord : ∀ j : Fin trials, ((iid μ trials).map fun v ↦ v j) true = μ true := by
    intro j
    rw [← piFin_const, piFin_map_eval]
  simp_rw [hcoord]
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Real-valued union bound on `randNRCPMF`: at most `trials` times the sum of per-seed
`randLocalSearchPMF` success probabilities. -/
theorem randNRCPMF_true_toReal_le [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V))
    (hr : 2 ≤ r) (k : ℕ) (seeds : List ((V → Fin r) × Finset V)) (trials : ℕ) :
    (randNRCPMF H sel hr k seeds trials true).toReal ≤
      (trials : ℝ) *
        (seeds.map fun p ↦ (randLocalSearchPMF H sel hr k p.1 p.2 true).toReal).sum := by
  have h1 := randNRCPMF_true_le_mul H sel hr k seeds trials
  have hfin : (trials : ℝ≥0∞) * randNRCTrialPMF H sel hr k seeds true ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top trials) (PMF.apply_ne_top _ _)
  have h2 := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
  have h3 := orListPMF_true_toReal_le_sum (seeds.map fun p ↦ randLocalSearchPMF H sel hr k p.1 p.2)
  rw [List.map_map] at h3
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg trials))

/-- Canonical seed list for `RandNRC` (`main.tex:302–303`): one fixed bijection `F ≃ Fin r` per
`r`-element subset `F ⊆ V`. -/
noncomputable def canonSeeds (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) (hr : 1 ≤ r) :
    List ((V → Fin r) × Finset V) :=
  ((Finset.univ : Finset V).powersetCard r).toList.map fun F ↦
    if hF : F.card = r then
      (extendByConst F (Fintype.equivFinOfCardEq (by simp [hF])) ⟨0, by omega⟩, F)
    else (fun _ ↦ ⟨0, by omega⟩, F)

/-- Every seed in `canonSeeds V r hr` is a candidate pair with `F.card = r`. -/
theorem mem_canonSeeds_spec [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    {p : (V → Fin r) × Finset V} (hp : p ∈ canonSeeds V r hr) :
    IsCandidatePair p.1 p.2 ∧ p.2.card = r := by
  rw [canonSeeds, List.mem_map] at hp
  obtain ⟨F, hF_mem, rfl⟩ := hp
  have hF : F.card = r := (mem_powersetCard.mp (Finset.mem_toList.mp hF_mem)).2
  constructor
  · simp only [hF, ↓reduceDIte]
    let eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
    refine isCandidatePair_iff.mpr fun i ↦ ⟨(eF.symm i).1, (eF.symm i).2, ?_⟩
    rw [extendByConst_of_mem (eF.symm i).2]
    exact eF.apply_symm_apply i
  · simp only [hF, ↓reduceDIte]

/-- Count of seeds in `canonSeeds V r hr` whose frozen subset satisfies a predicate `P`. -/
theorem length_filter_canonSeeds_eq [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    (P : Finset V → Prop) [DecidablePred P] :
    ((canonSeeds V r hr).filter fun p ↦ decide (P p.2)).length =
      (((Finset.univ : Finset V).powersetCard r).filter P).card := by
  unfold canonSeeds
  rw [List.filter_map, List.length_map]
  have hpred : ((fun p : (V → Fin r) × Finset V ↦ decide (P p.2)) ∘ fun F : Finset V ↦
      if hF : F.card = r then
        (extendByConst (r := r) F (Fintype.equivFinOfCardEq (by simp [hF])) ⟨0, by omega⟩, F)
      else (fun _ ↦ ⟨0, by omega⟩, F)) = fun F ↦ decide (P F) := by
    funext F
    dsimp only [Function.comp_apply]
    split_ifs <;> rfl
  rw [hpred]
  have hnodup : (((Finset.univ : Finset V).powersetCard r).toList.filter
      fun F ↦ decide (P F)).Nodup :=
    (Finset.nodup_toList _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext F
  simp

/-- Full seed list assigning every bijection `F ≃ Fin r` to every `r`-element subset `F ⊆ V`. -/
noncomputable def allSeeds (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) (hr : 1 ≤ r) :
    List ((V → Fin r) × Finset V) :=
  (((Finset.univ : Finset V).powersetCard r).biUnion fun F ↦
    if hF : F.card = r then
      let eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
      (Finset.univ : Finset (Equiv.Perm (Fin r))).image fun σ : Equiv.Perm (Fin r) ↦
        (extendByConst (r := r) F (fun x ↦ σ (eF x)) ⟨0, by omega⟩, F)
    else ∅).toList

/-- Every seed in `allSeeds V r hr` is a candidate pair with `F.card = r`. -/
theorem mem_allSeeds_spec [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    {p : (V → Fin r) × Finset V} (hp : p ∈ allSeeds V r hr) :
    IsCandidatePair p.1 p.2 ∧ p.2.card = r := by
  rw [allSeeds, Finset.mem_toList, mem_biUnion] at hp
  obtain ⟨F, hF_mem, hp'⟩ := hp
  have hF : F.card = r := (mem_powersetCard.mp hF_mem).2
  simp only [hF, ↓reduceDIte, mem_image] at hp'
  obtain ⟨σ, -, rfl⟩ := hp'
  let eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
  refine ⟨isCandidatePair_iff.mpr fun i ↦ ?_, hF⟩
  refine ⟨(eF.symm (σ.symm i)).1, (eF.symm (σ.symm i)).2, ?_⟩
  dsimp only
  rw [extendByConst_of_mem (eF.symm (σ.symm i)).2]
  simp [eF]

/-- Upper bound on the number of seeds in `allSeeds V r hr` whose frozen subset satisfies `P`. -/
theorem length_filter_allSeeds_le [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    (P : Finset V → Prop) [DecidablePred P] :
    ((allSeeds V r hr).filter fun p ↦ decide (P p.2)).length ≤
      r.factorial * (((Finset.univ : Finset V).powersetCard r).filter P).card := by
  classical
  unfold allSeeds
  set S_all : Finset ((V → Fin r) × Finset V) :=
    ((Finset.univ : Finset V).powersetCard r).biUnion fun F ↦
      if hF : F.card = r then
        let eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
        (Finset.univ : Finset (Equiv.Perm (Fin r))).image fun σ : Equiv.Perm (Fin r) ↦
          (extendByConst (r := r) F (fun x ↦ σ (eF x)) ⟨0, by omega⟩, F)
      else ∅
  have hnodup : (S_all.toList.filter fun p ↦ decide (P p.2)).Nodup :=
    (Finset.nodup_toList _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hsub : (S_all.toList.filter fun p ↦ decide (P p.2)).toFinset ⊆
      (((Finset.univ : Finset V).powersetCard r).filter P).biUnion fun F ↦
        if hF : F.card = r then
          let eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
          (Finset.univ : Finset (Equiv.Perm (Fin r))).image fun σ : Equiv.Perm (Fin r) ↦
            (extendByConst (r := r) F (fun x ↦ σ (eF x)) ⟨0, by omega⟩, F)
        else ∅ := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hp
    obtain ⟨hpS, hP⟩ := hp
    rw [mem_biUnion] at hpS ⊢
    obtain ⟨F, hF_mem, hpF⟩ := hpS
    have hF_eq : p.2 = F := by
      split_ifs at hpF with hF
      · rw [mem_image] at hpF
        obtain ⟨σ, -, rfl⟩ := hpF
        rfl
      · simp at hpF
    exact ⟨F, mem_filter.mpr ⟨hF_mem, hF_eq ▸ hP⟩, hpF⟩
  calc (S_all.toList.filter fun p ↦ decide (P p.2)).toFinset.card
      ≤ ((((Finset.univ : Finset V).powersetCard r).filter P).biUnion fun F ↦
          if hF : F.card = r then
            let eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
            (Finset.univ : Finset (Equiv.Perm (Fin r))).image fun σ : Equiv.Perm (Fin r) ↦
              (extendByConst (r := r) F (fun x ↦ σ (eF x)) ⟨0, by omega⟩, F)
          else ∅).card := card_le_card hsub
    _ ≤ ∑ _F ∈ ((Finset.univ : Finset V).powersetCard r).filter P, r.factorial := by
        refine (card_biUnion_le).trans (Finset.sum_le_sum fun F _ ↦ ?_)
        split_ifs
        · exact card_image_le.trans (by simp [Fintype.card_perm])
        · exact Nat.zero_le _
    _ = (((Finset.univ : Finset V).powersetCard r).filter P).card * r.factorial := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = r.factorial * (((Finset.univ : Finset V).powersetCard r).filter P).card := Nat.mul_comm ..

end AlgorithmTwo

section RandomizedTimeAndIdentities

variable {r : ℕ} {V : Type*}

/-- Worst-case time of a single call to `RandLocalSearch` on `H`: at most `n - r + 1` loop checks,
each inspecting `nodeWork H = H.edges.card + 1` hyperedges. -/
def randLocalSearchMaxTime [Fintype V] (H : TauCeti.UniformHypergraph r V) : ℕ :=
  (Fintype.card V - r + 1) * nodeWork H

/-- Worst-case time of `RandNRC(H, α)` (`main.tex:295–308`): `⌈α · (r / 2)^n⌉` outer trials times
`C(n, r)` inner calls to `RandLocalSearch`. -/
noncomputable def randNRCMaxTime [Fintype V] (α : ℝ) (H : TauCeti.UniformHypergraph r V) : ℕ :=
  Nat.ceil (α * ((r : ℝ) / 2) ^ Fintype.card V) *
    ((Fintype.card V).choose r * randLocalSearchMaxTime H)

/-- Worst-case running time of `RandNRC(·, α)` over all `r`-uniform hypergraphs on `Fin n`. -/
noncomputable def randNRCWorstCaseTime (r : ℕ) (α : ℝ) (n : ℕ) : ℕ :=
  (Finset.univ : Finset (Finset (Finset (Fin n)))).sup fun E ↦
    if hE : ∀ e ∈ E, e.card = r then
      randNRCMaxTime α (⟨E, hE⟩ : TauCeti.UniformHypergraph r (Fin n))
    else 0

/-- Every `r`-uniform hypergraph on `Fin n` has time bounded by `randNRCWorstCaseTime r α n`. -/
theorem randNRCMaxTime_le_worstCase {n : ℕ} (α : ℝ) (H : TauCeti.UniformHypergraph r (Fin n)) :
    randNRCMaxTime α H ≤ randNRCWorstCaseTime r α n := by
  rcases H with ⟨E, hE⟩
  unfold randNRCWorstCaseTime
  have hsup := Finset.le_sup (f := fun E' ↦
    if hE' : ∀ e ∈ E', e.card = r then
      randNRCMaxTime α (⟨E', hE'⟩ : TauCeti.UniformHypergraph r (Fin n))
    else 0) (mem_univ E)
  split_ifs at hsup
  exact hsup

/-- **Theorem 2 (Worst-case running time, `main.tex:377–379`).** For every `r ≥ 2` and `α > 1`,
the worst-case running time of `RandNRC(H, α)` is `O*((r / 2)^n)`. -/
theorem isOStar_randNRCWorstCaseTime (hr : 2 ≤ r) {α : ℝ} (hα : 1 < α) :
    IsOStar (fun n ↦ (randNRCWorstCaseTime r α n : ℝ))
      (fun n ↦ ((r : ℝ) / 2) ^ n) := by
  rw [isOStar_iff]
  refine ⟨2 * r + 1, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(α + 1) * 4, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hr2 : (1 : ℝ) ≤ (r : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ ((r : ℝ) / 2) ^ n := one_le_pow₀ hr2
  have hpow_nonneg : 0 ≤ ((r : ℝ) / 2) ^ n := by positivity
  have hceil : (Nat.ceil (α * ((r : ℝ) / 2) ^ n) : ℝ) ≤ (α + 1) * ((r : ℝ) / 2) ^ n := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ α * ((r : ℝ) / 2) ^ n)
    linarith
  have hchoose : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
    exact_mod_cast Nat.choose_le_pow n r
  have hchoose1 : (n.choose r : ℝ) + 1 ≤ 2 * (n : ℝ) ^ r := by
    have hnr : (1 : ℝ) ≤ (n : ℝ) ^ r := one_le_pow₀ h1
    linarith
  have hn1 : ((n - r + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have hnat : n - r + 1 ≤ n + 1 := by omega
    have hcast : ((n - r + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hsup_le : randNRCWorstCaseTime r α n ≤
      Nat.ceil (α * ((r : ℝ) / 2) ^ n) * (n.choose r * ((n - r + 1) * (n.choose r + 1))) := by
    unfold randNRCWorstCaseTime
    refine Finset.sup_le fun E _ ↦ ?_
    split_ifs with hE
    · let H : TauCeti.UniformHypergraph r (Fin n) := ⟨E, hE⟩
      have hcard : H.edges.card ≤ n.choose r := by
        simpa [Fintype.card_fin] using H.card_edges_le
      unfold randNRCMaxTime randLocalSearchMaxTime
      rw [nodeWork_eq]
      simp only [Fintype.card_fin]
      gcongr
    · exact Nat.zero_le _
  have hreal_le : (randNRCWorstCaseTime r α n : ℝ) ≤
      (Nat.ceil (α * ((r : ℝ) / 2) ^ n) : ℝ) *
        ((n.choose r : ℝ) * (((n - r + 1 : ℕ) : ℝ) * ((n.choose r : ℝ) + 1))) := by
    exact_mod_cast hsup_le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) hpow_nonneg)]
  calc (randNRCWorstCaseTime r α n : ℝ)
      ≤ (Nat.ceil (α * ((r : ℝ) / 2) ^ n) : ℝ) *
          ((n.choose r : ℝ) * (((n - r + 1 : ℕ) : ℝ) * ((n.choose r : ℝ) + 1))) := hreal_le
    _ ≤ ((α + 1) * ((r : ℝ) / 2) ^ n) *
          ((n : ℝ) ^ r * ((2 * (n : ℝ)) * (2 * (n : ℝ) ^ r))) := by
        gcongr
    _ = ((α + 1) * 4) * ((n : ℝ) ^ (2 * r + 1) * ((r : ℝ) / 2) ^ n) := by
        have hpow : (n : ℝ) ^ (2 * r + 1) = (n : ℝ) ^ r * (n : ℝ) * (n : ℝ) ^ r := by
          rw [pow_succ, two_mul, pow_add]
          ring
        rw [hpow]
        ring

/-- **Theorem 2 (`r = 3` running-time specialization, `main.tex:378`):** `O*(1.5^n)`. -/
theorem isOStar_randNRCWorstCaseTime_three {α : ℝ} (hα : 1 < α) :
    IsOStar (fun n ↦ (randNRCWorstCaseTime 3 α n : ℝ)) (fun n ↦ (1.5 : ℝ) ^ n) := by
  have h := isOStar_randNRCWorstCaseTime (r := 3) (by omega) hα
  simpa only [show ((3 : ℕ) : ℝ) / 2 = (1.5 : ℝ) by norm_num] using h

/-- **Theorem 2 (`r = 4` running-time specialization, `main.tex:378`):** `O*(2^n)`. -/
theorem isOStar_randNRCWorstCaseTime_four {α : ℝ} (hα : 1 < α) :
    IsOStar (fun n ↦ (randNRCWorstCaseTime 4 α n : ℝ)) (fun n ↦ (2 : ℝ) ^ n) := by
  have h := isOStar_randNRCWorstCaseTime (r := 4) (by omega) hα
  simpa only [show ((4 : ℕ) : ℝ) / 2 = (2 : ℝ) by norm_num] using h

/-- Exact binomial identity from the proof of Lemma 4 (`main.tex:362–364`):
`∑ k=0^m C(m, k) (r - 1)^k r^(-m) (r - 1)^(-k) = (2 / r)^m`. -/
theorem sum_choose_mul_pow_inv_eq (hr : 2 ≤ r) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ((r : ℝ) - 1) ^ k * (((r : ℝ) ^ m)⁻¹) * (((r : ℝ) - 1)⁻¹) ^ k =
      (2 / (r : ℝ)) ^ m := by
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ((r : ℝ) - 1) ^ k * (((r : ℝ) ^ m)⁻¹) * (((r : ℝ) - 1)⁻¹) ^ k =
        (((r : ℝ) ^ m)⁻¹) * (m.choose k : ℝ) := by
    intro k _
    have hcancel : ((r : ℝ) - 1) ^ k * (((r : ℝ) - 1)⁻¹) ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hr1, one_pow]
    calc (m.choose k : ℝ) * ((r : ℝ) - 1) ^ k * (((r : ℝ) ^ m)⁻¹) * (((r : ℝ) - 1)⁻¹) ^ k
        = (((r : ℝ) ^ m)⁻¹) * (m.choose k : ℝ) * (((r : ℝ) - 1) ^ k * (((r : ℝ) - 1)⁻¹) ^ k) := by
          ring
      _ = (((r : ℝ) ^ m)⁻¹) * (m.choose k : ℝ) := by rw [hcancel, mul_one]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ)) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [hsum, div_pow, div_eq_inv_mul]

/-- Monotonicity step from `main.tex:365`: for `2 ≤ r` and `m ≤ n`, `(2 / r)^n ≤ (2 / r)^m`. -/
theorem two_div_r_pow_ge (hr : 2 ≤ r) {m n : ℕ} (hmn : m ≤ n) :
    (2 / (r : ℝ)) ^ n ≤ (2 / (r : ℝ)) ^ m := by
  have h0 : 0 ≤ 2 / (r : ℝ) := by positivity
  have h1 : 2 / (r : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (r : ℝ))]
    exact_mod_cast hr
  exact pow_le_pow_of_le_one h0 h1 hmn

/-- Standard repetition-amplification inequality cited in Theorem 2 (`main.tex:382`,
Schöning–Torán 2013): if `p ≤ 1`, `(2 / r)^n ≤ p`, and `α * (r / 2)^n ≤ T`, then
`1 - exp (-α) ≤ 1 - (1 - p)^T`. -/
theorem prob_amplification_ge_one_sub_exp (hr : 2 ≤ r) (n T : ℕ) {p α : ℝ}
    (hp1 : p ≤ 1) (hp : (2 / (r : ℝ)) ^ n ≤ p)
    (hT : α * ((r : ℝ) / 2) ^ n ≤ (T : ℝ)) :
    1 - Real.exp (-α) ≤ 1 - (1 - p) ^ T := by
  have h1p_le_exp : 1 - p ≤ Real.exp (-p) := by
    linarith [Real.add_one_le_exp (-p)]
  have hpow : (1 - p) ^ T ≤ Real.exp (-(T : ℝ) * p) := by
    calc (1 - p) ^ T
        ≤ (Real.exp (-p)) ^ T := pow_le_pow_left₀ (by linarith) h1p_le_exp T
      _ = Real.exp ((T : ℝ) * (-p)) := (Real.exp_nat_mul (-p) T).symm
      _ = Real.exp (-(T : ℝ) * p) := by ring_nf
  have hprod : α ≤ (T : ℝ) * p := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hinv : ((r : ℝ) / 2) ^ n * (2 / (r : ℝ)) ^ n = 1 := by
      rw [← mul_pow]
      have : ((r : ℝ) / 2) * (2 / (r : ℝ)) = 1 := by field_simp
      rw [this, one_pow]
    have h1 : (α * ((r : ℝ) / 2) ^ n) * (2 / (r : ℝ)) ^ n ≤ (T : ℝ) * (2 / (r : ℝ)) ^ n :=
      mul_le_mul_of_nonneg_right hT (by positivity)
    have h2 : (T : ℝ) * (2 / (r : ℝ)) ^ n ≤ (T : ℝ) * p :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg T)
    calc α = (α * ((r : ℝ) / 2) ^ n) * (2 / (r : ℝ)) ^ n := by rw [mul_assoc, hinv, mul_one]
      _ ≤ (T : ℝ) * p := h1.trans h2
  have hexp : Real.exp (-(T : ℝ) * p) ≤ Real.exp (-α) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

end RandomizedTimeAndIdentities

end Papers.arxiv_2104_02103
