module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milena Mihail, Thorben Tröbst, "Online
   Matching with High Probability", arXiv:2112.07228, https://arxiv.org/abs/2112.07228. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Online.BipartiteMatching.Basic
public import CslibFrontier.Algorithms.Online.BipartiteMatching.Ranking
public import Papers.arxiv_2112_07228.McDiarmid
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Online Bipartite Matching with High Probability

This module formalizes Section 2 (`sec:online_bipartite_matching`) and Theorem 1
(`thm:obm_concentration`) of Milena Mihail and Thorben Tröbst,
*Online Matching with High Probability* (`arXiv:2112.07228`), building directly on the upstream
`RANKING` formalization (`Cslib.Algorithms.Online.BipartiteMatching.rankingAlg` and
`ranking_competitive_ratio`) and `Papers.arxiv_2112_07228.mcdiarmid_lower_tail`.

## Main definitions

* `Papers.arxiv_2112_07228.rankKey`: injective priority key induced by continuous ranks
  `x : S → unitInterval` with deterministic tie-breaking `ord : S ≃ Fin (Fintype.card S)`.
* `Papers.arxiv_2112_07228.obmRankingDet` and `Papers.arxiv_2112_07228.obmRankingSize`:
  Algorithm 2 (`alg:ranking_2`) and the resulting matching cardinality as a function of
  `x ∈ [0, 1]^S`.

## Main results

* `Papers.arxiv_2112_07228.obm_ranking_minus_j` (Lemma `lem:ranking_minus_j`, `main.tex:181–206`):
  deleting an offline seller `j` satisfies `|M_{-j}| ≤ |M| ≤ |M_{-j}| + 1`.
* `Papers.arxiv_2112_07228.obm_bounded_diffs` (Lemma `lem:bounded_diffs`, `main.tex:166–170`):
  updating a single seller's rank changes `|M|` by at most `1`.
* `Papers.arxiv_2112_07228.obm_concentration` and
  `Papers.arxiv_2112_07228.obm_concentration_perm`
  (Theorem `thm:obm_concentration`, `main.tex:88–95`): if an online bipartite matching instance
  admits a matching of size `n`, then for every `α > 0`,
  `P[|M| < (1 - 1/e - α) * n] < exp (-2 * α^2 * n)`.
-/

public section

namespace Papers.arxiv_2112_07228

open MeasureTheory Finset
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Online.BipartiteMatching

/-! ### Continuous-rank `RANKING` (Algorithm 2) -/

section RankOrder

variable {S : Type*} [Fintype S]

/-- Strict lexicographic rank preference on `S`: `u` precedes `v` if `x u < x v`, or
`x u = x v` and `ord u < ord v`. -/
def rankLt (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S)) (u v : S) : Prop :=
  (x u : ℝ) < (x v : ℝ) ∨ ((x u : ℝ) = (x v : ℝ) ∧ ord u < ord v)

theorem rankLt_iff (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S)) (u v : S) :
    rankLt x ord u v ↔ (x u : ℝ) < (x v : ℝ) ∨ ((x u : ℝ) = (x v : ℝ) ∧ ord u < ord v) := by
  rfl

private theorem rankLt_irrefl (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S)) (u : S) :
    ¬ rankLt x ord u u := by
  simp [rankLt]

private theorem rankLt_trans (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S))
    {u v w : S} (h₁ : rankLt x ord u v) (h₂ : rankLt x ord v w) :
    rankLt x ord u w := by
  rcases h₁ with h1 | ⟨heq1, ho1⟩ <;> rcases h₂ with h2 | ⟨heq2, ho2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1.symm ▸ h2)
  · exact Or.inr ⟨heq1.trans heq2, ho1.trans ho2⟩

private theorem rankLt_trichotomous (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S))
    (u v : S) : rankLt x ord u v ∨ u = v ∨ rankLt x ord v u := by
  rcases lt_trichotomy (x u : ℝ) (x v : ℝ) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy (ord u) (ord v) with ho | hoeq | hogt
    · exact Or.inl (Or.inr ⟨heq, ho⟩)
    · exact Or.inr (Or.inl (ord.injective hoeq))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hogt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Injective `ℕ`-valued priority key representing the strict total order `rankLt x ord`. -/
noncomputable def rankKey (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S)) (u : S) : ℕ :=
  let : DecidablePred (fun v : S => rankLt x ord v u) := Classical.decPred _
  (Finset.univ.filter fun v : S => rankLt x ord v u).card

theorem rankKey_lt_of_rankLt (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S))
    {u w : S} (h : rankLt x ord u w) :
    rankKey x ord u < rankKey x ord w := by
  classical
  simp only [rankKey]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩,
      fun hu => rankLt_irrefl x ord u (Finset.mem_filter.mp hu).2⟩
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      rankLt_trans x ord (Finset.mem_filter.mp hv).2 h⟩

theorem rankKey_injective (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S)) :
    Function.Injective (rankKey x ord) := by
  intro u v h
  rcases rankLt_trichotomous x ord u v with hlt | rfl | hgt
  · exact absurd h (rankKey_lt_of_rankLt x ord hlt).ne
  · rfl
  · exact absurd h.symm (rankKey_lt_of_rankLt x ord hgt).ne

theorem rankKey_le_iff (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S)) (u v : S) :
    rankKey x ord u ≤ rankKey x ord v ↔ u = v ∨ rankLt x ord u v := by
  constructor
  · intro h
    rcases rankLt_trichotomous x ord u v with hlt | rfl | hgt
    · exact Or.inr hlt
    · exact Or.inl rfl
    · exact absurd (rankKey_lt_of_rankLt x ord hgt) (not_lt.mpr h)
  · rintro (rfl | hlt)
    · exact le_rfl
    · exact (rankKey_lt_of_rankLt x ord hlt).le

/-- Deterministic `RANKING` (Algorithm 2, `alg:ranking_2`) on fixed continuous ranks
`x : S → unitInterval` with tie-breaking `ord`. -/
noncomputable def obmRankingDet [DecidableEq S]
    (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S)) : DetAlg S :=
  rankingByKey (rankKey x ord) (rankKey_injective x ord)

/-- The matching cardinality produced by Algorithm 2 (`alg:ranking_2`) on `arrivals` at `x`. -/
noncomputable def obmRankingSize [DecidableEq S]
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (x : S → unitInterval) : ℝ :=
  (((obmRankingDet x ord).runMatching arrivals).card : ℝ)

theorem obmRankingSize_le_length [DecidableEq S]
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (x : S → unitInterval) :
    obmRankingSize arrivals ord x ≤ arrivals.length := by
  have hcard : ((obmRankingDet x ord).runMatching arrivals).card ≤ arrivals.length := by
    rw [DetAlg.card_runMatching_eq_countP]
    exact List.countP_le_length.trans (by simp)
  unfold obmRankingSize
  exact_mod_cast hcard

theorem measurable_obmRankingSize [DecidableEq S]
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S)) :
    Measurable (obmRankingSize arrivals ord) := by
  refine measurable_of_score_order (fun _ t => (t : ℝ)) (fun _ => measurable_subtype_coe) _ ?_
  intro x y hxy
  have hle : ∀ a b : S, (x a : ℝ) ≤ (x b : ℝ) ↔ (y a : ℝ) ≤ (y b : ℝ) := by
    intro a b
    have h := congrFun hxy (a, b)
    simpa [scoreCmpMatrix_apply] using h
  have hlt : ∀ a b : S, (x a : ℝ) < (x b : ℝ) ↔ (y a : ℝ) < (y b : ℝ) := fun a b => by
    rw [lt_iff_not_ge, lt_iff_not_ge, hle b a]
  have heq : ∀ a b : S, (x a : ℝ) = (x b : ℝ) ↔ (y a : ℝ) = (y b : ℝ) := fun a b => by
    rw [le_antisymm_iff, le_antisymm_iff, hle a b, hle b a]
  have hord : ∀ N ∈ arrivals, ∀ a ∈ N, ∀ b ∈ N,
      rankKey x ord a ≤ rankKey x ord b ↔ rankKey y ord a ≤ rankKey y ord b := by
    intro _ _ a _ b _
    rw [rankKey_le_iff, rankKey_le_iff, rankLt, rankLt, hlt a b, heq a b]
  have hchoices := rankingByKey_congr_order (rankKey_injective x ord) (rankKey_injective y ord)
    arrivals hord
  simp only [obmRankingSize, obmRankingDet, DetAlg.card_runMatching_eq_countP, hchoices]

theorem obmRankingSize_eq_rankingDet_on_orderSimplex [DecidableEq S]
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (π : S ≃ Fin (Fintype.card S)) {x : S → unitInterval} (hx : x ∈ orderSimplex π) :
    obmRankingSize arrivals ord x = (((rankingDet π).runMatching arrivals).card : ℝ) := by
  have hx' := mem_orderSimplex_iff.mp hx
  have hord : ∀ N ∈ arrivals, ∀ a ∈ N, ∀ b ∈ N,
      rankKey x ord a ≤ rankKey x ord b ↔ (π a : ℕ) ≤ (π b : ℕ) := by
    intro _ _ a _ b _
    rw [rankKey_le_iff]
    constructor
    · rintro (rfl | hlt)
      · exact le_rfl
      · by_contra hgt
        push Not at hgt
        have hba : x b < x a := hx' b a (Fin.lt_def.mpr hgt)
        rcases hlt with h1 | ⟨heq, _⟩
        · exact lt_asymm h1 hba
        · exact hba.ne (Subtype.ext heq.symm)
    · intro hle
      by_cases hab : a = b
      · exact Or.inl hab
      · have hlt : π a < π b :=
          lt_of_le_of_ne (Fin.le_def.mpr hle) (fun h => hab (π.injective h))
        exact Or.inr (Or.inl (hx' a b hlt))
  have hchoices := rankingByKey_congr_order (rankKey_injective x ord)
    (Fin.val_injective.comp π.injective) arrivals hord
  simp only [obmRankingSize, obmRankingDet, rankingDet, DetAlg.card_runMatching_eq_countP]
  exact congrArg (fun l => (l.countP Option.isSome : ℝ)) hchoices

theorem integral_obmRankingSize_eq_expectedMatchingSize [DecidableEq S]
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S)) :
    ∫ x, obmRankingSize arrivals ord x ∂uniformCube S =
      RandAlg.expectedMatchingSize (rankingAlg S) arrivals := by
  rw [integral_eq_avg_of_orderSimplex (obmRankingSize arrivals ord)
    (fun π => (((rankingDet π).runMatching arrivals).card : ℝ))
    (fun π x hx => obmRankingSize_eq_rankingDet_on_orderSimplex arrivals ord π hx)]
  rw [expectedMatchingSize_rankingAlg]

end RankOrder

/-! ### Lemma `lem:ranking_minus_j` and Lemma `lem:bounded_diffs` -/

section StructuralBounds

variable {S : Type*} [DecidableEq S]

/-- Three-state invariant comparing the matched offline sets of `rankingByKey` on `G` (`T`) and
on `G_{-j}` (`T'`). -/
private inductive OBMStepRel (j : S) : Finset S → Finset S → Prop
  | same (T : Finset S) (hj : j ∉ T) : OBMStepRel j T T
  | justJ (T' : Finset S) (hj : j ∉ T') : OBMStepRel j (insert j T') T'
  | shifted (T₀ : Finset S) (w : S) (hj : j ∉ T₀) (hw : w ∉ T₀) (hne : w ≠ j) :
      OBMStepRel j (insert j T₀) (insert w T₀)

private theorem obmStepRel_step {key : S → ℕ} (hkey : Function.Injective key)
    {j : S} {T T' : Finset S} (hrel : OBMStepRel j T T') (N : Finset S) :
    OBMStepRel j
      (updateMatched T (minByKey key hkey (N \ T)))
      (updateMatched T' (minByKey key hkey (N.erase j \ T'))) := by
  cases hrel with
  | same T hj =>
    have hU' : N.erase j \ T = (N \ T).erase j := Finset.ext fun _ => by
      simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    cases hc : minByKey key hkey (N \ T) with
    | none =>
      have hU : N \ T = ∅ := (minByKey_eq_none_iff key hkey _).mp hc
      have hc' : minByKey key hkey (N.erase j \ T) = none := by
        rw [hU', hU, Finset.erase_empty, minByKey_empty]
      rw [hc']
      exact OBMStepRel.same T hj
    | some a =>
      obtain ⟨haU, hamin⟩ := (minByKey_eq_some_iff key hkey (N \ T) a).mp hc
      by_cases haj : a = j
      · subst haj
        cases hc' : minByKey key hkey (N.erase a \ T) with
        | none => exact OBMStepRel.justJ T hj
        | some w =>
          obtain ⟨hwU', _⟩ := (minByKey_eq_some_iff key hkey (N.erase a \ T) w).mp hc'
          rw [hU', Finset.mem_erase, Finset.mem_sdiff] at hwU'
          exact OBMStepRel.shifted T w hj hwU'.2.2 hwU'.1
      · have hc' : minByKey key hkey (N.erase j \ T) = some a :=
          (minByKey_eq_some_iff key hkey (N.erase j \ T) a).mpr <| by
            rw [hU']
            exact ⟨Finset.mem_erase.mpr ⟨haj, haU⟩,
              fun x hx => hamin x (Finset.mem_of_mem_erase hx)⟩
        rw [hc']
        exact OBMStepRel.same (insert a T) (by simp [Ne.symm haj, hj])
  | justJ T' hj =>
    have hU : N \ insert j T' = N.erase j \ T' := Finset.ext fun _ => by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    rw [hU]
    cases hc : minByKey key hkey (N.erase j \ T') with
    | none => exact OBMStepRel.justJ T' hj
    | some a =>
      obtain ⟨haU, _⟩ := (minByKey_eq_some_iff key hkey (N.erase j \ T') a).mp hc
      have haj : a ≠ j := (Finset.mem_erase.mp (Finset.mem_sdiff.mp haU).1).1
      rw [updateMatched, updateMatched, Finset.insert_comm a j T']
      exact OBMStepRel.justJ (insert a T') (by simp [Ne.symm haj, hj])
  | shifted T₀ w hj hw hne =>
    have hU' : N.erase j \ insert w T₀ = (N \ insert j T₀).erase w := Finset.ext fun _ => by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    cases hc : minByKey key hkey (N \ insert j T₀) with
    | none =>
      have hU : N \ insert j T₀ = ∅ := (minByKey_eq_none_iff key hkey _).mp hc
      have hc' : minByKey key hkey (N.erase j \ insert w T₀) = none := by
        rw [hU', hU, Finset.erase_empty, minByKey_empty]
      rw [hc']
      exact OBMStepRel.shifted T₀ w hj hw hne
    | some a =>
      obtain ⟨haU, hamin⟩ := (minByKey_eq_some_iff key hkey (N \ insert j T₀) a).mp hc
      have ha_props : a ∈ N ∧ a ≠ j ∧ a ∉ T₀ := by
        simpa [Finset.mem_sdiff, Finset.mem_insert] using haU
      by_cases haw : a = w
      · subst haw
        cases hc' : minByKey key hkey (N.erase j \ insert a T₀) with
        | none =>
          rw [updateMatched, updateMatched, Finset.insert_comm a j T₀]
          exact OBMStepRel.justJ (insert a T₀) (by simp [Ne.symm ha_props.2.1, hj])
        | some w' =>
          obtain ⟨hw'U', _⟩ :=
            (minByKey_eq_some_iff key hkey (N.erase j \ insert a T₀) w').mp hc'
          rw [hU', Finset.mem_erase] at hw'U'
          have hw'_props : w' ∈ N ∧ w' ≠ j ∧ w' ∉ T₀ := by
            simpa [Finset.mem_sdiff, Finset.mem_insert] using hw'U'.2
          rw [updateMatched, updateMatched, Finset.insert_comm a j T₀]
          exact OBMStepRel.shifted (insert a T₀) w' (by simp [Ne.symm ha_props.2.1, hj])
            (by simp [hw'U'.1, hw'_props.2.2]) hw'_props.2.1
      · have hc' : minByKey key hkey (N.erase j \ insert w T₀) = some a :=
          (minByKey_eq_some_iff key hkey (N.erase j \ insert w T₀) a).mpr <| by
            rw [hU']
            exact ⟨Finset.mem_erase.mpr ⟨haw, haU⟩,
              fun x hx => hamin x (Finset.mem_of_mem_erase hx)⟩
        rw [hc', updateMatched, updateMatched, Finset.insert_comm a j T₀,
          Finset.insert_comm a w T₀]
        exact OBMStepRel.shifted (insert a T₀) w (by simp [Ne.symm ha_props.2.1, hj])
          (by simp [Ne.symm haw, hw]) hne

private theorem obmStepRel_matchedLeftFrom {key : S → ℕ} (hkey : Function.Injective key)
    (j : S) (hist hist' : List (Finset S)) (T T' : Finset S) (rest : List (Finset S))
    (hrel : OBMStepRel j T T') :
    OBMStepRel j
      ((rankingByKey key hkey).matchedLeftFrom hist T rest)
      ((rankingByKey key hkey).matchedLeftFrom hist' T' (deleteOffline j rest)) := by
  induction rest generalizing hist hist' T T' with
  | nil => exact hrel
  | cons N rest ih =>
    simp only [deleteOffline, List.map_cons, DetAlg.matchedLeftFrom, onlineStep_rankingByKey]
    exact ih _ _ _ _ (obmStepRel_step hkey hrel N)

/-- **Lemma `lem:ranking_minus_j` (`main.tex:181–206`):**
removing seller `j ∈ S` from `G` yields a matching `M_{-j}` satisfying
`|M_{-j}| ≤ |M| ≤ |M_{-j}| + 1` for every fixed priority order. -/
theorem obm_ranking_minus_j {key : S → ℕ} (hkey : Function.Injective key)
    (j : S) (arrivals : List (Finset S)) :
    ((rankingByKey key hkey).runMatching (deleteOffline j arrivals)).card ≤
      ((rankingByKey key hkey).runMatching arrivals).card ∧
    ((rankingByKey key hkey).runMatching arrivals).card ≤
      ((rankingByKey key hkey).runMatching (deleteOffline j arrivals)).card + 1 := by
  rw [DetAlg.card_runMatching_eq_card_matchedLeft, DetAlg.card_runMatching_eq_card_matchedLeft]
  have hrel := obmStepRel_matchedLeftFrom hkey j [] [] ∅ ∅ arrivals (OBMStepRel.same ∅ (by simp))
  change OBMStepRel j ((rankingByKey key hkey).matchedLeft arrivals)
    ((rankingByKey key hkey).matchedLeft (deleteOffline j arrivals)) at hrel
  generalize ((rankingByKey key hkey).matchedLeft arrivals) = A at hrel ⊢
  generalize ((rankingByKey key hkey).matchedLeft (deleteOffline j arrivals)) = B at hrel ⊢
  cases hrel with
  | same T _ => exact ⟨le_rfl, Nat.le_succ _⟩
  | justJ T' hj =>
    rw [Finset.card_insert_of_notMem hj]
    exact ⟨Nat.le_succ _, le_rfl⟩
  | shifted T₀ w hj hw _ =>
    rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hw]
    exact ⟨le_rfl, Nat.le_succ _⟩

/-- **Lemma `lem:bounded_diffs` (`main.tex:166–170`, proof `main.tex:210–222`):**
changing a single seller's continuous rank `x_{j⋆}` to `θ ∈ [0, 1]` changes the matching size
produced by Algorithm 2 (`alg:ranking_2`) by at most `1`. -/
theorem obm_bounded_diffs [Fintype S] (arrivals : List (Finset S))
    (ord : S ≃ Fin (Fintype.card S)) (x : S → unitInterval) (jStar : S) (θ : unitInterval) :
    |obmRankingSize arrivals ord x -
      obmRankingSize arrivals ord (Function.update x jStar θ)| ≤ 1 := by
  let x' := Function.update x jStar θ
  have hminus_eq :
      ((rankingByKey (rankKey x ord) (rankKey_injective x ord)).runMatching
          (deleteOffline jStar arrivals)).card =
        ((rankingByKey (rankKey x' ord) (rankKey_injective x' ord)).runMatching
          (deleteOffline jStar arrivals)).card := by
    rw [DetAlg.card_runMatching_eq_countP, DetAlg.card_runMatching_eq_countP]
    congr 1
    refine rankingByKey_congr_order _ _ (deleteOffline jStar arrivals) ?_
    intro N hN a ha b hb
    obtain ⟨N₀, _, rfl⟩ := List.mem_map.mp hN
    have haj : a ≠ jStar := (Finset.mem_erase.mp ha).1
    have hbj : b ≠ jStar := (Finset.mem_erase.mp hb).1
    rw [rankKey_le_iff, rankKey_le_iff]
    simp [rankLt, x', Function.update_of_ne haj, Function.update_of_ne hbj]
  have h1 := obm_ranking_minus_j (rankKey_injective x ord) jStar arrivals
  have h2 := obm_ranking_minus_j (rankKey_injective x' ord) jStar arrivals
  rw [← hminus_eq] at h2
  have h1_lo : (((rankingByKey (rankKey x ord) (rankKey_injective x ord)).runMatching
      (deleteOffline jStar arrivals)).card : ℝ) ≤ obmRankingSize arrivals ord x := by
    simp only [obmRankingSize, obmRankingDet]
    exact_mod_cast h1.1
  have h1_hi : obmRankingSize arrivals ord x ≤
      (((rankingByKey (rankKey x ord) (rankKey_injective x ord)).runMatching
        (deleteOffline jStar arrivals)).card : ℝ) + 1 := by
    simp only [obmRankingSize, obmRankingDet]
    exact_mod_cast h1.2
  have h2_lo : (((rankingByKey (rankKey x ord) (rankKey_injective x ord)).runMatching
      (deleteOffline jStar arrivals)).card : ℝ) ≤ obmRankingSize arrivals ord x' := by
    simp only [obmRankingSize, obmRankingDet]
    exact_mod_cast h2.1
  have h2_hi : obmRankingSize arrivals ord x' ≤
      (((rankingByKey (rankKey x ord) (rankKey_injective x ord)).runMatching
        (deleteOffline jStar arrivals)).card : ℝ) + 1 := by
    simp only [obmRankingSize, obmRankingDet]
    exact_mod_cast h2.2
  rw [abs_le]
  constructor <;> linarith

/-- Iterated seller deletion monotonicity: restricting every buyer's neighborhood to a subset
`T ⊆ S` never increases the matching size of `rankingByKey`. -/
private theorem obm_ranking_subset_le [Finite S] {key : S → ℕ} (hkey : Function.Injective key)
    (T : Finset S) (arrivals : List (Finset S)) :
    ((rankingByKey key hkey).runMatching (arrivals.map (· ∩ T))).card ≤
      ((rankingByKey key hkey).runMatching arrivals).card := by
  have : Fintype S := Fintype.ofFinite S
  suffices ∀ (D : Finset S) (arr : List (Finset S)),
      ((rankingByKey key hkey).runMatching (arr.map (· \ D))).card ≤
        ((rankingByKey key hkey).runMatching arr).card by
    have hmap : arrivals.map (· ∩ T) = arrivals.map (· \ (Finset.univ \ T)) := by
      refine List.map_congr_left fun N _ => ?_
      ext u
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    rw [hmap]
    exact this (Finset.univ \ T) arrivals
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro arr
    have hmap : arr.map (· \ (∅ : Finset S)) = arr := by simp
    rw [hmap]
  | insert u s hu ih =>
    intro arr
    have hmap : arr.map (· \ insert u s) = deleteOffline u (arr.map (· \ s)) := by
      simp only [deleteOffline, List.map_map]
      refine List.map_congr_left fun N _ => ?_
      ext v
      simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [hmap]
    exact (obm_ranking_minus_j hkey u (arr.map (· \ s))).1.trans (ih arr)

end StructuralBounds

/-! ### Theorem `thm:obm_concentration` (`main.tex:88–95`) -/

section Concentration

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Special case of Theorem `thm:obm_concentration` when `|S| = n` (`main.tex:172–179`). -/
private theorem obm_concentration_of_card_eq (arrivals : List (Finset S))
    (ord : S ≃ Fin (Fintype.card S))
    {M : Finset (S × Fin arrivals.length)} (hM : IsMatching (graphOfArrivals arrivals) M)
    (hcard : Fintype.card S = M.card) {α : ℝ} (hα : 0 < α) :
    (uniformCube S).real
        {x | obmRankingSize arrivals ord x < (1 - Real.exp (-1) - α) * (M.card : ℝ)} <
      Real.exp (-2 * α ^ 2 * (M.card : ℝ)) := by
  by_cases hM0 : M.card = 0
  · have hempty :
        {x : S → unitInterval |
          obmRankingSize arrivals ord x < (1 - Real.exp (-1) - α) * (M.card : ℝ)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hM0, Nat.cast_zero,
        mul_zero]
      exact Nat.cast_nonneg _
    rw [hempty, measureReal_empty]
    exact Real.exp_pos _
  · have hMpos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    have hE : (1 - Real.exp (-1)) * (M.card : ℝ) ≤
        ∫ y, obmRankingSize arrivals ord y ∂uniformCube S := by
      rw [integral_obmRankingSize_eq_expectedMatchingSize]
      exact ranking_competitive_ratio arrivals hM
    have hsub :
        {x : S → unitInterval |
          obmRankingSize arrivals ord x < (1 - Real.exp (-1) - α) * (M.card : ℝ)} ⊆
        {x : S → unitInterval |
          obmRankingSize arrivals ord x <
            (∫ y, obmRankingSize arrivals ord y ∂uniformCube S) - α * (M.card : ℝ)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      linarith
    have hmono :
        (uniformCube S).real
          {x | obmRankingSize arrivals ord x < (1 - Real.exp (-1) - α) * (M.card : ℝ)} ≤
        (uniformCube S).real
          {x | obmRankingSize arrivals ord x <
            (∫ y, obmRankingSize arrivals ord y ∂uniformCube S) - α * (M.card : ℝ)} :=
      measureReal_mono hsub
    have hc_sum : (∑ _i : S, (1 : ℝ) ^ 2) = (M.card : ℝ) := by
      simp [hcard]
    have hmc := mcdiarmid_lower_tail (obmRankingSize arrivals ord)
      (measurable_obmRankingSize arrivals ord) (fun _ : S => (1 : ℝ)) (fun _ => by norm_num)
      (by rw [hc_sum]; exact hMpos)
      (fun x j θ => by
        rw [abs_sub_comm]
        exact obm_bounded_diffs arrivals ord x j θ)
      (mul_pos hα hMpos)
    have hexp : -2 * (α * (M.card : ℝ)) ^ 2 / (∑ _i : S, (1 : ℝ) ^ 2) =
        -2 * α ^ 2 * (M.card : ℝ) := by
      rw [hc_sum]
      field_simp [hMpos.ne']
    rw [hexp] at hmc
    exact hmono.trans_lt hmc

omit [Fintype S] in
/-- Restrict an arrival sequence on `S` to a subset `T : Finset S`, yielding an arrival sequence
on the subtype `T`. -/
private def restrictArrivalsToSubtype (T : Finset S) (arrivals : List (Finset S)) :
    List (Finset T) :=
  arrivals.map fun N => Finset.univ.filter fun u : T => u.1 ∈ N

omit [Fintype S] in
/-- Running `rankingByKey` on `arrivals.map (· ∩ T)` matches the same number of edges as running
the induced key on `restrictArrivalsToSubtype T arrivals`. -/
private theorem card_runMatching_inter_eq_subtype (T : Finset S)
    {key : S → ℕ} (hkey : Function.Injective key) (arrivals : List (Finset S)) :
    ((rankingByKey key hkey).runMatching (arrivals.map (· ∩ T))).card =
      ((rankingByKey (fun u : T => key u.1) (hkey.comp Subtype.val_injective)).runMatching
        (restrictArrivalsToSubtype T arrivals)).card := by
  let keyT : T → ℕ := fun u => key u.1
  have hkeyT : Function.Injective keyT := hkey.comp Subtype.val_injective
  have hstep : ∀ (hist₁ : List (Finset S)) (hist₂ : List (Finset T))
      (M₁ : Finset S) (M₂ : Finset T) (rest : List (Finset S)),
      M₁ = M₂.map ⟨Subtype.val, Subtype.val_injective⟩ →
      ((rankingByKey key hkey).runChoicesFrom hist₁ M₁ (rest.map (· ∩ T))).map
          (Option.map id) =
        ((rankingByKey keyT hkeyT).runChoicesFrom hist₂ M₂
          (restrictArrivalsToSubtype T rest)).map (Option.map Subtype.val) := by
    intro hist₁ hist₂ M₁ M₂ rest
    induction rest generalizing hist₁ hist₂ M₁ M₂ with
    | nil => intro _; rfl
    | cons N rest ih =>
      intro hM
      simp only [List.map_cons, restrictArrivalsToSubtype, DetAlg.runChoicesFrom,
        onlineStep_rankingByKey]
      have hmin : minByKey key hkey ((N ∩ T) \ M₁) =
          (minByKey keyT hkeyT ((Finset.univ.filter fun u : T => u.1 ∈ N) \ M₂)).map
            Subtype.val := by
        cases h₂ : minByKey keyT hkeyT ((Finset.univ.filter fun u : T => u.1 ∈ N) \ M₂) with
        | none =>
          have hempty := (minByKey_eq_none_iff keyT hkeyT _).mp h₂
          have h1empty : (N ∩ T) \ M₁ = ∅ := by
            ext u
            simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro ⟨huN, huT⟩ huM₁
            have hmem : (⟨u, huT⟩ : T) ∈ (Finset.univ.filter fun v : T => v.1 ∈ N) \ M₂ := by
              rw [Finset.mem_sdiff, Finset.mem_filter]
              refine ⟨⟨Finset.mem_univ _, huN⟩, fun h => huM₁ ?_⟩
              rw [hM]
              exact Finset.mem_map.mpr ⟨⟨u, huT⟩, h, rfl⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty _ hmem
          rw [h1empty, minByKey_empty]
          rfl
        | some u =>
          obtain ⟨hu, humin⟩ := (minByKey_eq_some_iff keyT hkeyT _ u).mp h₂
          rw [Finset.mem_sdiff, Finset.mem_filter] at hu
          simp only [Option.map_some]
          rw [minByKey_eq_some_iff]
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hu.1.2, u.2⟩, fun h => ?_⟩, ?_⟩
          · rw [hM, Finset.mem_map] at h
            obtain ⟨v, hv, hvu⟩ := h
            have : v = u := Subtype.ext hvu
            exact hu.2 (this ▸ hv)
          · intro w hw
            rw [Finset.mem_sdiff, Finset.mem_inter] at hw
            have hw2 : (⟨w, hw.1.2⟩ : T) ∈ (Finset.univ.filter fun v : T => v.1 ∈ N) \ M₂ := by
              rw [Finset.mem_sdiff, Finset.mem_filter]
              refine ⟨⟨Finset.mem_univ _, hw.1.1⟩, fun h => hw.2 ?_⟩
              rw [hM]
              exact Finset.mem_map.mpr ⟨⟨w, hw.1.2⟩, h, rfl⟩
            exact humin ⟨w, hw.1.2⟩ hw2
      rw [hmin]
      have hupd : updateMatched M₁
          ((minByKey keyT hkeyT ((Finset.univ.filter fun u : T => u.1 ∈ N) \ M₂)).map
            Subtype.val) =
          (updateMatched M₂
            (minByKey keyT hkeyT ((Finset.univ.filter fun u : T => u.1 ∈ N) \ M₂))).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
        cases minByKey keyT hkeyT ((Finset.univ.filter fun u : T => u.1 ∈ N) \ M₂) with
        | none => simpa [updateMatched] using hM
        | some u =>
          simp only [Option.map_some, updateMatched, Finset.map_insert, Function.Embedding.coeFn_mk]
          rw [hM]
      congr 1
      · simp
      · exact ih _ _ _ _ hupd
  have hch := hstep [] [] ∅ ∅ arrivals (by simp)
  simp only [Option.map_id, List.map_id] at hch
  rw [DetAlg.card_runMatching_eq_countP, DetAlg.card_runMatching_eq_countP]
  change ((rankingByKey key hkey).runChoices (arrivals.map (· ∩ T))).countP Option.isSome = _
  rw [DetAlg.runChoices, hch, List.countP_map]
  congr 1
  funext o
  cases o <;> rfl

/-- **Theorem `thm:obm_concentration` (`main.tex:88–95`, continuous `[0, 1]^S` / Algorithm 2):**
if an online bipartite matching instance `(S, arrivals)` admits a matching `M*` of size `n`, then
for any `α > 0`,
`P_{x ~ Δ^S}[|M(x)| < (1 - 1/e - α) * n] < exp (-2 * α^2 * n)`. -/
theorem obm_concentration (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    {M : Finset (S × Fin arrivals.length)} (hM : IsMatching (graphOfArrivals arrivals) M)
    {α : ℝ} (hα : 0 < α) :
    (uniformCube S).real
        {x | obmRankingSize arrivals ord x < (1 - Real.exp (-1) - α) * (M.card : ℝ)} <
      Real.exp (-2 * α ^ 2 * (M.card : ℝ)) := by
  let T : Finset S := M.image Prod.fst
  have hTcard : Fintype.card T = M.card := by
    rw [Fintype.card_coe]
    have hinj : Set.InjOn Prod.fst (M : Set (S × Fin arrivals.length)) := by
      intro ⟨u₁, j₁⟩ h₁ ⟨u₂, j₂⟩ h₂ (hu : u₁ = u₂)
      subst hu
      exact Prod.ext rfl (hM.2.1 u₁ j₁ j₂ h₁ h₂)
    exact Finset.card_image_of_injOn hinj
  let arrT : List (Finset T) := restrictArrivalsToSubtype T arrivals
  have hlenT : arrT.length = arrivals.length := by simp [arrT, restrictArrivalsToSubtype]
  -- Transport matching `M` to `arrT`.
  let MT : Finset (T × Fin arrT.length) :=
    M.attach.image fun e =>
      (⟨e.1.1, Finset.mem_image.mpr ⟨e.1, e.2, rfl⟩⟩, ⟨e.1.2.1, by rw [hlenT]; exact e.1.2.2⟩)
  have hMT_card : MT.card = M.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨⟨u₁, j₁⟩, _⟩ ⟨⟨u₂, j₂⟩, _⟩ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 (Fin.ext h.2))
  have hMT : IsMatching (graphOfArrivals arrT) MT := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨⟨⟨u, j⟩, huj⟩, _, rfl⟩ := Finset.mem_image.mp he
      have huN : u ∈ arrivals[j.1] := by simpa [graphOfArrivals] using hM.1 (u, j) huj
      simp [graphOfArrivals, arrT, restrictArrivalsToSubtype, huN]
    · intro u v₁ v₂ h₁ h₂
      obtain ⟨⟨⟨u₁, j₁⟩, huj₁⟩, _, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨⟨⟨u₂, j₂⟩, huj₂⟩, _, he₂⟩ := Finset.mem_image.mp h₂
      simp only [Prod.mk.injEq] at he₁ he₂
      have hu : u₁ = u₂ := by
        have h1' := congrArg Subtype.val he₁.1
        have h2' := congrArg Subtype.val he₂.1
        exact h1'.trans h2'.symm
      subst hu
      have hj : j₁ = j₂ := hM.2.1 u₁ j₁ j₂ huj₁ huj₂
      subst hj
      exact he₁.2.symm.trans he₂.2
    · intro u₁ u₂ v h₁ h₂
      obtain ⟨⟨⟨a₁, j₁⟩, huj₁⟩, _, he₁⟩ := Finset.mem_image.mp h₁
      obtain ⟨⟨⟨a₂, j₂⟩, huj₂⟩, _, he₂⟩ := Finset.mem_image.mp h₂
      simp only [Prod.mk.injEq] at he₁ he₂
      have hj : j₁ = j₂ := Fin.ext <| by
        have h1' := congrArg Fin.val he₁.2
        have h2' := congrArg Fin.val he₂.2
        exact h1'.trans h2'.symm
      subst hj
      have ha : a₁ = a₂ := hM.2.2 a₁ a₂ j₁ huj₁ huj₂
      subst ha
      exact he₁.1.symm.trans he₂.1
  -- Induced order `ordT` on `T` agreeing with `ord`.
  let ordT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  -- Apply the `|T| = |MT|` concentration theorem on `T`.
  have hconcT := obm_concentration_of_card_eq arrT ordT hMT (hMT_card ▸ hTcard) hα
  rw [hMT_card] at hconcT
  -- Projection `proj : (S → unitInterval) → (T → unitInterval)` is measure-preserving.
  let proj : (S → unitInterval) → (T → unitInterval) := fun x u => x u.1
  have hmp : MeasurePreserving proj (uniformCube S) (uniformCube T) :=
    measurePreserving_restrict_uniformCube T
  -- For a.e. `x` (injective `x`), restricting to `T` cannot increase the matching size.
  have hle_ae : ∀ᵐ x ∂uniformCube S,
      obmRankingSize arrT ordT (proj x) ≤ obmRankingSize arrivals ord x := by
    filter_upwards [ae_injective_uniformCube (ι := S)] with x hx
    have hcongr :
        ((obmRankingDet (proj x) ordT).runMatching arrT).card =
          ((rankingByKey (fun u : T => rankKey x ord u.1)
              ((rankKey_injective x ord).comp Subtype.val_injective)).runMatching arrT).card := by
      rw [DetAlg.card_runMatching_eq_countP, DetAlg.card_runMatching_eq_countP]
      congr 1
      refine rankingByKey_congr_order _ _ arrT ?_
      intro _ _ a _ b _
      rw [rankKey_le_iff, rankKey_le_iff]
      constructor
      · rintro (rfl | hlt)
        · exact Or.inl rfl
        · rcases hlt with h1 | ⟨heq, _⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inl (hx (Subtype.ext heq))
      · rintro (hab | hlt)
        · exact Or.inl (Subtype.ext hab)
        · rcases hlt with h1 | ⟨heq, _⟩
          · exact Or.inr (Or.inl h1)
          · exact Or.inl (Subtype.ext (hx (Subtype.ext heq)))
    have hsub := obm_ranking_subset_le (rankKey_injective x ord) T arrivals
    rw [card_runMatching_inter_eq_subtype T (rankKey_injective x ord) arrivals] at hsub
    change (((obmRankingDet (proj x) ordT).runMatching arrT).card : ℝ) ≤
      (((rankingByKey (rankKey x ord) (rankKey_injective x ord)).runMatching arrivals).card : ℝ)
    exact_mod_cast hcongr ▸ hsub
  have hprob_le :
      (uniformCube S).real
          {x | obmRankingSize arrivals ord x < (1 - Real.exp (-1) - α) * (M.card : ℝ)} ≤
        (uniformCube S).real
          (proj ⁻¹' {y : T → unitInterval |
            obmRankingSize arrT ordT y < (1 - Real.exp (-1) - α) * (M.card : ℝ)}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    refine measure_mono_ae ?_
    filter_upwards [hle_ae] with x hx hlt
    exact lt_of_le_of_lt hx hlt
  have hpre_eq :
      (uniformCube S).real
          (proj ⁻¹' {y : T → unitInterval |
            obmRankingSize arrT ordT y < (1 - Real.exp (-1) - α) * (M.card : ℝ)}) =
        (uniformCube T).real
          {y : T → unitInterval |
            obmRankingSize arrT ordT y < (1 - Real.exp (-1) - α) * (M.card : ℝ)} := by
    rw [Measure.real, Measure.real,
      hmp.measure_preimage
        (measurableSet_lt (measurable_obmRankingSize arrT ordT) measurable_const).nullMeasurableSet]
  exact (hprob_le.trans_eq hpre_eq).trans_lt hconcT

/-- **Theorem `thm:obm_concentration` (`main.tex:88–95`, permutation version / Algorithm 1):**
stated directly in terms of uniformly random permutations `π : S ≃ Fin (Fintype.card S)` and
`Cslib.Algorithms.Online.BipartiteMatching.rankingDet`. -/
theorem obm_concentration_perm (arrivals : List (Finset S))
    {M : Finset (S × Fin arrivals.length)} (hM : IsMatching (graphOfArrivals arrivals) M)
    {α : ℝ} (hα : 0 < α) :
    ((Finset.univ.filter fun π : S ≃ Fin (Fintype.card S) =>
        (((rankingDet π).runMatching arrivals).card : ℝ) <
          (1 - Real.exp (-1) - α) * (M.card : ℝ)).card : ℝ) /
        (Fintype.card (S ≃ Fin (Fintype.card S)) : ℝ) <
      Real.exp (-2 * α ^ 2 * (M.card : ℝ)) := by
  let ord : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have heq := measureReal_eq_avg_of_orderSimplex
    (obmRankingSize arrivals ord)
    (fun π => (((rankingDet π).runMatching arrivals).card : ℝ))
    (fun π x hx => obmRankingSize_eq_rankingDet_on_orderSimplex arrivals ord π hx)
    (fun r => r < (1 - Real.exp (-1) - α) * (M.card : ℝ))
  rw [← heq]
  exact obm_concentration arrivals ord hM hα

/-- Concrete non-vacuity witness for `obm_concentration` on a `2 × 2` complete bipartite graph. -/
theorem obm_concentration_witness :
    ∃ (arrivals : List (Finset (Fin 2)))
      (M : Finset (Fin 2 × Fin arrivals.length)),
      IsMatching (graphOfArrivals arrivals) M ∧ M.card = 2 ∧
      ((Finset.univ.filter fun π : Fin 2 ≃ Fin (Fintype.card (Fin 2)) =>
        (((rankingDet π).runMatching arrivals).card : ℝ) <
          (1 - Real.exp (-1) - (1 / 4 : ℝ)) * (M.card : ℝ)).card : ℝ) /
        (Fintype.card (Fin 2 ≃ Fin (Fintype.card (Fin 2))) : ℝ) <
      Real.exp (-2 * (1 / 4 : ℝ) ^ 2 * (M.card : ℝ)) := by
  let arrivals : List (Finset (Fin 2)) := [{0, 1}, {0, 1}]
  let M : Finset (Fin 2 × Fin arrivals.length) := {(0, ⟨0, by decide⟩), (1, ⟨1, by decide⟩)}
  have hM : IsMatching (graphOfArrivals arrivals) M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    · intro u v₁ v₂ h₁ h₂
      simp only [M, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
        first | rfl | exact absurd h (by decide)
    · intro u₁ u₂ v h₁ h₂
      simp only [M, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        first | rfl | exact absurd h (by decide)
  exact ⟨arrivals, M, hM, by decide, obm_concentration_perm arrivals hM (by norm_num)⟩

end Concentration

end Papers.arxiv_2112_07228
