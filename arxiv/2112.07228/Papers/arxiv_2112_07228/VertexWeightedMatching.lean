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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Online Vertex-Weighted Bipartite Matching with High Probability

This module formalizes Section 4 (`sec:weighted`) and Theorem 3 (`thm:ovwbm_concentration`) of
Milena Mihail and Thorben Tröbst, *Online Matching with High Probability* (`arXiv:2112.07228`).

## Main definitions

* `Papers.arxiv_2112_07228.epsScore`, `Papers.arxiv_2112_07228.epsRankingDet`,
  `Papers.arxiv_2112_07228.matchingWeight`, and
  `Papers.arxiv_2112_07228.epsRankingWeight`: Algorithm 4 (`alg:ranking_4`, `ε = 0`) and
  Algorithm 5 (`alg:ranking_5`, `ε-RANKING` for `ε > 0`).
* `Papers.arxiv_2112_07228.epsRevenue` and `Papers.arxiv_2112_07228.epsUtility`:
  the economic primal-dual variables `r_j` (revenue) and `u_i` (utility).

## Main results

* `Papers.arxiv_2112_07228.bad_concentration_example` (Figure 1, `fig:bad_concentration`,
  `main.tex:314–329`): unperturbed Vertex-Weighted Ranking (`ε = 0`) can change matching weight
  by `10^10 - 1` when updating a single unit-weight seller's rank.
* `Papers.arxiv_2112_07228.eps_ranking_minus_j` (Lemma `lem:ranking_minus_j_3`,
  `main.tex:357–405`): for all `ε > 0` and `j ∈ S`,
  `w(M_{-j}) - (2 / ε) * w_j ≤ w(M) ≤ w(M_{-j}) + w_j` and `u_i(G_{-j}) ≤ u_i(G)`.
* `Papers.arxiv_2112_07228.eps_bounded_diffs` (Lemma `lem:bounded_diffs_3`,
  `main.tex:407–421`): updating `x_{j⋆}` changes `w(M)` by at most `(1 + 2 / ε) * w_{j⋆}`.
* `Papers.arxiv_2112_07228.eps_dual_feasible` (Lemma `lem:dual_feasible`, `main.tex:423–446`):
  for every edge `{i, j} ∈ E`, `E[r_j + u_i] ≥ (1 - 1/e - ε) * w_j`.
* `Papers.arxiv_2112_07228.eps_ranking_competitive` (Lemma `lem:ranking_competitive`,
  `main.tex:448–461`): `ε-RANKING` is `(1 - 1/e - ε)`-competitive in expectation.
* `Papers.arxiv_2112_07228.ovwbm_concentration` (Theorem `thm:ovwbm_concentration`,
  `main.tex:132–141`): for any `α > 0`, `(α/2)-RANKING` satisfies
  `P[w(M) < (1 - 1/e - α) * w(M*)] < exp (-(1/50) * α^4 * w(M*)^2 / ‖w‖_2^2)`.
-/

public section

namespace Papers.arxiv_2112_07228

open MeasureTheory Finset
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Online.BipartiteMatching

/-! ### `ε-RANKING` (Algorithms 4 & 5) and economic primal-dual variables -/

section WeightedDefs

variable {S : Type*}

/-- The perturbed utility score `w_j * (1 - exp (x_j - 1 - ε))` used by Algorithm 4 (`ε = 0`)
and Algorithm 5 (`ε > 0`). -/
noncomputable def epsScore (w : S → ℝ) (ε : ℝ) (x : S → unitInterval) (j : S) : ℝ :=
  w j * (1 - Real.exp ((x j : ℝ) - 1 - ε))

theorem epsScore_nonneg {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) {ε : ℝ} (hε : 0 ≤ ε)
    (x : S → unitInterval) (j : S) : 0 ≤ epsScore w ε x j := by
  unfold epsScore
  refine mul_nonneg (hw j) ?_
  have h1 : (x j : ℝ) - 1 - ε ≤ 0 := by linarith [(x j).2.2]
  have h2 : Real.exp ((x j : ℝ) - 1 - ε) ≤ 1 := Real.exp_le_one_iff.mpr h1
  linarith

/-- Strict preference order maximizing `epsScore w ε x` with deterministic tie-breaking `ord`. -/
def epsPrefLt [Fintype S] (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) (u v : S) : Prop :=
  epsScore w ε x v < epsScore w ε x u ∨
    (epsScore w ε x u = epsScore w ε x v ∧ ord u < ord v)

private theorem epsPrefLt_irrefl [Fintype S] (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) (u : S) : ¬ epsPrefLt w ε x ord u u := by
  simp [epsPrefLt]

private theorem epsPrefLt_trans [Fintype S] (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) {u v z : S}
    (h₁ : epsPrefLt w ε x ord u v) (h₂ : epsPrefLt w ε x ord v z) :
    epsPrefLt w ε x ord u z := by
  rcases h₁ with h1 | ⟨heq1, ho1⟩ <;> rcases h₂ with h2 | ⟨heq2, ho2⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1.symm ▸ h2)
  · exact Or.inr ⟨heq1.trans heq2, ho1.trans ho2⟩

private theorem epsPrefLt_trichotomous [Fintype S] (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) (u v : S) :
    epsPrefLt w ε x ord u v ∨ u = v ∨ epsPrefLt w ε x ord v u := by
  rcases lt_trichotomy (epsScore w ε x v) (epsScore w ε x u) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy (ord u) (ord v) with ho | hoeq | hogt
    · exact Or.inl (Or.inr ⟨heq.symm, ho⟩)
    · exact Or.inr (Or.inl (ord.injective hoeq))
    · exact Or.inr (Or.inr (Or.inr ⟨heq, hogt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Injective `ℕ`-valued priority key representing the maximizing order `epsPrefLt w ε x ord`. -/
noncomputable def epsPrefKey [Fintype S] (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) (u : S) : ℕ :=
  let : DecidablePred (fun v : S => epsPrefLt w ε x ord v u) := Classical.decPred _
  (Finset.univ.filter fun v : S => epsPrefLt w ε x ord v u).card

theorem epsPrefKey_lt_of_epsPrefLt [Fintype S] (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) {u v : S} (h : epsPrefLt w ε x ord u v) :
    epsPrefKey w ε x ord u < epsPrefKey w ε x ord v := by
  classical
  simp only [epsPrefKey]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩,
      fun hu => epsPrefLt_irrefl w ε x ord u (Finset.mem_filter.mp hu).2⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      epsPrefLt_trans w ε x ord (Finset.mem_filter.mp hz).2 h⟩

theorem epsPrefKey_injective [Fintype S] (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) : Function.Injective (epsPrefKey w ε x ord) := by
  intro u v h
  rcases epsPrefLt_trichotomous w ε x ord u v with hlt | rfl | hgt
  · exact absurd h (epsPrefKey_lt_of_epsPrefLt w ε x ord hlt).ne
  · rfl
  · exact absurd h.symm (epsPrefKey_lt_of_epsPrefLt w ε x ord hgt).ne

theorem epsPrefKey_le_iff [Fintype S] (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) (u v : S) :
    epsPrefKey w ε x ord u ≤ epsPrefKey w ε x ord v ↔ u = v ∨ epsPrefLt w ε x ord u v := by
  constructor
  · intro h
    rcases epsPrefLt_trichotomous w ε x ord u v with hlt | rfl | hgt
    · exact Or.inr hlt
    · exact Or.inl rfl
    · exact absurd (epsPrefKey_lt_of_epsPrefLt w ε x ord hgt) (not_lt.mpr h)
  · rintro (rfl | hlt)
    · exact le_rfl
    · exact (epsPrefKey_lt_of_epsPrefLt w ε x ord hlt).le

theorem epsScore_le_of_epsPrefKey_le [Fintype S] {w : S → ℝ} {ε : ℝ} {x : S → unitInterval}
    {ord : S ≃ Fin (Fintype.card S)} {u v : S}
    (h : epsPrefKey w ε x ord u ≤ epsPrefKey w ε x ord v) :
    epsScore w ε x v ≤ epsScore w ε x u := by
  rcases (epsPrefKey_le_iff w ε x ord u v).mp h with rfl | hlt
  · exact le_rfl
  · rcases hlt with h1 | ⟨heq, _⟩
    · exact h1.le
    · exact heq.ge

/-- Deterministic `ε-RANKING` (Algorithm 5, `alg:ranking_5`; specializes to Algorithm 4 at `ε = 0`)
on fixed ranks `x ∈ [0, 1]^S`. -/
noncomputable def epsRankingDet [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (x : S → unitInterval) (ord : S ≃ Fin (Fintype.card S)) : DetAlg S :=
  rankingByKey (epsPrefKey w ε x ord) (epsPrefKey_injective w ε x ord)

/-- Total vertex weight `w(M) := ∑_{(j, i) ∈ M} w_j` of a bipartite matching `M`. -/
@[expose] def matchingWeight {R : Type*} (w : S → ℝ) (M : Finset (S × R)) : ℝ :=
  ∑ e ∈ M, w e.1

theorem matchingWeight_nonneg {R : Type*} {w : S → ℝ} (hw : ∀ j, 0 ≤ w j)
    (M : Finset (S × R)) : 0 ≤ matchingWeight w M :=
  Finset.sum_nonneg fun e _ => hw e.1

theorem matchingWeight_runMatching_eq_sum_matchedLeft [DecidableEq S]
    (w : S → ℝ) (A : DetAlg S) (arrivals : List (Finset S)) :
    matchingWeight w (A.runMatching arrivals) = ∑ j ∈ A.matchedLeft arrivals, w j := by
  have hM := A.isMatching_runMatching arrivals
  rw [matchingWeight, ← A.image_fst_runMatching arrivals, Finset.sum_image]
  intro ⟨u₁, j₁⟩ h₁ ⟨u₂, j₂⟩ h₂ (hu : u₁ = u₂)
  exact Prod.ext hu (hM.2.1 u₁ j₁ j₂ h₁ (hu ▸ h₂))

/-- Total weight `f(x) = w(M(x))` of the matching generated by `ε-RANKING` at ranks `x`. -/
noncomputable def epsRankingWeight [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (x : S → unitInterval) : ℝ :=
  matchingWeight w ((epsRankingDet w ε x ord).runMatching arrivals)

theorem epsRankingWeight_eq_sum_matchedLeft [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (x : S → unitInterval) :
    epsRankingWeight w ε arrivals ord x =
      ∑ j ∈ (epsRankingDet w ε x ord).matchedLeft arrivals, w j :=
  matchingWeight_runMatching_eq_sum_matchedLeft w (epsRankingDet w ε x ord) arrivals

/-- Economic revenue `r_j` of seller `j ∈ S`: `w_j * exp (x_j - 1 - ε)` if `j` is matched,
and `0` otherwise (`main.tex:354–355`). -/
noncomputable def epsRevenue [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (x : S → unitInterval) (j : S) : ℝ :=
  if j ∈ (epsRankingDet w ε x ord).matchedLeft arrivals then
    w j * Real.exp ((x j : ℝ) - 1 - ε)
  else 0

/-- Economic utility `u_i` of buyer `i`: `w_j * (1 - exp (x_j - 1 - ε))` if `i` is matched to `j`,
and `0` otherwise (`main.tex:354–355`, `383–384`, `454`). -/
noncomputable def epsUtility [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (x : S → unitInterval) (i : Fin arrivals.length) : ℝ :=
  match ((epsRankingDet w ε x ord).runChoices arrivals)[i.1]'(by simp [i.2]) with
  | some a => epsScore w ε x a
  | none => 0

theorem epsRevenue_nonneg [Fintype S] [DecidableEq S]
    {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) (ε : ℝ) (arrivals : List (Finset S))
    (ord : S ≃ Fin (Fintype.card S)) (x : S → unitInterval) (j : S) :
    0 ≤ epsRevenue w ε arrivals ord x j := by
  unfold epsRevenue
  split_ifs
  · exact mul_nonneg (hw j) (Real.exp_pos _).le
  · exact le_rfl

theorem epsUtility_nonneg [Fintype S] [DecidableEq S]
    {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) {ε : ℝ} (hε : 0 ≤ ε) (arrivals : List (Finset S))
    (ord : S ≃ Fin (Fintype.card S)) (x : S → unitInterval) (i : Fin arrivals.length) :
    0 ≤ epsUtility w ε arrivals ord x i := by
  unfold epsUtility
  cases ((epsRankingDet w ε x ord).runChoices arrivals)[i.1]'(by simp [i.2]) with
  | none => exact le_rfl
  | some a => exact epsScore_nonneg hw hε x a

/-- Exact primal-dual accounting identity (`main.tex:454–457`):
`∑_{j ∈ S} r_j + ∑_{i ∈ B} u_i = w(M)`. -/
theorem sum_epsRevenue_add_sum_epsUtility_eq_weight [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (arrivals : List (Finset S))
    (ord : S ≃ Fin (Fintype.card S)) (x : S → unitInterval) :
    (∑ j : S, epsRevenue w ε arrivals ord x j) +
      (∑ i : Fin arrivals.length, epsUtility w ε arrivals ord x i) =
      epsRankingWeight w ε arrivals ord x := by
  set A := epsRankingDet w ε x ord
  set M := A.runMatching arrivals
  have hM := A.isMatching_runMatching arrivals
  have hleft : (∑ j : S, epsRevenue w ε arrivals ord x j) =
      ∑ e ∈ M, w e.1 * Real.exp ((x e.1 : ℝ) - 1 - ε) := by
    have hfilt : Finset.univ.filter (· ∈ A.matchedLeft arrivals) = A.matchedLeft arrivals := by
      ext j; simp
    simp only [epsRevenue, ← Finset.sum_filter]
    rw [hfilt, ← A.image_fst_runMatching arrivals, Finset.sum_image]
    intro ⟨u₁, i₁⟩ h₁ ⟨u₂, i₂⟩ h₂ (hu : u₁ = u₂)
    exact Prod.ext hu (hM.2.1 u₁ i₁ i₂ h₁ (hu ▸ h₂))
  have hright : (∑ i : Fin arrivals.length, epsUtility w ε arrivals ord x i) =
      ∑ e ∈ M, epsScore w ε x e.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (M.image Prod.snd)), Finset.sum_image]
    · refine Finset.sum_congr rfl fun ⟨a, i⟩ hai => ?_
      have hc : (A.runChoices arrivals)[i.1]'(by simp [i.2]) = some a :=
        (A.mem_runMatching_iff arrivals a i).mp hai
      simp [epsUtility, A, hc]
    · intro ⟨u₁, i₁⟩ h₁ ⟨u₂, i₂⟩ h₂ (hv : i₁ = i₂)
      exact Prod.ext (hM.2.2 u₁ u₂ i₁ h₁ (hv ▸ h₂)) hv
    · intro i _ hnot
      unfold epsUtility
      cases hc : (A.runChoices arrivals)[i.1]'(by simp [i.2]) with
      | none => rfl
      | some a =>
        exact absurd
          (Finset.mem_image.mpr ⟨(a, i), (A.mem_runMatching_iff arrivals a i).mpr hc, rfl⟩) hnot
  rw [hleft, hright, ← Finset.sum_add_distrib, epsRankingWeight, matchingWeight]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [epsScore]
  ring

/-! ### Measurability and integrability of `epsRankingWeight`, `epsRevenue`, `epsUtility` -/

private theorem epsRankingDet_runChoices_eq_of_scoreCmpMatrix [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    {x y : S → unitInterval}
    (hxy : scoreCmpMatrix (fun j t => w j * (1 - Real.exp ((t : ℝ) - 1 - ε))) x =
      scoreCmpMatrix (fun j t => w j * (1 - Real.exp ((t : ℝ) - 1 - ε))) y) :
    (epsRankingDet w ε x ord).runChoices arrivals =
      (epsRankingDet w ε y ord).runChoices arrivals := by
  have hle : ∀ a b : S, epsScore w ε x a ≤ epsScore w ε x b ↔
      epsScore w ε y a ≤ epsScore w ε y b := by
    intro a b
    have h := congrFun hxy (a, b)
    simpa [scoreCmpMatrix_apply, epsScore] using h
  have hlt : ∀ a b : S, epsScore w ε x a < epsScore w ε x b ↔
      epsScore w ε y a < epsScore w ε y b := fun a b => by
    rw [lt_iff_not_ge, lt_iff_not_ge, hle b a]
  have heq : ∀ a b : S, epsScore w ε x a = epsScore w ε x b ↔
      epsScore w ε y a = epsScore w ε y b := fun a b => by
    rw [le_antisymm_iff, le_antisymm_iff, hle a b, hle b a]
  refine rankingByKey_congr_order _ _ arrivals fun _ _ a _ b _ => ?_
  rw [epsPrefKey_le_iff, epsPrefKey_le_iff, epsPrefLt, epsPrefLt, hlt b a, heq a b]

private theorem measurable_epsScore_coord (w : S → ℝ) (ε : ℝ) (j : S) :
    Measurable (fun t : unitInterval => w j * (1 - Real.exp ((t : ℝ) - 1 - ε))) := by
  fun_prop

theorem measurable_epsRankingWeight [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S)) :
    Measurable (epsRankingWeight w ε arrivals ord) := by
  refine measurable_of_score_order
    (fun j t => w j * (1 - Real.exp ((t : ℝ) - 1 - ε))) (measurable_epsScore_coord w ε) _ ?_
  intro x y hxy
  have hch := epsRankingDet_runChoices_eq_of_scoreCmpMatrix w ε arrivals ord hxy
  simp only [epsRankingWeight, matchingWeight_runMatching_eq_sum_matchedLeft]
  have hml : (epsRankingDet w ε x ord).matchedLeft arrivals =
      (epsRankingDet w ε y ord).matchedLeft arrivals := by
    ext u
    rw [DetAlg.mem_matchedLeft_iff, DetAlg.mem_matchedLeft_iff, hch]
  rw [hml]

theorem measurable_epsRevenue [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S)) (j : S) :
    Measurable (fun x => epsRevenue w ε arrivals ord x j) := by
  classical
  let sc := fun (k : S) (t : unitInterval) => w k * (1 - Real.exp ((t : ℝ) - 1 - ε))
  let piece : (S × S → Bool) → (S → unitInterval) → ℝ := fun M x =>
    if h : ∃ y, scoreCmpMatrix sc y = M then
      if j ∈ (epsRankingDet w ε h.choose ord).matchedLeft arrivals then
        w j * Real.exp ((x j : ℝ) - 1 - ε)
      else 0
    else 0
  have hpiece : ∀ M, Measurable (piece M) := fun M => by
    dsimp only [piece]
    split_ifs
    · have h1 : Measurable (fun x : S → unitInterval => (x j : ℝ)) :=
        measurable_subtype_coe.comp (measurable_pi_apply j)
      fun_prop
    · exact measurable_const
    · exact measurable_const
  refine measurable_of_score_order_piecewise sc (measurable_epsScore_coord w ε) piece hpiece _ ?_
  intro x
  have hex : ∃ y, scoreCmpMatrix sc y = scoreCmpMatrix sc x := ⟨x, rfl⟩
  simp only [piece, dite_eq_left hex, epsRevenue]
  have hch := epsRankingDet_runChoices_eq_of_scoreCmpMatrix w ε arrivals ord hex.choose_spec
  have hiff : j ∈ (epsRankingDet w ε hex.choose ord).matchedLeft arrivals ↔
      j ∈ (epsRankingDet w ε x ord).matchedLeft arrivals := by
    rw [DetAlg.mem_matchedLeft_iff, DetAlg.mem_matchedLeft_iff, hch]
  simp [hiff]

theorem measurable_epsUtility [Fintype S] [DecidableEq S]
    (w : S → ℝ) (ε : ℝ) (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (i : Fin arrivals.length) :
    Measurable (fun x => epsUtility w ε arrivals ord x i) := by
  classical
  let sc := fun (k : S) (t : unitInterval) => w k * (1 - Real.exp ((t : ℝ) - 1 - ε))
  let piece : (S × S → Bool) → (S → unitInterval) → ℝ := fun M x =>
    if h : ∃ y, scoreCmpMatrix sc y = M then
      match ((epsRankingDet w ε h.choose ord).runChoices arrivals)[i.1]'(by simp [i.2]) with
      | some a => epsScore w ε x a
      | none => 0
    else 0
  have hpiece : ∀ M, Measurable (piece M) := fun M => by
    dsimp only [piece]
    split_ifs with h
    · cases ((epsRankingDet w ε h.choose ord).runChoices arrivals)[i.1]'(by simp [i.2]) with
      | none => exact measurable_const
      | some a =>
        exact (measurable_epsScore_coord w ε a).comp (measurable_pi_apply a)
    · exact measurable_const
  refine measurable_of_score_order_piecewise sc (measurable_epsScore_coord w ε) piece hpiece _ ?_
  intro x
  have hex : ∃ y, scoreCmpMatrix sc y = scoreCmpMatrix sc x := ⟨x, rfl⟩
  simp only [piece, dite_eq_left hex, epsUtility]
  have hch := epsRankingDet_runChoices_eq_of_scoreCmpMatrix w ε arrivals ord hex.choose_spec
  simp [hch]

theorem integrable_epsRevenue [Fintype S] [DecidableEq S]
    {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) {ε : ℝ} (hε : 0 ≤ ε)
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S)) (j : S) :
    Integrable (fun x => epsRevenue w ε arrivals ord x j) (uniformCube S) := by
  refine (integrable_const (w j)).mono'
    (measurable_epsRevenue w ε arrivals ord j).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (epsRevenue_nonneg hw ε arrivals ord x j)]
  unfold epsRevenue
  split_ifs
  · have hle : Real.exp ((x j : ℝ) - 1 - ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [(x j).2.2])
    nlinarith [hw j]
  · exact hw j

theorem integrable_epsUtility [Fintype S] [DecidableEq S]
    {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) {ε : ℝ} (hε : 0 ≤ ε)
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S)) (i : Fin arrivals.length) :
    Integrable (fun x => epsUtility w ε arrivals ord x i) (uniformCube S) := by
  refine (integrable_const (∑ k : S, w k)).mono'
    (measurable_epsUtility w ε arrivals ord i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (epsUtility_nonneg hw hε arrivals ord x i)]
  unfold epsUtility
  cases ((epsRankingDet w ε x ord).runChoices arrivals)[i.1]'(by simp [i.2]) with
  | none => exact Finset.sum_nonneg fun k _ => hw k
  | some a =>
    have h1 : epsScore w ε x a ≤ w a := by
      unfold epsScore
      have := Real.exp_pos ((x a : ℝ) - 1 - ε)
      nlinarith [hw a]
    exact h1.trans (Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ a))

/-- **Figure 1 (`fig:bad_concentration`, `main.tex:314–329`):**
for unperturbed Vertex-Weighted Ranking (`ε = 0`) on two sellers `0, 1` with weights `w 0 = 1`
and `w 1 = 10^10` both adjacent to a single buyer `i`, updating only `x 0` changes the matching
weight by `10^10 - 1`. -/
theorem bad_concentration_example :
    let w : Fin 2 → ℝ := ![1, (10 : ℝ) ^ 10]
    let arrivals : List (Finset (Fin 2)) := [{0, 1}]
    ∃ (x : Fin 2 → unitInterval) (θ : unitInterval),
      |epsRankingWeight w 0 arrivals (Equiv.refl (Fin 2)) x -
        epsRankingWeight w 0 arrivals (Equiv.refl (Fin 2)) (Function.update x 0 θ)| =
        (10 : ℝ) ^ 10 - 1 := by
  intro w arrivals
  let x : Fin 2 → unitInterval :=
    ![⟨0, by norm_num, by norm_num⟩, ⟨1 - (10 : ℝ)⁻¹ ^ 11, by norm_num, by norm_num⟩]
  let θ : unitInterval := ⟨1, by norm_num, by norm_num⟩
  refine ⟨x, θ, ?_⟩
  have hs0 : (1 / 2 : ℝ) ≤ epsScore w 0 x 0 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
    simp only [epsScore, w, x, Matrix.cons_val_zero, sub_zero, zero_sub, one_mul]
    linarith
  have hs1_le : epsScore w 0 x 1 ≤ 1 / 10 := by
    have he : 1 - (10 : ℝ)⁻¹ ^ 11 ≤ Real.exp (-((10 : ℝ)⁻¹ ^ 11)) := by
      linarith [Real.add_one_le_exp (-((10 : ℝ)⁻¹ ^ 11))]
    have hsub : (1 - (10 : ℝ)⁻¹ ^ 11 : ℝ) - 1 - 0 = -((10 : ℝ)⁻¹ ^ 11) := by ring
    simp only [epsScore, w, x, Matrix.cons_val_one, Matrix.cons_val_zero, hsub]
    have h1 : 1 - Real.exp (-((10 : ℝ)⁻¹ ^ 11)) ≤ (10 : ℝ)⁻¹ ^ 11 := by linarith
    have h2 : (10 : ℝ) ^ 10 * (1 - Real.exp (-((10 : ℝ)⁻¹ ^ 11))) ≤
        (10 : ℝ) ^ 10 * ((10 : ℝ)⁻¹ ^ 11) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (10 : ℝ) ^ 10 * ((10 : ℝ)⁻¹ ^ 11) = 1 / 10 := by norm_num
    linarith
  have hlt1 : epsPrefLt w 0 x (Equiv.refl (Fin 2)) 0 1 := Or.inl (by linarith)
  have hk1 : epsPrefKey w 0 x (Equiv.refl (Fin 2)) 0 < epsPrefKey w 0 x (Equiv.refl (Fin 2)) 1 :=
    epsPrefKey_lt_of_epsPrefLt w 0 x (Equiv.refl (Fin 2)) hlt1
  have hmin1 : minByKey (epsPrefKey w 0 x (Equiv.refl (Fin 2)))
      (epsPrefKey_injective w 0 x (Equiv.refl (Fin 2))) ({0, 1} : Finset (Fin 2)) =
      some 0 := by
    rw [minByKey_eq_some_iff]
    refine ⟨by simp, fun u _ => ?_⟩
    fin_cases u
    · exact le_rfl
    · exact hk1.le
  have hml1 : (epsRankingDet w 0 x (Equiv.refl (Fin 2))).matchedLeft arrivals = {0} := by
    simp [arrivals, DetAlg.matchedLeft, DetAlg.matchedLeftFrom, epsRankingDet,
      onlineStep_rankingByKey, hmin1, updateMatched]
  have hw1 : epsRankingWeight w 0 arrivals (Equiv.refl (Fin 2)) x = 1 := by
    unfold epsRankingWeight
    rw [matchingWeight_runMatching_eq_sum_matchedLeft, hml1]
    simp [w]
  let x' := Function.update x 0 θ
  have hs0' : epsScore w 0 x' 0 = 0 := by
    simp [epsScore, w, x', θ]
  have hs1'_pos : 0 < epsScore w 0 x' 1 := by
    have hsub : (1 - (10 : ℝ)⁻¹ ^ 11 : ℝ) - 1 - 0 = -((10 : ℝ)⁻¹ ^ 11) := by ring
    simp only [epsScore, w, x', Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), x,
      Matrix.cons_val_one, Matrix.cons_val_zero, hsub]
    have hexp_lt : Real.exp (-((10 : ℝ)⁻¹ ^ 11)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith [show (0 : ℝ) < (10 : ℝ) ^ 10 by norm_num]
  have hlt2 : epsPrefLt w 0 x' (Equiv.refl (Fin 2)) 1 0 := Or.inl (by linarith)
  have hk2 : epsPrefKey w 0 x' (Equiv.refl (Fin 2)) 1 < epsPrefKey w 0 x' (Equiv.refl (Fin 2)) 0 :=
    epsPrefKey_lt_of_epsPrefLt w 0 x' (Equiv.refl (Fin 2)) hlt2
  have hmin2 : minByKey (epsPrefKey w 0 x' (Equiv.refl (Fin 2)))
      (epsPrefKey_injective w 0 x' (Equiv.refl (Fin 2))) ({0, 1} : Finset (Fin 2)) =
      some 1 := by
    rw [minByKey_eq_some_iff]
    refine ⟨by simp, fun u _ => ?_⟩
    fin_cases u
    · exact hk2.le
    · exact le_rfl
  have hml2 : (epsRankingDet w 0 x' (Equiv.refl (Fin 2))).matchedLeft arrivals = {1} := by
    simp [arrivals, DetAlg.matchedLeft, DetAlg.matchedLeftFrom, epsRankingDet,
      onlineStep_rankingByKey, hmin2, updateMatched]
  have hw2 : epsRankingWeight w 0 arrivals (Equiv.refl (Fin 2)) x' = (10 : ℝ) ^ 10 := by
    unfold epsRankingWeight
    rw [matchingWeight_runMatching_eq_sum_matchedLeft, hml2]
    simp [w]
  change |epsRankingWeight w 0 arrivals (Equiv.refl (Fin 2)) x -
      epsRankingWeight w 0 arrivals (Equiv.refl (Fin 2)) x'| = (10 : ℝ) ^ 10 - 1
  rw [hw1, hw2, abs_of_neg (by norm_num)]
  ring

end WeightedDefs

/-! ### Lemma `lem:ranking_minus_j_3` and Lemma `lem:bounded_diffs_3` -/

section WeightedStructural

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Weighted three-state invariant comparing matched sellers `T` (in `G`) and `T'` (in `G_{-j}`)
for `ε-RANKING`, tracking the score bound `epsScore j' ≤ epsScore j` on the shifted seller `j'`. -/
private inductive EpsStepRel (w : S → ℝ) (ε : ℝ) (x : S → unitInterval) (j : S) :
    Finset S → Finset S → Prop
  | same (T : Finset S) (hj : j ∉ T) : EpsStepRel w ε x j T T
  | justJ (T' : Finset S) (hj : j ∉ T') : EpsStepRel w ε x j (insert j T') T'
  | shifted (T₀ : Finset S) (j' : S) (hj : j ∉ T₀) (hj' : j' ∉ T₀) (hne : j' ≠ j)
      (hscore : epsScore w ε x j' ≤ epsScore w ε x j) :
      EpsStepRel w ε x j (insert j T₀) (insert j' T₀)

private theorem epsStepRel_step (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) {j : S} {T T' : Finset S}
    (hrel : EpsStepRel w ε x j T T') (N : Finset S) :
    EpsStepRel w ε x j
      (updateMatched T (minByKey (epsPrefKey w ε x ord) (epsPrefKey_injective w ε x ord) (N \ T)))
      (updateMatched T'
        (minByKey (epsPrefKey w ε x ord) (epsPrefKey_injective w ε x ord) (N.erase j \ T'))) := by
  set key := epsPrefKey w ε x ord
  set hkey := epsPrefKey_injective w ε x ord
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
      exact EpsStepRel.same T hj
    | some a =>
      obtain ⟨haU, hamin⟩ := (minByKey_eq_some_iff key hkey (N \ T) a).mp hc
      by_cases haj : a = j
      · subst haj
        cases hc' : minByKey key hkey (N.erase a \ T) with
        | none => exact EpsStepRel.justJ T hj
        | some j'' =>
          obtain ⟨hj''U', _⟩ := (minByKey_eq_some_iff key hkey (N.erase a \ T) j'').mp hc'
          rw [hU', Finset.mem_erase, Finset.mem_sdiff] at hj''U'
          have hsc : epsScore w ε x j'' ≤ epsScore w ε x a :=
            epsScore_le_of_epsPrefKey_le (hamin j'' (Finset.mem_sdiff.mpr hj''U'.2))
          exact EpsStepRel.shifted T j'' hj hj''U'.2.2 hj''U'.1 hsc
      · have hc' : minByKey key hkey (N.erase j \ T) = some a :=
          (minByKey_eq_some_iff key hkey (N.erase j \ T) a).mpr <| by
            rw [hU']
            exact ⟨Finset.mem_erase.mpr ⟨haj, haU⟩,
              fun z hz => hamin z (Finset.mem_of_mem_erase hz)⟩
        rw [hc']
        exact EpsStepRel.same (insert a T) (by simp [Ne.symm haj, hj])
  | justJ T' hj =>
    have hU : N \ insert j T' = N.erase j \ T' := Finset.ext fun _ => by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    rw [hU]
    cases hc : minByKey key hkey (N.erase j \ T') with
    | none => exact EpsStepRel.justJ T' hj
    | some a =>
      obtain ⟨haU, _⟩ := (minByKey_eq_some_iff key hkey (N.erase j \ T') a).mp hc
      have haj : a ≠ j := (Finset.mem_erase.mp (Finset.mem_sdiff.mp haU).1).1
      rw [updateMatched, updateMatched, Finset.insert_comm a j T']
      exact EpsStepRel.justJ (insert a T') (by simp [Ne.symm haj, hj])
  | shifted T₀ j' hj hj' hne hsc =>
    have hU' : N.erase j \ insert j' T₀ = (N \ insert j T₀).erase j' := Finset.ext fun _ => by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    cases hc : minByKey key hkey (N \ insert j T₀) with
    | none =>
      have hU : N \ insert j T₀ = ∅ := (minByKey_eq_none_iff key hkey _).mp hc
      have hc' : minByKey key hkey (N.erase j \ insert j' T₀) = none := by
        rw [hU', hU, Finset.erase_empty, minByKey_empty]
      rw [hc']
      exact EpsStepRel.shifted T₀ j' hj hj' hne hsc
    | some a =>
      obtain ⟨haU, hamin⟩ := (minByKey_eq_some_iff key hkey (N \ insert j T₀) a).mp hc
      have ha_props : a ∈ N ∧ a ≠ j ∧ a ∉ T₀ := by
        simpa [Finset.mem_sdiff, Finset.mem_insert] using haU
      by_cases haj' : a = j'
      · subst haj'
        cases hc' : minByKey key hkey (N.erase j \ insert a T₀) with
        | none =>
          rw [updateMatched, updateMatched, Finset.insert_comm a j T₀]
          exact EpsStepRel.justJ (insert a T₀) (by simp [Ne.symm ha_props.2.1, hj])
        | some j'' =>
          obtain ⟨hj''U', _⟩ :=
            (minByKey_eq_some_iff key hkey (N.erase j \ insert a T₀) j'').mp hc'
          rw [hU', Finset.mem_erase] at hj''U'
          have hj''_props : j'' ∈ N ∧ j'' ≠ j ∧ j'' ∉ T₀ := by
            simpa [Finset.mem_sdiff, Finset.mem_insert] using hj''U'.2
          have hsc2 : epsScore w ε x j'' ≤ epsScore w ε x j :=
            (epsScore_le_of_epsPrefKey_le (hamin j'' hj''U'.2)).trans hsc
          rw [updateMatched, updateMatched, Finset.insert_comm a j T₀]
          exact EpsStepRel.shifted (insert a T₀) j'' (by simp [Ne.symm ha_props.2.1, hj])
            (by simp [hj''U'.1, hj''_props.2.2]) hj''_props.2.1 hsc2
      · have hc' : minByKey key hkey (N.erase j \ insert j' T₀) = some a :=
          (minByKey_eq_some_iff key hkey (N.erase j \ insert j' T₀) a).mpr <| by
            rw [hU']
            exact ⟨Finset.mem_erase.mpr ⟨haj', haU⟩,
              fun z hz => hamin z (Finset.mem_of_mem_erase hz)⟩
        rw [hc', updateMatched, updateMatched, Finset.insert_comm a j T₀,
          Finset.insert_comm a j' T₀]
        exact EpsStepRel.shifted (insert a T₀) j' (by simp [Ne.symm ha_props.2.1, hj])
          (by simp [Ne.symm haj', hj']) hne hsc

private theorem epsStepRel_matchedLeftFrom (w : S → ℝ) (ε : ℝ) (x : S → unitInterval)
    (ord : S ≃ Fin (Fintype.card S)) (j : S)
    (hist hist' : List (Finset S)) (T T' : Finset S) (rest : List (Finset S))
    (hrel : EpsStepRel w ε x j T T') :
    EpsStepRel w ε x j
      ((epsRankingDet w ε x ord).matchedLeftFrom hist T rest)
      ((epsRankingDet w ε x ord).matchedLeftFrom hist' T' (deleteOffline j rest)) := by
  induction rest generalizing hist hist' T T' with
  | nil => exact hrel
  | cons N rest ih =>
    simp only [deleteOffline, List.map_cons, DetAlg.matchedLeftFrom, epsRankingDet,
      onlineStep_rankingByKey]
    exact ih _ _ _ _ (epsStepRel_step w ε x ord hrel N)

omit [Fintype S] [DecidableEq S] in
/-- Weight difference bound for ALL `ε > 0`: if `epsScore j' ≤ epsScore j`, then
`w j' - w j ≤ (2 / ε) * w j`. -/
private theorem weight_sub_le_two_div_eps {w : S → ℝ} (hw : ∀ k, 0 ≤ w k)
    {ε : ℝ} (hε : 0 < ε) {x : S → unitInterval} {j j' : S}
    (hsc : epsScore w ε x j' ≤ epsScore w ε x j) :
    w j' - w j ≤ (2 / ε) * w j := by
  have hx1 : (x j' : ℝ) - 1 - ε ≤ -ε := by linarith [(x j').2.2]
  have hx2 : -1 - ε ≤ (x j : ℝ) - 1 - ε := by linarith [(x j).2.1]
  have he1 : 1 - Real.exp (-ε) ≤ 1 - Real.exp ((x j' : ℝ) - 1 - ε) := by
    have := Real.exp_le_exp.mpr hx1
    linarith
  have he2 : 1 - Real.exp ((x j : ℝ) - 1 - ε) ≤ 1 - Real.exp (-1 - ε) := by
    have := Real.exp_le_exp.mpr hx2
    linarith
  have hmul : w j' * (1 - Real.exp (-ε)) ≤ w j * (1 - Real.exp (-1 - ε)) := by
    calc w j' * (1 - Real.exp (-ε))
        ≤ w j' * (1 - Real.exp ((x j' : ℝ) - 1 - ε)) :=
          mul_le_mul_of_nonneg_left he1 (hw j')
      _ ≤ w j * (1 - Real.exp ((x j : ℝ) - 1 - ε)) := hsc
      _ ≤ w j * (1 - Real.exp (-1 - ε)) :=
          mul_le_mul_of_nonneg_left he2 (hw j)
  have hsub : (w j' - w j) * (1 - Real.exp (-ε)) ≤ w j * (Real.exp (-ε) - Real.exp (-1 - ε)) := by
    linarith
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hmul_exp : (w j' - w j) * (Real.exp ε - 1) ≤ w j * (1 - Real.exp (-1)) := by
    have h1 := mul_le_mul_of_nonneg_right hsub hexp_pos.le
    have hl : (w j' - w j) * (1 - Real.exp (-ε)) * Real.exp ε =
        (w j' - w j) * (Real.exp ε - 1) := by
      have hprod : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
      calc (w j' - w j) * (1 - Real.exp (-ε)) * Real.exp ε
          = (w j' - w j) * (Real.exp ε - Real.exp (-ε) * Real.exp ε) := by ring
        _ = (w j' - w j) * (Real.exp ε - 1) := by rw [hprod]
    have hr : w j * (Real.exp (-ε) - Real.exp (-1 - ε)) * Real.exp ε =
        w j * (1 - Real.exp (-1)) := by
      have h1' : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
      have h2' : Real.exp (-1 - ε) * Real.exp ε = Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; ring
      calc w j * (Real.exp (-ε) - Real.exp (-1 - ε)) * Real.exp ε
          = w j * (Real.exp (-ε) * Real.exp ε - Real.exp (-1 - ε) * Real.exp ε) := by ring
        _ = w j * (1 - Real.exp (-1)) := by rw [h1', h2']
    linarith
  by_cases hle : w j' ≤ w j
  · have : 0 ≤ (2 / ε) * w j := mul_nonneg (div_nonneg (by norm_num) hε.le) (hw j)
    linarith
  · push Not at hle
    have heps : ε ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
    have hdiff_pos : 0 < w j' - w j := sub_pos.mpr hle
    have hstep1 : (w j' - w j) * ε ≤ (w j' - w j) * (Real.exp ε - 1) :=
      mul_le_mul_of_nonneg_left heps hdiff_pos.le
    have hstep2 : w j * (1 - Real.exp (-1)) ≤ 2 * w j := by
      have := Real.exp_pos (-1 : ℝ)
      nlinarith [hw j]
    have hcomb : (w j' - w j) * ε ≤ 2 * w j := hstep1.trans (hmul_exp.trans hstep2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    exact hcomb

/-- **Lemma `lem:ranking_minus_j_3` (`main.tex:357–405`):**
for all `ε > 0`, `j ∈ S`, and fixed `x ∈ [0, 1]^S`,
1. `w(M_{-j}) - (2 / ε) * w_j ≤ w(M) ≤ w(M_{-j}) + w_j`;
2. for every buyer `i`, its utility in `G` is at least its utility in `G_{-j}`. -/
theorem eps_ranking_minus_j {w : S → ℝ} (hw : ∀ k, 0 ≤ w k) {ε : ℝ} (hε : 0 < ε)
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (x : S → unitInterval) (j : S) :
    (epsRankingWeight w ε (deleteOffline j arrivals) ord x - (2 / ε) * w j ≤
      epsRankingWeight w ε arrivals ord x ∧
     epsRankingWeight w ε arrivals ord x ≤
      epsRankingWeight w ε (deleteOffline j arrivals) ord x + w j) ∧
    ∀ i : Fin arrivals.length,
      epsUtility w ε (deleteOffline j arrivals) ord x ⟨i.1, by simp [i.2]⟩ ≤
        epsUtility w ε arrivals ord x i := by
  constructor
  · simp only [epsRankingWeight, matchingWeight_runMatching_eq_sum_matchedLeft]
    have hrel := epsStepRel_matchedLeftFrom w ε x ord j [] [] ∅ ∅ arrivals
      (EpsStepRel.same ∅ (by simp))
    change EpsStepRel w ε x j ((epsRankingDet w ε x ord).matchedLeft arrivals)
      ((epsRankingDet w ε x ord).matchedLeft (deleteOffline j arrivals)) at hrel
    generalize ((epsRankingDet w ε x ord).matchedLeft arrivals) = A at hrel ⊢
    generalize ((epsRankingDet w ε x ord).matchedLeft (deleteOffline j arrivals)) = B at hrel ⊢
    cases hrel with
    | same T _ =>
      have h0 : 0 ≤ (2 / ε) * w j := mul_nonneg (div_nonneg (by norm_num) hε.le) (hw j)
      exact ⟨by linarith, by linarith [hw j]⟩
    | justJ T' hj =>
      rw [Finset.sum_insert hj]
      have h0 : 0 ≤ (2 / ε) * w j := mul_nonneg (div_nonneg (by norm_num) hε.le) (hw j)
      exact ⟨by linarith [hw j], by linarith⟩
    | shifted T₀ j' hj hj' _ hsc =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj']
      have hbound := weight_sub_le_two_div_eps hw hε hsc
      exact ⟨by linarith, by linarith [hw j']⟩
  · intro i
    unfold epsUtility
    cases hc' : ((epsRankingDet w ε x ord).runChoices (deleteOffline j arrivals))[i.1]'(by
        simp [i.2]) with
    | none =>
      cases ((epsRankingDet w ε x ord).runChoices arrivals)[i.1]'(by simp [i.2]) with
      | none => exact le_rfl
      | some a => exact epsScore_nonneg hw hε.le x a
    | some v =>
      obtain ⟨a, ha, hkey_le⟩ :=
        rankingByKey_monotone_choice (epsPrefKey_injective w ε x ord) j arrivals i hc'
      change ((epsRankingDet w ε x ord).runChoices arrivals)[i.1]'(by simp [i.2]) = some a at ha
      rw [ha]
      exact epsScore_le_of_epsPrefKey_le hkey_le

/-- Deleting seller `j` makes `epsRankingDet` independent of the `j`-th coordinate `x j`. -/
private theorem epsRankingDet_deleteOffline_update (w : S → ℝ) (ε : ℝ)
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (x : S → unitInterval) (j : S) (θ : unitInterval) :
    (epsRankingDet w ε (Function.update x j θ) ord).runChoices (deleteOffline j arrivals) =
      (epsRankingDet w ε x ord).runChoices (deleteOffline j arrivals) := by
  refine rankingByKey_congr_order _ _ (deleteOffline j arrivals) ?_
  intro N hN a ha b hb
  obtain ⟨N₀, _, rfl⟩ := List.mem_map.mp hN
  have haj : a ≠ j := (Finset.mem_erase.mp ha).1
  have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
  rw [epsPrefKey_le_iff, epsPrefKey_le_iff]
  simp [epsPrefLt, epsScore, Function.update_of_ne haj, Function.update_of_ne hbj]

/-- **Lemma `lem:bounded_diffs_3` (`main.tex:407–421`):**
changing seller `j⋆`'s rank `x_{j⋆}` to `θ ∈ [0, 1]` changes `w(M)` under `ε-RANKING` by at most
`(1 + 2 / ε) * w_{j⋆}`. -/
theorem eps_bounded_diffs {w : S → ℝ} (hw : ∀ k, 0 ≤ w k) {ε : ℝ} (hε : 0 < ε)
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (x : S → unitInterval) (jStar : S) (θ : unitInterval) :
    |epsRankingWeight w ε arrivals ord x -
      epsRankingWeight w ε arrivals ord (Function.update x jStar θ)| ≤
      (1 + 2 / ε) * w jStar := by
  let x' := Function.update x jStar θ
  have hminus_eq :
      epsRankingWeight w ε (deleteOffline jStar arrivals) ord x' =
        epsRankingWeight w ε (deleteOffline jStar arrivals) ord x := by
    simp only [epsRankingWeight, matchingWeight_runMatching_eq_sum_matchedLeft]
    have hml : (epsRankingDet w ε x' ord).matchedLeft (deleteOffline jStar arrivals) =
        (epsRankingDet w ε x ord).matchedLeft (deleteOffline jStar arrivals) := by
      ext u
      rw [DetAlg.mem_matchedLeft_iff, DetAlg.mem_matchedLeft_iff,
        epsRankingDet_deleteOffline_update]
    rw [hml]
  have h1 := (eps_ranking_minus_j hw hε arrivals ord x jStar).1
  have h2 := (eps_ranking_minus_j hw hε arrivals ord x' jStar).1
  rw [hminus_eq] at h2
  rw [abs_le]
  constructor <;> linarith

end WeightedStructural

/-! ### Dual feasibility, competitiveness, and Theorem `thm:ovwbm_concentration` -/

section WeightedConcentration

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Integral of `exp (t - c)` on `[0, b]` (for `0 ≤ b ≤ 1`) as a unitInterval integral. -/
private theorem integral_unitInterval_indicator_exp {b c : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ y : unitInterval,
      ({y : unitInterval | (y : ℝ) < b}.indicator (fun y => Real.exp ((y : ℝ) - c)) y) ∂volume =
      Real.exp (b - c) - Real.exp (-c) := by
  have hfun : (fun y : unitInterval =>
      {y : unitInterval | (y : ℝ) < b}.indicator (fun y => Real.exp ((y : ℝ) - c)) y) =
      fun y : unitInterval => (Set.Iio b).indicator (fun t => Real.exp (t - c)) (y : ℝ) := by
    funext y
    by_cases hy : (y : ℝ) < b <;> simp [hy]
  rw [hfun, unitInterval.volume_def, MeasureTheory.integral_subtype_comap measurableSet_Icc]
  have hmeas : MeasurableSet (Set.Iio b) := measurableSet_Iio
  rw [integral_indicator hmeas, Measure.restrict_restrict hmeas]
  have hinter : Set.Iio b ∩ (unitInterval : Set ℝ) = Set.Ico 0 b := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, unitInterval, Set.mem_Icc, Set.mem_Ico]
    constructor
    · intro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · intro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hb1⟩
  rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb0]
  have hsub : (fun t : ℝ => Real.exp (t - c)) = fun t : ℝ => Real.exp (-c) * Real.exp t := by
    funext t
    rw [← Real.exp_add]
    congr 1; ring
  rw [hsub, intervalIntegral.integral_const_mul, integral_exp]
  rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
  congr 1 <;> congr 1 <;> ring

/-- **Lemma `lem:dual_feasible` (`main.tex:423–446`):**
for any edge `(j, i)` (`j ∈ arrivals[i]`) and `ε > 0`,
`E[r_j + u_i] ≥ (1 - 1/e - ε) * w_j`. -/
theorem eps_dual_feasible {w : S → ℝ} (hw : ∀ k, 0 ≤ w k) {ε : ℝ} (hε : 0 < ε)
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    (j : S) (i : Fin arrivals.length) (hji : j ∈ arrivals[i.1]) :
    (1 - Real.exp (-1) - ε) * w j ≤
      ∫ x, (epsRevenue w ε arrivals ord x j + epsUtility w ε arrivals ord x i) ∂uniformCube S := by
  have hint : Integrable
      (fun x => epsRevenue w ε arrivals ord x j + epsUtility w ε arrivals ord x i)
      (uniformCube S) :=
    (integrable_epsRevenue hw hε.le arrivals ord j).add
      (integrable_epsUtility hw hε.le arrivals ord i)
  rw [← TauCeti.integral_integral_update_pi (fun _ : S => (volume : Measure unitInterval)) j hint]
  have hslice_int : ∀ x : S → unitInterval,
      Integrable (fun y : unitInterval =>
        epsRevenue w ε arrivals ord (Function.update x j y) j +
          epsUtility w ε arrivals ord (Function.update x j y) i) volume := by
    intro x
    have hupd_meas : Measurable (fun y : unitInterval => Function.update x j y) := by
      refine Measurable.of_eval fun k => ?_
      by_cases hk : k = j
      · subst hk
        simp only [Function.update_self]
        exact measurable_id
      · simp [Function.update_of_ne hk]
    have hm : Measurable (fun y : unitInterval =>
        epsRevenue w ε arrivals ord (Function.update x j y) j +
          epsUtility w ε arrivals ord (Function.update x j y) i) :=
      ((measurable_epsRevenue w ε arrivals ord j).add
        (measurable_epsUtility w ε arrivals ord i)).comp hupd_meas
    refine (integrable_const (w j + ∑ k : S, w k)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have hr0 := epsRevenue_nonneg hw ε arrivals ord (Function.update x j y) j
    have hu0 := epsUtility_nonneg hw hε.le arrivals ord (Function.update x j y) i
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hr0 hu0)]
    have hr1 : epsRevenue w ε arrivals ord (Function.update x j y) j ≤ w j := by
      unfold epsRevenue
      split_ifs
      · have hle : Real.exp ((Function.update x j y j : ℝ) - 1 - ε) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [(Function.update x j y j).2.2])
        nlinarith [hw j]
      · exact hw j
    have hu1 : epsUtility w ε arrivals ord (Function.update x j y) i ≤ ∑ k : S, w k := by
      unfold epsUtility
      cases ((epsRankingDet w ε (Function.update x j y) ord).runChoices arrivals)[i.1]'(by
          simp [i.2]) with
      | none => exact Finset.sum_nonneg fun k _ => hw k
      | some a =>
        have h1 : epsScore w ε (Function.update x j y) a ≤ w a := by
          unfold epsScore
          have := Real.exp_pos ((Function.update x j y a : ℝ) - 1 - ε)
          nlinarith [hw a]
        exact h1.trans (Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ a))
    linarith
  have hinner : ∀ x : S → unitInterval,
      (1 - Real.exp (-1) - ε) * w j ≤
        ∫ y : unitInterval,
          (epsRevenue w ε arrivals ord (Function.update x j y) j +
            epsUtility w ε arrivals ord (Function.update x j y) i) ∂volume := by
    intro x
    -- Define `uStar := u_i(G_{-j})`, independent of `y`.
    let uStar : ℝ := epsUtility w ε (deleteOffline j arrivals) ord x ⟨i.1, by simp [i.2]⟩
    have huStar_nonneg : 0 ≤ uStar := epsUtility_nonneg hw hε.le _ ord x _
    -- For every `y`, `u_i(G, update x j y) ≥ uStar`.
    have hu_ge : ∀ y : unitInterval,
        uStar ≤ epsUtility w ε arrivals ord (Function.update x j y) i := by
      intro y
      have h1 := (eps_ranking_minus_j hw hε arrivals ord (Function.update x j y) j).2 i
      have h2 : epsUtility w ε (deleteOffline j arrivals) ord (Function.update x j y)
          ⟨i.1, by simp [i.2]⟩ = uStar := by
        simp only [uStar, epsUtility]
        have hch := epsRankingDet_deleteOffline_update w ε arrivals ord x j y
        cases hc : ((epsRankingDet w ε x ord).runChoices (deleteOffline j arrivals))[i.1]'(by
            simp [i.2]) with
        | none => simp [hch, hc]
        | some a =>
          have haj : a ≠ j := by
            have hmem : (a, ⟨i.1, by simp [i.2]⟩) ∈
                (epsRankingDet w ε x ord).runMatching (deleteOffline j arrivals) :=
              ((epsRankingDet w ε x ord).mem_runMatching_iff _ a _).mpr hc
            have hedge := ((epsRankingDet w ε x ord).isMatching_runMatching _).1 _ hmem
            simp only [graphOfArrivals, deleteOffline, List.getElem_map, decide_eq_true_eq] at hedge
            exact (Finset.mem_erase.mp hedge).1
          simp [hch, hc, epsScore, Function.update_of_ne haj]
      exact h2 ▸ h1
    -- Dominance: if `uStar < w j * (1 - exp (y - 1 - ε))`, then `j` is matched!
    have hdom_rev : ∀ y : unitInterval,
        uStar < w j * (1 - Real.exp ((y : ℝ) - 1 - ε)) →
        epsRevenue w ε arrivals ord (Function.update x j y) j =
          w j * Real.exp ((y : ℝ) - 1 - ε) := by
      intro y hgt
      have hj_matched :
          j ∈ (epsRankingDet w ε (Function.update x j y) ord).matchedLeft arrivals := by
        by_contra hnot
        obtain ⟨_, a, ha, hkey_lt⟩ := rankingByKey_dominance
          (epsPrefKey_injective w ε (Function.update x j y) ord) j arrivals i hji hnot
        have hch := epsRankingDet_deleteOffline_update w ε arrivals ord x j y
        have ha' : ((epsRankingDet w ε x ord).runChoices (deleteOffline j arrivals))[i.1]'(by
            simp [i.2]) = some a := by
          change ((epsRankingDet w ε (Function.update x j y) ord).runChoices
            (deleteOffline j arrivals))[i.1]'(by simp [i.2]) = some a at ha
          simpa only [hch] using ha
        have haj : a ≠ j := by
          have hmem : (a, ⟨i.1, by simp [i.2]⟩) ∈
              (epsRankingDet w ε x ord).runMatching (deleteOffline j arrivals) :=
            ((epsRankingDet w ε x ord).mem_runMatching_iff _ a _).mpr ha'
          have hedge := ((epsRankingDet w ε x ord).isMatching_runMatching _).1 _ hmem
          simp only [graphOfArrivals, deleteOffline, List.getElem_map, decide_eq_true_eq] at hedge
          exact (Finset.mem_erase.mp hedge).1
        have hsc_le : epsScore w ε (Function.update x j y) j ≤
            epsScore w ε (Function.update x j y) a :=
          epsScore_le_of_epsPrefKey_le hkey_lt.le
        have hsc_a : epsScore w ε (Function.update x j y) a = uStar := by
          simp [uStar, epsUtility, ha', epsScore, Function.update_of_ne haj]
        have hsc_j : epsScore w ε (Function.update x j y) j =
            w j * (1 - Real.exp ((y : ℝ) - 1 - ε)) := by
          simp [epsScore, Function.update_self]
        linarith
      simp [epsRevenue, hj_matched, Function.update_self]
    by_cases hwj0 : w j = 0
    · rw [hwj0, mul_zero]
      exact integral_nonneg fun y => add_nonneg
        (epsRevenue_nonneg hw ε arrivals ord _ j)
        (epsUtility_nonneg hw hε.le arrivals ord _ i)
    · have hwj : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hwj0)
      by_cases hcase3 : w j * (1 - Real.exp (-1 - ε)) ≤ uStar
      · -- Case 3: `uStar` alone already exceeds `(1 - 1/e - ε) * w j`.
        have hlb : (1 - Real.exp (-1) - ε) * w j ≤ uStar := by
          have he : Real.exp (-1 - ε) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
          nlinarith [hw j]
        calc (1 - Real.exp (-1) - ε) * w j
            = ∫ _y : unitInterval, (1 - Real.exp (-1) - ε) * w j ∂volume := by simp
          _ ≤ ∫ y : unitInterval,
                (epsRevenue w ε arrivals ord (Function.update x j y) j +
                  epsUtility w ε arrivals ord (Function.update x j y) i) ∂volume :=
              integral_mono (integrable_const _) (hslice_int x) fun y => by
                linarith [epsRevenue_nonneg hw ε arrivals ord (Function.update x j y) j, hu_ge y]
      · push Not at hcase3
        by_cases hcase1 : uStar < w j * (1 - Real.exp (-ε))
        · -- Case 1: `j` is matched for every `y ∈ [0, 1]`.
          have hpt : ∀ y : unitInterval,
              w j * ({y : unitInterval | (y : ℝ) < 1}.indicator
                  (fun y => Real.exp ((y : ℝ) - (1 + ε))) y) ≤
                epsRevenue w ε arrivals ord (Function.update x j y) j +
                  epsUtility w ε arrivals ord (Function.update x j y) i := by
            intro y
            have hy_gt : uStar < w j * (1 - Real.exp ((y : ℝ) - 1 - ε)) := by
              have he : Real.exp ((y : ℝ) - 1 - ε) ≤ Real.exp (-ε) :=
                Real.exp_le_exp.mpr (by linarith [(y : unitInterval).2.2])
              nlinarith [hw j]
            rw [hdom_rev y hy_gt]
            by_cases hy1 : (y : ℝ) < 1
            · simp only [Set.indicator_of_mem (show y ∈ {y : unitInterval | (y : ℝ) < 1} from hy1)]
              have heq : (y : ℝ) - (1 + ε) = (y : ℝ) - 1 - ε := by ring
              rw [heq]
              linarith [hu_ge y]
            · simp only [Set.indicator_of_notMem
                (show y ∉ {y : unitInterval | (y : ℝ) < 1} from hy1), mul_zero]
              linarith [mul_nonneg (hw j) (Real.exp_pos ((y : ℝ) - 1 - ε)).le, hu_ge y]
          have hint_lb : Integrable (fun y : unitInterval =>
              w j * ({y : unitInterval | (y : ℝ) < 1}.indicator
                (fun y => Real.exp ((y : ℝ) - (1 + ε))) y)) volume := by
            have hmeas : MeasurableSet {y : unitInterval | (y : ℝ) < 1} :=
              measurableSet_lt measurable_subtype_coe measurable_const
            have hcont : Continuous (fun y : unitInterval => Real.exp ((y : ℝ) - (1 + ε))) := by
              fun_prop
            exact (hcont.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).indicator hmeas |>.const_mul (w j)
          have hval : ∫ y : unitInterval,
              w j * ({y : unitInterval | (y : ℝ) < 1}.indicator
                (fun y => Real.exp ((y : ℝ) - (1 + ε))) y) ∂volume =
              w j * (Real.exp (1 - (1 + ε)) - Real.exp (-(1 + ε))) := by
            rw [integral_const_mul, integral_unitInterval_indicator_exp (by norm_num) le_rfl]
          have hcalc : (1 - Real.exp (-1) - ε) * w j ≤
              w j * (Real.exp (1 - (1 + ε)) - Real.exp (-(1 + ε))) := by
            have h1 : Real.exp (1 - (1 + ε)) - Real.exp (-(1 + ε)) =
                (1 - Real.exp (-1)) * Real.exp (-ε) := by
              have ha : Real.exp (1 - (1 + ε)) = Real.exp (-ε) := by congr 1; ring
              have hb : Real.exp (-(1 + ε)) = Real.exp (-1) * Real.exp (-ε) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [ha, hb]; ring
            rw [h1]
            have h2 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
            have h3 : 0 < 1 - Real.exp (-1) := by
              have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
              linarith
            have h4 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1 : ℝ)]
            have h5 : (1 - Real.exp (-1)) * (1 - ε) ≤ (1 - Real.exp (-1)) * Real.exp (-ε) :=
              mul_le_mul_of_nonneg_left h2 h3.le
            have h6 : 1 - Real.exp (-1) - ε ≤ (1 - Real.exp (-1)) * (1 - ε) := by nlinarith
            nlinarith [hw j]
          exact hcalc.trans (hval ▸ integral_mono hint_lb (hslice_int x) hpt)
        · -- Case 2: threshold `z = 1 + ε + log (1 - uStar / w j) ∈ (0, 1]`.
          push Not at hcase1
          have hratio_pos : 0 < 1 - uStar / w j := by
            have : uStar / w j < 1 - Real.exp (-1 - ε) := (div_lt_iff₀ hwj).mpr (by linarith)
            linarith [Real.exp_pos (-1 - ε)]
          let z : ℝ := 1 + ε + Real.log (1 - uStar / w j)
          have hz_eq : Real.exp (z - (1 + ε)) = 1 - uStar / w j := by
            have : z - (1 + ε) = Real.log (1 - uStar / w j) := by ring
            rw [this, Real.exp_log hratio_pos]
          have hz0 : 0 ≤ z := by
            have hlt : Real.exp (-1 - ε) < 1 - uStar / w j := by
              have : uStar / w j < 1 - Real.exp (-1 - ε) := (div_lt_iff₀ hwj).mpr (by linarith)
              linarith
            have hlog := Real.log_lt_log (Real.exp_pos (-1 - ε)) hlt
            rw [Real.log_exp] at hlog
            linarith
          have hz1 : z ≤ 1 := by
            have hle : 1 - uStar / w j ≤ Real.exp (-ε) := by
              have : 1 - Real.exp (-ε) ≤ uStar / w j := (le_div_iff₀ hwj).mpr (by linarith)
              linarith
            have hlog := Real.log_le_log hratio_pos hle
            rw [Real.log_exp] at hlog
            linarith
          have hpt : ∀ y : unitInterval,
              w j * ({y : unitInterval | (y : ℝ) < z}.indicator
                  (fun y => Real.exp ((y : ℝ) - (1 + ε))) y) + uStar ≤
                epsRevenue w ε arrivals ord (Function.update x j y) j +
                  epsUtility w ε arrivals ord (Function.update x j y) i := by
            intro y
            by_cases hyz : (y : ℝ) < z
            · have hy_gt : uStar < w j * (1 - Real.exp ((y : ℝ) - 1 - ε)) := by
                have hexp_lt : Real.exp ((y : ℝ) - 1 - ε) < 1 - uStar / w j := by
                  have : (y : ℝ) - 1 - ε < z - (1 + ε) := by linarith
                  rw [← hz_eq]
                  exact Real.exp_lt_exp.mpr this
                have hmul := mul_lt_mul_of_pos_left hexp_lt hwj
                have hsimp : w j * (1 - uStar / w j) = w j - uStar := by
                  field_simp [hwj.ne']
                linarith
              rw [hdom_rev y hy_gt]
              simp only [Set.indicator_of_mem (show y ∈ {y : unitInterval | (y : ℝ) < z} from hyz)]
              have heq : (y : ℝ) - (1 + ε) = (y : ℝ) - 1 - ε := by ring
              rw [heq]
              linarith [hu_ge y]
            · simp only [Set.indicator_of_notMem
                (show y ∉ {y : unitInterval | (y : ℝ) < z} from hyz), mul_zero, zero_add]
              linarith [epsRevenue_nonneg hw ε arrivals ord (Function.update x j y) j, hu_ge y]
          have hint_ind : Integrable (fun y : unitInterval =>
              w j * ({y : unitInterval | (y : ℝ) < z}.indicator
                (fun y => Real.exp ((y : ℝ) - (1 + ε))) y)) volume := by
            have hmeas : MeasurableSet {y : unitInterval | (y : ℝ) < z} :=
              measurableSet_lt measurable_subtype_coe measurable_const
            have hcont : Continuous (fun y : unitInterval => Real.exp ((y : ℝ) - (1 + ε))) := by
              fun_prop
            exact (hcont.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).indicator hmeas |>.const_mul (w j)
          have hval : ∫ y : unitInterval,
              (w j * ({y : unitInterval | (y : ℝ) < z}.indicator
                (fun y => Real.exp ((y : ℝ) - (1 + ε))) y) + uStar) ∂volume =
              w j * (1 - Real.exp (-(1 + ε))) := by
            rw [integral_add hint_ind (integrable_const uStar), integral_const_mul,
              integral_unitInterval_indicator_exp hz0 hz1, hz_eq]
            simp only [integral_const, probReal_univ, one_smul]
            have hsimp : w j * (1 - uStar / w j) = w j - uStar := by field_simp [hwj.ne']
            linarith [show w j * (1 - uStar / w j - Real.exp (-(1 + ε))) =
              w j * (1 - uStar / w j) - w j * Real.exp (-(1 + ε)) by ring]
          have hcalc : (1 - Real.exp (-1) - ε) * w j ≤ w j * (1 - Real.exp (-(1 + ε))) := by
            have he : Real.exp (-(1 + ε)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
            nlinarith [hw j]
          exact hcalc.trans
            (hval ▸ integral_mono (hint_ind.add (integrable_const uStar)) (hslice_int x) hpt)
  have houter_int : Integrable (fun x : S → unitInterval =>
      ∫ y : unitInterval,
        (epsRevenue w ε arrivals ord (Function.update x j y) j +
          epsUtility w ε arrivals ord (Function.update x j y) i) ∂volume) (uniformCube S) := by
    have hmp := TauCeti.measurePreserving_update_prod_pi
      (fun _ : S => (volume : Measure unitInterval)) j
    exact (hmp.integrable_comp_of_integrable hint).integral_prod_left
  calc (1 - Real.exp (-1) - ε) * w j
      = ∫ _x : S → unitInterval, (1 - Real.exp (-1) - ε) * w j ∂uniformCube S := by simp
    _ ≤ ∫ x : S → unitInterval,
          (∫ y : unitInterval,
            (epsRevenue w ε arrivals ord (Function.update x j y) j +
              epsUtility w ε arrivals ord (Function.update x j y) i) ∂volume) ∂uniformCube S :=
        integral_mono (integrable_const _) houter_int hinner

/-- **Lemma `lem:ranking_competitive` (`main.tex:448–461`):**
for any `ε > 0`, `ε-RANKING` is `(1 - 1/e - ε)`-competitive in expectation on every vertex-weighted
online bipartite matching instance. -/
theorem eps_ranking_competitive {w : S → ℝ} (hw : ∀ k, 0 ≤ w k) {ε : ℝ} (hε : 0 < ε)
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    {M : Finset (S × Fin arrivals.length)} (hM : IsMatching (graphOfArrivals arrivals) M) :
    (1 - Real.exp (-1) - ε) * matchingWeight w M ≤
      ∫ x, epsRankingWeight w ε arrivals ord x ∂uniformCube S := by
  have hint_r : ∀ j : S, Integrable (fun x => epsRevenue w ε arrivals ord x j) (uniformCube S) :=
    fun j => integrable_epsRevenue hw hε.le arrivals ord j
  have hint_u : ∀ i : Fin arrivals.length,
      Integrable (fun x => epsUtility w ε arrivals ord x i) (uniformCube S) :=
    fun i => integrable_epsUtility hw hε.le arrivals ord i
  have hint_w : Integrable (epsRankingWeight w ε arrivals ord) (uniformCube S) := by
    have heq : epsRankingWeight w ε arrivals ord = fun x =>
        (∑ j : S, epsRevenue w ε arrivals ord x j) +
          (∑ i : Fin arrivals.length, epsUtility w ε arrivals ord x i) := by
      funext x
      exact (sum_epsRevenue_add_sum_epsUtility_eq_weight w ε arrivals ord x).symm
    rw [heq]
    exact (integrable_finsetSum _ fun j _ => hint_r j).add
      (integrable_finsetSum _ fun i _ => hint_u i)
  have hpt_le : ∀ x : S → unitInterval,
      ∑ e ∈ M, (epsRevenue w ε arrivals ord x e.1 + epsUtility w ε arrivals ord x e.2) ≤
        epsRankingWeight w ε arrivals ord x := by
    intro x
    rw [← sum_epsRevenue_add_sum_epsUtility_eq_weight, Finset.sum_add_distrib]
    have hL : ∑ e ∈ M, epsRevenue w ε arrivals ord x e.1 ≤
        ∑ j : S, epsRevenue w ε arrivals ord x j := by
      have hinj : Set.InjOn Prod.fst (M : Set (S × Fin arrivals.length)) := by
        intro ⟨u₁, i₁⟩ h₁ ⟨u₂, i₂⟩ h₂ (hu : u₁ = u₂)
        subst hu
        exact Prod.ext rfl (hM.2.1 u₁ i₁ i₂ h₁ h₂)
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => epsRevenue_nonneg hw ε arrivals ord x j
    have hR : ∑ e ∈ M, epsUtility w ε arrivals ord x e.2 ≤
        ∑ i : Fin arrivals.length, epsUtility w ε arrivals ord x i := by
      have hinj : Set.InjOn Prod.snd (M : Set (S × Fin arrivals.length)) := by
        intro ⟨u₁, i₁⟩ h₁ ⟨u₂, i₂⟩ h₂ (hi : i₁ = i₂)
        subst hi
        exact Prod.ext (hM.2.2 u₁ u₂ i₁ h₁ h₂) rfl
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => epsUtility_nonneg hw hε.le arrivals ord x i
    linarith
  have hint_M : Integrable (fun x =>
      ∑ e ∈ M, (epsRevenue w ε arrivals ord x e.1 + epsUtility w ε arrivals ord x e.2))
      (uniformCube S) :=
    integrable_finsetSum M fun e _ => (hint_r e.1).add (hint_u e.2)
  calc (1 - Real.exp (-1) - ε) * matchingWeight w M
      = ∑ e ∈ M, (1 - Real.exp (-1) - ε) * w e.1 := by
        rw [matchingWeight, Finset.mul_sum]
    _ ≤ ∑ e ∈ M, ∫ x, (epsRevenue w ε arrivals ord x e.1 + epsUtility w ε arrivals ord x e.2)
          ∂uniformCube S := by
        refine Finset.sum_le_sum fun ⟨j, i⟩ hji => ?_
        have hmem : j ∈ arrivals[i.1] := by simpa [graphOfArrivals] using hM.1 (j, i) hji
        exact eps_dual_feasible hw hε arrivals ord j i hmem
    _ = ∫ x, (∑ e ∈ M, (epsRevenue w ε arrivals ord x e.1 + epsUtility w ε arrivals ord x e.2))
          ∂uniformCube S :=
        (integral_finsetSum M fun e _ => (hint_r e.1).add (hint_u e.2)).symm
    _ ≤ ∫ x, epsRankingWeight w ε arrivals ord x ∂uniformCube S :=
        integral_mono hint_M hint_w hpt_le

/-- **Theorem `thm:ovwbm_concentration` (`main.tex:132–141`, proof `main.tex:465–474`):**
for any `α > 0`, the `(α / 2)-RANKING` algorithm satisfies that for every vertex-weighted bipartite
matching instance `(S, arrivals, w)` (with `w_j ≥ 0` and `‖w‖_2^2 = ∑ w_j^2 > 0`) and every
matching `M*`,
`P[w(M) < (1 - 1/e - α) * w(M*)] < exp (-(1/50) * α^4 * w(M*)^2 / ‖w‖_2^2)`. -/
theorem ovwbm_concentration {α : ℝ} (hα : 0 < α)
    {w : S → ℝ} (hw : ∀ j, 0 ≤ w j) (hwnz : 0 < ∑ j : S, w j ^ 2)
    (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
    {M : Finset (S × Fin arrivals.length)} (hM : IsMatching (graphOfArrivals arrivals) M) :
    (uniformCube S).real
        {x | epsRankingWeight w (α / 2) arrivals ord x <
          (1 - Real.exp (-1) - α) * matchingWeight w M} <
      Real.exp (-(1 / 50 : ℝ) * α ^ 4 * (matchingWeight w M ^ 2 / ∑ j : S, w j ^ 2)) := by
  by_cases htriv : (1 - Real.exp (-1) - α) * matchingWeight w M ≤ 0
  · have hempty :
        {x : S → unitInterval |
          epsRankingWeight w (α / 2) arrivals ord x <
            (1 - Real.exp (-1) - α) * matchingWeight w M} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact htriv.trans (matchingWeight_nonneg hw _)
    rw [hempty, measureReal_empty]
    exact Real.exp_pos _
  · push Not at htriv
    have hMpos : 0 < matchingWeight w M := by
      by_contra hle
      push Not at hle
      have h0 : matchingWeight w M = 0 := le_antisymm hle (matchingWeight_nonneg hw M)
      rw [h0, mul_zero] at htriv
      exact lt_irrefl 0 htriv
    have hα_lt_one : α < 1 := by
      have hfactor : 0 < 1 - Real.exp (-1) - α := pos_of_mul_pos_left htriv hMpos.le
      linarith [Real.exp_pos (-1 : ℝ)]
    have hε : 0 < α / 2 := half_pos hα
    have hE := eps_ranking_competitive hw hε arrivals ord hM
    have hsub :
        {x : S → unitInterval |
          epsRankingWeight w (α / 2) arrivals ord x <
            (1 - Real.exp (-1) - α) * matchingWeight w M} ⊆
        {x : S → unitInterval |
          epsRankingWeight w (α / 2) arrivals ord x <
            (∫ y, epsRankingWeight w (α / 2) arrivals ord y ∂uniformCube S) -
              (α / 2) * matchingWeight w M} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      linarith
    have hmono := measureReal_mono (μ := uniformCube S) hsub
    let c : S → ℝ := fun j => (1 + 2 / (α / 2)) * w j
    have hc_nonneg : ∀ j : S, 0 ≤ c j := fun j =>
      mul_nonneg (by positivity) (hw j)
    have hfac_eq : (1 + 2 / (α / 2)) = (α + 4) / α := by
      field_simp [hα.ne']
      ring
    have hc_sum : ∑ j : S, c j ^ 2 = ((α + 4) / α) ^ 2 * ∑ j : S, w j ^ 2 := by
      simp only [c, hfac_eq, mul_pow, ← Finset.mul_sum]
    have hc_pos : 0 < ∑ j : S, c j ^ 2 := by
      rw [hc_sum]
      exact mul_pos (sq_pos_of_pos (div_pos (by linarith) hα)) hwnz
    have hmc := mcdiarmid_lower_tail (epsRankingWeight w (α / 2) arrivals ord)
      (measurable_epsRankingWeight w (α / 2) arrivals ord) c hc_nonneg hc_pos
      (fun x j θ => by
        rw [abs_sub_comm]
        exact eps_bounded_diffs hw hε arrivals ord x j θ)
      (mul_pos hε hMpos)
    have hexp_le :
        -2 * ((α / 2) * matchingWeight w M) ^ 2 / ∑ j : S, c j ^ 2 ≤
          -(1 / 50 : ℝ) * α ^ 4 * (matchingWeight w M ^ 2 / ∑ j : S, w j ^ 2) := by
      rw [hc_sum]
      have hden1 : 0 < ((α + 4) / α) ^ 2 * ∑ j : S, w j ^ 2 :=
        mul_pos (sq_pos_of_pos (div_pos (by linarith) hα)) hwnz
      have hleft :
          -2 * ((α / 2) * matchingWeight w M) ^ 2 /
              (((α + 4) / α) ^ 2 * ∑ j : S, w j ^ 2) =
            -(α ^ 4 / (2 * (α + 4) ^ 2)) * (matchingWeight w M ^ 2 / ∑ j : S, w j ^ 2) := by
        have ha4 : α + 4 ≠ 0 := by linarith
        field_simp [hα.ne', ha4, hwnz.ne']
      rw [hleft]
      have h50 : (1 / 50 : ℝ) * α ^ 4 ≤ α ^ 4 / (2 * (α + 4) ^ 2) := by
        have hsq : 2 * (α + 4) ^ 2 ≤ 50 := by nlinarith
        have hpos : 0 < 2 * (α + 4) ^ 2 := by positivity
        rw [le_div_iff₀ hpos]
        nlinarith [pow_nonneg hα.le 4]
      have hratio_nn : 0 ≤ matchingWeight w M ^ 2 / ∑ j : S, w j ^ 2 :=
        div_nonneg (sq_nonneg _) hwnz.le
      nlinarith
    exact hmono.trans_lt (hmc.trans_le (Real.exp_le_exp.mpr hexp_le))

/-- Existential form of Theorem `thm:ovwbm_concentration` (`main.tex:132–141`): for any `α > 0`,
there exists a parameter `ε > 0` (namely `ε = α / 2`) such that `ε-RANKING` achieves the
concentration bound across all vertex-weighted bipartite matching instances. -/
theorem exists_ovwbm_concentration.{u} {α : ℝ} (hα : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S]
        (w : S → ℝ) (_ : ∀ j, 0 ≤ w j) (_ : 0 < ∑ j : S, w j ^ 2)
        (arrivals : List (Finset S)) (ord : S ≃ Fin (Fintype.card S))
        (M : Finset (S × Fin arrivals.length)) (_ : IsMatching (graphOfArrivals arrivals) M),
        (uniformCube S).real
            {x | epsRankingWeight w ε arrivals ord x <
              (1 - Real.exp (-1) - α) * matchingWeight w M} <
          Real.exp (-(1 / 50 : ℝ) * α ^ 4 * (matchingWeight w M ^ 2 / ∑ j : S, w j ^ 2)) :=
  ⟨α / 2, half_pos hα, fun _ _ _ _ hw hwnz arrivals ord _ hM =>
    ovwbm_concentration hα hw hwnz arrivals ord hM⟩

/-- Concrete non-vacuity witness for `ovwbm_concentration` on a weighted `2 × 2` bipartite graph. -/
theorem ovwbm_concentration_witness :
    ∃ (w : Fin 2 → ℝ) (arrivals : List (Finset (Fin 2)))
      (M : Finset (Fin 2 × Fin arrivals.length)),
      (∀ j, 0 ≤ w j) ∧ 0 < ∑ j : Fin 2, w j ^ 2 ∧
      IsMatching (graphOfArrivals arrivals) M ∧ matchingWeight w M = 3 ∧
      (uniformCube (Fin 2)).real
          {x | epsRankingWeight w ((1 / 4 : ℝ) / 2) arrivals (Equiv.refl (Fin 2)) x <
            (1 - Real.exp (-1) - (1 / 4 : ℝ)) * matchingWeight w M} <
        Real.exp (-(1 / 50 : ℝ) * (1 / 4 : ℝ) ^ 4 *
          (matchingWeight w M ^ 2 / ∑ j : Fin 2, w j ^ 2)) := by
  let w : Fin 2 → ℝ := ![1, 2]
  let arrivals : List (Finset (Fin 2)) := [{0, 1}, {0, 1}]
  let M : Finset (Fin 2 × Fin arrivals.length) := {(0, ⟨0, by decide⟩), (1, ⟨1, by decide⟩)}
  have hw : ∀ j, 0 ≤ w j := fun j => by fin_cases j <;> norm_num [w]
  have hwnz : 0 < ∑ j : Fin 2, w j ^ 2 := by
    simp [Fin.sum_univ_two, w]
    norm_num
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
  have hMw : matchingWeight w M = 3 := by
    simp [matchingWeight, M, w]
    norm_num
  exact ⟨w, arrivals, M, hw, hwnz, hM, hMw,
    ovwbm_concentration (by norm_num) hw hwnz arrivals (Equiv.refl (Fin 2)) hM⟩

end WeightedConcentration

end Papers.arxiv_2112_07228
