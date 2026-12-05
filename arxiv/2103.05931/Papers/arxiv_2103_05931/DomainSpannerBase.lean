module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.DomainPieceDecomp
public import Papers.arxiv_2103_05931.SSPD

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Polygon.Simple

/-!
# Shared SSPD Stretch, Boundary-Isolation Helpers, and Algorithm 3 Counterexample

This module provides shared foundations for `PolygonalDomainSpanner.lean` (Lemma 3 / Theorem 3)
and `TerrainSpanner.lean` (Lemma 5 / Theorem 6):

1. `metric_geodesic_sspd_stretch`: general metric-space `(6 + ε)` stretch lemma for Algorithm 2
   (`includeEdgesUsingSSPD`) on an `(8 / ε)`-SSPD along any isometric separator curve.
2. `literal_algo3_separator_drop_counterexample`: concrete `0`-sorry counterexample showing that
   dropping separator pieces `R` in literal Algorithm 3 (`main.tex` lines 517–527) fails to
   preserve `(6 + ε)` stretch when points lie inside a single separator polygon `r ∈ R`.
3. `domainDepthBound`, portal/subregion geodesic comparison lemmas, boundary-isolation curve
   trapping lemmas, and the concrete 1-hole polygonal domain construction
   `exists_triangleWithHole_domain`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_05931

/-! ### 1. General Metric-Space `(6 + ε)` SSPD Stretch Lemma -/

section MetricSSPDStretch

/-- **General Metric-Space `(6 + ε)` SSPD Stretch Lemma** (underlying both Lemma 3 `lem17`,
`main.tex` lines 555–645, and Lemma 5, `main.tex` lines 888–900):
let `(α, d)` be a symmetric metric space, `S : Finset α`, `w : ↥S → ℝ` nonnegative, `proj : ↥S → α`
and `coord : ↥S → ℝ` such that `d (proj x) (proj y) = |coord x - coord y|` for all `x, y : ↥S`.
Let `𝒮` be an `(8 / ε)`-SSPD of `(coord, Finset.univ)` (`0 < ε`), and let
`G := includeEdgesUsingSSPD k (fun x ↦ w x + d x.1 (proj x)) 𝒮`.
Then for every fault set `F` (`F.card ≤ k`), distinct surviving vertices `p, q ∈ Fᶜ`, and separator
point `r : α` satisfying `d p r + d r q = d p q`, `d p (proj p) ≤ d p r`, and
`d q (proj q) ≤ d q r`, the pair `(p, q)` is connected in `G.induce Fᶜ` with weighted distance at
most `(6 + ε) * d_w(p, q)` (in fact `(5 + ε) * d_w(p, q)`). -/
theorem metric_geodesic_sspd_stretch {α : Type*} {d : α → α → ℝ}
    (_hd_self : ∀ x, d x x = 0)
    (hd_nn : ∀ x y, 0 ≤ d x y)
    (hd_sym : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    {S : Finset α} {w : ↥S → ℝ} (hw : ∀ x : ↥S, 0 ≤ w x)
    {proj : ↥S → α} {coord : ↥S → ℝ}
    (hiso : ∀ x y : ↥S, d (proj x) (proj y) = |coord x - coord y|)
    {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {𝒮 : List (Finset ↥S × Finset ↥S)}
    (hSSPD : IsSSPD coord Finset.univ (8 / ε) 𝒮)
    {F : Finset ↥S} (hF : F.card ≤ k)
    {p q : ↥(F : Set ↥S)ᶜ} (hpq : p ≠ q)
    {r : α} (hr_geo : d p.1.1 r + d r q.1.1 = d p.1.1 q.1.1)
    (hproj_p : d p.1.1 (proj p.1) ≤ d p.1.1 r)
    (hproj_q : d q.1.1 (proj q.1) ≤ d q.1.1 r) :
    let dS : ↥S → ↥S → ℝ := fun a b ↦ d a.1 b.1
    let w' : ↥S → ℝ := fun x ↦ w x + d x.1 (proj x)
    let G := includeEdgesUsingSSPD k w' 𝒮
    (G.induce (F : Set ↥S)ᶜ).Reachable p q ∧
      graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
        (weightedPointDist (fun a b : ↥(F : Set ↥S)ᶜ ↦ dS a.1 b.1) (fun a ↦ w a.1)) p q ≤
        (6 + ε) * weightedPointDist dS w p.1 q.1 := by
  classical
  intro dS w' G
  have hdS_nn : ∀ a b : ↥S, 0 ≤ dS a b := fun a b ↦ hd_nn a.1 b.1
  have horiented : ∀ (a b : ↥(F : Set ↥S)ᶜ) (hab : a ≠ b) (pair : Finset ↥S × Finset ↥S),
      pair ∈ 𝒮 → a.1 ∈ pair.1 → b.1 ∈ pair.2 →
      d a.1.1 r + d r b.1.1 = d a.1.1 b.1.1 →
      d a.1.1 (proj a.1) ≤ d a.1.1 r →
      d b.1.1 (proj b.1) ≤ d b.1.1 r →
      (G.induce (F : Set ↥S)ᶜ).Reachable a b ∧
        graphWeightedDist (G.induce (F : Set ↥S)ᶜ)
          (weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1)) a b ≤
          (6 + ε) * weightedPointDist dS w a.1 b.1 := by
    intro a b hab pair hpair haA hbB hr_ab hpa hpb
    have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    rcases includeEdgesUsingSSPD_exists_surviving_hop (k := k) (w' := w') hpair haA hbB hab' hF
      with hadj | ⟨c, hcA, hcF, hca, hcb, hwc, hac, hcb_adj⟩
    · obtain ⟨hreach, hle⟩ := weightedDist_induce_le_one_hop hdS_nn hw (F := F) (p := a) (q := b)
        hadj
      refine ⟨hreach, hle.trans ?_⟩
      have hdw_nn : 0 ≤ weightedPointDist dS w a.1 b.1 :=
        weightedPointDist_nonneg hdS_nn hw a.1 b.1
      nlinarith
    · let c' : ↥(F : Set ↥S)ᶜ := ⟨c, hcF⟩
      obtain ⟨hreach, hle⟩ :=
        weightedDist_induce_le_two_hop hdS_nn hw (F := F) (p := a) (c := c') (q := b) hac hcb_adj
      refine ⟨hreach, hle.trans ?_⟩
      have hca' : a.1 ≠ c := hca.symm
      rw [weightedPointDist_of_ne hca', weightedPointDist_of_ne hcb, weightedPointDist_of_ne hab']
      have htri_ac : d a.1.1 c.1 ≤
          d a.1.1 (proj a.1) + |coord a.1 - coord c| + d c.1 (proj c) := by
        have h1 := hd_tri a.1.1 (proj a.1) c.1
        have h2 := hd_tri (proj a.1) (proj c) c.1
        rw [hiso a.1 c, hd_sym (proj c) c.1] at h2
        linarith
      have htri_cb : d c.1 b.1.1 ≤
          d c.1 (proj c) + |coord c - coord b.1| + d b.1.1 (proj b.1) := by
        have h1 := hd_tri c.1 (proj c) b.1.1
        have h2 := hd_tri (proj c) (proj b.1) b.1.1
        rw [hiso c b.1, hd_sym (proj b.1) b.1.1] at h2
        linarith
      have hsum_proj : d a.1.1 (proj a.1) + d b.1.1 (proj b.1) ≤ d a.1.1 b.1.1 := by
        rw [hd_sym b.1.1 r] at hpb
        linarith
      have hcoord_ab : |coord a.1 - coord b.1| ≤ 2 * d a.1.1 b.1.1 := by
        rw [← hiso a.1 b.1]
        have h1 := hd_tri (proj a.1) a.1.1 (proj b.1)
        have h2 := hd_tri a.1.1 b.1.1 (proj b.1)
        rw [hd_sym (proj a.1) a.1.1] at h1
        linarith
      have hsspd_ac : |coord a.1 - coord c| ≤ (ε / 4) * |coord a.1 - coord b.1| := by
        have hs_pos : (0 : ℝ) < 8 / ε := by positivity
        have h := hSSPD.diam_le_two_div_s hs_pos hpair haA hcA hbB
        have hfrac : 2 / (8 / ε) = ε / 4 := by field_simp; ring
        rwa [hfrac] at h
      have hcoord_ac : |coord a.1 - coord c| ≤ (ε / 2) * d a.1.1 b.1.1 := by
        nlinarith [abs_nonneg (coord a.1 - coord b.1)]
      have hcoord_cb : |coord c - coord b.1| ≤ (2 + ε / 2) * d a.1.1 b.1.1 := by
        have h1 : |coord c - coord b.1| ≤ |coord c - coord a.1| + |coord a.1 - coord b.1| :=
          abs_sub_le _ _ _
        rw [abs_sub_comm (coord c) (coord a.1)] at h1
        linarith
      have hwc' : w c + d c.1 (proj c) ≤ w a.1 + d a.1.1 (proj a.1) := hwc
      have hda_le : d a.1.1 (proj a.1) ≤ d a.1.1 b.1.1 := by
        linarith [hd_nn b.1.1 (proj b.1)]
      have hwa := hw a.1
      have hwb := hw b.1
      have hdab_nn := hd_nn a.1.1 b.1.1
      change w a.1 + d a.1.1 c.1 + w c + (w c + d c.1 b.1.1 + w b.1) ≤
        (6 + ε) * (w a.1 + d a.1.1 b.1.1 + w b.1)
      nlinarith
  have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  obtain ⟨pair, hpair, hcov⟩ := hSSPD.covers p.1 (Finset.mem_univ _) q.1 (Finset.mem_univ _) hpq'
  rcases hcov with ⟨hpA, hqB⟩ | ⟨hqA, hpB⟩
  · exact horiented p q hpq pair hpair hpA hqB hr_geo hproj_p hproj_q
  · have hr_qp : d q.1.1 r + d r p.1.1 = d q.1.1 p.1.1 := by
      rw [hd_sym q.1.1 r, hd_sym r p.1.1, hd_sym q.1.1 p.1.1, add_comm]
      exact hr_geo
    obtain ⟨hreach, hle⟩ := horiented q p hpq.symm pair hpair hqA hpB hr_qp hproj_q hproj_p
    have hew_sym : ∀ a b : ↥(F : Set ↥S)ᶜ,
        weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1) a b =
        weightedPointDist (fun x y : ↥(F : Set ↥S)ᶜ ↦ dS x.1 y.1) (fun x ↦ w x.1) b a :=
      fun a b ↦ weightedPointDist_symm (fun x y ↦ hd_sym x.1.1 y.1.1) (fun x ↦ w x.1) a b
    refine ⟨hreach.symm, ?_⟩
    rw [graphWeightedDist_comm hew_sym p q,
      weightedPointDist_symm (fun x y ↦ hd_sym x.1 y.1) w p.1 q.1]
    exact hle

end MetricSSPDStretch

/-! ### 2. Counterexample to Literal Algorithm 3 Dropping Separator Pieces `R` -/

section Algo3Counterexample

/-- **Counterexample to literal Algorithm 3 dropping separator pieces `R`** (`main.tex` lines
517–527): on three zero-weight points `p = (0, 0)`, `q = (0, 1)`, `c = (99, 0)` lying inside a
single convex separator piece to the left of a vertical portal `x = 100`, with `k = 0` and `ε = 1`,
projections onto `x = 100` have `y`-coordinates `0, 1, 0` (`p_ℓ = c_ℓ`) and portal weights
`100, 100, 1`. If an `(8 / ε)`-SSPD `𝒮` uses the pair `({p, c}, {q})` (and no direct pair
separating `p` and `q` with `|A| = 1`), Algorithm 2 connects `p` and `q` only via `c`, giving
shortest-path length `≥ 198 > (6 + 1) * dist p q = 7`. Thus Algorithm 3 must also process each
separator piece `r ∈ R` via Algorithm 1 (matching Lemma 3 Case (1), `main.tex` line 541). -/
theorem literal_algo3_separator_drop_counterexample :
    ∃ (pts : Fin 3 → ℂ) (𝒮 : List (Finset (Fin 3) × Finset (Fin 3))),
      let coord : Fin 3 → ℝ := fun i ↦ (pts i).im
      let w' : Fin 3 → ℝ := fun i ↦ |100 - (pts i).re|
      let G := includeEdgesUsingSSPD 0 w' 𝒮
      IsSSPD coord Finset.univ 8 𝒮 ∧
      dist (pts 0) (pts 1) = 1 ∧
      ¬ G.Adj 0 1 ∧
      ∀ p : G.Walk 0 1,
        (6 + 1 : ℝ) * dist (pts 0) (pts 1) <
          walkWeight (fun a b : Fin 3 ↦ dist (pts a) (pts b)) p := by
  classical
  let pts : Fin 3 → ℂ := ![(0 : ℂ), Complex.I, (99 : ℂ)]
  let coord : Fin 3 → ℝ := fun i ↦ (pts i).im
  let w' : Fin 3 → ℝ := fun i ↦ |100 - (pts i).re|
  let pair1 : Finset (Fin 3) × Finset (Fin 3) := ({(0 : Fin 3), 2}, {1})
  let pair2 : Finset (Fin 3) × Finset (Fin 3) := ({(0 : Fin 3)}, {2})
  let 𝒮 : List (Finset (Fin 3) × Finset (Fin 3)) := [pair1, pair2]
  have hcoord0 : coord 0 = 0 := by simp [coord, pts]
  have hcoord1 : coord 1 = 1 := by simp [coord, pts]
  have hcoord2 : coord 2 = 0 := by simp [coord, pts]
  have hrad_02 : realRadius coord {(0 : Fin 3), 2} = 0 := by
    have hne : ({(0 : Fin 3), 2} : Finset (Fin 3)).Nonempty := ⟨0, by simp⟩
    rw [realRadius_of_nonempty coord hne]
    have hsup : ({(0 : Fin 3), 2} : Finset (Fin 3)).sup' hne coord = 0 := by
      apply le_antisymm
      · refine Finset.sup'_le hne _ fun x hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hcoord0, hcoord2]
      · exact hcoord0 ▸ Finset.le_sup' coord (by simp : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
    have hinf : ({(0 : Fin 3), 2} : Finset (Fin 3)).inf' hne coord = 0 := by
      apply le_antisymm
      · exact hcoord0 ▸ Finset.inf'_le coord (by simp : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
      · refine Finset.le_inf' hne _ fun x hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [hcoord0, hcoord2]
    linarith
  have hrad_0 : realRadius coord {(0 : Fin 3)} = 0 := by
    have hne : ({(0 : Fin 3)} : Finset (Fin 3)).Nonempty := ⟨0, by simp⟩
    rw [realRadius_of_nonempty coord hne]; simp
  have hSSPD : IsSSPD coord Finset.univ 8 𝒮 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp only [𝒮, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by simp [pair1, pair2], Finset.subset_univ _⟩
    · intro p hp; simp only [𝒮, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by simp [pair1, pair2], Finset.subset_univ _⟩
    · intro p hp; simp only [𝒮, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp only [pair1]; rw [hrad_02]; exact realRadius_nonneg coord _
      · dsimp only [pair2]; rw [hrad_0]; exact realRadius_nonneg coord _
    · intro p hp; simp only [𝒮, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp only [pair1]; rw [hrad_02, mul_zero]; exact realIntervalDist_nonneg coord _ _
      · dsimp only [pair2]; rw [hrad_0, mul_zero]; exact realIntervalDist_nonneg coord _ _
    · intro a _ b _ hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact ⟨pair1, by simp [𝒮], Or.inl ⟨by simp [pair1], by simp [pair1]⟩⟩
      · exact ⟨pair2, by simp [𝒮], Or.inl ⟨by simp [pair2], by simp [pair2]⟩⟩
      · exact ⟨pair1, by simp [𝒮], Or.inr ⟨by simp [pair1], by simp [pair1]⟩⟩
      · exact (hab rfl).elim
      · exact ⟨pair1, by simp [𝒮], Or.inr ⟨by simp [pair1], by simp [pair1]⟩⟩
      · exact ⟨pair2, by simp [𝒮], Or.inr ⟨by simp [pair2], by simp [pair2]⟩⟩
      · exact ⟨pair1, by simp [𝒮], Or.inl ⟨by simp [pair1], by simp [pair1]⟩⟩
      · exact (hab rfl).elim
  have hdist01 : dist (pts 0) (pts 1) = 1 := by
    rw [Complex.dist_eq]; simp [pts]
  have hdist02 : dist (pts 0) (pts 2) = 99 := by
    rw [Complex.dist_eq]; simp [pts]
  have hdist21 : 99 ≤ dist (pts 2) (pts 1) := by
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    have hre : (pts 2 - pts 1).re = 99 := by simp [pts]
    have him : (pts 2 - pts 1).im = -1 := by simp [pts]
    rw [hre, him]
    have : (99 : ℝ) ^ 2 ≤ 99 * 99 + (-1) * (-1) := by norm_num
    calc (99 : ℝ) = Real.sqrt ((99 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (99 * 99 + (-1) * (-1)) := Real.sqrt_le_sqrt this
  have hw0 : w' 0 = 100 := by simp [w', pts]
  have hw2 : w' 2 = 1 := by simp [w', pts]; norm_num
  have hsel : selectMinWeighted w' {(0 : Fin 3), 2} 1 = {2} := by
    have hcard : (selectMinWeighted w' {(0 : Fin 3), 2} 1).card = 1 := by
      rw [card_selectMinWeighted]
      have : ({(0 : Fin 3), 2} : Finset (Fin 3)).card = 2 := by decide
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hx_mem : x ∈ selectMinWeighted w' {(0 : Fin 3), 2} 1 := by rw [hx]; simp
    have hx_sub : x ∈ ({(0 : Fin 3), 2} : Finset (Fin 3)) :=
      selectMinWeighted_subset w' _ 1 hx_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_sub
    rcases hx_sub with rfl | rfl
    · exfalso
      have h2_not : (2 : Fin 3) ∉ selectMinWeighted w' {(0 : Fin 3), 2} 1 := by
        rw [hx]; simp
      have hle := selectMinWeighted_le hx_mem (by simp : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
        h2_not
      linarith
    · exact hx
  have hnot01 : ¬ (includeEdgesUsingSSPD 0 w' 𝒮).Adj 0 1 := by
    intro hadj
    rw [includeEdgesUsingSSPD_cons, includeEdgesUsingSSPD_cons, includeEdgesUsingSSPD_nil,
      sup_bot_eq] at hadj
    rcases hadj with h1 | h2
    · have hge : 0 + 1 ≤ pair1.1.card := by decide
      rw [pairEdgesSSPD_of_ge hge, SimpleGraph.fromRel_adj] at h1
      dsimp only [pair1] at h1
      rw [hsel] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
    · have hge : 0 + 1 ≤ pair2.1.card := by decide
      rw [pairEdgesSSPD_of_ge hge, SimpleGraph.fromRel_adj] at h2
      have hsub : selectMinWeighted w' pair2.1 1 ⊆ pair2.1 :=
        selectMinWeighted_subset w' pair2.1 1
      rcases h2.2 with ⟨h | h, h'⟩ | ⟨h | h, h'⟩
      · have := hsub h'; simp [pair2] at this
      · simp [pair2] at h
      · simp [pair2] at h
      · simp [pair2] at h
  refine ⟨pts, 𝒮, hSSPD, hdist01, hnot01, fun walk ↦ ?_⟩
  have hwalk_gt : ∀ (u v : Fin 3) (w : (includeEdgesUsingSSPD 0 w' 𝒮).Walk u v),
      u = 0 → v = 1 →
      (6 + 1 : ℝ) * dist (pts 0) (pts 1) <
        walkWeight (fun a b : Fin 3 ↦ dist (pts a) (pts b)) w := by
    intro u v w hu hv
    cases w with
    | nil => exact absurd (hu.symm.trans hv) (by decide)
    | @cons _ b _ hab rest =>
      subst hu hv
      have hb_ne0 : b ≠ 0 := (includeEdgesUsingSSPD 0 w' 𝒮).ne_of_adj hab |>.symm
      have hb_ne1 : b ≠ 1 := fun h ↦ hnot01 (h ▸ hab)
      have hb2 : b = 2 := by fin_cases b <;> first | rfl | contradiction
      subst hb2
      have htri_walk : ∀ {a b : Fin 3} (q : (includeEdgesUsingSSPD 0 w' 𝒮).Walk a b),
          dist (pts a) (pts b) ≤
            walkWeight (fun x y : Fin 3 ↦ dist (pts x) (pts y)) q := by
        intro a b q
        induction q with
        | nil => simp [walkWeight_nil]
        | @cons x y z _ q' ih =>
          rw [walkWeight_cons]
          exact (dist_triangle (pts x) (pts y) (pts z)).trans (add_le_add le_rfl ih)
      have hrest_ge := htri_walk rest
      rw [walkWeight_cons, hdist02, hdist01]
      linarith
  exact hwalk_gt 0 1 walk rfl rfl

end Algo3Counterexample

/-! ### 3. Depth Bounds, Portal Geodesics, and Boundary-Isolation Trapping -/

section DomainSpannerHelpers

/-- Logarithmic recursion-depth bound `log(n) / log(3/2) + 1` for balanced `2/3`-separator
recursion. -/
noncomputable def domainDepthBound (n : ℕ) : ℝ :=
  Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) + 1

/-- `domainDepthBound n` is nonnegative for every `n : ℕ`. -/
theorem domainDepthBound_nonneg (n : ℕ) : 0 ≤ domainDepthBound n := by
  unfold domainDepthBound
  by_cases h0 : n = 0
  · simp [h0]
  · have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn
    have h2 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    positivity

/-- Dropping by a factor of `2 / 3` decreases `domainDepthBound` by at least `1`. -/
theorem domainDepthBound_two_thirds_le {m n : ℕ} (hm : 1 ≤ m)
    (hfrac : (m : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ)) :
    domainDepthBound m ≤ domainDepthBound n - 1 := by
  unfold domainDepthBound
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hmul : (m : ℝ) * (3 / 2 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog_le : Real.log ((m : ℝ) * (3 / 2 : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hmul
  rw [Real.log_mul hm_pos.ne' (by norm_num)] at hlog_le
  have hdiv : (Real.log (m : ℝ) + Real.log (3 / 2 : ℝ)) / Real.log (3 / 2 : ℝ) ≤
      Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) :=
    div_le_div_of_nonneg_right hlog_le hlog32_pos.le
  rw [add_div, div_self hlog32_pos.ne'] at hdiv
  linarith

/-- Linear upper bound on `2 * Nat.log 2 n + 1` in terms of `Real.log n + 1`. -/
theorem natLog2_mul_two_add_one_le (n : ℕ) (hn : 1 ≤ n) :
    2 * (Nat.log 2 n : ℝ) + 1 ≤ 3 * (Real.log (n : ℝ) + 1) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hn)
  have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow
    simpa [Real.log_pow] using h
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hnn : 0 ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Linear upper bound on `domainDepthBound n` in terms of `Real.log n + 1`. -/
theorem domainDepthBound_le_three_mul_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    domainDepthBound n ≤ 3 * (Real.log (n : ℝ) + 1) := by
  unfold domainDepthBound
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog32_gt : (1 / 3 : ℝ) < Real.log (3 / 2 : ℝ) := by
    have hexp_lt : Real.exp (1 / 3 : ℝ) < 3 / 2 := by
      have hcube : (Real.exp (1 / 3 : ℝ)) ^ 3 < (3 / 2 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul]
        have h1 : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
        rw [h1]
        have he := Real.exp_one_lt_d9
        norm_num at he ⊢
        linarith
      by_contra hge
      push Not at hge
      have h3 : (3 / 2 : ℝ) ^ 3 ≤ (Real.exp (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at hlog
  have hdiv : Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log (3 / 2 : ℝ))]
    nlinarith
  linarith

/-- Upper bound on the 1D `(8 / ε)`-SSPD constant `2 * (⌈12 * max (8 / ε) 1⌉ + 2)` for `ε ≤ 1`. -/
theorem sspdConst_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    2 * ((Nat.ceil (12 * max (8 / ε) 1) : ℝ) + 2) ≤ 200 / ε := by
  have hmax : max (8 / ε) 1 = 8 / ε := max_eq_left (by rw [le_div_iff₀ hε]; linarith)
  rw [hmax]
  have h12 : 12 * (8 / ε) = 96 / ε := by ring
  rw [h12]
  have hceil : (Nat.ceil (96 / ε) : ℝ) < 96 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1_le : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have h200 : 200 / ε = 2 * (96 / ε) + 8 * (1 / ε) := by ring
  linarith

/-- Transporting `geodesicDist` across a set equality `D₁ = D₂`. -/
theorem geodesicDist_eq_of_eq {X : Type*} [PseudoMetricSpace X] {D₁ D₂ : Set X} (h : D₁ = D₂)
    (a b : ↥D₁) :
    geodesicDist D₁ a b = geodesicDist D₂ ⟨a.1, h ▸ a.2⟩ ⟨b.1, h ▸ b.2⟩ := by
  subst h; rfl

/-- On any vertical closed portal `P.closedPortal hgen u v` (`P.trapRightAdj hgen u v`),
`geodesicDist P.freeSpace a b = |a.1.im - b.1.im|`. -/
theorem geodesicDist_eq_abs_im_on_portal (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {u v : P.ActiveTrap hgen} (huv : P.trapRightAdj hgen u v)
    {a b : ↥P.freeSpace} (ha : a.1 ∈ P.closedPortal hgen u v)
    (hb : b.1 ∈ P.closedPortal hgen u v) :
    geodesicDist P.freeSpace a b = |a.1.im - b.1.im| := by
  have ha' := (P.mem_closedPortal_iff hgen u v a.1).mp ha
  have hb' := (P.mem_closedPortal_iff hgen u v b.1).mp hb
  have hdist_eq : dist a.1 b.1 = |a.1.im - b.1.im| := by
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    have hre : (a.1 - b.1).re = 0 := by simp [ha'.1, hb'.1]
    have him : (a.1 - b.1).im = a.1.im - b.1.im := rfl
    rw [hre, him, mul_zero, zero_add, ← sq, Real.sqrt_sq_eq_abs]
  have hportal_conv : Convex ℝ (P.closedPortal hgen u v) := by
    rw [P.closedPortal_eq_inter_closedTrap hgen huv]
    exact (P.convex_closedTrap hgen u).inter (P.convex_closedTrap hgen v)
  have hportal_sub : P.closedPortal hgen u v ⊆ P.freeSpace := by
    rw [P.closedPortal_eq_inter_closedTrap hgen huv]
    exact Set.inter_subset_left.trans (P.closedTrap_subset_freeSpace hgen u)
  rw [(geodesicDist_eq_dist_of_convex_subset hportal_sub hportal_conv ha hb).2, hdist_eq]

/-- Geodesic projection of any `x : ↥P.freeSpace` onto any vertical portal `P.closedPortal u v`. -/
theorem exists_geodesicProjection_closedPortal (P : PolygonalDomain) (hgen : P.HasGenericVertices)
    {u v : P.ActiveTrap hgen} (huv : P.trapRightAdj hgen u v) (x : ↥P.freeSpace) :
    ∃ y : ↥P.freeSpace,
      IsGeodesicProjection P.freeSpace {z : ↥P.freeSpace | z.1 ∈ P.closedPortal hgen u v} x y := by
  let L : Set ↥P.freeSpace := {z : ↥P.freeSpace | z.1 ∈ P.closedPortal hgen u v}
  have hL_closed : IsClosed L := by
    have hcomp : IsCompact (P.closedPortal hgen u v) := by
      rw [P.closedPortal_eq_inter_closedTrap hgen huv]
      exact (P.isCompact_closedTrap hgen u).inter (P.isCompact_closedTrap hgen v)
    exact hcomp.isClosed.preimage continuous_subtype_val
  have : CompactSpace ↥P.freeSpace := isCompact_iff_compactSpace.mp P.isCompact_freeSpace
  have hL_comp : IsCompact L := hL_closed.isCompact
  have hmid_open := P.portalMid_mem_openPortal hgen huv
  have hmid_closed : P.portalMid hgen u v ∈ P.closedPortal hgen u v := by
    rw [P.mem_openPortal_iff hgen u v] at hmid_open
    rw [P.mem_closedPortal_iff hgen u v]
    exact ⟨hmid_open.1, le_of_lt hmid_open.2.1, le_of_lt hmid_open.2.2⟩
  have hmid_free : P.portalMid hgen u v ∈ P.freeSpace := by
    have hsub : P.closedPortal hgen u v ⊆ P.freeSpace := by
      rw [P.closedPortal_eq_inter_closedTrap hgen huv]
      exact Set.inter_subset_left.trans (P.closedTrap_subset_freeSpace hgen u)
    exact hsub hmid_closed
  have hL_ne : L.Nonempty := ⟨⟨P.portalMid hgen u v, hmid_free⟩, hmid_closed⟩
  have hcont_x : Continuous (fun r : ↥P.freeSpace ↦ geodesicDist P.freeSpace x r) :=
    P.continuous_geodesicDist.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y, hy_mem, hy_min⟩ := hL_comp.exists_isMinOn hL_ne hcont_x.continuousOn
  exact ⟨y, isGeodesicProjection_iff.mpr ⟨hy_mem, fun r hr ↦ hy_min hr⟩⟩

/-- Geodesic distance in `P.freeSpace` is at most geodesic distance in any subregion `A`. -/
theorem geodesicDist_freeSpace_le_subRegion (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {A : Set (P.ActiveTrap hgen)}
    (p q : ↥(P.subRegion hgen A))
    (hfin : TauCeti.intrinsicEDist p q ≠ ⊤) :
    let hsub : P.subRegion hgen A ⊆ P.freeSpace := fun z hz ↦ by
      obtain ⟨τ, _, hτ⟩ := (P.mem_subRegion_iff hgen A z).mp hz
      exact P.closedTrap_subset_freeSpace hgen τ hτ
    geodesicDist P.freeSpace ⟨p.1, hsub p.2⟩ ⟨q.1, hsub q.2⟩ ≤
      geodesicDist (P.subRegion hgen A) p q := by
  intro hsub
  rw [geodesicDist_eq_toReal, geodesicDist_eq_toReal]
  have hle : TauCeti.intrinsicEDist (⟨p.1, hsub p.2⟩ : ↥P.freeSpace) ⟨q.1, hsub q.2⟩ ≤
      TauCeti.intrinsicEDist p q := by
    rw [TauCeti.intrinsicEDist_def, TauCeti.intrinsicEDist_def]
    refine le_iInf fun γ ↦ ?_
    let inc : ↥(P.subRegion hgen A) → ↥P.freeSpace := fun z ↦ ⟨z.1, hsub z.2⟩
    have hinc_cont : Continuous inc := continuous_subtype_val.subtype_mk _
    let γ' : Path (inc p) (inc q) := γ.map hinc_cont
    refine (iInf_le _ γ').trans ?_
    have hvar : eVariationOn γ' Set.univ = eVariationOn γ Set.univ := rfl
    exact hvar.le
  exact ENNReal.toReal_mono hfin hle

/-- If a geodesic curve `γ` in `P.freeSpace` from `p` to `q` stays inside `P.subRegion hgen A`,
then `geodesicDist (P.subRegion hgen A) p q ≤ geodesicDist P.freeSpace (γ 0) (γ 1)`. -/
theorem geodesicDist_subRegion_le_of_curve_in (P : PolygonalDomain)
    (hgen : P.HasGenericVertices) {A : Set (P.ActiveTrap hgen)}
    {p q : ↥(P.subRegion hgen A)}
    {γ : ℝ → ↥P.freeSpace} (hγ0 : (γ 0).1 = p.1) (hγ1 : (γ 1).1 = q.1)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ_var : eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist (γ 0) (γ 1))
    (hγ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 ∈ P.subRegion hgen A) :
    geodesicDist (P.subRegion hgen A) p q ≤ geodesicDist P.freeSpace (γ 0) (γ 1) := by
  classical
  let γ' : ℝ → ↥(P.subRegion hgen A) := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then ⟨(γ t).1, hγ_in t ht⟩ else p
  have hcont' : ContinuousOn γ' (Set.Icc 0 1) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (continuous_subtype_val.comp_continuousOn hγ_cont).congr fun t ht ↦ ?_
    change (if h : t ∈ Set.Icc (0 : ℝ) 1 then (⟨(γ t).1, hγ_in t h⟩ : ↥(P.subRegion hgen A))
      else p).1 = (γ t).1
    simp only [ht, ↓reduceDIte]
  have h0' : γ' 0 = p := by
    simp only [γ', Set.left_mem_Icc.mpr zero_le_one, ↓reduceDIte]
    exact Subtype.ext hγ0
  have h1' : γ' 1 = q := by
    simp only [γ', Set.right_mem_Icc.mpr zero_le_one, ↓reduceDIte]
    exact Subtype.ext hγ1
  have hvar_eq : eVariationOn γ' (Set.Icc 0 1) ≤ eVariationOn γ (Set.Icc 0 1) := by
    unfold eVariationOn
    refine iSup_le fun u ↦ le_iSup_of_le u ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : u.2.1 i ∈ Set.Icc (0 : ℝ) 1 := u.2.2.2 i
    have h2 : u.2.1 (i + 1) ∈ Set.Icc (0 : ℝ) 1 := u.2.2.2 (i + 1)
    change edist (γ' (u.2.1 (i + 1))).1 (γ' (u.2.1 i)).1 ≤
      edist (γ (u.2.1 (i + 1))).1 (γ (u.2.1 i)).1
    simp only [γ', h1, h2, ↓reduceDIte, le_rfl]
  have hle : TauCeti.intrinsicEDist p q ≤ TauCeti.intrinsicEDist (γ 0) (γ 1) := by
    have h01 := TauCeti.intrinsicEDist_le_eVariationOn_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont'
    rw [h0', h1'] at h01
    exact h01.trans (hvar_eq.trans_eq hγ_var)
  rw [geodesicDist_eq_toReal, geodesicDist_eq_toReal]
  exact ENNReal.toReal_mono (P.intrinsicEDist_ne_top (γ 0) (γ 1)) hle

/-- **Boundary-isolation closed-cover lemma**: if `W, R_past` are piece subsets of `D` such that
every `D.quotGraph`-neighbor of `α ∈ W` lies in `W ∪ R_past`, then any point lying in both
`⋃ α ∈ W, D.region α` and `⋃ β ∉ W, D.region β` lies on a boundary portal of some `r ∈ R_past`. -/
theorem region_frontier_subset_past_portals {P : PolygonalDomain}
    {hgen : P.HasGenericVertices} (D : DomainPieceDecomp P hgen)
    {W R_past : Finset (Fin D.numPieces)}
    (hiso : ∀ α ∈ W, ∀ β : Fin D.numPieces, D.quotGraph.Adj α β → β ∈ W ∨ β ∈ R_past)
    {z : ℂ} {α β : Fin D.numPieces} (hαW : α ∈ W) (hβnotW : β ∉ W)
    (hzα : z ∈ D.region α) (hzβ : z ∈ D.region β) :
    ∃ r ∈ R_past, ∃ uv ∈ D.boundaryPortals r, z ∈ P.closedPortal hgen uv.1 uv.2 := by
  have hne : α ≠ β := fun h ↦ hβnotW (h ▸ hαW)
  by_cases hadj : D.quotGraph.Adj α β
  · have hβR : β ∈ R_past := (hiso α hαW β hadj).resolve_left hβnotW
    exact ⟨β, hβR, D.inter_region_subset_portals hne.symm hzβ hzα⟩
  · obtain ⟨γ, hαγ, hγβ, uv, huv, hzuv⟩ :=
      D.inter_nonadj_subset_common_nbr_portals hne hadj hzα hzβ
    rcases hiso α hαW γ hαγ with hγW | hγR
    · have hβR : β ∈ R_past := (hiso γ hγW β hγβ).resolve_left hβnotW
      exact ⟨β, hβR, D.inter_region_subset_portals hne.symm hzβ hzα⟩
    · exact ⟨γ, hγR, uv, huv, hzuv⟩

/-- **Curve trapping lemma**: if a continuous curve `γ : [0, 1] → ↥P.freeSpace` starts in
`⋃ α ∈ W, D.region α` and avoids all boundary portals of `R_past`, then `γ` stays inside
`⋃ α ∈ W, D.region α` on `[0, 1]`. -/
theorem curve_stays_in_pieces_of_avoids_past {P : PolygonalDomain}
    {hgen : P.HasGenericVertices} (D : DomainPieceDecomp P hgen)
    {W R_past : Finset (Fin D.numPieces)}
    (hiso : ∀ α ∈ W, ∀ β : Fin D.numPieces, D.quotGraph.Adj α β → β ∈ W ∨ β ∈ R_past)
    {γ : ℝ → ↥P.freeSpace} (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ0 : ∃ α ∈ W, (γ 0).1 ∈ D.region α)
    (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ r ∈ R_past, ∀ uv ∈ D.boundaryPortals r, (γ t).1 ∉ P.closedPortal hgen uv.1 uv.2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ α ∈ W, (γ t).1 ∈ D.region α := by
  intro t ht
  by_contra hnot
  push Not at hnot
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · obtain ⟨α, hαW, hα0⟩ := hγ0; exact (hnot α hαW hα0).elim
    · exact hpos
  let A : Set ↥P.freeSpace := {z | ∃ α ∈ W, z.1 ∈ D.region α}
  let B : Set ↥P.freeSpace := {z | ∃ β ∉ W, z.1 ∈ D.region β}
  let L : Set ↥P.freeSpace :=
    {z | ∃ r ∈ R_past, ∃ uv ∈ D.boundaryPortals r, z.1 ∈ P.closedPortal hgen uv.1 uv.2}
  have hA_closed : IsClosed A := by
    have hEq : A = ⋃ α ∈ (W : Set (Fin D.numPieces)), (Subtype.val ⁻¹' D.region α) := by
      ext z; simp [A]
    rw [hEq]
    exact W.finite_toSet.isClosed_biUnion fun α _ ↦ by
      rw [D.region_eq]
      exact (P.isCompact_subRegion hgen (D.piece α)).isClosed.preimage continuous_subtype_val
  have hB_closed : IsClosed B := by
    have hEq : B = ⋃ β ∈ ((Finset.univ \ W : Finset _) : Set (Fin D.numPieces)),
        (Subtype.val ⁻¹' D.region β) := by
      ext z; simp [B]
    rw [hEq]
    exact (Finset.univ \ W).finite_toSet.isClosed_biUnion fun β _ ↦ by
      rw [D.region_eq]
      exact (P.isCompact_subRegion hgen (D.piece β)).isClosed.preimage continuous_subtype_val
  have hcov : A ∪ B = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_univ, iff_true, A, B]
    have hfree : z.1 ∈ P.subRegion hgen Set.univ := by
      rw [P.subRegion_univ hgen]; exact z.2
    obtain ⟨τ, _, hτ⟩ := (P.mem_subRegion_iff hgen Set.univ z.1).mp hfree
    obtain ⟨α, hα, -⟩ := D.existsUnique_piece τ
    have hzα : z.1 ∈ D.region α := by
      rw [D.region_eq]; exact (P.mem_subRegion_iff hgen _ _).mpr ⟨τ, hα, hτ⟩
    by_cases hαW : α ∈ W
    · exact Or.inl ⟨α, hαW, hzα⟩
    · exact Or.inr ⟨α, hαW, hzα⟩
  have hinter : A ∩ B ⊆ L := by
    rintro z ⟨⟨α, hαW, hzα⟩, ⟨β, hβnotW, hzβ⟩⟩
    exact region_frontier_subset_past_portals D hiso hαW hβnotW hzα hzβ
  let γ_sub : ℝ → ↥P.freeSpace := fun s ↦ γ (s * t)
  have hcont_sub : ContinuousOn γ_sub (Set.Icc 0 1) := by
    refine hγ_cont.comp (continuous_id.mul continuous_const).continuousOn fun s hs ↦ ?_
    exact ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.2, ht.2]⟩
  have h0_in : γ_sub 0 ∈ A := by simpa [γ_sub, A] using hγ0
  have h1_in : γ_sub 1 ∈ B := by
    have hfree : (γ t).1 ∈ P.subRegion hgen Set.univ := by
      rw [P.subRegion_univ hgen]; exact (γ t).2
    obtain ⟨τ, _, hτ⟩ := (P.mem_subRegion_iff hgen Set.univ _).mp hfree
    obtain ⟨β, hβ, -⟩ := D.existsUnique_piece τ
    have hzβ : (γ t).1 ∈ D.region β := by
      rw [D.region_eq]; exact (P.mem_subRegion_iff hgen _ _).mpr ⟨τ, hβ, hτ⟩
    have hβnotW : β ∉ W := fun hβW ↦ hnot β hβW hzβ
    simpa [γ_sub, B] using ⟨β, hβnotW, hzβ⟩
  obtain ⟨s, hs, r, hr, uv, huv, hz⟩ :=
    exists_mem_separator_of_closed_cover hA_closed hB_closed hcov hinter hcont_sub h0_in h1_in
  exact havoid (s * t) ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.2, ht.2]⟩ r hr uv huv hz

end DomainSpannerHelpers

/-! ### 4. Concrete 1-Hole Polygonal Domain Construction for Theorem 3 Witness -/

section ConcreteHoleDomain

/-- Concrete `PolygonalDomain` with `P.numHoles = 1` (outer triangle `(0, 10, 10 I)`, strictly
enclosed triangular hole `(1 + I, 2 + I, 1 + 2 I)`) and a 4-point set `S ⊆ P.freeSpace`. -/
theorem exists_triangleWithHole_domain :
    ∃ (P : PolygonalDomain) (S : Finset ↥P.freeSpace), P.numHoles = 1 ∧ S.card = 4 := by
  classical
  have htri_ind : ∀ (z₀ : ℂ) {a : ℝ} (ha : a ≠ 0),
      AffineIndependent ℝ (![z₀, z₀ + (a : ℂ), z₀ + (a : ℂ) * Complex.I] : Fin 3 → ℂ) := by
    intro z₀ a ha
    let pts : Fin 3 → ℂ := ![z₀, z₀ + (a : ℂ), z₀ + (a : ℂ) * Complex.I]
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0, Fintype.linearIndependent_iff]
    intro g hg i
    let j1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let j2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have hsum : g j1 • (a : ℂ) + g j2 • ((a : ℂ) * Complex.I) = 0 := by
      have h0 : ∑ j : {x : Fin 3 // x ≠ 0}, g j • (pts j.1 -ᵥ pts 0) =
          g j1 • (pts 1 -ᵥ pts 0) + g j2 • (pts 2 -ᵥ pts 0) := by
        rw [Finset.sum_eq_add j1 j2 (by decide)]
        · intro x _ hx
          exfalso; rcases x with ⟨⟨v, hv⟩, hne⟩; interval_cases v
          · exact hne rfl
          · exact hx.1 (Subtype.ext rfl)
          · exact hx.2 (Subtype.ext rfl)
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0] at hg
      simpa [pts, vsub_eq_sub] using hg
    have hre : g j1 * a = 0 := by simpa [Complex.real_smul] using congrArg Complex.re hsum
    have him : g j2 * a = 0 := by simpa [Complex.real_smul] using congrArg Complex.im hsum
    have hg1 : g j1 = 0 := (mul_eq_zero.mp hre).resolve_right ha
    have hg2 : g j2 = 0 := (mul_eq_zero.mp him).resolve_right ha
    rcases i with ⟨⟨v, hv⟩, hne⟩
    interval_cases v
    · exact absurd rfl hne
    · exact hg1
    · exact hg2
  let ptsOut : Fin 3 → ℂ := ![0, (10 : ℂ), (10 : ℂ) * Complex.I]
  let ptsIn : Fin 3 → ℂ := ![1 + Complex.I, 1 + Complex.I + 1, 1 + Complex.I + 1 * Complex.I]
  have hindOut : AffineIndependent ℝ ptsOut := by
    simpa [ptsOut] using htri_ind 0 (a := 10) (by norm_num)
  have hindIn : AffineIndependent ℝ ptsIn := by
    simpa [ptsIn] using htri_ind (1 + Complex.I) (a := 1) (by norm_num)
  let triOut : Affine.Triangle ℝ ℂ := ⟨ptsOut, hindOut⟩
  let triIn : Affine.Triangle ℝ ℂ := ⟨ptsIn, hindIn⟩
  let Qout : SimplePolygonDomain := ⟨triOut.toSimplePolygon⟩
  let Qin : SimplePolygonDomain := ⟨triIn.toSimplePolygon⟩
  have hQout_bd_props : ∀ z ∈ Qout.boundary,
      0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 10 ∧ (z.re = 0 ∨ z.im = 0 ∨ z.re + z.im = 10) := by
    intro z hz
    rw [SimplePolygonDomain.boundary_eq_polygon_boundary] at hz
    have hto : Qout.poly.toPolygon = triOut.toPolygon :=
      Affine.Triangle.toSimplePolygon_toPolygon triOut
    rw [hto] at hz
    change z ∈ ⋃ j : Fin 3, triOut.toPolygon.edgeSet ℝ j at hz
    obtain ⟨idx, hk'⟩ := Set.mem_iUnion.mp hz
    have hre_s : ∀ (a b : ℝ) (u v : ℂ), (a • u + b • v).re = a * u.re + b * v.re :=
      fun _ _ _ _ ↦ by simp [Complex.real_smul]
    have him_s : ∀ (a b : ℝ) (u v : ℂ), (a • u + b • v).im = a * u.im + b * v.im :=
      fun _ _ _ _ ↦ by simp [Complex.real_smul]
    fin_cases idx
    · change z ∈ affineSegment ℝ (ptsOut 0) (ptsOut 1) at hk'
      rw [affineSegment_eq_segment] at hk'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk'
      rw [hre_s, him_s]
      refine ⟨?_, ?_, ?_, Or.inr (Or.inl ?_)⟩ <;> simp [ptsOut] <;> linarith
    · change z ∈ affineSegment ℝ (ptsOut 1) (ptsOut 2) at hk'
      rw [affineSegment_eq_segment] at hk'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk'
      rw [hre_s, him_s]
      refine ⟨?_, ?_, ?_, Or.inr (Or.inr ?_)⟩ <;> simp [ptsOut] <;> linarith
    · change z ∈ affineSegment ℝ (ptsOut 2) (ptsOut 0) at hk'
      rw [affineSegment_eq_segment] at hk'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk'
      rw [hre_s, him_s]
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> simp [ptsOut] <;> linarith
  let U_in : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 10}
  have hQin_bd_sub : Qin.boundary ⊆ U_in := by
    intro z hz
    rw [SimplePolygonDomain.boundary_eq_polygon_boundary] at hz
    have hto : Qin.poly.toPolygon = triIn.toPolygon :=
      Affine.Triangle.toSimplePolygon_toPolygon triIn
    rw [hto] at hz
    change z ∈ ⋃ j : Fin 3, triIn.toPolygon.edgeSet ℝ j at hz
    obtain ⟨idx, hk'⟩ := Set.mem_iUnion.mp hz
    have hre_s : ∀ (a b : ℝ) (u v : ℂ), (a • u + b • v).re = a * u.re + b * v.re :=
      fun _ _ _ _ ↦ by simp [Complex.real_smul]
    have him_s : ∀ (a b : ℝ) (u v : ℂ), (a • u + b • v).im = a * u.im + b * v.im :=
      fun _ _ _ _ ↦ by simp [Complex.real_smul]
    fin_cases idx
    · change z ∈ affineSegment ℝ (ptsIn 0) (ptsIn 1) at hk'
      rw [affineSegment_eq_segment] at hk'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk'
      change 0 < (a • ptsIn 0 + b • ptsIn 1).re ∧ 0 < (a • ptsIn 0 + b • ptsIn 1).im ∧
        (a • ptsIn 0 + b • ptsIn 1).re + (a • ptsIn 0 + b • ptsIn 1).im < 10
      rw [hre_s, him_s]
      refine ⟨?_, ?_, ?_⟩ <;> simp [ptsIn] <;> linarith
    · change z ∈ affineSegment ℝ (ptsIn 1) (ptsIn 2) at hk'
      rw [affineSegment_eq_segment] at hk'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk'
      change 0 < (a • ptsIn 1 + b • ptsIn 2).re ∧ 0 < (a • ptsIn 1 + b • ptsIn 2).im ∧
        (a • ptsIn 1 + b • ptsIn 2).re + (a • ptsIn 1 + b • ptsIn 2).im < 10
      rw [hre_s, him_s]
      refine ⟨?_, ?_, ?_⟩ <;> simp [ptsIn] <;> linarith
    · change z ∈ affineSegment ℝ (ptsIn 2) (ptsIn 0) at hk'
      rw [affineSegment_eq_segment] at hk'
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk'
      change 0 < (a • ptsIn 2 + b • ptsIn 0).re ∧ 0 < (a • ptsIn 2 + b • ptsIn 0).im ∧
        (a • ptsIn 2 + b • ptsIn 0).re + (a • ptsIn 2 + b • ptsIn 0).im < 10
      rw [hre_s, him_s]
      refine ⟨?_, ?_, ?_⟩ <;> simp [ptsIn] <;> linarith
  have hU_in_sub : U_in ⊆ TauCeti.jordanInside Qout.boundary := by
    let E_out : Set ℂ := {z : ℂ | z.re < 0 ∨ z.im < 0 ∨ 10 < z.re + z.im}
    have hU_disj : Disjoint U_in Qout.boundary := by
      rw [Set.disjoint_left]
      intro z hzU hzbd
      rcases (hQout_bd_props z hzbd).2.2.2 with h | h | h <;> linarith [hzU.1, hzU.2.1, hzU.2.2]
    have hE_disj : Disjoint E_out Qout.boundary := by
      rw [Set.disjoint_left]
      intro z hzE hzbd
      have hp := hQout_bd_props z hzbd
      rcases hzE with h | h | h <;> linarith [hp.1, hp.2.1, hp.2.2.1]
    have hstrict_comb : ∀ {a b x y c : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        x < c → y < c → a * x + b * y < c := by
      intro a b x y c ha hb hab hx hy
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx ha'
        have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
        have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith
    have hU_conv : Convex ℝ U_in := by
      intro x hx y hy a b ha hb hab
      have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
      have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
      refine ⟨?_, ?_, ?_⟩
      · rw [hre]
        have := hstrict_comb ha hb hab (neg_lt_zero.mpr hx.1) (neg_lt_zero.mpr hy.1)
        linarith
      · rw [him]
        have := hstrict_comb ha hb hab (neg_lt_zero.mpr hx.2.1) (neg_lt_zero.mpr hy.2.1)
        linarith
      · rw [hre, him]
        have := hstrict_comb ha hb hab hx.2.2 hy.2.2
        linarith
    have hE_preconn : IsPreconnected E_out := by
      let E1 : Set ℂ := {z : ℂ | z.re < 0}
      let E2 : Set ℂ := {z : ℂ | z.im < 0}
      let E3 : Set ℂ := {z : ℂ | 10 < z.re + z.im}
      have hE_eq : E_out = (E1 ∪ E2) ∪ E3 := by ext z; simp [E_out, E1, E2, E3, or_assoc]
      have h1 : IsPreconnected E1 := (show Convex ℝ E1 from fun x hx y hy a b ha hb hab ↦ by
        change (a • x + b • y).re < 0
        have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
        rw [hre]; exact hstrict_comb ha hb hab hx hy).isPreconnected
      have h2 : IsPreconnected E2 := (show Convex ℝ E2 from fun x hx y hy a b ha hb hab ↦ by
        change (a • x + b • y).im < 0
        have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
        rw [him]; exact hstrict_comb ha hb hab hx hy).isPreconnected
      have h3 : IsPreconnected E3 := (show Convex ℝ E3 from fun x hx y hy a b ha hb hab ↦ by
        change 10 < (a • x + b • y).re + (a • x + b • y).im
        have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp [Complex.real_smul]
        have him : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.real_smul]
        have hx' : -(x.re + x.im) < -10 := by linarith [show 10 < x.re + x.im from hx]
        have hy' : -(y.re + y.im) < -10 := by linarith [show 10 < y.re + y.im from hy]
        have hlt := hstrict_comb ha hb hab hx' hy'
        rw [hre, him]; linarith).isPreconnected
      have h12 : IsPreconnected (E1 ∪ E2) :=
        h1.union' ⟨(-1 - Complex.I : ℂ), by simp [E1], by simp [E2]⟩ h2
      rw [hE_eq]
      exact h12.union' ⟨(20 - Complex.I : ℂ), Or.inr (by simp [E2]),
        by change 10 < (20 - Complex.I : ℂ).re + (20 - Complex.I : ℂ).im; simp; norm_num⟩ h3
    have hE_out : E_out ⊆ TauCeti.jordanOutside Qout.boundary := by
      rcases Qout.isJordanCurve_boundary.subset_jordanInside_or_jordanOutside
        hE_preconn hE_disj with hin | hout
      · exfalso
        obtain ⟨R, hR⟩ := Qout.isJordanCurve_boundary.isBounded_jordanInside.subset_closedBall 0
        let w : ℂ := -((max R 0 + 1 : ℝ) : ℂ)
        have hwE : w ∈ E_out := Or.inl (by simp [w])
        have hw_ball : dist w 0 ≤ R := hR (hin hwE)
        have hdist : dist w 0 = max R 0 + 1 := by
          rw [Complex.dist_eq, sub_zero, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith [le_max_right R 0])]
        linarith [le_max_left R 0]
      · exact hout
    rcases Qout.isJordanCurve_boundary.subset_jordanInside_or_jordanOutside
      hU_conv.isPreconnected hU_disj with hin | hout
    · exact hin
    · exfalso
      obtain ⟨z₀, hz₀⟩ := Qout.isJordanCurve_boundary.jordanInside_nonempty
      have hz_not_bd : z₀ ∉ Qout.boundary :=
        Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) hz₀
      have hz_not_out : z₀ ∉ TauCeti.jordanOutside Qout.boundary :=
        fun ho ↦ TauCeti.mem_jordanOutside_iff.mp ho
          (TauCeti.jordanInside_subset_filledHull _ hz₀)
      have hz_not_U : z₀ ∉ U_in := fun hU ↦ hz_not_out (hout hU)
      have hz_not_E : z₀ ∉ E_out := fun hE ↦ hz_not_out (hE_out hE)
      have hge0 : 0 ≤ z₀.re ∧ 0 ≤ z₀.im ∧ z₀.re + z₀.im ≤ 10 := by
        simp only [E_out, Set.mem_ofPred_eq, not_or, not_lt] at hz_not_E
        exact hz_not_E
      have htight : z₀.re = 0 ∨ z₀.im = 0 ∨ z₀.re + z₀.im = 10 := by
        simp only [U_in, Set.mem_ofPred_eq, not_and, not_lt] at hz_not_U
        by_cases h1 : z₀.re = 0
        · exact Or.inl h1
        · by_cases h2 : z₀.im = 0
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (le_antisymm hge0.2.2
              (hz_not_U (lt_of_le_of_ne hge0.1 (Ne.symm h1))
                (lt_of_le_of_ne hge0.2.1 (Ne.symm h2)))))
      apply hz_not_bd
      rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
      have hto : Qout.poly.toPolygon = triOut.toPolygon :=
        Affine.Triangle.toSimplePolygon_toPolygon triOut
      rw [hto]
      rcases htight with hre0 | him0 | hsum10
      · refine Set.mem_iUnion.mpr ⟨(2 : Fin 3), ?_⟩
        change z₀ ∈ affineSegment ℝ (ptsOut 2) (ptsOut 0)
        rw [affineSegment_eq_segment]
        refine ⟨z₀.im / 10, 1 - z₀.im / 10, by linarith, by linarith, by ring, ?_⟩
        apply Complex.ext <;> simp [ptsOut, Complex.real_smul, hre0]
      · refine Set.mem_iUnion.mpr ⟨(0 : Fin 3), ?_⟩
        change z₀ ∈ affineSegment ℝ (ptsOut 0) (ptsOut 1)
        rw [affineSegment_eq_segment]
        refine ⟨1 - z₀.re / 10, z₀.re / 10, by linarith, by linarith, by ring, ?_⟩
        apply Complex.ext <;> simp [ptsOut, Complex.real_smul, him0]
      · refine Set.mem_iUnion.mpr ⟨(1 : Fin 3), ?_⟩
        change z₀ ∈ affineSegment ℝ (ptsOut 1) (ptsOut 2)
        rw [affineSegment_eq_segment]
        refine ⟨z₀.re / 10, z₀.im / 10, by linarith, by linarith, by linarith, ?_⟩
        apply Complex.ext <;> simp [ptsOut, Complex.real_smul]
  let P : PolygonalDomain :=
    { outer := Qout
      numHoles := 1
      holes := fun _ ↦ Qin
      holes_strictlyEnclosed := fun _ ↦
        TauCeti.jordanStrictlyEncloses_iff.mpr (hQin_bd_sub.trans hU_in_sub)
      holes_disjoint := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim }
  have hbd_in_free : ∀ z ∈ Qout.boundary, z ∈ P.freeSpace := fun z hz ↦ by
    rw [PolygonalDomain.freeSpace_eq_sdiff]
    refine ⟨SimplePolygonDomain.region_eq_filledHull _ ▸ TauCeti.subset_filledHull hz, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro i hi
    have hsub : (P.holes i).interior ⊆ TauCeti.jordanInside Qout.boundary := by
      rw [SimplePolygonDomain.interior_eq_jordanInside]
      exact (TauCeti.jordanInside_subset_filledHull _).trans
        ((P.holes_strictlyEnclosed i).filledHull_subset_jordanInside
          (P.holes i).isJordanCurve_boundary Qout.isJordanCurve_boundary)
    exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) (hsub hi) hz
  have hmem_vert : ∀ k : Fin 3, ptsOut k ∈ P.freeSpace := fun k ↦ by
    apply hbd_in_free
    rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
    have hto : Qout.poly.toPolygon = triOut.toPolygon :=
      Affine.Triangle.toSimplePolygon_toPolygon triOut
    have hnum : Qout.poly.numVertices = 3 := Affine.Triangle.toSimplePolygon_numVertices triOut
    have hk' : ptsOut k = Qout.poly.toPolygon (k.cast hnum.symm) := by rw [hto]; rfl
    rw [hk']
    exact Polygon.apply_mem_boundary ℝ Qout.poly.toPolygon _
  have hmid_free : (5 : ℂ) ∈ P.freeSpace := by
    apply hbd_in_free
    rw [SimplePolygonDomain.boundary_eq_polygon_boundary]
    have hto : Qout.poly.toPolygon = triOut.toPolygon :=
      Affine.Triangle.toSimplePolygon_toPolygon triOut
    rw [hto]
    have hseg : (5 : ℂ) ∈ Polygon.edgeSet ℝ triOut.toPolygon 0 := by
      change (5 : ℂ) ∈ affineSegment ℝ (triOut.toPolygon 0) (triOut.toPolygon (0 + 1))
      rw [affineSegment_eq_segment]
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      change (1 / 2 : ℝ) • (0 : ℂ) + (1 / 2 : ℝ) • (10 : ℂ) = (5 : ℂ)
      apply Complex.ext
      · simp [Complex.real_smul]; norm_num
      · simp [Complex.real_smul]
    exact Set.mem_iUnion.mpr ⟨0, hseg⟩
  let p0 : ↥P.freeSpace := ⟨0, hmem_vert 0⟩
  let p1 : ↥P.freeSpace := ⟨10, hmem_vert 1⟩
  let p2 : ↥P.freeSpace := ⟨10 * Complex.I, hmem_vert 2⟩
  let p3 : ↥P.freeSpace := ⟨5, hmid_free⟩
  let S : Finset ↥P.freeSpace := {p0, p1, p2, p3}
  have hS_card : S.card = 4 := by
    have h01 : p0 ≠ p1 := fun h ↦ by
      have := congrArg (fun z : ↥P.freeSpace ↦ z.1.re) h; norm_num [p0, p1] at this
    have h02 : p0 ≠ p2 := fun h ↦ by
      have := congrArg (fun z : ↥P.freeSpace ↦ z.1.im) h; norm_num [p0, p2] at this
    have h03 : p0 ≠ p3 := fun h ↦ by
      have := congrArg (fun z : ↥P.freeSpace ↦ z.1.re) h; norm_num [p0, p3] at this
    have h12 : p1 ≠ p2 := fun h ↦ by
      have := congrArg (fun z : ↥P.freeSpace ↦ z.1.re) h; norm_num [p1, p2] at this
    have h13 : p1 ≠ p3 := fun h ↦ by
      have := congrArg (fun z : ↥P.freeSpace ↦ z.1.re) h; norm_num [p1, p3] at this
    have h23 : p2 ≠ p3 := fun h ↦ by
      have := congrArg (fun z : ↥P.freeSpace ↦ z.1.re) h; norm_num [p2, p3] at this
    simp [S, h01, h02, h03, h12, h13, h23]
  exact ⟨P, S, rfl, hS_card⟩

end ConcreteHoleDomain

end Papers.arxiv_2103_05931
