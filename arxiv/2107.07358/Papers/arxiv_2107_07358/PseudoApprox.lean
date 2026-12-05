module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07358.GraphInterpolation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `(k' + 1)`-Center Pseudo-Approximation for Euclidean `k`-Means

Combines `jvDualGrowth`, `binarySearchLambda`, `greedyMIS`, and `interpolateDisjoint` with
`refined_lmp_perturbed` and `jv_dual_lipschitz` to obtain a deterministic polynomial-time
`(k' + 1)`-center pseudo-approximation achieving cost at most
`(1 + √δ₀)² (1 + ε') * OPT_LP(F, D, k')` for any rational `δ₀ ∈ [δ*, 4]` and `ε' > 0`.

## Main definitions

* `Papers.arxiv_2107_07358.minPosPairwiseSqDist`, `maxMatrixEntry`: instance distance bounds.
* `Papers.arxiv_2107_07358.pseudoApproxAlg`: `(k' + 1)`-center pseudo-approximation algorithm.

## Main results

* `Papers.arxiv_2107_07358.pseudoApproxAlg_spec`: cost and size guarantees of `pseudoApproxAlg`.
-/

public section

namespace Papers.arxiv_2107_07358

/-! ### Instance Distance Bounds and Pseudo-Approximation Algorithm -/

/-- Compute the minimum positive pairwise squared distance among `D` (`1` if none). -/
@[expose] public def minPosPairwiseSqDist (D : List RatPoint) : ℚ :=
  let posDists := (D.flatMap fun x => D.map (fun y => ratSqDist x y)).filter
    (fun q => decide (0 < q))
  listMinRat posDists 1

/-- Compute the maximum entry of the cost matrix `costMatrix D F` (`0` if empty). -/
@[expose] public def maxMatrixEntry (costs : List (List ℚ)) : ℚ :=
  (costs.flatten).foldl max 0

/-- Deterministic `(k' + 1)`-center pseudo-approximation algorithm for Euclidean `k`-Means on
demand list `D`, candidate facility list `F`, parameter `δ₀`, precision `eps'`, and budget `k'`. -/
@[expose] public def pseudoApproxAlg (D F : List RatPoint) (δ₀ eps' : ℚ) (k' : ℕ) :
    List RatPoint :=
  let costs := costMatrix D F
  let dMax := maxMatrixEntry costs
  let dMinPos := minPosPairwiseSqDist D
  let zLo := dMinPos / 64
  let zHi := 2 * (D.length : ℚ) * (dMax + 1)
  let nBisect := 4 * D.length + Nat.log 2 (dMax + 1).num.natAbs +
    Nat.log 2 dMinPos.den + Nat.log 2 eps'.den + 15
  let (z₁, z₂) := binarySearchLambda costs F δ₀ k' zLo zHi nBisect
  let st₁ := jvDualGrowth costs F.length z₁
  let st₂ := jvDualGrowth costs F.length z₂
  let O₁ := (List.range F.length).filter (fun i => st₁.isOpen.getD i false)
  let O₂ := (List.range F.length).filter (fun i => st₂.isOpen.getD i false)
  let I₁ := greedyMIS O₁ (distAdj F st₁.openTime δ₀)
  let I₂ := greedyMIS O₂ (distAdj F st₂.openTime δ₀)
  if I₁.length = k' then I₁.map (fun i => F.getD i [])
  else if I₂.length = k' then I₂.map (fun i => F.getD i [])
  else
    let V₂ := O₂.map (fun i => (i, true))
    let A := I₁.map (fun i => (i, false))
    let B := I₂.map (fun i => (i, true))
    let adj := disjointDistAdj F st₁.openTime st₂.openTime δ₀
    let (K, _) := interpolateDisjoint V₂ A B adj k'
    K.map (fun u => F.getD u.1 [])

/-! ### Helper Lemmas for Distance Bounds and Endpoints -/

private theorem foldl_max_ge_init' (l : List ℚ) (init : ℚ) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih => simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ih _)

private theorem foldl_max_ge_mem' (l : List ℚ) (init : ℚ) {a : ℚ} (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ht
    · exact (le_max_right init a).trans (foldl_max_ge_init' t _)
    · exact ih (max init b) ht

private theorem foldl_max_mem' (l : List ℚ) (init : ℚ) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => exact Or.inl rfl
  | cons b t ih =>
    simp only [List.foldl_cons]
    rcases ih (max init b) with heq | ht
    · rw [heq]
      rcases le_total init b with hle | hle
      · rw [max_eq_right hle]; exact Or.inr List.mem_cons_self
      · rw [max_eq_left hle]; exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem b ht)

/-- `maxMatrixEntry costs` is always nonnegative. -/
public theorem maxMatrixEntry_nonneg (costs : List (List ℚ)) : 0 ≤ maxMatrixEntry costs :=
  foldl_max_ge_init' costs.flatten 0

/-- Every entry in `costs.flatten` is bounded above by `maxMatrixEntry costs`. -/
public theorem le_maxMatrixEntry_of_mem {costs : List (List ℚ)} {q : ℚ} (hq : q ∈ costs.flatten) :
    q ≤ maxMatrixEntry costs :=
  foldl_max_ge_mem' costs.flatten 0 hq

/-- `maxMatrixEntry costs` is either `0` or an entry of `costs.flatten`. -/
public theorem maxMatrixEntry_eq_zero_or_mem (costs : List (List ℚ)) :
    maxMatrixEntry costs = 0 ∨ maxMatrixEntry costs ∈ costs.flatten :=
  foldl_max_mem' costs.flatten 0

/-- `minPosPairwiseSqDist D` is always strictly positive (falling back to `1` if all pairs are
coincident). -/
public theorem minPosPairwiseSqDist_pos_uncond (D : List RatPoint) :
    0 < minPosPairwiseSqDist D := by
  unfold minPosPairwiseSqDist
  set posDists := (D.flatMap fun x => D.map fun y => ratSqDist x y).filter fun q => decide (0 < q)
  by_cases hnil : posDists = []
  · rw [hnil, listMinRat_nil]; norm_num
  · exact of_decide_eq_true (List.mem_filter.mp (listMinRat_mem hnil 1)).2

/-- Whenever `D ⊆ F`, `minPosPairwiseSqDist D ≤ maxMatrixEntry (costMatrix D F) + 1`. -/
public theorem minPosPairwiseSqDist_le_maxMatrixEntry_add_one {D F : List RatPoint}
    (hDF : ∀ x ∈ D, x ∈ F) :
    minPosPairwiseSqDist D ≤ maxMatrixEntry (costMatrix D F) + 1 := by
  unfold minPosPairwiseSqDist
  set posDists := (D.flatMap fun x => D.map fun y => ratSqDist x y).filter fun q => decide (0 < q)
  by_cases hnil : posDists = []
  · rw [hnil, listMinRat_nil]; linarith [maxMatrixEntry_nonneg (costMatrix D F)]
  · have hmem := (List.mem_filter.mp (listMinRat_mem hnil 1)).1
    obtain ⟨x, hxD, hmap⟩ := List.mem_flatMap.mp hmem
    obtain ⟨y, hyD, heq⟩ := List.mem_map.mp hmap
    have hflat : ratSqDist x y ∈ (costMatrix D F).flatten := by
      rw [List.mem_flatten]
      refine ⟨F.map fun z => ratSqDist x z, List.mem_map_of_mem hxD,
        List.mem_map_of_mem (hDF y hyD)⟩
    have hle_max : ratSqDist x y ≤ maxMatrixEntry (costMatrix D F) :=
      le_maxMatrixEntry_of_mem hflat
    rw [← heq]; linarith

/-- Explicit characterization of `pseudoApproxAlg`. -/
public theorem pseudoApproxAlg_eq (D F : List RatPoint) (δ₀ eps' : ℚ) (k' : ℕ) :
    pseudoApproxAlg D F δ₀ eps' k' =
      let costs := costMatrix D F
      let dMax := maxMatrixEntry costs
      let dMinPos := minPosPairwiseSqDist D
      let zLo := dMinPos / 64
      let zHi := 2 * (D.length : ℚ) * (dMax + 1)
      let nBisect := 4 * D.length + Nat.log 2 (dMax + 1).num.natAbs +
        Nat.log 2 dMinPos.den + Nat.log 2 eps'.den + 15
      let (z₁, z₂) := binarySearchLambda costs F δ₀ k' zLo zHi nBisect
      let st₁ := jvDualGrowth costs F.length z₁
      let st₂ := jvDualGrowth costs F.length z₂
      let O₁ := (List.range F.length).filter (fun i => st₁.isOpen.getD i false)
      let O₂ := (List.range F.length).filter (fun i => st₂.isOpen.getD i false)
      let I₁ := greedyMIS O₁ (distAdj F st₁.openTime δ₀)
      let I₂ := greedyMIS O₂ (distAdj F st₂.openTime δ₀)
      if I₁.length = k' then I₁.map (fun i => F.getD i [])
      else if I₂.length = k' then I₂.map (fun i => F.getD i [])
      else
        let V₂ := O₂.map (fun i => (i, true))
        let A := I₁.map (fun i => (i, false))
        let B := I₂.map (fun i => (i, true))
        let adj := disjointDistAdj F st₁.openTime st₂.openTime δ₀
        let (K, _) := interpolateDisjoint V₂ A B adj k'
        K.map (fun u => F.getD u.1 []) := rfl

private theorem toEuclidean_inj {dim : ℕ} {x y : RatPoint} (hx : x.length = dim)
    (hy : y.length = dim) (heq : toEuclidean dim x = toEuclidean dim y) : x = y := by
  apply List.ext_getElem (hx.trans hy.symm)
  intro r hr1 hr2
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin dim) => v.ofLp ⟨r, hx ▸ hr1⟩) heq
  rw [toEuclidean_apply, toEuclidean_apply] at hcoord
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2, Option.getD_some] at hcoord
  exact_mod_cast hcoord

private theorem ratSqDist_pos_of_ne {dim : ℕ} {x y : RatPoint} (hx : x.length = dim)
    (hy : y.length = dim) (hne : x ≠ y) : 0 < ratSqDist x y := by
  have hreal : (ratSqDist x y : ℝ) = sqDist (toEuclidean dim x) (toEuclidean dim y) :=
    ratSqDist_eq_sqDist hx hy
  have hne_e : toEuclidean dim x ≠ toEuclidean dim y := fun h => hne (toEuclidean_inj hx hy h)
  have hpos : (0 : ℝ) < sqDist (toEuclidean dim x) (toEuclidean dim y) := by
    rw [sqDist_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_e))
  rw [← hreal] at hpos
  exact_mod_cast hpos

private theorem optFacilityLocationLP_sub_le_optKMeansLP {ιF ιD : Type*} {F : Finset ιF}
    {D : Finset ιD} {c : ιD → ιF → ℝ} {k : ℕ} {lam : ℝ} (hF : F.Nonempty) (hk : 1 ≤ k)
    (hc : ∀ j ∈ D, ∀ i ∈ F, 0 ≤ c j i) (hlam : 0 ≤ lam) :
    optFacilityLocationLP F D c lam - lam * (k : ℝ) ≤ optKMeansLP F D c k := by
  apply le_optKMeansLP hF hk
  intro sol
  let flSol : FacilityLocationLPSol F D :=
    { x := sol.x
      y := sol.y
      x_nonneg := sol.x_nonneg
      y_nonneg := sol.y_nonneg
      assign_ge_one := sol.assign_ge_one
      x_le_y := sol.x_le_y }
  have hle := optFacilityLocationLP_le hc hlam flSol
  rw [FacilityLocationLPSol.obj_eq_sum] at hle
  rw [KMeansLPSol.obj_eq_sum]
  dsimp only [flSol] at hle
  have hsum := mul_le_mul_of_nonneg_left sol.sum_y_le hlam
  linarith

private theorem minPosPairwiseSqDist_pos {dim : ℕ} {D : List RatPoint}
    (hDlen : ∀ x ∈ D, x.length = dim) (hge2 : 2 ≤ (dedupRatPoints D).length) :
    0 < minPosPairwiseSqDist D := by
  have h0 : 0 < (dedupRatPoints D).length := by omega
  have h1 : 1 < (dedupRatPoints D).length := by omega
  have hx := mem_dedupRatPoints.mp (List.getElem_mem h0)
  have hy := mem_dedupRatPoints.mp (List.getElem_mem h1)
  have hne : (dedupRatPoints D)[0]'h0 ≠ (dedupRatPoints D)[1]'h1 := fun h => by
    have := List.nodup_iff_injective_getElem.mp (nodup_dedupRatPoints D)
      (a₁ := ⟨0, h0⟩) (a₂ := ⟨1, h1⟩) h
    simp at this
  have hne_l : ((D.flatMap fun x => D.map (fun y => ratSqDist x y)).filter
      (fun q => decide (0 < q))) ≠ [] := fun hnil => by
    have hm : ratSqDist ((dedupRatPoints D)[0]'h0) ((dedupRatPoints D)[1]'h1) ∈
        (D.flatMap fun x => D.map (fun y => ratSqDist x y)).filter
          (fun q => decide (0 < q)) :=
      List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_, hx, List.mem_map_of_mem hy⟩,
        decide_eq_true (ratSqDist_pos_of_ne (hDlen _ hx) (hDlen _ hy) hne)⟩
    rw [hnil] at hm; cases hm
  exact of_decide_eq_true (List.mem_filter.mp (listMinRat_mem hne_l 1)).2

private theorem minPosPairwiseSqDist_le {dim : ℕ} {D : List RatPoint}
    (hDlen : ∀ x ∈ D, x.length = dim) {x y : RatPoint} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :
    minPosPairwiseSqDist D ≤ ratSqDist x y := by
  apply listMinRat_le
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x, hx, List.mem_map_of_mem hy⟩,
    decide_eq_true (ratSqDist_pos_of_ne (hDlen x hx) (hDlen y hy) hne)⟩

private theorem optKMeansLP_ge_quarter_dMinPos {dim : ℕ} {D F : List RatPoint}
    (hDlen : ∀ x ∈ D, x.length = dim) (hFne : F ≠ [])
    {k' : ℕ} (hk' : 1 ≤ k') (hk'_lt : k' < (dedupRatPoints D).length) :
    (minPosPairwiseSqDist D : ℝ) / 4 ≤
      optKMeansLP (Finset.univ : Finset (Fin F.length)) (Finset.univ : Finset (Fin D.length))
        (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) k' := by
  classical
  set dMin := minPosPairwiseSqDist D
  have hdMin_pos : (0 : ℚ) < dMin := minPosPairwiseSqDist_pos hDlen (by omega)
  have hrep : ∀ u ∈ dedupRatPoints D, ∃ j : Fin D.length, D[j] = u := by
    intro u hu
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (mem_dedupRatPoints.mp hu)
    exact ⟨⟨idx, hidx⟩, hget⟩
  let fRep : Fin (dedupRatPoints D).length → Fin D.length := fun r =>
    (hrep (dedupRatPoints D)[r] (List.getElem_mem r.isLt)).choose
  have hfRep_eq : ∀ r : Fin (dedupRatPoints D).length, D[fRep r] = (dedupRatPoints D)[r] :=
    fun r => (hrep (dedupRatPoints D)[r] (List.getElem_mem r.isLt)).choose_spec
  have hfRep_inj : Function.Injective fRep := by
    intro r₁ r₂ heq
    have h1 : D[fRep r₁] = D[fRep r₂] := congrArg (fun j : Fin D.length => D[j]) heq
    have hD_eq : (dedupRatPoints D)[r₁] = (dedupRatPoints D)[r₂] := by
      rw [← hfRep_eq r₁, ← hfRep_eq r₂]; exact h1
    exact List.nodup_iff_injective_getElem.mp (nodup_dedupRatPoints D) hD_eq
  let R : Finset (Fin D.length) := Finset.univ.image fRep
  have hR_card : R.card = (dedupRatPoints D).length := by
    rw [Finset.card_image_of_injective _ hfRep_inj, Finset.card_univ, Fintype.card_fin]
  have hR_sep : ∀ j₁ ∈ R, ∀ j₂ ∈ R, j₁ ≠ j₂ →
      (dMin : ℝ) ≤ sqDist (toEuclidean dim D[j₁]) (toEuclidean dim D[j₂]) := by
    intro j₁ hj₁ j₂ hj₂ hne
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hj₂
    have hr_ne : r₁ ≠ r₂ := fun h => hne (congrArg fRep h)
    have hD_ne : D[fRep r₁] ≠ D[fRep r₂] := by
      rw [hfRep_eq r₁, hfRep_eq r₂]
      intro h
      exact hr_ne (List.nodup_iff_injective_getElem.mp (nodup_dedupRatPoints D) h)
    have hm1 : D[fRep r₁] ∈ D := List.getElem_mem (fRep r₁).isLt
    have hm2 : D[fRep r₂] ∈ D := List.getElem_mem (fRep r₂).isLt
    have hrat := ratSqDist_eq_sqDist (hDlen _ hm1) (hDlen _ hm2)
    rw [← hrat]
    exact_mod_cast minPosPairwiseSqDist_le hDlen hm1 hm2 hD_ne
  let lam : ℝ := (dMin : ℝ) / 4
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    have : (0 : ℝ) < (dMin : ℝ) := by exact_mod_cast hdMin_pos
    linarith
  let dual : FacilityLocationDual (Finset.univ : Finset (Fin F.length))
      (Finset.univ : Finset (Fin D.length))
      (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) lam :=
    { alpha := fun j => if j ∈ R then lam else 0
      alpha_nonneg := fun j _ => by split_ifs <;> linarith
      dual_le := fun i _ => by
        let act : Finset (Fin D.length) := R.filter (fun j =>
          sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]) < lam)
        have hact_le1 : act.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro j₁ hj₁ j₂ hj₂
          by_contra hne
          have h1 := Finset.mem_filter.mp hj₁
          have h2 := Finset.mem_filter.mp hj₂
          have hsep := hR_sep j₁ h1.1 j₂ h2.1 hne
          have htri := sqrt_sqDist_triangle (toEuclidean dim D[j₁])
            (toEuclidean dim F[i]) (toEuclidean dim D[j₂])
          rw [sqDist_comm (toEuclidean dim F[i])] at htri
          have hs1 : Real.sqrt (sqDist (toEuclidean dim D[j₁]) (toEuclidean dim F[i])) <
              Real.sqrt lam := Real.sqrt_lt_sqrt (sqDist_nonneg _ _) h1.2
          have hs2 : Real.sqrt (sqDist (toEuclidean dim D[j₂]) (toEuclidean dim F[i])) <
              Real.sqrt lam := Real.sqrt_lt_sqrt (sqDist_nonneg _ _) h2.2
          have hsum_lt : Real.sqrt (sqDist (toEuclidean dim D[j₁]) (toEuclidean dim D[j₂])) <
              2 * Real.sqrt lam := by linarith
          have hsq : sqDist (toEuclidean dim D[j₁]) (toEuclidean dim D[j₂]) < 4 * lam := by
            have hnn := Real.sqrt_nonneg (sqDist (toEuclidean dim D[j₁]) (toEuclidean dim D[j₂]))
            have hlt2 : Real.sqrt (sqDist (toEuclidean dim D[j₁]) (toEuclidean dim D[j₂])) ^ 2 <
                (2 * Real.sqrt lam) ^ 2 := by nlinarith
            rw [Real.sq_sqrt (sqDist_nonneg _ _), mul_pow, Real.sq_sqrt hlam_pos.le] at hlt2
            linarith
          dsimp only [lam] at hsq
          linarith
        have hsum_eq : ∑ j : Fin D.length,
            max 0 ((if j ∈ R then lam else 0) -
              sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) =
            ∑ j ∈ act, (lam - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) := by
          calc ∑ j : Fin D.length,
                max 0 ((if j ∈ R then lam else 0) -
                  sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))
              = ∑ j ∈ act, max 0 ((if j ∈ R then lam else 0) -
                  sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
                  by_cases hjR : j ∈ R
                  · simp only [hjR, ↓reduceIte]
                    have hge : lam ≤ sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]) := by
                      by_contra hlt; push Not at hlt
                      exact hnot (Finset.mem_filter.mpr ⟨hjR, hlt⟩)
                    exact max_eq_left (by linarith)
                  · simp only [hjR, ↓reduceIte]
                    have hnn := sqDist_nonneg (toEuclidean dim D[j]) (toEuclidean dim F[i])
                    exact max_eq_left (by linarith)
            _ = ∑ j ∈ act, (lam - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have h1 := Finset.mem_filter.mp hj
                  simp only [h1.1, ↓reduceIte]
                  exact max_eq_right (by linarith [h1.2])
        rw [hsum_eq]
        calc ∑ j ∈ act, (lam - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))
            ≤ ∑ _j ∈ act, lam := Finset.sum_le_sum fun j _ => by
                have hnn := sqDist_nonneg (toEuclidean dim D[j]) (toEuclidean dim F[i])
                linarith
          _ = (act.card : ℝ) * lam := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * lam := mul_le_mul_of_nonneg_right (by exact_mod_cast hact_le1) hlam_pos.le
          _ = lam := one_mul lam }
  have hFne_fin : (Finset.univ : Finset (Fin F.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil hFne⟩, Finset.mem_univ _⟩
  have hweak := dual_sub_le_optKMeansLP hFne_fin hk' hlam_pos.le dual
  have hobj : dual.obj = ((dedupRatPoints D).length : ℝ) * lam := by
    rw [FacilityLocationDual.obj_eq_sum]
    simp only [dual, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      hR_card]
  rw [hobj] at hweak
  have hk_le : (k' : ℝ) + 1 ≤ ((dedupRatPoints D).length : ℝ) := by exact_mod_cast hk'_lt
  dsimp only [lam] at hweak hlam_pos
  nlinarith

private theorem runJVCount_zLo_ge {dim : ℕ} {D F : List RatPoint}
    (hDlen : ∀ x ∈ D, x.length = dim) (hFne : F ≠ []) (hFlen : ∀ y ∈ F, y.length = dim)
    (hDF : ∀ x ∈ D, x ∈ F) {δ₀ : ℚ} (hδ0 : 0 ≤ (δ₀ : ℝ)) (hδ4 : (δ₀ : ℝ) ≤ 4)
    {k' : ℕ} (hk' : 1 ≤ k') (hk'_lt : k' < (dedupRatPoints D).length) :
    k' ≤ runJVCount (costMatrix D F) F δ₀ (minPosPairwiseSqDist D / 64) := by
  classical
  set dMin := minPosPairwiseSqDist D
  have hdMin_pos : (0 : ℚ) < dMin := minPosPairwiseSqDist_pos hDlen (by omega)
  set zLo : ℚ := dMin / 64
  have hzLo : 0 < zLo := by dsimp [zLo]; positivity
  set out := jvDualGrowth_toOutput D F hDlen hFne hFlen hzLo
  set st := jvDualGrowth (costMatrix D F) F.length zLo
  obtain ⟨_, hO_eq, ht_eq⟩ := jvDualGrowth_toOutput_fields D F hDlen hFne hFlen hzLo
  have hα_le : ∀ j : Fin D.length, out.alpha j ≤ (zLo : ℝ) := by
    intro j
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (hDF D[j] (List.getElem_mem j.isLt))
    let fi : Fin F.length := ⟨idx, hidx⟩
    have hdual := out.dual_le fi (Finset.mem_univ _)
    have hterm : max 0 (out.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[fi])) ≤
        ∑ j' : Fin D.length,
          max 0 (out.alpha j' - sqDist (toEuclidean dim D[j']) (toEuclidean dim F[fi])) :=
      Finset.single_le_sum
        (f := fun j' : Fin D.length =>
          max 0 (out.alpha j' - sqDist (toEuclidean dim D[j']) (toEuclidean dim F[fi])))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ j)
    have hzero : sqDist (toEuclidean dim D[j]) (toEuclidean dim F[fi]) = 0 := by
      have hEq : F[fi] = D[j] := hget
      rw [hEq, sqDist_self]
    rw [hzero, sub_zero] at hterm
    linarith [le_max_right (0 : ℝ) (out.alpha j)]
  set O := (List.range F.length).filter (fun i => st.isOpen.getD i false)
  set I := greedyMIS O (distAdj F st.openTime δ₀)
  obtain ⟨hI_sub, _, _, hI_dom⟩ :=
    greedyMIS_spec O (distAdj F st.openTime δ₀)
      (distAdj_irrefl F st.openTime δ₀) (distAdj_sym F st.openTime δ₀)
  have hnear : ∀ r : Fin (dedupRatPoints D).length,
      ∃ i : Fin F.length, i.val ∈ I ∧
        Real.sqrt (sqDist (toEuclidean dim (dedupRatPoints D)[r]) (toEuclidean dim F[i])) ≤
          3 * Real.sqrt (zLo : ℝ) := by
    intro r
    obtain ⟨idx, hidx, hget⟩ :=
      List.getElem_of_mem (mem_dedupRatPoints.mp (List.getElem_mem r.isLt))
    let j : Fin D.length := ⟨idx, hidx⟩
    have hDj : D[j] = (dedupRatPoints D)[r] := hget
    set w := out.witness j
    have hwO : w.val ∈ O := List.mem_filter.mpr
      ⟨List.mem_range.mpr w.isLt, (hO_eq w).mp (out.witness_mem j (Finset.mem_univ j))⟩
    have hdj : sqDist (toEuclidean dim D[j]) (toEuclidean dim F[w]) ≤ (zLo : ℝ) :=
      (out.witness_dist j (Finset.mem_univ j)).trans (hα_le j)
    have htw : out.openTime w ≤ (zLo : ℝ) :=
      (out.witness_time j (Finset.mem_univ j)).trans (hα_le j)
    have htw_nn : 0 ≤ out.openTime w :=
      out.openTime_nonneg w (out.witness_mem j (Finset.mem_univ j))
    rcases hI_dom w.val hwO with hwI | ⟨i, hiI, hadj⟩
    · refine ⟨w, hwI, ?_⟩
      rw [← hDj]
      calc Real.sqrt (sqDist (toEuclidean dim D[j]) (toEuclidean dim F[w]))
          ≤ Real.sqrt (zLo : ℝ) := Real.sqrt_le_sqrt hdj
        _ ≤ 3 * Real.sqrt (zLo : ℝ) := by linarith [Real.sqrt_nonneg (zLo : ℝ)]
    · have hi_lt : i < F.length := List.mem_range.mp (List.mem_filter.mp (hI_sub i hiI)).1
      let fi : Fin F.length := ⟨i, hi_lt⟩
      refine ⟨fi, hiI, ?_⟩
      rw [distAdj_eq_true_iff] at hadj
      have hfw : F.getD w.val [] = F[w] := by simp [List.getD_eq_getElem?_getD, w.isLt]
      have hfi : F.getD i [] = F[fi] := by simp [List.getD_eq_getElem?_getD, hi_lt, fi]
      have hwi_q : ratSqDist F[w] F[fi] ≤ δ₀ * st.openTime.getD w.val 0 := by
        rw [← hfw, ← hfi]
        exact hadj.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by exact_mod_cast hδ0))
      have hwi : sqDist (toEuclidean dim F[w]) (toEuclidean dim F[fi]) ≤ 4 * (zLo : ℝ) := by
        have hrat := ratSqDist_eq_sqDist (hFlen F[w] (List.getElem_mem w.isLt))
          (hFlen F[fi] (List.getElem_mem fi.isLt))
        rw [← hrat]
        have hwi_r : (ratSqDist F[w] F[fi] : ℝ) ≤
            (δ₀ : ℝ) * (st.openTime.getD w.val 0 : ℝ) := by exact_mod_cast hwi_q
        rw [← ht_eq w] at hwi_r
        nlinarith
      rw [← hDj]
      have htri := sqrt_sqDist_triangle (toEuclidean dim D[j]) (toEuclidean dim F[w])
        (toEuclidean dim F[fi])
      have hs1 : Real.sqrt (sqDist (toEuclidean dim D[j]) (toEuclidean dim F[w])) ≤
          Real.sqrt (zLo : ℝ) := Real.sqrt_le_sqrt hdj
      have hs2 : Real.sqrt (sqDist (toEuclidean dim F[w]) (toEuclidean dim F[fi])) ≤
          2 * Real.sqrt (zLo : ℝ) := by
        calc Real.sqrt (sqDist (toEuclidean dim F[w]) (toEuclidean dim F[fi]))
            ≤ Real.sqrt (4 * (zLo : ℝ)) := Real.sqrt_le_sqrt hwi
          _ = Real.sqrt 4 * Real.sqrt (zLo : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (zLo : ℝ) := by
                have h4 : Real.sqrt 4 = 2 := by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                rw [h4]
      linarith
  let mapI : Fin (dedupRatPoints D).length → Fin F.length := fun r => (hnear r).choose
  have hmap_mem : ∀ r, (mapI r).val ∈ I := fun r => (hnear r).choose_spec.1
  have hmap_inj : Function.Injective mapI := by
    intro r₁ r₂ heq
    by_contra hne
    have hD_ne : (dedupRatPoints D)[r₁] ≠ (dedupRatPoints D)[r₂] := fun h =>
      hne (List.nodup_iff_injective_getElem.mp (nodup_dedupRatPoints D) h)
    have hsep : (dMin : ℝ) ≤ sqDist (toEuclidean dim (dedupRatPoints D)[r₁])
        (toEuclidean dim (dedupRatPoints D)[r₂]) := by
      have hm1 : (dedupRatPoints D)[r₁] ∈ D := mem_dedupRatPoints.mp (List.getElem_mem r₁.isLt)
      have hm2 : (dedupRatPoints D)[r₂] ∈ D := mem_dedupRatPoints.mp (List.getElem_mem r₂.isLt)
      have hrat := ratSqDist_eq_sqDist (hDlen _ hm1) (hDlen _ hm2)
      rw [← hrat]
      exact_mod_cast minPosPairwiseSqDist_le hDlen hm1 hm2 hD_ne
    have hs1 := (hnear r₁).choose_spec.2
    have hs2 : Real.sqrt (sqDist (toEuclidean dim (dedupRatPoints D)[r₂])
        (toEuclidean dim F[mapI r₁])) ≤ 3 * Real.sqrt (zLo : ℝ) := by
      have hEqF : F[mapI r₁] = F[mapI r₂] := congrArg (fun i : Fin F.length => F[i]) heq
      rw [hEqF]
      exact (hnear r₂).choose_spec.2
    have htri := sqrt_sqDist_triangle (toEuclidean dim (dedupRatPoints D)[r₁])
      (toEuclidean dim F[mapI r₁]) (toEuclidean dim (dedupRatPoints D)[r₂])
    rw [sqDist_comm (toEuclidean dim F[mapI r₁])] at htri
    have hsum_le : Real.sqrt (sqDist (toEuclidean dim (dedupRatPoints D)[r₁])
        (toEuclidean dim (dedupRatPoints D)[r₂])) ≤ 6 * Real.sqrt (zLo : ℝ) := by linarith
    have hsq_le : sqDist (toEuclidean dim (dedupRatPoints D)[r₁])
        (toEuclidean dim (dedupRatPoints D)[r₂]) ≤ 36 * (zLo : ℝ) := by
      have hnn := Real.sqrt_nonneg (sqDist (toEuclidean dim (dedupRatPoints D)[r₁])
        (toEuclidean dim (dedupRatPoints D)[r₂]))
      have h2 : Real.sqrt (sqDist (toEuclidean dim (dedupRatPoints D)[r₁])
          (toEuclidean dim (dedupRatPoints D)[r₂])) ^ 2 ≤ (6 * Real.sqrt (zLo : ℝ)) ^ 2 := by
        nlinarith
      rw [Real.sq_sqrt (sqDist_nonneg _ _), mul_pow, Real.sq_sqrt (by exact_mod_cast hzLo.le)] at h2
      linarith
    have h36 : 36 * (zLo : ℝ) < (dMin : ℝ) := by
      have hd_r : (0 : ℝ) < (dMin : ℝ) := by exact_mod_cast hdMin_pos
      have hz_r : (zLo : ℝ) = (dMin : ℝ) / 64 := by dsimp [zLo]; push_cast; rfl
      linarith
    linarith
  have hcard : (dedupRatPoints D).length ≤ I.length := by
    have hsub : Finset.univ.image (fun r => (mapI r).val) ⊆ I.toFinset := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (hmap_mem r)
    have hinj : Function.Injective (fun r => (mapI r).val) := fun _ _ h => hmap_inj (Fin.ext h)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.trans (List.toFinset_card_le I)
  change k' ≤ I.length
  omega

private theorem runJVCount_zHi_le {dim : ℕ} {D F : List RatPoint}
    (hDne : D ≠ []) (hDlen : ∀ x ∈ D, x.length = dim) (hFne : F ≠ [])
    (hFlen : ∀ y ∈ F, y.length = dim) {δ₀ : ℚ} (hδ2 : 2 < (δ₀ : ℝ)) {k' : ℕ} (hk' : 1 ≤ k') :
    runJVCount (costMatrix D F) F δ₀
      (2 * (D.length : ℚ) * (maxMatrixEntry (costMatrix D F) + 1)) ≤ k' := by
  set costs := costMatrix D F
  set dMax := maxMatrixEntry costs
  have hdMax_nn : 0 ≤ dMax := foldl_max_ge_init' _ 0
  have hDpos : 0 < D.length := List.length_pos_of_ne_nil hDne
  set zHi : ℚ := 2 * (D.length : ℚ) * (dMax + 1)
  have hzHi : 0 < zHi := by
    have h1 : (0 : ℚ) < (D.length : ℚ) := by exact_mod_cast hDpos
    have h2 : (0 : ℚ) < dMax + 1 := by linarith
    dsimp [zHi]; positivity
  set out := jvDualGrowth_toOutput D F hDlen hFne hFlen hzHi
  set st := jvDualGrowth costs F.length zHi
  obtain ⟨_, hO_eq, ht_eq⟩ := jvDualGrowth_toOutput_fields D F hDlen hFne hFlen hzHi
  have ht_ge : ∀ i : Fin F.length, i ∈ out.openF → 2 * ((dMax : ℝ) + 1) ≤ out.openTime i := by
    intro i hi
    have htight := out.tight i hi
    have hsum_le : ∑ j : Fin D.length,
        max 0 (out.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) ≤
        (D.length : ℝ) * out.openTime i := by
      calc ∑ j : Fin D.length,
            max 0 (out.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))
          ≤ ∑ _j : Fin D.length, out.openTime i := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hlt : sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]) < out.alpha j
              · rw [max_eq_right (by linarith)]
                have hge := out.openTime_ge i hi j (Finset.mem_univ j) hlt
                linarith [sqDist_nonneg (toEuclidean dim D[j]) (toEuclidean dim F[i])]
              · rw [max_eq_left (by linarith)]
                exact out.openTime_nonneg i hi
        _ = (D.length : ℝ) * out.openTime i := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [htight] at hsum_le
    have hn_pos : (0 : ℝ) < (D.length : ℝ) := by exact_mod_cast hDpos
    have hz_r : (zHi : ℝ) = (D.length : ℝ) * (2 * ((dMax : ℝ) + 1)) := by
      dsimp [zHi]; push_cast; ring
    nlinarith
  have hpair_le : ∀ i i' : Fin F.length,
      sqDist (toEuclidean dim F[i]) (toEuclidean dim F[i']) ≤ 4 * (dMax : ℝ) := by
    intro i i'
    let j₀ : Fin D.length := ⟨0, hDpos⟩
    have hcost_le : ∀ r : Fin F.length,
        sqDist (toEuclidean dim D[j₀]) (toEuclidean dim F[r]) ≤ (dMax : ℝ) := by
      intro r
      have hrat := ratSqDist_eq_sqDist (hDlen D[j₀] (List.getElem_mem j₀.isLt))
        (hFlen F[r] (List.getElem_mem r.isLt))
      rw [← hrat]
      have hmem : ratSqDist D[j₀] F[r] ∈ costs.flatten := by
        rw [List.mem_flatten]
        exact ⟨F.map (fun y => ratSqDist D[j₀] y),
          List.mem_map_of_mem (List.getElem_mem j₀.isLt),
          List.mem_map_of_mem (List.getElem_mem r.isLt)⟩
      exact_mod_cast foldl_max_ge_mem' costs.flatten 0 hmem
    have htri := sqrt_sqDist_triangle (toEuclidean dim F[i]) (toEuclidean dim D[j₀])
      (toEuclidean dim F[i'])
    rw [sqDist_comm (toEuclidean dim F[i]) (toEuclidean dim D[j₀])] at htri
    have hs1 : Real.sqrt (sqDist (toEuclidean dim D[j₀]) (toEuclidean dim F[i])) ≤
        Real.sqrt (dMax : ℝ) := Real.sqrt_le_sqrt (hcost_le i)
    have hs2 : Real.sqrt (sqDist (toEuclidean dim D[j₀]) (toEuclidean dim F[i'])) ≤
        Real.sqrt (dMax : ℝ) := Real.sqrt_le_sqrt (hcost_le i')
    have hsum_le : Real.sqrt (sqDist (toEuclidean dim F[i]) (toEuclidean dim F[i'])) ≤
        2 * Real.sqrt (dMax : ℝ) := by linarith
    have hnn := Real.sqrt_nonneg (sqDist (toEuclidean dim F[i]) (toEuclidean dim F[i']))
    have h2 : Real.sqrt (sqDist (toEuclidean dim F[i]) (toEuclidean dim F[i'])) ^ 2 ≤
        (2 * Real.sqrt (dMax : ℝ)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (sqDist_nonneg _ _), mul_pow, Real.sq_sqrt (by exact_mod_cast hdMax_nn)] at h2
    linarith
  set O := (List.range F.length).filter (fun i => st.isOpen.getD i false)
  set I := greedyMIS O (distAdj F st.openTime δ₀)
  obtain ⟨hI_sub, hI_nd, hI_ind, _⟩ :=
    greedyMIS_spec O (distAdj F st.openTime δ₀)
      (distAdj_irrefl F st.openTime δ₀) (distAdj_sym F st.openTime δ₀)
  have hI_le1 : I.length ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h0 : 0 < I.length := by omega
    have h1 : 1 < I.length := by omega
    set i₁ := I[0]'h0
    set i₂ := I[1]'h1
    have hne : i₁ ≠ i₂ := by
      intro h
      have := List.nodup_iff_injective_getElem.mp hI_nd (a₁ := ⟨0, h0⟩) (a₂ := ⟨1, h1⟩) h
      simp at this
    have hi₁O := List.mem_filter.mp (hI_sub i₁ (List.getElem_mem h0))
    have hi₂O := List.mem_filter.mp (hI_sub i₂ (List.getElem_mem h1))
    have hi₁_lt : i₁ < F.length := List.mem_range.mp hi₁O.1
    have hi₂_lt : i₂ < F.length := List.mem_range.mp hi₂O.1
    let fi₁ : Fin F.length := ⟨i₁, hi₁_lt⟩
    let fi₂ : Fin F.length := ⟨i₂, hi₂_lt⟩
    have hnonadj := hI_ind i₁ (List.getElem_mem h0) i₂ (List.getElem_mem h1)
    have hgt_q := distAdj_eq_false_gt hne hnonadj
    have hgt_r : (δ₀ : ℝ) * min (st.openTime.getD i₁ 0 : ℝ) (st.openTime.getD i₂ 0 : ℝ) <
        (ratSqDist (F.getD i₁ []) (F.getD i₂ []) : ℝ) := by exact_mod_cast hgt_q
    have hget1 : F.getD i₁ [] = F[fi₁] := by simp [List.getD_eq_getElem?_getD, hi₁_lt, fi₁]
    have hget2 : F.getD i₂ [] = F[fi₂] := by simp [List.getD_eq_getElem?_getD, hi₂_lt, fi₂]
    have hrat := ratSqDist_eq_sqDist (hFlen F[fi₁] (List.getElem_mem fi₁.isLt))
      (hFlen F[fi₂] (List.getElem_mem fi₂.isLt))
    rw [hget1, hget2, hrat, ← ht_eq fi₁, ← ht_eq fi₂] at hgt_r
    have ht1 := ht_ge fi₁ ((hO_eq fi₁).mpr hi₁O.2)
    have ht2 := ht_ge fi₂ ((hO_eq fi₂).mpr hi₂O.2)
    have hmin : 2 * ((dMax : ℝ) + 1) ≤ min (out.openTime fi₁) (out.openTime fi₂) := le_min ht1 ht2
    have hpair := hpair_le fi₁ fi₂
    have hdMax_r : (0 : ℝ) ≤ (dMax : ℝ) := by exact_mod_cast hdMax_nn
    nlinarith
  change I.length ≤ k'
  omega

private theorem nat_cube_mul_pow_le (n : ℕ) :
    32 * n ^ 3 * 2 ^ n ≤ 2 ^ (4 * n + 10) := by
  have hn_le : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h3 : n ^ 3 ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_left hn_le 3
  calc 32 * n ^ 3 * 2 ^ n
      ≤ 32 * (2 ^ n) ^ 3 * 2 ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
    _ = 2 ^ 5 * 2 ^ (3 * n) * 2 ^ n := by rw [← pow_mul, mul_comm n 3]; norm_num
    _ = 2 ^ (4 * n + 5) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (4 * n + 10) := Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Factored Cost Lemmas for Exact-Size and Interpolated Outcomes -/

private theorem exact_mis_cost_bound {dim : ℕ} {D F : List RatPoint} {δ₀ eps' z : ℚ} {k' : ℕ}
    (hDlen : ∀ x ∈ D, x.length = dim) (hFne : F ≠ []) (hFlen : ∀ y ∈ F, y.length = dim)
    (hk' : 1 ≤ k') (hδ_lo : deltaStar ≤ (δ₀ : ℝ)) (heps : 0 < eps') (hz : 0 < z)
    (hopt_nn : 0 ≤ optKMeansLP (Finset.univ : Finset (Fin F.length))
      (Finset.univ : Finset (Fin D.length))
      (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) k')
    (I : List ℕ)
    (hsub : ∀ u ∈ I, u ∈ (List.range F.length).filter
      (fun i => (jvDualGrowth (costMatrix D F) F.length z).isOpen.getD i false))
    (hnd : I.Nodup)
    (hind : ∀ u ∈ I, ∀ v ∈ I,
      distAdj F (jvDualGrowth (costMatrix D F) F.length z).openTime δ₀ u v = false)
    (hdom : ∀ v ∈ (List.range F.length).filter
      (fun i => (jvDualGrowth (costMatrix D F) F.length z).isOpen.getD i false),
      v ∈ I ∨ ∃ u ∈ I,
        distAdj F (jvDualGrowth (costMatrix D F) F.length z).openTime δ₀ v u = true)
    (hlen : I.length = k') :
    let S := I.map (fun i => F.getD i [])
    S ≠ [] ∧ S.length ≤ k' + 1 ∧ (∀ s ∈ S, s ∈ F) ∧
    (ratKMeansCost D S : ℝ) ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps' : ℝ)) *
      optKMeansLP (Finset.univ : Finset (Fin F.length)) (Finset.univ : Finset (Fin D.length))
        (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) k' := by
  classical
  have hFne_fin : (Finset.univ : Finset (Fin F.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil hFne⟩, Finset.mem_univ _⟩
  set st := jvDualGrowth (costMatrix D F) F.length z
  set O := (List.range F.length).filter (fun i => st.isOpen.getD i false)
  set out := jvDualGrowth_toOutput D F hDlen hFne hFlen hz
  obtain ⟨_, hO_eq, ht_eq⟩ := jvDualGrowth_toOutput_fields D F hDlen hFne hFlen hz
  set S := I.map (fun i => F.getD i [])
  have hSne : S ≠ [] := by
    intro h; have : I.length = 0 := by simpa [S] using congrArg List.length h
    omega
  have hS_sub : ∀ s ∈ S, s ∈ F := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hi_lt : i < F.length := List.mem_range.mp (List.mem_filter.mp (hsub i hi)).1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
    exact List.getElem_mem hi_lt
  have hS_len_dim : ∀ s ∈ S, s.length = dim := fun s hs => hFlen s (hS_sub s hs)
  let IS : Finset (Fin F.length) := Finset.univ.filter (fun i => i.val ∈ I)
  have hIS_card : IS.card = k' := by
    have hbij : IS.card = I.toFinset.card := by
      refine Finset.card_bij (fun i _ => i.val)
        (fun i hi => List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h) (fun b hb => ?_)
      have hbI := List.mem_toFinset.mp hb
      have hb_lt : b < F.length := List.mem_range.mp (List.mem_filter.mp (hsub b hbI)).1
      exact ⟨⟨b, hb_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbI⟩, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup hnd, hlen]
  have himg : (S.map (toEuclidean dim)).toFinset = IS.image (fun i => toEuclidean dim F[i]) := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, IS, Finset.mem_filter,
      Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      have hi_lt : i < F.length := List.mem_range.mp (List.mem_filter.mp (hsub i hi)).1
      refine ⟨⟨i, hi_lt⟩, hi, ?_⟩
      simp [List.getD_eq_getElem?_getD, hi_lt]
    · rintro ⟨i, hi, rfl⟩
      exact ⟨F.getD i.val [], ⟨i.val, hi, rfl⟩, by simp [List.getD_eq_getElem?_getD, i.isLt]⟩
  have hIS_subO : IS ⊆ out.openF := fun i hi =>
    (hO_eq i).mpr (List.mem_filter.mp (hsub i.val (Finset.mem_filter.mp hi).2)).2
  have hδ2 : 2 < (δ₀ : ℝ) := lt_of_lt_of_le two_lt_deltaStar hδ_lo
  have hcost := refined_lmp_perturbed hFne_fin hδ_lo le_rfl out out.openTime
    (K := IS) (I := IS) (τ := 0) (Finset.Subset.refl IS)
    (fun i hi i' hi' hne => by
      have hna := hind i.val (Finset.mem_filter.mp hi).2 i'.val (Finset.mem_filter.mp hi').2
      have hgt := distAdj_eq_false_gt (Fin.val_ne_of_ne hne) hna
      have hgt_r : (δ₀ : ℝ) * min (st.openTime.getD i.val 0 : ℝ)
          (st.openTime.getD i'.val 0 : ℝ) <
          (ratSqDist (F.getD i.val []) (F.getD i'.val []) : ℝ) := by exact_mod_cast hgt
      have hg1 : F.getD i.val [] = F[i] := by simp [List.getD_eq_getElem?_getD, i.isLt]
      have hg2 : F.getD i'.val [] = F[i'] := by simp [List.getD_eq_getElem?_getD, i'.isLt]
      have hrat := ratSqDist_eq_sqDist (hFlen F[i] (List.getElem_mem i.isLt))
        (hFlen F[i'] (List.getElem_mem i'.isLt))
      rw [← ht_eq i, ← ht_eq i', hg1, hg2, hrat] at hgt_r
      exact hgt_r)
    (fun i hi j hj hlt => by
      rw [add_zero] at hlt; rw [sub_zero]
      exact out.openTime_ge i (hIS_subO hi) j hj hlt)
    (fun i hi => by rw [sub_zero]; exact (out.tight i (hIS_subO hi)).ge)
    (fun j hj => by
      set w := out.witness j
      have hwO : w.val ∈ O := List.mem_filter.mpr
        ⟨List.mem_range.mpr w.isLt, (hO_eq w).mp (out.witness_mem j hj)⟩
      rcases hdom w.val hwO with hwI | ⟨i', hi'I, hadj⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwI⟩)
      · have hi'_lt : i' < F.length := List.mem_range.mp (List.mem_filter.mp (hsub i' hi'I)).1
        let fi' : Fin F.length := ⟨i', hi'_lt⟩
        refine Or.inr ⟨fi', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'I⟩, ?_⟩
        rw [distAdj_eq_true_iff] at hadj
        have hle_r : (ratSqDist (F.getD w.val []) (F.getD i' []) : ℝ) ≤
            (δ₀ : ℝ) * min (st.openTime.getD w.val 0 : ℝ) (st.openTime.getD i' 0 : ℝ) := by
          exact_mod_cast hadj.2
        have hg1 : F.getD w.val [] = F[w] := by simp [List.getD_eq_getElem?_getD, w.isLt]
        have hg2 : F.getD i' [] = F[fi'] := by simp [List.getD_eq_getElem?_getD, hi'_lt, fi']
        have hrat := ratSqDist_eq_sqDist (hFlen F[w] (List.getElem_mem w.isLt))
          (hFlen F[fi'] (List.getElem_mem fi'.isLt))
        rw [hg1, hg2, hrat, ← ht_eq w] at hle_r
        exact hle_r.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)))
  have hfl := optFacilityLocationLP_sub_le_optKMeansLP
    (D := (Finset.univ : Finset (Fin D.length)))
    (c := fun (j : Fin D.length) (i : Fin F.length) =>
      sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))
    hFne_fin hk' (fun _ _ _ _ => sqDist_nonneg _ _) (by exact_mod_cast hz.le : (0 : ℝ) ≤ (z : ℝ))
  dsimp only []
  rw [ratKMeansCost_eq_indexedKMeansCost hDlen hSne hS_len_dim, himg]
  refine ⟨hSne, by simp [S, hlen], hS_sub, ?_⟩
  rw [hIS_card] at hcost
  have hρ_nn : 0 ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 := by positivity
  have hstep1 : indexedKMeansCost Finset.univ (fun j : Fin D.length => toEuclidean dim D[j])
      (IS.image (fun i => toEuclidean dim F[i])) ≤
      (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 *
        optKMeansLP (Finset.univ : Finset (Fin F.length)) (Finset.univ : Finset (Fin D.length))
          (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) k' := by
    have h0 : optFacilityLocationLP (Finset.univ : Finset (Fin F.length))
        (Finset.univ : Finset (Fin D.length))
        (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) (z : ℝ) -
        (z : ℝ) * (k' : ℝ) + (k' : ℝ) * 0 +
        2 * ((Finset.univ : Finset (Fin D.length)).card : ℝ) * (k' : ℝ) * 0 ≤
        optKMeansLP (Finset.univ : Finset (Fin F.length)) (Finset.univ : Finset (Fin D.length))
          (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) k' := by linarith
    exact hcost.trans (mul_le_mul_of_nonneg_left h0 hρ_nn)
  have heps_r : (0 : ℝ) < (eps' : ℝ) := by exact_mod_cast heps
  have hextra : 0 ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (eps' : ℝ) *
      optKMeansLP (Finset.univ : Finset (Fin F.length)) (Finset.univ : Finset (Fin D.length))
        (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) k' := by
    exact mul_nonneg (mul_nonneg hρ_nn heps_r.le) hopt_nn
  linarith

private theorem interp_cost_bound {dim : ℕ} {D F : List RatPoint} {δ₀ z₁ z₂ : ℚ} {k' : ℕ}
    (hDlen : ∀ x ∈ D, x.length = dim) (hFne : F ≠ []) (hFlen : ∀ y ∈ F, y.length = dim)
    (hk' : 1 ≤ k') (hδ_lo : deltaStar ≤ (δ₀ : ℝ)) (hz₁ : 0 < z₁) (hz12 : z₁ ≤ z₂)
    (K I : List (ℕ × Bool))
    (hK_subV : ∀ u ∈ K, u ∈
      ((List.range F.length).filter
        (fun i => (jvDualGrowth (costMatrix D F) F.length z₁).isOpen.getD i false)).map
          (fun i => (i, false)) ++
      ((List.range F.length).filter
        (fun i => (jvDualGrowth (costMatrix D F) F.length z₂).isOpen.getD i false)).map
          (fun i => (i, true)))
    (hI_subK : ∀ u ∈ I, u ∈ K) (hI_nd : I.Nodup) (hI_len : I.length = k')
    (hK_len : K.length ≤ k' + 1)
    (hI_ind : ∀ u ∈ I, ∀ v ∈ I,
      disjointDistAdj F (jvDualGrowth (costMatrix D F) F.length z₁).openTime
        (jvDualGrowth (costMatrix D F) F.length z₂).openTime δ₀ u v = false)
    (hK_dom : ∀ v ∈ ((List.range F.length).filter
      (fun i => (jvDualGrowth (costMatrix D F) F.length z₂).isOpen.getD i false)).map
        (fun i => (i, true)),
      v ∈ K ∨ ∃ u ∈ K,
        disjointDistAdj F (jvDualGrowth (costMatrix D F) F.length z₁).openTime
          (jvDualGrowth (costMatrix D F) F.length z₂).openTime δ₀ v u = true) :
    let S := K.map (fun u => F.getD u.1 [])
    let Δ : ℝ := (z₂ : ℝ) - (z₁ : ℝ)
    let η : ℝ := (2 : ℝ) ^ D.length * Δ
    let τ : ℝ := Δ + (D.length : ℝ) * η
    S ≠ [] ∧ S.length ≤ k' + 1 ∧ (∀ s ∈ S, s ∈ F) ∧
    (ratKMeansCost D S : ℝ) ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 *
      (optKMeansLP (Finset.univ : Finset (Fin F.length)) (Finset.univ : Finset (Fin D.length))
        (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) k' +
        (k' : ℝ) * τ + 2 * (D.length : ℝ) * (k' : ℝ) * η) := by
  classical
  have hFne_fin : (Finset.univ : Finset (Fin F.length)).Nonempty :=
    ⟨⟨0, List.length_pos_of_ne_nil hFne⟩, Finset.mem_univ _⟩
  have hz₂ : 0 < z₂ := lt_of_lt_of_le hz₁ hz12
  have hδ2 : 2 < (δ₀ : ℝ) := lt_of_lt_of_le two_lt_deltaStar hδ_lo
  set st₁ := jvDualGrowth (costMatrix D F) F.length z₁
  set st₂ := jvDualGrowth (costMatrix D F) F.length z₂
  set out₁ := jvDualGrowth_toOutput D F hDlen hFne hFlen hz₁
  set out₂ := jvDualGrowth_toOutput D F hDlen hFne hFlen hz₂
  obtain ⟨_, hO₁_eq, ht₁_eq⟩ := jvDualGrowth_toOutput_fields D F hDlen hFne hFlen hz₁
  obtain ⟨_, hO₂_eq, ht₂_eq⟩ := jvDualGrowth_toOutput_fields D F hDlen hFne hFlen hz₂
  set O₁ := (List.range F.length).filter (fun i => st₁.isOpen.getD i false)
  set O₂ := (List.range F.length).filter (fun i => st₂.isOpen.getD i false)
  have hV_spec : ∀ u ∈ K, u.1 < F.length ∧
      (u.2 = false → u.1 ∈ O₁) ∧ (u.2 = true → u.1 ∈ O₂) := by
    intro u hu
    rcases List.mem_append.mp (hK_subV u hu) with hu1 | hu2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu1
      exact ⟨List.mem_range.mp (List.mem_filter.mp hi).1, fun _ => hi, fun h => Bool.noConfusion h⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu2
      exact ⟨List.mem_range.mp (List.mem_filter.mp hi).1, fun h => Bool.noConfusion h, fun _ => hi⟩
  have hI_fst_inj : ∀ u ∈ I, ∀ v ∈ I, u.1 = v.1 → u = v := by
    intro u hu v hv heq
    by_contra hne
    have hna := hI_ind u hu v hv
    have hgt := disjointDistAdj_eq_false_gt hne hna
    rw [heq, ratSqDist_self] at hgt
    have htnn : ∀ w ∈ I,
        0 ≤ (if w.2 then st₂.openTime.getD w.1 0 else st₁.openTime.getD w.1 0) := by
      intro w hw
      have hs := hV_spec w (hI_subK w hw)
      cases hb : w.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ho : ⟨w.1, hs.1⟩ ∈ out₁.openF := (hO₁_eq _).mpr (List.mem_filter.mp (hs.2.1 hb)).2
        have := out₁.openTime_nonneg ⟨w.1, hs.1⟩ ho
        rw [ht₁_eq] at this; exact_mod_cast this
      · simp only [↓reduceIte]
        have ho : ⟨w.1, hs.1⟩ ∈ out₂.openF := (hO₂_eq _).mpr (List.mem_filter.mp (hs.2.2 hb)).2
        have := out₂.openTime_nonneg ⟨w.1, hs.1⟩ ho
        rw [ht₂_eq] at this; exact_mod_cast this
    have hδ_nn : (0 : ℚ) ≤ δ₀ := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (δ₀ : ℝ))
    have hmul_nn : 0 ≤ δ₀ * min
        (if u.2 then st₂.openTime.getD v.1 0 else st₁.openTime.getD v.1 0)
        (if v.2 then st₂.openTime.getD v.1 0 else st₁.openTime.getD v.1 0) :=
      mul_nonneg hδ_nn (le_min (heq ▸ htnn u hu) (htnn v hv))
    linarith
  set S := K.map (fun u => F.getD u.1 [])
  have hSne : S ≠ [] := by
    intro h
    have hK0 : K = [] := List.length_eq_zero_iff.mp (by simpa [S] using congrArg List.length h)
    cases hI : I with
    | nil => simp [hI] at hI_len; omega
    | cons u _ =>
      have huK : u ∈ K := hI_subK u (by rw [hI]; exact List.mem_cons_self)
      rw [hK0] at huK; cases huK
  have hS_sub : ∀ s ∈ S, s ∈ F := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    have hlt := (hV_spec u hu).1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hS_len_dim : ∀ s ∈ S, s.length = dim := fun s hs => hFlen s (hS_sub s hs)
  let K_fac : Finset (Fin F.length) := Finset.univ.filter (fun i => ∃ b, (i.val, b) ∈ K)
  let I_fac : Finset (Fin F.length) := Finset.univ.filter (fun i => ∃ b, (i.val, b) ∈ I)
  have hIK_fac : I_fac ⊆ K_fac := fun i hi => by
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hI_subK _ hb⟩
  have hI_fac_card : I_fac.card = k' := by
    have hbij : I_fac.card = I.toFinset.card := by
      refine Finset.card_bij
        (fun i _ => (i.val, if (i.val, true) ∈ I then true else false))
        (fun i hi => by
          rw [List.mem_toFinset]
          obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
          by_cases ht : (i.val, true) ∈ I
          · simp [ht]
          · cases b
            · simp [ht, hb]
            · exact absurd hb ht)
        (fun i₁ _ i₂ _ heq => Fin.ext (congrArg Prod.fst heq))
        (fun u hu => by
          have huI := List.mem_toFinset.mp hu
          have hlt := (hV_spec u (hI_subK u huI)).1
          refine ⟨⟨u.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, huI⟩, ?_⟩
          by_cases ht : (u.1, true) ∈ I
          · simp only [ht, ↓reduceIte]
            exact hI_fst_inj (u.1, true) ht u huI rfl
          · simp only [ht, ↓reduceIte]
            cases hb : u.2
            · exact Prod.ext rfl hb.symm
            · exact absurd (show (u.1, true) ∈ I by rwa [← hb, Prod.mk.eta]) ht)
    rw [hbij, List.toFinset_card_of_nodup hI_nd, hI_len]
  have himg : (S.map (toEuclidean dim)).toFinset =
      K_fac.image (fun i => toEuclidean dim F[i]) := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, K_fac, Finset.mem_filter,
      Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hlt := (hV_spec u hu).1
      refine ⟨⟨u.1, hlt⟩, ⟨u.2, hu⟩, ?_⟩
      simp [List.getD_eq_getElem?_getD, hlt]
    · rintro ⟨i, ⟨b, hb⟩, rfl⟩
      exact ⟨F.getD i.val [], ⟨(i.val, b), hb, rfl⟩,
        by simp [List.getD_eq_getElem?_getD, i.isLt]⟩
  set Δ : ℝ := (z₂ : ℝ) - (z₁ : ℝ)
  have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; exact_mod_cast sub_nonneg.mpr hz12
  set η : ℝ := (2 : ℝ) ^ D.length * Δ
  have hη_nn : 0 ≤ η := by positivity
  set τ : ℝ := Δ + (D.length : ℝ) * η
  have hlip : ∀ j : Fin D.length, |out₁.alpha j - out₂.alpha j| ≤ η := by
    intro j
    have hl := jv_dual_lipschitz out₁ out₂ j (Finset.mem_univ j)
    have hcardD : (Finset.univ : Finset (Fin D.length)).card = D.length := by simp
    rw [hcardD, abs_sub_comm (z₁ : ℝ) (z₂ : ℝ), abs_of_nonneg hΔ_nn] at hl
    exact hl
  let T_fac : Fin F.length → ℝ := fun i =>
    if (i.val, true) ∈ I then out₂.openTime i else out₁.openTime i
  have hT_eq : ∀ i : Fin F.length, ∀ b : Bool, (i.val, b) ∈ I →
      T_fac i = if b then out₂.openTime i else out₁.openTime i := by
    intro i b hb
    dsimp only [T_fac]
    by_cases ht : (i.val, true) ∈ I
    · have heq := hI_fst_inj (i.val, true) ht (i.val, b) hb rfl
      have : b = true := (congrArg Prod.snd heq).symm
      simp [ht, this]
    · cases b
      · simp [ht]
      · exact absurd hb ht
  have hcost := refined_lmp_perturbed hFne_fin hδ_lo hη_nn out₂ T_fac
    (K := K_fac) (I := I_fac) (τ := τ) hIK_fac
    (fun i hi i' hi' hne => by
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨b', hb'⟩ := (Finset.mem_filter.mp hi').2
      have hna := hI_ind (i.val, b) hb (i'.val, b') hb'
      have hne_p : (i.val, b) ≠ (i'.val, b') := fun h => hne (Fin.ext (congrArg Prod.fst h))
      have hgt := disjointDistAdj_eq_false_gt hne_p hna
      have hgt_r : (δ₀ : ℝ) * min
          ((if b then st₂.openTime.getD i.val 0 else st₁.openTime.getD i.val 0 : ℚ) : ℝ)
          ((if b' then st₂.openTime.getD i'.val 0 else st₁.openTime.getD i'.val 0 : ℚ) : ℝ) <
          (ratSqDist (F.getD i.val []) (F.getD i'.val []) : ℝ) := by exact_mod_cast hgt
      have ht1' : ((if b then st₂.openTime.getD i.val 0 else st₁.openTime.getD i.val 0 : ℚ) : ℝ) =
          T_fac i := by
        rw [hT_eq i b hb]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (ht₁_eq i).symm
        · simp only [↓reduceIte]; exact (ht₂_eq i).symm
      have ht2' :
          ((if b' then st₂.openTime.getD i'.val 0 else st₁.openTime.getD i'.val 0 : ℚ) : ℝ) =
          T_fac i' := by
        rw [hT_eq i' b' hb']
        cases b'
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (ht₁_eq i').symm
        · simp only [↓reduceIte]; exact (ht₂_eq i').symm
      have hg1 : F.getD i.val [] = F[i] := by simp [List.getD_eq_getElem?_getD, i.isLt]
      have hg2 : F.getD i'.val [] = F[i'] := by simp [List.getD_eq_getElem?_getD, i'.isLt]
      have hrat := ratSqDist_eq_sqDist (hFlen F[i] (List.getElem_mem i.isLt))
        (hFlen F[i'] (List.getElem_mem i'.isLt))
      rw [ht1', ht2', hg1, hg2, hrat] at hgt_r
      exact hgt_r)
    (fun i hi j hj hlt => by
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
      rw [hT_eq i b hb]
      have hvs := hV_spec (i.val, b) (hI_subK _ hb)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hiO₁ : i ∈ out₁.openF := (hO₁_eq i).mpr (List.mem_filter.mp (hvs.2.1 rfl)).2
        have hα1_ge : out₂.alpha j - η ≤ out₁.alpha j := by
          have := neg_le_of_abs_le (hlip j); linarith
        exact hα1_ge.trans (out₁.openTime_ge i hiO₁ j hj (by linarith))
      · simp only [↓reduceIte]
        have hiO₂ : i ∈ out₂.openF := (hO₂_eq i).mpr (List.mem_filter.mp (hvs.2.2 rfl)).2
        linarith [out₂.openTime_ge i hiO₂ j hj (by linarith)])
    (fun i hi => by
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
      have hvs := hV_spec (i.val, b) (hI_subK _ hb)
      cases b
      · have hiO₁ : i ∈ out₁.openF := (hO₁_eq i).mpr (List.mem_filter.mp (hvs.2.1 rfl)).2
        have htight1 := out₁.tight i hiO₁
        have hsum_le : ∑ j : Fin D.length,
            max 0 (out₁.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) ≤
            (∑ j : Fin D.length,
              max 0 (out₂.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))) +
              (D.length : ℝ) * η := by
          have hterm : ∀ j : Fin D.length,
              max 0 (out₁.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) ≤
                max 0 (out₂.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) +
                  η := by
            intro j
            have hle_α : out₁.alpha j ≤ out₂.alpha j + η := by
              have := (abs_le.mp (hlip j)).2; linarith
            apply max_le
            · linarith [le_max_left (0 : ℝ)
                (out₂.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))]
            · linarith [le_max_right (0 : ℝ)
                (out₂.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))]
          calc ∑ j : Fin D.length,
                max 0 (out₁.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))
              ≤ ∑ j : Fin D.length,
                  (max 0 (out₂.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) +
                    η) := Finset.sum_le_sum fun j _ => hterm j
            _ = (∑ j : Fin D.length,
                  max 0 (out₂.alpha j - sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))) +
                  (D.length : ℝ) * η := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul]
        rw [htight1] at hsum_le
        dsimp only [τ, Δ]; linarith
      · have hiO₂ : i ∈ out₂.openF := (hO₂_eq i).mpr (List.mem_filter.mp (hvs.2.2 rfl)).2
        rw [out₂.tight i hiO₂]
        have hτ_nn : 0 ≤ τ := by dsimp [τ]; positivity
        linarith)
    (fun j hj => by
      set w := out₂.witness j
      have hwO₂ : w.val ∈ O₂ := List.mem_filter.mpr
        ⟨List.mem_range.mpr w.isLt, (hO₂_eq w).mp (out₂.witness_mem j hj)⟩
      rcases hK_dom (w.val, true) (List.mem_map_of_mem hwO₂) with hwK | ⟨u, huK, hadj⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, true, hwK⟩)
      · have hu_lt := (hV_spec u huK).1
        let fu : Fin F.length := ⟨u.1, hu_lt⟩
        refine Or.inr ⟨fu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, huK⟩, ?_⟩
        rw [disjointDistAdj_eq_true_iff] at hadj
        simp only [↓reduceIte] at hadj
        have hle_r : (ratSqDist (F.getD w.val []) (F.getD u.1 []) : ℝ) ≤
            (δ₀ : ℝ) * (st₂.openTime.getD w.val 0 : ℝ) := by
          have hq := hadj.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
            (by exact_mod_cast (by linarith : (0 : ℝ) ≤ (δ₀ : ℝ))))
          exact_mod_cast hq
        have hg1 : F.getD w.val [] = F[w] := by simp [List.getD_eq_getElem?_getD, w.isLt]
        have hg2 : F.getD u.1 [] = F[fu] := by simp [List.getD_eq_getElem?_getD, hu_lt, fu]
        have hrat := ratSqDist_eq_sqDist (hFlen F[w] (List.getElem_mem w.isLt))
          (hFlen F[fu] (List.getElem_mem fu.isLt))
        rw [hg1, hg2, hrat, ← ht₂_eq w] at hle_r
        exact hle_r)
  have hfl := optFacilityLocationLP_sub_le_optKMeansLP
    (D := (Finset.univ : Finset (Fin D.length)))
    (c := fun (j : Fin D.length) (i : Fin F.length) =>
      sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i]))
    hFne_fin hk' (fun _ _ _ _ => sqDist_nonneg _ _) (by exact_mod_cast hz₂.le : (0 : ℝ) ≤ (z₂ : ℝ))
  dsimp only []
  rw [ratKMeansCost_eq_indexedKMeansCost hDlen hSne hS_len_dim, himg]
  refine ⟨hSne, by simpa [S] using hK_len, hS_sub, ?_⟩
  rw [hI_fac_card, Finset.card_univ, Fintype.card_fin] at hcost
  have hρ_nn : 0 ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 := by positivity
  refine hcost.trans (mul_le_mul_of_nonneg_left ?_ hρ_nn)
  linarith

/-! ### Main Correctness Theorem for `pseudoApproxAlg` -/

/-- **Main correctness theorem for `pseudoApproxAlg`**: for any nonempty demand list `D` and
candidate facility list `F` (with `D ⊆ F`, all points of length `dim`), budget `1 ≤ k' < |dedup D|`,
rational `δ₀ ∈ [δ*, 4]`, and `0 < eps'`, `pseudoApproxAlg D F δ₀ eps' k'` returns a nonempty center
list `S ⊆ F` of size at most `k' + 1` with cost at most
`(1 + √δ₀)² * (1 + eps') * OPT_LP(F, D, k')`. -/
public theorem pseudoApproxAlg_spec {dim : ℕ} (D F : List RatPoint) (δ₀ eps' : ℚ) (k' : ℕ)
    (hDne : D ≠ []) (hDlen : ∀ x ∈ D, x.length = dim)
    (hFlen : ∀ y ∈ F, y.length = dim) (hDF : ∀ x ∈ D, x ∈ F)
    (hk' : 1 ≤ k') (hk'_lt : k' < (dedupRatPoints D).length)
    (hδ_lo : deltaStar ≤ (δ₀ : ℝ)) (hδ_hi : (δ₀ : ℝ) ≤ 4) (heps : 0 < eps') :
    let S := pseudoApproxAlg D F δ₀ eps' k'
    S ≠ [] ∧
    S.length ≤ k' + 1 ∧
    (∀ s ∈ S, s ∈ F) ∧
    (ratKMeansCost D S : ℝ) ≤
      (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps' : ℝ)) *
        optKMeansLP (Finset.univ : Finset (Fin F.length)) (Finset.univ : Finset (Fin D.length))
          (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) k' := by
  have hFne : F ≠ [] := by
    cases D with
    | nil => exact absurd rfl hDne
    | cons x _ => intro h; have := hDF x List.mem_cons_self; rw [h] at this; cases this
  have hδ2 : 2 < (δ₀ : ℝ) := lt_of_lt_of_le two_lt_deltaStar hδ_lo
  set costs := costMatrix D F
  set dMax := maxMatrixEntry costs
  set dMinPos := minPosPairwiseSqDist D
  set zLo := dMinPos / 64
  set zHi := 2 * (D.length : ℚ) * (dMax + 1)
  set nBisect := 4 * D.length + Nat.log 2 (dMax + 1).num.natAbs +
    Nat.log 2 dMinPos.den + Nat.log 2 eps'.den + 15
  have hdMax_nn : 0 ≤ dMax := foldl_max_ge_init' _ 0
  have hdMin_pos : 0 < dMinPos := minPosPairwiseSqDist_pos hDlen (by omega)
  have hdMin_le_dMax : dMinPos ≤ dMax := by
    have h0 : 0 < (dedupRatPoints D).length := by omega
    have h1 : 1 < (dedupRatPoints D).length := by omega
    have hx := mem_dedupRatPoints.mp (List.getElem_mem h0)
    have hy := mem_dedupRatPoints.mp (List.getElem_mem h1)
    have hne : (dedupRatPoints D)[0]'h0 ≠ (dedupRatPoints D)[1]'h1 := fun h => by
      have := List.nodup_iff_injective_getElem.mp (nodup_dedupRatPoints D)
        (a₁ := ⟨0, h0⟩) (a₂ := ⟨1, h1⟩) h
      simp at this
    have hle1 : dMinPos ≤ ratSqDist ((dedupRatPoints D)[0]'h0) ((dedupRatPoints D)[1]'h1) :=
      minPosPairwiseSqDist_le hDlen hx hy hne
    have hle2 : ratSqDist ((dedupRatPoints D)[0]'h0) ((dedupRatPoints D)[1]'h1) ≤ dMax := by
      apply foldl_max_ge_mem'
      rw [List.mem_flatten]
      exact ⟨F.map (fun y => ratSqDist ((dedupRatPoints D)[0]'h0) y),
        List.mem_map_of_mem hx, List.mem_map_of_mem (hDF _ hy)⟩
    exact hle1.trans hle2
  have hDpos : 1 ≤ D.length := List.length_pos_of_ne_nil hDne
  have hzLo_pos : 0 < zLo := by dsimp [zLo]; positivity
  have hzLo_le_zHi : zLo ≤ zHi := by
    have h1 : (1 : ℚ) ≤ (D.length : ℚ) := by exact_mod_cast hDpos
    have h2 : dMax ≤ 2 * (D.length : ℚ) * (dMax + 1) := by nlinarith
    have h3 : zLo ≤ dMax := by dsimp [zLo]; linarith
    exact h3.trans h2
  have hlo_cnt : k' ≤ runJVCount costs F δ₀ zLo :=
    runJVCount_zLo_ge hDlen hFne hFlen hDF (by linarith) hδ_hi hk' hk'_lt
  have hhi_cnt : runJVCount costs F δ₀ zHi ≤ k' :=
    runJVCount_zHi_le hDne hDlen hFne hFlen hδ2 hk'
  set p := binarySearchLambda costs F δ₀ k' zLo zHi nBisect
  obtain ⟨hz1_ge, hz1_le_z2, _, hdiff, _, _, hcnt1, hcnt2⟩ :=
    binarySearchLambda_bounds costs F δ₀ k' zLo zHi (zLo.den * zHi.den) hzLo_le_zHi
      (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _) hlo_cnt hhi_cnt nBisect
  set z₁ := p.1
  set z₂ := p.2
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le hzLo_pos hz1_ge
  have hz₂_pos : 0 < z₂ := lt_of_lt_of_le hz₁_pos hz1_le_z2
  set st₁ := jvDualGrowth costs F.length z₁
  set st₂ := jvDualGrowth costs F.length z₂
  set O₁ := (List.range F.length).filter (fun i => st₁.isOpen.getD i false)
  set O₂ := (List.range F.length).filter (fun i => st₂.isOpen.getD i false)
  set I₁ := greedyMIS O₁ (distAdj F st₁.openTime δ₀)
  set I₂ := greedyMIS O₂ (distAdj F st₂.openTime δ₀)
  obtain ⟨hI₁_sub, hI₁_nd, hI₁_ind, hI₁_dom⟩ :=
    greedyMIS_spec O₁ (distAdj F st₁.openTime δ₀)
      (distAdj_irrefl F st₁.openTime δ₀) (distAdj_sym F st₁.openTime δ₀)
  obtain ⟨hI₂_sub, hI₂_nd, hI₂_ind, hI₂_dom⟩ :=
    greedyMIS_spec O₂ (distAdj F st₂.openTime δ₀)
      (distAdj_irrefl F st₂.openTime δ₀) (distAdj_sym F st₂.openTime δ₀)
  set optLP := optKMeansLP (Finset.univ : Finset (Fin F.length))
    (Finset.univ : Finset (Fin D.length))
    (fun j i => sqDist (toEuclidean dim D[j]) (toEuclidean dim F[i])) k'
  have hoptLP_ge : (dMinPos : ℝ) / 4 ≤ optLP :=
    optKMeansLP_ge_quarter_dMinPos hDlen hFne hk' hk'_lt
  have hoptLP_nn : 0 ≤ optLP := by
    have : (0 : ℝ) < (dMinPos : ℝ) := by exact_mod_cast hdMin_pos
    linarith
  unfold pseudoApproxAlg
  dsimp only []
  change let S := if I₁.length = k' then I₁.map (fun i => F.getD i [])
    else if I₂.length = k' then I₂.map (fun i => F.getD i [])
    else
      let V₂ := O₂.map (fun i => (i, true))
      let A := I₁.map (fun i => (i, false))
      let B := I₂.map (fun i => (i, true))
      let adj := disjointDistAdj F st₁.openTime st₂.openTime δ₀
      let (K, _) := interpolateDisjoint V₂ A B adj k'
      K.map (fun u => F.getD u.1 [])
    S ≠ [] ∧ S.length ≤ k' + 1 ∧ (∀ s ∈ S, s ∈ F) ∧
      (ratKMeansCost D S : ℝ) ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps' : ℝ)) * optLP
  by_cases h1 : I₁.length = k'
  · simp only [h1, ↓reduceIte]
    exact exact_mis_cost_bound hDlen hFne hFlen hk' hδ_lo heps hz₁_pos hoptLP_nn
      I₁ hI₁_sub hI₁_nd hI₁_ind hI₁_dom h1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : I₂.length = k'
    · simp only [h2, ↓reduceIte]
      exact exact_mis_cost_bound hDlen hFne hFlen hk' hδ_lo heps hz₂_pos hoptLP_nn
        I₂ hI₂_sub hI₂_nd hI₂_ind hI₂_dom h2
    · simp only [h2, ↓reduceIte]
      have hI₁_gt : k' < I₁.length := by change k' ≤ I₁.length at hcnt1; omega
      have hI₂_lt : I₂.length < k' := by change I₂.length ≤ k' at hcnt2; omega
      set V₁ := O₁.map (fun i => (i, false))
      set V₂ := O₂.map (fun i => (i, true))
      set V := V₁ ++ V₂
      set A := I₁.map (fun i => (i, false))
      set B := I₂.map (fun i => (i, true))
      set adj := disjointDistAdj F st₁.openTime st₂.openTime δ₀
      have hA_ind : ∀ u ∈ A, ∀ v ∈ A, adj u v = false := by
        intro u hu v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
        obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hv
        dsimp only [adj]
        rw [disjointDistAdj_false_false]
        exact hI₁_ind i hi i' hi'
      have hB_ind : ∀ u ∈ B, ∀ v ∈ B, adj u v = false := by
        intro u hu v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
        obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hv
        dsimp only [adj]
        rw [disjointDistAdj_true_true]
        exact hI₂_ind i hi i' hi'
      have hB_dom : ∀ v ∈ V₂, v ∈ B ∨ ∃ u ∈ B, adj v u = true := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        rcases hI₂_dom i hi with hiI | ⟨i', hi'I, hadj⟩
        · exact Or.inl (List.mem_map_of_mem hiI)
        · refine Or.inr ⟨(i', true), List.mem_map_of_mem hi'I, ?_⟩
          dsimp only [adj]
          rw [disjointDistAdj_true_true]
          exact hadj
      obtain ⟨hK_subV, hI_subK, _, hI_nd, hI_len, hK_len, hI_ind, hK_dom⟩ :=
        interpolateDisjoint_spec V V₂ A B adj k'
          (disjointDistAdj_irrefl F st₁.openTime st₂.openTime δ₀)
          (disjointDistAdj_sym F st₁.openTime st₂.openTime δ₀)
          (fun u hu => List.mem_append_right V₁ hu)
          (fun u hu => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
            exact List.mem_append_left V₂ (List.mem_map_of_mem (hI₁_sub i hi)))
          (hI₁_nd.map (fun _ _ h => congrArg Prod.fst h)) hA_ind (by simpa [A] using hI₁_gt)
          (fun u hu => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
            exact List.mem_append_right V₁ (List.mem_map_of_mem (hI₂_sub i hi)))
          (hI₂_nd.map (fun _ _ h => congrArg Prod.fst h)) hB_ind (by simpa [B] using hI₂_lt) hB_dom
      set KI := interpolateDisjoint V₂ A B adj k'
      obtain ⟨hSne, hSlen, hSsub, hScost⟩ :=
        interp_cost_bound hDlen hFne hFlen hk' hδ_lo hz₁_pos hz1_le_z2 KI.1 KI.2
          hK_subV hI_subK hI_nd hI_len hK_len hI_ind hK_dom
      refine ⟨hSne, hSlen, hSsub, ?_⟩
      set Δ : ℝ := (z₂ : ℝ) - (z₁ : ℝ)
      have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; exact_mod_cast sub_nonneg.mpr hz1_le_z2
      set η : ℝ := (2 : ℝ) ^ D.length * Δ
      set τ : ℝ := Δ + (D.length : ℝ) * η
      have herr_le : (k' : ℝ) * τ + 2 * (D.length : ℝ) * (k' : ℝ) * η ≤ (eps' : ℝ) * optLP := by
        have hk'_le_n : (k' : ℝ) ≤ (D.length : ℝ) := by
          have : (dedupRatPoints D).length ≤ D.length := length_dedupRatPoints_le D
          exact_mod_cast (show k' ≤ D.length by omega)
        have h1_le_2n : (1 : ℝ) ≤ (2 : ℝ) ^ D.length :=
          one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have h1_le_n : (1 : ℝ) ≤ (D.length : ℝ) := by exact_mod_cast hDpos
        have hsum_err : (k' : ℝ) * τ + 2 * (D.length : ℝ) * (k' : ℝ) * η ≤
            4 * (D.length : ℝ) ^ 2 * (2 : ℝ) ^ D.length * Δ := by
          dsimp only [τ, η]
          have hstep1 : (k' : ℝ) * Δ ≤ (D.length : ℝ) ^ 2 * (2 : ℝ) ^ D.length * Δ := by
            have : (k' : ℝ) ≤ (D.length : ℝ) ^ 2 * (2 : ℝ) ^ D.length := by nlinarith
            exact mul_le_mul_of_nonneg_right this hΔ_nn
          have hstep2 : (k' : ℝ) * ((D.length : ℝ) * ((2 : ℝ) ^ D.length * Δ)) ≤
              (D.length : ℝ) ^ 2 * (2 : ℝ) ^ D.length * Δ := by
            have := mul_le_mul_of_nonneg_right hk'_le_n
              (show 0 ≤ (D.length : ℝ) * ((2 : ℝ) ^ D.length * Δ) by positivity)
            linarith
          have hstep3 : 2 * (D.length : ℝ) * (k' : ℝ) * ((2 : ℝ) ^ D.length * Δ) ≤
              2 * (D.length : ℝ) ^ 2 * (2 : ℝ) ^ D.length * Δ := by
            have := mul_le_mul_of_nonneg_right hk'_le_n
              (show 0 ≤ 2 * (D.length : ℝ) * ((2 : ℝ) ^ D.length * Δ) by positivity)
            linarith
          linarith
        have hΔ_le : Δ ≤ 2 * (D.length : ℝ) * ((dMax : ℝ) + 1) / ((2 : ℝ) ^ nBisect) := by
          have hdiff_r : Δ = ((zHi : ℝ) - (zLo : ℝ)) / ((2 : ℝ) ^ nBisect) := by
            dsimp only [Δ]; exact_mod_cast hdiff
          rw [hdiff_r]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hzLo_r : (0 : ℝ) < (zLo : ℝ) := by exact_mod_cast hzLo_pos
          have hzHi_r : (zHi : ℝ) = 2 * (D.length : ℝ) * ((dMax : ℝ) + 1) := by
            dsimp [zHi]; push_cast; ring
          linarith
        have hdMax1_le : (dMax : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 (dMax + 1).num.natAbs + 1) := by
          have hpos : (0 : ℚ) < dMax + 1 := by linarith
          have hnum_pos : 0 < (dMax + 1).num := Rat.num_pos.mpr hpos
          have hq_le : dMax + 1 ≤ ((dMax + 1).num.natAbs : ℚ) := by
            have h1' : ((dMax + 1).num : ℚ) = ((dMax + 1).num.natAbs : ℚ) := by
              rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
            have hden : (1 : ℚ) ≤ ((dMax + 1).den : ℚ) := by exact_mod_cast (dMax + 1).pos
            calc dMax + 1 = ((dMax + 1).num : ℚ) / ((dMax + 1).den : ℚ) :=
                  (Rat.num_div_den (dMax + 1)).symm
              _ = ((dMax + 1).num.natAbs : ℚ) / ((dMax + 1).den : ℚ) := by rw [h1']
              _ ≤ ((dMax + 1).num.natAbs : ℚ) := div_le_self (Nat.cast_nonneg _) hden
          have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (dMax + 1).num.natAbs
          have h1' : (dMax : ℝ) + 1 ≤ ((dMax + 1).num.natAbs : ℝ) := by exact_mod_cast hq_le
          have h2' : ((dMax + 1).num.natAbs : ℝ) ≤
              (2 : ℝ) ^ (Nat.log 2 (dMax + 1).num.natAbs + 1) := by exact_mod_cast hlt.le
          exact h1'.trans h2'
        have hdMin_inv_le : (1 : ℝ) / (dMinPos : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 dMinPos.den + 1) := by
          have hnum_ge1 : (1 : ℚ) ≤ (dMinPos.num : ℚ) := by
            have : (1 : ℤ) ≤ dMinPos.num := Rat.num_pos.mpr hdMin_pos
            exact_mod_cast this
          have hd_ge : (1 : ℝ) / (dMinPos.den : ℝ) ≤ (dMinPos : ℝ) := by
            have hq : (1 : ℚ) / (dMinPos.den : ℚ) ≤ dMinPos :=
              calc (1 : ℚ) / (dMinPos.den : ℚ)
                  ≤ (dMinPos.num : ℚ) / (dMinPos.den : ℚ) :=
                      div_le_div_of_nonneg_right hnum_ge1 (Nat.cast_nonneg _)
                _ = dMinPos := Rat.num_div_den dMinPos
            simpa using (Rat.cast_le (K := ℝ)).mpr hq
          have hd_pos : (0 : ℝ) < (dMinPos : ℝ) := by exact_mod_cast hdMin_pos
          have hden_pos : (0 : ℝ) < (dMinPos.den : ℝ) := by exact_mod_cast dMinPos.pos
          have hinv : (1 : ℝ) / (dMinPos : ℝ) ≤ (dMinPos.den : ℝ) := by
            rw [div_le_iff₀ hd_pos]
            have := mul_le_mul_of_nonneg_right hd_ge hden_pos.le
            rw [div_mul_cancel₀ _ hden_pos.ne'] at this
            linarith
          have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) dMinPos.den
          exact hinv.trans (by exact_mod_cast hlt.le)
        have heps_ge : (1 : ℝ) / ((2 : ℝ) ^ (Nat.log 2 eps'.den + 1)) ≤ (eps' : ℝ) := by
          have hnum_ge1 : (1 : ℚ) ≤ (eps'.num : ℚ) := by
            have : (1 : ℤ) ≤ eps'.num := Rat.num_pos.mpr heps
            exact_mod_cast this
          have hq : (1 : ℚ) / (eps'.den : ℚ) ≤ eps' :=
            calc (1 : ℚ) / (eps'.den : ℚ)
                ≤ (eps'.num : ℚ) / (eps'.den : ℚ) :=
                    div_le_div_of_nonneg_right hnum_ge1 (Nat.cast_nonneg _)
              _ = eps' := Rat.num_div_den eps'
          have hr : (1 : ℝ) / (eps'.den : ℝ) ≤ (eps' : ℝ) := by
            simpa using (Rat.cast_le (K := ℝ)).mpr hq
          have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) eps'.den
          have hden_pos : (0 : ℝ) < (eps'.den : ℝ) := by exact_mod_cast eps'.pos
          exact (one_div_le_one_div_of_le hden_pos (by exact_mod_cast hlt.le)).trans hr
        have hmain_num : 4 * (D.length : ℝ) ^ 2 * (2 : ℝ) ^ D.length *
            (2 * (D.length : ℝ) * ((dMax : ℝ) + 1) / ((2 : ℝ) ^ nBisect)) ≤
            (eps' : ℝ) * ((dMinPos : ℝ) / 4) := by
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ nBisect := by positivity
          have hdMin_r_pos : (0 : ℝ) < (dMinPos : ℝ) := by exact_mod_cast hdMin_pos
          have h2_split : (2 : ℝ) ^ nBisect =
              (2 : ℝ) ^ (4 * D.length + 12) *
              (2 : ℝ) ^ (Nat.log 2 (dMax + 1).num.natAbs + 1) *
              (2 : ℝ) ^ (Nat.log 2 dMinPos.den + 1) *
              (2 : ℝ) ^ (Nat.log 2 eps'.den + 1) := by
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1; dsimp only [nBisect]; omega
          have hcube : 32 * (D.length : ℝ) ^ 3 * (2 : ℝ) ^ D.length ≤
              (2 : ℝ) ^ (4 * D.length + 12) := by
            have hnat := (nat_cube_mul_pow_le D.length).trans
              (Nat.pow_le_pow_right (by omega) (by omega : 4 * D.length + 10 ≤ 4 * D.length + 12))
            exact_mod_cast hnat
          have hprod : 32 * (D.length : ℝ) ^ 3 * (2 : ℝ) ^ D.length * ((dMax : ℝ) + 1) *
              ((1 : ℝ) / (dMinPos : ℝ)) * (2 : ℝ) ^ (Nat.log 2 eps'.den + 1) ≤
              (2 : ℝ) ^ nBisect := by
            rw [h2_split]
            have ha := mul_le_mul hcube hdMax1_le (by positivity) (by positivity)
            have hb := mul_le_mul ha hdMin_inv_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hb (by positivity)
          have hdiv1 : 32 * (D.length : ℝ) ^ 3 * (2 : ℝ) ^ D.length * ((dMax : ℝ) + 1) /
              ((2 : ℝ) ^ nBisect) ≤
              (dMinPos : ℝ) / ((2 : ℝ) ^ (Nat.log 2 eps'.den + 1)) := by
            rw [div_le_div_iff₀ hpow_pos (by positivity)]
            have hmul := mul_le_mul_of_nonneg_right hprod hdMin_r_pos.le
            have hsimp : (1 : ℝ) / (dMinPos : ℝ) * (dMinPos : ℝ) = 1 :=
              div_mul_cancel₀ 1 hdMin_r_pos.ne'
            calc 32 * (D.length : ℝ) ^ 3 * (2 : ℝ) ^ D.length * ((dMax : ℝ) + 1) *
                  (2 : ℝ) ^ (Nat.log 2 eps'.den + 1)
                = 32 * (D.length : ℝ) ^ 3 * (2 : ℝ) ^ D.length * ((dMax : ℝ) + 1) *
                    ((1 : ℝ) / (dMinPos : ℝ)) * (2 : ℝ) ^ (Nat.log 2 eps'.den + 1) *
                    (dMinPos : ℝ) := by
                    linear_combination -32 * (D.length : ℝ) ^ 3 * (2 : ℝ) ^ D.length *
                      ((dMax : ℝ) + 1) * (2 : ℝ) ^ (Nat.log 2 eps'.den + 1) * hsimp
              _ ≤ (2 : ℝ) ^ nBisect * (dMinPos : ℝ) := hmul
              _ = (dMinPos : ℝ) * (2 : ℝ) ^ nBisect := mul_comm _ _
          have hdiv2 : (dMinPos : ℝ) / ((2 : ℝ) ^ (Nat.log 2 eps'.den + 1)) ≤
              (eps' : ℝ) * (dMinPos : ℝ) := by
            rw [div_eq_mul_one_div, mul_comm (dMinPos : ℝ)]
            exact mul_le_mul_of_nonneg_right heps_ge hdMin_r_pos.le
          have heq_lhs : 4 * (D.length : ℝ) ^ 2 * (2 : ℝ) ^ D.length *
              (2 * (D.length : ℝ) * ((dMax : ℝ) + 1) / ((2 : ℝ) ^ nBisect)) =
              (32 * (D.length : ℝ) ^ 3 * (2 : ℝ) ^ D.length * ((dMax : ℝ) + 1) /
                ((2 : ℝ) ^ nBisect)) / 4 := by ring
          rw [heq_lhs]; linarith
        have hfin1 := (mul_le_mul_of_nonneg_left hΔ_le (by positivity)).trans hmain_num
        have heps_r : (0 : ℝ) < (eps' : ℝ) := by exact_mod_cast heps
        exact hsum_err.trans (hfin1.trans (mul_le_mul_of_nonneg_left hoptLP_ge heps_r.le))
      have hρ_nn : 0 ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 := by positivity
      calc (ratKMeansCost D (KI.1.map (fun u => F.getD u.1 [])) : ℝ)
          ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 *
              (optLP + (k' : ℝ) * τ + 2 * (D.length : ℝ) * (k' : ℝ) * η) := hScost
        _ ≤ (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * ((1 + (eps' : ℝ)) * optLP) :=
              mul_le_mul_of_nonneg_left (by linarith) hρ_nn
        _ = (1 + Real.sqrt (δ₀ : ℝ)) ^ 2 * (1 + (eps' : ℝ)) * optLP := by ring

end Papers.arxiv_2107_07358
