module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.Combinatorics
public import Papers.arxiv_2112_14980.WordRAM.HeavyPairs
public import Papers.arxiv_2112_14980.WordRAM.PointEncoding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Dimension (`d ≥ 2`) Nested-Flat Geometry, Functionals, and Enumeration Spec

This module bridges the pure affine geometry of `PatternFrame` (`Geometry.lean`) and the
combinatorial threshold bounds (`Combinatorics.lean`) to the `d ≥ 2` Word-RAM nested-flat
enumerator for Theorem 3.2 (`main.tex:294–296`).

## Main definitions

* `PatternSetup`: enriches a `PatternFrame d Q` (`d ≥ 2`) with a deduplicated list of extra
  pattern points paired with anchor/pivot coordinates `(a, r)` (`a ∈ {0, 1}`, `a ≠ r`, `c r ≠ 0`).
* `linCombOfVec`, `PatternSetup.funcs`: compile-time list of `(2 + e) * d` integer linear
  functionals (`y_j`, `σ_{m+1}`, `ψ_l`, `φ_{l,j}`).
* `patFlatEqAdj`, `flatEndOf`, `flatStartOf`, `isHeavyFlat`, `isHeavyRepOf`, `gEndOf`: pure
  nested-flat decomposition on a prefix-sorted permutation `ord`.
* `decodedPairCopy`, `allStagesDecoded`: pure specification of the emitted scaled copies across
  stages `k = 1, …, d`.

## Main results

* `exists_patternSetup`: constructs a `PatternSetup` for any full-dimensional rational pattern
  `Q` in dimension `d ≥ 2`.
* `PatternSetup.evalLinComb_funcs_coord`, `PatternSetup.evalLinComb_funcs_prefix`,
  `PatternSetup.evalLinComb_funcs_extra`: exact functional evaluation identities.
* `stageK_heavyPairs_length_le`: each stage `k ∈ {1, …, d}` generates at most `n * intRoot d n`
  heavy-flat pairs.
* `allStagesDecoded_nodup_and_eq`: `allStagesDecoded` has no duplicates and its `toFinset` equals
  `scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset)`.
-/

public section

namespace Papers.arxiv_2112_14980

/-! ### Pattern Setup and Linear Functional Table (`d ≥ 2`) -/

/-- Enriched integer frame for a full-dimensional rational pattern `Q` in dimension `d ≥ 2`,
recording the `e = Q.card - (d + 1)` extra pattern points with anchor/pivot pairs `(a, r)`
satisfying `a.val < 2`, `a ≠ r`, and `frame.offsetZ q r ≠ 0`. -/
structure PatternSetup (d : ℕ) (Q : Finset (Fin d → ℚ)) where
  /-- Underlying integer pattern frame for `Q`. -/
  frame : PatternFrame d Q
  /-- Ordered list of extra pattern points paired with anchor and pivot coordinate indices. -/
  extras : List ((Fin d → ℤ) × (Fin d × Fin d))
  extras_nodup : (extras.map Prod.fst).Nodup
  extras_mem : ∀ x ∈ extras, x.1 ∈ frame.pointsZ
  extras_ne_q0 : ∀ x ∈ extras, x.1 ≠ frame.q₀
  extras_ne_qVert : ∀ x ∈ extras, ∀ j : Fin d, x.1 ≠ frame.qVert j
  pointsZ_cover : ∀ q ∈ frame.pointsZ,
    q = frame.q₀ ∨ (∃ j : Fin d, q = frame.qVert j) ∨ q ∈ extras.map Prod.fst
  extras_anchor_lt : ∀ x ∈ extras, x.2.1.val < 2
  extras_ne : ∀ x ∈ extras, x.2.1 ≠ x.2.2
  extras_pivot_nz : ∀ x ∈ extras, frame.offsetZ x.1 x.2.2 ≠ 0

/-- Number of extra pattern points beyond the `d + 1` simplex vertices. -/
@[expose] def PatternSetup.extraCount {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : ℕ :=
  S.extras.length

/-- Total number of pattern points `d + 1 + e`. -/
@[expose] def PatternSetup.patCard {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : ℕ :=
  d + 1 + S.extras.length

theorem PatternSetup.patCard_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : S.patCard = d + 1 + S.extras.length := rfl

/-- Number of linear functionals `(2 + e) * d`. -/
@[expose] def PatternSetup.numFuncs {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : ℕ :=
  (2 + S.extras.length) * d

/-- Ordered list `[q₀, qVert 0, …, qVert (d - 1), extra_0, …, extra_{e - 1}]` of all integer
pattern points. -/
@[expose] def PatternSetup.patternPtsZ {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : List (Fin d → ℤ) :=
  S.frame.q₀ :: (List.ofFn S.frame.qVert ++ S.extras.map Prod.fst)

theorem PatternFrame.qVert_ne_q0 {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (F : PatternFrame d Q) (j : Fin d) : F.qVert j ≠ F.q₀ := by
  intro h
  have h1 := congrFun (F.mat_mulVec_basis j) j
  simp only [↓reduceIte] at h1
  have hzero : (fun i : Fin d ↦ F.qVert j i - F.q₀ i) = 0 := by
    funext i; simp [h]
  rw [hzero, Matrix.mulVec_zero] at h1
  have hpos := F.scaleDenom_pos
  change (0 : ℤ) = (F.scaleDenom : ℤ) at h1
  omega

theorem PatternFrame.qVert_injective {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (F : PatternFrame d Q) : Function.Injective F.qVert := by
  intro j₁ j₂ h
  have h1 := congrFun (F.mat_mulVec_basis j₁) j₁
  have h2 := congrFun (F.mat_mulVec_basis j₂) j₁
  rw [h] at h1
  rw [h1] at h2
  simp only [↓reduceIte] at h2
  by_contra hne
  simp only [hne, ↓reduceIte] at h2
  have hpos := F.scaleDenom_pos
  omega

theorem PatternSetup.patternPtsZ_nodup {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : S.patternPtsZ.Nodup := by
  unfold patternPtsZ
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, List.nodup_ofFn_ofInjective S.frame.qVert_injective, S.extras_nodup, ?_⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · rw [List.mem_ofFn] at h1
      rcases h1 with ⟨j, hj⟩
      exact S.frame.qVert_ne_q0 j hj
    · rcases List.mem_map.mp h2 with ⟨x, hx, hxeq⟩
      exact S.extras_ne_q0 x hx hxeq
  · intro a ha b hb hab
    subst hab
    rw [List.mem_ofFn] at ha
    rcases ha with ⟨j, rfl⟩
    rcases List.mem_map.mp hb with ⟨x, hx, hxeq⟩
    exact S.extras_ne_qVert x hx j hxeq

theorem PatternSetup.patternPtsZ_toFinset {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : S.patternPtsZ.toFinset = S.frame.pointsZ := by
  ext q
  simp only [List.mem_toFinset, patternPtsZ, List.mem_cons, List.mem_append, List.mem_ofFn]
  constructor
  · rintro (rfl | ⟨j, rfl⟩ | hmem)
    · exact S.frame.q₀_mem
    · exact S.frame.qVert_mem j
    · rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
      exact S.extras_mem x hx
  · intro hq
    rcases S.pointsZ_cover q hq with rfl | ⟨j, rfl⟩ | hmem
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr hmem)

theorem PatternSetup.patCard_eq_card {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : S.patCard = Q.card := by
  have h1 : S.patternPtsZ.length = S.frame.pointsZ.card := by
    rw [← S.patternPtsZ_toFinset, List.toFinset_card_of_nodup S.patternPtsZ_nodup]
  have hlen : S.patternPtsZ.length = S.patCard := by
    simp [patternPtsZ, patCard]; omega
  have hD_ne : (S.frame.denomQ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.frame.denomQ_pos.ne'
  have hcard_eq : (embedIntSet S.frame.pointsZ).card = (embedRatSet Q).card := by
    rw [S.frame.pointsZ_spec, Finset.card_image_of_injective]
    intro a b hab
    exact smul_right_injective (EuclideanSpace ℝ (Fin d)) hD_ne hab
  rw [card_embedIntSet, card_embedRatSet] at hcard_eq
  omega

/-- Every full-dimensional finite rational pattern `Q` in dimension `d ≥ 2` admits a
`PatternSetup`. -/
theorem exists_patternSetup {d : ℕ} (hd2 : 2 ≤ d) {Q : Finset (Fin d → ℚ)}
    (hQ : IsFullDimensional (embedRatSet Q)) : Nonempty (PatternSetup d Q) := by
  classical
  obtain ⟨F⟩ := exists_patternFrame hQ
  let simplexSet : Finset (Fin d → ℤ) :=
    insert F.q₀ (Finset.univ.image F.qVert)
  let extraSet : Finset (Fin d → ℤ) := F.pointsZ \ simplexSet
  let rawList : List (Fin d → ℤ) := extraSet.toList
  have hraw_nd : rawList.Nodup := Finset.nodup_toList extraSet
  have hraw_mem : ∀ q ∈ rawList, q ∈ F.pointsZ ∧ q ≠ F.q₀ ∧ ∀ j : Fin d, q ≠ F.qVert j := by
    intro q hq
    have hmem := Finset.mem_toList.mp hq
    rcases Finset.mem_sdiff.mp hmem with ⟨h1, h2⟩
    refine ⟨h1, fun h0 ↦ h2 (by simp [simplexSet, h0]), fun j hj ↦ h2 ?_⟩
    simp only [simplexSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨j, hj.symm⟩
  have hex_pivot : ∀ q : Fin d → ℤ, q ≠ F.q₀ →
      ∃ r : Fin d, F.offsetZ q r ≠ 0 := by
    intro q hne
    by_contra hall
    push Not at hall
    have hzero : F.transform q = F.transform F.q₀ := by
      funext i
      have hi := hall i
      have hsub : F.offsetZ q i = F.transform q i - F.transform F.q₀ i := by
        simp only [PatternFrame.offsetZ_apply, PatternFrame.transform_apply, Matrix.mulVec,
          dotProduct]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _; ring
      linarith
    exact hne (F.transform_injective hzero)
  let pickAR : (Fin d → ℤ) → Fin d × Fin d := fun q ↦
    if h : q ≠ F.q₀ then
      let r := (hex_pivot q h).choose
      let a : Fin d := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      (a, r)
    else (⟨0, by omega⟩, ⟨1, by omega⟩)
  let extras : List ((Fin d → ℤ) × (Fin d × Fin d)) := rawList.map (fun q ↦ (q, pickAR q))
  have hmap_fst : extras.map Prod.fst = rawList := by
    simp [extras, Function.comp_def]
  refine ⟨{
    frame := F
    extras := extras
    extras_nodup := by rw [hmap_fst]; exact hraw_nd
    extras_mem := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact (hraw_mem q hq).1
    extras_ne_q0 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact (hraw_mem q hq).2.1
    extras_ne_qVert := by
      intro x hx j
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact (hraw_mem q hq).2.2 j
    pointsZ_cover := by
      intro q hq
      by_cases hs : q ∈ simplexSet
      · simp only [simplexSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hs
        rcases hs with rfl | ⟨j, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · refine Or.inr (Or.inr ?_)
        rw [hmap_fst]
        exact Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hq, hs⟩)
    extras_anchor_lt := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      have hne := (hraw_mem q hq).2.1
      dsimp only [pickAR]; simp only [eq_true hne, ↓reduceDIte]
      split_ifs <;> simp
    extras_ne := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      have hne := (hraw_mem q hq).2.1
      dsimp only [pickAR]; simp only [eq_true hne, ↓reduceDIte]
      intro heq
      split_ifs at heq with hr0
      · have := congrArg Fin.val heq; simp at this; omega
      · have := congrArg Fin.val heq; simp at this; exact hr0 this.symm
    extras_pivot_nz := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      have hne := (hraw_mem q hq).2.1
      dsimp only [pickAR]; simp only [eq_true hne, ↓reduceDIte]
      exact (hex_pivot q hne).choose_spec
  }⟩

/-! ### Compile-Time Linear Functionals (`linCombOfVec`, `PatternSetup.funcs`) -/

/-- Represent the integer linear functional `p ↦ ∑ j : Fin d, v j * p j` as a `List (ℕ × ℤ)`. -/
@[expose] def linCombOfVec (d : ℕ) (v : Fin d → ℤ) : List (ℕ × ℤ) :=
  (List.finRange d).map (fun j ↦ (j.val, v j))

theorem linCombOfVec_length (d : ℕ) (v : Fin d → ℤ) : (linCombOfVec d v).length = d := by
  simp [linCombOfVec]

theorem linCombOfVec_idx_lt (d : ℕ) (v : Fin d → ℤ) :
    ∀ jc ∈ linCombOfVec d v, jc.1 < d := by
  intro jc hjc
  rcases List.mem_map.mp hjc with ⟨j, _, rfl⟩
  exact j.isLt

theorem evalLinComb_linCombOfVec {d : ℕ} (v p : Fin d → ℤ) :
    evalLinComb (linCombOfVec d v) p = ∑ j : Fin d, v j * p j := by
  have hgen : ∀ l : List (Fin d),
      evalLinComb (l.map (fun j ↦ (j.val, v j))) p = (l.map (fun j ↦ v j * p j)).sum := by
    intro l
    induction l with
    | nil => simp [evalLinComb_nil]
    | cons a t ih =>
      simp only [List.map_cons, evalLinComb_cons, a.isLt, ↓reduceDIte, Fin.eta, List.sum_cons, ih]
  rw [linCombOfVec, hgen, ← Fin.sum_univ_def]

/-- Row functional `p ↦ (F.transform p) j`. -/
@[expose] def PatternSetup.coordFunc {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (j : Fin d) : List (ℕ × ℤ) :=
  linCombOfVec d (fun i ↦ S.frame.mat j i)

/-- Prefix-sum functional `p ↦ prefixSum (m + 1) (F.transform p)`. -/
@[expose] def PatternSetup.prefixFunc {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (m : Fin d) : List (ℕ × ℤ) :=
  linCombOfVec d (fun i ↦ ∑ r : Fin d, if r.val < m.val + 1 then S.frame.mat r i else 0)

/-- Extra-point functional `j` (`j = r`: `ψ_l`, `j ≠ r`: `φ_{l,j}`) for extra entry `x`. -/
@[expose] def PatternSetup.extraFunc {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (x : (Fin d → ℤ) × (Fin d × Fin d)) (j : Fin d) : List (ℕ × ℤ) :=
  let c := S.frame.offsetZ x.1
  let a := x.2.1
  let r := x.2.2
  if j = r then
    linCombOfVec d (fun i ↦
      c r * S.frame.mat a i - (c a - (S.frame.scaleDenom : ℤ)) * S.frame.mat r i)
  else
    linCombOfVec d (fun i ↦ c r * S.frame.mat j i - c j * S.frame.mat r i)

/-- Complete list of `(2 + e) * d` linear functionals:
* `0 .. d - 1`: coordinate functionals `y_0, …, y_{d - 1}`
* `d .. 2 * d - 1`: prefix-sum functionals `σ_1, …, σ_d`
* `2 * d + l * d + j`: extra-point functionals `ψ_l` (`j = r_l`) and `φ_{l,j}` (`j ≠ r_l`). -/
@[expose] def PatternSetup.funcs {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : List (List (ℕ × ℤ)) :=
  (List.finRange d).map S.coordFunc ++
  (List.finRange d).map S.prefixFunc ++
  S.extras.flatMap (fun x ↦ (List.finRange d).map (S.extraFunc x))

theorem PatternSetup.funcs_length {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : S.funcs.length = S.numFuncs := by
  have hflat : (S.extras.flatMap (fun x ↦ (List.finRange d).map (S.extraFunc x))).length =
      S.extras.length * d := by
    induction S.extras with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        List.length_cons, Nat.add_mul, one_mul, ih]
      omega
  simp only [funcs, List.length_append, List.length_map, List.length_finRange, hflat, numFuncs]
  ring

theorem PatternSetup.funcs_idx_lt {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : ∀ f ∈ S.funcs, ∀ jc ∈ f, jc.1 < d := by
  intro f hf jc hjc
  simp only [funcs, List.mem_append, List.mem_map, List.mem_flatMap] at hf
  rcases hf with (⟨j, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨x, _, j, _, rfl⟩
  · exact linCombOfVec_idx_lt d _ jc hjc
  · exact linCombOfVec_idx_lt d _ jc hjc
  · unfold extraFunc at hjc; dsimp only at hjc
    split_ifs at hjc <;> exact linCombOfVec_idx_lt d _ jc hjc

theorem PatternSetup.maxLinCombLen_funcs_le {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : maxLinCombLen S.funcs ≤ d := by
  have hlen : ∀ f ∈ S.funcs, f.length = d := by
    intro f hf
    simp only [funcs, List.mem_append, List.mem_map, List.mem_flatMap] at hf
    rcases hf with (⟨j, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨x, _, j, _, rfl⟩
    · exact linCombOfVec_length d _
    · exact linCombOfVec_length d _
    · unfold extraFunc; dsimp only; split_ifs <;> exact linCombOfVec_length d _
  have haux : ∀ fs : List (List (ℕ × ℤ)), (∀ f ∈ fs, f.length ≤ d) → maxLinCombLen fs ≤ d := by
    intro fs hfs
    induction fs with
    | nil => simp [maxLinCombLen_nil]
    | cons f rest ih =>
      simp only [maxLinCombLen_cons]
      exact max_le (hfs f (by simp)) (ih fun g hg ↦ hfs g (by simp [hg]))
  exact haux S.funcs fun f hf ↦ (hlen f hf).le

theorem PatternSetup.evalLinComb_coordFunc {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (j : Fin d) (p : Fin d → ℤ) :
    evalLinComb (S.coordFunc j) p = S.frame.transform p j := by
  rw [show S.coordFunc j = linCombOfVec d (fun i ↦ S.frame.mat j i) from rfl,
    evalLinComb_linCombOfVec]
  rfl

theorem PatternSetup.evalLinComb_prefixFunc {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (m : Fin d) (p : Fin d → ℤ) :
    evalLinComb (S.prefixFunc m) p = prefixSum (m.val + 1) (S.frame.transform p) := by
  rw [show S.prefixFunc m =
      linCombOfVec d (fun i ↦ ∑ r : Fin d, if r.val < m.val + 1 then S.frame.mat r i else 0)
      from rfl, evalLinComb_linCombOfVec, prefixSum_eq_sum]
  simp only [PatternFrame.transform_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r.val < m.val + 1 <;> simp [hr]

theorem PatternSetup.evalLinComb_extraFunc_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (x : (Fin d → ℤ) × (Fin d × Fin d)) (p : Fin d → ℤ) :
    let c := S.frame.offsetZ x.1
    let a := x.2.1
    let r := x.2.2
    let y := S.frame.transform p
    evalLinComb (S.extraFunc x r) p =
      c r * y a - (c a - (S.frame.scaleDenom : ℤ)) * y r := by
  intro c a r y
  dsimp only [extraFunc, c, a, r, y]
  simp only [↓reduceIte, evalLinComb_linCombOfVec]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rfl

theorem PatternSetup.evalLinComb_extraFunc_ne {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (x : (Fin d → ℤ) × (Fin d × Fin d)) {j : Fin d} (hjr : j ≠ x.2.2)
    (p : Fin d → ℤ) :
    let c := S.frame.offsetZ x.1
    let r := x.2.2
    let y := S.frame.transform p
    evalLinComb (S.extraFunc x j) p = c r * y j - c j * y r := by
  intro c r y
  dsimp only [extraFunc, c, r, y]
  simp only [hjr, ↓reduceIte, evalLinComb_linCombOfVec]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rfl

theorem PatternSetup.funcs_getElem_coord {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (j : Fin d) :
    S.funcs[j.val]'(by rw [S.funcs_length]; unfold numFuncs; have := j.isLt; nlinarith) =
      S.coordFunc j := by
  simp only [funcs]
  have hlt1 : j.val < ((List.finRange d).map S.coordFunc).length := by simp
  have hlt2 : j.val < ((List.finRange d).map S.coordFunc ++
      (List.finRange d).map S.prefixFunc).length := by simp; omega
  rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1, List.getElem_map,
    List.getElem_finRange]
  rfl

theorem PatternSetup.funcs_getElem_prefix {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (m : Fin d) :
    S.funcs[d + m.val]'(by rw [S.funcs_length]; unfold numFuncs; have := m.isLt; nlinarith) =
      S.prefixFunc m := by
  simp only [funcs]
  have hlt2 : d + m.val < ((List.finRange d).map S.coordFunc ++
      (List.finRange d).map S.prefixFunc).length := by simp
  have hge1 : ((List.finRange d).map S.coordFunc).length ≤ d + m.val := by simp
  rw [List.getElem_append_left hlt2, List.getElem_append_right hge1]
  simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left, List.getElem_map,
    List.getElem_finRange]
  rfl

theorem PatternSetup.funcs_getElem_extra {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (l : Fin S.extras.length) (j : Fin d) :
    S.funcs[2 * d + l.val * d + j.val]'(by
        rw [S.funcs_length]; unfold numFuncs
        have hl : (l.val + 1) * d ≤ S.extras.length * d := Nat.mul_le_mul_right d l.isLt
        have := j.isLt; nlinarith) =
      S.extraFunc (S.extras[l.val]'l.isLt) j := by
  have hflat_get : ∀ (xs : List ((Fin d → ℤ) × (Fin d × Fin d))) (idx : ℕ)
      (hidx : idx < xs.length),
      (xs.flatMap (fun x ↦ (List.finRange d).map (S.extraFunc x)))[idx * d + j.val]'(by
        have hlen : (xs.flatMap (fun x ↦ (List.finRange d).map (S.extraFunc x))).length =
            xs.length * d := by
          clear hidx
          induction xs with
          | nil => simp
          | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
              List.length_finRange, List.length_cons, ih]; ring
        rw [hlen]
        have : (idx + 1) * d ≤ xs.length * d := Nat.mul_le_mul_right d hidx
        have := j.isLt; nlinarith) = S.extraFunc (xs[idx]'hidx) j := by
    intro xs
    induction xs with
    | nil => intro _ h; simp at h
    | cons x rest ih =>
      intro idx hidx
      cases idx with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_finRange]
        rfl
      | succ idx =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp; nlinarith)]
        simp only [List.length_map, List.length_finRange]
        have hsub : (idx + 1) * d + j.val - d = idx * d + j.val := by
          rw [Nat.add_mul, one_mul]; omega
        simp_rw [hsub]
        exact ih idx (by simpa using hidx)
  simp only [funcs]
  have hge : ((List.finRange d).map S.coordFunc ++
      (List.finRange d).map S.prefixFunc).length ≤ 2 * d + l.val * d + j.val := by
    simp; omega
  rw [List.getElem_append_right hge]
  have hlen2 : ((List.finRange d).map S.coordFunc ++
      (List.finRange d).map S.prefixFunc).length = 2 * d := by simp; omega
  have hsub : 2 * d + l.val * d + j.val -
      ((List.finRange d).map S.coordFunc ++ (List.finRange d).map S.prefixFunc).length =
      l.val * d + j.val := by rw [hlen2]; omega
  simp_rw [hsub]
  exact hflat_get S.extras l.val l.isLt

/-! ### Prefix-Sorted Permutation and Nested-Flat Decomposition -/

/-- Predicate expressing that `ord : ℕ → ℕ` is a permutation of `0 .. P.length - 1` sorted
lexicographically by `(σ_d, σ_{d - 1}, …, σ_1)`. -/
@[expose] def IsPrefixSortedOrd {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) : Prop :=
  (∀ i < P.length, ord i < P.length) ∧
  (∀ i < P.length, ∀ j < P.length, ord i = ord j → i = j) ∧
  (∀ p < P.length, ∃ i < P.length, ord i = p) ∧
  (∀ i j, i < j → j < P.length →
    (∃ c < d,
      (∀ t < c,
        prefixSum (d - t) (S.frame.transform (P.getD (ord i) 0)) =
          prefixSum (d - t) (S.frame.transform (P.getD (ord j) 0))) ∧
      prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) <
        prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0))) ∨
    (∀ c < d,
      prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
        prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0))))

/-- Adjacency predicate for `p`-key flats (`σ_d, …, σ_{d - p + 1}` equal at `i` and `i + 1`). -/
@[expose] def patFlatEqAdj {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (p i : ℕ) : Bool :=
  decide (∀ c < p,
    prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
      prefixSum (d - c) (S.frame.transform (P.getD (ord (i + 1)) 0)))

/-- `k`-flat end index (`1 ≤ k ≤ d`, sharing `d - k + 1` prefix sums `σ_d, …, σ_k`). -/
@[expose] def flatEndOf {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) : ℕ :=
  flatEndFn (patFlatEqAdj S P ord (d - k + 1)) P.length (P.length - i) i

/-- `k`-flat start index (`1 ≤ k ≤ d`). -/
@[expose] def flatStartOf {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) : ℕ :=
  flatStartFn (patFlatEqAdj S P ord (d - k + 1)) i

/-- Whether position `i` lies in a heavy `k`-flat (`size ≥ flatThresh d n k`). -/
@[expose] def isHeavyFlat {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) : Bool :=
  decide (flatThresh d P.length k ≤ flatEndOf S P ord k i - flatStartOf S P ord k i)

/-- Heavy `k`-flat representative indicator (`1` iff `i` is the first index of a heavy `k`-flat). -/
@[expose] def isHeavyRepOf {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) : ℕ :=
  if flatStartOf S P ord k i = i ∧ isHeavyFlat S P ord k i = true then 1 else 0

/-- Masked `(k + 1)`-flat end index (`i` if heavy `(k + 1)`-flat, else `flatEnd_{k + 1}(i)`). -/
@[expose] def gEndOf {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) : ℕ :=
  let ge := flatEndFn (patFlatEqAdj S P ord (d - k)) P.length (P.length - i) i
  let gs := flatStartFn (patFlatEqAdj S P ord (d - k)) i
  if flatThresh d P.length (k + 1) ≤ ge - gs then i else ge

theorem patFlatEqAdj_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (p i : ℕ) :
    patFlatEqAdj S P ord p i =
      decide (∀ c < p,
        prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
          prefixSum (d - c) (S.frame.transform (P.getD (ord (i + 1)) 0))) := rfl

theorem flatEndOf_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) :
    flatEndOf S P ord k i =
      flatEndFn (patFlatEqAdj S P ord (d - k + 1)) P.length (P.length - i) i := rfl

theorem flatStartOf_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) :
    flatStartOf S P ord k i =
      flatStartFn (patFlatEqAdj S P ord (d - k + 1)) i := rfl

theorem isHeavyFlat_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) :
    isHeavyFlat S P ord k i =
      decide (flatThresh d P.length k ≤ flatEndOf S P ord k i - flatStartOf S P ord k i) := rfl

theorem isHeavyRepOf_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) :
    isHeavyRepOf S P ord k i =
      if flatStartOf S P ord k i = i ∧ isHeavyFlat S P ord k i = true then 1 else 0 := rfl

theorem gEndOf_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (k i : ℕ) :
    gEndOf S P ord k i =
      let ge := flatEndFn (patFlatEqAdj S P ord (d - k)) P.length (P.length - i) i
      let gs := flatStartFn (patFlatEqAdj S P ord (d - k)) i
      if flatThresh d P.length (k + 1) ≤ ge - gs then i else ge := rfl

/-- Contiguity of `p`-key equivalence classes under `IsPrefixSortedOrd`: if `i ≤ j < n` agree on
the first `p` prefix keys, then every `u ∈ [i, j]` agrees with `i` on the first `p` keys. -/
theorem prefixSorted_contiguous {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ}
    (hsort : IsPrefixSortedOrd S P ord) {p : ℕ} (hp : p ≤ d)
    {i j : ℕ} (hij : i ≤ j) (hj : j < P.length)
    (heq : ∀ c < p,
      prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
        prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0))) :
    ∀ u, i ≤ u → u < j → patFlatEqAdj S P ord p u = true := by
  have hmid : ∀ u, i ≤ u → u ≤ j → ∀ c < p,
      prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
        prefixSum (d - c) (S.frame.transform (P.getD (ord u) 0)) := by
    intro u hiu huj c hc
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      have hle1 : prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) ≤
          prefixSum (d - c) (S.frame.transform (P.getD (ord u) 0)) := by
        rcases eq_or_lt_of_le hiu with rfl | hlt
        · exact le_rfl
        · rcases hsort.2.2.2 i u hlt (by omega) with ⟨c', hc'd, hpre, hclt⟩ | hall
          · by_cases hcc : c' < c
            · exfalso
              have := ih c' hcc (by omega); omega
            · by_cases hce : c' = c
              · subst hce; exact hclt.le
              · exact (hpre c (by omega)).le
          · exact (hall c (by omega)).le
      have hle2 : prefixSum (d - c) (S.frame.transform (P.getD (ord u) 0)) ≤
          prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0)) := by
        rcases eq_or_lt_of_le huj with rfl | hlt
        · exact le_rfl
        · rcases hsort.2.2.2 u j hlt hj with ⟨c', hc'd, hpre, hclt⟩ | hall
          · by_cases hcc : c' < c
            · exfalso
              have h1 := ih c' hcc (by omega)
              have h2 := heq c' (by omega)
              omega
            · by_cases hce : c' = c
              · subst hce; exact hclt.le
              · exact (hpre c (by omega)).le
          · exact (hall c (by omega)).le
      have hij_c := heq c hc
      omega
  intro u hiu huj
  simp only [patFlatEqAdj, decide_eq_true_eq]
  intro c hc
  rw [← hmid u hiu (by omega) c hc, ← hmid (u + 1) (by omega) (by omega) c hc]

/-- Equivalence characterization of `p`-flat intervals `[flatStart, flatEnd)` under
`IsPrefixSortedOrd`. -/
theorem flatRun_mem_iff {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ}
    (hsort : IsPrefixSortedOrd S P ord) {p : ℕ} (hp : p ≤ d)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length) :
    (flatStartFn (patFlatEqAdj S P ord p) i ≤ j ∧
      j < flatEndFn (patFlatEqAdj S P ord p) P.length (P.length - i) i) ↔
    (∀ c < p,
      prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
        prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0))) := by
  have hchain : ∀ a b, a ≤ b → b < P.length →
      (∀ u, a ≤ u → u < b → patFlatEqAdj S P ord p u = true) →
      ∀ c < p,
        prefixSum (d - c) (S.frame.transform (P.getD (ord a) 0)) =
          prefixSum (d - c) (S.frame.transform (P.getD (ord b) 0)) := by
    intro a b hab hb hall c hc
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have h1 := ih (by omega) (by omega) (fun u h1 h2 ↦ hall u h1 (by omega))
        have h2 := hall b (by omega) (by omega)
        simp only [patFlatEqAdj, decide_eq_true_eq] at h2
        exact h1.trans (h2 c hc)
  have hst := flatStartFn_spec (patFlatEqAdj S P ord p) i
  have hen := flatEndFn_spec (patFlatEqAdj S P ord p) P.length (P.length - i) i hi (Nat.le_succ _)
  constructor
  · rintro ⟨h1, h2⟩ c hc
    rcases le_total i j with hij | hji
    · exact hchain i j hij hj (fun u hu1 hu2 ↦ hen.2.2.1 u hu1 (by omega)) c hc
    · exact (hchain j i hji hi (fun u hu1 hu2 ↦ hst.2.1 u (by omega) hu2) c hc).symm
  · intro heq
    rcases le_total i j with hij | hji
    · refine ⟨hst.1.trans hij, ?_⟩
      by_contra hge
      have he_le : flatEndFn (patFlatEqAdj S P ord p) P.length (P.length - i) i ≤ j := by omega
      have hfalse := hen.2.2.2.1 (by omega)
      have htrue := prefixSorted_contiguous hsort hp hij hj heq
        (flatEndFn (patFlatEqAdj S P ord p) P.length (P.length - i) i - 1) (by omega) (by omega)
      exact hfalse htrue
    · refine ⟨?_, lt_of_le_of_lt hji hen.1⟩
      by_contra hlt
      have hfalse := hst.2.2 (by omega)
      have htrue := prefixSorted_contiguous hsort hp hji hi
        (fun c hc ↦ (heq c hc).symm)
        (flatStartFn (patFlatEqAdj S P ord p) i - 1) (by omega) (by omega)
      exact hfalse htrue

/-- Points in the same `p`-flat have identical `flatStart` and `flatEnd`. -/
theorem flatRun_same_bounds {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ}
    (hsort : IsPrefixSortedOrd S P ord) {p : ℕ} (hp : p ≤ d)
    {i j : ℕ} (hi : i < P.length) (hj : j < P.length)
    (heq : ∀ c < p,
      prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
        prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0))) :
    flatStartFn (patFlatEqAdj S P ord p) i =
      flatStartFn (patFlatEqAdj S P ord p) j ∧
    flatEndFn (patFlatEqAdj S P ord p) P.length (P.length - i) i =
      flatEndFn (patFlatEqAdj S P ord p) P.length (P.length - j) j := by
  have h1 := (flatRun_mem_iff hsort hp hi hj).mpr heq
  have h2 := (flatRun_mem_iff hsort hp hj hi).mpr (fun c hc ↦ (heq c hc).symm)
  have hsti := flatStartFn_spec (patFlatEqAdj S P ord p) i
  have hstj := flatStartFn_spec (patFlatEqAdj S P ord p) j
  have heni := flatEndFn_spec (patFlatEqAdj S P ord p) P.length (P.length - i) i hi (Nat.le_succ _)
  have henj := flatEndFn_spec (patFlatEqAdj S P ord p) P.length (P.length - j) j hj (Nat.le_succ _)
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfalse := hstj.2.2 (by omega)
      by_cases hlti : flatStartFn (patFlatEqAdj S P ord p) j - 1 < i
      · exact hfalse (hsti.2.1 _ (by omega) hlti)
      · exact hfalse (heni.2.2.1 _ (by omega) (by omega))
    · have hfalse := hsti.2.2 (by omega)
      by_cases hltj : flatStartFn (patFlatEqAdj S P ord p) i - 1 < j
      · exact hfalse (hstj.2.1 _ (by omega) hltj)
      · exact hfalse (henj.2.2.1 _ (by omega) (by omega))
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfalse := heni.2.2.2.1 (by omega)
      by_cases hltj : flatEndFn (patFlatEqAdj S P ord p) P.length (P.length - i) i - 1 < j
      · exact hfalse (hstj.2.1 _ (by omega) hltj)
      · exact hfalse (henj.2.2.1 _ (by omega) (by omega))
    · have hfalse := henj.2.2.2.1 (by omega)
      by_cases hlti : flatEndFn (patFlatEqAdj S P ord p) P.length (P.length - j) j - 1 < i
      · exact hfalse (hsti.2.1 _ (by omega) hlti)
      · exact hfalse (heni.2.2.1 _ (by omega) (by omega))

/-- For any `1 ≤ k ≤ d`, if `j ∈ [flatEndOf i, gEndOf i)` then `i` and `j` lie in the same
`(k + 1)`-flat and satisfy `σ_k(ord[i]) < σ_k(ord[j])`. -/
theorem flatEnd_lt_gEnd_props {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ}
    (hsort : IsPrefixSortedOrd S P ord) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {i j : ℕ} (hi : i < P.length)
    (hfe : flatEndOf S P ord k i ≤ j) (hge : j < gEndOf S P ord k i) :
    j < P.length ∧
    (∀ m, k + 1 ≤ m → m ≤ d →
      prefixSum m (S.frame.transform (P.getD (ord i) 0)) =
        prefixSum m (S.frame.transform (P.getD (ord j) 0))) ∧
    prefixSum k (S.frame.transform (P.getD (ord i) 0)) <
      prefixSum k (S.frame.transform (P.getD (ord j) 0)) := by
  have hfe_sp := flatEndFn_spec (patFlatEqAdj S P ord (d - k + 1))
    P.length (P.length - i) i hi (Nat.le_succ _)
  have hge_sp := flatEndFn_spec (patFlatEqAdj S P ord (d - k))
    P.length (P.length - i) i hi (Nat.le_succ _)
  have hge_light : gEndOf S P ord k i =
      flatEndFn (patFlatEqAdj S P ord (d - k)) P.length (P.length - i) i := by
    unfold gEndOf at hge ⊢; dsimp only at hge ⊢
    split_ifs at hge ⊢
    · dsimp only [flatEndOf] at hfe; omega
    · rfl
  rw [hge_light] at hge
  have hj_lt : j < P.length := lt_of_lt_of_le hge hge_sp.2.1
  have hst_g := flatStartFn_spec (patFlatEqAdj S P ord (d - k)) i
  have hfe_gt_i : i < flatEndOf S P ord k i := hfe_sp.1
  have hsame_g : ∀ c < d - k,
      prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
        prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0)) :=
    (flatRun_mem_iff hsort (p := d - k) (by omega) hi hj_lt).mp ⟨by omega, hge⟩
  have hflat : ∀ m, k + 1 ≤ m → m ≤ d →
      prefixSum m (S.frame.transform (P.getD (ord i) 0)) =
        prefixSum m (S.frame.transform (P.getD (ord j) 0)) := by
    intro m hm1 hmd
    have := hsame_g (d - m) (by omega)
    rwa [show d - (d - m) = m by omega] at this
  have hne_k : prefixSum k (S.frame.transform (P.getD (ord i) 0)) ≠
      prefixSum k (S.frame.transform (P.getD (ord j) 0)) := by
    intro heq_k
    have hall : ∀ c < d - k + 1,
        prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
          prefixSum (d - c) (S.frame.transform (P.getD (ord j) 0)) := by
      intro c hc
      by_cases hlt : c < d - k
      · exact hsame_g c hlt
      · have hce : c = d - k := by omega
        subst hce; rwa [show d - (d - k) = k by omega]
    have hst_f := flatStartFn_spec (patFlatEqAdj S P ord (d - k + 1)) i
    have hmem := (flatRun_mem_iff hsort (p := d - k + 1) (by omega) hi hj_lt).mpr hall
    change _ ∧ j < flatEndOf S P ord k i at hmem
    omega
  have hlt_k : prefixSum k (S.frame.transform (P.getD (ord i) 0)) <
      prefixSum k (S.frame.transform (P.getD (ord j) 0)) := by
    rcases hsort.2.2.2 i j (by omega) hj_lt with ⟨c, hcd, hpre, hclt⟩ | hall
    · by_cases hlt : c < d - k
      · exfalso; have := hsame_g c hlt; omega
      · by_cases heq : c = d - k
        · subst heq; rwa [show d - (d - k) = k by omega] at hclt
        · exfalso
          have := hpre (d - k) (by omega)
          rw [show d - (d - k) = k by omega] at this
          exact hne_k this
    · exfalso
      have := hall (d - k) (by omega)
      rw [show d - (d - k) = k by omega] at this
      exact hne_k this
  exact ⟨hj_lt, hflat, hlt_k⟩

/-! ### Stage-`k` Heavy-Pair Count Bound (`≤ n * intRoot d n`) -/

/-- Each row `i < n` emits at most `intRoot d n` heavy-flat pairs in Stage `k`. -/
theorem heavyPairsFromRow_length_le {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ}
    (hsort : IsPrefixSortedOrd S P ord) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {i : ℕ} (hi : i < P.length) :
    (heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
      (flatEndOf S P ord k i)).length ≤ intRoot d P.length := by
  let n := P.length
  let ge := flatEndFn (patFlatEqAdj S P ord (d - k)) n (n - i) i
  let gs := flatStartFn (patFlatEqAdj S P ord (d - k)) i
  by_cases hheavy : flatThresh d n (k + 1) ≤ ge - gs
  · have hg : gEndOf S P ord k i = i := by simp [gEndOf, ge, gs, n, hheavy]
    have hfe : i < flatEndOf S P ord k i :=
      (flatEndFn_spec (patFlatEqAdj S P ord (d - k + 1)) n (n - i) i hi (Nat.le_succ _)).1
    rw [heavyPairsFromRow_eq_nil (by rw [hg]; omega)]
    simp
  · have hg : gEndOf S P ord k i = ge := by simp [gEndOf, ge, gs, n, hheavy]
    have hge_le_n : ge ≤ n := (flatEndFn_spec _ n (n - i) i hi (Nat.le_succ _)).2.1
    have hgs_le_i : gs ≤ i := (flatStartFn_spec _ i).1
    have hfe_ge_i : i < flatEndOf S P ord k i :=
      (flatEndFn_spec _ n (n - i) i hi (Nat.le_succ _)).1
    -- Every heavy `k`-flat rep `u ∈ [flatEndOf i, ge)` has its `k`-flat contained in `[gs, ge)`
    -- and disjoint from every later rep's `k`-flat.
    let reps := ((List.range (ge - flatEndOf S P ord k i)).map
      (fun t ↦ flatEndOf S P ord k i + t)).filter
      (fun u ↦ decide (isHeavyRepOf S P ord k u = 1))
    have hlen_eq : (heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
        (flatEndOf S P ord k i)).length = reps.length := by
      simp [heavyPairsFromRow_eq_map, hg, reps]
    rw [hlen_eq]
    have hbound_ge : ∀ a, gs ≤ a → a ≤ ge →
        (((List.range (ge - a)).map (fun t ↦ a + t)).filter
          (fun u ↦ decide (isHeavyRepOf S P ord k u = 1))).length * flatThresh d n k ≤ ge - a := by
      intro a hgsa hage
      induction hdiff : ge - a using Nat.strong_induction_on generalizing a with
      | ind m ih =>
        by_cases hm0 : m = 0
        · simp [hm0]
        · have ha_lt_ge : a < ge := by omega
          have ha_n : a < n := by omega
          by_cases hrep : isHeavyRepOf S P ord k a = 1
          · have hst_a : flatStartOf S P ord k a = a := by
              unfold isHeavyRepOf at hrep
              split_ifs at hrep with h
              exact h.1
            have hhv_a : flatThresh d n k ≤ flatEndOf S P ord k a - a := by
              unfold isHeavyRepOf isHeavyFlat at hrep
              split_ifs at hrep with h
              have := of_decide_eq_true h.2; rwa [hst_a] at this
            let e := flatEndOf S P ord k a
            have he_gt : a < e := (flatEndFn_spec _ n (n - a) a ha_n (Nat.le_succ _)).1
            have he_le_n : e ≤ n := (flatEndFn_spec _ n (n - a) a ha_n (Nat.le_succ _)).2.1
            have he_le_ge : e ≤ ge := by
              have hu_last : e - 1 < ge := by
                have heq_ia :=
                  (flatRun_mem_iff hsort (p := d - k) (by omega) hi ha_n).mp ⟨hgsa, ha_lt_ge⟩
                have heq_au :=
                  (flatRun_mem_iff hsort (p := d - k + 1) (by omega) ha_n (by omega : e - 1 < n)).mp
                    ⟨by change flatStartOf S P ord k a ≤ e - 1; omega,
                     by change e - 1 < e; omega⟩
                have heq_iu : ∀ c < d - k,
                    prefixSum (d - c) (S.frame.transform (P.getD (ord i) 0)) =
                      prefixSum (d - c) (S.frame.transform (P.getD (ord (e - 1)) 0)) :=
                  fun c hc ↦ (heq_ia c hc).trans (heq_au c (by omega))
                exact ((flatRun_mem_iff hsort (p := d - k) (by omega) hi (by omega)).mpr heq_iu).2
              omega
            have hno_rep : ∀ u, a < u → u < e → isHeavyRepOf S P ord k u ≠ 1 := by
              intro u hu1 hu2
              have hu_n : u < n := by omega
              have heq_au :=
                (flatRun_mem_iff hsort (p := d - k + 1) (by omega) ha_n hu_n).mp
                  ⟨by change flatStartOf S P ord k a ≤ u; omega, hu2⟩
              have hsame := (flatRun_same_bounds hsort (p :=
                d - k + 1) (by omega) ha_n hu_n heq_au).1
              have hst_u : flatStartOf S P ord k u = a := by rw [← hst_a]; exact hsame.symm
              unfold isHeavyRepOf
              split_ifs with h <;> omega
            have hsplit : ge - a = (e - a) + (ge - e) := by omega
            have hfilter_eq :
                (((List.range (ge - a)).map (fun t ↦ a + t)).filter
                  (fun u ↦ decide (isHeavyRepOf S P ord k u = 1))) =
                a :: (((List.range (ge - e)).map (fun t ↦ e + t)).filter
                  (fun u ↦ decide (isHeavyRepOf S P ord k u = 1))) := by
              rw [hsplit, List.range_add, List.map_append, List.filter_append]
              have hpref : (((List.range (e - a)).map (fun t ↦ a + t)).filter
                  (fun u ↦ decide (isHeavyRepOf S P ord k u = 1))) = [a] := by
                rw [show e - a = (e - a - 1) + 1 by omega, List.range_succ_eq_map,
                  List.map_cons, List.filter_cons]
                simp only [Nat.add_zero, hrep, decide_true, ↓reduceIte]
                congr 1
                rw [List.filter_eq_nil_iff]
                intro u hu
                rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
                rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
                rw [List.mem_range] at hs
                simp [hno_rep (a + (s + 1)) (by omega) (by omega)]
              rw [hpref, List.singleton_append]
              congr 1
              rw [List.map_map]
              congr 1
              apply List.map_congr_left
              intro t _; simp only [Function.comp_def]; omega
            rw [← hdiff, hfilter_eq, List.length_cons, Nat.add_mul, one_mul]
            have hrec := ih (ge - e) (by omega) e (by omega) he_le_ge rfl
            omega
          · have hsplit : ge - a = (ge - (a + 1)) + 1 := by omega
            rw [← hdiff, hsplit, List.range_succ_eq_map, List.map_cons, List.filter_cons]
            simp only [Nat.add_zero, hrep, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hmap : ((List.range (ge - (a + 1))).map Nat.succ).map (fun t ↦ a + t) =
                (List.range (ge - (a + 1))).map (fun t ↦ (a + 1) + t) := by
              rw [List.map_map]
              apply List.map_congr_left
              intro t _; simp only [Function.comp_def]; omega
            rw [hmap]
            have hrec := ih (ge - (a + 1)) (by omega) (a + 1) (by omega) (by omega) rfl
            omega
    by_cases hfe_le_ge : flatEndOf S P ord k i ≤ ge
    · have hm := hbound_ge (flatEndOf S P ord k i) (by omega) hfe_le_ge
      have hlt : reps.length * flatThresh d n k < (intRoot d n + 1) * flatThresh d n k := by
        rw [← flatThresh_succ d n k hk1]
        have hsub_le : ge - flatEndOf S P ord k i ≤ ge - gs := by omega
        exact lt_of_le_of_lt (hm.trans hsub_le) (not_le.mp hheavy)
      have hlt' : reps.length < intRoot d P.length + 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    · have hzero : ge - flatEndOf S P ord k i = 0 := by omega
      simp [reps, hzero]

/-- Total number of heavy-flat pairs generated in Stage `k` (`1 ≤ k ≤ d`) is at most
`P.length * intRoot d P.length`. -/
theorem stageK_heavyPairs_length_le {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ}
    (hsort : IsPrefixSortedOrd S P ord) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ((List.range P.length).flatMap (fun i ↦
      heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
        (flatEndOf S P ord k i))).length ≤ P.length * intRoot d P.length := by
  have hsum : ∀ m ≤ P.length,
      ((List.range m).flatMap (fun i ↦
        heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
          (flatEndOf S P ord k i))).length ≤ m * intRoot d P.length := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        Nat.add_mul, one_mul]
      have h1 := ih (by omega)
      have h2 := heavyPairsFromRow_length_le hsort hk1 hkd (by omega : m < P.length)
      omega
  exact hsum P.length le_rfl

end Papers.arxiv_2112_14980
