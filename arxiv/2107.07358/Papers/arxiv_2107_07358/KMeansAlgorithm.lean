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

public import Papers.arxiv_2107_07358.PseudoApprox
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Exact `k`-Center Euclidean `k`-Means Algorithm

Defines the complete deterministic rational algorithm `euclideanKMeansAlg` for Euclidean `k`-Means
(Section 2.4 of Grandoni, Ostrovsky, Rabani, Schulman, and Venkat, `arXiv:2107.07358`):

1. Base cases: `|dedup D| ≤ k` (zero cost) and `k = 1` (exact rational centroid).
2. Case 1 candidate: `(k' + 1)`-center `pseudoApproxAlg` invoked at budget `k' = k - 1`,
   yielding at most `k` centers.
3. Case 2 candidates: Gonzalez `k`-center radius `R²` (`R² / 2 ≤ OPT ≤ n R²`), geometric grid of
   `O(log n)` guesses `tildeO`, pure-rational `(P1)` ball filtering, ascending `q`-sort via
   `List.insertionSort`, greedy `16 q`-separated ball selection `G`, ball centroids, and
   constant-depth enumeration of `≤ L` heavy centers and `≤ Kconst` false-positive exclusions.
4. Best-candidate selection `pickBestCenters` minimizing exact `ratKMeansCost`.

## Main definitions

* `Papers.arxiv_2107_07358.gonzalezStep`, `gonzalezKCenter`, `gonzalezRadius`: Gonzalez
  farthest-first `k`-center algorithm and squared radius `R²`.
* `Papers.arxiv_2107_07358.satisfiesP1`, `greedyDisjointBalls`, `case2ForGuess`,
  `case2Candidates`: Case 2 well-separated ball extraction and candidate enumeration.
* `Papers.arxiv_2107_07358.pickBestCenters`, `euclideanKMeansAlg`: master algorithm.

## Main results

* `Papers.arxiv_2107_07358.gonzalezKCenter_bounds`: `R² / 2 ≤ OPT_k ≤ cost(D, S_G) ≤ n R²`.
* `Papers.arxiv_2107_07358.greedyDisjointBalls_spec`: sortedness, `16 q`-separation, `(P1)`,
  and capture property of `greedyDisjointBalls`.
* `Papers.arxiv_2107_07358.pickBestCenters_spec`: output validity and optimality among all
  candidates.
-/

public section

namespace Papers.arxiv_2107_07358

/-! ### Gonzalez Farthest-First `k`-Center Algorithm -/

/-- One Gonzalez farthest-first step: append a demand maximizing `ratSqDistToSet x S`. -/
@[expose] public def gonzalezStep (D : List RatPoint) (S : List RatPoint) : List RatPoint :=
  let best := D.foldl (fun acc x =>
    if ratSqDistToSet acc S < ratSqDistToSet x S then x else acc) (D.headD [])
  S ++ [best]

/-- Gonzalez `k`-center algorithm starting from `D.headD []` and running `k - 1` steps. -/
@[expose] public def gonzalezKCenter (D : List RatPoint) (k : ℕ) : List RatPoint :=
  (gonzalezStep D)^[k - 1] [D.headD []]

/-- Maximum squared distance from any demand in `D` to a center list `S`. -/
@[expose] public def gonzalezRadius (D S : List RatPoint) : ℚ :=
  D.foldl (fun acc x => max acc (ratSqDistToSet x S)) 0

private theorem foldl_argmax_spec {α : Type*} (l : List α) (f : α → ℚ) (init : α) :
    let m := l.foldl (fun acc x => if f acc < f x then x else acc) init
    (m = init ∨ m ∈ l) ∧ f init ≤ f m ∧ ∀ x ∈ l, f x ≤ f m := by
  induction l generalizing init with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => nomatch h⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    by_cases hlt : f init < f a
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle, hall⟩ := ih a
      refine ⟨?_, hlt.le.trans hle, fun x hx => ?_⟩
      · rcases hmem with heq | ht
        · rw [heq]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem a ht)
      · rcases List.mem_cons.mp hx with rfl | ht
        · exact hle
        · exact hall x ht
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle, hall⟩ := ih init
      refine ⟨?_, hle, fun x hx => ?_⟩
      · rcases hmem with heq | ht
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem a ht)
      · rcases List.mem_cons.mp hx with rfl | ht
        · exact (le_of_not_gt hlt).trans hle
        · exact hall x ht

private theorem ratSqDistToSet_append_le (x : RatPoint) (S T : List RatPoint) (hS : S ≠ []) :
    ratSqDistToSet x (S ++ T) ≤ ratSqDistToSet x S := by
  cases S with
  | nil => exact absurd rfl hS
  | cons s rest =>
    rw [List.cons_append, ratSqDistToSet_cons, ratSqDistToSet_cons, List.foldl_append]
    suffices ∀ (l : List RatPoint) (init : ℚ),
        l.foldl (fun acc t => min acc (ratSqDist x t)) init ≤ init by
      exact this T _
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      exact (ih _).trans (min_le_left _ _)

private theorem ratSqDistToSet_eq_mem (x : RatPoint) {S : List RatPoint} (hS : S ≠ []) :
    ∃ s ∈ S, ratSqDistToSet x S = ratSqDist x s := by
  cases S with
  | nil => exact absurd rfl hS
  | cons s₀ rest =>
    suffices ∀ (l : List RatPoint) (s : RatPoint),
        ∃ t ∈ s :: l,
          l.foldl (fun acc u => min acc (ratSqDist x u)) (ratSqDist x s) = ratSqDist x t from
      this rest s₀
    intro l
    induction l with
    | nil => intro s; exact ⟨s, List.mem_cons_self, rfl⟩
    | cons u t ih =>
      intro s
      simp only [List.foldl_cons]
      by_cases hle : ratSqDist x s ≤ ratSqDist x u
      · rw [min_eq_left hle]
        obtain ⟨w, hw, heq⟩ := ih s
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact ⟨w, List.mem_cons_self, heq⟩
        · exact ⟨w, List.mem_cons_of_mem s (List.mem_cons_of_mem u hwt), heq⟩
      · rw [min_eq_right (le_of_not_ge hle)]
        obtain ⟨w, hw, heq⟩ := ih u
        exact ⟨w, List.mem_cons_of_mem s hw, heq⟩

private theorem gonzalezRadius_spec {D S : List RatPoint} (hD : D ≠ []) :
    0 ≤ gonzalezRadius D S ∧
    (∀ x ∈ D, ratSqDistToSet x S ≤ gonzalezRadius D S) ∧
    (∃ x ∈ D, ratSqDistToSet x S = gonzalezRadius D S) := by
  unfold gonzalezRadius
  have h1 : ∀ (l : List RatPoint) (init : ℚ),
      init ≤ l.foldl (fun acc x => max acc (ratSqDistToSet x S)) init ∧
      (∀ x ∈ l, ratSqDistToSet x S ≤ l.foldl (fun acc x => max acc (ratSqDistToSet x S)) init) ∧
      (l.foldl (fun acc x => max acc (ratSqDistToSet x S)) init = init ∨
        ∃ x ∈ l, ratSqDistToSet x S =
          l.foldl (fun acc x => max acc (ratSqDistToSet x S)) init) := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, (fun _ h => nomatch h), Or.inl rfl⟩
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨hge, hall, hor⟩ := ih (max init (ratSqDistToSet a S))
      refine ⟨(le_max_left _ _).trans hge, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxt
        · exact (le_max_right _ _).trans hge
        · exact hall x hxt
      · rcases hor with heq | ⟨x, hxt, hxeq⟩
        · rw [heq]
          rcases le_total init (ratSqDistToSet a S) with hle | hle
          · rw [max_eq_right hle]; exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
          · rw [max_eq_left hle]; exact Or.inl rfl
        · exact Or.inr ⟨x, List.mem_cons_of_mem a hxt, hxeq⟩
  obtain ⟨hnn, hall, hor⟩ := h1 D 0
  refine ⟨hnn, hall, ?_⟩
  rcases hor with h0 | hex
  · cases D with
    | nil => exact absurd rfl hD
    | cons a t =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      rw [h0]
      exact le_antisymm (by simpa [h0] using hall a List.mem_cons_self) (ratSqDistToSet_nonneg a S)
  · exact hex

private theorem ratKMeansCost_le_mul_radius (D S : List RatPoint) (hD : D ≠ []) :
    ratKMeansCost D S ≤ (D.length : ℚ) * gonzalezRadius D S := by
  obtain ⟨_, hall, _⟩ := gonzalezRadius_spec (S := S) hD
  exact ratKMeansCost_le_mul_of_forall_le hall

/-- Structural and approximation bounds for `gonzalezKCenter`: on any nonempty demand list `D`
of dimension `dim` and `1 ≤ k`, `S_G := gonzalezKCenter D k` is a list of `k` points in `D` whose
squared radius `R² = gonzalezRadius D S_G` satisfies:
`R² / 2 ≤ optKMeansCost ... k ≤ cost(D, S_G) ≤ |D| * R²`. -/
public theorem gonzalezKCenter_bounds {dim : ℕ} (D : List RatPoint) (k : ℕ)
    (hD : D ≠ []) (hDlen : ∀ x ∈ D, x.length = dim) (hk : 1 ≤ k) :
    let S := gonzalezKCenter D k
    let R2 := gonzalezRadius D S
    S ≠ [] ∧
    S.length = k ∧
    (∀ s ∈ S, s ∈ D) ∧
    0 ≤ R2 ∧
    ratKMeansCost D S ≤ (D.length : ℚ) * R2 ∧
    (R2 : ℝ) / 2 ≤
      optKMeansCost (Finset.univ : Finset (Fin D.length)) (fun j => toEuclidean dim D[j]) k := by
  classical
  have hhead_mem : D.headD [] ∈ D := by
    cases D with
    | nil => exact absurd rfl hD
    | cons a _ => exact List.mem_cons_self
  -- Track length, membership, and prefix separation across Gonzalez iterations.
  have hiter : ∀ r : ℕ,
      let S := (gonzalezStep D)^[r] [D.headD []]
      S ≠ [] ∧ S.length = r + 1 ∧ (∀ s ∈ S, s ∈ D) ∧
      (∀ (a b : ℕ) (ha : a < S.length) (hb : b < S.length), a < b →
        ∀ x ∈ D, ratSqDistToSet x S ≤ ratSqDist S[b] S[a]) := by
    intro r
    induction r with
    | zero =>
      simp only [Function.iterate_zero, id_eq, List.length_singleton, zero_add]
      refine ⟨by simp, trivial, fun s hs => by simpa [List.mem_singleton.mp hs] using hhead_mem,
        fun a b ha hb hab => by omega⟩
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hSne, hSlen, hSsub, hSsep⟩ := ih
      set S := (gonzalezStep D)^[r] [D.headD []]
      set best := D.foldl (fun acc x =>
        if ratSqDistToSet acc S < ratSqDistToSet x S then x else acc) (D.headD [])
      obtain ⟨hbest_mem_or, _, hbest_max⟩ :=
        foldl_argmax_spec D (fun x => ratSqDistToSet x S) (D.headD [])
      have hbest_mem : best ∈ D := by
        rcases hbest_mem_or with heq | hm
        · dsimp only [best]; rw [heq]; exact hhead_mem
        · exact hm
      have hne' : S ++ [best] ≠ [] := by simp
      have hlen' : (S ++ [best]).length = r + 1 + 1 := by simp [hSlen]
      have hsub' : ∀ s ∈ S ++ [best], s ∈ D := by
        intro s hs
        rcases List.mem_append.mp hs with hsS | hsb
        · exact hSsub s hsS
        · simpa [List.mem_singleton.mp hsb] using hbest_mem
      change (S ++ [best]) ≠ [] ∧ (S ++ [best]).length = r + 1 + 1 ∧
        (∀ s ∈ S ++ [best], s ∈ D) ∧
        (∀ (a b : ℕ) (ha : a < (S ++ [best]).length) (hb : b < (S ++ [best]).length), a < b →
          ∀ x ∈ D, ratSqDistToSet x (S ++ [best]) ≤
            ratSqDist ((S ++ [best])[b]'hb) ((S ++ [best])[a]'ha))
      refine ⟨hne', hlen', hsub', fun a b ha hb hab x hx => ?_⟩
      have hle_prev : ratSqDistToSet x (S ++ [best]) ≤ ratSqDistToSet x S :=
        ratSqDistToSet_append_le x S [best] hSne
      by_cases hbS : b < S.length
      · have haS : a < S.length := by omega
        have hga : (S ++ [best])[a]'ha = S[a]'haS := List.getElem_append_left haS
        have hgb : (S ++ [best])[b]'hb = S[b]'hbS := List.getElem_append_left hbS
        rw [hga, hgb]
        exact hle_prev.trans (hSsep a b haS hbS hab x hx)
      · have hb_eq : b = S.length := by simp at hb; omega
        have haS : a < S.length := by omega
        have hga : (S ++ [best])[a]'ha = S[a]'haS := List.getElem_append_left haS
        have hgb : (S ++ [best])[b]'hb = best := by
          subst hb_eq
          simp
        rw [hga, hgb]
        have h1 : ratSqDistToSet x S ≤ ratSqDistToSet best S := hbest_max x hx
        have h2 : ratSqDistToSet best S ≤ ratSqDist best (S[a]'haS) :=
          ratSqDistToSet_le_mem best (List.getElem_mem haS)
        exact hle_prev.trans (h1.trans h2)
  obtain ⟨hSne, hSlen, hSsub, hSsep⟩ := hiter (k - 1)
  set S := gonzalezKCenter D k
  set R2 := gonzalezRadius D S
  have hSlen_k : S.length = k := by change ((gonzalezStep D)^[k - 1] [D.headD []]).length = k; omega
  obtain ⟨hR2_nn, _, x_far, hx_far_mem, hx_far_eq⟩ := gonzalezRadius_spec (S := S) hD
  have hx_far_eq' : ratSqDistToSet x_far S = R2 := hx_far_eq
  dsimp only []
  change S ≠ [] ∧ S.length = k ∧ (∀ s ∈ S, s ∈ D) ∧ 0 ≤ R2 ∧
    ratKMeansCost D S ≤ (D.length : ℚ) * R2 ∧
    (R2 : ℝ) / 2 ≤
      optKMeansCost (Finset.univ : Finset (Fin D.length)) (fun j => toEuclidean dim D[j]) k
  refine ⟨hSne, hSlen_k, hSsub, hR2_nn, ratKMeansCost_le_mul_radius D S hD, ?_⟩
  apply le_optKMeansCost Finset.univ (fun j : Fin D.length => toEuclidean dim D[j]) hk
  intro T hTne hTcard
  by_cases hR0 : R2 = 0
  · rw [hR0, Rat.cast_zero, zero_div]
    exact indexedKMeansCost_nonneg _ _ _
  · have hR_pos : 0 < R2 := lt_of_le_of_ne hR2_nn (Ne.symm hR0)
    set P := S ++ [x_far]
    have hPlen : P.length = k + 1 := by simp [P, hSlen_k]
    have hPsub : ∀ x ∈ P, x ∈ D := by
      intro x hx
      rcases List.mem_append.mp hx with hxS | hxf
      · exact hSsub x hxS
      · simpa [List.mem_singleton.mp hxf] using hx_far_mem
    have hPsep : ∀ (a b : Fin P.length), a ≠ b → R2 ≤ ratSqDist P[a] P[b] := by
      intro a b hne
      have hord : ∀ (u v : Fin P.length), u.val < v.val → R2 ≤ ratSqDist P[v] P[u] := by
        intro u v huv
        by_cases hvS : v.val < S.length
        · have huS : u.val < S.length := by omega
          have hgu : P[u] = S[u.val]'huS := List.getElem_append_left huS
          have hgv : P[v] = S[v.val]'hvS := List.getElem_append_left hvS
          rw [hgu, hgv, ← hx_far_eq']
          exact hSsep u.val v.val huS hvS huv x_far hx_far_mem
        · have hv_eq : v.val = S.length := by have := v.isLt; simp [P] at this; omega
          have huS : u.val < S.length := by omega
          have hgu : P[u] = S[u.val]'huS := List.getElem_append_left huS
          have hgv : P[v] = x_far := by
            simp only [P, Fin.getElem_fin, hv_eq, List.getElem_append_right (le_refl S.length),
              Nat.sub_self, List.getElem_cons_zero]
          rw [hgu, hgv, ← hx_far_eq']
          exact ratSqDistToSet_le_mem x_far (List.getElem_mem huS)
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · rw [ratSqDist_comm]; exact hord a b hlt
      · exact hord b a hgt
    -- Lift each `r : Fin P.length` to an index `idx r : Fin D.length` with `D[idx r] = P[r]`.
    have hlft : ∀ r : Fin P.length, ∃ j : Fin D.length, D[j] = P[r] := by
      intro r
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (hPsub P[r] (List.getElem_mem r.isLt))
      exact ⟨⟨j, hj⟩, hget⟩
    let idx : Fin P.length → Fin D.length := fun r => (hlft r).choose
    have hidx_eq : ∀ r : Fin P.length, D[idx r] = P[r] := fun r => (hlft r).choose_spec
    have hidx_inj : Function.Injective idx := by
      intro a b heq
      by_contra hne
      have hsep := hPsep a b hne
      have hD_eq : P[a] = P[b] := by
        rw [← hidx_eq a, ← hidx_eq b]
        exact congrArg (fun j : Fin D.length => D[j]) heq
      rw [hD_eq, ratSqDist_self] at hsep
      linarith
    -- Assign each `r : Fin P.length` to a nearest center in `T`; apply Pigeonhole Principle.
    let assign : Fin P.length → {t // t ∈ T} := fun r =>
      let h := exists_mem_sqDistToSet_eq (toEuclidean dim D[idx r]) hTne
      ⟨h.choose, h.choose_spec.1⟩
    have hassign_eq : ∀ r : Fin P.length,
        sqDistToSet (toEuclidean dim D[idx r]) T =
          sqDist (toEuclidean dim D[idx r]) (assign r).1 := fun r =>
      (exists_mem_sqDistToSet_eq (toEuclidean dim D[idx r]) hTne).choose_spec.2
    have hcard_lt : Fintype.card {t // t ∈ T} < Fintype.card (Fin P.length) := by
      rw [Fintype.card_coe, Fintype.card_fin, hPlen]; omega
    obtain ⟨a, b, hab, hteq⟩ := Fintype.exists_ne_map_eq_of_card_lt assign hcard_lt
    have hja_ne_jb : idx a ≠ idx b := fun h => hab (hidx_inj h)
    have hsep_r : (R2 : ℝ) ≤ sqDist (toEuclidean dim D[idx a]) (toEuclidean dim D[idx b]) := by
      have hrat := ratSqDist_eq_sqDist (hDlen D[idx a] (List.getElem_mem (idx a).isLt))
        (hDlen D[idx b] (List.getElem_mem (idx b).isLt))
      rw [← hrat, hidx_eq a, hidx_eq b]
      exact_mod_cast hPsep a b hab
    set t := (assign a).1
    have ht_b : (assign b).1 = t := congrArg Subtype.val hteq.symm
    have htri := sqrt_sqDist_triangle (toEuclidean dim D[idx a]) t (toEuclidean dim D[idx b])
    rw [sqDist_comm t] at htri
    have hsq_le : sqDist (toEuclidean dim D[idx a]) (toEuclidean dim D[idx b]) ≤
        2 * sqDist (toEuclidean dim D[idx a]) t + 2 * sqDist (toEuclidean dim D[idx b]) t := by
      set u := Real.sqrt (sqDist (toEuclidean dim D[idx a]) t)
      set v := Real.sqrt (sqDist (toEuclidean dim D[idx b]) t)
      have hnn := Real.sqrt_nonneg (sqDist (toEuclidean dim D[idx a]) (toEuclidean dim D[idx b]))
      have h1 : Real.sqrt (sqDist (toEuclidean dim D[idx a]) (toEuclidean dim D[idx b])) ^ 2 ≤
          (u + v) ^ 2 := by nlinarith
      have h2 : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
      rw [Real.sq_sqrt (sqDist_nonneg _ _)] at h1
      have hu2 : u ^ 2 = sqDist (toEuclidean dim D[idx a]) t := Real.sq_sqrt (sqDist_nonneg _ _)
      have hv2 : v ^ 2 = sqDist (toEuclidean dim D[idx b]) t := Real.sq_sqrt (sqDist_nonneg _ _)
      linarith
    have hpair_sum : sqDistToSet (toEuclidean dim D[idx a]) T +
        sqDistToSet (toEuclidean dim D[idx b]) T ≤
        indexedKMeansCost Finset.univ (fun j : Fin D.length => toEuclidean dim D[j]) T := by
      rw [indexedKMeansCost_eq_sum]
      have hsub : ({idx a, idx b} : Finset (Fin D.length)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => sqDistToSet_nonneg (toEuclidean dim D[j]) T)
      rw [Finset.sum_pair hja_ne_jb] at hle
      exact hle
    rw [hassign_eq a, hassign_eq b, ht_b] at hpair_sum
    linarith

/-! ### Case 2: Pure-Rational `(P1)` Ball Filtering and Greedy Disjoint Balls -/

/-- Pure-rational `(P1)` ball predicate for candidate `(f, m, q)`:
`|B(f, √q)| ≥ (24 / 25) * m` and `|B(f, 10 √q)| ≤ m`. -/
@[expose] public def satisfiesP1 (D : List RatPoint) (c : RatPoint × ℕ × ℚ) : Bool :=
  let f := c.1
  let m := c.2.1
  let q := c.2.2
  let nIn := (D.filter (fun x => decide (ratSqDist x f ≤ q))).length
  let nBig := (D.filter (fun x => decide (ratSqDist x f ≤ 100 * q))).length
  decide (24 * m ≤ 25 * nIn) && decide (nBig ≤ m)

/-- Greedy `16 q`-separated ball extraction: enumerate all `(f, m, tildeO * eps1 / (4000 * m))`
with `f ∈ F` and `1 ≤ m ≤ |D|`, filter by `(P1)`, sort by `q` ascending via `List.insertionSort`,
and greedily retain centers satisfying `d²(f, f') > 16 q` against all previously retained centers.
-/
@[expose] public def greedyDisjointBalls (D F : List RatPoint) (tildeO eps1 : ℚ) :
    List (RatPoint × ℕ × ℚ) :=
  let raw : List (RatPoint × ℕ × ℚ) := F.flatMap fun f =>
    (List.range D.length).map fun idx =>
      let m : ℕ := idx + 1
      (f, m, tildeO * eps1 / (4000 * (m : ℚ)))
  let filt := raw.filter (satisfiesP1 D)
  let sorted := filt.insertionSort (fun a b => a.2.2 ≤ b.2.2)
  sorted.foldl (fun acc c =>
    if acc.any (fun g => decide (ratSqDist c.1 g.1 ≤ 16 * c.2.2)) then acc
    else acc ++ [c]) []

/-- Specification of `greedyDisjointBalls`:
1. Every retained `(f, m, q) ∈ G` comes from `F`, has `1 ≤ m ≤ |D|`, satisfies
   `q = tildeO * eps1 / (4000 * m)`, and satisfies `(P1)`.
2. `G` is sorted in nondecreasing order of `q` (`G.Pairwise (fun a b => a.2.2 ≤ b.2.2)`).
3. Any pair `g₁` strictly before `g₂` in `G` satisfies `16 * g₂.2.2 < ratSqDist g₂.1 g₁.1`.
4. Every `(f, m, q)` with `f ∈ F`, `1 ≤ m ≤ |D|`, `q = tildeO * eps1 / (4000 * m)` satisfying `(P1)`
   is captured by some `g ∈ G` with `g.2.2 ≤ q` and `ratSqDist f g.1 ≤ 16 * q`. -/
public theorem greedyDisjointBalls_spec (D F : List RatPoint) (tildeO eps1 : ℚ)
    (hO : 0 ≤ tildeO) (heps : 0 ≤ eps1) :
    let G := greedyDisjointBalls D F tildeO eps1
    (∀ g ∈ G, g.1 ∈ F ∧ 1 ≤ g.2.1 ∧ g.2.1 ≤ D.length ∧
      g.2.2 = tildeO * eps1 / (4000 * (g.2.1 : ℚ)) ∧ satisfiesP1 D g = true) ∧
    G.Pairwise (fun a b => a.2.2 ≤ b.2.2) ∧
    G.Pairwise (fun a b => 16 * b.2.2 < ratSqDist b.1 a.1) ∧
    (∀ (f : RatPoint) (m : ℕ), f ∈ F → 1 ≤ m → m ≤ D.length →
      let q := tildeO * eps1 / (4000 * (m : ℚ))
      satisfiesP1 D (f, m, q) = true →
      ∃ g ∈ G, g.2.2 ≤ q ∧ ratSqDist f g.1 ≤ 16 * q) := by
  set raw : List (RatPoint × ℕ × ℚ) := F.flatMap fun f =>
    (List.range D.length).map fun idx =>
      let m : ℕ := idx + 1
      (f, m, tildeO * eps1 / (4000 * (m : ℚ)))
  set filt := raw.filter (satisfiesP1 D)
  set sorted := filt.insertionSort (fun a b => a.2.2 ≤ b.2.2)
  have hperm : sorted.Perm filt := List.perm_insertionSort _ filt
  have hsorted : sorted.Pairwise (fun a b => a.2.2 ≤ b.2.2) :=
    List.pairwise_insertionSort _ filt
  have hraw_mem : ∀ c ∈ raw, c.1 ∈ F ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ D.length ∧
      c.2.2 = tildeO * eps1 / (4000 * (c.2.1 : ℚ)) := by
    intro c hc
    obtain ⟨f, hfF, hmap⟩ := List.mem_flatMap.mp hc
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hmap
    have hlt := List.mem_range.mp hidx
    dsimp only []
    exact ⟨hfF, by omega, by omega, rfl⟩
  have hsorted_spec : ∀ c ∈ sorted, c.1 ∈ F ∧ 1 ≤ c.2.1 ∧ c.2.1 ≤ D.length ∧
      c.2.2 = tildeO * eps1 / (4000 * (c.2.1 : ℚ)) ∧ satisfiesP1 D c = true := by
    intro c hc
    have hcf := List.mem_filter.mp (hperm.subset hc)
    obtain ⟨h1, h2, h3, h4⟩ := hraw_mem c hcf.1
    exact ⟨h1, h2, h3, h4, hcf.2⟩
  have hsorted_nn : ∀ c ∈ sorted, 0 ≤ c.2.2 := by
    intro c hc
    rw [(hsorted_spec c hc).2.2.2.1]
    positivity
  let step : List (RatPoint × ℕ × ℚ) → (RatPoint × ℕ × ℚ) → List (RatPoint × ℕ × ℚ) :=
    fun acc c => if acc.any (fun g => decide (ratSqDist c.1 g.1 ≤ 16 * c.2.2)) then acc
      else acc ++ [c]
  have hfold : ∀ (l acc : List (RatPoint × ℕ × ℚ)),
      (∀ c ∈ l, c ∈ sorted) →
      l.Pairwise (fun a b => a.2.2 ≤ b.2.2) →
      (∀ a ∈ acc, ∀ b ∈ l, a.2.2 ≤ b.2.2) →
      (∀ g ∈ acc, g ∈ sorted) →
      acc.Pairwise (fun a b => a.2.2 ≤ b.2.2) →
      acc.Pairwise (fun a b => 16 * b.2.2 < ratSqDist b.1 a.1) →
      let G := l.foldl step acc
      (∀ g ∈ acc, g ∈ G) ∧
      (∀ g ∈ G, g ∈ sorted) ∧
      G.Pairwise (fun a b => a.2.2 ≤ b.2.2) ∧
      G.Pairwise (fun a b => 16 * b.2.2 < ratSqDist b.1 a.1) ∧
      (∀ c ∈ l, ∃ g ∈ G, g.2.2 ≤ c.2.2 ∧ ratSqDist c.1 g.1 ≤ 16 * c.2.2) := by
    intro l
    induction l with
    | nil =>
      intro acc _ _ _ hacc_sub hacc_pw1 hacc_pw2
      exact ⟨fun _ h => h, hacc_sub, hacc_pw1, hacc_pw2, fun _ h => nomatch h⟩
    | cons c t ih =>
      intro acc hl_sub hl_pw hacc_le hacc_sub hacc_pw1 hacc_pw2
      obtain ⟨hc_le_t, ht_pw⟩ := List.pairwise_cons.mp hl_pw
      have hc_sorted : c ∈ sorted := hl_sub c List.mem_cons_self
      have ht_sub : ∀ x ∈ t, x ∈ sorted := fun x hx => hl_sub x (List.mem_cons_of_mem c hx)
      simp only [List.foldl_cons]
      by_cases hany : acc.any (fun g => decide (ratSqDist c.1 g.1 ≤ 16 * c.2.2)) = true
      · have hst : step acc c = acc := by simp only [step, hany, ↓reduceIte]
        rw [hst]
        obtain ⟨hgrow, hsub', hpw1', hpw2', hcap'⟩ :=
          ih acc ht_sub ht_pw (fun a ha b hb => hacc_le a ha b (List.mem_cons_of_mem c hb))
            hacc_sub hacc_pw1 hacc_pw2
        refine ⟨hgrow, hsub', hpw1', hpw2', fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · obtain ⟨g, hg_acc, hg_pred⟩ := List.any_eq_true.mp hany
          exact ⟨g, hgrow g hg_acc, hacc_le g hg_acc x List.mem_cons_self,
            of_decide_eq_true hg_pred⟩
        · exact hcap' x hxt
      · have hst : step acc c = acc ++ [c] := by
          simp only [step, hany, Bool.false_eq_true, ↓reduceIte]
        rw [hst]
        have hsep_acc : ∀ g ∈ acc, 16 * c.2.2 < ratSqDist c.1 g.1 := by
          intro g hg
          by_contra hle; push Not at hle
          apply hany
          exact List.any_eq_true.mpr ⟨g, hg, decide_eq_true hle⟩
        have hacc1_le : ∀ a ∈ acc ++ [c], ∀ b ∈ t, a.2.2 ≤ b.2.2 := by
          intro a ha b hb
          rcases List.mem_append.mp ha with ha' | hac
          · exact hacc_le a ha' b (List.mem_cons_of_mem c hb)
          · rw [List.mem_singleton.mp hac]; exact hc_le_t b hb
        have hacc1_sub : ∀ g ∈ acc ++ [c], g ∈ sorted := by
          intro g hg
          rcases List.mem_append.mp hg with hg' | hgc
          · exact hacc_sub g hg'
          · rw [List.mem_singleton.mp hgc]; exact hc_sorted
        have hacc1_pw1 : (acc ++ [c]).Pairwise (fun a b => a.2.2 ≤ b.2.2) :=
          List.pairwise_append.mpr ⟨hacc_pw1, List.pairwise_singleton _ c,
            fun a ha b hb => by
              rw [List.mem_singleton.mp hb]; exact hacc_le a ha c List.mem_cons_self⟩
        have hacc1_pw2 : (acc ++ [c]).Pairwise (fun a b => 16 * b.2.2 < ratSqDist b.1 a.1) :=
          List.pairwise_append.mpr ⟨hacc_pw2, List.pairwise_singleton _ c,
            fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact hsep_acc a ha⟩
        obtain ⟨hgrow, hsub', hpw1', hpw2', hcap'⟩ :=
          ih (acc ++ [c]) ht_sub ht_pw hacc1_le hacc1_sub hacc1_pw1 hacc1_pw2
        refine ⟨fun g hg => hgrow g (List.mem_append_left [c] hg), hsub', hpw1', hpw2',
          fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · refine ⟨x, hgrow x (List.mem_append_right acc List.mem_cons_self), le_rfl, ?_⟩
          rw [ratSqDist_self]
          have hnn := hsorted_nn x hc_sorted
          linarith
        · exact hcap' x hxt
  obtain ⟨_, hG_sub, hG_pw1, hG_pw2, hG_cap⟩ :=
    hfold sorted [] (fun _ h => h) hsorted (fun _ h => nomatch h) (fun _ h => nomatch h)
      List.Pairwise.nil List.Pairwise.nil
  unfold greedyDisjointBalls
  dsimp only []
  change (∀ g ∈ sorted.foldl step [], g.1 ∈ F ∧ 1 ≤ g.2.1 ∧ g.2.1 ≤ D.length ∧
      g.2.2 = tildeO * eps1 / (4000 * (g.2.1 : ℚ)) ∧ satisfiesP1 D g = true) ∧
    (sorted.foldl step []).Pairwise (fun a b => a.2.2 ≤ b.2.2) ∧
    (sorted.foldl step []).Pairwise (fun a b => 16 * b.2.2 < ratSqDist b.1 a.1) ∧
    (∀ (f : RatPoint) (m : ℕ), f ∈ F → 1 ≤ m → m ≤ D.length →
      let q := tildeO * eps1 / (4000 * (m : ℚ))
      satisfiesP1 D (f, m, q) = true →
      ∃ g ∈ sorted.foldl step [], g.2.2 ≤ q ∧ ratSqDist f g.1 ≤ 16 * q)
  refine ⟨fun g hg => hsorted_spec g (hG_sub g hg), hG_pw1, hG_pw2, ?_⟩
  intro f m hfF hm1 hmD
  dsimp only []
  intro hp1
  set q := tildeO * eps1 / (4000 * (m : ℚ))
  have hmem_raw : (f, m, q) ∈ raw := by
    refine List.mem_flatMap.mpr
      ⟨f, hfF, List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), ?_⟩⟩
    have hm_eq : m - 1 + 1 = m := by omega
    simp [hm_eq, q]
  have hmem_sorted : (f, m, q) ∈ sorted :=
    hperm.symm.subset (List.mem_filter.mpr ⟨hmem_raw, hp1⟩)
  exact hG_cap (f, m, q) hmem_sorted

/-! ### Case 2 Candidate Enumeration and Master `euclideanKMeansAlg` -/

/-- Case 2 candidate center sets for a single guess `tildeO`: extract greedy disjoint balls `G`,
compute each ball's rational centroid in dimension `dim`, and enumerate all combinations
`H ++ (mus minus bad)` with `|H| ≤ L` from `F` and `|bad| ≤ Kconst` indices from `G`. -/
@[expose] public def case2ForGuess (D F : List RatPoint) (dim L Kconst : ℕ)
    (tildeO eps1 : ℚ) : List (List RatPoint) :=
  let G := greedyDisjointBalls D F tildeO eps1
  let mus := G.map fun g =>
    ratCentroid (D.filter (fun x => decide (ratSqDist x g.1 ≤ g.2.2))) dim
  let idxG := List.range G.length
  let hLists := tuplesUpTo L F
  let badLists := tuplesUpTo Kconst idxG
  hLists.flatMap fun H =>
    badLists.map fun bad =>
      let kept := (idxG.filter (fun idx => !(bad.any (fun b => decide (b = idx))))).map
        (fun idx => mus.getD idx [])
      H ++ kept

/-- Case 2 candidate center sets across the geometric grid `tildeO_r = (R² / 2) * 2^r` for
`0 ≤ r ≤ ⌊log₂(2 |D|)⌋ + 1`. -/
@[expose] public def case2Candidates (D F : List RatPoint) (dim L Kconst : ℕ)
    (eps1 : ℚ) (gonz : List RatPoint) : List (List RatPoint) :=
  let R2 := gonzalezRadius D gonz
  let nGrid := Nat.log 2 (2 * D.length) + 2
  (List.range nGrid).flatMap fun r =>
    let tildeO := (R2 / 2) * (2 : ℚ) ^ r
    case2ForGuess D F dim L Kconst tildeO eps1

/-- Select the candidate center list minimizing `ratKMeansCost D S` (using `fallback` if empty). -/
@[expose] public def pickBestCenters (D : List RatPoint) (cands : List (List RatPoint))
    (fallback : List RatPoint) : List RatPoint :=
  cands.foldl (fun best S =>
    if ratKMeansCost D S < ratKMeansCost D best then S else best) fallback

/-- `pickBestCenters` returns either `fallback` or an element of `cands`, and achieves cost at
most `ratKMeansCost D S` for `fallback` and every `S ∈ cands`. -/
public theorem pickBestCenters_spec (D : List RatPoint) (cands : List (List RatPoint))
    (fallback : List RatPoint) :
    let best := pickBestCenters D cands fallback
    (best = fallback ∨ best ∈ cands) ∧
    ratKMeansCost D best ≤ ratKMeansCost D fallback ∧
    ∀ S ∈ cands, ratKMeansCost D best ≤ ratKMeansCost D S := by
  unfold pickBestCenters
  induction cands generalizing fallback with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => nomatch h⟩
  | cons S rest ih =>
    simp only [List.foldl_cons]
    by_cases hlt : ratKMeansCost D S < ratKMeansCost D fallback
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle, hall⟩ := ih S
      refine ⟨?_, hle.trans hlt.le, fun T hT => ?_⟩
      · rcases hmem with heq | hmr
        · rw [heq]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem S hmr)
      · rcases List.mem_cons.mp hT with rfl | hTr
        · exact hle
        · exact hall T hTr
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hmem, hle, hall⟩ := ih fallback
      refine ⟨?_, hle, fun T hT => ?_⟩
      · rcases hmem with heq | hmr
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem S hmr)
      · rcases List.mem_cons.mp hT with rfl | hTr
        · exact hle.trans (le_of_not_gt hlt)
        · exact hall T hTr

/-- **Master deterministic polynomial-time Euclidean `k`-Means algorithm** parameterized by fixed
precision constants `(m, L, Kconst, eps1, δ₀)`: guards `effDim` and `effK` against ill-formed
inputs, handles base cases `|dedup D| ≤ k` and `k = 1`, and selects the minimum-cost `≤ k`-center
solution across Gonzalez `k`-center, Case 1 (`pseudoApproxAlg` at `k - 1`), and Case 2
(`case2Candidates`). -/
@[expose] public def euclideanKMeansAlg (m L Kconst : ℕ) (eps1 δ₀ : ℚ)
    (inst : RatKMeansInstance) : List RatPoint :=
  if inst.demands.isEmpty then []
  else
    let D := inst.demands
    let effDim := (D.headD []).length
    let effK := min inst.k D.length
    if effK = 0 then []
    else
      let U := dedupRatPoints D
      if U.length ≤ effK then U
      else if effK = 1 then [ratCentroid D effDim]
      else
        let F := dkkrCandidates m D effDim
        let cand1 := pseudoApproxAlg D F δ₀ eps1 (effK - 1)
        let gonz := gonzalezKCenter D effK
        let cands2 := case2Candidates D F effDim L Kconst eps1 gonz
        let allCands := (gonz :: cand1 :: cands2).filter
          (fun S => !S.isEmpty && decide (S.length ≤ effK))
        pickBestCenters D allCands gonz

/-- Every point inside every candidate generated by `case2Candidates` has length `dim` when
every point in `F` has length `dim`. -/
public theorem case2Candidates_point_length {dim L Kconst : ℕ} {D F gonz : List RatPoint}
    {eps1 : ℚ} (hFlen : ∀ y ∈ F, y.length = dim) :
    ∀ S ∈ case2Candidates D F dim L Kconst eps1 gonz, ∀ s ∈ S, s.length = dim := by
  intro S hS s hs
  unfold case2Candidates case2ForGuess at hS
  obtain ⟨r, _, hS1⟩ := List.mem_flatMap.mp hS
  obtain ⟨H, hH, hS2⟩ := List.mem_flatMap.mp hS1
  obtain ⟨bad, _, rfl⟩ := List.mem_map.mp hS2
  rcases List.mem_append.mp hs with hsH | hsK
  · exact hFlen s ((mem_tuplesUpTo.mp hH).2 s hsH)
  · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hsK
    have hidx_lt := List.mem_range.mp (List.mem_filter.mp hidx).1
    set G := greedyDisjointBalls D F ((gonzalezRadius D gonz / 2) * (2 : ℚ) ^ r) eps1
    have hlen_m : idx < (G.map fun g =>
        ratCentroid (D.filter (fun x => decide (ratSqDist x g.1 ≤ g.2.2))) dim).length := by
      simpa using hidx_lt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_m, Option.getD_some,
      List.getElem_map, ratCentroid_length]

/-- One `gonzalezStep` appends a single point that is either `D.headD []` or a member of `D`. -/
public theorem gonzalezStep_length_and_mem (D S : List RatPoint) :
    (gonzalezStep D S).length = S.length + 1 ∧
      ∀ x ∈ gonzalezStep D S, x ∈ S ∨ x = D.headD [] ∨ x ∈ D := by
  obtain ⟨hmem, _, _⟩ := foldl_argmax_spec D (fun x => ratSqDistToSet x S) (D.headD [])
  unfold gonzalezStep
  refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hxS | hxB
  · exact Or.inl hxS
  · rw [List.mem_singleton.mp hxB]; exact Or.inr hmem

/-- Fold-map characterization of `gonzalezRadius`. -/
public theorem gonzalezRadius_eq_foldl_max (D S : List RatPoint) :
    gonzalezRadius D S = (D.map fun x => ratSqDistToSet x S).foldl max 0 := by
  unfold gonzalezRadius; rw [List.foldl_map]

/-- Characterization of `satisfiesP1 D c = true`. -/
public theorem satisfiesP1_eq_true_iff (D : List RatPoint) (c : RatPoint × ℕ × ℚ) :
    satisfiesP1 D c = true ↔
      24 * c.2.1 ≤ 25 * (D.filter (fun x => decide (ratSqDist x c.1 ≤ c.2.2))).length ∧
      (D.filter (fun x => decide (ratSqDist x c.1 ≤ 100 * c.2.2))).length ≤ c.2.1 := by
  unfold satisfiesP1
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Membership characterization for `case2ForGuess`. -/
public theorem mem_case2ForGuess_of_mem (D F : List RatPoint) (dim L Kconst : ℕ)
    (tildeO eps1 : ℚ) {H : List RatPoint} {bad : List ℕ}
    (hH : H ∈ tuplesUpTo L F)
    (hbad : bad ∈ tuplesUpTo Kconst (List.range (greedyDisjointBalls D F tildeO eps1).length)) :
    let G := greedyDisjointBalls D F tildeO eps1
    let mus := G.map fun g =>
      ratCentroid (D.filter (fun x => decide (ratSqDist x g.1 ≤ g.2.2))) dim
    let kept := ((List.range G.length).filter
      (fun idx => !(bad.any (fun b => decide (b = idx))))).map (fun idx => mus.getD idx [])
    H ++ kept ∈ case2ForGuess D F dim L Kconst tildeO eps1 := by
  unfold case2ForGuess
  exact List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨bad, hbad, rfl⟩⟩

/-- Branching characterization of `euclideanKMeansAlg`. -/
public theorem euclideanKMeansAlg_eq (m L Kconst : ℕ) (eps1 δ₀ : ℚ) (inst : RatKMeansInstance) :
    euclideanKMeansAlg m L Kconst eps1 δ₀ inst =
      if inst.demands.isEmpty then []
      else
        let D := inst.demands
        let effDim := (D.headD []).length
        let effK := min inst.k D.length
        if effK = 0 then []
        else
          let U := dedupRatPoints D
          if U.length ≤ effK then U
          else if effK = 1 then [ratCentroid D effDim]
          else
            let F := dkkrCandidates m D effDim
            let cand1 := pseudoApproxAlg D F δ₀ eps1 (effK - 1)
            let gonz := gonzalezKCenter D effK
            let cands2 := case2Candidates D F effDim L Kconst eps1 gonz
            let allCands := (gonz :: cand1 :: cands2).filter
              (fun S => !S.isEmpty && decide (S.length ≤ effK))
            pickBestCenters D allCands gonz := rfl

end Papers.arxiv_2107_07358

